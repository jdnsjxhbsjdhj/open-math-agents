import OMAStatements.S_mo_292136
import Mathlib

open OMA.S_mo_292136
open Complex Metric Set Filter Topology Finset BigOperators MeasureTheory
open scoped Real InnerProductSpace ContDiff

namespace OMA.P_mo_292136

private abbrev DOn (f : ℂ → ℂ) (s : Set ℂ) : Prop := DifferentiableOn ℂ f s
private lemma nR (x : ℝ) : ‖(x : ℂ)‖ = |x| := by rw [norm_real, Real.norm_eq_abs]
private lemma mb0 {α : Type*} [SeminormedAddCommGroup α] {z : α} {r : ℝ} : z ∈ ball 0 r ↔ ‖z‖ < r := mem_ball_zero_iff
private lemma mcb0 {α : Type*} [SeminormedAddCommGroup α] {z : α} {r : ℝ} : z ∈ closedBall 0 r ↔ ‖z‖ ≤ r := mem_closedBall_zero_iff
private lemma dOnC {s : Set ℂ} (c : ℂ) : DOn (fun _ ↦ c) s := differentiableOn_const c
private lemma dOnI {s : Set ℂ} : DOn id s := differentiableOn_id
private lemma cOnC {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {s : Set α} {c : β} : ContinuousOn (fun _ ↦ c) s := continuousOn_const
private lemma fmr {n m : ℕ} : m ∈ Finset.range n ↔ m < n := Finset.mem_range
private lemma fmi {α : Type*} [Preorder α] [LocallyFiniteOrder α] {a b x : α} : x ∈ Finset.Icc a b ↔ a ≤ x ∧ x ≤ b := Finset.mem_Icc
private lemma csb {α : Type*} [PseudoMetricSpace α] {x : α} {r R : ℝ} (h : r < R) : closedBall x r ⊆ ball x R := closedBall_subset_ball h
private lemma bsb {α : Type*} [PseudoMetricSpace α] {x : α} {r R : ℝ} (h : r ≤ R) : ball x r ⊆ ball x R := ball_subset_ball h
private lemma bscb {α : Type*} [PseudoMetricSpace α] {x : α} {r : ℝ} : ball x r ⊆ closedBall x r := ball_subset_closedBall
private lemma mll {α : Type*} [Mul α] [Zero α] [Preorder α] [PosMulMono α] {a b c : α} (h : b ≤ c) (ha : 0 ≤ a) : a * b ≤ a * c := mul_le_mul_of_nonneg_left h ha
private lemma nnn {α : Type*} [SeminormedAddCommGroup α] (a : α) : 0 ≤ ‖a‖ := norm_nonneg a
private lemma aop {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α] {a : α} (h : 0 < a) : |a| = a := abs_of_pos h
private lemma aonn {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α] {a : α} (h : 0 ≤ a) : |a| = a := abs_of_nonneg h
private lemma iob {α : Type*} [PseudoMetricSpace α] {x : α} {r : ℝ} : IsOpen (ball x r) := isOpen_ball
private lemma mbs {α : Type*} [PseudoMetricSpace α] {x : α} {r : ℝ} (h : 0 < r) : x ∈ ball x r := mem_ball_self h
private lemma sez {α : Type*} [AddGroup α] {a b : α} : a - b = 0 ↔ a = b := sub_eq_zero
private lemma zlt1 {α : Type*} [Zero α] [One α] [PartialOrder α] [ZeroLEOneClass α] [NeZero (1 : α)] : (0 : α) < 1 := zero_lt_one
private lemma zle1 {α : Type*} [Zero α] [One α] [LE α] [ZeroLEOneClass α] : (0 : α) ≤ 1 := zero_le_one
private lemma lml {α : Type*} [LinearOrder α] (a b : α) : a ≤ max a b := le_max_left a b
private lemma lmr {α : Type*} [LinearOrder α] (a b : α) : b ≤ max a b := le_max_right a b
private lemma neom (x : ℝ) : ‖exp ((x : ℂ) * I)‖ = 1 := norm_exp_ofReal_mul_I x
private lemma arln (z : ℂ) : |z.re| ≤ ‖z‖ := abs_re_le_norm z

noncomputable abbrev tc (f : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n f 0 / (n.factorial : ℂ)

lemma tcoeff_def (f : ℂ → ℂ) (n : ℕ) :
 tc f n = iteratedDeriv n f 0 / (n.factorial : ℂ) := rfl

lemma tcoeff_zero (f : ℂ → ℂ) : tc f 0 = f 0 := by simp [tcoeff_def]

lemma tcoeff_one (f : ℂ → ℂ) : tc f 1 = deriv f 0 := by simp [tcoeff_def]

lemma tcoeff_eq_circleIntegral {f : ℂ → ℂ} {R : ℝ}
 (hf : DOn f (ball 0 R)) {r : ℝ} (hr0 : 0 < r) (hrR : r < R) (n : ℕ) :
 tc f n = (2 * π * I : ℂ)⁻¹ * ∮ z in C(0, r), (z ^ (n + 1))⁻¹ * f z := by
 have hdiff : DiffContOnCl ℂ f (ball 0 r) := (hf.mono (csb hrR)).diffContOnCl_ball subset_rfl; have h1 := hdiff.circleIntegral_one_div_sub_center_pow_smul hr0 n
 simp only [sub_zero, one_div, smul_eq_mul] at h1; rw [tcoeff_def, h1]
 have h2piI : (2 * (π : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
 field_simp [h2piI]

lemma norm_tcoeff_le_of_norm_le {f : ℂ → ℂ} {R r M : ℝ} (hr0 : 0 < r) (hrR : r < R)
 (hf : DOn f (ball 0 R))
 (hbound : ∀ z ∈ sphere (0 : ℂ) r, ‖f z‖ ≤ M) (n : ℕ) :
 ‖tc f n‖ ≤ M / r ^ n := by
 rw [tcoeff_eq_circleIntegral hf hr0 hrR n, norm_mul, norm_inv]
 have h2pi : ‖(2 * π * I : ℂ)‖ = 2 * π := by simp [aop Real.pi_pos]
 rw [h2pi]
 have hle : ∀ z ∈ sphere (0 : ℂ) r, ‖(z ^ (n + 1))⁻¹ * f z‖ ≤ M / r ^ (n + 1) := by
  intro z hz; have hzn : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz; rw [norm_mul, norm_inv, norm_pow, hzn, inv_mul_eq_div]; exact div_le_div_of_nonneg_right (hbound z hz) (pow_nonneg hr0.le _)
 have hint := circleIntegral.norm_integral_le_of_norm_le_const hr0.le hle
 calc (2 * π)⁻¹ * ‖∮ z in C(0, r), (z ^ (n + 1))⁻¹ * f z‖
     ≤ (2 * π)⁻¹ * (2 * π * r * (M / r ^ (n + 1))) := by
       gcongr
   _ = M / r ^ n := by
       have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
       have hrne : r ≠ 0 := hr0.ne'
       rw [pow_succ]
       field_simp [hpi, hrne]

lemma integral_cexp_int_mul_I (n : ℤ) :
 ∫ θ in (0 : ℝ)..(2 * π), exp ((n : ℂ) * (θ : ℂ) * I) =
  if n = 0 then (2 * π : ℂ) else 0 := by
 by_cases hn : n = 0
 · subst hn; simp
 · rw [if_neg hn]; have hc : (n : ℂ) * I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hn) I_ne_zero; have h1 := integral_exp_mul_complex (a := (0 : ℝ)) (b := 2 * π) hc
   have h2 : (fun θ : ℝ ↦ exp ((n : ℂ) * (θ : ℂ) * I)) = (fun θ : ℝ ↦ exp (((n : ℂ) * I) * (θ : ℂ))) := by ext θ; congr 1; ring
   rw [h2, h1]
   have hexp : exp ((n : ℂ) * I * (2 * π : ℂ)) = 1 := by
    have : (n : ℂ) * I * (2 * π : ℂ) = (n : ℂ) * (2 * π * I) := by ring
    rw [this]; exact Complex.exp_int_mul_two_pi_mul_I n
   simp [hexp]


lemma tcoeff_mul {f g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
 (hf : DOn f (ball 0 R)) (hg : DOn g (ball 0 R)) (n : ℕ) :
 tc (fun z ↦ f z * g z) n =
  ∑ k ∈ range (n + 1), tc f k * tc g (n - k) := by
 have hfa : AnalyticAt ℂ f 0 := (hf.analyticOnNhd iob) 0 (mbs hR); have hga : AnalyticAt ℂ g 0 := (hg.analyticOnNhd iob) 0 (mbs hR)
 have hfn : ContDiffAt ℂ n f 0 := hfa.contDiffAt.of_le le_top; have hgn : ContDiffAt ℂ n g 0 := hga.contDiffAt.of_le le_top
 change iteratedDeriv n (f * g) 0 / (n.factorial : ℂ) = _; rw [iteratedDeriv_mul hfn hgn, sum_div]; refine sum_congr rfl fun k hk ↦ ?_; have hkn : k ≤ n := Nat.lt_succ_iff.mp (fmr.mp hk); rw [tcoeff_def, tcoeff_def]
 have hchoose : (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) = (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
 have hk0 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
 have hnk0 : ((n - k).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (n - k)).ne'
 have hn0 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
 have hch0 : (n.choose k : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkn).ne'
 rw [← hchoose]; field_simp [hch0, hk0, hnk0, hn0]


lemma tcoeff_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) (n : ℕ) :
 tc f n = tc g n := by
 simp only [tcoeff_def, h.iteratedDeriv_eq n]


lemma tcoeff_const_mul (c : ℂ) (f : ℂ → ℂ) (n : ℕ) :
 tc (fun z ↦ c * f z) n = c * tc f n := by
 rw [tcoeff_def, tcoeff_def, iteratedDeriv_const_mul_field, mul_div_assoc]

lemma tcoeff_id_mul {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
 (hf : DOn f (ball 0 R)) (n : ℕ) :
 tc (fun z ↦ z * f z) (n + 1) = tc f n := by
 change tc (fun z ↦ id z * f z) (n + 1) = tc f n; rw [tcoeff_mul hR dOnI hf (n + 1)]
 have hid : ∀ k, tc id k = if k = 1 then 1 else 0 := by
  intro k
  match k with
  | 0 => simp [tcoeff_zero]
  | 1 => simp [tcoeff_one]
  | k + 2 =>
   rw [tcoeff_def]
   have : iteratedDeriv (k + 2) (id : ℂ → ℂ) 0 = 0 := by
    rw [iteratedDeriv_succ', show deriv (id : ℂ → ℂ) = fun _ ↦ 1 from by ext; simp,
     iteratedDeriv_succ', show deriv (fun _ : ℂ ↦ (1 : ℂ)) = fun _ ↦ 0 from by ext; simp]
    simp
   simp [this]
 rw [sum_eq_single 1]
 · simp [hid 1]
 · intro b _ hb; simp [hid b, hb]
 · intro h1; exact absurd (fmr.mpr (by omega)) h1


def sTr (a b : ℂ) : Set ℂ := (fun t : ℝ ↦ a + (t : ℂ) * (b - a)) '' Set.Icc (0 : ℝ) 1

noncomputable def sInt (f : ℂ → ℂ) (a b : ℂ) : ℂ := (b - a) * ∫ t in (0 : ℝ)..1, f (a + (t : ℂ) * (b - a))

lemma isCompact_segTrace (a b : ℂ) : IsCompact (sTr a b) :=
 isCompact_Icc.image (by fun_prop)

lemma left_mem_segTrace (a b : ℂ) : a ∈ sTr a b :=
 ⟨0, left_mem_Icc.mpr zle1, by simp⟩

lemma segTrace_subset_ball {c a b : ℂ} {r : ℝ} (ha : a ∈ ball c r) (hb : b ∈ ball c r) :
 sTr a b ⊆ ball c r := by
 rintro _ ⟨t, ht, rfl⟩; have hconv := convex_ball c r ha hb (show 0 ≤ 1 - t by linarith [ht.2]) ht.1 (by ring)
 have heq : (1 - t) • a + t • b = a + (t : ℂ) * (b - a) := by simp only [real_smul]; push_cast; ring
 dsimp only; rwa [← heq]

lemma segTrace_symm (a b : ℂ) : sTr b a = sTr a b := by
 ext z
 simp only [sTr, mem_image, Set.mem_Icc]; constructor
 · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; refine ⟨1 - t, ⟨by linarith, by linarith⟩, ?_⟩; push_cast; ring
 · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; refine ⟨1 - t, ⟨by linarith, by linarith⟩, ?_⟩; push_cast; ring

lemma segIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) (a b : ℂ) :
 sInt (fun z ↦ c * f z) a b = c * sInt f a b := by
 simp only [sInt, intervalIntegral.integral_const_mul]; ring

lemma segIntegral_add {f g : ℂ → ℂ} {a b : ℂ}
 (hf : ContinuousOn f (sTr a b)) (hg : ContinuousOn g (sTr a b)) :
 sInt (fun z ↦ f z + g z) a b = sInt f a b + sInt g a b := by
 have hfi : IntervalIntegrable (fun t : ℝ ↦ f (a + (t : ℂ) * (b - a))) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le zle1]; exact hf.comp (by fun_prop) (fun t ht ↦ ⟨t, ht, rfl⟩)
 have hgi : IntervalIntegrable (fun t : ℝ ↦ g (a + (t : ℂ) * (b - a))) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le zle1]; exact hg.comp (by fun_prop) (fun t ht ↦ ⟨t, ht, rfl⟩)
 simp only [sInt, intervalIntegral.integral_add hfi hgi, mul_add]

lemma segIntegral_sub {f g : ℂ → ℂ} {a b : ℂ}
 (hf : ContinuousOn f (sTr a b)) (hg : ContinuousOn g (sTr a b)) :
 sInt (fun z ↦ f z - g z) a b = sInt f a b - sInt g a b := by
 have hfi : IntervalIntegrable (fun t : ℝ ↦ f (a + (t : ℂ) * (b - a))) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le zle1]; exact hf.comp (by fun_prop) (fun t ht ↦ ⟨t, ht, rfl⟩)
 have hgi : IntervalIntegrable (fun t : ℝ ↦ g (a + (t : ℂ) * (b - a))) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le zle1]; exact hg.comp (by fun_prop) (fun t ht ↦ ⟨t, ht, rfl⟩)
 rw [sInt, sInt, sInt, intervalIntegral.integral_sub hfi hgi, mul_sub]

lemma segIntegral_reverse (f : ℂ → ℂ) (a b : ℂ) :
 sInt f b a = -sInt f a b := by
 simp only [sInt]
 have h1 : ∫ t in (0 : ℝ)..1, f (b + (t : ℂ) * (a - b)) = ∫ t in (0 : ℝ)..1, f (a + ((1 - t : ℝ) : ℂ) * (b - a)) := by
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  congr 1; push_cast; ring
 rw [h1, intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ f (a + (s : ℂ) * (b - a))) 1]; simp only [sub_zero, sub_self]; ring

lemma norm_segIntegral_le {f : ℂ → ℂ} {a b : ℂ} {M : ℝ}
 (hM : ∀ z ∈ sTr a b, ‖f z‖ ≤ M) :
 ‖sInt f a b‖ ≤ ‖b - a‖ * M := by
 rw [sInt, norm_mul]; refine mll ?_ (nnn _)
 have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
  (C := M) (f := fun t : ℝ ↦ f (a + (t : ℂ) * (b - a)))
  fun t ht ↦ hM _ ⟨t, by rw [uIoc_of_le zle1] at ht; exact ⟨ht.1.le, ht.2⟩, rfl⟩
 simpa using h

lemma segIntegral_congr {f g : ℂ → ℂ} {a b : ℂ} (h : EqOn f g (sTr a b)) :
 sInt f a b = sInt g a b := by
 simp only [sInt]; congr 1; refine intervalIntegral.integral_congr fun t ht ↦ ?_; rw [Set.uIcc_of_le zle1] at ht; exact h ⟨t, ht, rfl⟩

def pTr : List ℂ → Set ℂ
 | [] => ∅
 | [_] => ∅
 | a :: b :: rest => sTr a b ∪ pTr (b :: rest)

noncomputable def pInt (f : ℂ → ℂ) : List ℂ → ℂ
 | [] => 0
 | [_] => 0
 | a :: b :: rest => sInt f a b + pInt f (b :: rest)

noncomputable def pLen : List ℂ → ℝ
 | [] => 0
 | [_] => 0
 | a :: b :: rest => ‖b - a‖ + pLen (b :: rest)

lemma isCompact_polyTrace (l : List ℂ) : IsCompact (pTr l) := by
 induction l with
 | nil => exact isCompact_empty
 | cons a rest ih =>
  cases rest with
  | nil => exact isCompact_empty
  | cons b tail => exact (isCompact_segTrace a b).union ih

lemma polyLength_nonneg (l : List ℂ) : 0 ≤ pLen l := by
 induction l with
 | nil => exact le_rfl
 | cons a rest ih =>
  cases rest with
  | nil => exact le_rfl
  | cons b tail => exact add_nonneg (nnn _) ih

lemma polyIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) (l : List ℂ) :
 pInt (fun z ↦ c * f z) l = c * pInt f l := by
 induction l with
 | nil => simp [pInt]
 | cons a rest ih =>
  cases rest with
  | nil => simp [pInt]
  | cons b tail => simp only [pInt, segIntegral_const_mul, ih, mul_add]

lemma polyIntegral_add {f g : ℂ → ℂ} {l : List ℂ}
 (hf : ContinuousOn f (pTr l)) (hg : ContinuousOn g (pTr l)) :
 pInt (fun z ↦ f z + g z) l = pInt f l + pInt g l := by
 induction l with
 | nil => simp [pInt]
 | cons a rest ih =>
  cases rest with
  | nil => simp [pInt]
  | cons b tail => simp only [pTr] at hf hg; simp only [pInt, segIntegral_add (hf.mono subset_union_left) (hg.mono subset_union_left), ih (hf.mono subset_union_right) (hg.mono subset_union_right)]; ring

lemma polyIntegral_sub {f g : ℂ → ℂ} {l : List ℂ}
 (hf : ContinuousOn f (pTr l)) (hg : ContinuousOn g (pTr l)) :
 pInt (fun z ↦ f z - g z) l = pInt f l - pInt g l := by
 induction l with
 | nil => simp [pInt]
 | cons a rest ih =>
  cases rest with
  | nil => simp [pInt]
  | cons b tail => simp only [pTr] at hf hg; simp only [pInt, segIntegral_sub (hf.mono subset_union_left) (hg.mono subset_union_left), ih (hf.mono subset_union_right) (hg.mono subset_union_right)]; ring

lemma polyIntegral_congr {f g : ℂ → ℂ} {l : List ℂ} (h : EqOn f g (pTr l)) :
 pInt f l = pInt g l := by
 induction l with
 | nil => rfl
 | cons a rest ih =>
  cases rest with
  | nil => rfl
  | cons b tail => simp only [pTr] at h; simp only [pInt, segIntegral_congr (h.mono subset_union_left), ih (h.mono subset_union_right)]

lemma polyIntegral_zero (l : List ℂ) : pInt (fun _ ↦ 0) l = 0 := by
 induction l with
 | nil => rfl
 | cons a rest ih =>
  cases rest with
  | nil => rfl
  | cons b tail => simp [pInt, sInt, ih]

lemma norm_polyIntegral_le {f : ℂ → ℂ} {l : List ℂ} {M : ℝ}
 (hM : ∀ z ∈ pTr l, ‖f z‖ ≤ M) :
 ‖pInt f l‖ ≤ pLen l * M := by
 induction l with
 | nil => simp [pInt, pLen]
 | cons a rest ih =>
  cases rest with
  | nil => simp [pInt, pLen]
  | cons b tail =>
   simp only [pTr] at hM; simp only [pInt, pLen, add_mul]
   calc ‖sInt f a b + pInt f (b :: tail)‖
       ≤ ‖sInt f a b‖ + ‖pInt f (b :: tail)‖ := norm_add_le _ _
     _ ≤ ‖b - a‖ * M + pLen (b :: tail) * M :=
         add_le_add (norm_segIntegral_le fun z hz ↦ hM z (Or.inl hz))
           (ih fun z hz ↦ hM z (Or.inr hz))

lemma polyIntegral_append_cons (f : ℂ → ℂ) (l₁ : List ℂ) (x : ℂ) (l₂ : List ℂ) :
 pInt f (l₁ ++ x :: l₂) =
  pInt f (l₁ ++ [x]) + pInt f (x :: l₂) := by
 induction l₁ with
 | nil => simp [pInt]
 | cons a rest ih =>
  cases rest with
  | nil => simp [pInt]
  | cons b tail => change sInt f a b + pInt f (b :: tail ++ x :: l₂) = sInt f a b + pInt f (b :: tail ++ [x]) + pInt f (x :: l₂); rw [ih]; ring

lemma polyTrace_append_cons (l₁ : List ℂ) (x : ℂ) (l₂ : List ℂ) :
 pTr (l₁ ++ x :: l₂) = pTr (l₁ ++ [x]) ∪ pTr (x :: l₂) := by
 induction l₁ with
 | nil => simp [pTr]
 | cons a rest ih =>
  cases rest with
  | nil => simp [pTr]
  | cons b tail => change sTr a b ∪ pTr (b :: tail ++ x :: l₂) = (sTr a b ∪ pTr (b :: tail ++ [x])) ∪ pTr (x :: l₂); rw [ih, union_assoc]

lemma polyIntegral_reverse (f : ℂ → ℂ) (l : List ℂ) :
 pInt f l.reverse = -pInt f l := by
 induction l with
 | nil => simp [pInt]
 | cons a rest ih =>
  cases rest with
  | nil => simp [pInt]
  | cons b tail =>
   have hrev : (a :: b :: tail).reverse = tail.reverse ++ b :: [a] := by simp
   rw [hrev, polyIntegral_append_cons]
   have h1 : tail.reverse ++ [b] = (b :: tail).reverse := by simp
   rw [h1, ih]; rw [pInt, pInt, pInt, add_zero, segIntegral_reverse]; ring

lemma polyTrace_reverse (l : List ℂ) : pTr l.reverse = pTr l := by
 induction l with
 | nil => simp [pTr]
 | cons a rest ih =>
  cases rest with
  | nil => simp [pTr]
  | cons b tail =>
   have hrev : (a :: b :: tail).reverse = tail.reverse ++ b :: [a] := by simp
   rw [hrev, polyTrace_append_cons]
   have h1 : tail.reverse ++ [b] = (b :: tail).reverse := by simp
   rw [h1, ih]; rw [pTr, pTr, pTr, Set.union_empty, segTrace_symm, Set.union_comm]

lemma exp_neg_segIntegral_inv {a b w : ℂ} (hw : w ∉ sTr a b) :
 exp (-sInt (fun z ↦ (z - w)⁻¹) a b) * (b - w) = a - w := by
 let g : ℝ → ℂ := fun t ↦ a + (t : ℂ) * (b - a) - w
 have h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≠ 0 := by intro t ht h0; exact hw ⟨t, ht, sez.mp h0⟩
 have hg_cont : ContinuousOn (fun t : ℝ ↦ (g t)⁻¹) (Set.Icc 0 1) :=
  ContinuousOn.inv₀ (by fun_prop) h2
 let Φ : ℝ → ℂ := fun t ↦ exp (-(b - a) * ∫ s in (0 : ℝ)..t, (g s)⁻¹) * g t
 have hΦ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Φ 0 t := by
  intro t ht
  have hcont_at : ContinuousAt (fun s : ℝ ↦ (g s)⁻¹) t :=
   (Continuous.continuousAt (by fun_prop)).inv₀ (h2 t ht)
  have hmeas : StronglyMeasurableAtFilter (fun s : ℝ ↦ (g s)⁻¹) (𝓝 t) volume :=
   ((by fun_prop : Continuous g).measurable.inv.stronglyMeasurable).stronglyMeasurableAtFilter
  have h3 : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, (g s)⁻¹) (g t)⁻¹ t :=
   intervalIntegral.integral_hasDerivAt_right
    (ContinuousOn.intervalIntegrable (by
     rw [Set.uIcc_of_le ht.1]
     exact hg_cont.mono (Icc_subset_Icc_right ht.2)))
    hmeas hcont_at
  have hexp_d : HasDerivAt (fun u : ℝ ↦ exp (-(b - a) * ∫ s in (0 : ℝ)..u, (g s)⁻¹))
   (exp (-(b - a) * ∫ s in (0 : ℝ)..t, (g s)⁻¹) * (-(b - a) * (g t)⁻¹)) t :=
   (h3.const_mul (-(b - a))).cexp
  have hg_d : HasDerivAt g (b - a) t := by
   have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * (b - a)) (b - a) t := by simpa using (ofRealCLM.hasDerivAt (x := t)).mul_const (b - a)
   simpa [g] using (h1.const_add a).sub_const w
  have hprod := hexp_d.fun_mul hg_d; refine hprod.congr_deriv ?_; have hne := h2 t ht; field_simp [hne]; ring
 have hconst := Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (convex_Icc (0 : ℝ) 1)
  (fun t ht ↦ (hΦ_deriv t ht).differentiableAt.differentiableWithinAt)
  (fun t ht ↦ by
   have h := (hΦ_deriv t ht).hasFDerivAt.hasFDerivWithinAt (s := Set.Icc 0 1); rw [h.fderivWithin (uniqueDiffOn_Icc zlt1 t ht)]
   ext; simp)
  (left_mem_Icc.mpr zle1) (right_mem_Icc.mpr zle1)
 have h1 : Φ 1 = exp (-sInt (fun z ↦ (z - w)⁻¹) a b) * (b - w) := by
  dsimp only [Φ, g, sInt]; congr 1
  · congr 1; ring
  · simp
 have h0 : Φ 0 = a - w := by simp [Φ, g]
 rw [← h1, ← h0]; exact hconst.symm

noncomputable def winding (l : List ℂ) (w : ℂ) : ℂ := (2 * π * I : ℂ)⁻¹ * pInt (fun z ↦ (z - w)⁻¹) l

lemma exists_int_winding {l : List ℂ} (hl : l ≠ []) (hclosed : l.head hl = l.getLast hl)
 {w : ℂ} (hw : w ∉ pTr l) :
 ∃ n : ℤ, winding l w = (n : ℂ) := by
 have h2 : ∀ (m : List ℂ) (hm : m ≠ []), w ∉ pTr m → exp (-pInt (fun z ↦ (z - w)⁻¹) m) * (m.getLast hm - w) = m.head hm - w := by
  intro m
  induction m with
  | nil => intro hm; exact absurd rfl hm
  | cons a rest ih =>
   intro hm hw'; cases rest with
   | nil => simp [pInt]
   | cons b tail =>
    simp only [pTr] at hw'; have hw1 : w ∉ sTr a b := fun h ↦ hw' (Or.inl h); have hw2 : w ∉ pTr (b :: tail) := fun h ↦ hw' (Or.inr h); have hrec := ih (List.cons_ne_nil b tail) hw2
    simp only [List.head_cons] at hrec ⊢; have hlast : (a :: b :: tail).getLast hm = (b :: tail).getLast (List.cons_ne_nil b tail) := rfl; rw [hlast]; simp only [pInt, neg_add, exp_add, mul_assoc]
    rw [hrec, exp_neg_segIntegral_inv hw1]
 have heq := h2 l hl hw; rw [hclosed] at heq; cases l with
 | nil => exact absurd rfl hl
 | cons a rest =>
  cases rest with
  | nil => exact ⟨0, by simp [winding, pInt]⟩
  | cons b tail =>
   have h3 : a - w ≠ 0 := by intro h0; apply hw; have : w = a := (sez.mp h0).symm; rw [this]; exact Or.inl (left_mem_segTrace a b)
   have h1 : (a :: b :: tail).getLast hl = a := hclosed.symm; rw [h1] at heq
   have hexp1 : exp (-pInt (fun z ↦ (z - w)⁻¹) (a :: b :: tail)) = 1 :=
    mul_right_cancel₀ h3 (by simpa using heq)
   obtain ⟨n, hn⟩ := exp_eq_one_iff.mp hexp1; refine ⟨-n, ?_⟩; rw [winding]
   have h2pi_ne : (2 * π * I : ℂ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.two_pi_pos.ne') I_ne_zero
   have hpi : pInt (fun z ↦ (z - w)⁻¹) (a :: b :: tail) = ((-n : ℤ) : ℂ) * (2 * π * I) := by push_cast; linear_combination -hn
   rw [hpi, ← mul_assoc, mul_comm (2 * π * I : ℂ)⁻¹ _, mul_assoc, inv_mul_cancel₀ h2pi_ne, mul_one]

lemma continuousOn_intervalIntegral_param {α : Type*} [PseudoMetricSpace α] {S : Set α}
 (hS : IsCompact S) {c d : ℝ} {F : α → ℝ → ℂ}
 (hF : ContinuousOn (Function.uncurry F) (S ×ˢ uIcc c d)) :
 ContinuousOn (fun t ↦ ∫ x in c..d, F t x) S := by
 intro t₀ ht₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
 by_cases hcd : d = c
 · refine ⟨1, zlt1, fun t _ _ ↦ ?_⟩
   simp [hcd, hε]
 have hlen : 0 < |d - c| := abs_pos.mpr (sub_ne_zero.mpr hcd)
 have hcomp : IsCompact (S ×ˢ uIcc c d) := hS.prod isCompact_uIcc; have huc := hcomp.uniformContinuousOn_of_continuous hF
 rw [uniformContinuousOn_iff] at huc; obtain ⟨δ, hδ, hδ_bound⟩ := huc (ε / (2 * |d - c|)) (by positivity)
 refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
 have hint1 : IntervalIntegrable (F t) volume c d := ContinuousOn.intervalIntegrable (hF.comp (cOnC.prodMk continuousOn_id) (fun x hx ↦ ⟨ht, hx⟩))
 have h2 : IntervalIntegrable (F t₀) volume c d := ContinuousOn.intervalIntegrable (hF.comp (cOnC.prodMk continuousOn_id) (fun x hx ↦ ⟨ht₀, hx⟩)); rw [dist_eq_norm, ← intervalIntegral.integral_sub hint1 h2]
 have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d)
  (C := ε / (2 * |d - c|)) (f := fun x ↦ F t x - F t₀ x) fun x hx ↦ by
   have hx' : x ∈ uIcc c d := uIoc_subset_uIcc hx; have h1 := hδ_bound (t, x) ⟨ht, hx'⟩ (t₀, x) ⟨ht₀, hx'⟩ ?_
   · rw [dist_eq_norm] at h1; exact h1.le
   · rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist
 have hcalc : ε / (2 * |d - c|) * |d - c| = ε / 2 := by field_simp [hlen.ne']
 linarith

lemma continuousOn_segIntegral_param {V : Set ℂ} (hV : IsOpen V) {a b : ℂ}
 {K : ℂ → ℂ → ℂ} (hK : ContinuousOn (fun p : ℂ × ℂ ↦ K p.1 p.2) (sTr a b ×ˢ V)) :
 ContinuousOn (fun w ↦ sInt (fun z ↦ K z w) a b) V := by
 intro w₀ hw₀; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV w₀ hw₀; have hcb : closedBall w₀ (r / 2) ⊆ V := (csb (by linarith)).trans hball
 have hcont_cb : ContinuousOn (fun w ↦ sInt (fun z ↦ K z w) a b) (closedBall w₀ (r / 2)) := by
  refine cOnC.mul (continuousOn_intervalIntegral_param (isCompact_closedBall w₀ (r / 2)) ?_)
  refine hK.comp (f := fun p : ℂ × ℝ ↦ (a + (p.2 : ℂ) * (b - a), p.1)) (by fun_prop) ?_
  rintro ⟨w, t⟩ ⟨hw, ht⟩; rw [Set.uIcc_of_le zle1] at ht; exact ⟨⟨t, ht, rfl⟩, hcb hw⟩
 exact (hcont_cb.continuousAt (closedBall_mem_nhds w₀ (half_pos hr))).continuousWithinAt

lemma continuousOn_polyIntegral_param {V : Set ℂ} (hV : IsOpen V) {l : List ℂ}
 {K : ℂ → ℂ → ℂ} (hK : ContinuousOn (fun p : ℂ × ℂ ↦ K p.1 p.2) (pTr l ×ˢ V)) :
 ContinuousOn (fun w ↦ pInt (fun z ↦ K z w) l) V := by
 induction l with
 | nil => exact cOnC
 | cons a rest ih =>
  cases rest with
  | nil => exact cOnC
  | cons b tail =>
   simp only [pTr] at hK; simp only [pInt]
   exact (continuousOn_segIntegral_param hV (hK.mono (prod_mono subset_union_left Subset.rfl))).add
    (ih (hK.mono (prod_mono subset_union_right Subset.rfl)))

lemma continuousOn_winding (l : List ℂ) : ContinuousOn (winding l) (pTr l)ᶜ := by
 have hopen : IsOpen (pTr l)ᶜ := (isCompact_polyTrace l).isClosed.isOpen_compl; refine cOnC.mul (continuousOn_polyIntegral_param hopen ?_); refine ContinuousOn.inv₀ (by fun_prop) ?_
 rintro ⟨z, w⟩ ⟨hz, hw⟩ h0; exact hw (sez.mp h0 ▸ hz)

lemma winding_eq_zero_of_large {l : List ℂ} (hl : l ≠ []) (hclosed : l.head hl = l.getLast hl) :
 ∃ R : ℝ, 0 < R ∧ ∀ w : ℂ, R ≤ ‖w‖ → w ∉ pTr l ∧ winding l w = 0 := by
 obtain ⟨M, hM⟩ := (isCompact_polyTrace l).isBounded.subset_closedBall (0 : ℂ); let R : ℝ := max M 0 + pLen l + 1
 have hR : 0 < R := by linarith [polyLength_nonneg l, lmr M 0]
 refine ⟨R, hR, fun w hw ↦ ?_⟩
 have hnotmem : w ∉ pTr l := by intro hmem; have hle := mcb0.mp (hM hmem); linarith [polyLength_nonneg l, lml M 0]
 refine ⟨hnotmem, ?_⟩
 obtain ⟨n, hn⟩ := exists_int_winding hl hclosed hnotmem
 have hnorm : ‖winding l w‖ < 1 := by
  rw [winding, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one,
   show ‖(2 : ℂ)‖ = 2 by norm_num, nR,
   aop Real.pi_pos]
  have hbound : ‖pInt (fun z ↦ (z - w)⁻¹) l‖ ≤ pLen l * (pLen l + 1)⁻¹ := by
   refine norm_polyIntegral_le fun z hz ↦ ?_
   have hzM : ‖z‖ ≤ M := mcb0.mp (hM hz)
   have hzw : pLen l + 1 ≤ ‖z - w‖ := by have htri := norm_sub_norm_le w z; rw [norm_sub_rev]; linarith [lml M 0]
   rw [norm_inv]; exact inv_anti₀ (by linarith [polyLength_nonneg l]) hzw
  have hlt1 : pLen l * (pLen l + 1)⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one (by linarith [polyLength_nonneg l])]; linarith
  have h2pi : (1 : ℝ) < 2 * π := by linarith [Real.pi_gt_three]
  have hinv : (2 * π)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2pi
  have h3 : 0 ≤ pLen l * (pLen l + 1)⁻¹ :=
   mul_nonneg (polyLength_nonneg l) (inv_nonneg.mpr (by linarith [polyLength_nonneg l]))
  calc (2 * π)⁻¹ * ‖pInt (fun z ↦ (z - w)⁻¹) l‖
      ≤ (2 * π)⁻¹ * (pLen l * (pLen l + 1)⁻¹) :=
        mll hbound (by positivity)
    _ ≤ 1 * (pLen l * (pLen l + 1)⁻¹) :=
        mul_le_mul_of_nonneg_right hinv.le h3
    _ < 1 := by linarith
 rw [hn, Complex.norm_intCast] at hnorm
 have hn0 : n = 0 := by
  have h1 : |(n : ℝ)| < 1 := hnorm
  have h2 : |n| < 1 := by exact_mod_cast h1
  rcases abs_lt.mp h2 with ⟨ha, hb⟩; omega
 rw [hn, hn0, Int.cast_zero]

lemma winding_eq_zero_on_compl {U : Set ℂ} (hUc : IsConnected Uᶜ) (hUub : ¬Bornology.IsBounded Uᶜ)
 {l : List ℂ} (hl : l ≠ []) (hclosed : l.head hl = l.getLast hl) (hlU : pTr l ⊆ U) :
 ∀ w ∈ Uᶜ, winding l w = 0 := by
 have hsub : Uᶜ ⊆ (pTr l)ᶜ := compl_subset_compl.mpr hlU; obtain ⟨R, _, hR⟩ := winding_eq_zero_of_large hl hclosed
 obtain ⟨w₀, hw₀U, hw₀R⟩ : ∃ w₀ ∈ Uᶜ, R ≤ ‖w₀‖ := by
  by_contra h
  push Not at h
  exact hUub (isBounded_closedBall.subset fun w hw ↦ mcb0.mpr (h w hw).le)
 have hw₀0 : winding l w₀ = 0 := (hR w₀ hw₀R).2; have hopen1 : IsOpen (pTr l)ᶜ := (isCompact_polyTrace l).isClosed.isOpen_compl
 have hcont1 : ContinuousOn (fun w ↦ ‖winding l w‖) (pTr l)ᶜ := continuous_norm.comp_continuousOn (continuousOn_winding l)
 have h2 : IsOpen {w : ℂ | w ∈ (pTr l)ᶜ ∧ ‖winding l w‖ < 1 / 2} := hcont1.isOpen_inter_preimage hopen1 isOpen_Iio
 have h3 : IsOpen {w : ℂ | w ∈ (pTr l)ᶜ ∧ 1 / 2 < ‖winding l w‖} := hcont1.isOpen_inter_preimage hopen1 isOpen_Ioi
 have hint : ∀ w ∈ Uᶜ, winding l w = 0 ∨ 1 ≤ ‖winding l w‖ := by
  intro w hw; obtain ⟨n, hn⟩ := exists_int_winding hl hclosed (hsub hw)
  by_cases hn0 : n = 0
  · left; rw [hn, hn0, Int.cast_zero]
  · right
    rw [hn, Complex.norm_intCast]; have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn0
    exact_mod_cast this
 by_contra hnot
 push Not at hnot
 obtain ⟨w₁, hw₁U, hw₁_ne⟩ := hnot
 have hne := hUc.isPreconnected _ _ h2 h3
  (fun w hw ↦ by
   rcases hint w hw with h0 | h1
   · left; exact ⟨hsub hw, by rw [h0, norm_zero]; norm_num⟩
   · right; exact ⟨hsub hw, by linarith⟩)
  ⟨w₀, hw₀U, hsub hw₀U, by rw [hw₀0, norm_zero]; norm_num⟩
  ⟨w₁, hw₁U, hsub hw₁U, by
   rcases hint w₁ hw₁U with h0 | h1
   · exact absurd h0 hw₁_ne
   · linarith⟩
 obtain ⟨w, _, ⟨_, hlt⟩, ⟨_, hgt⟩⟩ := hne; linarith

lemma intervalIntegral_swap_of_continuousOn {a b c d : ℝ} {K : ℝ → ℝ → ℂ}
 (hK : ContinuousOn (Function.uncurry K) (uIcc a b ×ˢ uIcc c d)) :
 (∫ x in a..b, ∫ y in c..d, K x y) = ∫ y in c..d, ∫ x in a..b, K x y := by
 wlog hab : a ≤ b generalizing a b
 · have hba : b ≤ a := le_of_not_ge hab; rw [intervalIntegral.integral_symm b a]; simp_rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_neg]; congr 1; exact this (by rwa [Set.uIcc_comm a b] at hK) hba
 wlog hcd : c ≤ d generalizing c d
 · have hdc : d ≤ c := le_of_not_ge hcd; rw [intervalIntegral.integral_symm d c]; simp_rw [intervalIntegral.integral_symm d c, intervalIntegral.integral_neg]; congr 1; exact this (by rwa [Set.uIcc_comm c d] at hK) hdc
 rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]; simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]; refine integral_integral_swap ?_
 have hint_icc : IntegrableOn (Function.uncurry K) (Set.Icc a b ×ˢ Set.Icc c d) (volume.prod volume) :=
  ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
   (by rwa [Set.uIcc_of_le hab, Set.uIcc_of_le hcd] at hK)
 have hprod_eq : (volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d)) = (volume.prod volume).restrict (Set.Ioc a b ×ˢ Set.Ioc c d) := Measure.prod_restrict _ _; rw [hprod_eq]
 exact hint_icc.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

lemma wedgeIntegral_polyIntegral_swap {z w : ℂ} {l : List ℂ} {K : ℂ → ℂ → ℂ}
 (hK : ContinuousOn (fun p : ℂ × ℂ ↦ K p.1 p.2) (pTr l ×ˢ Rectangle z w)) :
 wedgeIntegral z w (fun u ↦ pInt (fun ζ ↦ K ζ u) l) =
  pInt (fun ζ ↦ wedgeIntegral z w (fun u ↦ K ζ u)) l := by
 have hseg : ∀ a b : ℂ,
  ContinuousOn (fun p : ℂ × ℂ ↦ K p.1 p.2) (sTr a b ×ˢ Rectangle z w) →
  wedgeIntegral z w (fun u ↦ sInt (fun ζ ↦ K ζ u) a b) =
   sInt (fun ζ ↦ wedgeIntegral z w (fun u ↦ K ζ u)) a b := by
  intro a b hKs; simp only [wedgeIntegral, sInt, smul_eq_mul]
  have h5 : ContinuousOn
   (fun p : ℝ × ℝ ↦ K (a + (p.1 : ℂ) * (b - a)) (↑p.2 + ↑z.im * I))
   (Set.Icc 0 1 ×ˢ uIcc z.re w.re) := by
   refine hKs.comp
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ (a + (p.1 : ℂ) * (b - a), ↑p.2 + ↑z.im * I)).continuousOn) ?_
   rintro ⟨t, x⟩ ⟨ht, hx⟩; exact ⟨⟨t, ht, rfl⟩, ⟨by simpa using hx, by simp [Set.left_mem_uIcc]⟩⟩
  have h6 : ContinuousOn
   (fun p : ℝ × ℝ ↦ K (a + (p.1 : ℂ) * (b - a)) (↑w.re + ↑p.2 * I))
   (Set.Icc 0 1 ×ˢ uIcc z.im w.im) := by
   refine hKs.comp
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ (a + (p.1 : ℂ) * (b - a), ↑w.re + ↑p.2 * I)).continuousOn) ?_
   rintro ⟨t, y⟩ ⟨ht, hy⟩; exact ⟨⟨t, ht, rfl⟩, ⟨by simp [Set.right_mem_uIcc], by simpa using hy⟩⟩
  have h3 :
   (∫ x in z.re..w.re, (b - a) * ∫ t in (0 : ℝ)..1, K (a + (t : ℂ) * (b - a)) (↑x + ↑z.im * I)) =
   (b - a) * ∫ t in (0 : ℝ)..1, ∫ x in z.re..w.re, K (a + (t : ℂ) * (b - a)) (↑x + ↑z.im * I) := by
   rw [intervalIntegral.integral_const_mul]; congr 1; refine intervalIntegral_swap_of_continuousOn ?_; refine h5.comp (continuous_snd.prodMk continuous_fst).continuousOn ?_
   rintro ⟨x, t⟩ ⟨hx, ht⟩; rw [Set.uIcc_of_le zle1] at ht; exact ⟨ht, hx⟩
  have h4 :
   (∫ y in z.im..w.im, (b - a) * ∫ t in (0 : ℝ)..1, K (a + (t : ℂ) * (b - a)) (↑w.re + ↑y * I)) =
   (b - a) * ∫ t in (0 : ℝ)..1, ∫ y in z.im..w.im, K (a + (t : ℂ) * (b - a)) (↑w.re + ↑y * I) := by
   rw [intervalIntegral.integral_const_mul]; congr 1; refine intervalIntegral_swap_of_continuousOn ?_; refine h6.comp (continuous_snd.prodMk continuous_fst).continuousOn ?_
   rintro ⟨y, t⟩ ⟨hy, ht⟩; rw [Set.uIcc_of_le zle1] at ht; exact ⟨ht, hy⟩
  have hint1 : IntervalIntegrable
   (fun t : ℝ ↦ ∫ x in z.re..w.re, K (a + (t : ℂ) * (b - a)) (↑x + ↑z.im * I)) volume 0 1 := by
   refine ContinuousOn.intervalIntegrable ?_
   rw [Set.uIcc_of_le zle1]; exact continuousOn_intervalIntegral_param isCompact_Icc h5
  have h7 : IntervalIntegrable
   (fun t : ℝ ↦ I * ∫ y in z.im..w.im, K (a + (t : ℂ) * (b - a)) (↑w.re + ↑y * I)) volume 0 1 := by
   refine (ContinuousOn.intervalIntegrable ?_).const_mul I
   rw [Set.uIcc_of_le zle1]; exact continuousOn_intervalIntegral_param isCompact_Icc h6
  rw [h3, h4, intervalIntegral.integral_add hint1 h7, intervalIntegral.integral_const_mul]; ring
 induction l with
 | nil => simp [pInt, wedgeIntegral]
 | cons a rest ih =>
  cases rest with
  | nil => simp [pInt, wedgeIntegral]
  | cons b tail =>
   simp only [pTr] at hK; have hK1 := hK.mono (prod_mono subset_union_left Subset.rfl); have hK2 := hK.mono (prod_mono subset_union_right Subset.rfl)
   have h2 : ContinuousOn (fun u ↦ sInt (fun ζ ↦ K ζ u) a b) (Rectangle z w) := by
    refine cOnC.mul (continuousOn_intervalIntegral_param (isCompact_uIcc.reProdIm isCompact_uIcc) ?_)
    refine hK1.comp (f := fun p : ℂ × ℝ ↦ (a + (p.2 : ℂ) * (b - a), p.1)) (by fun_prop) ?_
    rintro ⟨u, t⟩ ⟨hu, ht⟩; rw [Set.uIcc_of_le zle1] at ht; exact ⟨⟨t, ht, rfl⟩, hu⟩
   have h1 : ContinuousOn (fun u ↦ pInt (fun ζ ↦ K ζ u) (b :: tail)) (Rectangle z w) := by
    have haux : ∀ m : List ℂ,
     ContinuousOn (fun p : ℂ × ℂ ↦ K p.1 p.2) (pTr m ×ˢ Rectangle z w) →
     ContinuousOn (fun u ↦ pInt (fun ζ ↦ K ζ u) m) (Rectangle z w) := by
     intro m
     induction m with
     | nil => intro _; exact cOnC
     | cons c r ihm =>
      cases r with
      | nil => intro _; exact cOnC
      | cons d t' =>
       intro hm; simp only [pTr] at hm; simp only [pInt]; refine ContinuousOn.add ?_ (ihm (hm.mono (prod_mono subset_union_right Subset.rfl)))
       refine cOnC.mul (continuousOn_intervalIntegral_param (isCompact_uIcc.reProdIm isCompact_uIcc) ?_)
       refine (hm.mono (prod_mono subset_union_left Subset.rfl)).comp
        (f := fun p : ℂ × ℝ ↦ (c + (p.2 : ℂ) * (d - c), p.1)) (by fun_prop) ?_
       rintro ⟨u, s⟩ ⟨hu, hs⟩; rw [Set.uIcc_of_le zle1] at hs; exact ⟨⟨s, hs, rfl⟩, hu⟩
    exact haux (b :: tail) hK2
   have hwad : wedgeIntegral z w (fun u ↦ sInt (fun ζ ↦ K ζ u) a b +
    pInt (fun ζ ↦ K ζ u) (b :: tail)) =
    wedgeIntegral z w (fun u ↦ sInt (fun ζ ↦ K ζ u) a b) +
    wedgeIntegral z w (fun u ↦ pInt (fun ζ ↦ K ζ u) (b :: tail)) := by
    simp only [wedgeIntegral, smul_eq_mul]
    have hi1 : IntervalIntegrable (fun x : ℝ ↦ sInt (fun ζ ↦ K ζ (↑x + ↑z.im * I)) a b)
     volume z.re w.re := ContinuousOn.intervalIntegrable
     (h2.comp (by fun_prop) fun x hx ↦ ⟨by simpa using hx, by simp [Set.left_mem_uIcc]⟩)
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ pInt (fun ζ ↦ K ζ (↑x + ↑z.im * I)) (b :: tail))
     volume z.re w.re := ContinuousOn.intervalIntegrable
     (h1.comp (by fun_prop) fun x hx ↦ ⟨by simpa using hx, by simp [Set.left_mem_uIcc]⟩)
    have hj1 : IntervalIntegrable (fun y : ℝ ↦ sInt (fun ζ ↦ K ζ (↑w.re + ↑y * I)) a b)
     volume z.im w.im := ContinuousOn.intervalIntegrable
     (h2.comp (by fun_prop) fun y hy ↦ ⟨by simp [Set.right_mem_uIcc], by simpa using hy⟩)
    have hj2 : IntervalIntegrable (fun y : ℝ ↦ pInt (fun ζ ↦ K ζ (↑w.re + ↑y * I)) (b :: tail))
     volume z.im w.im := ContinuousOn.intervalIntegrable
     (h1.comp (by fun_prop) fun y hy ↦ ⟨by simp [Set.right_mem_uIcc], by simpa using hy⟩)
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_add hj1 hj2]; ring
   simp only [pInt]; rw [hwad, hseg a b hK1, ih hK2]

lemma continuousOn_dslope_prod {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ}
 (hg : DOn g U) :
 ContinuousOn (fun p : ℂ × ℂ ↦ dslope g p.2 p.1) (U ×ˢ U) := by
 have h1 : ContinuousOn (deriv g) U := (hg.analyticOnNhd hU).deriv.continuousOn; rintro ⟨z₀, w₀⟩ ⟨hz₀, hw₀⟩
 by_cases hzw : z₀ = w₀
 · subst hzw; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
   have h4 : ∀ p ∈ ball z₀ r ×ˢ ball z₀ r, dslope g p.2 p.1 = ∫ t in (0 : ℝ)..1, deriv g (p.2 + (t : ℂ) * (p.1 - p.2)) := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    by_cases h : z = w
    · subst h; simp [dslope_same]
    · rw [dslope_of_ne _ h, slope_def_field]
      have h5 : ∀ t ∈ uIcc (0 : ℝ) 1,
       HasDerivAt (fun s : ℝ ↦ g (w + (s : ℂ) * (z - w)))
        (deriv g (w + (t : ℂ) * (z - w)) * (z - w)) t := by
       intro t ht; rw [Set.uIcc_of_le zle1] at ht; have hmem : w + (t : ℂ) * (z - w) ∈ ball z₀ r := segTrace_subset_ball hw hz ⟨t, ht, rfl⟩
       have hg' : HasDerivAt g (deriv g (w + (t : ℂ) * (z - w))) (w + (t : ℂ) * (z - w)) := (hg.differentiableAt (hU.mem_nhds (hball hmem))).hasDerivAt
       have hlin : HasDerivAt (fun s : ℝ ↦ w + (s : ℂ) * (z - w)) (z - w) t := by simpa using ((ofRealCLM.hasDerivAt (x := t)).mul_const (z - w)).const_add w
       exact hg'.comp t hlin
      have hint : IntervalIntegrable
       (fun t : ℝ ↦ deriv g (w + (t : ℂ) * (z - w)) * (z - w)) volume 0 1 := by
       refine (ContinuousOn.intervalIntegrable ?_).mul_const (z - w)
       rw [Set.uIcc_of_le zle1]; exact h1.comp (by fun_prop) fun t ht ↦ hball (segTrace_subset_ball hw hz ⟨t, ht, rfl⟩)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt h5 hint; simp only [ofReal_one, one_mul, add_sub_cancel, ofReal_zero, zero_mul, add_zero] at hftc
      rw [intervalIntegral.integral_mul_const] at hftc; exact (eq_div_of_mul_eq (sub_ne_zero.mpr h) hftc).symm
   have h2 : ContinuousOn
    (fun p : ℂ × ℂ ↦ ∫ t in (0 : ℝ)..1, deriv g (p.2 + (t : ℂ) * (p.1 - p.2)))
    (closedBall z₀ (r / 2) ×ˢ closedBall z₀ (r / 2)) := by
    refine continuousOn_intervalIntegral_param
     ((isCompact_closedBall z₀ (r / 2)).prod (isCompact_closedBall z₀ (r / 2))) ?_
    refine h1.comp (f := fun p : (ℂ × ℂ) × ℝ ↦ p.1.2 + (p.2 : ℂ) * (p.1.1 - p.1.2)) (by fun_prop) ?_
    rintro ⟨⟨z, w⟩, t⟩ ⟨⟨hz, hw⟩, ht⟩; rw [Set.uIcc_of_le zle1] at ht
    exact hball (segTrace_subset_ball
     (csb (by linarith) hw) (csb (by linarith) hz) ⟨t, ht, rfl⟩)
   have hnhds : closedBall z₀ (r / 2) ×ˢ closedBall z₀ (r / 2) ∈ 𝓝 (z₀, z₀) :=
    prod_mem_nhds (closedBall_mem_nhds z₀ (half_pos hr))
     (closedBall_mem_nhds z₀ (half_pos hr))
   have hcont_at : ContinuousAt
    (fun p : ℂ × ℂ ↦ ∫ t in (0 : ℝ)..1, deriv g (p.2 + (t : ℂ) * (p.1 - p.2))) (z₀, z₀) :=
    h2.continuousAt hnhds
   have hev : (fun p : ℂ × ℂ ↦ dslope g p.2 p.1) =ᶠ[𝓝 (z₀, z₀)]
    (fun p : ℂ × ℂ ↦ ∫ t in (0 : ℝ)..1, deriv g (p.2 + (t : ℂ) * (p.1 - p.2))) := by
    filter_upwards [prod_mem_nhds (ball_mem_nhds z₀ hr) (ball_mem_nhds z₀ hr)] with p hp
    exact h4 p hp
   exact (hcont_at.congr hev.symm).continuousWithinAt
 · have h3 : IsOpen {p : ℂ × ℂ | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
   have hev : (fun p : ℂ × ℂ ↦ dslope g p.2 p.1) =ᶠ[𝓝 (z₀, w₀)]
    (fun p : ℂ × ℂ ↦ (g p.1 - g p.2) / (p.1 - p.2)) := by
    filter_upwards [h3.mem_nhds hzw] with p hp
    rw [dslope_of_ne _ hp, slope_def_field]
   have hg1 : ContinuousAt (fun p : ℂ × ℂ ↦ g p.1) (z₀, w₀) := (hg.continuousOn.continuousAt (hU.mem_nhds hz₀)).comp continuous_fst.continuousAt
   have hg2 : ContinuousAt (fun p : ℂ × ℂ ↦ g p.2) (z₀, w₀) := (hg.continuousOn.continuousAt (hU.mem_nhds hw₀)).comp continuous_snd.continuousAt
   have hq : ContinuousAt (fun p : ℂ × ℂ ↦ (g p.1 - g p.2) / (p.1 - p.2)) (z₀, w₀) :=
    (hg1.sub hg2).div (continuous_fst.continuousAt.sub continuous_snd.continuousAt)
     (sub_ne_zero.mpr hzw)
   exact (hq.congr hev.symm).continuousWithinAt

/-- **Dixon's Homological Cauchy Theorem**: If `U` is open with `Uᶜ` connected and unbounded, `g` is holomorphic on `U`, and `l` is a closed polyline in `U`, then `pInt g l = 0`. - -/
theorem dixon_cauchy_theorem {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected Uᶜ)
 (hUub : ¬Bornology.IsBounded Uᶜ) {g : ℂ → ℂ} (hg : DOn g U)
 {l : List ℂ} (hl : l ≠ []) (hclosed : l.head hl = l.getLast hl) (hlU : pTr l ⊆ U) :
 pInt g l = 0 := by
 classical
 have h16 : ∀ w ∈ Uᶜ, winding l w = 0 := winding_eq_zero_on_compl hUc hUub hl hclosed hlU; let Ω : Set ℂ := {w : ℂ | w ∉ pTr l ∧ winding l w = 0}
 have hΩ_open : IsOpen Ω := by
  have hopen1 : IsOpen (pTr l)ᶜ := (isCompact_polyTrace l).isClosed.isOpen_compl; have hcont1 : ContinuousOn (fun w ↦ ‖winding l w‖) (pTr l)ᶜ := continuous_norm.comp_continuousOn (continuousOn_winding l)
  have heq : Ω = {w : ℂ | w ∈ (pTr l)ᶜ ∧ ‖winding l w‖ < 1 / 2} := by
   ext w
   simp only [Ω, mem_ofPred_eq, mem_compl_iff]; constructor
   · rintro ⟨hw, h0⟩; exact ⟨hw, by rw [h0, norm_zero]; norm_num⟩
   · rintro ⟨hw, hlt⟩; refine ⟨hw, ?_⟩; obtain ⟨n, hn⟩ := exists_int_winding hl hclosed hw; rw [hn, Complex.norm_intCast] at hlt
     have hn0 : n = 0 := by
      have h1 : |n| < 1 := by exact_mod_cast (by linarith : |(n : ℝ)| < 1)
      rcases abs_lt.mp h1 with ⟨ha, hb⟩; omega
     rw [hn, hn0, Int.cast_zero]
  rw [heq]; exact hcont1.isOpen_inter_preimage hopen1 isOpen_Iio
 have h7 : ∀ z w : ℂ, Rectangle w z = Rectangle z w := fun z w ↦ by
  ext u; simp [Rectangle, Set.uIcc_comm]
 let h : ℂ → ℂ := fun w ↦
  if w ∈ U then pInt (fun z ↦ dslope g w z) l
  else pInt (fun z ↦ g z / (z - w)) l
 have hh_U : ∀ w ∈ U, h w = pInt (fun z ↦ dslope g w z) l := fun w hw ↦ if_pos hw
 have hh_Ω : ∀ w ∈ Ω, h w = pInt (fun z ↦ g z / (z - w)) l := by
  intro w hw
  by_cases hwU : w ∈ U
  · rw [hh_U w hwU]
    have hcongr : EqOn (fun z ↦ dslope g w z) (fun z ↦ g z / (z - w) - g w * (z - w)⁻¹) (pTr l) := by intro z hz; have hne : z ≠ w := fun heq ↦ hw.1 (heq ▸ hz); dsimp only; rw [dslope_of_ne _ hne, slope_def_field]; ring
    have h8 : ContinuousOn (fun z ↦ (z - w)⁻¹) (pTr l) :=
     ContinuousOn.inv₀ (by fun_prop) fun z hz h0 ↦ hw.1 (sez.mp h0 ▸ hz)
    have h15 : ContinuousOn (fun z ↦ g z / (z - w)) (pTr l) :=
     (hg.continuousOn.mono hlU).div (by fun_prop) fun z hz h0 ↦ hw.1 (sez.mp h0 ▸ hz)
    have h14 : ContinuousOn (fun z ↦ g w * (z - w)⁻¹) (pTr l) := cOnC.mul h8; rw [polyIntegral_congr hcongr, polyIntegral_sub h15 h14, polyIntegral_const_mul]
    have hzero : pInt (fun z ↦ (z - w)⁻¹) l = 0 := by
     have h2pi_ne : (2 * π * I : ℂ) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast Real.two_pi_pos.ne') I_ne_zero
     have h := hw.2; rw [winding] at h; exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero h2pi_ne)
    rw [hzero, mul_zero, sub_zero]
  · exact if_neg hwU
 have h4 : ∀ {V : Set ℂ} {K : ℂ → ℂ → ℂ} {f_h : ℂ → ℂ},
  ContinuousOn (fun p : ℂ × ℂ ↦ K p.1 p.2) (pTr l ×ˢ V) →
  (∀ w ∈ V, f_h w = pInt (fun ζ ↦ K ζ w) l) →
  (∀ ζ ∈ pTr l, DOn (fun u ↦ K ζ u) V) →
  IsConservativeOn f_h V := by
  intro V K f_h h3 hf_eq hK_diff z w hrect
  have hrect' : Rectangle w z ⊆ V := by rwa [h7]
  have heq1 : wedgeIntegral z w f_h = wedgeIntegral z w (fun u ↦ pInt (fun ζ ↦ K ζ u) l) := by
   simp only [wedgeIntegral]; congr 1
   · refine intervalIntegral.integral_congr fun x hx ↦
      hf_eq _ (hrect ⟨by simpa using hx, by simp [Set.left_mem_uIcc]⟩)
   · congr 1
     refine intervalIntegral.integral_congr fun y hy ↦
      hf_eq _ (hrect ⟨by simp [Set.right_mem_uIcc], by simpa using hy⟩)
  have heq2 : wedgeIntegral w z f_h = wedgeIntegral w z (fun u ↦ pInt (fun ζ ↦ K ζ u) l) := by
   simp only [wedgeIntegral]; congr 1
   · refine intervalIntegral.integral_congr fun x hx ↦
      hf_eq _ (hrect' ⟨by simpa using hx, by simp [Set.left_mem_uIcc]⟩)
   · congr 1
     refine intervalIntegral.integral_congr fun y hy ↦
      hf_eq _ (hrect' ⟨by simp [Set.right_mem_uIcc], by simpa using hy⟩)
  rw [← add_eq_zero_iff_eq_neg, heq1, heq2, wedgeIntegral_polyIntegral_swap (h3.mono (prod_mono Subset.rfl hrect)), wedgeIntegral_polyIntegral_swap (h3.mono (prod_mono Subset.rfl hrect'))]
  have h0 : ∀ ζ ∈ pTr l,
   wedgeIntegral z w (fun u ↦ K ζ u) + wedgeIntegral w z (fun u ↦ K ζ u) = 0 :=
   fun ζ hζ ↦ add_eq_zero_iff_eq_neg.mpr ((hK_diff ζ hζ).isConservativeOn z w hrect)
  have h10 : ∀ a b : ℂ, Rectangle a b ⊆ V → ContinuousOn (fun ζ ↦ wedgeIntegral a b (fun u ↦ K ζ u)) (pTr l) := by
   intro a b hab; have hKab := h3.mono (prod_mono Subset.rfl hab)
   refine (continuousOn_intervalIntegral_param (isCompact_polyTrace l) ?_).add
    (cOnC.mul (continuousOn_intervalIntegral_param (isCompact_polyTrace l) ?_))
   · refine hKab.comp
      ((by fun_prop : Continuous fun p : ℂ × ℝ ↦ (p.1, ↑p.2 + ↑a.im * I)).continuousOn) ?_
     rintro ⟨ζ, x⟩ ⟨hζ, hx⟩; exact ⟨hζ, ⟨by simpa using hx, by simp [Set.left_mem_uIcc]⟩⟩
   · refine hKab.comp
      ((by fun_prop : Continuous fun p : ℂ × ℝ ↦ (p.1, ↑b.re + ↑p.2 * I)).continuousOn) ?_
     rintro ⟨ζ, y⟩ ⟨hζ, hy⟩; exact ⟨hζ, ⟨by simp [Set.right_mem_uIcc], by simpa using hy⟩⟩
  rw [← polyIntegral_add (h10 z w hrect) (h10 w z hrect'), polyIntegral_congr (g := fun _ ↦ 0) h0, polyIntegral_zero]
 have h9 : DOn h U := by
  have h3 : ContinuousOn (fun p : ℂ × ℂ ↦ dslope g p.2 p.1) (pTr l ×ˢ U) := (continuousOn_dslope_prod hU hg).mono (prod_mono hlU Subset.rfl)
  have hcont : ContinuousOn h U := (continuousOn_polyIntegral_param hU h3).congr hh_U
  have h13 : IsConservativeOn h U := h4 h3 hh_U fun ζ hζ ↦ by
   have hsymm : (fun u ↦ dslope g u ζ) = dslope g ζ := by
    ext u
    by_cases heq : u = ζ
    · subst heq; simp [dslope_same]
    · rw [dslope_of_ne _ heq, dslope_of_ne _ (Ne.symm heq), slope_def_field, slope_def_field]
      have h1 : g ζ - g u = -(g u - g ζ) := by ring
      have h2 : ζ - u = -(u - ζ) := by ring
      rw [h1, h2, neg_div_neg_eq]
   rw [hsymm]; exact (Complex.differentiableOn_dslope (hU.mem_nhds (hlU hζ))).mpr hg
  exact (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).mp ⟨h13, hcont⟩
 have hh_diff_Ω : DOn h Ω := by
  have h3 : ContinuousOn (fun p : ℂ × ℂ ↦ g p.1 / (p.1 - p.2)) (pTr l ×ˢ Ω) := by
   refine ((hg.continuousOn.mono hlU).comp continuous_fst.continuousOn (fun p hp ↦ hp.1)).div
    (by fun_prop) ?_
   rintro ⟨z, w⟩ ⟨hz, hw⟩ h0; exact hw.1 (sez.mp h0 ▸ hz)
  have hcont : ContinuousOn h Ω := (continuousOn_polyIntegral_param hΩ_open h3).congr hh_Ω
  have h13 : IsConservativeOn h Ω := h4 h3 hh_Ω fun ζ hζ ↦
   (dOnC _).div ((dOnC _).sub dOnI)
    fun u hu h0 ↦ hu.1 (sez.mp h0 ▸ hζ)
  exact (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hΩ_open).mp ⟨h13, hcont⟩
 have h5 : Differentiable ℂ h := by
  intro w
  by_cases hwU : w ∈ U
  · exact h9.differentiableAt (hU.mem_nhds hwU)
  · exact hh_diff_Ω.differentiableAt (hΩ_open.mem_nhds ⟨fun hmem ↦ hwU (hlU hmem), h16 w hwU⟩)
 obtain ⟨R₀, hR₀_pos, hR₀⟩ := winding_eq_zero_of_large hl hclosed; obtain ⟨M_tr, hM_tr⟩ := (isCompact_polyTrace l).isBounded.subset_closedBall (0 : ℂ)
 obtain ⟨M_g, hM_g⟩ : ∃ M_g ≥ 0, ∀ z ∈ pTr l, ‖g z‖ ≤ M_g := by
  by_cases hne : (pTr l).Nonempty
  · obtain ⟨z₀, hz₀, hmax⟩ := (isCompact_polyTrace l).exists_isMaxOn hne
     (continuous_norm.comp_continuousOn (hg.continuousOn.mono hlU))
    exact ⟨‖g z₀‖, nnn _, fun z hz ↦ hmax hz⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne; exact ⟨0, le_rfl, fun z hz ↦ by simp [hne] at hz⟩
 let R₁ : ℝ := max R₀ (max M_tr 0 + 1)
 have h6 : ∀ w : ℂ, R₁ ≤ ‖w‖ → ‖h w‖ ≤ pLen l * (M_g / (‖w‖ - max M_tr 0)) := by
  intro w hw; have hwR₀ : R₀ ≤ ‖w‖ := le_trans (lml _ _) hw; have hwΩ : w ∈ Ω := hR₀ w hwR₀; rw [hh_Ω w hwΩ]
  have hden_pos : 0 < ‖w‖ - max M_tr 0 := by linarith [lmr R₀ (max M_tr 0 + 1)]
  refine norm_polyIntegral_le fun z hz ↦ ?_
  have hzM : ‖z‖ ≤ max M_tr 0 := le_trans (mcb0.mp (hM_tr hz)) (lml _ _)
  have hzw : ‖w‖ - max M_tr 0 ≤ ‖z - w‖ := by have htri := norm_sub_norm_le w z; rw [norm_sub_rev]; linarith
  rw [norm_div]; exact div_le_div₀ hM_g.1 (hM_g.2 z hz) hden_pos hzw
 have h17 : Bornology.IsBounded (Set.range h) := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℂ) R₁).image h5.continuous).isBounded.subset_closedBall (0 : ℂ); refine isBounded_closedBall (x := (0 : ℂ)) (r := max C (pLen l * M_g)) |>.subset ?_
  rintro _ ⟨w, rfl⟩; rw [mcb0]
  by_cases hw : ‖w‖ ≤ R₁
  · exact le_trans (mcb0.mp (hC ⟨w, mcb0.mpr hw, rfl⟩))
     (lml _ _)
  · have hw1 : R₁ ≤ ‖w‖ := le_of_not_ge hw
    have h19 : 1 ≤ ‖w‖ - max M_tr 0 := by linarith [lmr R₀ (max M_tr 0 + 1)]
    have hle : ‖h w‖ ≤ pLen l * M_g := by
     calc ‖h w‖ ≤ pLen l * (M_g / (‖w‖ - max M_tr 0)) := h6 w hw1
       _ ≤ pLen l * (M_g / 1) :=
           mll (div_le_div_of_nonneg_left hM_g.1 zlt1 h19)
             (polyLength_nonneg l)
       _ = pLen l * M_g := by rw [div_one]
    exact le_trans hle (lmr _ _)
 have h12 : ∀ w : ℂ, h w = 0 := by
  intro w; have hconst : ∀ u : ℂ, h u = h w := fun u ↦ h5.apply_eq_apply_of_bounded h17 u w; by_contra hne
  have hpos : 0 < ‖h w‖ := norm_pos_iff.mpr hne; let R₂ : ℝ := max R₁ (max M_tr 0 + pLen l * M_g / ‖h w‖ + 1); have hR₂_ge : R₁ ≤ R₂ := lml _ _
  have hR₂_norm : ‖(R₂ : ℂ)‖ = R₂ := by rw [nR, aop (by linarith [lml R₀ (max M_tr 0 + 1)])]
  have hbd := h6 (R₂ : ℂ) (by rw [hR₂_norm]; exact hR₂_ge); rw [hconst (R₂ : ℂ), hR₂_norm] at hbd
  have hden_pos : 0 < R₂ - max M_tr 0 := by linarith [lmr R₀ (max M_tr 0 + 1)]
  have hgt : pLen l * M_g / ‖h w‖ < R₂ - max M_tr 0 := by linarith [lmr R₁ (max M_tr 0 + pLen l * M_g / ‖h w‖ + 1)]
  have hlt : pLen l * (M_g / (R₂ - max M_tr 0)) < ‖h w‖ := by
   rw [← mul_div_assoc, div_lt_iff₀ hden_pos]
   have h1 : pLen l * M_g < (R₂ - max M_tr 0) * ‖h w‖ := by rwa [div_lt_iff₀ hpos] at hgt
   linarith
  linarith
 by_contra hne
 have hpos : 0 < ‖pInt g l‖ := norm_pos_iff.mpr hne; let R₃ : ℝ := max R₁ (max M_tr 0 + pLen l * (M_g * max M_tr 0) / ‖pInt g l‖ + 1); have hR₃_ge : R₁ ≤ R₃ := lml _ _
 have hR₃_norm : ‖(R₃ : ℂ)‖ = R₃ := by rw [nR, aop (by linarith [lml R₀ (max M_tr 0 + 1)])]
 have hwΩ : (R₃ : ℂ) ∈ Ω := hR₀ (R₃ : ℂ) (by rw [hR₃_norm]; exact le_trans (lml _ _) hR₃_ge)
 have h18 : (-(R₃ : ℂ)) * h (R₃ : ℂ) = 0 := by rw [h12, mul_zero]
 rw [hh_Ω (R₃ : ℂ) hwΩ, ← polyIntegral_const_mul] at h18
 have h11 : pInt g l = pInt (fun z ↦ g z - (-(R₃ : ℂ)) * (g z / (z - (R₃ : ℂ)))) l := by
  have hc1 : ContinuousOn g (pTr l) := hg.continuousOn.mono hlU
  have hc2 : ContinuousOn (fun z ↦ (-(R₃ : ℂ)) * (g z / (z - (R₃ : ℂ)))) (pTr l) :=
   cOnC.mul (hc1.div (by fun_prop) fun z hz h0 ↦ hwΩ.1 (sez.mp h0 ▸ hz))
  rw [polyIntegral_sub hc1 hc2, h18, sub_zero]
 have hden_pos : 0 < R₃ - max M_tr 0 := by linarith [lmr R₀ (max M_tr 0 + 1)]
 have hbound : ‖pInt g l‖ ≤ pLen l * (M_g * max M_tr 0 / (R₃ - max M_tr 0)) := by
  rw [h11]; refine norm_polyIntegral_le fun z hz ↦ ?_; have hzne : z - (R₃ : ℂ) ≠ 0 := fun h0 ↦ hwΩ.1 (sez.mp h0 ▸ hz)
  have hsimp : g z - (-(R₃ : ℂ)) * (g z / (z - (R₃ : ℂ))) = g z * z / (z - (R₃ : ℂ)) := by field_simp [hzne]; ring
  rw [hsimp, norm_div, norm_mul]; have hzM : ‖z‖ ≤ max M_tr 0 := le_trans (mcb0.mp (hM_tr hz)) (lml _ _)
  have hzw : R₃ - max M_tr 0 ≤ ‖z - (R₃ : ℂ)‖ := by have htri := norm_sub_norm_le (R₃ : ℂ) z; rw [hR₃_norm] at htri; rw [norm_sub_rev]; linarith
  refine div_le_div₀ (mul_nonneg hM_g.1 (lmr M_tr 0))
   (mul_le_mul (hM_g.2 z hz) hzM (nnn _) hM_g.1) hden_pos hzw
 have hgt : pLen l * (M_g * max M_tr 0) / ‖pInt g l‖ < R₃ - max M_tr 0 := by linarith [lmr R₁ (max M_tr 0 + pLen l * (M_g * max M_tr 0) / ‖pInt g l‖ + 1)]
 have hlt : pLen l * (M_g * max M_tr 0 / (R₃ - max M_tr 0)) < ‖pInt g l‖ := by
  rw [← mul_div_assoc, div_lt_iff₀ hden_pos]
  have h1 : pLen l * (M_g * max M_tr 0) < (R₃ - max M_tr 0) * ‖pInt g l‖ := by rwa [div_lt_iff₀ hpos] at hgt
  linarith
 linarith

theorem exists_primitive_of_compl_connected_unbounded {U : Set ℂ} (hU : IsOpen U)
 (hUconn : IsConnected U) (hUc : IsConnected Uᶜ) (hUub : ¬Bornology.IsBounded Uᶜ)
 {g : ℂ → ℂ} (hg : DOn g U) :
 ∃ G : ℂ → ℂ, DOn G U ∧ ∀ z ∈ U, deriv G z = g z := by
 classical
 obtain ⟨z₀, hz₀⟩ := hUconn.nonempty; let R : Set ℂ := {z ∈ U | ∃ l : List ℂ, ∃ hl : l ≠ [], l.head hl = z₀ ∧ l.getLast hl = z ∧ pTr l ⊆ U}
 have hR_open : IsOpen R := by
  rw [Metric.isOpen_iff]; rintro z ⟨hzU, l, hl, hhead, hlast, hlU⟩; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hzU; refine ⟨r, hr, fun w hw ↦ ⟨hball hw, ?_⟩⟩
  obtain ⟨l', hl'⟩ : ∃ l', l = l' ++ [z] := by
   refine ⟨l.dropLast, ?_⟩
   rw [← hlast]; exact (List.dropLast_append_getLast hl).symm
  let lw : List ℂ := l' ++ z :: [w]
  have hlw : lw ≠ [] := by simp [lw]
  have h14 : lw.head hlw = z₀ := by
   cases l' with
   | nil => simp [lw] at *; simpa [hl'] using hhead
   | cons a rest => simp [lw] at *; simpa [hl'] using hhead
  have h13 : lw.getLast hlw = w := by simp [lw]
  have h10 : pTr lw ⊆ U := by rw [polyTrace_append_cons, ← hl']; refine union_subset hlU ?_; simp only [pTr, union_empty]; exact (segTrace_subset_ball (mbs hr) hw).trans hball
  exact ⟨lw, hlw, h14, h13, h10⟩
 have h15 : IsOpen (U \ R) := by
  rw [Metric.isOpen_iff]; rintro z ⟨hzU, hzR⟩; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hzU; refine ⟨r, hr, fun w hw ↦ ⟨hball hw, fun hwR ↦ hzR ?_⟩⟩; obtain ⟨_, l, hl, hhead, hlast, hlU⟩ := hwR
  obtain ⟨l', hl'⟩ : ∃ l', l = l' ++ [w] := by
   refine ⟨l.dropLast, ?_⟩
   rw [← hlast]; exact (List.dropLast_append_getLast hl).symm
  let lz : List ℂ := l' ++ w :: [z]
  have hlz : lz ≠ [] := by simp [lz]
  have h12 : lz.head hlz = z₀ := by
   cases l' with
   | nil => simp [lz] at *; simpa [hl'] using hhead
   | cons a rest => simp [lz] at *; simpa [hl'] using hhead
  have h11 : lz.getLast hlz = z := by simp [lz]
  have h9 : pTr lz ⊆ U := by rw [polyTrace_append_cons, ← hl']; refine union_subset hlU ?_; simp only [pTr, union_empty]; exact (segTrace_subset_ball hw (mbs hr)).trans hball
  exact ⟨hzU, lz, hlz, h12, h11, h9⟩
 have hz₀R : z₀ ∈ R := ⟨hz₀, [z₀], List.cons_ne_nil _ _, rfl, rfl, by simp [pTr]⟩
 have h3 : U ⊆ R := by
  intro z hz; by_contra hzR
  have hne := hUconn.isPreconnected R (U \ R) hR_open h15
   (fun w hw ↦ by by_cases h : w ∈ R; exact Or.inl h; exact Or.inr ⟨hw, h⟩)
   ⟨z₀, hz₀, hz₀R⟩ ⟨z, hz, hz, hzR⟩
  obtain ⟨w, _, hwR, _, hwnR⟩ := hne; exact hwnR hwR
 have h16 : ∀ {z : ℂ} {l₁ l₂ : List ℂ} (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ []),
  l₁.head hl₁ = z₀ → l₁.getLast hl₁ = z → pTr l₁ ⊆ U →
  l₂.head hl₂ = z₀ → l₂.getLast hl₂ = z → pTr l₂ ⊆ U →
  pInt g l₁ = pInt g l₂ := by
  intro z l₁ l₂ hl₁ hl₂ hh₁ ht₁ hU₁ hh₂ ht₂ hU₂; obtain ⟨l₁', hl₁'⟩ : ∃ l₁', l₁ = l₁' ++ [z] := ⟨l₁.dropLast, by rw [← ht₁]; exact (List.dropLast_append_getLast hl₁).symm⟩
  obtain ⟨l₂', hl₂'⟩ : ∃ l₂', l₂.reverse = z :: l₂' := by
   have hne : l₂.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hl₂; refine ⟨l₂.reverse.tail, ?_⟩
   have hh : l₂.reverse.head hne = z := by rw [List.head_reverse]; exact ht₂
   rw [← hh]; exact (List.cons_head_tail hne).symm
  let loop : List ℂ := l₁' ++ z :: l₂'
  have h2 : loop ≠ [] := by simp [loop]
  have h7 : loop.head h2 = z₀ := by
   cases l₁' with
   | nil => simp [loop] at *; simpa [hl₁'] using hh₁
   | cons a rest => simp [loop] at *; simpa [hl₁'] using hh₁
  have h6 : loop.getLast h2 = z₀ := by
   have h4 : l₂.reverse.getLast (List.reverse_ne_nil_iff.mpr hl₂) = z₀ := by rw [List.getLast_reverse]; exact hh₂
   cases l₂' with
   | nil =>
    have : l₂.reverse = [z] := hl₂'
    have h17 : z = z₀ := by simpa [this] using h4
    simp [loop, h17]
   | cons a rest =>
    have h1 : (z :: a :: rest).getLast (List.cons_ne_nil _ _) = z₀ := by simpa [hl₂'] using h4
    simpa [loop] using h1
  have h5 : pTr loop ⊆ U := by rw [polyTrace_append_cons, ← hl₁', ← hl₂', polyTrace_reverse]; exact union_subset hU₁ hU₂
  have hzero := dixon_cauchy_theorem hU hUc hUub hg h2 (h7.trans h6.symm) h5; rw [polyIntegral_append_cons, ← hl₁', ← hl₂', polyIntegral_reverse] at hzero; exact sez.mp (by linear_combination hzero)
 let G : ℂ → ℂ := fun z ↦
  if hz : z ∈ U then pInt g (h3 hz).2.choose else 0
 have hG_eq : ∀ {z : ℂ} (l : List ℂ) (hl : l ≠ []),
  l.head hl = z₀ → l.getLast hl = z → pTr l ⊆ U → z ∈ U →
  G z = pInt g l := by
  intro z l hl hh ht hlU hzU; simp only [G, dif_pos hzU]; obtain ⟨hlc, hhc, htc, hUc'⟩ := (h3 hzU).2.choose_spec; exact h16 hlc hl hhc htc hUc' hh ht hlU
 have hG_deriv : ∀ z ∈ U, HasDerivAt G (g z) z := by
  intro z hz; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hz
  obtain ⟨_, l, hl, hh, ht, hlU⟩ := h3 hz; obtain ⟨l', hl'⟩ : ∃ l', l = l' ++ [z] := ⟨l.dropLast, by rw [← ht]; exact (List.dropLast_append_getLast hl).symm⟩
  have hG_diff : ∀ w ∈ ball z r, G w - G z = sInt g z w := by
   intro w hw; let lw : List ℂ := l' ++ z :: [w]
   have hlw : lw ≠ [] := by simp [lw]
   have h19 : lw.head hlw = z₀ := by
    cases l' with
    | nil => simp [lw] at *; simpa [hl'] using hh
    | cons a rest => simp [lw] at *; simpa [hl'] using hh
   have h18 : lw.getLast hlw = w := by simp [lw]
   have h20 : pTr lw ⊆ U := by rw [polyTrace_append_cons, ← hl']; refine union_subset hlU ?_; simp only [pTr, Set.union_empty]; exact (segTrace_subset_ball (mbs hr) hw).trans hball
   rw [hG_eq lw hlw h19 h18 h20 (hball hw), hG_eq l hl hh ht hlU hz, polyIntegral_append_cons, ← hl']; simp [pInt]
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc; have hcont : ContinuousAt g z := hg.continuousOn.continuousAt (hU.mem_nhds hz); obtain ⟨δ, hδ, hδ_bound⟩ := continuousAt_iff.mp hcont c hc
  filter_upwards [ball_mem_nhds z (lt_min hr hδ)] with w hw
  have hw_r : w ∈ ball z r := bsb (min_le_left _ _) hw; have hw_δ : dist w z < δ := lt_of_lt_of_le (mem_ball.mp hw) (min_le_right _ _); rw [hG_diff w hw_r]
  have h8 : (w - z) • g z = sInt (fun _ ↦ g z) z w := by simp [sInt, smul_eq_mul]
  rw [h8, ← segIntegral_sub (hg.continuousOn.mono ((segTrace_subset_ball (mbs hr) hw_r).trans hball)) cOnC]
  have hle : ‖sInt (fun u ↦ g u - g z) z w‖ ≤ ‖w - z‖ * c := by
   refine norm_segIntegral_le fun u hu ↦ ?_
   rcases hu with ⟨t, ⟨ht0, ht1⟩, rfl⟩
   have hdu : dist (z + (t : ℂ) * (w - z)) z < δ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, nR, aonn ht0]
    calc t * ‖w - z‖ ≤ 1 * ‖w - z‖ := mul_le_mul_of_nonneg_right ht1 (nnn _)
      _ = dist w z := by rw [one_mul, dist_eq_norm]
      _ < δ := hw_δ
   rw [← dist_eq_norm]; exact (hδ_bound hdu).le
  simpa [mul_comm] using hle
 exact ⟨G, fun z hz ↦ (hG_deriv z hz).differentiableAt.differentiableWithinAt, fun z hz ↦ (hG_deriv z hz).deriv⟩

theorem exists_holomorphic_log_of_compl_connected_unbounded {U : Set ℂ} (hU : IsOpen U)
 (hUconn : IsConnected U) (hUc : IsConnected Uᶜ) (hUub : ¬Bornology.IsBounded Uᶜ)
 {f : ℂ → ℂ} (hf : DOn f U) (hf0 : ∀ z ∈ U, f z ≠ 0) :
 ∃ L : ℂ → ℂ, DOn L U ∧ ∀ z ∈ U, exp (L z) = f z := by
 have hdf : DOn (deriv f) U := (hf.analyticOnNhd hU).deriv.differentiableOn; have hq : DOn (fun z ↦ deriv f z / f z) U := hdf.div hf hf0
 obtain ⟨G, hG_diff, hG_deriv⟩ := exists_primitive_of_compl_connected_unbounded hU hUconn hUc hUub hq; let φ : ℂ → ℂ := fun z ↦ f z * exp (-G z)
 have hφ_deriv : ∀ z ∈ U, HasDerivAt φ 0 z := by
  intro z hz; have hf' : HasDerivAt f (deriv f z) z := (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hG' : HasDerivAt G (deriv f z / f z) z := by rw [← hG_deriv z hz]; exact (hG_diff.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hexp' := hG'.neg.cexp; refine (hf'.fun_mul hexp').congr_deriv ?_; have hne := hf0 z hz; field_simp [hne]; ring
 obtain ⟨z₀, hz₀⟩ := hUconn.nonempty
 have hφ_const : ∀ z ∈ U, φ z = φ z₀ := by
  have hopen1 : IsOpen {z ∈ U | φ z = φ z₀} := by
   rw [Metric.isOpen_iff]; rintro z ⟨hzU, hzeq⟩; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hzU; refine ⟨r, hr, fun w hw ↦ ⟨hball hw, ?_⟩⟩
   have hconst := Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) (convex_ball z r)
    (fun u hu ↦ (hφ_deriv u (hball hu)).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ by
     have h := (hφ_deriv u (hball hu)).hasFDerivAt.hasFDerivWithinAt (s := ball z r); rw [h.fderivWithin (iob.uniqueDiffOn u hu)]
     ext; simp)
    (mbs hr) hw
   rw [← hconst, hzeq]
  have hφ_cont : ContinuousOn φ U := fun z hz ↦ (hφ_deriv z hz).differentiableAt.continuousAt.continuousWithinAt; have h3 : IsOpen {z ∈ U | φ z ≠ φ z₀} := hφ_cont.isOpen_inter_preimage hU isOpen_ne
  intro z hz; by_contra hne
  have hcap := hUconn.isPreconnected _ _ hopen1 h3
   (fun w hw ↦ by by_cases h : φ w = φ z₀; exact Or.inl ⟨hw, h⟩; exact Or.inr ⟨hw, h⟩)
   ⟨z₀, hz₀, hz₀, rfl⟩ ⟨z, hz, hz, hne⟩
  obtain ⟨w, _, ⟨_, h1⟩, ⟨_, h2⟩⟩ := hcap; exact h2 h1
 have hφ0_ne : φ z₀ ≠ 0 := mul_ne_zero (hf0 z₀ hz₀) (exp_ne_zero _); refine ⟨fun z ↦ G z + log (φ z₀), hG_diff.add (dOnC _), fun z hz ↦ ?_⟩; rw [exp_add, exp_log hφ0_ne]; have h := hφ_const z hz; dsimp only [φ] at h
 calc exp (G z) * (f z₀ * exp (-G z₀))
     = exp (G z) * (f z * exp (-G z)) := by rw [← h]
   _ = f z * (exp (G z) * exp (-G z)) := by ring
   _ = f z := by rw [← exp_add, add_neg_cancel, exp_zero, mul_one]

theorem exists_holomorphic_sqrt_of_compl_connected_unbounded {U : Set ℂ} (hU : IsOpen U)
 (hUconn : IsConnected U) (hUc : IsConnected Uᶜ) (hUub : ¬Bornology.IsBounded Uᶜ)
 {f : ℂ → ℂ} (hf : DOn f U) (hf0 : ∀ z ∈ U, f z ≠ 0) :
 ∃ s : ℂ → ℂ, DOn s U ∧ ∀ z ∈ U, s z ^ 2 = f z := by
 obtain ⟨L, hL_diff, hL_eq⟩ := exists_holomorphic_log_of_compl_connected_unbounded hU hUconn hUc hUub hf hf0; refine ⟨fun z ↦ exp (L z / 2), (hL_diff.div_const 2).cexp, fun z hz ↦ ?_⟩
 rw [sq, ← exp_add, add_halves, hL_eq z hz]

lemma isSimplyConnected_univ_complex : IsSimplyConnected (Set.univ : Set ℂ) := (Homeomorph.Set.univ ℂ).toHomotopyEquiv.simplyConnectedSpace

/-- **Borsuk's Separation Theorem**: If `f : ℂ → ℂ` is continuous and injective on the closed unit disk `closedBall 0 1`, then the complement `(f '' closedBall 0 1)ᶜ` is connected! - -/
theorem borsuk_compl_connected {f : ℂ → ℂ} (hf_cont : ContinuousOn f (closedBall 0 1))
 (hf_inj : InjOn f (closedBall 0 1)) :
 IsConnected (f '' closedBall (0 : ℂ) 1)ᶜ := by
 classical
 set K : Set ℂ := f '' closedBall (0 : ℂ) 1
 have h13 : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hf_cont; have hK_closed : IsClosed K := h13.isClosed
 obtain ⟨R, hR_sub⟩ := h13.isBounded.subset_closedBall (0 : ℂ); let R1 : ℝ := max R 0 + 1
 have h12 : 0 < R1 := by positivity
 have h22 : K ⊆ ball (0 : ℂ) R1 := fun w hw ↦ by
  rw [mb0]; have := mcb0.mp (hR_sub hw); linarith [lml R 0]
 have h3 : {w : ℂ | R1 ≤ ‖w‖} ⊆ Kᶜ := fun w hw hK ↦ by
  have hw' : R1 ≤ ‖w‖ := hw; have := mb0.mp (h22 hK); linarith
 have h4 : Kᶜ.Nonempty := ⟨(R1 : ℂ), h3 (by
  simp only [mem_ofPred_eq, nR, aop h12]; rfl)⟩
 refine ⟨h4, ?_⟩
 intro U V hUo hVo hcover hneU hneV; by_contra hdisj; rw [Set.not_nonempty_iff_eq_empty] at hdisj
 have h11 : IsPreconnected {w : ℂ | R1 ≤ ‖w‖} := by
  have himg : {w : ℂ | R1 ≤ ‖w‖} = (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * exp ((p.2 : ℂ) * I)) '' (Ici R1 ×ˢ Set.univ) := by
   ext w
   simp only [mem_ofPred_eq, mem_image, mem_prod, Set.mem_Ici, Set.mem_univ, and_true]; constructor
   · intro hw; exact ⟨(‖w‖, w.arg), hw, Complex.norm_mul_exp_arg_mul_I w⟩
   · rintro ⟨⟨r, θ⟩, hr, rfl⟩; rw [norm_mul, nR, aop (lt_of_lt_of_le h12 hr), neom, mul_one]; exact hr
  rw [himg]; exact ((convex_Ici R1).isPreconnected.prod isPreconnected_univ).image _ (by fun_prop)
 wlog hout_V : {w : ℂ | R1 ≤ ‖w‖} ⊆ V generalizing U V
 · have h24 : {w : ℂ | R1 ≤ ‖w‖} ⊆ U := by
    have hdisj' : {w : ℂ | R1 ≤ ‖w‖} ∩ (U ∩ V) = ∅ := subset_eq_empty (Set.inter_subset_inter_left _ h3) hdisj
    by_contra hnotU
    rw [Set.not_subset] at hout_V hnotU; obtain ⟨w₁, hw₁, hw₁V⟩ := hout_V; obtain ⟨w₂, hw₂, hw₂U⟩ := hnotU; have hw₁U : w₁ ∈ U := (hcover (h3 hw₁)).resolve_right hw₁V
    have hw₂V : w₂ ∈ V := (hcover (h3 hw₂)).resolve_left hw₂U; have hcap := h11 U V hUo hVo (h3.trans hcover) ⟨w₁, hw₁, hw₁U⟩ ⟨w₂, hw₂, hw₂V⟩; rw [hdisj'] at hcap; exact hcap.ne_empty rfl
   exact this V U hVo hUo (by rwa [Set.union_comm]) hneV hneU (by rwa [Set.inter_comm V U]) h24
 let W : Set ℂ := Kᶜ ∩ U; have h18 : IsOpen W := hK_closed.isOpen_compl.inter hUo; obtain ⟨w₀, hw₀W⟩ := hneU
 have h19 : W ⊆ ball (0 : ℂ) R1 := by intro w ⟨hwKc, hwU⟩; by_contra hge; rw [mb0, not_lt] at hge; have hwV : w ∈ V := hout_V hge; have hmem : w ∈ Kᶜ ∩ (U ∩ V) := ⟨hwKc, hwU, hwV⟩; rw [hdisj] at hmem; exact hmem
 have h9 : IsClosed (W ∪ K) := by
  rw [← isOpen_compl_iff]
  have heq : (W ∪ K)ᶜ = Kᶜ ∩ V := by
   ext w
   simp only [mem_compl_iff, Set.mem_union, Set.mem_inter_iff, not_or, not_and, W]; constructor
   · rintro ⟨h1, h2⟩; refine ⟨h2, (hcover h2).resolve_left (h1 h2)⟩
   · rintro ⟨hwKc, hwV⟩; refine ⟨fun _ hwU ↦ ?_, hwKc⟩; have : w ∈ Kᶜ ∩ (U ∩ V) := ⟨hwKc, hwU, hwV⟩; rw [hdisj] at this; exact this
  rw [heq]; exact hK_closed.isOpen_compl.inter hVo
 let ret : ℂ → ℂ := fun z ↦ (((max 1 ‖z‖)⁻¹ : ℝ) : ℂ) * z
 have h10 : Continuous ret := by
  refine Continuous.mul ?_ continuous_id
  refine continuous_ofReal.comp (Continuous.inv₀ (continuous_const.max continuous_norm) fun z ↦ ?_)
  linarith [lml (1 : ℝ) ‖z‖]
 have h7 : ∀ z : ℂ, ret z ∈ closedBall (0 : ℂ) 1 := by
  intro z; rw [mcb0]; dsimp only [ret]
  rw [norm_mul, nR, aop (inv_pos.mpr (by linarith [lml (1 : ℝ) ‖z‖])),
   inv_mul_le_iff₀ (by linarith [lml (1 : ℝ) ‖z‖])]
  linarith [lmr (1 : ℝ) ‖z‖]
 have h15 : ∀ z ∈ closedBall (0 : ℂ) 1, ret z = z := by intro z hz; rw [mcb0] at hz; dsimp only [ret]; rw [max_eq_left hz, inv_one, ofReal_one, one_mul]
 have h14 : (0 : ℂ) ∉ (fun z ↦ f (ret z) - w₀) '' Set.univ := by rintro ⟨z, _, h0⟩; have h26 : f (ret z) ∈ K := ⟨ret z, h7 z, rfl⟩; exact hw₀W.1 ((sez.mp h0).symm ▸ h26)
 have h5 : ContinuousOn (fun z ↦ f (ret z) - w₀) Set.univ := (hf_cont.comp h10.continuousOn (fun z _ ↦ h7 z)).sub cOnC
 obtain ⟨ℓ, hℓ_cont, hℓ_eq⟩ := Complex.exists_continuousOn_eqOn_exp_comp
  isSimplyConnected_univ_complex isOpen_univ h5 h14
 let e_bij : closedBall (0 : ℂ) 1 ≃ K :=
  Equiv.ofBijective (fun z : closedBall (0 : ℂ) 1 ↦ ⟨f z.1, ⟨z.1, z.2, rfl⟩⟩)
   ⟨fun a b h ↦ Subtype.ext (hf_inj a.2 b.2 (congr_arg Subtype.val h)), fun ⟨w, z, hz, hfz⟩ ↦ ⟨⟨z, hz⟩, Subtype.ext hfz⟩⟩
 have h16 : Continuous e_bij := Continuous.subtype_mk (hf_cont.comp_continuous continuous_subtype_val fun z ↦ z.2) _
 let e_homeo : closedBall (0 : ℂ) 1 ≃ₜ K :=
  h16.homeoOfEquivCompactToT2 (f := e_bij)
 let L_re_K : C(K, ℝ) := ⟨fun w ↦ (ℓ (e_homeo.symm w).1).re,
  continuous_re.comp ((continuousOn_univ.mp hℓ_cont).comp (continuous_subtype_val.comp e_homeo.symm.continuous))⟩
 let L_im_K : C(K, ℝ) := ⟨fun w ↦ (ℓ (e_homeo.symm w).1).im,
  continuous_im.comp ((continuousOn_univ.mp hℓ_cont).comp (continuous_subtype_val.comp e_homeo.symm.continuous))⟩
 obtain ⟨L_re, hL_re⟩ := L_re_K.exists_restrict_eq hK_closed; obtain ⟨L_im, hL_im⟩ := L_im_K.exists_restrict_eq hK_closed; let L : ℂ → ℂ := fun w ↦ (L_re w : ℂ) + (L_im w : ℂ) * I
 have h21 : Continuous L := by fun_prop
 have h20 : ∀ w ∈ K, exp (L w) = w - w₀ := by
  intro w hw; have h25 : L_re w = (ℓ (e_homeo.symm ⟨w, hw⟩).1).re := congr_arg (fun g : C(K, ℝ) ↦ g ⟨w, hw⟩) hL_re; have h27 : L_im w = (ℓ (e_homeo.symm ⟨w, hw⟩).1).im := congr_arg (fun g : C(K, ℝ) ↦ g ⟨w, hw⟩) hL_im
  have hLw : L w = ℓ (e_homeo.symm ⟨w, hw⟩).1 := by apply Complex.ext <;> simp [L, h25, h27]
  rw [hLw]; have h1 := hℓ_eq (Set.mem_univ (e_homeo.symm ⟨w, hw⟩).1); simp only [Function.comp_apply] at h1; rw [h1, h15 _ (e_homeo.symm ⟨w, hw⟩).2]
  have h2 : f (e_homeo.symm ⟨w, hw⟩).1 = w := congr_arg Subtype.val (e_homeo.apply_symm_apply ⟨w, hw⟩); rw [h2]
 let G : ℂ → ℂ := fun w ↦ if w ∈ W then exp (L w) else w - w₀
 have h30 : EqOn G (fun w ↦ exp (L w)) (W ∪ K) := by
  intro w hw
  by_cases hwW : w ∈ W
  · simp [G, hwW]
  · have hwK : w ∈ K := hw.resolve_left hwW; simp [G, hwW, h20 w hwK]
 have h29 : EqOn G (fun w ↦ w - w₀) Wᶜ := fun w hw ↦ if_neg hw
 have h23 : Continuous G := by
  rw [← continuousOn_univ, show (Set.univ : Set ℂ) = (W ∪ K) ∪ Wᶜ by
   ext w; simp; tauto]
  exact ContinuousOn.union_of_isClosed
   ((continuous_exp.comp h21).continuousOn.congr h30)
   ((continuous_id.sub continuous_const).continuousOn.congr h29)
   h9 h18.isClosed_compl
 have h28 : (0 : ℂ) ∉ G '' Set.univ := by
  rintro ⟨w, _, h0⟩
  by_cases hwW : w ∈ W
  · simp only [G, if_pos hwW] at h0; exact exp_ne_zero _ h0
  · simp only [G, if_neg hwW] at h0; exact hwW (sez.mp h0 ▸ hw₀W)
 obtain ⟨H, hH_cont, hH_eq⟩ := Complex.exists_continuousOn_eqOn_exp_comp
  isSimplyConnected_univ_complex isOpen_univ h23.continuousOn h28
 let R2 : ℝ := R1 + ‖w₀‖ + 1
 have h6 : 0 < R2 := by positivity
 let γ : ℝ → ℂ := fun θ ↦ w₀ + (R2 : ℂ) * exp ((θ : ℂ) * I); let φ : ℝ → ℂ := fun θ ↦ H (γ θ) - (Real.log R2 : ℂ) - (θ : ℂ) * I
 have hφ_cont : Continuous φ := by
  have hH : Continuous H := continuousOn_univ.mp hH_cont
  have hγ : Continuous γ := by fun_prop
  exact ((hH.comp hγ).sub continuous_const).sub (by fun_prop)
 have hφ_exp : ∀ θ : ℝ, exp (φ θ) = 1 := by
  intro θ
  have hγ_out : γ θ ∉ W := by
   intro hmem; have hlt := mb0.mp (h19 hmem)
   have hge : R1 + 1 ≤ ‖γ θ‖ := by have htri := norm_sub_norm_le ((R2 : ℂ) * exp ((θ : ℂ) * I)) (-w₀); rw [sub_neg_eq_add, add_comm, norm_mul, nR, aop h6, neom, mul_one, norm_neg] at htri; linarith
   linarith
  have hHG : exp (H (γ θ)) = (R2 : ℂ) * exp ((θ : ℂ) * I) := by have h1 := hH_eq (Set.mem_univ (γ θ)); simp only [Function.comp_apply, G, if_neg hγ_out, γ, add_sub_cancel_left] at h1; exact h1
  dsimp only [φ]; rw [exp_sub, exp_sub, hHG, ← Complex.ofReal_exp, Real.exp_log h6]
  have hR2c : (R2 : ℂ) ≠ 0 := by exact_mod_cast h6.ne'
  have hexp_ne : exp ((θ : ℂ) * I) ≠ 0 := exp_ne_zero _; field_simp [hR2c, hexp_ne]
 have hφ_int : ∀ θ : ℝ, ∃ n : ℤ, φ θ = (n : ℂ) * (2 * π * I) := fun θ ↦ exp_eq_one_iff.mp (hφ_exp θ)
 have hφ_const : φ (2 * π) = φ 0 := by
  have h8 : ∀ θ : ℝ, φ θ = φ 0 ∨ 2 * π ≤ ‖φ θ - φ 0‖ := by
   intro θ; obtain ⟨n, hn⟩ := hφ_int θ; obtain ⟨n₀, hn₀⟩ := hφ_int 0
   by_cases hnn : n = n₀
   · left; rw [hn, hn₀, hnn]
   · right
     have hsub : φ θ - φ 0 = ((n - n₀ : ℤ) : ℂ) * (2 * π * I) := by rw [hn, hn₀]; push_cast; ring
     rw [hsub, norm_mul, Complex.norm_intCast, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
      nR, aop Real.pi_pos, Complex.norm_I, mul_one]
     have h1 : (1 : ℝ) ≤ |((n - n₀ : ℤ) : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hnn)
     nlinarith [Real.pi_pos]
  by_contra hne
  have h1 : IsOpen {θ : ℝ | ‖φ θ - φ 0‖ < π} := isOpen_Iio.preimage (continuous_norm.comp (hφ_cont.sub continuous_const))
  have h2 : IsOpen {θ : ℝ | π < ‖φ θ - φ 0‖} := isOpen_Ioi.preimage (continuous_norm.comp (hφ_cont.sub continuous_const))
  have hcap := isPreconnected_univ _ _ h1 h2
   (fun θ _ ↦ by
    rcases h8 θ with heq | hge
    · left; simp [heq, Real.pi_pos]
    · right; simp only [mem_ofPred_eq]; linarith [Real.pi_pos])
   ⟨0, Set.mem_univ _, by simp [Real.pi_pos]⟩
   ⟨2 * π, Set.mem_univ _, by
    rcases h8 (2 * π) with heq | hge
    · exact absurd heq hne
    · simp only [mem_ofPred_eq]; linarith [Real.pi_pos]⟩
  obtain ⟨θ, _, hlt, hgt⟩ := hcap; have hlt' : ‖φ θ - φ 0‖ < π := hlt; have hgt' : π < ‖φ θ - φ 0‖ := hgt; linarith
 have hγ_per : γ (2 * π) = γ 0 := by
  simp only [γ, ofReal_zero, zero_mul, exp_zero, mul_one]
  have h1 : ((2 * π : ℝ) : ℂ) * I = 2 * π * I := by push_cast; ring
  rw [h1, Complex.exp_two_pi_mul_I, mul_one]
 have h17 : -(2 * π * I : ℂ) = 0 := by
  have hsub : φ (2 * π) - φ 0 = -(2 * π * I : ℂ) := by dsimp only [φ]; rw [hγ_per]; push_cast; ring
  rw [← hsub, hφ_const, sub_self]
 exact mul_ne_zero (by exact_mod_cast Real.two_pi_pos.ne') I_ne_zero (neg_eq_zero.mp h17)

lemma deriv_ne_zero_of_injOn {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
 (hf : DOn f U) (hinj : InjOn f U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
 deriv f z₀ ≠ 0 := by
 intro hderiv0; have hfan : AnalyticAt ℂ (fun z ↦ f z - f z₀) z₀ := (hf.analyticAt (hU.mem_nhds hz₀)).sub analyticAt_const
 have h3 : ¬∀ᶠ z in 𝓝 z₀, f z - f z₀ = 0 := by
  intro hev; obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hev.and (hU.mem_nhds hz₀))
  have hmem : z₀ + ((r / 2 : ℝ) : ℂ) ∈ ball z₀ r := by rw [mem_ball_iff_norm, add_sub_cancel_left, nR, aop (half_pos hr)]; linarith
  have ⟨hsub0, hz1U⟩ := hball _ hmem; have hEq := hinj hz1U hz₀ (sez.mp hsub0)
  have hne : ((r / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (half_pos hr).ne'
  exact hne (add_left_cancel (show z₀ + ((r / 2 : ℝ) : ℂ) = z₀ + 0 by simpa using hEq))
 obtain ⟨n, g, hg_an, hg0, heq⟩ := (hfan.exists_eventuallyEq_pow_smul_nonzero_iff).mpr h3
 have hn0 : n ≠ 0 := by intro h0; subst h0; have := heq.self_of_nhds; simp at this; exact hg0 this.symm
 have hn1 : n ≠ 1 := by
  intro h1; subst h1
  have hdg : HasDerivAt (fun z ↦ (z - z₀) ^ 1 • g z) (g z₀) z₀ := by
   have hsub : HasDerivAt (fun z ↦ z - z₀) 1 z₀ := (hasDerivAt_id z₀).sub_const z₀; have hmul := hsub.fun_mul hg_an.differentiableAt.hasDerivAt
   have hfun : (fun z : ℂ ↦ (z - z₀) ^ 1 • g z) = fun z ↦ (z - z₀) * g z := by ext z; simp [smul_eq_mul]
   rw [hfun]; exact hmul.congr_deriv (by simp)
  have hdf0 : HasDerivAt (fun z ↦ f z - f z₀) 0 z₀ := by simpa [hderiv0] using (hf.differentiableAt (hU.mem_nhds hz₀)).hasDerivAt.sub_const (f z₀)
  have h4 := hdf0.unique (hdg.congr_of_eventuallyEq heq); exact hg0 h4.symm
 have hn2 : 2 ≤ n := by omega
 have hg_cont : ContinuousAt g z₀ := hg_an.continuousAt
 have h8 : ∀ᶠ z in 𝓝 z₀, ‖g z / g z₀ - 1‖ < 1 / 2 := by
  have h1 : ContinuousAt (fun z ↦ ‖g z / g z₀ - 1‖) z₀ := continuous_norm.continuousAt.comp ((hg_cont.div_const (g z₀)).sub continuousAt_const)
  have h0 : ‖g z₀ / g z₀ - 1‖ < 1 / 2 := by rw [div_self hg0, sub_self, norm_zero]; norm_num
  exact h1.eventually (gt_mem_nhds h0)
 have hall : ∀ᶠ z in 𝓝 z₀, ((z ∈ U ∧ f z - f z₀ = (z - z₀) ^ n • g z) ∧ ‖g z / g z₀ - 1‖ < 1 / 2) ∧ AnalyticAt ℂ g z :=
  (((Filter.Eventually.and (hU.mem_nhds hz₀) heq).and h8).and ((isOpen_analyticAt ℂ g).mem_nhds hg_an))
 obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hall; let c : ℂ := exp (log (g z₀) / (n : ℂ))
 have h12 : c ^ n = g z₀ := by
  dsimp only [c]; rw [← exp_nat_mul]
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
  rw [mul_div_cancel₀ _ hnc, exp_log hg0]
 have h16 : c ≠ 0 := exp_ne_zero _; let k : ℂ → ℂ := fun z ↦ c * exp (log (g z / g z₀) / (n : ℂ)); let φ : ℂ → ℂ := fun z ↦ (z - z₀) * k z
 have hslit : ∀ z ∈ ball z₀ r, g z / g z₀ ∈ slitPlane := by
  intro z hz; have hlt := (hball z hz).1.2
  have hre : 0 < (g z / g z₀).re := by
   have habs : |(g z / g z₀ - 1).re| ≤ ‖g z / g z₀ - 1‖ := arln _
   have hlo := (abs_le.mp habs).1; simp only [sub_re, one_re] at hlo; linarith
  exact mem_slitPlane_iff.mpr (Or.inl hre)
 have h10 : ∀ z ∈ ball z₀ r, k z ^ n = g z := by
  intro z hz; dsimp only [k]; rw [mul_pow, h12, ← exp_nat_mul]
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
  rw [mul_div_cancel₀ _ hnc, exp_log (slitPlane_ne_zero (hslit z hz))]; exact mul_div_cancel₀ (g z) hg0
 have hφ_pow : ∀ z ∈ ball z₀ r, φ z ^ n = f z - f z₀ := by intro z hz; dsimp only [φ]; rw [mul_pow, h10 z hz]; simpa [smul_eq_mul] using (hball z hz).1.1.2.symm
 have h7 : DifferentiableAt ℂ k z₀ := by
  have h1 : DifferentiableAt ℂ (fun z ↦ g z / g z₀) z₀ := hg_an.differentiableAt.div_const (g z₀)
  exact (differentiableAt_const c).mul
   (((h1.clog (hslit z₀ (mbs hr))).div_const (n : ℂ)).cexp)
 have hφ_strict : HasStrictDerivAt φ (k z₀) z₀ := by
  have h15 : AnalyticAt ℂ k z₀ := by
   have h5 : DOn k (ball z₀ r) := by
    intro z hz; have hg_d : DifferentiableAt ℂ g z := (hball z hz).2.differentiableAt; exact (((differentiableAt_const c).mul (((hg_d.div_const (g z₀)).clog (hslit z hz)).div_const (n : ℂ)).cexp)).differentiableWithinAt
   exact h5.analyticAt (ball_mem_nhds z₀ hr)
  have hφ_an : AnalyticAt ℂ φ z₀ := (analyticAt_id.sub analyticAt_const).mul h15
  have hφ_d : HasDerivAt φ (k z₀) z₀ := by have hmul := ((hasDerivAt_id z₀).sub_const z₀).fun_mul h7.hasDerivAt; exact hmul.congr_deriv (by simp)
  rw [← hφ_d.deriv]; exact hφ_an.hasStrictDerivAt
 have h11 : k z₀ ≠ 0 := mul_ne_zero h16 (exp_ne_zero _)
 have hnhds : φ '' ball z₀ r ∈ 𝓝 (0 : ℂ) := by
  have hφ0 : φ z₀ = 0 := by simp [φ]
  rw [← hφ0, ← hφ_strict.map_nhds_eq h11]; exact Filter.image_mem_map (ball_mem_nhds z₀ hr)
 obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds; let w₁ : ℂ := ((δ / 2 : ℝ) : ℂ); let ζ : ℂ := exp ((2 * π / (n : ℝ) : ℝ) * I); let w₂ : ℂ := w₁ * ζ
 have hw₁_mem : w₁ ∈ ball (0 : ℂ) δ := by rw [mb0, nR, aop (half_pos hδ)]; linarith
 have hw₂_mem : w₂ ∈ ball (0 : ℂ) δ := by rw [mb0, norm_mul, nR, aop (half_pos hδ), neom, mul_one]; linarith
 obtain ⟨z₁, hz₁, hφ₁⟩ := hδ_sub hw₁_mem; obtain ⟨z₂, hz₂, hφ₂⟩ := hδ_sub hw₂_mem
 have hζ_ne1 : ζ ≠ 1 := by
  intro h1; obtain ⟨m, hm⟩ := exp_eq_one_iff.mp h1; have him := congr_arg Complex.im hm
  simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im,
   show (2 * π * I : ℂ).re = 0 by simp, show (2 * π * I : ℂ).im = 2 * π by simp] at him
  have h2pi_ne : 2 * π ≠ 0 := Real.two_pi_pos.ne'
  have hmn : (m : ℝ) * (n : ℝ) = 1 := by
   have hdiv : (2 * π) / (n : ℝ) = (m : ℝ) * (2 * π) := him
   have h6 : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
   field_simp [h6] at hdiv; linarith
  have hmnZ : m * (n : ℤ) = 1 := by exact_mod_cast hmn
  have hdvd : (n : ℤ) ∣ 1 := ⟨m, by linarith⟩; have habs := Int.le_of_dvd zlt1 hdvd; omega
 have h14 : w₁ ≠ w₂ := by
  intro heq
  have h9 : w₁ ≠ 0 := by dsimp only [w₁]; exact_mod_cast (half_pos hδ).ne'
  exact hζ_ne1 (mul_left_cancel₀ h9 (by simpa [w₂] using heq.symm))
 have h13 : z₁ ≠ z₂ := fun h ↦ h14 (by rw [← hφ₁, ← hφ₂, h])
 have hζ_pow : ζ ^ n = 1 := by
  dsimp only [ζ]; rw [← exp_nat_mul]
  have h6 : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
  have harg : (n : ℂ) * (((2 * π / (n : ℝ) : ℝ) : ℂ) * I) = 2 * π * I := by push_cast; field_simp [h6]
  rw [harg, Complex.exp_two_pi_mul_I]
 have hf_eq : f z₁ = f z₂ := by have h1 := hφ_pow z₁ hz₁; have h2 := hφ_pow z₂ hz₂; rw [hφ₁] at h1; rw [hφ₂, mul_pow, hζ_pow, mul_one] at h2; exact sub_left_inj.mp (h1.symm.trans h2)
 exact h13 (hinj (hball z₁ hz₁).1.1.1 (hball z₂ hz₂).1.1.1 hf_eq)

lemma open_image_and_invFunOn_differentiableOn {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
 (hf : DOn f U) (hinj : InjOn f U) :
 IsOpen (f '' U) ∧
 DOn (Function.invFunOn f U) (f '' U) ∧
 (∀ z ∈ U, deriv (Function.invFunOn f U) (f z) = (deriv f z)⁻¹) := by
 have hstrict : ∀ z ∈ U, HasStrictDerivAt f (deriv f z) z := fun z hz ↦ (hf.analyticAt (hU.mem_nhds hz)).hasStrictDerivAt; have hne : ∀ z ∈ U, deriv f z ≠ 0 := fun z hz ↦ deriv_ne_zero_of_injOn hU hf hinj hz
 have hopen : IsOpen (f '' U) := by rw [isOpen_iff_mem_nhds]; rintro _ ⟨z, hz, rfl⟩; rw [← (hstrict z hz).map_nhds_eq (hne z hz)]; exact Filter.image_mem_map (hU.mem_nhds hz)
 have hinv_d : ∀ z ∈ U, HasStrictDerivAt (Function.invFunOn f U) (deriv f z)⁻¹ (f z) := by
  intro z hz; refine (hstrict z hz).to_local_left_inverse (hne z hz) ?_; filter_upwards [hU.mem_nhds hz] with x hx; exact hinj (Function.invFunOn_mem ⟨x, hx, rfl⟩) hx (Function.invFunOn_eq ⟨x, hx, rfl⟩)
 refine ⟨hopen, ?_, fun z hz ↦ (hinv_d z hz).hasDerivAt.deriv⟩
 rintro _ ⟨z, hz, rfl⟩; exact (hinv_d z hz).hasDerivAt.differentiableAt.differentiableWithinAt

theorem montel_subseq {U : Set ℂ} (hU : IsOpen U) {F : ℕ → ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
 (hF_diff : ∀ n, DOn (F n) U) (hF_bdd : ∀ n, ∀ z ∈ U, ‖F n z‖ ≤ M) :
 ∃ (φ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono φ ∧ TendstoLocallyUniformlyOn (F ∘ φ) f atTop U := by
 classical
 obtain ⟨e, he_surj⟩ := exists_surjective_nat (ℚ × ℚ); let q : ℕ → ℂ := fun k ↦ ((e k).1 : ℂ) + ((e k).2 : ℂ) * I
 have h11 : ∀ (z : ℂ) (ε : ℝ), 0 < ε → ∃ k : ℕ, q k ∈ ball z ε := by
  intro z ε hε; obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show z.re - ε / 2 < z.re + ε / 2 by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show z.im - ε / 2 < z.im + ε / 2 by linarith); obtain ⟨k, hk⟩ := he_surj (a, b); refine ⟨k, ?_⟩; rw [mem_ball_iff_norm]
  have hre : (q k - z).re = (a : ℝ) - z.re := by simp [q, hk]
  have him : (q k - z).im = (b : ℝ) - z.im := by simp [q, hk]
  have h1 : |(q k - z).re| < ε / 2 := by rw [hre, abs_lt]; constructor <;> linarith
  have h2 : |(q k - z).im| < ε / 2 := by rw [him, abs_lt]; constructor <;> linarith
  have hle : ‖q k - z‖ ≤ |(q k - z).re| + |(q k - z).im| := Complex.norm_le_abs_re_add_abs_im _
  linarith
 have hstep : ∀ (k : ℕ) (s : {a : ℕ → ℕ // StrictMono a}), ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (q k ∈ U → ∃ c : ℂ, Tendsto (fun n ↦ F (s.1 (ψ n)) (q k)) atTop (𝓝 c)) := by
  intro k s
  by_cases hqk : q k ∈ U
  · obtain ⟨c, _, ψ, hψ_mono, hψ_tend⟩ := (isCompact_closedBall (0 : ℂ) M).tendsto_subseq
     (x := fun n ↦ F (s.1 n) (q k)) fun n ↦ mcb0.mpr (hF_bdd (s.1 n) (q k) hqk)
    exact ⟨ψ, hψ_mono, fun _ ↦ ⟨c, hψ_tend⟩⟩
  · exact ⟨id, strictMono_id, fun h ↦ absurd h hqk⟩
 let sub : ℕ → {a : ℕ → ℕ // StrictMono a} :=
  Nat.rec ⟨id, strictMono_id⟩ fun k s ↦ ⟨s.1 ∘ (hstep k s).choose, s.2.comp (hstep k s).choose_spec.1⟩
 have h8 : ∀ k d : ℕ, ∃ α : ℕ → ℕ, StrictMono α ∧ (sub (k + d)).1 = (sub k).1 ∘ α := by
  intro k d
  induction d with
  | zero => exact ⟨id, strictMono_id, rfl⟩
  | succ d ih =>
   obtain ⟨α, hα_mono, hα_eq⟩ := ih; have h14 : (sub (k + (d + 1))).1 = (sub (k + d)).1 ∘ (hstep (k + d) (sub (k + d))).choose := rfl
   exact ⟨α ∘ (hstep (k + d) (sub (k + d))).choose, hα_mono.comp (hstep (k + d) (sub (k + d))).choose_spec.1,
    by rw [h14]; ext m; exact congr_fun hα_eq _⟩
 let φ : ℕ → ℕ := fun n ↦ (sub n).1 n
 have hφ_mono : StrictMono φ := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  dsimp only [φ]; have h14 : (sub (n + 1)).1 (n + 1) = (sub n).1 ((hstep n (sub n)).choose (n + 1)) := rfl; rw [h14]; apply (sub n).2
  have hge : n + 1 ≤ (hstep n (sub n)).choose (n + 1) := (hstep n (sub n)).choose_spec.1.id_le (n + 1); omega
 have hφ_conv_q : ∀ k : ℕ, q k ∈ U → ∃ c : ℂ, Tendsto (fun n ↦ F (φ n) (q k)) atTop (𝓝 c) := by
  intro k hqk; obtain ⟨c, hc⟩ := (hstep k (sub k)).choose_spec.2 hqk; refine ⟨c, ?_⟩; rw [Metric.tendsto_atTop] at hc ⊢; intro ε hε; obtain ⟨N, hN⟩ := hc ε hε; refine ⟨max N (k + 1), fun n hn ↦ ?_⟩
  have hnk : k + 1 ≤ n := le_of_max_le_right hn; obtain ⟨α, hα_mono, hα_eq⟩ := h8 (k + 1) (n - (k + 1))
  have hkn : k + 1 + (n - (k + 1)) = n := by omega
  rw [hkn] at hα_eq; have hφn : φ n = (sub (k + 1)).1 (α n) := congr_fun hα_eq n; rw [hφn]; have hgeN : N ≤ α n := le_trans (le_of_max_le_left hn) (hα_mono.id_le n); exact hN (α n) hgeN
 have hlip : ∀ {z : ℂ} {r : ℝ}, 0 < r → closedBall z (2 * r) ⊆ U →
  ∀ (n : ℕ) (w₁ w₂ : ℂ), w₁ ∈ closedBall z r → w₂ ∈ closedBall z r →
   ‖F n w₁ - F n w₂‖ ≤ (M / r) * ‖w₁ - w₂‖ := by
  intro z r hr h2r n w₁ w₂ hw₁ hw₂
  have h10 : ∀ w ∈ closedBall z r, ‖deriv (F n) w‖ ≤ M / r := by
   intro w hw
   have h15 : closedBall w r ⊆ U := by
    refine Subset.trans ?_ h2r
    intro u hu; rw [mem_closedBall] at hw hu ⊢
    calc dist u z ≤ dist u w + dist w z := dist_triangle u w z
      _ ≤ r + r := add_le_add hu hw
      _ = 2 * r := by ring
   rw [← cderiv_eq_deriv hU (hF_diff n) hr h15]; exact norm_cderiv_le hr fun u hu ↦ hF_bdd n u (h15 (sphere_subset_closedBall hu))
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
   (f := F n) (f' := deriv (F n)) (s := closedBall z r) (C := M / r)
   (fun w hw ↦ ((hF_diff n).differentiableAt (hU.mem_nhds (h2r (closedBall_subset_closedBall (by linarith) hw)))).hasDerivAt.hasDerivWithinAt)
   h10 (convex_closedBall z r) hw₂ hw₁
  simpa [mul_comm] using h
 have h5 : ∀ {z : ℂ} {r : ℝ}, 0 < r → closedBall z (2 * r) ⊆ U → UniformCauchySeqOn (F ∘ φ) atTop (closedBall z r) := by
  intro z r hr h2r; rw [Metric.uniformCauchySeqOn_iff]; intro ε hε; let L : ℝ := M / r + 1
  have hL_pos : 0 < L := by positivity
  let δ : ℝ := min (r / 2) (ε / (6 * L)); have hδ_pos : 0 < δ := lt_min (half_pos hr) (by positivity)
  have h9 : ∀ x ∈ closedBall z r, ∃ k : ℕ, q k ∈ closedBall z r ∧ dist (q k) x < δ := by
   intro x hx; let θ : ℝ := min (1 / 2) (δ / (4 * r)); have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity); have hθ1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num); let x' : ℂ := x + (θ : ℂ) * (z - x)
   have hx'_dist_z : dist x' z ≤ (1 - θ) * r := by
    have hsub : x' - z = ((1 - θ : ℝ) : ℂ) * (x - z) := by dsimp only [x']; push_cast; ring
    rw [dist_eq_norm, hsub, norm_mul, nR,
     aop (by linarith), ← dist_eq_norm]
    exact mll (mem_closedBall.mp hx) (by linarith)
   have hx'_dist_x : dist x' x ≤ δ / 4 := by
    have hsub : x' - x = (θ : ℂ) * (z - x) := by dsimp only [x']; ring
    rw [dist_eq_norm, hsub, norm_mul, nR, aop hθ0, norm_sub_rev, ← dist_eq_norm]; have hle1 : θ ≤ δ / (4 * r) := min_le_right _ _; have hle2 : dist x z ≤ r := mem_closedBall.mp hx
    calc θ * dist x z ≤ (δ / (4 * r)) * r := mul_le_mul hle1 hle2 dist_nonneg (by positivity)
      _ = δ / 4 := by field_simp [hr.ne']
   let ρ : ℝ := min (θ * r) (δ / 4); have hρ_pos : 0 < ρ := lt_min (mul_pos hθ0 hr) (by positivity); obtain ⟨k, hk⟩ := h11 x' ρ hρ_pos; refine ⟨k, ?_, ?_⟩
   · rw [mem_closedBall]; have h1 : dist (q k) z ≤ dist (q k) x' + dist x' z := dist_triangle _ _ _; have h2 : dist (q k) x' < ρ := mem_ball.mp hk; have h3 : ρ ≤ θ * r := min_le_left _ _; linarith
   · have h1 : dist (q k) x ≤ dist (q k) x' + dist x' x := dist_triangle _ _ _; have h2 : dist (q k) x' < ρ := mem_ball.mp hk; have h3 : ρ ≤ δ / 4 := min_le_right _ _; linarith
  obtain ⟨s_fin, hs_sub, hs_cov⟩ := (isCompact_closedBall z r).elim_nhds_subcover
   (fun x ↦ ball x (δ / 2)) (fun x _ ↦ ball_mem_nhds x (half_pos hδ_pos))
  choose k_of hk_mem hk_dist using fun x (hx : x ∈ s_fin) ↦ h9 x (hs_sub x hx)
  have h6 : ∀ x (hx : x ∈ s_fin), ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n → ‖F (φ m) (q (k_of x hx)) - F (φ n) (q (k_of x hx))‖ < ε / 3 := by
   intro x hx; have hqU : q (k_of x hx) ∈ U := h2r (closedBall_subset_closedBall (by linarith) (hk_mem x hx)); obtain ⟨c, hc⟩ := hφ_conv_q (k_of x hx) hqU; rw [Metric.tendsto_atTop] at hc
   obtain ⟨N, hN⟩ := hc (ε / 6) (by positivity); refine ⟨N, fun m n hm hn ↦ ?_⟩; have h1 := hN m hm; have h2 := hN n hn; rw [dist_eq_norm] at h1 h2
   calc ‖F (φ m) (q (k_of x hx)) - F (φ n) (q (k_of x hx))‖
       ≤ ‖F (φ m) (q (k_of x hx)) - c‖ + ‖F (φ n) (q (k_of x hx)) - c‖ := by
         have := norm_sub_le (F (φ m) (q (k_of x hx)) - c) (F (φ n) (q (k_of x hx)) - c)
         simpa using this
     _ < ε / 6 + ε / 6 := add_lt_add h1 h2
     _ = ε / 3 := by ring
  choose N_of hN_of using h6
  let N : ℕ := s_fin.attach.sup fun x ↦ N_of x.1 x.2; refine ⟨N, fun m hm n hn w hw ↦ ?_⟩; have hcov := hs_cov hw; simp only [mem_iUnion] at hcov; obtain ⟨x, hx, hwx⟩ := hcov
  have h12 : ‖w - q (k_of x hx)‖ < 2 * δ := by
   rw [← dist_eq_norm]
   have hdx : dist x (q (k_of x hx)) < δ := by rw [dist_comm]; exact hk_dist x hx
   calc dist w (q (k_of x hx)) ≤ dist w x + dist x (q (k_of x hx)) := dist_triangle _ _ _
     _ < δ / 2 + δ := add_lt_add (mem_ball.mp hwx) hdx
     _ < 2 * δ := by linarith
  have h4 : (M / r) * ‖w - q (k_of x hx)‖ < ε / 3 := by
   have h1 : M / r < L := by dsimp only [L]; linarith
   have h2 : 2 * δ ≤ ε / (3 * L) := by
    have hmin : δ ≤ ε / (6 * L) := min_le_right _ _
    calc 2 * δ ≤ 2 * (ε / (6 * L)) := by linarith
      _ = ε / (3 * L) := by field_simp [hL_pos.ne']; ring
   calc (M / r) * ‖w - q (k_of x hx)‖
       ≤ L * ‖w - q (k_of x hx)‖ := mul_le_mul_of_nonneg_right h1.le (nnn _)
     _ < L * (2 * δ) := mul_lt_mul_of_pos_left h12 hL_pos
     _ ≤ L * (ε / (3 * L)) := mll h2 hL_pos.le
     _ = ε / 3 := by field_simp [hL_pos.ne']
  have h13 : N_of x hx ≤ N := le_sup (f := fun y : {y // y ∈ s_fin} ↦ N_of y.1 y.2)
   (mem_attach s_fin ⟨x, hx⟩)
  have hmid := hN_of x hx m n (le_trans h13 hm) (le_trans h13 hn); have hl1 := (hlip hr h2r (φ m) w (q (k_of x hx)) hw (hk_mem x hx)).trans_lt h4
  have hl2 := (hlip hr h2r (φ n) w (q (k_of x hx)) hw (hk_mem x hx)).trans_lt h4; rw [dist_eq_norm]
  have htri : ‖F (φ m) w - F (φ n) w‖ ≤
   ‖F (φ m) w - F (φ m) (q (k_of x hx))‖ +
   ‖F (φ m) (q (k_of x hx)) - F (φ n) (q (k_of x hx))‖ +
   ‖F (φ n) w - F (φ n) (q (k_of x hx))‖ := by
   calc ‖F (φ m) w - F (φ n) w‖
       = ‖(F (φ m) w - F (φ m) (q (k_of x hx))) +
           ((F (φ m) (q (k_of x hx)) - F (φ n) (q (k_of x hx))) -
            (F (φ n) w - F (φ n) (q (k_of x hx))))‖ := by congr 1; ring
     _ ≤ ‖F (φ m) w - F (φ m) (q (k_of x hx))‖ +
           ‖(F (φ m) (q (k_of x hx)) - F (φ n) (q (k_of x hx))) -
            (F (φ n) w - F (φ n) (q (k_of x hx)))‖ := norm_add_le _ _
     _ ≤ _ := by
         have := norm_sub_le (F (φ m) (q (k_of x hx)) - F (φ n) (q (k_of x hx)))
           (F (φ n) w - F (φ n) (q (k_of x hx)))
         linarith
  dsimp only [Function.comp_apply]; linarith
 let f : ℂ → ℂ := fun w ↦ limUnder atTop fun n ↦ F (φ n) w; refine ⟨φ, f, hφ_mono, ?_⟩; rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]; intro K hKU hK
 have hrad : ∀ z ∈ K, ∃ r > 0, closedBall z (2 * r) ⊆ U := by intro z hz; obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp hU z (hKU hz); exact ⟨R / 3, by positivity, (csb (by linarith)).trans hRsub⟩
 choose r_of hr_pos hr_sub using hrad
 obtain ⟨s_fin, hs_sub, hs_cov⟩ := hK.elim_nhds_subcover
  (fun z ↦ if hz : z ∈ K then ball z (r_of z hz) else ∅)
  (fun z hz ↦ by simp only [dif_pos hz]; exact ball_mem_nhds z (hr_pos z hz))
 have h7 : ∀ z (hz : z ∈ K), TendstoUniformlyOn (F ∘ φ) f atTop (closedBall z (r_of z hz)) := by
  intro z hz; have hc := h5 (hr_pos z hz) (hr_sub z hz)
  have hpt : ∀ w ∈ closedBall z (r_of z hz), Tendsto (fun n ↦ F (φ n) w) atTop (𝓝 (f w)) := by
   intro w hw; obtain ⟨c, hc_t⟩ := cauchySeq_tendsto_of_complete (hc.cauchySeq hw); have hfc : f w = c := hc_t.limUnder_eq; rwa [hfc]
  rw [tendstoUniformlyOn_iff]; intro ε hε; obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hc (ε / 2) (half_pos hε); rw [Filter.eventually_atTop]; refine ⟨N, fun n hn w hw ↦ ?_⟩
  have hle : dist (f w) (F (φ n) w) ≤ ε / 2 := by
   rw [dist_comm]
   exact le_of_tendsto (tendsto_const_nhds.dist (hpt w hw))
    (Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ (hN n hn m hm w hw).le⟩)
  dsimp only [Function.comp_apply]; linarith
 rw [tendstoUniformlyOn_iff]; intro ε hε
 have h6 : ∀ z (hz : z ∈ s_fin), ∃ N : ℕ, ∀ n ≥ N, ∀ w ∈ closedBall z (r_of z (hs_sub z hz)), dist (f w) (F (φ n) w) < ε := by
  intro z hz; have h := tendstoUniformlyOn_iff.mp (h7 z (hs_sub z hz)) ε hε; rw [Filter.eventually_atTop] at h; exact h
 choose N_of hN_of using h6
 let N : ℕ := s_fin.attach.sup fun x ↦ N_of x.1 x.2; rw [Filter.eventually_atTop]; refine ⟨N, fun n hn w hw ↦ ?_⟩
 have hcov := hs_cov hw; simp only [mem_iUnion] at hcov; obtain ⟨z, hz, hwz⟩ := hcov; have hzK : z ∈ K := hs_sub z hz; simp only [dif_pos hzK] at hwz
 have h13 : N_of z hz ≤ N := le_sup (f := fun y : {y // y ∈ s_fin} ↦ N_of y.1 y.2)
  (mem_attach s_fin ⟨z, hz⟩)
 exact hN_of z hz n (le_trans h13 hn) w (bscb hwz)

theorem hurwitz_injOn_or_const {U : Set ℂ} (hU : IsOpen U) (hUconn : IsConnected U)
 {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
 (hF_diff : ∀ n, DOn (F n) U) (hF_inj : ∀ n, InjOn (F n) U)
 (htend : TendstoLocallyUniformlyOn F f atTop U) :
 InjOn f U ∨ ∃ c : ℂ, ∀ z ∈ U, f z = c := by
 by_cases hconst : ∃ c : ℂ, ∀ z ∈ U, f z = c
 · exact Or.inr hconst
 left
 have hf_diff : DOn f U := htend.differentiableOn (Eventually.of_forall hF_diff) hU; have h13 : AnalyticOnNhd ℂ f U := hf_diff.analyticOnNhd hU; intro z₁ hz₁ z₂ hz₂ hfeq; by_contra hne
 have h9 : ∀ᶠ z in 𝓝[≠] z₂, f z ≠ f z₁ := by
  by_contra hfreq
  rw [Filter.not_eventually] at hfreq
  have hfreq' : ∃ᶠ z in 𝓝[≠] z₂, f z = f z₁ := by simpa only [not_not] using hfreq
  have h11 := h13.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
   hUconn.isPreconnected hz₂ hfreq'
  exact hconst ⟨f z₁, fun z hz ↦ h11 hz⟩
 obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hU z₂ hz₂; rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at h9; obtain ⟨r₁, hr₁, hball₁⟩ := h9; let r : ℝ := min (r₀ / 2) (min (r₁ / 2) (‖z₁ - z₂‖ / 2))
 have hr : 0 < r := lt_min (half_pos hr₀) (lt_min (half_pos hr₁) (half_pos (norm_sub_pos_iff.mpr hne))); have h5 : closedBall z₂ r ⊆ U := (csb (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀))).trans hball₀
 have hz₁_notmem : z₁ ∉ closedBall z₂ r := by intro hmem; have h1 := mem_closedBall_iff_norm.mp hmem; have h2 : r ≤ ‖z₁ - z₂‖ / 2 := le_trans (min_le_right _ _) (min_le_right _ _); linarith [norm_sub_pos_iff.mpr hne]
 have h7 : ∀ z ∈ sphere z₂ r, f z ≠ f z₁ := by
  intro z hz
  have h1 : z ∈ ball z₂ r₁ := by rw [mem_ball, mem_sphere.mp hz]; exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self hr₁)
  exact hball₁ z h1 (ne_of_mem_sphere hz hr.ne')
 obtain ⟨z_min, hz_min, hmin⟩ := (isCompact_sphere z₂ r).exists_isMinOn
  (NormedSpace.sphere_nonempty.mpr hr.le)
  (continuous_norm.comp_continuousOn ((hf_diff.continuousOn.mono (sphere_subset_closedBall.trans h5)).sub cOnC))
 let m : ℝ := ‖f z_min - f z₁‖; have hm : 0 < m := norm_sub_pos_iff.mpr (h7 z_min hz_min)
 have h8 := tendstoUniformlyOn_iff.mp
  ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp htend (closedBall z₂ r) h5 (isCompact_closedBall z₂ r))
  (m / 4) (by positivity)
 have ht1 := Metric.tendsto_atTop.mp (htend.tendsto_at hz₁) (m / 4) (by positivity); have ht2 := Metric.tendsto_atTop.mp (htend.tendsto_at hz₂) (m / 4) (by positivity)
 rw [Filter.eventually_atTop] at h8; obtain ⟨N₁, hN₁⟩ := h8; obtain ⟨N₂, hN₂⟩ := ht1; obtain ⟨N₃, hN₃⟩ := ht2
 let n : ℕ := max N₁ (max N₂ N₃); have h1 := hN₁ n (lml _ _); have h2 := hN₂ n (le_trans (lml _ _) (lmr _ _)); have h3 := hN₃ n (le_trans (lmr _ _) (lmr _ _))
 rw [dist_eq_norm] at h2 h3; have h6 : ∀ z ∈ closedBall z₂ r, F n z - F n z₁ ≠ 0 := fun z hz h0 ↦ hz₁_notmem (hF_inj n (h5 hz) hz₁ (sez.mp h0) ▸ hz)
 have h4 : DiffContOnCl ℂ (fun z ↦ (F n z - F n z₁)⁻¹) (ball z₂ r) := by
  have hd : DOn (fun z ↦ (F n z - F n z₁)⁻¹) (closedBall z₂ r) := (((hF_diff n).mono h5).sub (dOnC _)).inv h6; exact ⟨hd.mono bscb, by rw [closure_ball z₂ hr.ne']; exact hd.continuousOn⟩
 have h10 : ∀ z ∈ frontier (ball z₂ r), ‖(F n z - F n z₁)⁻¹‖ ≤ 2 / m := by
  intro z hz; rw [frontier_ball z₂ hr.ne'] at hz; have hfz : m ≤ ‖f z - f z₁‖ := hmin hz
  have hFnz : ‖f z - F n z‖ < m / 4 := by have := h1 z (sphere_subset_closedBall hz); rwa [dist_eq_norm] at this
  have hge : m / 2 ≤ ‖F n z - F n z₁‖ := by
   have htri : ‖f z - f z₁‖ ≤ ‖f z - F n z‖ + ‖F n z - F n z₁‖ + ‖F n z₁ - f z₁‖ := by
    calc ‖f z - f z₁‖ = ‖(f z - F n z) + ((F n z - F n z₁) + (F n z₁ - f z₁))‖ := by congr 1; ring
      _ ≤ ‖f z - F n z‖ + ‖(F n z - F n z₁) + (F n z₁ - f z₁)‖ := norm_add_le _ _
      _ ≤ _ := by linarith [norm_add_le (F n z - F n z₁) (F n z₁ - f z₁)]
   linarith
  rw [norm_inv, show (2 : ℝ) / m = (m / 2)⁻¹ by field_simp [hm.ne']]; exact inv_anti₀ (by positivity) hge
 have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball h4 h10
  (subset_closure (mbs hr))
 have hlt : ‖F n z₂ - F n z₁‖ < m / 2 := by
  calc ‖F n z₂ - F n z₁‖ = ‖(F n z₂ - f z₂) - (F n z₁ - f z₁)‖ := by rw [hfeq]; congr 1; ring
    _ ≤ ‖F n z₂ - f z₂‖ + ‖F n z₁ - f z₁‖ := norm_sub_le _ _
    _ < m / 4 + m / 4 := add_lt_add h3 h2
    _ = m / 2 := by ring
 have h12 : 0 < ‖F n z₂ - F n z₁‖ := norm_pos_iff.mpr (h6 z₂ (mem_closedBall_self hr.le)); rw [norm_inv, inv_le_iff_one_le_mul₀ h12] at hmax
 have hcontr : (1 : ℝ) < (2 / m) * (m / 2) := by
  have : (2 / m) * ‖F n z₂ - F n z₁‖ < (2 / m) * (m / 2) :=
   mul_lt_mul_of_pos_left hlt (by positivity)
  linarith
 have h1 : (2 / m) * (m / 2) = 1 := by field_simp [hm.ne']
 linarith

noncomputable def dAut (a z : ℂ) : ℂ := (z - a) / (1 - starRingEnd ℂ a * z)

lemma diskAut_den_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
 1 - starRingEnd ℂ a * z ≠ 0 := by
 intro h0
 have h1 : ‖starRingEnd ℂ a * z‖ = 1 := by rw [← sez.mp h0, norm_one]
 rw [norm_mul, Complex.norm_conj] at h1; nlinarith [nnn a, nnn z]

lemma diskAut_mapsTo {a : ℂ} (ha : ‖a‖ < 1) : MapsTo (dAut a) (ball 0 1) (ball 0 1) := by
 intro z hz; rw [mb0] at hz ⊢; have hden := diskAut_den_ne_zero ha hz; have hden_pos : 0 < ‖1 - starRingEnd ℂ a * z‖ := norm_pos_iff.mpr hden; rw [dAut, norm_div, div_lt_one hden_pos]
 have hsq : ‖1 - starRingEnd ℂ a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]; simp only [normSq_apply, sub_re, sub_im, one_re, one_im, mul_re, mul_im, conj_re, conj_im]; ring
 have hpos : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) :=
  mul_pos (by nlinarith [nnn a]) (by nlinarith [nnn z])
 nlinarith [nnn (z - a), nnn (1 - starRingEnd ℂ a * z)]

lemma diskAut_inv {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
 dAut (-a) (dAut a z) = z := by
 have h1 := diskAut_den_ne_zero ha hz; have ha1 : 1 - starRingEnd ℂ a * a ≠ 0 := diskAut_den_ne_zero ha ha; dsimp only [dAut]; rw [map_neg, neg_mul, sub_neg_eq_add, sub_neg_eq_add]
 have hnum : (z - a) / (1 - starRingEnd ℂ a * z) + a = z * (1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * z) := by rw [div_add' _ _ _ h1]; congr 1; ring
 have hden : 1 + starRingEnd ℂ a * ((z - a) / (1 - starRingEnd ℂ a * z)) = (1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * z) := by rw [mul_div_assoc', add_div' _ _ _ h1]; congr 1; ring
 rw [hnum, hden, div_div_div_cancel_right₀ h1, mul_div_cancel_right₀ z ha1]

lemma diskAut_injOn {a : ℂ} (ha : ‖a‖ < 1) : InjOn (dAut a) (ball 0 1) := by intro z₁ hz₁ z₂ hz₂ heq; rw [mb0] at hz₁ hz₂; have h := congr_arg (dAut (-a)) heq; rwa [diskAut_inv ha hz₁, diskAut_inv ha hz₂] at h

lemma diskAut_hasDerivAt {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
 HasDerivAt (dAut a) ((1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) / (1 - starRingEnd ℂ a * z) ^ 2) z := by
 have hden := diskAut_den_ne_zero ha hz; have h1 : HasDerivAt (fun w : ℂ ↦ w - a) 1 z := (hasDerivAt_id z).sub_const a
 have h2 : HasDerivAt (fun w : ℂ ↦ 1 - starRingEnd ℂ a * w) (-starRingEnd ℂ a) z := by simpa using ((hasDerivAt_id z).const_mul (starRingEnd ℂ a)).const_sub 1
 refine (h1.div h2 hden).congr_deriv ?_
 have hca : starRingEnd ℂ a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.conj_mul', ofReal_pow]
 congr 1
 linear_combination -hca

lemma diskAut_differentiableOn {a : ℂ} (ha : ‖a‖ < 1) :
 DOn (dAut a) (ball 0 1) :=
 fun _ hz ↦ (diskAut_hasDerivAt ha (mb0.mp hz)).differentiableAt.differentiableWithinAt

/-- **Homological Riemann Mapping Theorem**: If `U ⊆ ℂ` is open and connected with `Uᶜ` connected and unbounded, and `z₀ ∈ U`, then there exist holomorphic biholomorphisms `ψ : U → ball 0 1` and `F : ball 0 1 → U` inverse to each other, with `ψ z₀ = 0`, `F 0 = z₀`, and positive real derivatives at `z₀` and `0`. - -/
theorem exists_riemann_map {U : Set ℂ} (hU : IsOpen U) (hUconn : IsConnected U)
 (hUc : IsConnected Uᶜ) (hUub : ¬Bornology.IsBounded Uᶜ) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
 ∃ (ψ F : ℂ → ℂ),
  DOn ψ U ∧ MapsTo ψ U (ball 0 1) ∧ InjOn ψ U ∧
  ψ z₀ = 0 ∧ 0 < (deriv ψ z₀).re ∧ (deriv ψ z₀).im = 0 ∧
  DOn F (ball 0 1) ∧ MapsTo F (ball 0 1) U ∧ InjOn F (ball 0 1) ∧
  F 0 = z₀ ∧ 0 < (deriv F 0).re ∧ (deriv F 0).im = 0 ∧
  (∀ z ∈ U, F (ψ z) = z) ∧ (∀ w ∈ ball (0 : ℂ) 1, ψ (F w) = w) := by
 let ℱ : Set (ℂ → ℂ) := {f | DOn f U ∧ MapsTo f U (ball 0 1) ∧ InjOn f U ∧ f z₀ = 0}
 have hℱ_nonempty : ∃ φ₀ ∈ ℱ, deriv φ₀ z₀ ≠ 0 := by
  obtain ⟨a, ha⟩ := hUc.nonempty
  obtain ⟨s, hs_diff, hs_sq⟩ := exists_holomorphic_sqrt_of_compl_connected_unbounded hU hUconn hUc hUub
   (f := fun z ↦ z - a) (dOnI.sub (dOnC a))
   fun z hz h0 ↦ ha (sez.mp h0 ▸ hz)
  have h8 : InjOn s U := by intro z₁ hz₁ z₂ hz₂ heq; have h1 := hs_sq z₁ hz₁; have h2 := hs_sq z₂ hz₂; rw [heq] at h1; exact sub_left_inj.mp (h1.symm.trans h2)
  have h11 : IsOpen (s '' U) := (open_image_and_invFunOn_differentiableOn hU hs_diff h8).1; obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp h11 (s z₀) ⟨z₀, hz₀, rfl⟩
  have hdisj : ∀ z ∈ U, δ ≤ ‖s z + s z₀‖ := by
   intro z hz; by_contra hlt; push Not at hlt
   have hmem : -s z ∈ ball (s z₀) δ := by
    rw [mem_ball_iff_norm]
    have heq : -s z - s z₀ = -(s z + s z₀) := by ring
    rw [heq, norm_neg]; exact hlt
   obtain ⟨w, hw, hsw⟩ := hδ_sub hmem
   have h9 : w = z := by have h1 := hs_sq w hw; have h2 := hs_sq z hz; rw [hsw, neg_sq] at h1; exact sub_left_inj.mp (h1.symm.trans h2)
   rw [h9] at hsw
   have hsz0 : s z = 0 := by
    have : (2 : ℂ) * s z = 0 := by linear_combination hsw
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
   have hza : z - a = 0 := by rw [← hs_sq z hz, hsz0, zero_pow two_ne_zero]
   exact ha (sez.mp hza ▸ hz)
  let h : ℂ → ℂ := fun z ↦ ((δ / 2 : ℝ) : ℂ) / (s z + s z₀)
  have hh_diff : DOn h U :=
   (dOnC _).div (hs_diff.add (dOnC _)) fun z hz h0 ↦ by
    have := hdisj z hz; rw [h0, norm_zero] at this; linarith
  have h3 : MapsTo h U (ball 0 1) := by intro z hz; rw [mb0, norm_div, nR, aop (half_pos hδ)]; rw [div_lt_one (lt_of_lt_of_le hδ (hdisj z hz))]; linarith [hdisj z hz]
  have hh_inj : InjOn h U := by
   intro z₁ hz₁ z₂ hz₂ heq
   have hne1 : s z₁ + s z₀ ≠ 0 := fun h0 ↦ by have := hdisj z₁ hz₁; rw [h0, norm_zero] at this; linarith
   have hne2 : s z₂ + s z₀ ≠ 0 := fun h0 ↦ by have := hdisj z₂ hz₂; rw [h0, norm_zero] at this; linarith
   have hδc : ((δ / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (half_pos hδ).ne'
   have hinv := mul_left_cancel₀ hδc (by simpa [h, div_eq_mul_inv] using heq); exact h8 hz₁ hz₂ hinv
  let b := h z₀; have hb : ‖b‖ < 1 := mb0.mp (h3 hz₀); let φ₀ := dAut b ∘ h; have hφ₀_diff : DOn φ₀ U := (diskAut_differentiableOn hb).comp hh_diff h3
  have hφ₀_maps : MapsTo φ₀ U (ball 0 1) := (diskAut_mapsTo hb).comp h3; have hφ₀_inj : InjOn φ₀ U := (diskAut_injOn hb).comp hh_inj h3
  have hφ₀_0 : φ₀ z₀ = 0 := by simp [φ₀, dAut, b]
  exact ⟨φ₀, ⟨hφ₀_diff, hφ₀_maps, hφ₀_inj, hφ₀_0⟩, deriv_ne_zero_of_injOn hU hφ₀_diff hφ₀_inj hz₀⟩
 let S_set : Set ℝ := (fun f ↦ ‖deriv f z₀‖) '' ℱ
 have hS_ne : S_set.Nonempty := by obtain ⟨φ₀, hφ₀, _⟩ := hℱ_nonempty; exact ⟨‖deriv φ₀ z₀‖, φ₀, hφ₀, rfl⟩
 obtain ⟨r₀, hr₀, hcb₀⟩ := Metric.isOpen_iff.mp hU z₀ hz₀; have hcb_sub : closedBall z₀ (r₀ / 2) ⊆ U := (csb (half_lt_self hr₀)).trans hcb₀
 have hS_bdd : BddAbove S_set := by
  refine ⟨1 / (r₀ / 2), ?_⟩
  rintro _ ⟨f, ⟨hf_diff, hf_maps, _, _⟩, rfl⟩; dsimp only
  rw [← cderiv_eq_deriv hU hf_diff (half_pos hr₀) hcb_sub]; exact norm_cderiv_le (half_pos hr₀) fun w hw ↦ (mb0.mp (hf_maps (hcb_sub (sphere_subset_closedBall hw)))).le
 let S : ℝ := sSup S_set
 have hS_pos : 0 < S := by obtain ⟨φ₀, hφ₀, hne⟩ := hℱ_nonempty; exact lt_of_lt_of_le (norm_pos_iff.mpr hne) (le_csSup hS_bdd ⟨φ₀, hφ₀, rfl⟩)
 have hseq : ∀ n : ℕ, ∃ f ∈ ℱ, S - 1 / ((n + 1 : ℕ) : ℝ) < ‖deriv f z₀‖ := by
  intro n
  have hlt : S - 1 / ((n + 1 : ℕ) : ℝ) < S := by
   have : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
   linarith
  obtain ⟨x, ⟨f, hf, rfl⟩, hx⟩ := exists_lt_of_lt_csSup hS_ne hlt; exact ⟨f, hf, hx⟩
 choose fn hfn_mem hfn_gt using hseq
 obtain ⟨φ, ψ₀, hφ_mono, hψ₀_tend⟩ := montel_subseq hU zle1
  (fun n ↦ (hfn_mem n).1) (fun n z hz ↦ (mb0.mp ((hfn_mem n).2.1 hz)).le)
 have hψ₀_diff : DOn ψ₀ U := hψ₀_tend.differentiableOn (Eventually.of_forall fun n ↦ (hfn_mem (φ n)).1) hU
 have hψ₀_0 : ψ₀ z₀ = 0 := by
  have ht : Tendsto (fun n ↦ fn (φ n) z₀) atTop (𝓝 (ψ₀ z₀)) := hψ₀_tend.tendsto_at hz₀
  have hconst0 : (fun n ↦ fn (φ n) z₀) = fun _ ↦ (0 : ℂ) := by ext n; exact (hfn_mem (φ n)).2.2.2
  rw [hconst0] at ht; exact tendsto_nhds_unique ht tendsto_const_nhds
 have hψ₀_deriv_norm : ‖deriv ψ₀ z₀‖ = S := by
  have ht_d := (hψ₀_tend.deriv (Eventually.of_forall fun n ↦ (hfn_mem (φ n)).1) hU).tendsto_at hz₀
  have h10 : Tendsto (fun n ↦ ‖deriv (fn (φ n)) z₀‖) atTop (𝓝 ‖deriv ψ₀ z₀‖) := continuous_norm.continuousAt.tendsto.comp ht_d
  have ht_S : Tendsto (fun n ↦ ‖deriv (fn (φ n)) z₀‖) atTop (𝓝 S) := by
   refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ ↦ S - 1 / ((n + 1 : ℕ) : ℝ))
    (h := fun _ ↦ S) ?_ tendsto_const_nhds (fun n ↦ ?_) (fun n ↦ le_csSup hS_bdd ⟨fn (φ n), hfn_mem (φ n), rfl⟩)
   · have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa only [Nat.cast_add, Nat.cast_one] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
     simpa using tendsto_const_nhds.sub h0
   · have h1 : (n + 1 : ℝ) ≤ ((φ n + 1 : ℕ) : ℝ) := by
      have := hφ_mono.id_le n; exact_mod_cast Nat.succ_le_succ this
     have h2 : 1 / ((φ n + 1 : ℕ) : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h1)
     linarith [hfn_gt (φ n)]
  exact tendsto_nhds_unique h10 ht_S
 have hψ₀_inj : InjOn ψ₀ U := by
  rcases hurwitz_injOn_or_const hU hUconn (fun n ↦ (hfn_mem (φ n)).1)
   (fun n ↦ (hfn_mem (φ n)).2.2.1) hψ₀_tend with hinj | ⟨c, hc⟩
  · exact hinj
  · exfalso
    have hd0 : deriv ψ₀ z₀ = 0 := by have hev : ψ₀ =ᶠ[𝓝 z₀] fun _ ↦ c := Filter.eventuallyEq_of_mem (hU.mem_nhds hz₀) hc; rw [hev.deriv_eq, deriv_const]
    rw [hd0, norm_zero] at hψ₀_deriv_norm; linarith
 have hψ₀_maps : MapsTo ψ₀ U (ball 0 1) := by
  have hcb : ∀ z ∈ U, ‖ψ₀ z‖ ≤ 1 := by
   intro z hz
   exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (hψ₀_tend.tendsto_at hz))
    (Eventually.of_forall fun n ↦ (mb0.mp ((hfn_mem (φ n)).2.1 hz)).le)
  have h6 : IsOpen (ψ₀ '' U) := (open_image_and_invFunOn_differentiableOn hU hψ₀_diff hψ₀_inj).1; intro z hz
  have hsub : ψ₀ '' U ⊆ closedBall (0 : ℂ) 1 := by rintro _ ⟨w, hw, rfl⟩; exact mcb0.mpr (hcb w hw)
  have hint : ψ₀ z ∈ interior (closedBall (0 : ℂ) 1) := interior_maximal hsub h6 ⟨z, hz, rfl⟩; rw [interior_closedBall (0 : ℂ) one_ne_zero] at hint; exact hint
 have hψ₀_surj : ψ₀ '' U = ball (0 : ℂ) 1 := by
  refine Subset.antisymm hψ₀_maps.image_subset ?_
  intro α hα; by_contra hα_notmem; have hα_lt : ‖α‖ < 1 := mb0.mp hα; have hα_ne : α ≠ 0 := fun h0 ↦ hα_notmem ⟨z₀, hz₀, by rw [hψ₀_0, h0]⟩
  have hTαψ_ne : ∀ z ∈ U, dAut α (ψ₀ z) ≠ 0 := by
   intro z hz h0
   have h1 : ψ₀ z = α := by have hden := diskAut_den_ne_zero hα_lt (mb0.mp (hψ₀_maps hz)); exact sez.mp ((div_eq_zero_iff.mp h0).resolve_right hden)
   exact hα_notmem ⟨z, hz, h1⟩
  obtain ⟨g, hg_diff, hg_sq⟩ := exists_holomorphic_sqrt_of_compl_connected_unbounded hU hUconn hUc hUub
   ((diskAut_differentiableOn hα_lt).comp hψ₀_diff hψ₀_maps) hTαψ_ne
  have h4 : MapsTo g U (ball 0 1) := by
   intro z hz; rw [mb0]
   have hsq : ‖g z‖ ^ 2 < 1 := by rw [← norm_pow, hg_sq z hz]; exact mb0.mp (diskAut_mapsTo hα_lt (hψ₀_maps hz))
   nlinarith [nnn (g z)]
  have hg_inj : InjOn g U := by intro z₁ hz₁ z₂ hz₂ heq; have h1 := hg_sq z₁ hz₁; have h2 := hg_sq z₂ hz₂; rw [heq] at h1; exact hψ₀_inj hz₁ hz₂ (diskAut_injOn hα_lt (hψ₀_maps hz₁) (hψ₀_maps hz₂) (h1.symm.trans h2))
  let β : ℂ := g z₀; have hβ_lt : ‖β‖ < 1 := mb0.mp (h4 hz₀)
  have hβ_sq : β ^ 2 = -α := by have h := hg_sq z₀ hz₀; simp [dAut, hψ₀_0] at h; exact h
  have hβ_ne : β ≠ 0 := fun h0 ↦ hα_ne (by rw [h0, zero_pow two_ne_zero] at hβ_sq; exact neg_eq_zero.mp hβ_sq.symm); have hβ_pos : 0 < ‖β‖ := norm_pos_iff.mpr hβ_ne; let ψ₁ : ℂ → ℂ := dAut β ∘ g
  have hψ₁_mem : ψ₁ ∈ ℱ :=
   ⟨(diskAut_differentiableOn hβ_lt).comp hg_diff h4, (diskAut_mapsTo hβ_lt).comp h4, (diskAut_injOn hβ_lt).comp hg_inj h4,
    by simp [ψ₁, dAut, β]⟩
  have h7 : 2 * β * deriv g z₀ = (1 - ((‖α‖ ^ 2 : ℝ) : ℂ)) * deriv ψ₀ z₀ := by
   have h1 : HasDerivAt (fun z ↦ g z ^ 2) (2 * β * deriv g z₀) z₀ := by have hg' := (hg_diff.differentiableAt (hU.mem_nhds hz₀)).hasDerivAt; simpa [β, pow_one] using hg'.fun_pow 2
   have h2 : HasDerivAt (dAut α ∘ ψ₀) ((1 - ((‖α‖ ^ 2 : ℝ) : ℂ)) * deriv ψ₀ z₀) z₀ := by
    have hT' := diskAut_hasDerivAt hα_lt (show ‖ψ₀ z₀‖ < 1 by rw [hψ₀_0, norm_zero]; exact zlt1); simp only [hψ₀_0, mul_zero, sub_zero, one_pow, div_one] at hT'
    rw [← hψ₀_0] at hT'; exact hT'.comp z₀ (hψ₀_diff.differentiableAt (hU.mem_nhds hz₀)).hasDerivAt
   exact h1.unique (h2.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU.mem_nhds hz₀) fun z hz ↦ hg_sq z hz))
  have hderiv_ψ₁ : deriv ψ₁ z₀ = ((1 - ((‖β‖ ^ 2 : ℝ) : ℂ))⁻¹) * deriv g z₀ := by
   have hT' := diskAut_hasDerivAt hβ_lt hβ_lt
   have h12 : 1 - starRingEnd ℂ β * β = 1 - ((‖β‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.conj_mul', ofReal_pow]
   rw [h12] at hT'
   have hne1 : 1 - ((‖β‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by rw [← ofReal_one, ← ofReal_sub]; exact_mod_cast (show (1 : ℝ) - ‖β‖ ^ 2 ≠ 0 by nlinarith)
   have h13 : (1 - ((‖β‖ ^ 2 : ℝ) : ℂ)) / (1 - ((‖β‖ ^ 2 : ℝ) : ℂ)) ^ 2 = (1 - ((‖β‖ ^ 2 : ℝ) : ℂ))⁻¹ := by field_simp [hne1]
   have hcomp := (hT'.congr_deriv h13).comp z₀
    (hg_diff.differentiableAt (hU.mem_nhds hz₀)).hasDerivAt
   exact hcomp.deriv
  have hα_norm : ‖α‖ = ‖β‖ ^ 2 := by have h := congr_arg norm hβ_sq; simpa [norm_pow, norm_neg] using h.symm
  have hnorm_ψ₁ : ‖deriv ψ₁ z₀‖ = ((1 + ‖β‖ ^ 2) / (2 * ‖β‖)) * S := by
   have h1 : 2 * ‖β‖ * ‖deriv g z₀‖ = (1 - ‖β‖ ^ 4) * S := by
    have hn := congr_arg norm h7; simp only [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, hψ₀_deriv_norm] at hn
    rw [← ofReal_one, ← ofReal_sub, nR,
     aop (by nlinarith [nnn α]), hα_norm] at hn
    have : (‖β‖ ^ 2) ^ 2 = ‖β‖ ^ 4 := by ring
    rwa [this] at hn
   have h2 : ‖deriv ψ₁ z₀‖ = (1 - ‖β‖ ^ 2)⁻¹ * ‖deriv g z₀‖ := by
    rw [hderiv_ψ₁, norm_mul, norm_inv, ← ofReal_one, ← ofReal_sub,
     nR, aop (by nlinarith)]
   have h1mb : 1 - ‖β‖ ^ 2 ≠ 0 := by nlinarith
   have h2b : 2 * ‖β‖ ≠ 0 := by positivity
   have hdg : ‖deriv g z₀‖ = (1 - ‖β‖ ^ 4) * S / (2 * ‖β‖) := eq_div_of_mul_eq h2b (by linarith); rw [h2, hdg]; field_simp [h1mb, h2b]; ring
  have hleS : ‖deriv ψ₁ z₀‖ ≤ S := le_csSup hS_bdd ⟨ψ₁, hψ₁_mem, rfl⟩; rw [hnorm_ψ₁] at hleS
  have hgt1 : 1 < (1 + ‖β‖ ^ 2) / (2 * ‖β‖) := by rw [one_lt_div (by positivity)]; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hβ_lt.ne)]
  nlinarith
 have hd₀_ne : deriv ψ₀ z₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hψ₀_deriv_norm; linarith
 let u : ℂ := ((‖deriv ψ₀ z₀‖ : ℝ) : ℂ) / deriv ψ₀ z₀
 have hu_norm : ‖u‖ = 1 := by rw [norm_div, nR, aop (norm_pos_iff.mpr hd₀_ne), div_self (norm_pos_iff.mpr hd₀_ne).ne']
 have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
 let ψ : ℂ → ℂ := fun z ↦ u * ψ₀ z; have hψ_diff : DOn ψ U := (dOnC u).mul hψ₀_diff
 have hψ_maps : MapsTo ψ U (ball 0 1) := fun z hz ↦ by
  rw [mb0, norm_mul, hu_norm, one_mul]; exact mb0.mp (hψ₀_maps hz)
 have hψ_inj : InjOn ψ U := fun z₁ hz₁ z₂ hz₂ h ↦ hψ₀_inj hz₁ hz₂ (mul_left_cancel₀ hu_ne h)
 have hψ_0 : ψ z₀ = 0 := by simp [ψ, hψ₀_0]
 have hψ_deriv : deriv ψ z₀ = (S : ℂ) := by have hd := ((hψ₀_diff.differentiableAt (hU.mem_nhds hz₀)).hasDerivAt.const_mul u).deriv; dsimp only [ψ]; rw [hd]; dsimp only [u]; rw [div_mul_cancel₀ _ hd₀_ne, hψ₀_deriv_norm]
 have hψ_surj : ψ '' U = ball (0 : ℂ) 1 := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩; exact hψ_maps hz
  · intro hw
    have hw' : u⁻¹ * w ∈ ball (0 : ℂ) 1 := by rw [mb0, norm_mul, norm_inv, hu_norm, inv_one, one_mul]; exact mb0.mp hw
    rw [← hψ₀_surj] at hw'; obtain ⟨z, hz, hzw⟩ := hw'; exact ⟨z, hz, by dsimp only [ψ]; rw [hzw, mul_inv_cancel_left₀ hu_ne]⟩
 let F : ℂ → ℂ := Function.invFunOn ψ U; obtain ⟨_, hF_diff_img, hF_deriv_img⟩ := open_image_and_invFunOn_differentiableOn hU hψ_diff hψ_inj
 rw [hψ_surj] at hF_diff_img; have hFψ : ∀ z ∈ U, F (ψ z) = z := fun z hz ↦ hψ_inj (Function.invFunOn_mem ⟨z, hz, rfl⟩) hz (Function.invFunOn_eq ⟨z, hz, rfl⟩)
 have hψF : ∀ w ∈ ball (0 : ℂ) 1, ψ (F w) = w := fun w hw ↦ by
  rw [← hψ_surj] at hw; exact Function.invFunOn_eq hw
 have hF_maps : MapsTo F (ball 0 1) U := fun w hw ↦ by
  rw [← hψ_surj] at hw; exact Function.invFunOn_mem hw
 have hF_inj : InjOn F (ball 0 1) := fun w₁ hw₁ w₂ hw₂ heq ↦ by
  have h := congr_arg ψ heq; rwa [hψF w₁ hw₁, hψF w₂ hw₂] at h
 have hF_0 : F 0 = z₀ := by rw [← hψ_0, hFψ z₀ hz₀]
 have h5 : deriv F 0 = ((S⁻¹ : ℝ) : ℂ) := by have h := hF_deriv_img z₀ hz₀; rw [hψ_0, hψ_deriv] at h; simpa using h
 refine ⟨ψ, F, hψ_diff, hψ_maps, hψ_inj, hψ_0,
  by rw [hψ_deriv, ofReal_re]; exact hS_pos,
  by rw [hψ_deriv, ofReal_im],
  hF_diff_img, hF_maps, hF_inj, hF_0,
  by rw [h5, ofReal_re]; exact inv_pos.mpr hS_pos,
  by rw [h5, ofReal_im],
  hFψ, hψF⟩

def ClassS (g : ℂ → ℂ) : Prop := DOn g (ball 0 1) ∧ InjOn g (ball 0 1) ∧ g 0 = 0 ∧ deriv g 0 = 1














lemma iteratedDeriv_comp_const_mul {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hc : c ≠ 0)
 (hf : DOn f (ball 0 R)) (n : ℕ) :
 ∀ z ∈ ball (0 : ℂ) (R / ‖c‖),
  iteratedDeriv n (fun w ↦ f (c * w)) z = c ^ n * iteratedDeriv n f (c * z) := by
 have h1 : ∀ k : ℕ, AnalyticOnNhd ℂ (iteratedDeriv k f) (ball 0 R) := by
  intro k
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hf.analyticOnNhd iob
  | succ k ih => simpa [iteratedDeriv_succ] using ih.deriv
 induction n with
 | zero => intro z _; simp [iteratedDeriv_zero]
 | succ n ih =>
  intro z hz; have hopen : IsOpen (ball (0 : ℂ) (R / ‖c‖)) := iob
  have hev : iteratedDeriv n (fun w ↦ f (c * w)) =ᶠ[𝓝 z] fun w ↦ c ^ n * iteratedDeriv n f (c * w) := Filter.eventuallyEq_of_mem (hopen.mem_nhds hz) ih; rw [iteratedDeriv_succ, hev.deriv_eq]
  have hcz : c * z ∈ ball (0 : ℂ) R := by
   rw [mb0] at hz ⊢; rw [norm_mul]; have h2 : 0 < ‖c‖ := norm_pos_iff.mpr hc
   calc ‖c‖ * ‖z‖ < ‖c‖ * (R / ‖c‖) := mul_lt_mul_of_pos_left hz h2
     _ = R := mul_div_cancel₀ R h2.ne'
  have hdn : DifferentiableAt ℂ (iteratedDeriv n f) (c * z) := (h1 n (c * z) hcz).differentiableAt
  have hd : HasDerivAt (fun w ↦ c ^ n * iteratedDeriv n f (c * w))
   (c ^ n * (deriv (iteratedDeriv n f) (c * z) * c)) z := by
   have hmul : HasDerivAt (fun w ↦ c * w) c z := by simpa using (hasDerivAt_id z).const_mul c
   exact (hdn.hasDerivAt.comp z hmul).const_mul (c ^ n)
  rw [hd.deriv, iteratedDeriv_succ, pow_succ]; ring

lemma tcoeff_dilation {f : ℂ → ℂ} {r : ℝ} {c : ℂ} (hr0 : 0 < r)
 (hf : DOn f (ball 0 1)) (n : ℕ) :
 tc (fun z ↦ f ((r : ℂ) * z) / c) n = ((r : ℂ) ^ n / c) * tc f n := by
 have hr_ne : ((r : ℂ)) ≠ 0 := by exact_mod_cast hr0.ne'
 have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) (1 / ‖(r : ℂ)‖) := by rw [mb0, norm_zero, nR, aop hr0]; positivity
 have hfun : (fun z ↦ f ((r : ℂ) * z) / c) = fun z ↦ c⁻¹ * f ((r : ℂ) * z) := by ext z; rw [div_eq_inv_mul]
 rw [hfun, tcoeff_const_mul, tcoeff_def, iteratedDeriv_comp_const_mul hr_ne hf n 0 h0mem, mul_zero, tcoeff_def]; ring

lemma dilation_isClassS {f : ℂ → ℂ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
 (hf_diff : DOn f (ball 0 1)) (hf_inj : InjOn f (ball 0 1))
 (hf0 : f 0 = 0) (hf'0 : deriv f 0 ≠ 0) :
 let g : ℂ → ℂ := fun z ↦ f ((r : ℂ) * z) / ((r : ℂ) * deriv f 0)
 DOn g (ball 0 (1 / r)) ∧ InjOn g (ball 0 (1 / r)) ∧
  ClassS g ∧ ∀ n, tc g n = ((r : ℂ) ^ n / ((r : ℂ) * deriv f 0)) * tc f n := by
 intro g; have h3 : ((r : ℂ) * deriv f 0) ≠ 0 := mul_ne_zero (by exact_mod_cast hr0.ne') hf'0
 have hmaps : MapsTo (fun z : ℂ ↦ (r : ℂ) * z) (ball 0 (1 / r)) (ball 0 1) := by
  intro z hz; rw [mb0] at hz ⊢; rw [norm_mul, nR, aop hr0]
  calc r * ‖z‖ < r * (1 / r) := mul_lt_mul_of_pos_left hz hr0
    _ = 1 := mul_one_div_cancel hr0.ne'
 have hg_diff : DOn g (ball 0 (1 / r)) := (hf_diff.comp ((dOnC _).mul dOnI) hmaps).div_const _
 have hg_inj : InjOn g (ball 0 (1 / r)) := by intro z₁ hz₁ z₂ hz₂ heq; have h1 := (div_left_inj' h3).mp heq; have h2 := hf_inj (hmaps hz₁) (hmaps hz₂) h1; exact mul_left_cancel₀ (by exact_mod_cast hr0.ne') h2
 have hg0 : g 0 = 0 := by simp [g, hf0]
 have hg'0 : deriv g 0 = 1 := by
  have h1 : HasDerivAt (fun z : ℂ ↦ f ((r : ℂ) * z)) (deriv f 0 * (r : ℂ)) 0 := by
   have hm : HasDerivAt (fun z : ℂ ↦ (r : ℂ) * z) (r : ℂ) 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)
   have hf0d : HasDerivAt f (deriv f 0) ((r : ℂ) * 0) := by rw [mul_zero]; exact (hf_diff.differentiableAt (iob.mem_nhds (mbs zlt1))).hasDerivAt
   exact hf0d.comp 0 hm
  have h2 : HasDerivAt g ((deriv f 0 * (r : ℂ)) / ((r : ℂ) * deriv f 0)) 0 := h1.div_const _; rw [h2.deriv, mul_comm, div_self h3]
 have hsub : ball (0 : ℂ) 1 ⊆ ball (0 : ℂ) (1 / r) :=
  bsb (by rw [le_div_iff₀ hr0]; linarith)
 exact ⟨hg_diff, hg_inj, ⟨hg_diff.mono hsub, hg_inj.mono hsub, hg0, hg'0⟩, fun n ↦ tcoeff_dilation hr0 hf_diff n⟩

lemma isConnected_norm_mem {J : Set ℝ} (hJ_ne : J.Nonempty) (hJ_conv : Convex ℝ J)
 (hJ_pos : ∀ x ∈ J, 0 < x) :
 IsConnected {z : ℂ | ‖z‖ ∈ J} := by
 obtain ⟨r₀, hr₀⟩ := hJ_ne; have hr₀_pos : 0 < r₀ := hJ_pos r₀ hr₀
 have hmem₀ : (r₀ : ℂ) ∈ {z : ℂ | ‖z‖ ∈ J} := by simp only [mem_ofPred_eq, nR, aop hr₀_pos]; exact hr₀
 refine IsPathConnected.isConnected ⟨(r₀ : ℂ), hmem₀, fun z hz ↦ ?_⟩
 refine ⟨{
  toFun := fun t ↦ (((1 - (t : ℝ)) * r₀ + (t : ℝ) * ‖z‖ : ℝ) : ℂ) * exp (((t : ℝ) * Complex.arg z : ℝ) * I)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]; exact Complex.norm_mul_exp_arg_mul_I z
 }, fun t ↦ ?_⟩
 simp only [mem_ofPred_eq, Path.coe_mk_mk, norm_mul, neom, mul_one, nR]
 have hcomb_mem : (1 - (t : ℝ)) * r₀ + (t : ℝ) * ‖z‖ ∈ J := by have h0 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2; have h1 : 0 ≤ (t : ℝ) := t.2.1; simpa [smul_eq_mul] using hJ_conv hr₀ hz h0 h1 (by ring)
 rw [aop (hJ_pos _ hcomb_mem)]; exact hcomb_mem

lemma isConnected_closedBall_diff_zero {ρ : ℝ} (hρ : 0 < ρ) :
 IsConnected (closedBall (0 : ℂ) ρ \ {0}) := by
 have heq : closedBall (0 : ℂ) ρ \ {0} = {z : ℂ | ‖z‖ ∈ Set.Ioc (0 : ℝ) ρ} := by
  ext z
  simp [Set.mem_Ioc, norm_pos_iff, and_comm]
 rw [heq]; exact isConnected_norm_mem ⟨ρ, hρ, le_rfl⟩ (convex_Ioc 0 ρ) fun _ hx ↦ hx.1

lemma isConnected_compl_ball_one : IsConnected (ball (0 : ℂ) 1)ᶜ := by
 have heq : (ball (0 : ℂ) 1)ᶜ = {z : ℂ | ‖z‖ ∈ Ici (1 : ℝ)} := by
  ext z
  simp
 rw [heq]; exact isConnected_norm_mem ⟨(1 : ℝ), Set.mem_Ici.mpr le_rfl⟩ (convex_Ici 1) fun _ hx ↦ lt_of_lt_of_le zlt1 hx

lemma isConnected_annulus {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
 IsConnected (ball (0 : ℂ) 1 \ closedBall 0 ρ) := by
 have heq : ball (0 : ℂ) 1 \ closedBall 0 ρ = {z : ℂ | ‖z‖ ∈ Ioo ρ 1} := by
  ext z
  simp [Set.mem_Ioo, not_le, and_comm]
 rw [heq]
 exact isConnected_norm_mem ⟨(ρ + 1) / 2, by linarith, by linarith⟩ (convex_Ioo ρ 1)
  fun _ hx ↦ lt_trans hρ0 hx.1

noncomputable def mCLM (c : ℂ) : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ

lemma det_mulLeftCLM_real (c : ℂ) : (mCLM c).det = ‖c‖ ^ 2 := by
 rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]; simp [mCLM, LinearMap.toMatrix_apply, Complex.sq_norm, normSq_apply]

lemma hasFDerivWithinAt_mulLeftCLM_real {f : ℂ → ℂ} {c z : ℂ} {s : Set ℂ}
 (hf : HasDerivAt f c z) : HasFDerivWithinAt f (mCLM c) s z :=
 (hf.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt

/-- **Non-Sharp Area Bound**: Every `g` in class `S` satisfies `‖tc g 2‖ ≤ 5`. -/
theorem norm_tcoeff_two_le_five {g : ℂ → ℂ} (hg : ClassS g) : ‖tc g 2‖ ≤ 5 := by
 rcases hg with ⟨hg_diff, hg_inj, hg0, hg'0⟩; have hd_diff : DOn (dslope g 0) (ball 0 1) := (differentiableOn_dslope (iob.mem_nhds (mbs zlt1))).mpr hg_diff
 have h55 : ∀ z ∈ ball (0 : ℂ) 1, dslope g 0 z ≠ 0 := by
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0; simp [dslope_same, hg'0]
  · rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, hg0, sub_zero]; exact div_ne_zero (fun h0 ↦ hz0 (hg_inj hz (mbs zlt1) (h0.trans hg0.symm))) hz0
 have h25 : ¬Bornology.IsBounded (ball (0 : ℂ) 1)ᶜ := by
  intro hbdd; obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℂ); let w : ℂ := ((max 1 (R + 1) : ℝ) : ℂ); have h28 : (0 : ℝ) < max (1 : ℝ) (R + 1) := lt_of_lt_of_le zlt1 (lml 1 (R + 1))
  have hw_not : w ∈ (ball (0 : ℂ) 1)ᶜ := by simp only [mem_compl_iff, mb0, w, nR, not_lt, aop h28]; exact lml _ _
  have hw_le := mcb0.mp (hR hw_not); simp only [w, nR, aop h28] at hw_le; linarith [lmr (1 : ℝ) (R + 1)]
 have h16 : IsConnected (ball (0 : ℂ) 1) := ⟨⟨0, mbs zlt1⟩, (convex_ball (0 : ℂ) 1).isPreconnected⟩
 obtain ⟨s₀, hs₀_diff, hs₀_sq⟩ := exists_holomorphic_sqrt_of_compl_connected_unbounded
  iob h16 isConnected_compl_ball_one h25 hd_diff h55
 have hs₀_0_sq : s₀ 0 ^ 2 = 1 := by rw [hs₀_sq 0 (mbs zlt1), dslope_same, hg'0]
 have hs₀_0_ne : s₀ 0 ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hs₀_0_sq; exact zero_ne_one hs₀_0_sq
 let s : ℂ → ℂ := fun z ↦ (s₀ 0)⁻¹ * s₀ z; have hs_diff : DOn s (ball 0 1) := (dOnC _).mul hs₀_diff
 have hs_sq : ∀ z ∈ ball (0 : ℂ) 1, s z ^ 2 = dslope g 0 z := fun z hz ↦ by
  dsimp only [s]; rw [mul_pow, inv_pow, hs₀_0_sq, inv_one, one_mul, hs₀_sq z hz]
 have hs0 : s 0 = 1 := by simp [s, inv_mul_cancel₀ hs₀_0_ne]
 have h47 : ∀ z ∈ ball (0 : ℂ) 1, s z ≠ 0 := fun z hz h0 ↦
  h55 z hz (by rw [← hs_sq z hz, h0, zero_pow two_ne_zero])
 let u : ℂ → ℂ := fun z ↦ (s z)⁻¹; have hu_diff : DOn u (ball 0 1) := hs_diff.inv h47
 have hu0 : u 0 = 1 := by simp [u, hs0]
 let b₁ : ℂ := deriv u 0
 have hb₁_eq : b₁ = -(1 / 2 : ℂ) * tc g 2 := by
  have hds0 : 2 * deriv s 0 = deriv (dslope g 0) 0 := by
   have h1 : HasDerivAt (fun z ↦ s z ^ 2) (2 * deriv s 0) 0 := by have hsd := (hs_diff.differentiableAt (iob.mem_nhds (mbs zlt1))).hasDerivAt; simpa [hs0, pow_one] using hsd.fun_pow 2
   have h2 : HasDerivAt (dslope g 0) (deriv (dslope g 0) 0) 0 := (hd_diff.differentiableAt (iob.mem_nhds (mbs zlt1))).hasDerivAt
   exact h1.unique (h2.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (iob.mem_nhds (mbs zlt1)) fun z hz ↦ hs_sq z hz))
  have hdu0 : deriv u 0 = -deriv s 0 := by have hsd := (hs_diff.differentiableAt (iob.mem_nhds (mbs zlt1))).hasDerivAt; have hinv := hsd.fun_inv (by rw [hs0]; exact one_ne_zero); simpa [u, hs0] using hinv.deriv
  have hdg2 : deriv (dslope g 0) 0 = tc g 2 := by
   have hgz : g =ᶠ[𝓝 0] fun z ↦ z * dslope g 0 z :=
    Filter.eventuallyEq_of_mem (iob.mem_nhds (mbs zlt1)) fun z _ ↦ by
     by_cases hz : z = 0
     · subst hz; simp [hg0]
     · simp [dslope_of_ne _ hz, slope_def_field, hg0, mul_div_cancel₀ _ hz]
   rw [tcoeff_congr hgz, tcoeff_id_mul (R := 1) zlt1 hd_diff 1, tcoeff_def]; simp [iteratedDeriv_one]
  dsimp only [b₁]; rw [hdu0]; linear_combination -(1 / 2 : ℂ) * hds0 - (1 / 2 : ℂ) * hdg2
 let u₁ : ℂ → ℂ := dslope u 0; have hu₁_diff : DOn u₁ (ball 0 1) := (differentiableOn_dslope (iob.mem_nhds (mbs zlt1))).mpr hu_diff; have hu₁_0 : u₁ 0 = b₁ := dslope_same u 0; let v : ℂ → ℂ := dslope u₁ 0
 have h11 : DOn v (ball 0 1) := (differentiableOn_dslope (iob.mem_nhds (mbs zlt1))).mpr hu₁_diff
 have h17 : ∀ z : ℂ, u z = 1 + b₁ * z + z ^ 2 * v z := by
  intro z
  have h1 : z * u₁ z = u z - 1 := by have := sub_smul_dslope u 0 z; simpa [u₁, hu0, smul_eq_mul] using this
  have h2 : z * v z = u₁ z - b₁ := by have := sub_smul_dslope u₁ 0 z; simpa [v, hu₁_0, smul_eq_mul] using this
  linear_combination -h1 - z * h2
 let h : ℂ → ℂ := fun ζ ↦ ζ⁻¹ * u (ζ ^ 2)
 have h9 : ∀ ζ : ℂ, ζ ≠ 0 → h ζ = ζ⁻¹ + b₁ * ζ + ζ ^ 3 * v (ζ ^ 2) := by intro ζ hζ; dsimp only [h]; rw [h17 (ζ ^ 2)]; field_simp [hζ]
 have hh_diff : DOn h (ball 0 1 \ {0}) := by
  intro ζ ⟨hζb, hζ0⟩
  have hζ2 : ζ ^ 2 ∈ ball (0 : ℂ) 1 := by rw [mb0, norm_pow]; have hlt := mb0.mp hζb; nlinarith [nnn ζ]
  have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ w⁻¹) ζ := differentiableAt_id.inv hζ0
  have hd2 : DifferentiableAt ℂ (fun w : ℂ ↦ u (w ^ 2)) ζ :=
   DifferentiableAt.comp (f := fun w : ℂ ↦ w ^ 2) (g := u) ζ
    (hu_diff.differentiableAt (iob.mem_nhds hζ2)) (differentiableAt_id.fun_pow 2)
  exact (hd1.mul hd2).differentiableWithinAt
 have hh_inj : InjOn h (ball 0 1 \ {0}) := by
  intro ζ₁ ⟨hζ₁b, hζ₁0⟩ ζ₂ ⟨hζ₂b, hζ₂0⟩ heq
  have hζ₁2 : ζ₁ ^ 2 ∈ ball (0 : ℂ) 1 := by rw [mb0, norm_pow]; nlinarith [mb0.mp hζ₁b, nnn ζ₁]
  have hζ₂2 : ζ₂ ^ 2 ∈ ball (0 : ℂ) 1 := by rw [mb0, norm_pow]; nlinarith [mb0.mp hζ₂b, nnn ζ₂]
  have hmul : ζ₁ * s (ζ₁ ^ 2) = ζ₂ * s (ζ₂ ^ 2) := by dsimp only [h, u] at heq; rw [← mul_inv, ← mul_inv] at heq; exact inv_injective heq
  have h68 : g (ζ₁ ^ 2) = g (ζ₂ ^ 2) := by
   have hsq := congr_arg (fun w : ℂ ↦ w ^ 2) hmul; simp only [mul_pow, hs_sq _ hζ₁2, hs_sq _ hζ₂2] at hsq
   have heq1 : ζ₁ ^ 2 * dslope g 0 (ζ₁ ^ 2) = g (ζ₁ ^ 2) := by simpa [hg0, smul_eq_mul] using sub_smul_dslope g 0 (ζ₁ ^ 2)
   have heq2 : ζ₂ ^ 2 * dslope g 0 (ζ₂ ^ 2) = g (ζ₂ ^ 2) := by simpa [hg0, smul_eq_mul] using sub_smul_dslope g 0 (ζ₂ ^ 2)
   rwa [heq1, heq2] at hsq
  have h46 : ζ₁ ^ 2 = ζ₂ ^ 2 := hg_inj hζ₁2 hζ₂2 h68; rw [h46] at hmul; exact mul_right_cancel₀ (h47 _ hζ₂2) hmul
 let qtilde : ℂ → ℂ := fun ζ ↦ 3 * v (ζ ^ 2) + 2 * ζ ^ 2 * deriv v (ζ ^ 2)
 have h5 : DOn qtilde (ball 0 1) := by
  intro ζ hζ
  have hζ2 : ζ ^ 2 ∈ ball (0 : ℂ) 1 := by rw [mb0, norm_pow]; nlinarith [mb0.mp hζ, nnn ζ]
  have hvan := h11.analyticOnNhd iob (ζ ^ 2) hζ2
  have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ 3 * v (w ^ 2)) ζ :=
   (differentiableAt_const _).mul
    (DifferentiableAt.comp (f := fun w : ℂ ↦ w ^ 2) (g := v) ζ hvan.differentiableAt (differentiableAt_id.fun_pow 2))
  have hd2 : DifferentiableAt ℂ (fun w : ℂ ↦ 2 * w ^ 2 * deriv v (w ^ 2)) ζ :=
   ((differentiableAt_const _).mul (differentiableAt_id.fun_pow 2)).mul
    (DifferentiableAt.comp (f := fun w : ℂ ↦ w ^ 2) (g := deriv v) ζ hvan.deriv.differentiableAt (differentiableAt_id.fun_pow 2))
  exact (hd1.add hd2).differentiableWithinAt
 have h23 : ∀ ζ ∈ ball (0 : ℂ) 1 \ {0}, ζ * deriv h ζ = -ζ⁻¹ + b₁ * ζ + ζ ^ 3 * qtilde ζ := by
  intro ζ ⟨hζb, hζ0⟩; have hζ_ne : ζ ≠ 0 := hζ0
  have hζ2 : ζ ^ 2 ∈ ball (0 : ℂ) 1 := by rw [mb0, norm_pow]; nlinarith [mb0.mp hζb, nnn ζ]
  have hopen : IsOpen (ball (0 : ℂ) 1 \ {0}) := iob.sdiff isClosed_singleton; have hev : h =ᶠ[𝓝 ζ] fun w ↦ w⁻¹ + b₁ * w + w ^ 3 * v (w ^ 2) := Filter.eventuallyEq_of_mem (hopen.mem_nhds ⟨hζb, hζ0⟩) fun w hw ↦ h9 w hw.2
  have h57 : HasDerivAt (fun w : ℂ ↦ w⁻¹) (-(ζ ^ 2)⁻¹) ζ := hasDerivAt_inv hζ_ne
  have h56 : HasDerivAt (fun w : ℂ ↦ b₁ * w) b₁ ζ := by simpa using (hasDerivAt_id ζ).const_mul b₁
  have hvd : HasDerivAt v (deriv v (ζ ^ 2)) (ζ ^ 2) := (h11.differentiableAt (iob.mem_nhds hζ2)).hasDerivAt
  have h54 : HasDerivAt (fun w : ℂ ↦ v (w ^ 2)) (deriv v (ζ ^ 2) * (2 * ζ)) ζ := by
   have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * ζ) ζ := by simpa using (hasDerivAt_id ζ).fun_pow 2
   exact hvd.comp ζ hsq
  have h39 : HasDerivAt (fun w : ℂ ↦ w ^ 3) (3 * ζ ^ 2) ζ := by simpa using (hasDerivAt_id ζ).fun_pow 3
  have hd_rem := h39.fun_mul h54; have h58 := (h57.fun_add h56).fun_add hd_rem; rw [hev.deriv_eq, h58.deriv]; dsimp only [qtilde]; field_simp [hζ_ne]
 have h35 : ∀ r : ℝ, 1 / 2 < r → r < 1 → ‖b₁‖ ^ 2 * r ^ 2 - r⁻¹ ^ 2 ≤ 2 * ‖b₁‖ := by
  intro r hr_half hr1
  have hr0 : 0 < r := by linarith
  have h31 : ContinuousOn (fun ζ ↦ v (ζ ^ 2)) (closedBall 0 r) := by
   refine h11.continuousOn.comp (continuous_pow 2).continuousOn fun ζ hζ ↦ ?_
   rw [mb0, norm_pow]; have hle : ‖ζ‖ ≤ r := mcb0.mp hζ; nlinarith [nnn ζ]
  obtain ⟨Cv, hCv_ge⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn h31; let C : ℝ := max Cv 0
  have hC_nn : 0 ≤ C := lmr _ _; have hCv : ∀ ζ ∈ closedBall (0 : ℂ) r, ‖v (ζ ^ 2)‖ ≤ C := fun ζ hζ ↦ (hCv_ge ζ hζ).trans (lml _ _)
  have h12 : ContinuousOn h (sphere 0 r) :=
   hh_diff.continuousOn.mono fun ζ hζ ↦
    ⟨mb0.mpr (by rw [mem_sphere_zero_iff_norm.mp hζ]; exact hr1),
     ne_of_mem_sphere hζ hr0.ne'⟩
  obtain ⟨Kr, hKr_ge⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn h12; let K : ℝ := max Kr 0; have hK_nn : 0 ≤ K := lmr _ _
  have h18 : ∀ ε : ℝ, 0 < ε → ε < min (r / 2) (1 / (K + 1)) →
   ‖b₁‖ ^ 2 * (r ^ 2 - ε ^ 2) - r⁻¹ ^ 2 ≤
    2 * ‖b₁‖ + (‖b₁‖ ^ 2 + 2 * C) * ε ^ 2 + 2 * ‖b₁‖ * C * ε ^ 4 + C ^ 2 * ε ^ 6 := by
   intro ε hε0 hε_lt; have hεr : ε < r := lt_of_lt_of_le hε_lt ((min_le_left _ _).trans (by linarith))
   have hεK : K < ε⁻¹ := by
    have h1 : ε < 1 / (K + 1) := lt_of_lt_of_le hε_lt (min_le_right _ _)
    have h2 : K + 1 < ε⁻¹ := by rw [lt_inv_comm₀ (by positivity) hε0]; simpa [one_div] using h1
    linarith
   let M : ℝ := ε⁻¹ + ‖b₁‖ * ε + C * ε ^ 3
   have hM_pos : 0 < M := by positivity
   let A : Set ℂ := ball (0 : ℂ) r \ closedBall 0 ε
   have h10 : A ⊆ ball (0 : ℂ) 1 \ {0} := by intro ζ ⟨h1, h2⟩; refine ⟨mb0.mpr ((mb0.mp h1).trans hr1), fun h0 ↦ h2 ?_⟩; rw [h0, mcb0, norm_zero]; exact hε0.le
   have h20 : closure A ⊆ ball (0 : ℂ) 1 \ {0} := by
    intro ζ hζ
    have hle : ‖ζ‖ ≤ r := by have hsub : closure A ⊆ closedBall (0 : ℂ) r := closure_minimal (sdiff_subset.trans bscb) isClosed_closedBall; exact mcb0.mp (hsub hζ)
    have hge : ε ≤ ‖ζ‖ := by
     by_contra hlt
     push Not at hlt
     have hdisj : Disjoint (ball (0 : ℂ) ε) A := disjoint_left.mpr fun w hw hA ↦ hA.2 (bscb hw); exact (mem_closure_iff_nhds.mp hζ (ball (0 : ℂ) ε) (iob.mem_nhds (mb0.mpr hlt))).not_disjoint hdisj
    exact ⟨mb0.mpr (lt_of_le_of_lt hle hr1),
     fun h0 ↦ by rw [h0, norm_zero] at hge; linarith⟩
   have h44 : DiffContOnCl ℂ h A := ⟨hh_diff.mono h10, hh_diff.continuousOn.mono h20⟩
   have h27 : ∀ ζ ∈ frontier A, ‖h ζ‖ ≤ M := by
    intro ζ hζ; have hcl : ζ ∈ closure A := hζ.1
    have hle : ‖ζ‖ ≤ r := by have hsub : closure A ⊆ closedBall (0 : ℂ) r := closure_minimal (sdiff_subset.trans bscb) isClosed_closedBall; exact mcb0.mp (hsub hcl)
    have hge : ε ≤ ‖ζ‖ := by
     by_contra hlt
     push Not at hlt
     have hdisj : Disjoint (ball (0 : ℂ) ε) A := disjoint_left.mpr fun w hw hA ↦ hA.2 (bscb hw); exact (mem_closure_iff_nhds.mp hcl (ball (0 : ℂ) ε) (iob.mem_nhds (mb0.mpr hlt))).not_disjoint hdisj
    have h42 : IsOpen A := iob.sdiff isClosed_closedBall
    have h64 : ζ ∉ A := by have h2 := hζ.2; rwa [h42.interior_eq] at h2
    have h61 : ‖ζ‖ = r ∨ ‖ζ‖ = ε := by
     by_cases hlt : ‖ζ‖ < r
     · right
       by_contra hne
       exact h64 ⟨mb0.mpr hlt, fun hm ↦ hne (le_antisymm (mcb0.mp hm) hge)⟩
     · exact Or.inl (le_antisymm hle (not_lt.mp hlt))
    rcases h61 with hnorm_r | hnorm_eps
    · have h1 : ‖h ζ‖ ≤ K := (hKr_ge ζ (mem_sphere_zero_iff_norm.mpr hnorm_r)).trans (lml Kr 0); dsimp only [M]
      have : 0 ≤ ‖b₁‖ * ε + C * ε ^ 3 := by positivity
      linarith
    · have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm_eps; linarith
      rw [h9 ζ hζ0]; have hζcb : ζ ∈ closedBall (0 : ℂ) r := mcb0.mpr (by linarith)
      calc ‖ζ⁻¹ + b₁ * ζ + ζ ^ 3 * v (ζ ^ 2)‖
          ≤ ‖ζ⁻¹ + b₁ * ζ‖ + ‖ζ ^ 3 * v (ζ ^ 2)‖ := norm_add_le _ _
        _ ≤ ‖ζ⁻¹‖ + ‖b₁ * ζ‖ + ‖ζ ^ 3 * v (ζ ^ 2)‖ := by linarith [norm_add_le ζ⁻¹ (b₁ * ζ)]
        _ = ε⁻¹ + ‖b₁‖ * ε + ε ^ 3 * ‖v (ζ ^ 2)‖ := by
            rw [norm_inv, norm_mul, norm_mul, norm_pow, hnorm_eps]
        _ ≤ ε⁻¹ + ‖b₁‖ * ε + C * ε ^ 3 := by
            have := mll (hCv ζ hζcb) (pow_nonneg hε0.le 3)
            linarith
   have h63 : Bornology.IsBounded A := isBounded_ball.subset sdiff_subset
   have h43 : h '' A ⊆ closedBall (0 : ℂ) M := by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact mcb0.mpr
     (Complex.norm_le_of_forall_mem_frontier_norm_le h63 h44 h27 (subset_closure hζ))
   let S_rect : Set (ℝ × ℝ) := Ioo (Real.log ε) (Real.log r) ×ˢ Ioo 0 (2 * π); let R_set : Set ℂ := measurableEquivRealProd.symm '' S_rect; let H : ℂ → ℂ := fun w ↦ h (exp w)
   have hR_open : IsOpen R_set := by
    have heq : R_set = ({w : ℂ | Real.log ε < w.re} ∩ {w : ℂ | w.re < Real.log r}) ∩
     ({w : ℂ | 0 < w.im} ∩ {w : ℂ | w.im < 2 * π}) := by
     ext w
     constructor
     · rintro ⟨⟨x, y⟩, ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, rfl⟩
       exact ⟨⟨by simpa [measurableEquivRealProd_symm_apply] using hx1,
        by simpa [measurableEquivRealProd_symm_apply] using hx2⟩,
        ⟨by simpa [measurableEquivRealProd_symm_apply] using hy1,
         by simpa [measurableEquivRealProd_symm_apply] using hy2⟩⟩
     · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩; refine ⟨(w.re, w.im), ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, ?_⟩; apply Complex.ext <;> simp [measurableEquivRealProd_symm_apply]
    rw [heq]
    exact ((isOpen_lt continuous_const continuous_re).inter
     (isOpen_lt continuous_re continuous_const)).inter
     ((isOpen_lt continuous_const continuous_im).inter
     (isOpen_lt continuous_im continuous_const))
   have h3 : MapsTo exp R_set A := by
    rintro _ ⟨⟨x, y⟩, ⟨⟨hx1, hx2⟩, _⟩, rfl⟩
    have hnorm : ‖exp (measurableEquivRealProd.symm (x, y))‖ = Real.exp x := by rw [norm_exp, measurableEquivRealProd_symm_apply]
    refine ⟨mb0.mpr ?_, fun hm ↦ ?_⟩
    · rw [hnorm]; exact (Real.exp_lt_exp.mpr hx2).trans_eq (Real.exp_log hr0)
    · have hle := mcb0.mp hm; rw [hnorm] at hle; have hgt : ε < Real.exp x := (Real.exp_log hε0).symm.trans_lt (Real.exp_lt_exp.mpr hx1); linarith
   have h62 : InjOn H R_set := by
    intro w₁ hw₁ w₂ hw₂ heq; have hexp_eq : exp w₁ = exp w₂ := hh_inj (h10 (h3 hw₁)) (h10 (h3 hw₂)) heq; obtain ⟨⟨x₁, y₁⟩, ⟨_, hy₁⟩, rfl⟩ := hw₁; obtain ⟨⟨x₂, y₂⟩, ⟨_, hy₂⟩, rfl⟩ := hw₂
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq; have hre := congr_arg Complex.re hk; have him := congr_arg Complex.im hk
    simp only [measurableEquivRealProd_symm_apply, add_re, add_im, mul_re, mul_im, Complex.intCast_re, Complex.intCast_im,
     show (2 * π * I : ℂ).re = 0 by simp, show (2 * π * I : ℂ).im = 2 * π by simp,
     mul_zero, sub_zero, add_zero, zero_mul] at hre him
    have hk0 : k = 0 := by
     have h1 : -2 * π < (k : ℝ) * (2 * π) := by linarith [hy₁.1, hy₂.2]
     have h2 : (k : ℝ) * (2 * π) < 2 * π := by linarith [hy₁.2, hy₂.1]
     have h2pi := Real.two_pi_pos
     have h66 : (-1 : ℝ) < (k : ℝ) := by nlinarith
     have h65 : (k : ℝ) < 1 := by nlinarith
     have hk1 : (-1 : ℤ) < k := by exact_mod_cast h66
     have hk2 : k < 1 := by exact_mod_cast h65
     omega
    subst hk0; simp only [Int.cast_zero, zero_mul, add_zero] at him; rw [hre, him]
   have h26 : ∀ w ∈ R_set, HasDerivAt H (deriv h (exp w) * exp w) w := by
    intro w hw; have h51 : IsOpen (ball (0 : ℂ) 1 \ {0}) := iob.sdiff isClosed_singleton; have hhd := (hh_diff.differentiableAt (h51.mem_nhds (h10 (h3 hw)))).hasDerivAt; exact hhd.comp w (hasDerivAt_exp w)
   have h30 : volume (H '' R_set) = ∫⁻ w in R_set, ENNReal.ofReal (‖deriv h (exp w) * exp w‖ ^ 2) ∂volume := by
    have h := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
     hR_open.measurableSet
     (fun w hw ↦ hasFDerivWithinAt_mulLeftCLM_real (h26 w hw))
     h62 (fun _ ↦ 1)
    simp only [MeasureTheory.setLIntegral_one, mul_one] at h; rw [h]; refine MeasureTheory.setLIntegral_congr_fun hR_open.measurableSet fun w _ ↦ ?_; rw [det_mulLeftCLM_real, aonn (sq_nonneg _)]
   have h29 : volume (H '' R_set) ≤ ENNReal.ofReal M ^ 2 * ↑NNReal.pi := by
    have hsub : H '' R_set ⊆ closedBall (0 : ℂ) M := by rintro _ ⟨w, hw, rfl⟩; exact h43 ⟨exp w, h3 hw, rfl⟩
    exact (MeasureTheory.measure_mono hsub).trans_eq (Complex.volume_closedBall 0 M)
   have hmp := Complex.volume_preserving_equiv_real_prod.symm; have hemb := measurableEquivRealProd.symm.measurableEmbedding
   have h67 : ∫⁻ w in R_set, ENNReal.ofReal (‖deriv h (exp w) * exp w‖ ^ 2) ∂volume =
    ∫⁻ x in Ioo (Real.log ε) (Real.log r),
     ∫⁻ y in Ioo (0 : ℝ) (2 * π),
      ENNReal.ofReal (‖deriv h (exp ((x : ℂ) + (y : ℂ) * I)) *
       exp ((x : ℂ) + (y : ℂ) * I)‖ ^ 2) ∂volume ∂volume := by
    have h1 := hmp.setLIntegral_comp_emb hemb
     (fun w ↦ ENNReal.ofReal (‖deriv h (exp w) * exp w‖ ^ 2)) S_rect
    rw [← h1]
    have h41 : ContinuousOn (fun p : ℝ × ℝ ↦ ENNReal.ofReal (‖deriv h (exp (measurableEquivRealProd.symm p)) * exp (measurableEquivRealProd.symm p)‖ ^ 2)) S_rect := by
     have h40 : ContinuousOn (deriv h) (ball (0 : ℂ) 1 \ {0}) := ((hh_diff.analyticOnNhd (iob.sdiff isClosed_singleton)).deriv).continuousOn
     have h7 : Continuous measurableEquivRealProd.symm := Complex.equivRealProdCLM.symm.continuous
     have h34 : MapsTo (fun p : ℝ × ℝ ↦ exp (measurableEquivRealProd.symm p))
      S_rect (ball (0 : ℂ) 1 \ {0}) :=
      fun p hp ↦ h10 (h3 ⟨p, hp, rfl⟩)
     have hcomp := (h40.comp (continuous_exp.continuousOn.comp h7.continuousOn
      (mapsTo_univ _ _)) h34).mul
      (continuous_exp.continuousOn.comp h7.continuousOn (mapsTo_univ _ _))
     exact ENNReal.continuous_ofReal.comp_continuousOn ((continuous_norm.comp_continuousOn hcomp).pow 2)
    have hmeas : AEMeasurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (‖deriv h (exp (measurableEquivRealProd.symm p)) *
      exp (measurableEquivRealProd.symm p)‖ ^ 2))
     ((volume.prod volume).restrict S_rect) :=
     h41.aemeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.setLIntegral_prod _ hmeas]; refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
    have hxy : measurableEquivRealProd.symm (x, y) = (x : ℂ) + (y : ℂ) * I := by apply Complex.ext <;> simp [measurableEquivRealProd_symm_apply]
    rw [hxy]
   have hinner : ∀ x ∈ Ioo (Real.log ε) (Real.log r),
    ENNReal.ofReal (2 * π * (Real.exp (-2 * x) + ‖b₁‖ ^ 2 * Real.exp (2 * x))) ≤
    ∫⁻ y in Ioo (0 : ℝ) (2 * π),
     ENNReal.ofReal (‖deriv h (exp ((x : ℂ) + (y : ℂ) * I)) *
      exp ((x : ℂ) + (y : ℂ) * I)‖ ^ 2) ∂volume := by
    intro x ⟨hx1, hx2⟩; let ρ : ℝ := Real.exp x; have hρ0 : 0 < ρ := Real.exp_pos x; have hρ1 : ρ < 1 := lt_trans ((Real.exp_lt_exp.mpr hx2).trans_eq (Real.exp_log hr0)) hr1
    let ζ : ℝ → ℂ := fun y ↦ (ρ : ℂ) * exp ((y : ℂ) * I)
    have hζ_eq : ∀ y : ℝ, exp ((x : ℂ) + (y : ℂ) * I) = ζ y := fun y ↦ by
     dsimp only [ζ, ρ]; rw [exp_add, Complex.ofReal_exp]
    have hζ_mem : ∀ y : ℝ, ζ y ∈ ball (0 : ℂ) 1 \ {0} := fun y ↦ by
     refine ⟨mb0.mpr ?_, mul_ne_zero (by exact_mod_cast hρ0.ne') (exp_ne_zero _)⟩
     rw [norm_mul, nR, aop hρ0, neom, mul_one]; exact hρ1
    let P : ℝ → ℂ := fun y ↦ -(ζ y)⁻¹ + b₁ * ζ y; let E : ℝ → ℂ := fun y ↦ (ζ y) ^ 3 * qtilde (ζ y)
    have hG_eq : ∀ y : ℝ,
     deriv h (exp ((x : ℂ) + (y : ℂ) * I)) * exp ((x : ℂ) + (y : ℂ) * I) =
      P y + E y := fun y ↦ by
     rw [hζ_eq y, mul_comm, h23 (ζ y) (hζ_mem y)]
    have h48 : ∀ y : ℝ, ‖P y‖ ^ 2 + 2 * (starRingEnd ℂ (P y) * E y).re ≤ ‖P y + E y‖ ^ 2 := by
     intro y
     have hexp : ‖P y + E y‖ ^ 2 = ‖P y‖ ^ 2 + 2 * (starRingEnd ℂ (P y) * E y).re + ‖E y‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]; simp only [normSq_apply, add_re, add_im, mul_re, conj_re, conj_im]; ring
     linarith [sq_nonneg ‖E y‖]
    have h33 : Continuous (fun y : ℝ ↦ qtilde (ζ y)) := by refine h5.continuousOn.comp_continuous (by fun_prop) fun y ↦ (hζ_mem y).1
    have h4 : Continuous P := by
     have hinv : Continuous (fun y : ℝ ↦ (ζ y)⁻¹) :=
      (by fun_prop : Continuous ζ).inv₀ fun y ↦ (hζ_mem y).2
     exact hinv.neg.add (continuous_const.mul (by fun_prop))
    have h6 : Continuous E := ((by fun_prop : Continuous ζ).pow 3).mul h33
    have h53 : ∫ y in (0 : ℝ)..(2 * π), ‖P y‖ ^ 2 = 2 * π * (ρ⁻¹ ^ 2 + ‖b₁‖ ^ 2 * ρ ^ 2) := by
     have h71 : ∀ y : ℝ, ‖P y‖ ^ 2 = ρ⁻¹ ^ 2 + ‖b₁‖ ^ 2 * ρ ^ 2 - 2 * (b₁ * exp (((2 : ℤ) : ℂ) * (y : ℂ) * I)).re := by
      intro y
      have h1 : ‖P y‖ ^ 2 = ‖-(ζ y)⁻¹‖ ^ 2 + ‖b₁ * ζ y‖ ^ 2 + 2 * (starRingEnd ℂ (-(ζ y)⁻¹) * (b₁ * ζ y)).re := by
       dsimp only [P]; rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]; simp only [normSq_apply, add_re, add_im, mul_re, conj_re, conj_im]; ring
      have hnorm_ζ : ‖ζ y‖ = ρ := by dsimp only [ζ]; rw [norm_mul, nR, aop hρ0, neom, mul_one]
      have h45 : ‖-(ζ y)⁻¹‖ ^ 2 = ρ⁻¹ ^ 2 := by rw [norm_neg, norm_inv, hnorm_ζ]
      have hterm2 : ‖b₁ * ζ y‖ ^ 2 = ‖b₁‖ ^ 2 * ρ ^ 2 := by rw [norm_mul, hnorm_ζ, mul_pow]
      have hconj_ζ : starRingEnd ℂ (ζ y)⁻¹ = ((ρ⁻¹ : ℝ) : ℂ) * exp ((y : ℂ) * I) := by
       dsimp only [ζ]; rw [mul_inv, map_mul, map_inv₀, conj_ofReal, ← exp_neg, ← exp_conj, map_neg, map_mul, conj_ofReal, conj_I, mul_neg, neg_neg, ofReal_inv]
      have h59 : starRingEnd ℂ (-(ζ y)⁻¹) * (b₁ * ζ y) = -(b₁ * exp (((2 : ℤ) : ℂ) * (y : ℂ) * I)) := by
       rw [map_neg, hconj_ζ]; dsimp only [ζ]
       have hρinv : ((ρ⁻¹ : ℝ) : ℂ) * (ρ : ℂ) = 1 := by rw [← ofReal_mul, inv_mul_cancel₀ hρ0.ne', ofReal_one]
       have h69 : exp ((y : ℂ) * I) * exp ((y : ℂ) * I) = exp (((2 : ℤ) : ℂ) * (y : ℂ) * I) := by rw [← exp_add]; congr 1; push_cast; ring
       calc -(((ρ⁻¹ : ℝ) : ℂ) * exp ((y : ℂ) * I)) * (b₁ * ((ρ : ℂ) * exp ((y : ℂ) * I)))
           = -(b₁ * (((ρ⁻¹ : ℝ) : ℂ) * (ρ : ℂ)) *
               (exp ((y : ℂ) * I) * exp ((y : ℂ) * I))) := by ring
         _ = -(b₁ * exp (((2 : ℤ) : ℂ) * (y : ℂ) * I)) := by rw [hρinv, mul_one, h69]
      rw [h1, h45, hterm2, h59, neg_re]; ring
     simp_rw [h71]
     have hc1 : IntervalIntegrable (fun _ : ℝ ↦ ρ⁻¹ ^ 2 + ‖b₁‖ ^ 2 * ρ ^ 2) volume 0 (2 * π) := intervalIntegrable_const
     have hc2 : IntervalIntegrable (fun y : ℝ ↦ 2 * (b₁ * exp (((2 : ℤ) : ℂ) * (y : ℂ) * I)).re)
      volume 0 (2 * π) := (by fun_prop : Continuous _).intervalIntegrable _ _
     rw [intervalIntegral.integral_sub hc1 hc2, intervalIntegral.integral_const, smul_eq_mul, sub_zero, intervalIntegral.integral_const_mul]
     have h32 : ∫ y in (0 : ℝ)..(2 * π), (b₁ * exp (((2 : ℤ) : ℂ) * (y : ℂ) * I)).re = 0 := by
      have h1 := (Complex.reCLM.intervalIntegral_comp_comm
       ((by fun_prop : Continuous (fun y : ℝ ↦ b₁ * exp (((2 : ℤ) : ℂ) * (y : ℂ) * I))).intervalIntegrable (μ := volume) 0 (2 * π)))
      simp only [Complex.reCLM_apply] at h1
      rw [h1, intervalIntegral.integral_const_mul, integral_cexp_int_mul_I (2 : ℤ),
       if_neg (by norm_num), mul_zero, zero_re]
     rw [h32, mul_zero, sub_zero]
    have h15 : ∫ y in (0 : ℝ)..(2 * π), (starRingEnd ℂ (P y) * E y).re = 0 := by
     have h24 : Continuous (fun y : ℝ ↦ starRingEnd ℂ (P y) * E y) := (Complex.continuous_conj.comp h4).mul h6
     have h1 := Complex.reCLM.intervalIntegral_comp_comm
      (h24.intervalIntegrable (μ := volume) 0 (2 * π))
     simp only [Complex.reCLM_apply] at h1; rw [h1]
     suffices hzero : ∫ y in (0 : ℝ)..(2 * π), starRingEnd ℂ (P y) * E y = 0 by
      rw [hzero, zero_re]
     have hconj_ζ : ∀ y : ℝ, starRingEnd ℂ (ζ y) = ((ρ ^ 2 : ℝ) : ℂ) * (ζ y)⁻¹ := fun y ↦ by
      dsimp only [ζ]; rw [map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg, exp_neg, mul_inv]
      have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
      push_cast; field_simp [hρc]
     have h19 : ∀ y : ℝ, starRingEnd ℂ (ζ y)⁻¹ = ((ρ⁻¹ ^ 2 : ℝ) : ℂ) * ζ y := fun y ↦ by
      dsimp only [ζ]; rw [map_inv₀, map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg, exp_neg, mul_inv, inv_inv]
      have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
      push_cast; field_simp [hρc]
     have h14 : ∀ y : ℝ, starRingEnd ℂ (P y) * E y =
      (I : ℂ)⁻¹ * (((-((ρ⁻¹ ^ 2 : ℝ) : ℂ) * (ζ y) ^ 3 + starRingEnd ℂ b₁ * ((ρ ^ 2 : ℝ) : ℂ) * (ζ y)) * qtilde (ζ y)) *
       (deriv (circleMap 0 ρ) y)) := by
      intro y
      have hcm : circleMap 0 ρ y = ζ y := by simp [circleMap, ζ]
      have hdcm : deriv (circleMap 0 ρ) y = ζ y * I := by rw [deriv_circleMap, hcm]
      rw [hdcm]; dsimp only [P, E]; rw [map_add, map_neg, map_mul, h19 y, hconj_ζ y]; have hζ0 : ζ y ≠ 0 := (hζ_mem y).2; field_simp [I_ne_zero, hζ0]
     simp_rw [h14]
     rw [intervalIntegral.integral_const_mul]
     have h60 : ∫ y in (0 : ℝ)..(2 * π),
      (((-((ρ⁻¹ ^ 2 : ℝ) : ℂ) * (ζ y) ^ 3 + starRingEnd ℂ b₁ * ((ρ ^ 2 : ℝ) : ℂ) * (ζ y)) * qtilde (ζ y)) * deriv (circleMap 0 ρ) y) =
      ∮ z in C(0, ρ), ((-((ρ⁻¹ ^ 2 : ℝ) : ℂ) * z ^ 3 +
       starRingEnd ℂ b₁ * ((ρ ^ 2 : ℝ) : ℂ) * z) * qtilde z) := by
      simp only [circleIntegral, circleMap, zero_add, smul_eq_mul, ζ]; congr 1; ext y; ring
     rw [h60]; have hcb_sub : closedBall (0 : ℂ) ρ ⊆ ball (0 : ℂ) 1 := csb hρ1
     have h8 : DOn (fun z : ℂ ↦ (-((ρ⁻¹ ^ 2 : ℝ) : ℂ) * z ^ 3 +
       starRingEnd ℂ b₁ * ((ρ ^ 2 : ℝ) : ℂ) * z) * qtilde z) (ball 0 1) :=
      ((((dOnC _).mul (dOnI.pow 3)).add ((dOnC _).mul dOnI))).mul h5
     have h21 := Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable (s := ∅)
      hρ0.le Set.countable_empty (h8.continuousOn.mono hcb_sub)
      fun z hz ↦ h8.differentiableAt (iob.mem_nhds (hcb_sub (bscb hz.1)))
     rw [h21, mul_zero]
    have h13 : 2 * π * (Real.exp (-2 * x) + ‖b₁‖ ^ 2 * Real.exp (2 * x)) ≤ ∫ y in (0 : ℝ)..(2 * π), ‖P y + E y‖ ^ 2 := by
     have hexp_eq : ρ⁻¹ ^ 2 + ‖b₁‖ ^ 2 * ρ ^ 2 = Real.exp (-2 * x) + ‖b₁‖ ^ 2 * Real.exp (2 * x) := by dsimp only [ρ]; rw [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 2; ring
     rw [← hexp_eq, ← h53]
     have h1 : ∫ y in (0 : ℝ)..(2 * π), (‖P y‖ ^ 2 + 2 * (starRingEnd ℂ (P y) * E y).re) = ∫ y in (0 : ℝ)..(2 * π), ‖P y‖ ^ 2 := by
      have hi1 : IntervalIntegrable (fun y : ℝ ↦ ‖P y‖ ^ 2) volume 0 (2 * π) := ((continuous_norm.comp h4).pow 2).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun y : ℝ ↦ 2 * (starRingEnd ℂ (P y) * E y).re) volume 0 (2 * π) := (continuous_const.mul (continuous_re.comp ((Complex.continuous_conj.comp h4).mul h6))).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul, h15, mul_zero, add_zero]
     rw [← h1]
     exact intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (((continuous_norm.comp h4).pow 2).add (continuous_const.mul (continuous_re.comp ((Complex.continuous_conj.comp h4).mul h6)))
       |>.intervalIntegrable _ _)
      (((continuous_norm.comp (h4.add h6)).pow 2).intervalIntegrable _ _)
      fun y _ ↦ h48 y
    have h38 : IntegrableOn (fun y : ℝ ↦ ‖P y + E y‖ ^ 2) (Set.Ioc 0 (2 * π)) volume := ((continuous_norm.comp (h4.add h6)).pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h22 : ENNReal.ofReal (∫ y in (0 : ℝ)..(2 * π), ‖P y + E y‖ ^ 2) = ∫⁻ y in Ioo (0 : ℝ) (2 * π), ENNReal.ofReal (‖P y + E y‖ ^ 2) ∂volume := by
     rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, MeasureTheory.restrict_Ioo_eq_restrict_Ioc, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal h38 (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    calc ENNReal.ofReal (2 * π * (Real.exp (-2 * x) + ‖b₁‖ ^ 2 * Real.exp (2 * x)))
        ≤ ENNReal.ofReal (∫ y in (0 : ℝ)..(2 * π), ‖P y + E y‖ ^ 2) :=
          ENNReal.ofReal_le_ofReal h13
      _ = ∫⁻ y in Ioo (0 : ℝ) (2 * π), ENNReal.ofReal (‖P y + E y‖ ^ 2) ∂volume := h22
      _ = _ := MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun y _ ↦ by rw [hG_eq y]
   have h36 : Real.log ε < Real.log r := Real.log_lt_log hε0 hεr
   have h50 : ENNReal.ofReal (π * (ε⁻¹ ^ 2 - r⁻¹ ^ 2 + ‖b₁‖ ^ 2 * (r ^ 2 - ε ^ 2))) ≤ volume (H '' R_set) := by
    rw [h30, h67]
    have h70 : ∫ x in (Real.log ε)..(Real.log r),
     2 * π * (Real.exp (-2 * x) + ‖b₁‖ ^ 2 * Real.exp (2 * x)) =
     π * (ε⁻¹ ^ 2 - r⁻¹ ^ 2 + ‖b₁‖ ^ 2 * (r ^ 2 - ε ^ 2)) := by
     let F_ant : ℝ → ℝ := fun x ↦ π * (-Real.exp (-2 * x) + ‖b₁‖ ^ 2 * Real.exp (2 * x))
     have hFd : ∀ x ∈ uIcc (Real.log ε) (Real.log r), HasDerivAt F_ant (2 * π * (Real.exp (-2 * x) + ‖b₁‖ ^ 2 * Real.exp (2 * x))) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ ↦ -Real.exp (-2 * t)) (2 * Real.exp (-2 * x)) x := by
       have hlin : HasDerivAt (fun t : ℝ ↦ (-2 : ℝ) * t) (-2) x := by simpa using (hasDerivAt_id x).const_mul (-2 : ℝ)
       exact ((hlin.exp).fun_neg).congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ ↦ ‖b₁‖ ^ 2 * Real.exp (2 * t))
       (‖b₁‖ ^ 2 * (2 * Real.exp (2 * x))) x := by
       have hlin : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) * t) 2 x := by simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
       exact ((hlin.exp).const_mul (‖b₁‖ ^ 2)).congr_deriv (by ring)
      exact ((h1.fun_add h2).const_mul π).congr_deriv (by ring)
     rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
     dsimp only [F_ant]
     have he1 : Real.exp (2 * Real.log r) = r ^ 2 := by rw [mul_comm, Real.exp_mul, Real.exp_log hr0]; norm_cast
     have he2 : Real.exp (2 * Real.log ε) = ε ^ 2 := by rw [mul_comm, Real.exp_mul, Real.exp_log hε0]; norm_cast
     have he3 : Real.exp (-2 * Real.log r) = r⁻¹ ^ 2 := by rw [show (-2 : ℝ) * Real.log r = -(2 * Real.log r) by ring, Real.exp_neg, he1, inv_pow]
     have he4 : Real.exp (-2 * Real.log ε) = ε⁻¹ ^ 2 := by rw [show (-2 : ℝ) * Real.log ε = -(2 * Real.log ε) by ring, Real.exp_neg, he2, inv_pow]
     rw [he1, he2, he3, he4]; ring
    have h52 : IntegrableOn (fun x : ℝ ↦ 2 * π * (Real.exp (-2 * x) + ‖b₁‖ ^ 2 * Real.exp (2 * x)))
     (Set.Ioc (Real.log ε) (Real.log r)) volume :=
     (by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h37 : ENNReal.ofReal (π * (ε⁻¹ ^ 2 - r⁻¹ ^ 2 + ‖b₁‖ ^ 2 * (r ^ 2 - ε ^ 2))) =
     ∫⁻ x in Ioo (Real.log ε) (Real.log r),
      ENNReal.ofReal (2 * π * (Real.exp (-2 * x) + ‖b₁‖ ^ 2 * Real.exp (2 * x))) ∂volume := by
     rw [← h70, intervalIntegral.integral_of_le h36.le, MeasureTheory.restrict_Ioo_eq_restrict_Ioc, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal h52
       (Eventually.of_forall fun _ ↦ by positivity)]
    rw [h37]; exact MeasureTheory.setLIntegral_mono' measurableSet_Ioo hinner
   have hcomb := h50.trans h29
   have h49 : (↑NNReal.pi : ENNReal) = ENNReal.ofReal π := by rw [ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le]; rfl
   rw [h49, ← ENNReal.ofReal_pow hM_pos.le, ← ENNReal.ofReal_mul (sq_nonneg M)] at hcomb; have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb
   have hdiv : ε⁻¹ ^ 2 - r⁻¹ ^ 2 + ‖b₁‖ ^ 2 * (r ^ 2 - ε ^ 2) ≤ M ^ 2 := by nlinarith [Real.pi_pos]
   have hM2 : M ^ 2 = ε⁻¹ ^ 2 + 2 * ‖b₁‖ + (‖b₁‖ ^ 2 + 2 * C) * ε ^ 2 + 2 * ‖b₁‖ * C * ε ^ 4 + C ^ 2 * ε ^ 6 := by dsimp only [M]; have hε_ne : ε ≠ 0 := hε0.ne'; field_simp [hε_ne]; ring
   linarith
  let f_lhs : ℝ → ℝ := fun ε ↦ ‖b₁‖ ^ 2 * (r ^ 2 - ε ^ 2) - r⁻¹ ^ 2; let f_rhs : ℝ → ℝ := fun ε ↦ 2 * ‖b₁‖ + (‖b₁‖ ^ 2 + 2 * C) * ε ^ 2 + 2 * ‖b₁‖ * C * ε ^ 4 + C ^ 2 * ε ^ 6
  have ht_l : Tendsto f_lhs (𝓝[>] 0) (𝓝 (‖b₁‖ ^ 2 * r ^ 2 - r⁻¹ ^ 2)) := by
   have hc : Continuous f_lhs := by fun_prop
   simpa [f_lhs] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have ht_r : Tendsto f_rhs (𝓝[>] 0) (𝓝 (2 * ‖b₁‖)) := by
   have hc : Continuous f_rhs := by fun_prop
   simpa [f_rhs] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f_lhs ε ≤ f_rhs ε := by have hδ : 0 < min (r / 2) (1 / (K + 1)) := lt_min (by positivity) (by positivity); filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε; exact h18 ε hε.1 hε.2
  exact le_of_tendsto_of_tendsto ht_l ht_r hev
 have hb₁_ineq : ‖b₁‖ ^ 2 - 1 ≤ 2 * ‖b₁‖ := by
  have ht : Tendsto (fun r : ℝ ↦ ‖b₁‖ ^ 2 * r ^ 2 - r⁻¹ ^ 2) (𝓝[<] 1) (𝓝 (‖b₁‖ ^ 2 - 1)) := by
   have hc : ContinuousAt (fun r : ℝ ↦ ‖b₁‖ ^ 2 * r ^ 2 - r⁻¹ ^ 2) 1 := (continuousAt_const.mul (continuousAt_id.pow 2)).sub ((continuousAt_id.inv₀ one_ne_zero).pow 2); simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), ‖b₁‖ ^ 2 * r ^ 2 - r⁻¹ ^ 2 ≤ 2 * ‖b₁‖ := by
   filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with r hr
   exact h35 r hr.1 hr.2
  exact le_of_tendsto ht hev
 have hb₁_le : ‖b₁‖ ≤ 5 / 2 := by nlinarith [sq_nonneg (‖b₁‖ - 1)]
 have hnorm_b₁ : ‖b₁‖ = (1 / 2 : ℝ) * ‖tc g 2‖ := by rw [hb₁_eq, norm_mul, norm_neg, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
 linarith

lemma norm_log_deriv_le {g : ℂ → ℂ} (hg : ClassS g) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
 ‖deriv (deriv g) z₀ / deriv g z₀‖ ≤ 12 / (1 - ‖z₀‖) := by
 rcases hg with ⟨hg_diff, hg_inj, hg0, hg'0⟩; have hz₀_lt : ‖z₀‖ < 1 := mb0.mp hz₀
 have hnz₀_lt : ‖-z₀‖ < 1 := by simpa using hz₀_lt
 have h7 : deriv g z₀ ≠ 0 := deriv_ne_zero_of_injOn iob hg_diff hg_inj hz₀; let α : ℂ := ((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ)
 have hα_pos : 0 < 1 - ‖z₀‖ ^ 2 := by nlinarith [nnn z₀]
 have hα_ne : α ≠ 0 := by dsimp only [α]; exact_mod_cast hα_pos.ne'
 let denom : ℂ := α * deriv g z₀; have h3 : denom ≠ 0 := mul_ne_zero hα_ne h7; let T : ℂ → ℂ := dAut (-z₀); let G : ℂ → ℂ := fun w ↦ (g (T w) - g z₀) / denom
 have hT0 : T 0 = z₀ := by simp [T, dAut]
 have h2 : ∀ w ∈ ball (0 : ℂ) 1, HasDerivAt T (α / (1 + starRingEnd ℂ z₀ * w) ^ 2) w := by intro w hw; have hd := diskAut_hasDerivAt hnz₀_lt (mb0.mp hw); simpa [T, α, map_neg, neg_mul, sub_neg_eq_add] using hd
 have hT'_0 : deriv T 0 = α := by have h := (h2 0 (mbs zlt1)).deriv; simpa using h
 have h5 : ClassS G := by
  refine ⟨(((hg_diff.comp (diskAut_differentiableOn hnz₀_lt) (diskAut_mapsTo hnz₀_lt)).sub (dOnC _)).div_const _), ?_, ?_, ?_⟩
  · intro w₁ hw₁ w₂ hw₂ heq; have h1 := sub_left_inj.mp ((div_left_inj' h3).mp heq); exact diskAut_injOn hnz₀_lt hw₁ hw₂ (hg_inj (diskAut_mapsTo hnz₀_lt hw₁) (diskAut_mapsTo hnz₀_lt hw₂) h1)
  · simp [G, hT0]
  · have hd1 : HasDerivAt (fun w ↦ g (T w)) (deriv g z₀ * α) 0 := by
     have hgd : HasDerivAt g (deriv g z₀) (T 0) := by rw [hT0]; exact (hg_diff.differentiableAt (iob.mem_nhds hz₀)).hasDerivAt
     have hTd : HasDerivAt T α 0 := by simpa using h2 0 (mbs zlt1)
     exact hgd.comp 0 hTd
    have hd2 : HasDerivAt G ((deriv g z₀ * α) / denom) 0 := (hd1.sub_const _).div_const _; rw [hd2.deriv, mul_comm]; exact div_self h3
 have h4 : tc G 2 = (α / 2) * (deriv (deriv g) z₀ / deriv g z₀) - starRingEnd ℂ z₀ := by
  have h6 : ∀ w ∈ ball (0 : ℂ) 1, deriv G w = (deriv g (T w) * (α / (1 + starRingEnd ℂ z₀ * w) ^ 2)) / denom := by
   intro w hw; have hgd := (hg_diff.differentiableAt (iob.mem_nhds (diskAut_mapsTo hnz₀_lt hw))).hasDerivAt; exact (((hgd.comp w (h2 w hw)).sub_const _).div_const _).deriv
  have hev : deriv G =ᶠ[𝓝 0] fun w ↦
   (deriv g (T w) * (α / (1 + starRingEnd ℂ z₀ * w) ^ 2)) / denom :=
   Filter.eventuallyEq_of_mem (iob.mem_nhds (mbs zlt1)) h6
  have hd_g' : HasDerivAt (fun w ↦ deriv g (T w)) (deriv (deriv g) z₀ * α) 0 := by
   have hg'd : HasDerivAt (deriv g) (deriv (deriv g) z₀) (T 0) := by rw [hT0]; exact ((hg_diff.analyticOnNhd iob z₀ hz₀).deriv.differentiableAt).hasDerivAt
   exact hg'd.comp 0 (by simpa using h2 0 (mbs zlt1))
  have h8 : HasDerivAt (fun w ↦ α / (1 + starRingEnd ℂ z₀ * w) ^ 2)
   (-2 * α * starRingEnd ℂ z₀) 0 := by
   have hden_d : HasDerivAt (fun w : ℂ ↦ (1 + starRingEnd ℂ z₀ * w) ^ 2) (2 * starRingEnd ℂ z₀) 0 := by
    have hlin : HasDerivAt (fun w : ℂ ↦ 1 + starRingEnd ℂ z₀ * w) (starRingEnd ℂ z₀) 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (starRingEnd ℂ z₀)).const_add 1
    simpa [pow_one] using hlin.fun_pow 2
   have hq := (hasDerivAt_const (0 : ℂ) α).div hden_d (by simp); exact hq.congr_deriv (by simp; ring)
  have hprod := (hd_g'.fun_mul h8).div_const denom
  have hd2 : iteratedDeriv 2 G 0 = ((deriv (deriv g) z₀ * α) * α + deriv g z₀ * (-2 * α * starRingEnd ℂ z₀)) / denom := by rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]; simpa [hT0] using hprod.deriv
  rw [tcoeff_def, hd2]; dsimp only [denom]; norm_num [Nat.factorial]; field_simp [hα_ne, h7]; ring
 have hle5 := norm_tcoeff_two_le_five h5; rw [h4] at hle5
 have htri : ‖(α / 2) * (deriv (deriv g) z₀ / deriv g z₀)‖ ≤ 6 := by
  have hsub : ‖(α / 2) * (deriv (deriv g) z₀ / deriv g z₀)‖ - ‖starRingEnd ℂ z₀‖ ≤ ‖(α / 2) * (deriv (deriv g) z₀ / deriv g z₀) - starRingEnd ℂ z₀‖ := norm_sub_norm_le _ _; rw [Complex.norm_conj] at hsub; linarith
 rw [norm_mul, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num,
  show ‖α‖ = 1 - ‖z₀‖ ^ 2 by
   dsimp only [α]; rw [nR, aop hα_pos]] at htri
 have h1m : 0 < 1 - ‖z₀‖ := by linarith
 have hfac : 1 - ‖z₀‖ ≤ 1 - ‖z₀‖ ^ 2 := by nlinarith [nnn z₀]
 rw [le_div_iff₀ h1m]
 have : ((1 - ‖z₀‖) / 2) * ‖deriv (deriv g) z₀ / deriv g z₀‖ ≤ 6 :=
  le_trans (mul_le_mul_of_nonneg_right (by linarith) (nnn _)) htri
 linarith

lemma norm_cexp_sub_one_le (w : ℂ) : ‖exp w - 1‖ ≤ Real.exp ‖w‖ - 1 := by
 have hftc : exp w - 1 = ∫ t in (0 : ℝ)..1, w * exp ((t : ℂ) * w) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ exp ((s : ℂ) * w)) (w * exp ((t : ℂ) * w)) t := by
   intro t _
   have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * w) w t := by simpa using (ofRealCLM.hasDerivAt (x := t)).mul_const w
   simpa [mul_comm] using hlin.cexp
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
   ((by fun_prop : Continuous _).intervalIntegrable 0 1)
  simpa only [ofReal_one, one_mul, ofReal_zero, zero_mul, exp_zero] using h.symm
 rw [hftc]
 have hreal : Real.exp ‖w‖ - 1 = ∫ t in (0 : ℝ)..1, ‖w‖ * Real.exp (t * ‖w‖) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ Real.exp (s * ‖w‖)) (‖w‖ * Real.exp (t * ‖w‖)) t := by
   intro t _
   have hlin : HasDerivAt (fun s : ℝ ↦ s * ‖w‖) ‖w‖ t := by simpa using (hasDerivAt_id t).mul_const ‖w‖
   simpa [mul_comm] using hlin.exp
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
   ((by fun_prop : Continuous _).intervalIntegrable 0 1)
  simpa only [one_mul, zero_mul, Real.exp_zero] using h.symm
 rw [hreal]
 refine (intervalIntegral.norm_integral_le_of_norm_le zle1 (f := fun t : ℝ ↦ w * exp ((t : ℂ) * w)) (g := fun t : ℝ ↦ ‖w‖ * Real.exp (t * ‖w‖)) (Eventually.of_forall fun t ht ↦ ?_)
  ((by fun_prop : Continuous _).intervalIntegrable 0 1))
 rw [norm_mul, norm_exp]; refine mll (Real.exp_le_exp.mpr ?_) (nnn w)
 calc ((t : ℂ) * w).re ≤ ‖(t : ℂ) * w‖ := re_le_norm _
   _ = t * ‖w‖ := by rw [norm_mul, nR, aonn ht.1.le]



/-! Part 1b: Koebe lower bound, Koebe 1/10, and Schwarz-Pick step -/

theorem koebe_deriv_lower_bound {g : ℂ → ℂ} (hg : ClassS g) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (1 - ‖w‖) ^ 12 ≤ ‖deriv g w‖ := by
  have hw_lt : ‖w‖ < 1 := mb0.mp hw
  let δ : ℝ := (1 - ‖w‖) / (2 * (‖w‖ + 1))
  have hδ_pos : 0 < δ := by
    have : 0 < 1 - ‖w‖ := by linarith
    positivity
  have h6 : ∀ t ∈ Ioo (-δ) (1 + δ), (t : ℂ) * w ∈ ball (0 : ℂ) 1 := by
    intro t ⟨ht1, ht2⟩
    rw [mb0, norm_mul, nR]
    have habs : |t| < 1 + δ := abs_lt.mpr ⟨by linarith, ht2⟩
    have hδ_le : δ * ‖w‖ ≤ (1 - ‖w‖) / 2 := by
      dsimp only [δ]
      have hpos : 0 < 2 * (‖w‖ + 1) := by positivity
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hpos two_pos]
      nlinarith [nnn w]
    have h1 : |t| * ‖w‖ ≤ (1 + δ) * ‖w‖ := mul_le_mul_of_nonneg_right habs.le (nnn w)
    linarith
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) * w ∈ ball (0 : ℂ) 1 := fun t ⟨ht0, ht1⟩ ↦
    h6 t ⟨by linarith, by linarith⟩
  let q : ℝ → ℂ := fun t ↦ w * (deriv (deriv g) ((t : ℂ) * w) / deriv g ((t : ℂ) * w))
  have h5 : ContinuousOn q (Ioo (-δ) (1 + δ)) := by
    have hg_an := hg.1.analyticOnNhd iob
    have h1 : ContinuousOn (fun t : ℝ ↦ deriv (deriv g) ((t : ℂ) * w)) (Ioo (-δ) (1 + δ)) :=
      hg_an.deriv.deriv.continuousOn.comp (continuous_ofReal.continuousOn.mul cOnC) h6
    have h2 : ContinuousOn (fun t : ℝ ↦ deriv g ((t : ℂ) * w)) (Ioo (-δ) (1 + δ)) :=
      hg_an.deriv.continuousOn.comp (continuous_ofReal.continuousOn.mul cOnC) h6
    exact cOnC.mul (h1.div h2 fun t ht ↦ deriv_ne_zero_of_injOn iob hg.1 hg.2.1 (h6 t ht))
  let I : ℝ → ℂ := fun t ↦ ∫ s in (0 : ℝ)..t, q s
  have hconst : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv g ((t : ℂ) * w) * exp (-I t) = 1 := by
    let φ : ℝ → ℂ := fun t ↦ deriv g ((t : ℂ) * w) * exp (-I t)
    have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ 0 t := by
      intro t ht
      have hgd : HasDerivAt (fun s : ℝ ↦ deriv g ((s : ℂ) * w)) (deriv (deriv g) ((t : ℂ) * w) * w) t := by
        have h1 : HasDerivAt (deriv g) (deriv (deriv g) ((t : ℂ) * w)) ((t : ℂ) * w) :=
          ((hg.1.analyticOnNhd iob _ (hseg t ht)).deriv.differentiableAt).hasDerivAt
        have h2 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * w) w t := by
          simpa using (ofRealCLM.hasDerivAt (x := t)).mul_const w
        exact h1.comp t h2
      have h8 : t ∈ Ioo (-δ) (1 + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hId : HasDerivAt I (q t) t := by
        have hcont_at : ContinuousAt q t := h5.continuousAt (isOpen_Ioo.mem_nhds h8)
        have h12 : uIcc (0 : ℝ) t ⊆ Ioo (-δ) (1 + δ) := fun s hs ↦ by
          rw [Set.uIcc_of_le ht.1] at hs
          exact ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩
        have hint : IntervalIntegrable q volume 0 t := (h5.mono h12).intervalIntegrable
        have h11 : StronglyMeasurableAtFilter q (𝓝 t) volume :=
          h5.stronglyMeasurableAtFilter isOpen_Ioo t h8
        exact intervalIntegral.integral_hasDerivAt_right hint h11 hcont_at
      have hEd : HasDerivAt (fun s : ℝ ↦ exp (-I s)) (exp (-I t) * (-q t)) t := (hId.fun_neg).cexp
      have hprod := hgd.fun_mul hEd
      refine hprod.congr_deriv ?_
      have hne : deriv g ((t : ℂ) * w) ≠ 0 := deriv_ne_zero_of_injOn iob hg.1 hg.2.1 (hseg t ht)
      dsimp only [q]
      field_simp [hne]
      ring
    intro t ht
    have h0 := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hφ_deriv s hs).hasFDerivAt.differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        have := (hφ_deriv s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_Icc zlt1 s hs)
        simpa using this)
      ht ⟨le_rfl, zle1⟩
    have hφ0 : φ 0 = 1 := by simp [φ, I, hg.2.2.2]
    exact h0.trans hφ0
  have hexp_eq : deriv g w = exp (I 1) := by
    have h1 := hconst 1 ⟨zle1, le_rfl⟩
    simp only [ofReal_one, one_mul] at h1
    calc deriv g w = (deriv g w * exp (-I 1)) * exp (I 1) := by
          rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
      _ = exp (I 1) := by rw [h1, one_mul]
  have h14 : ‖I 1‖ ≤ -12 * Real.log (1 - ‖w‖) := by
    have hreal : -12 * Real.log (1 - ‖w‖) = ∫ s in (0 : ℝ)..1, 12 * ‖w‖ / (1 - s * ‖w‖) := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ -12 * Real.log (1 - t * ‖w‖)) (12 * ‖w‖ / (1 - s * ‖w‖)) s := by
        intro s hs
        rw [Set.uIcc_of_le zle1] at hs
        have hpos : 0 < 1 - s * ‖w‖ := by nlinarith [hs.1, hs.2, nnn w]
        have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t * ‖w‖) (-‖w‖) s := by
          simpa using ((hasDerivAt_id s).mul_const ‖w‖).const_sub 1
        refine ((hlin.log hpos.ne').const_mul (-12)).congr_deriv ?_
        field_simp [hpos.ne']
      have hcont : ContinuousOn (fun s : ℝ ↦ 12 * ‖w‖ / (1 - s * ‖w‖)) (uIcc 0 1) := by
        refine cOnC.div (cOnC.sub (continuousOn_id.mul cOnC)) ?_
        intro s hs
        rw [Set.uIcc_of_le zle1] at hs
        nlinarith [hs.1, hs.2, nnn w]
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
      simpa using h.symm
    rw [hreal]
    refine intervalIntegral.norm_integral_le_of_norm_le zle1 (Eventually.of_forall fun s hs ↦ ?_) ?_
    · dsimp only [q]
      rw [norm_mul]
      have h1 := norm_log_deriv_le hg (hseg s ⟨hs.1.le, hs.2⟩)
      rw [norm_mul, nR, aonn hs.1.le] at h1
      calc ‖w‖ * ‖deriv (deriv g) ((s : ℂ) * w) / deriv g ((s : ℂ) * w)‖
          ≤ ‖w‖ * (12 / (1 - s * ‖w‖)) := mll h1 (nnn w)
        _ = 12 * ‖w‖ / (1 - s * ‖w‖) := by ring
    · refine (cOnC.div (cOnC.sub (continuousOn_id.mul cOnC)) ?_).intervalIntegrable
      intro s hs h0
      rw [Set.uIcc_of_le zle1] at hs
      simp only [Pi.sub_apply, Pi.mul_apply, id_eq] at h0
      nlinarith [hs.1, hs.2, nnn w]
  have h7 : Real.exp ‖I 1‖ ≤ (1 - ‖w‖)⁻¹ ^ 12 := by
    have h1m : 0 < 1 - ‖w‖ := by linarith
    calc Real.exp ‖I 1‖ ≤ Real.exp (-12 * Real.log (1 - ‖w‖)) := Real.exp_le_exp.mpr h14
      _ = (Real.exp (-Real.log (1 - ‖w‖))) ^ 12 := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ = (1 - ‖w‖)⁻¹ ^ 12 := by rw [Real.exp_neg, Real.exp_log h1m]
  rw [hexp_eq, norm_exp]
  have hre : -‖I 1‖ ≤ (I 1).re := neg_le_of_abs_le (arln _)
  calc (1 - ‖w‖) ^ 12 = ((1 - ‖w‖)⁻¹ ^ 12)⁻¹ := by rw [inv_pow, inv_inv]
    _ ≤ (Real.exp ‖I 1‖)⁻¹ := inv_anti₀ (Real.exp_pos _) h7
    _ = Real.exp (-‖I 1‖) := (Real.exp_neg _).symm
    _ ≤ Real.exp (I 1).re := Real.exp_le_exp.mpr hre

lemma koebe_tenth {g : ℂ → ℂ} (hg : ClassS g) :
    ball (0 : ℂ) (1 / 10) ⊆ g '' ball 0 1 := by
  intro w hw
  by_contra hnot
  have hw_ne : w ≠ 0 := by
    intro h0; subst h0; exact hnot ⟨0, mbs zlt1, hg.2.2.1⟩
  have hden : ∀ z ∈ ball (0 : ℂ) 1, w - g z ≠ 0 := fun z hz h0 ↦
    hnot ⟨z, hz, (sub_eq_zero.mp h0).symm⟩
  let h : ℂ → ℂ := fun z ↦ w * g z / (w - g z)
  have hh_diff : DOn h (ball 0 1) :=
    ((dOnC w).mul hg.1).div ((dOnC w).sub hg.1) hden
  have hh_inj : InjOn h (ball 0 1) := by
    intro z₁ hz₁ z₂ hz₂ heq
    dsimp only [h] at heq
    have hd1 := hden z₁ hz₁
    have hd2 := hden z₂ hz₂
    have hmul : w * g z₁ * (w - g z₂) = w * g z₂ * (w - g z₁) := by
      rwa [div_eq_div_iff hd1 hd2] at heq
    have hsq : w ^ 2 * (g z₁ - g z₂) = 0 := by linear_combination hmul
    have hgeq : g z₁ = g z₂ := sub_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_left (pow_ne_zero 2 hw_ne))
    exact hg.2.1 hz₁ hz₂ hgeq
  have hh0 : h 0 = 0 := by simp [h, hg.2.2.1]
  have hh'0 : deriv h 0 = 1 := by
    have hg0 : HasDerivAt g 1 0 := by
      have := (hg.1.differentiableAt (iob.mem_nhds (mbs zlt1))).hasDerivAt
      rwa [hg.2.2.2] at this
    have hnum : HasDerivAt (fun z ↦ w * g z) w 0 := by simpa using hg0.const_mul w
    have hden' : HasDerivAt (fun z ↦ w - g z) (-1) 0 := by simpa using hg0.const_sub w
    have hdiv := hnum.div hden' (by simp [hg.2.2.1, hw_ne])
    refine hdiv.deriv.trans ?_
    rw [hg.2.2.1, sub_zero, mul_zero, zero_mul, sub_zero, div_eq_one_iff_eq (pow_ne_zero 2 hw_ne)]
    ring
  have hhS : ClassS h := ⟨hh_diff, hh_inj, hh0, hh'0⟩
  have hprod_eq : ∀ z ∈ ball (0 : ℂ) 1, (w - g z) * h z = w * g z := fun z hz ↦ by
    dsimp only [h]; exact mul_div_cancel₀ _ (hden z hz)
  have htc_eq : tc (fun z ↦ (w - g z) * h z) 2 = tc (fun z ↦ w * g z) 2 :=
    tcoeff_congr (Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball 0 1, iob.mem_nhds (mbs zlt1), hprod_eq⟩) 2
  have hsubD : DOn (fun z ↦ w - g z) (ball 0 1) := (dOnC w).sub hg.1
  rw [tcoeff_mul zlt1 hsubD hh_diff 2, tcoeff_const_mul] at htc_eq
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at htc_eq
  have hwg0 : tc (fun z ↦ w - g z) 0 = w := by simp [tcoeff_zero, hg.2.2.1]
  have hwg1 : tc (fun z ↦ w - g z) 1 = -1 := by
    rw [tcoeff_one]
    have hg0 : HasDerivAt g 1 0 := by
      have := (hg.1.differentiableAt (iob.mem_nhds (mbs zlt1))).hasDerivAt
      rwa [hg.2.2.2] at this
    simpa using (hg0.const_sub w).deriv
  have hh_tc0 : tc h 0 = 0 := by rw [tcoeff_zero, hh0]
  have hh_tc1 : tc h 1 = 1 := by rw [tcoeff_one, hh'0]
  simp only [hwg0, hwg1, hh_tc0, hh_tc1, mul_zero, add_zero, neg_mul, one_mul] at htc_eq
  have hinv_eq : w⁻¹ = tc h 2 - tc g 2 := by
    have : w * (tc h 2 - tc g 2) = 1 := by linear_combination htc_eq
    exact (eq_inv_of_mul_eq_one_right this).symm
  have hbound : ‖w⁻¹‖ ≤ 10 := by
    rw [hinv_eq]
    calc ‖tc h 2 - tc g 2‖ ≤ ‖tc h 2‖ + ‖tc g 2‖ := norm_sub_le _ _
      _ ≤ 5 + 5 := add_le_add (norm_tcoeff_two_le_five hhS) (norm_tcoeff_two_le_five hg)
      _ = 10 := by norm_num
  rw [norm_inv] at hbound
  have hw_lt : ‖w‖ < 1 / 10 := mb0.mp hw
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have : (10 : ℝ) < ‖w‖⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num : (0 : ℝ) < 10) hw_pos]; linarith [hw_lt]
  linarith

lemma riemann_map_dist_lower_bound {V : Set ℂ} {F : ℂ → ℂ}
    (hF_diff : DOn F (ball 0 1)) (hF_maps : MapsTo F (ball 0 1) V)
    (hF_inj : InjOn F (ball 0 1)) (hF'0 : deriv F 0 ≠ 0) (hVc : Vᶜ.Nonempty) :
    ∀ z ∈ ball (0 : ℂ) 1, (‖deriv F 0‖ / 10) * (1 - ‖z‖) ^ 13 ≤ infDist (F z) Vᶜ := by
  intro z hz
  have hz_lt : ‖z‖ < 1 := mb0.mp hz
  have hr : 0 < 1 - ‖z‖ := by linarith
  let g : ℂ → ℂ := fun ζ ↦ (F ζ - F 0) / deriv F 0
  have hg_S : ClassS g := by
    refine ⟨(hF_diff.sub (dOnC _)).div_const _, ?_, by simp [g], ?_⟩
    · intro a ha b hb heq
      dsimp only [g] at heq
      have h1 : F a - F 0 = F b - F 0 := (div_left_inj' hF'0).mp heq
      exact hF_inj ha hb (sub_left_inj.mp h1)
    · have h1 := (hF_diff.differentiableAt (iob.mem_nhds (mbs zlt1))).hasDerivAt
      have h2 := (h1.sub_const (F 0)).div_const (deriv F 0)
      rw [h2.deriv, div_self hF'0]
  have hderiv_g : deriv g z = deriv F z / deriv F 0 := by
    have h1 := (hF_diff.differentiableAt (iob.mem_nhds hz)).hasDerivAt
    exact ((h1.sub_const (F 0)).div_const (deriv F 0)).deriv
  have hF'z_lb : ‖deriv F 0‖ * (1 - ‖z‖) ^ 12 ≤ ‖deriv F z‖ := by
    have hlb := koebe_deriv_lower_bound hg_S hz
    rw [hderiv_g, norm_div] at hlb
    have h0pos : 0 < ‖deriv F 0‖ := norm_pos_iff.mpr hF'0
    exact (le_div_iff₀ h0pos).mp hlb |> fun h ↦ by linarith
  have hF'z_ne : deriv F z ≠ 0 := deriv_ne_zero_of_injOn iob hF_diff hF_inj hz
  let r : ℝ := 1 - ‖z‖
  let d : ℂ := (r : ℂ) * deriv F z
  have hd_ne : d ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hF'z_ne
  have hmaps_aff : MapsTo (fun ζ : ℂ ↦ z + (r : ℂ) * ζ) (ball 0 1) (ball 0 1) := by
    intro ζ hζ
    rw [mb0] at hζ ⊢
    calc ‖z + (r : ℂ) * ζ‖ ≤ ‖z‖ + ‖(r : ℂ) * ζ‖ := norm_add_le _ _
      _ = ‖z‖ + r * ‖ζ‖ := by rw [norm_mul, nR, aop hr]
      _ < ‖z‖ + r * 1 := by nlinarith
      _ = 1 := by dsimp only [r]; ring
  let h : ℂ → ℂ := fun ζ ↦ (F (z + (r : ℂ) * ζ) - F z) / d
  have hh_diff : DOn h (ball 0 1) :=
    ((hF_diff.comp ((dOnC z).add ((dOnC (r : ℂ)).mul dOnI)) hmaps_aff).sub (dOnC _)).div_const d
  have hh_inj : InjOn h (ball 0 1) := by
    intro a ha b hb heq
    dsimp only [h] at heq
    have h1 := sub_left_inj.mp ((div_left_inj' hd_ne).mp heq)
    have h2 := hF_inj (hmaps_aff ha) (hmaps_aff hb) h1
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') (add_left_cancel h2)
  have hh0 : h 0 = 0 := by simp [h]
  have hh'0 : deriv h 0 = 1 := by
    have h1 : HasDerivAt (fun ζ : ℂ ↦ z + (r : ℂ) * ζ) (r : ℂ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)).const_add z
    have h2 : HasDerivAt F (deriv F z) (z + (r : ℂ) * 0) := by
      simpa using (hF_diff.differentiableAt (iob.mem_nhds hz)).hasDerivAt
    have h3 := ((h2.comp 0 h1).sub_const (F z)).div_const d
    refine h3.deriv.trans ?_
    dsimp only [d]
    rw [mul_comm, div_self (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hF'z_ne)]
  have hball_sub : ball (F z) (r * ‖deriv F z‖ / 10) ⊆ V := by
    intro y hy
    rw [mem_ball, dist_eq_norm] at hy
    have hmem : (y - F z) / d ∈ ball (0 : ℂ) (1 / 10) := by
      rw [mb0, norm_div, show ‖d‖ = r * ‖deriv F z‖ by rw [norm_mul, nR, aop hr]]
      have hdpos : 0 < r * ‖deriv F z‖ := mul_pos hr (norm_pos_iff.mpr hF'z_ne)
      rw [div_lt_iff₀ hdpos]
      linarith
    obtain ⟨ζ, hζ, hζ_eq⟩ := koebe_tenth ⟨hh_diff, hh_inj, hh0, hh'0⟩ hmem
    dsimp only [h] at hζ_eq
    have hy_eq : F (z + (r : ℂ) * ζ) = y := sub_left_inj.mp ((div_left_inj' hd_ne).mp hζ_eq)
    rw [← hy_eq]
    exact hF_maps (hmaps_aff hζ)
  have hinf : r * ‖deriv F z‖ / 10 ≤ infDist (F z) Vᶜ := by
    refine (le_infDist hVc).2 fun y hy ↦ ?_
    by_contra hlt
    push Not at hlt
    exact hy (hball_sub (by rwa [mem_ball, dist_comm]))
  calc (‖deriv F 0‖ / 10) * (1 - ‖z‖) ^ 13
      = r * (‖deriv F 0‖ * (1 - ‖z‖) ^ 12) / 10 := by dsimp only [r]; ring
    _ ≤ r * ‖deriv F z‖ / 10 := by
        have := mul_le_mul_of_nonneg_left hF'z_lb hr.le
        linarith
    _ ≤ infDist (F z) Vᶜ := hinf

lemma schwarz_step {V : Set ℂ} (hV : IsOpen V) (hVc : Vᶜ.Nonempty)
    {ψ : ℂ → ℂ} (hψ_diff : DOn ψ V) (hψ_maps : MapsTo ψ V (ball 0 1))
    {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ V) (hdist : ‖w₂ - w₁‖ ≤ infDist w₁ Vᶜ / 2) :
    w₂ ∈ V ∧ (1 / 3 : ℝ) * (1 - ‖ψ w₁‖ ^ 2) ≤ 1 - ‖ψ w₂‖ ^ 2 := by
  have hr_pos : 0 < infDist w₁ Vᶜ := (hV.isClosed_compl.notMem_iff_infDist_pos hVc).mp (by simpa using hw₁)
  set r : ℝ := infDist w₁ Vᶜ
  have hball_V : ball w₁ r ⊆ V := fun y hy ↦ by
    by_contra hyc
    have := infDist_le_dist_of_mem (x := w₁) (show y ∈ Vᶜ from hyc)
    rw [mem_ball, dist_comm] at hy
    linarith
  have hw₂ : w₂ ∈ V := hball_V (by rw [mem_ball, dist_eq_norm]; linarith)
  refine ⟨hw₂, ?_⟩
  set a : ℂ := ψ w₁
  set b : ℂ := ψ w₂
  have ha : ‖a‖ < 1 := mb0.mp (hψ_maps hw₁)
  have hb : ‖b‖ < 1 := mb0.mp (hψ_maps hw₂)
  let f : ℂ → ℂ := fun ζ ↦ dAut a (ψ (w₁ + (r : ℂ) * ζ))
  have hmaps_aff : MapsTo (fun ζ : ℂ ↦ w₁ + (r : ℂ) * ζ) (ball 0 1) V := fun ζ hζ ↦ by
    refine hball_V ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, nR, aop hr_pos]
    nlinarith [mb0.mp hζ]
  have hf_diff : DOn f (ball 0 1) :=
    (diskAut_differentiableOn ha).comp
      (hψ_diff.comp ((dOnC w₁).add ((dOnC (r : ℂ)).mul dOnI)) hmaps_aff)
      (hψ_maps.comp hmaps_aff)
  have hf_maps : MapsTo f (ball 0 1) (ball 0 1) :=
    (diskAut_mapsTo ha).comp (hψ_maps.comp hmaps_aff)
  have hf0 : f 0 = 0 := by simp [f, dAut, a]
  set ζ₀ : ℂ := (w₂ - w₁) / (r : ℂ)
  have hζ₀_le : ‖ζ₀‖ ≤ 1 / 2 := by
    rw [norm_div, nR, aop hr_pos, div_le_iff₀ hr_pos]
    linarith
  have hζ₀_mem : ζ₀ ∈ ball (0 : ℂ) 1 := by rw [mb0]; linarith
  have hf_le : ‖f ζ₀‖ ≤ ‖ζ₀‖ := by
    exact Complex.norm_le_norm_of_mapsTo_ball hf_diff
      (fun x hx ↦ ball_subset_closedBall (hf_maps hx)) hf0 (mb0.mp hζ₀_mem)
  have hfζ₀ : f ζ₀ = dAut a b := by
    dsimp only [f, ζ₀, b]
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne'), add_sub_cancel]
  set u : ℂ := dAut a b
  have hu_le : ‖u‖ ≤ 1 / 2 := by rw [← hfζ₀]; exact hf_le.trans hζ₀_le
  have hu_lt : ‖u‖ < 1 := by linarith
  have hb_eq : b = dAut (-a) u := (diskAut_inv ha hb).symm
  have hden_ne : 1 + starRingEnd ℂ a * u ≠ 0 := by
    have := diskAut_den_ne_zero (a := -a) (z := u) (by rwa [norm_neg]) hu_lt
    simpa [map_neg] using this
  have hb_eq' : b = (u + a) / (1 + starRingEnd ℂ a * u) := by
    rw [hb_eq]; simp [dAut, map_neg, sub_neg_eq_add]
  have hnorm_id : ‖1 + starRingEnd ℂ a * u‖ ^ 2 - ‖u + a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖u‖ ^ 2) := by
    have h1 : ∀ z : ℂ, ((‖z‖ : ℝ) : ℂ) ^ 2 = z * starRingEnd ℂ z := fun z ↦ by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hC : (((‖1 + starRingEnd ℂ a * u‖ ^ 2 - ‖u + a‖ ^ 2 : ℝ) : ℂ)) =
        (((1 - ‖a‖ ^ 2) * (1 - ‖u‖ ^ 2) : ℝ) : ℂ) := by
      push_cast
      rw [h1 (1 + starRingEnd ℂ a * u), h1 (u + a), h1 a, h1 u]
      simp only [map_add, map_one, map_mul, Complex.conj_conj]
      ring
    exact Complex.ofReal_injective hC
  have h1mb : 1 - ‖b‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖u‖ ^ 2) / ‖1 + starRingEnd ℂ a * u‖ ^ 2 := by
    rw [hb_eq', norm_div, div_pow]
    have hpos : 0 < ‖1 + starRingEnd ℂ a * u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden_ne)
    rw [one_sub_div hpos.ne', hnorm_id]
  rw [h1mb]
  have hden_le : ‖1 + starRingEnd ℂ a * u‖ ≤ 3 / 2 := by
    calc ‖1 + starRingEnd ℂ a * u‖ ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ a * u‖ := norm_add_le _ _
      _ = 1 + ‖a‖ * ‖u‖ := by rw [norm_one, norm_mul, Complex.norm_conj]
      _ ≤ 1 + 1 * (1 / 2) := by nlinarith [nnn a, nnn u]
      _ = 3 / 2 := by norm_num
  have hden_sq_pos : 0 < ‖1 + starRingEnd ℂ a * u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden_ne)
  have hden_sq_le : ‖1 + starRingEnd ℂ a * u‖ ^ 2 ≤ 9 / 4 := by nlinarith [nnn (1 + starRingEnd ℂ a * u)]
  have h1ma_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [nnn a]
  have h1mu_ge : 3 / 4 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [nnn u]
  rw [le_div_iff₀ hden_sq_pos]
  nlinarith

noncomputable def w6 : ℂ := Complex.exp ((Real.pi / 3 : ℂ) * I)

noncomputable def kochMap : Fin 4 → ℂ → ℂ
  | 0 => fun z ↦ z / 3
  | 1 => fun z ↦ 1 / 3 + w6 * z / 3
  | 2 => fun z ↦ 1 / 3 + w6 / 3 + (starRingEnd ℂ w6) * z / 3
  | 3 => fun z ↦ 2 / 3 + z / 3

def kochCurve : Set ℂ :=
  closure (Set.range fun l : List (Fin 4) ↦ l.foldr (fun i w ↦ kochMap i w) 0)

lemma separated_by_open_of_isCompact {A B : Set ℂ} (hA : IsCompact A) (hB : IsCompact B)
    (h : Disjoint A B) :
    ∃ V₁ V₂ : Set ℂ, IsOpen V₁ ∧ IsOpen V₂ ∧ A ⊆ V₁ ∧ B ⊆ V₂ ∧ Disjoint V₁ V₂ :=
  SeparatedNhds.of_isCompact_isCompact hA hB h

/-! Part 2: Koch snowflake geometry, topology, and separation -/

lemma w6_eq : w6 = (1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * I := by
  unfold w6
  rw [Complex.exp_mul_I]
  have h : (Real.pi / 3 : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) := by push_cast; rfl
  have hc : Complex.cos (Real.pi / 3 : ℂ) = 1 / 2 := by
    rw [h, ← Complex.ofReal_cos, Real.cos_pi_div_three]
    norm_num
  have hs : Complex.sin (Real.pi / 3 : ℂ) = Real.sqrt 3 / 2 := by
    rw [h, ← Complex.ofReal_sin, Real.sin_pi_div_three]
    push_cast; rfl
  rw [hc, hs]

lemma w6_re : w6.re = 1 / 2 := by rw [w6_eq]; simp
lemma w6_im : w6.im = Real.sqrt 3 / 2 := by rw [w6_eq]; simp

lemma norm_w6 : ‖w6‖ = 1 := by
  unfold w6
  have : (Real.pi / 3 : ℂ) * I = ((Real.pi / 3 : ℝ) : ℂ) * I := by push_cast; rfl
  rw [this, norm_exp_ofReal_mul_I]

lemma conj_w6 : starRingEnd ℂ w6 = 1 - w6 := by
  apply Complex.ext
  · simp [w6_re]; norm_num
  · simp [w6_im]

lemma norm_one_sub_w6 : ‖(1 : ℂ) - w6‖ = 1 := by
  rw [← conj_w6, Complex.norm_conj, norm_w6]

lemma w6_ne : w6 ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_w6]; exact one_ne_zero

lemma conj_w6_ne : starRingEnd ℂ w6 ≠ 0 := by
  rw [← norm_ne_zero_iff, Complex.norm_conj, norm_w6]; exact one_ne_zero

lemma w6_sq : w6 ^ 2 = w6 - 1 := by
  have h : w6 * starRingEnd ℂ w6 = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_w6]; norm_num
  rw [conj_w6] at h
  linear_combination -h

lemma ex_fin3 {p : Fin 3 → Prop} : (∃ i, p i) ↔ (p 0 ∨ p 1) ∨ p 2 := by
  constructor
  · rintro ⟨i, hi⟩
    match i, hi with
    | 0, h => exact Or.inl (Or.inl h)
    | 1, h => exact Or.inl (Or.inr h)
    | 2, h => exact Or.inr h
  · rintro ((h | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

lemma ex_fin4 {p : Fin 4 → Prop} : (∃ i, p i) ↔ ((p 0 ∨ p 1) ∨ p 2) ∨ p 3 := by
  constructor
  · rintro ⟨i, hi⟩
    match i, hi with
    | 0, h => exact Or.inl (Or.inl (Or.inl h))
    | 1, h => exact Or.inl (Or.inl (Or.inr h))
    | 2, h => exact Or.inl (Or.inr h)
    | 3, h => exact Or.inr h
  · rintro (((h | h) | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩

noncomputable def z0 : ℂ := (1 + w6) / 3

lemma z0_re : z0.re = 1 / 2 := by
  unfold z0
  have : ((1 + w6) / 3).re = (1 + w6.re) / 3 := by simp
  rw [this, w6_re]; norm_num

lemma z0_im : z0.im = Real.sqrt 3 / 6 := by
  unfold z0
  have : ((1 + w6) / 3).im = w6.im / 3 := by simp
  rw [this, w6_im]; ring

def kochTri : Set ℂ :=
  {z : ℂ | 0 ≤ z.im ∧ Real.sqrt 3 * z.im ≤ z.re ∧ Real.sqrt 3 * z.im ≤ 1 - z.re}

lemma isClosed_kochTri : IsClosed kochTri := by
  unfold kochTri
  refine (isClosed_le continuous_const Complex.continuous_im).inter
    ((isClosed_le (continuous_const.mul Complex.continuous_im) Complex.continuous_re).inter
      (isClosed_le (continuous_const.mul Complex.continuous_im) (continuous_const.sub Complex.continuous_re)))

lemma convex_kochTri : Convex ℝ kochTri := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    nlinarith [hx.1, hy.1]
  · simp only [Complex.add_im, Complex.add_re, Complex.real_smul, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero]
    nlinarith [hx.2.1, hy.2.1]
  · simp only [Complex.add_im, Complex.add_re, Complex.real_smul, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero]
    nlinarith [hx.2.2, hy.2.2]

lemma zero_mem_kochTri : (0 : ℂ) ∈ kochTri := by
  refine ⟨by simp, by simp, by simp⟩

lemma one_mem_kochTri : (1 : ℂ) ∈ kochTri := by
  refine ⟨by simp, by simp, by simp⟩

lemma kochTri_subset_closedBall : kochTri ⊆ closedBall (1 / 2 : ℂ) (1 / 2) := by
  intro z hz
  rw [mem_closedBall, dist_eq_norm]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hre0 : 0 ≤ z.re := by nlinarith [hz.1, hz.2.1, Real.sqrt_nonneg 3]
  have hre1 : z.re ≤ 1 := by nlinarith [hz.1, hz.2.2, Real.sqrt_nonneg 3]
  have hsq_le : ‖z - 1 / 2‖ ^ 2 ≤ (1 / 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : (z - 1 / 2).re = z.re - 1 / 2 := by simp
    have him : (z - 1 / 2).im = z.im := by simp
    rw [hre, him]
    have him_sq : 3 * z.im ^ 2 ≤ (1 / 2 - |z.re - 1 / 2|) ^ 2 := by
      have hmin : Real.sqrt 3 * z.im ≤ 1 / 2 - |z.re - 1 / 2| := by
        rcases le_or_gt (z.re - 1 / 2) 0 with h | h
        · rw [abs_of_nonpos h]; linarith [hz.2.1]
        · rw [abs_of_pos h]; linarith [hz.2.2]
      have hnn : 0 ≤ Real.sqrt 3 * z.im := mul_nonneg (Real.sqrt_nonneg 3) hz.1
      nlinarith [hsq3]
    have habs_sq : |z.re - 1 / 2| ^ 2 = (z.re - 1 / 2) ^ 2 := sq_abs _
    have habs_le : |z.re - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg (z.re - 1 / 2)]
  nlinarith [nnn (z - 1 / 2)]

lemma kochTri_diam_le_one {x y : ℂ} (hx : x ∈ kochTri) (hy : y ∈ kochTri) : ‖x - y‖ ≤ 1 := by
  have hx' := mem_closedBall.mp (kochTri_subset_closedBall hx)
  have hy' := mem_closedBall.mp (kochTri_subset_closedBall hy)
  rw [dist_eq_norm] at hx' hy'
  calc ‖x - y‖ = ‖(x - 1 / 2) - (y - 1 / 2)‖ := by ring_nf
    _ ≤ ‖x - 1 / 2‖ + ‖y - 1 / 2‖ := norm_sub_le _ _
    _ ≤ 1 / 2 + 1 / 2 := add_le_add hx' hy'
    _ = 1 := by norm_num

lemma isCompact_kochTri : IsCompact kochTri :=
  (isCompact_closedBall (1 / 2 : ℂ) (1 / 2)).of_isClosed_subset isClosed_kochTri kochTri_subset_closedBall

lemma kochMap_mem_kochTri (i : Fin 4) {z : ℂ} (hz : z ∈ kochTri) : kochMap i z ∈ kochTri := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hz0 := hz.1
  have hz1 := hz.2.1
  have hz2 := hz.2.2
  have hre0 : 0 ≤ z.re := by nlinarith
  have hre1 : z.re ≤ 1 := by nlinarith
  fin_cases i
  · -- i = 0: z / 3
    simp only [kochMap, kochTri, mem_setOf_eq]
    have hre : (z / 3).re = z.re / 3 := by simp
    have him : (z / 3).im = z.im / 3 := by simp
    rw [hre, him]
    refine ⟨by linarith, by linarith, by linarith⟩
  · -- i = 1: 1/3 + w6 * z / 3
    simp only [kochMap, kochTri, mem_setOf_eq]
    have hre : (1 / 3 + w6 * z / 3).re = 1 / 3 + (z.re - Real.sqrt 3 * z.im) / 6 := by
      simp [w6_re, w6_im]; ring
    have him : (1 / 3 + w6 * z / 3).im = (Real.sqrt 3 * z.re + z.im) / 6 := by
      simp [w6_re, w6_im]; ring
    rw [hre, him]
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · -- i = 2: 1/3 + w6/3 + conj(w6) * z / 3
    simp only [kochMap, kochTri, mem_setOf_eq]
    have hre : (1 / 3 + w6 / 3 + (starRingEnd ℂ w6) * z / 3).re =
        1 / 2 + (z.re + Real.sqrt 3 * z.im) / 6 := by
      simp [w6_re, w6_im]; ring
    have him : (1 / 3 + w6 / 3 + (starRingEnd ℂ w6) * z / 3).im =
        Real.sqrt 3 / 6 + (-Real.sqrt 3 * z.re + z.im) / 6 := by
      simp [w6_re, w6_im]; ring
    rw [hre, him]
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · -- i = 3: 2/3 + z / 3
    simp only [kochMap, kochTri, mem_setOf_eq]
    have hre : (2 / 3 + z / 3).re = 2 / 3 + z.re / 3 := by simp
    have him : (2 / 3 + z / 3).im = z.im / 3 := by simp
    rw [hre, him]
    refine ⟨by linarith, by linarith, by linarith⟩

lemma kochMap_dist (i : Fin 4) (x y : ℂ) : dist (kochMap i x) (kochMap i y) = dist x y / 3 := by
  simp only [dist_eq_norm]
  fin_cases i
  · simp [kochMap, ← sub_div]
  · have : kochMap 1 x - kochMap 1 y = w6 * (x - y) / 3 := by simp [kochMap]; ring
    change ‖kochMap 1 x - kochMap 1 y‖ = ‖x - y‖ / 3
    rw [this, norm_div, norm_mul, norm_w6, one_mul]; norm_num
  · have : kochMap 2 x - kochMap 2 y = starRingEnd ℂ w6 * (x - y) / 3 := by simp [kochMap]; ring
    change ‖kochMap 2 x - kochMap 2 y‖ = ‖x - y‖ / 3
    rw [this, norm_div, norm_mul, Complex.norm_conj, norm_w6, one_mul]; norm_num
  · have : kochMap 3 x - kochMap 3 y = (x - y) / 3 := by simp [kochMap]; ring
    change ‖kochMap 3 x - kochMap 3 y‖ = ‖x - y‖ / 3
    rw [this, norm_div]; norm_num

lemma continuous_kochMap (i : Fin 4) : Continuous (kochMap i) := by
  fin_cases i <;> unfold kochMap <;> fun_prop

lemma kochMap_joins :
    kochMap 0 0 = 0 ∧ kochMap 0 1 = kochMap 1 0 ∧ kochMap 1 1 = kochMap 2 0 ∧
    kochMap 2 1 = kochMap 3 0 ∧ kochMap 3 1 = 1 := by
  refine ⟨by simp [kochMap], by simp [kochMap], by simp [kochMap], ?_, by simp [kochMap]; ring⟩
  simp only [kochMap, mul_one, mul_zero, zero_div, add_zero, conj_w6]
  ring

noncomputable def kochApprox : ℕ → Set ℂ
  | 0 => kochTri
  | n + 1 => ⋃ i : Fin 4, kochMap i '' kochApprox n

lemma kochApprox_succ_subset (n : ℕ) : kochApprox (n + 1) ⊆ kochApprox n := by
  induction n with
  | zero =>
    rintro z ⟨_, ⟨i, rfl⟩, w, hw, rfl⟩
    exact kochMap_mem_kochTri i hw
  | succ n ih =>
    rintro z ⟨_, ⟨i, rfl⟩, w, hw, rfl⟩
    exact Set.mem_iUnion.mpr ⟨i, w, ih hw, rfl⟩

lemma kochApprox_antitone : Antitone kochApprox :=
  antitone_nat_of_succ_le kochApprox_succ_subset

lemma isCompact_kochApprox (n : ℕ) : IsCompact (kochApprox n) := by
  induction n with
  | zero => exact isCompact_kochTri
  | succ n ih =>
    exact isCompact_iUnion fun i ↦ ih.image (continuous_kochMap i)

lemma zero_one_mem_kochApprox (n : ℕ) : (0 : ℂ) ∈ kochApprox n ∧ (1 : ℂ) ∈ kochApprox n := by
  induction n with
  | zero => exact ⟨zero_mem_kochTri, one_mem_kochTri⟩
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · exact Set.mem_iUnion.mpr ⟨0, 0, ih.1, kochMap_joins.1⟩
    · exact Set.mem_iUnion.mpr ⟨3, 1, ih.2, kochMap_joins.2.2.2.2⟩

lemma isConnected_kochApprox (n : ℕ) : IsConnected (kochApprox n) := by
  induction n with
  | zero => exact ⟨⟨0, zero_mem_kochTri⟩, convex_kochTri.isPreconnected⟩
  | succ n ih =>
    have hc : ∀ i : Fin 4, IsConnected (kochMap i '' kochApprox n) := fun i ↦
      ih.image _ (continuous_kochMap i).continuousOn
    have h01 : ((kochMap 0 '' kochApprox n) ∩ (kochMap 1 '' kochApprox n)).Nonempty :=
      ⟨kochMap 0 1, ⟨1, (zero_one_mem_kochApprox n).2, rfl⟩,
        ⟨0, (zero_one_mem_kochApprox n).1, kochMap_joins.2.1.symm⟩⟩
    have h12 : ((kochMap 1 '' kochApprox n) ∩ (kochMap 2 '' kochApprox n)).Nonempty :=
      ⟨kochMap 1 1, ⟨1, (zero_one_mem_kochApprox n).2, rfl⟩,
        ⟨0, (zero_one_mem_kochApprox n).1, kochMap_joins.2.2.1.symm⟩⟩
    have h23 : ((kochMap 2 '' kochApprox n) ∩ (kochMap 3 '' kochApprox n)).Nonempty :=
      ⟨kochMap 2 1, ⟨1, (zero_one_mem_kochApprox n).2, rfl⟩,
        ⟨0, (zero_one_mem_kochApprox n).1, kochMap_joins.2.2.2.1.symm⟩⟩
    have h01c : IsConnected (kochMap 0 '' kochApprox n ∪ kochMap 1 '' kochApprox n) :=
      IsConnected.union h01 (hc 0) (hc 1)
    have h012c : IsConnected ((kochMap 0 '' kochApprox n ∪ kochMap 1 '' kochApprox n) ∪
        kochMap 2 '' kochApprox n) :=
      IsConnected.union (h12.mono (Set.inter_subset_inter_left _ Set.subset_union_right)) h01c (hc 2)
    have h0123c : IsConnected (((kochMap 0 '' kochApprox n ∪ kochMap 1 '' kochApprox n) ∪
        kochMap 2 '' kochApprox n) ∪ kochMap 3 '' kochApprox n) :=
      IsConnected.union (h23.mono (Set.inter_subset_inter_left _ Set.subset_union_right)) h012c (hc 3)
    have heq : kochApprox (n + 1) =
        ((kochMap 0 '' kochApprox n ∪ kochMap 1 '' kochApprox n) ∪
          kochMap 2 '' kochApprox n) ∪ kochMap 3 '' kochApprox n := by
      ext z; simp only [kochApprox, Set.mem_iUnion, Set.mem_union]; exact ex_fin4
    rwa [heq]

lemma kochMap_word_dist (l : List (Fin 4)) (x y : ℂ) :
    dist (l.foldr (fun i w ↦ kochMap i w) x) (l.foldr (fun i w ↦ kochMap i w) y) =
    dist x y / 3 ^ l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldr_cons, List.length_cons, kochMap_dist, ih, pow_succ, div_div]

lemma mem_kochApprox_iff_word (n : ℕ) (z : ℂ) :
    z ∈ kochApprox n ↔ ∃ l : List (Fin 4), l.length = n ∧
      ∃ w ∈ kochTri, z = l.foldr (fun i u ↦ kochMap i u) w := by
  induction n generalizing z with
  | zero =>
    constructor
    · intro hz; exact ⟨[], rfl, z, hz, rfl⟩
    · rintro ⟨l, hl, w, hw, rfl⟩
      cases List.eq_nil_of_length_eq_zero hl
      exact hw
  | succ n ih =>
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, u, hu, rfl⟩
      obtain ⟨l, hl, w, hw, rfl⟩ := (ih u).mp hu
      exact ⟨i :: l, by simp [hl], w, hw, rfl⟩
    · rintro ⟨l, hl, w, hw, rfl⟩
      cases l with
      | nil => simp at hl
      | cons i l =>
        refine Set.mem_iUnion.mpr ⟨i, l.foldr (fun j u ↦ kochMap j u) w, ?_, rfl⟩
        exact (ih _).mpr ⟨l, by simpa using hl, w, hw, rfl⟩

lemma kochCurve_eq_iInter : kochCurve = ⋂ n : ℕ, kochApprox n := by
  apply Set.Subset.antisymm
  · refine Set.subset_iInter fun n ↦ ?_
    refine (isCompact_kochApprox n).isClosed.closure_subset_iff.mpr ?_
    rintro z ⟨l, rfl⟩
    induction n generalizing l with
    | zero =>
      induction l with
      | nil => exact zero_mem_kochTri
      | cons i l ih => exact kochMap_mem_kochTri i ih
    | succ n ih =>
      cases l with
      | nil => exact (zero_one_mem_kochApprox (n + 1)).1
      | cons i l => exact Set.mem_iUnion.mpr ⟨i, _, ih l, rfl⟩
  · intro z hz
    rw [kochCurve, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (1 / 3 : ℝ) ^ n < ε := exists_pow_lt_of_lt_one hε (by norm_num)
    obtain ⟨l, hl, w, hw, rfl⟩ := (mem_kochApprox_iff_word n z).mp (Set.mem_iInter.mp hz n)
    refine ⟨l.foldr (fun i u ↦ kochMap i u) 0, ⟨l, rfl⟩, ?_⟩
    rw [kochMap_word_dist, hl, dist_eq_norm, sub_zero]
    have hw_le : ‖w‖ ≤ 1 := by simpa using kochTri_diam_le_one hw zero_mem_kochTri
    have hpow : (1 / 3 : ℝ) ^ n = 1 / 3 ^ n := by rw [one_div, inv_pow, one_div]
    calc ‖w‖ / 3 ^ n ≤ 1 / 3 ^ n := div_le_div_of_nonneg_right hw_le (by positivity)
      _ = (1 / 3 : ℝ) ^ n := hpow.symm
      _ < ε := hn

lemma isCompact_kochCurve : IsCompact kochCurve := by
  rw [kochCurve_eq_iInter]
  exact (isCompact_kochApprox 0).of_isClosed_subset
    (isClosed_iInter fun n ↦ (isCompact_kochApprox n).isClosed)
    (Set.iInter_subset _ 0)

lemma zero_one_mem_kochCurve : (0 : ℂ) ∈ kochCurve ∧ (1 : ℂ) ∈ kochCurve := by
  rw [kochCurve_eq_iInter]
  exact ⟨Set.mem_iInter.mpr fun n ↦ (zero_one_mem_kochApprox n).1,
    Set.mem_iInter.mpr fun n ↦ (zero_one_mem_kochApprox n).2⟩

lemma kochCurve_subset_kochTri : kochCurve ⊆ kochTri := by
  rw [kochCurve_eq_iInter]; exact Set.iInter_subset _ 0

lemma isConnected_iInter_of_compact_antitone {K : ℕ → Set ℂ}
    (hK_comp : ∀ n, IsCompact (K n)) (hK_conn : ∀ n, IsConnected (K n))
    (hK_anti : Antitone K) : IsConnected (⋂ n, K n) := by
  have hne : (⋂ n, K n).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      K (fun n ↦ hK_anti (Nat.le_succ n)) (fun n ↦ (hK_conn n).nonempty)
      (hK_comp 0) (fun n ↦ (hK_comp n).isClosed)
  refine ⟨hne, ?_⟩
  intro U₁ U₂ hU₁ hU₂ hcov h1 h2
  by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty] at hdisj
  set L : Set ℂ := ⋂ n, K n
  have hL_comp : IsCompact L :=
    (hK_comp 0).of_isClosed_subset (isClosed_iInter fun n ↦ (hK_comp n).isClosed) (Set.iInter_subset _ 0)
  have hA_comp : IsCompact (L \ U₂) := hL_comp.diff hU₂
  have hB_comp : IsCompact (L \ U₁) := hL_comp.diff hU₁
  have hAB_disj : Disjoint (L \ U₂) (L \ U₁) := by
    rw [Set.disjoint_iff]
    rintro x ⟨⟨hxL, hx2⟩, ⟨_, hx1⟩⟩
    rcases hcov hxL with h | h
    · exact hx1 h
    · exact hx2 h
  obtain ⟨V₁, V₂, hV₁, hV₂, hAV₁, hBV₂, hVdisj⟩ :=
    separated_by_open_of_isCompact hA_comp hB_comp hAB_disj
  have hL_sub : L ⊆ V₁ ∪ V₂ := by
    intro x hxL
    rcases hcov hxL with hx1 | hx2
    · left; exact hAV₁ ⟨hxL, fun hx2 ↦ by
        have : x ∈ L ∩ (U₁ ∩ U₂) := ⟨hxL, hx1, hx2⟩
        rw [hdisj] at this; exact this⟩
    · right; exact hBV₂ ⟨hxL, fun hx1 ↦ by
        have : x ∈ L ∩ (U₁ ∩ U₂) := ⟨hxL, hx1, hx2⟩
        rw [hdisj] at this; exact this⟩
  have h_exists_n : ∃ n, K n ⊆ V₁ ∪ V₂ := by
    by_contra hall
    push Not at hall
    have hne_diff : ∀ n, (K n \ (V₁ ∪ V₂)).Nonempty := fun n ↦
      Set.diff_nonempty.mpr (hall n)
    have h_int_ne := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ K n \ (V₁ ∪ V₂))
      (fun n ↦ Set.diff_subset_diff_left (hK_anti (Nat.le_succ n)))
      hne_diff ((hK_comp 0).diff (hV₁.union hV₂))
      (fun n ↦ (hK_comp n).isClosed.sdiff (hV₁.union hV₂))
    obtain ⟨x, hx⟩ := h_int_ne
    have hxL : x ∈ L := Set.mem_iInter.mpr fun n ↦ (Set.mem_iInter.mp hx n).1
    exact (Set.mem_iInter.mp hx 0).2 (hL_sub hxL)
  obtain ⟨n, hn⟩ := h_exists_n
  obtain ⟨x₁, hx₁L, hx₁U₁⟩ := h1
  obtain ⟨x₂, hx₂L, hx₂U₂⟩ := h2
  have hx₁V₁ : x₁ ∈ K n ∩ V₁ := ⟨Set.mem_iInter.mp hx₁L n, hAV₁ ⟨hx₁L, fun h ↦ by
    have : x₁ ∈ L ∩ (U₁ ∩ U₂) := ⟨hx₁L, hx₁U₁, h⟩; rw [hdisj] at this; exact this⟩⟩
  have hx₂V₂ : x₂ ∈ K n ∩ V₂ := ⟨Set.mem_iInter.mp hx₂L n, hBV₂ ⟨hx₂L, fun h ↦ by
    have : x₂ ∈ L ∩ (U₁ ∩ U₂) := ⟨hx₂L, h, hx₂U₂⟩; rw [hdisj] at this; exact this⟩⟩
  obtain ⟨y, _, hy1, hy2⟩ := (hK_conn n).isPreconnected V₁ V₂ hV₁ hV₂ hn ⟨x₁, hx₁V₁⟩ ⟨x₂, hx₂V₂⟩
  exact Set.disjoint_iff.mp hVdisj ⟨hy1, hy2⟩

lemma isConnected_kochCurve : IsConnected kochCurve := by
  rw [kochCurve_eq_iInter]
  exact isConnected_iInter_of_compact_antitone isCompact_kochApprox isConnected_kochApprox kochApprox_antitone

noncomputable def sideMap : Fin 3 → ℂ → ℂ
  | 0 => fun z ↦ w6 * z
  | 1 => fun z ↦ w6 + (1 - w6) * z
  | 2 => fun z ↦ 1 - z

lemma continuous_sideMap (e : Fin 3) : Continuous (sideMap e) := by
  fin_cases e <;> unfold sideMap <;> fun_prop

lemma sideMap_dist (e : Fin 3) (x y : ℂ) : dist (sideMap e x) (sideMap e y) = dist x y := by
  simp only [dist_eq_norm]
  fin_cases e
  · simp [sideMap, ← mul_sub, norm_w6]
  · have : sideMap 1 x - sideMap 1 y = (1 - w6) * (x - y) := by simp [sideMap]; ring
    change ‖sideMap 1 x - sideMap 1 y‖ = ‖x - y‖
    rw [this, norm_mul, norm_one_sub_w6, one_mul]
  · have : sideMap 2 x - sideMap 2 y = -(x - y) := by simp only [sideMap]; ring
    change ‖sideMap 2 x - sideMap 2 y‖ = ‖x - y‖
    rw [this, norm_neg]

def snowflakeCurve : Set ℂ :=
  (fun z ↦ w6 * z) '' kochCurve ∪ (fun z ↦ w6 + (1 - w6) * z) '' kochCurve
    ∪ (fun z ↦ 1 - z) '' kochCurve

lemma snowflakeCurve_eq_iUnion : snowflakeCurve = ⋃ e : Fin 3, sideMap e '' kochCurve := by
  ext z
  rw [Set.mem_iUnion]
  exact (ex_fin3 (p := fun e ↦ z ∈ sideMap e '' kochCurve)).symm

lemma isCompact_snowflakeCurve : IsCompact snowflakeCurve := by
  rw [snowflakeCurve_eq_iUnion]
  exact isCompact_iUnion fun e ↦ isCompact_kochCurve.image (continuous_sideMap e)

lemma isConnected_snowflakeCurve : IsConnected snowflakeCurve := by
  have hc : ∀ e : Fin 3, IsConnected (sideMap e '' kochCurve) := fun e ↦
    isConnected_kochCurve.image _ (continuous_sideMap e).continuousOn
  have h01 : ((sideMap 0 '' kochCurve) ∩ (sideMap 1 '' kochCurve)).Nonempty :=
    ⟨w6, ⟨1, zero_one_mem_kochCurve.2, by simp [sideMap]⟩,
      ⟨0, zero_one_mem_kochCurve.1, by simp [sideMap]⟩⟩
  have h12 : ((sideMap 1 '' kochCurve) ∩ (sideMap 2 '' kochCurve)).Nonempty :=
    ⟨1, ⟨1, zero_one_mem_kochCurve.2, by simp [sideMap]⟩,
      ⟨0, zero_one_mem_kochCurve.1, by simp [sideMap]⟩⟩
  have h01c := IsConnected.union h01 (hc 0) (hc 1)
  have h012c := IsConnected.union (h12.mono (Set.inter_subset_inter_left _ Set.subset_union_right)) h01c (hc 2)
  have heq : snowflakeCurve =
      (sideMap 0 '' kochCurve ∪ sideMap 1 '' kochCurve) ∪ sideMap 2 '' kochCurve := by
    rw [snowflakeCurve_eq_iUnion]
    ext z; simp only [Set.mem_iUnion, Set.mem_union]; exact ex_fin3
  rwa [heq]

def T0 : Set ℂ :=
  {z : ℂ | 0 < z.im ∧ z.im < Real.sqrt 3 * z.re ∧ z.im < Real.sqrt 3 * (1 - z.re)}

lemma isOpen_T0 : IsOpen T0 := by
  unfold T0
  refine (isOpen_lt continuous_const Complex.continuous_im).inter
    ((isOpen_lt Complex.continuous_im (continuous_const.mul Complex.continuous_re)).inter
      (isOpen_lt Complex.continuous_im (continuous_const.mul (continuous_const.sub Complex.continuous_re))))

lemma convex_T0 : Convex ℝ T0 := by
  intro x hx y hy a b ha hb hab
  have hpos : 0 < a ∨ 0 < b := by
    rcases eq_or_lt_of_le ha with rfl | h
    · right; linarith
    · left; exact h
  refine ⟨?_, ?_, ?_⟩
  · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    rcases hpos with h | h <;> nlinarith [hx.1, hy.1]
  · simp only [Complex.add_im, Complex.add_re, Complex.real_smul, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero]
    rcases hpos with h | h <;> nlinarith [hx.2.1, hy.2.1]
  · simp only [Complex.add_im, Complex.add_re, Complex.real_smul, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero]
    have e : Real.sqrt 3 * (1 - (a * x.re + b * y.re)) =
        a * (Real.sqrt 3 * (1 - x.re)) + b * (Real.sqrt 3 * (1 - y.re)) := by
      linear_combination (-Real.sqrt 3) * hab
    rw [e]
    rcases hpos with h | h
    · have p1 := mul_lt_mul_of_pos_left hx.2.2 h
      have p2 := mul_le_mul_of_nonneg_left hy.2.2.le hb
      linarith
    · have p1 := mul_le_mul_of_nonneg_left hx.2.2.le ha
      have p2 := mul_lt_mul_of_pos_left hy.2.2 h
      linarith

lemma z0_mem_T0 : z0 ∈ T0 := by
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [z0_im]; positivity
  · rw [z0_im, z0_re]; linarith
  · rw [z0_im, z0_re]; linarith

lemma T0_disjoint_sideMap_kochTri (e : Fin 3) : Disjoint T0 (sideMap e '' kochTri) := by
  rw [Set.disjoint_iff]
  rintro w ⟨hwT, z, hz, rfl⟩
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3y : Real.sqrt 3 * (Real.sqrt 3 * z.im) = 3 * z.im := by rw [← mul_assoc, ← sq, hsq3]
  exfalso
  fin_cases e
  · have hre : (sideMap 0 z).re = (z.re - Real.sqrt 3 * z.im) / 2 := by
      simp [sideMap, w6_re, w6_im]; ring
    have him : (sideMap 0 z).im = (Real.sqrt 3 * z.re + z.im) / 2 := by
      simp [sideMap, w6_re, w6_im]; ring
    have hlt : (sideMap 0 z).im < Real.sqrt 3 * (sideMap 0 z).re := hwT.2.1
    rw [hre, him] at hlt
    nlinarith [hz.1, hsq3, h3y]
  · have hre : (sideMap 1 z).re = (1 + z.re + Real.sqrt 3 * z.im) / 2 := by
      simp [sideMap, w6_re, w6_im]; ring
    have him : (sideMap 1 z).im = (Real.sqrt 3 - Real.sqrt 3 * z.re + z.im) / 2 := by
      simp [sideMap, w6_re, w6_im]; ring
    have hlt : (sideMap 1 z).im < Real.sqrt 3 * (1 - (sideMap 1 z).re) := hwT.2.2
    rw [hre, him] at hlt
    nlinarith [hz.1, hsq3, h3y]
  · have him : (sideMap 2 z).im = -z.im := by simp [sideMap]
    have hlt : 0 < (sideMap 2 z).im := hwT.1
    rw [him] at hlt
    linarith [hz.1]

lemma T0_subset_snowflakeCurve_compl : T0 ⊆ snowflakeCurveᶜ := by
  intro w hwT hwK
  rw [snowflakeCurve_eq_iUnion, Set.mem_iUnion] at hwK
  obtain ⟨e, z, hz, rfl⟩ := hwK
  exact Set.disjoint_iff.mp (T0_disjoint_sideMap_kochTri e) ⟨hwT, z, kochCurve_subset_kochTri hz, rfl⟩

def U : Set ℂ := connectedComponentIn snowflakeCurveᶜ z0

lemma z0_mem_U : z0 ∈ U := by
  unfold U
  exact mem_connectedComponentIn (T0_subset_snowflakeCurve_compl z0_mem_T0)

lemma T0_subset_U : T0 ⊆ U := by
  unfold U
  exact convex_T0.isPreconnected.subset_connectedComponentIn z0_mem_T0 T0_subset_snowflakeCurve_compl

lemma isOpen_U : IsOpen U :=
  isCompact_snowflakeCurve.isClosed.isOpen_compl.connectedComponentIn

lemma isConnected_U : IsConnected U :=
  ⟨⟨z0, z0_mem_U⟩, isPreconnected_connectedComponentIn⟩

lemma isConnected_U_compl : IsConnected Uᶜ := by
  have hK_sub : snowflakeCurve ⊆ Uᶜ := fun z hz hU ↦
    connectedComponentIn_subset snowflakeCurveᶜ z0 hU hz
  have hne : Uᶜ.Nonempty := isConnected_snowflakeCurve.nonempty.mono hK_sub
  refine ⟨hne, ?_⟩
  have hU_eq : Uᶜ = snowflakeCurve ∪ ⋃ (x : ℂ) (_ : x ∈ Uᶜ \ snowflakeCurve),
      connectedComponentIn snowflakeCurveᶜ x := by
    ext y
    constructor
    · intro hy
      by_cases hyK : y ∈ snowflakeCurve
      · exact Or.inl hyK
      · exact Or.inr (Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨⟨hy, hyK⟩, mem_connectedComponentIn hyK⟩⟩)
    · rintro (hyK | hyV)
      · exact hK_sub hyK
      · obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hyV
        obtain ⟨⟨hxU, hxK⟩, hyx⟩ := Set.mem_iUnion.mp hx
        intro hyU
        have hcomp_eq : connectedComponentIn snowflakeCurveᶜ x = U :=
          (connectedComponentIn_eq hyx).trans
            (connectedComponentIn_eq (show y ∈ connectedComponentIn snowflakeCurveᶜ z0 from hyU)).symm
        exact hxU (by rw [← hcomp_eq]; exact mem_connectedComponentIn hxK)
  rw [hU_eq]
  have hcomp_conn : ∀ x ∈ Uᶜ \ snowflakeCurve,
      IsPreconnected (snowflakeCurve ∪ connectedComponentIn snowflakeCurveᶜ x) := by
    intro x ⟨_, hxK⟩
    set V := connectedComponentIn snowflakeCurveᶜ x
    have hV_open : IsOpen V := isCompact_snowflakeCurve.isClosed.isOpen_compl.connectedComponentIn
    have hV_ne : V.Nonempty := ⟨x, mem_connectedComponentIn hxK⟩
    have hV_cl : (closure V ∩ snowflakeCurve).Nonempty := by
      by_contra hdisj
      rw [Set.not_nonempty_iff_eq_empty] at hdisj
      have hcl_sub : closure V ⊆ snowflakeCurveᶜ := fun y hy hyK ↦ by
        have : y ∈ closure V ∩ snowflakeCurve := ⟨hy, hyK⟩; rw [hdisj] at this; exact this
      have hV_closed : IsClosed V := by
        have hcl_conn : IsPreconnected (closure V) := isPreconnected_connectedComponentIn.closure
        have hsub : closure V ⊆ V :=
          hcl_conn.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hxK)) hcl_sub
        exact isClosed_of_closure_subset hsub
      have hV_univ : V = Set.univ := isClopen_iff.mp ⟨hV_closed, hV_open⟩ |>.resolve_left hV_ne.ne_empty
      obtain ⟨k, hk⟩ := isConnected_snowflakeCurve.nonempty
      have : k ∈ V := hV_univ ▸ Set.mem_univ k
      exact connectedComponentIn_subset snowflakeCurveᶜ x this hk
    obtain ⟨k, hkV, hkK⟩ := hV_cl
    have hV1 : IsPreconnected (insert k V) :=
      isPreconnected_connectedComponentIn.subset_closure (Set.subset_insert _ _)
        (Set.insert_subset hkV subset_closure)
    have h := IsPreconnected.union k hkK (Set.mem_insert k V)
      isConnected_snowflakeCurve.isPreconnected hV1
    rwa [Set.union_insert, Set.insert_eq_of_mem (show k ∈ snowflakeCurve ∪ V from Or.inl hkK)] at h
  have heq2 : snowflakeCurve ∪ ⋃ (x : ℂ) (_ : x ∈ Uᶜ \ snowflakeCurve),
      connectedComponentIn snowflakeCurveᶜ x =
      snowflakeCurve ∪ ⋃ x : {x : ℂ // x ∈ Uᶜ \ snowflakeCurve},
        (snowflakeCurve ∪ connectedComponentIn snowflakeCurveᶜ x.1) := by
    ext y
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · obtain ⟨x, hx⟩ := Set.mem_iUnion.mp h
        obtain ⟨hx', hy⟩ := Set.mem_iUnion.mp hx
        exact Or.inr (Set.mem_iUnion.mpr ⟨⟨x, hx'⟩, Or.inr hy⟩)
    · rintro (h | h)
      · exact Or.inl h
      · obtain ⟨⟨x, hx'⟩, (hk | hy)⟩ := Set.mem_iUnion.mp h
        · exact Or.inl hk
        · exact Or.inr (Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx', hy⟩⟩)
  rw [heq2]
  have h1 := isPreconnected_sUnion (0 : ℂ)
    (insert snowflakeCurve (Set.range fun x : {x : ℂ // x ∈ Uᶜ \ snowflakeCurve} ↦
      snowflakeCurve ∪ connectedComponentIn snowflakeCurveᶜ x.1))
  have h0K : (0 : ℂ) ∈ snowflakeCurve := by
    rw [snowflakeCurve_eq_iUnion]
    exact Set.mem_iUnion.mpr ⟨0, 0, zero_one_mem_kochCurve.1, by simp [sideMap]⟩
  have h1' : IsPreconnected (⋃₀ insert snowflakeCurve
      (Set.range fun x : {x : ℂ // x ∈ Uᶜ \ snowflakeCurve} ↦
        snowflakeCurve ∪ connectedComponentIn snowflakeCurveᶜ x.1)) := by
    refine isPreconnected_sUnion (0 : ℂ) _ ?_ ?_
    · rintro S (rfl | ⟨x, rfl⟩)
      · exact h0K
      · exact Or.inl h0K
    · rintro S (rfl | ⟨x, rfl⟩)
      · exact isConnected_snowflakeCurve.isPreconnected
      · exact hcomp_conn x.1 x.2
  have hsunion : ⋃₀ insert snowflakeCurve
      (Set.range fun x : {x : ℂ // x ∈ Uᶜ \ snowflakeCurve} ↦
        snowflakeCurve ∪ connectedComponentIn snowflakeCurveᶜ x.1) =
      snowflakeCurve ∪ ⋃ x : {x : ℂ // x ∈ Uᶜ \ snowflakeCurve},
        (snowflakeCurve ∪ connectedComponentIn snowflakeCurveᶜ x.1) := by
    ext y; simp
  rwa [← hsunion]

/-! Winding number separation: `U` is bounded and `U ⊆ Hshell 0` -/

noncomputable def kochPoly : ℕ → List ℂ
  | 0 => [0, 1]
  | n + 1 => (kochPoly n).map (kochMap 0) ++ (kochPoly n).map (kochMap 1) ++
             (kochPoly n).map (kochMap 2) ++ (kochPoly n).map (kochMap 3)

noncomputable def snowflakePoly (n : ℕ) : List ℂ :=
  (kochPoly n).map (sideMap 0) ++ (kochPoly n).map (sideMap 1) ++ (kochPoly n).map (sideMap 2)

lemma kochPoly_ne_nil (n : ℕ) : kochPoly n ≠ [] := by
  induction n with
  | zero => simp [kochPoly]
  | succ n ih => simp [kochPoly, ih]

lemma kochPoly_two_le (n : ℕ) : 2 ≤ (kochPoly n).length := by
  induction n with
  | zero => simp [kochPoly]
  | succ n ih => simp only [kochPoly, List.length_append, List.length_map]; omega

lemma kochPoly_head_last (n : ℕ) :
    (kochPoly n).head (kochPoly_ne_nil n) = 0 ∧ (kochPoly n).getLast (kochPoly_ne_nil n) = 1 := by
  induction n with
  | zero => simp [kochPoly]
  | succ n ih =>
    constructor
    · simp only [kochPoly]
      rw [List.head_append_of_ne_nil, List.head_append_of_ne_nil, List.head_append_of_ne_nil,
        List.head_map, ih.1, kochMap_joins.1]
      all_goals simp [kochPoly_ne_nil]
    · simp only [kochPoly]
      rw [List.getLast_append_of_ne_nil, List.getLast_map, ih.2, kochMap_joins.2.2.2.2]
      all_goals simp [kochPoly_ne_nil]

lemma snowflakePoly_ne_nil (n : ℕ) : snowflakePoly n ≠ [] := by
  simp [snowflakePoly, kochPoly_ne_nil]

lemma snowflakePoly_closed (n : ℕ) :
    (snowflakePoly n).head (snowflakePoly_ne_nil n) = 0 ∧
    (snowflakePoly n).getLast (snowflakePoly_ne_nil n) = 0 := by
  constructor
  · simp only [snowflakePoly]
    rw [List.head_append_of_ne_nil, List.head_append_of_ne_nil, List.head_map,
      (kochPoly_head_last n).1]
    · simp [sideMap]
    all_goals simp [kochPoly_ne_nil]
  · simp only [snowflakePoly]
    rw [List.getLast_append_of_ne_nil, List.getLast_map, (kochPoly_head_last n).2]
    · simp [sideMap]
    all_goals simp [kochPoly_ne_nil]

lemma polyTrace_append_of_eq {l₁ l₂ : List ℂ} (h1 : l₁ ≠ []) (h2 : l₂ ≠ [])
    (hlen : 2 ≤ l₂.length)
    (heq : l₁.getLast h1 = l₂.head h2) : pTr (l₁ ++ l₂) = pTr l₁ ∪ pTr l₂ := by
  induction l₁ with
  | nil => exact absurd rfl h1
  | cons a t ih =>
    cases t with
    | nil =>
      cases l₂ with
      | nil => exact absurd rfl h2
      | cons b t₂ =>
        simp only [List.getLast_singleton, List.head_cons] at heq
        subst heq
        simp only [List.singleton_append, pTr, Set.empty_union]
        have : sTr a a = {a} := by
          ext z; simp [sTr]
        rw [this]
        cases t₂ with
        | nil => simp at hlen
        | cons c t₃ =>
          simp only [pTr]
          exact Set.union_eq_right.mpr (Set.singleton_subset_iff.mpr (Or.inl (left_mem_segTrace a c)))
    | cons b t' =>
      simp only [List.cons_append, pTr]
      have hne : b :: t' ≠ [] := List.cons_ne_nil b t'
      have heq' : (b :: t').getLast hne = l₂.head h2 := by simpa using heq
      rw [show b :: (t' ++ l₂) = (b :: t') ++ l₂ from rfl, ih hne heq', Set.union_assoc]

lemma polyIntegral_append_of_eq (f : ℂ → ℂ) {l₁ l₂ : List ℂ} (h1 : l₁ ≠ []) (h2 : l₂ ≠ [])
    (heq : l₁.getLast h1 = l₂.head h2) : pInt f (l₁ ++ l₂) = pInt f l₁ + pInt f l₂ := by
  induction l₁ with
  | nil => exact absurd rfl h1
  | cons a t ih =>
    cases t with
    | nil =>
      cases l₂ with
      | nil => exact absurd rfl h2
      | cons b t₂ =>
        simp only [List.getLast_singleton, List.head_cons] at heq
        subst heq
        simp [pInt, sInt]
    | cons b t' =>
      simp only [List.cons_append, pInt]
      have hne : b :: t' ≠ [] := List.cons_ne_nil b t'
      have heq' : (b :: t').getLast hne = l₂.head h2 := by simpa using heq
      rw [show b :: (t' ++ l₂) = (b :: t') ++ l₂ from rfl, ih hne heq', add_assoc]

lemma polyTrace_map_affine (c d : ℂ) (l : List ℂ) :
    pTr (l.map fun z ↦ c + d * z) = (fun z ↦ c + d * z) '' pTr l := by
  induction l with
  | nil => simp [pTr]
  | cons a t ih =>
    cases t with
    | nil => simp [pTr]
    | cons b t' =>
      simp only [List.map_cons, pTr, Set.image_union, ih]
      congr 1
      ext w
      simp only [sTr, Set.mem_image]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨a + (t : ℂ) * (b - a), ⟨t, ht, rfl⟩, by ring⟩
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨t, ht, by ring⟩

lemma kochPoly_trace_subset (n : ℕ) : pTr (kochPoly n) ⊆ kochApprox n := by
  induction n with
  | zero =>
    simp only [kochPoly, pTr, Set.union_empty, kochApprox]
    rintro z ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have h := convex_kochTri zero_mem_kochTri one_mem_kochTri (sub_nonneg.2 ht1) ht0
      (by ring : (1 - t) + t = 1)
    have e : (0 : ℂ) + (t : ℂ) * (1 - 0) = (1 - t) • (0 : ℂ) + t • (1 : ℂ) := by
      simp [Complex.real_smul]
    change (0 : ℂ) + (t : ℂ) * (1 - 0) ∈ kochTri
    rw [e]; exact h
  | succ n ih =>
    have hmap : ∀ i : Fin 4, pTr ((kochPoly n).map (kochMap i)) = kochMap i '' pTr (kochPoly n) := by
      intro i
      fin_cases i
      · simpa [kochMap, div_eq_inv_mul] using polyTrace_map_affine 0 (3⁻¹ : ℂ) (kochPoly n)
      · simpa [kochMap, mul_div_right_comm] using polyTrace_map_affine (1 / 3) (w6 / 3) (kochPoly n)
      · simpa [kochMap, mul_div_right_comm] using
          polyTrace_map_affine (1 / 3 + w6 / 3) (starRingEnd ℂ w6 / 3) (kochPoly n)
      · simpa [kochMap, div_eq_inv_mul] using polyTrace_map_affine (2 / 3) (3⁻¹ : ℂ) (kochPoly n)
    have hne := kochPoly_ne_nil n
    have h01 : ((kochPoly n).map (kochMap 0)).getLast (by simp [hne]) =
        ((kochPoly n).map (kochMap 1)).head (by simp [hne]) := by
      rw [List.getLast_map, List.head_map, (kochPoly_head_last n).2, (kochPoly_head_last n).1,
        kochMap_joins.2.1]
    have h12 : (((kochPoly n).map (kochMap 0) ++ (kochPoly n).map (kochMap 1)).getLast (by simp [hne])) =
        ((kochPoly n).map (kochMap 2)).head (by simp [hne]) := by
      rw [List.getLast_append_of_ne_nil, List.getLast_map, List.head_map,
        (kochPoly_head_last n).2, (kochPoly_head_last n).1, kochMap_joins.2.2.1]
      all_goals simp [hne]
    have h23 : ((((kochPoly n).map (kochMap 0) ++ (kochPoly n).map (kochMap 1)) ++
        (kochPoly n).map (kochMap 2)).getLast (by simp [hne])) =
        ((kochPoly n).map (kochMap 3)).head (by simp [hne]) := by
      rw [List.getLast_append_of_ne_nil, List.getLast_map, List.head_map,
        (kochPoly_head_last n).2, (kochPoly_head_last n).1, kochMap_joins.2.2.2.1]
      all_goals simp [hne]
    simp only [kochPoly]
    rw [polyTrace_append_of_eq (by simp [hne]) (by simp [hne]) (by simpa using kochPoly_two_le n) h23,
      polyTrace_append_of_eq (by simp [hne]) (by simp [hne]) (by simpa using kochPoly_two_le n) h12,
      polyTrace_append_of_eq (by simp [hne]) (by simp [hne]) (by simpa using kochPoly_two_le n) h01,
      hmap 0, hmap 1, hmap 2, hmap 3]
    rintro z (((hz | hz) | hz) | hz)
    · exact Set.mem_iUnion.mpr ⟨0, Set.image_mono ih hz⟩
    · exact Set.mem_iUnion.mpr ⟨1, Set.image_mono ih hz⟩
    · exact Set.mem_iUnion.mpr ⟨2, Set.image_mono ih hz⟩
    · exact Set.mem_iUnion.mpr ⟨3, Set.image_mono ih hz⟩

lemma snowflakePoly_trace_subset (n : ℕ) :
    pTr (snowflakePoly n) ⊆ ⋃ e : Fin 3, sideMap e '' kochApprox n := by
  have hmap : ∀ e : Fin 3, pTr ((kochPoly n).map (sideMap e)) = sideMap e '' pTr (kochPoly n) := by
    intro e
    fin_cases e
    · simpa [sideMap] using polyTrace_map_affine 0 w6 (kochPoly n)
    · simpa [sideMap] using polyTrace_map_affine w6 (1 - w6) (kochPoly n)
    · simpa [sideMap, sub_eq_add_neg] using polyTrace_map_affine 1 (-1) (kochPoly n)
  have hne := kochPoly_ne_nil n
  have h01 : ((kochPoly n).map (sideMap 0)).getLast (by simp [hne]) =
      ((kochPoly n).map (sideMap 1)).head (by simp [hne]) := by
    rw [List.getLast_map, List.head_map, (kochPoly_head_last n).2, (kochPoly_head_last n).1]
    simp [sideMap]
  have h12 : (((kochPoly n).map (sideMap 0) ++ (kochPoly n).map (sideMap 1)).getLast (by simp [hne])) =
      ((kochPoly n).map (sideMap 2)).head (by simp [hne]) := by
    rw [List.getLast_append_of_ne_nil, List.getLast_map, List.head_map,
      (kochPoly_head_last n).2, (kochPoly_head_last n).1]
    · simp [sideMap]
    all_goals simp [hne]
  simp only [snowflakePoly]
  rw [polyTrace_append_of_eq (by simp [hne]) (by simp [hne]) (by simpa using kochPoly_two_le n) h12,
    polyTrace_append_of_eq (by simp [hne]) (by simp [hne]) (by simpa using kochPoly_two_le n) h01,
    hmap 0, hmap 1, hmap 2]
  rintro z ((hz | hz) | hz)
  · exact Set.mem_iUnion.mpr ⟨0, Set.image_mono (kochPoly_trace_subset n) hz⟩
  · exact Set.mem_iUnion.mpr ⟨1, Set.image_mono (kochPoly_trace_subset n) hz⟩
  · exact Set.mem_iUnion.mpr ⟨2, Set.image_mono (kochPoly_trace_subset n) hz⟩

lemma polyIntegral_inv_halfplane {w u : ℂ} (hu : u ≠ 0) {l : List ℂ} (hl : l ≠ [])
    (hpos : ∀ z ∈ pTr l, 0 < (u * (z - w)).re) :
    pInt (fun z ↦ (z - w)⁻¹) l =
    Complex.log (u * (l.getLast hl - w)) - Complex.log (u * (l.head hl - w)) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil => simp [pInt]
    | cons b t' =>
      have hne : b :: t' ≠ [] := List.cons_ne_nil b t'
      have hpos_seg : ∀ z ∈ sTr a b, 0 < (u * (z - w)).re := fun z hz ↦ hpos z (Or.inl hz)
      have hpos_tail : ∀ z ∈ pTr (b :: t'), 0 < (u * (z - w)).re := fun z hz ↦ hpos z (Or.inr hz)
      have hseg : sInt (fun z ↦ (z - w)⁻¹) a b =
          Complex.log (u * (b - w)) - Complex.log (u * (a - w)) := by
        unfold sInt
        let γ : ℝ → ℂ := fun t ↦ a + (t : ℂ) * (b - a)
        have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ ↦ Complex.log (u * (γ s - w))) ((b - a) * (γ t - w)⁻¹) t := by
          intro t ht
          rw [Set.uIcc_of_le zle1] at ht
          have hmem : γ t ∈ sTr a b := ⟨t, ht, rfl⟩
          have hre : 0 < (u * (γ t - w)).re := hpos_seg (γ t) hmem
          have hslit : u * (γ t - w) ∈ Complex.slitPlane := Or.inl hre
          have hγ : HasDerivAt (fun s : ℝ ↦ u * (γ s - w)) (u * (b - a)) t := by
            have h1 : HasDerivAt γ (b - a) t := by
              simpa [γ] using ((ofRealCLM.hasDerivAt (x := t)).mul_const (b - a)).const_add a
            simpa using (h1.sub_const w).const_mul u
          have hlog := (Complex.hasDerivAt_log hslit).comp t hγ
          refine hlog.congr_deriv ?_
          have hne_zw : γ t - w ≠ 0 := fun h0 ↦ by
            rw [h0, mul_zero, Complex.zero_re] at hre; linarith
          field_simp [hu, hne_zw]
        have hcont : ContinuousOn (fun t : ℝ ↦ (b - a) * (γ t - w)⁻¹) (uIcc 0 1) := by
          rw [Set.uIcc_of_le zle1]
          refine cOnC.mul (ContinuousOn.inv₀ (by fun_prop) fun t ht h0 ↦ ?_)
          have hre := hpos_seg (γ t) ⟨t, ht, rfl⟩
          rw [h0, mul_zero, Complex.zero_re] at hre; linarith
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
        rw [intervalIntegral.integral_const_mul] at hftc
        simpa [γ] using hftc
      simp only [pInt, List.head_cons, List.getLast_cons hne]
      rw [hseg, ih hne hpos_tail]
      simp only [List.head_cons]
      ring

lemma snowflakePoly_winding_z0 (n : ℕ) : winding (snowflakePoly n) z0 = -1 := by
  have hne := kochPoly_ne_nil n
  have h01 : ((kochPoly n).map (sideMap 0)).getLast (by simp [hne]) =
      ((kochPoly n).map (sideMap 1)).head (by simp [hne]) := by
    rw [List.getLast_map, List.head_map, (kochPoly_head_last n).2, (kochPoly_head_last n).1]
    simp [sideMap]
  have h12 : (((kochPoly n).map (sideMap 0) ++ (kochPoly n).map (sideMap 1)).getLast (by simp [hne])) =
      ((kochPoly n).map (sideMap 2)).head (by simp [hne]) := by
    rw [List.getLast_append_of_ne_nil, List.getLast_map, List.head_map,
      (kochPoly_head_last n).2, (kochPoly_head_last n).1]
    · simp [sideMap]
    all_goals simp [hne]
  have hmap : ∀ e : Fin 3, pTr ((kochPoly n).map (sideMap e)) ⊆ sideMap e '' kochTri := fun e ↦ by
    have hsub : pTr ((kochPoly n).map (sideMap e)) = sideMap e '' pTr (kochPoly n) := by
      fin_cases e
      · simpa [sideMap] using polyTrace_map_affine 0 w6 (kochPoly n)
      · simpa [sideMap] using polyTrace_map_affine w6 (1 - w6) (kochPoly n)
      · simpa [sideMap, sub_eq_add_neg] using polyTrace_map_affine 1 (-1) (kochPoly n)
    rw [hsub]
    exact Set.image_mono ((kochPoly_trace_subset n).trans (kochApprox_antitone (Nat.zero_le n)))
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  -- Side 2: u₂ = I
  have hu2 : ∀ z ∈ pTr ((kochPoly n).map (sideMap 2)), 0 < (I * (z - z0)).re := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := hmap 2 hz
    simp only [sideMap, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
      Complex.sub_im, Complex.one_im, z0_im]
    linarith [hw.1]
  -- Side 0: u₀ = -I * starRingEnd ℂ w6
  have hu0 : ∀ z ∈ pTr ((kochPoly n).map (sideMap 0)), 0 < (-I * starRingEnd ℂ w6 * (z - z0)).re := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := hmap 0 hz
    have hre : (-I * starRingEnd ℂ w6 * (sideMap 0 w - z0)).re =
        w.im + Real.sqrt 3 / 6 := by
      simp [sideMap, w6_re, w6_im, z0_re, z0_im]; linear_combination (w.im / 4) * hsq3
    rw [hre]; linarith [hw.1]
  -- Side 1: u₁ = -I * w6
  have hu1 : ∀ z ∈ pTr ((kochPoly n).map (sideMap 1)), 0 < ((-I * w6) * (z - z0)).re := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := hmap 1 hz
    have hre : ((-I * w6) * (sideMap 1 w - z0)).re =
        w.im + Real.sqrt 3 / 6 := by
      simp [sideMap, w6_re, w6_im, z0_re, z0_im]; linear_combination (w.im / 4) * hsq3
    rw [hre]; linarith [hw.1]
  have hI0 : pInt (fun z ↦ (z - z0)⁻¹) ((kochPoly n).map (sideMap 0)) =
      Complex.log (-I * starRingEnd ℂ w6 * (w6 - z0)) -
      Complex.log (-I * starRingEnd ℂ w6 * (0 - z0)) := by
    have h := polyIntegral_inv_halfplane (w := z0) (u := -I * starRingEnd ℂ w6)
      (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) conj_w6_ne)
      (by simp [hne]) hu0
    rwa [List.getLast_map, List.head_map, (kochPoly_head_last n).2, (kochPoly_head_last n).1,
      show sideMap 0 1 = w6 by simp [sideMap], show sideMap 0 0 = 0 by simp [sideMap]] at h
  have hI1 : pInt (fun z ↦ (z - z0)⁻¹) ((kochPoly n).map (sideMap 1)) =
      Complex.log ((-I * w6) * (1 - z0)) - Complex.log ((-I * w6) * (w6 - z0)) := by
    have h := polyIntegral_inv_halfplane (w := z0) (u := -I * w6)
      (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) w6_ne)
      (by simp [hne]) hu1
    rwa [List.getLast_map, List.head_map, (kochPoly_head_last n).2, (kochPoly_head_last n).1,
      show sideMap 1 1 = 1 by simp [sideMap], show sideMap 1 0 = w6 by simp [sideMap]] at h
  have hI2 : pInt (fun z ↦ (z - z0)⁻¹) ((kochPoly n).map (sideMap 2)) =
      Complex.log (I * (0 - z0)) - Complex.log (I * (1 - z0)) := by
    have h := polyIntegral_inv_halfplane (w := z0) (u := I) I_ne_zero (by simp [hne]) hu2
    rwa [List.getLast_map, List.head_map, (kochPoly_head_last n).2, (kochPoly_head_last n).1,
      show sideMap 2 1 = 0 by simp [sideMap], show sideMap 2 0 = 1 by simp [sideMap]] at h
  -- All three endpoint pairs are identical complex numbers!
  have hw2 := w6_sq
  have heqA : -I * starRingEnd ℂ w6 * (w6 - z0) = I * (0 - z0) := by
    rw [conj_w6, z0]; linear_combination (2 * I / 3) * hw2
  have heqB : -I * starRingEnd ℂ w6 * (0 - z0) = I * (1 - z0) := by
    rw [conj_w6, z0]; linear_combination -(I / 3) * hw2
  have heqC : (-I * w6) * (1 - z0) = I * (0 - z0) := by
    rw [z0]; linear_combination (I / 3) * hw2
  have heqD : (-I * w6) * (w6 - z0) = I * (1 - z0) := by
    rw [z0]; linear_combination -(2 * I / 3) * hw2
  have hs2 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast hsq3
  have hlog_diff : Complex.log (I * (0 - z0)) - Complex.log (I * (1 - z0)) =
      -(2 * (Real.pi : ℂ) * I / 3) := by
    have ha : I * (0 - z0) = ((Real.sqrt 3 / 3 : ℝ) : ℂ) * exp ((-(Real.pi / 3 : ℝ) : ℂ) * I) := by
      rw [Complex.exp_mul_I]
      have hc : Complex.cos (-(Real.pi / 3 : ℝ) : ℂ) = 1 / 2 := by
        rw [Complex.cos_neg, ← Complex.ofReal_cos, Real.cos_pi_div_three]; norm_num
      have hs : Complex.sin (-(Real.pi / 3 : ℝ) : ℂ) = -(Real.sqrt 3 / 2) := by
        rw [Complex.sin_neg, ← Complex.ofReal_sin, Real.sin_pi_div_three]; push_cast; rfl
      rw [hc, hs, z0, w6_eq]
      push_cast
      linear_combination (I / 6) * hs2 - ((Real.sqrt 3 : ℂ) / 6) * Complex.I_sq
    have hb : I * (1 - z0) = ((Real.sqrt 3 / 3 : ℝ) : ℂ) * exp (((Real.pi / 3 : ℝ) : ℂ) * I) := by
      rw [Complex.exp_mul_I]
      have hc : Complex.cos ((Real.pi / 3 : ℝ) : ℂ) = 1 / 2 := by
        rw [← Complex.ofReal_cos, Real.cos_pi_div_three]; norm_num
      have hs : Complex.sin ((Real.pi / 3 : ℝ) : ℂ) = Real.sqrt 3 / 2 := by
        rw [← Complex.ofReal_sin, Real.sin_pi_div_three]; push_cast; rfl
      rw [hc, hs, z0, w6_eq]
      push_cast
      linear_combination -(I / 6) * hs2 - ((Real.sqrt 3 : ℂ) / 6) * Complex.I_sq
    have hr_pos : (0 : ℝ) < Real.sqrt 3 / 3 := by positivity
    have him1 : ((-(Real.pi / 3 : ℝ) : ℂ) * I).im = -(Real.pi / 3) := by
      rw [Complex.mul_I_im, Complex.neg_re, Complex.ofReal_re]
    have him2 : (((Real.pi / 3 : ℝ) : ℂ) * I).im = Real.pi / 3 := by
      rw [Complex.mul_I_im, Complex.ofReal_re]
    have hlog_a : Complex.log (I * (0 - z0)) = Real.log (Real.sqrt 3 / 3) + (-(Real.pi / 3 : ℝ) : ℂ) * I := by
      rw [ha, Complex.log_ofReal_mul hr_pos (Complex.exp_ne_zero _),
        Complex.log_exp (by rw [him1]; linarith [Real.pi_pos]) (by rw [him1]; linarith [Real.pi_pos])]
    have hlog_b : Complex.log (I * (1 - z0)) = Real.log (Real.sqrt 3 / 3) + ((Real.pi / 3 : ℝ) : ℂ) * I := by
      rw [hb, Complex.log_ofReal_mul hr_pos (Complex.exp_ne_zero _),
        Complex.log_exp (by rw [him2]; linarith [Real.pi_pos]) (by rw [him2]; linarith [Real.pi_pos])]
    rw [hlog_a, hlog_b]
    push_cast; ring
  unfold winding
  simp only [snowflakePoly]
  rw [polyIntegral_append_of_eq _ (by simp [hne]) (by simp [hne]) h12,
    polyIntegral_append_of_eq _ (by simp [hne]) (by simp [hne]) h01,
    hI0, hI1, hI2, heqA, heqB, heqC, heqD]
  have hsum : (Complex.log (I * (0 - z0)) - Complex.log (I * (1 - z0))) +
      (Complex.log (I * (0 - z0)) - Complex.log (I * (1 - z0))) +
      (Complex.log (I * (0 - z0)) - Complex.log (I * (1 - z0))) = -(2 * (Real.pi : ℂ) * I) := by
    rw [hlog_diff]; ring
  rw [hsum]
  have h2pi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [mul_neg, inv_mul_cancel₀ h2pi]

lemma snowflakeApprox_subset_ball (n : ℕ) :
    (⋃ e : Fin 3, sideMap e '' kochApprox n) ⊆ ball (0 : ℂ) 3 := by
  rintro z ⟨_, ⟨e, rfl⟩, w, hw, rfl⟩
  have hw0 : w ∈ kochTri := kochApprox_antitone (Nat.zero_le n) hw
  have hw_le : ‖w‖ ≤ 1 := by simpa using kochTri_diam_le_one hw0 zero_mem_kochTri
  rw [mb0]
  fin_cases e
  · simp [sideMap, norm_w6]; linarith
  · calc ‖w6 + (1 - w6) * w‖ ≤ ‖w6‖ + ‖(1 - w6) * w‖ := norm_add_le _ _
      _ = 1 + 1 * ‖w‖ := by rw [norm_w6, norm_mul, norm_one_sub_w6]
      _ < 3 := by linarith
  · calc ‖(1 : ℂ) - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le _ _
      _ < 3 := by simp; linarith

lemma joinedIn_ball_compl {z : ℂ} (hz3 : 3 ≤ ‖z‖) : JoinedIn (ball (0 : ℂ) 3)ᶜ (10 : ℂ) z := by
  have key : ∀ u : ℂ, 3 ≤ ‖u‖ → u ∈ (ball (0 : ℂ) 3)ᶜ := fun u hu h ↦
    absurd (mb0.mp h) (not_lt.mpr hu)
  have h1 : JoinedIn (ball (0 : ℂ) 3)ᶜ (10 : ℂ) (‖z‖ : ℂ) := by
    refine ⟨{ toFun := fun t ↦ (((1 - (t : ℝ)) * 10 + (t : ℝ) * ‖z‖ : ℝ) : ℂ)
              continuous_toFun := by fun_prop
              source' := by simp
              target' := by simp }, fun t ↦ key _ ?_⟩
    change 3 ≤ ‖(((1 - (t : ℝ)) * 10 + (t : ℝ) * ‖z‖ : ℝ) : ℂ)‖
    have hge : 3 ≤ (1 - (t : ℝ)) * 10 + (t : ℝ) * ‖z‖ := by
      nlinarith [t.2.1, t.2.2, mul_nonneg t.2.1 (sub_nonneg.2 hz3)]
    rw [nR, abs_of_nonneg (by linarith)]; exact hge
  have h2 : JoinedIn (ball (0 : ℂ) 3)ᶜ (‖z‖ : ℂ) z := by
    refine ⟨{ toFun := fun t ↦ (‖z‖ : ℂ) * exp ((((t : ℝ) * Complex.arg z : ℝ) : ℂ) * I)
              continuous_toFun := by fun_prop
              source' := by simp
              target' := by simp }, fun t ↦ key _ ?_⟩
    change 3 ≤ ‖(‖z‖ : ℂ) * exp ((((t : ℝ) * Complex.arg z : ℝ) : ℂ) * I)‖
    rw [norm_mul, nR, aonn (nnn z), neom, mul_one]; exact hz3
  exact h1.trans h2

lemma ten_notMem_U : (10 : ℂ) ∉ U := by
  intro h10
  have hpc : IsPathConnected U := (isOpen_U.isConnected_iff_isPathConnected).mp isConnected_U
  obtain ⟨γ, hγU⟩ := hpc.joinedIn z0 z0_mem_U 10 h10
  set C : Set ℂ := Set.range γ
  have hC_comp : IsCompact C := isCompact_range γ.continuous
  have hC_conn : IsConnected C := isConnected_range γ.continuous
  have hC_sub : C ⊆ snowflakeCurveᶜ := by
    rintro _ ⟨t, rfl⟩
    exact connectedComponentIn_subset snowflakeCurveᶜ z0 (hγU t)
  have hC_disj : Disjoint C snowflakeCurve := Set.disjoint_iff.mpr fun x ⟨hxC, hxK⟩ ↦ hC_sub hxC hxK
  have hpos_dist : ∃ ε > 0, ∀ x ∈ C, ∀ y ∈ snowflakeCurve, ε ≤ dist x y := by
    by_cases hCne : C.Nonempty
    · obtain ⟨⟨x, y⟩, ⟨hxC, hyK⟩, hmin⟩ :=
        (hC_comp.prod isCompact_snowflakeCurve).exists_isMinOn
          (hCne.prod isConnected_snowflakeCurve.nonempty)
          (f := fun p : ℂ × ℂ ↦ dist p.1 p.2) continuous_dist.continuousOn
      have hne : x ≠ y := fun h ↦ Set.disjoint_iff.mp hC_disj ⟨hxC, h ▸ hyK⟩
      exact ⟨dist x y, dist_pos.mpr hne, fun a ha b hb ↦ isMinOn_iff.mp hmin (a, b) ⟨ha, hb⟩⟩
    · exact ⟨1, zero_lt_one, fun a ha ↦ absurd ⟨a, ha⟩ hCne⟩
  obtain ⟨ε, hε, hε_le⟩ := hpos_dist
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (1 / 3 : ℝ) ^ n < ε := exists_pow_lt_of_lt_one hε (by norm_num)
  have hC_avoid : C ⊆ (pTr (snowflakePoly n))ᶜ := by
    intro x hxC hxP
    have hxA := snowflakePoly_trace_subset n hxP
    rw [Set.mem_iUnion] at hxA
    obtain ⟨e, z, hz, rfl⟩ := hxA
    obtain ⟨l, hl, w, hw, rfl⟩ := (mem_kochApprox_iff_word n z).mp hz
    have hyK : sideMap e (l.foldr (fun i u ↦ kochMap i u) 0) ∈ snowflakeCurve := by
      rw [snowflakeCurve_eq_iUnion]
      refine Set.mem_iUnion.mpr ⟨e, _, ?_, rfl⟩
      rw [kochCurve]
      exact subset_closure ⟨l, rfl⟩
    have hdist_le : dist (sideMap e (l.foldr (fun i u ↦ kochMap i u) w))
        (sideMap e (l.foldr (fun i u ↦ kochMap i u) 0)) ≤ (1 / 3 : ℝ) ^ n := by
      rw [sideMap_dist, kochMap_word_dist, hl, dist_eq_norm, sub_zero]
      have hw_le : ‖w‖ ≤ 1 := by simpa using kochTri_diam_le_one hw zero_mem_kochTri
      have hpow : (1 / 3 : ℝ) ^ n = 1 / 3 ^ n := by rw [one_div, inv_pow, one_div]
      rw [hpow]
      exact div_le_div_of_nonneg_right hw_le (by positivity)
    have hge := hε_le _ hxC _ hyK
    linarith
  have hconst_C : winding (snowflakePoly n) z0 = winding (snowflakePoly n) 10 := by
    have hcont := (continuousOn_winding (snowflakePoly n)).mono hC_avoid
    have hint : ∀ x ∈ C, ∃ k : ℤ, winding (snowflakePoly n) x = (k : ℂ) := fun x hx ↦
      exists_int_winding (snowflakePoly_ne_nil n)
        ((snowflakePoly_closed n).1.trans (snowflakePoly_closed n).2.symm) (hC_avoid hx)
    have hclopen : ∀ c : ℂ, IsClopen {x : C | winding (snowflakePoly n) x.1 = c} := fun c ↦ by
      have hcont_sub : Continuous (fun x : C ↦ winding (snowflakePoly n) x.1) :=
        hcont.comp_continuous continuous_subtype_val fun x ↦ x.2
      refine ⟨isClosed_eq hcont_sub continuous_const, ?_⟩
      rw [isOpen_iff_mem_nhds]
      intro x hx
      have hx' : winding (snowflakePoly n) x.1 = c := hx
      have hball : (fun y : C ↦ winding (snowflakePoly n) y.1) ⁻¹' ball c (1 / 2) ∈ 𝓝 x :=
        hcont_sub.continuousAt.preimage_mem_nhds
          (isOpen_ball.mem_nhds (by rw [hx']; exact mbs (by norm_num)))
      filter_upwards [hball] with y hy
      obtain ⟨kx, hkx⟩ := hint x.1 x.2
      obtain ⟨ky, hky⟩ := hint y.1 y.2
      have hy' : ‖winding (snowflakePoly n) y.1 - c‖ < 1 / 2 := mem_ball_iff_norm.mp hy
      rw [← hx', hkx, hky] at hy'
      have hdiff : |((ky - kx : ℤ) : ℝ)| < 1 / 2 := by
        have : ‖(ky : ℂ) - (kx : ℂ)‖ = |((ky - kx : ℤ) : ℝ)| := by
          rw [show (ky : ℂ) - (kx : ℂ) = (((ky - kx : ℤ) : ℝ) : ℂ) by push_cast; ring, nR]
        rwa [← this]
      have hkeq : ky = kx := by
        have hlt : |ky - kx| < 1 := by
          have h1 : |((ky - kx : ℤ) : ℝ)| < 1 := hdiff.trans (by norm_num)
          exact_mod_cast h1
        have := Int.abs_lt_one_iff.mp hlt
        omega
      change winding (snowflakePoly n) y.1 = c
      rw [← hx', hkx, hky, hkeq]
    haveI : ConnectedSpace C := Subtype.connectedSpace hC_conn
    have h1 : ({x : C | winding (snowflakePoly n) x.1 = winding (snowflakePoly n) z0} : Set C) = Set.univ := by
      refine (isClopen_iff.mp (hclopen _)).resolve_left ?_
      exact Set.nonempty_iff_ne_empty.mp ⟨⟨z0, ⟨0, γ.source⟩⟩, rfl⟩
    have hmem : (⟨10, ⟨1, γ.target⟩⟩ : C) ∈
        ({x : C | winding (snowflakePoly n) x.1 = winding (snowflakePoly n) z0} : Set C) := by
      rw [h1]; exact Set.mem_univ _
    exact (show winding (snowflakePoly n) 10 = winding (snowflakePoly n) z0 from hmem).symm
  -- Also winding (snowflakePoly n) 10 = 0 since (ball 0 3)ᶜ is connected and unbounded!
  have h10_zero : winding (snowflakePoly n) 10 = 0 := by
    have hsub : pTr (snowflakePoly n) ⊆ ball (0 : ℂ) 3 :=
      (snowflakePoly_trace_subset n).trans (snowflakeApprox_subset_ball n)
    have h10m : (10 : ℂ) ∈ (ball (0 : ℂ) 3)ᶜ := fun h ↦ by
      have := mb0.mp h; norm_num at this
    have hcompl_conn : IsConnected (ball (0 : ℂ) 3)ᶜ := by
      have hpc_ext : IsPathConnected (ball (0 : ℂ) 3)ᶜ :=
        ⟨10, h10m, fun z hz ↦ joinedIn_ball_compl (not_lt.mp fun h ↦ hz (mb0.mpr h))⟩
      exact hpc_ext.isConnected
    have hcompl_ub : ¬Bornology.IsBounded (ball (0 : ℂ) 3)ᶜ := by
      intro hb
      obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : ℂ)
      have hmem : ((max R 3 + 1 : ℝ) : ℂ) ∈ (ball (0 : ℂ) 3)ᶜ := by
        simp only [mem_compl_iff, mb0, nR, not_lt]
        rw [abs_of_nonneg (by linarith [le_max_right R 3])]
        linarith [le_max_right R 3]
      have hle := mem_closedBall_zero_iff.mp (hR hmem)
      rw [nR, abs_of_nonneg (by linarith [le_max_right R 3])] at hle
      linarith [le_max_left R 3]
    exact winding_eq_zero_on_compl hcompl_conn hcompl_ub
      (snowflakePoly_ne_nil n) ((snowflakePoly_closed n).1.trans (snowflakePoly_closed n).2.symm)
      hsub _ h10m
  rw [snowflakePoly_winding_z0 n, h10_zero] at hconst_C
  norm_num at hconst_C


/-! Outer shells `Hshell n` and `U ⊆ Hshell n` -/

noncomputable def wordMap (l : List (Fin 4)) (z : ℂ) : ℂ :=
  l.foldr (fun i u ↦ kochMap i u) z

lemma wordMap_append (l₁ l₂ : List (Fin 4)) (z : ℂ) :
    wordMap (l₁ ++ l₂) z = wordMap l₁ (wordMap l₂ z) := by
  unfold wordMap; rw [List.foldr_append]

lemma wordMap_dist (l : List (Fin 4)) (x y : ℂ) :
    dist (wordMap l x) (wordMap l y) = dist x y / 3 ^ l.length :=
  kochMap_word_dist l x y

lemma continuous_wordMap (l : List (Fin 4)) : Continuous (wordMap l) := by
  induction l with
  | nil => exact continuous_id
  | cons i l ih => exact (continuous_kochMap i).comp ih

def T0Cl : Set ℂ :=
  {z : ℂ | 0 ≤ z.im ∧ z.im ≤ Real.sqrt 3 * z.re ∧ z.im ≤ Real.sqrt 3 * (1 - z.re)}

def midTri : Set ℂ :=
  {z : ℂ | 0 < z.im ∧ z.im < Real.sqrt 3 * (z.re - 1 / 3) ∧ z.im < Real.sqrt 3 * (2 / 3 - z.re)}

def midTriCl : Set ℂ :=
  {z : ℂ | 0 ≤ z.im ∧ z.im ≤ Real.sqrt 3 * (z.re - 1 / 3) ∧ z.im ≤ Real.sqrt 3 * (2 / 3 - z.re)}

def notchL : Set ℂ :=
  {z : ℂ | z ∈ kochTri ∧ z.re < 1 / 3 ∧ 1 / 3 < z.re + Real.sqrt 3 * z.im}

def notchR : Set ℂ :=
  {z : ℂ | z ∈ kochTri ∧ 2 / 3 < z.re ∧ 1 / 3 < (1 - z.re) + Real.sqrt 3 * z.im}

def outerL : Set ℂ :=
  {z : ℂ | 0 < z.im ∧ 0 < z.re ∧ z.re < Real.sqrt 3 * z.im ∧ z.re + Real.sqrt 3 * z.im < 1}

def outerR : Set ℂ :=
  {z : ℂ | 0 < z.im ∧ z.re < 1 ∧ 1 - z.re < Real.sqrt 3 * z.im ∧ (1 - z.re) + Real.sqrt 3 * z.im < 1}

noncomputable def Hshell (n : ℕ) : Set ℂ :=
  T0Cl ∪ (⋃ (e : Fin 3) (l : List (Fin 4)) (_ : l.length < n),
    sideMap e '' (wordMap l '' midTriCl)) ∪
    (⋃ (e : Fin 3) (l : List (Fin 4)) (_ : l.length = n),
      sideMap e '' (wordMap l '' kochTri))

lemma Hshell_zero_eq : Hshell 0 = T0Cl ∪ ⋃ e : Fin 3, sideMap e '' kochTri := by
  ext z
  simp only [Hshell, Nat.not_lt_zero, Set.iUnion_of_empty, Set.iUnion_empty, Set.union_empty,
    Set.mem_union, Set.mem_iUnion, List.length_eq_zero_iff]
  constructor
  · rintro (h | ⟨e, l, rfl, w, ⟨v, hv, rfl⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e, v, hv, rfl⟩
  · rintro (h | ⟨e, w, hw, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e, [], rfl, w, ⟨w, hw, rfl⟩, rfl⟩

lemma convex_T0Cl : Convex ℝ T0Cl := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    nlinarith [hx.1, hy.1]
  · simp only [Complex.add_im, Complex.add_re, Complex.real_smul, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero]
    nlinarith [hx.2.1, hy.2.1]
  · simp only [Complex.add_im, Complex.add_re, Complex.real_smul, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero]
    have e : Real.sqrt 3 * (1 - (a * x.re + b * y.re)) =
        a * (Real.sqrt 3 * (1 - x.re)) + b * (Real.sqrt 3 * (1 - y.re)) := by
      linear_combination (-Real.sqrt 3) * hab
    rw [e]
    have p1 := mul_le_mul_of_nonneg_left hx.2.2 ha
    have p2 := mul_le_mul_of_nonneg_left hy.2.2 hb
    linarith

lemma z0_mem_T0Cl : z0 ∈ T0Cl :=
  ⟨z0_mem_T0.1.le, z0_mem_T0.2.1.le, z0_mem_T0.2.2.le⟩

lemma seg_side (e : Fin 3) (X Y s u : ℂ)
    (h1 : s * ((Real.sqrt 3 : ℂ) / 6 + Y) = (Real.sqrt 3 : ℂ) / 6)
    (h2 : u * ((Real.sqrt 3 : ℂ) / 6 + Y) = (Real.sqrt 3 : ℂ) / 6 * X + Y / 2)
    (hD : (Real.sqrt 3 : ℂ) / 6 + Y ≠ 0) :
    z0 + s * (sideMap e (X + Y * I) - z0) = sideMap e u := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hS2 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast hsq3
  have hw := w6_eq
  have hz : z0 = 1 / 2 + (Real.sqrt 3 : ℂ) / 6 * I := by unfold z0; rw [w6_eq]; ring
  have hI2 := Complex.I_sq
  apply mul_right_cancel₀ hD
  fin_cases e
  · change (z0 + s * (w6 * (X + Y * I) - z0)) * ((Real.sqrt 3 : ℂ) / 6 + Y) =
      (w6 * u) * ((Real.sqrt 3 : ℂ) / 6 + Y)
    rw [hz, hw]
    linear_combination ((1 / 2 + (Real.sqrt 3 / 2 : ℂ) * I) * (X + Y * I) -
      (1 / 2 + (Real.sqrt 3 : ℂ) / 6 * I)) * h1 - (1 / 2 + (Real.sqrt 3 / 2 : ℂ) * I) * h2 +
      Y / 12 * (I ^ 2 * hS2 + 3 * hI2)
  · change (z0 + s * (w6 + (1 - w6) * (X + Y * I) - z0)) * ((Real.sqrt 3 : ℂ) / 6 + Y) =
      (w6 + (1 - w6) * u) * ((Real.sqrt 3 : ℂ) / 6 + Y)
    rw [hz, hw]
    linear_combination ((1 / 2 + (Real.sqrt 3 / 2 : ℂ) * I) +
      (1 - (1 / 2 + (Real.sqrt 3 / 2 : ℂ) * I)) * (X + Y * I) -
      (1 / 2 + (Real.sqrt 3 : ℂ) / 6 * I)) * h1 - (1 - (1 / 2 + (Real.sqrt 3 / 2 : ℂ) * I)) * h2 -
      Y / 12 * (I ^ 2 * hS2 + 3 * hI2)
  · change (z0 + s * (1 - (X + Y * I) - z0)) * ((Real.sqrt 3 : ℂ) / 6 + Y) =
      (1 - u) * ((Real.sqrt 3 : ℂ) / 6 + Y)
    rw [hz]
    linear_combination (1 - (X + Y * I) - (1 / 2 + (Real.sqrt 3 : ℂ) / 6 * I)) * h1 + h2

lemma Hshell_zero_star (z : ℂ) (hz : z ∈ Hshell 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    z0 + (t : ℂ) * (z - z0) ∈ Hshell 0 := by
  have hconv : z0 + (t : ℂ) * (z - z0) = (1 - t) • z0 + t • z := by
    simp only [Complex.real_smul]; push_cast; ring
  rw [Hshell_zero_eq] at hz ⊢
  rcases hz with hzT | hzS
  · left; rw [hconv]; exact convex_T0Cl z0_mem_T0Cl hzT (by linarith) ht0 (by ring)
  · rw [Set.mem_iUnion] at hzS
    obtain ⟨e, w, hw, rfl⟩ := hzS
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hw_re0 : 0 ≤ w.re := by nlinarith [hw.1, hw.2.1]
    have hw_re1 : w.re ≤ 1 := by nlinarith [hw.1, hw.2.2]
    -- The segment from z0 to sideMap e w crosses side e at s* = (√3/6) / (√3/6 + w.im) ∈ (0, 1]
    let d : ℝ := Real.sqrt 3 / 6 + w.im
    have hd_pos : 0 < d := by dsimp only [d]; linarith [hw.1]
    let s : ℝ := (Real.sqrt 3 / 6) / d
    have hs0 : 0 < s := div_pos (by positivity) hd_pos
    have hs1 : s ≤ 1 := (div_le_one hd_pos).mpr (by dsimp only [d]; linarith [hw.1])
    let p : ℂ := z0 + (s : ℂ) * (sideMap e w - z0)
    -- Compute p = sideMap e ((w_p : ℝ) : ℂ) with w_p ∈ [0, 1]
    have hp_on_seg : ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ p = sideMap e (u : ℂ) := by
      let u : ℝ := (Real.sqrt 3 / 6 * w.re + w.im * (1 / 2)) / d
      refine ⟨u, div_nonneg (by nlinarith [hw.1]) hd_pos.le,
        (div_le_one hd_pos).mpr (by dsimp only [d]; nlinarith [hw.1]), ?_⟩
      have e1 : s * (Real.sqrt 3 / 6 + w.im) = Real.sqrt 3 / 6 := div_mul_cancel₀ _ hd_pos.ne'
      have e2 : u * (Real.sqrt 3 / 6 + w.im) = Real.sqrt 3 / 6 * w.re + w.im * (1 / 2) :=
        div_mul_cancel₀ _ hd_pos.ne'
      have e3 : (Real.sqrt 3 / 6 + w.im : ℝ) ≠ 0 := hd_pos.ne'
      have h := seg_side e (w.re : ℂ) (w.im : ℂ) (s : ℂ) (u : ℂ) (by exact_mod_cast e1)
        (by
          have e2' : ((u * (Real.sqrt 3 / 6 + w.im) : ℝ) : ℂ) =
            ((Real.sqrt 3 / 6 * w.re + w.im * (1 / 2) : ℝ) : ℂ) := by rw [e2]
          push_cast at e2'
          linear_combination e2')
        (by exact_mod_cast e3)
      rwa [Complex.re_add_im] at h
    obtain ⟨u, hu0, hu1, hp_eq⟩ := hp_on_seg
    have hu_koch : (u : ℂ) ∈ kochTri := by
      refine ⟨by simp, by simp [hu0], by simp [hu1]⟩
    have hp_side : p ∈ sideMap e '' kochTri := ⟨(u : ℂ), hu_koch, hp_eq.symm⟩
    have hp_T0Cl : p ∈ T0Cl := by
      rw [hp_eq]
      fin_cases e
      · refine ⟨?_, ?_, ?_⟩ <;> simp [sideMap, w6_re, w6_im] <;> nlinarith [hsq3]
      · refine ⟨?_, ?_, ?_⟩ <;> simp [sideMap, w6_re, w6_im] <;> nlinarith [hsq3]
      · refine ⟨by simp [sideMap], by simp [sideMap]; nlinarith, by simp [sideMap]; nlinarith⟩
    rcases le_or_gt t s with hts | hst
    · left
      have hlam : z0 + (t : ℂ) * (sideMap e w - z0) = (1 - t / s) • z0 + (t / s) • p := by
        dsimp only [p]
        simp only [Complex.real_smul]
        have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
        push_cast; field_simp [hsne]; ring
      rw [hlam]
      exact convex_T0Cl z0_mem_T0Cl hp_T0Cl
        (sub_nonneg.mpr ((div_le_one hs0).mpr hts)) (div_nonneg ht0 hs0.le) (by ring)
    · right
      refine Set.mem_iUnion.mpr ⟨e, ?_⟩
      have hs_lt : s < 1 := lt_of_lt_of_le hst ht1
      have h1ms : 0 < 1 - s := by linarith
      let α : ℝ := (t - s) / (1 - s)
      have hα0 : 0 ≤ α := div_nonneg (by linarith) h1ms.le
      have hα1 : α ≤ 1 := (div_le_one h1ms).mpr (by linarith)
      have hlam : z0 + (t : ℂ) * (sideMap e w - z0) = (1 - α) • p + α • sideMap e w := by
        have hα : α * (1 - s) = t - s := div_mul_cancel₀ _ h1ms.ne'
        have hαC : (α : ℂ) * (1 - (s : ℂ)) = (t : ℂ) - (s : ℂ) := by exact_mod_cast hα
        dsimp only [p]
        simp only [Complex.real_smul]
        push_cast
        linear_combination -(sideMap e w - z0) * hαC
      rw [hlam, hp_eq]
      have haff : (1 - α) • sideMap e (u : ℂ) + α • sideMap e w =
          sideMap e ((1 - α) • (u : ℂ) + α • w) := by
        fin_cases e <;> simp only [sideMap, Complex.real_smul] <;> push_cast <;> ring
      rw [haff]
      exact ⟨_, convex_kochTri hu_koch hw (by linarith) hα0 (by ring), rfl⟩

lemma Hshell_zero_subset_ball : Hshell 0 ⊆ ball (0 : ℂ) 3 := by
  rw [Hshell_zero_eq]
  rintro z (hzT | hzS)
  · rw [mb0]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hre0 : 0 ≤ z.re := by nlinarith [hzT.1, hzT.2.1, Real.sqrt_nonneg 3]
    have hre1 : z.re ≤ 1 := by nlinarith [hzT.1, hzT.2.2, Real.sqrt_nonneg 3]
    have him1 : z.im ≤ 1 := by
      have : Real.sqrt 3 ≤ 2 := by nlinarith [Real.sqrt_nonneg 3]
      nlinarith [hzT.2.1, hzT.2.2]
    have hsq : ‖z‖ ^ 2 ≤ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith [hzT.1]
    nlinarith [nnn z]
  · exact snowflakeApprox_subset_ball 0 hzS

lemma U_subset_Hshell_zero : U ⊆ Hshell 0 := by
  have hcompl_pc : IsPathConnected (Hshell 0)ᶜ := by
    refine ⟨10, fun h ↦ by
        have := mb0.mp (Hshell_zero_subset_ball h); norm_num at this,
      fun z hz ↦ ?_⟩
    -- Path from z radially outward from z0 to a point of norm ≥ 3
    have hne : z ≠ z0 := fun h ↦ hz (h ▸ (Hshell_zero_eq ▸ Or.inl z0_mem_T0Cl))
    have hpos : 0 < ‖z - z0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    let T : ℝ := max 1 (4 / ‖z - z0‖)
    have hT1 : 1 ≤ T := le_max_left _ _
    let y : ℂ := z0 + (T : ℂ) * (z - z0)
    have hy_norm : 3 ≤ ‖y‖ := by
      have hz0_norm : ‖z0‖ ≤ 1 := by
        have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hsq : ‖z0‖ ^ 2 ≤ 1 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, z0_re, z0_im]; nlinarith
        nlinarith [nnn z0]
      have hT_mul : 4 ≤ T * ‖z - z0‖ := by
        calc 4 = (4 / ‖z - z0‖) * ‖z - z0‖ := (div_mul_cancel₀ 4 hpos.ne').symm
          _ ≤ T * ‖z - z0‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le
      have htri : ‖(T : ℂ) * (z - z0)‖ - ‖z0‖ ≤ ‖y‖ := by
        have h1 := norm_sub_le y z0
        have h2 : y - z0 = (T : ℂ) * (z - z0) := by dsimp only [y]; ring
        rw [h2] at h1
        linarith
      rw [norm_mul, nR, abs_of_nonneg (by linarith)] at htri
      linarith
    have h1 : JoinedIn (Hshell 0)ᶜ z y := by
      refine ⟨{ toFun := fun t ↦ z0 + ((1 + (t : ℝ) * (T - 1) : ℝ) : ℂ) * (z - z0)
                continuous_toFun := by fun_prop
                source' := by simp
                target' := by simp [y] }, fun t hmem ↦ ?_⟩
      change z0 + ((1 + (t : ℝ) * (T - 1) : ℝ) : ℂ) * (z - z0) ∈ Hshell 0 at hmem
      set s : ℝ := 1 + (t : ℝ) * (T - 1)
      have hs1 : 1 ≤ s := by dsimp only [s]; nlinarith [t.2.1, hT1]
      have hs0 : 0 < s := by linarith
      have hz_eq : z = z0 + ((1 / s : ℝ) : ℂ) * (z0 + (s : ℂ) * (z - z0) - z0) := by
        have h : ((1 / s : ℝ) : ℂ) * (s : ℂ) = 1 := by exact_mod_cast one_div_mul_cancel hs0.ne'
        linear_combination -(z - z0) * h
      rw [hz_eq] at hz
      exact hz (Hshell_zero_star _ hmem (by positivity) ((div_le_one hs0).mpr hs1))
    -- Connect y to 10 in (ball 0 3)ᶜ ⊆ (Hshell 0)ᶜ
    have hsub : (ball (0 : ℂ) 3)ᶜ ⊆ (Hshell 0)ᶜ := fun x hx hH ↦ hx (Hshell_zero_subset_ball hH)
    exact ((joinedIn_ball_compl hy_norm).mono hsub).trans h1.symm
  have hcompl_sub : (Hshell 0)ᶜ ⊆ snowflakeCurveᶜ := fun z hz hK ↦ by
    apply hz
    rw [Hshell_zero_eq]
    right
    rw [snowflakeCurve_eq_iUnion, Set.mem_iUnion] at hK
    obtain ⟨e, w, hw, rfl⟩ := hK
    exact Set.mem_iUnion.mpr ⟨e, w, kochCurve_subset_kochTri hw, rfl⟩
  intro z hzU
  by_contra hzH
  have h10_mem : (10 : ℂ) ∈ (Hshell 0)ᶜ := fun h ↦ by
    have := mb0.mp (Hshell_zero_subset_ball h); norm_num at this
  have hcomp : (Hshell 0)ᶜ ⊆ connectedComponentIn snowflakeCurveᶜ z :=
    hcompl_pc.isConnected.isPreconnected.subset_connectedComponentIn hzH hcompl_sub
  have h10_in : (10 : ℂ) ∈ connectedComponentIn snowflakeCurveᶜ z := hcomp h10_mem
  have heq : connectedComponentIn snowflakeCurveᶜ z = U :=
    (connectedComponentIn_eq (show z ∈ connectedComponentIn snowflakeCurveᶜ z0 from hzU)).symm
  rw [heq] at h10_in
  exact ten_notMem_U h10_in

lemma U_subset_ball : U ⊆ ball (0 : ℂ) 3 := U_subset_Hshell_zero.trans Hshell_zero_subset_ball

lemma U_compl_unbounded : ¬Bornology.IsBounded Uᶜ := by
  intro hb
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : ℂ)
  have hmem : ((max R 3 + 1 : ℝ) : ℂ) ∈ Uᶜ := fun hU ↦ by
    have hlt := mb0.mp (U_subset_ball hU)
    rw [nR, abs_of_nonneg (by linarith [le_max_right R 3])] at hlt
    linarith [le_max_right R 3]
  have hle := mem_closedBall_zero_iff.mp (hR hmem)
  rw [nR, abs_of_nonneg (by linarith [le_max_right R 3])] at hle
  linarith [le_max_left R 3]

lemma kochTri_decomp {z : ℂ} (hz : z ∈ kochTri) :
    z ∈ midTriCl ∨ (∃ i : Fin 4, z ∈ kochMap i '' kochTri) ∨ z ∈ notchL ∨ z ∈ notchR := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  by_cases hlt1 : z.re < 1 / 3
  · by_cases hsum : z.re + Real.sqrt 3 * z.im ≤ 1 / 3
    · right; left; refine ⟨0, 3 * z, ?_, by simp [kochMap]⟩
      refine ⟨by simp; linarith [hz.1], by simp; nlinarith [hz.2.1], by simp; linarith⟩
    · right; right; left; exact ⟨hz, hlt1, lt_of_not_ge hsum⟩
  · push Not at hlt1
    by_cases hgt2 : 2 / 3 < z.re
    · by_cases hsum : (1 - z.re) + Real.sqrt 3 * z.im ≤ 1 / 3
      · right; left; refine ⟨3, 3 * z - 2, ?_, by simp [kochMap]; ring⟩
        refine ⟨by simp; linarith [hz.1], by simp; nlinarith [hz.2.1], by simp; linarith [hz.2.2]⟩
      · right; right; right; exact ⟨hz, hgt2, lt_of_not_ge hsum⟩
    · push Not at hgt2
      by_cases hm1 : z.im ≤ Real.sqrt 3 * (z.re - 1 / 3)
      · by_cases hm2 : z.im ≤ Real.sqrt 3 * (2 / 3 - z.re)
        · left; exact ⟨hz.1, hm1, hm2⟩
        · push Not at hm2
          right; left
          refine ⟨2, 3 * w6 * (z - (1 / 3 + w6 / 3)), ?_, ?_⟩
          · have hre : (3 * w6 * (z - (1 / 3 + w6 / 3))).re =
                (3 / 2) * (z.re - 1 / 2) - (3 * Real.sqrt 3 / 2) * (z.im - Real.sqrt 3 / 6) := by
              simp [w6_re, w6_im]; ring
            have him : (3 * w6 * (z - (1 / 3 + w6 / 3))).im =
                (3 * Real.sqrt 3 / 2) * (z.re - 1 / 2) + (3 / 2) * (z.im - Real.sqrt 3 / 6) := by
              simp [w6_re, w6_im]; ring
            rw [kochTri, mem_setOf_eq, hre, him]
            refine ⟨by nlinarith [hsq3, hm2], by nlinarith [hsq3, hz.2.2], by nlinarith [hsq3, hgt2]⟩
          · simp only [kochMap]
            have hmul : starRingEnd ℂ w6 * w6 = 1 := by
              rw [Complex.conj_mul', norm_w6]; simp
            calc 1 / 3 + w6 / 3 + starRingEnd ℂ w6 * (3 * w6 * (z - (1 / 3 + w6 / 3))) / 3
                = 1 / 3 + w6 / 3 + (starRingEnd ℂ w6 * w6) * (z - (1 / 3 + w6 / 3)) := by ring
              _ = z := by rw [hmul]; ring
      · push Not at hm1
        right; left
        refine ⟨1, 3 * starRingEnd ℂ w6 * (z - 1 / 3), ?_, ?_⟩
        · have hre : (3 * starRingEnd ℂ w6 * (z - 1 / 3)).re =
              (3 / 2) * (z.re - 1 / 3) + (3 * Real.sqrt 3 / 2) * z.im := by
            simp [w6_re, w6_im]; ring
          have him : (3 * starRingEnd ℂ w6 * (z - 1 / 3)).im =
              -(3 * Real.sqrt 3 / 2) * (z.re - 1 / 3) + (3 / 2) * z.im := by
            simp [w6_re, w6_im]; ring
          rw [kochTri, mem_setOf_eq, hre, him]
          refine ⟨by nlinarith [hsq3, hm1], by nlinarith [hsq3, hlt1], by nlinarith [hsq3, hz.2.1]⟩
        · simp only [kochMap]
          have hmul : w6 * starRingEnd ℂ w6 = 1 := by
            rw [Complex.mul_conj', norm_w6]; simp
          calc 1 / 3 + w6 * (3 * starRingEnd ℂ w6 * (z - 1 / 3)) / 3
              = 1 / 3 + (w6 * starRingEnd ℂ w6) * (z - 1 / 3) := by ring
            _ = z := by rw [hmul]; ring

lemma kochMap_outer_mem (i : Fin 4) {z : ℂ} (hz : z ∈ outerL ∪ outerR) :
    kochMap i z ∈ outerL ∪ outerR ∪ notchL ∪ notchR := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rcases hz with ⟨hy, hx0, hxy, hsum⟩ | ⟨hy, hx1, hxy, hsum⟩
  · match i with
    | 0 =>
      left; left; left
      refine ⟨by simp [kochMap]; linarith, by simp [kochMap]; linarith,
        by simp [kochMap]; linarith, by simp [kochMap]; linarith⟩
    | 1 =>
      left; right
      have hre : (kochMap 1 z).re = 1 / 3 + (z.re - Real.sqrt 3 * z.im) / 6 := by
        simp [kochMap, w6_re, w6_im]; ring
      have him : (kochMap 1 z).im = (Real.sqrt 3 * z.re + z.im) / 6 := by
        simp [kochMap, w6_re, w6_im]; ring
      refine ⟨⟨by rw [him]; nlinarith, by rw [hre, him]; nlinarith [hsq3],
        by rw [hre, him]; nlinarith [hsq3]⟩, by rw [hre]; linarith, by rw [hre, him]; nlinarith [hsq3]⟩
    | 2 =>
      left; left; right
      have hre : (kochMap 2 z).re = 1 / 2 + (z.re + Real.sqrt 3 * z.im) / 6 := by
        simp [kochMap, w6_re, w6_im]; ring
      have him : (kochMap 2 z).im = Real.sqrt 3 / 6 + (-Real.sqrt 3 * z.re + z.im) / 6 := by
        simp [kochMap, w6_re, w6_im]; ring
      refine ⟨by rw [him]; nlinarith [hsq3], by rw [hre]; linarith,
        by rw [hre, him]; nlinarith [hsq3], by rw [hre, him]; nlinarith [hsq3]⟩
    | 3 =>
      right
      have hre : (kochMap 3 z).re = 2 / 3 + z.re / 3 := by simp [kochMap]
      have him : (kochMap 3 z).im = z.im / 3 := by simp [kochMap]
      refine ⟨⟨by rw [him]; linarith, by rw [hre, him]; nlinarith,
        by rw [hre, him]; linarith⟩, by rw [hre]; linarith, by rw [hre, him]; linarith⟩
  · match i with
    | 0 =>
      left; right
      have hre : (kochMap 0 z).re = z.re / 3 := by simp [kochMap]
      have him : (kochMap 0 z).im = z.im / 3 := by simp [kochMap]
      refine ⟨⟨by rw [him]; linarith, by rw [hre, him]; linarith,
        by rw [hre, him]; nlinarith⟩, by rw [hre]; linarith, by rw [hre, him]; linarith⟩
    | 1 =>
      left; left; left
      have hre : (kochMap 1 z).re = 1 / 3 + (z.re - Real.sqrt 3 * z.im) / 6 := by
        simp [kochMap, w6_re, w6_im]; ring
      have him : (kochMap 1 z).im = (Real.sqrt 3 * z.re + z.im) / 6 := by
        simp [kochMap, w6_re, w6_im]; ring
      refine ⟨by rw [him]; nlinarith [hsq3], by rw [hre]; linarith,
        by rw [hre, him]; nlinarith [hsq3], by rw [hre, him]; nlinarith [hsq3]⟩
    | 2 =>
      right
      have hre : (kochMap 2 z).re = 1 / 2 + (z.re + Real.sqrt 3 * z.im) / 6 := by
        simp [kochMap, w6_re, w6_im]; ring
      have him : (kochMap 2 z).im = Real.sqrt 3 / 6 + (-Real.sqrt 3 * z.re + z.im) / 6 := by
        simp [kochMap, w6_re, w6_im]; ring
      refine ⟨⟨by rw [him]; nlinarith [hsq3], by rw [hre, him]; nlinarith [hsq3],
        by rw [hre, him]; nlinarith [hsq3]⟩, by rw [hre]; linarith, by rw [hre, him]; nlinarith [hsq3]⟩
    | 3 =>
      left; left; right
      refine ⟨by simp [kochMap]; linarith, by simp [kochMap]; linarith,
        by simp [kochMap]; linarith, by simp [kochMap]; linarith⟩

lemma sideMap_outer_notMem_Hshell_zero (e : Fin 3) {z : ℂ} (hz : z ∈ outerL ∪ outerR) :
    sideMap e z ∉ Hshell 0 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  -- Helper bounds on ALL of Hshell 0:
  have hH_re0 : ∀ w ∈ Hshell 0, 0 ≤ w.re := by
    intro w hw; rw [Hshell_zero_eq] at hw
    rcases hw with hwT | hwS
    · nlinarith [hwT.1, hwT.2.1]
    · rw [Set.mem_iUnion] at hwS; obtain ⟨e', u, hu, rfl⟩ := hwS
      fin_cases e'
      · simp [sideMap, w6_re, w6_im]; linarith [hu.2.1]
      · simp [sideMap, w6_re, w6_im]; nlinarith [hu.1, hu.2.1]
      · simp [sideMap]; nlinarith [hu.1, hu.2.2]
  have hH_re1 : ∀ w ∈ Hshell 0, w.re ≤ 1 := by
    intro w hw; rw [Hshell_zero_eq] at hw
    rcases hw with hwT | hwS
    · nlinarith [hwT.1, hwT.2.2]
    · rw [Set.mem_iUnion] at hwS; obtain ⟨e', u, hu, rfl⟩ := hwS
      fin_cases e'
      · simp [sideMap, w6_re, w6_im]; nlinarith [hu.1, hu.2.2]
      · simp [sideMap, w6_re, w6_im]; linarith [hu.2.2]
      · simp [sideMap]; nlinarith [hu.1, hu.2.1]
  have hH_top_L : ∀ w ∈ Hshell 0, Real.sqrt 3 * w.im - w.re ≤ 1 := by
    intro w hw; rw [Hshell_zero_eq] at hw
    rcases hw with hwT | hwS
    · nlinarith [hwT.2.1, hwT.2.2, hsq3]
    · rw [Set.mem_iUnion] at hwS; obtain ⟨e', u, hu, rfl⟩ := hwS
      have hre0 : 0 ≤ u.re := by nlinarith [hu.1, hu.2.1]
      have hre1 : u.re ≤ 1 := by nlinarith [hu.1, hu.2.2]
      fin_cases e'
      · simp [sideMap, w6_re, w6_im]
        have h1 : Real.sqrt 3 * (2⁻¹ * u.im + Real.sqrt 3 / 2 * u.re) -
            (2⁻¹ * u.re - Real.sqrt 3 / 2 * u.im) = u.re + Real.sqrt 3 * u.im := by nlinarith [hsq3]
        linarith [hu.2.2]
      · simp [sideMap, w6_re, w6_im]
        have h1 : Real.sqrt 3 * (Real.sqrt 3 / 2 + ((1 - 2⁻¹) * u.im + -(Real.sqrt 3 / 2 * u.re))) -
            (2⁻¹ + ((1 - 2⁻¹) * u.re + Real.sqrt 3 / 2 * u.im)) = 1 - 2 * u.re := by nlinarith [hsq3]
        linarith
      · simp [sideMap]; nlinarith [hu.1, hu.2.2, hsq3]
  have hH_top_R : ∀ w ∈ Hshell 0, Real.sqrt 3 * w.im + w.re ≤ 2 := by
    intro w hw; rw [Hshell_zero_eq] at hw
    rcases hw with hwT | hwS
    · nlinarith [hwT.2.1, hwT.2.2, hsq3]
    · rw [Set.mem_iUnion] at hwS; obtain ⟨e', u, hu, rfl⟩ := hwS
      have hre0 : 0 ≤ u.re := by nlinarith [hu.1, hu.2.1]
      have hre1 : u.re ≤ 1 := by nlinarith [hu.1, hu.2.2]
      fin_cases e'
      · simp [sideMap, w6_re, w6_im]; nlinarith [hu.1, hu.2.2, hsq3]
      · simp [sideMap, w6_re, w6_im]; nlinarith [hu.1, hu.2.1, hsq3]
      · simp [sideMap]; nlinarith [hu.1, hu.2.1, hsq3]
  have hH_bot_L : ∀ w ∈ Hshell 0, -w.re ≤ Real.sqrt 3 * w.im := by
    intro w hw; rw [Hshell_zero_eq] at hw
    rcases hw with hwT | hwS
    · nlinarith [hwT.1, hwT.2.1]
    · rw [Set.mem_iUnion] at hwS; obtain ⟨e', u, hu, rfl⟩ := hwS
      have hre0 : 0 ≤ u.re := by nlinarith [hu.1, hu.2.1]
      have hre1 : u.re ≤ 1 := by nlinarith [hu.1, hu.2.2]
      fin_cases e'
      · simp [sideMap, w6_re, w6_im]; nlinarith [hu.1, hu.2.1, hsq3]
      · simp [sideMap, w6_re, w6_im]; nlinarith [hu.1, hu.2.1, hu.2.2, hsq3]
      · simp [sideMap]; linarith [hu.2.2]
  have hH_bot_R : ∀ w ∈ Hshell 0, -(1 - w.re) ≤ Real.sqrt 3 * w.im := by
    intro w hw; rw [Hshell_zero_eq] at hw
    rcases hw with hwT | hwS
    · nlinarith [hwT.1, hwT.2.2]
    · rw [Set.mem_iUnion] at hwS; obtain ⟨e', u, hu, rfl⟩ := hwS
      have hre0 : 0 ≤ u.re := by nlinarith [hu.1, hu.2.1]
      have hre1 : u.re ≤ 1 := by nlinarith [hu.1, hu.2.2]
      fin_cases e'
      · simp [sideMap, w6_re, w6_im]; nlinarith [hu.1, hu.2.1, hu.2.2, hsq3]
      · simp [sideMap, w6_re, w6_im]; nlinarith [hu.1, hu.2.2, hsq3]
      · simp [sideMap]; linarith [hu.2.1]
  intro hmem
  rcases hz with ⟨hy, hx0, hxy, hsum⟩ | ⟨hy, hx1, hxy, hsum⟩
  · fin_cases e
    · have := hH_re0 _ hmem; simp [sideMap, w6_re, w6_im] at this; linarith
    · have := hH_top_R _ hmem; simp [sideMap, w6_re, w6_im] at this; nlinarith [hsq3]
    · have := hH_bot_R _ hmem; simp [sideMap] at this; linarith
  · fin_cases e
    · have := hH_top_L _ hmem; simp [sideMap, w6_re, w6_im] at this; nlinarith [hsq3]
    · have := hH_re1 _ hmem; simp [sideMap, w6_re, w6_im] at this; linarith
    · have := hH_bot_L _ hmem; simp [sideMap] at this; linarith

lemma notch_disjoint_kochApprox_one {z : ℂ} (hz : z ∈ notchL ∪ notchR) : z ∉ kochApprox 1 := by
  intro h
  rw [kochApprox, Set.mem_iUnion] at h
  obtain ⟨i, w, hw, rfl⟩ := h
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hw0 := hw.1; have hw1 := hw.2.1; have hw2 := hw.2.2
  rcases hz with ⟨_, hre, hsum⟩ | ⟨_, hre, hsum⟩
  · fin_cases i
    · simp [kochMap] at hre hsum; linarith
    · simp [kochMap, w6_re, w6_im] at hre; linarith
    · simp [kochMap, w6_re, w6_im] at hre; nlinarith
    · simp [kochMap] at hre; nlinarith
  · fin_cases i
    · simp [kochMap] at hre; nlinarith
    · simp [kochMap, w6_re, w6_im] at hre; nlinarith
    · simp [kochMap, w6_re, w6_im] at hre; linarith
    · simp [kochMap] at hre hsum; linarith

lemma outer_disjoint_kochCurve {z : ℂ} (hz : z ∈ outerL ∪ outerR) : z ∉ kochCurve := by
  intro hK
  have hT := kochCurve_subset_kochTri hK
  rcases hz with ⟨_, _, hxy, _⟩ | ⟨_, _, hxy, _⟩
  · linarith [hT.2.1]
  · linarith [hT.2.2]

lemma notch_segment_to_outer {z : ℂ} (hz : z ∈ notchL ∪ notchR) :
    ∃ y ∈ outerL ∪ outerR, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      z + (t : ℂ) * (y - z) ∈ notchL ∪ notchR ∪ outerL ∪ outerR := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rcases hz with ⟨hzT, hre, hsum⟩ | ⟨hzT, hre, hsum⟩
  · -- Move in direction (-1/2, √3/2) by step s = (z.re - √3 * z.im)/2 + ε
    let d : ℝ := (z.re - Real.sqrt 3 * z.im) / 2
    have hd0 : 0 ≤ d := by dsimp only [d]; linarith [hzT.2.1]
    let ε : ℝ := min ((1 / 3 - z.re) / 2) (min ((z.re + Real.sqrt 3 * z.im - 1 / 3) / 4) (1 / 24))
    have hε0 : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
    have hε1 : ε ≤ (1 / 3 - z.re) / 2 := min_le_left _ _
    have hε2 : ε ≤ (z.re + Real.sqrt 3 * z.im - 1 / 3) / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hε3 : ε ≤ 1 / 24 := (min_le_right _ _).trans (min_le_right _ _)
    let s : ℝ := d + ε
    let dir : ℂ := -(1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * I
    let y : ℂ := z + (s : ℂ) * dir
    have hy_re : y.re = z.re - s / 2 := by simp [y, dir]; ring
    have hy_im : y.im = z.im + Real.sqrt 3 / 2 * s := by simp [y, dir]; ring
    have hy_mem : y ∈ outerL := by
      refine ⟨by rw [hy_im]; nlinarith [hzT.1], by rw [hy_re]; dsimp only [s, d]; nlinarith [hzT.1, hzT.2.1],
        by rw [hy_re, hy_im]; dsimp only [s, d]; nlinarith [hsq3],
        by rw [hy_re, hy_im]; dsimp only [s, d]; nlinarith [hsq3, hzT.1, hzT.2.1]⟩
    refine ⟨y, Or.inl hy_mem, fun t ⟨ht0, ht1⟩ ↦ ?_⟩
    set w : ℂ := z + (t : ℂ) * (y - z)
    have hs_eq : s = (z.re - Real.sqrt 3 * z.im) / 2 + ε := rfl
    have hs_pos : 0 < s := by linarith
    have hts0 : 0 ≤ t * s := mul_nonneg ht0 hs_pos.le
    have hts_le : t * s ≤ s := mul_le_of_le_one_left hs_pos.le ht1
    have hw_re : w.re = z.re - (t * s) / 2 := by
      have : w = z + ((t * s : ℝ) : ℂ) * dir := by dsimp only [w, y]; push_cast; ring
      rw [this]; simp [dir]; ring
    have hw_im : w.im = z.im + Real.sqrt 3 / 2 * (t * s) := by
      have : w = z + ((t * s : ℝ) : ℂ) * dir := by dsimp only [w, y]; push_cast; ring
      rw [this]; simp [dir]; ring
    have hw_im_pos : 0 < w.im := by
      have hz_im_pos : 0 < z.im := by nlinarith
      rw [hw_im]; nlinarith
    by_cases hle : Real.sqrt 3 * w.im ≤ w.re
    · left; left; left
      refine ⟨⟨hw_im_pos.le, hle, by rw [hw_re, hw_im]; nlinarith [hsq3, hzT.2.1]⟩,
        by rw [hw_re]; linarith, by rw [hw_re, hw_im]; nlinarith [hsq3]⟩
    · push Not at hle
      left; right
      refine ⟨hw_im_pos, by rw [hw_re]; nlinarith [hzT.1, hzT.2.1],
        hle, by rw [hw_re, hw_im]; nlinarith [hsq3, hzT.1, hzT.2.1]⟩
  · -- Symmetric: move in direction (+1/2, √3/2)
    let d : ℝ := (1 - z.re - Real.sqrt 3 * z.im) / 2
    have hd0 : 0 ≤ d := by dsimp only [d]; linarith [hzT.2.2]
    let ε : ℝ := min ((z.re - 2 / 3) / 2) (min (((1 - z.re) + Real.sqrt 3 * z.im - 1 / 3) / 4) (1 / 24))
    have hε0 : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
    have hε1 : ε ≤ (z.re - 2 / 3) / 2 := min_le_left _ _
    have hε2 : ε ≤ ((1 - z.re) + Real.sqrt 3 * z.im - 1 / 3) / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hε3 : ε ≤ 1 / 24 := (min_le_right _ _).trans (min_le_right _ _)
    let s : ℝ := d + ε
    let dir : ℂ := (1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * I
    let y : ℂ := z + (s : ℂ) * dir
    have hy_re : y.re = z.re + s / 2 := by simp [y, dir]; ring
    have hy_im : y.im = z.im + Real.sqrt 3 / 2 * s := by simp [y, dir]; ring
    have hy_mem : y ∈ outerR := by
      refine ⟨by rw [hy_im]; nlinarith [hzT.1], by rw [hy_re]; dsimp only [s, d]; nlinarith [hzT.1, hzT.2.2],
        by rw [hy_re, hy_im]; dsimp only [s, d]; nlinarith [hsq3],
        by rw [hy_re, hy_im]; dsimp only [s, d]; nlinarith [hsq3, hzT.1, hzT.2.2]⟩
    refine ⟨y, Or.inr hy_mem, fun t ⟨ht0, ht1⟩ ↦ ?_⟩
    set w : ℂ := z + (t : ℂ) * (y - z)
    have hs_eq : s = (1 - z.re - Real.sqrt 3 * z.im) / 2 + ε := rfl
    have hs_pos : 0 < s := by linarith
    have hts0 : 0 ≤ t * s := mul_nonneg ht0 hs_pos.le
    have hts_le : t * s ≤ s := mul_le_of_le_one_left hs_pos.le ht1
    have hw_re : w.re = z.re + (t * s) / 2 := by
      have : w = z + ((t * s : ℝ) : ℂ) * dir := by dsimp only [w, y]; push_cast; ring
      rw [this]; simp [dir]; ring
    have hw_im : w.im = z.im + Real.sqrt 3 / 2 * (t * s) := by
      have : w = z + ((t * s : ℝ) : ℂ) * dir := by dsimp only [w, y]; push_cast; ring
      rw [this]; simp [dir]; ring
    have hw_im_pos : 0 < w.im := by
      have hz_im_pos : 0 < z.im := by nlinarith
      rw [hw_im]; nlinarith
    have hw_sum : 1 - w.re + Real.sqrt 3 * w.im = (1 - z.re + Real.sqrt 3 * z.im) + t * s := by
      rw [hw_re, hw_im]
      calc 1 - (z.re + t * s / 2) + Real.sqrt 3 * (z.im + Real.sqrt 3 / 2 * (t * s))
          = 1 - z.re + Real.sqrt 3 * z.im + (Real.sqrt 3 ^ 2 - 1) / 2 * (t * s) := by ring
        _ = (1 - z.re + Real.sqrt 3 * z.im) + t * s := by rw [hsq3]; ring
    have hw_re_lt : w.re < 1 := by
      rw [hw_re]; linarith [hzT.1, hzT.2.2, hts_le, hs_eq, hε3]
    by_cases hle : Real.sqrt 3 * w.im ≤ 1 - w.re
    · left; left; right
      refine ⟨⟨hw_im_pos.le, by rw [hw_re] at *; linarith [hle, hre, hts0], hle⟩,
        by rw [hw_re]; linarith, by linarith⟩
    · push Not at hle
      right
      refine ⟨hw_im_pos, hw_re_lt, hle, by linarith [hzT.1, hzT.2.2, hts_le, hs_eq, hε3]⟩

lemma kochMap_eq_imp_eq_of_open_re {i j : Fin 4} {z w : ℂ}
    (hz : z ∈ kochTri) (hz0 : 0 < z.re) (hz1 : z.re < 1) (hw : w ∈ kochTri)
    (heq : kochMap i z = kochMap j w) : i = j ∧ z = w := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hw_re0 : 0 ≤ w.re := by nlinarith [hw.1, hw.2.1]
  have hw_re1 : w.re ≤ 1 := by nlinarith [hw.1, hw.2.2]
  have h0_le : ∀ u ∈ kochTri, (kochMap 0 u).re + Real.sqrt 3 * (kochMap 0 u).im ≤ 1 / 3 ∧
      (kochMap 0 u).re ≤ 1 / 3 := fun u hu ↦ by
    have hu1 : u.re ≤ 1 := by nlinarith [hu.1, hu.2.2]
    simp [kochMap]; constructor <;> linarith [hu.2.2]
  have h1_le : ∀ u ∈ kochTri, 1 / 3 ≤ (kochMap 1 u).re ∧ (kochMap 1 u).re ≤ 1 / 2 := fun u hu ↦ by
    have hu1 : u.re ≤ 1 := by nlinarith [hu.1, hu.2.2]
    simp [kochMap, w6_re, w6_im]; constructor <;> nlinarith [hu.1, hu.2.1]
  have h2_le : ∀ u ∈ kochTri, 1 / 2 ≤ (kochMap 2 u).re ∧ (kochMap 2 u).re ≤ 2 / 3 := fun u hu ↦ by
    have hu0 : 0 ≤ u.re := by nlinarith [hu.1, hu.2.1]
    simp [kochMap, w6_re, w6_im]; constructor <;> nlinarith [hu.1, hu.2.2]
  have h3_le : ∀ u ∈ kochTri, 2 / 3 ≤ (kochMap 3 u).re ∧
      1 - (kochMap 3 u).re + Real.sqrt 3 * (kochMap 3 u).im ≤ 1 / 3 := fun u hu ↦ by
    have hu0 : 0 ≤ u.re := by nlinarith [hu.1, hu.2.1]
    simp [kochMap]; constructor <;> linarith [hu.2.1]
  have h0_lt : (kochMap 0 z).re < 1 / 3 := by simp [kochMap]; linarith
  have h1_lt : (kochMap 1 z).re < 1 / 2 ∧ 0 < (kochMap 1 z).im := by
    simp [kochMap, w6_re, w6_im]; constructor <;> nlinarith [hz.1, hz.2.1]
  have h2_lt : 1 / 2 < (kochMap 2 z).re ∧ 0 < (kochMap 2 z).im := by
    simp [kochMap, w6_re, w6_im]; constructor <;> nlinarith [hz.1, hz.2.2]
  have h3_lt : 2 / 3 < (kochMap 3 z).re := by simp [kochMap]; linarith
  have hinj : ∀ k : Fin 4, kochMap k z = kochMap k w → z = w := fun k h ↦ by
    have := kochMap_dist k z w; rw [h, dist_self] at this
    exact dist_eq_zero.mp (by linarith)
  have hsame : i = j → i = j ∧ z = w := fun h ↦ ⟨h, hinj i (h ▸ heq)⟩
  have hre_eq := congr_arg Complex.re heq
  have him_eq := congr_arg Complex.im heq
  match i, j with
  | 0, 0 => exact hsame rfl
  | 0, 1 => exfalso; linarith [(h1_le w hw).1]
  | 0, 2 => exfalso; linarith [(h2_le w hw).1]
  | 0, 3 => exfalso; linarith [(h3_le w hw).1]
  | 1, 0 => exfalso; nlinarith [(h0_le w hw).1, (h1_le z hz).1, h1_lt.2]
  | 1, 1 => exact hsame rfl
  | 1, 2 => exfalso; linarith [(h2_le w hw).1, h1_lt.1]
  | 1, 3 => exfalso; linarith [(h3_le w hw).1, h1_lt.1]
  | 2, 0 => exfalso; linarith [(h0_le w hw).2, h2_lt.1]
  | 2, 1 => exfalso; linarith [(h1_le w hw).2, h2_lt.1]
  | 2, 2 => exact hsame rfl
  | 2, 3 => exfalso; nlinarith [(h3_le w hw).2, (h2_le z hz).2, h2_lt.2]
  | 3, 0 => exfalso; linarith [(h0_le w hw).2]
  | 3, 1 => exfalso; linarith [(h1_le w hw).2]
  | 3, 2 => exfalso; linarith [(h2_le w hw).2]
  | 3, 3 => exact hsame rfl

lemma kochMap_eq_imp_eq_of_pos_im {i j : Fin 4} {z w : ℂ}
    (hz : z ∈ kochTri) (hzim : 0 < z.im) (hw : w ∈ kochTri) (heq : kochMap i z = kochMap j w) :
    i = j ∧ z = w := by
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  exact kochMap_eq_imp_eq_of_open_re hz (by nlinarith [hz.2.1]) (by nlinarith [hz.2.2]) hw heq

lemma kochMap_pos_im (i : Fin 4) {z : ℂ} (hz : z ∈ kochTri) (hzim : 0 < z.im) :
    0 < (kochMap i z).im := by
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hre0 : 0 ≤ z.re := by nlinarith [hz.1, hz.2.1]
  have hre1 : z.re ≤ 1 := by nlinarith [hz.1, hz.2.2]
  fin_cases i
  · simp [kochMap]; linarith
  · simp [kochMap, w6_re, w6_im]; nlinarith
  · simp [kochMap, w6_re, w6_im]; nlinarith
  · simp [kochMap]; linarith

lemma wordMap_mem_kochTri (l : List (Fin 4)) {z : ℂ} (hz : z ∈ kochTri) :
    wordMap l z ∈ kochTri := by
  induction l with
  | nil => exact hz
  | cons i l ih => exact kochMap_mem_kochTri i ih

lemma wordMap_pos_im (l : List (Fin 4)) {z : ℂ} (hz : z ∈ kochTri) (hzim : 0 < z.im) :
    0 < (wordMap l z).im := by
  induction l with
  | nil => exact hzim
  | cons i l ih => exact kochMap_pos_im i (wordMap_mem_kochTri l hz) ih

lemma kochCurve_self_similar : kochCurve = ⋃ j : Fin 4, kochMap j '' kochCurve := by
  ext u
  rw [kochCurve_eq_iInter]
  constructor
  · intro hu
    have hstep : ∀ n : ℕ, ∃ j : Fin 4, u ∈ kochMap j '' kochApprox n := fun n ↦ by
      have := Set.mem_iInter.mp hu (n + 1)
      rw [kochApprox, Set.mem_iUnion] at this
      exact this
    have hex : ∃ j : Fin 4, ∀ n : ℕ, u ∈ kochMap j '' kochApprox n := by
      by_contra hall
      push Not at hall
      choose N hN using hall
      let M : ℕ := max (max (N 0) (N 1)) (max (N 2) (N 3))
      obtain ⟨j, hj⟩ := hstep M
      have hle : N j ≤ M := by
        match j with
        | 0 => exact (le_max_left _ _).trans (le_max_left _ _)
        | 1 => exact (le_max_right _ _).trans (le_max_left _ _)
        | 2 => exact (le_max_left _ _).trans (le_max_right _ _)
        | 3 => exact (le_max_right _ _).trans (le_max_right _ _)
      exact hN j (Set.image_mono (kochApprox_antitone hle) hj)
    obtain ⟨j, hj⟩ := hex
    obtain ⟨w, _, hw_eq⟩ := hj 0
    refine Set.mem_iUnion.mpr ⟨j, w, ?_, hw_eq⟩
    refine Set.mem_iInter.mpr fun n ↦ ?_
    obtain ⟨w', hw'n, hw'_eq⟩ := hj n
    have hww' : w = w' := by
      have := kochMap_dist j w w'
      rw [hw_eq, hw'_eq, dist_self] at this
      exact dist_eq_zero.mp (by linarith)
    rwa [hww']
  · rintro ⟨_, ⟨j, rfl⟩, w, hw, rfl⟩
    refine Set.mem_iInter.mpr fun n ↦ ?_
    cases n with
    | zero => exact kochMap_mem_kochTri j (Set.mem_iInter.mp hw 0)
    | succ n => exact Set.mem_iUnion.mpr ⟨j, w, Set.mem_iInter.mp hw n, rfl⟩

lemma wordMap_notMem_kochCurve (l : List (Fin 4)) {z : ℂ}
    (hz : z ∈ kochTri) (hzim : 0 < z.im) (hzK : z ∉ kochCurve) :
    wordMap l z ∉ kochCurve := by
  induction l with
  | nil => exact hzK
  | cons i l ih =>
    intro hmem
    rw [kochCurve_self_similar, Set.mem_iUnion] at hmem
    obtain ⟨j, w, hwK, heq⟩ := hmem
    have ⟨_, hweq⟩ := kochMap_eq_imp_eq_of_pos_im (wordMap_mem_kochTri l hz)
      (wordMap_pos_im l hz hzim) (kochCurve_subset_kochTri hwK) heq.symm
    exact ih (hweq ▸ hwK)

lemma sideMap_wordMap_notMem_snowflakeCurve (e : Fin 3) (l : List (Fin 4)) {z : ℂ}
    (hz : z ∈ kochTri) (hzim : 0 < z.im) (hzK : z ∉ kochCurve) :
    sideMap e (wordMap l z) ∉ snowflakeCurve := by
  intro hK
  rw [snowflakeCurve_eq_iUnion, Set.mem_iUnion] at hK
  obtain ⟨e', w, hwK, heq⟩ := hK
  set u := wordMap l z
  have huT : u ∈ kochTri := wordMap_mem_kochTri l hz
  have huim : 0 < u.im := wordMap_pos_im l hz hzim
  have huK : u ∉ kochCurve := wordMap_notMem_kochCurve l hz hzim hzK
  by_cases hee : e' = e
  · subst e'
    have huw : u = w := by
      have := sideMap_dist e u w; rw [heq, dist_self] at this
      exact dist_eq_zero.mp this.symm
    exact huK (huw ▸ hwK)
  · have hwT : w ∈ kochTri := kochCurve_subset_kochTri hwK
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hre := congr_arg Complex.re heq
    have him := congr_arg Complex.im heq
    fin_cases e <;> fin_cases e'
    · exact absurd rfl hee
    · simp [sideMap, w6_re, w6_im] at hre him
      nlinarith [huT.1, huT.2.1, huT.2.2, hwT.1, hwT.2.1, hwT.2.2, hsq3]
    · simp [sideMap, w6_re, w6_im] at hre him
      nlinarith [huT.1, huT.2.1, huT.2.2, hwT.1, hwT.2.1, hwT.2.2, hsq3]
    · simp [sideMap, w6_re, w6_im] at hre him
      nlinarith [huT.1, huT.2.1, huT.2.2, hwT.1, hwT.2.1, hwT.2.2, hsq3]
    · exact absurd rfl hee
    · simp [sideMap, w6_re, w6_im] at hre him
      nlinarith [huT.1, huT.2.1, huT.2.2, hwT.1, hwT.2.1, hwT.2.2, hsq3]
    · simp [sideMap, w6_re, w6_im] at hre him
      nlinarith [huT.1, huT.2.1, huT.2.2, hwT.1, hwT.2.1, hwT.2.2, hsq3]
    · simp [sideMap, w6_re, w6_im] at hre him
      nlinarith [huT.1, huT.2.1, huT.2.2, hwT.1, hwT.2.1, hwT.2.2, hsq3]
    · exact absurd rfl hee

lemma notch_im_pos {z : ℂ} (hz : z ∈ notchL ∪ notchR) : 0 < z.im := by
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rcases hz with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> nlinarith

lemma notch_subset_kochTri {z : ℂ} (hz : z ∈ notchL ∪ notchR) : z ∈ kochTri := by
  rcases hz with h | h <;> exact h.1

lemma notch_notMem_kochCurve {z : ℂ} (hz : z ∈ notchL ∪ notchR) : z ∉ kochCurve := fun hK ↦
  notch_disjoint_kochApprox_one hz (Set.mem_iInter.mp (kochCurve_eq_iInter ▸ hK) 1)

lemma sideMap_wordMap_outer_notch_notMem_U (e : Fin 3) (l : List (Fin 4)) :
    (∀ z ∈ outerL ∪ outerR, sideMap e (wordMap l z) ∉ snowflakeCurve ∧ sideMap e (wordMap l z) ∉ U) ∧
    (∀ z ∈ notchL ∪ notchR, sideMap e (wordMap l z) ∉ snowflakeCurve ∧ sideMap e (wordMap l z) ∉ U) := by
  induction l using List.reverseRecOn with
  | nil =>
    have hO : ∀ z ∈ outerL ∪ outerR, sideMap e (wordMap [] z) ∉ snowflakeCurve ∧ sideMap e (wordMap [] z) ∉ U := by
      intro z hz
      simp only [wordMap, List.foldr_nil]
      have hnotH := sideMap_outer_notMem_Hshell_zero e hz
      refine ⟨fun hK ↦ hnotH ?_, fun hU ↦ hnotH (U_subset_Hshell_zero hU)⟩
      rw [Hshell_zero_eq]; right
      rw [snowflakeCurve_eq_iUnion, Set.mem_iUnion] at hK
      obtain ⟨e', w, hwK, heq⟩ := hK
      exact Set.mem_iUnion.mpr ⟨e', w, kochCurve_subset_kochTri hwK, heq⟩
    refine ⟨hO, fun z hz ↦ ?_⟩
    have hnotK : sideMap e (wordMap [] z) ∉ snowflakeCurve :=
      sideMap_wordMap_notMem_snowflakeCurve e [] (notch_subset_kochTri hz) (notch_im_pos hz) (notch_notMem_kochCurve hz)
    refine ⟨hnotK, fun hU ↦ ?_⟩
    obtain ⟨y, hyO, hseg⟩ := notch_segment_to_outer hz
    let γ : ℝ → ℂ := fun t ↦ sideMap e (z + (t : ℂ) * (y - z))
    have hγ_sub : γ '' Set.Icc (0 : ℝ) 1 ⊆ snowflakeCurveᶜ := by
      rintro _ ⟨t, ht, rfl⟩
      rcases hseg t ht with ((hN | hN) | hO') | hO'
      · exact sideMap_wordMap_notMem_snowflakeCurve e [] (notch_subset_kochTri (Or.inl hN))
          (notch_im_pos (Or.inl hN)) (notch_notMem_kochCurve (Or.inl hN))
      · exact sideMap_wordMap_notMem_snowflakeCurve e [] (notch_subset_kochTri (Or.inr hN))
          (notch_im_pos (Or.inr hN)) (notch_notMem_kochCurve (Or.inr hN))
      · exact (hO _ (Or.inl hO')).1
      · exact (hO _ (Or.inr hO')).1
    have hγ_conn : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image γ ((continuous_sideMap e).comp (by fun_prop)).continuousOn
    have hz_mem : sideMap e z ∈ γ '' Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zle1⟩, by simp [γ]⟩
    have hy_mem : sideMap e y ∈ γ '' Set.Icc (0 : ℝ) 1 := ⟨1, ⟨zle1, le_rfl⟩, by simp [γ]⟩
    have hsubU : γ '' Set.Icc (0 : ℝ) 1 ⊆ connectedComponentIn snowflakeCurveᶜ (sideMap e z) :=
      hγ_conn.subset_connectedComponentIn hz_mem hγ_sub
    have heqU : connectedComponentIn snowflakeCurveᶜ (sideMap e z) = U :=
      (connectedComponentIn_eq (show sideMap e z ∈ U from by simpa [wordMap] using hU)).symm
    exact (hO y hyO).2 (by simpa [wordMap] using heqU ▸ hsubU hy_mem)
  | append_singleton l i ih =>
    have hO : ∀ z ∈ outerL ∪ outerR,
        sideMap e (wordMap (l ++ [i]) z) ∉ snowflakeCurve ∧ sideMap e (wordMap (l ++ [i]) z) ∉ U := by
      intro z hz
      rw [wordMap_append]
      simp only [wordMap, List.foldr_cons, List.foldr_nil]
      rcases kochMap_outer_mem i hz with ((h | h) | h) | h
      · exact ih.1 _ (Or.inl h)
      · exact ih.1 _ (Or.inr h)
      · exact ih.2 _ (Or.inl h)
      · exact ih.2 _ (Or.inr h)
    refine ⟨hO, fun z hz ↦ ?_⟩
    have hnotK : sideMap e (wordMap (l ++ [i]) z) ∉ snowflakeCurve :=
      sideMap_wordMap_notMem_snowflakeCurve e (l ++ [i]) (notch_subset_kochTri hz)
        (notch_im_pos hz) (notch_notMem_kochCurve hz)
    refine ⟨hnotK, fun hU ↦ ?_⟩
    obtain ⟨y, hyO, hseg⟩ := notch_segment_to_outer hz
    let γ : ℝ → ℂ := fun t ↦ sideMap e (wordMap (l ++ [i]) (z + (t : ℂ) * (y - z)))
    have hγ_sub : γ '' Set.Icc (0 : ℝ) 1 ⊆ snowflakeCurveᶜ := by
      rintro _ ⟨t, ht, rfl⟩
      rcases hseg t ht with ((hN | hN) | hO') | hO'
      · exact sideMap_wordMap_notMem_snowflakeCurve e (l ++ [i]) (notch_subset_kochTri (Or.inl hN))
          (notch_im_pos (Or.inl hN)) (notch_notMem_kochCurve (Or.inl hN))
      · exact sideMap_wordMap_notMem_snowflakeCurve e (l ++ [i]) (notch_subset_kochTri (Or.inr hN))
          (notch_im_pos (Or.inr hN)) (notch_notMem_kochCurve (Or.inr hN))
      · exact (hO _ (Or.inl hO')).1
      · exact (hO _ (Or.inr hO')).1
    have hγ_conn : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image γ
        ((continuous_sideMap e).comp ((continuous_wordMap (l ++ [i])).comp (by fun_prop))).continuousOn
    have hz_mem : sideMap e (wordMap (l ++ [i]) z) ∈ γ '' Set.Icc (0 : ℝ) 1 :=
      ⟨0, ⟨le_rfl, zle1⟩, by simp [γ]⟩
    have hy_mem : sideMap e (wordMap (l ++ [i]) y) ∈ γ '' Set.Icc (0 : ℝ) 1 :=
      ⟨1, ⟨zle1, le_rfl⟩, by simp [γ]⟩
    have hsubU : γ '' Set.Icc (0 : ℝ) 1 ⊆
        connectedComponentIn snowflakeCurveᶜ (sideMap e (wordMap (l ++ [i]) z)) :=
      hγ_conn.subset_connectedComponentIn hz_mem hγ_sub
    have heqU : connectedComponentIn snowflakeCurveᶜ (sideMap e (wordMap (l ++ [i]) z)) = U :=
      (connectedComponentIn_eq hU).symm
    exact (hO y hyO).2 (heqU ▸ hsubU hy_mem)

lemma U_subset_Hshell (n : ℕ) : U ⊆ Hshell n := by
  induction n with
  | zero => exact U_subset_Hshell_zero
  | succ n ih =>
    intro x hxU
    have hx := ih hxU
    rcases hx with ((hxT | hxM) | hxK)
    · left; left; exact hxT
    · left; right
      simp only [Set.mem_iUnion] at hxM ⊢
      obtain ⟨e, l, hl, w, hw, rfl⟩ := hxM
      exact ⟨e, l, Nat.lt_succ_of_lt hl, w, hw, rfl⟩
    · simp only [Set.mem_iUnion] at hxK
      obtain ⟨e, l, hl, _, ⟨z, hz, rfl⟩, rfl⟩ := hxK
      rcases kochTri_decomp hz with hzM | ⟨i, w, hw, rfl⟩ | hzL | hzR
      · left; right
        simp only [Set.mem_iUnion]
        exact ⟨e, l, by omega, _, ⟨z, hzM, rfl⟩, rfl⟩
      · right
        simp only [Set.mem_iUnion]
        refine ⟨e, l ++ [i], by simp [hl], _, ⟨w, hw, rfl⟩, ?_⟩
        rw [wordMap_append]; rfl
      · exfalso; exact (sideMap_wordMap_outer_notch_notMem_U e l).2 z (Or.inl hzL) |>.2 hxU
      · exfalso; exact (sideMap_wordMap_outer_notch_notMem_U e l).2 z (Or.inr hzR) |>.2 hxU


/-! Part 3: Harnack chains on `U` and polynomial upper bound on `infDist (F z) Uᶜ` -/

inductive HarnackReach : ℕ → ℂ → ℂ → Prop
  | zero {x : ℂ} (hx : x ∈ U) : HarnackReach 0 x x
  | step {m : ℕ} {x y z : ℂ} (hx : x ∈ U) (hstep : ‖y - x‖ ≤ infDist x Uᶜ / 4)
      (hrest : HarnackReach m y z) : HarnackReach (m + 1) x z

lemma HarnackReach.trans {m₁ m₂ : ℕ} {x y z : ℂ}
    (h1 : HarnackReach m₁ x y) (h2 : HarnackReach m₂ y z) : HarnackReach (m₁ + m₂) x z := by
  induction h1 with
  | zero _ => simpa using h2
  | step hx hstep _ ih =>
    rw [Nat.succ_add]
    exact HarnackReach.step hx hstep (ih h2)

lemma HarnackReach.mono {m₁ m₂ : ℕ} {x y : ℂ} (h : HarnackReach m₁ x y) (hle : m₁ ≤ m₂) :
    HarnackReach m₂ x y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [← Nat.add_assoc]
    have hx : x ∈ U := by cases h with | zero hx => exact hx | step hx _ _ => exact hx
    exact HarnackReach.step hx (by rw [sub_self, norm_zero]; exact div_nonneg infDist_nonneg (by norm_num)) ih

lemma HarnackReach.schwarz_bound {ψ : ℂ → ℂ} (hψ_diff : DOn ψ U)
    (hψ_maps : MapsTo ψ U (ball 0 1)) {m : ℕ} {w z : ℂ} (h : HarnackReach m w z) :
    (1 / 3 : ℝ) ^ m * (1 - ‖ψ z‖ ^ 2) ≤ 1 - ‖ψ w‖ ^ 2 := by
  have hUc : Uᶜ.Nonempty := isConnected_U_compl.nonempty
  induction h with
  | zero _ => simp
  | @step m x y z hx hstep hrest ih =>
    have hyU : y ∈ U := by cases hrest with | zero hy => exact hy | step hy _ _ => exact hy
    have hdx_le : infDist x Uᶜ ≤ infDist y Uᶜ + ‖y - x‖ := by
      have := infDist_le_infDist_add_dist (x := x) (y := y) (s := Uᶜ)
      rwa [dist_eq_norm, norm_sub_rev] at this
    have hrev : ‖x - y‖ ≤ infDist y Uᶜ / 2 := by
      rw [norm_sub_rev]
      linarith [infDist_nonneg (x := y) (s := Uᶜ)]
    have hss := (schwarz_step isOpen_U hUc hψ_diff hψ_maps hyU hrev).2
    calc (1 / 3 : ℝ) ^ (m + 1) * (1 - ‖ψ z‖ ^ 2)
        = (1 / 3 : ℝ) * ((1 / 3 : ℝ) ^ m * (1 - ‖ψ z‖ ^ 2)) := by ring
      _ ≤ (1 / 3 : ℝ) * (1 - ‖ψ y‖ ^ 2) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ ≤ 1 - ‖ψ x‖ ^ 2 := hss

noncomputable def cMid : ℂ := (1 / 2 : ℂ) + (Real.sqrt 3 / 18 : ℂ) * I
noncomputable def cBelow : ℂ := (1 / 2 : ℂ) - (Real.sqrt 3 / 6 : ℂ) * I

def Tmirror : Set ℂ :=
  {z : ℂ | z.im < 0 ∧ -Real.sqrt 3 * z.re < z.im ∧ -Real.sqrt 3 * (1 - z.re) < z.im}

lemma sideMap_cBelow (e : Fin 3) : sideMap e cBelow = z0 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases e <;> (apply Complex.ext <;> simp [sideMap, cBelow, w6_re, w6_im, z0_re, z0_im] <;> nlinarith [hsq3])

lemma kochMap_cBelow_1 : kochMap 1 cBelow = cMid := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [kochMap, cBelow, cMid, w6_re, w6_im] <;> nlinarith [hsq3]

lemma kochMap_cBelow_2 : kochMap 2 cBelow = cMid := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [kochMap, cBelow, cMid, w6_re, w6_im] <;> nlinarith [hsq3]

lemma sideMap_Tmirror_subset_T0 (e : Fin 3) : sideMap e '' Tmirror ⊆ T0 := by
  rintro _ ⟨z, hz, rfl⟩
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  fin_cases e
  · refine ⟨?_, ?_, ?_⟩ <;> simp [sideMap, w6_re, w6_im] <;> nlinarith [hz.1, hz.2.1, hz.2.2, hsq3]
  · refine ⟨?_, ?_, ?_⟩ <;> simp [sideMap, w6_re, w6_im] <;> nlinarith [hz.1, hz.2.1, hz.2.2, hsq3]
  · refine ⟨?_, ?_, ?_⟩ <;> simp [sideMap] <;> nlinarith [hz.1, hz.2.1, hz.2.2, hsq3]

lemma kochMap_Tmirror_subset (i : Fin 4) :
    (i = 0 ∨ i = 3 → kochMap i '' Tmirror ⊆ Tmirror) ∧
    (i = 1 ∨ i = 2 → kochMap i '' Tmirror ⊆ midTri) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · rintro (rfl | rfl) _ ⟨z, hz, rfl⟩
    · refine ⟨by simp [kochMap]; linarith [hz.1], by simp [kochMap]; linarith [hz.2.1],
        by simp [kochMap]; nlinarith [hz.1, hz.2.2]⟩
    · refine ⟨by simp [kochMap]; linarith [hz.1], by simp [kochMap]; nlinarith [hz.1, hz.2.1],
        by simp [kochMap]; linarith [hz.2.2]⟩
  · rintro (rfl | rfl) _ ⟨z, hz, rfl⟩
    · refine ⟨?_, ?_, ?_⟩ <;> simp [kochMap, w6_re, w6_im] <;> nlinarith [hz.1, hz.2.1, hz.2.2, hsq3]
    · refine ⟨?_, ?_, ?_⟩ <;> simp [kochMap, w6_re, w6_im] <;> nlinarith [hz.1, hz.2.1, hz.2.2, hsq3]

-- The open diamond `midTri ∪ (1/3, 2/3) ∪ Tmirror` avoids `kochCurve` and connects `midTri` to `Tmirror`!
lemma ball_half_subset_mid_union :
    ∀ w ∈ ball (1 / 2 : ℂ) (1 / 12), w ∈ midTri ∨ w ∈ Tmirror ∨ (w.im = 0 ∧ 1 / 3 < w.re ∧ w.re < 2 / 3) := by
  intro w hw
  rw [mem_ball, dist_eq_norm] at hw
  have hre_abs : |w.re - 1 / 2| < 1 / 12 := by
    have := abs_re_le_norm (w - 1 / 2); simp at this; linarith
  have him_abs : |w.im| < 1 / 12 := by
    have := abs_im_le_norm (w - 1 / 2); simp at this; linarith
  have hre1 : 1 / 2 - 1 / 12 < w.re := by linarith [(abs_lt.mp hre_abs).1]
  have hre2 : w.re < 1 / 2 + 1 / 12 := by linarith [(abs_lt.mp hre_abs).2]
  have him1 : -(1 / 12) < w.im := (abs_lt.mp him_abs).1
  have him2 : w.im < 1 / 12 := (abs_lt.mp him_abs).2
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3gt : (1 : ℝ) < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  rcases lt_trichotomy w.im 0 with h | h | h
  · right; left; refine ⟨h, by nlinarith, by nlinarith⟩
  · right; right; exact ⟨h, by linarith, by linarith⟩
  · left; refine ⟨h, by nlinarith, by nlinarith⟩

lemma open_base_notMem_kochApprox_one {w : ℂ} (him : w.im = 0) (h1 : 1 / 3 < w.re) (h2 : w.re < 2 / 3) :
    w ∉ kochApprox 1 := by
  intro h
  rw [kochApprox, Set.mem_iUnion] at h
  obtain ⟨i, z, hz, rfl⟩ := h
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hz_re0 : 0 ≤ z.re := by nlinarith [hz.1, hz.2.1]
  have hz_re1 : z.re ≤ 1 := by nlinarith [hz.1, hz.2.2]
  fin_cases i
  · simp [kochMap] at h1; linarith
  · simp [kochMap, w6_re, w6_im] at him h1
    have hmul : 0 ≤ Real.sqrt 3 / 2 * z.re := by positivity
    have hzim0 : z.im = 0 := by linarith [hz.1]
    have hzre0 : z.re = 0 := by nlinarith
    rw [hzim0, hzre0] at h1; norm_num at h1
  · simp [kochMap, w6_re, w6_im] at him h2
    have hmul : 0 ≤ Real.sqrt 3 / 2 * (1 - z.re) := by nlinarith
    have hzim0 : z.im = 0 := by linarith [hz.1]
    have hzre1 : z.re = 1 := by nlinarith
    rw [hzim0, hzre1] at h2; norm_num at h2
  · simp [kochMap] at h2; linarith

lemma midTri_disjoint_kochApprox_one {w : ℂ} (hw : w ∈ midTri) : w ∉ kochApprox 1 := by
  intro h
  rw [kochApprox, Set.mem_iUnion] at h
  obtain ⟨i, z, hz, rfl⟩ := h
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hz_re0 : 0 ≤ z.re := by nlinarith [hz.1, hz.2.1]
  have hz_re1 : z.re ≤ 1 := by nlinarith [hz.1, hz.2.2]
  rcases hw with ⟨hw0, hw1, hw2⟩
  fin_cases i
  · simp [kochMap] at hw0 hw1 hw2; nlinarith [hz.1, hz.2.2]
  · simp [kochMap, w6_re, w6_im] at hw0 hw1 hw2; nlinarith [hz.1, hsq3]
  · simp [kochMap, w6_re, w6_im] at hw0 hw1 hw2; nlinarith [hz.1, hsq3]
  · simp [kochMap] at hw0 hw1 hw2; nlinarith [hz.1, hz.2.1]

lemma midTri_subset_kochTri : midTri ⊆ kochTri := by
  intro w hw
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨hw.1.le, by nlinarith [hw.2.1, hw.2.2], by nlinarith [hw.2.1, hw.2.2]⟩

lemma sideMap_wordMap_open_re_notMem_snowflakeCurve (e : Fin 3) (l : List (Fin 4)) {z : ℂ}
    (hz : z ∈ kochTri) (hz0 : 0 < z.re) (hz1 : z.re < 1) (hzK : z ∉ kochCurve) :
    sideMap e (wordMap l z) ∉ snowflakeCurve := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hre_pres : ∀ (m : List (Fin 4)) (v : ℂ), v ∈ kochTri → 0 < v.re → v.re < 1 →
      0 < (wordMap m v).re ∧ (wordMap m v).re < 1 := by
    intro m
    induction m with
    | nil => intro v _ h0 h1; exact ⟨h0, h1⟩
    | cons a m' ih' =>
      intro v hv h0 h1
      have hu := wordMap_mem_kochTri m' hv
      have hih := ih' v hv h0 h1
      change 0 < (kochMap a (wordMap m' v)).re ∧ (kochMap a (wordMap m' v)).re < 1
      fin_cases a
      · simp [kochMap]; constructor <;> linarith [hih.1, hih.2]
      · simp [kochMap, w6_re, w6_im]; constructor <;> nlinarith [hu.1, hu.2.1, hu.2.2, hih.1, hih.2, hsq3]
      · simp [kochMap, w6_re, w6_im]; constructor <;> nlinarith [hu.1, hu.2.1, hu.2.2, hih.1, hih.2, hsq3]
      · simp [kochMap]; constructor <;> linarith [hih.1, hih.2]
  have hnotK : ∀ (m : List (Fin 4)), wordMap m z ∉ kochCurve := by
    intro m
    induction m with
    | nil => exact hzK
    | cons j m' ihm =>
      intro hmem
      rw [kochCurve_self_similar, Set.mem_iUnion] at hmem
      obtain ⟨k, w, hwK, heq⟩ := hmem
      have hu := hre_pres m' z hz hz0 hz1
      have ⟨_, hweq⟩ := kochMap_eq_imp_eq_of_open_re (wordMap_mem_kochTri m' hz) hu.1 hu.2
        (kochCurve_subset_kochTri hwK) heq.symm
      exact ihm (hweq ▸ hwK)
  intro hK
  rw [snowflakeCurve_eq_iUnion, Set.mem_iUnion] at hK
  obtain ⟨e', w, hwK, heq⟩ := hK
  set u := wordMap l z
  have huT : u ∈ kochTri := wordMap_mem_kochTri l hz
  have hu_re := hre_pres l z hz hz0 hz1
  by_cases hee : e' = e
  · subst e'
    have huw : wordMap l z = w := by
      have := sideMap_dist e (wordMap l z) w; rw [heq, dist_self] at this
      exact dist_eq_zero.mp this.symm
    exact hnotK l (huw.symm ▸ hwK)
  · have hwT := kochCurve_subset_kochTri hwK
    have hre := congr_arg Complex.re heq
    have him := congr_arg Complex.im heq
    fin_cases e <;> fin_cases e'
    · exact absurd rfl hee
    · simp [sideMap, w6_re, w6_im] at hre him
      nlinarith [huT.1, huT.2.1, huT.2.2, hwT.1, hwT.2.1, hwT.2.2, hu_re.1, hu_re.2, hsq3]
    · simp [sideMap, w6_re, w6_im] at hre him
      nlinarith [huT.1, huT.2.1, huT.2.2, hwT.1, hwT.2.1, hwT.2.2, hu_re.1, hu_re.2, hsq3]
    · simp [sideMap, w6_re, w6_im] at hre him
      nlinarith [huT.1, huT.2.1, huT.2.2, hwT.1, hwT.2.1, hwT.2.2, hu_re.1, hu_re.2, hsq3]
    · exact absurd rfl hee
    · simp [sideMap, w6_re, w6_im] at hre him
      nlinarith [huT.1, huT.2.1, huT.2.2, hwT.1, hwT.2.1, hwT.2.2, hu_re.1, hu_re.2, hsq3]
    · simp [sideMap, w6_re, w6_im] at hre him
      nlinarith [huT.1, huT.2.1, huT.2.2, hwT.1, hwT.2.1, hwT.2.2, hu_re.1, hu_re.2, hsq3]
    · simp [sideMap, w6_re, w6_im] at hre him
      nlinarith [huT.1, huT.2.1, huT.2.2, hwT.1, hwT.2.1, hwT.2.2, hu_re.1, hu_re.2, hsq3]
    · exact absurd rfl hee

lemma convex_midTri : Convex ℝ midTri := by
  intro x hx y hy a b ha hb hab
  have hpos : 0 < a ∨ 0 < b := by
    rcases eq_or_lt_of_le ha with rfl | h
    · exact Or.inr (by linarith)
    · exact Or.inl h
  refine ⟨?_, ?_, ?_⟩
  · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    rcases hpos with h | h <;> nlinarith [hx.1, hy.1]
  · simp only [Complex.add_im, Complex.add_re, Complex.real_smul, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero]
    have h1 : a * x.re + b * y.re - 1 / 3 = a * (x.re - 1 / 3) + b * (y.re - 1 / 3) := by
      linear_combination (1 / 3 : ℝ) * hab
    rw [h1]
    rcases hpos with h | h <;> nlinarith [hx.2.1, hy.2.1]
  · simp only [Complex.add_im, Complex.add_re, Complex.real_smul, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero]
    have h1 : 2 / 3 - (a * x.re + b * y.re) = a * (2 / 3 - x.re) + b * (2 / 3 - y.re) := by
      linear_combination -(2 / 3 : ℝ) * hab
    rw [h1]
    rcases hpos with h | h <;> nlinarith [hx.2.2, hy.2.2]

lemma sideMap_wordMap_midTri_subset_U (e : Fin 3) (l : List (Fin 4)) :
    sideMap e '' (wordMap l '' midTri) ⊆ U ∧ sideMap e '' (wordMap l '' Tmirror) ⊆ U := by
  induction l using List.reverseRecOn with
  | nil =>
    have hTm : sideMap e '' (wordMap [] '' Tmirror) ⊆ U := by
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact T0_subset_U (sideMap_Tmirror_subset_T0 e ⟨w, hw, rfl⟩)
    refine ⟨?_, hTm⟩
    have hmid_avoid : sideMap e '' midTri ⊆ snowflakeCurveᶜ := by
      rintro _ ⟨w, hw, rfl⟩
      exact sideMap_wordMap_notMem_snowflakeCurve e [] (midTri_subset_kochTri hw) hw.1
        (fun hK ↦ midTri_disjoint_kochApprox_one hw (Set.mem_iInter.mp (kochCurve_eq_iInter ▸ hK) 1))
    have hhalf_avoid : sideMap e (1 / 2 : ℂ) ∉ snowflakeCurve :=
      sideMap_wordMap_open_re_notMem_snowflakeCurve e [] ⟨by simp, by simp, by simp; norm_num⟩
        (by norm_num) (by norm_num)
        (fun hK ↦ open_base_notMem_kochApprox_one (by simp) (by norm_num) (by norm_num)
          (Set.mem_iInter.mp (kochCurve_eq_iInter ▸ hK) 1))
    have hseg_avoid : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        sideMap e (cMid + (t : ℂ) * (cBelow - cMid)) ∈ snowflakeCurveᶜ := by
      intro t ⟨ht0, ht1⟩
      set w : ℂ := cMid + (t : ℂ) * (cBelow - cMid)
      have hw_re : w.re = 1 / 2 := by simp [w, cMid, cBelow]
      have hw_im : w.im = Real.sqrt 3 / 18 - t * (2 * Real.sqrt 3 / 9) := by
        simp [w, cMid, cBelow]; ring
      have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      rcases lt_trichotomy w.im 0 with h | h | h
      · exact connectedComponentIn_subset snowflakeCurveᶜ z0 (hTm ⟨w, ⟨w, ⟨h, by rw [hw_re]; nlinarith,
          by rw [hw_re]; nlinarith⟩, rfl⟩, rfl⟩)
      · have hw_half : w = 1 / 2 := Complex.ext (by simp [hw_re]) (by simp [h])
        rw [hw_half]; exact hhalf_avoid
      · exact hmid_avoid ⟨w, ⟨h, by rw [hw_re]; nlinarith, by rw [hw_re]; nlinarith⟩, rfl⟩
    have hcBelow_U : sideMap e cBelow ∈ U := by rw [sideMap_cBelow]; exact z0_mem_U
    have hcMid_U : sideMap e cMid ∈ U := by
      let γ : ℝ → ℂ := fun t ↦ sideMap e (cMid + (t : ℂ) * (cBelow - cMid))
      have hconn : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) :=
        isPreconnected_Icc.image γ ((continuous_sideMap e).comp (by fun_prop)).continuousOn
      have hsub : γ '' Set.Icc (0 : ℝ) 1 ⊆ snowflakeCurveᶜ := by
        rintro _ ⟨t, ht, rfl⟩; exact hseg_avoid t ht
      have hsubU := hconn.subset_connectedComponentIn (x := sideMap e cBelow)
        ⟨1, ⟨zle1, le_rfl⟩, by simp [γ]⟩ hsub
      have heqU : connectedComponentIn snowflakeCurveᶜ (sideMap e cBelow) = U :=
        (connectedComponentIn_eq hcBelow_U).symm
      exact heqU ▸ hsubU ⟨0, ⟨le_rfl, zle1⟩, by simp [γ]⟩
    have hcMid_mem : cMid ∈ midTri := by
      have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      refine ⟨by simp [cMid], by simp [cMid]; linarith, by simp [cMid]; linarith⟩
    have hmid_conn : IsPreconnected (sideMap e '' midTri) :=
      convex_midTri.isPreconnected.image _ (continuous_sideMap e).continuousOn
    have heqU : connectedComponentIn snowflakeCurveᶜ (sideMap e cMid) = U :=
      (connectedComponentIn_eq hcMid_U).symm
    have hsub := heqU ▸ hmid_conn.subset_connectedComponentIn (x := sideMap e cMid)
      ⟨cMid, hcMid_mem, rfl⟩ hmid_avoid
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact hsub ⟨w, hw, rfl⟩
  | append_singleton l i ih =>
    have hTm : sideMap e '' (wordMap (l ++ [i]) '' Tmirror) ⊆ U := by
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [wordMap_append]
      simp only [wordMap, List.foldr_cons, List.foldr_nil]
      fin_cases i
      · exact ih.2 ⟨_, ⟨_, (kochMap_Tmirror_subset 0).1 (Or.inl rfl) ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
      · exact ih.1 ⟨_, ⟨_, (kochMap_Tmirror_subset 1).2 (Or.inl rfl) ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
      · exact ih.1 ⟨_, ⟨_, (kochMap_Tmirror_subset 2).2 (Or.inr rfl) ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
      · exact ih.2 ⟨_, ⟨_, (kochMap_Tmirror_subset 3).1 (Or.inr rfl) ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
    refine ⟨?_, hTm⟩
    have hmid_avoid : sideMap e '' (wordMap (l ++ [i]) '' midTri) ⊆ snowflakeCurveᶜ := by
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact sideMap_wordMap_notMem_snowflakeCurve e (l ++ [i]) (midTri_subset_kochTri hw) hw.1
        (fun hK ↦ midTri_disjoint_kochApprox_one hw (Set.mem_iInter.mp (kochCurve_eq_iInter ▸ hK) 1))
    have hhalf_avoid : sideMap e (wordMap (l ++ [i]) (1 / 2 : ℂ)) ∉ snowflakeCurve :=
      sideMap_wordMap_open_re_notMem_snowflakeCurve e (l ++ [i]) ⟨by simp, by simp, by simp; norm_num⟩
        (by norm_num) (by norm_num)
        (fun hK ↦ open_base_notMem_kochApprox_one (by simp) (by norm_num) (by norm_num)
          (Set.mem_iInter.mp (kochCurve_eq_iInter ▸ hK) 1))
    have hseg_avoid : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        sideMap e (wordMap (l ++ [i]) (cMid + (t : ℂ) * (cBelow - cMid))) ∈ snowflakeCurveᶜ := by
      intro t ⟨ht0, ht1⟩
      set w : ℂ := cMid + (t : ℂ) * (cBelow - cMid)
      have hw_re : w.re = 1 / 2 := by simp [w, cMid, cBelow]
      have hw_im : w.im = Real.sqrt 3 / 18 - t * (2 * Real.sqrt 3 / 9) := by
        simp [w, cMid, cBelow]; ring
      have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      rcases lt_trichotomy w.im 0 with h | h | h
      · exact connectedComponentIn_subset snowflakeCurveᶜ z0
          (hTm ⟨_, ⟨w, ⟨h, by rw [hw_re]; nlinarith, by rw [hw_re]; nlinarith⟩, rfl⟩, rfl⟩)
      · have hw_half : w = 1 / 2 := Complex.ext (by simp [hw_re]) (by simp [h])
        rw [hw_half]; exact hhalf_avoid
      · exact hmid_avoid ⟨_, ⟨w, ⟨h, by rw [hw_re]; nlinarith, by rw [hw_re]; nlinarith⟩, rfl⟩, rfl⟩
    have hcBelow_mem : cBelow ∈ Tmirror := by
      have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      refine ⟨by simp [cBelow], by simp [cBelow]; linarith, by simp [cBelow]; linarith⟩
    have hcBelow_U : sideMap e (wordMap (l ++ [i]) cBelow) ∈ U :=
      hTm ⟨_, ⟨cBelow, hcBelow_mem, rfl⟩, rfl⟩
    have hcMid_U : sideMap e (wordMap (l ++ [i]) cMid) ∈ U := by
      let γ : ℝ → ℂ := fun t ↦ sideMap e (wordMap (l ++ [i]) (cMid + (t : ℂ) * (cBelow - cMid)))
      have hconn : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) :=
        isPreconnected_Icc.image γ
          ((continuous_sideMap e).comp ((continuous_wordMap (l ++ [i])).comp (by fun_prop))).continuousOn
      have hsub : γ '' Set.Icc (0 : ℝ) 1 ⊆ snowflakeCurveᶜ := by
        rintro _ ⟨t, ht, rfl⟩; exact hseg_avoid t ht
      have hsubU := hconn.subset_connectedComponentIn (x := sideMap e (wordMap (l ++ [i]) cBelow))
        ⟨1, ⟨zle1, le_rfl⟩, by simp [γ]⟩ hsub
      have heqU : connectedComponentIn snowflakeCurveᶜ (sideMap e (wordMap (l ++ [i]) cBelow)) = U :=
        (connectedComponentIn_eq hcBelow_U).symm
      exact heqU ▸ hsubU ⟨0, ⟨le_rfl, zle1⟩, by simp [γ]⟩
    have hcMid_mem : cMid ∈ midTri := by
      have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      refine ⟨by simp [cMid], by simp [cMid]; linarith, by simp [cMid]; linarith⟩
    have hmid_conn : IsPreconnected (sideMap e '' (wordMap (l ++ [i]) '' midTri)) :=
      (convex_midTri.isPreconnected.image _ (continuous_wordMap _).continuousOn).image _
        (continuous_sideMap e).continuousOn
    have heqU : connectedComponentIn snowflakeCurveᶜ (sideMap e (wordMap (l ++ [i]) cMid)) = U :=
      (connectedComponentIn_eq hcMid_U).symm
    exact heqU ▸ hmid_conn.subset_connectedComponentIn (x := sideMap e (wordMap (l ++ [i]) cMid))
      ⟨_, ⟨cMid, hcMid_mem, rfl⟩, rfl⟩ hmid_avoid

-- Uniform ball-to-Harnack chain along a straight segment with uniform radius `r`
lemma harnack_uniform_segment {x y : ℂ} {r : ℝ} (hr : 0 < r)
    (hball : ∀ t ∈ Set.Icc (0 : ℝ) 1, ball (x + (t : ℂ) * (y - x)) r ⊆ U)
    {N : ℕ} (hN : ‖y - x‖ ≤ (N : ℝ) * (r / 4)) :
    HarnackReach N x y := by
  have hUc : Uᶜ.Nonempty := isConnected_U_compl.nonempty
  have hstep_pt : ∀ (k : ℕ), k ≤ N →
      x + (((k : ℝ) / (max N 1 : ℝ) : ℝ) : ℂ) * (y - x) ∈ U ∧
      r ≤ infDist (x + (((k : ℝ) / (max N 1 : ℝ) : ℝ) : ℂ) * (y - x)) Uᶜ := by
    intro k hk
    have h0 : 0 ≤ (k : ℝ) / (max N 1 : ℝ) := by positivity
    have h1 : (k : ℝ) / (max N 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast (hk.trans (le_max_left N 1))
    have hb := hball _ ⟨h0, h1⟩
    refine ⟨hb (mbs hr), (le_infDist hUc).mpr fun w hw ↦ ?_⟩
    by_contra hlt; push Not at hlt
    exact hw (hb (by rwa [mem_ball, dist_comm]))
  cases N with
  | zero =>
    simp at hN
    have hxy : y = x := sub_eq_zero.mp hN
    rw [hxy]
    exact HarnackReach.zero (hball 0 ⟨le_rfl, zle1⟩ (by rw [hxy]; simpa using hr))
  | succ N =>
    have hNpos : (0 : ℝ) < (N + 1 : ℕ) := by positivity
    have hmax : max ((N + 1 : ℕ) : ℝ) 1 = (N + 1 : ℕ) :=
      max_eq_left (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N))
    -- Prove by reverse induction on j ≤ N + 1 that point (N + 1 - j) reaches y in j steps
    suffices h : ∀ j : ℕ, j ≤ N + 1 →
        HarnackReach j (x + ((((N + 1 - j : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (y - x)) y by
      simpa using h (N + 1) le_rfl
    intro j
    induction j with
    | zero =>
      intro _
      have hpt : x + ((((N + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (y - x) = y := by
        rw [div_self hNpos.ne']; simp
      simp only [Nat.sub_zero]
      rw [hpt]
      exact HarnackReach.zero (hball 1 ⟨zle1, le_rfl⟩ (by simpa [mem_ball, dist_self] using hr))
    | succ j ih =>
      intro hj
      have hk1 : N + 1 - (j + 1) ≤ N + 1 := Nat.sub_le _ _
      have hcur := hstep_pt (N + 1 - (j + 1)) hk1
      rw [hmax] at hcur
      have hdiff : (x + ((((N + 1 - j : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (y - x)) -
          (x + ((((N + 1 - (j + 1) : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (y - x)) =
          ((1 / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (y - x) := by
        have hnat : (N + 1 - j : ℕ) = (N + 1 - (j + 1) : ℕ) + 1 := by omega
        rw [hnat]; push_cast; ring
      refine HarnackReach.step hcur.1 ?_ (ih (Nat.le_of_succ_le hj))
      rw [hdiff, norm_mul, nR, aop (by positivity)]
      calc 1 / ((N + 1 : ℕ) : ℝ) * ‖y - x‖
          ≤ 1 / ((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) * (r / 4)) := by gcongr
        _ = r / 4 := by field_simp [hNpos.ne']
        _ ≤ infDist _ Uᶜ / 4 := by linarith [hcur.2]

-- Scale-invariant Harnack chain from `sideMap e (wordMap l cMid)` and `cBelow` to `z0`!
lemma harnack_tree_centers (e : Fin 3) (l : List (Fin 4)) :
    HarnackReach (40 * l.length + 28) (sideMap e (wordMap l cMid)) z0 ∧
    HarnackReach (40 * l.length) (sideMap e (wordMap l cBelow)) z0 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  -- Helper: any ball in `midTri ∪ (ball (1/2) (1/12)) ∪ Tmirror` maps under `sideMap e ∘ wordMap m` into `U`!
  have hball_U : ∀ (m : List (Fin 4)) (z : ℂ) (r : ℝ),
      (∀ w ∈ ball z r, w ∈ midTri ∨ w ∈ Tmirror ∨ (w.im = 0 ∧ 1 / 3 < w.re ∧ w.re < 2 / 3)) →
      ball (sideMap e (wordMap m z)) (r / 3 ^ m.length) ⊆ U := by
    intro m z r hsub y hy
    -- Since sideMap e ∘ wordMap m is a similarity with scale factor 1 / 3 ^ m.length,
    -- every y in the ball is sideMap e (wordMap m w) for some w ∈ ball z r!
    have hsurj : ∀ u : ℂ, ∃ w : ℂ, sideMap e (wordMap m w) = u := by
      intro u
      have hw6_ne : w6 ≠ 0 := by rw [← norm_ne_zero_iff, norm_w6]; norm_num
      have h1w6_ne : (1 : ℂ) - w6 ≠ 0 := by rw [← norm_ne_zero_iff, norm_one_sub_w6]; norm_num
      have hcw6_ne : starRingEnd ℂ w6 ≠ 0 := by rw [← norm_ne_zero_iff, Complex.norm_conj, norm_w6]; norm_num
      have hside : ∀ v : ℂ, ∃ v', sideMap e v' = v := fun v ↦ by
        fin_cases e
        · exact ⟨v / w6, by simp [sideMap, mul_div_cancel₀ _ hw6_ne]⟩
        · exact ⟨(v - w6) / (1 - w6), by simp [sideMap, mul_div_cancel₀ _ h1w6_ne]⟩
        · exact ⟨1 - v, by simp [sideMap]⟩
      have hword : ∀ (m' : List (Fin 4)) (v : ℂ), ∃ w, wordMap m' w = v := fun m' ↦ by
        induction m' with
        | nil => intro v; exact ⟨v, rfl⟩
        | cons a m' ihm =>
          intro v
          have hstep : ∃ u', kochMap a u' = v := by
            fin_cases a
            · exact ⟨3 * v, by simp [kochMap]⟩
            · exact ⟨3 * (v - 1 / 3) / w6, by simp only [kochMap]; field_simp [hw6_ne]; ring⟩
            · exact ⟨3 * (v - 1 / 3 - w6 / 3) / starRingEnd ℂ w6, by
                simp only [kochMap]; field_simp [hcw6_ne]; ring⟩
            · exact ⟨3 * (v - 2 / 3), by simp [kochMap]⟩
          obtain ⟨u', hu'⟩ := hstep
          obtain ⟨w, hw⟩ := ihm u'
          exact ⟨w, by change kochMap a (wordMap m' w) = v; rw [hw, hu']⟩
      obtain ⟨v', hv'⟩ := hside u
      obtain ⟨w, hw⟩ := hword m v'
      exact ⟨w, by rw [hw, hv']⟩
    obtain ⟨w, rfl⟩ := hsurj y
    rw [mem_ball, sideMap_dist, wordMap_dist] at hy
    have hw_ball : w ∈ ball z r := by
      rw [mem_ball]
      have h3pos : (0 : ℝ) < 3 ^ m.length := by positivity
      exact (div_lt_div_iff_of_pos_right h3pos).mp hy
    rcases hsub w hw_ball with hM | hT | ⟨him, h1, h2⟩
    · exact (sideMap_wordMap_midTri_subset_U e m).1 ⟨_, ⟨w, hM, rfl⟩, rfl⟩
    · exact (sideMap_wordMap_midTri_subset_U e m).2 ⟨_, ⟨w, hT, rfl⟩, rfl⟩
    · -- w is on the open base (1/3, 2/3): it's in the interior of midTri ∪ (1/3, 2/3) ∪ Tmirror!
      -- Specifically, the tiny vertical segment [w, w + i ε] connects w to midTri without hitting snowflakeCurve!
      have hε : ∃ ε > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          w + ((t * ε : ℝ) : ℂ) * I ∈ midTri ∨ (t = 0 ∧ w.im = 0 ∧ 1 / 3 < w.re ∧ w.re < 2 / 3) := by
        let ε : ℝ := min (w.re - 1 / 3) (2 / 3 - w.re) / 2
        refine ⟨ε, by dsimp only [ε]; positivity, fun t ⟨ht0, ht1⟩ ↦ ?_⟩
        rcases eq_or_lt_of_le ht0 with rfl | htpos
        · right; exact ⟨rfl, him, h1, h2⟩
        · left
          have h3gt : (1 : ℝ) < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
          have hε1 : ε ≤ (w.re - 1 / 3) / 2 := by dsimp only [ε]; linarith [min_le_left (w.re - 1 / 3) (2 / 3 - w.re)]
          have hε2 : ε ≤ (2 / 3 - w.re) / 2 := by dsimp only [ε]; linarith [min_le_right (w.re - 1 / 3) (2 / 3 - w.re)]
          refine ⟨by simp [him]; positivity, by simp [him]; nlinarith, by simp [him]; nlinarith⟩
      obtain ⟨ε, hεpos, hε⟩ := hε
      have hw_notK : sideMap e (wordMap m w) ∉ snowflakeCurve :=
        sideMap_wordMap_open_re_notMem_snowflakeCurve e m
          ⟨him.symm.le, by rw [him]; linarith, by rw [him]; linarith⟩ (by linarith) (by linarith)
          (fun h ↦ open_base_notMem_kochApprox_one him h1 h2
            (Set.mem_iInter.mp (kochCurve_eq_iInter ▸ h) 1))
      let γ : ℝ → ℂ := fun t ↦ sideMap e (wordMap m (w + ((t * ε : ℝ) : ℂ) * I))
      have hγ_sub : γ '' Set.Icc (0 : ℝ) 1 ⊆ snowflakeCurveᶜ := by
        rintro _ ⟨t, ht, rfl⟩
        rcases hε t ht with hM | ⟨rfl, _, _, _⟩
        · exact connectedComponentIn_subset snowflakeCurveᶜ z0
            ((sideMap_wordMap_midTri_subset_U e m).1 ⟨_, ⟨_, hM, rfl⟩, rfl⟩)
        · simpa [γ] using hw_notK
      have hγ_conn : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) :=
        isPreconnected_Icc.image γ
          ((continuous_sideMap e).comp ((continuous_wordMap m).comp (by fun_prop))).continuousOn
      have h1U : γ 1 ∈ U := by
        rcases hε 1 ⟨zle1, le_rfl⟩ with hM | ⟨h0, _, _, _⟩
        · exact (sideMap_wordMap_midTri_subset_U e m).1 ⟨_, ⟨_, hM, rfl⟩, rfl⟩
        · norm_num at h0
      have heqU : connectedComponentIn snowflakeCurveᶜ (γ 1) = U := (connectedComponentIn_eq h1U).symm
      have h0in := hγ_conn.subset_connectedComponentIn (x := γ 1) ⟨1, ⟨zle1, le_rfl⟩, rfl⟩ hγ_sub
        ⟨0, ⟨le_rfl, zle1⟩, rfl⟩
      have h0U : γ 0 ∈ U := heqU ▸ h0in
      simpa [γ] using h0U
  -- Segment 1: cMid → cBelow has uniform radius 1/16 in midTri ∪ (1/3, 2/3) ∪ Tmirror!
  have hseg_mid_below : ∀ (m : List (Fin 4)),
      HarnackReach 28 (sideMap e (wordMap m cMid)) (sideMap e (wordMap m cBelow)) := by
    intro m
    have haff : ∀ t : ℝ, sideMap e (wordMap m cMid) +
        (t : ℂ) * (sideMap e (wordMap m cBelow) - sideMap e (wordMap m cMid)) =
        sideMap e (wordMap m (cMid + (t : ℂ) * (cBelow - cMid))) := by
      intro t
      have hword : ∀ (m' : List (Fin 4)) (a b : ℂ),
          wordMap m' a + (t : ℂ) * (wordMap m' b - wordMap m' a) =
          wordMap m' (a + (t : ℂ) * (b - a)) := fun m' ↦ by
        induction m' with
        | nil => intro a b; simp [wordMap]
        | cons j m' ihm =>
          intro a b
          change kochMap j (wordMap m' a) + (t : ℂ) * (kochMap j (wordMap m' b) - kochMap j (wordMap m' a)) =
            kochMap j (wordMap m' (a + (t : ℂ) * (b - a)))
          rw [← ihm]
          fin_cases j <;> simp [kochMap] <;> ring
      rw [← hword]
      fin_cases e <;> simp [sideMap] <;> ring
    refine harnack_uniform_segment (r := (1 / 16 : ℝ) / 3 ^ m.length) (by positivity) ?_ ?_
    · intro t ⟨ht0, ht1⟩
      rw [haff t]
      refine hball_U m _ (1 / 16) fun w hw ↦ ?_
      rw [mem_ball, dist_eq_norm] at hw
      have hre_abs : |w.re - 1 / 2| < 1 / 16 := by
        have := abs_re_le_norm (w - (cMid + (t : ℂ) * (cBelow - cMid)))
        have hc : (cMid + (t : ℂ) * (cBelow - cMid)).re = 1 / 2 := by simp [cMid, cBelow]
        rw [Complex.sub_re, hc] at this; linarith
      have him_abs : |w.im - (Real.sqrt 3 / 18 - t * (2 * Real.sqrt 3 / 9))| < 1 / 16 := by
        have := abs_im_le_norm (w - (cMid + (t : ℂ) * (cBelow - cMid)))
        have hc : (cMid + (t : ℂ) * (cBelow - cMid)).im =
            Real.sqrt 3 / 18 - t * (2 * Real.sqrt 3 / 9) := by simp [cMid, cBelow]; ring
        rw [Complex.sub_im, hc] at this; linarith
      have hre1 : 1 / 2 - 1 / 16 < w.re := by linarith [(abs_lt.mp hre_abs).1]
      have hre2 : w.re < 1 / 2 + 1 / 16 := by linarith [(abs_lt.mp hre_abs).2]
      have him_lo : Real.sqrt 3 / 18 - t * (2 * Real.sqrt 3 / 9) - 1 / 16 < w.im := by
        linarith [(abs_lt.mp him_abs).1]
      have him_hi : w.im < Real.sqrt 3 / 18 - t * (2 * Real.sqrt 3 / 9) + 1 / 16 := by
        linarith [(abs_lt.mp him_abs).2]
      have h3gt : (1.7 : ℝ) < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
      have h3lt : Real.sqrt 3 < 1.8 := by nlinarith [Real.sqrt_nonneg 3]
      rcases lt_trichotomy w.im 0 with h | h | h
      · right; left; refine ⟨h, by nlinarith, by nlinarith⟩
      · right; right; exact ⟨h, by linarith, by linarith⟩
      · left; refine ⟨h, by nlinarith, by nlinarith⟩
    · rw [← dist_eq_norm, sideMap_dist, wordMap_dist, dist_eq_norm]
      have hd : ‖cBelow - cMid‖ ≤ 7 / 16 := by
        have heq : cBelow - cMid = -((2 * Real.sqrt 3 / 9 : ℝ) : ℂ) * I := by
          apply Complex.ext <;> simp [cBelow, cMid] <;> ring
        rw [heq, norm_mul, norm_neg, nR, norm_I, mul_one, aop (by positivity)]
        nlinarith [hsq3, Real.sqrt_nonneg 3]
      have h3pos : (0 : ℝ) < 3 ^ m.length := by positivity
      calc ‖cBelow - cMid‖ / 3 ^ m.length ≤ (7 / 16 : ℝ) / 3 ^ m.length := div_le_div_of_nonneg_right hd h3pos.le
        _ = (28 : ℝ) * ((1 / 16 : ℝ) / 3 ^ m.length / 4) := by ring
  -- Segment 2: kochMap 0 cBelow → cBelow (and kochMap 3 cBelow → cBelow) in Tmirror with uniform radius 1/24!
  have hseg_side_below : ∀ (m : List (Fin 4)) (i : Fin 4), i = 0 ∨ i = 3 →
      HarnackReach 40 (sideMap e (wordMap m (kochMap i cBelow))) (sideMap e (wordMap m cBelow)) := by
    intro m i hi
    have haff : ∀ t : ℝ, sideMap e (wordMap m (kochMap i cBelow)) +
        (t : ℂ) * (sideMap e (wordMap m cBelow) - sideMap e (wordMap m (kochMap i cBelow))) =
        sideMap e (wordMap m (kochMap i cBelow + (t : ℂ) * (cBelow - kochMap i cBelow))) := by
      intro t
      have hword : ∀ (m' : List (Fin 4)) (a b : ℂ),
          wordMap m' a + (t : ℂ) * (wordMap m' b - wordMap m' a) =
          wordMap m' (a + (t : ℂ) * (b - a)) := fun m' ↦ by
        induction m' with
        | nil => intro a b; simp [wordMap]
        | cons j m' ihm =>
          intro a b
          change kochMap j (wordMap m' a) + (t : ℂ) * (kochMap j (wordMap m' b) - kochMap j (wordMap m' a)) =
            kochMap j (wordMap m' (a + (t : ℂ) * (b - a)))
          rw [← ihm]
          fin_cases j <;> simp [kochMap] <;> ring
      rw [← hword]
      fin_cases e <;> simp [sideMap] <;> ring
    refine harnack_uniform_segment (r := (1 / 24 : ℝ) / 3 ^ m.length) (by positivity) ?_ ?_
    · intro t ⟨ht0, ht1⟩
      rw [haff t]
      refine hball_U m _ (1 / 24) fun w hw ↦ ?_
      right; left
      rw [mem_ball, dist_eq_norm] at hw
      have h3gt : (1.7 : ℝ) < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
      have h3lt : Real.sqrt 3 < 1.8 := by nlinarith [Real.sqrt_nonneg 3]
      rcases hi with rfl | rfl
      · have hre_c : (kochMap 0 cBelow + (t : ℂ) * (cBelow - kochMap 0 cBelow)).re = 1 / 6 + t / 3 := by
          simp [kochMap, cBelow]; ring
        have him_c : (kochMap 0 cBelow + (t : ℂ) * (cBelow - kochMap 0 cBelow)).im =
            -(Real.sqrt 3 / 18) - t * (Real.sqrt 3 / 9) := by
          simp [kochMap, cBelow]; ring
        have hre_abs : |w.re - (1 / 6 + t / 3)| < 1 / 24 := by
          have := abs_re_le_norm (w - (kochMap 0 cBelow + (t : ℂ) * (cBelow - kochMap 0 cBelow)))
          rw [Complex.sub_re, hre_c] at this; linarith
        have him_abs : |w.im - (-(Real.sqrt 3 / 18) - t * (Real.sqrt 3 / 9))| < 1 / 24 := by
          have := abs_im_le_norm (w - (kochMap 0 cBelow + (t : ℂ) * (cBelow - kochMap 0 cBelow)))
          rw [Complex.sub_im, him_c] at this; linarith
        have := abs_lt.mp hre_abs; have := abs_lt.mp him_abs
        refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
      · have hre_c : (kochMap 3 cBelow + (t : ℂ) * (cBelow - kochMap 3 cBelow)).re = 5 / 6 - t / 3 := by
          simp [kochMap, cBelow]; ring
        have him_c : (kochMap 3 cBelow + (t : ℂ) * (cBelow - kochMap 3 cBelow)).im =
            -(Real.sqrt 3 / 18) - t * (Real.sqrt 3 / 9) := by
          simp [kochMap, cBelow]; ring
        have hre_abs : |w.re - (5 / 6 - t / 3)| < 1 / 24 := by
          have := abs_re_le_norm (w - (kochMap 3 cBelow + (t : ℂ) * (cBelow - kochMap 3 cBelow)))
          rw [Complex.sub_re, hre_c] at this; linarith
        have him_abs : |w.im - (-(Real.sqrt 3 / 18) - t * (Real.sqrt 3 / 9))| < 1 / 24 := by
          have := abs_im_le_norm (w - (kochMap 3 cBelow + (t : ℂ) * (cBelow - kochMap 3 cBelow)))
          rw [Complex.sub_im, him_c] at this; linarith
        have := abs_lt.mp hre_abs; have := abs_lt.mp him_abs
        refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · rw [← dist_eq_norm, sideMap_dist, wordMap_dist, dist_eq_norm]
      have hd : ‖cBelow - kochMap i cBelow‖ ≤ 10 / 24 := by
        have hsq : ‖cBelow - kochMap i cBelow‖ ^ 2 ≤ (10 / 24 : ℝ) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          rcases hi with rfl | rfl <;>
            (simp [kochMap, cBelow]; nlinarith [hsq3])
        nlinarith [nnn (cBelow - kochMap i cBelow)]
      have h3pos : (0 : ℝ) < 3 ^ m.length := by positivity
      calc ‖cBelow - kochMap i cBelow‖ / 3 ^ m.length
          ≤ (10 / 24 : ℝ) / 3 ^ m.length := div_le_div_of_nonneg_right hd h3pos.le
        _ = (40 : ℝ) * ((1 / 24 : ℝ) / 3 ^ m.length / 4) := by ring
  -- Now finish by induction on l using List.reverseRecOn!
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨?_, ?_⟩
    · simpa [wordMap, sideMap_cBelow] using hseg_mid_below []
    · simpa [wordMap, sideMap_cBelow] using HarnackReach.zero z0_mem_U
  | append_singleton l i ih =>
    have hB : HarnackReach (40 * (l ++ [i]).length) (sideMap e (wordMap (l ++ [i]) cBelow)) z0 := by
      rw [wordMap_append]
      change HarnackReach (40 * (l ++ [i]).length) (sideMap e (wordMap l (kochMap i cBelow))) z0
      simp only [List.length_append, List.length_singleton]
      match i with
      | 0 =>
        have h1 := (hseg_side_below l 0 (Or.inl rfl)).trans ih.2
        exact h1.mono (by omega)
      | 1 =>
        rw [kochMap_cBelow_1]
        exact ih.1.mono (by omega)
      | 2 =>
        rw [kochMap_cBelow_2]
        exact ih.1.mono (by omega)
      | 3 =>
        have h1 := (hseg_side_below l 3 (Or.inr rfl)).trans ih.2
        exact h1.mono (by omega)
    refine ⟨?_, hB⟩
    have hM := (hseg_mid_below (l ++ [i])).trans hB
    exact hM.mono (by omega)

-- Segment Harnack chain from `w ∈ U` to the incenter `c` of a convex triangle containing `w` in its closure!
lemma harnack_to_incenter {w c : ℂ} {r : ℝ} (hw : w ∈ U) (hc : c ∈ U) (hr : 0 < r)
    (hr1 : r ≤ 1) (hdist_le : ‖c - w‖ ≤ 2 * r)
    (hcone : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ball (w + (t : ℂ) * (c - w)) (t * r) ⊆ U)
    {k : ℕ} (hk : (1 / 3 : ℝ) ^ k < infDist w Uᶜ) :
    HarnackReach (10 * k + 25) w c := by
  have hUc : Uᶜ.Nonempty := isConnected_U_compl.nonempty
  set d : ℝ := infDist w Uᶜ
  have hd_pos : 0 < d := lt_trans (by positivity) hk
  by_cases hnear : ‖c - w‖ ≤ d / 4
  · exact (HarnackReach.step hw hnear (HarnackReach.zero hc)).mono (by omega)
  · push Not at hnear
    have hcw_pos : 0 < ‖c - w‖ := by linarith
    set t0 : ℝ := d / (4 * ‖c - w‖)
    have ht0_pos : 0 < t0 := div_pos hd_pos (by positivity)
    have ht0_lt : t0 < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    set w1 : ℂ := w + (t0 : ℂ) * (c - w)
    have hstep0 : ‖w1 - w‖ ≤ d / 4 := by
      have : w1 - w = (t0 : ℂ) * (c - w) := by dsimp only [w1]; ring
      rw [this, norm_mul, nR, aop ht0_pos]
      dsimp only [t0]
      have : d / (4 * ‖c - w‖) * ‖c - w‖ = d / 4 := by field_simp [hcw_pos.ne']
      linarith
    -- From any t ∈ (0, 1], stepping to min 1 ((9/8)*t) is a valid Harnack step!
    have hgeom : ∀ (N : ℕ) (t : ℝ), 0 < t → t ≤ 1 → 1 ≤ (9 / 8 : ℝ) ^ N * t →
        HarnackReach N (w + (t : ℂ) * (c - w)) c := by
      intro N
      induction N with
      | zero =>
        intro t _ ht1 hge
        have ht_eq : t = 1 := by simp at hge; linarith
        subst ht_eq
        simpa using HarnackReach.zero hc
      | succ N ih =>
        intro t ht0 ht1 hge
        set t' : ℝ := min 1 ((9 / 8) * t)
        have ht'0 : 0 < t' := lt_min zlt1 (by linarith)
        have ht'1 : t' ≤ 1 := min_le_left _ _
        have hball_t := hcone t ⟨ht0, ht1⟩
        have hwt_U : w + (t : ℂ) * (c - w) ∈ U := hball_t (mbs (mul_pos ht0 hr))
        have hinf_t : t * r ≤ infDist (w + (t : ℂ) * (c - w)) Uᶜ := by
          refine (le_infDist hUc).mpr fun y hy ↦ ?_
          by_contra hlt; push Not at hlt
          exact hy (hball_t (by rwa [mem_ball, dist_comm]))
        have hdiff_le : ‖(w + (t' : ℂ) * (c - w)) - (w + (t : ℂ) * (c - w))‖ ≤
            infDist (w + (t : ℂ) * (c - w)) Uᶜ / 4 := by
          have : (w + (t' : ℂ) * (c - w)) - (w + (t : ℂ) * (c - w)) = ((t' - t : ℝ) : ℂ) * (c - w) := by
            push_cast; ring
          rw [this, norm_mul, nR]
          have ht'_ge : t ≤ t' := le_min ht1 (by linarith)
          have ht'_le : t' ≤ (9 / 8) * t := min_le_right _ _
          rw [abs_of_nonneg (by linarith)]
          nlinarith
        refine HarnackReach.step hwt_U hdiff_le (ih t' ht'0 ht'1 ?_)
        rcases le_or_gt 1 ((9 / 8) * t) with h | h
        · have ht'_eq : t' = 1 := min_eq_left h
          rw [ht'_eq, mul_one]
          exact one_le_pow₀ (by norm_num)
        · have ht'_eq : t' = (9 / 8) * t := min_eq_right h.le
          rw [ht'_eq]
          calc (1 : ℝ) ≤ (9 / 8 : ℝ) ^ (N + 1) * t := hge
            _ = (9 / 8 : ℝ) ^ N * ((9 / 8) * t) := by rw [pow_succ]; ring
    have hpow_ge : 1 ≤ (9 / 8 : ℝ) ^ (10 * k + 24) * t0 := by
      have h98_10 : (3 : ℝ) ≤ (9 / 8 : ℝ) ^ 10 := by norm_num
      have h98_24 : (8 : ℝ) ≤ (9 / 8 : ℝ) ^ 24 := by norm_num
      have ht0_lb : d / 8 ≤ t0 := by
        dsimp only [t0]
        have h1 : 4 * ‖c - w‖ ≤ 8 := by nlinarith
        exact div_le_div_of_nonneg_left hd_pos.le (by positivity) h1
      have h3k : (3 : ℝ) ^ k ≤ (9 / 8 : ℝ) ^ (10 * k) := by
        rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) h98_10 k
      have h3k_d : 1 < (3 : ℝ) ^ k * d := by
        have h1 : (1 / 3 : ℝ) ^ k * (3 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) k]
      calc (1 : ℝ) ≤ (3 : ℝ) ^ k * d := h3k_d.le
        _ = (3 : ℝ) ^ k * 8 * (d / 8) := by ring
        _ ≤ (9 / 8 : ℝ) ^ (10 * k) * (9 / 8 : ℝ) ^ 24 * t0 := by
            have hnn : 0 ≤ (3 : ℝ) ^ k * 8 := by positivity
            have hle1 : (3 : ℝ) ^ k * 8 ≤ (9 / 8 : ℝ) ^ (10 * k) * (9 / 8 : ℝ) ^ 24 :=
              mul_le_mul h3k h98_24 (by norm_num) (by positivity)
            exact mul_le_mul hle1 ht0_lb (by positivity) (by positivity)
        _ = (9 / 8 : ℝ) ^ (10 * k + 24) * t0 := by rw [pow_add]
    exact HarnackReach.step hw hstep0 (hgeom (10 * k + 24) t0 ht0_pos ht0_lt.le hpow_ge)

lemma T0_cone {w : ℂ} (hw : w ∈ T0Cl) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ball (w + (t : ℂ) * (z0 - w)) (t * (Real.sqrt 3 / 6)) ⊆ T0 := by
  intro y hy
  rw [mem_ball, dist_eq_norm] at hy
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  set c : ℂ := w + (t : ℂ) * (z0 - w)
  have hc_re : c.re = (1 - t) * w.re + t * (1 / 2) := by simp [c, z0_re]; ring
  have hc_im : c.im = (1 - t) * w.im + t * (Real.sqrt 3 / 6) := by simp [c, z0_im]; ring
  have hdy : ‖y - c‖ < t * (Real.sqrt 3 / 6) := hy
  have hre_diff : |y.re - c.re| ≤ ‖y - c‖ := by simpa using abs_re_le_norm (y - c)
  have him_diff : |y.im - c.im| ≤ ‖y - c‖ := by simpa using abs_im_le_norm (y - c)
  -- For any unit vector u = (a, b) with a^2 + b^2 = 1, |a(y.re - c.re) + b(y.im - c.im)| ≤ ‖y - c‖!
  have hcs : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → |a * (y.re - c.re) + b * (y.im - c.im)| ≤ ‖y - c‖ := by
    intro a b hab
    have hsq : (a * (y.re - c.re) + b * (y.im - c.im)) ^ 2 ≤ ‖y - c‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      nlinarith [sq_nonneg (a * (y.im - c.im) - b * (y.re - c.re))]
    have hnn := nnn (y - c)
    rw [abs_le]; constructor <;> nlinarith
  have h1 := hcs (Real.sqrt 3 / 2) (-(1 / 2)) (by nlinarith [hsq3])
  have h2 := hcs (-(Real.sqrt 3 / 2)) (-(1 / 2)) (by nlinarith [hsq3])
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [(abs_le.mp him_diff).1, hw.1]
  · have hlin := (abs_le.mp h1).1
    have hbase : 0 ≤ Real.sqrt 3 * w.re - w.im := by linarith [hw.2.1]
    nlinarith [hsq3]
  · have hlin := (abs_le.mp h2).1
    have hbase : 0 ≤ Real.sqrt 3 * (1 - w.re) - w.im := by linarith [hw.2.2]
    nlinarith [hsq3]

lemma midTri_cone {w : ℂ} (hw : w ∈ midTriCl) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ball (w + (t : ℂ) * (cMid - w)) (t * (Real.sqrt 3 / 18)) ⊆ midTri := by
  intro y hy
  rw [mem_ball, dist_eq_norm] at hy
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  set c : ℂ := w + (t : ℂ) * (cMid - w)
  have hc_re : c.re = (1 - t) * w.re + t * (1 / 2) := by simp [c, cMid]; ring
  have hc_im : c.im = (1 - t) * w.im + t * (Real.sqrt 3 / 18) := by simp [c, cMid]; ring
  have hdy : ‖y - c‖ < t * (Real.sqrt 3 / 18) := hy
  have him_diff : |y.im - c.im| ≤ ‖y - c‖ := by simpa using abs_im_le_norm (y - c)
  have hcs : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → |a * (y.re - c.re) + b * (y.im - c.im)| ≤ ‖y - c‖ := by
    intro a b hab
    have hsq : (a * (y.re - c.re) + b * (y.im - c.im)) ^ 2 ≤ ‖y - c‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      nlinarith [sq_nonneg (a * (y.im - c.im) - b * (y.re - c.re))]
    have hnn := nnn (y - c)
    rw [abs_le]; constructor <;> nlinarith
  have h1 := hcs (Real.sqrt 3 / 2) (-(1 / 2)) (by nlinarith [hsq3])
  have h2 := hcs (-(Real.sqrt 3 / 2)) (-(1 / 2)) (by nlinarith [hsq3])
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [(abs_le.mp him_diff).1, hw.1]
  · have hlin := (abs_le.mp h1).1
    have hbase : 0 ≤ Real.sqrt 3 * (w.re - 1 / 3) - w.im := by linarith [hw.2.1]
    nlinarith [hsq3]
  · have hlin := (abs_le.mp h2).1
    have hbase : 0 ≤ Real.sqrt 3 * (2 / 3 - w.re) - w.im := by linarith [hw.2.2]
    nlinarith [hsq3]

lemma T0Cl_dist_z0_le {w : ℂ} (hw : w ∈ T0Cl) : ‖z0 - w‖ ≤ 2 * (Real.sqrt 3 / 6) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : ‖z0 - w‖ ^ 2 ≤ (2 * (Real.sqrt 3 / 6)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, z0_re, z0_im]
    have hre0 : 0 ≤ w.re := by nlinarith [hw.1, hw.2.1, Real.sqrt_nonneg 3]
    have hre1 : w.re ≤ 1 := by nlinarith [hw.1, hw.2.2, Real.sqrt_nonneg 3]
    set x : ℝ := |w.re - 1 / 2|
    have hx0 : 0 ≤ x := abs_nonneg _
    have hx1 : x ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hx_sq : x ^ 2 = (1 / 2 - w.re) * (1 / 2 - w.re) := by
      dsimp only [x]; rw [sq_abs]; ring
    have h1 : w.im ≤ Real.sqrt 3 * (1 / 2 - x) := by
      dsimp only [x]
      rcases le_or_gt (w.re - 1 / 2) 0 with h | h
      · rw [abs_of_nonpos h]; linarith [hw.2.1]
      · rw [abs_of_pos h]; linarith [hw.2.2]
    rcases le_or_gt w.im (Real.sqrt 3 / 6) with him_le | him_gt
    · have hy_sq : (Real.sqrt 3 / 6 - w.im) * (Real.sqrt 3 / 6 - w.im) ≤ 1 / 12 := by
        nlinarith [hw.1, hsq3, Real.sqrt_nonneg 3]
      nlinarith [hsq3]
    · have hdy : 0 ≤ w.im - Real.sqrt 3 / 6 := by linarith
      have hdy_le : w.im - Real.sqrt 3 / 6 ≤ Real.sqrt 3 * (1 / 3 - x) := by linarith
      have hy_sq : (Real.sqrt 3 / 6 - w.im) * (Real.sqrt 3 / 6 - w.im) ≤ 3 * (1 / 3 - x) ^ 2 := by
        have : (w.im - Real.sqrt 3 / 6) ^ 2 ≤ (Real.sqrt 3 * (1 / 3 - x)) ^ 2 := by
          nlinarith [Real.sqrt_nonneg 3]
        nlinarith [hsq3]
      nlinarith [hsq3]
  nlinarith [nnn (z0 - w), Real.sqrt_nonneg 3]

lemma midTriCl_dist_cMid_le {w : ℂ} (hw : w ∈ midTriCl) : ‖cMid - w‖ ≤ 2 * (Real.sqrt 3 / 18) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc_re : cMid.re = 1 / 2 := by simp [cMid]
  have hc_im : cMid.im = Real.sqrt 3 / 18 := by simp [cMid]
  have hsq : ‖cMid - w‖ ^ 2 ≤ (2 * (Real.sqrt 3 / 18)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hc_re, hc_im]
    have hre1 : 1 / 3 ≤ w.re := by nlinarith [hw.1, hw.2.1, Real.sqrt_nonneg 3]
    have hre2 : w.re ≤ 2 / 3 := by nlinarith [hw.1, hw.2.2, Real.sqrt_nonneg 3]
    set x : ℝ := |w.re - 1 / 2|
    have hx0 : 0 ≤ x := abs_nonneg _
    have hx1 : x ≤ 1 / 6 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hx_sq : x ^ 2 = (1 / 2 - w.re) * (1 / 2 - w.re) := by
      dsimp only [x]; rw [sq_abs]; ring
    have h1 : w.im ≤ Real.sqrt 3 * (1 / 6 - x) := by
      dsimp only [x]
      rcases le_or_gt (w.re - 1 / 2) 0 with h | h
      · rw [abs_of_nonpos h]; linarith [hw.2.1]
      · rw [abs_of_pos h]; linarith [hw.2.2]
    rcases le_or_gt w.im (Real.sqrt 3 / 18) with him_le | him_gt
    · have hy_sq : (Real.sqrt 3 / 18 - w.im) * (Real.sqrt 3 / 18 - w.im) ≤ 1 / 108 := by
        nlinarith [hw.1, hsq3, Real.sqrt_nonneg 3]
      nlinarith [hsq3]
    · have hdy : 0 ≤ w.im - Real.sqrt 3 / 18 := by linarith
      have hdy_le : w.im - Real.sqrt 3 / 18 ≤ Real.sqrt 3 * (1 / 9 - x) := by linarith
      have hy_sq : (Real.sqrt 3 / 18 - w.im) * (Real.sqrt 3 / 18 - w.im) ≤ 3 * (1 / 9 - x) ^ 2 := by
        have : (w.im - Real.sqrt 3 / 18) ^ 2 ≤ (Real.sqrt 3 * (1 / 9 - x)) ^ 2 := by
          nlinarith [Real.sqrt_nonneg 3]
        nlinarith [hsq3]
      nlinarith [hsq3]
  nlinarith [nnn (cMid - w), Real.sqrt_nonneg 3]

lemma harnack_any_U_point {w : ℂ} (hw : w ∈ U) {k : ℕ} (hk : (1 / 3 : ℝ) ^ k < infDist w Uᶜ) :
    HarnackReach (50 * k + 53) w z0 := by
  have hH := U_subset_Hshell k hw
  rcases hH with ((hwT | hwM) | hwK)
  · have h1 := harnack_to_incenter hw z0_mem_U (r := Real.sqrt 3 / 6) (by positivity)
      (by have : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num); nlinarith [Real.sqrt_nonneg 3])
      (T0Cl_dist_z0_le hwT)
      (fun t ht ↦ (T0_cone hwT ht.1 ht.2).trans T0_subset_U) hk
    exact h1.mono (by omega)
  · simp only [Set.mem_iUnion] at hwM
    obtain ⟨e, l, hl, _, ⟨u, hu, rfl⟩, rfl⟩ := hwM
    have hc_mem : cMid ∈ midTri := by
      have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      refine ⟨by simp [cMid], by simp [cMid]; linarith, by simp [cMid]; linarith⟩
    have hcU : sideMap e (wordMap l cMid) ∈ U :=
      (sideMap_wordMap_midTri_subset_U e l).1 ⟨_, ⟨cMid, hc_mem, rfl⟩, rfl⟩
    have haff : ∀ t : ℝ, sideMap e (wordMap l u) +
        (t : ℂ) * (sideMap e (wordMap l cMid) - sideMap e (wordMap l u)) =
        sideMap e (wordMap l (u + (t : ℂ) * (cMid - u))) := fun t ↦ by
      have hword : ∀ (m' : List (Fin 4)) (a b : ℂ),
          wordMap m' a + (t : ℂ) * (wordMap m' b - wordMap m' a) =
          wordMap m' (a + (t : ℂ) * (b - a)) := fun m' ↦ by
        induction m' with
        | nil => intro a b; simp [wordMap]
        | cons j m' ihm =>
          intro a b
          change kochMap j (wordMap m' a) + (t : ℂ) * (kochMap j (wordMap m' b) - kochMap j (wordMap m' a)) =
            kochMap j (wordMap m' (a + (t : ℂ) * (b - a)))
          rw [← ihm]
          fin_cases j <;> simp [kochMap] <;> ring
      rw [← hword]
      fin_cases e <;> simp [sideMap] <;> ring
    have hcone : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        ball (sideMap e (wordMap l u) + (t : ℂ) * (sideMap e (wordMap l cMid) - sideMap e (wordMap l u)))
          (t * ((Real.sqrt 3 / 18) / 3 ^ l.length)) ⊆ U := by
      intro t ht y hy
      rw [haff t] at hy
      -- Surjectivity of sideMap e ∘ wordMap l
      have hsurj : ∀ v : ℂ, ∃ z : ℂ, sideMap e (wordMap l z) = v := by
        intro v
        have hw6_ne : w6 ≠ 0 := by rw [← norm_ne_zero_iff, norm_w6]; norm_num
        have h1w6_ne : (1 : ℂ) - w6 ≠ 0 := by rw [← norm_ne_zero_iff, norm_one_sub_w6]; norm_num
        have hcw6_ne : starRingEnd ℂ w6 ≠ 0 := by rw [← norm_ne_zero_iff, Complex.norm_conj, norm_w6]; norm_num
        have hside : ∀ v' : ℂ, ∃ z', sideMap e z' = v' := fun v' ↦ by
          fin_cases e
          · exact ⟨v' / w6, by simp [sideMap, mul_div_cancel₀ _ hw6_ne]⟩
          · exact ⟨(v' - w6) / (1 - w6), by simp [sideMap, mul_div_cancel₀ _ h1w6_ne]⟩
          · exact ⟨1 - v', by simp [sideMap]⟩
        have hword : ∀ (m' : List (Fin 4)) (v' : ℂ), ∃ z', wordMap m' z' = v' := fun m' ↦ by
          induction m' with
          | nil => intro v'; exact ⟨v', rfl⟩
          | cons a m' ihm =>
            intro v'
            have hstep : ∃ u', kochMap a u' = v' := by
              fin_cases a
              · exact ⟨3 * v', by simp [kochMap]⟩
              · exact ⟨3 * (v' - 1 / 3) / w6, by simp only [kochMap]; field_simp [hw6_ne]; ring⟩
              · exact ⟨3 * (v' - 1 / 3 - w6 / 3) / starRingEnd ℂ w6, by
                  simp only [kochMap]; field_simp [hcw6_ne]; ring⟩
              · exact ⟨3 * (v' - 2 / 3), by simp [kochMap]⟩
            obtain ⟨u', hu'⟩ := hstep
            obtain ⟨z', hz'⟩ := ihm u'
            exact ⟨z', by change kochMap a (wordMap m' z') = v'; rw [hz', hu']⟩
        obtain ⟨v', hv'⟩ := hside v
        obtain ⟨z, hz⟩ := hword l v'
        exact ⟨z, by rw [hz, hv']⟩
      obtain ⟨z, rfl⟩ := hsurj y
      rw [mem_ball, sideMap_dist, wordMap_dist] at hy
      have h3pos : (0 : ℝ) < 3 ^ l.length := by positivity
      have hz_ball : z ∈ ball (u + (t : ℂ) * (cMid - u)) (t * (Real.sqrt 3 / 18)) := by
        rw [mem_ball]
        have : t * ((Real.sqrt 3 / 18) / 3 ^ l.length) = (t * (Real.sqrt 3 / 18)) / 3 ^ l.length := by ring
        rw [this] at hy
        exact (div_lt_div_iff_of_pos_right h3pos).mp hy
      exact (sideMap_wordMap_midTri_subset_U e l).1 ⟨_, ⟨z, midTri_cone hu ht.1 ht.2 hz_ball, rfl⟩, rfl⟩
    have hr1 : (Real.sqrt 3 / 18) / 3 ^ l.length ≤ 1 := by
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h1 : Real.sqrt 3 / 18 ≤ 1 := by nlinarith [Real.sqrt_nonneg 3]
      have h2 : (1 : ℝ) ≤ 3 ^ l.length := one_le_pow₀ (by norm_num)
      exact (div_le_one (by positivity)).mpr (h1.trans h2)
    have hdist_le : ‖sideMap e (wordMap l cMid) - sideMap e (wordMap l u)‖ ≤
        2 * ((Real.sqrt 3 / 18) / 3 ^ l.length) := by
      rw [← dist_eq_norm, sideMap_dist, wordMap_dist, dist_eq_norm]
      have := midTriCl_dist_cMid_le hu
      have h3pos : (0 : ℝ) < 3 ^ l.length := by positivity
      calc ‖cMid - u‖ / 3 ^ l.length ≤ (2 * (Real.sqrt 3 / 18)) / 3 ^ l.length :=
            div_le_div_of_nonneg_right this h3pos.le
        _ = 2 * ((Real.sqrt 3 / 18) / 3 ^ l.length) := by ring
    have h1 := harnack_to_incenter hw hcU (by positivity) hr1 hdist_le hcone hk
    have h2 := (harnack_tree_centers e l).1
    exact (h1.trans h2).mono (by omega)
  · -- Impossible: every point in sideMap e '' (wordMap l '' kochTri) with l.length = k
    -- is within (1/3)^k of snowflakeCurve ⊆ Uᶜ!
    exfalso
    simp only [Set.mem_iUnion] at hwK
    obtain ⟨e, l, hl, _, ⟨u, hu, rfl⟩, rfl⟩ := hwK
    have h0K : sideMap e (wordMap l 0) ∈ Uᶜ := by
      intro hU
      have hmem : sideMap e (wordMap l 0) ∈ snowflakeCurve := by
        rw [snowflakeCurve_eq_iUnion]
        refine Set.mem_iUnion.mpr ⟨e, wordMap l 0, ?_, rfl⟩
        rw [kochCurve]; exact subset_closure ⟨l, rfl⟩
      exact connectedComponentIn_subset snowflakeCurveᶜ z0 hU hmem
    have hle := infDist_le_dist_of_mem (x := sideMap e (wordMap l u)) h0K
    rw [sideMap_dist, wordMap_dist, hl, dist_eq_norm, sub_zero] at hle
    have hu_le : ‖u‖ ≤ 1 := by simpa using kochTri_diam_le_one hu zero_mem_kochTri
    have hpow : (1 / 3 : ℝ) ^ k = 1 / 3 ^ k := by rw [one_div, inv_pow, one_div]
    have hle2 : ‖u‖ / 3 ^ k ≤ (1 / 3 : ℝ) ^ k := by
      rw [hpow]; exact div_le_div_of_nonneg_right hu_le (by positivity)
    linarith

lemma riemann_map_dist_upper_bound {ψ : ℂ → ℂ} (hψ_diff : DOn ψ U)
    (hψ_maps : MapsTo ψ U (ball 0 1)) (hψ0 : ψ z0 = 0) :
    ∃ C > 0, ∀ w ∈ U, (infDist w Uᶜ) ^ 50 ≤ C * (1 - ‖ψ w‖) := by
  refine ⟨2 * (3 : ℝ) ^ 103, by positivity, fun w hw ↦ ?_⟩
  have hUc : Uᶜ.Nonempty := isConnected_U_compl.nonempty
  have hd_pos : 0 < infDist w Uᶜ :=
    (isOpen_U.isClosed_compl.notMem_iff_infDist_pos hUc).mp (by simpa using hw)
  have hex : ∃ k : ℕ, (1 / 3 : ℝ) ^ k < infDist w Uᶜ := exists_pow_lt_of_lt_one hd_pos (by norm_num)
  classical
  let k : ℕ := Nat.find hex
  have hk : (1 / 3 : ℝ) ^ k < infDist w Uᶜ := Nat.find_spec hex
  have hk_min : infDist w Uᶜ ≤ 3 * (1 / 3 : ℝ) ^ k := by
    cases hk_eq : k with
    | zero =>
      have h0Uc : (0 : ℂ) ∈ Uᶜ := fun hU ↦
        connectedComponentIn_subset snowflakeCurveᶜ z0 hU
          (snowflakeCurve_eq_iUnion ▸ Set.mem_iUnion.mpr ⟨0, 0, zero_one_mem_kochCurve.1, by simp [sideMap]⟩)
      have hle := infDist_le_dist_of_mem (x := w) h0Uc
      rw [dist_zero_right] at hle
      have hlt := mb0.mp (U_subset_ball hw)
      simp; linarith
    | succ k' =>
      have hnot := Nat.find_min hex (show k' < Nat.find hex by omega)
      push Not at hnot
      calc infDist w Uᶜ ≤ (1 / 3 : ℝ) ^ k' := hnot
        _ = 3 * (1 / 3 : ℝ) ^ (k' + 1) := by rw [pow_succ]; ring
  have hreach := harnack_any_U_point hw hk
  have hsb := hreach.schwarz_bound hψ_diff hψ_maps
  rw [hψ0, norm_zero, zero_pow two_ne_zero, sub_zero, mul_one] at hsb
  have h1m : 1 - ‖ψ w‖ ^ 2 ≤ 2 * (1 - ‖ψ w‖) := by
    have hlt := mb0.mp (hψ_maps hw)
    nlinarith [nnn (ψ w)]
  have h1m_lb : (1 / 3 : ℝ) ^ (50 * k + 53) ≤ 2 * (1 - ‖ψ w‖) := hsb.trans h1m
  calc (infDist w Uᶜ) ^ 50
      ≤ (3 * (1 / 3 : ℝ) ^ k) ^ 50 := pow_le_pow_left₀ hd_pos.le hk_min 50
    _ = (3 : ℝ) ^ 50 * ((1 / 3 : ℝ) ^ (50 * k)) := by rw [mul_pow, ← pow_mul, mul_comm k 50]
    _ = (3 : ℝ) ^ 103 * (1 / 3 : ℝ) ^ (50 * k + 53) := by rw [pow_add]; ring_nf
    _ ≤ (3 : ℝ) ^ 103 * (2 * (1 - ‖ψ w‖)) := by gcongr
    _ = 2 * (3 : ℝ) ^ 103 * (1 - ‖ψ w‖) := by ring

/-! Part 4: Cauchy estimates for `iteratedFDeriv ℝ k` of holomorphic maps -/

def D : Set ℂ := ball 0 1

lemma infDist_D_compl {z : ℂ} (hz : z ∈ D) : infDist z Dᶜ = 1 - ‖z‖ := by
  have hz_lt : ‖z‖ < 1 := mb0.mp hz
  have hDc : Dᶜ.Nonempty := ⟨1, by simp [D, mb0]⟩
  apply le_antisymm
  · by_cases hz0 : z = 0
    · subst hz0
      have hle := infDist_le_dist_of_mem (x := (0 : ℂ)) (show (1 : ℂ) ∈ Dᶜ by simp [D, mb0])
      simpa [dist_eq_norm] using hle
    · set y : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) * z
      have hy : y ∈ Dᶜ := by
        simp only [D, mem_compl_iff, mb0, not_lt]
        rw [norm_mul, nR, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hz0)),
          inv_mul_cancel₀ (norm_pos_iff.mpr hz0).ne']
      have hle := infDist_le_dist_of_mem (x := z) hy
      have hdist : dist z y = 1 - ‖z‖ := by
        rw [dist_eq_norm]
        have hsub : z - y = ((1 - ‖z‖⁻¹ : ℝ) : ℂ) * z := by dsimp only [y]; push_cast; ring
        rw [hsub, norm_mul, nR]
        have h1 : 1 - ‖z‖⁻¹ ≤ 0 := by
          have := one_le_inv₀ (norm_pos_iff.mpr hz0) |>.mpr hz_lt.le
          linarith
        rw [abs_of_nonpos h1]
        have hne : ‖z‖ ≠ 0 := (norm_pos_iff.mpr hz0).ne'
        field_simp [hne]; ring
      linarith
  · refine (le_infDist hDc).mpr fun y hy ↦ ?_
    have hy1 : 1 ≤ ‖y‖ := by simpa [D, mb0] using hy
    have htri := norm_sub_norm_le y z
    rw [dist_eq_norm, norm_sub_rev]
    linarith

lemma norm_iteratedFDeriv_real_eq_iteratedDeriv {V : Set ℂ} (hV : IsOpen V)
    {f : ℂ → ℂ} (hf : DOn f V) {z : ℂ} (hz : z ∈ V) (k : ℕ) :
    ‖iteratedFDeriv ℝ k f z‖ = ‖iteratedDeriv k f z‖ := by
  have hcd : ContDiffAt ℂ k f z := (DifferentiableOn.contDiffOn hf hV).contDiffAt (hV.mem_nhds hz)
  rw [← hcd.restrictScalars_iteratedFDeriv (𝕜 := ℝ), Function.comp_apply,
    ContinuousMultilinearMap.norm_restrictScalars, norm_iteratedFDeriv_eq_norm_iteratedDeriv]

lemma norm_iteratedFDeriv_real_cauchy {V : Set ℂ} (hV : IsOpen V)
    {f : ℂ → ℂ} (hf : DOn f V) {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ w ∈ V, ‖f w‖ ≤ B)
    {z : ℂ} {r : ℝ} (hr : 0 < r) (hball : ball z r ⊆ V) (k : ℕ) :
    ‖iteratedFDeriv ℝ k f z‖ ≤ (k.factorial : ℝ) * B / (r / 2) ^ k := by
  have hz : z ∈ V := hball (mbs hr)
  rw [norm_iteratedFDeriv_real_eq_iteratedDeriv hV hf hz k]
  let g : ℂ → ℂ := fun ζ ↦ f (z + ζ)
  have hg_diff : DOn g (ball 0 r) :=
    hf.comp ((dOnC z).add dOnI) fun ζ hζ ↦ hball (by simpa [mem_ball, dist_eq_norm] using hζ)
  have hg_bound : ∀ ζ ∈ sphere (0 : ℂ) (r / 2), ‖g ζ‖ ≤ B := fun ζ hζ ↦ by
    have hmem : z + ζ ∈ ball z r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      rw [mem_sphere_zero_iff_norm.mp hζ]
      linarith
    exact hfB _ (hball hmem)
  have htc := norm_tcoeff_le_of_norm_le (hr0 := half_pos hr) (hrR := half_lt_self hr) hg_diff hg_bound k
  have hderiv_eq : iteratedDeriv k g 0 = iteratedDeriv k f z := by
    simpa [g] using congrFun (iteratedDeriv_comp_const_add k f z) 0
  rw [tcoeff_def, hderiv_eq, norm_div, Complex.norm_natCast] at htc
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hfac] at htc
  calc ‖iteratedDeriv k f z‖ ≤ B / (r / 2) ^ k * (k.factorial : ℝ) := htc
    _ = (k.factorial : ℝ) * B / (r / 2) ^ k := by ring

/-! Part 5: Characterization of `S V`, pullback preservation, and `OMA.solution` -/

lemma nat_lt_infty (m : ℕ) : ((m : ℕ) : WithTop ℕ∞) < ∞ :=
  WithTop.coe_lt_coe.2 (ENat.coe_lt_top m)

def S (V : Set ℂ) : Set (ℂ → ℝ) :=
  {f | ∃ F : ℂ → ℝ, ContDiff ℝ ∞ F ∧ EqOn F f V ∧ ∀ z ∉ V, ∀ n : ℕ, iteratedFDeriv ℝ n F z = 0}

lemma S_forward_decay {V : Set ℂ} (hV : IsOpen V) {R : ℝ} (hR : 0 < R)
    (hV_sub : V ⊆ ball (0 : ℂ) R) {p₀ : ℂ} (hp₀ : p₀ ∈ Vᶜ) (hp₀_le : ‖p₀‖ ≤ R)
    {f : ℂ → ℝ} (hf : f ∈ S V) (k N : ℕ) :
    ∃ C ≥ 0, ∀ w ∈ V, ‖iteratedFDeriv ℝ k f w‖ ≤ C * (infDist w Vᶜ) ^ N := by
  obtain ⟨F, hF_cd, hF_eq, hF_flat⟩ := hf
  have hVc : Vᶜ.Nonempty := ⟨p₀, hp₀⟩
  suffices h : ∀ M : ℕ, ∀ j : ℕ, ∃ C ≥ 0,
      ∀ w ∈ closedBall (0 : ℂ) (3 * R), ‖iteratedFDeriv ℝ j F w‖ ≤ C * (infDist w Vᶜ) ^ M by
    obtain ⟨C, hC0, hC⟩ := h N k
    refine ⟨C, hC0, fun w hw ↦ ?_⟩
    have heq_nhds : F =ᶠ[𝓝 w] f := Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV.mem_nhds hw, hF_eq⟩
    rw [← (Filter.EventuallyEq.iteratedFDeriv ℝ heq_nhds k).eq_of_nhds]
    exact hC w (by rw [mcb0]; linarith [mb0.mp (hV_sub hw)])
  intro M
  induction M with
  | zero =>
    intro j
    have hcont : Continuous (fun w ↦ ‖iteratedFDeriv ℝ j F w‖) :=
      (hF_cd.continuous_iteratedFDeriv (m := j) (nat_lt_infty j).le).norm
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (3 * R)).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun w hw ↦ ?_⟩
    have h1 := hC w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
    simp only [pow_zero, mul_one]
    exact h1.trans (le_max_left _ _)
  | succ M ih =>
    intro j
    obtain ⟨C, hC0, hC⟩ := ih (j + 1)
    refine ⟨C, hC0, fun w hw ↦ ?_⟩
    by_cases hwV : w ∈ V
    · obtain ⟨w₀, hw₀c, hdist_eq⟩ := hV.isClosed_compl.exists_infDist_eq_dist hVc w
      have hw_lt : ‖w‖ < R := mb0.mp (hV_sub hwV)
      have hdist_le : infDist w Vᶜ ≤ 2 * R := by
        calc infDist w Vᶜ ≤ dist w p₀ := infDist_le_dist_of_mem hp₀
          _ = ‖w - p₀‖ := dist_eq_norm w p₀
          _ ≤ ‖w‖ + ‖p₀‖ := norm_sub_le w p₀
          _ ≤ 2 * R := by linarith
      have hw₀_mem : w₀ ∈ closedBall (0 : ℂ) (3 * R) := by
        rw [mcb0]
        have h1 : ‖w₀‖ ≤ ‖w‖ + ‖w - w₀‖ := by
          have := norm_sub_le w (w - w₀); simpa using this
        rw [← dist_eq_norm, ← hdist_eq] at h1
        linarith
      have hseg_sub : segment ℝ w₀ w ⊆ closedBall (0 : ℂ) (3 * R) :=
        (convex_closedBall (0 : ℂ) (3 * R)).segment_subset hw₀_mem hw
      have hfderiv_bound : ∀ x ∈ segment ℝ w₀ w,
          ‖fderiv ℝ (iteratedFDeriv ℝ j F) x‖ ≤ C * (infDist w Vᶜ) ^ M := by
        intro x hx
        rw [norm_fderiv_iteratedFDeriv]
        have h1 := hC x (hseg_sub hx)
        have hinf_le : infDist x Vᶜ ≤ infDist w Vᶜ := by
          obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
          calc infDist (a • w₀ + b • w) Vᶜ ≤ dist (a • w₀ + b • w) w₀ := infDist_le_dist_of_mem hw₀c
            _ = ‖(a • w₀ + b • w) - w₀‖ := dist_eq_norm _ _
            _ = ‖b • (w - w₀)‖ := by
                congr 1
                have : a = 1 - b := by linarith
                rw [this, sub_smul, one_smul, smul_sub]; abel
            _ = |b| * ‖w - w₀‖ := norm_smul b (w - w₀)
            _ = b * dist w w₀ := by rw [abs_of_nonneg hb, dist_eq_norm]
            _ ≤ 1 * dist w w₀ := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
            _ = infDist w Vᶜ := by rw [one_mul, hdist_eq]
        exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ infDist_nonneg hinf_le M) hC0)
      have hdiff : ∀ x ∈ segment ℝ w₀ w,
          HasFDerivWithinAt (iteratedFDeriv ℝ j F) (fderiv ℝ (iteratedFDeriv ℝ j F) x) (segment ℝ w₀ w) x :=
        fun x _ ↦ (hF_cd.differentiable_iteratedFDeriv (m := j) (nat_lt_infty j) x).hasFDerivAt.hasFDerivWithinAt
      have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff hfderiv_bound
        (convex_segment w₀ w) (left_mem_segment ℝ w₀ w) (right_mem_segment ℝ w₀ w)
      rw [hF_flat w₀ hw₀c j, sub_zero] at hmvt
      rw [← dist_eq_norm, ← hdist_eq] at hmvt
      simpa [pow_succ, mul_assoc] using hmvt
    · rw [hF_flat w hwV j, norm_zero]
      exact mul_nonneg hC0 (pow_nonneg infDist_nonneg _)

lemma S_backward_of_decay {V : Set ℂ} (hV : IsOpen V) (hVc : Vᶜ.Nonempty)
    {h : ℂ → ℝ} (hh_cd : ContDiffOn ℝ ∞ h V)
    (hdecay : ∀ k : ℕ, ∃ C ≥ 0, ∀ w ∈ V, ‖iteratedFDeriv ℝ k h w‖ ≤ C * (infDist w Vᶜ) ^ 2) :
    h ∈ S V := by
  let F : ℂ → ℝ := Set.indicator V h
  have hF_eq : Set.EqOn F h V := Set.eqOn_indicator
  have hstep : ∀ n : ℕ,
      (∀ w ∈ V, iteratedFDeriv ℝ n F w = iteratedFDeriv ℝ n h w) ∧
      (∀ z ∉ V, iteratedFDeriv ℝ n F z = 0) ∧
      Continuous (iteratedFDeriv ℝ n F) ∧
      Differentiable ℝ (iteratedFDeriv ℝ n F) := by
    intro n
    induction n with
    | zero =>
      have h0_eq : ∀ w ∈ V, iteratedFDeriv ℝ 0 F w = iteratedFDeriv ℝ 0 h w := fun w hw ↦ by
        ext m; simp [iteratedFDeriv_zero_apply, F, Set.indicator_of_mem hw]
      have h0_zero : ∀ z ∉ V, iteratedFDeriv ℝ 0 F z = 0 := fun z hz ↦ by
        ext m; simp [iteratedFDeriv_zero_apply, F, Set.indicator_of_notMem hz]
      have h0_diff : Differentiable ℝ (iteratedFDeriv ℝ 0 F) := by
        intro x
        by_cases hxV : x ∈ V
        · have heq : iteratedFDeriv ℝ 0 F =ᶠ[𝓝 x] iteratedFDeriv ℝ 0 h :=
            Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV.mem_nhds hxV, h0_eq⟩
          have hh_diff : DifferentiableAt ℝ (iteratedFDeriv ℝ 0 h) x :=
            (hh_cd.contDiffAt (hV.mem_nhds hxV)).differentiableAt_iteratedFDeriv (m := 0) (nat_lt_infty 0)
          exact hh_diff.congr_of_eventuallyEq heq
        · refine HasFDerivAt.differentiableAt (f' := 0) ?_
          rw [hasFDerivAt_iff_isLittleO_nhds_zero]
          obtain ⟨C, hC0, hC⟩ := hdecay 0
          rw [Asymptotics.isLittleO_iff]
          intro c hc
          have hball : ball (0 : ℂ) (c / (C + 1)) ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mbs (by positivity))
          filter_upwards [hball] with δ hδ
          rw [h0_zero x hxV, sub_zero, ContinuousLinearMap.zero_apply, sub_zero]
          by_cases hmem : x + δ ∈ V
          · rw [h0_eq (x + δ) hmem]
            have hinf : infDist (x + δ) Vᶜ ≤ ‖δ‖ := by
              have := infDist_le_dist_of_mem (x := x + δ) (show x ∈ Vᶜ from hxV)
              simpa [dist_eq_norm] using this
            have h1 := hC (x + δ) hmem
            have hδ_lt : ‖δ‖ < c / (C + 1) := mb0.mp hδ
            have h2 : C * ‖δ‖ ≤ c := by
              have : (C + 1) * ‖δ‖ < c := (lt_div_iff₀ (by linarith)).mp hδ_lt |> fun h ↦ by linarith
              nlinarith [nnn δ]
            calc ‖iteratedFDeriv ℝ 0 h (x + δ)‖ ≤ C * (infDist (x + δ) Vᶜ) ^ 2 := h1
              _ ≤ C * ‖δ‖ ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ infDist_nonneg hinf 2) hC0
              _ = (C * ‖δ‖) * ‖δ‖ := by ring
              _ ≤ c * ‖δ‖ := mul_le_mul_of_nonneg_right h2 (nnn δ)
          · rw [h0_zero (x + δ) hmem, norm_zero]
            exact mul_nonneg hc.le (nnn δ)
      exact ⟨h0_eq, h0_zero, h0_diff.continuous, h0_diff⟩
    | succ n ih =>
      obtain ⟨hn_eq, hn_zero, _, hn_diff⟩ := ih
      have hderiv_V : ∀ w ∈ V, fderiv ℝ (iteratedFDeriv ℝ n F) w = fderiv ℝ (iteratedFDeriv ℝ n h) w :=
        fun w hw ↦ (Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV.mem_nhds hw, hn_eq⟩).fderiv_eq
      have hderiv_Vc : ∀ z ∉ V, fderiv ℝ (iteratedFDeriv ℝ n F) z = 0 := by
        intro z hz
        refine HasFDerivAt.fderiv ?_
        rw [hasFDerivAt_iff_isLittleO_nhds_zero]
        obtain ⟨C, hC0, hC⟩ := hdecay n
        rw [Asymptotics.isLittleO_iff]
        intro c hc
        have hball : ball (0 : ℂ) (c / (C + 1)) ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mbs (by positivity))
        filter_upwards [hball] with δ hδ
        rw [hn_zero z hz, sub_zero, ContinuousLinearMap.zero_apply, sub_zero]
        by_cases hmem : z + δ ∈ V
        · rw [hn_eq (z + δ) hmem]
          have hinf : infDist (z + δ) Vᶜ ≤ ‖δ‖ := by
            have := infDist_le_dist_of_mem (x := z + δ) (show z ∈ Vᶜ from hz)
            simpa [dist_eq_norm] using this
          have h1 := hC (z + δ) hmem
          have hδ_lt : ‖δ‖ < c / (C + 1) := mb0.mp hδ
          have h2 : C * ‖δ‖ ≤ c := by
            have : (C + 1) * ‖δ‖ < c := (lt_div_iff₀ (by linarith)).mp hδ_lt |> fun h ↦ by linarith
            nlinarith [nnn δ]
          calc ‖iteratedFDeriv ℝ n h (z + δ)‖ ≤ C * (infDist (z + δ) Vᶜ) ^ 2 := h1
            _ ≤ C * ‖δ‖ ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ infDist_nonneg hinf 2) hC0
            _ = (C * ‖δ‖) * ‖δ‖ := by ring
            _ ≤ c * ‖δ‖ := mul_le_mul_of_nonneg_right h2 (nnn δ)
        · rw [hn_zero (z + δ) hmem, norm_zero]
          exact mul_nonneg hc.le (nnn δ)
      have hsucc_eq : ∀ w ∈ V, iteratedFDeriv ℝ (n + 1) F w = iteratedFDeriv ℝ (n + 1) h w := fun w hw ↦ by
        rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left]
        simp only [Function.comp_apply, hderiv_V w hw]
      have hsucc_zero : ∀ z ∉ V, iteratedFDeriv ℝ (n + 1) F z = 0 := fun z hz ↦ by
        rw [iteratedFDeriv_succ_eq_comp_left]
        simp only [Function.comp_apply, hderiv_Vc z hz]
        exact LinearIsometryEquiv.map_zero _
      have hsucc_diff : Differentiable ℝ (iteratedFDeriv ℝ (n + 1) F) := by
        intro x
        by_cases hxV : x ∈ V
        · have heq : iteratedFDeriv ℝ (n + 1) F =ᶠ[𝓝 x] iteratedFDeriv ℝ (n + 1) h :=
            Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV.mem_nhds hxV, hsucc_eq⟩
          have hh_diff : DifferentiableAt ℝ (iteratedFDeriv ℝ (n + 1) h) x :=
            (hh_cd.contDiffAt (hV.mem_nhds hxV)).differentiableAt_iteratedFDeriv (m := n + 1) (nat_lt_infty (n + 1))
          exact hh_diff.congr_of_eventuallyEq heq
        · refine HasFDerivAt.differentiableAt (f' := 0) ?_
          rw [hasFDerivAt_iff_isLittleO_nhds_zero]
          obtain ⟨C, hC0, hC⟩ := hdecay (n + 1)
          rw [Asymptotics.isLittleO_iff]
          intro c hc
          have hball : ball (0 : ℂ) (c / (C + 1)) ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mbs (by positivity))
          filter_upwards [hball] with δ hδ
          rw [hsucc_zero x hxV, sub_zero, ContinuousLinearMap.zero_apply, sub_zero]
          by_cases hmem : x + δ ∈ V
          · rw [hsucc_eq (x + δ) hmem]
            have hinf : infDist (x + δ) Vᶜ ≤ ‖δ‖ := by
              have := infDist_le_dist_of_mem (x := x + δ) (show x ∈ Vᶜ from hxV)
              simpa [dist_eq_norm] using this
            have h1 := hC (x + δ) hmem
            have hδ_lt : ‖δ‖ < c / (C + 1) := mb0.mp hδ
            have h2 : C * ‖δ‖ ≤ c := by
              have : (C + 1) * ‖δ‖ < c := (lt_div_iff₀ (by linarith)).mp hδ_lt |> fun h ↦ by linarith
              nlinarith [nnn δ]
            calc ‖iteratedFDeriv ℝ (n + 1) h (x + δ)‖ ≤ C * (infDist (x + δ) Vᶜ) ^ 2 := h1
              _ ≤ C * ‖δ‖ ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ infDist_nonneg hinf 2) hC0
              _ = (C * ‖δ‖) * ‖δ‖ := by ring
              _ ≤ c * ‖δ‖ := mul_le_mul_of_nonneg_right h2 (nnn δ)
          · rw [hsucc_zero (x + δ) hmem, norm_zero]
            exact mul_nonneg hc.le (nnn δ)
      exact ⟨hsucc_eq, hsucc_zero, hsucc_diff.continuous, hsucc_diff⟩
  refine ⟨F, ?_, hF_eq, fun z hz n ↦ (hstep n).2.1 z hz⟩
  rw [contDiff_infty]
  intro n
  exact contDiff_of_differentiable_iteratedFDeriv (n := (n : ℕ∞)) fun m _ ↦ (hstep m).2.2.2

lemma pullback_mem_S {V W : Set ℂ} (hV : IsOpen V) (hW : IsOpen W)
    {RV RW : ℝ} (hRV : 0 < RV) (hRW : 0 < RW)
    (hV_sub : V ⊆ ball (0 : ℂ) RV) (hW_sub : W ⊆ ball (0 : ℂ) RW)
    {pV pW : ℂ} (hpV : pV ∈ Vᶜ) (hpV_le : ‖pV‖ ≤ RV) (hpW : pW ∈ Wᶜ) (hpW_le : ‖pW‖ ≤ RW)
    {ν : ℂ → ℂ} (hν_diff : DOn ν V) (hν_maps : MapsTo ν V W)
    {C₀ : ℝ} (hC₀ : 0 < C₀) {M₀ : ℕ}
    (hdist : ∀ x ∈ V, (infDist (ν x) Wᶜ) ^ M₀ ≤ C₀ * infDist x Vᶜ) :
    ∀ f ∈ S W, f ∘ ν ∈ S V := by
  intro f hf
  have hVc : Vᶜ.Nonempty := ⟨pV, hpV⟩
  have hWc : Wᶜ.Nonempty := ⟨pW, hpW⟩
  obtain ⟨F, hF_cd, hF_eq, _⟩ := id hf
  have hν_cd : ContDiffOn ℝ ∞ ν V := (DifferentiableOn.contDiffOn hν_diff hV).restrict_scalars ℝ
  have hf_cd : ContDiffOn ℝ ∞ f W := hF_cd.contDiffOn.congr fun w hw ↦ (hF_eq hw).symm
  have hcomp_cd : ContDiffOn ℝ ∞ (f ∘ ν) V := hf_cd.comp hν_cd hν_maps
  refine S_backward_of_decay hV hVc hcomp_cd fun k ↦ ?_
  -- Bound derivatives of f of order ≤ k by C_f * (infDist y Wᶜ)^(M₀ * (k + 2))
  let N : ℕ := M₀ * (k + 2)
  have hf_dec : ∀ i : ℕ, ∃ C ≥ 0, ∀ y ∈ W, ‖iteratedFDeriv ℝ i f y‖ ≤ C * (infDist y Wᶜ) ^ N :=
    fun i ↦ S_forward_decay hW hRW hW_sub hpW hpW_le hf i N
  choose Cf hCf0 hCf using hf_dec
  let C_f : ℝ := ∑ i ∈ Finset.range (k + 1), Cf i
  have hC_f0 : 0 ≤ C_f := Finset.sum_nonneg fun i _ ↦ hCf0 i
  -- Bound derivatives of ν of order 1 ≤ i ≤ k by (K_ν / infDist x Vᶜ)^i
  let K_ν : ℝ := max (2 * RV) (2 * (k.factorial : ℝ) * max RW 1)
  have hK_ν_pos : 0 < K_ν := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨(k.factorial : ℝ) * C_f * C₀ ^ (k + 2) * K_ν ^ k, by positivity, fun x hx ↦ ?_⟩
  set d : ℝ := infDist x Vᶜ
  have hd_pos : 0 < d := (hV.isClosed_compl.notMem_iff_infDist_pos hVc).mp (by simpa using hx)
  have hd_le : d ≤ 2 * RV := by
    calc d ≤ dist x pV := infDist_le_dist_of_mem hpV
      _ = ‖x - pV‖ := dist_eq_norm x pV
      _ ≤ ‖x‖ + ‖pV‖ := norm_sub_le x pV
      _ ≤ 2 * RV := by linarith [mb0.mp (hV_sub hx)]
  have hD_ge1 : 1 ≤ K_ν / d := (one_le_div hd_pos).mpr (hd_le.trans (le_max_left _ _))
  have hball_V : ball x d ⊆ V := fun y hy ↦ by
    by_contra hyc
    have := infDist_le_dist_of_mem (x := x) (show y ∈ Vᶜ from hyc)
    rw [mem_ball, dist_comm] at hy; linarith
  have hν_bound : ∀ y ∈ V, ‖ν y‖ ≤ max RW 1 := fun y hy ↦
    (mb0.mp (hW_sub (hν_maps hy))).le.trans (le_max_left _ _)
  have hD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDerivWithin ℝ i ν V x‖ ≤ (K_ν / d) ^ i := by
    intro i hi1 hik
    rw [iteratedFDerivWithin_of_isOpen i hV hx]
    have hcauchy := norm_iteratedFDeriv_real_cauchy hV hν_diff (by positivity) hν_bound hd_pos hball_V i
    have hfac_le : (i.factorial : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hik
    have hK_ge : 2 * (k.factorial : ℝ) * max RW 1 ≤ K_ν := le_max_right _ _
    have hpow_ge : (2 * (k.factorial : ℝ) * max RW 1 / d) ≤ (K_ν / d) ^ i := by
      calc 2 * (k.factorial : ℝ) * max RW 1 / d
          ≤ K_ν / d := div_le_div_of_nonneg_right hK_ge hd_pos.le
        _ = (K_ν / d) ^ 1 := (pow_one _).symm
        _ ≤ (K_ν / d) ^ i := pow_le_pow_right₀ hD_ge1 hi1
    have h2pow : (i.factorial : ℝ) * max RW 1 / (d / 2) ^ i ≤ (K_ν / d) ^ i := by
      have h1 : (i.factorial : ℝ) * max RW 1 / (d / 2) ^ i =
          (i.factorial : ℝ) * max RW 1 * (2 / d) ^ i := by
        rw [div_pow, div_div_eq_mul_div, div_pow]; ring
      rw [h1]
      have h2 : (i.factorial : ℝ) * max RW 1 * 2 ^ i ≤ K_ν ^ i := by
        have hbase : 2 * ((i.factorial : ℝ) * max RW 1) ≤ K_ν := by nlinarith [le_max_right RW 1]
        have hfac1 : 1 ≤ (i.factorial : ℝ) * max RW 1 := by
          have : (1 : ℝ) ≤ (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
          nlinarith [le_max_right RW 1]
        calc (i.factorial : ℝ) * max RW 1 * 2 ^ i
            ≤ ((i.factorial : ℝ) * max RW 1) ^ i * 2 ^ i := by
              gcongr; exact le_self_pow₀ hfac1 (by omega)
          _ = (2 * ((i.factorial : ℝ) * max RW 1)) ^ i := by rw [← mul_pow]; ring_nf
          _ ≤ K_ν ^ i := pow_le_pow_left₀ (by positivity) hbase i
      calc (i.factorial : ℝ) * max RW 1 * (2 / d) ^ i
          = (i.factorial : ℝ) * max RW 1 * 2 ^ i / d ^ i := by rw [div_pow]; ring
        _ ≤ K_ν ^ i / d ^ i := div_le_div_of_nonneg_right h2 (by positivity)
        _ = (K_ν / d) ^ i := (div_pow K_ν d i).symm
    exact hcauchy.trans h2pow
  have hC : ∀ i, i ≤ k → ‖iteratedFDerivWithin ℝ i f W (ν x)‖ ≤ C_f * (C₀ * d) ^ (k + 2) := by
    intro i hik
    rw [iteratedFDerivWithin_of_isOpen i hW (hν_maps hx)]
    have h1 := hCf i (ν x) (hν_maps hx)
    have hCi_le : Cf i ≤ C_f := Finset.single_le_sum (fun j _ ↦ hCf0 j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hik))
    have hpow_le : (infDist (ν x) Wᶜ) ^ N ≤ (C₀ * d) ^ (k + 2) := by
      dsimp only [N]
      rw [pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg infDist_nonneg _) (hdist x hx) (k + 2)
    calc ‖iteratedFDeriv ℝ i f (ν x)‖ ≤ Cf i * (infDist (ν x) Wᶜ) ^ N := h1
      _ ≤ C_f * (C₀ * d) ^ (k + 2) :=
          mul_le_mul hCi_le hpow_le (pow_nonneg infDist_nonneg _) hC_f0
  rw [← iteratedFDerivWithin_of_isOpen k hV hx]
  have hcomp_le := norm_iteratedFDerivWithin_comp_le hf_cd hν_cd (nat_lt_infty k).le
    hW.uniqueDiffOn hV.uniqueDiffOn hν_maps hx hC hD
  calc ‖iteratedFDerivWithin ℝ k (f ∘ ν) V x‖
      ≤ (k.factorial : ℝ) * (C_f * (C₀ * d) ^ (k + 2)) * (K_ν / d) ^ k := hcomp_le
    _ = (k.factorial : ℝ) * C_f * C₀ ^ (k + 2) * K_ν ^ k * d ^ 2 := by
        rw [mul_pow, div_pow, pow_add]
        have hdne : d ≠ 0 := hd_pos.ne'
        field_simp [hdne]
        ring

lemma old_main : ∃ ν μ : ℂ → ℂ,
    ContDiffOn ℝ ∞ ν D ∧ ContDiffOn ℝ ∞ μ U ∧ MapsTo ν D U ∧ MapsTo μ U D ∧
    (LeftInvOn μ ν D ∧ LeftInvOn ν μ U) ∧
    (∀ f ∈ S U, f ∘ ν ∈ S D) ∧ (∀ g ∈ S D, g ∘ μ ∈ S U) := by
  obtain ⟨ψ, F, hψ_diff, hψ_maps, _, hψ0, _, _, hF_diff, hF_maps, hF_inj, _, hF'0_re, _,
    hFψ, hψF⟩ := exists_riemann_map isOpen_U isConnected_U isConnected_U_compl U_compl_unbounded z0_mem_U
  have hF'0_ne : deriv F 0 ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hF'0_re; linarith
  have hD_open : IsOpen D := Metric.isOpen_ball
  have hD_sub : D ⊆ Metric.ball (0 : ℂ) 1 := Subset.rfl
  have h1Dc : (1 : ℂ) ∈ Dᶜ := by simp [D, Metric.mem_ball]
  have h0Uc : (0 : ℂ) ∈ Uᶜ := fun hU ↦
    connectedComponentIn_subset snowflakeCurveᶜ z0 hU
      (snowflakeCurve_eq_iUnion ▸ Set.mem_iUnion.mpr ⟨0, 0, zero_one_mem_kochCurve.1, by simp [sideMap]⟩)
  obtain ⟨CU, hCU_pos, hCU⟩ := riemann_map_dist_upper_bound hψ_diff hψ_maps hψ0
  have hF_dist : ∀ z ∈ D, (Metric.infDist (F z) Uᶜ) ^ 50 ≤ CU * Metric.infDist z Dᶜ := by
    intro z hz
    rw [infDist_D_compl hz]
    have h1 := hCU (F z) (hF_maps hz)
    rwa [hψF z hz] at h1
  have hψ_dist : ∀ w ∈ U, (Metric.infDist (ψ w) Dᶜ) ^ 13 ≤ (10 / ‖deriv F 0‖) * Metric.infDist w Uᶜ := by
    intro w hw
    have hψw : ψ w ∈ D := hψ_maps hw
    rw [infDist_D_compl hψw]
    have hlb := riemann_map_dist_lower_bound hF_diff hF_maps hF_inj hF'0_ne isConnected_U_compl.nonempty
      (ψ w) hψw
    rw [hFψ w hw] at hlb
    have hpos : 0 < ‖deriv F 0‖ := norm_pos_iff.mpr hF'0_ne
    calc (1 - ‖ψ w‖) ^ 13 = (10 / ‖deriv F 0‖) * ((‖deriv F 0‖ / 10) * (1 - ‖ψ w‖) ^ 13) := by
          field_simp [hpos.ne']
      _ ≤ (10 / ‖deriv F 0‖) * Metric.infDist w Uᶜ := by gcongr
  refine ⟨F, ψ, (DifferentiableOn.contDiffOn hF_diff hD_open).restrict_scalars ℝ,
    (DifferentiableOn.contDiffOn hψ_diff isOpen_U).restrict_scalars ℝ,
    hF_maps, hψ_maps, ⟨hψF, hFψ⟩, ?_, ?_⟩
  · exact pullback_mem_S hD_open isOpen_U (by norm_num) (by norm_num) hD_sub U_subset_ball
      h1Dc (by simp) h0Uc (by simp) hF_diff hF_maps hCU_pos hF_dist
  · exact pullback_mem_S isOpen_U hD_open (by norm_num) (by norm_num) U_subset_ball hD_sub
      h0Uc (by simp) h1Dc (by simp) hψ_diff hψ_maps (by positivity) hψ_dist

lemma koch_sub_of_self {K L : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty) (hL : IsCompact L)
    (hLne : L.Nonempty) (hKs : K ⊆ ⋃ i : Fin 4, kochMap i '' K)
    (hLs : ∀ i : Fin 4, kochMap i '' L ⊆ L) : K ⊆ L := by
  obtain ⟨x, hxK, hx⟩ := hK.exists_isMaxOn hKne (continuous_infDist_pt L).continuousOn
  obtain ⟨i, y, hyK, rfl⟩ := Set.mem_iUnion.mp (hKs hxK)
  obtain ⟨z, hzL, hz⟩ := hL.exists_infDist_eq_dist hLne y
  have h1 : infDist (kochMap i y) L ≤ infDist y L / 3 := by
    rw [hz, ← kochMap_dist i y z]
    exact infDist_le_dist_of_mem (hLs i ⟨z, hzL, rfl⟩)
  have h2 : infDist y L ≤ infDist (kochMap i y) L := hx hyK
  have h3 : infDist (kochMap i y) L ≤ 0 := by linarith
  intro w hw
  have h4 : infDist w L ≤ infDist (kochMap i y) L := hx hw
  have h5 : infDist w L = 0 := le_antisymm (h4.trans h3) infDist_nonneg
  exact (hL.isClosed.mem_iff_infDist_zero hLne).mpr h5

lemma conj_snowflake {K : Set ℂ} (hK : K = kochCurve) (c : ℂ) (hc : c = starRingEnd ℂ w6) :
    K ∪ (fun z ↦ 1 + (c - 1) * z) '' K ∪ (fun z ↦ c * (1 - z)) '' K
      = starRingEnd ℂ ⁻¹' snowflakeCurve := by
  have hsym : ∀ z ∈ kochCurve, 1 - starRingEnd ℂ z ∈ kochCurve := by
    have hsub : (fun z ↦ 1 - starRingEnd ℂ z) '' kochCurve ⊆ kochCurve := by
      refine koch_sub_of_self (isCompact_kochCurve.image (by fun_prop))
        ⟨_, 0, zero_one_mem_kochCurve.1, rfl⟩ isCompact_kochCurve
        ⟨0, zero_one_mem_kochCurve.1⟩ ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩
        rw [kochCurve_self_similar, Set.mem_iUnion] at hz
        obtain ⟨i, w, hw, rfl⟩ := hz
        rw [Set.mem_iUnion]
        have key : ∀ j : Fin 4, 1 - starRingEnd ℂ (kochMap i w) = kochMap j (1 - starRingEnd ℂ w) →
            ∃ j : Fin 4, 1 - starRingEnd ℂ (kochMap i w) ∈
              kochMap j '' ((fun z ↦ 1 - starRingEnd ℂ z) '' kochCurve) :=
          fun j hj ↦ ⟨j, _, ⟨w, hw, rfl⟩, hj.symm⟩
        have h3 : starRingEnd ℂ (3 : ℂ) = 3 := map_ofNat _ 3
        fin_cases i
        · refine key 3 ?_
          simp only [kochMap, Fin.zero_eta, map_div₀, h3]; ring
        · refine key 2 ?_
          simp only [kochMap, Fin.mk_one, map_add, map_mul, map_div₀, map_one, h3]
          rw [conj_w6]
          ring
        · refine key 1 ?_
          simp only [kochMap, Fin.reduceFinMk, map_add, map_mul, map_div₀, map_one, h3,
            Complex.conj_conj]
          rw [conj_w6]
          ring
        · refine key 0 ?_
          simp only [kochMap, Fin.reduceFinMk, map_add, map_div₀, map_ofNat]; ring
      · intro i
        conv_rhs => rw [kochCurve_self_similar]
        exact Set.subset_iUnion (fun j ↦ kochMap j '' kochCurve) i
    exact fun z hz ↦ hsub ⟨z, hz, rfl⟩
  have hinv : ∀ z : ℂ, 1 - starRingEnd ℂ (1 - starRingEnd ℂ z) = z := fun z ↦ by
    rw [map_sub, map_one, Complex.conj_conj]; ring
  have hsw : starRingEnd ℂ w6 = 1 - w6 := conj_w6
  subst hK hc
  ext u
  simp only [snowflakeCurve, Set.mem_preimage, Set.mem_union, Set.mem_image]
  constructor
  · rintro ((hu | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩)
    · refine Or.inr ⟨1 - starRingEnd ℂ u, hsym u hu, ?_⟩
      ring
    · refine Or.inl (Or.inr ⟨1 - starRingEnd ℂ z, hsym z hz, ?_⟩)
      simp only [map_add, map_mul, map_sub, map_one, Complex.conj_conj]
      ring
    · refine Or.inl (Or.inl ⟨1 - starRingEnd ℂ z, hsym z hz, ?_⟩)
      simp only [map_mul, map_sub, map_one, Complex.conj_conj]
  · rintro ((⟨z, hz, h⟩ | ⟨z, hz, h⟩) | ⟨z, hz, h⟩)
    · have hu : u = starRingEnd ℂ (w6 * z) := by rw [h, Complex.conj_conj]
      refine Or.inr ⟨1 - starRingEnd ℂ z, hsym z hz, ?_⟩
      rw [hu, map_mul]; ring
    · have hu : u = starRingEnd ℂ (w6 + (1 - w6) * z) := by rw [h, Complex.conj_conj]
      refine Or.inl (Or.inr ⟨1 - starRingEnd ℂ z, hsym z hz, ?_⟩)
      rw [hu, map_add, map_mul, map_sub, map_one, hsw]; ring
    · have hu : u = starRingEnd ℂ (1 - z) := by rw [h, Complex.conj_conj]
      refine Or.inl (Or.inl ?_)
      rw [hu, map_sub, map_one]; exact hsym z hz

lemma conj_flat {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (z : ℂ) (n : ℕ)
    (h : iteratedFDeriv ℝ n f (starRingEnd ℂ z) = 0) :
    iteratedFDeriv ℝ n (fun w ↦ f (starRingEnd ℂ w)) z = 0 := by
  have he : (fun w ↦ f (starRingEnd ℂ w)) = f ∘ (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
    funext w; simp
  have hz : (Complex.conjCLE : ℂ →L[ℝ] ℂ) z = starRingEnd ℂ z := by simp
  rw [he, ContinuousLinearMap.iteratedFDeriv_comp_right _ hf z (by exact_mod_cast le_top), hz, h]
  ext m; simp

lemma contDiff_conj : ContDiff ℝ ∞ (fun w : ℂ ↦ starRingEnd ℂ w) := by
  have : (fun w : ℂ ↦ starRingEnd ℂ w) = (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
    funext w; simp
  rw [this]; exact ContinuousLinearMap.contDiff _

end OMA.P_mo_292136

open OMA.P_mo_292136

theorem OMA.solution : type_of% @OMA.S_mo_292136.main := by
  intro K hKc hKne hK S hS V hV
  have hw : w6 = 1 / 2 + (Real.sqrt 3 : ℂ) / 2 * Complex.I := w6_eq
  have hcw : starRingEnd ℂ w6 = 1 / 2 - (Real.sqrt 3 : ℂ) / 2 * Complex.I := by
    rw [conj_w6, hw]; ring
  have hmaps : K = ⋃ i : Fin 4, kochMap i '' K := by
    have e0 : kochMap 0 = fun z : ℂ ↦ z / 3 := rfl
    have e1 : kochMap 1 = fun z : ℂ ↦ 1 / 3 + (1 / 2 + (Real.sqrt 3 : ℂ) / 2 * Complex.I) * z / 3 := by
      funext z; simp only [kochMap, hw]
    have e2 : kochMap 2 = fun z : ℂ ↦ 1 / 2 + (Real.sqrt 3 : ℂ) / 6 * Complex.I
          + (1 / 2 - (Real.sqrt 3 : ℂ) / 2 * Complex.I) * z / 3 := by
      funext z; simp only [kochMap, hcw]; rw [hw]; ring
    have e3 : kochMap 3 = fun z : ℂ ↦ 2 / 3 + z / 3 := rfl
    have hu : (⋃ i : Fin 4, kochMap i '' K)
        = kochMap 0 '' K ∪ kochMap 1 '' K ∪ kochMap 2 '' K ∪ kochMap 3 '' K := by
      ext z; simp only [Set.mem_iUnion, Set.mem_union]; exact ex_fin4
    rw [hu, e0, e1, e2, e3]
    exact hK
  have hKK : K = kochCurve := by
    refine Set.Subset.antisymm ?_ ?_
    · refine koch_sub_of_self hKc hKne isCompact_kochCurve ⟨0, zero_one_mem_kochCurve.1⟩
        hmaps.subset (fun i ↦ ?_)
      conv_rhs => rw [kochCurve_self_similar]
      exact Set.subset_iUnion (fun j ↦ kochMap j '' kochCurve) i
    · refine koch_sub_of_self isCompact_kochCurve ⟨0, zero_one_mem_kochCurve.1⟩ hKc hKne
        kochCurve_self_similar.subset (fun i ↦ ?_)
      conv_rhs => rw [hmaps]
      exact Set.subset_iUnion (fun j ↦ kochMap j '' K) i
  have hSS : S = starRingEnd ℂ ⁻¹' snowflakeCurve := by
    rw [hS]; exact conj_snowflake hKK _ hcw.symm
  have hcc : ∀ z : ℂ, starRingEnd ℂ (starRingEnd ℂ z) = z := fun z ↦ Complex.conj_conj z
  have hz0 : (1 / 2 - (Real.sqrt 3 : ℂ) / 6 * Complex.I) = Complex.conjCLE z0 := by
    rw [Complex.conjCLE_apply]
    apply Complex.ext
    · simp [z0_re]
    · simp [z0_im]
  have hVV : V = starRingEnd ℂ ⁻¹' OMA.P_mo_292136.U := by
    have himg : ∀ A : Set ℂ, Complex.conjCLE.toHomeomorph '' A = starRingEnd ℂ ⁻¹' A := by
      intro A
      ext z
      constructor
      · rintro ⟨a, ha, rfl⟩
        simpa using ha
      · intro hz
        exact ⟨starRingEnd ℂ z, hz, by simp⟩
    have hmem : z0 ∈ snowflakeCurveᶜ :=
      connectedComponentIn_subset snowflakeCurveᶜ z0 z0_mem_U
    have h := Complex.conjCLE.toHomeomorph.image_connectedComponentIn hmem
    rw [himg, himg, Set.preimage_compl, ← hSS] at h
    rw [hV, hz0]
    exact h.symm
  obtain ⟨ν, μ, hν, hμ, hνm, hμm, ⟨hl, hr⟩, hfwd, hbwd⟩ := old_main
  have hmemD : ∀ z : ℂ, z ∈ ball (0 : ℂ) 1 → starRingEnd ℂ z ∈ D := by
    intro z hz
    simpa [D] using hz
  have hmemV : ∀ z : ℂ, z ∈ V ↔ starRingEnd ℂ z ∈ OMA.P_mo_292136.U := by
    intro z; rw [hVV]; rfl
  refine ⟨fun z ↦ starRingEnd ℂ (ν (starRingEnd ℂ z)), fun z ↦ starRingEnd ℂ (μ (starRingEnd ℂ z)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_conj.comp_contDiffOn (hν.comp contDiff_conj.contDiffOn hmemD)
  · exact contDiff_conj.comp_contDiffOn
      (hμ.comp contDiff_conj.contDiffOn (fun z hz ↦ (hmemV z).mp hz))
  · intro z hz
    rw [hmemV, hcc]
    exact hνm (hmemD z hz)
  · intro z hz
    have h := hμm ((hmemV z).mp hz)
    simpa [D] using h
  · intro z hz
    simp only [hcc]
    rw [hl (hmemD z hz), hcc]
  · intro z hz
    simp only [hcc]
    rw [hr ((hmemV z).mp hz), hcc]
  · intro F hF hflat
    have hF' : ContDiff ℝ ∞ (fun w ↦ F (starRingEnd ℂ w)) := hF.comp contDiff_conj
    have hmemS : (fun w ↦ F (starRingEnd ℂ w)) ∈ OMA.P_mo_292136.S OMA.P_mo_292136.U := by
      refine ⟨_, hF', fun _ _ ↦ rfl, fun z hz n ↦ conj_flat hF z n (hflat _ ?_ n)⟩
      rw [hmemV, hcc]; exact hz
    obtain ⟨G, hG, hGeq, hGflat⟩ := hfwd _ hmemS
    refine ⟨fun w ↦ G (starRingEnd ℂ w), hG.comp contDiff_conj, fun z hz n ↦ ?_, fun z hz ↦ ?_⟩
    · refine conj_flat hG z n (hGflat _ (fun h ↦ hz ?_) n)
      simpa [D] using h
    · exact hGeq (hmemD z hz)
  · intro G hG hflat
    have hG' : ContDiff ℝ ∞ (fun w ↦ G (starRingEnd ℂ w)) := hG.comp contDiff_conj
    have hmemS : (fun w ↦ G (starRingEnd ℂ w)) ∈ OMA.P_mo_292136.S D := by
      refine ⟨_, hG', fun _ _ ↦ rfl, fun z hz n ↦ conj_flat hG z n (hflat _ (fun h ↦ hz ?_) n)⟩
      have := hmemD _ h
      rwa [hcc] at this
    obtain ⟨F, hF, hFeq, hFflat⟩ := hbwd _ hmemS
    refine ⟨fun w ↦ F (starRingEnd ℂ w), hF.comp contDiff_conj, fun z hz n ↦ ?_, fun z hz ↦ ?_⟩
    · exact conj_flat hF z n (hFflat _ (fun h ↦ hz ((hmemV z).mpr h)) n)
    · exact hFeq ((hmemV z).mp hz)
