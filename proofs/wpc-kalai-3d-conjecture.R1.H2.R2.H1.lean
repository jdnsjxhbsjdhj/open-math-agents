import OMAReductions.R_wpc_kalai_3d_conjecture_R1_H2_R2
import Mathlib

namespace OMA.KalaiH1

open Module

/-- `x` has the sign of `y` and vanishes where `y` vanishes. -/
def SS (x y : ℝ) : Prop := 0 ≤ x * y ∧ (y = 0 → x = 0)

lemma SS_self (y : ℝ) : SS y y := ⟨mul_self_nonneg y, id⟩

lemma SS_zero (y : ℝ) : SS 0 y := ⟨by simp, fun _ => rfl⟩

lemma SS_add {a b y : ℝ} (ha : SS a y) (hb : SS b y) : SS (a + b) y :=
  ⟨by rw [add_mul]; exact add_nonneg ha.1 hb.1, fun h => by rw [ha.2 h, hb.2 h, add_zero]⟩

lemma SS_trans {x y z : ℝ} (hxy : SS x y) (hyz : SS y z) : SS x z := by
  refine ⟨?_, fun hz => hxy.2 (hyz.2 hz)⟩
  by_cases hy : y = 0
  · rw [hxy.2 hy, zero_mul]
  have hpos : 0 < y * y := mul_self_pos.mpr hy
  have h2 : 0 ≤ (x * z) * (y * y) := by
    have : (x * z) * (y * y) = (x * y) * (y * z) := by ring
    rw [this]; exact mul_nonneg hxy.1 hyz.1
  nlinarith

lemma sum_abs_of_SS {ι : Type*} (s : Finset ι) (x : ι → ℝ) (y : ℝ)
    (hs : ∀ j ∈ s, SS (x j) y) (hsum : ∑ j ∈ s, x j = y) : ∑ j ∈ s, |x j| = |y| := by
  rcases lt_trichotomy y 0 with hy | hy | hy
  · have : ∀ j ∈ s, |x j| = -x j := fun j hj => abs_of_nonpos (by
      have := (hs j hj).1; nlinarith)
    rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib, hsum, abs_of_neg hy]
  · have : ∀ j ∈ s, x j = 0 := fun j hj => (hs j hj).2 hy
    rw [hy, abs_zero]; exact Finset.sum_eq_zero (fun j hj => by rw [this j hj, abs_zero])
  · have : ∀ j ∈ s, |x j| = x j := fun j hj => abs_of_nonneg (by
      have := (hs j hj).1; nlinarith)
    rw [Finset.sum_congr rfl this, hsum, abs_of_pos hy]

/-- Subtract the largest multiple of `b` that keeps the signs of `a`. -/
lemma exists_cancel {I : Type*} [Fintype I] (a b : I → ℝ) (hab : ∀ i, a i = 0 → b i = 0)
    (hb : ∃ i, b i ≠ 0) :
    ∃ s : ℝ, ∃ i1, b i1 ≠ 0 ∧ a i1 - s * b i1 = 0 ∧ ∀ i, SS (a i - s * b i) (a i) := by
  classical
  obtain ⟨j, hj⟩ := hb
  have hne : (Finset.univ.filter fun i => b i ≠ 0).Nonempty := ⟨j, by simp [hj]⟩
  obtain ⟨i1, hi1, hmin⟩ := Finset.exists_min_image _ (fun i => |a i / b i|) hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1
  refine ⟨a i1 / b i1, i1, hi1, by rw [div_mul_cancel₀ _ hi1, sub_self], fun i => ?_⟩
  by_cases hbi : b i = 0
  · rw [hbi, mul_zero, sub_zero]; exact SS_self _
  have hai : a i ≠ 0 := fun h => hbi (hab i h)
  refine ⟨?_, fun h => absurd h hai⟩
  have hle : |a i1 / b i1| ≤ |a i / b i| := hmin i (by simp [hbi])
  have hb' : 0 < |b i| := abs_pos.mpr hbi
  have h1 : |a i1 / b i1 * b i * a i| ≤ a i * a i := by
    rw [abs_mul, abs_mul]
    calc |a i1 / b i1| * |b i| * |a i| ≤ |a i / b i| * |b i| * |a i| := by gcongr
      _ = a i * a i := by
        rw [abs_div, div_mul_cancel₀ _ hb'.ne', ← abs_mul, abs_mul_self]
  have : (a i - a i1 / b i1 * b i) * a i = a i * a i - a i1 / b i1 * b i * a i := by ring
  rw [this]
  linarith [le_abs_self (a i1 / b i1 * b i * a i)]

lemma mem_coann_span {E ι : Type*} [AddCommGroup E] [Module ℝ E] (ℓ : ι → Module.Dual ℝ E)
    (T : Set ι) (x : E) :
    x ∈ (Submodule.span ℝ (ℓ '' T)).dualCoannihilator ↔ ∀ i ∈ T, ℓ i x = 0 := by
  rw [Submodule.mem_dualCoannihilator]
  constructor
  · intro h i hi; exact h _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · intro h φ hφ
    have hle : Submodule.span ℝ (ℓ '' T) ≤ LinearMap.ker (Module.Dual.eval ℝ E x) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      simp [h i hi]
    simpa using hle hφ

/-- From a family of functionals whose common kernel is a line, pick `dim - 1` of them with
the same span. -/
lemma pick_rows {E ι : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (ℓ : ι → Module.Dual ℝ E) (Z : Finset ι)
    (h1 : finrank ℝ (Submodule.span ℝ (ℓ '' (Z : Set ι))).dualCoannihilator = 1) :
    ∃ S : Finset ι, S ⊆ Z ∧ S.card = finrank ℝ E - 1 ∧
      Submodule.span ℝ (ℓ '' (S : Set ι)) = Submodule.span ℝ (ℓ '' (Z : Set ι)) := by
  classical
  have hW := Subspace.finrank_add_finrank_dualCoannihilator_eq
    (Submodule.span ℝ (ℓ '' (Z : Set ι)))
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent ℝ (ℓ '' (Z : Set ι))
  have hbfin : b.Finite := ((Z.finite_toSet).image ℓ).subset hbs
  let _ : Fintype b := hbfin.fintype
  have hcard : finrank ℝ (Submodule.span ℝ b) = b.toFinset.card := finrank_span_set_eq_card hli
  rw [hspan] at hcard
  have hpick : ∀ φ : b, ∃ i, i ∈ Z ∧ ℓ i = φ := fun φ => by
    obtain ⟨i, hi, he⟩ := hbs φ.2; exact ⟨i, hi, he⟩
  choose pick hpZ hpl using hpick
  have hinj : Function.Injective pick := fun φ ψ h =>
    Subtype.ext (by rw [← hpl φ, ← hpl ψ, h])
  refine ⟨Finset.univ.image pick, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨φ, -, rfl⟩ := Finset.mem_image.mp hi
    exact hpZ φ
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ← Set.toFinset_card]
    omega
  · have : ℓ '' ((Finset.univ.image pick : Finset ι) : Set ι) = b := by
      ext φ; constructor
      · rintro ⟨i, hi, rfl⟩
        obtain ⟨ψ, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hi)
        rw [hpl ψ]; exact ψ.2
      · intro hφ
        exact ⟨pick ⟨φ, hφ⟩, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
          hpl _⟩
    rw [this, hspan]

section Abstract

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι] [DecidableEq ι]

/-- Common kernel of the functionals indexed by `S`. -/
def Kf (ℓ : ι → Module.Dual ℝ E) (S : Finset ι) : Submodule ℝ E :=
  (Submodule.span ℝ (ℓ '' (S : Set ι))).dualCoannihilator

omit [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] in
lemma mem_Kf (ℓ : ι → Module.Dual ℝ E) (S : Finset ι) (x : E) :
    x ∈ Kf ℓ S ↔ ∀ i ∈ S, ℓ i x = 0 := by
  rw [Kf, mem_coann_span]; exact Iff.rfl

/-- Index sets of size `dim - 1` whose common kernel is a line. -/
noncomputable def Idx (ℓ : ι → Module.Dual ℝ E) : Finset (Finset ι) :=
  (Finset.univ.powersetCard (finrank ℝ E - 1)).filter (fun S => finrank ℝ (Kf ℓ S) = 1)

/-- A nonzero generator of the line `Kf ℓ S`. -/
noncomputable def gen (ℓ : ι → Module.Dual ℝ E) (S : Finset ι) : E := by
  classical
  exact if h : ∃ x ∈ Kf ℓ S, x ≠ 0 then h.choose else 0

lemma gen_spec (ℓ : ι → Module.Dual ℝ E) (S : Finset ι) (hS : S ∈ Idx ℓ) :
    gen ℓ S ∈ Kf ℓ S ∧ gen ℓ S ≠ 0 := by
  classical
  have h1 : finrank ℝ (Kf ℓ S) = 1 := (Finset.mem_filter.mp hS).2
  have hpos : 0 < finrank ℝ (Kf ℓ S) := by omega
  have hex : ∃ x ∈ Kf ℓ S, x ≠ 0 := by
    obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    exact ⟨x, x.2, fun h => hx (Subtype.ext h)⟩
  unfold gen
  rw [dif_pos hex]
  exact hex.choose_spec

lemma card_Idx (ℓ : ι → Module.Dual ℝ E) :
    (Idx ℓ).card ≤ (Fintype.card ι).choose (finrank ℝ E - 1) := by
  calc (Idx ℓ).card ≤ (Finset.univ.powersetCard (finrank ℝ E - 1) : Finset (Finset ι)).card :=
        Finset.card_filter_le _ _
    _ = _ := by rw [Finset.card_powersetCard, Finset.card_univ]

/-- An elementary vector is a nonzero multiple of some generator. -/
lemma key_abs (ℓ : ι → Module.Dual ℝ E) (h : E) (h0 : h ≠ 0)
    (hel : ∀ x : E, (∀ i, ℓ i h = 0 → ℓ i x = 0) → ∃ μ : ℝ, x = μ • h) :
    ∃ S ∈ Idx ℓ, ∃ μ : ℝ, μ ≠ 0 ∧ gen ℓ S = μ • h := by
  classical
  let Z : Finset ι := Finset.univ.filter fun i => ℓ i h = 0
  have hhZ : h ∈ Kf ℓ Z := (mem_Kf ℓ Z h).mpr (fun i hi => (Finset.mem_filter.mp hi).2)
  have hZ1 : finrank ℝ (Kf ℓ Z) = 1 := by
    have hv : (⟨h, hhZ⟩ : Kf ℓ Z) ≠ 0 := fun he => h0 (congrArg Subtype.val he)
    refine (finrank_eq_one_iff_of_nonzero' _ hv).mpr ?_
    intro w
    have hw := (mem_Kf ℓ Z w.1).mp w.2
    obtain ⟨μ, hμ⟩ := hel w.1 (fun i hi => hw i (by simp [Z, hi]))
    exact ⟨μ, Subtype.ext hμ.symm⟩
  obtain ⟨S, -, hScard, hspan⟩ := pick_rows ℓ Z hZ1
  have hKS : Kf ℓ S = Kf ℓ Z := by unfold Kf; rw [hspan]
  have hSI : S ∈ Idx ℓ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩, ?_⟩
    rw [hKS]; exact hZ1
  obtain ⟨hgK, hg0⟩ := gen_spec ℓ S hSI
  rw [hKS] at hgK
  have hgv := (mem_Kf ℓ Z _).mp hgK
  obtain ⟨μ, hμ⟩ := hel _ (fun i hi => hgv i (by simp [Z, hi]))
  refine ⟨S, hSI, μ, ?_, hμ⟩
  rintro rfl
  exact hg0 (by rw [hμ, zero_smul])

end Abstract

variable {I : Type} [DecidableEq I]

/-- Coordinate `i` of a functional on `I → ℝ`. -/
def co (f : Module.Dual ℝ (I → ℝ)) (i : I) : ℝ := f (Pi.single i 1)

lemma co_sub (f g : Module.Dual ℝ (I → ℝ)) (i : I) : co (f - g) i = co f i - co g i := by
  simp [co]

lemma co_smul (s : ℝ) (f : Module.Dual ℝ (I → ℝ)) (i : I) : co (s • f) i = s * co f i := by
  simp [co]

lemma co_sum {ι : Type*} (t : Finset ι) (c : ι → ℝ) (g : ι → Module.Dual ℝ (I → ℝ)) (i : I) :
    co (∑ j ∈ t, c j • g j) i = ∑ j ∈ t, c j * co (g j) i := by
  simp [co, LinearMap.sum_apply]

lemma eq_zero_of_co [Fintype I] {f : Module.Dual ℝ (I → ℝ)} (h : ∀ i, co f i = 0) : f = 0 := by
  apply LinearMap.pi_ext
  intro i x
  have hx : (Pi.single i x : I → ℝ) = x • Pi.single i (1 : ℝ) := by
    ext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [hx, map_smul, LinearMap.zero_apply]
  have := h i
  simp only [co] at this
  rw [this, smul_zero]

/-- Coordinate functionals restricted to `M`. -/
def ell (M : Submodule ℝ (Module.Dual ℝ (I → ℝ))) (i : I) : Module.Dual ℝ M where
  toFun x := (x : Module.Dual ℝ (I → ℝ)) (Pi.single i 1)
  map_add' x y := by simp
  map_smul' c x := by simp

lemma ell_apply (M : Submodule ℝ (Module.Dual ℝ (I → ℝ))) (i : I) (x : M) :
    ell M i x = co (x : Module.Dual ℝ (I → ℝ)) i := rfl

/-- The support of a functional, as the set of nonzero coordinates. -/
noncomputable def supp [Fintype I] (f : Module.Dual ℝ (I → ℝ)) : Finset I := Finset.univ.filter fun i => co f i ≠ 0

lemma mem_supp [Fintype I] {f : Module.Dual ℝ (I → ℝ)} {i : I} : i ∈ supp f ↔ co f i ≠ 0 := by
  simp [supp]

theorem main_thm [Fintype I] (M : Submodule ℝ (Module.Dual ℝ (I → ℝ))) :
    ∃ C : Finset (Module.Dual ℝ (I → ℝ)), (∀ g ∈ C, g ∈ M) ∧
      C.card ≤ (Fintype.card I).choose (finrank ℝ M - 1) ∧
      ∀ f ∈ M, ∃ c : C → ℝ, f = ∑ g : C, c g • g.val ∧
        ∀ i, |f (Pi.single i 1)| = ∑ g : C, |c g| * |g.val (Pi.single i 1)| := by
  classical
  let C : Finset (Module.Dual ℝ (I → ℝ)) :=
    (Idx (E := M) (ell M)).image (fun S => ((gen (E := M) (ell M) S : M) : Module.Dual ℝ (I → ℝ)))
  have key : ∀ h ∈ M, h ≠ 0 →
      (∀ x ∈ M, (∀ i, co h i = 0 → co x i = 0) → ∃ μ : ℝ, x = μ • h) →
      ∃ g ∈ C, ∃ μ : ℝ, μ ≠ 0 ∧ g = μ • h := by
    intro h hM h0 hel
    have h0' : (⟨h, hM⟩ : M) ≠ 0 := fun he => h0 (congrArg Subtype.val he)
    obtain ⟨S, hS, μ, hμ0, hμ⟩ := key_abs (E := M) (ell M) ⟨h, hM⟩ h0' (fun x hx => by
      obtain ⟨μ, hμ⟩ := hel x.1 x.2 hx
      exact ⟨μ, Subtype.ext hμ⟩)
    exact ⟨_, Finset.mem_image_of_mem _ hS, μ, hμ0, congrArg Subtype.val hμ⟩
  -- conformal decomposition by induction on the support size
  have dec : ∀ n, ∀ f ∈ M, (supp f).card ≤ n →
      ∃ c : C → ℝ, f = ∑ g : C, c g • g.val ∧ ∀ g : C, ∀ i, SS (c g * co g.val i) (co f i) := by
    intro n
    induction n with
    | zero =>
      intro f hf hcard
      have hf0 : f = 0 := eq_zero_of_co (fun i => by
        by_contra hne
        have : i ∈ supp f := mem_supp.mpr hne
        rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)] at this
        simp at this)
      refine ⟨0, by simp [hf0], fun g i => by simp only [Pi.zero_apply, zero_mul]; exact SS_zero _⟩
    | succ n ih =>
      intro f hf hcard
      by_cases hfz : ∀ i, co f i = 0
      · have hf0 : f = 0 := eq_zero_of_co hfz
        refine ⟨0, by simp [hf0], fun g i => by simp only [Pi.zero_apply, zero_mul]; exact SS_zero _⟩
      push Not at hfz
      have hf0 : f ≠ 0 := by
        obtain ⟨i, hi⟩ := hfz
        rintro rfl; exact hi (by simp [co])
      -- a nonzero conformal vector of minimal support
      have hP : ∃ k, ∃ h ∈ M, h ≠ 0 ∧ (∀ i, SS (co h i) (co f i)) ∧ (supp h).card = k :=
        ⟨_, f, hf, hf0, fun i => SS_self _, rfl⟩
      obtain ⟨h, hM, h0, hconf, hk⟩ := Nat.find_spec hP
      have hmin : ∀ h' ∈ M, h' ≠ 0 → (∀ i, SS (co h' i) (co f i)) →
          Nat.find hP ≤ (supp h').card := fun h' hM' h0' hc' =>
        Nat.find_min' hP ⟨h', hM', h0', hc', rfl⟩
      have hex0 : ∃ i0, co h i0 ≠ 0 := by
        by_contra hn; push Not at hn; exact h0 (eq_zero_of_co hn)
      obtain ⟨i0, hi0⟩ := hex0
      -- `h` is elementary
      have hel : ∀ x ∈ M, (∀ i, co h i = 0 → co x i = 0) → ∃ μ : ℝ, x = μ • h := by
        intro x hx hxh
        set y := x - (co x i0 / co h i0) • h with hy
        have hyM : y ∈ M := M.sub_mem hx (M.smul_mem _ hM)
        have hyc : ∀ i, co y i = co x i - co x i0 / co h i0 * co h i := fun i => by
          rw [hy, co_sub, co_smul]
        by_cases hy0 : ∀ i, co y i = 0
        · refine ⟨co x i0 / co h i0, ?_⟩
          have := eq_zero_of_co hy0
          rw [hy, sub_eq_zero] at this
          exact this
        exfalso
        push Not at hy0
        have hab : ∀ i, co h i = 0 → co y i = 0 := fun i hi => by
          rw [hyc, hxh i hi, hi, mul_zero, sub_zero]
        obtain ⟨s, i1, hyi1, hcan, hSS⟩ := exists_cancel (co h) (co y) hab hy0
        set h2 := h - s • y with hh2
        have hc2 : ∀ i, co h2 i = co h i - s * co y i := fun i => by
          rw [hh2, co_sub, co_smul]
        have h2M : h2 ∈ M := M.sub_mem hM (M.smul_mem _ hyM)
        have hyi0 : co y i0 = 0 := by rw [hyc, div_mul_cancel₀ _ hi0, sub_self]
        have h20 : h2 ≠ 0 := by
          intro he
          have := hc2 i0
          rw [he, hyi0, mul_zero, sub_zero] at this
          exact hi0 (by rw [← this]; simp [co])
        have hconf2 : ∀ i, SS (co h2 i) (co f i) := fun i => by
          rw [hc2]; exact SS_trans (hSS i) (hconf i)
        have hlt : (supp h2).card < (supp h).card := by
          apply Finset.card_lt_card
          refine ⟨fun i hi => ?_, fun hsub => ?_⟩
          · rw [mem_supp] at hi ⊢
            intro hz; apply hi; rw [hc2]; exact (hSS i).2 hz
          · have hi1 : i1 ∈ supp h := mem_supp.mpr (fun hz => hyi1 (hab i1 hz))
            have := mem_supp.mp (hsub hi1)
            rw [hc2] at this
            exact this hcan
        have := hmin h2 h2M h20 hconf2
        omega
      obtain ⟨g, hgC, μ, hμ0, hgμ⟩ := key h hM h0 hel
      -- subtract the right multiple of `h` from `f`
      have habf : ∀ i, co f i = 0 → co h i = 0 := fun i hi => (hconf i).2 hi
      obtain ⟨s, i1, hhi1, hcan, hSS⟩ := exists_cancel (co f) (co h) habf ⟨i0, hi0⟩
      have hs : 0 ≤ s := by
        have hfi1 : co f i1 = s * co h i1 := by linarith
        have h1 := (hconf i1).1
        rw [hfi1] at h1
        have hpos : 0 < co h i1 * co h i1 := mul_self_pos.mpr hhi1
        nlinarith
      have hterm : ∀ i, SS (s * co h i) (co f i) := fun i =>
        ⟨by have := (hconf i).1; rw [mul_assoc]; exact mul_nonneg hs this,
         fun hz => by rw [habf i hz, mul_zero]⟩
      set f' := f - s • h with hf'
      have hcf' : ∀ i, co f' i = co f i - s * co h i := fun i => by rw [hf', co_sub, co_smul]
      have hf'M : f' ∈ M := M.sub_mem hf (M.smul_mem _ hM)
      have hlt : (supp f').card < (supp f).card := by
        apply Finset.card_lt_card
        refine ⟨fun i hi => ?_, fun hsub => ?_⟩
        · rw [mem_supp] at hi ⊢
          intro hz; apply hi; rw [hcf']; exact (hSS i).2 hz
        · have hi1 : i1 ∈ supp f := mem_supp.mpr (fun hz => hhi1 (habf i1 hz))
          have := mem_supp.mp (hsub hi1)
          rw [hcf'] at this
          exact this hcan
      obtain ⟨c', hrep, hSS'⟩ := ih f' hf'M (by omega)
      let g0 : C := ⟨g, hgC⟩
      refine ⟨fun g' => c' g' + if g' = g0 then s / μ else 0, ?_, ?_⟩
      · have hsh : (s / μ) • g = s • h := by
          rw [hgμ, smul_smul, div_mul_cancel₀ _ hμ0]
        have : f = f' + s • h := by rw [hf']; abel
        rw [this, hrep]
        simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [hsh]
      · intro g' i
        have hf'f : SS (co f' i) (co f i) := by rw [hcf']; exact hSS i
        by_cases hg' : g' = g0
        · subst hg'
          simp only [if_true]
          have hgi : co g i = μ * co h i := by rw [hgμ, co_smul]
          have : (c' g0 + s / μ) * co (g0 : Module.Dual ℝ (I → ℝ)) i
              = c' g0 * co (g0 : Module.Dual ℝ (I → ℝ)) i + s * co h i := by
            show (c' g0 + s / μ) * co g i = c' g0 * co g i + s * co h i
            rw [hgi]; field_simp
          rw [this]
          exact SS_add (SS_trans (hSS' g0 i) hf'f) (hterm i)
        · simp only [hg', if_false, add_zero]
          exact SS_trans (hSS' g' i) hf'f
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨S, -, rfl⟩ := Finset.mem_image.mp hg
    exact SetLike.coe_mem _
  · have e : @Module.finrank ℝ M _ (AddCommGroup.toAddCommMonoid) _ = Module.finrank ℝ M := rfl
    have h2 := card_Idx (E := M) (ell M)
    calc C.card ≤ (Idx (E := M) (ell M)).card := Finset.card_image_le
      _ ≤ _ := h2
      _ = _ := by rw [e]
  · intro f hf
    obtain ⟨c, hrep, hSS⟩ := dec _ f hf le_rfl
    refine ⟨c, hrep, fun i => ?_⟩
    have hsum : ∑ g : C, c g * co g.val i = co f i := by
      conv_rhs => rw [hrep]
      rw [co_sum]
    have := sum_abs_of_SS Finset.univ (fun g : C => c g * co g.val i) (co f i)
      (fun g _ => hSS g i) hsum
    simp only [co, abs_mul] at this
    exact this.symm

end OMA.KalaiH1

theorem OMA.solution : OMA.R_wpc_kalai_3d_conjecture_R1_H2_R2.H1 := by
  intro I _ _ M _
  exact OMA.KalaiH1.main_thm M
