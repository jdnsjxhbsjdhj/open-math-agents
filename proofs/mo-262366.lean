import OMAStatements.S_mo_262366
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open OMA.S_mo_262366 MeasureTheory ProbabilityTheory Filter
namespace Certify
variable {X : Type} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
  {K : Kernel X X} [IsMarkovKernel K] {m : ℕ} {f : X → ℝ}
lemma integr (hf : Test f) (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ := by
  refine Integrable.of_bound hf.1.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hf.2 x).1]
  exact (hf.2 x).2

lemma inRange {l u : ℝ} (hf : Test f) (hb : ∀ x, f x ∈ Set.Icc l u)
    (μ : Measure X) [IsProbabilityMeasure μ] : (∫ x, f x ∂μ) ∈ Set.Icc l u := by
  have a := integral_mono (integrable_const l) (integr hf μ) (fun x => (hb x).1)
  have b := integral_mono (integr hf μ) (integrable_const u) (fun x => (hb x).2)
  simpa using And.intro a b

lemma keep (K : Kernel X X) [IsMarkovKernel K] (hf : Test f) : Test (T K f) :=
  ⟨hf.1.stronglyMeasurable.integral_kernel.measurable,
    fun x => inRange hf hf.2 (K x)⟩

lemma keepN (K : Kernel X X) [IsMarkovKernel K] (hf : Test f) (n : ℕ) : Test ((T K)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact keep K ih

variable (μ : Fin m → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (r : Row m) (w : Fin m → Row m) (mode : X → Fin m)

omit [∀ i, IsProbabilityMeasure (μ i)] in
lemma accounting (b : Row m) (a : ℝ) (s : Fin m) (g : X → ℝ) :
    a * avg μ (w s) g + (∑ i, b i * (r i * (∫ y, g y ∂μ i) + avg μ (w i) g)) =
    avg μ (fun j => a * w s j + b j * r j + ∑ i, b i * w i j) g := by
  unfold avg
  simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm (f := fun i j => b i * (w i j * (∫ y, g y ∂μ j)))]
  ring

lemma regional (hm : ∀ i, ∀ᵐ x ∂μ i, mode x = i)
    (step : ∀ f, Test f → ∀ x, r (mode x) * f x + avg μ (w (mode x)) f ≤ T K f x)
    (hf : Test f) (i : Fin m) :
    r i * (∫ y, f y ∂μ i) + avg μ (w i) f ≤ ∫ y, T K f y ∂μ i := by
  have cl := (integr hf (μ i)).const_mul (r i)
  have bound : (∫ y, r i * f y + avg μ (w i) f ∂μ i) ≤ ∫ y, T K f y ∂μ i := by
    refine integral_mono_ae (cl.add (integrable_const _)) (integr (keep K hf) _) ?_
    filter_upwards [hm i] with y hy
    simpa [hy] using step f hf y
  rw [integral_add cl (integrable_const _),integral_const_mul] at bound
  simpa using bound


lemma dominate (hm : ∀ i, ∀ᵐ x ∂μ i, mode x = i)
    (hr : ∀ i, 0 ≤ r i) (hw : ∀ i j, 0 ≤ w i j)
    (step : ∀ f, Test f → ∀ x, r (mode x) * f x + avg μ (w (mode x)) f ≤ T K f x)
    (x : X) (n : ℕ) (hf : Test f) :
    r (mode x)^n * f x + avg μ (flow r w (mode x) n) f ≤ (T K)^[n] f x := by
  let s := mode x
  have pos (t : ℕ) (j : Fin m) : 0 ≤ flow r w s t j := by
    induction t generalizing j with
    | zero => exact le_rfl
    | succ t ih =>
      rw [flow]
      exact add_nonneg (add_nonneg (mul_nonneg (pow_nonneg (hr s) _) (hw s j))
        (mul_nonneg (ih j) (hr j))) (Finset.sum_nonneg fun i _ => mul_nonneg (ih i) (hw i j))
  induction n generalizing f with
  | zero => simp [flow,avg]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    refine le_trans ?_ (ih (keep K hf))
    have a := mul_le_mul_of_nonneg_left (step _ hf x) (pow_nonneg (hr s) n)
    have c := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (regional μ r w mode hm step hf i) (pos n i))
    refine le_trans (le_of_eq ?_) (add_le_add a c)
    rw [flow, pow_succ, ← accounting]
    unfold s
    ring

omit [IsProbabilityMeasure π] [IsMarkovKernel K] in
lemma shortfall (x : X) (n : ℕ) (p b : Row m) (a : ℝ) (ha : 0 ≤ a)
    (hp : ∀ f, Test f → (∫ x, f x ∂π) = avg μ p f)
    (h : a*f x + avg μ b f ≤ (T K)^[n] f x) (hf : Test f) :
    (∫ y, f y ∂π) - (T K)^[n] f x ≤ ∑ j, max (p j - b j) 0 := by
  rw [hp _ hf]
  have low := le_trans (le_add_of_nonneg_left (mul_nonneg ha (hf.2 x).1)) h
  refine le_trans (sub_le_sub_left low _) ?_
  unfold avg
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have z := inRange hf hf.2 (μ j)
  rw [← sub_mul]
  exact (mul_le_mul_of_nonneg_right (le_max_left _ (0:ℝ)) z.1).trans
    (mul_le_of_le_one_right (le_max_right _ _) z.2)

lemma complement (K : Kernel X X) [IsMarkovKernel K] (hf : Test f) (n : ℕ) :
    (T K)^[n] (fun z => 1 - f z) = fun z => 1 - (T K)^[n] f z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply' (T K) n f]
    funext z
    change (∫ y, 1 - (T K)^[n] f y ∂K z) = 1 - ∫ y, (T K)^[n] f y ∂K z
    rw [integral_sub (integrable_const _) (integr (keepN K hf n) _)]
    simp

lemma indicator (E : Set X) (hE : MeasurableSet E) :
    Test (E.indicator (fun _ => 1)) := by
  refine ⟨measurable_const.indicator hE, fun y => ?_⟩
  simp [Set.indicator]; split <;> norm_num

lemma total (p : Row m) (hp : ∀ f, Test f → (∫ x, f x ∂π) = avg μ p f) : ∑ j, p j = 1 := by
  simpa [avg] using (hp (fun _ => 1) ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩).symm

lemma gap (p b : Row m) (a : ℝ) (hp : ∑ j, p j = 1) :
    (∑ j, max (p j - b j) 0) - (a + ∑ j, max (b j - p j) 0) =
      1 - (a + ∑ j, b j) := by
  have eq (j : Fin m) : max (p j - b j) 0 - max (b j - p j) 0 = p j - b j := by
    rcases le_total (p j) (b j) with h|h
    · rw [max_eq_right (by linarith),max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith),max_eq_right (by linarith)]; ring
  have z := Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => eq j
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,hp] at z
  linarith


end Certify
open Certify

theorem OMA.solution : type_of% @OMA.S_mo_262366.main := by
  intro X _ _ π _ K _ m mode μ _ p r w hm hrgn hr hw hp step x hx n b a U L err
  have ha : 0 ≤ a := pow_nonneg (hr _) _
  have d (g : X → ℝ) (hg : Test g) :
      a*g x + avg μ b g ≤ (T K)^[n] g x :=
    dominate μ r w mode hrgn hr hw step x n hg
  have le (g : X → ℝ) (hg : Test g) :
      (∫ y, g y ∂π) - (T K)^[n] g x ≤ U := shortfall μ x n p b a ha hp (d g hg) hg
  refine ⟨?_,?_,gap p b a (total μ p hp)⟩
  · intro E hE
    let f : X → ℝ := E.indicator (fun _ => 1)
    have hf : Test f := Certify.indicator E hE
    have t : Test (fun y => 1 - f y) := by
      refine ⟨measurable_const.sub hf.1,fun y => ?_⟩
      constructor <;> linarith [(hf.2 y).1, (hf.2 y).2]
    have h := le _ t
    rw [integral_sub (integrable_const _) (integr hf _),complement K hf,integral_const,
      probReal_univ,one_smul] at h
    have av : (∫ y, f y ∂π) = π.real E := by simp [f,integral_indicator_const _ hE]
    change |(T K)^[n] f x - π.real E| ≤ U
    rw [abs_le]
    constructor <;> linarith [le f hf]
  · let D := {i | p i ≤ b i}
    let E : Set X := {x} ∪ mode ⁻¹' D
    have hE : MeasurableSet E := (measurableSet_singleton _).union
      (hm (Set.toFinite D).measurableSet)
    let f : X → ℝ := E.indicator (fun _ => 1)
    have hf : Test f := Certify.indicator E hE
    have fx : f x = 1 := Set.indicator_of_mem (show x ∈ E from Or.inl rfl) _
    have c (i : Fin m) : (∫ y, f y ∂μ i) = if p i ≤ b i then 1 else 0 := by
      calc
        _ = ∫ _ : X, (if p i ≤ b i then (1:ℝ) else 0) ∂μ i := by
          refine integral_congr_ae ?_
          filter_upwards [hx i,hrgn i] with y hy hy'
          simp [f,E,Set.indicator,hy,hy',D]
        _ = _ := by simp
    have ex : avg μ b f - avg μ p f = ∑ i, max (b i - p i) 0 := by
      unfold avg
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [c i]
      split
      next h => rw [max_eq_left (sub_nonneg.mpr h)]; ring
      next h => rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]; ring
    have muE : π.real E = avg μ p f := by
      rw [← hp f hf]
      simp [f,integral_indicator_const _ hE]
    have low := d f hf
    rw [fx] at low
    refine ⟨E,hE,?_⟩
    change a + (∑ i, max (b i - p i) 0) ≤ (T K)^[n] f x - π.real E
    linarith

