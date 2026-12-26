import OMAStatements.S_mo_447072
namespace OMAProof_mo_447072
open OMA.S_mo_447072 MeasureTheory
open scoped NNReal
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} {ν : Measure ℝ≥0}
  {F : Filtration ℝ≥0 m} {B : Brownian P ν F} {X Y Z : Proc Ω}

lemma reflS (P : Measure Ω) (X : Proc Ω) : Same P X X :=
  Filter.Eventually.of_forall (fun _ _ => rfl)

lemma transS (h : Same P X Y) (k : Same P Y Z) : Same P X Z := by
  filter_upwards [h,k] with ω e f t
  exact (e t).trans (f t)

lemma symmS (h : Same P X Y) : Same P Y X := by
  filter_upwards [h] with ω e t
  exact (e t).symm

lemma weakS (h : Same P X Y) : Weak P ν X Y := by
  filter_upwards [h] with ω e
  exact Filter.Eventually.of_forall e

lemma continuousS [ν.IsOpenPosMeasure] (h : Weak P ν X Y)
    (hx : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hy : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) : Same P X Y := by
  filter_upwards [h,hx,hy] with ω e a b
  exact congrFun (Measure.eq_of_ae_eq (μ := ν) e a b)

lemma uniqueD (h : D B X Y) (k : D B X Z) : Weak P ν Y Z := by
  obtain ⟨_, hy,c,hc⟩ := h
  obtain ⟨_, hz,d,hd⟩ := k
  exact B.unique c d Y Z hy hz (transS (symmS hc) hd)

lemma goodO {n : ℕ} (h : Order B n X) : B.good X := by
  cases n with
  | zero => exact h
  | succ n =>
    obtain ⟨Y,h,_⟩ := h
    exact B.includeM X h.1

lemma goodN (cs : List ℝ) (h : B.good Y) : B.good (nest B cs Y) := by
  induction cs with
  | nil => exact h
  | cons c cs ih => exact B.includeM _ (B.forward c _ ih)

lemma unfoldN (cs : List ℝ) (h : B.good Y) : Order B cs.length (nest B cs Y) := by
  induction cs with
  | nil => exact h
  | cons c cs ih =>
    exact ⟨nest B cs Y, ⟨B.forward c _ (goodO ih), goodO ih, c, reflS _ _⟩, ih⟩

lemma transfer {n : ℕ} (hx : M P F X) (he : Same P X Y)
    (hy : Order B (n+1) Y) : Order B (n+1) X := by
  obtain ⟨Z,⟨_,hg,c,hc⟩,ho⟩ := hy
  exact ⟨Z,⟨hx,hg,c,transS he hc⟩,ho⟩

lemma normalize (n : ℕ) (X : Proc Ω) (h : Order B (n+1) X) :
    M P F X ∧ ∃ cs : List ℝ, cs.length = n+1 ∧ ∃ H, B.good H ∧ Same P X (nest B cs H) := by
  induction n generalizing X with
  | zero =>
    obtain ⟨Y,⟨hx,hy,c,hc⟩,_⟩ := h
    exact ⟨hx,[c],rfl,Y,hy,hc⟩
  | succ n ih =>
    obtain ⟨Y,⟨hx,hy,c,hc⟩,ho⟩ := h
    obtain ⟨_,cs,hl,H,hH,he⟩ := ih Y ho
    exact ⟨hx,c::cs,by simp [hl],H,hH,transS hc
      (B.invariant c Y _ hy (goodN cs hH) (weakS he))⟩

lemma noClock [IsProbabilityMeasure P] : ¬ M P F (time Ω) := by
  intro h
  have eq := h.1.setIntegral_eq (show (0:ℝ≥0) ≤ 1 by exact zero_le_one)
    (s := Set.univ) MeasurableSet.univ
  simp [time] at eq

lemma strict [IsProbabilityMeasure P] [ν.IsOpenPosMeasure] (B : Brownian P ν F)
    (cs : List ℝ) : ¬ Order B (cs.length + 1) (nest B cs (time Ω)) := by
  induction cs with
  | nil =>
    intro h
    obtain ⟨Y, hY, _⟩ := h
    exact noClock hY.1
  | cons c cs ih =>
    intro h
    obtain ⟨Y, hY, ho⟩ := h
    have hMY := (normalize _ _ ho).1
    have hh := goodN cs B.clock
    have hD : D B (nest B (c::cs) (time Ω)) (nest B cs (time Ω)) :=
      ⟨B.forward c _ hh, hh, c, reflS _ _⟩
    have eq := uniqueD hD hY
    cases cs with
    | nil =>
      have ht : Same P (time Ω) Y := continuousS eq
        (Filter.Eventually.of_forall (fun _ => continuous_subtype_val)) hMY.2.2
      have hi := hMY.1.setIntegral_eq (show (0:ℝ≥0) ≤ 1 by exact zero_le_one)
        (s := Set.univ) MeasurableSet.univ
      rw [Measure.restrict_univ] at hi
      have he (t : ℝ≥0) : Y t =ᵐ[P] time Ω t := by
        filter_upwards [ht] with ω e
        exact (e t).symm
      rw [integral_congr_ae (he 0), integral_congr_ae (he 1)] at hi
      simp [time] at hi
    | cons d ds =>
      have hM := B.forward d _ (goodN ds B.clock)
      exact ih (transfer hM (continuousS eq hM.2.2 hMY.2.2) ho)


lemma solve (a b y : ℝ) : a*y+b = 0 ↔ (a = 0 ∧ b = 0) ∨ (a ≠ 0 ∧ y = -b/a) := by
  by_cases ha : a = 0
  · simp [ha]
  simp only [ha, false_and, false_or, ne_eq, not_false_eq_true, true_and, eq_div_iff ha]
  constructor <;> intro h <;> linarith

end OMAProof_mo_447072

open OMA.S_mo_447072 OMAProof_mo_447072 MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_447072.main := by
  intro Ω m P _ ν _ F B
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b X
    constructor
    · rintro ⟨H,⟨hx,hg,c,hc⟩,he⟩
      refine ⟨hx,c,H,hg,hc,?_⟩
      filter_upwards [he] with ω h
      filter_upwards [h] with t ht
      exact (solve _ _ _).mp ht
    · rintro ⟨hx,c,H,hg,hc,he⟩
      refine ⟨H,⟨hx,hg,c,hc⟩,?_⟩
      filter_upwards [he] with ω h
      filter_upwards [h] with t ht
      exact (solve _ _ _).mpr ht
  · intro X
    constructor
    · rintro ⟨H,h⟩
      exact h.1
    · intro hx
      obtain ⟨c,H,hg,hc⟩ := B.rep X hx
      exact ⟨H,hx,hg,c,hc⟩
  · intro X Y Z h k hy hz
    exact continuousS (uniqueD h k) hy.2.2 hz.2.2
  · intro n X
    refine ⟨normalize n X, ?_⟩
    rintro ⟨hx,cs,hl,H,hg,he⟩
    apply transfer hx he
    have hh := unfoldN cs hg
    rw [hl] at hh
    exact hh
  · intro c
    refine ⟨time Ω,⟨B.forward c _ B.clock,B.clock,c,reflS _ _⟩,?_⟩
    exact Filter.Eventually.of_forall fun ω => Filter.Eventually.of_forall fun t => by simp [time]
  · intro cs
    exact ⟨unfoldN cs B.clock, strict B cs⟩
