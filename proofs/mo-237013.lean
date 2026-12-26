import OMAStatements.S_mo_237013
import Mathlib.Tactic.Ring

open MeasureTheory Matrix Finset OMA.S_mo_237013

variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → Mat ι}

private theorem rightAvg (h : entries μ A) (D : Mat ι) :
    avg μ (fun x => A x * D) = avg μ A * D := by
  ext i j
  simp only [avg, of_apply, Matrix.mul_apply]
  rw [integral_finsetSum _ (fun k _ => (h i k).mul_const (D k j))]
  simp only [integral_mul_const]

private theorem leftEntries (h : entries μ A) (D : Mat ι) :
    entries μ (fun x => D * A x) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact integrable_finsetSum _ fun k _ => (h k j).const_mul (D i k)

private theorem leftAvg (h : entries μ A) (D : Mat ι) :
    avg μ (fun x => D * A x) = D * avg μ A := by
  ext i j
  simp only [avg, of_apply, Matrix.mul_apply]
  rw [integral_finsetSum _ (fun k _ => (h k j).const_mul (D i k))]
  simp only [integral_const_mul]

private theorem four (f : ι → ι → ι → ι → Ω → ℝ)
    (h : ∀ a b c d, Integrable (f a b c d) μ) :
    Integrable (fun x => ∑ a, ∑ b, ∑ c, ∑ d, f a b c d x) μ ∧
    (∫ x, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d x ∂μ) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∫ x, f a b c d x ∂μ := by
  have hd a b c := integrable_finsetSum univ fun d _ => h a b c d
  have hc a b := integrable_finsetSum univ fun c _ => hd a b c
  have hb a := integrable_finsetSum univ fun b _ => hc a b
  refine ⟨integrable_finsetSum univ fun a _ => hb a, ?_⟩
  rw [integral_finsetSum _ (fun a _ => hb a)]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun b _ => hc a b)]
  refine sum_congr rfl fun b _ => ?_
  rw [integral_finsetSum _ (fun c _ => hd a b c)]
  exact sum_congr rfl fun c _ => integral_finsetSum _ fun d _ => h a b c d

private noncomputable def insertions (B F G : Mat ι) :=
  B * (F * (Bᵀ * (G * B)))

private theorem mid (B : Ω → Mat ι) (F G : Mat ι)
    (h : ∀ i c d a b j, Integrable (fun y => B y i a * B y c b * B y d j) μ) :
    entries μ (fun y => insertions (B y) F G) ∧
      avg μ (fun y => insertions (B y) F G) = middle μ B F G := by
  let f := fun (i j a b c d : ι) (y : Ω) =>
    B y i a * B y c b * B y d j * (F a b * G c d)
  have he (i j : ι) (y : Ω) :
      insertions (B y) F G i j = ∑ a, ∑ b, ∑ c, ∑ d, f i j a b c d y := by
    simp only [insertions, Matrix.mul_apply, transpose_apply, Finset.mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
      sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
    unfold f
    ring
  have H (i j : ι) := four (f i j) (μ := μ)
    (fun a b c d => (h i c d a b j).mul_const (F a b * G c d))
  constructor
  · intro i j
    simp only [he]
    exact (H i j).1
  · ext i j
    simp only [avg, middle, of_apply, he, (H i j).2]
    simp only [f, integral_mul_const, third]

theorem OMA.solution : type_of% @OMA.S_mo_237013.main := by
  intro ι X Y Z _ _ _ _ μ ν ρ A B C F G hA hC hB
  obtain ⟨hle, hmean⟩ := mid B F G hB
  have aux (x : X) : (avg ν fun y => avg ρ fun z =>
      (C z * B y) * F * (B y)ᵀ * G * (B y * A x)) =
      (avg ρ C * middle ν B F G) * A x := by
    have eq (y : Y) : (avg ρ fun z => (C z * B y) * F * (B y)ᵀ * G * (B y * A x)) =
        (avg ρ C * insertions (B y) F G) * A x := by
      simp only [insertions, mul_assoc]
      exact rightAvg hC _
    simp_rw [eq]
    rw [rightAvg (leftEntries hle _), leftAvg hle, hmean]
  simp_rw [aux]
  exact leftAvg hA _
