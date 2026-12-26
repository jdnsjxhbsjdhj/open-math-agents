import OMAStatements.S_mo_302523
namespace OMAProof_mo_302523
open OMA.S_mo_302523 MeasureTheory Filter Set
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A : ℕ → Set Ω} {p C : ℝ} {n : ℕ}

def one (s : Set Ω) := s.indicator (fun _ => (1:ℝ))
def cnt (A : ℕ → Set Ω) (n : ℕ) (ω : Ω) := ∑ i ∈ Finset.range n, one (A i) ω

lemma ion {s : Set Ω} (hs : MeasurableSet s) : Integrable (one s) μ :=
  (integrable_const _).indicator hs

lemma eon {s : Set Ω} (hs : MeasurableSet s) : (∫ ω, one s ω ∂μ) = μ.real s := by
  simp [one, integral_indicator_const _ hs]

omit [MeasurableSpace Ω] in
lemma mult (s t : Set Ω) (ω : Ω) : one s ω * one t ω = one (s ∩ t) ω := by
  by_cases hs : ω ∈ s <;> by_cases ht : ω ∈ t <;> simp [one,hs,ht]

omit [MeasurableSpace Ω] in
lemma sqcnt (A : ℕ → Set Ω) (n : ℕ) (ω : Ω) :
    cnt A n ω ^ 2 = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, one (A i ∩ A j) ω := by
  simp only [cnt,sq,Finset.sum_mul,Finset.mul_sum,mult]
  rw [Finset.sum_comm]

lemma second (hm : ∀ i, MeasurableSet (A i)) (hr : Rows μ A n p C) :
    Integrable (fun ω => cnt A n ω ^ 2) μ ∧
      (∫ ω, cnt A n ω ^ 2 ∂μ) ≤ (n*p)*(C+n*p) := by
  simp_rw [sqcnt]
  have hi (i j : ℕ) : Integrable (one (A i ∩ A j)) μ := ion ((hm i).inter (hm j))
  have hj (i : ℕ) : Integrable (fun ω => ∑ j ∈ Finset.range n, one (A i ∩ A j) ω) μ :=
    integrable_finsetSum _ (fun j _ => hi i j)
  refine ⟨integrable_finsetSum _ (fun i _ => hj i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hj i)]
  calc
    _ ≤ ∑ _i ∈ Finset.range n, (C*p + n*p^2) := by
      refine Finset.sum_le_sum ?_
      intro i h
      rw [integral_finsetSum _ (fun j _ => hi i j)]
      have q := hr i h
      simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at q
      apply le_trans _ (sub_le_iff_le_add.mp q)
      exact le_of_eq (Finset.sum_congr rfl (fun j _ => eon ((hm i).inter (hm j))))
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring

omit [MeasurableSpace Ω] in
lemma sandwich (A : ℕ → Set Ω) (n : ℕ) (ω : Ω) (D : ℝ) :
    1 - cnt A n ω ≤ one (missed A n) ω ∧
    D^2 * one (missed A n) ω ≤ cnt A n ω^2 - (2*D)*cnt A n ω + D^2 := by
  classical
  by_cases h : ω ∈ missed A n
  · have hv : cnt A n ω = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hn : ω ∉ A i := fun hw => h (mem_iUnion₂.mpr ⟨i,hi,hw⟩)
      simp [one,hn]
    rw [hv]
    simp [one,h]
  · have hx : ω ∈ ⋃ i ∈ Finset.range n, A i := by simpa [missed] using h
    obtain ⟨i,hi,hw⟩ := mem_iUnion₂.mp hx
    have hl : 1 ≤ cnt A n ω := by
      calc
        _ = one (A i) ω := by simp [one,hw]
        _ ≤ _ := Finset.single_le_sum (f := fun j => one (A j) ω)
          (fun j _ => by by_cases he : ω ∈ A j <;> simp [one,he]) hi
    have hz : one (missed A n) ω = 0 := by simp [one,h]
    rw [hz,mul_zero]
    exact ⟨by linarith, by nlinarith [sq_nonneg (cnt A n ω - D)]⟩


lemma estimate (hn : 0 < n) (hp : 0 < p) (hc : 0 ≤ C) (hm : ∀ i, MeasurableSet (A i))
    (he : ∀ i, μ.real (A i) = p) (hr : Rows μ A n p C) :
    max 0 (1 - n*p) ≤ μ.real (missed A n) ∧ μ.real (missed A n) ≤ C / (C+n*p) := by
  have hi (i : ℕ) : Integrable (one (A i)) μ := ion (hm i)
  have hv : Integrable (cnt A n) μ := integrable_finsetSum _ (fun i _ => hi i)
  have hav : (∫ ω, cnt A n ω ∂μ) = n*p := by
    unfold cnt
    rw [integral_finsetSum _ (fun i _ => hi i)]
    simp_rw [fun i => eon (μ := μ) (hm i),he]
    simp
  have ms : MeasurableSet (missed A n) :=
    (MeasurableSet.biUnion (Finset.countable_toSet _) (fun i _ => hm i)).compl
  have em := eon (μ := μ) ms
  let D := C + n*p
  have hd : 0 < D := by unfold D; positivity
  have hlow := integral_mono ((integrable_const (1:ℝ)).sub hv) (ion ms)
    (fun ω => (sandwich A n ω D).1)
  simp only [Pi.sub_apply,integral_sub (integrable_const (1:ℝ)) hv, integral_const,
    probReal_univ,one_smul,hav,em] at hlow
  refine ⟨max_le measureReal_nonneg hlow, (le_div_iff₀ hd).mpr ?_⟩
  obtain ⟨hi2,hub⟩ := second hm hr
  have h2 := hv.const_mul (2*D)
  have h3 : Integrable (fun _ : Ω => D^2) μ := integrable_const _
  have hup := integral_mono ((ion ms).const_mul (D^2)) ((hi2.sub h2).add h3)
    (fun ω => (sandwich A n ω D).2)
  rw [integral_add' (hi2.sub h2) h3,integral_sub' hi2 h2, integral_const_mul,
    integral_const_mul, hav,em,integral_const,probReal_univ,one_smul] at hup
  apply le_of_mul_le_mul_right _ hd
  change μ.real (missed A n) * D * D ≤ C * D
  unfold D at *
  linarith

end
end OMAProof_mo_302523
open OMA.S_mo_302523 OMAProof_mo_302523 Filter MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_302523.main := by
  constructor
  · intro B _ hit
    rw [eventually_all]
    intro b
    by_cases h : ∃ i, hit b i
    · obtain ⟨i,hi⟩ := h
      filter_upwards [eventually_gt_atTop i] with n hn
      exact ⟨fun _ => ⟨i,hi⟩,fun _ => ⟨i,hn,hi⟩⟩
    · exact Eventually.of_forall fun _ => ⟨fun ⟨i,_,hi⟩ => ⟨i,hi⟩,fun e => (h e).elim⟩
  · intro B Ω _ _ μ _ A p C n hn hp hc hm he hr
    have e := fun b => estimate hn (hp b) (hc b) (hm b) (he b) (hr b)
    have s := Finset.sum_le_sum (s := Finset.univ) (fun b _ => (e b).2)
    exact ⟨e,s,(measureReal_iUnion_fintype_le _).trans s⟩
