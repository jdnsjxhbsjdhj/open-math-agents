import OMAStatements.S_mo_481436

open Filter MeasureTheory MeasurableSpace ProbabilityTheory Set Topology OMA.S_mo_481436

private lemma cell_const {Ω : Type} (A : ℕ → Set Ω) (n : ℕ) {x y : Ω}
    (hy : y ∈ memPartitionSet A n x) (g : Ω → ℝ)
    (hg : Measurable[generateFrom (memPartition A n)] g) : g y = g x := by
  have he : memPartitionSet A n y = memPartitionSet A n x :=
    memPartitionSet_of_mem (memPartitionSet_mem A n x) hy
  have same (s : Set Ω) (hs : MeasurableSet[generateFrom (memPartition A n)] s) :
      y ∈ s ↔ x ∈ s := by
    refine generateFrom_induction (memPartition A n) (fun u _ => y ∈ u ↔ x ∈ u)
      ?_ Iff.rfl ?_ ?_ s hs
    · intro u hu _
      rw [← memPartitionSet_eq_iff y hu, ← memPartitionSet_eq_iff x hu, he]
    · intro u _ ih
      exact not_congr ih
    · intro u _ ih
      simp only [mem_iUnion]
      exact exists_congr ih
  exact (same _ (hg (measurableSet_singleton (g x)))).mpr rfl

private lemma positive_cell {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (A : ℕ → Set Ω) (n : ℕ) : ∀ᵐ x ∂P, P (memPartitionSet A n x) ≠ 0 := by
  have h (s : memPartition A n) : ∀ᵐ x ∂P, x ∈ (s : Set Ω) → P s ≠ 0 := by
    by_cases hz : P s = 0
    · rw [ae_iff]
      simp [hz]
    · exact Eventually.of_forall fun _ _ => hz
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact hx ⟨_, memPartitionSet_mem A n x⟩ (mem_memPartitionSet A n x)

theorem OMA.solution : type_of% @OMA.S_mo_481436.main := by
  intro Ω E mΩ m P _ H tests hH ht Y hY
  let A := fun j => H ⁻¹' tests j
  have ha (j : ℕ) : MeasurableSet (A j) := by
    apply hH
    rw [← ht]
    exact measurableSet_generateFrom (mem_range_self j)
  let F := partitionFiltration ha
  have sup : (⨆ n, F n) = m.comap H := by
    rw [iSup_partitionFiltration_eq_generateFrom_range ha, ← ht, comap_generateFrom, ← Set.range_comp]
    rfl
  have eq (n : ℕ) : estimate P H tests Y n =ᵐ[P] P[Y | F n] := by
    filter_upwards [positive_cell P A n] with x hx
    let s := memPartitionSet A n x
    have hs : MeasurableSet[F n] s := measurableSet_partitionFiltration_memPartitionSet ha n x
    have same : EqOn (P[Y | F n]) (fun _ => P[Y | F n] x) s := fun _ hy =>
      cell_const A n hy _ stronglyMeasurable_condExp.measurable
    have hp : P.real s ≠ 0 := ((measureReal_eq_zero_iff (measure_ne_top P s)).not.mpr hx)
    change (∫ y in s, Y y ∂P) / P.real s = P[Y | F n] x
    rw [← setIntegral_condExp (F.le n) hY hs, setIntegral_congr_fun (F.le n s hs) same,
      setIntegral_const, smul_eq_mul, mul_div_cancel_left₀ _ hp]
  rw [← sup]
  constructor
  · filter_upwards [tendsto_ae_condExp (μ := P) (ℱ := F) Y,
      ae_all_iff.mpr (fun n => (eq n : ∀ᵐ x ∂P, estimate P H tests Y n x = P[Y | F n] x))] with x h hx
    exact h.congr fun n => (hx n).symm
  · refine (tendsto_eLpNorm_condExp (μ := P) (ℱ := F) Y).congr ?_
    refine fun n => eLpNorm_congr_ae ?_
    filter_upwards [eq n] with x hx
    simp only [Pi.sub_apply, hx]
