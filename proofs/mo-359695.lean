import OMAStatements.S_mo_359695
import Mathlib

open OMA.S_mo_359695

theorem OMA.solution : type_of% @OMA.S_mo_359695.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Frontier partial order and no infinite strictly descending chains
    intro X _ I S dim hdim
    refine ⟨fun i => subset_closure, ?_, ?_, ?_⟩
    · intro i j k hij hjk
      exact hij.trans (closure_minimal hjk isClosed_closure)
    · intro i j hij hji
      by_contra hne
      have h1 := hdim i j hij hne
      have h2 := hdim j i hji (Ne.symm hne)
      omega
    · intro f hf
      have hdec : ∀ n : ℕ, dim (f (n + 1)) < dim (f n) :=
        fun n => hdim _ _ (hf n).1 (hf n).2
      have hbound : ∀ n : ℕ, dim (f n) + n ≤ dim (f 0) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => have := hdec n; omega
      have := hbound (dim (f 0) + 1)
      omega
  · -- (2) Local closedness of every stratum in a finite stratification
    intro X _ I _ S hdisj hcl hanti j
    classical
    let B : Set X := ⋃ i ∈ ({ i : I | frontierLe S i j ∧ i ≠ j }), closure (S i)
    have hBclosed : IsClosed B :=
      isClosed_biUnion_finset (s := Finset.univ.filter (fun i => frontierLe S i j ∧ i ≠ j))
        (f := fun i => closure (S i)) (fun _ _ => isClosed_closure) |> fun hc => by
          convert hc using 1
          ext x
          simp [B]
    have hSeq : S j = closure (S j) \ B := by
      ext x
      constructor
      · intro hx
        refine ⟨subset_closure hx, ?_⟩
        intro hxB
        simp only [B, Set.mem_iUnion, Set.mem_ofPred_eq] at hxB
        obtain ⟨i, ⟨hij, hne⟩, hxi⟩ := hxB
        rw [hcl i] at hxi
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hxi
        obtain ⟨k, hki, hxk⟩ := hxi
        have hkj : k = j := by
          by_contra hkj_ne
          exact (Set.disjoint_left.mp (hdisj hkj_ne)) hxk hx
        subst hkj
        exact hanti i k hij hne hki
      · rintro ⟨hxcl, hxnB⟩
        rw [hcl j] at hxcl
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hxcl
        obtain ⟨i, hij, hxi⟩ := hxcl
        by_cases h : i = j
        · exact h ▸ hxi
        · exfalso
          apply hxnB
          simp only [B, Set.mem_iUnion, Set.mem_ofPred_eq]
          exact ⟨i, ⟨hij, h⟩, subset_closure hxi⟩
    rw [hSeq, Set.diff_eq]
    exact isClosed_closure.isLocallyClosed.inter hBclosed.isOpen_compl.isLocallyClosed
  · -- (3) Control-data retraction compatibility
    intro X π₁₂ π₂₃ π₁₃ ρ₁₂ hcomp hρ hidem x
    refine ⟨?_, ?_⟩
    · rw [← hcomp x, hidem]
    · rw [hρ (π₂₃ x), hρ x]
  · -- (4) Concrete Thom-Mather stratification of [0, 1]
    have hcl0 : closure (intervalStratum 0) = {0} := isClosed_singleton.closure_eq
    have hcl1 : closure (intervalStratum 1) = {1} := isClosed_singleton.closure_eq
    have hcl2 : closure (intervalStratum 2) = Set.Icc (0 : ℝ) 1 :=
      closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp [intervalStratum]
      · simp [intervalStratum, Set.disjoint_singleton_left]
      · simp [intervalStratum]
      · exact absurd rfl hij
      · simp [intervalStratum, Set.disjoint_singleton_left]
      · simp [intervalStratum, Set.disjoint_singleton_right]
      · simp [intervalStratum, Set.disjoint_singleton_right]
      · exact absurd rfl hij
    · ext x
      simp only [Set.mem_iUnion, Set.mem_Icc]
      constructor
      · rintro ⟨i, hi⟩
        fin_cases i <;> simp [intervalStratum] at hi <;> constructor <;> linarith
      · rintro ⟨h0, h1⟩
        rcases eq_or_lt_of_le h0 with rfl | h0'
        · exact ⟨0, rfl⟩
        · rcases eq_or_lt_of_le h1 with rfl | h1'
          · exact ⟨1, rfl⟩
          · exact ⟨2, ⟨h0', h1'⟩⟩
    · intro i j ⟨x, hxi, hxj⟩
      fin_cases i <;> fin_cases j
      · simp [frontierLe, intervalStratum]
      · exfalso; simp [intervalStratum] at hxi hxj; linarith
      · simp [frontierLe, intervalStratum]
      · exfalso; simp [intervalStratum] at hxi hxj; linarith
      · simp [frontierLe, intervalStratum]
      · simp [frontierLe, intervalStratum]
      · exfalso; simp [intervalStratum] at hxi hxj; linarith
      · exfalso; simp [intervalStratum] at hxi hxj; linarith
      · simp [frontierLe, intervalStratum]; exact Set.Ioo_subset_Icc_self
    · intro i j hij hne
      fin_cases i <;> fin_cases j
      · exact absurd rfl hne
      · exfalso; have := hij (Set.mem_singleton (0 : ℝ)); simp [hcl1] at this
      · simp [intervalDim]
      · exfalso; have := hij (Set.mem_singleton (1 : ℝ)); simp [hcl0] at this
      · exact absurd rfl hne
      · simp [intervalDim]
      · exfalso; have := hij (show (1 / 2 : ℝ) ∈ intervalStratum 2 by simp [intervalStratum]; norm_num)
        simp [hcl0] at this
      · exfalso; have := hij (show (1 / 2 : ℝ) ∈ intervalStratum 2 by simp [intervalStratum]; norm_num)
        simp [hcl1] at this
      · exact absurd rfl hne
    · intro i
      fin_cases i
      · exact isClosed_singleton.isLocallyClosed
      · exact isClosed_singleton.isLocallyClosed
      · exact isOpen_Ioo.isLocallyClosed
