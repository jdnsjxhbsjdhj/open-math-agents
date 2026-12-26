import OMAStatements.S_mo_79377

namespace OMA_Helpers
open OMA.S_mo_79377

variable (k : Type) [Field k] (n : ℕ)

lemma mem_sec (m : ℤ) (S : Set (Fin (n + 1))) (f : Laurent k n) :
    f ∈ sections k n m S ↔
      ∀ e, f.coeff e ≠ 0 → ∑ i, e i = m ∧ ∀ i, i ∉ S → 0 ≤ e i := by
  unfold OMA.S_mo_79377.sections
  rw [AddMonoidAlgebra.mem_supported']
  refine forall_congr' fun e => ?_
  rw [not_imp_comm]
  rfl

lemma single_mem (m : ℤ) (S : Set (Fin (n + 1))) (e : Fin (n + 1) → ℤ) (c : k)
    (h : ∑ i, e i = m ∧ ∀ i, i ∉ S → 0 ≤ e i) :
    (AddMonoidAlgebra.single e c : Laurent k n) ∈ sections k n m S := by
  classical
  rw [mem_sec]
  intro e' he'
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at he'
  by_cases h' : e = e'
  · subst h'; exact h
  · simp [h'] at he'

lemma mem_H0 (hn : 1 ≤ n) (m : ℤ) (f : Laurent k n) :
    f ∈ H0 k n m ↔ f ∈ sections k n m ∅ := by
  unfold OMA.S_mo_79377.H0
  simp only [Submodule.mem_iInf, mem_sec]
  constructor
  · intro h e he
    refine ⟨(h 0 e he).1, fun i _ => ?_⟩
    have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
    obtain ⟨j, hj⟩ := exists_ne i
    exact (h j e he).2 i (fun h' => hj h'.symm)
  · intro h i e he
    exact ⟨(h e he).1, fun j _ => (h e he).2 j (by simp)⟩

lemma fin_exps (m : ℤ) :
    {e : Fin (n + 1) → ℤ | ∑ i, e i = m ∧ ∀ i, i ∉ (∅ : Set (Fin (n + 1))) → 0 ≤ e i}.Finite := by
  refine (Set.finite_Icc (0 : Fin (n + 1) → ℤ) (fun _ => m)).subset ?_
  rintro e ⟨h1, h2⟩
  refine ⟨fun i => h2 i (by simp), fun i => ?_⟩
  rw [← h1]
  exact Finset.single_le_sum (f := e) (fun j _ => h2 j (by simp)) (Finset.mem_univ i)

lemma fin_sec (m : ℤ) : FiniteDimensional k (sections k n m ∅) := by
  haveI := (fin_exps n m).to_subtype
  exact Module.Finite.equiv (AddMonoidAlgebra.supportedEquivFinsupp (R := k) (S := k)
    {e : Fin (n + 1) → ℤ | ∑ i, e i = m ∧ ∀ i, i ∉ (∅ : Set (Fin (n + 1))) → 0 ≤ e i}).symm

noncomputable def resL : Laurent k n →ₗ[k] k :=
  Finsupp.lapply (fun _ => -1) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap

noncomputable def bil : Laurent k n →ₗ[k] Laurent k n →ₗ[k] k :=
  (LinearMap.mul k (Laurent k n)).compr₂ (resL k n)

lemma bil_apply (f g : Laurent k n) : bil k n f g = residue k n (f * g) := rfl

lemma res_zero (a b : ℤ) (i : Fin (n + 1)) (f g : Laurent k n)
    (hf : f ∈ sections k n a ∅) (hg : g ∈ sections k n b {i}ᶜ) : bil k n f g = 0 := by
  classical
  rw [bil_apply]
  unfold OMA.S_mo_79377.residue
  rw [AddMonoidAlgebra.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg fun h => ?_
  have h1 := ((mem_sec k n _ _ _).1 hf x (Finsupp.mem_support_iff.1 hx)).2 i (by simp)
  have h2 := ((mem_sec k n _ _ _).1 hg y (Finsupp.mem_support_iff.1 hy)).2 i (by simp)
  have h3 := congrFun h i
  simp only [Pi.add_apply] at h3
  omega

lemma bil_single_right (f : Laurent k n) (e : Fin (n + 1) → ℤ) :
    bil k n f (AddMonoidAlgebra.single (fun i => -1 - e i) 1) = f.coeff e := by
  rw [bil_apply]
  unfold OMA.S_mo_79377.residue
  rw [AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul e, mul_one]
  intro x _
  constructor
  · intro h; funext i; have := congrFun h i; simp only [Pi.add_apply] at this; omega
  · rintro rfl; funext i; simp only [Pi.add_apply]; omega

lemma bil_single_left (f : Laurent k n) (e : Fin (n + 1) → ℤ) :
    bil k n (AddMonoidAlgebra.single (fun i => -1 - e i) 1) f = f.coeff e := by
  rw [← bil_single_right, bil_apply, bil_apply, mul_comm]

lemma sum_dual (e : Fin (n + 1) → ℤ) : ∑ i, (-1 - e i) = -(n + 1) - ∑ i, e i := by
  rw [Finset.sum_sub_distrib]; simp

lemma cob_le (hn : 1 ≤ n) (m b : ℤ) (f : Laurent k n) (hf : f ∈ H0 k n m) :
    (⨆ i, sections k n b {i}ᶜ) ≤ LinearMap.ker (bil k n f) :=
  iSup_le fun i g hg => res_zero k n m b i f g ((mem_H0 k n hn m f).1 hf) hg

lemma mem_cob (b : ℤ) (g : Laurent k n) (hg : g ∈ sections k n b Set.univ)
    (h : ∀ e, (∀ i, e i ≤ -1) → g.coeff e = 0) : g ∈ ⨆ i, sections k n b {i}ᶜ := by
  rw [← AddMonoidAlgebra.sum_coeff_single g]
  refine Submodule.sum_mem _ fun e he => ?_
  have he' := Finsupp.mem_support_iff.1 he
  obtain ⟨i, hi⟩ : ∃ i, ¬ e i ≤ -1 := by
    by_contra hc
    push Not at hc
    exact he' (h e hc)
  refine Submodule.mem_iSup_of_mem i (single_mem k n _ _ _ _
    ⟨((mem_sec k n _ _ _).1 hg e he').1, fun j hj => ?_⟩)
  have : j = i := by simpa using hj
  subst this
  omega

end OMA_Helpers

open OMA.S_mo_79377 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_79377.main := by
  intro k _ n hn
  refine ⟨mem_H0 k n hn, fun m => ?_⟩
  have hfd : FiniteDimensional k (H0 k n m) := by
    have h : H0 k n m = sections k n m ∅ := Submodule.ext (mem_H0 k n hn m)
    rw [h]
    exact fin_sec k n m
  let B0 : H0 k n m →ₗ[k] sections k n (-(n + 1) - m) Set.univ →ₗ[k] k :=
    (bil k n).domRestrict₁₂ _ _
  have hle : coboundaries k n (-(n + 1) - m) ≤ LinearMap.ker B0.flip := by
    intro g hg
    rw [LinearMap.mem_ker]
    ext f
    exact cob_le k n hn m _ f.1 f.2 hg
  let B : H0 k n m →ₗ[k] Hn k n (-(n + 1) - m) →ₗ[k] k :=
    ((coboundaries k n (-(n + 1) - m)).liftQ B0.flip hle).flip
  have hB : ∀ (f : H0 k n m) (g : sections k n (-(n + 1) - m) Set.univ),
      B f (Submodule.Quotient.mk g) = bil k n f.1 g.1 := fun f g => rfl
  have h1 : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    apply Subtype.ext
    ext e
    by_contra hne
    have hs := ((mem_sec k n _ _ _).1 ((mem_H0 k n hn m f.1).1 f.2) e hne).1
    have h := hB f ⟨_, single_mem k n (-(n + 1) - m) Set.univ (fun i => -1 - e i) 1
      ⟨by rw [sum_dual, hs], fun i hi => absurd (Set.mem_univ i) hi⟩⟩
    rw [hf, bil_single_right] at h
    exact hne h.symm
  have h2 : Function.Injective B.flip := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [Submodule.Quotient.mk_eq_zero]
    refine mem_cob k n _ g.1 g.2 fun e he => ?_
    by_contra hne
    have hs := ((mem_sec k n _ _ _).1 g.2 e hne).1
    have h := hB ⟨_, (mem_H0 k n hn m _).2 (single_mem k n m ∅ (fun i => -1 - e i) 1
      ⟨by rw [sum_dual, hs]; ring, fun i _ => by have := he i; omega⟩)⟩ g
    rw [bil_single_left, ← LinearMap.flip_apply, hq] at h
    exact hne h.symm
  have hp := LinearMap.IsPerfPair.of_injective h1 h2
  exact ⟨B, hB, hfd, FiniteDimensional.of_injective B.flip h2, hp.bijective_left, hp.bijective_right⟩
