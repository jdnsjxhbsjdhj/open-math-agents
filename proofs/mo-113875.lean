import OMAStatements.S_mo_113875
import Mathlib

open OMA.S_mo_113875

section
variable (E : EulerChar)

/-- Tame with prescribed Euler characteristic. -/
def Has (X : Type) [TopologicalSpace X] (n : ℤ) : Prop := E.tame X ∧ E.e X = n

variable {E}

lemma Has.congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℤ} (h : Has E X n)
    (f : X ≃ₜ Y) : Has E Y n := ⟨(E.homeo X Y f h.1).1, (E.homeo X Y f h.1).2.trans h.2⟩

lemma Has.prod {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n m : ℤ} (h : Has E X n)
    (h' : Has E Y m) : Has E (X × Y) (n * m) :=
  ⟨(E.prod X Y h.1 h'.1).1, by rw [(E.prod X Y h.1 h'.1).2, h.2, h'.2]⟩

lemma Has.glue {X : Type} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] {Z : Set X} (hZ : IsClosed Z) {n m : ℤ}
    (h : Has E Z n) (h' : Has E ↥(Zᶜ) m) : Has E X (n + m) :=
  ⟨(E.glue X Z hZ h.1 h'.1).1, by rw [(E.glue X Z hZ h.1 h'.1).2, h.2, h'.2]⟩

lemma Has.compl {X : Type} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] {Z : Set X} (hZ : IsClosed Z) {n m : ℤ}
    (h : Has E X n) (h' : Has E Z m) : Has E ↥(Zᶜ) (n - m) := by
  have h1 := E.cut X Z hZ h.1 h'.1
  refine ⟨h1, ?_⟩
  have := (E.glue X Z hZ h'.1 h1).2
  rw [h.2, h'.2] at this
  linarith

lemma has_unique (X : Type) [TopologicalSpace X] [Unique X] : Has E X 1 :=
  Has.congr (X := Unit) E.point (Homeomorph.homeomorphOfUnique Unit X)

lemma has_empty (X : Type) [TopologicalSpace X] [IsEmpty X] : Has E X 0 := by
  have h1 : Has E ↥((Set.univ : Set Unit)) 1 :=
    Has.congr (X := Unit) E.point (Homeomorph.Set.univ Unit).symm
  have h2 := Has.compl isClosed_univ (E := E) (X := Unit) E.point h1
  rw [sub_self] at h2
  have : IsEmpty ↥((Set.univ : Set Unit)ᶜ) := ⟨fun x => x.2 trivial⟩
  refine h2.congr ⟨Equiv.equivOfIsEmpty _ _, ?_, ?_⟩
  · exact continuous_of_const fun x => (x.2 trivial).elim
  · exact continuous_of_const fun x => (IsEmpty.false x).elim

lemma has_complex : Has E ℂ 1 := by
  have := (Has.prod (E := E) (X := ℝ) (Y := ℝ) E.line E.line).congr
    Complex.equivRealProdCLM.toHomeomorph.symm
  simpa using this

lemma has_punctured : Has E {c : ℂ // c ≠ 0} 0 := by
  have := has_complex.compl (E := E) (isClosed_singleton (x := (0 : ℂ))) (has_unique _)
  rw [sub_self] at this
  exact this

lemma has_circle : Has E Circle 0 := by
  have h1 : Has E ↥(({1} : Set Circle)ᶜ) (-1) := by
    have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
    let v : Metric.sphere (0 : ℂ) 1 := ⟨1, by simp⟩
    let f := (stereographic' 1 v).toHomeomorphSourceTarget
    have g1 : ↥((stereographic' 1 v).target) ≃ₜ EuclideanSpace ℝ (Fin 1) :=
      (Homeomorph.setCongr (stereographic'_target v)).trans (Homeomorph.Set.univ _)
    have g2 : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
      (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)
    have g3 : ↥((stereographic' 1 v).source) ≃ₜ ↥(({1} : Set Circle)ᶜ) :=
      { toFun := fun x => ⟨⟨x.1.1, x.1.2⟩, by
          have h : x.1 ∈ ({v} : Set (Metric.sphere (0 : ℂ) 1))ᶜ := by
            rw [← stereographic'_source (n := 1) v]
            exact x.2
          intro h2
          apply h
          have h3 := congrArg (fun z : Circle => (z : ℂ)) h2
          exact Subtype.ext h3⟩
        invFun := fun x => ⟨⟨x.1.1, x.1.2⟩, by
          rw [stereographic'_source]
          intro h2
          apply x.2
          have h3 := congrArg (fun z : Metric.sphere (0 : ℂ) 1 => (z : ℂ)) h2
          exact Circle.ext h3⟩
        left_inv := fun x => rfl
        right_inv := fun x => rfl
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
          exact continuous_subtype_val.comp continuous_subtype_val
        continuous_invFun := by
          refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
          exact continuous_subtype_val.comp continuous_subtype_val }
    exact Has.congr (X := ℝ) E.line ((g2.symm.trans g1.symm).trans (f.symm.trans g3))
  have := Has.glue (E := E) (isClosed_singleton (x := (1 : Circle))) (has_unique _) h1
  simpa using this

lemma has_pi {X : Type} [TopologicalSpace X] {n : ℤ} (h : Has E X n) (d : ℕ) :
    Has E (Fin d → X) (n ^ d) := by
  induction d with
  | zero => simpa using has_unique (E := E) (Fin 0 → X)
  | succ d ih =>
    have f : X × (Fin d → X) ≃ₜ (Fin (d + 1) → X) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun q => (q 0, fun i => q i.succ)
        left_inv := fun p => by simp
        right_inv := fun q => by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp
        continuous_toFun := by
          refine continuous_pi fun i => ?_
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa using continuous_fst
          · simp only [Fin.cons_succ]
            exact (continuous_apply j).comp continuous_snd
        continuous_invFun := by fun_prop }
    rw [pow_succ']
    exact (h.prod ih).congr f

lemma has_fin (n : ℕ) : Has E (Fin n) n := by
  induction n with
  | zero => simpa using has_empty (E := E) (Fin 0)
  | succ n ih =>
    have f : Fin n ≃ₜ ↥(({Fin.last n} : Set (Fin (n + 1)))ᶜ) :=
      { toEquiv := finSuccAboveEquiv (Fin.last n)
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_of_discreteTopology }
    have := Has.glue (E := E) (isClosed_singleton (x := Fin.last n)) (has_unique _) (ih.congr f)
    have e : ((n + 1 : ℕ) : ℤ) = 1 + n := by push_cast; ring
    rw [e]
    exact this

/-- The hyperplane section of the torus is the pants of one dimension less. -/
def pantsSection (k : ℕ) :
    ↥{z : Fin (k + 1) → {c : ℂ // c ≠ 0} | 1 + ∑ i, (z i : ℂ) = 0} ≃ₜ Pants k where
  toFun z := ⟨fun i => (z.1 i.castSucc : ℂ), fun i => (z.1 i.castSucc).2, by
    have h : 1 + ∑ i, (z.1 i : ℂ) = 0 := z.2
    rw [Fin.sum_univ_castSucc, ← add_assoc] at h
    intro h2
    rw [h2, zero_add] at h
    exact (z.1 (Fin.last k)).2 h⟩
  invFun z := ⟨Fin.snoc (α := fun _ => {c : ℂ // c ≠ 0}) (fun i => ⟨z.1 i, z.2.1 i⟩)
      ⟨-(1 + ∑ i, z.1 i), neg_ne_zero.mpr z.2.2⟩, by
    show 1 + ∑ i, _ = _
    rw [Fin.sum_univ_castSucc]
    simp⟩
  left_inv z := by
    apply Subtype.ext
    funext i
    have h : 1 + ∑ i, (z.1 i : ℂ) = 0 := z.2
    rw [Fin.sum_univ_castSucc, ← add_assoc] at h
    refine Fin.lastCases ?_ (fun j => ?_) i
    · apply Subtype.ext
      simp only [Fin.snoc_last]
      exact neg_eq_of_add_eq_zero_right h
    · simp
  right_inv z := by
    apply Subtype.ext
    funext i
    simp
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact continuous_subtype_val.comp ((continuous_apply _).comp continuous_subtype_val)
  continuous_invFun := by
    have hc : Continuous fun z : Pants k => z.1 := continuous_subtype_val
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      refine Continuous.subtype_mk ?_ _
      fun_prop
    · simp only [Fin.snoc_castSucc]
      refine Continuous.subtype_mk ?_ _
      exact (continuous_apply j).comp hc

def pantsCompl (k : ℕ) :
    ↥({z : Fin k → {c : ℂ // c ≠ 0} | 1 + ∑ i, (z i : ℂ) = 0}ᶜ) ≃ₜ Pants k where
  toFun z := ⟨fun i => (z.1 i : ℂ), fun i => (z.1 i).2, z.2⟩
  invFun z := ⟨fun i => ⟨z.1 i, z.2.1 i⟩, z.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact continuous_subtype_val.comp ((continuous_apply _).comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    refine Continuous.subtype_mk ?_ _
    exact (continuous_apply i).comp continuous_subtype_val

lemma has_pants (k : ℕ) : Has E (Pants k) ((-1) ^ k) := by
  induction k with
  | zero =>
    have : Unique (Pants 0) :=
      { default := ⟨fun i => i.elim0, fun i => i.elim0, by simp⟩
        uniq := fun z => Subtype.ext (funext fun i => i.elim0) }
    simpa using has_unique (E := E) (Pants 0)
  | succ k ih =>
    have hlc : LocallyCompactSpace {c : ℂ // c ≠ 0} :=
      (isOpen_ne (x := (0 : ℂ))).isOpenEmbedding_subtypeVal.locallyCompactSpace
    have hcl : IsClosed {z : Fin (k + 1) → {c : ℂ // c ≠ 0} | 1 + ∑ i, (z i : ℂ) = 0} := by
      refine isClosed_eq ?_ continuous_const
      exact continuous_const.add (continuous_finset_sum _ fun i _ =>
        continuous_subtype_val.comp (continuous_apply i))
    have h1 := (has_pi (has_punctured (E := E)) (k + 1)).compl hcl (ih.congr (pantsSection k).symm)
    have h2 := h1.congr (pantsCompl (k + 1))
    have e : (0 : ℤ) ^ (k + 1) - (-1) ^ k = (-1) ^ (k + 1) := by
      rw [zero_pow (Nat.succ_ne_zero k), pow_succ]; ring
    rwa [e] at h2

lemma has_decomp {k N : ℕ} {M : Type} [TopologicalSpace M] [LocallyCompactSpace M] [T2Space M]
    (D : PantsDecomposition k M N) :
    Has E M ((-1) ^ k * N) := by
  have step : ∀ j ≤ k, ∀ m : ℤ, Has E ↥(D.F (j + 1)) m →
      Has E ↥(D.F j) (m + D.count j * ((-1) ^ (k - j) * 0 ^ j)) := by
    intro j hj m hm
    obtain ⟨f⟩ := D.strata j hj
    have h1 := ((has_fin (E := E) (D.count j)).prod
      ((has_pants (E := E) (k - j)).prod (has_pi (has_circle (E := E)) j))).congr f.symm
    set Z : Set ↥(D.F j) := {x | (x : M) ∈ D.F (j + 1)} with hZ
    have hZc : IsClosed Z := (D.closed (j + 1)).preimage continuous_subtype_val
    have g1 : ↥(D.F (j + 1)) ≃ₜ ↥Z :=
      { toFun := fun x => ⟨⟨x.1, D.anti j x.2⟩, x.2⟩
        invFun := fun x => ⟨x.1.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
        continuous_invFun := Continuous.subtype_mk
          (continuous_subtype_val.comp continuous_subtype_val) _ }
    have g2 : ↥(D.F j \ D.F (j + 1)) ≃ₜ ↥(Zᶜ) :=
      { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        invFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
        continuous_invFun := Continuous.subtype_mk
          (continuous_subtype_val.comp continuous_subtype_val) _ }
    have : LocallyCompactSpace ↥(D.F j) := (D.closed j).isClosedEmbedding_subtypeVal.locallyCompactSpace
    exact Has.glue hZc (hm.congr g1) (h1.congr g2)
  have low : ∀ i j, i + j = k → Has E ↥(D.F (j + 1)) 0 := by
    intro i
    induction i with
    | zero =>
      intro j hj
      have : IsEmpty ↥(D.F (j + 1)) := by
        rw [zero_add] at hj
        subst hj
        rw [D.bot]
        infer_instance
      exact has_empty _
    | succ i ih =>
      intro j hj
      have := step (j + 1) (by omega) 0 (ih (j + 1) (by omega))
      simpa using this
  have h0 := step 0 (Nat.zero_le k) 0 (low k 0 (add_zero k))
  rw [D.top] at h0
  have h1 := h0.congr (Homeomorph.Set.univ M)
  rw [D.count_zero] at h1
  have e : (0 : ℤ) + N * ((-1) ^ (k - 0) * 0 ^ 0) = (-1) ^ k * N := by
    rw [Nat.sub_zero, pow_zero]; ring
  rwa [e] at h1

end

section
variable {k : ℕ}

set_option maxHeartbeats 1600000 in
/-- Normal form of a generic arrangement of k + 2 hyperplanes. -/
lemma generic_normal (l : Fin (k + 2) → ((Fin (k + 1) → ℂ) →ₗ[ℂ] ℂ))
    (h : ∀ i : Fin (k + 2), LinearIndependent ℂ fun j : {j // j ≠ i} => l j) :
    ∃ (T : (Fin (k + 1) → ℂ) ≃ₗ[ℂ] (Fin (k + 1) → ℂ)) (a : Fin (k + 1) → ℂ), (∀ i, a i ≠ 0) ∧
      (∀ x i, T x i = a i * l i.castSucc x) ∧ ∀ x, l (Fin.last (k + 1)) x = ∑ i, T x i := by
  have hinj' : Function.Injective (fun i : Fin (k + 1) =>
      (⟨i.castSucc, (Fin.castSucc_lt_last i).ne⟩ : {j : Fin (k + 2) // j ≠ Fin.last (k + 1)})) :=
    fun i j hij => Fin.castSucc_injective _ (congrArg Subtype.val hij)
  have hli : LinearIndependent ℂ fun i : Fin (k + 1) => l i.castSucc :=
    LinearIndependent.comp (h (Fin.last (k + 1))) _ hinj'
  have hspan : Submodule.span ℂ (Set.range fun i : Fin (k + 1) => l i.castSucc) = ⊤ := by
    have hcard : Fintype.card (Fin (k + 1)) =
        Module.finrank ℂ ((Fin (k + 1) → ℂ) →ₗ[ℂ] ℂ) := by
      rw [Module.finrank_linearMap]; simp
    exact hli.span_eq_top_of_card_eq_finrank' hcard
  have hlast : l (Fin.last (k + 1)) ∈
      Submodule.span ℂ (Set.range fun i : Fin (k + 1) => l i.castSucc) := by
    rw [hspan]; trivial
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hlast
  have ha0 : ∀ i, a i ≠ 0 := by
    intro i hi
    have hind := Fintype.linearIndependent_iff.mp (h i.castSucc)
      (fun j => (Fin.snoc (fun j => -a j) 1 : Fin (k + 2) → ℂ) j) (by
        have e1 : ∑ j : {j // j ≠ i.castSucc},
            (Fin.snoc (fun j => -a j) 1 : Fin (k + 2) → ℂ) j • l j =
            ∑ j ∈ Finset.univ.erase i.castSucc,
              (Fin.snoc (fun j => -a j) 1 : Fin (k + 2) → ℂ) j • l j :=
          (Finset.sum_subtype _ (by simp)
            (fun j => (Fin.snoc (fun j => -a j) 1 : Fin (k + 2) → ℂ) j • l j)).symm
        refine e1.trans ?_
        rw [Finset.sum_erase _ (by simp [hi]), Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, neg_smul, one_smul, Finset.sum_neg_distrib]
        rw [ha]
        simp)
      ⟨Fin.last (k + 1), (Fin.castSucc_lt_last i).ne'⟩
    simp at hind
  let T0 : (Fin (k + 1) → ℂ) →ₗ[ℂ] (Fin (k + 1) → ℂ) :=
    LinearMap.pi fun i => a i • l i.castSucc
  have hT0 : ∀ x i, T0 x i = a i * l i.castSucc x := fun x i => rfl
  have hinj : Function.Injective T0 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : ∀ i : Fin (k + 1), l i.castSucc x = 0 := by
      intro i
      have h2 := congrFun hx i
      rw [hT0] at h2
      exact (mul_eq_zero.mp h2).resolve_left (ha0 i)
    have h3 : ∀ f : (Fin (k + 1) → ℂ) →ₗ[ℂ] ℂ, f x = 0 := by
      intro f
      have hf : f ∈ Submodule.span ℂ (Set.range fun i : Fin (k + 1) => l i.castSucc) := by
        rw [hspan]; trivial
      obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hf
      rw [← hb]
      simp [h1]
    funext i
    exact h3 (LinearMap.proj i)
  refine ⟨LinearEquiv.ofInjectiveEndo T0 hinj, a, ha0, fun x i => hT0 x i, fun x => ?_⟩
  rw [← ha]
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rfl

/-- The cone over the standard pants. -/
noncomputable def coneHomeo (k : ℕ) : {y : Fin (k + 1) → ℂ // (∀ i, y i ≠ 0) ∧ ∑ i, y i ≠ 0} ≃ₜ
    {c : ℂ // c ≠ 0} × Pants k where
  toFun y := (⟨y.1 0, y.2.1 0⟩, ⟨fun i => y.1 i.succ / y.1 0,
    fun i => div_ne_zero (y.2.1 _) (y.2.1 0), by
      have h := y.2.2
      rw [Fin.sum_univ_succ] at h
      have h0 := y.2.1 0
      rw [← Finset.sum_div]
      intro h2
      apply h
      field_simp at h2
      simpa using h2⟩)
  invFun p := ⟨Fin.cons p.1.1 fun i => p.1.1 * p.2.1 i, by
    refine ⟨fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · simpa using p.1.2
      · simpa using ⟨p.1.2, p.2.2.1 j⟩
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← Finset.mul_sum]
      have := mul_ne_zero p.1.2 p.2.2.2
      rwa [mul_add, mul_one] at this⟩
  left_inv y := by
    apply Subtype.ext
    funext i
    have h0 := y.2.1 0
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp only [Fin.cons_succ]
      field_simp
  right_inv p := by
    have h0 := p.1.2
    refine Prod.ext (Subtype.ext (by simp)) (Subtype.ext ?_)
    funext i
    simp only [Fin.cons_succ, Fin.cons_zero]
    field_simp
  continuous_toFun := by
    have hc : ∀ i, Continuous fun y : {y : Fin (k + 1) → ℂ // (∀ i, y i ≠ 0) ∧ ∑ i, y i ≠ 0} =>
        y.1 i := fun i => (continuous_apply i).comp continuous_subtype_val
    refine Continuous.prodMk (Continuous.subtype_mk (hc 0) _) (Continuous.subtype_mk ?_ _)
    exact continuous_pi fun i => (hc _).div (hc 0) fun y => y.2.1 0
  continuous_invFun := by
    have h1 : Continuous fun p : {c : ℂ // c ≠ 0} × Pants k => p.1.1 :=
      continuous_subtype_val.comp continuous_fst
    have h2 : ∀ i, Continuous fun p : {c : ℂ // c ≠ 0} × Pants k => p.2.1 i := fun i =>
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using h1
    · simp only [Fin.cons_succ]
      exact h1.mul (h2 j)

lemma generic_cone (l : Fin (k + 2) → ((Fin (k + 1) → ℂ) →ₗ[ℂ] ℂ))
    (h : ∀ i : Fin (k + 2), LinearIndependent ℂ fun j : {j // j ≠ i} => l j) :
    Nonempty ({x : Fin (k + 1) → ℂ // ∀ i, l i x ≠ 0} ≃ₜ {c : ℂ // c ≠ 0} × Pants k) := by
  obtain ⟨T, a, ha, hT, hl⟩ := generic_normal l h
  have key : ∀ x, (∀ i, l i x ≠ 0) ↔ ((∀ i, T x i ≠ 0) ∧ ∑ i, T x i ≠ 0) := by
    intro x
    constructor
    · intro hx
      exact ⟨fun i => by rw [hT]; exact mul_ne_zero (ha i) (hx _), by rw [← hl]; exact hx _⟩
    · rintro ⟨h1, h2⟩ i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [hl]; exact h2
      · have := h1 j
        rw [hT] at this
        exact right_ne_zero_of_mul this
  exact ⟨(T.toContinuousLinearEquiv.toHomeomorph.subtype key).trans (coneHomeo k)⟩

end

theorem OMA.solution : type_of% @OMA.S_mo_113875.main := by
  have zero_absurd : ∀ (E : EulerChar) (k N : ℕ) (M : Type) [TopologicalSpace M]
      [LocallyCompactSpace M] [T2Space M],
      Has E M 0 → IsEmpty (PantsDecomposition k M N) := by
    intro E k N M _ _ _ h
    refine ⟨fun D => ?_⟩
    have h1 := has_decomp (E := E) D
    have h2 : (-1 : ℤ) ^ k * N = 0 := h1.2.symm.trans h.2
    have h3 : (N : ℤ) ≠ 0 := by exact_mod_cast D.pos.ne'
    exact mul_ne_zero (pow_ne_zero k (by norm_num)) h3 h2
  refine ⟨fun k l h => generic_cone l h, fun E k => has_pants k, ?_, ?_, ?_⟩
  · rintro E k N M _ _ _ ⟨D⟩
    have h1 := has_decomp (E := E) D
    refine ⟨h1.1, h1.2, ?_⟩
    rw [h1.2, ← mul_assoc, ← mul_pow]
    have : (0 : ℤ) < N := by exact_mod_cast D.pos
    simpa using this
  · intro E k N Y _ _ _ hY
    refine zero_absurd E k N _ ?_
    have := (has_circle (E := E)).prod (Y := Y) (m := E.e Y) ⟨hY, rfl⟩
    rwa [zero_mul] at this
  · intro E k N d hd
    refine zero_absurd E k N _ ?_
    have := has_pi (has_circle (E := E)) d
    rwa [zero_pow hd.ne'] at this
