import OMAStatements.S_mo_168643

open OMA.S_mo_168643 DirectSum

namespace OMA.P168643

universe u v

section Lift

variable {K : Type u} [Field K] {E : Type v} [Ring E] [Algebra K E]
variable (𝒢 : ℤ × ℤ → Submodule K E) [GradedAlgebra 𝒢]

/-- the component of bidegree `p` -/
noncomputable def pr (p : ℤ × ℤ) : E →ₗ[K] E where
  toFun x := (decompose 𝒢 x p : E)
  map_add' x y := by rw [decompose_add]; rfl
  map_smul' r x := by rw [decompose_smul]; rfl

theorem pr_mem (p : ℤ × ℤ) (x : E) : pr 𝒢 p x ∈ 𝒢 p := (decompose 𝒢 x p).2

theorem pr_same {p : ℤ × ℤ} {x : E} (h : x ∈ 𝒢 p) : pr 𝒢 p x = x := decompose_of_mem_same 𝒢 h

theorem pr_ne {p q : ℤ × ℤ} {x : E} (h : x ∈ 𝒢 p) (hpq : p ≠ q) : pr 𝒢 q x = 0 := decompose_of_mem_ne 𝒢 h hpq

theorem sum_pr (x : E) : ∃ s : Finset (ℤ × ℤ), ∑ p ∈ s, pr 𝒢 p x = x := by
  classical
  exact ⟨_, sum_support_decompose 𝒢 x⟩

/-- an element is in a submodule if its components are -/
theorem mem_of_pr {S : Submodule K E} {x : E} (h : ∀ p, pr 𝒢 p x ∈ S) : x ∈ S := by
  obtain ⟨s, hs⟩ := sum_pr 𝒢 x
  rw [← hs]; exact S.sum_mem fun p _ => h p

variable {𝒢} {d : E →ₗ[K] E}

theorem pr_d (hd : ∀ i w, ∀ x ∈ 𝒢 (i, w), d x ∈ 𝒢 (i + 1, w)) (i w : ℤ) (x : E) :
    pr 𝒢 (i + 1, w) (d x) = d (pr 𝒢 (i, w) x) := by
  induction x using Decomposition.inductionOn 𝒢 with
  | zero => simp
  | @homogeneous p m =>
    obtain ⟨j, v⟩ := p
    by_cases h : (j, v) = (i, w)
    · rw [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [pr_same 𝒢 (hd _ _ _ m.2), pr_same 𝒢 m.2]
    · rw [pr_ne 𝒢 m.2 h, map_zero, pr_ne 𝒢 (hd _ _ _ m.2)]
      intro e
      rw [Prod.mk.injEq] at e
      exact h (by rw [Prod.mk.injEq]; exact ⟨by omega, e.2⟩)
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem pr_d' (hd : ∀ i w, ∀ x ∈ 𝒢 (i, w), d x ∈ 𝒢 (i + 1, w)) (i w : ℤ) (x : E) :
    pr 𝒢 (i, w) (d x) = d (pr 𝒢 (i - 1, w) x) := by
  have := pr_d hd (i - 1) w x
  rwa [sub_add_cancel] at this

theorem mulmem {i w j v : ℤ} {x y : E} (hx : x ∈ 𝒢 (i, w)) (hy : y ∈ 𝒢 (j, v)) : x * y ∈ 𝒢 (i + j, w + v) := by
  have h : x * y ∈ 𝒢 ((i, w) + (j, v)) := SetLike.GradedMul.mul_mem hx hy
  exact h

variable (𝒢 d)

/-- the subalgebra: weight at least the degree, and only cocycles if they are equal -/
noncomputable def Bs : Submodule K E where
  carrier := {x | ∀ i w, (w < i → pr 𝒢 (i, w) x = 0) ∧ (i = w → d (pr 𝒢 (i, w) x) = 0)}
  zero_mem' i w := by simp
  add_mem' {x y} hx hy i w := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [map_add, (hx i w).1 h, (hy i w).1 h, add_zero]
    · rw [map_add, map_add, (hx i w).2 h, (hy i w).2 h, add_zero]
  smul_mem' r x hx i w := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [map_smul, (hx i w).1 h, smul_zero]
    · rw [map_smul, map_smul, (hx i w).2 h, smul_zero]

/-- the ideal: weight greater than the degree, or exact -/
noncomputable def Js : Submodule K E where
  carrier := {x | ∀ i w, (w < i → pr 𝒢 (i, w) x = 0) ∧ (i = w → ∃ y, d y = pr 𝒢 (i, w) x)}
  zero_mem' i w := ⟨fun _ => map_zero _, fun _ => ⟨0, by simp⟩⟩
  add_mem' {x y} hx hy i w := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [map_add, (hx i w).1 h, (hy i w).1 h, add_zero]
    · obtain ⟨a, ha⟩ := (hx i w).2 h
      obtain ⟨b, hb⟩ := (hy i w).2 h
      exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
  smul_mem' r x hx i w := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [map_smul, (hx i w).1 h, smul_zero]
    · obtain ⟨a, ha⟩ := (hx i w).2 h
      exact ⟨r • a, by rw [map_smul, map_smul, ha]⟩

variable {𝒢 d}

/-- homogeneous elements of `Bs` -/
theorem hB {i w : ℤ} {x : E} (hx : x ∈ 𝒢 (i, w)) (h1 : i ≤ w) (h2 : i = w → d x = 0) : x ∈ Bs 𝒢 d := by
  intro j v
  by_cases h : (i, w) = (j, v)
  · rw [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [pr_same 𝒢 hx]
    exact ⟨fun h => by omega, h2⟩
  · rw [pr_ne 𝒢 hx h]; simp

theorem hJ {i w : ℤ} {x : E} (hx : x ∈ 𝒢 (i, w)) (h1 : i ≤ w) (h2 : i = w → ∃ y, d y = x) : x ∈ Js 𝒢 d := by
  intro j v
  by_cases h : (i, w) = (j, v)
  · rw [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [pr_same 𝒢 hx]
    exact ⟨fun h => by omega, h2⟩
  · rw [pr_ne 𝒢 hx h]; exact ⟨fun _ => rfl, fun _ => ⟨0, by simp⟩⟩

theorem prB {x : E} (hx : x ∈ Bs 𝒢 d) (p : ℤ × ℤ) : pr 𝒢 p x ∈ Bs 𝒢 d := by
  obtain ⟨i, w⟩ := p
  by_cases h : w < i
  · rw [(hx i w).1 h]; exact zero_mem _
  · exact hB (pr_mem 𝒢 _ x) (by omega) (hx i w).2

theorem prJ {x : E} (hx : x ∈ Js 𝒢 d) (p : ℤ × ℤ) : pr 𝒢 p x ∈ Js 𝒢 d := by
  obtain ⟨i, w⟩ := p
  by_cases h : w < i
  · rw [(hx i w).1 h]; exact zero_mem _
  · exact hJ (pr_mem 𝒢 _ x) (by omega) (hx i w).2

/-- closure under products can be checked on components -/
theorem mul_of_pr {S : Submodule K E} {x y : E} (h : ∀ p q, pr 𝒢 p x * pr 𝒢 q y ∈ S) : x * y ∈ S := by
  obtain ⟨s, hs⟩ := sum_pr 𝒢 x
  obtain ⟨t, ht⟩ := sum_pr 𝒢 y
  rw [← hs, ← ht, Finset.sum_mul_sum]
  exact S.sum_mem fun p _ => S.sum_mem fun q _ => h p q

variable {𝒜 : ℤ → Submodule K E}

theorem formal (hdd : ∀ x, d (d x) = 0)
    (hL : ∀ i, ∀ x ∈ 𝒜 i, ∀ y, d (x * y) = d x * y + i.negOnePow • (x * d y))
    (hA : ∀ i w, 𝒢 (i, w) ≤ 𝒜 i) (hd : ∀ i w, ∀ x ∈ 𝒢 (i, w), d x ∈ 𝒢 (i + 1, w))
    (hp : ∀ i w, w ≠ i → ∀ x ∈ 𝒢 (i, w), d x = 0 → ∃ y, d y = x) : Formal 𝒜 d := by
  have d1 : d 1 = 0 := by
    have := hL 0 1 (hA 0 0 (SetLike.GradedOne.one_mem (A := 𝒢))) 1
    simpa using this
  have hmulB : ∀ x ∈ Bs 𝒢 d, ∀ y ∈ Bs 𝒢 d, x * y ∈ Bs 𝒢 d := by
    intro x hx y hy
    refine mul_of_pr (𝒢 := 𝒢) fun p q => ?_
    obtain ⟨i, w⟩ := p
    obtain ⟨j, v⟩ := q
    by_cases h1 : w < i
    · rw [(hx i w).1 h1, zero_mul]; exact zero_mem _
    by_cases h2 : v < j
    · rw [(hy j v).1 h2, mul_zero]; exact zero_mem _
    refine hB (i := i + j) (w := w + v) (mulmem (pr_mem 𝒢 _ x) (pr_mem 𝒢 _ y)) (by omega) fun h => ?_
    rw [hL i _ (hA i w (pr_mem 𝒢 _ x)), (hx i w).2 (by omega), (hy j v).2 (by omega), zero_mul, mul_zero, smul_zero, add_zero]
  let B : Subalgebra K E := (Bs 𝒢 d).toSubalgebra (hB (i := 0) (w := 0) (SetLike.GradedOne.one_mem (A := 𝒢)) le_rfl fun _ => d1)
    fun x y hx hy => hmulB x hx y hy
  have hBm : ∀ x, x ∈ B ↔ x ∈ Bs 𝒢 d := fun x => Iff.rfl
  -- exact components
  have hex : ∀ i w x, (∃ y, d y = pr 𝒢 (i, w) x) → ∃ y ∈ 𝒢 (i - 1, w), d y = pr 𝒢 (i, w) x := by
    rintro i w x ⟨y, hy⟩
    refine ⟨pr 𝒢 (i - 1, w) y, pr_mem 𝒢 _ y, ?_⟩
    rw [← pr_d' hd, hy, pr_same 𝒢 (pr_mem 𝒢 _ x)]
  refine ⟨B, Js 𝒢 d, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx i w
    refine ⟨(hx i w).1, fun h => ?_⟩
    obtain ⟨y, hy⟩ := (hx i w).2 h
    rw [← hy, hdd]
  · intro x hx b hb
    constructor
    · refine mul_of_pr (𝒢 := 𝒢) fun p q => ?_
      obtain ⟨i, w⟩ := p
      obtain ⟨j, v⟩ := q
      by_cases h1 : w < i
      · rw [(hx i w).1 h1, zero_mul]; exact zero_mem _
      by_cases h2 : v < j
      · rw [(hb j v).1 h2, mul_zero]; exact zero_mem _
      refine hJ (i := i + j) (w := w + v) (mulmem (pr_mem 𝒢 _ x) (pr_mem 𝒢 _ b)) (by omega) fun h => ?_
      obtain ⟨u, hu, hud⟩ := hex i w x ((hx i w).2 (by omega))
      refine ⟨u * pr 𝒢 (j, v) b, ?_⟩
      rw [hL _ _ (hA _ _ hu), hud, (hb j v).2 (by omega), mul_zero, smul_zero, add_zero]
    · refine mul_of_pr (𝒢 := 𝒢) fun p q => ?_
      obtain ⟨j, v⟩ := p
      obtain ⟨i, w⟩ := q
      by_cases h1 : w < i
      · rw [(hx i w).1 h1, mul_zero]; exact zero_mem _
      by_cases h2 : v < j
      · rw [(hb j v).1 h2, zero_mul]; exact zero_mem _
      refine hJ (i := j + i) (w := v + w) (mulmem (pr_mem 𝒢 _ b) (pr_mem 𝒢 _ x)) (by omega) fun h => ?_
      obtain ⟨u, hu, hud⟩ := hex i w x ((hx i w).2 (by omega))
      have e : d (pr 𝒢 (j, v) b * u) = j.negOnePow • (pr 𝒢 (j, v) b * pr 𝒢 (i, w) x) := by
        rw [hL _ _ (hA _ _ (pr_mem 𝒢 _ b)), hud, (hb j v).2 (by omega), zero_mul, zero_add]
      rcases Int.units_eq_one_or j.negOnePow with hs | hs
      · exact ⟨_, by rw [e, hs, one_smul]⟩
      · refine ⟨-(pr 𝒢 (j, v) b * u), ?_⟩
        rw [map_neg, e, hs, Units.neg_smul, one_smul, neg_neg]
  · intro b hb
    refine mem_of_pr 𝒢 fun p => ?_
    exact Submodule.mem_iSup_of_mem p.1 ⟨prB hb p, hA p.1 p.2 (pr_mem 𝒢 _ b)⟩
  · intro b hb
    refine mem_of_pr 𝒢 fun p => ?_
    exact Submodule.mem_iSup_of_mem p.1 ⟨prJ hb p, hA p.1 p.2 (pr_mem 𝒢 _ b)⟩
  · intro b hb i w
    rw [pr_d' hd]
    refine ⟨fun h => ?_, fun _ => ⟨_, rfl⟩⟩
    by_cases h1 : w < i - 1
    · rw [(hb _ _).1 h1, map_zero]
    · exact (hb _ _).2 (by omega)
  · intro x hx
    have hc : ∀ i w, d (pr 𝒢 (i, w) x) = 0 := fun i w => by rw [← pr_d hd, hx, map_zero]
    obtain ⟨s, hs⟩ := sum_pr 𝒢 x
    refine ⟨∑ p ∈ s with p.1 = p.2, pr 𝒢 p x, ?_, ?_, ?_⟩
    · refine (Bs 𝒢 d).sum_mem fun p hp => ?_
      have := (Finset.mem_filter.mp hp).2
      exact hB (i := p.1) (w := p.2) (pr_mem 𝒢 _ x) this.le fun _ => hc _ _
    · rw [map_sum]; exact Finset.sum_eq_zero fun p _ => hc p.1 p.2
    · have e : x - ∑ p ∈ s with p.1 = p.2, pr 𝒢 p x = ∑ p ∈ s with ¬ p.1 = p.2, pr 𝒢 p x := by
        rw [sub_eq_iff_eq_add']
        rw [Finset.sum_filter_add_sum_filter_not, hs]
      have : (∑ p ∈ s with ¬ p.1 = p.2, pr 𝒢 p x) ∈ LinearMap.range d := by
        refine Submodule.sum_mem _ fun p hpp => ?_
        obtain ⟨y, hy⟩ := hp p.1 p.2 (fun h => (Finset.mem_filter.mp hpp).2 h.symm) _ (pr_mem 𝒢 _ x) (hc _ _)
        exact ⟨y, hy⟩
      obtain ⟨y, hy⟩ := this
      exact ⟨y, by rw [e, hy]⟩
  · rintro b hb ⟨y, hy⟩
    obtain ⟨s, hs⟩ := sum_pr 𝒢 y
    refine ⟨∑ p ∈ s with p.1 < p.2, pr 𝒢 p y, ?_, ?_⟩
    · refine (Bs 𝒢 d).sum_mem fun p hp => ?_
      have := (Finset.mem_filter.mp hp).2
      exact hB (i := p.1) (w := p.2) (pr_mem 𝒢 _ y) this.le fun h => by omega
    · have h0 : ∑ p ∈ s with ¬ p.1 < p.2, d (pr 𝒢 p y) = 0 := by
        refine Finset.sum_eq_zero fun p hpp => ?_
        have := (Finset.mem_filter.mp hpp).2
        have e : d (pr 𝒢 p y) = pr 𝒢 (p.1 + 1, p.2) b := by rw [← hy, pr_d hd]
        rw [e, (hb _ _).1 (by omega)]
      rw [map_sum, ← add_zero (∑ p ∈ s with p.1 < p.2, d (pr 𝒢 p y)), ← h0, Finset.sum_filter_add_sum_filter_not, ← map_sum, hs, hy]
  · intro x hx hdx
    have : x ∈ (Js 𝒢 d).map d := by
      refine mem_of_pr 𝒢 fun p => ?_
      obtain ⟨i, w⟩ := p
      by_cases h1 : w < i
      · rw [(hx i w).1 h1]; exact zero_mem _
      have he : ∃ y, d y = pr 𝒢 (i, w) x := by
        by_cases h2 : i = w
        · exact (hx i w).2 h2
        · exact hp i w (fun h => h2 h.symm) _ (pr_mem 𝒢 _ x) (by rw [← pr_d hd, hdx, map_zero])
      obtain ⟨u, hu, hud⟩ := hex i w x he
      exact ⟨u, hJ hu (by omega) (fun h => by omega), hud⟩
    obtain ⟨y, hy, hyx⟩ := this
    exact ⟨y, hy, hyx⟩

/-- components of an element of degree `i` have degree `i` -/
theorem pr_deg [GradedAlgebra 𝒜] (hA : ∀ i w, 𝒢 (i, w) ≤ 𝒜 i) {i : ℤ} {x : E} (hx : x ∈ 𝒜 i) (p : ℤ × ℤ) (hp : p.1 ≠ i) :
    pr 𝒢 p x = 0 := by
  obtain ⟨s, hs⟩ := sum_pr 𝒢 x
  have e1 : ∀ q : ℤ × ℤ, (decompose 𝒜 (pr 𝒢 q x) i : E) = if q.1 = i then pr 𝒢 q x else 0 := by
    intro q
    split_ifs with h
    · exact decompose_of_mem_same 𝒜 (h ▸ hA q.1 q.2 (pr_mem 𝒢 q x))
    · exact decompose_of_mem_ne 𝒜 (hA q.1 q.2 (pr_mem 𝒢 q x)) h
  have e2 : x = ∑ q ∈ s, if q.1 = i then pr 𝒢 q x else 0 := by
    calc x = (decompose 𝒜 x i : E) := (decompose_of_mem_same 𝒜 hx).symm
      _ = (decompose 𝒜 (∑ q ∈ s, pr 𝒢 q x) i : E) := by rw [hs]
      _ = _ := by
        rw [decompose_sum, DFinsupp.finset_sum_apply, AddSubmonoidClass.coe_finset_sum]
        exact Finset.sum_congr rfl fun q _ => e1 q
  rw [e2, map_sum]
  refine Finset.sum_eq_zero fun q _ => ?_
  split_ifs with h
  · exact pr_ne 𝒢 (pr_mem 𝒢 q x) (by rintro rfl; exact hp h)
  · exact map_zero _

end Lift

/-! ### The example: basis 1, a, b, a², ab with d b = a² -/

section Ex

variable (K : Type u) [Field K]

def Ex : Type u := Fin 5 → K

instance : AddCommGroup (Ex K) := inferInstanceAs (AddCommGroup (Fin 5 → K))
instance : Module K (Ex K) := inferInstanceAs (Module K (Fin 5 → K))

variable {K}

theorem ex_ext {x y : Ex K} (h : ∀ i, x i = y i) : x = y := funext h

def mulE (x y : Ex K) : Ex K :=
  ![x 0 * y 0, x 0 * y 1 + x 1 * y 0, x 0 * y 2 + x 2 * y 0, x 0 * y 3 + x 3 * y 0 + x 1 * y 1,
    x 0 * y 4 + x 4 * y 0 + x 1 * y 2]

def oneE : Ex K := ![1, 0, 0, 0, 0]

theorem addE (x y : Ex K) (i : Fin 5) : (x + y) i = x i + y i := rfl
theorem smulE (r : K) (x : Ex K) (i : Fin 5) : (r • x) i = r * x i := rfl
theorem zeroE (i : Fin 5) : (0 : Ex K) i = 0 := rfl

instance : Ring (Ex K) :=
  { (inferInstance : AddCommGroup (Ex K)) with
    mul := mulE
    one := oneE
    zero_mul := fun x => ex_ext fun i => by
      change mulE 0 x i = 0
      fin_cases i <;> simp [mulE, zeroE]
    mul_zero := fun x => ex_ext fun i => by
      change mulE x 0 i = 0
      fin_cases i <;> simp [mulE, zeroE]
    one_mul := fun x => ex_ext fun i => by
      change mulE oneE x i = x i
      fin_cases i <;> simp [mulE, oneE]
    mul_one := fun x => ex_ext fun i => by
      change mulE x oneE i = x i
      fin_cases i <;> simp [mulE, oneE]
    mul_assoc := fun x y z => ex_ext fun i => by
      change mulE (mulE x y) z i = mulE x (mulE y z) i
      fin_cases i <;> simp [mulE] <;> ring
    left_distrib := fun x y z => ex_ext fun i => by
      change mulE x (y + z) i = mulE x y i + mulE x z i
      fin_cases i <;> simp [mulE, addE] <;> ring
    right_distrib := fun x y z => ex_ext fun i => by
      change mulE (x + y) z i = mulE x z i + mulE y z i
      fin_cases i <;> simp [mulE, addE] <;> ring }

theorem mul_def (x y : Ex K) : x * y = mulE x y := rfl
theorem one_def : (1 : Ex K) = oneE := rfl

instance : Algebra K (Ex K) :=
  Algebra.ofModule
    (fun r x y => ex_ext fun i => by
      rw [smulE, mul_def, mul_def]
      fin_cases i <;> simp [mulE, smulE] <;> ring)
    (fun r x y => ex_ext fun i => by
      rw [smulE, mul_def, mul_def]
      fin_cases i <;> simp [mulE, smulE] <;> ring)

theorem ex5 {x y : Ex K} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) (h3 : x 3 = y 3) (h4 : x 4 = y 4) : x = y :=
  ex_ext fun i => by fin_cases i; exacts [h0, h1, h2, h3, h4]

theorem m0 (x y : Ex K) : (x * y) 0 = x 0 * y 0 := rfl
theorem m1 (x y : Ex K) : (x * y) 1 = x 0 * y 1 + x 1 * y 0 := rfl
theorem m2 (x y : Ex K) : (x * y) 2 = x 0 * y 2 + x 2 * y 0 := rfl
theorem m3 (x y : Ex K) : (x * y) 3 = x 0 * y 3 + x 3 * y 0 + x 1 * y 1 := rfl
theorem m4 (x y : Ex K) : (x * y) 4 = x 0 * y 4 + x 4 * y 0 + x 1 * y 2 := rfl

def deg : Fin 5 → ℤ := ![0, 1, 1, 2, 2]

variable (K)

/-- the grading of the example -/
def gr (i : ℤ) : Submodule K (Ex K) where
  carrier := {x | ∀ k, deg k ≠ i → x k = 0}
  zero_mem' _ _ := rfl
  add_mem' {x y} hx hy k hk := by rw [addE, hx k hk, hy k hk, add_zero]
  smul_mem' r x hx k hk := by rw [smulE, hx k hk, mul_zero]

variable {K}

def sg (k : Fin 5) (r : K) : Ex K := (Pi.single k r : Fin 5 → K)

theorem sg_mem (k : Fin 5) (r : K) : sg k r ∈ gr K (deg k) := by
  intro l hl
  have hkl : l ≠ k := fun e => hl (by rw [e])
  exact Pi.single_eq_of_ne (M := fun _ : Fin 5 => K) hkl r

theorem sum_sg (x : Ex K) : ∑ k, sg k (x k) = x := Finset.univ_sum_single (fun k => x k)

theorem gr_mul {i j : ℤ} {x y : Ex K} (hx : x ∈ gr K i) (hy : y ∈ gr K j) : x * y ∈ gr K (i + j) := by
  have key : ∀ a b, deg a + deg b ≠ i + j → x a * y b = 0 := by
    intro a b h
    by_cases h1 : deg a = i
    · rw [hy b (by omega), mul_zero]
    · rw [hx a h1, zero_mul]
  intro k hk
  rw [mul_def]
  have k0 := key 0; have k1 := key 1; have k2 := key 2; have k3 := key 3; have k4 := key 4
  fin_cases k
  · change x 0 * y 0 = 0
    exact k0 0 hk
  · change x 0 * y 1 + x 1 * y 0 = 0
    rw [k0 1 hk, k1 0 hk, add_zero]
  · change x 0 * y 2 + x 2 * y 0 = 0
    rw [k0 2 hk, k2 0 hk, add_zero]
  · change x 0 * y 3 + x 3 * y 0 + x 1 * y 1 = 0
    rw [k0 3 hk, k3 0 hk, k1 1 hk, add_zero, add_zero]
  · change x 0 * y 4 + x 4 * y 0 + x 1 * y 2 = 0
    rw [k0 4 hk, k4 0 hk, k1 2 hk, add_zero, add_zero]

theorem of_eq {i j : ℤ} {y : Ex K} (hi : y ∈ gr K i) (hj : y ∈ gr K j) :
    DirectSum.of (fun i => gr K i) i ⟨y, hi⟩ = DirectSum.of (fun i => gr K i) j ⟨y, hj⟩ := by
  by_cases h : i = j
  · subst h; rfl
  · have : y = 0 := ex_ext fun k => by
      by_cases hk : deg k = i
      · exact hj k (by omega)
      · exact hi k hk
    subst this
    have e1 : (⟨0, hi⟩ : gr K i) = 0 := rfl
    have e2 : (⟨0, hj⟩ : gr K j) = 0 := rfl
    rw [e1, e2, map_zero, map_zero]

noncomputable def dec : Ex K →+ ⨁ i, gr K i where
  toFun x := ∑ k, DirectSum.of (fun i => gr K i) (deg k) ⟨sg k (x k), sg_mem k _⟩
  map_zero' := Finset.sum_eq_zero fun k _ => by
    have : (⟨sg k ((0 : Ex K) k), sg_mem k _⟩ : gr K (deg k)) = 0 := Subtype.ext (Pi.single_zero k)
    rw [this, map_zero]
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← map_add]
    congr 1
    refine Subtype.ext ?_
    change (Pi.single k (x k + y k) : Fin 5 → K) = Pi.single k (x k) + Pi.single k (y k)
    exact Pi.single_add (f := fun _ : Fin 5 => K) k (x k) (y k)

noncomputable instance : GradedAlgebra (gr K) where
  one_mem := by
    intro k hk
    rw [one_def]
    fin_cases k
    · exact absurd rfl hk
    all_goals rfl
  mul_mem _ _ _ _ hx hy := gr_mul hx hy
  toDecomposition := Decomposition.ofAddHom _ dec
    (by
      ext1 x
      change DirectSum.coeAddMonoidHom (gr K) (∑ k, DirectSum.of (fun i => gr K i) (deg k) ⟨sg k (x k), sg_mem k _⟩) = x
      rw [map_sum]
      simp only [DirectSum.coeAddMonoidHom_of]
      exact sum_sg x)
    (by
      ext1 i
      ext1 ⟨x, hx⟩
      change dec (DirectSum.coeAddMonoidHom (gr K) (DirectSum.of (fun i => gr K i) i ⟨x, hx⟩)) = DirectSum.of (fun i => gr K i) i ⟨x, hx⟩
      rw [DirectSum.coeAddMonoidHom_of]
      change ∑ k, DirectSum.of (fun i => gr K i) (deg k) ⟨sg k (x k), sg_mem k _⟩ = _
      have hk : ∀ k, sg k (x k) ∈ gr K i := by
        intro k
        by_cases h : deg k = i
        · exact h ▸ sg_mem k _
        · rw [hx k h]
          have : sg k (0 : K) = 0 := Pi.single_zero k
          rw [this]; exact zero_mem _
      rw [Finset.sum_congr rfl fun k _ => of_eq (sg_mem k (x k)) (hk k), ← map_sum]
      congr 1
      refine Subtype.ext ?_
      rw [AddSubmonoidClass.coe_finset_sum]
      exact sum_sg x)

/-- the differential -/
def dF (x : Ex K) : Ex K := ![0, 0, 0, x 2, 0]

theorem f0 (x : Ex K) : dF x 0 = 0 := rfl
theorem f1 (x : Ex K) : dF x 1 = 0 := rfl
theorem f2 (x : Ex K) : dF x 2 = 0 := rfl
theorem f3 (x : Ex K) : dF x 3 = x 2 := rfl
theorem f4 (x : Ex K) : dF x 4 = 0 := rfl

def dE : Ex K →ₗ[K] Ex K where
  toFun := dF
  map_add' x y := by
    apply ex5 <;> simp only [addE, f0, f1, f2, f3, f4, add_zero]
  map_smul' r x := by
    apply ex5 <;> simp only [RingHom.id_apply, smulE, f0, f1, f2, f3, f4, mul_zero]

theorem d0 (x : Ex K) : dE x 0 = 0 := rfl
theorem d1 (x : Ex K) : dE x 1 = 0 := rfl
theorem d2 (x : Ex K) : dE x 2 = 0 := rfl
theorem d3 (x : Ex K) : dE x 3 = x 2 := rfl
theorem d4 (x : Ex K) : dE x 4 = 0 := rfl

theorem ex_dga : IsDGA (gr K) (dE (K := K)) := by
  refine ⟨⟨inferInstance⟩, fun x => ?_, fun i x hx k hk => ?_, fun i x hx y => ?_⟩
  · apply ex5 <;> simp only [d0, d1, d2, d3, d4, zeroE]
  · fin_cases k
    · rfl
    · rfl
    · rfl
    · exact hx 2 (by change (1 : ℤ) ≠ i; change (2 : ℤ) ≠ i + 1 at hk; omega)
    · rfl
  · have h0 : i ≠ 0 → x 0 = 0 := fun h => hx 0 (fun e => h e.symm)
    have h1 : i ≠ 1 → x 1 = 0 := fun h => hx 1 (fun e => h e.symm)
    have h2 : i ≠ 1 → x 2 = 0 := fun h => hx 2 (fun e => h e.symm)
    by_cases hi0 : i = 0
    · subst hi0
      have a1 := h1 (by decide); have a2 := h2 (by decide)
      rw [Int.negOnePow_zero, one_smul]
      apply ex5 <;> simp only [addE, m0, m1, m2, m3, m4, d0, d1, d2, d3, d4, a1, a2] <;> ring
    · have a0 := h0 hi0
      by_cases hi1 : i = 1
      · subst hi1
        rw [Int.negOnePow_one, Units.neg_smul, one_smul]
        have hn : ∀ (z : Ex K) (k : Fin 5), (-z) k = - z k := fun _ _ => rfl
        apply ex5 <;> simp only [addE, hn, m0, m1, m2, m3, m4, d0, d1, d2, d3, d4, a0] <;> ring
      · have a1 := h1 hi1; have a2 := h2 hi1
        have e : x * dE y = 0 := by
          apply ex5 <;> simp only [m0, m1, m2, m3, m4, d0, d1, d2, d3, d4, a0, a1, zeroE] <;> ring
        rw [e, smul_zero, add_zero]
        apply ex5 <;> simp only [m0, m1, m2, m3, m4, d0, d1, d2, d3, d4, a0, a1, a2] <;> ring

theorem no_lift (𝒢 : ℤ × ℤ → Submodule K (Ex K)) (h : PureLift (gr K) dE 𝒢) : False := by
  obtain ⟨⟨_⟩, hA, hd, hp⟩ := h
  let a : Ex K := sg 1 1
  let b : Ex K := sg 2 1
  -- cocycles of degree 1 are in bidegree (1, 1)
  have h1 : ∀ x : Ex K, x ∈ gr K 1 → dE x = 0 → ∀ w, w ≠ 1 → pr 𝒢 (1, w) x = 0 := by
    intro x hx hdx w hw
    obtain ⟨y, hy⟩ := hp 1 w hw _ (pr_mem 𝒢 _ x) (by rw [← pr_d hd, hdx, map_zero])
    have hm := hA 1 w (pr_mem 𝒢 (1, w) x)
    rw [← hy] at hm ⊢
    have h3 : (dE y) 3 = 0 := hm 3 (by decide)
    refine ex_ext fun k => ?_
    fin_cases k
    · rfl
    · rfl
    · rfl
    · exact h3
    · rfl
  -- an element of degree 1 is determined by its components of degree 1
  have h2 : ∀ x : Ex K, x ∈ gr K 1 → ∀ w₀, (∀ w, w ≠ w₀ → pr 𝒢 (1, w) x = 0) → x ∈ 𝒢 (1, w₀) := by
    intro x hx w₀ hw
    refine mem_of_pr 𝒢 fun p => ?_
    obtain ⟨i, w⟩ := p
    by_cases hi : i = 1
    · subst hi
      by_cases hw0 : w = w₀
      · subst hw0; exact pr_mem 𝒢 _ x
      · rw [hw w hw0]; exact zero_mem _
    · rw [pr_deg hA hx (i, w) hi]; exact zero_mem _
  have ha1 : a ∈ gr K 1 := sg_mem 1 1
  have hb1 : b ∈ gr K 1 := sg_mem 2 1
  have a0 : a 0 = 0 := rfl
  have a1 : a 1 = 1 := rfl
  have a2 : a 2 = 0 := rfl
  have a3 : a 3 = 0 := rfl
  have a4 : a 4 = 0 := rfl
  have b2 : b 2 = 1 := rfl
  have da : dE a = 0 := by apply ex5 <;> rfl
  have ha : a ∈ 𝒢 (1, 1) := h2 a ha1 1 (h1 a ha1 da)
  have hdb : dE b = a * a := by
    apply ex5 <;> simp only [m0, m1, m2, m3, m4, d0, d1, d2, d3, d4, a0, a1, a2, a3, a4, b2] <;> ring
  have haa : a * a ∈ 𝒢 (2, 2) := SetLike.GradedMul.mul_mem ha ha
  -- the component of weight 1 of b is a multiple of a
  set c := pr 𝒢 (1, 1) b with hc
  have dc : dE c = 0 := by
    rw [hc, ← pr_d hd, hdb]
    exact pr_ne 𝒢 haa (by decide)
  have hc2 : c 2 = 0 := congrFun dc 3
  have hc1 : c ∈ gr K 1 := hA 1 1 (pr_mem 𝒢 _ b)
  have hb' : b - c ∈ 𝒢 (1, 2) := by
    refine h2 _ (Submodule.sub_mem _ hb1 hc1) 2 fun w hw => ?_
    rw [map_sub]
    by_cases hw1 : w = 1
    · subst hw1
      rw [hc, pr_same 𝒢 (pr_mem 𝒢 _ b), sub_self]
    · rw [pr_ne 𝒢 (pr_mem 𝒢 (1, 1) b) (by rw [Ne, Prod.mk.injEq]; omega), sub_zero]
      have e1 : dE (pr 𝒢 (1, w) b) = 0 := by
        rw [← pr_d hd, hdb]
        exact pr_ne 𝒢 haa (by rw [Ne, Prod.mk.injEq]; omega)
      have e2 := h1 _ (hA 1 w (pr_mem 𝒢 _ b)) e1 w hw1
      rwa [pr_same 𝒢 (pr_mem 𝒢 _ b)] at e2
  have ht : a * (b - c) ∈ 𝒢 (2, 3) := SetLike.GradedMul.mul_mem ha hb'
  have hdt : dE (a * (b - c)) = 0 := by
    apply ex5 <;> simp only [m2, d0, d1, d2, d3, d4, a0, a2, zeroE] <;> ring
  obtain ⟨y, hy⟩ := hp 2 3 (by decide) _ ht hdt
  have h4 : (dE y) 4 = (a * (b - c)) 4 := by rw [hy]
  have h5 : (a * (b - c)) 4 = 1 := by
    have e : (b - c) 2 = 1 := by
      change b 2 - c 2 = 1
      rw [hc2, sub_zero]; rfl
    change a 0 * (b - c) 4 + a 4 * (b - c) 0 + a 1 * (b - c) 2 = 1
    rw [e, a0, a4, a1]; ring
  rw [h5] at h4
  exact zero_ne_one h4

end Ex

end OMA.P168643

open OMA.P168643 in
theorem OMA.solution : type_of% @OMA.S_mo_168643.main := by
  refine ⟨?_, ?_⟩
  · rintro K _ E _ _ 𝒜 d 𝒢 ⟨_, hdd, _, hL⟩ ⟨⟨_⟩, hA, hd, hp⟩
    exact formal hdd hL hA hd hp
  · intro K _
    refine ⟨Ex K, inferInstance, inferInstance, gr K, dE, ?_, ex_dga, fun ⟨𝒢, h⟩ => no_lift 𝒢 h⟩
    have : Module.finrank K (Fin 5 → K) = 5 := by simp
    exact this
