import OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open CategoryTheory AlgebraicTopology Simplicial Opposite
open scoped BigOperators

namespace OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1

noncomputable section

private def K3 : SSet.{0} where
  obj n :=
    { c : (⦋3⦌ ⟶ n.unop) → ℤ //
      (∀ v, ¬ Function.Injective v.toOrderHom → c v = 0) ∧
      (∀ w : ⦋4⦌ ⟶ n.unop,
        ∑ i : Fin 5, (-1 : ℤ) ^ i.val * c (SimplexCategory.δ (n := 3) i ≫ w) = 0) }
  map f := TypeCat.ofHom fun c =>
    ⟨fun v => c.1 (v ≫ f.unop),
      fun v hv => c.2.1 (v ≫ f.unop) (fun h => hv (fun a b hab => h (by
        change f.unop.toOrderHom (v.toOrderHom a) = f.unop.toOrderHom (v.toOrderHom b)
        rw [hab]))),
      fun w => by
        have h := c.2.2 (w ≫ f.unop)
        simpa [Category.assoc] using h⟩

private abbrev Z := AddCommGrpCat.of ℤ

private abbrev KHom (k : ℕ) := SSet.homology (C := AddCommGrpCat.{0}) K3 Z k

private abbrev Cube (p q r : ℕ) :=
  { a : Fin (p + 1) → Fin (q + 1) → Fin (r + 1) → ℤ //
    (∀ j k, a 0 j k = 0) ∧ (∀ i k, a i 0 k = 0) ∧ (∀ i j, a i j 0 = 0) }

private def box {P Q R : Type} (a : P → Q → R → ℤ)
    (i₀ i₁ : P) (j₀ j₁ : Q) (k₀ k₁ : R) : ℤ :=
  a i₁ j₁ k₁ - a i₀ j₁ k₁ - a i₁ j₀ k₁ - a i₁ j₁ k₀ +
    a i₀ j₀ k₁ + a i₀ j₁ k₀ + a i₁ j₀ k₀ - a i₀ j₀ k₀

private def pull {p q r p' q' r' : ℕ} (a : Cube p q r)
    (f : Fin (p' + 1) → Fin (p + 1)) (g : Fin (q' + 1) → Fin (q + 1))
    (h : Fin (r' + 1) → Fin (r + 1)) : Cube p' q' r' :=
  ⟨fun i j k => box a.val (f 0) (f i) (g 0) (g j) (h 0) (h k),
    fun _ _ => by unfold box; ring,
    fun _ _ => by unfold box; ring,
    fun _ _ => by unfold box; ring⟩

private def increments {p q r : ℕ} (a : Cube p q r) (i : Fin p) (j : Fin q) (k : Fin r) : ℤ :=
  box a.val i.castSucc i.succ j.castSucc j.succ k.castSucc k.succ

private def prefixSum {n : ℕ} (f : Fin n → ℤ) (i : Fin (n + 1)) : ℤ :=
  ∑ j : Fin n, if j.val < i.val then f j else 0

private theorem prefixSum_zero {n : ℕ} (f : Fin n → ℤ) : prefixSum f 0 = 0 := by
  simp [prefixSum]

private theorem prefixSum_step {n : ℕ} (f : Fin n → ℤ) (i : Fin n) :
    prefixSum f i.succ = prefixSum f i.castSucc + f i := by
  classical
  unfold prefixSum
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have he : (Finset.univ.filter fun j : Fin n => j.val < i.succ.val) =
      insert i (Finset.univ.filter fun j : Fin n => j.val < i.castSucc.val) := by
    ext j
    simp only [Fin.val_succ, Fin.val_castSucc, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_insert]
    exact ⟨fun h => if h' : j.val < i.val then Or.inr h' else Or.inl (Fin.ext (by omega)),
      fun h => h.elim (fun h' => by rw [h']; omega) (fun h' => by omega)⟩
  rw [he, Finset.sum_insert (by simp)]
  exact add_comm _ _

private def cumulative {p q r : ℕ} (f : Fin p → Fin q → Fin r → ℤ) : Cube p q r :=
  ⟨fun i j k => prefixSum (fun a => prefixSum (fun b => prefixSum (f a b) k) j) i,
    fun _ _ => prefixSum_zero _, fun _ _ => by simp [prefixSum],
    fun _ _ => by simp [prefixSum]⟩

theorem increments_cumulative {p q r : ℕ} (f : Fin p → Fin q → Fin r → ℤ) :
    increments (cumulative f) = f := by
  funext i j k
  simp only [increments, cumulative, box, prefixSum_step]
  ring

theorem increments_injective {p q r : ℕ} : Function.Injective (@increments p q r) := by
  intro a b h
  apply Subtype.ext
  funext i j k
  generalize he : i.val + j.val + k.val = l
  induction l using Nat.strong_induction_on generalizing i j k with
  | h l ih =>
    refine Fin.cases ?_ (fun i => ?_) i he
    · intro _
      exact (a.property.1 j k).trans (b.property.1 j k).symm
    refine Fin.cases ?_ (fun j => ?_) j
    · intro _
      exact (a.property.2.1 i.succ k).trans (b.property.2.1 i.succ k).symm
    refine Fin.cases ?_ (fun k => ?_) k
    · intro _
      exact (a.property.2.2 i.succ j.succ).trans (b.property.2.2 i.succ j.succ).symm
    intro he
    have hlow (u : Fin (p + 1)) (v : Fin (q + 1)) (w : Fin (r + 1))
        (hl : u.val + v.val + w.val < l) : a.val u v w = b.val u v w :=
      ih _ hl u v w rfl
    simp only [Fin.val_succ] at he
    have hdiff := congrFun (congrFun (congrFun h i) j) k
    simp only [increments, box] at hdiff
    rw [hlow i.castSucc j.succ k.succ (by simp; omega),
      hlow i.succ j.castSucc k.succ (by simp; omega),
      hlow i.succ j.succ k.castSucc (by simp; omega),
      hlow i.castSucc j.castSucc k.succ (by simp; omega),
      hlow i.castSucc j.succ k.castSucc (by simp; omega),
      hlow i.succ j.castSucc k.castSucc (by simp; omega),
      hlow i.castSucc j.castSucc k.castSucc (by simp; omega)] at hdiff
    omega

/-- Integral increments are coordinates for the arrays with zero boundary hyperplanes. -/
private def cubeEquiv (p q r : ℕ) : Cube p q r ≃ (Fin p → Fin q → Fin r → ℤ) :=
  ⟨increments, cumulative, fun _ => increments_injective (increments_cumulative _),
    increments_cumulative⟩

theorem pull_id {p q r : ℕ} (a : Cube p q r) : pull a id id id = a := by
  apply Subtype.ext
  funext i j k
  simp [pull, box, a.property.1, a.property.2.1, a.property.2.2]

theorem box_pull {p q r p' q' r' : ℕ} (a : Cube p q r)
    (f : Fin (p' + 1) → Fin (p + 1)) (g : Fin (q' + 1) → Fin (q + 1))
    (h : Fin (r' + 1) → Fin (r + 1)) (i₀ i₁ : Fin (p' + 1)) (j₀ j₁ : Fin (q' + 1))
    (k₀ k₁ : Fin (r' + 1)) :
    box (pull a f g h).val i₀ i₁ j₀ j₁ k₀ k₁ =
      box a.val (f i₀) (f i₁) (g j₀) (g j₁) (h k₀) (h k₁) := by
  simp only [pull, box]
  ring

theorem increments_pull {p q r p' q' r' : ℕ} (a : Cube p q r)
    (f : Fin (p' + 1) → Fin (p + 1)) (g : Fin (q' + 1) → Fin (q + 1))
    (h : Fin (r' + 1) → Fin (r + 1)) (i : Fin p') (j : Fin q') (k : Fin r') :
    increments (pull a f g h) i j k =
      box a.val (f i.castSucc) (f i.succ) (g j.castSucc) (g j.succ) (h k.castSucc) (h k.succ) :=
  box_pull a f g h _ _ _ _ _ _

theorem pull_comp {p q r p' q' r' p'' q'' r'' : ℕ} (a : Cube p q r)
    (f : Fin (p' + 1) → Fin (p + 1)) (g : Fin (q' + 1) → Fin (q + 1))
    (h : Fin (r' + 1) → Fin (r + 1))
    (f' : Fin (p'' + 1) → Fin (p' + 1)) (g' : Fin (q'' + 1) → Fin (q' + 1))
    (h' : Fin (r'' + 1) → Fin (r' + 1)) :
    pull (pull a f g h) f' g' h' = pull a (f ∘ f') (g ∘ g') (h ∘ h') := by
  apply Subtype.ext
  funext i j k
  apply box_pull

private def Diagonal : SSet.{0} where
  obj n := Cube n.unop.len n.unop.len n.unop.len
  map f := TypeCat.ofHom fun a => pull a f.unop.toOrderHom f.unop.toOrderHom f.unop.toOrderHom
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro a
    apply pull_id
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro a
    symm
    apply pull_comp

private def cocycle {n : SimplexCategory} (a : Cube n.len n.len n.len) (v : ⦋3⦌ ⟶ n) : ℤ :=
  box a.val (v.toOrderHom 0) (v.toOrderHom 1) (v.toOrderHom 1) (v.toOrderHom 2)
    (v.toOrderHom 2) (v.toOrderHom 3)

theorem cocycle_normalized {n : SimplexCategory} (a : Cube n.len n.len n.len)
    (v : ⦋3⦌ ⟶ n) (hv : ¬ Function.Injective v.toOrderHom) : cocycle a v = 0 := by
  obtain ⟨j, v', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective v hv
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by
    have he : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide +kernel
    exact he j
  rcases hj with rfl | rfl | rfl
  · have h : (SimplexCategory.σ (0 : Fin 3) ≫ v').toOrderHom 0 =
        (SimplexCategory.σ (0 : Fin 3) ≫ v').toOrderHom 1 := rfl
    unfold cocycle
    rw [h]
    unfold box
    ring
  · have h : (SimplexCategory.σ (1 : Fin 3) ≫ v').toOrderHom 1 =
        (SimplexCategory.σ (1 : Fin 3) ≫ v').toOrderHom 2 := rfl
    unfold cocycle
    rw [h]
    unfold box
    ring
  · have h : (SimplexCategory.σ (2 : Fin 3) ≫ v').toOrderHom 2 =
        (SimplexCategory.σ (2 : Fin 3) ≫ v').toOrderHom 3 := rfl
    unfold cocycle
    rw [h]
    unfold box
    ring

theorem cocycle_closed {n : SimplexCategory} (a : Cube n.len n.len n.len)
    (w : ⦋4⦌ ⟶ n) :
    ∑ i : Fin 5, (-1 : ℤ) ^ i.val * cocycle a (SimplexCategory.δ i ≫ w) = 0 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change ((-1 : ℤ) ^ 0) * box a.val (w.toOrderHom 1) (w.toOrderHom 2)
      (w.toOrderHom 2) (w.toOrderHom 3) (w.toOrderHom 3) (w.toOrderHom 4) +
    (((-1 : ℤ) ^ 1) * box a.val (w.toOrderHom 0) (w.toOrderHom 2)
      (w.toOrderHom 2) (w.toOrderHom 3) (w.toOrderHom 3) (w.toOrderHom 4) +
    (((-1 : ℤ) ^ 2) * box a.val (w.toOrderHom 0) (w.toOrderHom 1)
      (w.toOrderHom 1) (w.toOrderHom 3) (w.toOrderHom 3) (w.toOrderHom 4) +
    (((-1 : ℤ) ^ 3) * box a.val (w.toOrderHom 0) (w.toOrderHom 1)
      (w.toOrderHom 1) (w.toOrderHom 2) (w.toOrderHom 2) (w.toOrderHom 4) +
    ((-1 : ℤ) ^ 4) * box a.val (w.toOrderHom 0) (w.toOrderHom 1)
      (w.toOrderHom 1) (w.toOrderHom 2) (w.toOrderHom 2) (w.toOrderHom 3)))) = 0
  unfold box
  ring

/-- Consecutive intervals of a tetrahedron give a cocycle on the diagonal. -/
private def comparison : Diagonal ⟶ K3 where
  app n := TypeCat.ofHom fun a =>
    ⟨cocycle a, cocycle_normalized a, cocycle_closed a⟩
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    funext v
    apply box_pull

private def anchoredTetrahedron {n : SimplexCategory} (i j k : Fin (n.len + 1))
    (h : 0 < i ∧ i < j ∧ j < k) : ⦋3⦌ ⟶ n :=
  SimplexCategory.Hom.mk ⟨![0, i, j, k], Fin.monotone_iff_le_succ.mpr (by
    intro l
    have hl : l = 0 ∨ l = 1 ∨ l = 2 := by
      exact (show ∀ l : Fin 3, l = 0 ∨ l = 1 ∨ l = 2 by decide +kernel) l
    rcases hl with rfl | rfl | rfl
    · exact h.1.le
    · exact h.2.1.le
    · exact h.2.2.le)⟩

private def anchoredValue {n : SimplexCategory} (c : K3.obj (op n))
    (i j k : Fin (n.len + 1)) : ℤ :=
  if h : 0 < i ∧ i < j ∧ j < k then c.val (anchoredTetrahedron i j k h) else 0

private theorem anchoredValue_eq {n : SimplexCategory} (c : K3.obj (op n))
    (v : ⦋3⦌ ⟶ n) (h0 : v.toOrderHom 0 = 0) :
    anchoredValue c (v.toOrderHom 1) (v.toOrderHom 2) (v.toOrderHom 3) = c.val v := by
  unfold anchoredValue
  split_ifs with h
  · apply congrArg c.val
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext l
    have hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by
      exact (show ∀ l : Fin 4, l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by decide +kernel) l
    rcases hl with rfl | rfl | rfl | rfl
    · exact h0.symm
    · rfl
    · rfl
    · rfl
  · symm
    apply c.property.1
    intro hi
    have hs := v.toOrderHom.monotone.strictMono_of_injective hi
    exact h ⟨h0 ▸ hs (show (0 : Fin 4) < 1 by decide),
      hs (show (1 : Fin 4) < 2 by decide), hs (show (2 : Fin 4) < 3 by decide)⟩

private def addInitialVertex {n : SimplexCategory} (v : ⦋3⦌ ⟶ n) : ⦋4⦌ ⟶ n :=
  SimplexCategory.Hom.mk ⟨Fin.cons 0 v.toOrderHom, Fin.monotone_iff_le_succ.mpr (by
    intro l
    refine Fin.cases ?_ (fun i => ?_) l
    · exact Fin.zero_le _
    · exact v.toOrderHom.monotone (Fin.castSucc_lt_succ (i := i)).le)⟩

private def initialVertexArray {n : SimplexCategory} (c : K3.obj (op n)) :
    Cube n.len n.len n.len :=
  ⟨anchoredValue c, fun _ _ => by simp [anchoredValue], fun _ _ => by simp [anchoredValue],
    fun _ _ => by simp [anchoredValue]⟩

/-- The comparison is onto in each simplicial degree. -/
theorem comparison_surjective (n : SimplexCategoryᵒᵖ) :
    Function.Surjective (comparison.app n) := by
  intro c
  refine ⟨initialVertexArray c, Subtype.ext (funext fun v => ?_)⟩
  change cocycle (initialVertexArray c) v = c.val v
  let w := addInitialVertex v
  have hface : SimplexCategory.δ (0 : Fin 5) ≫ w = v := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext j
    fin_cases j <;> rfl
  have h1 := anchoredValue_eq c (SimplexCategory.δ (1 : Fin 5) ≫ w) rfl
  have h2 := anchoredValue_eq c (SimplexCategory.δ (2 : Fin 5) ≫ w) rfl
  have h3 := anchoredValue_eq c (SimplexCategory.δ (3 : Fin 5) ≫ w) rfl
  have h4 := anchoredValue_eq c (SimplexCategory.δ (4 : Fin 5) ≫ w) rfl
  have h := c.property.2 w
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  change (1 : ℤ) * c.val (SimplexCategory.δ (0 : Fin 5) ≫ w) +
    ((-1) * c.val (SimplexCategory.δ (1 : Fin 5) ≫ w) +
      (1 * c.val (SimplexCategory.δ (2 : Fin 5) ≫ w) +
        ((-1) * c.val (SimplexCategory.δ (3 : Fin 5) ≫ w) +
          1 * c.val (SimplexCategory.δ (4 : Fin 5) ≫ w)))) = 0 at h
  rw [hface, ← h1, ← h2, ← h3, ← h4] at h
  change (1 : ℤ) * c.val v +
    ((-1) * anchoredValue c (v.toOrderHom 1) (v.toOrderHom 2) (v.toOrderHom 3) +
      (1 * anchoredValue c (v.toOrderHom 0) (v.toOrderHom 2) (v.toOrderHom 3) +
        ((-1) * anchoredValue c (v.toOrderHom 0) (v.toOrderHom 1) (v.toOrderHom 3) +
          1 * anchoredValue c (v.toOrderHom 0) (v.toOrderHom 1) (v.toOrderHom 2)))) = 0 at h
  simp only [cocycle, initialVertexArray, box]
  have hleft (i k : Fin (n.unop.len + 1)) : anchoredValue c i i k = 0 := by simp [anchoredValue]
  have hright (i j : Fin (n.unop.len + 1)) : anchoredValue c i j j = 0 := by simp [anchoredValue]
  simp only [hleft, hright]
  omega

private def diagDiff (n : ℕ) :
    (Diagonal _⦋n + 1⦌ →₀ ℤ) →ₗ[ℤ] (Diagonal _⦋n⦌ →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun x =>
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • Finsupp.single (Diagonal.δ i x) 1

private def diagCycles (n : ℕ) := LinearMap.ker (diagDiff n)

private def diagBoundaries (n : ℕ) : Submodule ℤ (diagCycles n) :=
  (LinearMap.range (diagDiff (n + 1))).comap (diagCycles n).subtype

private abbrev DiagH (n : ℕ) := ↥(diagCycles n) ⧸ diagBoundaries n

/-- A cell of the three simplicial bar directions. The three degrees are
    independent. The array records the cumulative sum in all directions. -/
private abbrev Cell := Σ p : ℕ, Σ q : ℕ, Σ r : ℕ, Cube p q r

private def cellDegree (x : Cell) : ℕ := x.1 + x.2.1 + x.2.2.1

private def firstFaces (x : Cell) : Cell →₀ ℤ := match x with
  | ⟨0, _, _, _⟩ => 0
  | ⟨p + 1, q, r, a⟩ =>
      ∑ i : Fin (p + 2), Finsupp.single ⟨p, q, r, pull a i.succAbove id id⟩ ((-1) ^ i.val)

private def secondFaces (x : Cell) : Cell →₀ ℤ := match x with
  | ⟨_, 0, _, _⟩ => 0
  | ⟨p, q + 1, r, a⟩ =>
      ∑ i : Fin (q + 2), Finsupp.single ⟨p, q, r, pull a id i.succAbove id⟩ ((-1) ^ (p + i.val))

private def thirdFaces (x : Cell) : Cell →₀ ℤ := match x with
  | ⟨_, _, 0, _⟩ => 0
  | ⟨p, q, r + 1, a⟩ =>
      ∑ i : Fin (r + 2), Finsupp.single ⟨p, q, r, pull a id id i.succAbove⟩ ((-1) ^ (p + q + i.val))

private def totalDiff : (Cell →₀ ℤ) →ₗ[ℤ] (Cell →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun x => firstFaces x + secondFaces x + thirdFaces x

private def totalDeg (k : ℕ) : Submodule ℤ (Cell →₀ ℤ) :=
  Finsupp.supported ℤ ℤ { x | cellDegree x = k }


/-- Every face lowers the total degree by one. -/
theorem totalDiff_degree (k : ℕ) : (totalDeg (k + 1)).map totalDiff ≤ totalDeg k := by
  rw [Submodule.map_le_iff_le_comap, totalDeg, Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  change totalDiff (Finsupp.single x 1) ∈ totalDeg k
  rw [totalDiff, Finsupp.linearCombination_single, one_smul]
  change cellDegree x = k + 1 at hx
  have hfirst : firstFaces x ∈ totalDeg k := by
    rcases x with ⟨_ | p, q, r, a⟩
    · exact (totalDeg k).zero_mem
    apply (totalDeg k).sum_mem
    intro i _
    apply Finsupp.single_mem_supported
    change p + q + r = k
    change p + 1 + q + r = k + 1 at hx
    omega
  have hsecond : secondFaces x ∈ totalDeg k := by
    rcases x with ⟨p, _ | q, r, a⟩
    · exact (totalDeg k).zero_mem
    apply (totalDeg k).sum_mem
    intro i _
    apply Finsupp.single_mem_supported
    change p + q + r = k
    change p + (q + 1) + r = k + 1 at hx
    omega
  have hthird : thirdFaces x ∈ totalDeg k := by
    rcases x with ⟨p, q, _ | r, a⟩
    · exact (totalDeg k).zero_mem
    apply (totalDeg k).sum_mem
    intro i _
    apply Finsupp.single_mem_supported
    change p + q + r = k
    change p + q + (r + 1) = k + 1 at hx
    omega
  exact (totalDeg k).add_mem ((totalDeg k).add_mem hfirst hsecond) hthird

private def totalCycles (k : ℕ) : Submodule ℤ (Cell →₀ ℤ) :=
  LinearMap.ker totalDiff ⊓ totalDeg k

private def totalBoundaries (k : ℕ) : Submodule ℤ (totalCycles k) :=
  ((totalDeg (k + 1)).map totalDiff).comap (totalCycles k).subtype

private abbrev TotalH (k : ℕ) := ↥(totalCycles k) ⧸ totalBoundaries k

-- Recover the carrier and additive structure from the domain of a
-- comparison of graded groups. The comparison itself is not assumed.
private def comparisonDomain {A B : ℕ → Type} {aAdd : ∀ k, Add (A k)} {bAdd : ∀ k, Add (B k)}
    (P : Prop) (_ : P = ∀ k : ℕ, 4 ≤ k → Nonempty (@AddEquiv (A k) (B k) (aAdd k) (bAdd k))) :
    Σ A : ℕ → Type, ∀ k, Add (A k) :=
  ⟨A, aAdd⟩

private abbrev tripleGroup :=
  comparisonDomain OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 rfl

/-- The cube cocycle map induces an integral homology isomorphism.
    In the normalized additive cube complex, the elementary increments
    that survive are the triples of labels that use every label.
    Thus the only nonzero degrees are one, two, and three. In degree
    three the cocycle evaluates to one on the alternating sum of the
    six permutations of the three labels. The remaining step is to lift
    the additive chain comparison to the underlying simplicial sets. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → IsIso (SSet.homologyMap comparison Z (n + 1))

/-- The presentation of diagonal homology by chains in two adjacent degrees. -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n →
  Nonempty (SSet.homology (C := AddCommGrpCat.{0}) Diagonal Z (n + 1) ≃+ DiagH n)

/-- The three-direction Alexander–Whitney comparison. On each diagonal
    array, cut the vertex interval into three consecutive intervals and
    restrict one coordinate to each interval. Sum over all cuts. -/
def H3 : Prop := ∀ n : ℕ, 3 ≤ n → Nonempty (DiagH n ≃+ TotalH (n + 1))

/-- The normalized total complex compares with the iterated reduced bar.
    First quotient by the degenerate chains in each direction.
    For fixed outer degrees p and q, the inner simplicial direction
    is a product of p times q group nerves. Compare its chains with a
    tensor product of group bar complexes by the shuffle map.
    Then apply the same comparison to the middle and outer directions.
    For a word of length p with letter degrees d_i, the suspension
    sign exponent is p plus the sum of (p - 1 - i) times d_i over i. -/
def H4 : Prop := ∀ n : ℕ, 3 ≤ n → Nonempty (@AddEquiv (TotalH (n + 1)) (tripleGroup.1 (n + 1)) inferInstance (tripleGroup.2 (n + 1)))

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ h₄
  unfold OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2
  intro k hk
  cases k with
  | zero => omega
  | succ n =>
    have hn : 3 ≤ n := by omega
    have := h₁ n hn
    obtain ⟨e₂⟩ := h₂ n hn
    obtain ⟨e₃⟩ := h₃ n hn
    obtain ⟨e₄⟩ := h₄ n hn
    let e₁ := (asIso (SSet.homologyMap comparison Z (n + 1))).addCommGroupIsoToAddEquiv
    refine ⟨e₁.symm.trans (e₂.trans (e₃.trans ?_))⟩
    exact e₄

end

end OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
