import OMAStatements.S_mo_137722
import Mathlib

open MvPolynomial OMA.S_mo_137722

namespace Aux137722

section general
variable {n : ℕ} {M : Type} [AddCommGroup M] [Module (Poly n) M] (D : DStructure n M)

theorem act_eq_sum (Q : MvPolynomial (Fin n) (Poly n)) (m : M) {s : Finset (Fin n →₀ ℕ)} (hs : Q.support ⊆ s) :
    D.act Q m = ∑ α ∈ s, coeff α Q • D.dpow α m := by
  refine Finset.sum_subset hs fun α _ h => ?_
  rw [notMem_support_iff.1 h, zero_smul]

theorem act_add (Q Q' : MvPolynomial (Fin n) (Poly n)) (m : M) : D.act (Q + Q') m = D.act Q m + D.act Q' m := by
  classical
  rw [act_eq_sum D Q m (Finset.subset_union_left (s₂ := Q'.support)), act_eq_sum D Q' m (Finset.subset_union_right (s₁ := Q.support)),
    act_eq_sum D (Q + Q') m support_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ => by rw [coeff_add, add_smul]

noncomputable def actHom (m : M) : MvPolynomial (Fin n) (Poly n) →+ M where
  toFun Q := D.act Q m
  map_zero' := by simp [DStructure.act]
  map_add' Q Q' := act_add D Q Q' m

theorem act_monomial (α : Fin n →₀ ℕ) (a : Poly n) (m : M) : D.act (monomial α a) m = a • D.dpow α m := by
  classical
  rw [act_eq_sum D _ m support_monomial_subset]
  simp

theorem act_C_mul (a : Poly n) (Q : MvPolynomial (Fin n) (Poly n)) (m : M) : D.act (C a * Q) m = a • D.act Q m := by
  rw [act_eq_sum D (C a * Q) m (s := Q.support), DStructure.act, Finset.smul_sum]
  · exact Finset.sum_congr rfl fun α _ => by rw [coeff_C_mul, mul_smul]
  · rw [← smul_eq_C_mul]; exact support_smul

theorem iter_comm (i j : Fin n) (k : ℕ) (m : M) : D.d i ((D.d j)^[k] m) = (D.d j)^[k] (D.d i m) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, D.comm, Function.iterate_succ_apply]

theorem foldr_add_single (i : Fin n) (α : Fin n →₀ ℕ) (m : M) (l : List (Fin n)) (hl : l.Nodup) :
    (i ∈ l → l.foldr (fun j y => (D.d j)^[(α + Finsupp.single i 1 : Fin n →₀ ℕ) j] y) m = D.d i (l.foldr (fun j y => (D.d j)^[α j] y) m)) ∧
    (i ∉ l → l.foldr (fun j y => (D.d j)^[(α + Finsupp.single i 1 : Fin n →₀ ℕ) j] y) m = l.foldr (fun j y => (D.d j)^[α j] y) m) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨h1, h2⟩ := ih (List.nodup_cons.1 hl).2
    have hj := (List.nodup_cons.1 hl).1
    constructor
    · intro hi
      simp only [List.foldr_cons]
      by_cases hij : i = j
      · subst hij
        rw [h2 hj, Finsupp.add_apply, Finsupp.single_eq_same, Function.iterate_succ_apply', iter_comm]
      · rw [h1 ((List.mem_cons.1 hi).resolve_left hij), Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hij), add_zero, iter_comm]
    · intro hi
      simp only [List.foldr_cons]
      have hij : i ≠ j := fun h => hi (h ▸ List.mem_cons_self)
      rw [h2 fun h => hi (List.mem_cons_of_mem _ h), Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hij), add_zero]

theorem d_dpow (i : Fin n) (α : Fin n →₀ ℕ) (m : M) : D.d i (D.dpow α m) = D.dpow (α + Finsupp.single i 1) m :=
  ((foldr_add_single D i α m _ (List.nodup_finRange n)).1 (List.mem_finRange i)).symm

/-- derivative of the coefficients -/
noncomputable def dcoef (i : Fin n) (Q : MvPolynomial (Fin n) (Poly n)) : MvPolynomial (Fin n) (Poly n) :=
  ∑ α ∈ Q.support, monomial α (pderiv i (coeff α Q))

theorem act_d (i : Fin n) (Q : MvPolynomial (Fin n) (Poly n)) (m : M) :
    D.act (X i * Q + dcoef i Q) m = D.d i (D.act Q m) := by
  have h1 : X i * Q = ∑ α ∈ Q.support, monomial (α + Finsupp.single i 1) (coeff α Q) := by
    conv_lhs => rw [Q.as_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [X, monomial_mul, one_mul, add_comm]
  change actHom D m _ = _
  rw [map_add, h1, dcoef, map_sum, map_sum, ← Finset.sum_add_distrib, DStructure.act, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  change D.act _ m + D.act _ m = _
  rw [act_monomial, act_monomial, D.leibniz, d_dpow, add_comm]

theorem deg_dcoef (i : Fin n) (Q : MvPolynomial (Fin n) (Poly n)) : (dcoef i Q).totalDegree ≤ Q.totalDegree := by
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun α hα => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  exact le_totalDegree hα

theorem symbol_add (k : ℕ) (Q Q' : MvPolynomial (Fin n) (Poly n)) (x ξ : Fin n → ℂ) :
    symbol k (Q + Q') x ξ = symbol k Q x ξ + symbol k Q' x ξ := by simp [symbol]

theorem symbol_C_mul (k : ℕ) (a : Poly n) (Q : MvPolynomial (Fin n) (Poly n)) (x ξ : Fin n → ℂ) :
    symbol k (C a * Q) x ξ = eval x a * symbol k Q x ξ := by simp [symbol, homogeneousComponent_C_mul]

theorem symbol_low {k : ℕ} {Q : MvPolynomial (Fin n) (Poly n)} (h : Q.totalDegree < k) (x ξ : Fin n → ℂ) : symbol k Q x ξ = 0 := by
  simp [symbol, homogeneousComponent_eq_zero _ _ h]

theorem hc_X_mul (k : ℕ) (i : Fin n) (Q : MvPolynomial (Fin n) (Poly n)) :
    homogeneousComponent (k + 1) (X i * Q) = X i * homogeneousComponent k Q := by
  classical
  ext1 d
  rw [coeff_homogeneousComponent, coeff_X_mul', coeff_X_mul', coeff_homogeneousComponent]
  by_cases hi : i ∈ d.support
  · have h1 : d = (d - Finsupp.single i 1) + Finsupp.single i 1 := by
      ext j
      by_cases hj : j = i
      · subst hj
        have := Finsupp.mem_support_iff.1 hi
        simp; omega
      · simp [Finsupp.single_eq_of_ne hj]
    have h2 : d.degree = (d - Finsupp.single i 1).degree + 1 := by
      conv_lhs => rw [h1]
      simp
    simp only [hi, if_true, h2, Nat.add_right_cancel_iff]
  · simp [hi]

theorem symbol_X_mul (k : ℕ) (i : Fin n) (Q : MvPolynomial (Fin n) (Poly n)) (x ξ : Fin n → ℂ) :
    symbol (k + 1) (X i * Q) x ξ = ξ i * symbol k Q x ξ := by simp [symbol, hc_X_mul]

/-- composition of an operator with a vector field -/
theorem exists_field_comp (v : Fin n → Poly n) (k : ℕ) (Q : MvPolynomial (Fin n) (Poly n)) (hQ : Q.totalDegree ≤ k) :
    ∃ Q' : MvPolynomial (Fin n) (Poly n), Q'.totalDegree ≤ k + 1 ∧ (∀ m, D.act Q' m = D.field v (D.act Q m)) ∧
      ∀ x ξ, symbol (k + 1) Q' x ξ = (∑ i, eval x (v i) * ξ i) * symbol k Q x ξ := by
  refine ⟨∑ i, C (v i) * (X i * Q + dcoef i Q), ?_, ?_, ?_⟩
  · refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X]
      omega
    · exact (deg_dcoef i Q).trans (by omega)
  · intro m
    change actHom D m _ = _
    rw [map_sum, DStructure.field]
    refine Finset.sum_congr rfl fun i _ => ?_
    change D.act _ m = _
    rw [act_C_mul, act_d]
  · intro x ξ
    have h1 : ∀ (s : Finset (Fin n)) (f : Fin n → MvPolynomial (Fin n) (Poly n)), symbol (k + 1) (∑ i ∈ s, f i) x ξ = ∑ i ∈ s, symbol (k + 1) (f i) x ξ := by
      intro s f
      simp [symbol, map_sum]
    rw [h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [symbol_C_mul, symbol_add, symbol_X_mul, symbol_low ((deg_dcoef i Q).trans_lt (by omega)), add_zero, mul_assoc]

theorem exists_field_pow (v : Fin n → Poly n) (r : ℕ) :
    ∃ Q : MvPolynomial (Fin n) (Poly n), Q.totalDegree ≤ r ∧ (∀ m, D.act Q m = (D.field v)^[r] m) ∧
      ∀ x ξ, symbol r Q x ξ = (∑ i, eval x (v i) * ξ i) ^ r := by
  induction r with
  | zero =>
    refine ⟨1, by simp, fun m => ?_, fun x ξ => ?_⟩
    · have := act_monomial D 0 1 m
      rw [show (monomial (0 : Fin n →₀ ℕ)) (1 : Poly n) = 1 from rfl] at this
      rw [this, one_smul]
      simp only [DStructure.dpow, Finsupp.coe_zero, Pi.zero_apply, Function.iterate_zero, id]
      induction List.finRange n with
      | nil => rfl
      | cons a l ih => simpa using ih
    · have : homogeneousComponent 0 (1 : MvPolynomial (Fin n) (Poly n)) = 1 := by
        rw [homogeneousComponent_zero]; simp
      simp [symbol, this]
  | succ r ih =>
    obtain ⟨Q, h1, h2, h3⟩ := ih
    obtain ⟨Q', h1', h2', h3'⟩ := exists_field_comp D v r Q h1
    refine ⟨Q', h1', fun m => ?_, fun x ξ => ?_⟩
    · rw [h2', h2, Function.iterate_succ_apply']
    · rw [h3', h3, pow_succ, mul_comm]

/-- the key step: an element in a finitely generated submodule stable under the vector field -/
theorem symbol_zero (v : Fin n → Poly n) (m : M) (N : Submodule (Poly n) M) (hN : N.FG) (hv : ∀ y ∈ N, D.field v y ∈ N) (hm : m ∈ N)
    (x ξ : Fin n → ℂ) (h : ∀ (k : ℕ) (Q : MvPolynomial (Fin n) (Poly n)), Q.totalDegree ≤ k → D.act Q m = 0 → symbol k Q x ξ = 0) :
    ∑ i, eval x (v i) * ξ i = 0 := by
  have hit : ∀ r, (D.field v)^[r] m ∈ N := by
    intro r
    induction r with
    | zero => exact hm
    | succ r ih => rw [Function.iterate_succ_apply']; exact hv _ ih
  haveI : Module.Finite (Poly n) N := Module.Finite.iff_fg.2 hN
  let f : ℕ → N := fun r => ⟨(D.field v)^[r] m, hit r⟩
  obtain ⟨r, hr⟩ : ∃ r, f r ∈ Submodule.span (Poly n) (f '' Set.Iio r) := by
    let c : ℕ →o Submodule (Poly n) N := ⟨fun r => Submodule.span (Poly n) (f '' Set.Iio r),
      fun a b hab => Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hab))⟩
    obtain ⟨r, hr⟩ := monotone_stabilizes_iff_noetherian.2 (inferInstance : IsNoetherian (Poly n) N) c
    refine ⟨r, ?_⟩
    have h1 : c r = c (r + 1) := hr (r + 1) (Nat.le_succ r)
    change f r ∈ c r
    rw [h1]
    exact Submodule.subset_span ⟨r, Nat.lt_succ_self r, rfl⟩
  choose Q hQ1 hQ2 hQ3 using exists_field_pow D v
  -- elements of the span are values of operators of lower order
  have hlow : ∀ y ∈ Submodule.span (Poly n) (f '' Set.Iio r), ∃ P : MvPolynomial (Fin n) (Poly n), P.totalDegree ≤ r ∧ D.act P m = y.1 ∧ symbol r P x ξ = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := hy
      exact ⟨Q i, (hQ1 i).trans (le_of_lt hi), hQ2 i m, symbol_low ((hQ1 i).trans_lt hi) x ξ⟩
    | zero => exact ⟨0, by simp, by simp [DStructure.act], by simp [symbol]⟩
    | add y z _ _ hy hz =>
      obtain ⟨P, h1, h2, h3⟩ := hy
      obtain ⟨P', h1', h2', h3'⟩ := hz
      exact ⟨P + P', (totalDegree_add _ _).trans (max_le h1 h1'), by rw [act_add, h2, h2']; rfl, by rw [symbol_add, h3, h3', add_zero]⟩
    | smul a y _ hy =>
      obtain ⟨P, h1, h2, h3⟩ := hy
      refine ⟨C a * P, ?_, by rw [act_C_mul, h2]; rfl, by rw [symbol_C_mul, h3, mul_zero]⟩
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact h1
  obtain ⟨P, h1, h2, h3⟩ := hlow _ hr
  have h4 := h r (Q r + C (-1) * P) ((totalDegree_add _ _).trans (max_le (hQ1 r) ((totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact h1)))) (by
    rw [act_add, act_C_mul, hQ2, h2, neg_one_smul]
    exact add_neg_cancel _)
  rw [symbol_add, symbol_C_mul, h3, mul_zero, add_zero, hQ3] at h4
  by_contra hne
  exact pow_ne_zero r hne h4

theorem field_smul (v : Fin n → Poly n) (a : Poly n) (m : M) :
    D.field v (a • m) = (∑ i, v i * pderiv i a) • m + a • D.field v m := by
  simp only [DStructure.field, D.leibniz, smul_add, Finset.sum_add_distrib, Finset.sum_smul, Finset.smul_sum, smul_smul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]

theorem field_add (v : Fin n → Poly n) (m m' : M) : D.field v (m + m') = D.field v m + D.field v m' := by
  simp only [DStructure.field, map_add, smul_add, Finset.sum_add_distrib]

theorem field_d (v : Fin n → Poly n) (i : Fin n) (m : M) :
    D.field v (D.d i m) = D.d i (D.field v m) - ∑ j, pderiv i (v j) • D.d j m := by
  simp only [DStructure.field, map_sum, D.leibniz, Finset.sum_add_distrib]
  rw [add_sub_cancel_left]
  exact Finset.sum_congr rfl fun j _ => by rw [D.comm]

/-- the next step of the filtration by the order -/
noncomputable def nxt (N : Submodule (Poly n) M) : Submodule (Poly n) M := N ⊔ Submodule.span (Poly n) {y | ∃ i, ∃ m ∈ N, y = D.d i m}

theorem d_mem_nxt {N : Submodule (Poly n) M} (i : Fin n) {m : M} (hm : m ∈ N) : D.d i m ∈ nxt D N :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨i, m, hm, rfl⟩)

theorem nxt_fg {N : Submodule (Poly n) M} (h : N.FG) : (nxt D N).FG := by
  obtain ⟨s, hs⟩ := h
  have : nxt D N = N ⊔ Submodule.span (Poly n) (⋃ i : Fin n, (D.d i) '' (s : Set M)) := by
    apply le_antisymm
    · refine sup_le le_sup_left (Submodule.span_le.2 ?_)
      rintro _ ⟨i, m, hm, rfl⟩
      rw [← hs] at hm
      induction hm using Submodule.span_induction with
      | mem y hy => exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_iUnion.2 ⟨i, y, hy, rfl⟩))
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
      | smul a y hy' hy =>
        rw [D.leibniz]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _ (hs ▸ hy'))) (Submodule.smul_mem _ _ hy)
    · refine sup_le le_sup_left (Submodule.span_le.2 ?_)
      intro y hy
      obtain ⟨i, m, hm, rfl⟩ := Set.mem_iUnion.1 hy
      exact d_mem_nxt D i (hs ▸ Submodule.subset_span hm)
  rw [this]
  refine Submodule.FG.sup ⟨s, hs⟩ (Submodule.fg_span ?_)
  exact Set.finite_iUnion fun i => s.finite_toSet.image _

theorem nxt_stable {N : Submodule (Poly n) M} (v : Fin n → Poly n) (h : ∀ y ∈ N, D.field v y ∈ N) : ∀ y ∈ nxt D N, D.field v y ∈ nxt D N := by
  intro y hy
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
  rw [field_add]
  refine Submodule.add_mem _ (Submodule.mem_sup_left (h a ha)) ?_
  clear hy
  induction hb using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, m, hm, rfl⟩ := hy
    rw [field_d]
    exact Submodule.sub_mem _ (d_mem_nxt D i (h m hm)) (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (d_mem_nxt D j hm))
  | zero => simp [DStructure.field]
  | add y z _ _ hy hz => rw [field_add]; exact Submodule.add_mem _ hy hz
  | smul c y hy' hy =>
    rw [field_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.mem_sup_right hy')) (Submodule.smul_mem _ _ hy)

theorem exists_stable (v : Fin n → Poly n) (L : Submodule (Poly n) M) (hL : L.FG) (hg : D.Generates L)
    (hv : ∀ y ∈ L, D.field v y ∈ L) (m : M) : ∃ N : Submodule (Poly n) M, N.FG ∧ (∀ y ∈ N, D.field v y ∈ N) ∧ m ∈ N := by
  let F : ℕ → Submodule (Poly n) M := fun k => (nxt D)^[k] L
  have hs : ∀ k, F (k + 1) = nxt D (F k) := fun k => Function.iterate_succ_apply' _ _ _
  have hF : ∀ k, (F k).FG ∧ ∀ y ∈ F k, D.field v y ∈ F k := by
    intro k
    induction k with
    | zero => exact ⟨hL, hv⟩
    | succ k ih => rw [hs]; exact ⟨nxt_fg D ih.1, nxt_stable D v ih.2⟩
  have hmono : Monotone F := monotone_nat_of_le_succ fun k => by rw [hs]; exact le_sup_left
  have hU := hg (⨆ k, F k) (le_iSup F 0) (by
    intro i y hy
    obtain ⟨k, hk⟩ := (Submodule.mem_iSup_of_directed F hmono.directed_le).1 hy
    exact Submodule.mem_iSup_of_mem (k + 1) (by rw [hs]; exact d_mem_nxt D i hk))
  have hm : m ∈ ⨆ k, F k := by rw [hU]; trivial
  obtain ⟨k, hk⟩ := (Submodule.mem_iSup_of_directed F hmono.directed_le).1 hm
  exact ⟨F k, (hF k).1, (hF k).2, hk⟩

theorem part1 (Θ : Set (Fin n → Poly n)) (L : Submodule (Poly n) M) (hL : L.FG) (hg : D.Generates L)
    (hv : ∀ v ∈ Θ, ∀ m ∈ L, D.field v m ∈ L) (p) (hp : p ∈ D.singularSupport) (v) (hvΘ : v ∈ Θ) : ∑ i, eval p.1 (v i) * p.2 i = 0 := by
  obtain ⟨m, hm⟩ := hp
  obtain ⟨N, h1, h2, h3⟩ := exists_stable D v L hL hg (hv v hvΘ) m
  exact symbol_zero D v m N h1 h2 h3 p.1 p.2 hm

theorem part2 (h : Module.Finite (Poly n) M) (p) (hp : p ∈ D.singularSupport) : p.2 = 0 := by
  classical
  ext i
  have := part1 D Set.univ ⊤ h.1 (fun N h _ => top_le_iff.1 h) (fun _ _ _ _ => trivial) p hp (Pi.single i 1) trivial
  simpa [Pi.single_apply, apply_ite] using this

end general

section example_
open LaurentPolynomial (T)

abbrev L := LaurentPolynomial (Polynomial ℂ)

/-- the element x ^ j q(y / x) exp(y / x) -/
noncomputable def el (q : Polynomial ℂ) (j : ℤ) : L := LaurentPolynomial.C q * T j

theorem el_coeff (q : Polynomial ℂ) (j i : ℤ) : (el q j).coeff i = if j = i then q else 0 := by
  classical
  rw [el, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem el_add (q q' : Polynomial ℂ) (j : ℤ) : el (q + q') j = el q j + el q' j := by simp [el, add_mul]

theorem el_ind {P : L → Prop} (f : L) (ha : ∀ a b, P a → P b → P (a + b)) (h : ∀ q j, P (el q j)) : P f :=
  LaurentPolynomial.induction_on' f (fun a b => ha a b) (fun n q => h q n)

noncomputable def op (φ : ℤ → Polynomial ℂ →+ Polynomial ℂ) : L →+ L :=
  (Finsupp.liftAddHom fun j : ℤ => ((AddMonoidHom.mulRight (T (j - 1))).comp (LaurentPolynomial.C (R := Polynomial ℂ)).toAddMonoidHom).comp (φ j)).comp
    (AddMonoidAlgebra.coeffAddEquiv).toAddMonoidHom

theorem op_el (φ : ℤ → Polynomial ℂ →+ Polynomial ℂ) (q : Polynomial ℂ) (j : ℤ) : op φ (el q j) = el (φ j q) (j - 1) := by
  have h : (AddMonoidAlgebra.coeffAddEquiv (el q j)) = Finsupp.single j q := by
    rw [el, ← LaurentPolynomial.single_eq_C_mul_T]
    rfl
  change (Finsupp.liftAddHom _) (AddMonoidAlgebra.coeffAddEquiv (el q j)) = _
  rw [h, Finsupp.liftAddHom_apply_single]
  rfl

/-- derivative of q(w) exp(w) -/
noncomputable def tw : Polynomial ℂ →+ Polynomial ℂ := (Polynomial.derivative (R := ℂ)).toAddMonoidHom + AddMonoidHom.id _

theorem tw_apply (q : Polynomial ℂ) : tw q = Polynomial.derivative q + q := rfl

noncomputable def φ₀ (j : ℤ) : Polynomial ℂ →+ Polynomial ℂ :=
  AddMonoidHom.mulLeft (Polynomial.C (j : ℂ)) - (AddMonoidHom.mulLeft Polynomial.X).comp tw

theorem φ₀_apply (j : ℤ) (q : Polynomial ℂ) : φ₀ j q = Polynomial.C (j : ℂ) * q - Polynomial.X * (Polynomial.derivative q + q) := rfl

noncomputable def h : Poly 2 →ₐ[ℂ] L := aeval ![T 1, LaurentPolynomial.C Polynomial.X * T 1]

theorem h_X0 (q : Polynomial ℂ) (j : ℤ) : h (X 0) * el q j = el q (j + 1) := by
  simp only [h, aeval_X, el, Matrix.cons_val_zero, LaurentPolynomial.T_add]
  ring

theorem h_X1 (q : Polynomial ℂ) (j : ℤ) : h (X 1) * el q j = el (Polynomial.X * q) (j + 1) := by
  simp only [h, aeval_X, el, Matrix.cons_val_one, Matrix.cons_val_zero, LaurentPolynomial.T_add, map_mul]
  ring

theorem h_C (c : ℂ) (q : Polynomial ℂ) (j : ℤ) : h (C c) * el q j = el (Polynomial.C c * q) j := by
  have : h (C c) = LaurentPolynomial.C (Polynomial.C c) := by
    rw [← algebraMap_eq, AlgHom.commutes]
    rfl
  rw [this, el, el, map_mul, mul_assoc]

noncomputable instance modL : Module (Poly 2) L := Module.compHom L h.toRingHom

theorem smul_def' (a : Poly 2) (f : L) : a • f = h a * f := rfl

noncomputable def dd : Fin 2 → L →+ L := ![op φ₀, op fun _ => tw]

theorem dd0 (q : Polynomial ℂ) (j : ℤ) : dd 0 (el q j) = el (φ₀ j q) (j - 1) := op_el _ q j
theorem dd1 (q : Polynomial ℂ) (j : ℤ) : dd 1 (el q j) = el (tw q) (j - 1) := op_el _ q j

theorem dd_X (i k : Fin 2) (f : L) : dd i (h (X k) * f) = h (pderiv i (X k)) * f + h (X k) * dd i f := by
  classical
  induction f using el_ind with
  | ha a b ha hb => simp only [mul_add, map_add, ha, hb]; ring
  | h q j =>
    have e1 : j + 1 - 1 = j := by ring
    have e2 : j - 1 + 1 = j := by ring
    fin_cases i <;> fin_cases k
    · change dd 0 (h (X 0) * el q j) = h (pderiv 0 (X 0)) * el q j + h (X 0) * dd 0 (el q j)
      rw [h_X0, dd0, dd0, h_X0, pderiv_X_self, map_one, one_mul, e1, e2, ← el_add]
      congr 1
      simp only [φ₀_apply, Int.cast_add, Int.cast_one, map_add, map_one]
      ring
    · change dd 0 (h (X 1) * el q j) = h (pderiv 0 (X 1)) * el q j + h (X 1) * dd 0 (el q j)
      rw [h_X1, dd0, dd0, h_X1, pderiv_X_of_ne (by decide), map_zero, zero_mul, zero_add, e1, e2]
      congr 1
      simp only [φ₀_apply, Int.cast_add, Int.cast_one, map_add, map_one, Polynomial.derivative_mul, Polynomial.derivative_X]
      ring
    · change dd 1 (h (X 0) * el q j) = h (pderiv 1 (X 0)) * el q j + h (X 0) * dd 1 (el q j)
      rw [h_X0, dd1, dd1, h_X0, pderiv_X_of_ne (by decide), map_zero, zero_mul, zero_add, e1, e2]
    · change dd 1 (h (X 1) * el q j) = h (pderiv 1 (X 1)) * el q j + h (X 1) * dd 1 (el q j)
      rw [h_X1, dd1, dd1, h_X1, pderiv_X_self, map_one, one_mul, e1, e2, ← el_add]
      congr 1
      simp only [tw_apply, Polynomial.derivative_mul, Polynomial.derivative_X]
      ring

theorem dd_C (i : Fin 2) (c : ℂ) (f : L) : dd i (h (C c) * f) = h (C c) * dd i f := by
  induction f using el_ind with
  | ha a b ha hb => simp only [mul_add, map_add, ha, hb]
  | h q j =>
    fin_cases i
    · change dd 0 (h (C c) * el q j) = h (C c) * dd 0 (el q j)
      rw [h_C, dd0, dd0, h_C]
      congr 1
      simp only [φ₀_apply, Polynomial.derivative_mul, Polynomial.derivative_C]
      ring
    · change dd 1 (h (C c) * el q j) = h (C c) * dd 1 (el q j)
      rw [h_C, dd1, dd1, h_C]
      congr 1
      simp only [tw_apply, Polynomial.derivative_mul, Polynomial.derivative_C]
      ring

theorem dd_leib (i : Fin 2) (a : Poly 2) (f : L) : dd i (h a * f) = h (pderiv i a) * f + h a * dd i f := by
  induction a using MvPolynomial.induction_on generalizing f with
  | C c => rw [dd_C, pderiv_C, map_zero, zero_mul, zero_add]
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]; ring
  | mul_X p k hp =>
    have e : h (p * X k) = h p * h (X k) := map_mul _ _ _
    rw [e, mul_assoc, hp, dd_X, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul]
    ring

noncomputable def DD : DStructure 2 L where
  d := dd
  leibniz := dd_leib
  comm := by
    have key : ∀ f, dd 0 (dd 1 f) = dd 1 (dd 0 f) := by
      intro f
      induction f using el_ind with
      | ha a b ha hb => simp only [map_add, ha, hb]
      | h q j =>
        rw [dd1, dd0, dd0, dd1]
        congr 1
        simp only [φ₀_apply, tw_apply, Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_sub, Polynomial.derivative_add,
          Polynomial.derivative_C, Int.cast_sub, Int.cast_one, map_sub, map_one]
        ring
    intro i j f
    fin_cases i <;> fin_cases j
    · rfl
    · exact key f
    · exact (key f).symm
    · rfl

theorem h_unit_bij : Function.Bijective fun m : L => (X 0 : Poly 2) • m := by
  have h1 : h (X 0) = T 1 := by simp [h]
  have h2 : (T (-1) : L) * T 1 = 1 := by rw [← LaurentPolynomial.T_add]; simp
  refine ⟨fun a b hab => ?_, fun b => ⟨T (-1) * b, ?_⟩⟩
  · simp only [smul_def', h1] at hab
    calc a = T (-1) * (T 1 * a) := by rw [← mul_assoc, h2, one_mul]
      _ = T (-1) * (T 1 * b) := by rw [hab]
      _ = b := by rw [← mul_assoc, h2, one_mul]
  · simp only [smul_def', h1]
    rw [← mul_assoc, mul_comm (T 1 : L), h2, one_mul]

theorem one_eq : (1 : L) = el 1 0 := by simp [el]

theorem h_X0_pow (k : ℕ) (q : Polynomial ℂ) (j : ℤ) : h (X 0) ^ k * el q j = el q (j + k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, ih, h_X0]; congr 1; push_cast; ring

theorem h_X1_pow (k : ℕ) (q : Polynomial ℂ) (j : ℤ) : h (X 1) ^ k * el q j = el (Polynomial.X ^ k * q) (j + k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, ih, h_X1, pow_succ', mul_assoc]; congr 1; push_cast; ring

theorem gen (f : L) : ∃ (k : ℕ) (a : Poly 2), (X 0 : Poly 2) ^ k • f = a • (1 : L) := by
  simp only [smul_def', map_pow]
  have hadd : ∀ a b : L, (∃ (k : ℕ) (p : Poly 2), h (X 0) ^ k * a = h p * 1) → (∃ (k : ℕ) (p : Poly 2), h (X 0) ^ k * b = h p * 1) →
      ∃ (k : ℕ) (p : Poly 2), h (X 0) ^ k * (a + b) = h p * 1 := by
    rintro a b ⟨k, p, h1⟩ ⟨l, p', h2⟩
    refine ⟨k + l, X 0 ^ l * p + X 0 ^ k * p', ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, add_mul, mul_assoc, mul_assoc, ← h1, ← h2]
    ring
  induction f using el_ind with
  | ha a b ha hb => exact hadd a b ha hb
  | h q j =>
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [el_add]; exact hadd _ _ hp hq
    | monomial i c =>
      refine ⟨i + j.natAbs, C c * X 0 ^ (j.natAbs + j).toNat * X 1 ^ i, ?_⟩
      have h1 : 0 ≤ (j.natAbs : ℤ) + j := by omega
      rw [h_X0_pow, map_mul, map_mul, map_pow, map_pow, one_eq, mul_assoc, mul_assoc, h_X1_pow, h_X0_pow, h_C, mul_one,
        Polynomial.C_mul_X_pow_eq_monomial]
      congr 1
      rw [Int.toNat_of_nonneg h1]
      push_cast
      ring

theorem h_inj (a : Poly 2) (ha : a • (1 : L) = 0) : a = 0 := by
  rw [smul_def', mul_one] at ha
  have h1 : ∀ p : Fin 2 → ℂ, eval p (a * X 0) = 0 := by
    intro p
    by_cases hp : p 0 = 0
    · simp [hp]
    · let u : ℂˣ := Units.mk0 (p 0) hp
      let g : L →+* ℂ := LaurentPolynomial.eval₂ (Polynomial.evalRingHom (p 1 / p 0)) u
      have h2 : g.comp h.toRingHom = eval p := by
        apply MvPolynomial.ringHom_ext
        · intro c
          have : h (C c) = LaurentPolynomial.C (Polynomial.C c) := by
            rw [← algebraMap_eq, AlgHom.commutes]
            rfl
          change g (h (C c)) = _
          rw [this]
          simp [g]
        · intro i
          change g (h (X i)) = _
          fin_cases i
          · simp [g, h, u]
          · simp [g, h, u]
            field_simp
      have h3 : eval p a = 0 := by
        rw [← h2]
        change g (h a) = 0
        rw [ha, map_zero]
      simp [h3]
  have h4 : a * X 0 = 0 := MvPolynomial.funext fun p => by rw [h1, map_zero]
  exact (mul_eq_zero.1 h4).resolve_right (X_ne_zero 0)

/-- the lowest coefficient of a product with a function -/
theorem low_coeff (p : Poly 2) : ∀ (q : Polynomial ℂ) (j i : ℤ), i ≤ j →
    (h p * el q j).coeff i = if j = i then Polynomial.C (eval 0 p) * q else 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => intro q j i _; rw [h_C, el_coeff, eval_C]
  | add p q hp hq =>
    intro r j i hij
    rw [map_add, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp _ _ _ hij, hq _ _ _ hij]
    split_ifs
    · rw [map_add, map_add, add_mul]
    · rw [add_zero]
  | mul_X p k hp =>
    intro r j i hij
    have : h (p * X k) * el r j = h p * el (if k = 0 then r else Polynomial.X * r) (j + 1) := by
      rw [map_mul, mul_assoc]
      fin_cases k
      · change h p * (h (X 0) * el r j) = _
        rw [h_X0]; rfl
      · change h p * (h (X 1) * el r j) = _
        rw [h_X1]; rfl
    rw [this, hp _ _ _ (by omega), if_neg (by omega)]
    simp

theorem φ₀_deg (j : ℤ) (q : Polynomial ℂ) (hq : q ≠ 0) : φ₀ j q ≠ 0 ∧ (φ₀ j q).natDegree = q.natDegree + 1 := by
  have h1 : (φ₀ j q).coeff (q.natDegree + 1) = -q.leadingCoeff := by
    rw [φ₀_apply, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, Polynomial.coeff_add, Polynomial.coeff_derivative,
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)]
    simp
  have h2 : (φ₀ j q).coeff (q.natDegree + 1) ≠ 0 := by
    rw [h1]; exact neg_ne_zero.2 (Polynomial.leadingCoeff_ne_zero.2 hq)
  refine ⟨fun h0 => h2 (by rw [h0, Polynomial.coeff_zero]), le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero h2)⟩
  rw [φ₀_apply]
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (Nat.le_succ _)
  · refine Polynomial.natDegree_mul_le.trans ?_
    have h3 : (Polynomial.derivative q + q).natDegree ≤ q.natDegree :=
      (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_derivative_le q).trans (Nat.sub_le _ _)) le_rfl)
    have h4 := Polynomial.natDegree_X_le (R := ℂ)
    omega

theorem dpow_one (α : Fin 2 →₀ ℕ) : ∃ q : Polynomial ℂ, q ≠ 0 ∧ q.natDegree = α 0 ∧ DD.dpow α (1 : L) = el q (-(α.degree : ℤ)) := by
  have h0 : DD.dpow α (1 : L) = (dd 0)^[α 0] ((dd 1)^[α 1] 1) := rfl
  have h1 : ∀ b : ℕ, (dd 1)^[b] (1 : L) = el 1 (-(b : ℤ)) := by
    intro b
    induction b with
    | zero => simp [el]
    | succ b ih =>
      rw [Function.iterate_succ_apply', ih, dd1, tw_apply]
      simp only [Polynomial.derivative_one, zero_add]
      congr 1; push_cast; ring
  have h2 : ∀ (a : ℕ) (j : ℤ), ∃ q : Polynomial ℂ, q ≠ 0 ∧ q.natDegree = a ∧ (dd 0)^[a] (el 1 j) = el q (j - a) := by
    intro a j
    induction a with
    | zero => exact ⟨1, one_ne_zero, by simp, by simp⟩
    | succ a ih =>
      obtain ⟨q, hq, hd, he⟩ := ih
      refine ⟨φ₀ (j - a) q, (φ₀_deg _ q hq).1, by rw [(φ₀_deg _ q hq).2, hd], ?_⟩
      rw [Function.iterate_succ_apply', he, dd0]
      congr 1; push_cast; ring
  obtain ⟨q, hq, hd, he⟩ := h2 (α 0) (-(α 1 : ℤ))
  refine ⟨q, hq, hd, ?_⟩
  rw [h0, h1, he]
  congr 1
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  push_cast; ring

theorem in_ss (ξ : Fin 2 → ℂ) : ((0 : Fin 2 → ℂ), ξ) ∈ DD.singularSupport := by
  classical
  refine ⟨(1 : L), fun k Q hQ hQ0 => ?_⟩
  choose q hq hd he using dpow_one
  have h1 : ∑ α ∈ Q.support, (h (coeff α Q) * el (q α) (-(α.degree : ℤ))).coeff (-(k : ℤ)) = 0 := by
    have h2 := congrArg (fun f : L => f.coeff (-(k : ℤ))) hQ0
    simp only [DStructure.act, he, smul_def', AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply] at h2
    exact h2
  have hdeg : ∀ α ∈ Q.support, α.degree ≤ k := fun α hα => (le_totalDegree hα).trans hQ
  have h2 : ∑ α ∈ Q.support, (if α.degree = k then Polynomial.C (eval 0 (coeff α Q)) * q α else 0) = 0 := by
    refine Eq.trans ?_ h1
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [low_coeff _ _ _ _ (by have := hdeg α hα; omega)]
    refine if_congr ?_ rfl rfl
    omega
  have h3 : ∀ α ∈ Q.support, α.degree = k → eval 0 (coeff α Q) = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨α₀, h4, h5, h6⟩ := hne
    let S := Q.support.filter fun α => α.degree = k ∧ eval 0 (coeff α Q) ≠ 0
    obtain ⟨α, hα, hmax⟩ := S.exists_max_image (fun α => α 0) ⟨α₀, by simp only [S, Finset.mem_filter]; exact ⟨h4, h5, h6⟩⟩
    simp only [S, Finset.mem_filter] at hα hmax
    have h7 := congrArg (fun r : Polynomial ℂ => r.coeff (α 0)) h2
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_zero] at h7
    rw [Finset.sum_eq_single α] at h7
    · rw [if_pos hα.2.1, Polynomial.coeff_C_mul] at h7
      refine mul_ne_zero hα.2.2 ?_ h7
      rw [← hd α]
      exact Polynomial.leadingCoeff_ne_zero.2 (hq α)
    · intro β hβ hne
      split_ifs with hk
      · rw [Polynomial.coeff_C_mul]
        by_cases h8 : eval 0 (coeff β Q) = 0
        · rw [h8, zero_mul]
        · have h9 := hmax β ⟨hβ, hk, h8⟩
          have h10 : β 0 ≠ α 0 := by
            intro h11
            apply hne
            have h12 := hα.2.1
            rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h12 hk
            ext i
            fin_cases i
            · exact h11
            · change β 1 = α 1
              omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hd]; omega), mul_zero]
      · exact Polynomial.coeff_zero _
    · intro h; exact absurd hα.1 h
  have h4 : map (eval (0 : Fin 2 → ℂ)) (homogeneousComponent k Q) = 0 := by
    ext1 α
    rw [coeff_map, coeff_homogeneousComponent, coeff_zero]
    split_ifs with hk
    · by_cases hα : α ∈ Q.support
      · exact h3 α hα hk
      · rw [notMem_support_iff.1 hα, map_zero]
    · exact map_zero _
  simp only [symbol, h4, map_zero]

end example_

end Aux137722

open Aux137722 in
theorem OMA.solution : type_of% @OMA.S_mo_137722.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n M _ _ D Θ L hL hg hv p hp v hvΘ
    exact part1 D Θ L hL hg hv p hp v hvΘ
  · intro n M _ _ D h p hp
    exact part2 D h p hp
  · exact ⟨L, inferInstance, modL, DD, h_unit_bij, ⟨(1 : L), gen, h_inj⟩, in_ss⟩
