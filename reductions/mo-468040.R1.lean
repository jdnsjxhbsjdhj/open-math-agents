import OMAStatements.S_mo_468040

/-! Credit: @bigdegenenergy. -/

namespace OMA.R_mo_468040_R1

open MvPolynomial
open OMA.S_mo_468040 (graphPolynomial alonTarsi completeMultipartite)

/-- The signed coefficient at the balanced exponent in the octahedral graph. -/
def H1 : Prop :=
  coeff (Finsupp.equivFunOnFinite.symm (fun _ : Fin 3 ×ₗ Fin 2 => (2 : ℕ)))
    (graphPolynomial (completeMultipartite 3 2)) = 6

/-- The other graphs with two vertices per part. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≠ 3 →
    coeff (Finsupp.equivFunOnFinite.symm (fun _ : Fin k ×ₗ Fin 2 => k - 1))
      (graphPolynomial (completeMultipartite k 2)) ≠ 0

/-- The balanced coefficient for the larger even part sizes. -/
def H3 : Prop :=
  ∀ k n : ℕ, 2 ≤ k → 4 ≤ n → Even n →
    coeff (Finsupp.equivFunOnFinite.symm (fun _ : Fin k ×ₗ Fin n => (k - 1) * n / 2))
      (graphPolynomial (completeMultipartite k n)) ≠ 0

section

private theorem edgeCondition {k n : ℕ} (v w : Fin k ×ₗ Fin n) :
    (v < w ∧ (completeMultipartite k n).Adj v w) ↔ (ofLex v).1 < (ofLex w).1 := by
  simp only [completeMultipartite, SimpleGraph.fromRel_adj, Prod.Lex.lt_iff]
  constructor
  · rintro ⟨hlt, _, hn⟩
    rcases hlt with hlt | ⟨heq, _⟩
    · exact hlt
    · exact ((hn.elim (fun h => h heq) (fun h => h heq.symm))).elim
  · intro h
    refine ⟨Or.inl h, ?_, Or.inl (ne_of_lt h)⟩
    intro e
    exact (ne_of_lt h) (congrArg (fun x => (ofLex x).1) e)

open Classical in
private theorem edgeCard (k n : ℕ) :
    ((Finset.univ : Finset ((Fin k ×ₗ Fin n) × (Fin k ×ₗ Fin n))).filter
      (fun p => p.1 < p.2 ∧ (completeMultipartite k n).Adj p.1 p.2)).card =
      k.choose 2 * (n * n) := by
  let e := (Finset.univ : Finset ((Fin k ×ₗ Fin n) × (Fin k ×ₗ Fin n))).filter
    (fun p => p.1 < p.2 ∧ (completeMultipartite k n).Adj p.1 p.2)
  change e.card = _
  let s := ((Finset.univ : Finset (Fin k)) ×ˢ Finset.univ).filter
    (fun p => p.1 < p.2)
  let t := s ×ˢ (Finset.univ : Finset (Fin n × Fin n))
  let f : ((Fin k × Fin k) × (Fin n × Fin n)) → ((Fin k ×ₗ Fin n) × (Fin k ×ₗ Fin n)) :=
    fun p => (toLex (p.1.1, p.2.1), toLex (p.1.2, p.2.2))
  have hf := (show Function.Injective f from by
    rintro ⟨⟨i,j⟩,a,b⟩ ⟨⟨i',j'⟩,a',b'⟩ e
    simp only [f, Prod.mk.injEq] at e
    have h₁ : (i, a) = (i', a') := congrArg ofLex e.1
    have h₂ : (j, b) = (j', b') := congrArg ofLex e.2
    simp only [Prod.mk.injEq] at h₁ h₂ ⊢
    tauto)
  have he : t.map ⟨f, hf⟩ = e := by
    ext p
    simp only [e, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, edgeCondition]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2
    · intro h
      exact ⟨(((ofLex p.1).1, (ofLex p.2).1), ((ofLex p.1).2, (ofLex p.2).2)),
        by simp [t, s, h], by simp [f]⟩
  rw [← he, Finset.card_map, Finset.card_product]
  have hs : s.card = k.choose 2 :=
    (Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin k)))).trans (by simp)
  rw [hs]
  simp [Fintype.card_prod]

private theorem balanced_suffices (k n b : ℕ) (hn : 0 < n) (hk : 2 ≤ k)
    (hb : k.choose 2 * (n * n) = (k * n) * b)
    (hc : coeff (Finsupp.equivFunOnFinite.symm (fun _ : Fin k ×ₗ Fin n => b))
      (graphPolynomial (completeMultipartite k n)) ≠ 0) :
    alonTarsi (completeMultipartite k n) = b + 1 := by
  classical
  let V := Fin k ×ₗ Fin n
  let P := graphPolynomial (completeMultipartite k n)
  have hh : P.IsHomogeneous ((k * n) * b) := by
    have hh' := IsHomogeneous.prod
      ((Finset.univ : Finset (V × V)).filter
        (fun p => p.1 < p.2 ∧ (completeMultipartite k n).Adj p.1 p.2))
      (fun p => (X p.1 - X p.2 : MvPolynomial V ℤ)) (fun _ => 1)
      (fun p _ => (isHomogeneous_X ℤ p.1).sub (isHomogeneous_X ℤ p.2))
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, edgeCard k n, hb] at hh'
    exact hh'
  unfold alonTarsi
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨_, mem_support_iff.mpr hc, ?_⟩
    intro v
    simp
  · intro m hm
    obtain ⟨d, hd, hdm⟩ := hm
    have hsum : (∑ v : V, d v) = (k * n) * b := by
      have hdg : Finsupp.weight (fun _ : V => (1 : ℕ)) d = (k * n) * b :=
        hh (mem_support_iff.mp hd)
      rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum] at hdg
      exact hdg
    by_contra! hmb
    have hcard : Fintype.card V = k * n := by simp [V, Fintype.card_prod]
    have hs : (∑ v : V, (d v + 1)) ≤ ∑ _v : V, b :=
      Finset.sum_le_sum fun v _ => (hdm v).trans_le (by omega)
    rw [Finset.sum_add_distrib, hsum] at hs
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard] at hs
    have hp : 0 < k * n := Nat.mul_pos (by omega) hn
    exact (not_lt_of_ge hs) (Nat.lt_add_of_pos_right hp)

private theorem even_card (k n : ℕ) (hn : Even n) :
    k.choose 2 * (n * n) = (k * n) * ((k - 1) * n / 2) := by
  obtain ⟨a, rfl⟩ := hn
  have hd : (k - 1) * (a + a) / 2 = (k - 1) * a := by
    rw [Nat.mul_add]
    omega
  rw [hd]
  have hchoose : k.choose 2 * 2 = k * (k - 1) := by
    rw [Nat.choose_two_right]
    have he : 2 ∣ k * (k - 1) := by
      rcases Nat.even_or_odd k with h | h
      · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _
      · obtain ⟨r, hr⟩ := h
        apply dvd_mul_of_dvd_right
        exact ⟨r, by omega⟩
    omega
  calc
    k.choose 2 * ((a + a) * (a + a)) = (k.choose 2 * 2) * (a * (a + a)) := by ring
    _ = (k * (a + a)) * ((k - 1) * a) := by rw [hchoose]; ring

-- Expanding one factor at a time is a recursion on the remaining edge list.
-- A branch is discarded if choosing its endpoint would make an exponent negative.
private theorem coefficient_expansion {V : Type*} [Fintype V] [DecidableEq V]
    (l : List (V × V)) (d : V → ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm d)
      ((l.map (fun p => X p.1 - X p.2 : V × V → MvPolynomial V ℤ)).prod) =
    l.foldr (fun p rec (e : V → ℕ) =>
      (if e p.1 = 0 then 0 else rec (fun i => e i - if p.1 = i then 1 else 0)) -
      (if e p.2 = 0 then 0 else rec (fun i => e i - if p.2 = i then 1 else 0)))
      (fun e => if ∀ i, e i = 0 then (1 : ℤ) else 0) d := by
  induction l generalizing d with
  | nil =>
    have hzero : (0 : V →₀ ℕ) = Finsupp.equivFunOnFinite.symm d ↔ ∀ i, d i = 0 := by
      rw [Finsupp.ext_iff]
      simp only [Finsupp.zero_apply, Finsupp.equivFunOnFinite_symm_apply_apply, eq_comm]
    simp [coeff_one, hzero]
  | cons p l ih =>
    have hsub (v : V) : Finsupp.equivFunOnFinite.symm d - Finsupp.single v 1 =
        Finsupp.equivFunOnFinite.symm (fun i => d i - if v = i then 1 else 0) := by
      ext i
      simp [Finsupp.single_apply]
    simp only [List.map_cons, List.prod_cons, List.foldr_cons, sub_mul, coeff_sub,
      coeff_X_mul', Finsupp.mem_support_iff, Finsupp.equivFunOnFinite_symm_apply_apply,
      hsub, ih, ite_not]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem octahedral_coefficient : H1 := by
  let a : Fin 3 ×ₗ Fin 2 := toLex (0, 0)
  let b : Fin 3 ×ₗ Fin 2 := toLex (0, 1)
  let c : Fin 3 ×ₗ Fin 2 := toLex (1, 0)
  let d : Fin 3 ×ₗ Fin 2 := toLex (1, 1)
  let e : Fin 3 ×ₗ Fin 2 := toLex (2, 0)
  let f : Fin 3 ×ₗ Fin 2 := toLex (2, 1)
  let l := [(a,c), (a,d), (b,c), (b,d), (a,e), (a,f), (b,e), (b,f),
    (c,e), (c,f), (d,e), (d,f)]
  have hl : l.Nodup := by decide
  have hEnum : l.toFinset = Finset.univ.filter
      (fun p => (ofLex p.1).1 < (ofLex p.2).1) := by decide
  have hp : graphPolynomial (completeMultipartite 3 2) =
      (l.map (fun p => X p.1 - X p.2 : _ → MvPolynomial (Fin 3 ×ₗ Fin 2) ℤ)).prod := by
    classical
    have hEdges : (Finset.univ : Finset ((Fin 3 ×ₗ Fin 2) × (Fin 3 ×ₗ Fin 2))).filter
        (fun p => p.1 < p.2 ∧ (completeMultipartite 3 2).Adj p.1 p.2) = l.toFinset := by
      rw [hEnum]
      ext p
      simp [edgeCondition]
    unfold graphPolynomial
    rw [hEdges]
    exact List.prod_toFinset _ hl
  unfold H1
  rw [hp, coefficient_expansion]
  decide

/-- The degree bound and the computed coefficient give the exact octahedral value. -/
theorem octahedral_alonTarsi : alonTarsi (completeMultipartite 3 2) = 3 := by
  apply balanced_suffices 3 2 2 (by decide) (by decide) (by decide)
  have h := octahedral_coefficient
  unfold H1 at h
  rw [h]
  norm_num

end

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_468040.main := by
  intro h1 h2 h3 k n hk hn he
  apply balanced_suffices k n _ hn hk (even_card k n he)
  by_cases hn2 : n = 2
  · subst n
    have hb : (k - 1) * 2 / 2 = k - 1 := by omega
    rw [hb]
    by_cases hk3 : k = 3
    · subst k
      change coeff (Finsupp.equivFunOnFinite.symm (fun _ : Fin 3 ×ₗ Fin 2 => (2 : ℕ)))
        (graphPolynomial (completeMultipartite 3 2)) ≠ 0
      have h := h1
      unfold H1 at h
      rw [h]
      norm_num
    · exact h2 k hk hk3
  · obtain ⟨a, ha⟩ := he
    exact h3 k n hk (by omega) ⟨a, ha⟩

end OMA.R_mo_468040_R1
