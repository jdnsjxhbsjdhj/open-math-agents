import OMAReductions.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2

/-! Reduction of step `opg-what-is-the-largest-graph-of-positive-curvature.R2.H3.R2.H1`
(= Proposition 3.4 of L. Ghidelli, arXiv:1708.08502v2, paper lines 506-569: a pairing
`phi : V x F~ -> Q>=0` with (3.1) and the nine charge lower bounds) into the four local
estimates of the paper's sections 7-15.  `main` builds the pairing explicitly from the weight
tables of sections 4 and 5 (Tables 4.1-4.5 and 5.1-5.9) and proves, from the four hypotheses,
clauses (a), (b), (3.1) and the charge bounds for face sizes 5 and 13 and for the auxiliary
symbol `spade` (paper sections 6, 9, 14) itself; each hypothesis carries one group of the
remaining per-face-size estimates and is documented with its paper section and lines.
One weight deviates from the paper: rule `R(3,3,4,a)` of Table 5.7 is taken with `r = 1/2`
rather than `r = 3/4` at `a = 7`, which repairs the paper's case `B = 0, A = 4` of section 7
and changes nothing else (see `H1`). -/

namespace OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2_H1_R2
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open scoped Classical
section Shapes
private theorem mem_triple (p q s j : ℕ) :
    j ∈ ({p, q, s} : Multiset ℕ) ↔ (j = p ∨ j = q ∨ j = s) := by simp
private theorem mem_quad (p q s t j : ℕ) :
    j ∈ ({p, q, s, t} : Multiset ℕ) ↔ (j = p ∨ j = q ∨ j = s ∨ j = t) := by simp
private theorem triple_facts (x y z p q s : ℕ) (h : ({x, y, z} : Multiset ℕ) = {p, q, s}) :
    x + y + z = p + q + s ∧ (x = p ∨ x = q ∨ x = s) ∧ (y = p ∨ y = q ∨ y = s)
      ∧ (z = p ∨ z = q ∨ z = s) ∧ (p = x ∨ p = y ∨ p = z) ∧ (q = x ∨ q = y ∨ q = z)
      ∧ (s = x ∨ s = y ∨ s = z) := by
  have hsum := congrArg Multiset.sum h
  simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
  exact ⟨by omega,
    (mem_triple p q s x).1 (by rw [← h]; simp),
    (mem_triple p q s y).1 (by rw [← h]; simp),
    (mem_triple p q s z).1 (by rw [← h]; simp),
    (mem_triple x y z p).1 (by rw [h]; simp),
    (mem_triple x y z q).1 (by rw [h]; simp),
    (mem_triple x y z s).1 (by rw [h]; simp)⟩
private theorem le_of_mem_triple (x y z j : ℕ) (hxy : x ≤ y) (hyz : y ≤ z)
    (hj : j = x ∨ j = y ∨ j = z) : x ≤ j ∧ j ≤ z := by omega
private theorem triple_sorted (x y z p q s : ℕ) (hxy : x ≤ y) (hyz : y ≤ z)
    (h : ({x, y, z} : Multiset ℕ) = {p, q, s}) :
    x = min p (min q s) ∧ z = max p (max q s) ∧ x + y + z = p + q + s := by
  obtain ⟨hsum, m1, m2, m3, m4, m5, m6⟩ := triple_facts x y z p q s h
  obtain ⟨hp1, hp2⟩ := le_of_mem_triple x y z p hxy hyz m4
  obtain ⟨hq1, hq2⟩ := le_of_mem_triple x y z q hxy hyz m5
  obtain ⟨hr1, hr2⟩ := le_of_mem_triple x y z s hxy hyz m6
  clear m2 m4 m5 m6 h
  exact ⟨by omega, by omega, by omega⟩
private theorem card_triple (x y z : ℕ) : ({x, y, z} : Multiset ℕ).card = 3 := by simp
private theorem card_quad (x y z t : ℕ) : ({x, y, z, t} : Multiset ℕ).card = 4 := by simp
private theorem triple_ne_quad (x y z p q s t : ℕ) :
    ({x, y, z} : Multiset ℕ) ≠ {p, q, s, t} := by
  intro hh
  have hc := congrArg Multiset.card hh
  rw [card_triple, card_quad] at hc
  omega
private theorem sup_triple (x y z : ℕ) : ({x, y, z} : Multiset ℕ).sup = max x (max y z) := by
  refine le_antisymm (Multiset.sup_le.2 fun b hb => ?_) ?_
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb
    rcases hb with h | h | h <;> omega
  · have h1 : x ≤ ({x, y, z} : Multiset ℕ).sup := Multiset.le_sup (by simp)
    have h2 : y ≤ ({x, y, z} : Multiset ℕ).sup := Multiset.le_sup (by simp)
    have h3 : z ≤ ({x, y, z} : Multiset ℕ).sup := Multiset.le_sup (by simp)
    omega
private theorem sup_quad (x y z t : ℕ) :
    ({x, y, z, t} : Multiset ℕ).sup = max x (max y (max z t)) := by
  refine le_antisymm (Multiset.sup_le.2 fun c hc => ?_) ?_
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hc
    rcases hc with h | h | h | h <;> omega
  · have h1 : x ≤ ({x, y, z, t} : Multiset ℕ).sup := Multiset.le_sup (by simp)
    have h2 : y ≤ ({x, y, z, t} : Multiset ℕ).sup := Multiset.le_sup (by simp)
    have h3 : z ≤ ({x, y, z, t} : Multiset ℕ).sup := Multiset.le_sup (by simp)
    have h4 : t ≤ ({x, y, z, t} : Multiset ℕ).sup := Multiset.le_sup (by simp)
    omega
private theorem quad_ne_triple (x y z t p q s : ℕ) :
    ({x, y, z, t} : Multiset ℕ) ≠ {p, q, s} := by
  intro hh
  have hc := congrArg Multiset.card hh
  rw [card_quad, card_triple] at hc
  omega
private theorem quad_facts (x y z t p q s u : ℕ)
    (h : ({x, y, z, t} : Multiset ℕ) = {p, q, s, u}) :
    x + y + z + t = p + q + s + u ∧ (p = x ∨ p = y ∨ p = z ∨ p = t)
      ∧ (q = x ∨ q = y ∨ q = z ∨ q = t) ∧ (s = x ∨ s = y ∨ s = z ∨ s = t)
      ∧ (u = x ∨ u = y ∨ u = z ∨ u = t) := by
  have hsum := congrArg Multiset.sum h
  simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
  exact ⟨by omega,
    (mem_quad x y z t p).1 (by rw [h]; simp),
    (mem_quad x y z t q).1 (by rw [h]; simp),
    (mem_quad x y z t s).1 (by rw [h]; simp),
    (mem_quad x y z t u).1 (by rw [h]; simp)⟩
private theorem count_triple (x y z j : ℕ) :
    ({x, y, z} : Multiset ℕ).count j =
      (if j = x then 1 else 0) + (if j = y then 1 else 0) + (if j = z then 1 else 0) := by
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  ring
private theorem reg_numeric (x y z : ℕ) (hxy : x ≤ y) (hyz : y ≤ z)
    (hr : ((∃ a, 13 ≤ a ∧ a ≤ 41 ∧ a ≠ 19 ∧ ({x, y, z} : Multiset ℕ) = {3, 3, a})
      ∨ ({x, y, z} : Multiset ℕ) = {3, 5, 40} ∨ ({x, y, z} : Multiset ℕ) = {3, 5, 41}
      ∨ (∃ a, 14 ≤ a ∧ a ≤ 41 ∧ a ≠ 19 ∧ ({x, y, z} : Multiset ℕ) = {3, 6, a})
      ∨ (∃ a, 14 ≤ a ∧ a ≤ 41 ∧ a ≠ 19 ∧ ({x, y, z} : Multiset ℕ) = {3, 7, a})
      ∨ (∃ a, 6 ≤ a ∧ a ≤ 12 ∧ a ≠ 11 ∧ ({x, y, z} : Multiset ℕ) = {3, a, 11})
      ∨ (∃ a, 14 ≤ a ∧ a ≤ 23 ∧ a ≠ 19 ∧ ({x, y, z} : Multiset ℕ) = {3, 8, a})
      ∨ (∃ a, 14 ≤ a ∧ a ≤ 17 ∧ ({x, y, z} : Multiset ℕ) = {3, 9, a})
      ∨ ({x, y, z} : Multiset ℕ) = {3, 10, 14}
      ∨ (∃ a, (a = 5 ∨ a = 7 ∨ a = 11 ∨ a = 13 ∨ a = 19) ∧ ({x, y, z} : Multiset ℕ) = {4, 4, a})
      ∨ (∃ a, 8 ≤ a ∧ a ≤ 18 ∧ a ≠ 11 ∧ ({x, y, z} : Multiset ℕ) = {4, 5, a})
      ∨ ({x, y, z} : Multiset ℕ) = {4, 6, 7} ∨ ({x, y, z} : Multiset ℕ) = {4, 6, 11}
      ∨ ({x, y, z} : Multiset ℕ) = {4, 7, 8} ∨ ({x, y, z} : Multiset ℕ) = {4, 7, 9}
      ∨ (∃ a, 13 ≤ a ∧ a ≤ 41 ∧ a ≠ 19 ∧ ({x, y, z} : Multiset ℕ) = {3, 3, 3, a})
      ∨ ({x, y, z} : Multiset ℕ) = {3, 3, 4, 11})) :
    (x = 3 ∧ y = 3 ∧ 13 ≤ z ∧ z ≤ 41 ∧ z ≠ 19)
    ∨ (x = 3 ∧ y = 5 ∧ (z = 40 ∨ z = 41))
    ∨ (x = 3 ∧ y = 6 ∧ 14 ≤ z ∧ z ≤ 41 ∧ z ≠ 19)
    ∨ (x = 3 ∧ y = 7 ∧ 14 ≤ z ∧ z ≤ 41 ∧ z ≠ 19)
    ∨ (x = 3 ∧ 6 ≤ y ∧ y ≤ 10 ∧ z = 11)
    ∨ (x = 3 ∧ y = 11 ∧ z = 12)
    ∨ (x = 3 ∧ y = 8 ∧ 14 ≤ z ∧ z ≤ 23 ∧ z ≠ 19)
    ∨ (x = 3 ∧ y = 9 ∧ 14 ≤ z ∧ z ≤ 17)
    ∨ (x = 3 ∧ y = 10 ∧ z = 14)
    ∨ (x = 4 ∧ y = 4 ∧ (z = 5 ∨ z = 7 ∨ z = 11 ∨ z = 13 ∨ z = 19))
    ∨ (x = 4 ∧ y = 5 ∧ 8 ≤ z ∧ z ≤ 18 ∧ z ≠ 11)
    ∨ (x = 4 ∧ y = 6 ∧ (z = 7 ∨ z = 11))
    ∨ (x = 4 ∧ y = 7 ∧ (z = 8 ∨ z = 9)) := by
  rcases hr with ⟨a, ha1, ha2, ha3, h⟩ | h | h | ⟨a, ha1, ha2, ha3, h⟩
    | ⟨a, ha1, ha2, ha3, h⟩ | ⟨a, ha1, ha2, ha3, h⟩ | ⟨a, ha1, ha2, ha3, h⟩ | ⟨a, ha1, ha2, h⟩
    | h | ⟨a, ha1, h⟩ | ⟨a, ha1, ha2, ha3, h⟩ | h | h | h | h | ⟨a, ha1, ha2, ha3, h⟩ | h
  · obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 3 3 a hxy hyz h
    left; omega
  · obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 3 5 40 hxy hyz h
    right; left; omega
  · obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 3 5 41 hxy hyz h
    right; left; omega
  · obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 3 6 a hxy hyz h
    iterate 2 right
    left; omega
  · obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 3 7 a hxy hyz h
    iterate 3 right
    left; omega
  · obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 3 a 11 hxy hyz h
    rcases (by omega : a ≤ 10 ∨ a = 12) with ha4 | ha4
    · iterate 4 right
      left; omega
    · iterate 5 right
      left; omega
  · obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 3 8 a hxy hyz h
    iterate 6 right
    left; omega
  · obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 3 9 a hxy hyz h
    iterate 7 right
    left; omega
  · obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 3 10 14 hxy hyz h
    iterate 8 right
    left; omega
  · obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 4 4 a hxy hyz h
    iterate 9 right
    left; omega
  · obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 4 5 a hxy hyz h
    iterate 10 right
    left; omega
  · obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 4 6 7 hxy hyz h
    iterate 11 right
    left; omega
  · obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 4 6 11 hxy hyz h
    iterate 11 right
    left; omega
  · obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 4 7 8 hxy hyz h
    iterate 12 right
    omega
  · obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 4 7 9 hxy hyz h
    iterate 12 right
    omega
  · exact absurd h (triple_ne_quad x y z 3 3 3 a)
  · exact absurd h (triple_ne_quad x y z 3 3 4 11)
private theorem spade_numeric (x y z : ℕ) (hxy : x ≤ y) (hyz : y ≤ z)
    (hsp : ((∃ a, 5 ≤ a ∧ a ≤ 10 ∧ ({x, y, z} : Multiset ℕ) = {3, 3, a})
      ∨ (∃ a, 5 ≤ a ∧ a ≤ 10 ∧ ({x, y, z} : Multiset ℕ) = {3, 5, a})
      ∨ (∃ a, 6 ≤ a ∧ a ≤ 10 ∧ a ≠ 7 ∧ ({x, y, z} : Multiset ℕ) = {3, 6, a})
      ∨ (∃ a, 5 ≤ a ∧ a ≤ 10 ∧ ({x, y, z} : Multiset ℕ) = {3, a, 12})
      ∨ (∃ a, 5 ≤ a ∧ a ≤ 10 ∧ ({x, y, z} : Multiset ℕ) = {3, a, 13})
      ∨ (∃ a, (a = 3 ∨ a = 6 ∨ a = 7 ∨ a = 8) ∧ ({x, y, z} : Multiset ℕ) = {3, a, 19})
      ∨ (∃ a, 6 ≤ a ∧ a ≤ 41 ∧ a ≠ 7 ∧ a ≠ 11 ∧ a ≠ 13 ∧ a ≠ 19 ∧
          ({x, y, z} : Multiset ℕ) = {4, 4, a})
      ∨ (∃ a, (a = 6 ∨ a = 8 ∨ a = 9 ∨ a = 10) ∧ ({x, y, z} : Multiset ℕ) = {4, 6, a})
      ∨ (∃ a, 5 ≤ a ∧ a ≤ 9 ∧ ({x, y, z} : Multiset ℕ) = {5, 5, a})
      ∨ ({x, y, z} : Multiset ℕ) = {5, 6, 6}
      ∨ ({x, y, z} : Multiset ℕ) = {3, 3, 3, 19}
      ∨ (∃ a, (a = 8 ∨ a = 9 ∨ a = 10) ∧ ({x, y, z} : Multiset ℕ) = {3, 3, 4, a})
      ∨ (∃ a, (a = 5 ∨ a = 6) ∧ ({x, y, z} : Multiset ℕ) = {3, 3, 5, a}))) :
    (x = 3 ∧ y = 3 ∧ 5 ≤ z ∧ z ≤ 10)
    ∨ (x = 3 ∧ y = 5 ∧ 5 ≤ z ∧ z ≤ 10)
    ∨ (x = 3 ∧ y = 6 ∧ 6 ≤ z ∧ z ≤ 10 ∧ z ≠ 7)
    ∨ (x = 3 ∧ 5 ≤ y ∧ y ≤ 10 ∧ z = 12)
    ∨ (x = 3 ∧ 5 ≤ y ∧ y ≤ 10 ∧ z = 13)
    ∨ (x = 3 ∧ (y = 3 ∨ y = 6 ∨ y = 7 ∨ y = 8) ∧ z = 19)
    ∨ (x = 4 ∧ y = 4 ∧ 6 ≤ z ∧ z ≤ 41 ∧ z ≠ 7 ∧ z ≠ 11 ∧ z ≠ 13 ∧ z ≠ 19)
    ∨ (x = 4 ∧ y = 6 ∧ (z = 6 ∨ z = 8 ∨ z = 9 ∨ z = 10))
    ∨ (x = 5 ∧ y = 5 ∧ 5 ≤ z ∧ z ≤ 9)
    ∨ (x = 5 ∧ y = 6 ∧ z = 6) := by
  rcases hsp with ⟨a, ha1, ha2, h⟩ | ⟨a, ha1, ha2, h⟩ | ⟨a, ha1, ha2, ha3, h⟩
    | ⟨a, ha1, ha2, h⟩ | ⟨a, ha1, ha2, h⟩ | ⟨a, ha1, h⟩
    | ⟨a, ha1, ha2, ha3, ha4, ha5, ha6, h⟩ | ⟨a, ha1, h⟩ | ⟨a, ha1, ha2, h⟩
    | h | h | ⟨a, ha1, h⟩ | ⟨a, ha1, h⟩
  · obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 3 3 a hxy hyz h
    left; omega
  · obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 3 5 a hxy hyz h
    right; left; omega
  · obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 3 6 a hxy hyz h
    iterate 2 right
    left; omega
  · obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 3 a 12 hxy hyz h
    iterate 3 right
    left; omega
  · obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 3 a 13 hxy hyz h
    iterate 4 right
    left; omega
  · obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 3 a 19 hxy hyz h
    iterate 5 right
    left; omega
  · obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 4 4 a hxy hyz h
    iterate 6 right
    left; omega
  · obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 4 6 a hxy hyz h
    iterate 7 right
    left; omega
  · obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 5 5 a hxy hyz h
    iterate 8 right
    left; omega
  · obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 5 6 6 hxy hyz h
    iterate 9 right
    omega
  · exact absurd h (triple_ne_quad x y z 3 3 3 19)
  · exact absurd h (triple_ne_quad x y z 3 3 4 a)
  · exact absurd h (triple_ne_quad x y z 3 3 5 a)
private theorem semireg_numeric (x y z : ℕ) (hxy : x ≤ y) (hyz : y ≤ z)
    (hsr : (({x, y, z} : Multiset ℕ) = {3, 5, 11}
      ∨ (∃ a, 14 ≤ a ∧ a ≤ 39 ∧ ({x, y, z} : Multiset ℕ) = {3, 5, a})
      ∨ ({x, y, z} : Multiset ℕ) = {3, 11, 11} ∨ ({x, y, z} : Multiset ℕ) = {3, 11, 13}
      ∨ ({x, y, z} : Multiset ℕ) = {4, 5, 5} ∨ ({x, y, z} : Multiset ℕ) = {4, 5, 7}
      ∨ ({x, y, z} : Multiset ℕ) = {4, 5, 11} ∨ ({x, y, z} : Multiset ℕ) = {4, 5, 19}
      ∨ ({x, y, z} : Multiset ℕ) = {4, 7, 7})) :
    (x = 3 ∧ y = 5 ∧ (z = 11 ∨ (14 ≤ z ∧ z ≤ 39)))
    ∨ (x = 3 ∧ y = 11 ∧ (z = 11 ∨ z = 13))
    ∨ (x = 4 ∧ y = 5 ∧ (z = 5 ∨ z = 7 ∨ z = 11 ∨ z = 19))
    ∨ (x = 4 ∧ y = 7 ∧ z = 7) := by
  rcases hsr with h | ⟨a, ha1, ha2, h⟩ | h | h | h | h | h | h | h
  · obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 3 5 11 hxy hyz h
    left; omega
  · obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 3 5 a hxy hyz h
    left; omega
  · obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 3 11 11 hxy hyz h
    right; left; omega
  · obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 3 11 13 hxy hyz h
    right; left; omega
  · obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 4 5 5 hxy hyz h
    iterate 2 right
    left; omega
  · obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 4 5 7 hxy hyz h
    iterate 2 right
    left; omega
  · obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 4 5 11 hxy hyz h
    iterate 2 right
    left; omega
  · obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 4 5 19 hxy hyz h
    iterate 2 right
    left; omega
  · obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 4 7 7 hxy hyz h
    iterate 3 right
    omega
variable {n : ℕ} {G : SimpleGraph (Fin n)}
private theorem faceSize_const (r : Equiv.Perm G.Dart) (d e : G.Dart)
    (h : (faceSuccessor r).SameCycle d e) : faceSize r d = faceSize r e := by
  unfold faceSize
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun x =>
    ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩))
private theorem faceSize_of_quot_eq (r : Equiv.Perm G.Dart) (d e : G.Dart)
    (h : Quot.mk (faceSuccessor r).SameCycle d = Quot.mk (faceSuccessor r).SameCycle e) :
    faceSize r d = faceSize r e :=
  congrArg (Quot.lift (faceSize r) (faceSize_const r)) h
private theorem faceSize_of_quot (r : Equiv.Perm G.Dart)
    (σ : Quot (faceSuccessor r).SameCycle) (k : ℕ)
    (hk : Quot.lift (faceSize r) (faceSize_const r) σ = k) (d : G.Dart)
    (h : Quot.mk (faceSuccessor r).SameCycle d = σ) : faceSize r d = k := by
  rw [← h] at hk
  exact hk
private theorem slot_eval (r : Equiv.Perm G.Dart) (v : Fin n) (w : ℕ → ℚ)
    (σ : Quot (faceSuccessor r).SameCycle) (d0 : G.Dart)
    (hd0 : d0.fst = v) (hσ : Quot.mk (faceSuccessor r).SameCycle d0 = σ)
    (hcount : Multiset.count (faceSize r d0)
        (Multiset.map (faceSize r)
          (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val) = 1) :
    ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
      (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
          Quot (faceSuccessor r).SameCycle ⊕ Bool) = Sum.inl σ then w (faceSize r d) else 0)
      = w (faceSize r d0) := by
  classical
  have hd0S : d0 ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hd0⟩
  rw [Multiset.count_map] at hcount
  have huniq : ∀ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
      Quot.mk (faceSuccessor r).SameCycle d = σ → d = d0 := by
    intro d hdS hdq
    obtain ⟨c, hc⟩ := Multiset.card_eq_one.1 hcount
    have hfs : faceSize r d = faceSize r d0 :=
      faceSize_of_quot_eq r d d0 (by rw [hdq, hσ])
    have h1 : d ∈ Multiset.filter (fun x => faceSize r d0 = faceSize r x)
        (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val :=
      Multiset.mem_filter.2 ⟨hdS, hfs.symm⟩
    have h2 : d0 ∈ Multiset.filter (fun x => faceSize r d0 = faceSize r x)
        (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val :=
      Multiset.mem_filter.2 ⟨hd0S, rfl⟩
    rw [hc] at h1 h2
    simp only [Multiset.mem_singleton] at h1 h2
    rw [h1, h2]
  have hzero : ∀ b ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), b ≠ d0 →
      (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle b) :
          Quot (faceSuccessor r).SameCycle ⊕ Bool) = Sum.inl σ
        then w (faceSize r b) else 0) = 0 := by
    intro b hb hne
    refine if_neg ?_
    intro h
    exact hne (huniq b hb (by simpa using h))
  rw [Finset.sum_eq_single_of_mem d0 hd0S hzero, hσ]
  simp
private theorem slot_eval_vector (r : Equiv.Perm G.Dart) (v : Fin n) (w : ℕ → ℚ)
    (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r)
      (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val = m)
    (σ : Quot (faceSuccessor r).SameCycle) (d0 : G.Dart) (k : ℕ)
    (hd0 : d0.fst = v) (hσ : Quot.mk (faceSuccessor r).SameCycle d0 = σ)
    (hsz : faceSize r d0 = k) (hcount : Multiset.count k m = 1) :
    ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
      (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
          Quot (faceSuccessor r).SameCycle ⊕ Bool) = Sum.inl σ then w (faceSize r d) else 0)
      = w k := by
  have h := slot_eval r v w σ d0 hd0 hσ (by rw [hm, hsz]; exact hcount)
  rw [h, hsz]
private theorem phi_inl_qq0 (r : Equiv.Perm G.Dart) (v : Fin n)
    (φ : Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (A : Finset (Quot (faceSuccessor r).SameCycle ⊕ Bool))
    (rem : Quot (faceSuccessor r).SameCycle ⊕ Bool)
    (wv : G.Dart → ℚ) (s1 d1 qq cap : ℚ)
    (hφ : ∀ τ, φ τ =
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then wv d else 0))
      + (if τ = Sum.inr false then s1 else 0)
      + (if τ = Sum.inr true then d1 else 0)
      + (∑ t ∈ A, if t = τ then qq else 0)
      + (if τ = rem then (cap - (A.card : ℚ)) * qq else 0))
    (σ : Quot (faceSuccessor r).SameCycle) (hq0 : qq = 0) :
    φ (Sum.inl σ) = ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
      (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
          Quot (faceSuccessor r).SameCycle ⊕ Bool) = Sum.inl σ then wv d else 0) := by
  classical
  have e1 : (Sum.inl σ : Quot (faceSuccessor r).SameCycle ⊕ Bool) ≠ Sum.inr false := by simp
  have e2 : (Sum.inl σ : Quot (faceSuccessor r).SameCycle ⊕ Bool) ≠ Sum.inr true := by simp
  have e4 : ∑ t ∈ A,
      (if t = (Sum.inl σ : Quot (faceSuccessor r).SameCycle ⊕ Bool) then qq else 0) = 0 :=
    Finset.sum_eq_zero fun t _ => by rw [hq0, ite_self]
  rw [hφ, if_neg e1, if_neg e2, e4, hq0, mul_zero, ite_self]
  ring
private theorem spec_exact_qq0 (r : Equiv.Perm G.Dart) (v : Fin n)
    (φ : Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (A : Finset (Quot (faceSuccessor r).SameCycle ⊕ Bool))
    (rem : Quot (faceSuccessor r).SameCycle ⊕ Bool)
    (w : ℕ → ℚ) (s1 d1 qq cap : ℚ)
    (hφ : ∀ τ, φ τ =
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then w (faceSize r d) else 0))
      + (if τ = Sum.inr false then s1 else 0)
      + (if τ = Sum.inr true then d1 else 0)
      + (∑ t ∈ A, if t = τ then qq else 0)
      + (if τ = rem then (cap - (A.card : ℚ)) * qq else 0))
    (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r)
      (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val = m)
    (σ : Quot (faceSuccessor r).SameCycle) (d0 : G.Dart) (k : ℕ)
    (hd0 : d0.fst = v) (hσ : Quot.mk (faceSuccessor r).SameCycle d0 = σ)
    (hsz : faceSize r d0 = k) (hcount : Multiset.count k m = 1) (hq0 : qq = 0) :
    φ (Sum.inl σ) = w k :=
  (phi_inl_qq0 r v φ A rem (fun d => w (faceSize r d)) s1 d1 qq cap hφ σ hq0).trans
    (slot_eval_vector r v w m hm σ d0 k hd0 hσ hsz hcount)
private theorem spec_lower (r : Equiv.Perm G.Dart) (v : Fin n)
    (φ : Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (A : Finset (Quot (faceSuccessor r).SameCycle ⊕ Bool))
    (rem : Quot (faceSuccessor r).SameCycle ⊕ Bool)
    (w : ℕ → ℚ) (s1 d1 qq cap : ℚ)
    (hφ : ∀ τ, φ τ =
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then w (faceSize r d) else 0))
      + (if τ = Sum.inr false then s1 else 0)
      + (if τ = Sum.inr true then d1 else 0)
      + (∑ t ∈ A, if t = τ then qq else 0)
      + (if τ = rem then (cap - (A.card : ℚ)) * qq else 0))
    (hw : ∀ j, (0 : ℚ) ≤ w j) (hq : (0 : ℚ) ≤ qq) (hcap : (A.card : ℚ) ≤ cap)
    (σ : Quot (faceSuccessor r).SameCycle) (d0 : G.Dart) (k : ℕ)
    (hd0 : d0.fst = v) (hσ : Quot.mk (faceSuccessor r).SameCycle d0 = σ)
    (hsz : faceSize r d0 = k) :
    w k ≤ φ (Sum.inl σ) := by
  classical
  have e1 : (Sum.inl σ : Quot (faceSuccessor r).SameCycle ⊕ Bool) ≠ Sum.inr false := by simp
  have e2 : (Sum.inl σ : Quot (faceSuccessor r).SameCycle ⊕ Bool) ≠ Sum.inr true := by simp
  have hd0S : d0 ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hd0⟩
  have hterm : ∀ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
      (0 : ℚ) ≤ (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
        Quot (faceSuccessor r).SameCycle ⊕ Bool) = Sum.inl σ then w (faceSize r d) else 0) := by
    intro d _
    by_cases hc : (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
        Quot (faceSuccessor r).SameCycle ⊕ Bool) = Sum.inl σ
    · rw [if_pos hc]; exact hw _
    · exact le_of_eq (if_neg hc).symm
  have hsum : w k ≤ ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
      (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
        Quot (faceSuccessor r).SameCycle ⊕ Bool) = Sum.inl σ then w (faceSize r d) else 0) := by
    have h1 := Finset.single_le_sum hterm hd0S
    have hpos : (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d0) :
        Quot (faceSuccessor r).SameCycle ⊕ Bool) = Sum.inl σ := by rw [hσ]
    rwa [if_pos hpos, hsz] at h1
  have hA0 : (0 : ℚ) ≤ ∑ t ∈ A,
      (if t = (Sum.inl σ : Quot (faceSuccessor r).SameCycle ⊕ Bool) then qq else 0) := by
    refine Finset.sum_nonneg fun t _ => ?_
    by_cases hc : t = (Sum.inl σ : Quot (faceSuccessor r).SameCycle ⊕ Bool)
    · rw [if_pos hc]; exact hq
    · exact le_of_eq (if_neg hc).symm
  have hrem0 : (0 : ℚ) ≤ (if (Sum.inl σ : Quot (faceSuccessor r).SameCycle ⊕ Bool) = rem
      then (cap - (A.card : ℚ)) * qq else 0) := by
    by_cases hc : (Sum.inl σ : Quot (faceSuccessor r).SameCycle ⊕ Bool) = rem
    · rw [if_pos hc]; exact mul_nonneg (by linarith) hq
    · exact le_of_eq (if_neg hc).symm
  rw [hφ, if_neg e1, if_neg e2]
  linarith
private theorem legal_target_ne (r : Equiv.Perm G.Dart) (σ : Quot (faceSuccessor r).SameCycle)
    (k : ℕ) (hk : Quot.lift (faceSize r) (faceSize_const r) σ = k)
    (t : Quot (faceSuccessor r).SameCycle ⊕ Bool)
    (ht : ∀ σ', t = Sum.inl σ' → Quot.lift (faceSize r) (faceSize_const r) σ' ≠ k) :
    t ≠ Sum.inl σ := fun h => ht σ h hk
private theorem phi_inl (r : Equiv.Perm G.Dart) (v : Fin n)
    (φ : Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (A : Finset (Quot (faceSuccessor r).SameCycle ⊕ Bool))
    (rem : Quot (faceSuccessor r).SameCycle ⊕ Bool)
    (wv : G.Dart → ℚ) (s1 d1 qq cap : ℚ)
    (hφ : ∀ τ, φ τ =
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then wv d else 0))
      + (if τ = Sum.inr false then s1 else 0)
      + (if τ = Sum.inr true then d1 else 0)
      + (∑ t ∈ A, if t = τ then qq else 0)
      + (if τ = rem then (cap - (A.card : ℚ)) * qq else 0))
    (σ : Quot (faceSuccessor r).SameCycle)
    (hA : ∀ t ∈ A, t ≠ Sum.inl σ) (hrem : rem ≠ Sum.inl σ) :
    φ (Sum.inl σ) = ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
      (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
          Quot (faceSuccessor r).SameCycle ⊕ Bool) = Sum.inl σ then wv d else 0) := by
  classical
  have e1 : (Sum.inl σ : Quot (faceSuccessor r).SameCycle ⊕ Bool) ≠ Sum.inr false := by simp
  have e2 : (Sum.inl σ : Quot (faceSuccessor r).SameCycle ⊕ Bool) ≠ Sum.inr true := by simp
  have e3 : (Sum.inl σ : Quot (faceSuccessor r).SameCycle ⊕ Bool) ≠ rem := fun h => hrem h.symm
  have e4 : ∑ t ∈ A,
      (if t = (Sum.inl σ : Quot (faceSuccessor r).SameCycle ⊕ Bool) then qq else 0) = 0 :=
    Finset.sum_eq_zero fun t ht => if_neg (hA t ht)
  rw [hφ, if_neg e1, if_neg e2, if_neg e3, e4]
  ring
private theorem spec_exact (r : Equiv.Perm G.Dart) (v : Fin n)
    (φ : Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (A : Finset (Quot (faceSuccessor r).SameCycle ⊕ Bool))
    (rem : Quot (faceSuccessor r).SameCycle ⊕ Bool)
    (w : ℕ → ℚ) (s1 d1 qq cap : ℚ)
    (hφ : ∀ τ, φ τ =
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then w (faceSize r d) else 0))
      + (if τ = Sum.inr false then s1 else 0)
      + (if τ = Sum.inr true then d1 else 0)
      + (∑ t ∈ A, if t = τ then qq else 0)
      + (if τ = rem then (cap - (A.card : ℚ)) * qq else 0))
    (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r)
      (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val = m)
    (σ : Quot (faceSuccessor r).SameCycle) (d0 : G.Dart) (k : ℕ)
    (hd0 : d0.fst = v) (hσ : Quot.mk (faceSuccessor r).SameCycle d0 = σ)
    (hsz : faceSize r d0 = k) (hcount : Multiset.count k m = 1)
    (hA : ∀ t ∈ A, t ≠ Sum.inl σ) (hrem : rem ≠ Sum.inl σ) :
    φ (Sum.inl σ) = w k :=
  (phi_inl r v φ A rem (fun d => w (faceSize r d)) s1 d1 qq cap hφ σ hA hrem).trans
    (slot_eval_vector r v w m hm σ d0 k hd0 hσ hsz hcount)
private theorem spec_zero (r : Equiv.Perm G.Dart) (v : Fin n)
    (φ : Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (A : Finset (Quot (faceSuccessor r).SameCycle ⊕ Bool))
    (rem : Quot (faceSuccessor r).SameCycle ⊕ Bool)
    (w : ℕ → ℚ) (s1 d1 qq cap : ℚ)
    (hφ : ∀ τ, φ τ =
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then w (faceSize r d) else 0))
      + (if τ = Sum.inr false then s1 else 0)
      + (if τ = Sum.inr true then d1 else 0)
      + (∑ t ∈ A, if t = τ then qq else 0)
      + (if τ = rem then (cap - (A.card : ℚ)) * qq else 0))
    (σ : Quot (faceSuccessor r).SameCycle)
    (hA : ∀ t ∈ A, t ≠ Sum.inl σ) (hrem : rem ≠ Sum.inl σ)
    (hw : ∀ d : G.Dart, d.fst = v →
      Quot.mk (faceSuccessor r).SameCycle d = σ → w (faceSize r d) = 0) :
    φ (Sum.inl σ) = 0 := by
  classical
  refine (phi_inl r v φ A rem (fun d => w (faceSize r d)) s1 d1 qq cap hφ σ hA hrem).trans ?_
  refine Finset.sum_eq_zero fun d hd => ?_
  by_cases hq : (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
      Quot (faceSuccessor r).SameCycle ⊕ Bool) = Sum.inl σ
  · rw [if_pos hq]
    exact hw d (Finset.mem_filter.1 hd).2 (by simpa using hq)
  · exact if_neg hq
private theorem dart_unique_of_count_one (r : Equiv.Perm G.Dart) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r)
      (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val = m)
    (k : ℕ) (hcount : Multiset.count k m = 1) (d e : G.Dart) (hd : d.fst = v) (he : e.fst = v)
    (hdk : faceSize r d = k) (hek : faceSize r e = k) : d = e := by
  classical
  have hdS : d ∈ Finset.univ.filter (fun x : G.Dart => x.fst = v) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩
  have heS : e ∈ Finset.univ.filter (fun x : G.Dart => x.fst = v) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩
  rw [← hm, Multiset.count_map] at hcount
  obtain ⟨c, hc⟩ := Multiset.card_eq_one.1 hcount
  have h1 : d ∈ Multiset.filter (fun x => k = faceSize r x)
      (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val :=
    Multiset.mem_filter.2 ⟨hdS, hdk.symm⟩
  have h2 : e ∈ Multiset.filter (fun x => k = faceSize r x)
      (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val :=
    Multiset.mem_filter.2 ⟨heS, hek.symm⟩
  rw [hc] at h1 h2
  simp only [Multiset.mem_singleton] at h1 h2
  rw [h1, h2]
private theorem spec_rem (r : Equiv.Perm G.Dart) (v : Fin n)
    (φ : Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (A : Finset (Quot (faceSuccessor r).SameCycle ⊕ Bool))
    (rem : Quot (faceSuccessor r).SameCycle ⊕ Bool)
    (w : ℕ → ℚ) (s1 d1 qq cap : ℚ)
    (hφ : ∀ τ, φ τ =
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then w (faceSize r d) else 0))
      + (if τ = Sum.inr false then s1 else 0)
      + (if τ = Sum.inr true then d1 else 0)
      + (∑ t ∈ A, if t = τ then qq else 0)
      + (if τ = rem then (cap - (A.card : ℚ)) * qq else 0))
    (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r)
      (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val = m)
    (σ : Quot (faceSuccessor r).SameCycle) (d0 : G.Dart) (k : ℕ)
    (hd0 : d0.fst = v) (hσ : Quot.mk (faceSuccessor r).SameCycle d0 = σ)
    (hsz : faceSize r d0 = k) (hcount : Multiset.count k m = 1)
    (hA : ∀ t ∈ A, t ≠ Sum.inl σ) (hrem : rem = Sum.inl σ) :
    φ (Sum.inl σ) = w k + (cap - (A.card : ℚ)) * qq := by
  classical
  have e1 : (Sum.inl σ : Quot (faceSuccessor r).SameCycle ⊕ Bool) ≠ Sum.inr false := by simp
  have e2 : (Sum.inl σ : Quot (faceSuccessor r).SameCycle ⊕ Bool) ≠ Sum.inr true := by simp
  have e4 : ∑ t ∈ A,
      (if t = (Sum.inl σ : Quot (faceSuccessor r).SameCycle ⊕ Bool) then qq else 0) = 0 :=
    Finset.sum_eq_zero fun t ht => if_neg (hA t ht)
  have e5 := slot_eval_vector r v w m hm σ d0 k hd0 hσ hsz hcount
  rw [hφ, if_neg e1, if_neg e2, e4, if_pos hrem.symm, e5]
  ring
private theorem count_quad (x y z t j : ℕ) :
    ({x, y, z, t} : Multiset ℕ).count j =
      (if j = x then 1 else 0) + (if j = y then 1 else 0) + (if j = z then 1 else 0)
        + (if j = t then 1 else 0) := by
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  ring
private theorem sum_map_indicator (m : Multiset ℕ) (c : ℕ) :
    (m.map (fun j => if j = c then (1 : ℚ) else 0)).sum = (m.count c : ℚ) := by
  refine Multiset.induction_on m (by simp) ?_
  intro a s ih
  rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
  by_cases h : a = c
  · subst h; push_cast; ring
  · rw [if_neg h, if_neg (Ne.symm h)]; push_cast; ring
private theorem sum_triple_of (x y z : ℕ) (f g : ℕ → ℚ) (h : ∀ j, f j = g j) :
    ((({x, y, z} : Multiset ℕ)).map f).sum = g x + g y + g z := by
  rw [Multiset.map_congr rfl (fun j _ => h j)]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_singleton, Multiset.sum_singleton]
  ring
private theorem sum_quad_of (x y z t : ℕ) (f g : ℕ → ℚ) (h : ∀ j, f j = g j) :
    ((({x, y, z, t} : Multiset ℕ)).map f).sum = g x + g y + g z + g t := by
  rw [Multiset.map_congr rfl (fun j _ => h j)]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_singleton, Multiset.sum_singleton]
  ring
private theorem sum_quint_of (x y z t u : ℕ) (f g : ℕ → ℚ) (h : ∀ j, f j = g j) :
    ((({x, y, z, t, u} : Multiset ℕ)).map f).sum = g x + g y + g z + g t + g u := by
  rw [Multiset.map_congr rfl (fun j _ => h j)]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_singleton, Multiset.sum_singleton]
  ring
private theorem phi_total (r : Equiv.Perm G.Dart) (v : Fin n)
    (φ : Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (A : Finset (Quot (faceSuccessor r).SameCycle ⊕ Bool))
    (rem : Quot (faceSuccessor r).SameCycle ⊕ Bool)
    (wv : G.Dart → ℚ) (s1 d1 qq cap : ℚ)
    (hφ : ∀ τ, φ τ =
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then wv d else 0))
      + (if τ = Sum.inr false then s1 else 0)
      + (if τ = Sum.inr true then d1 else 0)
      + (∑ t ∈ A, if t = τ then qq else 0)
      + (if τ = rem then (cap - (A.card : ℚ)) * qq else 0)) :
    ∑ᶠ τ, φ τ =
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), wv d) + s1 + d1 + cap * qq := by
  classical
  have _ : Finite (Quot (faceSuccessor r).SameCycle) :=
    Finite.of_surjective (Quot.mk (faceSuccessor r).SameCycle) Quot.mk_surjective
  have _ : Fintype (Quot (faceSuccessor r).SameCycle) := Fintype.ofFinite _
  have e1 : (∑ τ : Quot (faceSuccessor r).SameCycle ⊕ Bool,
      ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then wv d else 0))
      = ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), wv d := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => by simp
  have e4 : (∑ τ : Quot (faceSuccessor r).SameCycle ⊕ Bool,
      ∑ t ∈ A, if t = τ then qq else 0) = (A.card : ℚ) * qq := by
    rw [Finset.sum_comm]
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [finsum_eq_sum_of_fintype]
  simp only [hφ, Finset.sum_add_distrib, e1, e4]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring
private theorem phi_dia_eval (r : Equiv.Perm G.Dart) (v : Fin n)
    (φ : Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (A : Finset (Quot (faceSuccessor r).SameCycle ⊕ Bool))
    (rem : Quot (faceSuccessor r).SameCycle ⊕ Bool)
    (wv : G.Dart → ℚ) (s1 d1 qq cap : ℚ)
    (hφ : ∀ τ, φ τ =
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then wv d else 0))
      + (if τ = Sum.inr false then s1 else 0)
      + (if τ = Sum.inr true then d1 else 0)
      + (∑ t ∈ A, if t = τ then qq else 0)
      + (if τ = rem then (cap - (A.card : ℚ)) * qq else 0))
    (hAdia : (Sum.inr true : Quot (faceSuccessor r).SameCycle ⊕ Bool) ∉ A)
    (hremdia : rem ≠ (Sum.inr true : Quot (faceSuccessor r).SameCycle ⊕ Bool)) :
    φ (Sum.inr true) = d1 := by
  classical
  have e0 : (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
      (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
          Quot (faceSuccessor r).SameCycle ⊕ Bool) = Sum.inr true then wv d else 0)) = 0 :=
    Finset.sum_eq_zero fun d _ => if_neg (by simp)
  have e1 : (if (Sum.inr true : Quot (faceSuccessor r).SameCycle ⊕ Bool) = Sum.inr false
      then s1 else 0) = 0 := if_neg (by simp)
  have e2 : (if (Sum.inr true : Quot (faceSuccessor r).SameCycle ⊕ Bool) = Sum.inr true
      then d1 else 0) = d1 := if_pos rfl
  have e4 : (∑ t ∈ A, if t = (Sum.inr true : Quot (faceSuccessor r).SameCycle ⊕ Bool)
      then qq else 0) = 0 := by
    rw [Finset.sum_ite_eq' A (Sum.inr true : Quot (faceSuccessor r).SameCycle ⊕ Bool)
      (fun _ => qq), if_neg hAdia]
  have e5 : (if (Sum.inr true : Quot (faceSuccessor r).SameCycle ⊕ Bool) = rem
      then (cap - (A.card : ℚ)) * qq else 0) = 0 :=
    if_neg (fun h => hremdia h.symm)
  rw [hφ, e0, e1, e2, e4, e5]
  ring
private theorem spec_dia (r : Equiv.Perm G.Dart) (v : Fin n)
    (φ : Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (A : Finset (Quot (faceSuccessor r).SameCycle ⊕ Bool))
    (rem : Quot (faceSuccessor r).SameCycle ⊕ Bool)
    (wv : G.Dart → ℚ) (s1 d1 qq cap : ℚ)
    (hφ : ∀ τ, φ τ =
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then wv d else 0))
      + (if τ = Sum.inr false then s1 else 0)
      + (if τ = Sum.inr true then d1 else 0)
      + (∑ t ∈ A, if t = τ then qq else 0)
      + (if τ = rem then (cap - (A.card : ℚ)) * qq else 0))
    (hAdia : (Sum.inr true : Quot (faceSuccessor r).SameCycle ⊕ Bool) ∉ A)
    (hremdia : rem ≠ (Sum.inr true : Quot (faceSuccessor r).SameCycle ⊕ Bool))
    (isDia : Multiset ℕ → Prop) (m : Multiset ℕ)
    (hdia : isDia m ↔ (m = {5, 6, 7} ∨ m = {3, 3, 5, 7}))
    (hd1 : d1 = if isDia m then 1 else 0) :
    (m = {5, 6, 7} ∨ m = {3, 3, 5, 7} → φ (Sum.inr true) = 1) ∧
    (m ≠ {5, 6, 7} → m ≠ {3, 3, 5, 7} → φ (Sum.inr true) = 0) := by
  have heval := phi_dia_eval r v φ A rem wv s1 d1 qq cap hφ hAdia hremdia
  refine ⟨fun hmm => ?_, fun h1 h2 => ?_⟩
  · have hd : isDia m := hdia.2 hmm
    rw [heval, hd1, if_pos hd]
  · have hd : ¬ isDia m := fun hc => (hdia.1 hc).elim h1 h2
    rw [heval, hd1, if_neg hd]
private theorem phi_inl_zero (r : Equiv.Perm G.Dart) (v : Fin n)
    (φ : Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (A : Finset (Quot (faceSuccessor r).SameCycle ⊕ Bool))
    (rem : Quot (faceSuccessor r).SameCycle ⊕ Bool)
    (wv : G.Dart → ℚ) (s1 d1 qq cap : ℚ)
    (hφ : ∀ τ, φ τ =
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then wv d else 0))
      + (if τ = Sum.inr false then s1 else 0)
      + (if τ = Sum.inr true then d1 else 0)
      + (∑ t ∈ A, if t = τ then qq else 0)
      + (if τ = rem then (cap - (A.card : ℚ)) * qq else 0))
    (σ : Quot (faceSuccessor r).SameCycle)
    (hA : ∀ t ∈ A, t ≠ Sum.inl σ) (hrem : rem ≠ Sum.inl σ)
    (hw : ∀ d : G.Dart, d.fst = v →
      Quot.mk (faceSuccessor r).SameCycle d = σ → wv d = 0) :
    φ (Sum.inl σ) = 0 := by
  classical
  have e1 : (Sum.inl σ : Quot (faceSuccessor r).SameCycle ⊕ Bool) ≠ Sum.inr false := by simp
  have e2 : (Sum.inl σ : Quot (faceSuccessor r).SameCycle ⊕ Bool) ≠ Sum.inr true := by simp
  have e3 : (Sum.inl σ : Quot (faceSuccessor r).SameCycle ⊕ Bool) ≠ rem := fun h => hrem h.symm
  have e4 : ∑ t ∈ A,
      (if t = (Sum.inl σ : Quot (faceSuccessor r).SameCycle ⊕ Bool) then qq else 0) = 0 :=
    Finset.sum_eq_zero fun t ht => if_neg (hA t ht)
  have e5 : ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
      (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
          Quot (faceSuccessor r).SameCycle ⊕ Bool) = Sum.inl σ then wv d else 0) = 0 := by
    refine Finset.sum_eq_zero fun d hd => ?_
    by_cases hq : (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
        Quot (faceSuccessor r).SameCycle ⊕ Bool) = Sum.inl σ
    · rw [if_pos hq]
      exact hw d (Finset.mem_filter.1 hd).2 (by simpa using hq)
    · exact if_neg hq
  rw [hφ, if_neg e1, if_neg e2, if_neg e3, e4, e5]
  ring
private theorem int_gap (c : ℚ) (k : ℕ) (hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3)
    (hle : (k : ℚ) ≤ c) (hne : c - (k : ℚ) ≠ 0) : 1 ≤ c - (k : ℚ) := by
  have hk3 : k ≤ 3 := by
    have h3 : (k : ℚ) ≤ 3 := by rcases hc with rfl | rfl | rfl | rfl <;> linarith
    exact_mod_cast h3
  have hkv : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> rcases hkv with rfl | rfl | rfl | rfl <;>
    revert hle hne <;> norm_num
private theorem spade_core (K s1 qq phi : ℚ) (hs1 : 0 ≤ s1) (hqq : 0 ≤ qq)
    (hge : s1 ≤ phi) (hz0 : s1 = 0 → qq = 0 → phi = 0)
    (hzq : s1 = 0 → phi ≠ 0 → qq ≤ phi)
    (hS : s1 = 0 ∨ (6 : ℚ) / 10000 ≤ (K - 2 / 209) * s1)
    (hQ : qq = 0 ∨ (23 : ℚ) / 1000 ≤ (K - 2 / 209) * qq) :
    phi = 0 ∨ (6 : ℚ) / 10000 ≤ (K - 2 / 209) * phi := by
  by_cases hp : phi = 0
  · exact Or.inl hp
  refine Or.inr ?_
  rcases hS with h0 | hSb
  · rcases hQ with hq0 | hQb
    · exact absurd (hz0 h0 hq0) hp
    · have hKpos : 0 < K - 2 / 209 := by
        by_contra hc
        have hc' : K - 2 / 209 ≤ 0 := not_lt.1 hc
        nlinarith
      have hqp : qq ≤ phi := hzq h0 hp
      have hmono := mul_le_mul_of_nonneg_left hqp hKpos.le
      linarith
  · have hKpos : 0 < K - 2 / 209 := by
      by_contra hc
      have hc' : K - 2 / 209 ≤ 0 := not_lt.1 hc
      nlinarith
    have hmono := mul_le_mul_of_nonneg_left hge hKpos.le
    linarith
private theorem phi_spade_eval (r : Equiv.Perm G.Dart) (v : Fin n)
    (φ : Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (A : Finset (Quot (faceSuccessor r).SameCycle ⊕ Bool))
    (rem : Quot (faceSuccessor r).SameCycle ⊕ Bool)
    (wv : G.Dart → ℚ) (s1 d1 qq cap : ℚ)
    (hφ : ∀ τ, φ τ =
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then wv d else 0))
      + (if τ = Sum.inr false then s1 else 0)
      + (if τ = Sum.inr true then d1 else 0)
      + (∑ t ∈ A, if t = τ then qq else 0)
      + (if τ = rem then (cap - (A.card : ℚ)) * qq else 0)) :
    φ (Sum.inr false) = s1
      + (if (Sum.inr false : Quot (faceSuccessor r).SameCycle ⊕ Bool) ∈ A then qq else 0)
      + (if (Sum.inr false : Quot (faceSuccessor r).SameCycle ⊕ Bool) = rem
          then (cap - (A.card : ℚ)) * qq else 0) := by
  classical
  have e0 : (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
      (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
          Quot (faceSuccessor r).SameCycle ⊕ Bool) = Sum.inr false then wv d else 0)) = 0 :=
    Finset.sum_eq_zero fun d _ => if_neg (by simp)
  have e1 : (if (Sum.inr false : Quot (faceSuccessor r).SameCycle ⊕ Bool) = Sum.inr false
      then s1 else 0) = s1 := if_pos rfl
  have e2 : (if (Sum.inr false : Quot (faceSuccessor r).SameCycle ⊕ Bool) = Sum.inr true
      then d1 else 0) = 0 := if_neg (by simp)
  have e4 : (∑ t ∈ A, if t = (Sum.inr false : Quot (faceSuccessor r).SameCycle ⊕ Bool)
      then qq else 0) = if (Sum.inr false : Quot (faceSuccessor r).SameCycle ⊕ Bool) ∈ A
        then qq else 0 :=
    Finset.sum_ite_eq' A (Sum.inr false : Quot (faceSuccessor r).SameCycle ⊕ Bool) (fun _ => qq)
  rw [hφ, e0, e1, e2, e4]
  ring
private theorem spade_term (r : Equiv.Perm G.Dart) (v : Fin n)
    (φ : Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (A : Finset (Quot (faceSuccessor r).SameCycle ⊕ Bool))
    (rem : Quot (faceSuccessor r).SameCycle ⊕ Bool)
    (wv : G.Dart → ℚ) (s1 d1 qq cap : ℚ)
    (hφ : ∀ τ, φ τ =
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then wv d else 0))
      + (if τ = Sum.inr false then s1 else 0)
      + (if τ = Sum.inr true then d1 else 0)
      + (∑ t ∈ A, if t = τ then qq else 0)
      + (if τ = rem then (cap - (A.card : ℚ)) * qq else 0))
    (hs1 : 0 ≤ s1) (hqq : 0 ≤ qq) (hcapA : ((A.card : ℚ)) ≤ cap)
    (hcapv : cap = 0 ∨ cap = 1 ∨ cap = 2 ∨ cap = 3)
    (hS : s1 = 0 ∨ (6 : ℚ) / 10000 ≤ (curvature r v - 2 / 209) * s1)
    (hQ : qq = 0 ∨ (23 : ℚ) / 1000 ≤ (curvature r v - 2 / 209) * qq) :
    φ (Sum.inr false) = 0 ∨
      (6 : ℚ) / 10000 ≤ (curvature r v - 2 / 209) * φ (Sum.inr false) := by
  classical
  have heval := phi_spade_eval r v φ A rem wv s1 d1 qq cap hφ
  have hgap : 0 ≤ cap - (A.card : ℚ) := by linarith
  have hann : 0 ≤ (if (Sum.inr false : Quot (faceSuccessor r).SameCycle ⊕ Bool) ∈ A
      then qq else 0) := by
    split_ifs
    · exact hqq
    · exact le_refl 0
  have hbnn : 0 ≤ (if (Sum.inr false : Quot (faceSuccessor r).SameCycle ⊕ Bool) = rem
      then (cap - (A.card : ℚ)) * qq else 0) := by
    split_ifs
    · exact mul_nonneg hgap hqq
    · exact le_refl 0
  have hge : s1 ≤ φ (Sum.inr false) := by rw [heval]; linarith
  have hz0 : s1 = 0 → qq = 0 → φ (Sum.inr false) = 0 := by
    intro h0 hq0
    rw [heval, h0, hq0]
    simp
  have hzq : s1 = 0 → φ (Sum.inr false) ≠ 0 → qq ≤ φ (Sum.inr false) := by
    intro h0 hnz
    rw [heval, h0] at hnz ⊢
    by_cases hmem : (Sum.inr false : Quot (faceSuccessor r).SameCycle ⊕ Bool) ∈ A
    · rw [if_pos hmem]
      linarith
    · rw [if_neg hmem] at hnz ⊢
      by_cases hr : (Sum.inr false : Quot (faceSuccessor r).SameCycle ⊕ Bool) = rem
      · rw [if_pos hr] at hnz ⊢
        have hc0 : cap - (A.card : ℚ) ≠ 0 := by
          intro h
          exact hnz (by rw [h]; ring)
        have h1 : 1 ≤ cap - (A.card : ℚ) := int_gap cap A.card hcapv hcapA hc0
        nlinarith
      · rw [if_neg hr] at hnz
        exact absurd (by norm_num) hnz
  exact spade_core (curvature r v) s1 qq (φ (Sum.inr false)) hs1 hqq hge hz0 hzq hS hQ
private theorem sec14_estimate (r : Equiv.Perm G.Dart)
    (Φ : Fin n → Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (A : Fin n → Finset (Quot (faceSuccessor r).SameCycle ⊕ Bool))
    (rem : Fin n → Quot (faceSuccessor r).SameCycle ⊕ Bool)
    (wv : Fin n → G.Dart → ℚ) (s1v d1v qqv capv : Fin n → ℚ)
    (hphi : ∀ v τ, Φ v τ =
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then wv v d else 0))
      + (if τ = Sum.inr false then s1v v else 0)
      + (if τ = Sum.inr true then d1v v else 0)
      + (∑ t ∈ A v, if t = τ then qqv v else 0)
      + (if τ = rem v then (capv v - (((A v).card : ℚ))) * qqv v else 0))
    (hs1 : ∀ v, 0 ≤ s1v v) (hqq : ∀ v, 0 ≤ qqv v)
    (hcapA : ∀ v, (((A v).card : ℚ)) ≤ capv v)
    (hcapv : ∀ v, capv v = 0 ∨ capv v = 1 ∨ capv v = 2 ∨ capv v = 3)
    (hS : ∀ v, s1v v = 0 ∨ (6 : ℚ) / 10000 ≤ (curvature r v - 2 / 209) * s1v v)
    (hQ : ∀ v, qqv v = 0 ∨ (23 : ℚ) / 1000 ≤ (curvature r v - 2 / 209) * qqv v)
    (hne : (∑ᶠ v, Φ v (Sum.inr false)) ≠ 0) :
    (0.0006 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * Φ v (Sum.inr false) := by
  classical
  have key : ∀ v : Fin n, Φ v (Sum.inr false) = 0 ∨
      (6 : ℚ) / 10000 ≤ (curvature r v - 2 / 209) * Φ v (Sum.inr false) := fun v =>
    spade_term r v (Φ v) (A v) (rem v) (wv v) (s1v v) (d1v v) (qqv v) (capv v) (hphi v)
      (hs1 v) (hqq v) (hcapA v) (hcapv v) (hS v) (hQ v)
  have hnn : ∀ v : Fin n, 0 ≤ (curvature r v - 2 / 209) * Φ v (Sum.inr false) := by
    intro v
    rcases key v with h | h
    · rw [h, mul_zero]
    · linarith
  rw [finsum_eq_sum_of_fintype] at hne
  obtain ⟨v0, -, hv0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have h0 : (6 : ℚ) / 10000 ≤ (curvature r v0 - 2 / 209) * Φ v0 (Sum.inr false) :=
    (key v0).resolve_left hv0
  rw [finsum_eq_sum_of_fintype]
  have hsingle := Finset.single_le_sum
    (f := fun v : Fin n => (curvature r v - 2 / 209) * Φ v (Sum.inr false))
    (fun i _ => hnn i) (Finset.mem_univ v0)
  have hconst : (0.0006 : ℚ) = 6 / 10000 := by norm_num
  rw [hconst]
  exact le_trans h0 hsingle
private theorem phi_nonneg (r : Equiv.Perm G.Dart) (v : Fin n)
    (φ : Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (A : Finset (Quot (faceSuccessor r).SameCycle ⊕ Bool))
    (rem : Quot (faceSuccessor r).SameCycle ⊕ Bool)
    (wv : G.Dart → ℚ) (s1 d1 qq cap : ℚ)
    (hφ : ∀ τ, φ τ =
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then wv d else 0))
      + (if τ = Sum.inr false then s1 else 0)
      + (if τ = Sum.inr true then d1 else 0)
      + (∑ t ∈ A, if t = τ then qq else 0)
      + (if τ = rem then (cap - (A.card : ℚ)) * qq else 0))
    (hwv : ∀ d, 0 ≤ wv d) (hs1 : 0 ≤ s1) (hd1 : 0 ≤ d1) (hqq : 0 ≤ qq)
    (hA : (A.card : ℚ) ≤ cap) :
    ∀ τ, 0 ≤ φ τ := by
  intro τ
  rw [hφ]
  have h1 : (0 : ℚ) ≤ ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
      (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
          Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then wv d else 0) := by
    refine Finset.sum_nonneg fun d _ => ?_
    split_ifs
    · exact hwv d
    · exact le_rfl
  have h2 : (0 : ℚ) ≤ (if τ = Sum.inr false then s1 else 0) := by
    split_ifs
    · exact hs1
    · exact le_rfl
  have h3 : (0 : ℚ) ≤ (if τ = Sum.inr true then d1 else 0) := by
    split_ifs
    · exact hd1
    · exact le_rfl
  have h4 : (0 : ℚ) ≤ ∑ t ∈ A, (if t = τ then qq else 0) := by
    refine Finset.sum_nonneg fun t _ => ?_
    split_ifs
    · exact hqq
    · exact le_rfl
  have h5 : (0 : ℚ) ≤ (if τ = rem then (cap - (A.card : ℚ)) * qq else 0) := by
    split_ifs
    · exact mul_nonneg (by linarith) hqq
    · exact le_rfl
  linarith
end Shapes
private theorem one_div_le_inv_of_le (a m : ℕ) (ha : 0 < a) (h : a ≤ m) :
    (1 : ℚ) / (m : ℚ) ≤ (a : ℚ)⁻¹ := by
  have ha' : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
  have hm' : (0 : ℚ) < (m : ℚ) := by
    have h0 : 0 < m := lt_of_lt_of_le ha h
    exact_mod_cast h0
  rw [one_div, inv_le_comm₀ hm' (inv_pos.mpr ha'), inv_inv]
  exact_mod_cast h
private theorem card_quint (x y z t u : ℕ) : (({x, y, z, t, u} : Multiset ℕ)).card = 5 := by simp
private theorem inv_sum_triple (x y z : ℕ) :
    ((({x, y, z} : Multiset ℕ)).map (fun j : ℕ => ((j : ℚ))⁻¹)).sum
      = (x : ℚ)⁻¹ + (y : ℚ)⁻¹ + (z : ℚ)⁻¹ := by
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_singleton, Multiset.sum_singleton]
  ring
private theorem inv_sum_quad (x y z t : ℕ) :
    ((({x, y, z, t} : Multiset ℕ)).map (fun j : ℕ => ((j : ℚ))⁻¹)).sum
      = (x : ℚ)⁻¹ + (y : ℚ)⁻¹ + (z : ℚ)⁻¹ + (t : ℚ)⁻¹ := by
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_singleton, Multiset.sum_singleton]
  ring
private theorem inv_sum_quint (x y z t u : ℕ) :
    ((({x, y, z, t, u} : Multiset ℕ)).map (fun j : ℕ => ((j : ℚ))⁻¹)).sum
      = (x : ℚ)⁻¹ + (y : ℚ)⁻¹ + (z : ℚ)⁻¹ + (t : ℚ)⁻¹ + (u : ℚ)⁻¹ := by
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_singleton, Multiset.sum_singleton]
  ring
private theorem curv_triple_val (x y z : ℕ) :
    (1 : ℚ) - ((({x, y, z} : Multiset ℕ)).card : ℚ) / 2
      + ((({x, y, z} : Multiset ℕ)).map (fun j : ℕ => ((j : ℚ))⁻¹)).sum
      = (x : ℚ)⁻¹ + (y : ℚ)⁻¹ + (z : ℚ)⁻¹ - 1 / 2 := by
  rw [inv_sum_triple, card_triple]
  push_cast
  ring
private theorem curv_quad_val (x y z t : ℕ) :
    (1 : ℚ) - ((({x, y, z, t} : Multiset ℕ)).card : ℚ) / 2
      + ((({x, y, z, t} : Multiset ℕ)).map (fun j : ℕ => ((j : ℚ))⁻¹)).sum
      = (x : ℚ)⁻¹ + (y : ℚ)⁻¹ + (z : ℚ)⁻¹ + (t : ℚ)⁻¹ - 1 := by
  rw [inv_sum_quad, card_quad]
  push_cast
  ring
private theorem curv_quint_val (x y z t u : ℕ) :
    (1 : ℚ) - ((({x, y, z, t, u} : Multiset ℕ)).card : ℚ) / 2
      + ((({x, y, z, t, u} : Multiset ℕ)).map (fun j : ℕ => ((j : ℚ))⁻¹)).sum
      = (x : ℚ)⁻¹ + (y : ℚ)⁻¹ + (z : ℚ)⁻¹ + (t : ℚ)⁻¹ + (u : ℚ)⁻¹ - 3 / 2 := by
  rw [inv_sum_quint, card_quint]
  push_cast
  ring
section Geometry
variable {n : ℕ} {G : SimpleGraph (Fin n)}
private theorem curvature_eq (r : Equiv.Perm G.Dart) (v : Fin n) :
    curvature r v = 1 - (Nat.card (G.neighborSet v) : ℚ) / 2 +
      ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), (faceSize r d : ℚ)⁻¹ := by
  unfold curvature; congr 1
private theorem curvature_vector (r : Equiv.Perm G.Dart) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val = m) :
    curvature r v = 1 - (m.card : ℚ) / 2 + (m.map (fun j : ℕ => ((j : ℚ))⁻¹)).sum := by
  classical
  have hcard : m.card = Nat.card (G.neighborSet v) := by
    rw [← hm, Multiset.card_map, Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
    exact SimpleGraph.dart_fst_fiber_card_eq_degree (G := G) v
  have hsum : ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), (faceSize r d : ℚ)⁻¹
      = (m.map (fun j : ℕ => ((j : ℚ))⁻¹)).sum := by
    rw [← hm, Multiset.map_map]
    rfl
  rw [curvature_eq, hsum, hcard]
private theorem curv_triple (r : Equiv.Perm G.Dart) (v : Fin n) (x y z : ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val
      = {x, y, z}) :
    curvature r v = (x : ℚ)⁻¹ + (y : ℚ)⁻¹ + (z : ℚ)⁻¹ - 1 / 2 := by
  rw [curvature_vector r v _ hm, curv_triple_val]
private theorem curv_quad (r : Equiv.Perm G.Dart) (v : Fin n) (x y z t : ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val
      = {x, y, z, t}) :
    curvature r v = (x : ℚ)⁻¹ + (y : ℚ)⁻¹ + (z : ℚ)⁻¹ + (t : ℚ)⁻¹ - 1 := by
  rw [curvature_vector r v _ hm, curv_quad_val]
private theorem curv_quint (r : Equiv.Perm G.Dart) (v : Fin n) (x y z t u : ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val
      = {x, y, z, t, u}) :
    curvature r v = (x : ℚ)⁻¹ + (y : ℚ)⁻¹ + (z : ℚ)⁻¹ + (t : ℚ)⁻¹ + (u : ℚ)⁻¹ - 3 / 2 := by
  rw [curvature_vector r v _ hm, curv_quint_val]
private theorem phi_absent (r : Equiv.Perm G.Dart) (v : Fin n)
    (φ : Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (A : Finset (Quot (faceSuccessor r).SameCycle ⊕ Bool))
    (rem : Quot (faceSuccessor r).SameCycle ⊕ Bool)
    (wv : G.Dart → ℚ) (s1 d1 qq cap : ℚ)
    (hφ : ∀ τ, φ τ =
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then wv d else 0))
      + (if τ = Sum.inr false then s1 else 0)
      + (if τ = Sum.inr true then d1 else 0)
      + (∑ t ∈ A, if t = τ then qq else 0)
      + (if τ = rem then (cap - (A.card : ℚ)) * qq else 0))
    (σ : Quot (faceSuccessor r).SameCycle)
    (hrem : rem ≠ Sum.inl σ)
    (hno : ∀ d : G.Dart, d.fst = v → Quot.mk (faceSuccessor r).SameCycle d ≠ σ) :
    φ (Sum.inl σ) = 0 ∨ φ (Sum.inl σ) = qq := by
  classical
  have e1 : (Sum.inl σ : Quot (faceSuccessor r).SameCycle ⊕ Bool) ≠ Sum.inr false := by simp
  have e2 : (Sum.inl σ : Quot (faceSuccessor r).SameCycle ⊕ Bool) ≠ Sum.inr true := by simp
  have e3 : (Sum.inl σ : Quot (faceSuccessor r).SameCycle ⊕ Bool) ≠ rem := fun h => hrem h.symm
  have e0 : (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
      (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
          Quot (faceSuccessor r).SameCycle ⊕ Bool) = Sum.inl σ then wv d else 0)) = 0 := by
    refine Finset.sum_eq_zero fun d hd => ?_
    refine if_neg ?_
    intro hh
    exact hno d (Finset.mem_filter.1 hd).2 (by simpa using hh)
  have e4 : (∑ t ∈ A, if t = (Sum.inl σ : Quot (faceSuccessor r).SameCycle ⊕ Bool)
      then qq else 0) = if (Sum.inl σ : Quot (faceSuccessor r).SameCycle ⊕ Bool) ∈ A
        then qq else 0 :=
    Finset.sum_ite_eq' A (Sum.inl σ : Quot (faceSuccessor r).SameCycle ⊕ Bool) (fun _ => qq)
  rw [hφ, if_neg e1, if_neg e2, if_neg e3, e0, e4]
  by_cases hmem : (Sum.inl σ : Quot (faceSuccessor r).SameCycle ⊕ Bool) ∈ A
  · right; rw [if_pos hmem]; ring
  · left; rw [if_neg hmem]; ring
end Geometry
private theorem ts_quantised (m : Multiset ℕ) :
    (∀ x ∈ m, x = 3 ∨ x = 4) →
      ∃ k : ℕ, (1 : ℚ) - (m.card : ℚ) / 2 + (m.map (fun j : ℕ => ((j : ℚ))⁻¹)).sum
        = 1 - (k : ℚ) / 12 := by
  induction m using Multiset.induction_on with
  | empty => exact fun _ => ⟨0, by simp⟩
  | cons a s ih =>
      intro h
      obtain ⟨k, hk⟩ := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
      rcases h a (Multiset.mem_cons_self a s) with rfl | rfl
      · refine ⟨k + 2, ?_⟩
        rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
        push_cast
        norm_num
        linarith
      · refine ⟨k + 3, ?_⟩
        rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
        push_cast
        norm_num
        linarith
private theorem ts_curv_lower (m : Multiset ℕ) (K : ℚ)
    (hK : K = 1 - (m.card : ℚ) / 2 + (m.map (fun j : ℕ => ((j : ℚ))⁻¹)).sum)
    (hpos : 0 < K) (h : ∀ x ∈ m, x = 3 ∨ x = 4) : (1 : ℚ) / 12 ≤ K := by
  obtain ⟨k, hk⟩ := ts_quantised m h
  rw [hk] at hK
  rw [hK] at hpos ⊢
  have hk12 : (k : ℚ) < 12 := by linarith
  have hkn : k ≤ 11 := by
    have h12 : k < 12 := by exact_mod_cast hk12
    omega
  have hk11 : (k : ℚ) ≤ 11 := by exact_mod_cast hkn
  linarith
section Tables
variable (isDia isSpade isBigV isReg isSemiReg isTS : Multiset ℕ → Prop)
  (qq : Multiset ℕ → ℚ)
  (hts : ∀ m, isTS m ↔ ∀ x ∈ m, x = 3 ∨ x = 4)
  (hqq : ∀ m, qq m =
    if isDia m ∨ isSpade m ∨ isBigV m ∨ isReg m ∨ isSemiReg m then 0
    else if isTS m then 1/3
    else if m = {3, 3, 11} then 1/2
    else if m = {3, 3, 12} then 1
    else if m = {3, 4, 6} then 1/2
    else if m = {3, 4, 8} ∨ m = {3, 4, 9} ∨ m = {3, 4, 10} ∨ m = {3, 4, 12} then 1
    else if ∃ a, m = {3, 4, a} then 1/2
    else if m = {3, 6, 7} then 1
    else if m = {3, 7, 8} ∨ m = {3, 7, 9} then 1/2
    else if m = {3, 7, 7} ∨ m = {3, 7, 10} ∨ (∃ a b, 8 ≤ a ∧ a ≤ b ∧ b ≤ 10 ∧ m = {3, a, b})
      then 1
    else if m = {4, 5, 6} then 1/2
    else if m = {3, 3, 3, 11} then 1/3
    else if m = {3, 3, 3, 12} then 1/2
    else if ∃ a, 5 ≤ a ∧ a ≤ 10 ∧ m = {3, 3, 3, a} then 1
    else if m = {3, 3, 4, 5} ∨ m = {3, 3, 4, 6} then 1/2
    else if m = {3, 3, 4, 7} then 1/2
    else if m = {3, 4, 4, 5} then 1
    else if m = {3, 3, 3, 3, 5} then 1
    else 0)
private theorem row_bound (K lo q : ℚ) (hlo : lo ≤ K) (hq : 0 ≤ q)
    (hb : (23 : ℚ) / 1000 ≤ (lo - 2 / 209) * q) : (23 : ℚ) / 1000 ≤ (K - 2 / 209) * q := by
  nlinarith
include hts hqq in
private theorem qq_curv_bound (m : Multiset ℕ) (K : ℚ)
    (hK : K = 1 - (m.card : ℚ) / 2 + (m.map (fun j : ℕ => ((j : ℚ))⁻¹)).sum)
    (hpos : 0 < K) :
    qq m = 0 ∨ (23 : ℚ) / 1000 ≤ (K - 2 / 209) * qq m := by
  classical
  rw [hqq]
  by_cases g1 : isDia m ∨ isSpade m ∨ isBigV m ∨ isReg m ∨ isSemiReg m
  · exact Or.inl (if_pos g1)
  rw [if_neg g1]
  by_cases g2 : isTS m
  · rw [if_pos g2]
    exact Or.inr (row_bound K (1/12) (1/3) (ts_curv_lower m K hK hpos ((hts m).1 g2))
      (by norm_num) (by norm_num))
  rw [if_neg g2]
  by_cases g3 : m = ({3, 3, 11} : Multiset ℕ)
  · rw [g3, curv_triple_val] at hK
    rw [if_pos g3]
    exact Or.inr (by rw [hK]; norm_num)
  rw [if_neg g3]
  by_cases g4 : m = ({3, 3, 12} : Multiset ℕ)
  · rw [g4, curv_triple_val] at hK
    rw [if_pos g4]
    exact Or.inr (by rw [hK]; norm_num)
  rw [if_neg g4]
  by_cases g5 : m = ({3, 4, 6} : Multiset ℕ)
  · rw [g5, curv_triple_val] at hK
    rw [if_pos g5]
    exact Or.inr (by rw [hK]; norm_num)
  rw [if_neg g5]
  by_cases g6 : m = ({3, 4, 8} : Multiset ℕ) ∨ m = {3, 4, 9} ∨ m = {3, 4, 10} ∨ m = {3, 4, 12}
  · rw [if_pos g6]
    refine Or.inr ?_
    rcases g6 with h | h | h | h <;>
      · rw [h, curv_triple_val] at hK
        rw [hK]; norm_num
  rw [if_neg g6]
  by_cases g7 : ∃ a, m = ({3, 4, a} : Multiset ℕ)
  · rw [if_pos g7]
    obtain ⟨a, ha⟩ := g7
    rw [ha, curv_triple_val] at hK
    refine Or.inr (row_bound K (1/12) (1/2) ?_ (by norm_num) (by norm_num))
    have hinv : (0 : ℚ) ≤ ((a : ℚ))⁻¹ := by positivity
    rw [hK]
    norm_num
    linarith
  rw [if_neg g7]
  by_cases g8 : m = ({3, 6, 7} : Multiset ℕ)
  · rw [g8, curv_triple_val] at hK
    rw [if_pos g8]
    exact Or.inr (by rw [hK]; norm_num)
  rw [if_neg g8]
  by_cases g9 : m = ({3, 7, 8} : Multiset ℕ) ∨ m = {3, 7, 9}
  · rw [if_pos g9]
    refine Or.inr ?_
    rcases g9 with h | h <;>
      · rw [h, curv_triple_val] at hK
        rw [hK]; norm_num
  rw [if_neg g9]
  by_cases g10 : m = ({3, 7, 7} : Multiset ℕ) ∨ m = {3, 7, 10} ∨
      (∃ a b, 8 ≤ a ∧ a ≤ b ∧ b ≤ 10 ∧ m = {3, a, b})
  · rw [if_pos g10]
    refine Or.inr ?_
    rcases g10 with h | h | ⟨a, b, ha8, hab, hb10, h⟩
    · rw [h, curv_triple_val] at hK; rw [hK]; norm_num
    · rw [h, curv_triple_val] at hK; rw [hK]; norm_num
    · rw [h, curv_triple_val] at hK
      refine row_bound K (1/30) 1 ?_ (by norm_num) (by norm_num)
      have h1 : (1 : ℚ) / (10 : ℕ) ≤ (a : ℚ)⁻¹ :=
        one_div_le_inv_of_le a 10 (by omega) (by omega)
      have h2 : (1 : ℚ) / (10 : ℕ) ≤ (b : ℚ)⁻¹ :=
        one_div_le_inv_of_le b 10 (by omega) hb10
      norm_num at h1 h2
      rw [hK]
      norm_num
      linarith
  rw [if_neg g10]
  by_cases g11 : m = ({4, 5, 6} : Multiset ℕ)
  · rw [g11, curv_triple_val] at hK
    rw [if_pos g11]
    exact Or.inr (by rw [hK]; norm_num)
  rw [if_neg g11]
  by_cases g12 : m = ({3, 3, 3, 11} : Multiset ℕ)
  · rw [g12, curv_quad_val] at hK
    rw [if_pos g12]
    exact Or.inr (by rw [hK]; norm_num)
  rw [if_neg g12]
  by_cases g13 : m = ({3, 3, 3, 12} : Multiset ℕ)
  · rw [g13, curv_quad_val] at hK
    rw [if_pos g13]
    exact Or.inr (by rw [hK]; norm_num)
  rw [if_neg g13]
  by_cases g14 : ∃ a, 5 ≤ a ∧ a ≤ 10 ∧ m = ({3, 3, 3, a} : Multiset ℕ)
  · rw [if_pos g14]
    obtain ⟨a, ha5, ha10, ha⟩ := g14
    rw [ha, curv_quad_val] at hK
    refine Or.inr (row_bound K (1/10) 1 ?_ (by norm_num) (by norm_num))
    have h1 : (1 : ℚ) / (10 : ℕ) ≤ (a : ℚ)⁻¹ :=
      one_div_le_inv_of_le a 10 (by omega) ha10
    norm_num at h1
    rw [hK]
    norm_num
    linarith
  rw [if_neg g14]
  by_cases g15 : m = ({3, 3, 4, 5} : Multiset ℕ) ∨ m = {3, 3, 4, 6}
  · rw [if_pos g15]
    refine Or.inr ?_
    rcases g15 with h | h <;>
      · rw [h, curv_quad_val] at hK
        rw [hK]; norm_num
  rw [if_neg g15]
  by_cases g16 : m = ({3, 3, 4, 7} : Multiset ℕ)
  · rw [g16, curv_quad_val] at hK
    rw [if_pos g16]
    exact Or.inr (by rw [hK]; norm_num)
  rw [if_neg g16]
  by_cases g17 : m = ({3, 4, 4, 5} : Multiset ℕ)
  · rw [g17, curv_quad_val] at hK
    rw [if_pos g17]
    exact Or.inr (by rw [hK]; norm_num)
  rw [if_neg g17]
  by_cases g18 : m = ({3, 3, 3, 3, 5} : Multiset ℕ)
  · rw [g18, curv_quint_val] at hK
    rw [if_pos g18]
    exact Or.inr (by rw [hK]; norm_num)
  rw [if_neg g18]
  exact Or.inl rfl
end Tables
private theorem not_exists_triple_quad (x y z t p q : ℕ) :
    ¬ ∃ a, ({x, y, z, t} : Multiset ℕ) = {p, q, a} := by
  rintro ⟨a, hh⟩
  have hc := congrArg Multiset.card hh
  rw [card_quad, card_triple] at hc
  omega
private theorem not_exists_triple_quint (x y z t u p q : ℕ) :
    ¬ ∃ a, ({x, y, z, t, u} : Multiset ℕ) = {p, q, a} := by
  rintro ⟨a, hh⟩
  have hc := congrArg Multiset.card hh
  rw [card_quint, card_triple] at hc
  omega
private theorem not_exists_pair_quad (x y z t : ℕ) :
    ¬ ∃ a b, 8 ≤ a ∧ a ≤ b ∧ b ≤ 10 ∧ ({x, y, z, t} : Multiset ℕ) = {3, a, b} := by
  rintro ⟨a, b, _, _, _, hh⟩
  have hc := congrArg Multiset.card hh
  rw [card_quad, card_triple] at hc
  omega
private theorem not_exists_pair_quint (x y z t u : ℕ) :
    ¬ ∃ a b, 8 ≤ a ∧ a ≤ b ∧ b ≤ 10 ∧ ({x, y, z, t, u} : Multiset ℕ) = {3, a, b} := by
  rintro ⟨a, b, _, _, _, hh⟩
  have hc := congrArg Multiset.card hh
  rw [card_quint, card_triple] at hc
  omega
private theorem quint_ne_quad (x y z t u p q s w : ℕ) :
    ({x, y, z, t, u} : Multiset ℕ) ≠ {p, q, s, w} := by
  intro hh
  have hc := congrArg Multiset.card hh
  rw [card_quint, card_quad] at hc
  omega
private theorem quint_ne_triple (x y z t u p q s : ℕ) :
    ({x, y, z, t, u} : Multiset ℕ) ≠ {p, q, s} := by
  intro hh
  have hc := congrArg Multiset.card hh
  rw [card_quint, card_triple] at hc
  omega
private theorem inv_le_one_div_of_le (a m : ℕ) (hm : 0 < m) (h : m ≤ a) :
    (a : ℚ)⁻¹ ≤ 1 / (m : ℚ) := by
  have hm' : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have ha' : (0 : ℚ) < (a : ℚ) := by
    have h0 : 0 < a := lt_of_lt_of_le hm h
    exact_mod_cast h0
  rw [one_div, inv_le_comm₀ ha' (inv_pos.mpr hm'), inv_inv]
  exact_mod_cast h
private theorem length_eq_five {α : Type*} {l : List α} :
    l.length = 5 ↔ ∃ a b c d e, l = [a, b, c, d, e] := by
  constructor
  · intro h
    match l with
    | [] => simp at h
    | a :: t =>
        obtain ⟨b, c, d, e, rfl⟩ := List.length_eq_four.1 (by simpa using h)
        exact ⟨a, b, c, d, e, rfl⟩
  · rintro ⟨a, b, c, d, e, rfl⟩
    rfl
private theorem sorted_triple_of_card (m : Multiset ℕ) (h : m.card = 3) :
    ∃ x y z : ℕ, x ≤ y ∧ y ≤ z ∧ m = {x, y, z} := by
  have hlen : (m.sort (· ≤ ·)).length = 3 := by rw [Multiset.length_sort]; exact h
  obtain ⟨x, y, z, hl⟩ := List.length_eq_three.1 hlen
  have hp : List.Pairwise (· ≤ ·) (m.sort (· ≤ ·)) := by simp
  rw [hl] at hp
  rw [List.pairwise_cons] at hp
  obtain ⟨h1, hp2⟩ := hp
  rw [List.pairwise_cons] at hp2
  refine ⟨x, y, z, h1 y (by simp), hp2.1 z (by simp), ?_⟩
  have hs : m = ((m.sort (· ≤ ·) : List ℕ) : Multiset ℕ) := by simp
  conv_lhs => rw [hs]
  rw [hl]
  rfl
private theorem sorted_quad_of_card (m : Multiset ℕ) (h : m.card = 4) :
    ∃ x y z t : ℕ, x ≤ y ∧ y ≤ z ∧ z ≤ t ∧ m = {x, y, z, t} := by
  have hlen : (m.sort (· ≤ ·)).length = 4 := by rw [Multiset.length_sort]; exact h
  obtain ⟨x, y, z, t, hl⟩ := List.length_eq_four.1 hlen
  have hp : List.Pairwise (· ≤ ·) (m.sort (· ≤ ·)) := by simp
  rw [hl] at hp
  rw [List.pairwise_cons] at hp
  obtain ⟨h1, hp2⟩ := hp
  rw [List.pairwise_cons] at hp2
  obtain ⟨h2, hp3⟩ := hp2
  rw [List.pairwise_cons] at hp3
  refine ⟨x, y, z, t, h1 y (by simp), h2 z (by simp), hp3.1 t (by simp), ?_⟩
  have hs : m = ((m.sort (· ≤ ·) : List ℕ) : Multiset ℕ) := by simp
  conv_lhs => rw [hs]
  rw [hl]
  rfl
private theorem sorted_quint_of_card (m : Multiset ℕ) (h : m.card = 5) :
    ∃ x y z t u : ℕ, x ≤ y ∧ y ≤ z ∧ z ≤ t ∧ t ≤ u ∧ m = {x, y, z, t, u} := by
  have hlen : (m.sort (· ≤ ·)).length = 5 := by rw [Multiset.length_sort]; exact h
  obtain ⟨x, y, z, t, u, hl⟩ := length_eq_five.1 hlen
  have hp : List.Pairwise (· ≤ ·) (m.sort (· ≤ ·)) := by simp
  rw [hl] at hp
  rw [List.pairwise_cons] at hp
  obtain ⟨h1, hp2⟩ := hp
  rw [List.pairwise_cons] at hp2
  obtain ⟨h2, hp3⟩ := hp2
  rw [List.pairwise_cons] at hp3
  obtain ⟨h3, hp4⟩ := hp3
  rw [List.pairwise_cons] at hp4
  refine ⟨x, y, z, t, u, h1 y (by simp), h2 z (by simp), h3 t (by simp),
    hp4.1 u (by simp), ?_⟩
  have hs : m = ((m.sort (· ≤ ·) : List ℕ) : Multiset ℕ) := by simp
  conv_lhs => rw [hs]
  rw [hl]
  rfl
section Split
variable {n : ℕ} {G : SimpleGraph (Fin n)}
private theorem darts_sum_split_three (r : Equiv.Perm G.Dart) (v : Fin n)
    (d1 d2 d3 : G.Dart) (hd1 : d1.fst = v) (hd2 : d2.fst = v) (hd3 : d3.fst = v)
    (h12 : d1 ≠ d2) (h13 : d1 ≠ d3) (h23 : d2 ≠ d3) :
    (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), (faceSize r d : ℚ)⁻¹
        = (faceSize r d1 : ℚ)⁻¹ + (faceSize r d2 : ℚ)⁻¹ + (faceSize r d3 : ℚ)⁻¹
          + ∑ d ∈ (Finset.univ.filter (fun d : G.Dart => d.fst = v)) \
              ({d1, d2, d3} : Finset G.Dart), (faceSize r d : ℚ)⁻¹)
      ∧ (((Finset.univ.filter (fun d : G.Dart => d.fst = v)) \
            ({d1, d2, d3} : Finset G.Dart)).card + 3 = Nat.card (G.neighborSet v)) := by
  have hm : ∀ d : G.Dart, d.fst = v →
      d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v) := by
    intro d hdv
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hdv⟩
  have hsub : ({d1, d2, d3} : Finset G.Dart) ⊆
      Finset.univ.filter (fun d : G.Dart => d.fst = v) := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact hm _ hd1
    · exact hm _ hd2
    · exact hm _ hd3
  have hc3 : ({d1, d2, d3} : Finset G.Dart).card = 3 :=
    Finset.card_eq_three.mpr ⟨d1, d2, d3, h12, h13, h23, rfl⟩
  have hn1 : d1 ∉ ({d2, d3} : Finset G.Dart) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact fun h => by rcases h with rfl | rfl; exacts [h12 rfl, h13 rfl]
  have hn2 : d2 ∉ ({d3} : Finset G.Dart) := by
    simp only [Finset.mem_singleton]
    exact h23
  refine ⟨?_, ?_⟩
  · have hs := Finset.sum_sdiff (f := fun d : G.Dart => (faceSize r d : ℚ)⁻¹) hsub
    have h3 : ∑ d ∈ ({d1, d2, d3} : Finset G.Dart), (faceSize r d : ℚ)⁻¹
        = (faceSize r d1 : ℚ)⁻¹ + (faceSize r d2 : ℚ)⁻¹ + (faceSize r d3 : ℚ)⁻¹ := by
      rw [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton]
      abel
    rw [← hs, h3]
    abel
  · have hdeg : (Finset.univ.filter (fun d : G.Dart => d.fst = v)).card
        = Nat.card (G.neighborSet v) := by
      rw [SimpleGraph.dart_fst_fiber_card_eq_degree, Nat.card_eq_fintype_card,
        G.card_neighborSet_eq_degree]
    have hle := Finset.card_le_card hsub
    rw [hc3, hdeg] at hle
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hc3, hdeg]
    omega
end Split
section SigmaLocal
theorem faceSize_eq_of_sameCycle {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart) (d d' : G.Dart)
    (h : (faceSuccessor rotation).SameCycle d d') :
    faceSize rotation d = faceSize rotation d' := by
  unfold faceSize
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun x =>
    ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩))
theorem rotation_preserves_fst {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart)
    (hrot : ∀ d e, rotation.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
    (rotation d).fst = d.fst := by
  have h : rotation.SameCycle d (rotation d) := ⟨1, by simp⟩
  exact ((hrot d (rotation d)).mp h).symm
theorem faceSuccessor_fst_eq_snd {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart)
    (hrot : ∀ d e, rotation.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
    (faceSuccessor rotation d).fst = d.snd := by
  show (rotation d.symm).fst = d.snd
  rw [rotation_preserves_fst rotation hrot d.symm]
  rfl
theorem orbit_isCycleOn {α : Type*} (f : Equiv.Perm α) (a : α) :
    f.IsCycleOn {x | f.SameCycle a x} := by
  refine ⟨⟨?_, ?_, ?_⟩, fun x hx y hy => hx.symm.trans hy⟩
  · intro x hx
    exact Equiv.Perm.sameCycle_apply_right.mpr hx
  · intro x _ y _ h
    exact f.injective h
  · intro y hy
    exact ⟨f.symm y, Equiv.Perm.sameCycle_symm_apply_right.mpr hy, Equiv.apply_symm_apply f y⟩
theorem faceSuccessor_orbit_isCycleOn {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart) (d0 : G.Dart) :
    ∃ S : Finset G.Dart, (↑S : Set G.Dart) = {x | (faceSuccessor rotation).SameCycle d0 x} ∧
      S.card = faceSize rotation d0 := by
  classical
  refine ⟨Finset.univ.filter (fun x => (faceSuccessor rotation).SameCycle d0 x), ?_, ?_⟩
  · ext x; simp
  · show (Finset.univ.filter (fun x => (faceSuccessor rotation).SameCycle d0 x)).card =
      faceSize rotation d0
    unfold faceSize
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
theorem iterate_eq_iterate_iff_modEq {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart) (d0 : G.Dart) (k1 k2 : ℕ) :
    (faceSuccessor rotation)^[k1] d0 = (faceSuccessor rotation)^[k2] d0 ↔
      k1 ≡ k2 [MOD faceSize rotation d0] := by
  obtain ⟨S, hSeq, hScard⟩ := faceSuccessor_orbit_isCycleOn rotation d0
  have hcyc : (faceSuccessor rotation).IsCycleOn (↑S : Set G.Dart) := by
    rw [hSeq]; exact orbit_isCycleOn _ d0
  have hd0mem : d0 ∈ S := by
    rw [← Finset.mem_coe, hSeq]
    exact Equiv.Perm.SameCycle.rfl
  rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow]
  rw [hcyc.pow_apply_eq_pow_apply hd0mem, hScard]
theorem rotation_orbit_isCycleOn {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart)
    (hrot : ∀ d e, rotation.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
    ∃ S : Finset G.Dart, (↑S : Set G.Dart) = {x | rotation.SameCycle d x} ∧
      S.card = Nat.card (G.neighborSet d.fst) := by
  classical
  refine ⟨Finset.univ.filter (fun x => x.fst = d.fst), ?_, ?_⟩
  · ext x
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    rw [hrot d x, eq_comm]
  · rw [SimpleGraph.dart_fst_fiber_card_eq_degree, Nat.card_eq_fintype_card,
      G.card_neighborSet_eq_degree]
theorem rotation_iterate_eq_iterate_iff_modEq {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart)
    (hrot : ∀ d e, rotation.SameCycle d e ↔ d.fst = e.fst)
    (d : G.Dart) (i j : ℕ) :
    rotation^[i] d = rotation^[j] d ↔ i ≡ j [MOD Nat.card (G.neighborSet d.fst)] := by
  obtain ⟨S, hSeq, hScard⟩ := rotation_orbit_isCycleOn rotation hrot d
  have hcyc : rotation.IsCycleOn (↑S : Set G.Dart) := by
    rw [hSeq]; exact orbit_isCycleOn _ d
  have hdmem : d ∈ S := by
    rw [← Finset.mem_coe, hSeq]
    exact Equiv.Perm.SameCycle.rfl
  rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow]
  rw [hcyc.pow_apply_eq_pow_apply hdmem, hScard]
theorem dσ_returns_after_faceSize {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart) (dσ : G.Dart) :
    (faceSuccessor rotation)^[faceSize rotation dσ] dσ = dσ := by
  have hmod : faceSize rotation dσ ≡ 0 [MOD faceSize rotation dσ] :=
    Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  have h := (iterate_eq_iterate_iff_modEq rotation dσ (faceSize rotation dσ) 0).mpr hmod
  simpa using h
theorem sameCycle_iterate {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart) (d0 : G.Dart) (k : ℕ) :
    (faceSuccessor rotation).SameCycle d0 ((faceSuccessor rotation)^[k] d0) :=
  ⟨(k : ℤ), by simp [zpow_natCast, Equiv.Perm.coe_pow]⟩
theorem rotation_iterate_distinct_lt {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart)
    (hrot : ∀ d e, rotation.SameCycle d e ↔ d.fst = e.fst)
    (d : G.Dart) (m : ℕ) (hdeg : Nat.card (G.neighborSet d.fst) = m) :
    ∀ i j, i < m → j < m → i ≠ j → rotation^[i] d ≠ rotation^[j] d := by
  intro i j hi hj hij heq
  have hmod : i ≡ j [MOD Nat.card (G.neighborSet d.fst)] :=
    (rotation_iterate_eq_iterate_iff_modEq rotation hrot d i j).mp heq
  rw [hdeg] at hmod
  have hmod' : i % m = j % m := hmod
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod'
  exact hij hmod'
theorem rotation_iterate_deg {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart)
    (hrot : ∀ d e, rotation.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
    rotation^[Nat.card (G.neighborSet d.fst)] d = d := by
  have hmod : Nat.card (G.neighborSet d.fst) ≡ 0 [MOD Nat.card (G.neighborSet d.fst)] :=
    (Nat.modEq_zero_iff_dvd).mpr dvd_rfl
  have h := (rotation_iterate_eq_iterate_iff_modEq rotation hrot d _ 0).mpr hmod
  simpa using h
variable {n : ℕ} {G : SimpleGraph (Fin n)}
private theorem darts_card_eq_deg (v : Fin n) :
    (Finset.univ.filter (fun d : G.Dart => d.fst = v)).card = Nat.card (G.neighborSet v) := by
  rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
  exact SimpleGraph.dart_fst_fiber_card_eq_degree (G := G) v
private theorem faceSize_rotation_eq_symm (r : Equiv.Perm G.Dart) (g : G.Dart) :
    faceSize r (r g) = faceSize r g.symm := by
  refine (faceSize_eq_of_sameCycle r g.symm (r g) ⟨1, ?_⟩).symm
  simp only [zpow_one]
  exact congrArg (⇑r) (SimpleGraph.Dart.symm_symm g)
private theorem star_deg_three (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (g : G.Dart)
    (hdeg : Nat.card (G.neighborSet g.fst) = 3) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
      = {faceSize r g, faceSize r (r g), faceSize r (r (r g))} := by
  have e1 : (⇑r)^[1] g = r g := rfl
  have e2 : (⇑r)^[2] g = r (r g) := rfl
  have hdist := rotation_iterate_distinct_lt r hrot g 3 hdeg
  have hne01 : g ≠ r g := by
    have := hdist 0 1 (by omega) (by omega) (by omega); rw [e1] at this; exact this
  have hne02 : g ≠ r (r g) := by
    have := hdist 0 2 (by omega) (by omega) (by omega); rw [e2] at this; exact this
  have hne12 : r g ≠ r (r g) := by
    have := hdist 1 2 (by omega) (by omega) (by omega); rw [e1, e2] at this; exact this
  have hnm1 : g ∉ ({r g, r (r g)} : Finset G.Dart) := by simp [hne01, hne02]
  have hnm2 : r g ∉ ({r (r g)} : Finset G.Dart) := by simp [hne12]
  have hcard : ({g, r g, r (r g)} : Finset G.Dart).card = 3 := by
    rw [Finset.card_insert_of_notMem hnm1, Finset.card_insert_of_notMem hnm2,
      Finset.card_singleton]
  have hsub : ({g, r g, r (r g)} : Finset G.Dart)
      ⊆ Finset.univ.filter (fun x : G.Dart => x.fst = g.fst) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl
    · rfl
    · exact rotation_preserves_fst r hrot g
    · rw [rotation_preserves_fst r hrot (r g), rotation_preserves_fst r hrot g]
  have hle : (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).card
      ≤ ({g, r g, r (r g)} : Finset G.Dart).card := by
    have hd := darts_card_eq_deg (G := G) g.fst
    omega
  have hfs : ({g, r g, r (r g)} : Finset G.Dart)
      = Finset.univ.filter (fun x : G.Dart => x.fst = g.fst) :=
    Finset.eq_of_subset_of_card_le hsub hle
  have hval : ({g, r g, r (r g)} : Finset G.Dart).val = {g, r g, r (r g)} := by
    rw [Finset.insert_val_of_notMem hnm1, Finset.insert_val_of_notMem hnm2,
      Finset.singleton_val]
    rfl
  rw [← hfs, hval]
  rfl
private theorem corner_vector_deg3 (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (p g : G.Dart)
    (hpg : faceSuccessor r p = g)
    (hdeg : Nat.card (G.neighborSet g.fst) = 3) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
      = {faceSize r g, faceSize r g.symm, faceSize r p.symm} := by
  have hprev : r (r g) = p.symm := by
    have h3 : r (r (r g)) = g := by
      have h := rotation_iterate_deg r hrot g
      rw [hdeg] at h
      exact h
    have hps : r p.symm = g := hpg
    apply r.injective
    rw [hps]
    exact h3
  rw [star_deg_three r hrot g hdeg, faceSize_rotation_eq_symm r g, hprev]
private theorem star_deg_four (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (g : G.Dart)
    (hdeg : Nat.card (G.neighborSet g.fst) = 4) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
      = {faceSize r (g), faceSize r (r g), faceSize r (r (r g)), faceSize r (r (r (r g)))} := by
  have e0 : (⇑r)^[0] g = g := rfl
  have e1 : (⇑r)^[1] g = r g := rfl
  have e2 : (⇑r)^[2] g = r (r g) := rfl
  have e3 : (⇑r)^[3] g = r (r (r g)) := rfl
  have hdist := rotation_iterate_distinct_lt r hrot g 4 hdeg
  have hne01 : (g) ≠ (r g) := by
    have h := hdist 0 1 (by omega) (by omega) (by omega)
    rw [e0, e1] at h; exact h
  have hne02 : (g) ≠ (r (r g)) := by
    have h := hdist 0 2 (by omega) (by omega) (by omega)
    rw [e0, e2] at h; exact h
  have hne03 : (g) ≠ (r (r (r g))) := by
    have h := hdist 0 3 (by omega) (by omega) (by omega)
    rw [e0, e3] at h; exact h
  have hne12 : (r g) ≠ (r (r g)) := by
    have h := hdist 1 2 (by omega) (by omega) (by omega)
    rw [e1, e2] at h; exact h
  have hne13 : (r g) ≠ (r (r (r g))) := by
    have h := hdist 1 3 (by omega) (by omega) (by omega)
    rw [e1, e3] at h; exact h
  have hne23 : (r (r g)) ≠ (r (r (r g))) := by
    have h := hdist 2 3 (by omega) (by omega) (by omega)
    rw [e2, e3] at h; exact h
  have hnm0 : (g) ∉ ({r g, r (r g), r (r (r g))} : Finset G.Dart) := by
    simp [hne01, hne02, hne03]
  have hnm1 : (r g) ∉ ({r (r g), r (r (r g))} : Finset G.Dart) := by
    simp [hne12, hne13]
  have hnm2 : (r (r g)) ∉ ({r (r (r g))} : Finset G.Dart) := by
    simp [hne23]
  have hcard : (({g, r g, r (r g), r (r (r g))} : Finset G.Dart)).card = 4 := by
    rw [Finset.card_insert_of_notMem hnm0, Finset.card_insert_of_notMem hnm1, Finset.card_insert_of_notMem hnm2, Finset.card_singleton]
  have hsub : (({g, r g, r (r g), r (r (r g))} : Finset G.Dart))
      ⊆ Finset.univ.filter (fun x : G.Dart => x.fst = g.fst) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl | rfl
    · rfl
    · rw [rotation_preserves_fst r hrot (g)]
    · rw [rotation_preserves_fst r hrot (r g), rotation_preserves_fst r hrot (g)]
    · rw [rotation_preserves_fst r hrot (r (r g)), rotation_preserves_fst r hrot (r g), rotation_preserves_fst r hrot (g)]
  have hle : (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).card
      ≤ (({g, r g, r (r g), r (r (r g))} : Finset G.Dart)).card := by
    have hd := darts_card_eq_deg (G := G) g.fst
    omega
  have hfs : (({g, r g, r (r g), r (r (r g))} : Finset G.Dart))
      = Finset.univ.filter (fun x : G.Dart => x.fst = g.fst) :=
    Finset.eq_of_subset_of_card_le hsub hle
  have hval : (({g, r g, r (r g), r (r (r g))} : Finset G.Dart)).val = {g, r g, r (r g), r (r (r g))} := by
    rw [Finset.insert_val_of_notMem hnm0, Finset.insert_val_of_notMem hnm1, Finset.insert_val_of_notMem hnm2, Finset.singleton_val]
    rfl
  rw [← hfs, hval]
  rfl
private theorem star_deg_five (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (g : G.Dart)
    (hdeg : Nat.card (G.neighborSet g.fst) = 5) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
      = {faceSize r (g), faceSize r (r g), faceSize r (r (r g)), faceSize r (r (r (r g))), faceSize r (r (r (r (r g))))} := by
  have e0 : (⇑r)^[0] g = g := rfl
  have e1 : (⇑r)^[1] g = r g := rfl
  have e2 : (⇑r)^[2] g = r (r g) := rfl
  have e3 : (⇑r)^[3] g = r (r (r g)) := rfl
  have e4 : (⇑r)^[4] g = r (r (r (r g))) := rfl
  have hdist := rotation_iterate_distinct_lt r hrot g 5 hdeg
  have hne01 : (g) ≠ (r g) := by
    have h := hdist 0 1 (by omega) (by omega) (by omega)
    rw [e0, e1] at h; exact h
  have hne02 : (g) ≠ (r (r g)) := by
    have h := hdist 0 2 (by omega) (by omega) (by omega)
    rw [e0, e2] at h; exact h
  have hne03 : (g) ≠ (r (r (r g))) := by
    have h := hdist 0 3 (by omega) (by omega) (by omega)
    rw [e0, e3] at h; exact h
  have hne04 : (g) ≠ (r (r (r (r g)))) := by
    have h := hdist 0 4 (by omega) (by omega) (by omega)
    rw [e0, e4] at h; exact h
  have hne12 : (r g) ≠ (r (r g)) := by
    have h := hdist 1 2 (by omega) (by omega) (by omega)
    rw [e1, e2] at h; exact h
  have hne13 : (r g) ≠ (r (r (r g))) := by
    have h := hdist 1 3 (by omega) (by omega) (by omega)
    rw [e1, e3] at h; exact h
  have hne14 : (r g) ≠ (r (r (r (r g)))) := by
    have h := hdist 1 4 (by omega) (by omega) (by omega)
    rw [e1, e4] at h; exact h
  have hne23 : (r (r g)) ≠ (r (r (r g))) := by
    have h := hdist 2 3 (by omega) (by omega) (by omega)
    rw [e2, e3] at h; exact h
  have hne24 : (r (r g)) ≠ (r (r (r (r g)))) := by
    have h := hdist 2 4 (by omega) (by omega) (by omega)
    rw [e2, e4] at h; exact h
  have hne34 : (r (r (r g))) ≠ (r (r (r (r g)))) := by
    have h := hdist 3 4 (by omega) (by omega) (by omega)
    rw [e3, e4] at h; exact h
  have hnm0 : (g) ∉ ({r g, r (r g), r (r (r g)), r (r (r (r g)))} : Finset G.Dart) := by
    simp [hne01, hne02, hne03, hne04]
  have hnm1 : (r g) ∉ ({r (r g), r (r (r g)), r (r (r (r g)))} : Finset G.Dart) := by
    simp [hne12, hne13, hne14]
  have hnm2 : (r (r g)) ∉ ({r (r (r g)), r (r (r (r g)))} : Finset G.Dart) := by
    simp [hne23, hne24]
  have hnm3 : (r (r (r g))) ∉ ({r (r (r (r g)))} : Finset G.Dart) := by
    simp [hne34]
  have hcard : (({g, r g, r (r g), r (r (r g)), r (r (r (r g)))} : Finset G.Dart)).card = 5 := by
    rw [Finset.card_insert_of_notMem hnm0, Finset.card_insert_of_notMem hnm1, Finset.card_insert_of_notMem hnm2, Finset.card_insert_of_notMem hnm3, Finset.card_singleton]
  have hsub : (({g, r g, r (r g), r (r (r g)), r (r (r (r g)))} : Finset G.Dart))
      ⊆ Finset.univ.filter (fun x : G.Dart => x.fst = g.fst) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · rfl
    · rw [rotation_preserves_fst r hrot (g)]
    · rw [rotation_preserves_fst r hrot (r g), rotation_preserves_fst r hrot (g)]
    · rw [rotation_preserves_fst r hrot (r (r g)), rotation_preserves_fst r hrot (r g), rotation_preserves_fst r hrot (g)]
    · rw [rotation_preserves_fst r hrot (r (r (r g))), rotation_preserves_fst r hrot (r (r g)), rotation_preserves_fst r hrot (r g), rotation_preserves_fst r hrot (g)]
  have hle : (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).card
      ≤ (({g, r g, r (r g), r (r (r g)), r (r (r (r g)))} : Finset G.Dart)).card := by
    have hd := darts_card_eq_deg (G := G) g.fst
    omega
  have hfs : (({g, r g, r (r g), r (r (r g)), r (r (r (r g)))} : Finset G.Dart))
      = Finset.univ.filter (fun x : G.Dart => x.fst = g.fst) :=
    Finset.eq_of_subset_of_card_le hsub hle
  have hval : (({g, r g, r (r g), r (r (r g)), r (r (r (r g)))} : Finset G.Dart)).val = {g, r g, r (r g), r (r (r g)), r (r (r (r g)))} := by
    rw [Finset.insert_val_of_notMem hnm0, Finset.insert_val_of_notMem hnm1, Finset.insert_val_of_notMem hnm2, Finset.insert_val_of_notMem hnm3, Finset.singleton_val]
    rfl
  rw [← hfs, hval]
  rfl
private theorem corner_vector_deg4 (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (p g : G.Dart)
    (hpg : faceSuccessor r p = g)
    (hdeg : Nat.card (G.neighborSet g.fst) = 4) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
      = {faceSize r g, faceSize r g.symm, faceSize r (r (r g)), faceSize r p.symm} := by
  have hprev : r (r (r g)) = p.symm := by
    have h4 : r (r (r (r g))) = g := by
      have h := rotation_iterate_deg r hrot g
      rw [hdeg] at h
      exact h
    have hps : r p.symm = g := hpg
    apply r.injective
    rw [hps]
    exact h4
  rw [star_deg_four r hrot g hdeg, faceSize_rotation_eq_symm r g, hprev]
private theorem corner_vector_deg5 (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (p g : G.Dart)
    (hpg : faceSuccessor r p = g)
    (hdeg : Nat.card (G.neighborSet g.fst) = 5) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
      = {faceSize r g, faceSize r g.symm, faceSize r (r (r g)), faceSize r (r (r (r g))),
          faceSize r p.symm} := by
  have hprev : r (r (r (r g))) = p.symm := by
    have h5 : r (r (r (r (r g)))) = g := by
      have h := rotation_iterate_deg r hrot g
      rw [hdeg] at h
      exact h
    have hps : r p.symm = g := hpg
    apply r.injective
    rw [hps]
    exact h5
  rw [star_deg_five r hrot g hdeg, faceSize_rotation_eq_symm r g, hprev]
private theorem corner_cases (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (p g : G.Dart)
    (hpg : faceSuccessor r p = g)
    (hlo : 3 ≤ Nat.card (G.neighborSet g.fst)) (hhi : Nat.card (G.neighborSet g.fst) ≤ 5) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
        = {faceSize r g, faceSize r g.symm, faceSize r p.symm}
      ∨ (∃ x : ℕ, Multiset.map (faceSize r)
          (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
            = {faceSize r g, faceSize r g.symm, x, faceSize r p.symm})
      ∨ (∃ x y : ℕ, Multiset.map (faceSize r)
          (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
            = {faceSize r g, faceSize r g.symm, x, y, faceSize r p.symm}) := by
  interval_cases hdeg : Nat.card (G.neighborSet g.fst)
  · exact Or.inl (corner_vector_deg3 r hrot p g hpg hdeg)
  · exact Or.inr (Or.inl ⟨_, corner_vector_deg4 r hrot p g hpg hdeg⟩)
  · exact Or.inr (Or.inr ⟨_, _, corner_vector_deg5 r hrot p g hpg hdeg⟩)
private theorem faceSize_iterate (r : Equiv.Perm G.Dart) (d : G.Dart) (i : ℕ) :
    faceSize r ((faceSuccessor r)^[i] d) = faceSize r d :=
  (faceSize_eq_of_sameCycle r d _ (sameCycle_iterate r d i)).symm
private theorem faceSuccessor_five (r : Equiv.Perm G.Dart) (d : G.Dart)
    (h5 : faceSize r d = 5) : (faceSuccessor r)^[5] d = d := by
  rw [← h5]; exact dσ_returns_after_faceSize r d
private theorem faceSuccessor_seven (r : Equiv.Perm G.Dart) (d : G.Dart)
    (h7 : faceSize r d = 7) : (faceSuccessor r)^[7] d = d := by
  rw [← h7]; exact dσ_returns_after_faceSize r d
private theorem corner_vector_index (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) (i : ℕ)
    (hdeg : Nat.card (G.neighborSet ((faceSuccessor r)^[i + 1] d).fst) = 3) :
    Multiset.map (faceSize r)
        (Finset.univ.filter (fun x : G.Dart => x.fst = ((faceSuccessor r)^[i + 1] d).fst)).val
      = {faceSize r d, faceSize r (((faceSuccessor r)^[i + 1] d).symm),
          faceSize r (((faceSuccessor r)^[i] d).symm)} := by
  have hstep : faceSuccessor r ((faceSuccessor r)^[i] d) = (faceSuccessor r)^[i + 1] d :=
    (Function.iterate_succ_apply' _ _ _).symm
  rw [corner_vector_deg3 r hrot _ _ hstep hdeg, faceSize_iterate r d (i + 1)]
private theorem alt_parity (b : ℕ → Bool) (halt : ∀ i, b (i + 1) = !b i) :
    ∀ i, b (2 * i) = b 0 ∧ b (2 * i + 1) = !b 0 := by
  intro i
  induction i with
  | zero => exact ⟨rfl, halt 0⟩
  | succ k ih =>
      have h1 : b (2 * k + 1) = !b 0 := ih.2
      have h2 : b (2 * k + 2) = b 0 := by
        have := halt (2 * k + 1)
        rw [h1] at this
        simpa using this
      have h3 : b (2 * k + 3) = !b 0 := by
        have := halt (2 * k + 2)
        rw [h2] at this
        exact this
      refine ⟨?_, ?_⟩
      · have : 2 * (k + 1) = 2 * k + 2 := by ring
        rw [this]; exact h2
      · have : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
        rw [this]; exact h3
private theorem alt_odd (b : ℕ → Bool) (k : ℕ) (hper : b k = b 0)
    (halt : ∀ i, b (i + 1) = !b i) (hodd : k % 2 = 1) : False := by
  obtain ⟨m, hm⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
  have := (alt_parity b halt m).2
  rw [← hm, hper] at this
  exact (Bool.not_ne_self (b 0)) this.symm
end SigmaLocal
theorem exists_iterate_eq_of_sameCycle {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart) (d0 d : G.Dart)
    (h : (faceSuccessor rotation).SameCycle d0 d) :
    ∃ k < faceSize rotation d0, (faceSuccessor rotation)^[k] d0 = d := by
  obtain ⟨S, hSeq, hScard⟩ := faceSuccessor_orbit_isCycleOn rotation d0
  have hcyc : (faceSuccessor rotation).IsCycleOn (↑S : Set G.Dart) := by
    rw [hSeq]; exact orbit_isCycleOn _ d0
  have hd0mem : d0 ∈ S := by
    rw [← Finset.mem_coe, hSeq]
    exact Equiv.Perm.SameCycle.rfl
  have hdmem : d ∈ S := by
    rw [← Finset.mem_coe, hSeq]
    exact h
  obtain ⟨k, hk, hkeq⟩ := hcyc.exists_pow_eq hd0mem hdmem
  refine ⟨k, by rwa [hScard] at hk, ?_⟩
  rw [Equiv.Perm.coe_pow] at hkeq
  exact hkeq
section Sec6
variable {n : ℕ} {G : SimpleGraph (Fin n)}
private theorem mem_face_vector_ge_three (r : Equiv.Perm G.Dart)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (x : ℕ) (hx : x ∈ m) : 3 ≤ x := by
  rw [← hm] at hx
  obtain ⟨d, _, hd⟩ := Multiset.mem_map.1 hx
  rw [← hd]; exact hf d
private theorem deg_le_five (r : Equiv.Perm G.Dart) (v : Fin n)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hk : 0 < curvature r v) :
    Nat.card (G.neighborSet v) ≤ 5 := by
  classical
  have hbound : ∀ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
      (faceSize r d : ℚ)⁻¹ ≤ (1 : ℚ) / 3 := by
    intro d _
    exact inv_le_one_div_of_le (faceSize r d) 3 (by norm_num) (hf d)
  have hsum : ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), (faceSize r d : ℚ)⁻¹
      ≤ (Nat.card (G.neighborSet v) : ℚ) * ((1 : ℚ) / 3) := by
    calc ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), (faceSize r d : ℚ)⁻¹
        ≤ ∑ _d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), (1 : ℚ) / 3 :=
          Finset.sum_le_sum hbound
      _ = ((Finset.univ.filter (fun d : G.Dart => d.fst = v)).card : ℚ) * ((1 : ℚ) / 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Nat.card (G.neighborSet v) : ℚ) * ((1 : ℚ) / 3) := by rw [darts_card_eq_deg]
  rw [curvature_eq] at hk
  have hlt : (Nat.card (G.neighborSet v) : ℚ) < 6 := by linarith
  by_contra hc
  have hc6 : 6 ≤ Nat.card (G.neighborSet v) := by omega
  have h6 : (6 : ℚ) ≤ (Nat.card (G.neighborSet v) : ℚ) := by exact_mod_cast hc6
  linarith
private theorem rotation_ne_self (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (e : G.Dart) : r e ≠ e := by
  intro h
  have h3 := hdeg3 e.fst
  have hd := rotation_iterate_distinct_lt r hrot e (Nat.card (G.neighborSet e.fst)) rfl 0 1
    (by omega) (by omega) (by omega)
  refine hd ?_
  simp only [Function.iterate_zero_apply, Function.iterate_one]
  exact h.symm
private theorem face_step_one_ne (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (e : G.Dart) :
    (faceSuccessor r e).fst ≠ e.fst := by
  rw [faceSuccessor_fst_eq_snd r hrot]
  exact e.adj.ne'
private theorem face_step_two_ne (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (e : G.Dart) :
    ((faceSuccessor r)^[2] e).fst ≠ e.fst := by
  intro h
  have h2 : (faceSuccessor r)^[2] e = faceSuccessor r (faceSuccessor r e) := rfl
  have hfst : (faceSuccessor r e).fst = e.snd := faceSuccessor_fst_eq_snd r hrot e
  have hsnd : (faceSuccessor r e).snd = e.fst := by
    rw [h2, faceSuccessor_fst_eq_snd r hrot] at h
    exact h
  have hx : faceSuccessor r e = e.symm := by
    apply SimpleGraph.Dart.ext
    exact Prod.ext hfst hsnd
  have hfix : r e.symm = e.symm := hx
  exact rotation_ne_self r hrot hdeg3 e.symm hfix
private theorem pent_step_ne (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (d : G.Dart) (h5 : faceSize r d = 5)
    (t : ℕ) (ht : 0 < t) (ht5 : t < 5) :
    ((faceSuccessor r)^[t] d).fst ≠ d.fst := by
  have hclose : (faceSuccessor r)^[5] d = d := faceSuccessor_five r d h5
  interval_cases t
  · simpa using face_step_one_ne r hrot d
  · exact face_step_two_ne r hrot hdeg3 d
  · intro hcontra
    refine face_step_two_ne r hrot hdeg3 ((faceSuccessor r)^[3] d) ?_
    have hback : (faceSuccessor r)^[2] ((faceSuccessor r)^[3] d) = d := by
      rw [← Function.iterate_add_apply]
      simpa using hclose
    rw [hback]
    exact hcontra.symm
  · intro hcontra
    refine face_step_one_ne r hrot ((faceSuccessor r)^[4] d) ?_
    have hback : faceSuccessor r ((faceSuccessor r)^[4] d) = d := by
      have hs : (faceSuccessor r)^[4 + 1] d = faceSuccessor r ((faceSuccessor r)^[4] d) :=
        Function.iterate_succ_apply' (faceSuccessor r) 4 d
      rw [← hs]
      simpa using hclose
    rw [hback]
    exact hcontra.symm
private theorem pent_vertices_distinct (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (d : G.Dart) (h5 : faceSize r d = 5) :
    ∀ i j, i < 5 → j < 5 → i ≠ j →
      ((faceSuccessor r)^[i] d).fst ≠ ((faceSuccessor r)^[j] d).fst := by
  have key : ∀ i j, i < 5 → j < 5 → i < j →
      ((faceSuccessor r)^[i] d).fst ≠ ((faceSuccessor r)^[j] d).fst := by
    intro i j _ hj hij
    have hbase : faceSize r ((faceSuccessor r)^[i] d) = 5 := by
      rw [faceSize_iterate]; exact h5
    have hstep : (faceSuccessor r)^[j - i] ((faceSuccessor r)^[i] d)
        = (faceSuccessor r)^[j] d := by
      rw [← Function.iterate_add_apply]
      congr 1
      omega
    have hne := pent_step_ne r hrot hdeg3 ((faceSuccessor r)^[i] d) hbase (j - i)
      (by omega) (by omega)
    rw [hstep] at hne
    exact fun h => hne h.symm
  intro i j hi hj hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j hi hj h
  · exact fun hh => key j i hj hi h hh.symm
private theorem face_incident_iff (r : Equiv.Perm G.Dart) (d : G.Dart) (v : Fin n) :
    (∃ e : G.Dart, e.fst = v ∧
        Quot.mk (faceSuccessor r).SameCycle e = Quot.mk (faceSuccessor r).SameCycle d)
      ↔ ∃ i, i < faceSize r d ∧ ((faceSuccessor r)^[i] d).fst = v := by
  constructor
  · rintro ⟨e, hev, hq⟩
    have hsc : (faceSuccessor r).SameCycle d e :=
      ((Equiv.Perm.SameCycle.equivalence (faceSuccessor r)).eqvGen_iff).1
        (Quot.eqvGen_exact hq.symm)
    obtain ⟨k, hk, hke⟩ := exists_iterate_eq_of_sameCycle r d e hsc
    exact ⟨k, hk, by rw [hke]; exact hev⟩
  · rintro ⟨i, _, hi⟩
    exact ⟨(faceSuccessor r)^[i] d, hi, (Quot.sound (sameCycle_iterate r d i)).symm⟩
private theorem pent_sum_localise (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (d : G.Dart) (h5 : faceSize r d = 5)
    (F : Fin n → ℚ)
    (hz : ∀ v, (¬ ∃ e : G.Dart, e.fst = v ∧
        Quot.mk (faceSuccessor r).SameCycle e = Quot.mk (faceSuccessor r).SameCycle d) →
      F v = 0) :
    (∑ᶠ v, F v) = ∑ i ∈ Finset.range 5, F ((faceSuccessor r)^[i] d).fst := by
  classical
  have hinj : ∀ x ∈ Finset.range 5, ∀ y ∈ Finset.range 5,
      ((faceSuccessor r)^[x] d).fst = ((faceSuccessor r)^[y] d).fst → x = y := by
    intro x hx y hy hxy
    by_contra hne
    exact pent_vertices_distinct r hrot hdeg3 d h5 x y (Finset.mem_range.1 hx)
      (Finset.mem_range.1 hy) hne hxy
  have himg : ∑ v ∈ (Finset.range 5).image (fun i => ((faceSuccessor r)^[i] d).fst), F v
      = ∑ i ∈ Finset.range 5, F ((faceSuccessor r)^[i] d).fst := Finset.sum_image hinj
  rw [finsum_eq_sum_of_fintype, ← himg]
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro x _ hx
  refine hz x ?_
  rintro ⟨e, hev, hq⟩
  obtain ⟨i, hi, hiv⟩ := (face_incident_iff r d x).1 ⟨e, hev, hq⟩
  rw [h5] at hi
  exact hx (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, hiv⟩)
private theorem pent_corner_big (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h5 : faceSize r g = 5)
    (hbig : 14 ≤ faceSize r g.symm) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
        = {5, faceSize r g.symm, faceSize r p.symm}
      ∧ faceSize r p.symm ≤ 4 := by
  classical
  have hb : ((faceSize r g.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 14 :=
    inv_le_one_div_of_le _ 14 (by norm_num) hbig
  have ha3 : (3 : ℕ) ≤ faceSize r p.symm := hf _
  have ha : ((faceSize r p.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 3 :=
    inv_le_one_div_of_le _ 3 (by norm_num) ha3
  rcases corner_cases r hrot p g hpg (hdeg3 _) (deg_le_five r g.fst hf (hpos _)) with
    h3 | ⟨x, h4⟩ | ⟨x, y, h5'⟩
  · rw [h5] at h3
    refine ⟨h3, ?_⟩
    by_contra hge
    have hge5 : (5 : ℕ) ≤ faceSize r p.symm := by omega
    have ha5 : ((faceSize r p.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 5 :=
      inv_le_one_div_of_le _ 5 (by norm_num) hge5
    have hK := hpos g.fst
    rw [curv_triple r g.fst 5 (faceSize r g.symm) (faceSize r p.symm) h3] at hK
    norm_num at hK
    linarith
  · exfalso
    have hx3 : 3 ≤ x := by
      refine mem_face_vector_ge_three r hf g.fst _ h4 x ?_
      simp
    have hxq : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hx3
    have hK := hpos g.fst
    rw [h5] at h4
    rw [curv_quad r g.fst 5 (faceSize r g.symm) x (faceSize r p.symm) h4] at hK
    norm_num at hK
    linarith
  · exfalso
    have hx3 : 3 ≤ x := by
      refine mem_face_vector_ge_three r hf g.fst _ h5' x ?_
      simp
    have hy3 : 3 ≤ y := by
      refine mem_face_vector_ge_three r hf g.fst _ h5' y ?_
      simp
    have hxq : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hx3
    have hyq : ((y : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hy3
    have hK := hpos g.fst
    rw [h5] at h5'
    rw [curv_quint r g.fst 5 (faceSize r g.symm) x y (faceSize r p.symm) h5'] at hK
    norm_num at hK
    linarith
private theorem pent_no_two_big (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h5 : faceSize r g = 5)
    (hbig : 14 ≤ faceSize r g.symm) (hbig' : 14 ≤ faceSize r p.symm) : False := by
  have := (pent_corner_big r hrot hf hpos hdeg3 p g hpg h5 hbig).2
  omega
private theorem triple_rotate (x y z : ℕ) : ({x, y, z} : Multiset ℕ) = {z, x, y} := by
  ext a
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  ring
private theorem pent_corner_type (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h5 : faceSize r g = 5)
    (hbig : 14 ≤ faceSize r g.symm) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
        = {3, 5, faceSize r g.symm}
      ∨ (Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
          = {4, 5, faceSize r g.symm} ∧ faceSize r g.symm ≤ 19) := by
  obtain ⟨hvec, hle4⟩ := pent_corner_big r hrot hf hpos hdeg3 p g hpg h5 hbig
  have h3 : (3 : ℕ) ≤ faceSize r p.symm := hf _
  interval_cases hp : (faceSize r p.symm)
  · exact Or.inl (by rw [hvec, triple_rotate])
  · refine Or.inr ⟨by rw [hvec, triple_rotate], ?_⟩
    by_contra hge
    have hge20 : (20 : ℕ) ≤ faceSize r g.symm := by omega
    have hbq : ((faceSize r g.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 20 :=
      inv_le_one_div_of_le _ 20 (by norm_num) hge20
    have hK := hpos g.fst
    rw [curv_triple r g.fst 5 (faceSize r g.symm) 4 hvec] at hK
    norm_num at hK
    linarith
private theorem inv_three_cast : ((3 : ℕ) : ℚ)⁻¹ = 1 / 3 := by norm_num
private theorem inv_four_cast : ((4 : ℕ) : ℚ)⁻¹ = 1 / 4 := by norm_num
private theorem inv_five_cast : ((5 : ℕ) : ℚ)⁻¹ = 1 / 5 := by norm_num
private theorem ne_of_mem_not_mem (m m' : Multiset ℕ) (k : ℕ) (hk : k ∉ m) (hk' : k ∈ m') :
    m ≠ m' := by
  intro h
  rw [h] at hk
  exact hk hk'
private theorem face_vector_card (r : Equiv.Perm G.Dart) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val = m) :
    m.card = Nat.card (G.neighborSet v) := by
  classical
  rw [← hm, Multiset.card_map, Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
  exact SimpleGraph.dart_fst_fiber_card_eq_degree (G := G) v
private theorem two_mem_split (m : Multiset ℕ) (a b : ℕ) (hab : a ≠ b) (ha : a ∈ m) (hb : b ∈ m) :
    ∃ m', m = a ::ₘ b ::ₘ m' := by
  obtain ⟨m1, hm1⟩ := Multiset.exists_cons_of_mem ha
  have hb1 : b ∈ m1 := by
    rw [hm1] at hb
    rcases Multiset.mem_cons.1 hb with h | h
    · exact absurd h.symm hab
    · exact h
  obtain ⟨m2, hm2⟩ := Multiset.exists_cons_of_mem hb1
  exact ⟨m2, by rw [hm1, hm2]⟩
private theorem pent_vertex_classify (r : Equiv.Perm G.Dart)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (h4 : 4 ∈ m) (h5 : 5 ∈ m) :
    (∃ b, 3 ≤ b ∧ b ≤ 19 ∧ m = {4, 5, b}) ∨ m = {3, 3, 4, 5} ∨ m = {3, 4, 4, 5} := by
  classical
  obtain ⟨m', hm'⟩ := two_mem_split m 4 5 (by norm_num) h4 h5
  have hcard : m.card = Nat.card (G.neighborSet v) := face_vector_card r v m hm
  have hlo : 3 ≤ m.card := by rw [hcard]; exact hdeg3 v
  have hhi : m.card ≤ 5 := by rw [hcard]; exact deg_le_five r v hf (hpos v)
  have hc' : m.card = m'.card + 2 := by
    rw [hm', Multiset.card_cons, Multiset.card_cons]
  have hlo' : 1 ≤ m'.card := by omega
  have hhi' : m'.card ≤ 3 := by omega
  have hK := hpos v
  interval_cases hcm : (Multiset.card m')
  · obtain ⟨b, hb⟩ := Multiset.card_eq_one.1 hcm
    have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
        = {4, 5, b} := by rw [hm, hm', hb]; simp only [Multiset.insert_eq_cons]
    refine Or.inl ⟨b, ?_, ?_, by rw [hm', hb]; simp only [Multiset.insert_eq_cons]⟩
    · exact mem_face_vector_ge_three r hf v m hm b (by rw [hm', hb]; simp)
    · by_contra hge
      have hb20 : 20 ≤ b := by omega
      have hbq : ((b : ℕ) : ℚ)⁻¹ ≤ 1 / 20 := inv_le_one_div_of_le _ 20 (by norm_num) hb20
      rw [curv_triple r v 4 5 b hmv, inv_four_cast, inv_five_cast] at hK
      norm_num at hbq
      linarith
  · obtain ⟨x, y, hxy⟩ := Multiset.card_eq_two.1 hcm
    have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
        = {4, 5, x, y} := by rw [hm, hm', hxy]; simp only [Multiset.insert_eq_cons]
    have hx3 : 3 ≤ x := mem_face_vector_ge_three r hf v m hm x (by rw [hm', hxy]; simp)
    have hy3 : 3 ≤ y := mem_face_vector_ge_three r hf v m hm y (by rw [hm', hxy]; simp)
    rw [curv_quad r v 4 5 x y hmv, inv_four_cast, inv_five_cast] at hK
    have hthree : x = 3 ∨ y = 3 := by
      by_contra hc
      have hcx : x ≠ 3 := fun h => hc (Or.inl h)
      have hcy : y ≠ 3 := fun h => hc (Or.inr h)
      have hx4 : 4 ≤ x := by omega
      have hy4 : 4 ≤ y := by omega
      have hxq : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 4 := inv_le_one_div_of_le _ 4 (by norm_num) hx4
      have hyq : ((y : ℕ) : ℚ)⁻¹ ≤ 1 / 4 := inv_le_one_div_of_le _ 4 (by norm_num) hy4
      norm_num at hxq hyq
      linarith
    rcases hthree with hx | hy
    · subst hx
      rw [inv_three_cast] at hK
      have hy4 : y ≤ 4 := by
        by_contra hge
        have hy5 : 5 ≤ y := by omega
        have hyq : ((y : ℕ) : ℚ)⁻¹ ≤ 1 / 5 := inv_le_one_div_of_le _ 5 (by norm_num) hy5
        norm_num at hyq
        linarith
      interval_cases y
      · exact Or.inr (Or.inl (by rw [hm', hxy]; decide))
      · exact Or.inr (Or.inr (by rw [hm', hxy]; decide))
    · subst hy
      rw [inv_three_cast] at hK
      have hx4 : x ≤ 4 := by
        by_contra hge
        have hx5 : 5 ≤ x := by omega
        have hxq : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 5 := inv_le_one_div_of_le _ 5 (by norm_num) hx5
        norm_num at hxq
        linarith
      interval_cases x
      · exact Or.inr (Or.inl (by rw [hm', hxy]; decide))
      · exact Or.inr (Or.inr (by rw [hm', hxy]; decide))
  · exfalso
    obtain ⟨x, y, z, hxyz⟩ := Multiset.card_eq_three.1 hcm
    have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
        = {4, 5, x, y, z} := by rw [hm, hm', hxyz]; simp only [Multiset.insert_eq_cons]
    have hx3 : 3 ≤ x := mem_face_vector_ge_three r hf v m hm x (by rw [hm', hxyz]; simp)
    have hy3 : 3 ≤ y := mem_face_vector_ge_three r hf v m hm y (by rw [hm', hxyz]; simp)
    have hz3 : 3 ≤ z := mem_face_vector_ge_three r hf v m hm z (by rw [hm', hxyz]; simp)
    have hxq : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hx3
    have hyq : ((y : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hy3
    have hzq : ((z : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hz3
    rw [curv_quint r v 4 5 x y z hmv, inv_four_cast, inv_five_cast] at hK
    norm_num at hxq hyq hzq
    linarith
private theorem sec6_c_nonneg (r : Equiv.Perm G.Dart)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (h5 : 5 ∈ m) (q : ℚ) (hq0 : 0 ≤ q)
    (hsupp : 4 ∉ m → (¬ ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ m = {3, 5, a}) → q = 0)
    (hnotA : ¬ ∃ b, 14 ≤ b ∧ b ≤ 19 ∧ m = {4, 5, b}) :
    0 ≤ (curvature r v - 2 / 209) * q := by
  classical
  rcases eq_or_ne q 0 with hq | hq
  · rw [hq, mul_zero]
  refine mul_nonneg ?_ hq0
  by_cases h4 : 4 ∈ m
  · rcases pent_vertex_classify r hf hpos hdeg3 v m hm h4 h5 with
      ⟨b, hb3, hb19, hbm⟩ | h335 | h3445
    · have hb13 : b ≤ 13 := by
        by_contra hc
        exact hnotA ⟨b, by omega, hb19, hbm⟩
      have hbq : (1 : ℚ) / 13 ≤ ((b : ℕ) : ℚ)⁻¹ := one_div_le_inv_of_le b 13 (by omega) hb13
      have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
          = {4, 5, b} := by rw [hm, hbm]
      rw [curv_triple r v 4 5 b hmv, inv_four_cast, inv_five_cast]
      norm_num at hbq
      linarith
    · have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
          = {3, 3, 4, 5} := by rw [hm, h335]
      rw [curv_quad r v 3 3 4 5 hmv]
      norm_num
    · have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
          = {3, 4, 4, 5} := by rw [hm, h3445]
      rw [curv_quad r v 3 4 4 5 hmv]
      norm_num
  · by_cases hB : ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ m = {3, 5, a}
    · obtain ⟨a, ha14, ha19, ham⟩ := hB
      have haq : (1 : ℚ) / 19 ≤ ((a : ℕ) : ℚ)⁻¹ := one_div_le_inv_of_le a 19 (by omega) ha19
      have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
          = {3, 5, a} := by rw [hm, ham]
      rw [curv_triple r v 3 5 a hmv, inv_three_cast, inv_five_cast]
      norm_num at haq
      linarith
    · exact absurd (hsupp h4 hB) hq
private theorem sec6_c_lower (r : Equiv.Perm G.Dart)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (h5 : 5 ∈ m) (q : ℚ) (hq0 : 0 ≤ q)
    (hsupp : 4 ∉ m → (¬ ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ m = {3, 5, a}) → q = 0)
    (h1718 : m = {4, 5, 17} ∨ m = {4, 5, 18} → q = 1)
    (h19 : m = {4, 5, 19} → q = 3 / 4) :
    -(21 / 4000 : ℚ) ≤ (curvature r v - 2 / 209) * q := by
  classical
  by_cases hA : ∃ b, 14 ≤ b ∧ b ≤ 19 ∧ m = {4, 5, b}
  · obtain ⟨b, hb14, hb19, hbm⟩ := hA
    have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
        = {4, 5, b} := by rw [hm, hbm]
    have hKv : curvature r v = 1 / 4 + 1 / 5 + ((b : ℕ) : ℚ)⁻¹ - 1 / 2 := by
      rw [curv_triple r v 4 5 b hmv, inv_four_cast, inv_five_cast]
    interval_cases b
    · rw [hKv]; push_cast; linarith
    · rw [hKv]; push_cast; linarith
    · rw [hKv]; push_cast; linarith
    · rw [hKv, h1718 (Or.inl hbm)]; norm_num
    · rw [hKv, h1718 (Or.inr hbm)]; norm_num
    · rw [hKv, h19 hbm]; norm_num
  · have := sec6_c_nonneg r hf hpos hdeg3 v m hm h5 q hq0 hsupp hA
    linarith
private theorem sec6_c_B (r : Equiv.Perm G.Dart) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (q : ℚ) (b : ℕ) (hb14 : 14 ≤ b) (hb19 : b ≤ 19) (hbm : m = {3, 5, b})
    (hhalf : m ≠ {4, 5, 17} → m ≠ {4, 5, 18} → m ≠ {4, 5, 19} → m ≠ {3, 4, 4, 5} →
      (4 ∈ m ∨ ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ m = {3, 5, a}) → 1 / 2 ≤ q) :
    (479 / 12540 : ℚ) ≤ (curvature r v - 2 / 209) * q := by
  classical
  have h4m : (4 : ℕ) ∉ m := by
    rw [hbm]
    intro hmem
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
    omega
  have hq2 : (1 : ℚ) / 2 ≤ q :=
    hhalf (ne_of_mem_not_mem m _ 4 h4m (by decide)) (ne_of_mem_not_mem m _ 4 h4m (by decide))
      (ne_of_mem_not_mem m _ 4 h4m (by decide)) (by rw [hbm]; exact triple_ne_quad 3 5 b 3 4 4 5)
      (Or.inr ⟨b, hb14, hb19, hbm⟩)
  have hbq : (1 : ℚ) / 19 ≤ ((b : ℕ) : ℚ)⁻¹ := one_div_le_inv_of_le b 19 (by omega) hb19
  have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
      = {3, 5, b} := by rw [hm, hbm]
  have hKv : curvature r v = 1 / 3 + 1 / 5 + ((b : ℕ) : ℚ)⁻¹ - 1 / 2 := by
    rw [curv_triple r v 3 5 b hmv, inv_three_cast, inv_five_cast]
  norm_num at hbq
  have hK : (479 : ℚ) / 6270 ≤ curvature r v - 2 / 209 := by rw [hKv]; linarith
  calc (479 : ℚ) / 12540 = (479 / 6270) * (1 / 2) := by norm_num
    _ ≤ (curvature r v - 2 / 209) * q :=
        mul_le_mul hK hq2 (by norm_num) (by linarith)
private theorem sec6_c_four (r : Equiv.Perm G.Dart)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (h4 : 4 ∈ m) (h5 : 5 ∈ m) (q : ℚ)
    (hnotA : ¬ ∃ b, 14 ≤ b ∧ b ≤ 19 ∧ m = {4, 5, b}) (hne : m ≠ {3, 4, 4, 5})
    (hhalf : m ≠ {4, 5, 17} → m ≠ {4, 5, 18} → m ≠ {4, 5, 19} → m ≠ {3, 4, 4, 5} →
      (4 ∈ m ∨ ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ m = {3, 5, a}) → 1 / 2 ≤ q) :
    (943 / 108680 : ℚ) ≤ (curvature r v - 2 / 209) * q := by
  classical
  have hq2 : (1 : ℚ) / 2 ≤ q :=
    hhalf (fun h => hnotA ⟨17, by norm_num, by norm_num, h⟩)
      (fun h => hnotA ⟨18, by norm_num, by norm_num, h⟩)
      (fun h => hnotA ⟨19, by norm_num, by norm_num, h⟩) hne (Or.inl h4)
  have hK : (943 : ℚ) / 54340 ≤ curvature r v - 2 / 209 := by
    rcases pent_vertex_classify r hf hpos hdeg3 v m hm h4 h5 with
      ⟨b, hb3, hb19, hbm⟩ | h335 | h3445
    · have hb13 : b ≤ 13 := by
        by_contra hc
        exact hnotA ⟨b, by omega, hb19, hbm⟩
      have hbq : (1 : ℚ) / 13 ≤ ((b : ℕ) : ℚ)⁻¹ := one_div_le_inv_of_le b 13 (by omega) hb13
      have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
          = {4, 5, b} := by rw [hm, hbm]
      rw [curv_triple r v 4 5 b hmv, inv_four_cast, inv_five_cast]
      norm_num at hbq
      linarith
    · have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
          = {3, 3, 4, 5} := by rw [hm, h335]
      rw [curv_quad r v 3 3 4 5 hmv]
      norm_num
    · exact absurd h3445 hne
  calc (943 : ℚ) / 108680 = (943 / 54340) * (1 / 2) := by norm_num
    _ ≤ (curvature r v - 2 / 209) * q :=
        mul_le_mul hK hq2 (by norm_num) (by linarith)
private theorem sec6_c_3445 (r : Equiv.Perm G.Dart) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (q : ℚ) (hbm : m = {3, 4, 4, 5}) (hq1 : q = 1) :
    (149 / 6270 : ℚ) ≤ (curvature r v - 2 / 209) * q := by
  have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
      = {3, 4, 4, 5} := by rw [hm, hbm]
  rw [curv_quad r v 3 4 4 5 hmv, hq1]
  norm_num
private theorem faceSize_mem_vector (r : Equiv.Perm G.Dart) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (e : G.Dart) (he : e.fst = v) : faceSize r e ∈ m := by
  classical
  rw [← hm]
  refine Multiset.mem_map_of_mem _ ?_
  simp [he]
private theorem pent_edge_face_mem (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (g : G.Dart) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
      = m) : faceSize r g.symm ∈ m := by
  have h := faceSize_mem_vector r g.fst m hm (r g) (rotation_preserves_fst r hrot g)
  rwa [faceSize_rotation_eq_symm] at h
private theorem pent_corner_A_prev (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h5 : faceSize r g = 5) (hbig : 14 ≤ faceSize r g.symm)
    (hA : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
      = {4, 5, faceSize r g.symm}) : faceSize r p.symm = 4 := by
  obtain ⟨hvec, _⟩ := pent_corner_big r hrot hf hpos hdeg3 p g hpg h5 hbig
  have h4mem : (4 : ℕ) ∈ ({5, faceSize r g.symm, faceSize r p.symm} : Multiset ℕ) := by
    rw [← hvec, hA]
    simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h4mem
  omega
private theorem pent_corner_mem_edge (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h5 : faceSize r g = 5) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
      = m) (hcard : m.card = 3) (a : ℕ) (ha : a ∈ m) (ha5 : a ≠ 5) :
    faceSize r g.symm = a ∨ faceSize r p.symm = a := by
  have hdeg : Nat.card (G.neighborSet g.fst) = 3 := by
    rw [← face_vector_card r g.fst m hm]; exact hcard
  have hvec := corner_vector_deg3 r hrot p g hpg hdeg
  rw [hm, h5] at hvec
  rw [hvec] at ha
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
  rcases ha with h | h | h
  · exact absurd h ha5
  · exact Or.inl h.symm
  · exact Or.inr h.symm
private theorem pent_exists_pos (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (d : G.Dart) (h5 : faceSize r d = 5)
    (F : Fin n → ℚ) (hnn : ∀ v, 0 ≤ F v)
    (hz : ∀ v, (¬ ∃ e : G.Dart, e.fst = v ∧
        Quot.mk (faceSuccessor r).SameCycle e = Quot.mk (faceSuccessor r).SameCycle d) →
      F v = 0)
    (hne : (∑ᶠ v, F v) ≠ 0) :
    ∃ i, i < 5 ∧ 0 < F ((faceSuccessor r)^[i] d).fst := by
  by_contra hc
  refine hne ?_
  rw [pent_sum_localise r hrot hdeg3 d h5 F hz]
  refine Finset.sum_eq_zero ?_
  intro i hi
  have hnp : ¬ (0 < F ((faceSuccessor r)^[i] d).fst) :=
    fun h => hc ⟨i, Finset.mem_range.1 hi, h⟩
  exact le_antisymm (not_lt.1 hnp) (hnn _)
private theorem triple_swap (x y z : ℕ) : ({x, y, z} : Multiset ℕ) = {y, x, z} := by
  ext a
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  ring
private theorem pent_corner_big_prev (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h5 : faceSize r g = 5)
    (hbig : 14 ≤ faceSize r p.symm) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
        = {5, faceSize r g.symm, faceSize r p.symm}
      ∧ faceSize r g.symm ≤ 4 := by
  classical
  have hb : ((faceSize r p.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 14 :=
    inv_le_one_div_of_le _ 14 (by norm_num) hbig
  have ha3 : (3 : ℕ) ≤ faceSize r g.symm := hf _
  have ha : ((faceSize r g.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 3 :=
    inv_le_one_div_of_le _ 3 (by norm_num) ha3
  rcases corner_cases r hrot p g hpg (hdeg3 _) (deg_le_five r g.fst hf (hpos _)) with
    h3 | ⟨x, h4⟩ | ⟨x, y, h5'⟩
  · rw [h5] at h3
    refine ⟨h3, ?_⟩
    by_contra hge
    have hge5 : (5 : ℕ) ≤ faceSize r g.symm := by omega
    have ha5 : ((faceSize r g.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 5 :=
      inv_le_one_div_of_le _ 5 (by norm_num) hge5
    have hK := hpos g.fst
    rw [curv_triple r g.fst 5 (faceSize r g.symm) (faceSize r p.symm) h3] at hK
    norm_num at hK
    linarith
  · exfalso
    have hx3 : 3 ≤ x := by
      refine mem_face_vector_ge_three r hf g.fst _ h4 x ?_
      simp
    have hxq : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hx3
    have hK := hpos g.fst
    rw [h5] at h4
    rw [curv_quad r g.fst 5 (faceSize r g.symm) x (faceSize r p.symm) h4] at hK
    norm_num at hK
    linarith
  · exfalso
    have hx3 : 3 ≤ x := by
      refine mem_face_vector_ge_three r hf g.fst _ h5' x ?_
      simp
    have hy3 : 3 ≤ y := by
      refine mem_face_vector_ge_three r hf g.fst _ h5' y ?_
      simp
    have hxq : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hx3
    have hyq : ((y : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hy3
    have hK := hpos g.fst
    rw [h5] at h5'
    rw [curv_quint r g.fst 5 (faceSize r g.symm) x y (faceSize r p.symm) h5'] at hK
    norm_num at hK
    linarith
private theorem pent_corner_type_prev (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h5 : faceSize r g = 5)
    (hbig : 14 ≤ faceSize r p.symm) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
        = {3, 5, faceSize r p.symm}
      ∨ (Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
          = {4, 5, faceSize r p.symm} ∧ faceSize r p.symm ≤ 19) := by
  obtain ⟨hvec, hle4⟩ := pent_corner_big_prev r hrot hf hpos hdeg3 p g hpg h5 hbig
  have h3 : (3 : ℕ) ≤ faceSize r g.symm := hf _
  interval_cases hq : (faceSize r g.symm)
  · exact Or.inl (by rw [hvec, triple_swap])
  · refine Or.inr ⟨by rw [hvec, triple_swap], ?_⟩
    by_contra hge
    have hge20 : (20 : ℕ) ≤ faceSize r p.symm := by omega
    have hbq : ((faceSize r p.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 20 :=
      inv_le_one_div_of_le _ 20 (by norm_num) hge20
    have hK := hpos g.fst
    rw [curv_triple r g.fst 5 4 (faceSize r p.symm) hvec] at hK
    norm_num at hK
    linarith
private theorem pent_corner_A_next (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h5 : faceSize r g = 5) (hbig : 14 ≤ faceSize r p.symm)
    (hA : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
      = {4, 5, faceSize r p.symm}) : faceSize r g.symm = 4 := by
  obtain ⟨hvec, _⟩ := pent_corner_big_prev r hrot hf hpos hdeg3 p g hpg h5 hbig
  have h4mem : (4 : ℕ) ∈ ({5, faceSize r g.symm, faceSize r p.symm} : Multiset ℕ) := by
    rw [← hvec, hA]
    simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h4mem
  omega
private theorem pent_corner_two_squares (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h5 : faceSize r g = 5)
    (hout : faceSize r g.symm = 4) (hin : faceSize r p.symm = 4) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val = m) :
    m = {4, 4, 5} ∨ m = {3, 4, 4, 5} := by
  classical
  rcases corner_cases r hrot p g hpg (hdeg3 _) (deg_le_five r g.fst hf (hpos _)) with
    h3 | ⟨x, h4⟩ | ⟨x, y, h5'⟩
  · rw [h5, hout, hin] at h3
    have hmm : m = ({5, 4, 4} : Multiset ℕ) := by rw [← hm]; exact h3
    exact Or.inl (by rw [hmm]; decide)
  · rw [h5, hout, hin] at h4
    have hx3 : 3 ≤ x := by
      refine mem_face_vector_ge_three r hf g.fst _ h4 x ?_
      simp
    have hK := hpos g.fst
    rw [curv_quad r g.fst 5 4 x 4 h4] at hK
    have hx4 : x ≤ 3 := by
      by_contra hc
      have hxq : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 4 :=
        inv_le_one_div_of_le _ 4 (by norm_num) (by omega)
      norm_num at hK
      linarith
    have hxe : x = 3 := by omega
    rw [hxe] at h4
    have hmm : m = ({5, 4, 3, 4} : Multiset ℕ) := by rw [← hm]; exact h4
    exact Or.inr (by rw [hmm]; decide)
  · exfalso
    rw [h5, hout, hin] at h5'
    have hx3 : 3 ≤ x := by
      refine mem_face_vector_ge_three r hf g.fst _ h5' x ?_
      simp
    have hy3 : 3 ≤ y := by
      refine mem_face_vector_ge_three r hf g.fst _ h5' y ?_
      simp
    have hxq : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hx3
    have hyq : ((y : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hy3
    have hK := hpos g.fst
    rw [curv_quint r g.fst 5 4 x y 4 h5'] at hK
    norm_num at hK
    linarith
private theorem sec6_c_two_squares (r : Equiv.Perm G.Dart) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (q : ℚ) (hcase : m = {4, 4, 5} ∨ m = {3, 4, 4, 5})
    (hhalf : m ≠ {4, 5, 17} → m ≠ {4, 5, 18} → m ≠ {4, 5, 19} → m ≠ {3, 4, 4, 5} →
      (4 ∈ m ∨ ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ m = {3, 5, a}) → 1 / 2 ≤ q)
    (hq1 : m = {3, 4, 4, 5} → q = 1) :
    (149 / 6270 : ℚ) ≤ (curvature r v - 2 / 209) * q := by
  rcases hcase with h445 | h3445
  · have hq2 : (1 : ℚ) / 2 ≤ q :=
      hhalf (by rw [h445]; decide) (by rw [h445]; decide) (by rw [h445]; decide)
        (by rw [h445]; exact triple_ne_quad 4 4 5 3 4 4 5) (Or.inl (by rw [h445]; decide))
    have hmv : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
        = {4, 4, 5} := by rw [hm, h445]
    have hK : (199 : ℚ) / 1045 ≤ curvature r v - 2 / 209 := by
      rw [curv_triple r v 4 4 5 hmv, inv_four_cast, inv_five_cast]
      norm_num
    calc (149 : ℚ) / 6270 ≤ (199 / 1045) * (1 / 2) := by norm_num
      _ ≤ (curvature r v - 2 / 209) * q := mul_le_mul hK hq2 (by norm_num) (by linarith)
  · exact sec6_c_3445 r v m hm q h3445 (hq1 h3445)
private theorem pent_corner_notA (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h5 : faceSize r g = 5) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val = m)
    (hout : ¬ (14 ≤ faceSize r g.symm ∧ faceSize r g.symm ≤ 19))
    (hin : ¬ (14 ≤ faceSize r p.symm ∧ faceSize r p.symm ≤ 19)) :
    ¬ ∃ b, 14 ≤ b ∧ b ≤ 19 ∧ m = {4, 5, b} := by
  rintro ⟨b, hb14, hb19, hbm⟩
  have hcard : m.card = 3 := by rw [hbm]; rfl
  have hbmem : b ∈ m := by rw [hbm]; simp
  rcases pent_corner_mem_edge r hrot p g hpg h5 m hm hcard b hbmem (by omega) with h | h
  · exact hout ⟨by omega, by omega⟩
  · exact hin ⟨by omega, by omega⟩
private theorem dart_symm_fst (d : G.Dart) : d.symm.fst = d.snd := rfl
private theorem faceSize_succ_eq (r : Equiv.Perm G.Dart) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) : faceSize r g = faceSize r p := by
  refine (faceSize_eq_of_sameCycle r p g ⟨1, ?_⟩).symm
  simpa using hpg
private theorem quot_of_succ (r : Equiv.Perm G.Dart) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) :
    Quot.mk (faceSuccessor r).SameCycle g = Quot.mk (faceSuccessor r).SameCycle p :=
  (Quot.sound (⟨1, by simpa using hpg⟩ : (faceSuccessor r).SameCycle p g)).symm
private theorem pent_five_mem (r : Equiv.Perm G.Dart) (g : G.Dart) (h5 : faceSize r g = 5)
    (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
      = m) : 5 ∈ m := by
  have h := faceSize_mem_vector r g.fst m hm g rfl
  rwa [h5] at h
private theorem sec6_edge0 (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (σ : Quot (faceSuccessor r).SameCycle) (g0 g1 g2 g3 g4 : G.Dart)
    (hs0 : faceSuccessor r g0 = g1) (hs1 : faceSuccessor r g1 = g2)
    (hs2 : faceSuccessor r g2 = g3) (hs3 : faceSuccessor r g3 = g4)
    (hs4 : faceSuccessor r g4 = g0) (h5 : faceSize r g0 = 5)
    (hsig : Quot.mk (faceSuccessor r).SameCycle g0 = σ)
    (F : Fin n → ℚ) (hnn : ∀ v, 0 ≤ F v)
    (hspec : ∀ v (m : Multiset ℕ),
      Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m →
      (∃ e : G.Dart, e.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle e = σ) →
      (4 ∉ m → (¬ ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ m = {3, 5, a}) → F v = 0) ∧
      (m = {4, 5, 17} ∨ m = {4, 5, 18} → F v = 1) ∧
      (m = {4, 5, 19} → F v = 3 / 4) ∧
      (m = {3, 4, 4, 5} → F v = 0 ∨ F v = 1) ∧
      (m = {3, 4, 4, 5} → (∃ d e : G.Dart, Quot.mk (faceSuccessor r).SameCycle d = σ ∧
          (d.fst = v ∧ e.fst = d.snd ∨ d.snd = v ∧ e.fst = d.fst) ∧
          14 ≤ faceSize r e ∧ faceSize r e ≤ 19) → F v = 1) ∧
      (m ≠ {4, 5, 17} → m ≠ {4, 5, 18} → m ≠ {4, 5, 19} → m ≠ {3, 4, 4, 5} →
        (4 ∈ m ∨ ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ m = {3, 5, a}) → 1 / 2 ≤ F v))
    (hnoB : ∀ v, (∃ e : G.Dart, e.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle e = σ) →
      ¬ ∃ a, 14 ≤ a ∧ a ≤ 19 ∧
        Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
          = {3, 5, a})
    (hb0 : 14 ≤ faceSize r g0.symm) (hb0' : faceSize r g0.symm ≤ 19) :
    (0.002 : ℚ) ≤ (curvature r g0.fst - 2 / 209) * F g0.fst
      + (curvature r g1.fst - 2 / 209) * F g1.fst
      + (curvature r g2.fst - 2 / 209) * F g2.fst
      + (curvature r g3.fst - 2 / 209) * F g3.fst
      + (curvature r g4.fst - 2 / 209) * F g4.fst := by
  have hnum : (0.002 : ℚ) = 1 / 500 := by norm_num
  rw [hnum]
  have hq1 : Quot.mk (faceSuccessor r).SameCycle g1 = σ := by
    rw [← hsig]; exact quot_of_succ r g0 g1 hs0
  have hq2 : Quot.mk (faceSuccessor r).SameCycle g2 = σ := by
    rw [← hq1]; exact quot_of_succ r g1 g2 hs1
  have hq3 : Quot.mk (faceSuccessor r).SameCycle g3 = σ := by
    rw [← hq2]; exact quot_of_succ r g2 g3 hs2
  have hq4 : Quot.mk (faceSuccessor r).SameCycle g4 = σ := by
    rw [← hq3]; exact quot_of_succ r g3 g4 hs3
  have h51 : faceSize r g1 = 5 := by rw [faceSize_succ_eq r g0 g1 hs0]; exact h5
  have h52 : faceSize r g2 = 5 := by rw [faceSize_succ_eq r g1 g2 hs1]; exact h51
  have h53 : faceSize r g3 = 5 := by rw [faceSize_succ_eq r g2 g3 hs2]; exact h52
  have h54 : faceSize r g4 = 5 := by rw [faceSize_succ_eq r g3 g4 hs3]; exact h53
  obtain ⟨hsupp0, h1718_0, h19_0, -, -, hhalf0⟩ := hspec g0.fst _ rfl ⟨g0, rfl, hsig⟩
  obtain ⟨hsupp1, h1718_1, h19_1, -, -, hhalf1⟩ := hspec g1.fst _ rfl ⟨g1, rfl, hq1⟩
  obtain ⟨hsupp2, h1718_2, h19_2, -, hsp2, hhalf2⟩ := hspec g2.fst _ rfl ⟨g2, rfl, hq2⟩
  obtain ⟨hsupp3, h1718_3, h19_3, -, -, hhalf3⟩ := hspec g3.fst _ rfl ⟨g3, rfl, hq3⟩
  obtain ⟨hsupp4, h1718_4, h19_4, -, hsp4, hhalf4⟩ := hspec g4.fst _ rfl ⟨g4, rfl, hq4⟩
  have hlow0 : -(21 / 4000 : ℚ) ≤ (curvature r g0.fst - 2 / 209) * F g0.fst :=
    sec6_c_lower r hf hpos hdeg3 g0.fst _ rfl (pent_five_mem r g0 h5 _ rfl) _ (hnn _)
      hsupp0 h1718_0 h19_0
  have hlow1 : -(21 / 4000 : ℚ) ≤ (curvature r g1.fst - 2 / 209) * F g1.fst :=
    sec6_c_lower r hf hpos hdeg3 g1.fst _ rfl (pent_five_mem r g1 h51 _ rfl) _ (hnn _)
      hsupp1 h1718_1 h19_1
  have hlow2 : -(21 / 4000 : ℚ) ≤ (curvature r g2.fst - 2 / 209) * F g2.fst :=
    sec6_c_lower r hf hpos hdeg3 g2.fst _ rfl (pent_five_mem r g2 h52 _ rfl) _ (hnn _)
      hsupp2 h1718_2 h19_2
  have hlow3 : -(21 / 4000 : ℚ) ≤ (curvature r g3.fst - 2 / 209) * F g3.fst :=
    sec6_c_lower r hf hpos hdeg3 g3.fst _ rfl (pent_five_mem r g3 h53 _ rfl) _ (hnn _)
      hsupp3 h1718_3 h19_3
  have hlow4 : -(21 / 4000 : ℚ) ≤ (curvature r g4.fst - 2 / 209) * F g4.fst :=
    sec6_c_lower r hf hpos hdeg3 g4.fst _ rfl (pent_five_mem r g4 h54 _ rfl) _ (hnn _)
      hsupp4 h1718_4 h19_4
  have hA0 : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g0.fst)).val
      = {4, 5, faceSize r g0.symm} := by
    rcases pent_corner_type r hrot hf hpos hdeg3 g4 g0 hs4 h5 hb0 with hB | ⟨hA, -⟩
    · exact absurd ⟨_, hb0, hb0', hB⟩ (hnoB g0.fst ⟨g0, rfl, hsig⟩)
    · exact hA
  have hsq4 : faceSize r g4.symm = 4 :=
    pent_corner_A_prev r hrot hf hpos hdeg3 g4 g0 hs4 h5 hb0 hA0
  have hA1 : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g1.fst)).val
      = {4, 5, faceSize r g0.symm} := by
    rcases pent_corner_type_prev r hrot hf hpos hdeg3 g0 g1 hs0 h51 hb0 with hB | ⟨hA, -⟩
    · exact absurd ⟨_, hb0, hb0', hB⟩ (hnoB g1.fst ⟨g1, rfl, hq1⟩)
    · exact hA
  have hsq1 : faceSize r g1.symm = 4 :=
    pent_corner_A_next r hrot hf hpos hdeg3 g0 g1 hs0 h51 hb0 hA1
  by_cases hce2 : 14 ≤ faceSize r g2.symm ∧ faceSize r g2.symm ≤ 19
  ·
    have hA3 : Multiset.map (faceSize r)
        (Finset.univ.filter (fun x : G.Dart => x.fst = g3.fst)).val
        = {4, 5, faceSize r g2.symm} := by
      rcases pent_corner_type_prev r hrot hf hpos hdeg3 g2 g3 hs2 h53 hce2.1 with hB | ⟨hA, -⟩
      · exact absurd ⟨_, hce2.1, hce2.2, hB⟩ (hnoB g3.fst ⟨g3, rfl, hq3⟩)
      · exact hA
    have hsq3 : faceSize r g3.symm = 4 :=
      pent_corner_A_next r hrot hf hpos hdeg3 g2 g3 hs2 h53 hce2.1 hA3
    have hcase4 := pent_corner_two_squares r hrot hf hpos hdeg3 g3 g4 hs3 h54 hsq4 hsq3 _ rfl
    have hbig4 : (149 / 6270 : ℚ) ≤ (curvature r g4.fst - 2 / 209) * F g4.fst := by
      refine sec6_c_two_squares r g4.fst _ rfl _ hcase4 hhalf4 (fun hq => hsp4 hq ?_)
      refine ⟨g4, r g0, hq4, Or.inl ⟨rfl, ?_⟩, ?_, ?_⟩
      · rw [rotation_preserves_fst r hrot g0, ← faceSuccessor_fst_eq_snd r hrot g4, hs4]
      · rw [faceSize_rotation_eq_symm]; exact hb0
      · rw [faceSize_rotation_eq_symm]; exact hb0'
    linarith
  by_cases hce3 : 14 ≤ faceSize r g3.symm ∧ faceSize r g3.symm ≤ 19
  ·
    have hA3 : Multiset.map (faceSize r)
        (Finset.univ.filter (fun x : G.Dart => x.fst = g3.fst)).val
        = {4, 5, faceSize r g3.symm} := by
      rcases pent_corner_type r hrot hf hpos hdeg3 g2 g3 hs2 h53 hce3.1 with hB | ⟨hA, -⟩
      · exact absurd ⟨_, hce3.1, hce3.2, hB⟩ (hnoB g3.fst ⟨g3, rfl, hq3⟩)
      · exact hA
    have hsq2 : faceSize r g2.symm = 4 :=
      pent_corner_A_prev r hrot hf hpos hdeg3 g2 g3 hs2 h53 hce3.1 hA3
    have hcase2 := pent_corner_two_squares r hrot hf hpos hdeg3 g1 g2 hs1 h52 hsq2 hsq1 _ rfl
    have hbig2 : (149 / 6270 : ℚ) ≤ (curvature r g2.fst - 2 / 209) * F g2.fst := by
      refine sec6_c_two_squares r g2.fst _ rfl _ hcase2 hhalf2 (fun hq => hsp2 hq ?_)
      refine ⟨g1, g0.symm, hq1, Or.inr ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [← faceSuccessor_fst_eq_snd r hrot g1, hs1]
      · rw [dart_symm_fst, ← faceSuccessor_fst_eq_snd r hrot g0, hs0]
      · exact hb0
      · exact hb0'
    linarith
  ·
    have hnotA3 : ¬ ∃ b, 14 ≤ b ∧ b ≤ 19 ∧ Multiset.map (faceSize r)
        (Finset.univ.filter (fun x : G.Dart => x.fst = g3.fst)).val = {4, 5, b} :=
      pent_corner_notA r hrot g2 g3 hs2 h53 _ rfl hce3 hce2
    have hzero3 : (0 : ℚ) ≤ (curvature r g3.fst - 2 / 209) * F g3.fst :=
      sec6_c_nonneg r hf hpos hdeg3 g3.fst _ rfl (pent_five_mem r g3 h53 _ rfl) _ (hnn _)
        hsupp3 hnotA3
    have hnotA2 : ¬ ∃ b, 14 ≤ b ∧ b ≤ 19 ∧ Multiset.map (faceSize r)
        (Finset.univ.filter (fun x : G.Dart => x.fst = g2.fst)).val = {4, 5, b} :=
      pent_corner_notA r hrot g1 g2 hs1 h52 _ rfl hce2 (by rw [hsq1]; omega)
    have hnotA4 : ¬ ∃ b, 14 ≤ b ∧ b ≤ 19 ∧ Multiset.map (faceSize r)
        (Finset.univ.filter (fun x : G.Dart => x.fst = g4.fst)).val = {4, 5, b} :=
      pent_corner_notA r hrot g3 g4 hs3 h54 _ rfl (by rw [hsq4]; omega) hce3
    have h4mem2 : (4 : ℕ) ∈ Multiset.map (faceSize r)
        (Finset.univ.filter (fun x : G.Dart => x.fst = g2.fst)).val := by
      have h := faceSize_mem_vector r g2.fst _ rfl g1.symm
        (by rw [dart_symm_fst, ← faceSuccessor_fst_eq_snd r hrot g1, hs1])
      rwa [hsq1] at h
    have h4mem4 : (4 : ℕ) ∈ Multiset.map (faceSize r)
        (Finset.univ.filter (fun x : G.Dart => x.fst = g4.fst)).val := by
      have h := pent_edge_face_mem r hrot g4 _ rfl
      rwa [hsq4] at h
    have hc2 : (943 / 108680 : ℚ) ≤ (curvature r g2.fst - 2 / 209) * F g2.fst := by
      by_cases h3445 : Multiset.map (faceSize r)
          (Finset.univ.filter (fun x : G.Dart => x.fst = g2.fst)).val = ({3, 4, 4, 5} : Multiset ℕ)
      · have hval : F g2.fst = 1 := by
          refine hsp2 h3445 ⟨g1, g0.symm, hq1, Or.inr ⟨?_, ?_⟩, hb0, hb0'⟩
          · rw [← faceSuccessor_fst_eq_snd r hrot g1, hs1]
          · rw [dart_symm_fst, ← faceSuccessor_fst_eq_snd r hrot g0, hs0]
        have h := sec6_c_3445 r g2.fst _ rfl _ h3445 hval
        linarith
      · exact sec6_c_four r hf hpos hdeg3 g2.fst _ rfl h4mem2 (pent_five_mem r g2 h52 _ rfl) _
          hnotA2 h3445 hhalf2
    have hc4 : (943 / 108680 : ℚ) ≤ (curvature r g4.fst - 2 / 209) * F g4.fst := by
      by_cases h3445 : Multiset.map (faceSize r)
          (Finset.univ.filter (fun x : G.Dart => x.fst = g4.fst)).val = ({3, 4, 4, 5} : Multiset ℕ)
      · have hval : F g4.fst = 1 := by
          refine hsp4 h3445 ⟨g4, r g0, hq4, Or.inl ⟨rfl, ?_⟩, ?_, ?_⟩
          · rw [rotation_preserves_fst r hrot g0, ← faceSuccessor_fst_eq_snd r hrot g4, hs4]
          · rw [faceSize_rotation_eq_symm]; exact hb0
          · rw [faceSize_rotation_eq_symm]; exact hb0'
        have h := sec6_c_3445 r g4.fst _ rfl _ h3445 hval
        linarith
      · exact sec6_c_four r hf hpos hdeg3 g4.fst _ rfl h4mem4 (pent_five_mem r g4 h54 _ rfl) _
          hnotA4 h3445 hhalf4
    linarith
private theorem sec6_corner_pos (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h5 : faceSize r g = 5)
    (hout : ¬ (14 ≤ faceSize r g.symm ∧ faceSize r g.symm ≤ 19))
    (hin : ¬ (14 ≤ faceSize r p.symm ∧ faceSize r p.symm ≤ 19)) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val = m)
    (q : ℚ) (hqpos : 0 < q) (hnoB : ¬ ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ m = {3, 5, a})
    (hsupp : 4 ∉ m → (¬ ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ m = {3, 5, a}) → q = 0)
    (hor : m = {3, 4, 4, 5} → q = 0 ∨ q = 1)
    (hhalf : m ≠ {4, 5, 17} → m ≠ {4, 5, 18} → m ≠ {4, 5, 19} → m ≠ {3, 4, 4, 5} →
      (4 ∈ m ∨ ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ m = {3, 5, a}) → 1 / 2 ≤ q) :
    (943 / 108680 : ℚ) ≤ (curvature r g.fst - 2 / 209) * q := by
  have hnotA := pent_corner_notA r hrot p g hpg h5 m hm hout hin
  by_cases h3445 : m = ({3, 4, 4, 5} : Multiset ℕ)
  · have hq1 : q = 1 := by
      rcases hor h3445 with h | h
      · rw [h] at hqpos; exact absurd hqpos (lt_irrefl 0)
      · exact h
    have h := sec6_c_3445 r g.fst m hm q h3445 hq1
    linarith
  · have h4 : (4 : ℕ) ∈ m := by
      by_contra h4n
      rw [hsupp h4n hnoB] at hqpos
      exact absurd hqpos (lt_irrefl 0)
    exact sec6_c_four r hf hpos hdeg3 g.fst m hm h4 (pent_five_mem r g h5 m hm) q hnotA h3445 hhalf
private theorem sec6_count (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (σ : Quot (faceSuccessor r).SameCycle) (d : G.Dart)
    (hd : Quot.mk (faceSuccessor r).SameCycle d = σ) (h5 : faceSize r d = 5)
    (F : Fin n → ℚ) (hnn : ∀ v, 0 ≤ F v)
    (hz : ∀ v, (¬ ∃ e : G.Dart, e.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle e = σ) → F v = 0)
    (hspec : ∀ v (m : Multiset ℕ),
      Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m →
      (∃ e : G.Dart, e.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle e = σ) →
      (4 ∉ m → (¬ ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ m = {3, 5, a}) → F v = 0) ∧
      (m = {4, 5, 17} ∨ m = {4, 5, 18} → F v = 1) ∧
      (m = {4, 5, 19} → F v = 3 / 4) ∧
      (m = {3, 4, 4, 5} → F v = 0 ∨ F v = 1) ∧
      (m = {3, 4, 4, 5} → (∃ d e : G.Dart, Quot.mk (faceSuccessor r).SameCycle d = σ ∧
          (d.fst = v ∧ e.fst = d.snd ∨ d.snd = v ∧ e.fst = d.fst) ∧
          14 ≤ faceSize r e ∧ faceSize r e ≤ 19) → F v = 1) ∧
      (m ≠ {4, 5, 17} → m ≠ {4, 5, 18} → m ≠ {4, 5, 19} → m ≠ {3, 4, 4, 5} →
        (4 ∈ m ∨ ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ m = {3, 5, a}) → 1 / 2 ≤ F v))
    (hne : (∑ᶠ v, F v) ≠ 0) :
    (0.002 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * F v := by
  have hnum : (0.002 : ℚ) = 1 / 500 := by norm_num
  rw [hnum]
  have hzF : ∀ v, (¬ ∃ e : G.Dart, e.fst = v ∧
      Quot.mk (faceSuccessor r).SameCycle e = Quot.mk (faceSuccessor r).SameCycle d) → F v = 0 := by
    intro v hv
    refine hz v ?_
    rintro ⟨e, hev, heq⟩
    exact hv ⟨e, hev, by rw [heq, hd]⟩
  have hz' : ∀ v, (¬ ∃ e : G.Dart, e.fst = v ∧
      Quot.mk (faceSuccessor r).SameCycle e = Quot.mk (faceSuccessor r).SameCycle d) →
      (curvature r v - 2 / 209) * F v = 0 := by
    intro v hv
    rw [hzF v hv, mul_zero]
  have hloc : (∑ᶠ v, (curvature r v - 2 / 209) * F v)
      = ∑ i ∈ Finset.range 5, (curvature r ((faceSuccessor r)^[i] d).fst - 2 / 209)
          * F ((faceSuccessor r)^[i] d).fst :=
    pent_sum_localise r hrot hdeg3 d h5 (fun v => (curvature r v - 2 / 209) * F v) hz'
  rw [hloc]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hs0 : faceSuccessor r ((faceSuccessor r)^[0] d) = (faceSuccessor r)^[1] d := rfl
  have hs1 : faceSuccessor r ((faceSuccessor r)^[1] d) = (faceSuccessor r)^[2] d := rfl
  have hs2 : faceSuccessor r ((faceSuccessor r)^[2] d) = (faceSuccessor r)^[3] d := rfl
  have hs3 : faceSuccessor r ((faceSuccessor r)^[3] d) = (faceSuccessor r)^[4] d := rfl
  have hs4 : faceSuccessor r ((faceSuccessor r)^[4] d) = (faceSuccessor r)^[0] d :=
    faceSuccessor_five r d h5
  have h50 : faceSize r ((faceSuccessor r)^[0] d) = 5 := by rw [faceSize_iterate]; exact h5
  have h51 : faceSize r ((faceSuccessor r)^[1] d) = 5 := by rw [faceSize_iterate]; exact h5
  have h52 : faceSize r ((faceSuccessor r)^[2] d) = 5 := by rw [faceSize_iterate]; exact h5
  have h53 : faceSize r ((faceSuccessor r)^[3] d) = 5 := by rw [faceSize_iterate]; exact h5
  have h54 : faceSize r ((faceSuccessor r)^[4] d) = 5 := by rw [faceSize_iterate]; exact h5
  have hq0 : Quot.mk (faceSuccessor r).SameCycle ((faceSuccessor r)^[0] d) = σ :=
    (Quot.sound (sameCycle_iterate r d 0)).symm.trans hd
  have hq1 : Quot.mk (faceSuccessor r).SameCycle ((faceSuccessor r)^[1] d) = σ :=
    (Quot.sound (sameCycle_iterate r d 1)).symm.trans hd
  have hq2 : Quot.mk (faceSuccessor r).SameCycle ((faceSuccessor r)^[2] d) = σ :=
    (Quot.sound (sameCycle_iterate r d 2)).symm.trans hd
  have hq3 : Quot.mk (faceSuccessor r).SameCycle ((faceSuccessor r)^[3] d) = σ :=
    (Quot.sound (sameCycle_iterate r d 3)).symm.trans hd
  have hq4 : Quot.mk (faceSuccessor r).SameCycle ((faceSuccessor r)^[4] d) = σ :=
    (Quot.sound (sameCycle_iterate r d 4)).symm.trans hd
  obtain ⟨hsupp0, h1718_0, h19_0, hor0, -, hhalf0⟩ :=
    hspec ((faceSuccessor r)^[0] d).fst _ rfl ⟨(faceSuccessor r)^[0] d, rfl, hq0⟩
  obtain ⟨hsupp1, h1718_1, h19_1, hor1, -, hhalf1⟩ :=
    hspec ((faceSuccessor r)^[1] d).fst _ rfl ⟨(faceSuccessor r)^[1] d, rfl, hq1⟩
  obtain ⟨hsupp2, h1718_2, h19_2, hor2, -, hhalf2⟩ :=
    hspec ((faceSuccessor r)^[2] d).fst _ rfl ⟨(faceSuccessor r)^[2] d, rfl, hq2⟩
  obtain ⟨hsupp3, h1718_3, h19_3, hor3, -, hhalf3⟩ :=
    hspec ((faceSuccessor r)^[3] d).fst _ rfl ⟨(faceSuccessor r)^[3] d, rfl, hq3⟩
  obtain ⟨hsupp4, h1718_4, h19_4, hor4, -, hhalf4⟩ :=
    hspec ((faceSuccessor r)^[4] d).fst _ rfl ⟨(faceSuccessor r)^[4] d, rfl, hq4⟩
  have hlow0 := sec6_c_lower r hf hpos hdeg3 ((faceSuccessor r)^[0] d).fst _ rfl
    (pent_five_mem r _ h50 _ rfl) _ (hnn _) hsupp0 h1718_0 h19_0
  have hlow1 := sec6_c_lower r hf hpos hdeg3 ((faceSuccessor r)^[1] d).fst _ rfl
    (pent_five_mem r _ h51 _ rfl) _ (hnn _) hsupp1 h1718_1 h19_1
  have hlow2 := sec6_c_lower r hf hpos hdeg3 ((faceSuccessor r)^[2] d).fst _ rfl
    (pent_five_mem r _ h52 _ rfl) _ (hnn _) hsupp2 h1718_2 h19_2
  have hlow3 := sec6_c_lower r hf hpos hdeg3 ((faceSuccessor r)^[3] d).fst _ rfl
    (pent_five_mem r _ h53 _ rfl) _ (hnn _) hsupp3 h1718_3 h19_3
  have hlow4 := sec6_c_lower r hf hpos hdeg3 ((faceSuccessor r)^[4] d).fst _ rfl
    (pent_five_mem r _ h54 _ rfl) _ (hnn _) hsupp4 h1718_4 h19_4
  by_cases hB0 : ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ Multiset.map (faceSize r)
      (Finset.univ.filter (fun x : G.Dart => x.fst = ((faceSuccessor r)^[0] d).fst)).val
        = {3, 5, a}
  · obtain ⟨a, ha14, ha19, ham⟩ := hB0
    have h := sec6_c_B r ((faceSuccessor r)^[0] d).fst _ rfl _ a ha14 ha19 ham hhalf0
    linarith
  by_cases hB1 : ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ Multiset.map (faceSize r)
      (Finset.univ.filter (fun x : G.Dart => x.fst = ((faceSuccessor r)^[1] d).fst)).val
        = {3, 5, a}
  · obtain ⟨a, ha14, ha19, ham⟩ := hB1
    have h := sec6_c_B r ((faceSuccessor r)^[1] d).fst _ rfl _ a ha14 ha19 ham hhalf1
    linarith
  by_cases hB2 : ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ Multiset.map (faceSize r)
      (Finset.univ.filter (fun x : G.Dart => x.fst = ((faceSuccessor r)^[2] d).fst)).val
        = {3, 5, a}
  · obtain ⟨a, ha14, ha19, ham⟩ := hB2
    have h := sec6_c_B r ((faceSuccessor r)^[2] d).fst _ rfl _ a ha14 ha19 ham hhalf2
    linarith
  by_cases hB3 : ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ Multiset.map (faceSize r)
      (Finset.univ.filter (fun x : G.Dart => x.fst = ((faceSuccessor r)^[3] d).fst)).val
        = {3, 5, a}
  · obtain ⟨a, ha14, ha19, ham⟩ := hB3
    have h := sec6_c_B r ((faceSuccessor r)^[3] d).fst _ rfl _ a ha14 ha19 ham hhalf3
    linarith
  by_cases hB4 : ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ Multiset.map (faceSize r)
      (Finset.univ.filter (fun x : G.Dart => x.fst = ((faceSuccessor r)^[4] d).fst)).val
        = {3, 5, a}
  · obtain ⟨a, ha14, ha19, ham⟩ := hB4
    have h := sec6_c_B r ((faceSuccessor r)^[4] d).fst _ rfl _ a ha14 ha19 ham hhalf4
    linarith
  have hnoB : ∀ v, (∃ e : G.Dart, e.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle e = σ) →
      ¬ ∃ a, 14 ≤ a ∧ a ≤ 19 ∧
        Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
          = {3, 5, a} := by
    rintro v ⟨e, hev, heq⟩
    obtain ⟨i, hi, hiv⟩ := (face_incident_iff r d v).1 ⟨e, hev, by rw [heq, hd]⟩
    rw [h5] at hi
    interval_cases i
    · rw [← hiv]; exact hB0
    · rw [← hiv]; exact hB1
    · rw [← hiv]; exact hB2
    · rw [← hiv]; exact hB3
    · rw [← hiv]; exact hB4
  by_cases hc0 : 14 ≤ faceSize r ((faceSuccessor r)^[0] d).symm ∧
      faceSize r ((faceSuccessor r)^[0] d).symm ≤ 19
  · have h := sec6_edge0 r hrot hf hpos hdeg3 σ _ _ _ _ _ hs0 hs1 hs2 hs3 hs4 h50 hq0 F hnn
      hspec hnoB hc0.1 hc0.2
    linarith
  by_cases hc1 : 14 ≤ faceSize r ((faceSuccessor r)^[1] d).symm ∧
      faceSize r ((faceSuccessor r)^[1] d).symm ≤ 19
  · have h := sec6_edge0 r hrot hf hpos hdeg3 σ _ _ _ _ _ hs1 hs2 hs3 hs4 hs0 h51 hq1 F hnn
      hspec hnoB hc1.1 hc1.2
    linarith
  by_cases hc2 : 14 ≤ faceSize r ((faceSuccessor r)^[2] d).symm ∧
      faceSize r ((faceSuccessor r)^[2] d).symm ≤ 19
  · have h := sec6_edge0 r hrot hf hpos hdeg3 σ _ _ _ _ _ hs2 hs3 hs4 hs0 hs1 h52 hq2 F hnn
      hspec hnoB hc2.1 hc2.2
    linarith
  by_cases hc3 : 14 ≤ faceSize r ((faceSuccessor r)^[3] d).symm ∧
      faceSize r ((faceSuccessor r)^[3] d).symm ≤ 19
  · have h := sec6_edge0 r hrot hf hpos hdeg3 σ _ _ _ _ _ hs3 hs4 hs0 hs1 hs2 h53 hq3 F hnn
      hspec hnoB hc3.1 hc3.2
    linarith
  by_cases hc4 : 14 ≤ faceSize r ((faceSuccessor r)^[4] d).symm ∧
      faceSize r ((faceSuccessor r)^[4] d).symm ≤ 19
  · have h := sec6_edge0 r hrot hf hpos hdeg3 σ _ _ _ _ _ hs4 hs0 hs1 hs2 hs3 h54 hq4 F hnn
      hspec hnoB hc4.1 hc4.2
    linarith
  · have hnn0 := sec6_c_nonneg r hf hpos hdeg3 ((faceSuccessor r)^[0] d).fst _ rfl
      (pent_five_mem r _ h50 _ rfl) _ (hnn _) hsupp0
      (pent_corner_notA r hrot _ _ hs4 h50 _ rfl hc0 hc4)
    have hnn1 := sec6_c_nonneg r hf hpos hdeg3 ((faceSuccessor r)^[1] d).fst _ rfl
      (pent_five_mem r _ h51 _ rfl) _ (hnn _) hsupp1
      (pent_corner_notA r hrot _ _ hs0 h51 _ rfl hc1 hc0)
    have hnn2 := sec6_c_nonneg r hf hpos hdeg3 ((faceSuccessor r)^[2] d).fst _ rfl
      (pent_five_mem r _ h52 _ rfl) _ (hnn _) hsupp2
      (pent_corner_notA r hrot _ _ hs1 h52 _ rfl hc2 hc1)
    have hnn3 := sec6_c_nonneg r hf hpos hdeg3 ((faceSuccessor r)^[3] d).fst _ rfl
      (pent_five_mem r _ h53 _ rfl) _ (hnn _) hsupp3
      (pent_corner_notA r hrot _ _ hs2 h53 _ rfl hc3 hc2)
    have hnn4 := sec6_c_nonneg r hf hpos hdeg3 ((faceSuccessor r)^[4] d).fst _ rfl
      (pent_five_mem r _ h54 _ rfl) _ (hnn _) hsupp4
      (pent_corner_notA r hrot _ _ hs3 h54 _ rfl hc4 hc3)
    obtain ⟨i, hi, hposF⟩ := pent_exists_pos r hrot hdeg3 d h5 F hnn hzF hne
    interval_cases i
    · have h := sec6_corner_pos r hrot hf hpos hdeg3 _ _ hs4 h50 hc0 hc4 _ rfl _ hposF hB0
        hsupp0 hor0 hhalf0
      linarith
    · have h := sec6_corner_pos r hrot hf hpos hdeg3 _ _ hs0 h51 hc1 hc0 _ rfl _ hposF hB1
        hsupp1 hor1 hhalf1
      linarith
    · have h := sec6_corner_pos r hrot hf hpos hdeg3 _ _ hs1 h52 hc2 hc1 _ rfl _ hposF hB2
        hsupp2 hor2 hhalf2
      linarith
    · have h := sec6_corner_pos r hrot hf hpos hdeg3 _ _ hs2 h53 hc3 hc2 _ rfl _ hposF hB3
        hsupp3 hor3 hhalf3
      linarith
    · have h := sec6_corner_pos r hrot hf hpos hdeg3 _ _ hs3 h54 hc4 hc3 _ rfl _ hposF hB4
        hsupp4 hor4 hhalf4
      linarith
end Sec6
section Sec9
variable {n : ℕ} {G : SimpleGraph (Fin n)}
private theorem two_large_at_vertex (r : Equiv.Perm G.Dart) (v : Fin n)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : 0 < curvature r v)
    (hdeg3 : 3 ≤ Nat.card (G.neighborSet v))
    (d1 d2 : G.Dart) (hd1 : d1.fst = v) (hd2 : d2.fst = v)
    (hs1 : 12 ≤ faceSize r d1) (hs2 : 12 ≤ faceSize r d2) (hne : d1 ≠ d2) : False := by
  classical
  have hsub : ({d1, d2} : Finset G.Dart) ⊆
      Finset.univ.filter (fun d : G.Dart => d.fst = v) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd2⟩
  have hpair : ∑ d ∈ ({d1, d2} : Finset G.Dart), (faceSize r d : ℚ)⁻¹ ≤ 1 / 6 := by
    rw [Finset.sum_pair hne]
    have b1 : (faceSize r d1 : ℚ)⁻¹ ≤ 1 / (12 : ℕ) :=
      inv_le_one_div_of_le (faceSize r d1) 12 (by norm_num) hs1
    have b2 : (faceSize r d2 : ℚ)⁻¹ ≤ 1 / (12 : ℕ) :=
      inv_le_one_div_of_le (faceSize r d2) 12 (by norm_num) hs2
    norm_num at b1 b2
    linarith
  have hrest : ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v)
        \ ({d1, d2} : Finset G.Dart), (faceSize r d : ℚ)⁻¹
      ≤ (((Finset.univ.filter (fun d : G.Dart => d.fst = v)
        \ ({d1, d2} : Finset G.Dart)).card : ℚ)) * (1 / 3) := by
    calc ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v)
            \ ({d1, d2} : Finset G.Dart), (faceSize r d : ℚ)⁻¹
        ≤ ∑ _d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v)
            \ ({d1, d2} : Finset G.Dart), (1 : ℚ) / 3 := by
          refine Finset.sum_le_sum (fun d _ => ?_)
          have := inv_le_one_div_of_le (faceSize r d) 3 (by norm_num) (hf d)
          norm_num at this
          exact this
      _ = (((Finset.univ.filter (fun d : G.Dart => d.fst = v)
            \ ({d1, d2} : Finset G.Dart)).card : ℚ)) * (1 / 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hsplit : ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v)
        \ ({d1, d2} : Finset G.Dart), (faceSize r d : ℚ)⁻¹
      + ∑ d ∈ ({d1, d2} : Finset G.Dart), (faceSize r d : ℚ)⁻¹
      = ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), (faceSize r d : ℚ)⁻¹ :=
    Finset.sum_sdiff hsub
  have hcard : (Finset.univ.filter (fun d : G.Dart => d.fst = v)
      \ ({d1, d2} : Finset G.Dart)).card + 2
      = Nat.card (G.neighborSet v) := by
    rw [← darts_card_eq_deg (G := G) v, ← Finset.card_pair hne]
    exact Finset.card_sdiff_add_card_eq_card hsub
  have hcardq : (((Finset.univ.filter (fun d : G.Dart => d.fst = v)
      \ ({d1, d2} : Finset G.Dart)).card : ℚ)) + 2
      = (Nat.card (G.neighborSet v) : ℚ) := by exact_mod_cast hcard
  have hk3 : (3 : ℚ) ≤ (Nat.card (G.neighborSet v) : ℚ) := by exact_mod_cast hdeg3
  rw [curvature_eq] at hpos
  linarith
private theorem big_vertices_distinct (r : Equiv.Perm G.Dart)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (d : G.Dart) (N : ℕ) (hN : 12 ≤ N)
    (hNd : faceSize r d = N) :
    ∀ i j, i < N → j < N → i ≠ j →
      ((faceSuccessor r)^[i] d).fst ≠ ((faceSuccessor r)^[j] d).fst := by
  intro i j hi hj hij heq
  have hdne : (faceSuccessor r)^[i] d ≠ (faceSuccessor r)^[j] d := by
    intro hde
    have hmod : i ≡ j [MOD faceSize r d] := (iterate_eq_iterate_iff_modEq r d i j).1 hde
    rw [hNd] at hmod
    unfold Nat.ModEq at hmod
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
    exact hij hmod
  refine two_large_at_vertex r (((faceSuccessor r)^[i] d).fst) hf
    (hpos _) (hdeg3 _) ((faceSuccessor r)^[i] d) ((faceSuccessor r)^[j] d) rfl heq.symm
    ?_ ?_ hdne
  · rw [faceSize_iterate, hNd]; exact hN
  · rw [faceSize_iterate, hNd]; exact hN
private theorem big_sum_localise (r : Equiv.Perm G.Dart)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (d : G.Dart) (N : ℕ) (hN : 12 ≤ N)
    (hNd : faceSize r d = N) (F : Fin n → ℚ)
    (hz : ∀ v, (¬ ∃ e : G.Dart, e.fst = v ∧
        Quot.mk (faceSuccessor r).SameCycle e = Quot.mk (faceSuccessor r).SameCycle d) →
      F v = 0) :
    (∑ᶠ v, F v) = ∑ i ∈ Finset.range N, F ((faceSuccessor r)^[i] d).fst := by
  classical
  have hinj : ∀ x ∈ Finset.range N, ∀ y ∈ Finset.range N,
      ((faceSuccessor r)^[x] d).fst = ((faceSuccessor r)^[y] d).fst → x = y := by
    intro x hx y hy hxy
    by_contra hne
    exact big_vertices_distinct r hf hpos hdeg3 d N hN hNd x y (Finset.mem_range.1 hx)
      (Finset.mem_range.1 hy) hne hxy
  have himg : ∑ v ∈ (Finset.range N).image (fun i => ((faceSuccessor r)^[i] d).fst), F v
      = ∑ i ∈ Finset.range N, F ((faceSuccessor r)^[i] d).fst := Finset.sum_image hinj
  rw [finsum_eq_sum_of_fintype, ← himg]
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro x _ hx
  refine hz x ?_
  rintro ⟨e, hev, hq⟩
  obtain ⟨i, hi, hiv⟩ := (face_incident_iff r d x).1 ⟨e, hev, hq⟩
  rw [hNd] at hi
  exact hx (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, hiv⟩)
private theorem faceSuccessor_thirteen (r : Equiv.Perm G.Dart) (d : G.Dart)
    (h13 : faceSize r d = 13) : (faceSuccessor r)^[13] d = d := by
  rw [← h13]; exact dσ_returns_after_faceSize r d
private theorem mset_rot3 (x y : ℕ) : ({13, x, y} : Multiset ℕ) = {x, y, 13} := by
  ext a
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  ring
private theorem mset_swap3 (x y z : ℕ) : ({x, y, z} : Multiset ℕ) = {y, x, z} := by
  ext a
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  ring
private theorem mset_rot4 : ({13, 3, 3, 3} : Multiset ℕ) = {3, 3, 3, 13} := by
  ext a
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  ring
private theorem sec9_f1 (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h13 : faceSize r g = 13) :
    faceSize r p.symm ≤ 4 ∨ faceSize r g.symm ≤ 4 := by
  classical
  by_cases ha : faceSize r p.symm ≤ 4
  · exact Or.inl ha
  by_cases hb : faceSize r g.symm ≤ 4
  · exact Or.inr hb
  exfalso
  have ha5 : (5 : ℕ) ≤ faceSize r p.symm := by omega
  have hb5 : (5 : ℕ) ≤ faceSize r g.symm := by omega
  have haq : ((faceSize r p.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 5 :=
    inv_le_one_div_of_le _ 5 (by norm_num) ha5
  have hbq : ((faceSize r g.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 5 :=
    inv_le_one_div_of_le _ 5 (by norm_num) hb5
  rcases corner_cases r hrot p g hpg (hdeg3 _) (deg_le_five r g.fst hf (hpos _)) with
    h3 | ⟨x, h4⟩ | ⟨x, y, h5'⟩
  · have hK := hpos g.fst
    rw [h13] at h3
    rw [curv_triple r g.fst 13 (faceSize r g.symm) (faceSize r p.symm) h3] at hK
    norm_num at hK
    linarith
  · have hx3 : 3 ≤ x := by
      refine mem_face_vector_ge_three r hf g.fst _ h4 x ?_
      simp
    have hxq : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hx3
    have hK := hpos g.fst
    rw [h13] at h4
    rw [curv_quad r g.fst 13 (faceSize r g.symm) x (faceSize r p.symm) h4] at hK
    norm_num at hK
    linarith
  · have hx3 : 3 ≤ x := by
      refine mem_face_vector_ge_three r hf g.fst _ h5' x ?_
      simp
    have hy3 : 3 ≤ y := by
      refine mem_face_vector_ge_three r hf g.fst _ h5' y ?_
      simp
    have hxq : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hx3
    have hyq : ((y : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hy3
    have hK := hpos g.fst
    rw [h13] at h5'
    rw [curv_quint r g.fst 13 (faceSize r g.symm) x y (faceSize r p.symm) h5'] at hK
    norm_num at hK
    linarith
private theorem sec9_deg3_of_one_big (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h13 : faceSize r g = 13)
    (hbig : 5 ≤ faceSize r g.symm ∨ 5 ≤ faceSize r p.symm) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
      = {13, faceSize r g.symm, faceSize r p.symm} := by
  classical
  have hbq : ((faceSize r g.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 3 :=
    inv_le_one_div_of_le _ 3 (by norm_num) (hf _)
  have haq : ((faceSize r p.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 3 :=
    inv_le_one_div_of_le _ 3 (by norm_num) (hf _)
  have hpairq : ((faceSize r g.symm : ℕ) : ℚ)⁻¹ + ((faceSize r p.symm : ℕ) : ℚ)⁻¹
      ≤ 1 / 5 + 1 / 3 := by
    rcases hbig with h | h
    · have hq : ((faceSize r g.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 5 :=
        inv_le_one_div_of_le _ 5 (by norm_num) h
      linarith
    · have hq : ((faceSize r p.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 5 :=
        inv_le_one_div_of_le _ 5 (by norm_num) h
      linarith
  rcases corner_cases r hrot p g hpg (hdeg3 _) (deg_le_five r g.fst hf (hpos _)) with
    h3 | ⟨x, h4⟩ | ⟨x, y, h5'⟩
  · rw [h13] at h3; exact h3
  · exfalso
    have hx3 : 3 ≤ x := by
      refine mem_face_vector_ge_three r hf g.fst _ h4 x ?_
      simp
    have hxq : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hx3
    have hK := hpos g.fst
    rw [h13] at h4
    rw [curv_quad r g.fst 13 (faceSize r g.symm) x (faceSize r p.symm) h4] at hK
    norm_num at hK
    linarith
  · exfalso
    have hx3 : 3 ≤ x := by
      refine mem_face_vector_ge_three r hf g.fst _ h5' x ?_
      simp
    have hy3 : 3 ≤ y := by
      refine mem_face_vector_ge_three r hf g.fst _ h5' y ?_
      simp
    have hxq : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hx3
    have hyq : ((y : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hy3
    have hK := hpos g.fst
    rw [h13] at h5'
    rw [curv_quint r g.fst 13 (faceSize r g.symm) x y (faceSize r p.symm) h5'] at hK
    norm_num at hK
    linarith
private theorem sec9_both_small (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h13 : faceSize r g = 13)
    (ha : faceSize r p.symm ≤ 4) (hb : faceSize r g.symm ≤ 4) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
        = {3, 3, 13}
      ∨ Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
        = {3, 4, 13}
      ∨ Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
        = {4, 4, 13}
      ∨ Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
        = {3, 3, 3, 13} := by
  classical
  have ha3 : (3 : ℕ) ≤ faceSize r p.symm := hf _
  have hb3 : (3 : ℕ) ≤ faceSize r g.symm := hf _
  have haq : ((faceSize r p.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 3 :=
    inv_le_one_div_of_le _ 3 (by norm_num) ha3
  have hbq : ((faceSize r g.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 3 :=
    inv_le_one_div_of_le _ 3 (by norm_num) hb3
  rcases corner_cases r hrot p g hpg (hdeg3 _) (deg_le_five r g.fst hf (hpos _)) with
    h3 | ⟨x, h4⟩ | ⟨x, y, h5'⟩
  · rw [h13] at h3
    rcases (show faceSize r g.symm = 3 ∨ faceSize r g.symm = 4 by omega) with hbv | hbv <;>
      rcases (show faceSize r p.symm = 3 ∨ faceSize r p.symm = 4 by omega) with hav | hav <;>
        rw [hbv, hav, mset_rot3] at h3
    · exact Or.inl h3
    · exact Or.inr (Or.inl h3)
    · rw [mset_swap3] at h3
      exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr (Or.inl h3))
  · refine Or.inr (Or.inr (Or.inr ?_))
    have hx3 : 3 ≤ x := by
      refine mem_face_vector_ge_three r hf g.fst _ h4 x ?_
      simp
    have hxq : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hx3
    have hK := hpos g.fst
    rw [h13] at h4
    rw [curv_quad r g.fst 13 (faceSize r g.symm) x (faceSize r p.symm) h4] at hK
    norm_num at hK
    have hbe : faceSize r g.symm = 3 := by
      by_contra hne
      have h4' : (4 : ℕ) ≤ faceSize r g.symm := by omega
      have hq : ((faceSize r g.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 4 :=
        inv_le_one_div_of_le _ 4 (by norm_num) h4'
      linarith
    have hae : faceSize r p.symm = 3 := by
      by_contra hne
      have h4' : (4 : ℕ) ≤ faceSize r p.symm := by omega
      have hq : ((faceSize r p.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 4 :=
        inv_le_one_div_of_le _ 4 (by norm_num) h4'
      linarith
    have hxe : x = 3 := by
      by_contra hne
      have h4' : (4 : ℕ) ≤ x := by omega
      have hq : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 4 := inv_le_one_div_of_le _ 4 (by norm_num) h4'
      linarith
    rw [hbe, hxe, hae, mset_rot4] at h4
    exact h4
  · exfalso
    have hx3 : 3 ≤ x := by
      refine mem_face_vector_ge_three r hf g.fst _ h5' x ?_
      simp
    have hy3 : 3 ≤ y := by
      refine mem_face_vector_ge_three r hf g.fst _ h5' y ?_
      simp
    have hxq : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hx3
    have hyq : ((y : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hy3
    have hK := hpos g.fst
    rw [h13] at h5'
    rw [curv_quint r g.fst 13 (faceSize r g.symm) x y (faceSize r p.symm) h5'] at hK
    norm_num at hK
    linarith
private theorem sec9_eleven (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h13 : faceSize r g = 13)
    (h11 : faceSize r g.symm = 11 ∨ faceSize r p.symm = 11) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
      = {3, 11, 13} := by
  classical
  have hbig : 5 ≤ faceSize r g.symm ∨ 5 ≤ faceSize r p.symm := by
    rcases h11 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hvec := sec9_deg3_of_one_big r hrot hf hpos hdeg3 p g hpg h13 hbig
  have hK := hpos g.fst
  rw [curv_triple r g.fst 13 (faceSize r g.symm) (faceSize r p.symm) hvec] at hK
  rcases h11 with h | h
  · rw [h] at hK hvec
    norm_num at hK
    have hae : faceSize r p.symm = 3 := by
      by_contra hne
      have h4' : (4 : ℕ) ≤ faceSize r p.symm := by
        have := hf p.symm
        omega
      have hq : ((faceSize r p.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 4 :=
        inv_le_one_div_of_le _ 4 (by norm_num) h4'
      linarith
    rw [hae, mset_rot3, mset_swap3] at hvec
    exact hvec
  · rw [h] at hK hvec
    norm_num at hK
    have hbe : faceSize r g.symm = 3 := by
      by_contra hne
      have h4' : (4 : ℕ) ≤ faceSize r g.symm := by
        have := hf g.symm
        omega
      have hq : ((faceSize r g.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 4 :=
        inv_le_one_div_of_le _ 4 (by norm_num) h4'
      linarith
    rw [hbe, mset_rot3] at hvec
    exact hvec
private theorem sec9_mid (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h13 : faceSize r g = 13)
    (hbig : 5 ≤ faceSize r g.symm ∨ 5 ≤ faceSize r p.symm) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
        = {13, faceSize r g.symm, faceSize r p.symm}
      ∧ faceSize r g.symm ≤ 11 ∧ faceSize r p.symm ≤ 11 := by
  classical
  have hvec := sec9_deg3_of_one_big r hrot hf hpos hdeg3 p g hpg h13 hbig
  have haq : ((faceSize r p.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 3 :=
    inv_le_one_div_of_le _ 3 (by norm_num) (hf _)
  have hbq : ((faceSize r g.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 3 :=
    inv_le_one_div_of_le _ 3 (by norm_num) (hf _)
  have hK := hpos g.fst
  rw [curv_triple r g.fst 13 (faceSize r g.symm) (faceSize r p.symm) hvec] at hK
  norm_num at hK
  refine ⟨hvec, ?_, ?_⟩
  · by_contra hcon
    have h12 : (12 : ℕ) ≤ faceSize r g.symm := by omega
    have hq : ((faceSize r g.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 12 :=
      inv_le_one_div_of_le _ 12 (by norm_num) h12
    linarith
  · by_contra hcon
    have h12 : (12 : ℕ) ≤ faceSize r p.symm := by omega
    have hq : ((faceSize r p.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 12 :=
      inv_le_one_div_of_le _ 12 (by norm_num) h12
    linarith
private theorem sec9_vertex_class (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h13 : faceSize r g = 13) :
    (faceSize r p.symm ≤ 4 ∧ faceSize r g.symm ≤ 4 ∧
        (Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
            = {3, 3, 13}
          ∨ Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
            = {3, 4, 13}
          ∨ Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
            = {4, 4, 13}
          ∨ Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
            = {3, 3, 3, 13}))
      ∨ ((faceSize r g.symm = 11 ∨ faceSize r p.symm = 11) ∧
          Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
            = {3, 11, 13})
      ∨ (Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
            ≠ {3, 3, 13}
          ∧ Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
            ≠ {3, 4, 13}
          ∧ Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
            ≠ {4, 4, 13}
          ∧ Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
            ≠ {3, 3, 3, 13}
          ∧ Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
            ≠ {3, 11, 13}) := by
  classical
  by_cases hb : faceSize r g.symm ≤ 4
  · by_cases ha : faceSize r p.symm ≤ 4
    · exact Or.inl ⟨ha, hb, sec9_both_small r hrot hf hpos hdeg3 p g hpg h13 ha hb⟩
    ·
      have hbig : 5 ≤ faceSize r g.symm ∨ 5 ≤ faceSize r p.symm := Or.inr (by omega)
      by_cases h11 : faceSize r p.symm = 11
      · exact Or.inr (Or.inl ⟨Or.inr h11, sec9_eleven r hrot hf hpos hdeg3 p g hpg h13
          (Or.inr h11)⟩)
      · obtain ⟨hvec, _, hle⟩ := sec9_mid r hrot hf hpos hdeg3 p g hpg h13 hbig
        refine Or.inr (Or.inr ?_)
        have hmem : faceSize r p.symm ∈ Multiset.map (faceSize r)
            (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val := by
          rw [hvec]; simp
        have hrange : 5 ≤ faceSize r p.symm ∧ faceSize r p.symm ≤ 10 := by omega
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
          · intro heq
            rw [heq] at hmem
            simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
            omega
  ·
    have hbig : 5 ≤ faceSize r g.symm ∨ 5 ≤ faceSize r p.symm := Or.inl (by omega)
    by_cases h11 : faceSize r g.symm = 11
    · exact Or.inr (Or.inl ⟨Or.inl h11, sec9_eleven r hrot hf hpos hdeg3 p g hpg h13
        (Or.inl h11)⟩)
    · obtain ⟨hvec, hle, _⟩ := sec9_mid r hrot hf hpos hdeg3 p g hpg h13 hbig
      refine Or.inr (Or.inr ?_)
      have hmem : faceSize r g.symm ∈ Multiset.map (faceSize r)
          (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val := by
        rw [hvec]; simp
      have hrange : 5 ≤ faceSize r g.symm ∧ faceSize r g.symm ≤ 10 := by omega
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        · intro heq
          rw [heq] at hmem
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
          omega
private theorem sec9_charge_small (r : Equiv.Perm G.Dart) (v : Fin n) (q : ℚ)
    (h : (Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
            = {3, 3, 13} ∧ q = 1)
      ∨ (Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
            = {3, 4, 13} ∧ q = 1 / 2)
      ∨ (Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
            = {4, 4, 13} ∧ q = 1)
      ∨ (Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
            = {3, 3, 3, 13} ∧ q = 1)) :
    (6735 : ℚ) / 100000 ≤ (curvature r v - 2 / 209) * q := by
  classical
  rcases h with ⟨hm, hq⟩ | ⟨hm, hq⟩ | ⟨hm, hq⟩ | ⟨hm, hq⟩
  · rw [curv_triple r v 3 3 13 hm, hq]; norm_num
  · rw [curv_triple r v 3 4 13 hm, hq]; norm_num
  · rw [curv_triple r v 4 4 13 hm, hq]; norm_num
  · rw [curv_quad r v 3 3 3 13 hm, hq]; norm_num
private theorem sec9_charge_eleven (r : Equiv.Perm G.Dart) (v : Fin n) (q : ℚ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
      = {3, 11, 13}) (hq : q = 4 / 7 ∨ q = 6 / 7) :
    -(721 : ℚ) / 100000 ≤ (curvature r v - 2 / 209) * q := by
  classical
  rw [curv_triple r v 3 11 13 hm]
  rcases hq with hq | hq <;> rw [hq] <;> norm_num
private theorem sec9_charge_beta (r : Equiv.Perm G.Dart) (v : Fin n) (q : ℚ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val
      = {3, 11, 13}) (hq : q = 4 / 7) :
    -(481 : ℚ) / 100000 ≤ (curvature r v - 2 / 209) * q := by
  classical
  rw [curv_triple r v 3 11 13 hm, hq]; norm_num
private theorem sec9_charge (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (φ : Fin n → Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (σ : Quot (faceSuccessor r).SameCycle) (Bv : Fin n → Prop)
    (hspec : ∀ v (m : Multiset ℕ),
      Multiset.map (faceSize r) (Finset.univ.filter fun d : G.Dart => d.fst = v).val = m →
      (∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
      (m = {3, 3, 13} → φ v (Sum.inl σ) = 1) ∧
      (m = {3, 4, 13} → φ v (Sum.inl σ) = 1 / 2) ∧
      (m = {4, 4, 13} → φ v (Sum.inl σ) = 1) ∧
      (m = {3, 3, 3, 13} → φ v (Sum.inl σ) = 1) ∧
      (m = {3, 11, 13} → (Bv v → φ v (Sum.inl σ) = 4 / 7) ∧
        (¬ Bv v → φ v (Sum.inl σ) = 6 / 7)) ∧
      (m ≠ {3, 3, 13} → m ≠ {3, 4, 13} → m ≠ {4, 4, 13} → m ≠ {3, 3, 3, 13} →
        m ≠ {3, 11, 13} → φ v (Sum.inl σ) = 0))
    (p g : G.Dart) (hpg : faceSuccessor r p = g) (h13 : faceSize r g = 13)
    (hqs : Quot.mk (faceSuccessor r).SameCycle g = σ) :
    (faceSize r p.symm ≤ 4 → faceSize r g.symm ≤ 4 →
        (6735 : ℚ) / 100000 ≤ (curvature r g.fst - 2 / 209) * φ g.fst (Sum.inl σ))
      ∧ ((faceSize r g.symm = 11 ∨ faceSize r p.symm = 11) →
          -(721 : ℚ) / 100000 ≤ (curvature r g.fst - 2 / 209) * φ g.fst (Sum.inl σ)
            ∧ (Bv g.fst →
              -(481 : ℚ) / 100000 ≤ (curvature r g.fst - 2 / 209) * φ g.fst (Sum.inl σ)))
      ∧ (faceSize r g.symm ≠ 11 → faceSize r p.symm ≠ 11 →
          (4 < faceSize r g.symm ∨ 4 < faceSize r p.symm) →
          (curvature r g.fst - 2 / 209) * φ g.fst (Sum.inl σ) = 0) := by
  classical
  have hinc : ∃ d : G.Dart, d.fst = g.fst ∧ Quot.mk (faceSuccessor r).SameCycle d = σ :=
    ⟨g, rfl, hqs⟩
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hspec g.fst _ rfl hinc
  refine ⟨?_, ?_, ?_⟩
  · intro ha hb
    rcases sec9_both_small r hrot hf hpos hdeg3 p g hpg h13 ha hb with hm | hm | hm | hm
    · exact sec9_charge_small r g.fst _ (Or.inl ⟨hm, c1 hm⟩)
    · exact sec9_charge_small r g.fst _ (Or.inr (Or.inl ⟨hm, c2 hm⟩))
    · exact sec9_charge_small r g.fst _ (Or.inr (Or.inr (Or.inl ⟨hm, c3 hm⟩)))
    · exact sec9_charge_small r g.fst _ (Or.inr (Or.inr (Or.inr ⟨hm, c4 hm⟩)))
  · intro h11
    have hm := sec9_eleven r hrot hf hpos hdeg3 p g hpg h13 h11
    obtain ⟨cb, ca⟩ := c5 hm
    refine ⟨?_, fun hB => sec9_charge_beta r g.fst _ hm (cb hB)⟩
    by_cases hB : Bv g.fst
    · exact sec9_charge_eleven r g.fst _ hm (Or.inl (cb hB))
    · exact sec9_charge_eleven r g.fst _ hm (Or.inr (ca hB))
  · intro h11g h11p hbig
    rcases sec9_vertex_class r hrot hf hpos hdeg3 p g hpg h13 with
      ⟨ha, hb, _⟩ | ⟨h11, _⟩ | ⟨n1, n2, n3, n4, n5⟩
    · exfalso; rcases hbig with h | h <;> omega
    · exfalso; rcases h11 with h | h <;> omega
    · rw [c6 n1 n2 n3 n4 n5]; ring
private theorem sec9_blue (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (pp p g nx nn : G.Dart)
    (hpp : faceSuccessor r pp = p) (hpg : faceSuccessor r p = g)
    (hgn : faceSuccessor r g = nx) (hnn : faceSuccessor r nx = nn)
    (h13 : faceSize r g = 13) (hL : faceSize r g.symm = 11)
    (hLm : faceSize r pp.symm = 11) (hLp : faceSize r nn.symm = 11) :
    ∀ w : Fin n, (w = g.snd ∨ w = g.fst) → ∃ t : G.Dart, t.fst = w ∧ faceSize r t = 3 ∧
      faceSize r (faceSuccessor r t).symm = 11 := by
  classical
  have hsize : ∀ d e : G.Dart, faceSuccessor r d = e → faceSize r e = 13 → faceSize r d = 13 := by
    intro d e hde hd13
    have h := faceSize_iterate r d 1
    rw [Function.iterate_one, hde] at h
    exact h.symm.trans hd13
  have hp13 : faceSize r p = 13 := hsize p g hpg h13
  have hnx13 : faceSize r nx = 13 := by
    have h := faceSize_iterate r g 1
    rw [Function.iterate_one, hgn] at h
    exact h.trans h13
  have hnn13 : faceSize r nn = 13 := by
    have h := faceSize_iterate r nx 1
    rw [Function.iterate_one, hnn] at h
    exact h.trans hnx13
  have hvec0 := sec9_deg3_of_one_big r hrot hf hpos hdeg3 p g hpg h13 (Or.inl (by omega))
  have ha3 : faceSize r p.symm = 3 := by
    have hK := hpos g.fst
    rw [curv_triple r g.fst 13 (faceSize r g.symm) (faceSize r p.symm) hvec0, hL] at hK
    norm_num at hK
    by_contra hne
    have h4' : (4 : ℕ) ≤ faceSize r p.symm := by have := hf p.symm; omega
    have hq : ((faceSize r p.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 4 :=
      inv_le_one_div_of_le _ 4 (by norm_num) h4'
    linarith
  have hvec1 := sec9_deg3_of_one_big r hrot hf hpos hdeg3 g nx hgn hnx13 (Or.inr (by omega))
  have hb3 : faceSize r nx.symm = 3 := by
    have hK := hpos nx.fst
    rw [curv_triple r nx.fst 13 (faceSize r nx.symm) (faceSize r g.symm) hvec1, hL] at hK
    norm_num at hK
    by_contra hne
    have h4' : (4 : ℕ) ≤ faceSize r nx.symm := by have := hf nx.symm; omega
    have hq : ((faceSize r nx.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 4 :=
      inv_le_one_div_of_le _ 4 (by norm_num) h4'
    linarith
  have hvecm := sec9_deg3_of_one_big r hrot hf hpos hdeg3 pp p hpp hp13 (Or.inr (by omega))
  have hdegp : Nat.card (G.neighborSet p.fst) = 3 := by
    have h := face_vector_card r p.fst _ hvecm
    simpa using h.symm
  have hvecp := sec9_deg3_of_one_big r hrot hf hpos hdeg3 nx nn hnn hnn13 (Or.inl (by omega))
  have hdegn : Nat.card (G.neighborSet nn.fst) = 3 := by
    have h := face_vector_card r nn.fst _ hvecp
    simpa using h.symm
  have hprev : r (r p) = pp.symm := by
    have h3 : r (r (r p)) = p := by
      have h := rotation_iterate_deg r hrot p
      rw [hdegp] at h
      exact h
    apply r.injective
    rw [show r pp.symm = p from hpp]
    exact h3
  have hnext : r (r nn) = nx.symm := by
    have h3 : r (r (r nn)) = nn := by
      have h := rotation_iterate_deg r hrot nn
      rw [hdegn] at h
      exact h
    apply r.injective
    rw [show r nx.symm = nn from hnn]
    exact h3
  intro w hw
  rcases hw with rfl | rfl
  ·
    refine ⟨r nx, ?_, ?_, ?_⟩
    · rw [rotation_preserves_fst r hrot nx]
      have h := faceSuccessor_fst_eq_snd r hrot g
      rw [hgn] at h
      exact h
    · rw [faceSize_rotation_eq_symm r nx]; exact hb3
    · have hstep1 : faceSuccessor r nx.symm = r nx := by
        show r (nx.symm.symm) = r nx
        rw [SimpleGraph.Dart.symm_symm]
      have hclose : (faceSuccessor r)^[3] nx.symm = nx.symm := by
        rw [← hb3]; exact dσ_returns_after_faceSize r nx.symm
      have hX : faceSuccessor r (faceSuccessor r (r nx)) = nx.symm := by
        rw [← hstep1]; exact hclose
      have hY : faceSuccessor r ((r nn).symm) = nx.symm := by
        show r (((r nn).symm).symm) = nx.symm
        rw [SimpleGraph.Dart.symm_symm]; exact hnext
      have heq : faceSuccessor r (r nx) = (r nn).symm :=
        (faceSuccessor r).injective (hX.trans hY.symm)
      rw [heq, SimpleGraph.Dart.symm_symm, faceSize_rotation_eq_symm r nn]
      exact hLp
  ·
    refine ⟨p.symm, ?_, ha3, ?_⟩
    · have h := faceSuccessor_fst_eq_snd r hrot p
      rw [hpg] at h
      exact h.symm
    · have he : faceSuccessor r (p.symm) = r p := by
        show r (p.symm.symm) = r p
        rw [SimpleGraph.Dart.symm_symm]
      rw [he, ← faceSize_rotation_eq_symm r (r p), hprev]
      exact hLm
private theorem fin13_sub_add (k : Fin 13) : k - 1 + 1 = k := by revert k; decide
private theorem fin13_sub2_add (k : Fin 13) : k - 2 + 1 = k - 1 := by revert k; decide
private theorem fin13_add_add (k : Fin 13) : k + 1 + 1 = k + 2 := by revert k; decide
set_option maxRecDepth 40000 in
private theorem b0 : ∀ S : Finset (Fin 13), (∀ i : Fin 13, i ∈ S → i + 1 ∉ S) → S.card ≤ 6 := by
  decide +kernel
set_option maxRecDepth 40000 in
private theorem b1 : ∀ S : Finset (Fin 13), (∀ i : Fin 13, i ∈ S → i + 1 ∉ S) → S.card = 6 →
    4 ≤ (S.filter (fun i => i - 2 ∈ S ∧ i + 2 ∈ S)).card := by decide +kernel
set_option maxRecDepth 40000 in
private theorem b2 : ∀ S : Finset (Fin 13), (∀ i : Fin 13, i ∈ S → i + 1 ∉ S) → S.card = 6 →
    ∀ m : Fin 13, 1 ≤ ((S.erase m).filter
      (fun i => i - 2 ∈ S.erase m ∧ i + 2 ∈ S.erase m)).card := by decide +kernel
private theorem sec9_sum_bound (s : Fin 13 → ℕ) (F : Fin 13 → ℚ) (Bl : Fin 13 → Prop)
    (hF1 : ∀ i : Fin 13, s i ≤ 4 ∨ s (i + 1) ≤ 4)
    (hsmall : ∀ k : Fin 13, s (k - 1) ≤ 4 → s k ≤ 4 → (6735 : ℚ) / 100000 ≤ F k)
    (h11 : ∀ k : Fin 13, (s (k - 1) = 11 ∨ s k = 11) →
      -(721 : ℚ) / 100000 ≤ F k ∧ (Bl k → -(481 : ℚ) / 100000 ≤ F k))
    (hzero : ∀ k : Fin 13, s (k - 1) ≠ 11 → s k ≠ 11 → (4 < s (k - 1) ∨ 4 < s k) → F k = 0)
    (hblue : ∀ j : Fin 13, s (j - 2) = 11 → s j = 11 → s (j + 2) = 11 → Bl j ∧ Bl (j + 1)) :
    (3 : ℚ) / 100000 ≤ ∑ k : Fin 13, F k := by
  have hinj : Function.Injective (fun j : Fin 13 => j + 1) := fun a b h => add_right_cancel h
  have hmemimg : ∀ (U : Finset (Fin 13)) (k : Fin 13),
      k ∈ U.image (fun j => j + 1) ↔ k - 1 ∈ U := by
    intro U k
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩; simpa using hj
    · intro hk; exact ⟨k - 1, hk, by simp⟩
  set S : Finset (Fin 13) := Finset.univ.filter (fun i => 4 < s i) with hSdef
  set T : Finset (Fin 13) := Finset.univ.filter (fun i => s i = 11) with hTdef
  have memS : ∀ i : Fin 13, i ∈ S ↔ 4 < s i := by
    intro i; rw [hSdef]; simp
  have memT : ∀ i : Fin 13, i ∈ T ↔ s i = 11 := by
    intro i; rw [hTdef]; simp
  have hTS : T ⊆ S := by
    intro i hi
    exact (memS i).2 (by rw [(memT i).1 hi]; norm_num)
  have hSadj : ∀ i : Fin 13, i ∈ S → i + 1 ∉ S := by
    intro i hi hi1
    have h1 := (memS i).1 hi
    have h2 := (memS (i + 1)).1 hi1
    rcases hF1 i with h | h <;> omega
  have hTadj : ∀ i : Fin 13, i ∈ T → i + 1 ∉ T := fun i hi h1 => hSadj i (hTS hi) (hTS h1)
  set P1 : Finset (Fin 13) := Finset.univ.filter (fun k => s (k - 1) ≤ 4 ∧ s k ≤ 4) with hP1def
  set P2 : Finset (Fin 13) := Finset.univ.filter (fun k => s (k - 1) = 11 ∨ s k = 11) with hP2def
  have memP1 : ∀ k : Fin 13, k ∈ P1 ↔ (s (k - 1) ≤ 4 ∧ s k ≤ 4) := by
    intro k; rw [hP1def]; simp
  have memP2 : ∀ k : Fin 13, k ∈ P2 ↔ (s (k - 1) = 11 ∨ s k = 11) := by
    intro k; rw [hP2def]; simp
  have hdisjS : Disjoint (S.image (fun j => j + 1)) S := by
    rw [Finset.disjoint_left]
    intro k hk hk2
    obtain ⟨j, hj, hjk⟩ := Finset.mem_image.1 hk
    exact hSadj j hj (hjk ▸ hk2)
  have hcardP1 : P1.card + 2 * S.card = 13 := by
    have hP1eq : P1 = Finset.univ \ (S.image (fun j => j + 1) ∪ S) := by
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, hmemimg, memS,
        memP1, not_or, not_lt]
    have hun : (S.image (fun j => j + 1) ∪ S).card = 2 * S.card := by
      rw [Finset.card_union_of_disjoint hdisjS, Finset.card_image_of_injective _ hinj]
      ring
    have hc := Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ (S.image (fun j => j + 1) ∪ S))
    rw [hun] at hc
    rw [hP1eq]
    simpa using hc
  have hdisjT : Disjoint (T.image (fun j => j + 1)) T := by
    rw [Finset.disjoint_left]
    intro k hk hk2
    obtain ⟨j, hj, hjk⟩ := Finset.mem_image.1 hk
    exact hTadj j hj (hjk ▸ hk2)
  have hcardP2 : P2.card = 2 * T.card := by
    have hP2eq : P2 = T.image (fun j => j + 1) ∪ T := by
      ext k
      simp only [Finset.mem_union, hmemimg, memT, memP2]
    rw [hP2eq, Finset.card_union_of_disjoint hdisjT, Finset.card_image_of_injective _ hinj]
    ring
  set Pb : Finset (Fin 13) := T.filter (fun j => j - 2 ∈ T ∧ j + 2 ∈ T) with hPbdef
  set Qb : Finset (Fin 13) := Pb ∪ Pb.image (fun j => j + 1) with hQbdef
  have hPbT : Pb ⊆ T := by rw [hPbdef]; exact Finset.filter_subset _ _
  have hQbsub : Qb ⊆ P2 := by
    intro k hk
    rw [hQbdef, Finset.mem_union] at hk
    rcases hk with hk | hk
    · exact (memP2 k).2 (Or.inr ((memT k).1 (hPbT hk)))
    · exact (memP2 k).2 (Or.inl ((memT _).1 (hPbT ((hmemimg Pb k).1 hk))))
  have hdisjPb : Disjoint Pb (Pb.image (fun j => j + 1)) := by
    rw [Finset.disjoint_right]
    intro k hk hk2
    obtain ⟨j, hj, hjk⟩ := Finset.mem_image.1 hk
    exact hTadj j (hPbT hj) (hjk ▸ hPbT hk2)
  have hcardQb : Qb.card = 2 * Pb.card := by
    rw [hQbdef, Finset.card_union_of_disjoint hdisjPb, Finset.card_image_of_injective _ hinj]
    ring
  have hQbB : ∀ k ∈ Qb, Bl k := by
    intro k hk
    rw [hQbdef, Finset.mem_union] at hk
    rcases hk with hk | hk
    · rw [hPbdef, Finset.mem_filter] at hk
      obtain ⟨hkT, hkm, hkp⟩ := hk
      exact (hblue k ((memT _).1 hkm) ((memT _).1 hkT) ((memT _).1 hkp)).1
    · have hk1 : k - 1 ∈ Pb := (hmemimg Pb k).1 hk
      rw [hPbdef, Finset.mem_filter] at hk1
      obtain ⟨hkT, hkm, hkp⟩ := hk1
      have h := (hblue (k - 1) ((memT _).1 hkm) ((memT _).1 hkT) ((memT _).1 hkp)).2
      simpa using h
  have hdisj12 : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]
    intro k hk hk2
    have h1 := (memP1 k).1 hk
    have h2 := (memP2 k).1 hk2
    omega
  have hzero' : ∀ k ∈ (Finset.univ : Finset (Fin 13)), k ∉ P1 ∪ P2 → F k = 0 := by
    intro k _ hk
    rw [Finset.mem_union, not_or] at hk
    obtain ⟨h1, h2⟩ := hk
    rw [memP1] at h1
    rw [memP2] at h2
    push_neg at h1 h2
    refine hzero k h2.1 h2.2 ?_
    omega
  have hsplit : ∑ k : Fin 13, F k = ∑ k ∈ P1, F k + ∑ k ∈ P2, F k := by
    rw [← Finset.sum_union hdisj12, Finset.sum_subset (Finset.subset_univ _) hzero']
  have hsd : (∑ k ∈ P2 \ Qb, F k) + ∑ k ∈ Qb, F k = ∑ k ∈ P2, F k := Finset.sum_sdiff hQbsub
  have hbP1 : (P1.card : ℚ) * ((6735 : ℚ) / 100000) ≤ ∑ k ∈ P1, F k := by
    have h := Finset.card_nsmul_le_sum P1 F ((6735 : ℚ) / 100000) (by
      intro k hk
      exact hsmall k ((memP1 k).1 hk).1 ((memP1 k).1 hk).2)
    simpa [nsmul_eq_mul] using h
  have hbQb : (Qb.card : ℚ) * (-(481 : ℚ) / 100000) ≤ ∑ k ∈ Qb, F k := by
    have h := Finset.card_nsmul_le_sum Qb F (-(481 : ℚ) / 100000) (by
      intro k hk
      exact (h11 k ((memP2 k).1 (hQbsub hk))).2 (hQbB k hk))
    simpa [nsmul_eq_mul] using h
  have hbSd : ((P2 \ Qb).card : ℚ) * (-(721 : ℚ) / 100000) ≤ ∑ k ∈ P2 \ Qb, F k := by
    have h := Finset.card_nsmul_le_sum (P2 \ Qb) F (-(721 : ℚ) / 100000) (by
      intro k hk
      exact (h11 k ((memP2 k).1 (Finset.mem_sdiff.1 hk).1)).1)
    simpa [nsmul_eq_mul] using h
  have hcs6 : S.card ≤ 6 := b0 S hSadj
  have hts : T.card ≤ S.card := Finset.card_le_card hTS
  have hbt : Pb.card ≤ T.card := Finset.card_le_card hPbT
  have hcsd : (P2 \ Qb).card + Qb.card = P2.card :=
    Finset.card_sdiff_add_card_eq_card hQbsub
  have hkey : 3 + 721 * (P2 \ Qb).card + 481 * Qb.card ≤ 6735 * P1.card := by
    rcases Nat.lt_or_ge S.card 6 with hlt | hge
    · omega
    · have hs6 : S.card = 6 := le_antisymm hcs6 hge
      rcases Nat.lt_or_ge T.card 5 with ht4 | ht5
      · omega
      rcases Nat.lt_or_ge T.card 6 with ht5' | ht6
      ·
        have hT5 : T.card = 5 := by omega
        have hsd1 : (S \ T).card = 1 := by
          rw [Finset.card_sdiff_of_subset hTS, hs6, hT5]
        obtain ⟨m, hm⟩ := Finset.card_eq_one.1 hsd1
        have hTe : T = S.erase m := by
          ext i
          constructor
          · intro hi
            refine Finset.mem_erase.2 ⟨?_, hTS hi⟩
            intro hrfl
            have : i ∈ S \ T := by rw [hm, hrfl]; exact Finset.mem_singleton_self m
            exact (Finset.mem_sdiff.1 this).2 hi
          · intro hi
            obtain ⟨hne, hiS⟩ := Finset.mem_erase.1 hi
            by_contra hiT
            have : i ∈ S \ T := Finset.mem_sdiff.2 ⟨hiS, hiT⟩
            rw [hm, Finset.mem_singleton] at this
            exact hne this
        have hb : 1 ≤ Pb.card := by
          have h := b2 S hSadj hs6 m
          rw [hPbdef, hTe]
          exact h
        omega
      ·
        have hT6 : T.card = 6 := le_antisymm (by omega) ht6
        have hTeq : T = S := Finset.eq_of_subset_of_card_le hTS (by omega)
        have hb : 4 ≤ Pb.card := by
          have h := b1 S hSadj hs6
          rw [hPbdef, hTeq]
          exact h
        omega
  have hQ : (3 : ℚ) / 100000 ≤ (P1.card : ℚ) * ((6735 : ℚ) / 100000)
      + ((P2 \ Qb).card : ℚ) * (-(721 : ℚ) / 100000)
      + (Qb.card : ℚ) * (-(481 : ℚ) / 100000) := by
    have h' : (3 : ℚ) + 721 * ((P2 \ Qb).card : ℚ) + 481 * (Qb.card : ℚ)
        ≤ 6735 * (P1.card : ℚ) := by exact_mod_cast hkey
    linarith
  rw [hsplit]
  linarith [hsd, hbP1, hbQb, hbSd, hQ]
private theorem sec9_count_cycle (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (φ : Fin n → Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (σ : Quot (faceSuccessor r).SameCycle) (B : Fin n → Prop)
    (hB : ∀ v, B v ↔ ∃ d : G.Dart, (d.fst = v ∨ d.snd = v) ∧
      faceSize r d = 11 ∧ faceSize r d.symm = 13 ∧
      ∀ w, (w = d.fst ∨ w = d.snd) → ∃ t : G.Dart, t.fst = w ∧ faceSize r t = 3 ∧
        faceSize r (faceSuccessor r t).symm = 11)
    (hspec : ∀ v (m : Multiset ℕ),
      Multiset.map (faceSize r) (Finset.univ.filter fun d : G.Dart => d.fst = v).val = m →
      (∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
      (m = {3, 3, 13} → φ v (Sum.inl σ) = 1) ∧
      (m = {3, 4, 13} → φ v (Sum.inl σ) = 1 / 2) ∧
      (m = {4, 4, 13} → φ v (Sum.inl σ) = 1) ∧
      (m = {3, 3, 3, 13} → φ v (Sum.inl σ) = 1) ∧
      (m = {3, 11, 13} → (B v → φ v (Sum.inl σ) = 4 / 7) ∧
        (¬ B v → φ v (Sum.inl σ) = 6 / 7)) ∧
      (m ≠ {3, 3, 13} → m ≠ {3, 4, 13} → m ≠ {4, 4, 13} → m ≠ {3, 3, 3, 13} →
        m ≠ {3, 11, 13} → φ v (Sum.inl σ) = 0))
    (D : Fin 13 → G.Dart) (hstep : ∀ i : Fin 13, faceSuccessor r (D i) = D (i + 1))
    (hDs : ∀ i : Fin 13, faceSize r (D i) = 13)
    (hDq : ∀ i : Fin 13, Quot.mk (faceSuccessor r).SameCycle (D i) = σ) :
    (3 : ℚ) / 100000 ≤ ∑ k : Fin 13,
      (curvature r (D k).fst - 2 / 209) * φ (D k).fst (Sum.inl σ) := by
  classical
  have hchain : ∀ k : Fin 13, faceSuccessor r (D (k - 1)) = D k := by
    intro k
    have h := hstep (k - 1)
    rwa [fin13_sub_add k] at h
  have hch := fun k : Fin 13 =>
    sec9_charge r hrot hf hpos hdeg3 φ σ B hspec (D (k - 1)) (D k) (hchain k) (hDs k) (hDq k)
  refine sec9_sum_bound (fun i => faceSize r (D i).symm)
    (fun k => (curvature r (D k).fst - 2 / 209) * φ (D k).fst (Sum.inl σ))
    (fun k => B (D k).fst) ?_ ?_ ?_ ?_ ?_
  · intro i
    exact sec9_f1 r hrot hf hpos hdeg3 (D i) (D (i + 1)) (hstep i) (hDs (i + 1))
  · intro k ha hb
    exact (hch k).1 ha hb
  · intro k h11
    exact (hch k).2.1 h11.symm
  · intro k h1 h2 h3
    exact (hch k).2.2 h2 h1 h3.symm
  · intro j h2 h0 hp2
    have hbl := sec9_blue r hrot hf hpos hdeg3 (D (j - 2)) (D (j - 1)) (D j) (D (j + 1))
      (D (j + 2)) (by have h := hstep (j - 2); rwa [fin13_sub2_add j] at h) (hchain j) (hstep j)
      (by have h := hstep (j + 1); rwa [fin13_add_add j] at h) (hDs j) h0 h2 hp2
    have hsnd : (D (j + 1)).fst = (D j).snd := by
      have h := faceSuccessor_fst_eq_snd r hrot (D j)
      rwa [hstep j] at h
    have hd13 : faceSize r (D j).symm.symm = 13 := by
      rw [SimpleGraph.Dart.symm_symm]; exact hDs j
    have hw : ∀ w : Fin n, (w = (D j).symm.fst ∨ w = (D j).symm.snd) →
        ∃ t : G.Dart, t.fst = w ∧ faceSize r t = 3 ∧
          faceSize r (faceSuccessor r t).symm = 11 := by
      intro w hw'
      refine hbl w ?_
      rcases hw' with h | h
      · exact Or.inl h
      · exact Or.inr h
    refine ⟨(hB _).2 ⟨(D j).symm, Or.inr rfl, h0, hd13, hw⟩,
      (hB _).2 ⟨(D j).symm, Or.inl hsnd.symm, h0, hd13, hw⟩⟩
private theorem sec9_count (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (φ : Fin n → Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (σ : Quot (faceSuccessor r).SameCycle) (B : Fin n → Prop)
    (hB : ∀ v, B v ↔ ∃ d : G.Dart, (d.fst = v ∨ d.snd = v) ∧
      faceSize r d = 11 ∧ faceSize r d.symm = 13 ∧
      ∀ w, (w = d.fst ∨ w = d.snd) → ∃ t : G.Dart, t.fst = w ∧ faceSize r t = 3 ∧
        faceSize r (faceSuccessor r t).symm = 11)
    (d0 : G.Dart) (hd0 : Quot.mk (faceSuccessor r).SameCycle d0 = σ) (h13 : faceSize r d0 = 13)
    (hspec : ∀ v (m : Multiset ℕ),
      Multiset.map (faceSize r) (Finset.univ.filter fun d : G.Dart => d.fst = v).val = m →
      (∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
      (m = {3, 3, 13} → φ v (Sum.inl σ) = 1) ∧
      (m = {3, 4, 13} → φ v (Sum.inl σ) = 1 / 2) ∧
      (m = {4, 4, 13} → φ v (Sum.inl σ) = 1) ∧
      (m = {3, 3, 3, 13} → φ v (Sum.inl σ) = 1) ∧
      (m = {3, 11, 13} → (B v → φ v (Sum.inl σ) = 4 / 7) ∧
        (¬ B v → φ v (Sum.inl σ) = 6 / 7)) ∧
      (m ≠ {3, 3, 13} → m ≠ {3, 4, 13} → m ≠ {4, 4, 13} → m ≠ {3, 3, 3, 13} →
        m ≠ {3, 11, 13} → φ v (Sum.inl σ) = 0))
    (hout : ∀ v, (¬ ∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
      φ v (Sum.inl σ) = 0) :
    (0.00003 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * φ v (Sum.inl σ) := by
  classical
  have hnum : (0.00003 : ℚ) = 3 / 100000 := by norm_num
  rw [hnum]
  have hz' : ∀ v, (¬ ∃ e : G.Dart, e.fst = v ∧
      Quot.mk (faceSuccessor r).SameCycle e = Quot.mk (faceSuccessor r).SameCycle d0) →
      (curvature r v - 2 / 209) * φ v (Sum.inl σ) = 0 := by
    intro v hv
    refine mul_eq_zero_of_right _ (hout v ?_)
    rintro ⟨e, hev, heq⟩
    exact hv ⟨e, hev, by rw [heq, hd0]⟩
  have hloc : (∑ᶠ v, (curvature r v - 2 / 209) * φ v (Sum.inl σ))
      = ∑ i ∈ Finset.range 13, (curvature r ((faceSuccessor r)^[i] d0).fst - 2 / 209)
          * φ ((faceSuccessor r)^[i] d0).fst (Sum.inl σ) :=
    big_sum_localise r hf hpos hdeg3 d0 13 (by norm_num) h13
      (fun v => (curvature r v - 2 / 209) * φ v (Sum.inl σ)) hz'
  rw [hloc, ← Fin.sum_univ_eq_sum_range]
  refine sec9_count_cycle r hrot hf hpos hdeg3 φ σ B hB hspec
    (fun i => (faceSuccessor r)^[(i : ℕ)] d0) ?_ ?_ ?_
  · intro i
    have hlt := i.isLt
    show faceSuccessor r ((faceSuccessor r)^[(i : ℕ)] d0)
      = (faceSuccessor r)^[((i + 1 : Fin 13) : ℕ)] d0
    have h1 : ((1 : Fin 13) : ℕ) = 1 := rfl
    rcases Nat.lt_or_ge (i : ℕ) 12 with hi | hi
    · have hv : ((i + 1 : Fin 13) : ℕ) = (i : ℕ) + 1 := by
        rw [Fin.val_add, h1]; omega
      rw [hv, Function.iterate_succ_apply']
    · have hi12 : (i : ℕ) = 12 := by omega
      have hv : ((i + 1 : Fin 13) : ℕ) = 0 := by
        rw [Fin.val_add, h1, hi12]
      rw [hv, hi12, Function.iterate_zero_apply,
        ← Function.iterate_succ_apply' (faceSuccessor r) 12 d0]
      exact faceSuccessor_thirteen r d0 h13
  · intro i
    show faceSize r ((faceSuccessor r)^[(i : ℕ)] d0) = 13
    rw [faceSize_iterate]; exact h13
  · intro i
    exact (Quot.sound (sameCycle_iterate r d0 (i : ℕ))).symm.trans hd0
end Sec9
/-- The conjunctive first hypothesis, in the form the reduction will file it: three real theorems
of the paper that share the whole preamble (and the pairing binder `φ`), none of them close to the
target.
* **Theorem 13.1** (`def H2` of the merged parent `reductions/opg-...R2.H3.R2.lean`, verbatim):
  no face has more than 41 sides.  It costs 27 marginal characters here.
* **Section 15, the auxiliary face `♦`** (lines 2583-2604, = Proposition 3.4 (ix)): with
  `Z = {v : f(v) in {(5,6,7),(3,3,5,7)}}` the paper's support statement is `φ(v,♦) != 0` iff
  `v in Z`, and on `Z` one has `K(v) = 2/210`, `φ(v,♦) = 1`, `cv = -2/(210*209)`; Lemma 15.1 is
  `#Z <= 210`, proved from `(2/210)*#Z <= sum of K over Z <= sum over V = 2` (Gauss-Bonnet, which
  the Euler equation in the preamble supplies).  Hence `c(♦) >= -2/209` exactly, the target's
  constant.  The two rows are transmitted exactly, as `cv < 0` there.
* **Section 7, face size 7** (lines 1282-1352, table 7.1; `c1 = -0.0057`, `c2 = 0.038`,
  `c3 = 0.012`, `c4 = 0.133`).  Clause 1 is the paper's support statement (line 1284): a 7-face is
  charged only by incident vertices with a 4, an 8 or a 9 in their face vector.  The rows are all the
  admissible such vectors; `(4,7,a)`, `a = 8, 9`, the only ones with `cv < 0`, are transmitted
  exactly, the rest as the lower bound `1/2`.  **This is `1/2`, not the paper's `1/4`, on
  `(3,3,4,7)`** (table 5.7 takes `r = 3/4` in `R(3,3,4,a)`; here `r = 1/2`): with `1/4` the paper's
  case `B = 0, A = 4` is false, since its estimate `2c3 + 2c1` is the `A = 2` figure and the
  configuration with the two L-edges one sigma-edge apart and both big faces of size 9 reaches only
  `0.00316 < 0.0095`.  With `1/2` it reaches `0.01565`, and sections 8, 10 and 12 still get their
  `c0 = c3 = 0.023` from this vector (`0.02498`). -/
def H1 : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), IsPCC G →
  ∀ r : Equiv.Perm G.Dart, (∀ d e, r.SameCycle d e ↔ d.fst = e.fst) →
  n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2 →
  (∀ d, 3 ≤ faceSize r d) → (∀ v, 0 < curvature r v) →
  (∀ d : G.Dart, faceSize r d ≤ 41) ∧
  ∀ φ : Fin n → Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ,
  ((∀ v (m : Multiset ℕ),
      Multiset.map (faceSize r) (Finset.univ.filter fun d : G.Dart => d.fst = v).val = m →
      (m = {5, 6, 7} ∨ m = {3, 3, 5, 7} → φ v (Sum.inr true) = 1) ∧
      (m ≠ {5, 6, 7} → m ≠ {3, 3, 5, 7} → φ v (Sum.inr true) = 0)) →
    (∑ᶠ v, φ v (Sum.inr true)) ≠ 0 →
    (-2 / 209 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * φ v (Sum.inr true)) ∧
  ∀ σ : Quot (faceSuccessor r).SameCycle,
    Quot.lift (faceSize r) (faceSize_const r) σ = 7 →
    (∑ᶠ v, φ v (Sum.inl σ)) ≠ 0 →
    (∀ v, (¬ ∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
      φ v (Sum.inl σ) = 0) →
    (∀ v (m : Multiset ℕ),
      Multiset.map (faceSize r) (Finset.univ.filter fun d : G.Dart => d.fst = v).val = m →
      (∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
      (4 ∉ m → 8 ∉ m → 9 ∉ m → φ v (Sum.inl σ) = 0) ∧
      (m = {4, 7, 8} ∨ m = {4, 7, 9} → φ v (Sum.inl σ) = 1) ∧
      (m = {3, 3, 4, 7} → 1 / 2 ≤ φ v (Sum.inl σ)) ∧
      (m = {3, 4, 7} ∨ m = {4, 4, 7} ∨ m = {4, 5, 7} ∨ m = {4, 6, 7} ∨ m = {4, 7, 7} ∨
        m = {3, 7, 8} ∨ m = {3, 7, 9} → 1 / 2 ≤ φ v (Sum.inl σ))) →
    (0.0095 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * φ v (Sum.inl σ)
/-- Candidate per-class hypothesis for Proposition 3.4 (iii), face size 11 (paper section 8, lines
1353-1760; tables 8.1 and 8.2).  `B` is Definition 1.4's beta-vertex predicate (paper line 272):
`v` is an endpoint of a blue edge `d` -- `s(d) = (11,13)` and both triangles at its two endpoints
have an 11-face opposite (`opp(v,tau) = face ((faceSuccessor r t).symm)` for `t` the triangle dart,
Definition 1.3).  The endpoint condition is `d.fst = v ∨ d.snd = v`, not `d.fst = v`: for a given
edge only one of its two darts has the 11-face as *its* face, so requiring `d.fst = v` would make
`B` true at just one of the two endpoints, while Definition 1.4 makes **both** beta.
Clause 1 (non-incident vertices) is exactly what the paper's Lemma 8.1 uses: a vertex special to
`sigma` contributes at least `c0 = 0.023`, the minimum of table 8.2's last column.  Clause 2 is
table 8.1 row by row: lower bounds where `cv > 0`, exact values for the four negative rows
`(3,11,12)`, `(4,6,11)`, `(3,3,4,11)` (all `cv = -0.00199 = c2`) and `(3,11,13)`
(`cv = -0.0084`, `cv*phi1 = c1alpha / c1beta`).  The 16 listed vectors are *all* admissible face
vectors containing 11 (work/check-phi-partition.py), so no catch-all row is needed. -/
def H2 : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), IsPCC G →
  ∀ r : Equiv.Perm G.Dart, (∀ d e, r.SameCycle d e ↔ d.fst = e.fst) →
  n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2 →
  (∀ d, 3 ≤ faceSize r d) → (∀ v, 0 < curvature r v) →
  ∀ (φ : Fin n → Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (σ : Quot (faceSuccessor r).SameCycle) (B : Fin n → Prop),
    (∀ v, B v ↔ ∃ d : G.Dart, (d.fst = v ∨ d.snd = v) ∧
      faceSize r d = 11 ∧ faceSize r d.symm = 13 ∧
      ∀ w, (w = d.fst ∨ w = d.snd) → ∃ t : G.Dart, t.fst = w ∧ faceSize r t = 3 ∧
        faceSize r (faceSuccessor r t).symm = 11) →
    Quot.lift (faceSize r) (faceSize_const r) σ = 11 →
    (∑ᶠ v, φ v (Sum.inl σ)) ≠ 0 →
    (∀ v, (¬ ∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
      φ v (Sum.inl σ) = 0 ∨ (0.023 : ℚ) ≤ (curvature r v - 2 / 209) * φ v (Sum.inl σ)) →
    (∀ v (m : Multiset ℕ),
      Multiset.map (faceSize r) (Finset.univ.filter fun d : G.Dart => d.fst = v).val = m →
      (∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
      (m = {3, 3, 11} ∨ m = {3, 4, 11} ∨ m = {3, 5, 11} ∨ m = {4, 5, 11} ∨ m = {3, 11, 11} →
        1 / 2 ≤ φ v (Sum.inl σ)) ∧
      (m = {3, 6, 11} ∨ m = {3, 7, 11} ∨ m = {3, 8, 11} ∨ m = {3, 9, 11} ∨ m = {3, 10, 11} ∨
        m = {4, 4, 11} → 1 ≤ φ v (Sum.inl σ)) ∧
      (m = {3, 3, 3, 11} → 1 / 3 ≤ φ v (Sum.inl σ)) ∧
      (m = {3, 11, 12} ∨ m = {4, 6, 11} ∨ m = {3, 3, 4, 11} → φ v (Sum.inl σ) = 1) ∧
      (m = {3, 11, 13} → (B v → φ v (Sum.inl σ) = 3 / 7) ∧
        (¬ B v → φ v (Sum.inl σ) = 1 / 7))) →
    (0.0003 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * φ v (Sum.inl σ)
/-- The one *combined* body the grouping needs: `H19` and `H4041` share a single preamble (they are
the two cheapest classes, 41 + 250 paper lines, and neither fits in a body with any other class).
Contents are exactly `H19` and `H4041` above; see their docstrings. -/
def H3 : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), IsPCC G →
  ∀ r : Equiv.Perm G.Dart, (∀ d e, r.SameCycle d e ↔ d.fst = e.fst) →
  n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2 →
  (∀ d, 3 ≤ faceSize r d) → (∀ v, 0 < curvature r v) →
  ∀ φ : Fin n → Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ,
  (∀ σ : Quot (faceSuccessor r).SameCycle,
    Quot.lift (faceSize r) (faceSize_const r) σ = 19 →
    (∑ᶠ v, φ v (Sum.inl σ)) ≠ 0 →
    (∀ v (m : Multiset ℕ),
      Multiset.map (faceSize r) (Finset.univ.filter fun d : G.Dart => d.fst = v).val = m →
      (∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
      (m = {3, 4, 19} → φ v (Sum.inl σ) = 1 / 2) ∧
      (m = {3, 5, 19} → φ v (Sum.inl σ) = 1 / 2) ∧
      (m = {4, 4, 19} → φ v (Sum.inl σ) = 1) ∧
      (m = {4, 5, 19} → φ v (Sum.inl σ) = 1 / 4) ∧
      (4 ∉ m → 5 ∉ m → φ v (Sum.inl σ) = 0)) →
    (∀ v, (¬ ∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
      φ v (Sum.inl σ) = 0) →
    (0.0065 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * φ v (Sum.inl σ)) ∧
  (∀ (σ : Quot (faceSuccessor r).SameCycle) (N : ℕ), (N = 40 ∨ N = 41) →
    Quot.lift (faceSize r) (faceSize_const r) σ = N →
    (∑ᶠ v, φ v (Sum.inl σ)) ≠ 0 →
    (∀ v, (¬ ∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
      φ v (Sum.inl σ) = 0 ∨ (0.023 : ℚ) ≤ (curvature r v - 2 / 209) * φ v (Sum.inl σ)) →
    (∀ v (m : Multiset ℕ),
      Multiset.map (faceSize r) (Finset.univ.filter fun d : G.Dart => d.fst = v).val = m →
      (∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
      (3 ∉ m → φ v (Sum.inl σ) = 0) ∧
      (m = {3, 3, N} ∨ m = {3, 5, N} ∨ m = {3, 6, N} ∨ m = {3, 3, 3, N} →
        1 ≤ φ v (Sum.inl σ)) ∧
      (m = {3, 4, N} → 1 / 2 ≤ φ v (Sum.inl σ)) ∧
      (m = {3, 7, N} → φ v (Sum.inl σ) = 1)) →
    (0.011 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * φ v (Sum.inl σ))
/-- Candidate per-class hypothesis for Proposition 3.4 (v), face sizes `14 <= N <= 39`, `N != 19`
(paper section 10, lines 1857-1966, table 10.1; constants `c1 = -0.0078`, `c2 = 0.016`,
`c3 = 0.023`).  One statement for all 25 sizes, parameterised in `N` as `H4041` is.  Clause 1 is the
same non-incident interface as `H11`/`H4041` with section 10's own constant `c3 = 0.023` (the
minimum of table 10.1's three special rows).  Clause 2 is the content of section 10's case
`v1, v2 in A`: for a `(3,N)`-edge `e` of `sigma` whose two endpoints each have a face of size 7-10
(equivalently, by table 2.1, `f = (3,a,N)` with `a` in 7..10, i.e. both lie in `A`), the third
vertex of the triangle on the other side of `e` -- `(faceSuccessor r e.symm).snd`, the apex, which
has `f = (3,a,b)` with `a, b` in 7..10 -- is special to `sigma` by rule R(3,a,b) (line 1055, whose
second case applies because `14 <= N <= 41` and `N != 19`) and contributes at least `c3`.  Clause 3
is table 10.1's incident rows: the support statement `3 in f(v)` as the catch-all, lower bounds
where `cv > 0`, and the exact value 1 on the four rows of `A` (`(3,a,N)`, `7 <= a <= 10`), whose
`cv` can be negative.  The bounds are tight: section 10's case `v1 in A, v2 not in A` needs the full
`c2` from `(3,6,N)` and `(3,3,3,N)`, so those rows may not be weakened to `1/2`.  The side
condition `a * N < 6 * (a + N)` on the exact rows is `K(v) > 0` for `f(v) = (3,a,N)` cleared of
denominators, i.e. exactly table 4.4's ranges for those four families (`(3,7,a)` `14..41`,
`(3,8,a)` `<= 23`, `(3,9,a)` `<= 17`, `(3,10,14)`); it is what makes the row true of a pairing
that is only defined by table 4.4 -- an inadmissible vector such as `(3,8,30)` gets `0`.  The
prover of this hypothesis has `0 < curvature r v` and discharges it from the face vector. -/
def H4 : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), IsPCC G →
  ∀ r : Equiv.Perm G.Dart, (∀ d e, r.SameCycle d e ↔ d.fst = e.fst) →
  n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2 →
  (∀ d, 3 ≤ faceSize r d) → (∀ v, 0 < curvature r v) →
  ∀ (φ : Fin n → Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (σ : Quot (faceSuccessor r).SameCycle) (N : ℕ), 14 ≤ N → N ≤ 39 → N ≠ 19 →
    Quot.lift (faceSize r) (faceSize_const r) σ = N →
    (∑ᶠ v, φ v (Sum.inl σ)) ≠ 0 →
    (∀ v, (¬ ∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
      φ v (Sum.inl σ) = 0 ∨ (0.023 : ℚ) ≤ (curvature r v - 2 / 209) * φ v (Sum.inl σ)) →
    (∀ e : G.Dart, Quot.mk (faceSuccessor r).SameCycle e = σ → faceSize r e.symm = 3 →
      (∃ d : G.Dart, d.fst = e.fst ∧ 7 ≤ faceSize r d ∧ faceSize r d ≤ 10) →
      (∃ d : G.Dart, d.fst = e.snd ∧ 7 ≤ faceSize r d ∧ faceSize r d ≤ 10) →
      (0.023 : ℚ) ≤ (curvature r (faceSuccessor r e.symm).snd - 2 / 209) *
        φ (faceSuccessor r e.symm).snd (Sum.inl σ)) →
    (∀ v (m : Multiset ℕ),
      Multiset.map (faceSize r) (Finset.univ.filter fun d : G.Dart => d.fst = v).val = m →
      (∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
      (3 ∉ m → φ v (Sum.inl σ) = 0) ∧
      (m = {3, 3, N} ∨ m = {3, 6, N} ∨ m = {3, 3, 3, N} → 1 ≤ φ v (Sum.inl σ)) ∧
      (m = {3, 4, N} ∨ m = {3, 5, N} → 1 / 2 ≤ φ v (Sum.inl σ)) ∧
      (∀ a, 7 ≤ a → a ≤ 10 → m = {3, a, N} → a * N < 6 * (a + N) →
        φ v (Sum.inl σ) = 1)) →
    (0.0002 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * φ v (Sum.inl σ)
section Tables
variable {n : ℕ} {G : SimpleGraph (Fin n)}
variable (isDia isSpade isBigV isReg isSemiReg isTS : Multiset ℕ → Prop) (ok : ℕ → Prop)
  (nv : Multiset ℕ → ℕ) (w1 : Bool → Multiset ℕ → ℕ → ℚ) (s1 : Bool → Multiset ℕ → ℚ)
  (d1 qq cap : Multiset ℕ → ℚ)
  (hok : ∀ j, ok j ↔ (j = 5 ∨ j = 7 ∨ j = 11 ∨ 13 ≤ j))
  (hdia : ∀ m, isDia m ↔ (m = {5, 6, 7} ∨ m = {3, 3, 5, 7}))
  (hbigv : ∀ m, isBigV m ↔ ∃ N ∈ m, 42 ≤ N)
  (hts : ∀ m, isTS m ↔ ∀ x ∈ m, x = 3 ∨ x = 4)
  (hspade : ∀ m, isSpade m ↔
    ((∃ a, 5 ≤ a ∧ a ≤ 10 ∧ m = {3, 3, a})
      ∨ (∃ a, 5 ≤ a ∧ a ≤ 10 ∧ m = {3, 5, a})
      ∨ (∃ a, 6 ≤ a ∧ a ≤ 10 ∧ a ≠ 7 ∧ m = {3, 6, a})
      ∨ (∃ a, 5 ≤ a ∧ a ≤ 10 ∧ m = {3, a, 12})
      ∨ (∃ a, 5 ≤ a ∧ a ≤ 10 ∧ m = {3, a, 13})
      ∨ (∃ a, (a = 3 ∨ a = 6 ∨ a = 7 ∨ a = 8) ∧ m = {3, a, 19})
      ∨ (∃ a, 6 ≤ a ∧ a ≤ 41 ∧ a ≠ 7 ∧ a ≠ 11 ∧ a ≠ 13 ∧ a ≠ 19 ∧ m = {4, 4, a})
      ∨ (∃ a, (a = 6 ∨ a = 8 ∨ a = 9 ∨ a = 10) ∧ m = {4, 6, a})
      ∨ (∃ a, 5 ≤ a ∧ a ≤ 9 ∧ m = {5, 5, a})
      ∨ m = {5, 6, 6}
      ∨ m = {3, 3, 3, 19}
      ∨ (∃ a, (a = 8 ∨ a = 9 ∨ a = 10) ∧ m = {3, 3, 4, a})
      ∨ (∃ a, (a = 5 ∨ a = 6) ∧ m = {3, 3, 5, a})))
  (hreg : ∀ m, isReg m ↔
    ((∃ a, 13 ≤ a ∧ a ≤ 41 ∧ a ≠ 19 ∧ m = {3, 3, a})
      ∨ m = {3, 5, 40} ∨ m = {3, 5, 41}
      ∨ (∃ a, 14 ≤ a ∧ a ≤ 41 ∧ a ≠ 19 ∧ m = {3, 6, a})
      ∨ (∃ a, 14 ≤ a ∧ a ≤ 41 ∧ a ≠ 19 ∧ m = {3, 7, a})
      ∨ (∃ a, 6 ≤ a ∧ a ≤ 12 ∧ a ≠ 11 ∧ m = {3, a, 11})
      ∨ (∃ a, 14 ≤ a ∧ a ≤ 23 ∧ a ≠ 19 ∧ m = {3, 8, a})
      ∨ (∃ a, 14 ≤ a ∧ a ≤ 17 ∧ m = {3, 9, a})
      ∨ m = {3, 10, 14}
      ∨ (∃ a, (a = 5 ∨ a = 7 ∨ a = 11 ∨ a = 13 ∨ a = 19) ∧ m = {4, 4, a})
      ∨ (∃ a, 8 ≤ a ∧ a ≤ 18 ∧ a ≠ 11 ∧ m = {4, 5, a})
      ∨ m = {4, 6, 7} ∨ m = {4, 6, 11} ∨ m = {4, 7, 8} ∨ m = {4, 7, 9}
      ∨ (∃ a, 13 ≤ a ∧ a ≤ 41 ∧ a ≠ 19 ∧ m = {3, 3, 3, a})
      ∨ m = {3, 3, 4, 11}))
  (hsemireg : ∀ m, isSemiReg m ↔
    (m = {3, 5, 11}
      ∨ (∃ a, 14 ≤ a ∧ a ≤ 39 ∧ m = {3, 5, a})
      ∨ m = {3, 11, 11} ∨ m = {3, 11, 13}
      ∨ m = {4, 5, 5} ∨ m = {4, 5, 7} ∨ m = {4, 5, 11} ∨ m = {4, 5, 19}
      ∨ m = {4, 7, 7}))
  (hnv : ∀ m, nv m =
    if m = {3, 11, 12} then 11
    else if ∃ a, 8 ≤ a ∧ a ≤ 18 ∧ a ≠ 11 ∧ m = {4, 5, a} then 5
    else if m = {4, 7, 8} ∨ m = {4, 7, 9} then 7
    else m.sup)
  (hw1 : ∀ b m j, w1 b m j =
    if isDia m ∨ isSpade m ∨ isBigV m then 0
    else if isReg m then (if j = nv m then 1 else 0)
    else if isSemiReg m then
      (if m = {3, 5, 11} then (if j = 11 then 1/2 else 0)
       else if ∃ a, 20 ≤ a ∧ a ≤ 39 ∧ m = {3, 5, a} then (if 13 ≤ j then 1/2 else 0)
       else if m = {3, 11, 13} then
         (if j = 11 then (if b then 3/7 else 1/7)
          else if j = 13 then (if b then 4/7 else 6/7) else 0)
       else if m = {4, 5, 19} then (if j = 5 then 3/4 else if j = 19 then 1/4 else 0)
       else (if ok j then 1/2 else 0))
    else if isTS m then 0
    else if m = {3, 3, 11} then (if j = 11 then 1/2 else 0)
    else if m = {3, 3, 3, 11} then (if j = 11 then 1/3 else 0)
    else if m = {3, 3, 4, 7} then (if j = 7 then 1/2 else 0)
    else if m = {3, 3, 4, 5} ∨ m = {4, 5, 6} then (if j = 5 then 1/2 else 0)
    else if m = {3, 7, 8} ∨ m = {3, 7, 9} then (if j = 7 then 1/2 else 0)
    else if m = {3, 4, 6} ∨ m = {3, 4, 8} ∨ m = {3, 4, 9} ∨ m = {3, 4, 10} ∨ m = {3, 4, 12}
      then 0
    else if ∃ a, m = {3, 4, a} then (if ok j then 1/2 else 0)
    else 0)
  (hd1 : ∀ m, d1 m = if isDia m then 1 else 0)
  (hqq : ∀ m, qq m =
    if isDia m ∨ isSpade m ∨ isBigV m ∨ isReg m ∨ isSemiReg m then 0
    else if isTS m then 1/3
    else if m = {3, 3, 11} then 1/2
    else if m = {3, 3, 12} then 1
    else if m = {3, 4, 6} then 1/2
    else if m = {3, 4, 8} ∨ m = {3, 4, 9} ∨ m = {3, 4, 10} ∨ m = {3, 4, 12} then 1
    else if ∃ a, m = {3, 4, a} then 1/2
    else if m = {3, 6, 7} then 1
    else if m = {3, 7, 8} ∨ m = {3, 7, 9} then 1/2
    else if m = {3, 7, 7} ∨ m = {3, 7, 10} ∨ (∃ a b, 8 ≤ a ∧ a ≤ b ∧ b ≤ 10 ∧ m = {3, a, b})
      then 1
    else if m = {4, 5, 6} then 1/2
    else if m = {3, 3, 3, 11} then 1/3
    else if m = {3, 3, 3, 12} then 1/2
    else if ∃ a, 5 ≤ a ∧ a ≤ 10 ∧ m = {3, 3, 3, a} then 1
    else if m = {3, 3, 4, 5} ∨ m = {3, 3, 4, 6} then 1/2
    else if m = {3, 3, 4, 7} then 1/2
    else if m = {3, 4, 4, 5} then 1
    else if m = {3, 3, 3, 3, 5} then 1
    else 0)
  (hcap : ∀ m, cap m =
    if isDia m ∨ isSpade m ∨ isBigV m ∨ isReg m ∨ isSemiReg m then 0
    else if isTS m then 3
    else if m = {3, 4, 6} ∨ m = {3, 3, 3, 11} ∨ m = {3, 3, 3, 12} ∨ m = {3, 3, 4, 6} then 2
    else 1)
  (hs1 : ∀ b m, s1 b m = 1 - (m.map (w1 b m)).sum - d1 m - cap m * qq m)
include hw1 in
private theorem w1_nonneg (b : Bool) (m : Multiset ℕ) (j : ℕ) : 0 ≤ w1 b m j := by
  rw [hw1]
  simp only [apply_ite (fun x : ℚ => (0 : ℚ) ≤ x)]
  norm_num
include hqq in
private theorem qq_nonneg (m : Multiset ℕ) : 0 ≤ qq m := by
  rw [hqq]
  simp only [apply_ite (fun x : ℚ => (0 : ℚ) ≤ x)]
  norm_num
include hqq in
private theorem qq_zero_of_reg (m : Multiset ℕ) (hr : isReg m) : qq m = 0 := by
  rw [hqq, if_pos (Or.inr (Or.inr (Or.inr (Or.inl hr))))]
include hqq in
private theorem qq_zero_of_semireg (m : Multiset ℕ) (hr : isSemiReg m) : qq m = 0 := by
  rw [hqq, if_pos (Or.inr (Or.inr (Or.inr (Or.inr hr))))]
include hs1 in
private theorem mass_all (b : Bool) (m : Multiset ℕ) :
    (m.map (w1 b m)).sum + s1 b m + d1 m + cap m * qq m = 1 := by
  rw [hs1]; ring
include hs1 in
private theorem s1_nonneg_of (b : Bool) (m : Multiset ℕ)
    (h : (m.map (w1 b m)).sum + d1 m + cap m * qq m ≤ 1) : 0 ≤ s1 b m := by
  rw [hs1]; linarith
include hw1 in
private theorem w1_zero_lead (b : Bool) (m : Multiset ℕ)
    (h : isDia m ∨ isSpade m ∨ isBigV m) (j : ℕ) : w1 b m j = 0 := by
  rw [hw1, if_pos h]
include hw1 in
private theorem w1_zero_ts (b : Bool) (m : Multiset ℕ) (hts : isTS m)
    (h : ¬ (isDia m ∨ isSpade m ∨ isBigV m ∨ isReg m ∨ isSemiReg m)) (j : ℕ) :
    w1 b m j = 0 := by
  rw [hw1, if_neg (fun hh => h (by rcases hh with a | a | a
                                   exacts [Or.inl a, Or.inr (Or.inl a),
                                     Or.inr (Or.inr (Or.inl a))])),
    if_neg (fun hh => h (Or.inr (Or.inr (Or.inr (Or.inl hh))))),
    if_neg (fun hh => h (Or.inr (Or.inr (Or.inr (Or.inr hh))))), if_pos hts]
private theorem w1_sum_zero_of (b : Bool) (m : Multiset ℕ) (hz : ∀ j, w1 b m j = 0) :
    (m.map (w1 b m)).sum = 0 := by
  have : m.map (w1 b m) = m.map (fun _ => (0 : ℚ)) := Multiset.map_congr rfl fun j _ => hz j
  rw [this]
  simp
include hqq hcap in
private theorem capqq_zero (m : Multiset ℕ)
    (h : isDia m ∨ isSpade m ∨ isBigV m ∨ isReg m ∨ isSemiReg m) : cap m * qq m = 0 := by
  rw [hqq, if_pos h, mul_zero]
include hqq hcap in
private theorem capqq_ts (m : Multiset ℕ) (hts : isTS m)
    (h : ¬ (isDia m ∨ isSpade m ∨ isBigV m ∨ isReg m ∨ isSemiReg m)) : cap m * qq m = 1 := by
  rw [hqq, if_neg h, if_pos hts, hcap, if_neg h, if_pos hts]
  norm_num
include hw1 hd1 hqq hcap in
private theorem mass_le_lead (b : Bool) (m : Multiset ℕ)
    (h : isDia m ∨ isSpade m ∨ isBigV m) :
    (m.map (w1 b m)).sum + d1 m + cap m * qq m ≤ 1 := by
  have h5 : isDia m ∨ isSpade m ∨ isBigV m ∨ isReg m ∨ isSemiReg m := by
    rcases h with a | a | a
    exacts [Or.inl a, Or.inr (Or.inl a), Or.inr (Or.inr (Or.inl a))]
  have hw : (m.map (w1 b m)).sum = 0 :=
    w1_sum_zero_of w1 b m (fun j => by rw [hw1, if_pos h])
  have hq : cap m * qq m = 0 := by rw [hqq, if_pos h5, mul_zero]
  rw [hw, hq, hd1]
  split_ifs <;> norm_num
include hw1 hd1 hqq hcap in
private theorem mass_le_ts (b : Bool) (m : Multiset ℕ) (hts : isTS m)
    (h : ¬ (isDia m ∨ isSpade m ∨ isBigV m ∨ isReg m ∨ isSemiReg m)) :
    (m.map (w1 b m)).sum + d1 m + cap m * qq m ≤ 1 := by
  have hlead : ¬ (isDia m ∨ isSpade m ∨ isBigV m) := fun hh => h (by
    rcases hh with a | a | a
    exacts [Or.inl a, Or.inr (Or.inl a), Or.inr (Or.inr (Or.inl a))])
  have hw : (m.map (w1 b m)).sum = 0 :=
    w1_sum_zero_of w1 b m (fun j => by
      rw [hw1, if_neg hlead, if_neg (fun hh => h (Or.inr (Or.inr (Or.inr (Or.inl hh))))),
        if_neg (fun hh => h (Or.inr (Or.inr (Or.inr (Or.inr hh))))), if_pos hts])
  have hq : cap m * qq m = 1 := by
    rw [hqq, if_neg h, if_pos hts, hcap, if_neg h, if_pos hts]; norm_num
  rw [hw, hq, hd1, if_neg (fun hd => h (Or.inl hd))]
  norm_num
include hok hw1 in
private theorem w1_zero_excluded (b : Bool) (m : Multiset ℕ) (j : ℕ)
    (hnvl : isReg m → nv m ≠ j)
    (hj : j = 3 ∨ j = 4 ∨ j = 6 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 12) : w1 b m j = 0 := by
  have hnok : ¬ ok j := by rw [hok]; omega
  have hj11 : j ≠ 11 := by omega
  have hj13 : j ≠ 13 := by omega
  have hj7 : j ≠ 7 := by omega
  have hj5 : j ≠ 5 := by omega
  have hj19 : j ≠ 19 := by omega
  have hj13' : ¬ (13 ≤ j) := by omega
  rw [hw1]
  by_cases g1 : isDia m ∨ isSpade m ∨ isBigV m
  · rw [if_pos g1]
  rw [if_neg g1]
  by_cases g2 : isReg m
  · rw [if_pos g2, if_neg (Ne.symm (hnvl g2))]
  rw [if_neg g2]
  simp only [apply_ite (fun x : ℚ => x = 0)]
  simp [hj11, hj13, hj7, hj5, hj19, hj13', hnok]
include hreg hnv in
private theorem reg_count_one (m : Multiset ℕ) (hr : isReg m) : m.count (nv m) = 1 := by
  rw [hnv]
  split_ifs with h1 h2 h3
  · rw [h1, count_triple]; norm_num
  · obtain ⟨a, ha1, ha2, ha3, h⟩ := h2
    rw [h, count_triple]; split_ifs <;> omega
  · rcases h3 with h | h <;> (rw [h, count_triple]; norm_num)
  rcases (hreg m).1 hr with ⟨a, ha1, ha2, ha3, h⟩ | h | h | ⟨a, ha1, ha2, ha3, h⟩
    | ⟨a, ha1, ha2, ha3, h⟩ | ⟨a, ha1, ha2, ha3, h⟩ | ⟨a, ha1, ha2, ha3, h⟩ | ⟨a, ha1, ha2, h⟩
    | h | ⟨a, ha1, h⟩ | ⟨a, ha1, ha2, ha3, h⟩ | h | h | h | h | ⟨a, ha1, ha2, ha3, h⟩ | h
  · rw [h, sup_triple, count_triple]; split_ifs <;> omega
  · rw [h, sup_triple, count_triple]; norm_num
  · rw [h, sup_triple, count_triple]; norm_num
  · rw [h, sup_triple, count_triple]; split_ifs <;> omega
  · rw [h, sup_triple, count_triple]; split_ifs <;> omega
  · have ha12 : a ≠ 12 := by
      rintro rfl
      exact h1 (h.trans (by decide))
    rw [h, sup_triple, count_triple]; split_ifs <;> omega
  · rw [h, sup_triple, count_triple]; split_ifs <;> omega
  · rw [h, sup_triple, count_triple]; split_ifs <;> omega
  · rw [h, sup_triple, count_triple]; norm_num
  · rw [h, sup_triple, count_triple]; split_ifs <;> omega
  · exact absurd ⟨a, ha1, ha2, ha3, h⟩ h2
  · rw [h, sup_triple, count_triple]; norm_num
  · rw [h, sup_triple, count_triple]; norm_num
  · exact absurd (Or.inl h) h3
  · exact absurd (Or.inr h) h3
  · rw [h, sup_quad, count_quad]; split_ifs <;> omega
  · rw [h, sup_quad, count_quad]; norm_num
include hw1 hd1 hqq hcap in
private theorem mass_le_reg (b : Bool) (m : Multiset ℕ) (hr : isReg m)
    (hlead : ¬ (isDia m ∨ isSpade m ∨ isBigV m)) (hc : m.count (nv m) ≤ 1) :
    (m.map (w1 b m)).sum + d1 m + cap m * qq m ≤ 1 := by
  have h5 : isDia m ∨ isSpade m ∨ isBigV m ∨ isReg m ∨ isSemiReg m :=
    Or.inr (Or.inr (Or.inr (Or.inl hr)))
  have hq : cap m * qq m = 0 := by rw [hqq, if_pos h5, mul_zero]
  have hd : d1 m = 0 := by rw [hd1, if_neg (fun hdd => hlead (Or.inl hdd))]
  have hmap : m.map (w1 b m) = m.map (fun j => if j = nv m then (1 : ℚ) else 0) :=
    Multiset.map_congr rfl fun j _ => by rw [hw1, if_neg hlead, if_pos hr]
  have hcast : (m.count (nv m) : ℚ) ≤ 1 := by exact_mod_cast hc
  rw [hq, hd, hmap, sum_map_indicator]
  linarith
include hok hsemireg hw1 hd1 hqq hcap in
private theorem mass_le_semireg (b : Bool) (m : Multiset ℕ) (hsr : isSemiReg m)
    (hlead : ¬ (isDia m ∨ isSpade m ∨ isBigV m)) (hnr : ¬ isReg m) :
    (m.map (w1 b m)).sum + d1 m + cap m * qq m ≤ 1 := by
  have h5 : isDia m ∨ isSpade m ∨ isBigV m ∨ isReg m ∨ isSemiReg m :=
    Or.inr (Or.inr (Or.inr (Or.inr hsr)))
  have hq : cap m * qq m = 0 := by rw [hqq, if_pos h5, mul_zero]
  have hd : d1 m = 0 := by rw [hd1, if_neg (fun hdd => hlead (Or.inl hdd))]
  rw [hq, hd, add_zero, add_zero]
  have hbase : ∀ j, w1 b m j =
      (if m = {3, 5, 11} then (if j = 11 then 1/2 else 0)
       else if ∃ a, 20 ≤ a ∧ a ≤ 39 ∧ m = {3, 5, a} then (if 13 ≤ j then 1/2 else 0)
       else if m = {3, 11, 13} then
         (if j = 11 then (if b then 3/7 else 1/7)
          else if j = 13 then (if b then 4/7 else 6/7) else 0)
       else if m = {4, 5, 19} then (if j = 5 then 3/4 else if j = 19 then 1/4 else 0)
       else (if ok j then 1/2 else 0)) := fun j => by
    rw [hw1, if_neg hlead, if_neg hnr, if_pos hsr]
  have ho3 : ¬ ok 3 := by rw [hok]; omega
  have ho4 : ¬ ok 4 := by rw [hok]; omega
  have ho5 : ok 5 := by rw [hok]; omega
  have ho7 : ok 7 := by rw [hok]; omega
  have ho11 : ok 11 := by rw [hok]; omega
  rcases (hsemireg m).1 hsr with h | ⟨a, ha1, ha2, h⟩ | h | h | h | h | h | h | h
  · subst h
    rw [sum_triple_of 3 5 11 _ (fun j => if j = 11 then (1 : ℚ)/2 else 0)
      (fun j => by rw [hbase j, if_pos rfl])]
    norm_num
  · subst h
    have hne11 : ¬ (({3, 5, a} : Multiset ℕ) = {3, 5, 11}) := by
      intro hh
      obtain ⟨c1, c2, c3⟩ := triple_sorted 3 5 a 3 5 11 (by omega) (by omega) hh
      omega
    have hne1113 : ¬ (({3, 5, a} : Multiset ℕ) = {3, 11, 13}) := by
      intro hh
      obtain ⟨c1, c2, c3⟩ := triple_sorted 3 5 a 3 11 13 (by omega) (by omega) hh
      omega
    have hne4519 : ¬ (({3, 5, a} : Multiset ℕ) = {4, 5, 19}) := by
      intro hh
      obtain ⟨c1, c2, c3⟩ := triple_sorted 3 5 a 4 5 19 (by omega) (by omega) hh
      omega
    by_cases ha20 : 20 ≤ a
    · have hrow : ∃ a', 20 ≤ a' ∧ a' ≤ 39 ∧ ({3, 5, a} : Multiset ℕ) = {3, 5, a'} :=
        ⟨a, ha20, ha2, rfl⟩
      rw [sum_triple_of 3 5 a _ (fun j => if 13 ≤ j then (1 : ℚ)/2 else 0)
        (fun j => by rw [hbase j, if_neg hne11, if_pos hrow])]
      have h13 : (13 : ℕ) ≤ a := by omega
      norm_num [h13]
    · have hnrow : ¬ ∃ a', 20 ≤ a' ∧ a' ≤ 39 ∧ ({3, 5, a} : Multiset ℕ) = {3, 5, a'} := by
        rintro ⟨a', h1', h2', hh⟩
        obtain ⟨c1, c2, c3⟩ := triple_sorted 3 5 a 3 5 a' (by omega) (by omega) hh
        omega
      rw [sum_triple_of 3 5 a _ (fun j => if ok j then (1 : ℚ)/2 else 0)
        (fun j => by rw [hbase j, if_neg hne11, if_neg hnrow, if_neg hne1113, if_neg hne4519])]
      have hoa : ok a := by rw [hok]; omega
      rw [if_neg ho3, if_pos ho5, if_pos hoa]
      norm_num
  · subst h
    have hnrow : ¬ ∃ a', 20 ≤ a' ∧ a' ≤ 39 ∧ ({3, 11, 11} : Multiset ℕ) = {3, 5, a'} := by
      rintro ⟨a', h1', h2', hh⟩
      obtain ⟨c1, c2, c3⟩ := triple_sorted 3 11 11 3 5 a' (by omega) (by omega) hh
      omega
    rw [sum_triple_of 3 11 11 _ (fun j => if ok j then (1 : ℚ)/2 else 0)
      (fun j => by
        rw [hbase j, if_neg (by decide), if_neg hnrow, if_neg (by decide), if_neg (by decide)])]
    rw [if_neg ho3, if_pos ho11]
    norm_num
  · subst h
    have hnrow : ¬ ∃ a', 20 ≤ a' ∧ a' ≤ 39 ∧ ({3, 11, 13} : Multiset ℕ) = {3, 5, a'} := by
      rintro ⟨a', h1', h2', hh⟩
      obtain ⟨c1, c2, c3⟩ := triple_sorted 3 11 13 3 5 a' (by omega) (by omega) hh
      omega
    rw [sum_triple_of 3 11 13 _
      (fun j => if j = 11 then (if b then (3 : ℚ)/7 else 1/7)
        else if j = 13 then (if b then (4 : ℚ)/7 else 6/7) else 0)
      (fun j => by rw [hbase j, if_neg (by decide), if_neg hnrow, if_pos rfl])]
    cases b <;> norm_num
  · subst h
    have hnrow : ¬ ∃ a', 20 ≤ a' ∧ a' ≤ 39 ∧ ({4, 5, 5} : Multiset ℕ) = {3, 5, a'} := by
      rintro ⟨a', h1', h2', hh⟩
      obtain ⟨c1, c2, c3⟩ := triple_sorted 4 5 5 3 5 a' (by omega) (by omega) hh
      omega
    rw [sum_triple_of 4 5 5 _ (fun j => if ok j then (1 : ℚ)/2 else 0)
      (fun j => by
        rw [hbase j, if_neg (by decide), if_neg hnrow, if_neg (by decide), if_neg (by decide)])]
    rw [if_neg ho4, if_pos ho5]
    norm_num
  · subst h
    have hnrow : ¬ ∃ a', 20 ≤ a' ∧ a' ≤ 39 ∧ ({4, 5, 7} : Multiset ℕ) = {3, 5, a'} := by
      rintro ⟨a', h1', h2', hh⟩
      obtain ⟨c1, c2, c3⟩ := triple_sorted 4 5 7 3 5 a' (by omega) (by omega) hh
      omega
    rw [sum_triple_of 4 5 7 _ (fun j => if ok j then (1 : ℚ)/2 else 0)
      (fun j => by
        rw [hbase j, if_neg (by decide), if_neg hnrow, if_neg (by decide), if_neg (by decide)])]
    rw [if_neg ho4, if_pos ho5, if_pos ho7]
    norm_num
  · subst h
    have hnrow : ¬ ∃ a', 20 ≤ a' ∧ a' ≤ 39 ∧ ({4, 5, 11} : Multiset ℕ) = {3, 5, a'} := by
      rintro ⟨a', h1', h2', hh⟩
      obtain ⟨c1, c2, c3⟩ := triple_sorted 4 5 11 3 5 a' (by omega) (by omega) hh
      omega
    rw [sum_triple_of 4 5 11 _ (fun j => if ok j then (1 : ℚ)/2 else 0)
      (fun j => by
        rw [hbase j, if_neg (by decide), if_neg hnrow, if_neg (by decide), if_neg (by decide)])]
    rw [if_neg ho4, if_pos ho5, if_pos ho11]
    norm_num
  · subst h
    have hnrow : ¬ ∃ a', 20 ≤ a' ∧ a' ≤ 39 ∧ ({4, 5, 19} : Multiset ℕ) = {3, 5, a'} := by
      rintro ⟨a', h1', h2', hh⟩
      obtain ⟨c1, c2, c3⟩ := triple_sorted 4 5 19 3 5 a' (by omega) (by omega) hh
      omega
    rw [sum_triple_of 4 5 19 _
      (fun j => if j = 5 then (3 : ℚ)/4 else if j = 19 then (1 : ℚ)/4 else 0)
      (fun j => by
        rw [hbase j, if_neg (by decide), if_neg hnrow, if_neg (by decide), if_pos rfl])]
    norm_num
  · subst h
    have hnrow : ¬ ∃ a', 20 ≤ a' ∧ a' ≤ 39 ∧ ({4, 7, 7} : Multiset ℕ) = {3, 5, a'} := by
      rintro ⟨a', h1', h2', hh⟩
      obtain ⟨c1, c2, c3⟩ := triple_sorted 4 7 7 3 5 a' (by omega) (by omega) hh
      omega
    rw [sum_triple_of 4 7 7 _ (fun j => if ok j then (1 : ℚ)/2 else 0)
      (fun j => by
        rw [hbase j, if_neg (by decide), if_neg hnrow, if_neg (by decide), if_neg (by decide)])]
    rw [if_neg ho4, if_pos ho7]
    norm_num
include hqq hcap in
private theorem capqq_le_one (m : Multiset ℕ) : cap m * qq m ≤ 1 := by
  have hq1 : qq m ≤ 1 := by
    rw [hqq]
    simp only [apply_ite (fun x : ℚ => x ≤ 1)]
    norm_num
  rw [hcap]
  split_ifs with c0 c1 c2
  · rw [zero_mul]; norm_num
  · have hv : qq m = 1/3 := by rw [hqq, if_neg c0, if_pos c1]
    rw [hv]; norm_num
  · have hhalf : qq m ≤ 1/2 := by
      rcases c2 with h | h | h | h
      · subst h
        rw [hqq, if_neg c0, if_neg c1, if_neg (by decide), if_neg (by decide), if_pos rfl]
      · subst h
        rw [hqq, if_neg c0, if_neg c1, if_neg (by decide), if_neg (by decide), if_neg (by decide),
          if_neg (by decide), if_neg (not_exists_triple_quad 3 3 3 11 3 4), if_neg (by decide),
          if_neg (by decide),
          if_neg (by
            rintro (hh | hh | hh)
            exacts [absurd hh (by decide), absurd hh (by decide),
              not_exists_pair_quad 3 3 3 11 hh]),
          if_neg (by decide), if_pos rfl]
        norm_num
      · subst h
        rw [hqq, if_neg c0, if_neg c1, if_neg (by decide), if_neg (by decide), if_neg (by decide),
          if_neg (by decide), if_neg (not_exists_triple_quad 3 3 3 12 3 4), if_neg (by decide),
          if_neg (by decide),
          if_neg (by
            rintro (hh | hh | hh)
            exacts [absurd hh (by decide), absurd hh (by decide),
              not_exists_pair_quad 3 3 3 12 hh]),
          if_neg (by decide), if_neg (by decide), if_pos rfl]
      · subst h
        rw [hqq, if_neg c0, if_neg c1, if_neg (by decide), if_neg (by decide), if_neg (by decide),
          if_neg (by decide), if_neg (not_exists_triple_quad 3 3 4 6 3 4), if_neg (by decide),
          if_neg (by decide),
          if_neg (by
            rintro (hh | hh | hh)
            exacts [absurd hh (by decide), absurd hh (by decide),
              not_exists_pair_quad 3 3 4 6 hh]),
          if_neg (by decide), if_neg (by decide), if_neg (by decide),
          if_neg (by
            rintro ⟨a, h1, h2, hh⟩
            interval_cases a <;> exact absurd hh (by decide)),
          if_pos (Or.inr rfl)]
    linarith
  · linarith
include hd1 in
private theorem mass_le_of_w1_zero (b : Bool) (m : Multiset ℕ) (hz : ∀ j, w1 b m j = 0)
    (hnd : ¬ isDia m) (hcq : cap m * qq m ≤ 1) :
    (m.map (w1 b m)).sum + d1 m + cap m * qq m ≤ 1 := by
  have hw : (m.map (w1 b m)).sum = 0 := by
    have hmap : m.map (w1 b m) = m.map (fun _ => (0 : ℚ)) :=
      Multiset.map_congr rfl fun j _ => hz j
    rw [hmap]; simp
  rw [hw, hd1, if_neg hnd]
  linarith
include hw1 in
private theorem w1_zero_special (b : Bool) (m : Multiset ℕ)
    (h : ¬ (isDia m ∨ isSpade m ∨ isBigV m ∨ isReg m ∨ isSemiReg m)) (hts : ¬ isTS m)
    (h1 : m ≠ {3, 3, 11}) (h2 : m ≠ {3, 3, 3, 11}) (h3 : m ≠ {3, 3, 4, 7})
    (h4 : m ≠ {3, 3, 4, 5}) (h5 : m ≠ {4, 5, 6}) (h6 : m ≠ {3, 7, 8}) (h7 : m ≠ {3, 7, 9})
    (h8 : ∀ a, m = {3, 4, a} → (a = 6 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 12)) (j : ℕ) :
    w1 b m j = 0 := by
  have hlead : ¬ (isDia m ∨ isSpade m ∨ isBigV m) := fun hh => h (by
    rcases hh with a | a | a
    exacts [Or.inl a, Or.inr (Or.inl a), Or.inr (Or.inr (Or.inl a))])
  have hbase : w1 b m j =
      (if m = {3, 4, 6} ∨ m = {3, 4, 8} ∨ m = {3, 4, 9} ∨ m = {3, 4, 10} ∨ m = {3, 4, 12}
         then 0
       else if ∃ a, m = {3, 4, a} then (if ok j then 1/2 else 0)
       else 0) := by
    rw [hw1, if_neg hlead, if_neg (fun hh => h (Or.inr (Or.inr (Or.inr (Or.inl hh))))),
      if_neg (fun hh => h (Or.inr (Or.inr (Or.inr (Or.inr hh))))), if_neg hts,
      if_neg h1, if_neg h2, if_neg h3, if_neg (not_or_intro h4 h5), if_neg (not_or_intro h6 h7)]
  rw [hbase]
  by_cases hw6 : m = {3, 4, 6} ∨ m = {3, 4, 8} ∨ m = {3, 4, 9} ∨ m = {3, 4, 10}
      ∨ m = {3, 4, 12}
  · rw [if_pos hw6]
  · have hno : ¬ ∃ a, m = {3, 4, a} := by
      rintro ⟨a, ha⟩
      rcases h8 a ha with rfl | rfl | rfl | rfl | rfl
      exacts [hw6 (Or.inl ha), hw6 (Or.inr (Or.inl ha)), hw6 (Or.inr (Or.inr (Or.inl ha))),
        hw6 (Or.inr (Or.inr (Or.inr (Or.inl ha)))),
        hw6 (Or.inr (Or.inr (Or.inr (Or.inr ha))))]
    rw [if_neg hw6, if_neg hno]
include hok hw1 hd1 hqq hcap in
private theorem mass_le_special (b : Bool) (m : Multiset ℕ)
    (h : ¬ (isDia m ∨ isSpade m ∨ isBigV m ∨ isReg m ∨ isSemiReg m)) (hts : ¬ isTS m)
    (hm : m = {3, 3, 11} ∨ m = {3, 3, 3, 11} ∨ m = {3, 3, 4, 7} ∨ m = {3, 3, 4, 5}
      ∨ m = {4, 5, 6} ∨ m = {3, 7, 8} ∨ m = {3, 7, 9}
      ∨ (∃ a, a ≠ 6 ∧ a ≠ 8 ∧ a ≠ 9 ∧ a ≠ 10 ∧ a ≠ 12 ∧ m = {3, 4, a})) :
    (m.map (w1 b m)).sum + d1 m + cap m * qq m ≤ 1 := by
  have hlead : ¬ (isDia m ∨ isSpade m ∨ isBigV m) := fun hh => h (by
    rcases hh with a | a | a
    exacts [Or.inl a, Or.inr (Or.inl a), Or.inr (Or.inr (Or.inl a))])
  have hd : d1 m = 0 := by rw [hd1, if_neg (fun hdd => hlead (Or.inl hdd))]
  have hbase : ∀ j, w1 b m j =
      (if m = {3, 3, 11} then (if j = 11 then 1/2 else 0)
       else if m = {3, 3, 3, 11} then (if j = 11 then 1/3 else 0)
       else if m = {3, 3, 4, 7} then (if j = 7 then 1/2 else 0)
       else if m = {3, 3, 4, 5} ∨ m = {4, 5, 6} then (if j = 5 then 1/2 else 0)
       else if m = {3, 7, 8} ∨ m = {3, 7, 9} then (if j = 7 then 1/2 else 0)
       else if m = {3, 4, 6} ∨ m = {3, 4, 8} ∨ m = {3, 4, 9} ∨ m = {3, 4, 10} ∨ m = {3, 4, 12}
         then 0
       else if ∃ a, m = {3, 4, a} then (if ok j then 1/2 else 0)
       else 0) := fun j => by
    rw [hw1, if_neg hlead, if_neg (fun hh => h (Or.inr (Or.inr (Or.inr (Or.inl hh))))),
      if_neg (fun hh => h (Or.inr (Or.inr (Or.inr (Or.inr hh))))), if_neg hts]
  have hqbase : qq m =
      (if m = {3, 3, 11} then 1/2
       else if m = {3, 3, 12} then 1
       else if m = {3, 4, 6} then 1/2
       else if m = {3, 4, 8} ∨ m = {3, 4, 9} ∨ m = {3, 4, 10} ∨ m = {3, 4, 12} then 1
       else if ∃ a, m = {3, 4, a} then 1/2
       else if m = {3, 6, 7} then 1
       else if m = {3, 7, 8} ∨ m = {3, 7, 9} then 1/2
       else if m = {3, 7, 7} ∨ m = {3, 7, 10} ∨ (∃ a b, 8 ≤ a ∧ a ≤ b ∧ b ≤ 10 ∧ m = {3, a, b})
         then 1
       else if m = {4, 5, 6} then 1/2
       else if m = {3, 3, 3, 11} then 1/3
       else if m = {3, 3, 3, 12} then 1/2
       else if ∃ a, 5 ≤ a ∧ a ≤ 10 ∧ m = {3, 3, 3, a} then 1
       else if m = {3, 3, 4, 5} ∨ m = {3, 3, 4, 6} then 1/2
       else if m = {3, 3, 4, 7} then 1/2
       else if m = {3, 4, 4, 5} then 1
       else if m = {3, 3, 3, 3, 5} then 1
       else 0) := by
    rw [hqq, if_neg h, if_neg hts]
  have hcbase : cap m =
      (if m = {3, 4, 6} ∨ m = {3, 3, 3, 11} ∨ m = {3, 3, 3, 12} ∨ m = {3, 3, 4, 6} then 2
       else 1) := by
    rw [hcap, if_neg h, if_neg hts]
  rw [hd, add_zero]
  rcases hm with hh | hh | hh | hh | hh | hh | hh | ⟨a, a6, a8, a9, a10, a12, hh⟩
  · subst hh
    have hqv : qq ({3, 3, 11} : Multiset ℕ) = 1/2 := by rw [hqbase, if_pos rfl]
    have hcv : cap ({3, 3, 11} : Multiset ℕ) = 1 := by rw [hcbase, if_neg (by decide)]
    rw [sum_triple_of 3 3 11 _ (fun j => if j = 11 then (1 : ℚ)/2 else 0)
      (fun j => by rw [hbase j, if_pos rfl]), hqv, hcv]
    norm_num
  · subst hh
    have hqv : qq ({3, 3, 3, 11} : Multiset ℕ) = 1/3 := by
      rw [hqbase, if_neg (by decide), if_neg (by decide), if_neg (by decide),
        if_neg (by decide),
        if_neg (not_exists_triple_quad 3 3 3 11 3 4), if_neg (by decide), if_neg (by decide),
        if_neg (by
          rintro (hx | hx | hx)
          exacts [absurd hx (by decide), absurd hx (by decide),
            not_exists_pair_quad 3 3 3 11 hx]),
        if_neg (by decide), if_pos rfl]
    have hcv : cap ({3, 3, 3, 11} : Multiset ℕ) = 2 := by
      rw [hcbase, if_pos (Or.inr (Or.inl rfl))]
    rw [sum_quad_of 3 3 3 11 _ (fun j => if j = 11 then (1 : ℚ)/3 else 0)
      (fun j => by rw [hbase j, if_neg (by decide), if_pos rfl]), hqv, hcv]
    norm_num
  · subst hh
    have hqv : qq ({3, 3, 4, 7} : Multiset ℕ) = 1/2 := by
      rw [hqbase, if_neg (by decide), if_neg (by decide), if_neg (by decide),
        if_neg (by decide),
        if_neg (not_exists_triple_quad 3 3 4 7 3 4), if_neg (by decide), if_neg (by decide),
        if_neg (by
          rintro (hx | hx | hx)
          exacts [absurd hx (by decide), absurd hx (by decide),
            not_exists_pair_quad 3 3 4 7 hx]),
        if_neg (by decide), if_neg (by decide), if_neg (by decide),
        if_neg (by
          rintro ⟨c, hc1, hc2, hx⟩
          interval_cases c <;> exact absurd hx (by decide)),
        if_neg (by decide), if_pos rfl]
    have hcv : cap ({3, 3, 4, 7} : Multiset ℕ) = 1 := by rw [hcbase, if_neg (by decide)]
    rw [sum_quad_of 3 3 4 7 _ (fun j => if j = 7 then (1 : ℚ)/2 else 0)
      (fun j => by rw [hbase j, if_neg (by decide), if_neg (by decide), if_pos rfl]), hqv, hcv]
    norm_num
  · subst hh
    have hqv : qq ({3, 3, 4, 5} : Multiset ℕ) = 1/2 := by
      rw [hqbase, if_neg (by decide), if_neg (by decide), if_neg (by decide),
        if_neg (by decide),
        if_neg (not_exists_triple_quad 3 3 4 5 3 4), if_neg (by decide), if_neg (by decide),
        if_neg (by
          rintro (hx | hx | hx)
          exacts [absurd hx (by decide), absurd hx (by decide),
            not_exists_pair_quad 3 3 4 5 hx]),
        if_neg (by decide), if_neg (by decide), if_neg (by decide),
        if_neg (by
          rintro ⟨c, hc1, hc2, hx⟩
          interval_cases c <;> exact absurd hx (by decide)),
        if_pos (Or.inl rfl)]
    have hcv : cap ({3, 3, 4, 5} : Multiset ℕ) = 1 := by rw [hcbase, if_neg (by decide)]
    rw [sum_quad_of 3 3 4 5 _ (fun j => if j = 5 then (1 : ℚ)/2 else 0)
      (fun j => by
        rw [hbase j, if_neg (by decide), if_neg (by decide), if_neg (by decide),
          if_pos (Or.inl rfl)]), hqv, hcv]
    norm_num
  · subst hh
    have hq5 : ¬ ∃ c, ({4, 5, 6} : Multiset ℕ) = {3, 4, c} := by
      rintro ⟨c, hx⟩
      obtain ⟨c1, c2, c3⟩ := triple_sorted 4 5 6 3 4 c (by omega) (by omega) hx
      omega
    have hq8 : ¬ (({4, 5, 6} : Multiset ℕ) = {3, 7, 7} ∨ ({4, 5, 6} : Multiset ℕ) = {3, 7, 10}
        ∨ (∃ c d, 8 ≤ c ∧ c ≤ d ∧ d ≤ 10 ∧ ({4, 5, 6} : Multiset ℕ) = {3, c, d})) := by
      rintro (hx | hx | ⟨c, d, hc1, hc2, hc3, hx⟩)
      · exact absurd hx (by decide)
      · exact absurd hx (by decide)
      · obtain ⟨e1, e2, e3⟩ := triple_sorted 4 5 6 3 c d (by omega) (by omega) hx
        omega
    have hqv : qq ({4, 5, 6} : Multiset ℕ) = 1/2 := by
      rw [hqbase, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
        if_neg hq5, if_neg (by decide), if_neg (by decide), if_neg hq8, if_pos rfl]
    have hcv : cap ({4, 5, 6} : Multiset ℕ) = 1 := by rw [hcbase, if_neg (by decide)]
    rw [sum_triple_of 4 5 6 _ (fun j => if j = 5 then (1 : ℚ)/2 else 0)
      (fun j => by
        rw [hbase j, if_neg (by decide), if_neg (by decide), if_neg (by decide),
          if_pos (Or.inr rfl)]), hqv, hcv]
    norm_num
  · subst hh
    have hq5 : ¬ ∃ c, ({3, 7, 8} : Multiset ℕ) = {3, 4, c} := by
      rintro ⟨c, hx⟩
      obtain ⟨c1, c2, c3⟩ := triple_sorted 3 7 8 3 4 c (by omega) (by omega) hx
      omega
    have hqv : qq ({3, 7, 8} : Multiset ℕ) = 1/2 := by
      rw [hqbase, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
        if_neg hq5, if_neg (by decide), if_pos (Or.inl rfl)]
    have hcv : cap ({3, 7, 8} : Multiset ℕ) = 1 := by rw [hcbase, if_neg (by decide)]
    rw [sum_triple_of 3 7 8 _ (fun j => if j = 7 then (1 : ℚ)/2 else 0)
      (fun j => by
        rw [hbase j, if_neg (by decide), if_neg (by decide), if_neg (by decide),
          if_neg (by decide), if_pos (Or.inl rfl)]), hqv, hcv]
    norm_num
  · subst hh
    have hq5 : ¬ ∃ c, ({3, 7, 9} : Multiset ℕ) = {3, 4, c} := by
      rintro ⟨c, hx⟩
      obtain ⟨c1, c2, c3⟩ := triple_sorted 3 7 9 3 4 c (by omega) (by omega) hx
      omega
    have hqv : qq ({3, 7, 9} : Multiset ℕ) = 1/2 := by
      rw [hqbase, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
        if_neg hq5, if_neg (by decide), if_pos (Or.inr rfl)]
    have hcv : cap ({3, 7, 9} : Multiset ℕ) = 1 := by rw [hcbase, if_neg (by decide)]
    rw [sum_triple_of 3 7 9 _ (fun j => if j = 7 then (1 : ℚ)/2 else 0)
      (fun j => by
        rw [hbase j, if_neg (by decide), if_neg (by decide), if_neg (by decide),
          if_neg (by decide), if_pos (Or.inr rfl)]), hqv, hcv]
    norm_num
  · subst hh
    have hsum : ∀ c : ℕ, ({3, 4, a} : Multiset ℕ) = {3, 4, c} → a = c := fun c hx => by
      have := (triple_facts 3 4 a 3 4 c hx).1; omega
    have hne346 : ({3, 4, a} : Multiset ℕ) ≠ {3, 4, 6} := fun hx => a6 (hsum 6 hx)
    have hne1 : ({3, 4, a} : Multiset ℕ) ≠ {3, 3, 11} := by
      intro hx
      have := (triple_facts 3 4 a 3 3 11 hx).2.2.1
      omega
    have hne2 : ({3, 4, a} : Multiset ℕ) ≠ {3, 3, 12} := by
      intro hx
      have := (triple_facts 3 4 a 3 3 12 hx).2.2.1
      omega
    have hne456 : ({3, 4, a} : Multiset ℕ) ≠ {4, 5, 6} := by
      intro hx
      have := (triple_facts 3 4 a 4 5 6 hx).2.1
      omega
    have hne378 : ({3, 4, a} : Multiset ℕ) ≠ {3, 7, 8} := by
      intro hx
      have := (triple_facts 3 4 a 3 7 8 hx).2.2.1
      omega
    have hne379 : ({3, 4, a} : Multiset ℕ) ≠ {3, 7, 9} := by
      intro hx
      have := (triple_facts 3 4 a 3 7 9 hx).2.2.1
      omega
    have hrow : ∃ c, ({3, 4, a} : Multiset ℕ) = {3, 4, c} := ⟨a, rfl⟩
    have hw6 : ¬ (({3, 4, a} : Multiset ℕ) = {3, 4, 6} ∨ ({3, 4, a} : Multiset ℕ) = {3, 4, 8}
        ∨ ({3, 4, a} : Multiset ℕ) = {3, 4, 9} ∨ ({3, 4, a} : Multiset ℕ) = {3, 4, 10}
        ∨ ({3, 4, a} : Multiset ℕ) = {3, 4, 12}) := by
      rintro (hx | hx | hx | hx | hx)
      exacts [a6 (hsum 6 hx), a8 (hsum 8 hx), a9 (hsum 9 hx), a10 (hsum 10 hx),
        a12 (hsum 12 hx)]
    have hq4 : ¬ (({3, 4, a} : Multiset ℕ) = {3, 4, 8} ∨ ({3, 4, a} : Multiset ℕ) = {3, 4, 9}
        ∨ ({3, 4, a} : Multiset ℕ) = {3, 4, 10} ∨ ({3, 4, a} : Multiset ℕ) = {3, 4, 12}) := by
      rintro (hx | hx | hx | hx)
      exacts [a8 (hsum 8 hx), a9 (hsum 9 hx), a10 (hsum 10 hx), a12 (hsum 12 hx)]
    have hcnot : ¬ (({3, 4, a} : Multiset ℕ) = {3, 4, 6} ∨ ({3, 4, a} : Multiset ℕ) = {3, 3, 3, 11}
        ∨ ({3, 4, a} : Multiset ℕ) = {3, 3, 3, 12}
        ∨ ({3, 4, a} : Multiset ℕ) = {3, 3, 4, 6}) := by
      rintro (hx | hx | hx | hx)
      exacts [hne346 hx, triple_ne_quad 3 4 a 3 3 3 11 hx, triple_ne_quad 3 4 a 3 3 3 12 hx,
        triple_ne_quad 3 4 a 3 3 4 6 hx]
    have hqv : qq ({3, 4, a} : Multiset ℕ) = 1/2 := by
      rw [hqbase, if_neg hne1, if_neg hne2, if_neg hne346, if_neg hq4, if_pos hrow]
    have hcv : cap ({3, 4, a} : Multiset ℕ) = 1 := by rw [hcbase, if_neg hcnot]
    have ho3 : ¬ ok 3 := by rw [hok]; omega
    have ho4 : ¬ ok 4 := by rw [hok]; omega
    rw [sum_triple_of 3 4 a _ (fun j => if ok j then (1 : ℚ)/2 else 0)
      (fun j => by
        rw [hbase j, if_neg hne1, if_neg (triple_ne_quad 3 4 a 3 3 3 11),
          if_neg (triple_ne_quad 3 4 a 3 3 4 7),
          if_neg (not_or_intro (triple_ne_quad 3 4 a 3 3 4 5) hne456),
          if_neg (not_or_intro hne378 hne379), if_neg hw6, if_pos hrow]),
      hqv, hcv, if_neg ho3, if_neg ho4]
    split_ifs <;> norm_num
private theorem slot_sum_eq (r : Equiv.Perm G.Dart) (v : Fin n) (m : Multiset ℕ) (f : ℕ → ℚ)
    (hm : Multiset.map (faceSize r)
      (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val = m) :
    (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), f (faceSize r d))
      = (m.map f).sum := by
  rw [← hm, Multiset.map_map]
  rfl
include hd1 in
private theorem d1_nonneg (m : Multiset ℕ) : 0 ≤ d1 m := by
  rw [hd1]; split_ifs <;> norm_num
include hok hdia hbigv hspade hreg hsemireg hts hnv hw1 hd1 hqq hcap in
private theorem mass_le_all (b : Bool) (m : Multiset ℕ) :
    (m.map (w1 b m)).sum + d1 m + cap m * qq m ≤ 1 := by
  classical
  by_cases hlead : isDia m ∨ isSpade m ∨ isBigV m
  · exact mass_le_lead (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
      (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (d1 := d1)
      (qq := qq) (cap := cap) (hw1 := hw1) (hd1 := hd1) (hqq := hqq) (hcap := hcap) (b := b)
      (m := m) (h := hlead)
  by_cases hr : isReg m
  · exact mass_le_reg (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
      (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (d1 := d1)
      (qq := qq) (cap := cap) (hw1 := hw1) (hd1 := hd1) (hqq := hqq) (hcap := hcap) (b := b)
      (m := m) (hr := hr) (hlead := hlead)
      (hc := (reg_count_one (isReg := isReg) (nv := nv) (hreg := hreg) (hnv := hnv)
        (m := m) (hr := hr)).le)
  by_cases hsr : isSemiReg m
  · exact mass_le_semireg (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
      (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1)
      (d1 := d1) (qq := qq) (cap := cap) (hok := hok) (hsemireg := hsemireg) (hw1 := hw1)
      (hd1 := hd1) (hqq := hqq) (hcap := hcap) (b := b) (m := m) (hsr := hsr) (hlead := hlead)
      (hnr := hr)
  have h5 : ¬ (isDia m ∨ isSpade m ∨ isBigV m ∨ isReg m ∨ isSemiReg m) := by
    rintro (a | a | a | a | a)
    exacts [hlead (Or.inl a), hlead (Or.inr (Or.inl a)), hlead (Or.inr (Or.inr a)), hr a, hsr a]
  by_cases hts' : isTS m
  · exact mass_le_ts (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
      (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (d1 := d1)
      (qq := qq) (cap := cap) (hw1 := hw1) (hd1 := hd1) (hqq := hqq) (hcap := hcap) (b := b)
      (m := m) (hts := hts') (h := h5)
  by_cases hx : m = ({3, 3, 11} : Multiset ℕ) ∨ m = {3, 3, 3, 11} ∨ m = {3, 3, 4, 7}
      ∨ m = {3, 3, 4, 5} ∨ m = {4, 5, 6} ∨ m = {3, 7, 8} ∨ m = {3, 7, 9}
      ∨ (∃ a, a ≠ 6 ∧ a ≠ 8 ∧ a ≠ 9 ∧ a ≠ 10 ∧ a ≠ 12 ∧ m = {3, 4, a})
  · exact mass_le_special (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
      (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1)
      (d1 := d1) (qq := qq) (cap := cap) (hok := hok) (hw1 := hw1) (hd1 := hd1) (hqq := hqq)
      (hcap := hcap) (b := b) (m := m) (h := h5) (hts := hts') (hm := hx)
  · refine mass_le_of_w1_zero (isDia := isDia) (w1 := w1) (d1 := d1) (qq := qq) (cap := cap)
      (hd1 := hd1) (b := b) (m := m) (hz := ?_) (hnd := fun hd => hlead (Or.inl hd))
      (hcq := capqq_le_one (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
        (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (qq := qq) (cap := cap)
        (hqq := hqq) (hcap := hcap) (m := m))
    intro j
    refine w1_zero_special (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
      (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1)
      (hw1 := hw1) (b := b) (m := m) (h := h5) (hts := hts') (h1 := fun hc => hx (Or.inl hc))
      (h2 := fun hc => hx (Or.inr (Or.inl hc)))
      (h3 := fun hc => hx (Or.inr (Or.inr (Or.inl hc))))
      (h4 := fun hc => hx (Or.inr (Or.inr (Or.inr (Or.inl hc)))))
      (h5 := fun hc => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc))))))
      (h6 := fun hc => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc)))))))
      (h7 := fun hc => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc))))))))
      (h8 := ?_) (j := j)
    intro a ha
    by_contra hc
    refine hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, ?_, ?_, ?_, ?_, ?_,
      ha⟩)))))))
    exacts [fun h => hc (by omega), fun h => hc (by omega), fun h => hc (by omega),
      fun h => hc (by omega), fun h => hc (by omega)]
include hdia hbigv hspade hreg hsemireg hts hok hw1 in
private theorem w1_3419 (b : Bool) : w1 b ({3, 4, 19} : Multiset ℕ) 19 = 1/2 := by
  have hnd : ¬ isDia ({3, 4, 19} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h' <;> exact absurd h' (by decide)
  have hnb : ¬ isBigV ({3, 4, 19} : Multiset ℕ) := fun h => by
    obtain ⟨N, hN, h42⟩ := (hbigv _).1 h
    rw [mem_triple] at hN; omega
  have hns : ¬ isSpade ({3, 4, 19} : Multiset ℕ) := fun h => by
    have := spade_numeric 3 4 19 (by omega) (by omega) ((hspade _).1 h); omega
  have hnr : ¬ isReg ({3, 4, 19} : Multiset ℕ) := fun h => by
    have := reg_numeric 3 4 19 (by omega) (by omega) ((hreg _).1 h); omega
  have hnsr : ¬ isSemiReg ({3, 4, 19} : Multiset ℕ) := fun h => by
    have := semireg_numeric 3 4 19 (by omega) (by omega) ((hsemireg _).1 h); omega
  have hnts : ¬ isTS ({3, 4, 19} : Multiset ℕ) := fun h => by
    have := (hts _).1 h 19 (by simp); omega
  rw [hw1, if_neg (by rintro (h | h | h); exacts [hnd h, hns h, hnb h]), if_neg hnr,
    if_neg hnsr, if_neg hnts, if_neg (by decide), if_neg (triple_ne_quad 3 4 19 3 3 3 11),
    if_neg (triple_ne_quad 3 4 19 3 3 4 7),
    if_neg (by rintro (h | h); exacts [triple_ne_quad 3 4 19 3 3 4 5 h, absurd h (by decide)]),
    if_neg (by decide), if_neg (by decide), if_pos ⟨19, rfl⟩,
    if_pos ((hok 19).2 (by omega))]
include hdia hbigv hspade hreg hsemireg hok hw1 in
private theorem w1_3519 (b : Bool) : w1 b ({3, 5, 19} : Multiset ℕ) 19 = 1/2 := by
  have hnd : ¬ isDia ({3, 5, 19} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h' <;> exact absurd h' (by decide)
  have hnb : ¬ isBigV ({3, 5, 19} : Multiset ℕ) := fun h => by
    obtain ⟨N, hN, h42⟩ := (hbigv _).1 h
    rw [mem_triple] at hN; omega
  have hns : ¬ isSpade ({3, 5, 19} : Multiset ℕ) := fun h => by
    have := spade_numeric 3 5 19 (by omega) (by omega) ((hspade _).1 h); omega
  have hnr : ¬ isReg ({3, 5, 19} : Multiset ℕ) := fun h => by
    have := reg_numeric 3 5 19 (by omega) (by omega) ((hreg _).1 h); omega
  have hsr : isSemiReg ({3, 5, 19} : Multiset ℕ) :=
    (hsemireg _).2 (Or.inr (Or.inl ⟨19, by omega, by omega, rfl⟩))
  have h2039 : ¬ ∃ a, 20 ≤ a ∧ a ≤ 39 ∧ ({3, 5, 19} : Multiset ℕ) = {3, 5, a} := by
    rintro ⟨a, ha1, ha2, h⟩
    obtain ⟨c1, c2, c3⟩ := triple_sorted 3 5 19 3 5 a (by omega) (by omega) h
    omega
  rw [hw1, if_neg (by rintro (h | h | h); exacts [hnd h, hns h, hnb h]), if_neg hnr,
    if_pos hsr, if_neg (by decide), if_neg h2039, if_neg (by decide), if_neg (by decide),
    if_pos ((hok 19).2 (by omega))]
include hdia hbigv hspade hreg hnv hw1 in
private theorem w1_4419 (b : Bool) : w1 b ({4, 4, 19} : Multiset ℕ) 19 = 1 := by
  have hnd : ¬ isDia ({4, 4, 19} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h' <;> exact absurd h' (by decide)
  have hnb : ¬ isBigV ({4, 4, 19} : Multiset ℕ) := fun h => by
    obtain ⟨N, hN, h42⟩ := (hbigv _).1 h
    rw [mem_triple] at hN; omega
  have hns : ¬ isSpade ({4, 4, 19} : Multiset ℕ) := fun h => by
    have := spade_numeric 4 4 19 (by omega) (by omega) ((hspade _).1 h); omega
  have hr : isReg ({4, 4, 19} : Multiset ℕ) := by
    refine (hreg _).2 ?_
    iterate 9 refine Or.inr ?_
    exact Or.inl ⟨19, by omega, rfl⟩
  have h45 : ¬ ∃ a, 8 ≤ a ∧ a ≤ 18 ∧ a ≠ 11 ∧ ({4, 4, 19} : Multiset ℕ) = {4, 5, a} := by
    rintro ⟨a, ha1, ha2, ha3, h⟩
    obtain ⟨c1, c2, c3⟩ := triple_sorted 4 4 19 4 5 a (by omega) (by omega) h
    omega
  have hnvv : nv ({4, 4, 19} : Multiset ℕ) = 19 := by
    rw [hnv, if_neg (by decide), if_neg h45, if_neg (by decide), sup_triple]
    omega
  rw [hw1, if_neg (by rintro (h | h | h); exacts [hnd h, hns h, hnb h]), if_pos hr, hnvv,
    if_pos rfl]
include hdia hbigv hspade hreg hsemireg hw1 in
private theorem w1_4519 (b : Bool) : w1 b ({4, 5, 19} : Multiset ℕ) 19 = 1/4 := by
  have hnd : ¬ isDia ({4, 5, 19} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h' <;> exact absurd h' (by decide)
  have hnb : ¬ isBigV ({4, 5, 19} : Multiset ℕ) := fun h => by
    obtain ⟨N, hN, h42⟩ := (hbigv _).1 h
    rw [mem_triple] at hN; omega
  have hns : ¬ isSpade ({4, 5, 19} : Multiset ℕ) := fun h => by
    have := spade_numeric 4 5 19 (by omega) (by omega) ((hspade _).1 h); omega
  have hnr : ¬ isReg ({4, 5, 19} : Multiset ℕ) := fun h => by
    have := reg_numeric 4 5 19 (by omega) (by omega) ((hreg _).1 h); omega
  have hsr : isSemiReg ({4, 5, 19} : Multiset ℕ) := by
    refine (hsemireg _).2 ?_
    iterate 7 refine Or.inr ?_
    exact Or.inl rfl
  have h2039 : ¬ ∃ a, 20 ≤ a ∧ a ≤ 39 ∧ ({4, 5, 19} : Multiset ℕ) = {3, 5, a} := by
    rintro ⟨a, ha1, ha2, h⟩
    obtain ⟨c1, c2, c3⟩ := triple_sorted 4 5 19 3 5 a (by omega) (by omega) h
    omega
  rw [hw1, if_neg (by rintro (h | h | h); exacts [hnd h, hns h, hnb h]), if_neg hnr,
    if_pos hsr, if_neg (by decide), if_neg h2039, if_neg (by decide), if_pos rfl,
    if_neg (by omega), if_pos rfl]
include hreg in
private theorem not_reg_of_19 (m : Multiset ℕ) (h19 : (19 : ℕ) ∈ m) (h4 : (4 : ℕ) ∉ m)
    (h5 : (5 : ℕ) ∉ m) : ¬ isReg m := by
  intro hr
  rcases (hreg m).1 hr with ⟨a, ha1, ha2, ha3, h⟩ | h | h | ⟨a, ha1, ha2, ha3, h⟩
    | ⟨a, ha1, ha2, ha3, h⟩ | ⟨a, ha1, ha2, ha3, h⟩ | ⟨a, ha1, ha2, ha3, h⟩ | ⟨a, ha1, ha2, h⟩
    | h | ⟨a, ha1, h⟩ | ⟨a, ha1, ha2, ha3, h⟩ | h | h | h | h | ⟨a, ha1, ha2, ha3, h⟩ | h
  all_goals subst h
  all_goals
    first
      | (rw [mem_triple] at h19 h4 h5; omega)
      | (rw [mem_quad] at h19 h4 h5; omega)
include hsemireg in
private theorem not_semireg_of_19 (m : Multiset ℕ) (h19 : (19 : ℕ) ∈ m) (h4 : (4 : ℕ) ∉ m)
    (h5 : (5 : ℕ) ∉ m) : ¬ isSemiReg m := by
  intro hr
  rcases (hsemireg m).1 hr with h | ⟨a, ha1, ha2, h⟩ | h | h | h | h | h | h | h
  all_goals subst h
  all_goals rw [mem_triple] at h19 h4 h5
  all_goals omega
include hreg hsemireg hw1 in
private theorem w1_zero_19 (b : Bool) (m : Multiset ℕ) (h19 : (19 : ℕ) ∈ m) (h4 : (4 : ℕ) ∉ m)
    (h5 : (5 : ℕ) ∉ m) : w1 b m 19 = 0 := by
  have hnr : ¬ isReg m := not_reg_of_19 isReg hreg m h19 h4 h5
  have hnsr : ¬ isSemiReg m := not_semireg_of_19 isSemiReg hsemireg m h19 h4 h5
  have e1 : m ≠ {3, 3, 11} := fun h => by rw [h, mem_triple] at h19; omega
  have e2 : m ≠ {3, 3, 3, 11} := fun h => by rw [h, mem_quad] at h19; omega
  have e3 : m ≠ {3, 3, 4, 7} := fun h => h4 (by rw [h]; simp)
  have e4 : ¬ (m = {3, 3, 4, 5} ∨ m = {4, 5, 6}) := by
    rintro (h | h)
    exacts [h4 (by rw [h]; simp), h4 (by rw [h]; simp)]
  have e5 : ¬ (m = {3, 7, 8} ∨ m = {3, 7, 9}) := by
    rintro (h | h)
    exacts [by rw [h, mem_triple] at h19; omega, by rw [h, mem_triple] at h19; omega]
  have e6 : ¬ (m = {3, 4, 6} ∨ m = {3, 4, 8} ∨ m = {3, 4, 9} ∨ m = {3, 4, 10} ∨
      m = {3, 4, 12}) := by
    rintro (h | h | h | h | h)
    all_goals exact h4 (by rw [h]; simp)
  have e7 : ¬ ∃ a, m = {3, 4, a} := by
    rintro ⟨a, h⟩
    exact h4 (by rw [h]; simp)
  rw [hw1]
  by_cases g1 : isDia m ∨ isSpade m ∨ isBigV m
  · rw [if_pos g1]
  by_cases g4 : isTS m
  · rw [if_neg g1, if_neg hnr, if_neg hnsr, if_pos g4]
  rw [if_neg g1, if_neg hnr, if_neg hnsr, if_neg g4, if_neg e1, if_neg e2, if_neg e3, if_neg e4,
    if_neg e5, if_neg e6, if_neg e7]
include hok hdia hbigv hspade hreg hsemireg hts hnv hw1 in
private theorem spec19 (r : Equiv.Perm G.Dart) (b : Bool) (v : Fin n)
    (φ : Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (A : Finset (Quot (faceSuccessor r).SameCycle ⊕ Bool))
    (rem : Quot (faceSuccessor r).SameCycle ⊕ Bool) (s1v d1v : ℚ) (m : Multiset ℕ)
    (hphi : ∀ τ, φ τ =
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then w1 b m (faceSize r d) else 0))
      + (if τ = Sum.inr false then s1v else 0)
      + (if τ = Sum.inr true then d1v else 0)
      + (∑ t ∈ A, if t = τ then qq m else 0)
      + (if τ = rem then (cap m - (A.card : ℚ)) * qq m else 0))
    (hm : Multiset.map (faceSize r)
      (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val = m)
    (hAsz : ∀ t ∈ A, ∀ σ', t = Sum.inl σ' →
      Quot.lift (faceSize r) (faceSize_const r) σ' = 11 ∨
        (14 ≤ Quot.lift (faceSize r) (faceSize_const r) σ' ∧
          Quot.lift (faceSize r) (faceSize_const r) σ' ≠ 19))
    (hremsz : ∀ σ', rem = Sum.inl σ' → Quot.lift (faceSize r) (faceSize_const r) σ' = 5)
    (σ : Quot (faceSuccessor r).SameCycle)
    (hk : Quot.lift (faceSize r) (faceSize_const r) σ = 19)
    (hd : ∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) :
    (m = {3, 4, 19} → φ (Sum.inl σ) = 1/2) ∧ (m = {3, 5, 19} → φ (Sum.inl σ) = 1/2)
      ∧ (m = {4, 4, 19} → φ (Sum.inl σ) = 1) ∧ (m = {4, 5, 19} → φ (Sum.inl σ) = 1/4)
      ∧ ((4 : ℕ) ∉ m → (5 : ℕ) ∉ m → φ (Sum.inl σ) = 0) := by
  obtain ⟨d0, hd0, hσ⟩ := hd
  have hsz : faceSize r d0 = 19 := faceSize_of_quot r σ 19 hk d0 hσ
  have hA : ∀ t ∈ A, t ≠ Sum.inl σ := fun t ht =>
    legal_target_ne r σ 19 hk t (fun σ' hts' => by
      rcases hAsz t ht σ' hts' with h | ⟨h1, h2⟩ <;> omega)
  have hrem : rem ≠ Sum.inl σ :=
    legal_target_ne r σ 19 hk rem (fun σ' hts' => by rw [hremsz σ' hts']; omega)
  have h19m : (19 : ℕ) ∈ m := by
    rw [← hm]
    exact Multiset.mem_map.2 ⟨d0, by simp [hd0], hsz⟩
  have key : ∀ hc : Multiset.count 19 m = 1, φ (Sum.inl σ) = w1 b m 19 :=
    fun hc => spec_exact r v φ A rem (w1 b m) s1v d1v (qq m) (cap m) hphi m hm σ d0 19 hd0 hσ
      hsz hc hA hrem
  refine ⟨fun hmm => ?_, fun hmm => ?_, fun hmm => ?_, fun hmm => ?_, fun h4 h5 => ?_⟩
  · rw [key (by rw [hmm]; decide), hmm]
    exact w1_3419 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
      (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hok := hok)
      (hdia := hdia) (hbigv := hbigv) (hts := hts) (hspade := hspade) (hreg := hreg)
      (hsemireg := hsemireg) (hw1 := hw1) (b := b)
  · rw [key (by rw [hmm]; decide), hmm]
    exact w1_3519 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
      (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hok := hok)
      (hdia := hdia) (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hsemireg := hsemireg)
      (hw1 := hw1) (b := b)
  · rw [key (by rw [hmm]; decide), hmm]
    exact w1_4419 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
      (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hdia := hdia)
      (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hnv := hnv) (hw1 := hw1) (b := b)
  · rw [key (by rw [hmm]; decide), hmm]
    exact w1_4519 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
      (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hdia := hdia)
      (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hsemireg := hsemireg) (hw1 := hw1)
      (b := b)
  · refine spec_zero r v φ A rem (w1 b m) s1v d1v (qq m) (cap m) hphi σ hA hrem ?_
    intro d hdv hdq
    rw [faceSize_of_quot r σ 19 hk d hdq]
    exact w1_zero_19 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
      (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hreg := hreg)
      (hsemireg := hsemireg) (hw1 := hw1) (b := b) (m := m) (h19 := h19m) (h4 := h4) (h5 := h5)
private theorem spec19_absent (r : Equiv.Perm G.Dart) (b : Bool) (v : Fin n)
    (φ : Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (A : Finset (Quot (faceSuccessor r).SameCycle ⊕ Bool))
    (rem : Quot (faceSuccessor r).SameCycle ⊕ Bool) (s1v d1v : ℚ) (m : Multiset ℕ)
    (hphi : ∀ τ, φ τ =
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then w1 b m (faceSize r d) else 0))
      + (if τ = Sum.inr false then s1v else 0)
      + (if τ = Sum.inr true then d1v else 0)
      + (∑ t ∈ A, if t = τ then qq m else 0)
      + (if τ = rem then (cap m - (A.card : ℚ)) * qq m else 0))
    (hAsz : ∀ t ∈ A, ∀ σ', t = Sum.inl σ' →
      Quot.lift (faceSize r) (faceSize_const r) σ' = 11 ∨
        (14 ≤ Quot.lift (faceSize r) (faceSize_const r) σ' ∧
          Quot.lift (faceSize r) (faceSize_const r) σ' ≠ 19))
    (hremsz : ∀ σ', rem = Sum.inl σ' → Quot.lift (faceSize r) (faceSize_const r) σ' = 5)
    (σ : Quot (faceSuccessor r).SameCycle)
    (hk : Quot.lift (faceSize r) (faceSize_const r) σ = 19)
    (hno : ¬ ∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) :
    φ (Sum.inl σ) = 0 := by
  have hA : ∀ t ∈ A, t ≠ Sum.inl σ := fun t ht =>
    legal_target_ne r σ 19 hk t (fun σ' hts' => by
      rcases hAsz t ht σ' hts' with h | ⟨h1, h2⟩ <;> omega)
  have hrem : rem ≠ Sum.inl σ :=
    legal_target_ne r σ 19 hk rem (fun σ' hts' => by rw [hremsz σ' hts']; omega)
  refine spec_zero r v φ A rem (w1 b m) s1v d1v (qq m) (cap m) hphi σ hA hrem ?_
  intro d hdv hdq
  exact absurd ⟨d, hdv, hdq⟩ hno
include hdia hbigv hspade hreg hnv hw1 in
private theorem w1_3a11 (b : Bool) (a : ℕ) (ha1 : 6 ≤ a) (ha2 : a ≤ 10) :
    w1 b ({3, a, 11} : Multiset ℕ) 11 = 1 := by
  have hnd : ¬ isDia ({3, a, 11} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h'
    · obtain ⟨c1, c2, c3⟩ := triple_sorted 3 a 11 5 6 7 (by omega) (by omega) h'
      omega
    · exact triple_ne_quad 3 a 11 3 3 5 7 h'
  have hnb : ¬ isBigV ({3, a, 11} : Multiset ℕ) := fun h => by
    obtain ⟨N, hN, h42⟩ := (hbigv _).1 h
    rw [mem_triple] at hN; omega
  have hns : ¬ isSpade ({3, a, 11} : Multiset ℕ) := fun h => by
    have := spade_numeric 3 a 11 (by omega) (by omega) ((hspade _).1 h); omega
  have hr : isReg ({3, a, 11} : Multiset ℕ) := by
    refine (hreg _).2 ?_
    iterate 5 refine Or.inr ?_
    exact Or.inl ⟨a, ha1, by omega, by omega, rfl⟩
  have h45 : ¬ ∃ c, 8 ≤ c ∧ c ≤ 18 ∧ c ≠ 11 ∧ ({3, a, 11} : Multiset ℕ) = {4, 5, c} := by
    rintro ⟨c, hc1, hc2, hc3, h⟩
    obtain ⟨e1, e2, e3⟩ := triple_sorted 3 a 11 4 5 c (by omega) (by omega) h
    omega
  have h3112 : ({3, a, 11} : Multiset ℕ) ≠ {3, 11, 12} := fun h => by
    obtain ⟨e1, e2, e3⟩ := triple_sorted 3 a 11 3 11 12 (by omega) (by omega) h
    omega
  have h47 : ¬ (({3, a, 11} : Multiset ℕ) = {4, 7, 8} ∨
      ({3, a, 11} : Multiset ℕ) = {4, 7, 9}) := by
    rintro (h | h)
    · obtain ⟨e1, e2, e3⟩ := triple_sorted 3 a 11 4 7 8 (by omega) (by omega) h; omega
    · obtain ⟨e1, e2, e3⟩ := triple_sorted 3 a 11 4 7 9 (by omega) (by omega) h; omega
  have hnvv : nv ({3, a, 11} : Multiset ℕ) = 11 := by
    rw [hnv, if_neg h3112, if_neg h45, if_neg h47, sup_triple]
    omega
  rw [hw1, if_neg (by rintro (h | h | h); exacts [hnd h, hns h, hnb h]), if_pos hr, hnvv,
    if_pos rfl]
include hdia hbigv hspade hreg hnv hw1 in
private theorem w1_4411 (b : Bool) : w1 b ({4, 4, 11} : Multiset ℕ) 11 = 1 := by
  have hnd : ¬ isDia ({4, 4, 11} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h' <;> exact absurd h' (by decide)
  have hnb : ¬ isBigV ({4, 4, 11} : Multiset ℕ) := fun h => by
    obtain ⟨N, hN, h42⟩ := (hbigv _).1 h
    rw [mem_triple] at hN; omega
  have hns : ¬ isSpade ({4, 4, 11} : Multiset ℕ) := fun h => by
    have := spade_numeric 4 4 11 (by omega) (by omega) ((hspade _).1 h); omega
  have hr : isReg ({4, 4, 11} : Multiset ℕ) := by
    refine (hreg _).2 ?_
    iterate 9 refine Or.inr ?_
    exact Or.inl ⟨11, by omega, rfl⟩
  have h45 : ¬ ∃ c, 8 ≤ c ∧ c ≤ 18 ∧ c ≠ 11 ∧ ({4, 4, 11} : Multiset ℕ) = {4, 5, c} := by
    rintro ⟨c, hc1, hc2, hc3, h⟩
    obtain ⟨e1, e2, e3⟩ := triple_sorted 4 4 11 4 5 c (by omega) (by omega) h
    omega
  have hnvv : nv ({4, 4, 11} : Multiset ℕ) = 11 := by
    rw [hnv, if_neg (by decide), if_neg h45, if_neg (by decide), sup_triple]
    omega
  rw [hw1, if_neg (by rintro (h | h | h); exacts [hnd h, hns h, hnb h]), if_pos hr, hnvv,
    if_pos rfl]
include hdia hbigv hspade hreg hnv hw1 hqq in
private theorem w1_4611 (b : Bool) :
    w1 b ({4, 6, 11} : Multiset ℕ) 11 = 1 ∧ qq ({4, 6, 11} : Multiset ℕ) = 0 := by
  have hnd : ¬ isDia ({4, 6, 11} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h' <;> exact absurd h' (by decide)
  have hnb : ¬ isBigV ({4, 6, 11} : Multiset ℕ) := fun h => by
    obtain ⟨N, hN, h42⟩ := (hbigv _).1 h
    rw [mem_triple] at hN; omega
  have hns : ¬ isSpade ({4, 6, 11} : Multiset ℕ) := fun h => by
    have := spade_numeric 4 6 11 (by omega) (by omega) ((hspade _).1 h); omega
  have hr : isReg ({4, 6, 11} : Multiset ℕ) := by
    refine (hreg _).2 ?_
    iterate 12 refine Or.inr ?_
    exact Or.inl rfl
  have h45 : ¬ ∃ c, 8 ≤ c ∧ c ≤ 18 ∧ c ≠ 11 ∧ ({4, 6, 11} : Multiset ℕ) = {4, 5, c} := by
    rintro ⟨c, hc1, hc2, hc3, h⟩
    obtain ⟨e1, e2, e3⟩ := triple_sorted 4 6 11 4 5 c (by omega) (by omega) h
    omega
  have hnvv : nv ({4, 6, 11} : Multiset ℕ) = 11 := by
    rw [hnv, if_neg (by decide), if_neg h45, if_neg (by decide), sup_triple]
    omega
  refine ⟨?_, qq_zero_of_reg isDia isSpade isBigV isReg isSemiReg isTS qq hqq _ hr⟩
  rw [hw1, if_neg (by rintro (h | h | h); exacts [hnd h, hns h, hnb h]), if_pos hr, hnvv,
    if_pos rfl]
include hdia hbigv hspade hreg hnv hw1 hqq in
private theorem w1_31112 (b : Bool) :
    w1 b ({3, 11, 12} : Multiset ℕ) 11 = 1 ∧ qq ({3, 11, 12} : Multiset ℕ) = 0 := by
  have hnd : ¬ isDia ({3, 11, 12} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h' <;> exact absurd h' (by decide)
  have hnb : ¬ isBigV ({3, 11, 12} : Multiset ℕ) := fun h => by
    obtain ⟨N, hN, h42⟩ := (hbigv _).1 h
    rw [mem_triple] at hN; omega
  have hns : ¬ isSpade ({3, 11, 12} : Multiset ℕ) := fun h => by
    have := spade_numeric 3 11 12 (by omega) (by omega) ((hspade _).1 h); omega
  have hr : isReg ({3, 11, 12} : Multiset ℕ) := by
    refine (hreg _).2 ?_
    iterate 5 refine Or.inr ?_
    exact Or.inl ⟨12, by omega, by omega, by omega, by decide⟩
  refine ⟨?_, qq_zero_of_reg isDia isSpade isBigV isReg isSemiReg isTS qq hqq _ hr⟩
  rw [hw1, if_neg (by rintro (h | h | h); exacts [hnd h, hns h, hnb h]), if_pos hr,
    hnv, if_pos rfl, if_pos rfl]
include hdia hbigv hspade hreg hnv hw1 hqq in
private theorem w1_33411 (b : Bool) :
    w1 b ({3, 3, 4, 11} : Multiset ℕ) 11 = 1 ∧ qq ({3, 3, 4, 11} : Multiset ℕ) = 0 := by
  have hnd : ¬ isDia ({3, 3, 4, 11} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h' <;> exact absurd h' (by decide)
  have hnb : ¬ isBigV ({3, 3, 4, 11} : Multiset ℕ) := fun h => by
    obtain ⟨N, hN, h42⟩ := (hbigv _).1 h
    rw [mem_quad] at hN; omega
  have hns : ¬ isSpade ({3, 3, 4, 11} : Multiset ℕ) := fun h => by
    rcases (hspade _).1 h with ⟨a, _, _, hh⟩ | ⟨a, _, _, hh⟩ | ⟨a, _, _, _, hh⟩
      | ⟨a, _, _, hh⟩ | ⟨a, _, _, hh⟩ | ⟨a, _, hh⟩ | ⟨a, _, _, _, _, _, _, hh⟩ | ⟨a, _, hh⟩
      | ⟨a, _, _, hh⟩ | hh | hh | ⟨a, _, hh⟩ | ⟨a, _, hh⟩
    all_goals
      first
        | exact quad_ne_triple 3 3 4 11 _ _ _ hh
        | (obtain ⟨c1, c2, c3, c4, c5⟩ := quad_facts 3 3 4 11 _ _ _ _ hh; omega)
  have hr : isReg ({3, 3, 4, 11} : Multiset ℕ) := by
    refine (hreg _).2 ?_
    iterate 16 refine Or.inr ?_
    rfl
  have h45 : ¬ ∃ c, 8 ≤ c ∧ c ≤ 18 ∧ c ≠ 11 ∧ ({3, 3, 4, 11} : Multiset ℕ) = {4, 5, c} := by
    rintro ⟨c, hc1, hc2, hc3, h⟩
    exact quad_ne_triple 3 3 4 11 4 5 c h
  have h47 : ¬ (({3, 3, 4, 11} : Multiset ℕ) = {4, 7, 8} ∨
      ({3, 3, 4, 11} : Multiset ℕ) = {4, 7, 9}) := by
    rintro (h | h)
    exacts [quad_ne_triple 3 3 4 11 4 7 8 h, quad_ne_triple 3 3 4 11 4 7 9 h]
  have hnvv : nv ({3, 3, 4, 11} : Multiset ℕ) = 11 := by
    rw [hnv, if_neg (quad_ne_triple 3 3 4 11 3 11 12), if_neg h45, if_neg h47, sup_quad]
    omega
  refine ⟨?_, qq_zero_of_reg isDia isSpade isBigV isReg isSemiReg isTS qq hqq _ hr⟩
  rw [hw1, if_neg (by rintro (h | h | h); exacts [hnd h, hns h, hnb h]), if_pos hr, hnvv,
    if_pos rfl]
include hdia hbigv hspade hreg hsemireg hw1 in
private theorem w1_3511 (b : Bool) : w1 b ({3, 5, 11} : Multiset ℕ) 11 = 1/2 := by
  have hnd : ¬ isDia ({3, 5, 11} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h' <;> exact absurd h' (by decide)
  have hnb : ¬ isBigV ({3, 5, 11} : Multiset ℕ) := fun h => by
    obtain ⟨N, hN, h42⟩ := (hbigv _).1 h
    rw [mem_triple] at hN; omega
  have hns : ¬ isSpade ({3, 5, 11} : Multiset ℕ) := fun h => by
    have := spade_numeric 3 5 11 (by omega) (by omega) ((hspade _).1 h); omega
  have hnr : ¬ isReg ({3, 5, 11} : Multiset ℕ) := fun h => by
    have := reg_numeric 3 5 11 (by omega) (by omega) ((hreg _).1 h); omega
  have hsr : isSemiReg ({3, 5, 11} : Multiset ℕ) := (hsemireg _).2 (Or.inl rfl)
  rw [hw1, if_neg (by rintro (h | h | h); exacts [hnd h, hns h, hnb h]), if_neg hnr,
    if_pos hsr, if_pos rfl, if_pos rfl]
include hok hdia hbigv hspade hreg hsemireg hw1 in
private theorem w1_4511 (b : Bool) : w1 b ({4, 5, 11} : Multiset ℕ) 11 = 1/2 := by
  have hnd : ¬ isDia ({4, 5, 11} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h' <;> exact absurd h' (by decide)
  have hnb : ¬ isBigV ({4, 5, 11} : Multiset ℕ) := fun h => by
    obtain ⟨N, hN, h42⟩ := (hbigv _).1 h
    rw [mem_triple] at hN; omega
  have hns : ¬ isSpade ({4, 5, 11} : Multiset ℕ) := fun h => by
    have := spade_numeric 4 5 11 (by omega) (by omega) ((hspade _).1 h); omega
  have hnr : ¬ isReg ({4, 5, 11} : Multiset ℕ) := fun h => by
    have := reg_numeric 4 5 11 (by omega) (by omega) ((hreg _).1 h); omega
  have hsr : isSemiReg ({4, 5, 11} : Multiset ℕ) := by
    refine (hsemireg _).2 ?_
    iterate 6 refine Or.inr ?_
    exact Or.inl rfl
  have h2039 : ¬ ∃ a, 20 ≤ a ∧ a ≤ 39 ∧ ({4, 5, 11} : Multiset ℕ) = {3, 5, a} := by
    rintro ⟨a, ha1, ha2, h⟩
    obtain ⟨c1, c2, c3⟩ := triple_sorted 4 5 11 3 5 a (by omega) (by omega) h
    omega
  rw [hw1, if_neg (by rintro (h | h | h); exacts [hnd h, hns h, hnb h]), if_neg hnr,
    if_pos hsr, if_neg (by decide), if_neg h2039, if_neg (by decide), if_neg (by decide),
    if_pos ((hok 11).2 (by omega))]
include hok hdia hbigv hspade hreg hsemireg hw1 in
private theorem w1_31111 (b : Bool) : w1 b ({3, 11, 11} : Multiset ℕ) 11 = 1/2 := by
  have hnd : ¬ isDia ({3, 11, 11} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h' <;> exact absurd h' (by decide)
  have hnb : ¬ isBigV ({3, 11, 11} : Multiset ℕ) := fun h => by
    obtain ⟨N, hN, h42⟩ := (hbigv _).1 h
    rw [mem_triple] at hN; omega
  have hns : ¬ isSpade ({3, 11, 11} : Multiset ℕ) := fun h => by
    have := spade_numeric 3 11 11 (by omega) (by omega) ((hspade _).1 h); omega
  have hnr : ¬ isReg ({3, 11, 11} : Multiset ℕ) := fun h => by
    have := reg_numeric 3 11 11 (by omega) (by omega) ((hreg _).1 h); omega
  have hsr : isSemiReg ({3, 11, 11} : Multiset ℕ) := by
    refine (hsemireg _).2 ?_
    iterate 2 refine Or.inr ?_
    exact Or.inl rfl
  have h2039 : ¬ ∃ a, 20 ≤ a ∧ a ≤ 39 ∧ ({3, 11, 11} : Multiset ℕ) = {3, 5, a} := by
    rintro ⟨a, ha1, ha2, h⟩
    obtain ⟨c1, c2, c3⟩ := triple_sorted 3 11 11 3 5 a (by omega) (by omega) h
    omega
  rw [hw1, if_neg (by rintro (h | h | h); exacts [hnd h, hns h, hnb h]), if_neg hnr,
    if_pos hsr, if_neg (by decide), if_neg h2039, if_neg (by decide), if_neg (by decide),
    if_pos ((hok 11).2 (by omega))]
include hdia hbigv hspade hreg hsemireg hw1 hqq in
private theorem w1_31113 (b : Bool) :
    w1 b ({3, 11, 13} : Multiset ℕ) 11 = (if b then 3/7 else 1/7)
      ∧ qq ({3, 11, 13} : Multiset ℕ) = 0 := by
  have hnd : ¬ isDia ({3, 11, 13} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h' <;> exact absurd h' (by decide)
  have hnb : ¬ isBigV ({3, 11, 13} : Multiset ℕ) := fun h => by
    obtain ⟨N, hN, h42⟩ := (hbigv _).1 h
    rw [mem_triple] at hN; omega
  have hns : ¬ isSpade ({3, 11, 13} : Multiset ℕ) := fun h => by
    have := spade_numeric 3 11 13 (by omega) (by omega) ((hspade _).1 h); omega
  have hnr : ¬ isReg ({3, 11, 13} : Multiset ℕ) := fun h => by
    have := reg_numeric 3 11 13 (by omega) (by omega) ((hreg _).1 h); omega
  have hsr : isSemiReg ({3, 11, 13} : Multiset ℕ) := by
    refine (hsemireg _).2 ?_
    iterate 3 refine Or.inr ?_
    exact Or.inl rfl
  have h2039 : ¬ ∃ a, 20 ≤ a ∧ a ≤ 39 ∧ ({3, 11, 13} : Multiset ℕ) = {3, 5, a} := by
    rintro ⟨a, ha1, ha2, h⟩
    obtain ⟨c1, c2, c3⟩ := triple_sorted 3 11 13 3 5 a (by omega) (by omega) h
    omega
  refine ⟨?_, qq_zero_of_semireg isDia isSpade isBigV isReg isSemiReg isTS qq hqq _ hsr⟩
  rw [hw1, if_neg (by rintro (h | h | h); exacts [hnd h, hns h, hnb h]), if_neg hnr,
    if_pos hsr, if_neg (by decide), if_neg h2039, if_pos rfl, if_pos rfl]
include hdia hbigv hspade hreg hsemireg hts hw1 in
private theorem w1_3311 (b : Bool) : w1 b ({3, 3, 11} : Multiset ℕ) 11 = 1/2 := by
  have hnd : ¬ isDia ({3, 3, 11} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h' <;> exact absurd h' (by decide)
  have hnb : ¬ isBigV ({3, 3, 11} : Multiset ℕ) := fun h => by
    obtain ⟨N, hN, h42⟩ := (hbigv _).1 h
    rw [mem_triple] at hN; omega
  have hns : ¬ isSpade ({3, 3, 11} : Multiset ℕ) := fun h => by
    have := spade_numeric 3 3 11 (by omega) (by omega) ((hspade _).1 h); omega
  have hnr : ¬ isReg ({3, 3, 11} : Multiset ℕ) := fun h => by
    have := reg_numeric 3 3 11 (by omega) (by omega) ((hreg _).1 h); omega
  have hnsr : ¬ isSemiReg ({3, 3, 11} : Multiset ℕ) := fun h => by
    have := semireg_numeric 3 3 11 (by omega) (by omega) ((hsemireg _).1 h); omega
  have hnts : ¬ isTS ({3, 3, 11} : Multiset ℕ) := fun h => by
    have := (hts _).1 h 11 (by simp); omega
  rw [hw1, if_neg (by rintro (h | h | h); exacts [hnd h, hns h, hnb h]), if_neg hnr,
    if_neg hnsr, if_neg hnts, if_pos rfl, if_pos rfl]
include hok hdia hbigv hspade hreg hsemireg hts hw1 in
private theorem w1_3411 (b : Bool) : w1 b ({3, 4, 11} : Multiset ℕ) 11 = 1/2 := by
  have hnd : ¬ isDia ({3, 4, 11} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h' <;> exact absurd h' (by decide)
  have hnb : ¬ isBigV ({3, 4, 11} : Multiset ℕ) := fun h => by
    obtain ⟨N, hN, h42⟩ := (hbigv _).1 h
    rw [mem_triple] at hN; omega
  have hns : ¬ isSpade ({3, 4, 11} : Multiset ℕ) := fun h => by
    have := spade_numeric 3 4 11 (by omega) (by omega) ((hspade _).1 h); omega
  have hnr : ¬ isReg ({3, 4, 11} : Multiset ℕ) := fun h => by
    have := reg_numeric 3 4 11 (by omega) (by omega) ((hreg _).1 h); omega
  have hnsr : ¬ isSemiReg ({3, 4, 11} : Multiset ℕ) := fun h => by
    have := semireg_numeric 3 4 11 (by omega) (by omega) ((hsemireg _).1 h); omega
  have hnts : ¬ isTS ({3, 4, 11} : Multiset ℕ) := fun h => by
    have := (hts _).1 h 11 (by simp); omega
  rw [hw1, if_neg (by rintro (h | h | h); exacts [hnd h, hns h, hnb h]), if_neg hnr,
    if_neg hnsr, if_neg hnts, if_neg (by decide), if_neg (triple_ne_quad 3 4 11 3 3 3 11),
    if_neg (triple_ne_quad 3 4 11 3 3 4 7),
    if_neg (by rintro (h | h); exacts [triple_ne_quad 3 4 11 3 3 4 5 h, absurd h (by decide)]),
    if_neg (by decide), if_neg (by decide), if_pos ⟨11, rfl⟩, if_pos ((hok 11).2 (by omega))]
include hdia hbigv hspade hreg hsemireg hts hw1 in
private theorem w1_333_11 (b : Bool) : w1 b ({3, 3, 3, 11} : Multiset ℕ) 11 = 1/3 := by
  have hnd : ¬ isDia ({3, 3, 3, 11} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h' <;> exact absurd h' (by decide)
  have hnb : ¬ isBigV ({3, 3, 3, 11} : Multiset ℕ) := fun h => by
    obtain ⟨N, hN, h42⟩ := (hbigv _).1 h
    rw [mem_quad] at hN; omega
  have hns : ¬ isSpade ({3, 3, 3, 11} : Multiset ℕ) := fun h => by
    rcases (hspade _).1 h with ⟨a, _, _, hh⟩ | ⟨a, _, _, hh⟩ | ⟨a, _, _, _, hh⟩
      | ⟨a, _, _, hh⟩ | ⟨a, _, _, hh⟩ | ⟨a, _, hh⟩ | ⟨a, _, _, _, _, _, _, hh⟩ | ⟨a, _, hh⟩
      | ⟨a, _, _, hh⟩ | hh | hh | ⟨a, _, hh⟩ | ⟨a, _, hh⟩
    all_goals
      first
        | exact quad_ne_triple 3 3 3 11 _ _ _ hh
        | (obtain ⟨c1, c2, c3, c4, c5⟩ := quad_facts 3 3 3 11 _ _ _ _ hh; omega)
  have hnr : ¬ isReg ({3, 3, 3, 11} : Multiset ℕ) := fun h => by
    rcases (hreg _).1 h with ⟨a, _, _, _, hh⟩ | hh | hh | ⟨a, _, _, _, hh⟩ | ⟨a, _, _, _, hh⟩
      | ⟨a, _, _, _, hh⟩ | ⟨a, _, _, _, hh⟩ | ⟨a, _, _, hh⟩ | hh | ⟨a, _, hh⟩
      | ⟨a, _, _, _, hh⟩ | hh | hh | hh | hh | ⟨a, _, _, _, hh⟩ | hh
    all_goals
      first
        | exact quad_ne_triple 3 3 3 11 _ _ _ hh
        | (obtain ⟨c1, c2, c3, c4, c5⟩ := quad_facts 3 3 3 11 _ _ _ _ hh; omega)
  have hnsr : ¬ isSemiReg ({3, 3, 3, 11} : Multiset ℕ) := fun h => by
    rcases (hsemireg _).1 h with hh | ⟨a, _, _, hh⟩ | hh | hh | hh | hh | hh | hh | hh
    all_goals exact quad_ne_triple 3 3 3 11 _ _ _ hh
  have hnts : ¬ isTS ({3, 3, 3, 11} : Multiset ℕ) := fun h => by
    have := (hts _).1 h 11 (by simp); omega
  rw [hw1, if_neg (by rintro (h | h | h); exacts [hnd h, hns h, hnb h]), if_neg hnr,
    if_neg hnsr, if_neg hnts, if_neg (quad_ne_triple 3 3 3 11 3 3 11), if_pos rfl, if_pos rfl]
include hok hdia hbigv hspade hreg hsemireg hts hnv hw1 hqq in
private theorem spec11 (r : Equiv.Perm G.Dart) (b : Bool) (v : Fin n) (Bv : Prop)
    (hb : b = true ↔ Bv)
    (φ : Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (A : Finset (Quot (faceSuccessor r).SameCycle ⊕ Bool))
    (rem : Quot (faceSuccessor r).SameCycle ⊕ Bool) (s1v d1v : ℚ) (m : Multiset ℕ)
    (hphi : ∀ τ, φ τ =
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then w1 b m (faceSize r d) else 0))
      + (if τ = Sum.inr false then s1v else 0)
      + (if τ = Sum.inr true then d1v else 0)
      + (∑ t ∈ A, if t = τ then qq m else 0)
      + (if τ = rem then (cap m - (A.card : ℚ)) * qq m else 0))
    (hm : Multiset.map (faceSize r)
      (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val = m)
    (hcapA : (A.card : ℚ) ≤ cap m)
    (σ : Quot (faceSuccessor r).SameCycle)
    (hk : Quot.lift (faceSize r) (faceSize_const r) σ = 11)
    (hd : ∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) :
    (m = {3, 3, 11} ∨ m = {3, 4, 11} ∨ m = {3, 5, 11} ∨ m = {4, 5, 11} ∨ m = {3, 11, 11} →
        1/2 ≤ φ (Sum.inl σ))
      ∧ (m = {3, 6, 11} ∨ m = {3, 7, 11} ∨ m = {3, 8, 11} ∨ m = {3, 9, 11} ∨ m = {3, 10, 11} ∨
        m = {4, 4, 11} → 1 ≤ φ (Sum.inl σ))
      ∧ (m = {3, 3, 3, 11} → 1/3 ≤ φ (Sum.inl σ))
      ∧ (m = {3, 11, 12} ∨ m = {4, 6, 11} ∨ m = {3, 3, 4, 11} → φ (Sum.inl σ) = 1)
      ∧ (m = {3, 11, 13} → (Bv → φ (Sum.inl σ) = 3/7) ∧ (¬ Bv → φ (Sum.inl σ) = 1/7)) := by
  obtain ⟨d0, hd0, hσ⟩ := hd
  have hsz : faceSize r d0 = 11 := faceSize_of_quot r σ 11 hk d0 hσ
  have low : w1 b m 11 ≤ φ (Sum.inl σ) :=
    spec_lower r v φ A rem (w1 b m) s1v d1v (qq m) (cap m) hphi
      (fun j => w1_nonneg (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
        (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv)
        (w1 := w1) (hw1 := hw1) (b := b) (m := m) (j := j))
      (qq_nonneg (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
        (isSemiReg := isSemiReg) (isTS := isTS) (qq := qq) (hqq := hqq) (m := m))
      hcapA σ d0 11 hd0 hσ hsz
  have key0 : Multiset.count 11 m = 1 → qq m = 0 → φ (Sum.inl σ) = w1 b m 11 :=
    fun hc hq0 => spec_exact_qq0 r v φ A rem (w1 b m) s1v d1v (qq m) (cap m) hphi m hm σ d0 11
      hd0 hσ hsz hc hq0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (hmm | hmm | hmm | hmm | hmm)
    · subst hmm
      rwa [w1_3311 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
        (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hdia := hdia)
        (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hsemireg := hsemireg) (hts := hts)
        (hw1 := hw1) (b := b)] at low
    · subst hmm
      rwa [w1_3411 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
        (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hok := hok)
        (hdia := hdia) (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hsemireg := hsemireg)
        (hts := hts) (hw1 := hw1) (b := b)] at low
    · subst hmm
      rwa [w1_3511 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
        (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1)
        (hdia := hdia) (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hsemireg := hsemireg)
        (hw1 := hw1) (b := b)] at low
    · subst hmm
      rwa [w1_4511 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
        (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hok := hok)
        (hdia := hdia) (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hsemireg := hsemireg)
        (hw1 := hw1) (b := b)] at low
    · subst hmm
      rwa [w1_31111 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
        (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hok := hok)
        (hdia := hdia) (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hsemireg := hsemireg)
        (hw1 := hw1) (b := b)] at low
  · rintro (hmm | hmm | hmm | hmm | hmm | hmm)
    · subst hmm
      rwa [w1_3a11 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
        (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hdia := hdia)
        (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hnv := hnv) (hw1 := hw1) (b := b)
        (a := 6) (ha1 := by omega) (ha2 := by omega)] at low
    · subst hmm
      rwa [w1_3a11 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
        (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hdia := hdia)
        (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hnv := hnv) (hw1 := hw1) (b := b)
        (a := 7) (ha1 := by omega) (ha2 := by omega)] at low
    · subst hmm
      rwa [w1_3a11 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
        (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hdia := hdia)
        (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hnv := hnv) (hw1 := hw1) (b := b)
        (a := 8) (ha1 := by omega) (ha2 := by omega)] at low
    · subst hmm
      rwa [w1_3a11 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
        (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hdia := hdia)
        (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hnv := hnv) (hw1 := hw1) (b := b)
        (a := 9) (ha1 := by omega) (ha2 := by omega)] at low
    · subst hmm
      rwa [w1_3a11 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
        (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hdia := hdia)
        (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hnv := hnv) (hw1 := hw1) (b := b)
        (a := 10) (ha1 := by omega) (ha2 := by omega)] at low
    · subst hmm
      rwa [w1_4411 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
        (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hdia := hdia)
        (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hnv := hnv) (hw1 := hw1)
        (b := b)] at low
  · intro hmm
    subst hmm
    rwa [w1_333_11 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
      (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hdia := hdia)
      (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hsemireg := hsemireg) (hts := hts)
      (hw1 := hw1) (b := b)] at low
  · rintro (hmm | hmm | hmm)
    · subst hmm
      obtain ⟨hv, hq0⟩ := w1_31112 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
        (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv)
        (w1 := w1) (qq := qq) (hdia := hdia) (hbigv := hbigv) (hspade := hspade) (hreg := hreg)
        (hnv := hnv) (hw1 := hw1) (hqq := hqq) (b := b)
      rw [key0 (by decide) hq0, hv]
    · subst hmm
      obtain ⟨hv, hq0⟩ := w1_4611 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
        (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv)
        (w1 := w1) (qq := qq) (hdia := hdia) (hbigv := hbigv) (hspade := hspade) (hreg := hreg)
        (hnv := hnv) (hw1 := hw1) (hqq := hqq) (b := b)
      rw [key0 (by decide) hq0, hv]
    · subst hmm
      obtain ⟨hv, hq0⟩ := w1_33411 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
        (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv)
        (w1 := w1) (qq := qq) (hdia := hdia) (hbigv := hbigv) (hspade := hspade) (hreg := hreg)
        (hnv := hnv) (hw1 := hw1) (hqq := hqq) (b := b)
      rw [key0 (by decide) hq0, hv]
  · intro hmm
    subst hmm
    obtain ⟨hv, hq0⟩ := w1_31113 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
      (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv)
      (w1 := w1) (qq := qq) (hdia := hdia) (hbigv := hbigv) (hspade := hspade) (hreg := hreg)
      (hsemireg := hsemireg) (hw1 := hw1) (hqq := hqq) (b := b)
    have he : φ (Sum.inl σ) = (if b then (3 : ℚ)/7 else 1/7) := by
      rw [key0 (by decide) hq0, hv]
    exact ⟨fun hBv => by rw [he, if_pos (hb.2 hBv)],
      fun hBv => by rw [he, if_neg (fun hbt => hBv (hb.1 hbt))]⟩
include hdia hbigv hspade hreg hsemireg hts hw1 in
private theorem w1_3445 (b : Bool) (j : ℕ) : w1 b ({3, 4, 4, 5} : Multiset ℕ) j = 0 := by
  have hnd : ¬ isDia ({3, 4, 4, 5} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h'
    · exact quad_ne_triple 3 4 4 5 5 6 7 h'
    · exact absurd h' (by decide)
  have hnb : ¬ isBigV ({3, 4, 4, 5} : Multiset ℕ) := fun h => by
    obtain ⟨N, hN, h42⟩ := (hbigv _).1 h
    rw [mem_quad] at hN; omega
  have hns : ¬ isSpade ({3, 4, 4, 5} : Multiset ℕ) := fun h => by
    rcases (hspade _).1 h with ⟨a, _, _, hh⟩ | ⟨a, _, _, hh⟩ | ⟨a, _, _, _, hh⟩
      | ⟨a, _, _, hh⟩ | ⟨a, _, _, hh⟩ | ⟨a, _, hh⟩ | ⟨a, _, _, _, _, _, _, hh⟩ | ⟨a, _, hh⟩
      | ⟨a, _, _, hh⟩ | hh | hh | ⟨a, _, hh⟩ | ⟨a, ha5, hh⟩
    all_goals
      first
        | exact quad_ne_triple 3 4 4 5 _ _ _ hh
        | (rcases ha5 with rfl | rfl <;> exact absurd hh (by decide))
        | (obtain ⟨c1, c2, c3, c4, c5⟩ := quad_facts 3 4 4 5 _ _ _ _ hh; omega)
  have hnr : ¬ isReg ({3, 4, 4, 5} : Multiset ℕ) := fun h => by
    rcases (hreg _).1 h with ⟨a, _, _, _, hh⟩ | hh | hh | ⟨a, _, _, _, hh⟩ | ⟨a, _, _, _, hh⟩
      | ⟨a, _, _, _, hh⟩ | ⟨a, _, _, _, hh⟩ | ⟨a, _, _, hh⟩ | hh | ⟨a, _, hh⟩
      | ⟨a, _, _, _, hh⟩ | hh | hh | hh | hh | ⟨a, _, _, _, hh⟩ | hh
    all_goals
      first
        | exact quad_ne_triple 3 4 4 5 _ _ _ hh
        | (obtain ⟨c1, c2, c3, c4, c5⟩ := quad_facts 3 4 4 5 _ _ _ _ hh; omega)
  have hnsr : ¬ isSemiReg ({3, 4, 4, 5} : Multiset ℕ) := fun h => by
    rcases (hsemireg _).1 h with hh | ⟨a, _, _, hh⟩ | hh | hh | hh | hh | hh | hh | hh
    all_goals exact quad_ne_triple 3 4 4 5 _ _ _ hh
  have hnts : ¬ isTS ({3, 4, 4, 5} : Multiset ℕ) := fun h => by
    have := (hts _).1 h 5 (by decide); omega
  have g1 : ¬ (isDia ({3, 4, 4, 5} : Multiset ℕ) ∨ isSpade ({3, 4, 4, 5} : Multiset ℕ)
      ∨ isBigV ({3, 4, 4, 5} : Multiset ℕ)) := by
    rintro (h | h | h); exacts [hnd h, hns h, hnb h]
  have g2 : ¬ (({3, 4, 4, 5} : Multiset ℕ) = {3, 3, 4, 5}
      ∨ ({3, 4, 4, 5} : Multiset ℕ) = {4, 5, 6}) := by
    rintro (h | h); exacts [absurd h (by decide), quad_ne_triple 3 4 4 5 4 5 6 h]
  have g3 : ¬ (({3, 4, 4, 5} : Multiset ℕ) = {3, 7, 8}
      ∨ ({3, 4, 4, 5} : Multiset ℕ) = {3, 7, 9}) := by
    rintro (h | h)
    exacts [quad_ne_triple 3 4 4 5 3 7 8 h, quad_ne_triple 3 4 4 5 3 7 9 h]
  have g4 : ¬ (({3, 4, 4, 5} : Multiset ℕ) = {3, 4, 6} ∨ ({3, 4, 4, 5} : Multiset ℕ) = {3, 4, 8}
      ∨ ({3, 4, 4, 5} : Multiset ℕ) = {3, 4, 9} ∨ ({3, 4, 4, 5} : Multiset ℕ) = {3, 4, 10}
      ∨ ({3, 4, 4, 5} : Multiset ℕ) = {3, 4, 12}) := by
    rintro (h | h | h | h | h)
    exacts [quad_ne_triple 3 4 4 5 3 4 6 h, quad_ne_triple 3 4 4 5 3 4 8 h,
      quad_ne_triple 3 4 4 5 3 4 9 h, quad_ne_triple 3 4 4 5 3 4 10 h,
      quad_ne_triple 3 4 4 5 3 4 12 h]
  have g5 : ¬ ∃ a, ({3, 4, 4, 5} : Multiset ℕ) = {3, 4, a} := by
    rintro ⟨a, h⟩; exact quad_ne_triple 3 4 4 5 3 4 a h
  rw [hw1, if_neg g1, if_neg hnr,
    if_neg hnsr, if_neg hnts, if_neg (quad_ne_triple 3 4 4 5 3 3 11), if_neg (by decide),
    if_neg (by decide), if_neg g2, if_neg g3, if_neg g4, if_neg g5]
include hdia hbigv hspade hreg hsemireg hts hqq hcap in
private theorem qqcap_3445 :
    qq ({3, 4, 4, 5} : Multiset ℕ) = 1 ∧ cap ({3, 4, 4, 5} : Multiset ℕ) = 1 := by
  have hnd : ¬ isDia ({3, 4, 4, 5} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h'
    · exact quad_ne_triple 3 4 4 5 5 6 7 h'
    · exact absurd h' (by decide)
  have hnb : ¬ isBigV ({3, 4, 4, 5} : Multiset ℕ) := fun h => by
    obtain ⟨N, hN, h42⟩ := (hbigv _).1 h
    rw [mem_quad] at hN; omega
  have hns : ¬ isSpade ({3, 4, 4, 5} : Multiset ℕ) := fun h => by
    rcases (hspade _).1 h with ⟨a, _, _, hh⟩ | ⟨a, _, _, hh⟩ | ⟨a, _, _, _, hh⟩
      | ⟨a, _, _, hh⟩ | ⟨a, _, _, hh⟩ | ⟨a, _, hh⟩ | ⟨a, _, _, _, _, _, _, hh⟩ | ⟨a, _, hh⟩
      | ⟨a, _, _, hh⟩ | hh | hh | ⟨a, _, hh⟩ | ⟨a, ha5, hh⟩
    all_goals
      first
        | exact quad_ne_triple 3 4 4 5 _ _ _ hh
        | (rcases ha5 with rfl | rfl <;> exact absurd hh (by decide))
        | (obtain ⟨c1, c2, c3, c4, c5⟩ := quad_facts 3 4 4 5 _ _ _ _ hh; omega)
  have hnr : ¬ isReg ({3, 4, 4, 5} : Multiset ℕ) := fun h => by
    rcases (hreg _).1 h with ⟨a, _, _, _, hh⟩ | hh | hh | ⟨a, _, _, _, hh⟩ | ⟨a, _, _, _, hh⟩
      | ⟨a, _, _, _, hh⟩ | ⟨a, _, _, _, hh⟩ | ⟨a, _, _, hh⟩ | hh | ⟨a, _, hh⟩
      | ⟨a, _, _, _, hh⟩ | hh | hh | hh | hh | ⟨a, _, _, _, hh⟩ | hh
    all_goals
      first
        | exact quad_ne_triple 3 4 4 5 _ _ _ hh
        | (obtain ⟨c1, c2, c3, c4, c5⟩ := quad_facts 3 4 4 5 _ _ _ _ hh; omega)
  have hnsr : ¬ isSemiReg ({3, 4, 4, 5} : Multiset ℕ) := fun h => by
    rcases (hsemireg _).1 h with hh | ⟨a, _, _, hh⟩ | hh | hh | hh | hh | hh | hh | hh
    all_goals exact quad_ne_triple 3 4 4 5 _ _ _ hh
  have hnts : ¬ isTS ({3, 4, 4, 5} : Multiset ℕ) := fun h => by
    have := (hts _).1 h 5 (by decide); omega
  have hlead : ¬ (isDia ({3, 4, 4, 5} : Multiset ℕ) ∨ isSpade ({3, 4, 4, 5} : Multiset ℕ)
      ∨ isBigV ({3, 4, 4, 5} : Multiset ℕ) ∨ isReg ({3, 4, 4, 5} : Multiset ℕ)
      ∨ isSemiReg ({3, 4, 4, 5} : Multiset ℕ)) := by
    rintro (h | h | h | h | h); exacts [hnd h, hns h, hnb h, hnr h, hnsr h]
  have g1 : ¬ (({3, 4, 4, 5} : Multiset ℕ) = {3, 4, 8} ∨ ({3, 4, 4, 5} : Multiset ℕ) = {3, 4, 9}
      ∨ ({3, 4, 4, 5} : Multiset ℕ) = {3, 4, 10} ∨ ({3, 4, 4, 5} : Multiset ℕ) = {3, 4, 12}) := by
    rintro (h | h | h | h)
    exacts [quad_ne_triple 3 4 4 5 3 4 8 h, quad_ne_triple 3 4 4 5 3 4 9 h,
      quad_ne_triple 3 4 4 5 3 4 10 h, quad_ne_triple 3 4 4 5 3 4 12 h]
  have g2 : ¬ ∃ a, ({3, 4, 4, 5} : Multiset ℕ) = {3, 4, a} := by
    rintro ⟨a, h⟩; exact quad_ne_triple 3 4 4 5 3 4 a h
  have g3 : ¬ (({3, 4, 4, 5} : Multiset ℕ) = {3, 7, 8}
      ∨ ({3, 4, 4, 5} : Multiset ℕ) = {3, 7, 9}) := by
    rintro (h | h)
    exacts [quad_ne_triple 3 4 4 5 3 7 8 h, quad_ne_triple 3 4 4 5 3 7 9 h]
  have g4 : ¬ (({3, 4, 4, 5} : Multiset ℕ) = {3, 7, 7} ∨ ({3, 4, 4, 5} : Multiset ℕ) = {3, 7, 10}
      ∨ ∃ a c, 8 ≤ a ∧ a ≤ c ∧ c ≤ 10 ∧ ({3, 4, 4, 5} : Multiset ℕ) = {3, a, c}) := by
    rintro (h | h | ⟨a, c, _, _, _, h⟩)
    exacts [quad_ne_triple 3 4 4 5 3 7 7 h, quad_ne_triple 3 4 4 5 3 7 10 h,
      quad_ne_triple 3 4 4 5 3 a c h]
  have g5 : ¬ ∃ a, 5 ≤ a ∧ a ≤ 10 ∧ ({3, 4, 4, 5} : Multiset ℕ) = {3, 3, 3, a} := by
    rintro ⟨a, _, _, h⟩
    obtain ⟨c1, c2, c3, c4, c5⟩ := quad_facts 3 4 4 5 3 3 3 a h; omega
  have g6 : ¬ (({3, 4, 4, 5} : Multiset ℕ) = {3, 3, 4, 5}
      ∨ ({3, 4, 4, 5} : Multiset ℕ) = {3, 3, 4, 6}) := by
    rintro (h | h); exacts [absurd h (by decide), absurd h (by decide)]
  have g7 : ¬ (({3, 4, 4, 5} : Multiset ℕ) = {3, 4, 6} ∨ ({3, 4, 4, 5} : Multiset ℕ) = {3, 3, 3, 11}
      ∨ ({3, 4, 4, 5} : Multiset ℕ) = {3, 3, 3, 12}
      ∨ ({3, 4, 4, 5} : Multiset ℕ) = {3, 3, 4, 6}) := by
    rintro (h | h | h | h)
    exacts [quad_ne_triple 3 4 4 5 3 4 6 h, absurd h (by decide), absurd h (by decide),
      absurd h (by decide)]
  constructor
  · rw [hqq, if_neg hlead, if_neg hnts, if_neg (quad_ne_triple 3 4 4 5 3 3 11),
      if_neg (quad_ne_triple 3 4 4 5 3 3 12), if_neg (quad_ne_triple 3 4 4 5 3 4 6),
      if_neg g1, if_neg g2, if_neg (quad_ne_triple 3 4 4 5 3 6 7), if_neg g3, if_neg g4,
      if_neg (quad_ne_triple 3 4 4 5 4 5 6), if_neg (by decide), if_neg (by decide),
      if_neg g5, if_neg g6, if_neg (by decide), if_pos rfl]
  · rw [hcap, if_neg hlead, if_neg hnts, if_neg g7]
include hdia hbigv hspade hreg hnv hw1 hqq in
private theorem w1_45a (b : Bool) (a : ℕ) (ha1 : 8 ≤ a) (ha2 : a ≤ 18) (ha3 : a ≠ 11) :
    w1 b ({4, 5, a} : Multiset ℕ) 5 = 1 ∧ qq ({4, 5, a} : Multiset ℕ) = 0 := by
  have hnd : ¬ isDia ({4, 5, a} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h'
    · obtain ⟨c1, c2, c3⟩ := triple_sorted 4 5 a 5 6 7 (by omega) (by omega) h'
      omega
    · exact triple_ne_quad 4 5 a 3 3 5 7 h'
  have hnb : ¬ isBigV ({4, 5, a} : Multiset ℕ) := fun h => by
    obtain ⟨N, hN, h42⟩ := (hbigv _).1 h
    rw [mem_triple] at hN; omega
  have hns : ¬ isSpade ({4, 5, a} : Multiset ℕ) := fun h => by
    have := spade_numeric 4 5 a (by omega) (by omega) ((hspade _).1 h); omega
  have hr : isReg ({4, 5, a} : Multiset ℕ) := by
    refine (hreg _).2 ?_
    iterate 10 refine Or.inr ?_
    exact Or.inl ⟨a, ha1, ha2, ha3, rfl⟩
  have h3112 : ({4, 5, a} : Multiset ℕ) ≠ {3, 11, 12} := by
    intro h
    obtain ⟨c1, c2, c3⟩ := triple_sorted 4 5 a 3 11 12 (by omega) (by omega) h
    omega
  have hnvv : nv ({4, 5, a} : Multiset ℕ) = 5 := by
    rw [hnv, if_neg h3112, if_pos ⟨a, ha1, ha2, ha3, rfl⟩]
  refine ⟨?_, qq_zero_of_reg isDia isSpade isBigV isReg isSemiReg isTS qq hqq _ hr⟩
  rw [hw1, if_neg (by rintro (h | h | h); exacts [hnd h, hns h, hnb h]), if_pos hr, hnvv,
    if_pos rfl]
include hdia hbigv hspade hreg hsemireg hw1 hqq in
private theorem w1_4519p (b : Bool) :
    w1 b ({4, 5, 19} : Multiset ℕ) 5 = 3/4 ∧ qq ({4, 5, 19} : Multiset ℕ) = 0 := by
  have hnd : ¬ isDia ({4, 5, 19} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h' <;> exact absurd h' (by decide)
  have hnb : ¬ isBigV ({4, 5, 19} : Multiset ℕ) := fun h => by
    obtain ⟨N, hN, h42⟩ := (hbigv _).1 h
    rw [mem_triple] at hN; omega
  have hns : ¬ isSpade ({4, 5, 19} : Multiset ℕ) := fun h => by
    have := spade_numeric 4 5 19 (by omega) (by omega) ((hspade _).1 h); omega
  have hnr : ¬ isReg ({4, 5, 19} : Multiset ℕ) := fun h => by
    have := reg_numeric 4 5 19 (by omega) (by omega) ((hreg _).1 h); omega
  have hsr : isSemiReg ({4, 5, 19} : Multiset ℕ) := by
    refine (hsemireg _).2 ?_
    iterate 7 refine Or.inr ?_
    exact Or.inl rfl
  refine ⟨?_, qq_zero_of_semireg isDia isSpade isBigV isReg isSemiReg isTS qq hqq _ hsr⟩
  have g1 : ¬ (isDia ({4, 5, 19} : Multiset ℕ) ∨ isSpade ({4, 5, 19} : Multiset ℕ)
      ∨ isBigV ({4, 5, 19} : Multiset ℕ)) := by
    rintro (h | h | h); exacts [hnd h, hns h, hnb h]
  have g2 : ¬ ∃ c, 20 ≤ c ∧ c ≤ 39 ∧ ({4, 5, 19} : Multiset ℕ) = {3, 5, c} := by
    rintro ⟨c, hc1, hc2, h⟩
    obtain ⟨e1, e2, e3⟩ := triple_sorted 4 5 19 3 5 c (by omega) (by omega) h; omega
  rw [hw1, if_neg g1, if_neg hnr, if_pos hsr, if_neg (by decide), if_neg g2,
    if_neg (by decide), if_pos rfl, if_pos rfl]
include hdia hbigv hspade hreg hsemireg hts hw1 hqq hcap in
private theorem spec5_3445 (r : Equiv.Perm G.Dart) (b : Bool) (v : Fin n)
    (φ : Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (A : Finset (Quot (faceSuccessor r).SameCycle ⊕ Bool))
    (rem : Quot (faceSuccessor r).SameCycle ⊕ Bool) (s1v d1v : ℚ) (m : Multiset ℕ)
    (hphi : ∀ τ, φ τ =
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then w1 b m (faceSize r d) else 0))
      + (if τ = Sum.inr false then s1v else 0)
      + (if τ = Sum.inr true then d1v else 0)
      + (∑ t ∈ A, if t = τ then qq m else 0)
      + (if τ = rem then (cap m - (A.card : ℚ)) * qq m else 0))
    (hm : Multiset.map (faceSize r)
      (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val = m)
    (hcapA : (A.card : ℚ) ≤ cap m)
    (hAsz : ∀ t ∈ A, ∀ σ', t = Sum.inl σ' →
      Quot.lift (faceSize r) (faceSize_const r) σ' ≠ 5)
    (σ : Quot (faceSuccessor r).SameCycle)
    (hk : Quot.lift (faceSize r) (faceSize_const r) σ = 5)
    (hd : ∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ)
    (h3445 : m = {3, 4, 4, 5})
    (hrem3445 : ∃ e : G.Dart, e.fst = v ∧ faceSize r e = 5 ∧
      rem = Sum.inl (Quot.mk (faceSuccessor r).SameCycle e)) :
    (φ (Sum.inl σ) = 0 ∨ φ (Sum.inl σ) = 1) ∧ (A = ∅ → φ (Sum.inl σ) = 1) := by
  subst h3445
  obtain ⟨d0, hd0, hσ⟩ := hd
  obtain ⟨e, he, hek, hreme⟩ := hrem3445
  have hsz : faceSize r d0 = 5 := faceSize_of_quot r σ 5 hk d0 hσ
  have hcount : Multiset.count 5 ({3, 4, 4, 5} : Multiset ℕ) = 1 := by decide
  have hde : d0 = e := dart_unique_of_count_one r v _ hm 5 hcount d0 e hd0 he hsz hek
  have hremσ : rem = Sum.inl σ := by rw [hreme, ← hde, hσ]
  have hA : ∀ t ∈ A, t ≠ Sum.inl σ := fun t ht =>
    legal_target_ne r σ 5 hk t (fun σ' hts' => hAsz t ht σ' hts')
  have hval := spec_rem r v φ A rem (w1 b ({3, 4, 4, 5} : Multiset ℕ)) s1v d1v
    (qq ({3, 4, 4, 5} : Multiset ℕ)) (cap ({3, 4, 4, 5} : Multiset ℕ)) hphi _ hm σ d0 5 hd0 hσ
    hsz hcount hA hremσ
  have hw : w1 b ({3, 4, 4, 5} : Multiset ℕ) 5 = 0 :=
    w1_3445 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
      (isSemiReg := isSemiReg) (isTS := isTS) (nv := nv) (w1 := w1) (hdia := hdia)
      (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hsemireg := hsemireg) (hts := hts)
      (hw1 := hw1) (b := b) (j := 5)
  obtain ⟨hq, hc⟩ := qqcap_3445 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
    (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (qq := qq) (cap := cap)
    (hdia := hdia) (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hsemireg := hsemireg)
    (hts := hts) (hqq := hqq) (hcap := hcap)
  rw [hw, hq, hc] at hval
  rw [hc] at hcapA
  have hcard : A.card ≤ 1 := by exact_mod_cast hcapA
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos A.card with h0 | h0
    · right; rw [hval, h0]; norm_num
    · left
      have h1 : A.card = 1 := le_antisymm hcard h0
      rw [hval, h1]; norm_num
  · intro hAe
    rw [hval, hAe]
    norm_num
include hdia hbigv hspade hreg hnv hw1 hqq in
private theorem spec5_45a (r : Equiv.Perm G.Dart) (b : Bool) (v : Fin n)
    (φ : Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (A : Finset (Quot (faceSuccessor r).SameCycle ⊕ Bool))
    (rem : Quot (faceSuccessor r).SameCycle ⊕ Bool) (s1v d1v : ℚ) (m : Multiset ℕ)
    (hphi : ∀ τ, φ τ =
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then w1 b m (faceSize r d) else 0))
      + (if τ = Sum.inr false then s1v else 0)
      + (if τ = Sum.inr true then d1v else 0)
      + (∑ t ∈ A, if t = τ then qq m else 0)
      + (if τ = rem then (cap m - (A.card : ℚ)) * qq m else 0))
    (hm : Multiset.map (faceSize r)
      (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val = m)
    (σ : Quot (faceSuccessor r).SameCycle)
    (hk : Quot.lift (faceSize r) (faceSize_const r) σ = 5)
    (hd : ∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ)
    (h : m = {4, 5, 17} ∨ m = {4, 5, 18}) : φ (Sum.inl σ) = 1 := by
  obtain ⟨d0, hd0, hσ⟩ := hd
  rcases h with rfl | rfl
  · have hsz : faceSize r d0 = 5 := faceSize_of_quot r σ 5 hk d0 hσ
    obtain ⟨hv, hq0⟩ := w1_45a (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
      (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (nv := nv) (w1 := w1) (qq := qq)
      (hdia := hdia) (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hnv := hnv)
      (hw1 := hw1) (hqq := hqq) (b := b) (a := 17) (ha1 := by omega) (ha2 := by omega)
      (ha3 := by omega)
    rw [spec_exact_qq0 r v φ A rem (w1 b ({4, 5, 17} : Multiset ℕ)) s1v d1v
      (qq ({4, 5, 17} : Multiset ℕ)) (cap ({4, 5, 17} : Multiset ℕ)) hphi _ hm σ d0 5 hd0 hσ hsz
      (by decide) hq0, hv]
  · have hsz : faceSize r d0 = 5 := faceSize_of_quot r σ 5 hk d0 hσ
    obtain ⟨hv, hq0⟩ := w1_45a (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
      (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (nv := nv) (w1 := w1) (qq := qq)
      (hdia := hdia) (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hnv := hnv)
      (hw1 := hw1) (hqq := hqq) (b := b) (a := 18) (ha1 := by omega) (ha2 := by omega)
      (ha3 := by omega)
    rw [spec_exact_qq0 r v φ A rem (w1 b ({4, 5, 18} : Multiset ℕ)) s1v d1v
      (qq ({4, 5, 18} : Multiset ℕ)) (cap ({4, 5, 18} : Multiset ℕ)) hphi _ hm σ d0 5 hd0 hσ hsz
      (by decide) hq0, hv]
include hdia hbigv hspade hreg hsemireg hw1 hqq in
private theorem spec5_4519 (r : Equiv.Perm G.Dart) (b : Bool) (v : Fin n)
    (φ : Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (A : Finset (Quot (faceSuccessor r).SameCycle ⊕ Bool))
    (rem : Quot (faceSuccessor r).SameCycle ⊕ Bool) (s1v d1v : ℚ) (m : Multiset ℕ)
    (hphi : ∀ τ, φ τ =
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then w1 b m (faceSize r d) else 0))
      + (if τ = Sum.inr false then s1v else 0)
      + (if τ = Sum.inr true then d1v else 0)
      + (∑ t ∈ A, if t = τ then qq m else 0)
      + (if τ = rem then (cap m - (A.card : ℚ)) * qq m else 0))
    (hm : Multiset.map (faceSize r)
      (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val = m)
    (σ : Quot (faceSuccessor r).SameCycle)
    (hk : Quot.lift (faceSize r) (faceSize_const r) σ = 5)
    (hd : ∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ)
    (h : m = {4, 5, 19}) : φ (Sum.inl σ) = 3 / 4 := by
  subst h
  obtain ⟨d0, hd0, hσ⟩ := hd
  have hsz : faceSize r d0 = 5 := faceSize_of_quot r σ 5 hk d0 hσ
  obtain ⟨hv, hq0⟩ := w1_4519p (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
    (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (nv := nv) (w1 := w1) (qq := qq)
    (hdia := hdia) (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hsemireg := hsemireg)
    (hw1 := hw1) (hqq := hqq) (b := b)
  rw [spec_exact_qq0 r v φ A rem (w1 b ({4, 5, 19} : Multiset ℕ)) s1v d1v
    (qq ({4, 5, 19} : Multiset ℕ)) (cap ({4, 5, 19} : Multiset ℕ)) hphi _ hm σ d0 5 hd0 hσ hsz
    (by decide) hq0, hv]
include hdia hbigv hspade hreg hsemireg hok hw1 in
private theorem w1_semireg_half (b : Bool) (x y z : ℕ) (hxy : x ≤ y) (hyz : y ≤ z)
    (hsr : isSemiReg ({x, y, z} : Multiset ℕ))
    (g1 : ¬ (x = 3 ∧ y = 5 ∧ z = 11)) (g2 : ¬ (x = 3 ∧ y = 5 ∧ 20 ≤ z ∧ z ≤ 39))
    (g3 : ¬ (x = 3 ∧ y = 11 ∧ z = 13)) (g4 : ¬ (x = 4 ∧ y = 5 ∧ z = 19)) :
    w1 b ({x, y, z} : Multiset ℕ) 5 = 1/2 := by
  have hn := semireg_numeric x y z hxy hyz ((hsemireg _).1 hsr)
  have hnd : ¬ isDia ({x, y, z} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h'
    · obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 5 6 7 hxy hyz h'
      omega
    · exact triple_ne_quad x y z 3 3 5 7 h'
  have hnb : ¬ isBigV ({x, y, z} : Multiset ℕ) := fun h => by
    obtain ⟨N, hN, h42⟩ := (hbigv _).1 h
    rw [mem_triple] at hN; omega
  have hns : ¬ isSpade ({x, y, z} : Multiset ℕ) := fun h => by
    have := spade_numeric x y z hxy hyz ((hspade _).1 h); omega
  have hnr : ¬ isReg ({x, y, z} : Multiset ℕ) := fun h => by
    have := reg_numeric x y z hxy hyz ((hreg _).1 h); omega
  have hlead : ¬ (isDia ({x, y, z} : Multiset ℕ) ∨ isSpade ({x, y, z} : Multiset ℕ)
      ∨ isBigV ({x, y, z} : Multiset ℕ)) := by
    rintro (h | h | h); exacts [hnd h, hns h, hnb h]
  have e1 : ({x, y, z} : Multiset ℕ) ≠ {3, 5, 11} := fun h => by
    obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 3 5 11 hxy hyz h
    exact g1 ⟨by omega, by omega, by omega⟩
  have e2 : ¬ ∃ a, 20 ≤ a ∧ a ≤ 39 ∧ ({x, y, z} : Multiset ℕ) = {3, 5, a} := by
    rintro ⟨a, ha1, ha2, h⟩
    obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 3 5 a hxy hyz h
    exact g2 ⟨by omega, by omega, by omega, by omega⟩
  have e3 : ({x, y, z} : Multiset ℕ) ≠ {3, 11, 13} := fun h => by
    obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 3 11 13 hxy hyz h
    exact g3 ⟨by omega, by omega, by omega⟩
  have e4 : ({x, y, z} : Multiset ℕ) ≠ {4, 5, 19} := fun h => by
    obtain ⟨c1, c2, c3⟩ := triple_sorted x y z 4 5 19 hxy hyz h
    exact g4 ⟨by omega, by omega, by omega⟩
  rw [hw1, if_neg hlead, if_neg hnr, if_pos hsr, if_neg e1, if_neg e2, if_neg e3, if_neg e4,
    if_pos ((hok 5).2 (Or.inl rfl))]
include hdia hbigv hspade hreg hnv hw1 in
private theorem w1_445 (b : Bool) : w1 b ({4, 4, 5} : Multiset ℕ) 5 = 1 := by
  have hnd : ¬ isDia ({4, 4, 5} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h' <;> exact absurd h' (by decide)
  have hnb : ¬ isBigV ({4, 4, 5} : Multiset ℕ) := fun h => by
    obtain ⟨N, hN, h42⟩ := (hbigv _).1 h
    rw [mem_triple] at hN; omega
  have hns : ¬ isSpade ({4, 4, 5} : Multiset ℕ) := fun h => by
    have := spade_numeric 4 4 5 (by omega) (by omega) ((hspade _).1 h); omega
  have hlead : ¬ (isDia ({4, 4, 5} : Multiset ℕ) ∨ isSpade ({4, 4, 5} : Multiset ℕ)
      ∨ isBigV ({4, 4, 5} : Multiset ℕ)) := by
    rintro (h | h | h); exacts [hnd h, hns h, hnb h]
  have hr : isReg ({4, 4, 5} : Multiset ℕ) := by
    refine (hreg _).2 ?_
    iterate 9 refine Or.inr ?_
    exact Or.inl ⟨5, by omega, rfl⟩
  have h45 : ¬ ∃ c, 8 ≤ c ∧ c ≤ 18 ∧ c ≠ 11 ∧ ({4, 4, 5} : Multiset ℕ) = {4, 5, c} := by
    rintro ⟨c, hc1, hc2, hc3, h⟩
    obtain ⟨f1, f2, f3⟩ := triple_sorted 4 4 5 4 5 c (by omega) (by omega) h
    omega
  have hnvv : nv ({4, 4, 5} : Multiset ℕ) = 5 := by
    rw [hnv, if_neg (by decide), if_neg h45, if_neg (by decide), sup_triple]
    omega
  rw [hw1, if_neg hlead, if_pos hr, hnvv, if_pos rfl]
include hdia hbigv hspade hreg hsemireg hts hw1 in
private theorem w1_456 (b : Bool) : w1 b ({4, 5, 6} : Multiset ℕ) 5 = 1/2 := by
  have hnd : ¬ isDia ({4, 5, 6} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h' <;> exact absurd h' (by decide)
  have hnb : ¬ isBigV ({4, 5, 6} : Multiset ℕ) := fun h => by
    obtain ⟨N, hN, h42⟩ := (hbigv _).1 h
    rw [mem_triple] at hN; omega
  have hns : ¬ isSpade ({4, 5, 6} : Multiset ℕ) := fun h => by
    have := spade_numeric 4 5 6 (by omega) (by omega) ((hspade _).1 h); omega
  have hnr : ¬ isReg ({4, 5, 6} : Multiset ℕ) := fun h => by
    have := reg_numeric 4 5 6 (by omega) (by omega) ((hreg _).1 h); omega
  have hnsr : ¬ isSemiReg ({4, 5, 6} : Multiset ℕ) := fun h => by
    have := semireg_numeric 4 5 6 (by omega) (by omega) ((hsemireg _).1 h); omega
  have hnts : ¬ isTS ({4, 5, 6} : Multiset ℕ) := fun h => by
    have := (hts _).1 h 5 (by decide); omega
  have hlead : ¬ (isDia ({4, 5, 6} : Multiset ℕ) ∨ isSpade ({4, 5, 6} : Multiset ℕ)
      ∨ isBigV ({4, 5, 6} : Multiset ℕ)) := by
    rintro (h | h | h); exacts [hnd h, hns h, hnb h]
  have g1 : ({4, 5, 6} : Multiset ℕ) ≠ {3, 3, 11} := by decide
  rw [hw1, if_neg hlead, if_neg hnr, if_neg hnsr, if_neg hnts, if_neg g1,
    if_neg (triple_ne_quad 4 5 6 3 3 3 11), if_neg (triple_ne_quad 4 5 6 3 3 4 7),
    if_pos (Or.inr rfl), if_pos rfl]
include hdia hbigv hspade hreg hsemireg hts hw1 in
private theorem w1_3345 (b : Bool) : w1 b ({3, 3, 4, 5} : Multiset ℕ) 5 = 1/2 := by
  have hnd : ¬ isDia ({3, 3, 4, 5} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h'
    exacts [quad_ne_triple 3 3 4 5 5 6 7 h', absurd h' (by decide)]
  have hnb : ¬ isBigV ({3, 3, 4, 5} : Multiset ℕ) := fun h => by
    obtain ⟨N, hN, h42⟩ := (hbigv _).1 h
    rw [mem_quad] at hN; omega
  have hns : ¬ isSpade ({3, 3, 4, 5} : Multiset ℕ) := fun h => by
    rcases (hspade _).1 h with ⟨a, _, _, hh⟩ | ⟨a, _, _, hh⟩ | ⟨a, _, _, _, hh⟩
      | ⟨a, _, _, hh⟩ | ⟨a, _, _, hh⟩ | ⟨a, _, hh⟩ | ⟨a, _, _, _, _, _, _, hh⟩ | ⟨a, _, hh⟩
      | ⟨a, _, _, hh⟩ | hh | hh | ⟨a, _, hh⟩ | ⟨a, _, hh⟩
    all_goals
      first
        | exact quad_ne_triple 3 3 4 5 _ _ _ hh
        | (obtain ⟨c1, c2, c3, c4, c5⟩ := quad_facts 3 3 4 5 _ _ _ _ hh; omega)
  have hnr : ¬ isReg ({3, 3, 4, 5} : Multiset ℕ) := fun h => by
    rcases (hreg _).1 h with ⟨a, _, _, _, hh⟩ | hh | hh | ⟨a, _, _, _, hh⟩ | ⟨a, _, _, _, hh⟩
      | ⟨a, _, _, _, hh⟩ | ⟨a, _, _, _, hh⟩ | ⟨a, _, _, hh⟩ | hh | ⟨a, _, hh⟩
      | ⟨a, _, _, _, hh⟩ | hh | hh | hh | hh | ⟨a, _, _, _, hh⟩ | hh
    all_goals
      first
        | exact quad_ne_triple 3 3 4 5 _ _ _ hh
        | (obtain ⟨c1, c2, c3, c4, c5⟩ := quad_facts 3 3 4 5 _ _ _ _ hh; omega)
  have hnsr : ¬ isSemiReg ({3, 3, 4, 5} : Multiset ℕ) := fun h => by
    rcases (hsemireg _).1 h with hh | ⟨a, _, _, hh⟩ | hh | hh | hh | hh | hh | hh | hh
    all_goals exact quad_ne_triple 3 3 4 5 _ _ _ hh
  have hnts : ¬ isTS ({3, 3, 4, 5} : Multiset ℕ) := fun h => by
    have := (hts _).1 h 5 (by decide); omega
  have hlead : ¬ (isDia ({3, 3, 4, 5} : Multiset ℕ) ∨ isSpade ({3, 3, 4, 5} : Multiset ℕ)
      ∨ isBigV ({3, 3, 4, 5} : Multiset ℕ)) := by
    rintro (h | h | h); exacts [hnd h, hns h, hnb h]
  have g2 : ({3, 3, 4, 5} : Multiset ℕ) ≠ {3, 3, 3, 11} := by decide
  have g3 : ({3, 3, 4, 5} : Multiset ℕ) ≠ {3, 3, 4, 7} := by decide
  rw [hw1, if_neg hlead, if_neg hnr, if_neg hnsr, if_neg hnts,
    if_neg (quad_ne_triple 3 3 4 5 3 3 11), if_neg g2, if_neg g3, if_pos (Or.inl rfl),
    if_pos rfl]
include hdia hbigv hspade hreg hsemireg hts hok hw1 in
private theorem w1_345 (b : Bool) : w1 b ({3, 4, 5} : Multiset ℕ) 5 = 1/2 := by
  have hnd : ¬ isDia ({3, 4, 5} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h' <;> exact absurd h' (by decide)
  have hnb : ¬ isBigV ({3, 4, 5} : Multiset ℕ) := fun h => by
    obtain ⟨N, hN, h42⟩ := (hbigv _).1 h
    rw [mem_triple] at hN; omega
  have hns : ¬ isSpade ({3, 4, 5} : Multiset ℕ) := fun h => by
    have := spade_numeric 3 4 5 (by omega) (by omega) ((hspade _).1 h); omega
  have hnr : ¬ isReg ({3, 4, 5} : Multiset ℕ) := fun h => by
    have := reg_numeric 3 4 5 (by omega) (by omega) ((hreg _).1 h); omega
  have hnsr : ¬ isSemiReg ({3, 4, 5} : Multiset ℕ) := fun h => by
    have := semireg_numeric 3 4 5 (by omega) (by omega) ((hsemireg _).1 h); omega
  have hnts : ¬ isTS ({3, 4, 5} : Multiset ℕ) := fun h => by
    have := (hts _).1 h 5 (by decide); omega
  have hlead : ¬ (isDia ({3, 4, 5} : Multiset ℕ) ∨ isSpade ({3, 4, 5} : Multiset ℕ)
      ∨ isBigV ({3, 4, 5} : Multiset ℕ)) := by
    rintro (h | h | h); exacts [hnd h, hns h, hnb h]
  have g1 : ({3, 4, 5} : Multiset ℕ) ≠ {3, 3, 11} := by decide
  have g4 : ¬ (({3, 4, 5} : Multiset ℕ) = {3, 3, 4, 5} ∨ ({3, 4, 5} : Multiset ℕ) = {4, 5, 6}) := by
    rintro (hh | hh)
    exacts [triple_ne_quad 3 4 5 3 3 4 5 hh, absurd hh (by decide)]
  have g5 : ¬ (({3, 4, 5} : Multiset ℕ) = {3, 7, 8} ∨ ({3, 4, 5} : Multiset ℕ) = {3, 7, 9}) := by
    decide
  have g6 : ¬ (({3, 4, 5} : Multiset ℕ) = {3, 4, 6} ∨ ({3, 4, 5} : Multiset ℕ) = {3, 4, 8}
      ∨ ({3, 4, 5} : Multiset ℕ) = {3, 4, 9} ∨ ({3, 4, 5} : Multiset ℕ) = {3, 4, 10}
      ∨ ({3, 4, 5} : Multiset ℕ) = {3, 4, 12}) := by decide
  have g7 : ∃ a, ({3, 4, 5} : Multiset ℕ) = {3, 4, a} := ⟨5, rfl⟩
  rw [hw1, if_neg hlead, if_neg hnr, if_neg hnsr, if_neg hnts, if_neg g1,
    if_neg (triple_ne_quad 3 4 5 3 3 3 11), if_neg (triple_ne_quad 3 4 5 3 3 4 7),
    if_neg g4, if_neg g5, if_neg g6, if_pos g7, if_pos ((hok 5).2 (Or.inl rfl))]
include hok hdia hbigv hspade hreg hsemireg hts hnv hw1 hqq in
private theorem spec5_half (r : Equiv.Perm G.Dart) (b : Bool) (v : Fin n)
    (φ : Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (A : Finset (Quot (faceSuccessor r).SameCycle ⊕ Bool))
    (rem : Quot (faceSuccessor r).SameCycle ⊕ Bool) (s1v d1v : ℚ) (m : Multiset ℕ)
    (hphi : ∀ τ, φ τ =
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then w1 b m (faceSize r d) else 0))
      + (if τ = Sum.inr false then s1v else 0)
      + (if τ = Sum.inr true then d1v else 0)
      + (∑ t ∈ A, if t = τ then qq m else 0)
      + (if τ = rem then (cap m - (A.card : ℚ)) * qq m else 0))
    (hcapA : (A.card : ℚ) ≤ cap m)
    (σ : Quot (faceSuccessor r).SameCycle)
    (hk : Quot.lift (faceSize r) (faceSize_const r) σ = 5)
    (hd : ∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ)
    (hcls : (∃ c, 3 ≤ c ∧ c ≤ 19 ∧ m = {4, 5, c}) ∨ m = {3, 3, 4, 5}
      ∨ (∃ a, 14 ≤ a ∧ a ≤ 19 ∧ m = {3, 5, a})) :
    1 / 2 ≤ φ (Sum.inl σ) := by
  obtain ⟨d0, hd0, hσ⟩ := hd
  have hsz : faceSize r d0 = 5 := faceSize_of_quot r σ 5 hk d0 hσ
  have low : w1 b m 5 ≤ φ (Sum.inl σ) :=
    spec_lower r v φ A rem (w1 b m) s1v d1v (qq m) (cap m) hphi
      (fun j => w1_nonneg (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
        (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv)
        (w1 := w1) (hw1 := hw1) (b := b) (m := m) (j := j))
      (qq_nonneg (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
        (isSemiReg := isSemiReg) (isTS := isTS) (qq := qq) (hqq := hqq) (m := m))
      hcapA σ d0 5 hd0 hσ hsz
  have HS : ∀ x y z : ℕ, x ≤ y → y ≤ z → isSemiReg ({x, y, z} : Multiset ℕ) →
      ¬ (x = 3 ∧ y = 5 ∧ z = 11) → ¬ (x = 3 ∧ y = 5 ∧ 20 ≤ z ∧ z ≤ 39) →
      ¬ (x = 3 ∧ y = 11 ∧ z = 13) → ¬ (x = 4 ∧ y = 5 ∧ z = 19) →
      w1 b ({x, y, z} : Multiset ℕ) 5 = 1/2 := fun x y z hxy hyz hsr q1 q2 q3 q4 =>
    w1_semireg_half (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
      (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hok := hok)
      (hdia := hdia) (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hsemireg := hsemireg)
      (hw1 := hw1) (b := b) (x := x) (y := y) (z := z) (hxy := hxy) (hyz := hyz) (hsr := hsr)
      (g1 := q1) (g2 := q2) (g3 := q3) (g4 := q4)
  rcases hcls with ⟨c, hc3, hc19, hmm⟩ | hmm | ⟨a, ha1, ha2, hmm⟩
  · subst hmm
    rcases (by omega : c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 11 ∨ c = 19
        ∨ (8 ≤ c ∧ c ≤ 18 ∧ c ≠ 11)) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | ⟨k1, k2, k3⟩
    · have hperm : ({4, 5, 3} : Multiset ℕ) = {3, 4, 5} := by decide
      rw [hperm, w1_345 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
        (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv)
        (w1 := w1) (hok := hok) (hdia := hdia) (hbigv := hbigv) (hspade := hspade)
        (hreg := hreg) (hsemireg := hsemireg) (hts := hts) (hw1 := hw1) (b := b)] at low
      linarith
    · have hperm : ({4, 5, 4} : Multiset ℕ) = {4, 4, 5} := by decide
      rw [hperm, w1_445 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
        (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv)
        (w1 := w1) (hdia := hdia) (hbigv := hbigv) (hspade := hspade) (hreg := hreg)
        (hnv := hnv) (hw1 := hw1) (b := b)] at low
      linarith
    · rw [HS 4 5 5 (by omega) (by omega)
        ((hsemireg _).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        (by omega) (by omega) (by omega) (by omega)] at low
      linarith
    · rw [w1_456 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
        (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hdia := hdia)
        (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hsemireg := hsemireg) (hts := hts)
        (hw1 := hw1) (b := b)] at low
      linarith
    · rw [HS 4 5 7 (by omega) (by omega)
        ((hsemireg _).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        (by omega) (by omega) (by omega) (by omega)] at low
      linarith
    · rw [HS 4 5 11 (by omega) (by omega)
        ((hsemireg _).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
        (by omega) (by omega) (by omega) (by omega)] at low
      linarith
    · rw [(w1_4519p (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
        (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (qq := qq)
        (hdia := hdia) (hbigv := hbigv) (hspade := hspade) (hreg := hreg)
        (hsemireg := hsemireg) (hw1 := hw1) (hqq := hqq) (b := b)).1] at low
      linarith
    · rw [(w1_45a (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
        (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (qq := qq)
        (hdia := hdia) (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hnv := hnv)
        (hw1 := hw1) (hqq := hqq) (b := b) (a := c) (ha1 := k1) (ha2 := k2) (ha3 := k3)).1]
        at low
      linarith
  · subst hmm
    rw [w1_3345 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
      (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hdia := hdia)
      (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hsemireg := hsemireg) (hts := hts)
      (hw1 := hw1) (b := b)] at low
    linarith
  · subst hmm
    rw [HS 3 5 a (by omega) (by omega)
      ((hsemireg _).2 (Or.inr (Or.inl ⟨a, by omega, by omega, rfl⟩)))
      (by omega) (by omega) (by omega) (by omega)] at low
    linarith
include hdia hbigv hspade hreg hsemireg hts hnv hw1 in
private theorem w1_zero_no4 (b : Bool) (m : Multiset ℕ) (h5m : (5 : ℕ) ∈ m)
    (h4m : (4 : ℕ) ∉ m) (hnot : ¬ ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ m = {3, 5, a}) :
    w1 b m 5 = 0 := by
  have hnv35N : ∀ N : ℕ, 20 ≤ N → nv ({3, 5, N} : Multiset ℕ) = N := by
    intro N hN
    have g1 : ({3, 5, N} : Multiset ℕ) ≠ {3, 11, 12} := fun hx => by
      obtain ⟨f1, f2, f3⟩ := triple_sorted 3 5 N 3 11 12 (by omega) (by omega) hx; omega
    have g2 : ¬ ∃ c, 8 ≤ c ∧ c ≤ 18 ∧ c ≠ 11 ∧ ({3, 5, N} : Multiset ℕ) = {4, 5, c} := by
      rintro ⟨c, hc1, hc2, hc3, hx⟩
      obtain ⟨f1, f2, f3⟩ := triple_sorted 3 5 N 4 5 c (by omega) (by omega) hx; omega
    have g3 : ¬ (({3, 5, N} : Multiset ℕ) = {4, 7, 8} ∨ ({3, 5, N} : Multiset ℕ) = {4, 7, 9}) := by
      rintro (hx | hx)
      · obtain ⟨f1, f2, f3⟩ := triple_sorted 3 5 N 4 7 8 (by omega) (by omega) hx; omega
      · obtain ⟨f1, f2, f3⟩ := triple_sorted 3 5 N 4 7 9 (by omega) (by omega) hx; omega
    rw [hnv, if_neg g1, if_neg g2, if_neg g3, sup_triple]
    omega
  by_cases hlead : isDia m ∨ isSpade m ∨ isBigV m
  · rw [hw1, if_pos hlead]
  by_cases hr : isReg m
  · have hnv5 : nv m ≠ 5 := by
      rcases (hreg _).1 hr with ⟨a, ha1, ha2, ha3, h⟩ | h | h | ⟨a, ha1, ha2, ha3, h⟩
        | ⟨a, ha1, ha2, ha3, h⟩ | ⟨a, ha1, ha2, ha3, h⟩ | ⟨a, ha1, ha2, ha3, h⟩
        | ⟨a, ha1, ha2, h⟩ | h | ⟨a, ha1, h⟩ | ⟨a, ha1, ha2, ha3, h⟩ | h | h | h | h
        | ⟨a, ha1, ha2, ha3, h⟩ | h
      all_goals
        first
          | (refine absurd ?_ h4m; rw [h, mem_triple]; omega)
          | (refine absurd ?_ h4m; rw [h, mem_quad]; omega)
          | (exfalso; rw [h, mem_triple] at h5m; omega)
          | (exfalso; rw [h, mem_quad] at h5m; omega)
          | (rw [h, hnv35N 40 (by omega)]; omega)
          | (rw [h, hnv35N 41 (by omega)]; omega)
    rw [hw1, if_neg hlead, if_pos hr, if_neg (fun hx => hnv5 hx.symm)]
  by_cases hsr : isSemiReg m
  · have hsrc : m = {3, 5, 11} ∨ (∃ c, 20 ≤ c ∧ c ≤ 39 ∧ m = {3, 5, c})
        ∨ m = {3, 11, 13} := by
      rcases (hsemireg _).1 hsr with h | ⟨c, hc1, hc2, h⟩ | h | h | h | h | h | h | h
      · exact Or.inl h
      · rcases (by omega : (14 ≤ c ∧ c ≤ 19) ∨ (20 ≤ c ∧ c ≤ 39)) with ⟨k1, k2⟩ | ⟨k1, k2⟩
        · exact absurd ⟨c, k1, k2, h⟩ hnot
        · exact Or.inr (Or.inl ⟨c, k1, k2, h⟩)
      · exfalso; rw [h, mem_triple] at h5m; omega
      · exact Or.inr (Or.inr h)
      all_goals exact absurd (by rw [h]; simp : (4 : ℕ) ∈ m) h4m
    rw [hw1, if_neg hlead, if_neg hr, if_pos hsr]
    rcases hsrc with h | ⟨c, hc1, hc2, h⟩ | h
    · rw [if_pos h]; norm_num
    · have e1 : m ≠ ({3, 5, 11} : Multiset ℕ) := by
        rw [h]
        intro hx
        obtain ⟨f1, f2, f3⟩ := triple_sorted 3 5 c 3 5 11 (by omega) (by omega) hx
        omega
      rw [if_neg e1, if_pos ⟨c, hc1, hc2, h⟩]
      norm_num
    · have e1 : m ≠ ({3, 5, 11} : Multiset ℕ) := by rw [h]; decide
      have e2 : ¬ ∃ a, 20 ≤ a ∧ a ≤ 39 ∧ m = {3, 5, a} := by
        rintro ⟨c, hc1, hc2, hx⟩
        rw [h] at hx
        obtain ⟨f1, f2, f3⟩ := triple_sorted 3 11 13 3 5 c (by omega) (by omega) hx
        omega
      rw [if_neg e1, if_neg e2, if_pos h]
      norm_num
  by_cases hts' : isTS m
  · rw [hw1, if_neg hlead, if_neg hr, if_neg hsr, if_pos hts']
  have n1 : ¬ (m = {3, 3, 4, 5} ∨ m = {4, 5, 6}) := by
    rintro (hh | hh)
    · exact h4m (by rw [hh]; simp)
    · exact h4m (by rw [hh]; simp)
  have n2 : ¬ ∃ a, m = {3, 4, a} := by
    rintro ⟨a, hh⟩
    exact h4m (by rw [hh]; simp)
  rw [hw1, if_neg hlead, if_neg hr, if_neg hsr, if_neg hts', if_neg n1, if_neg n2]
  split_ifs <;> first | (exfalso; omega) | norm_num
include hdia hbigv hspade hreg hsemireg hts hnv hw1 in
private theorem spec5_zero (r : Equiv.Perm G.Dart) (b : Bool) (v : Fin n)
    (φ : Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (A : Finset (Quot (faceSuccessor r).SameCycle ⊕ Bool))
    (rem : Quot (faceSuccessor r).SameCycle ⊕ Bool) (s1v d1v : ℚ) (m : Multiset ℕ)
    (hphi : ∀ τ, φ τ =
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then w1 b m (faceSize r d) else 0))
      + (if τ = Sum.inr false then s1v else 0)
      + (if τ = Sum.inr true then d1v else 0)
      + (∑ t ∈ A, if t = τ then qq m else 0)
      + (if τ = rem then (cap m - (A.card : ℚ)) * qq m else 0))
    (hm : Multiset.map (faceSize r)
      (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val = m)
    (hAsz : ∀ t ∈ A, ∀ σ', t = Sum.inl σ' →
      Quot.lift (faceSize r) (faceSize_const r) σ' ≠ 5)
    (hremnot : ∀ σ', rem = Sum.inl σ' → m = {3, 4, 4, 5})
    (σ : Quot (faceSuccessor r).SameCycle)
    (hk : Quot.lift (faceSize r) (faceSize_const r) σ = 5)
    (hd : ∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ)
    (h4m : (4 : ℕ) ∉ m) (hnot : ¬ ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ m = {3, 5, a}) :
    φ (Sum.inl σ) = 0 := by
  classical
  obtain ⟨d0, hd0, hσ⟩ := hd
  have hsz : faceSize r d0 = 5 := faceSize_of_quot r σ 5 hk d0 hσ
  have h5m : (5 : ℕ) ∈ m := by
    have hd0S : d0 ∈ (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val := by
      simp only [Finset.mem_val, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hd0⟩
    rw [← hm]
    exact Multiset.mem_map.2 ⟨d0, hd0S, hsz⟩
  have hw : w1 b m 5 = 0 :=
    w1_zero_no4 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
      (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hdia := hdia)
      (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hsemireg := hsemireg) (hts := hts)
      (hnv := hnv) (hw1 := hw1) (b := b) (m := m) (h5m := h5m) (h4m := h4m) (hnot := hnot)
  have hm3445 : m ≠ ({3, 4, 4, 5} : Multiset ℕ) := fun hx => h4m (by rw [hx]; simp)
  exact spec_zero r v φ A rem (w1 b m) s1v d1v (qq m) (cap m) hphi σ
    (fun t ht => legal_target_ne r σ 5 hk t (fun σ' h' => hAsz t ht σ' h'))
    (fun hx => hm3445 (hremnot σ hx))
    (fun d _ hdσ => by rw [faceSize_of_quot r σ 5 hk d hdσ]; exact hw)
include hdia hbigv hspade hreg hnv hw1 in
private theorem w1_33N (b : Bool) (N : ℕ) (hN1 : 13 ≤ N) (hN2 : N ≤ 41) (hN3 : N ≠ 19) :
    w1 b ({3, 3, N} : Multiset ℕ) N = 1 := by
  have hnd : ¬ isDia ({3, 3, N} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h'
    · obtain ⟨c1, c2, c3⟩ := triple_sorted 3 3 N 5 6 7 (by omega) (by omega) h'
      omega
    · exact triple_ne_quad 3 3 N 3 3 5 7 h'
  have hnb : ¬ isBigV ({3, 3, N} : Multiset ℕ) := fun h => by
    obtain ⟨M, hM, _⟩ := (hbigv _).1 h
    rw [mem_triple] at hM; omega
  have hns : ¬ isSpade ({3, 3, N} : Multiset ℕ) := fun h => by
    have := spade_numeric 3 3 N (by omega) (by omega) ((hspade _).1 h); omega
  have hr : isReg ({3, 3, N} : Multiset ℕ) := (hreg _).2 (Or.inl ⟨N, hN1, hN2, hN3, rfl⟩)
  have h45 : ¬ ∃ c, 8 ≤ c ∧ c ≤ 18 ∧ c ≠ 11 ∧ ({3, 3, N} : Multiset ℕ) = {4, 5, c} := by
    rintro ⟨c, hc1, hc2, _, h⟩
    obtain ⟨d1, d2, d3⟩ := triple_sorted 3 3 N 4 5 c (by omega) (by omega) h
    omega
  have h3112 : ({3, 3, N} : Multiset ℕ) ≠ {3, 11, 12} := by
    intro h
    obtain ⟨d1, d2, d3⟩ := triple_sorted 3 3 N 3 11 12 (by omega) (by omega) h
    omega
  have h47 : ¬ (({3, 3, N} : Multiset ℕ) = {4, 7, 8} ∨
      ({3, 3, N} : Multiset ℕ) = {4, 7, 9}) := by
    rintro (h | h)
    · obtain ⟨d1, d2, d3⟩ := triple_sorted 3 3 N 4 7 8 (by omega) (by omega) h
      omega
    · obtain ⟨d1, d2, d3⟩ := triple_sorted 3 3 N 4 7 9 (by omega) (by omega) h
      omega
  have hnvv : nv ({3, 3, N} : Multiset ℕ) = N := by
    rw [hnv, if_neg h3112, if_neg h45, if_neg h47, sup_triple]; omega
  rw [hw1, if_neg (by rintro (h | h | h); exacts [hnd h, hns h, hnb h]), if_pos hr, hnvv,
    if_pos rfl]
include hdia hbigv hspade hreg hnv hw1 in
private theorem w1_333N (b : Bool) (N : ℕ) (hN1 : 13 ≤ N) (hN2 : N ≤ 41) (hN3 : N ≠ 19) :
    w1 b ({3, 3, 3, N} : Multiset ℕ) N = 1 := by
  have hnd : ¬ isDia ({3, 3, 3, N} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h'
    · exact quad_ne_triple 3 3 3 N 5 6 7 h'
    · obtain ⟨c1, c2, c3, c4, c5⟩ := quad_facts 3 3 3 N 3 3 5 7 h'; omega
  have hnb : ¬ isBigV ({3, 3, 3, N} : Multiset ℕ) := fun h => by
    obtain ⟨M, hM, _⟩ := (hbigv _).1 h
    rw [mem_quad] at hM; omega
  have hns : ¬ isSpade ({3, 3, 3, N} : Multiset ℕ) := fun h => by
    rcases (hspade _).1 h with ⟨a, _, _, hh⟩ | ⟨a, _, _, hh⟩ | ⟨a, _, _, _, hh⟩
      | ⟨a, _, _, hh⟩ | ⟨a, _, _, hh⟩ | ⟨a, _, hh⟩ | ⟨a, _, _, _, _, _, _, hh⟩ | ⟨a, _, hh⟩
      | ⟨a, _, _, hh⟩ | hh | hh | ⟨a, _, hh⟩ | ⟨a, _, hh⟩
    all_goals
      first
        | exact quad_ne_triple 3 3 3 N _ _ _ hh
        | (obtain ⟨c1, c2, c3, c4, c5⟩ := quad_facts 3 3 3 N _ _ _ _ hh; omega)
  have hr : isReg ({3, 3, 3, N} : Multiset ℕ) := by
    refine (hreg _).2 ?_
    iterate 15 refine Or.inr ?_
    exact Or.inl ⟨N, hN1, hN2, hN3, rfl⟩
  have h45 : ¬ ∃ c, 8 ≤ c ∧ c ≤ 18 ∧ c ≠ 11 ∧ ({3, 3, 3, N} : Multiset ℕ) = {4, 5, c} :=
    fun ⟨c, _, _, _, h⟩ => quad_ne_triple 3 3 3 N 4 5 c h
  have h3112 : ({3, 3, 3, N} : Multiset ℕ) ≠ {3, 11, 12} := quad_ne_triple 3 3 3 N 3 11 12
  have h47 : ¬ (({3, 3, 3, N} : Multiset ℕ) = {4, 7, 8} ∨
      ({3, 3, 3, N} : Multiset ℕ) = {4, 7, 9}) :=
    fun h => h.elim (quad_ne_triple 3 3 3 N 4 7 8) (quad_ne_triple 3 3 3 N 4 7 9)
  have hnvv : nv ({3, 3, 3, N} : Multiset ℕ) = N := by
    rw [hnv, if_neg h3112, if_neg h45, if_neg h47, sup_quad]; omega
  rw [hw1, if_neg (by rintro (h | h | h); exacts [hnd h, hns h, hnb h]), if_pos hr, hnvv,
    if_pos rfl]
include hok hdia hbigv hspade hreg hsemireg hts hw1 in
private theorem w1_34N (b : Bool) (N : ℕ) (hN1 : 13 ≤ N) (hN2 : N ≤ 41) :
    w1 b ({3, 4, N} : Multiset ℕ) N = 1/2 := by
  have hok' : ok N := (hok N).2 (by omega)
  have hnd : ¬ isDia ({3, 4, N} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h'
    · have hsum := congrArg Multiset.sum h'
      simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
      omega
    · exact triple_ne_quad 3 4 N 3 3 5 7 h'
  have hnb : ¬ isBigV ({3, 4, N} : Multiset ℕ) := fun h => by
    obtain ⟨M, hM, _⟩ := (hbigv _).1 h
    rw [mem_triple] at hM; omega
  have hns : ¬ isSpade ({3, 4, N} : Multiset ℕ) := fun h => by
    have := spade_numeric 3 4 N (by omega) (by omega) ((hspade _).1 h); omega
  have hnr : ¬ isReg ({3, 4, N} : Multiset ℕ) := fun h => by
    have := reg_numeric 3 4 N (by omega) (by omega) ((hreg _).1 h); omega
  have hnsr : ¬ isSemiReg ({3, 4, N} : Multiset ℕ) := fun h => by
    have := semireg_numeric 3 4 N (by omega) (by omega) ((hsemireg _).1 h); omega
  have hnts : ¬ isTS ({3, 4, N} : Multiset ℕ) := fun h => by
    have := (hts _).1 h N (by simp); omega
  have hc1 : ({3, 4, N} : Multiset ℕ) ≠ {3, 3, 11} := by
    intro h; have hsum := congrArg Multiset.sum h
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
    omega
  have hc2 : ¬ (({3, 4, N} : Multiset ℕ) = {3, 3, 4, 5} ∨
      ({3, 4, N} : Multiset ℕ) = {4, 5, 6}) := by
    rintro (h | h)
    · exact triple_ne_quad 3 4 N 3 3 4 5 h
    · have hsum := congrArg Multiset.sum h
      simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
      omega
  have hc3 : ¬ (({3, 4, N} : Multiset ℕ) = {3, 7, 8} ∨
      ({3, 4, N} : Multiset ℕ) = {3, 7, 9}) := by
    rintro (h | h) <;>
      · have hsum := congrArg Multiset.sum h
        simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
        omega
  have hc4 : ¬ (({3, 4, N} : Multiset ℕ) = {3, 4, 6} ∨ ({3, 4, N} : Multiset ℕ) = {3, 4, 8} ∨
      ({3, 4, N} : Multiset ℕ) = {3, 4, 9} ∨ ({3, 4, N} : Multiset ℕ) = {3, 4, 10} ∨
      ({3, 4, N} : Multiset ℕ) = {3, 4, 12}) := by
    rintro (h | h | h | h | h) <;>
      · have hsum := congrArg Multiset.sum h
        simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
        omega
  rw [hw1, if_neg (by rintro (h | h | h); exacts [hnd h, hns h, hnb h]), if_neg hnr,
    if_neg hnsr, if_neg hnts, if_neg hc1, if_neg (triple_ne_quad 3 4 N 3 3 3 11),
    if_neg (triple_ne_quad 3 4 N 3 3 4 7), if_neg hc2, if_neg hc3, if_neg hc4,
    if_pos ⟨N, rfl⟩, if_pos hok']
include hdia hbigv hspade hreg hnv hw1 in
private theorem w1_4413 (b : Bool) : w1 b ({4, 4, 13} : Multiset ℕ) 13 = 1 := by
  have hnd : ¬ isDia ({4, 4, 13} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h' <;> exact absurd h' (by decide)
  have hnb : ¬ isBigV ({4, 4, 13} : Multiset ℕ) := fun h => by
    obtain ⟨M, hM, _⟩ := (hbigv _).1 h
    rw [mem_triple] at hM; omega
  have hns : ¬ isSpade ({4, 4, 13} : Multiset ℕ) := fun h => by
    have := spade_numeric 4 4 13 (by omega) (by omega) ((hspade _).1 h); omega
  have hr : isReg ({4, 4, 13} : Multiset ℕ) := by
    refine (hreg _).2 ?_
    iterate 9 refine Or.inr ?_
    exact Or.inl ⟨13, by omega, rfl⟩
  have h45 : ¬ ∃ c, 8 ≤ c ∧ c ≤ 18 ∧ c ≠ 11 ∧ ({4, 4, 13} : Multiset ℕ) = {4, 5, c} := by
    rintro ⟨c, hc1, hc2, _, h⟩
    obtain ⟨d1, d2, d3⟩ := triple_sorted 4 4 13 4 5 c (by omega) (by omega) h
    omega
  have hnvv : nv ({4, 4, 13} : Multiset ℕ) = 13 := by
    rw [hnv, if_neg (by decide), if_neg h45, if_neg (by decide), sup_triple]
    omega
  rw [hw1, if_neg (by rintro (h | h | h); exacts [hnd h, hns h, hnb h]), if_pos hr, hnvv,
    if_pos rfl]
include hdia hbigv hspade hreg hsemireg hw1 in
private theorem w1_31113b (b : Bool) :
    w1 b ({3, 11, 13} : Multiset ℕ) 13 = (if b then 4/7 else 6/7) := by
  have hnd : ¬ isDia ({3, 11, 13} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h' <;> exact absurd h' (by decide)
  have hnb : ¬ isBigV ({3, 11, 13} : Multiset ℕ) := fun h => by
    obtain ⟨M, hM, _⟩ := (hbigv _).1 h
    rw [mem_triple] at hM; omega
  have hns : ¬ isSpade ({3, 11, 13} : Multiset ℕ) := fun h => by
    have := spade_numeric 3 11 13 (by omega) (by omega) ((hspade _).1 h); omega
  have hnr : ¬ isReg ({3, 11, 13} : Multiset ℕ) := fun h => by
    have := reg_numeric 3 11 13 (by omega) (by omega) ((hreg _).1 h); omega
  have hsr : isSemiReg ({3, 11, 13} : Multiset ℕ) := by
    refine (hsemireg _).2 ?_
    iterate 3 refine Or.inr ?_
    exact Or.inl rfl
  have h2039 : ¬ ∃ c, 20 ≤ c ∧ c ≤ 39 ∧ ({3, 11, 13} : Multiset ℕ) = {3, 5, c} := by
    rintro ⟨c, hc1, hc2, h⟩
    obtain ⟨d1, d2, d3⟩ := triple_sorted 3 11 13 3 5 c (by omega) (by omega) h
    omega
  rw [hw1, if_neg (by rintro (h | h | h); exacts [hnd h, hns h, hnb h]), if_neg hnr,
    if_pos hsr, if_neg (by decide), if_neg h2039, if_pos rfl, if_neg (by omega), if_pos rfl]
include hreg hsemireg hnv hw1 in
private theorem w1_zero_13 (b : Bool) (m : Multiset ℕ) (h13 : (13 : ℕ) ∈ m)
    (e1 : m ≠ ({3, 3, 13} : Multiset ℕ)) (e2 : m ≠ ({3, 4, 13} : Multiset ℕ))
    (e3 : m ≠ ({4, 4, 13} : Multiset ℕ)) (e4 : m ≠ ({3, 3, 3, 13} : Multiset ℕ))
    (e5 : m ≠ ({3, 11, 13} : Multiset ℕ)) : w1 b m 13 = 0 := by
  by_cases hdsb : isDia m ∨ isSpade m ∨ isBigV m
  · rw [hw1, if_pos hdsb]
  by_cases hr : isReg m
  · have hm45 : m = ({4, 5, 13} : Multiset ℕ) := by
      rcases (hreg _).1 hr with ⟨a, ha1, ha2, ha3, he⟩ | he | he | ⟨a, ha1, ha2, ha3, he⟩
        | ⟨a, ha1, ha2, ha3, he⟩ | ⟨a, ha1, ha2, ha3, he⟩ | ⟨a, ha1, ha2, ha3, he⟩
        | ⟨a, ha1, ha2, he⟩ | he | ⟨a, ha1, he⟩ | ⟨a, ha1, ha2, ha3, he⟩ | he | he | he | he
        | ⟨a, ha1, ha2, ha3, he⟩ | he
      · exfalso; rw [he, mem_triple] at h13
        exact e1 (he.trans (by rw [show a = 13 by omega]))
      · exfalso; rw [he, mem_triple] at h13; omega
      · exfalso; rw [he, mem_triple] at h13; omega
      · exfalso; rw [he, mem_triple] at h13; omega
      · exfalso; rw [he, mem_triple] at h13; omega
      · exfalso; rw [he, mem_triple] at h13; omega
      · exfalso; rw [he, mem_triple] at h13; omega
      · exfalso; rw [he, mem_triple] at h13; omega
      · exfalso; rw [he, mem_triple] at h13; omega
      · exfalso; rw [he, mem_triple] at h13
        exact e3 (he.trans (by rw [show a = 13 by omega]))
      · rw [he, mem_triple] at h13
        rw [he, show a = 13 by omega]
      · exfalso; rw [he, mem_triple] at h13; omega
      · exfalso; rw [he, mem_triple] at h13; omega
      · exfalso; rw [he, mem_triple] at h13; omega
      · exfalso; rw [he, mem_triple] at h13; omega
      · exfalso; rw [he, mem_quad] at h13
        exact e4 (he.trans (by rw [show a = 13 by omega]))
      · exfalso; rw [he, mem_quad] at h13; omega
    subst hm45
    have h45 : ∃ c, 8 ≤ c ∧ c ≤ 18 ∧ c ≠ 11 ∧ ({4, 5, 13} : Multiset ℕ) = {4, 5, c} :=
      ⟨13, by omega, by omega, by omega, rfl⟩
    have hnvv : nv ({4, 5, 13} : Multiset ℕ) = 5 := by
      rw [hnv, if_neg (by decide), if_pos h45]
    rw [hw1, if_neg hdsb, if_pos hr, hnvv]
    norm_num
  by_cases hsr : isSemiReg m
  · exfalso
    rcases (hsemireg _).1 hsr with he | ⟨a, ha1, ha2, he⟩ | he | he | he | he | he | he | he
    all_goals
      first
        | (rw [he, mem_triple] at h13; omega)
        | exact e5 he
  by_cases hts' : isTS m
  · rw [hw1, if_neg hdsb, if_neg hr, if_neg hsr, if_pos hts']
  have hc1 : m ≠ ({3, 3, 11} : Multiset ℕ) := by
    intro h; rw [h, mem_triple] at h13; omega
  have hc2 : m ≠ ({3, 3, 3, 11} : Multiset ℕ) := by
    intro h; rw [h, mem_quad] at h13; omega
  have hc3 : m ≠ ({3, 3, 4, 7} : Multiset ℕ) := by
    intro h; rw [h, mem_quad] at h13; omega
  have hc4 : ¬ (m = ({3, 3, 4, 5} : Multiset ℕ) ∨ m = {4, 5, 6}) := by
    rintro (h | h)
    · rw [h, mem_quad] at h13; omega
    · rw [h, mem_triple] at h13; omega
  have hc5 : ¬ (m = ({3, 7, 8} : Multiset ℕ) ∨ m = {3, 7, 9}) := by
    rintro (h | h) <;> (rw [h, mem_triple] at h13; omega)
  have hc6 : ¬ (m = ({3, 4, 6} : Multiset ℕ) ∨ m = {3, 4, 8} ∨ m = {3, 4, 9} ∨
      m = {3, 4, 10} ∨ m = {3, 4, 12}) := by
    rintro (h | h | h | h | h) <;> (rw [h, mem_triple] at h13; omega)
  have hc7 : ¬ ∃ a, m = ({3, 4, a} : Multiset ℕ) := by
    rintro ⟨a, h⟩
    rw [h, mem_triple] at h13
    exact e2 (h.trans (by rw [show a = 13 by omega]))
  rw [hw1, if_neg hdsb, if_neg hr, if_neg hsr, if_neg hts', if_neg hc1, if_neg hc2,
    if_neg hc3, if_neg hc4, if_neg hc5, if_neg hc6, if_neg hc7]
include hok hdia hbigv hspade hreg hsemireg hts hnv hw1 in
private theorem spec13 (r : Equiv.Perm G.Dart) (b : Bool) (v : Fin n) (B : Prop)
    (hb : b = true ↔ B)
    (φ : Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (A : Finset (Quot (faceSuccessor r).SameCycle ⊕ Bool))
    (rem : Quot (faceSuccessor r).SameCycle ⊕ Bool) (s1v d1v : ℚ) (m : Multiset ℕ)
    (hphi : ∀ τ, φ τ =
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then w1 b m (faceSize r d) else 0))
      + (if τ = Sum.inr false then s1v else 0)
      + (if τ = Sum.inr true then d1v else 0)
      + (∑ t ∈ A, if t = τ then qq m else 0)
      + (if τ = rem then (cap m - (A.card : ℚ)) * qq m else 0))
    (hm : Multiset.map (faceSize r)
      (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val = m)
    (hAsz : ∀ t ∈ A, ∀ σ', t = Sum.inl σ' →
      Quot.lift (faceSize r) (faceSize_const r) σ' = 11 ∨
        (14 ≤ Quot.lift (faceSize r) (faceSize_const r) σ' ∧
          Quot.lift (faceSize r) (faceSize_const r) σ' ≠ 19))
    (hremsz : ∀ σ', rem = Sum.inl σ' → Quot.lift (faceSize r) (faceSize_const r) σ' = 5)
    (σ : Quot (faceSuccessor r).SameCycle)
    (hk : Quot.lift (faceSize r) (faceSize_const r) σ = 13)
    (hd : ∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) :
    (m = {3, 3, 13} → φ (Sum.inl σ) = 1) ∧ (m = {3, 4, 13} → φ (Sum.inl σ) = 1/2)
      ∧ (m = {4, 4, 13} → φ (Sum.inl σ) = 1) ∧ (m = {3, 3, 3, 13} → φ (Sum.inl σ) = 1)
      ∧ (m = {3, 11, 13} → (B → φ (Sum.inl σ) = 4/7) ∧ (¬ B → φ (Sum.inl σ) = 6/7))
      ∧ (m ≠ {3, 3, 13} → m ≠ {3, 4, 13} → m ≠ {4, 4, 13} → m ≠ {3, 3, 3, 13} →
          m ≠ {3, 11, 13} → φ (Sum.inl σ) = 0) := by
  obtain ⟨d0, hd0, hσ⟩ := hd
  have hsz : faceSize r d0 = 13 := faceSize_of_quot r σ 13 hk d0 hσ
  have hA : ∀ t ∈ A, t ≠ Sum.inl σ := fun t ht =>
    legal_target_ne r σ 13 hk t (fun σ' hts' => by
      rcases hAsz t ht σ' hts' with h | ⟨h1, h2⟩ <;> omega)
  have hrem : rem ≠ Sum.inl σ :=
    legal_target_ne r σ 13 hk rem (fun σ' hts' => by rw [hremsz σ' hts']; omega)
  have h13m : (13 : ℕ) ∈ m := by
    rw [← hm]
    exact Multiset.mem_map.2 ⟨d0, by simp [hd0], hsz⟩
  have key : ∀ hc : Multiset.count 13 m = 1, φ (Sum.inl σ) = w1 b m 13 :=
    fun hc => spec_exact r v φ A rem (w1 b m) s1v d1v (qq m) (cap m) hphi m hm σ d0 13 hd0 hσ
      hsz hc hA hrem
  refine ⟨fun hmm => ?_, fun hmm => ?_, fun hmm => ?_, fun hmm => ?_, fun hmm => ?_,
    fun n1 n2 n3 n4 n5 => ?_⟩
  · rw [key (by rw [hmm]; decide), hmm]
    exact w1_33N (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
      (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hdia := hdia)
      (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hnv := hnv) (hw1 := hw1) (b := b)
      (N := 13) (hN1 := by omega) (hN2 := by omega) (hN3 := by omega)
  · rw [key (by rw [hmm]; decide), hmm]
    exact w1_34N (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
      (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hok := hok)
      (hdia := hdia) (hbigv := hbigv) (hspade := hspade) (hreg := hreg)
      (hsemireg := hsemireg) (hts := hts) (hw1 := hw1) (b := b) (N := 13) (hN1 := by omega)
      (hN2 := by omega)
  · rw [key (by rw [hmm]; decide), hmm]
    exact w1_4413 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
      (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hdia := hdia)
      (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hnv := hnv) (hw1 := hw1) (b := b)
  · rw [key (by rw [hmm]; decide), hmm]
    exact w1_333N (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
      (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hdia := hdia)
      (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hnv := hnv) (hw1 := hw1) (b := b)
      (N := 13) (hN1 := by omega) (hN2 := by omega) (hN3 := by omega)
  · have he : φ (Sum.inl σ) = (if b then (4 : ℚ)/7 else 6/7) := by
      rw [key (by rw [hmm]; decide), hmm]
      exact w1_31113b (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
        (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hdia := hdia)
        (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hsemireg := hsemireg) (hw1 := hw1)
        (b := b)
    exact ⟨fun hB => by rw [he, if_pos (hb.2 hB)],
      fun hB => by rw [he, if_neg (fun hbt => hB (hb.1 hbt))]⟩
  · refine spec_zero r v φ A rem (w1 b m) s1v d1v (qq m) (cap m) hphi σ hA hrem ?_
    intro d hdv hdq
    rw [faceSize_of_quot r σ 13 hk d hdq]
    exact w1_zero_13 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
      (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hreg := hreg)
      (hsemireg := hsemireg) (hnv := hnv) (hw1 := hw1) (b := b) (m := m) (h13 := h13m)
      (e1 := n1) (e2 := n2) (e3 := n3) (e4 := n4) (e5 := n5)
private theorem spec13_absent (r : Equiv.Perm G.Dart) (b : Bool) (v : Fin n)
    (φ : Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (A : Finset (Quot (faceSuccessor r).SameCycle ⊕ Bool))
    (rem : Quot (faceSuccessor r).SameCycle ⊕ Bool) (s1v d1v : ℚ) (m : Multiset ℕ)
    (hphi : ∀ τ, φ τ =
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then w1 b m (faceSize r d) else 0))
      + (if τ = Sum.inr false then s1v else 0)
      + (if τ = Sum.inr true then d1v else 0)
      + (∑ t ∈ A, if t = τ then qq m else 0)
      + (if τ = rem then (cap m - (A.card : ℚ)) * qq m else 0))
    (hAsz : ∀ t ∈ A, ∀ σ', t = Sum.inl σ' →
      Quot.lift (faceSize r) (faceSize_const r) σ' = 11 ∨
        (14 ≤ Quot.lift (faceSize r) (faceSize_const r) σ' ∧
          Quot.lift (faceSize r) (faceSize_const r) σ' ≠ 19))
    (hremsz : ∀ σ', rem = Sum.inl σ' → Quot.lift (faceSize r) (faceSize_const r) σ' = 5)
    (σ : Quot (faceSuccessor r).SameCycle)
    (hk : Quot.lift (faceSize r) (faceSize_const r) σ = 13)
    (hno : ¬ ∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) :
    φ (Sum.inl σ) = 0 := by
  have hA : ∀ t ∈ A, t ≠ Sum.inl σ := fun t ht =>
    legal_target_ne r σ 13 hk t (fun σ' hts' => by
      rcases hAsz t ht σ' hts' with h | ⟨h1, h2⟩ <;> omega)
  have hrem : rem ≠ Sum.inl σ :=
    legal_target_ne r σ 13 hk rem (fun σ' hts' => by rw [hremsz σ' hts']; omega)
  refine spec_zero r v φ A rem (w1 b m) s1v d1v (qq m) (cap m) hphi σ hA hrem ?_
  intro d hdv hdq
  exact absurd ⟨d, hdv, hdq⟩ hno
include hdia hbigv hspade hnv hw1 in
private theorem w1_3aN (b : Bool) (a N : ℕ) (ha1 : 3 ≤ a) (ha2 : a ≤ 10) (hN1 : 14 ≤ N)
    (hN2 : N ≤ 41) (hN3 : N ≠ 19) (hr : isReg ({3, a, N} : Multiset ℕ)) :
    w1 b ({3, a, N} : Multiset ℕ) N = 1 := by
  have hnd : ¬ isDia ({3, a, N} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h'
    · obtain ⟨c1, c2, c3⟩ := triple_sorted 3 a N 5 6 7 (by omega) (by omega) h'
      omega
    · exact triple_ne_quad 3 a N 3 3 5 7 h'
  have hnb : ¬ isBigV ({3, a, N} : Multiset ℕ) := fun h => by
    obtain ⟨M, hM, _⟩ := (hbigv _).1 h
    rw [mem_triple] at hM; omega
  have hns : ¬ isSpade ({3, a, N} : Multiset ℕ) := fun h => by
    have := spade_numeric 3 a N (by omega) (by omega) ((hspade _).1 h); omega
  have h45 : ¬ ∃ c, 8 ≤ c ∧ c ≤ 18 ∧ c ≠ 11 ∧ ({3, a, N} : Multiset ℕ) = {4, 5, c} := by
    rintro ⟨c, hc1, hc2, _, h⟩
    obtain ⟨d1, d2, d3⟩ := triple_sorted 3 a N 4 5 c (by omega) (by omega) h
    omega
  have h3112 : ({3, a, N} : Multiset ℕ) ≠ {3, 11, 12} := by
    intro h
    obtain ⟨d1, d2, d3⟩ := triple_sorted 3 a N 3 11 12 (by omega) (by omega) h
    omega
  have h47 : ¬ (({3, a, N} : Multiset ℕ) = {4, 7, 8} ∨
      ({3, a, N} : Multiset ℕ) = {4, 7, 9}) := by
    rintro (h | h)
    · obtain ⟨d1, d2, d3⟩ := triple_sorted 3 a N 4 7 8 (by omega) (by omega) h
      omega
    · obtain ⟨d1, d2, d3⟩ := triple_sorted 3 a N 4 7 9 (by omega) (by omega) h
      omega
  have hnvv : nv ({3, a, N} : Multiset ℕ) = N := by
    rw [hnv, if_neg h3112, if_neg h45, if_neg h47, sup_triple]; omega
  rw [hw1, if_neg (by rintro (h | h | h); exacts [hnd h, hns h, hnb h]), if_pos hr, hnvv,
    if_pos rfl]
include hok hdia hbigv hspade hreg hsemireg hw1 in
private theorem w1_35Nsr (b : Bool) (N : ℕ) (hN1 : 14 ≤ N) (hN2 : N ≤ 39) :
    w1 b ({3, 5, N} : Multiset ℕ) N = 1/2 := by
  have hnd : ¬ isDia ({3, 5, N} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h'
    · obtain ⟨c1, c2, c3⟩ := triple_sorted 3 5 N 5 6 7 (by omega) (by omega) h'
      omega
    · exact triple_ne_quad 3 5 N 3 3 5 7 h'
  have hnb : ¬ isBigV ({3, 5, N} : Multiset ℕ) := fun h => by
    obtain ⟨M, hM, _⟩ := (hbigv _).1 h
    rw [mem_triple] at hM; omega
  have hns : ¬ isSpade ({3, 5, N} : Multiset ℕ) := fun h => by
    have := spade_numeric 3 5 N (by omega) (by omega) ((hspade _).1 h); omega
  have hnr : ¬ isReg ({3, 5, N} : Multiset ℕ) := fun h => by
    have := reg_numeric 3 5 N (by omega) (by omega) ((hreg _).1 h); omega
  have hsr : isSemiReg ({3, 5, N} : Multiset ℕ) :=
    (hsemireg _).2 (Or.inr (Or.inl ⟨N, by omega, by omega, rfl⟩))
  have hc1 : ({3, 5, N} : Multiset ℕ) ≠ {3, 5, 11} := by
    intro h
    obtain ⟨d1, d2, d3⟩ := triple_sorted 3 5 N 3 5 11 (by omega) (by omega) h
    omega
  have hds : ¬ (isDia ({3, 5, N} : Multiset ℕ) ∨ isSpade ({3, 5, N} : Multiset ℕ) ∨
      isBigV ({3, 5, N} : Multiset ℕ)) := by
    rintro (h | h | h); exacts [hnd h, hns h, hnb h]
  by_cases h20 : 20 ≤ N
  · rw [hw1, if_neg hds, if_neg hnr, if_pos hsr, if_neg hc1,
      if_pos (⟨N, h20, by omega, rfl⟩ :
        ∃ c, 20 ≤ c ∧ c ≤ 39 ∧ ({3, 5, N} : Multiset ℕ) = {3, 5, c}),
      if_pos (by omega : 13 ≤ N)]
  · have h2039 : ¬ ∃ c, 20 ≤ c ∧ c ≤ 39 ∧ ({3, 5, N} : Multiset ℕ) = {3, 5, c} := by
      rintro ⟨c, hc2, hc3, h⟩
      obtain ⟨d1, d2, d3⟩ := triple_sorted 3 5 N 3 5 c (by omega) (by omega) h
      omega
    have hc4 : ({3, 5, N} : Multiset ℕ) ≠ {3, 11, 13} := by
      intro h
      obtain ⟨d1, d2, d3⟩ := triple_sorted 3 5 N 3 11 13 (by omega) (by omega) h
      omega
    have hc5 : ({3, 5, N} : Multiset ℕ) ≠ {4, 5, 19} := by
      intro h
      obtain ⟨d1, d2, d3⟩ := triple_sorted 3 5 N 4 5 19 (by omega) (by omega) h
      omega
    rw [hw1, if_neg hds, if_neg hnr, if_pos hsr, if_neg hc1, if_neg h2039, if_neg hc4,
      if_neg hc5, if_pos ((hok N).2 (by omega))]
include hreg hsemireg hts hnv hw1 in
private theorem w1_zero_no3g (b : Bool) (N : ℕ) (hN1 : 14 ≤ N) (hN2 : N ≤ 41) (hN3 : N ≠ 19)
    (m : Multiset ℕ) (h3 : (3 : ℕ) ∉ m) (hNm : N ∈ m) : w1 b m N = 0 := by
  have hnsr : ¬ isSemiReg m := by
    intro hh
    rcases (hsemireg _).1 hh with he | ⟨a, ha1, ha2, he⟩ | he | he | he | he | he | he | he
    all_goals (rw [he, mem_triple] at h3 hNm; omega)
  have hnts : ¬ isTS m := fun hh => by have := (hts _).1 hh N hNm; omega
  by_cases hdsb : isDia m ∨ isSpade m ∨ isBigV m
  · rw [hw1, if_pos hdsb]
  by_cases hr : isReg m
  · have hm45 : m = ({4, 5, N} : Multiset ℕ) ∧ N ≤ 18 := by
      rcases (hreg _).1 hr with ⟨a, ha1, ha2, ha3, he⟩ | he | he | ⟨a, ha1, ha2, ha3, he⟩
        | ⟨a, ha1, ha2, ha3, he⟩ | ⟨a, ha1, ha2, ha3, he⟩ | ⟨a, ha1, ha2, ha3, he⟩
        | ⟨a, ha1, ha2, he⟩ | he | ⟨a, ha1, he⟩ | ⟨a, ha1, ha2, ha3, he⟩ | he | he | he | he
        | ⟨a, ha1, ha2, ha3, he⟩ | he
      all_goals
        first
          | (exfalso; rw [he, mem_triple] at h3 hNm; omega)
          | (exfalso; rw [he, mem_quad] at h3 hNm; omega)
          | (rw [he, mem_triple] at h3 hNm;
             exact ⟨by rw [he, show a = N by omega], by omega⟩)
    obtain ⟨hmm, h18⟩ := hm45
    subst hmm
    have h45 : ∃ c, 8 ≤ c ∧ c ≤ 18 ∧ c ≠ 11 ∧ ({4, 5, N} : Multiset ℕ) = {4, 5, c} :=
      ⟨N, by omega, h18, by omega, rfl⟩
    have h3112 : ({4, 5, N} : Multiset ℕ) ≠ {3, 11, 12} := by
      intro h
      obtain ⟨d1, d2, d3⟩ := triple_sorted 4 5 N 3 11 12 (by omega) (by omega) h
      omega
    have hnvv : nv ({4, 5, N} : Multiset ℕ) = 5 := by
      rw [hnv, if_neg h3112, if_pos h45]
    rw [hw1, if_neg hdsb, if_pos hr, hnvv, if_neg (by omega : ¬ (N = 5))]
  · have hc1 : m ≠ ({3, 3, 11} : Multiset ℕ) := by
      intro h; rw [h] at h3; exact h3 (by simp)
    have hc2 : m ≠ ({3, 3, 3, 11} : Multiset ℕ) := by
      intro h; rw [h] at h3; exact h3 (by simp)
    have hc3 : m ≠ ({3, 3, 4, 7} : Multiset ℕ) := by
      intro h; rw [h] at h3; exact h3 (by simp)
    have hc4 : ¬ (m = ({3, 3, 4, 5} : Multiset ℕ) ∨ m = {4, 5, 6}) := by
      rintro (h | h)
      · rw [h] at h3; exact h3 (by simp)
      · rw [h, mem_triple] at hNm; omega
    have hc5 : ¬ (m = ({3, 7, 8} : Multiset ℕ) ∨ m = {3, 7, 9}) := by
      rintro (h | h) <;> (rw [h] at h3; exact h3 (by simp))
    have hc6 : ¬ (m = ({3, 4, 6} : Multiset ℕ) ∨ m = {3, 4, 8} ∨ m = {3, 4, 9} ∨
        m = {3, 4, 10} ∨ m = {3, 4, 12}) := by
      rintro (h | h | h | h | h) <;> (rw [h] at h3; exact h3 (by simp))
    have hc7 : ¬ ∃ a, m = ({3, 4, a} : Multiset ℕ) := by
      rintro ⟨a, h⟩; rw [h] at h3; exact h3 (by simp)
    rw [hw1, if_neg hdsb, if_neg hr, if_neg hnsr, if_neg hnts, if_neg hc1, if_neg hc2,
      if_neg hc3, if_neg hc4, if_neg hc5, if_neg hc6, if_neg hc7]
include hts hqq in
private theorem qq_zero_no3g (N : ℕ) (hN1 : 14 ≤ N) (m : Multiset ℕ)
    (h3 : (3 : ℕ) ∉ m) (hNm : N ∈ m) : qq m = 0 := by
  by_cases h5 : isDia m ∨ isSpade m ∨ isBigV m ∨ isReg m ∨ isSemiReg m
  · rw [hqq, if_pos h5]
  · have hnts : ¬ isTS m := fun hh => by have := (hts _).1 hh N hNm; omega
    have hc1 : m ≠ ({3, 3, 11} : Multiset ℕ) := fun h => h3 (h ▸ (by simp))
    have hc2 : m ≠ ({3, 3, 12} : Multiset ℕ) := fun h => h3 (h ▸ (by simp))
    have hc3 : m ≠ ({3, 4, 6} : Multiset ℕ) := fun h => h3 (h ▸ (by simp))
    have hc4 : ¬ (m = ({3, 4, 8} : Multiset ℕ) ∨ m = {3, 4, 9} ∨ m = {3, 4, 10} ∨
        m = {3, 4, 12}) := by
      rintro (h | h | h | h) <;> exact h3 (h ▸ (by simp))
    have hc5 : ¬ ∃ a, m = ({3, 4, a} : Multiset ℕ) := fun ⟨a, h⟩ => h3 (h ▸ (by simp))
    have hc6 : m ≠ ({3, 6, 7} : Multiset ℕ) := fun h => h3 (h ▸ (by simp))
    have hc7 : ¬ (m = ({3, 7, 8} : Multiset ℕ) ∨ m = {3, 7, 9}) := by
      rintro (h | h) <;> exact h3 (h ▸ (by simp))
    have hc8 : ¬ (m = ({3, 7, 7} : Multiset ℕ) ∨ m = {3, 7, 10} ∨
        ∃ a b, 8 ≤ a ∧ a ≤ b ∧ b ≤ 10 ∧ m = {3, a, b}) := by
      rintro (h | h | ⟨a, b, _, _, _, h⟩) <;> exact h3 (h ▸ (by simp))
    have hc9 : m ≠ ({4, 5, 6} : Multiset ℕ) := by
      intro h; rw [h, mem_triple] at hNm; omega
    have hc10 : m ≠ ({3, 3, 3, 11} : Multiset ℕ) := fun h => h3 (h ▸ (by simp))
    have hc11 : m ≠ ({3, 3, 3, 12} : Multiset ℕ) := fun h => h3 (h ▸ (by simp))
    have hc12 : ¬ ∃ a, 5 ≤ a ∧ a ≤ 10 ∧ m = ({3, 3, 3, a} : Multiset ℕ) :=
      fun ⟨a, _, _, h⟩ => h3 (h ▸ (by simp))
    have hc13 : ¬ (m = ({3, 3, 4, 5} : Multiset ℕ) ∨ m = {3, 3, 4, 6}) := by
      rintro (h | h) <;> exact h3 (h ▸ (by simp))
    have hc14 : m ≠ ({3, 3, 4, 7} : Multiset ℕ) := fun h => h3 (h ▸ (by simp))
    have hc15 : m ≠ ({3, 4, 4, 5} : Multiset ℕ) := fun h => h3 (h ▸ (by simp))
    have hc16 : m ≠ ({3, 3, 3, 3, 5} : Multiset ℕ) := fun h => h3 (h ▸ (by simp))
    rw [hqq, if_neg h5, if_neg hnts, if_neg hc1, if_neg hc2, if_neg hc3, if_neg hc4,
      if_neg hc5, if_neg hc6, if_neg hc7, if_neg hc8, if_neg hc9, if_neg hc10, if_neg hc11,
      if_neg hc12, if_neg hc13, if_neg hc14, if_neg hc15, if_neg hc16]
include hok hdia hbigv hspade hreg hsemireg hts hnv hw1 hqq in
private theorem spec1439 (r : Equiv.Perm G.Dart) (b : Bool) (v : Fin n) (N : ℕ)
    (hN1 : 14 ≤ N) (hN2 : N ≤ 39) (hN3 : N ≠ 19)
    (φ : Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (A : Finset (Quot (faceSuccessor r).SameCycle ⊕ Bool))
    (rem : Quot (faceSuccessor r).SameCycle ⊕ Bool) (s1v d1v : ℚ) (m : Multiset ℕ)
    (hphi : ∀ τ, φ τ =
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then w1 b m (faceSize r d) else 0))
      + (if τ = Sum.inr false then s1v else 0)
      + (if τ = Sum.inr true then d1v else 0)
      + (∑ t ∈ A, if t = τ then qq m else 0)
      + (if τ = rem then (cap m - (A.card : ℚ)) * qq m else 0))
    (hm : Multiset.map (faceSize r)
      (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val = m)
    (hcapA : (A.card : ℚ) ≤ cap m)
    (σ : Quot (faceSuccessor r).SameCycle)
    (hk : Quot.lift (faceSize r) (faceSize_const r) σ = N)
    (hd : ∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) :
    ((3 : ℕ) ∉ m → φ (Sum.inl σ) = 0)
      ∧ (m = {3, 3, N} ∨ m = {3, 6, N} ∨ m = {3, 3, 3, N} → 1 ≤ φ (Sum.inl σ))
      ∧ (m = {3, 4, N} ∨ m = {3, 5, N} → 1/2 ≤ φ (Sum.inl σ))
      ∧ (∀ a, 7 ≤ a → a ≤ 10 → m = {3, a, N} → a * N < 6 * (a + N) →
          φ (Sum.inl σ) = 1) := by
  obtain ⟨d0, hd0, hσ⟩ := hd
  have hsz : faceSize r d0 = N := faceSize_of_quot r σ N hk d0 hσ
  have hNm : N ∈ m := by
    rw [← hm, ← hsz]
    exact Multiset.mem_map_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ d0, hd0⟩)
  have low : w1 b m N ≤ φ (Sum.inl σ) :=
    spec_lower r v φ A rem (w1 b m) s1v d1v (qq m) (cap m) hphi
      (fun j => w1_nonneg (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
        (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv)
        (w1 := w1) (hw1 := hw1) (b := b) (m := m) (j := j))
      (qq_nonneg (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
        (isSemiReg := isSemiReg) (isTS := isTS) (qq := qq) (hqq := hqq) (m := m))
      hcapA σ d0 N hd0 hσ hsz
  have key0 : Multiset.count N m = 1 → qq m = 0 → φ (Sum.inl σ) = w1 b m N :=
    fun hc hq0 => spec_exact_qq0 r v φ A rem (w1 b m) s1v d1v (qq m) (cap m) hphi m hm σ d0 N
      hd0 hσ hsz hc hq0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h3
    have hz : w1 b m N = 0 := w1_zero_no3g (isDia := isDia) (isSpade := isSpade)
      (isBigV := isBigV) (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (nv := nv)
      (hreg := hreg) (hsemireg := hsemireg) (hts := hts) (hnv := hnv) (w1 := w1) (hw1 := hw1)
      (b := b) (N := N) (hN1 := hN1) (hN2 := by omega) (hN3 := hN3) (m := m) (h3 := h3)
      (hNm := hNm)
    have hqz : qq m = 0 := qq_zero_no3g (isDia := isDia) (isSpade := isSpade)
      (isBigV := isBigV) (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS)
      (hts := hts) (qq := qq) (hqq := hqq) (N := N) (hN1 := hN1) (m := m) (h3 := h3)
      (hNm := hNm)
    have hface := phi_inl_qq0 r v φ A rem (fun d => w1 b m (faceSize r d)) s1v d1v (qq m)
      (cap m) hphi σ hqz
    rw [hface]
    refine Finset.sum_eq_zero fun d _ => ?_
    by_cases hq : (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
        Quot (faceSuccessor r).SameCycle ⊕ Bool) = Sum.inl σ
    · rw [if_pos hq]
      have hfd : faceSize r d = N := faceSize_of_quot r σ N hk d (by simpa using hq)
      rw [hfd, hz]
    · exact if_neg hq
  · rintro (hmm | hmm | hmm)
    · subst hmm
      rwa [w1_33N (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
        (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hdia := hdia)
        (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hnv := hnv) (hw1 := hw1) (b := b)
        (N := N) (hN1 := by omega) (hN2 := by omega) (hN3 := hN3)] at low
    · subst hmm
      rwa [w1_3aN (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
        (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hdia := hdia)
        (hbigv := hbigv) (hspade := hspade) (hnv := hnv) (hw1 := hw1) (b := b) (a := 6)
        (N := N) (ha1 := by omega) (ha2 := by omega) (hN1 := hN1) (hN2 := by omega)
        (hN3 := hN3)
        (hr := (hreg _).2 (by
          iterate 3 refine Or.inr ?_
          exact Or.inl ⟨N, by omega, by omega, hN3, rfl⟩))] at low
    · subst hmm
      rwa [w1_333N (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
        (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hdia := hdia)
        (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hnv := hnv) (hw1 := hw1) (b := b)
        (N := N) (hN1 := by omega) (hN2 := by omega) (hN3 := hN3)] at low
  · rintro (hmm | hmm)
    · subst hmm
      rwa [w1_34N (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
        (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hok := hok)
        (hdia := hdia) (hbigv := hbigv) (hspade := hspade) (hreg := hreg)
        (hsemireg := hsemireg) (hts := hts) (hw1 := hw1) (b := b) (N := N) (hN1 := by omega)
        (hN2 := by omega)] at low
    · subst hmm
      rwa [w1_35Nsr (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
        (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hok := hok)
        (hdia := hdia) (hbigv := hbigv) (hspade := hspade) (hreg := hreg)
        (hsemireg := hsemireg) (hw1 := hw1) (b := b) (N := N) (hN1 := hN1)
        (hN2 := hN2)] at low
  · intro a ha1 ha2 hmm hadm
    subst hmm
    have hr : isReg ({3, a, N} : Multiset ℕ) := by
      refine (hreg _).2 ?_
      rcases (by omega : a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10) with rfl | rfl | rfl | rfl
      · iterate 4 refine Or.inr ?_
        exact Or.inl ⟨N, by omega, by omega, hN3, rfl⟩
      · iterate 6 refine Or.inr ?_
        exact Or.inl ⟨N, by omega, by omega, hN3, rfl⟩
      · iterate 7 refine Or.inr ?_
        exact Or.inl ⟨N, by omega, by omega, rfl⟩
      · iterate 8 refine Or.inr ?_
        exact Or.inl (by rw [show N = 14 by omega])
    have hcount : Multiset.count N ({3, a, N} : Multiset ℕ) = 1 := by
      rw [count_triple, if_neg (by omega : ¬ (N = 3)), if_neg (by omega : ¬ (N = a)),
        if_pos rfl]
    rw [key0 hcount (qq_zero_of_reg (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
      (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (qq := qq) (hqq := hqq)
      (m := ({3, a, N} : Multiset ℕ)) (hr := hr))]
    exact w1_3aN (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
      (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hdia := hdia)
      (hbigv := hbigv) (hspade := hspade) (hnv := hnv) (hw1 := hw1) (b := b) (a := a)
      (N := N) (ha1 := by omega) (ha2 := ha2) (hN1 := hN1) (hN2 := by omega) (hN3 := hN3)
      (hr := hr)
include hreg hsemireg hnv hw1 in
private theorem w1_zero_7 (b : Bool) (m : Multiset ℕ) (h7 : (7 : ℕ) ∈ m)
    (e4 : (4 : ℕ) ∉ m) (e8 : (8 : ℕ) ∉ m) (e9 : (9 : ℕ) ∉ m) : w1 b m 7 = 0 := by
  by_cases hdsb : isDia m ∨ isSpade m ∨ isBigV m
  · rw [hw1, if_pos hdsb]
  by_cases hr : isReg m
  · have hnv7 : nv m ≠ 7 := by
      intro hh
      rw [hnv] at hh
      by_cases hex1 : m = ({3, 11, 12} : Multiset ℕ)
      · rw [if_pos hex1] at hh; omega
      by_cases hex2 : ∃ c, 8 ≤ c ∧ c ≤ 18 ∧ c ≠ 11 ∧ m = ({4, 5, c} : Multiset ℕ)
      · rw [if_neg hex1, if_pos hex2] at hh; omega
      by_cases hex3 : m = ({4, 7, 8} : Multiset ℕ) ∨ m = ({4, 7, 9} : Multiset ℕ)
      · rcases hex3 with hex3 | hex3 <;> (rw [hex3] at e4; exact e4 (by decide))
      rw [if_neg hex1, if_neg hex2, if_neg hex3] at hh
      rcases (hreg _).1 hr with ⟨a, ha1, ha2, ha3, he⟩ | he | he | ⟨a, ha1, ha2, ha3, he⟩
        | ⟨a, ha1, ha2, ha3, he⟩ | ⟨a, ha1, ha2, ha3, he⟩ | ⟨a, ha1, ha2, ha3, he⟩
        | ⟨a, ha1, ha2, he⟩ | he | ⟨a, ha1, he⟩ | ⟨a, ha1, ha2, ha3, he⟩ | he | he | he | he
        | ⟨a, ha1, ha2, ha3, he⟩ | he
      · rw [he, sup_triple] at hh; omega
      · rw [he, sup_triple] at hh; omega
      · rw [he, sup_triple] at hh; omega
      · rw [he, sup_triple] at hh; omega
      · rw [he, sup_triple] at hh; omega
      · rw [he, sup_triple] at hh; omega
      · rw [he, sup_triple] at hh; omega
      · rw [he, sup_triple] at hh; omega
      · rw [he, sup_triple] at hh; omega
      · rw [he, sup_triple] at hh
        have ha7 : a = 7 := by omega
        rw [he, ha7] at e4; exact e4 (by decide)
      · exact hex2 ⟨a, ha1, ha2, ha3, he⟩
      · rw [he] at e4; exact e4 (by decide)
      · rw [he, sup_triple] at hh; omega
      · exact hex3 (Or.inl he)
      · exact hex3 (Or.inr he)
      · rw [he, sup_quad] at hh; omega
      · rw [he, sup_quad] at hh; omega
    rw [hw1, if_neg hdsb, if_pos hr, if_neg hnv7.symm]
  by_cases hsr : isSemiReg m
  · exfalso
    rcases (hsemireg _).1 hsr with he | ⟨a, ha1, ha2, he⟩ | he | he | he | he | he | he | he
    · rw [he, mem_triple] at h7; omega
    · rw [he, mem_triple] at h7; omega
    · rw [he, mem_triple] at h7; omega
    · rw [he, mem_triple] at h7; omega
    · rw [he, mem_triple] at h7; omega
    · rw [he] at e4; exact e4 (by decide)
    · rw [he, mem_triple] at h7; omega
    · rw [he, mem_triple] at h7; omega
    · rw [he] at e4; exact e4 (by decide)
  by_cases hts' : isTS m
  · rw [hw1, if_neg hdsb, if_neg hr, if_neg hsr, if_pos hts']
  have hc1 : m ≠ ({3, 3, 11} : Multiset ℕ) := by intro h; rw [h, mem_triple] at h7; omega
  have hc2 : m ≠ ({3, 3, 3, 11} : Multiset ℕ) := by intro h; rw [h, mem_quad] at h7; omega
  have hc3 : m ≠ ({3, 3, 4, 7} : Multiset ℕ) := by
    intro h; rw [h] at e4; exact e4 (by decide)
  have hc4 : ¬ (m = ({3, 3, 4, 5} : Multiset ℕ) ∨ m = {4, 5, 6}) := by
    rintro (h | h) <;> (rw [h] at e4; exact e4 (by decide))
  have hc5 : ¬ (m = ({3, 7, 8} : Multiset ℕ) ∨ m = {3, 7, 9}) := by
    rintro (h | h)
    · rw [h] at e8; exact e8 (by decide)
    · rw [h] at e9; exact e9 (by decide)
  have hc6 : ¬ (m = ({3, 4, 6} : Multiset ℕ) ∨ m = {3, 4, 8} ∨ m = {3, 4, 9} ∨
      m = {3, 4, 10} ∨ m = {3, 4, 12}) := by
    rintro (h | h | h | h | h) <;> (rw [h] at e4; exact e4 (by decide))
  have hc7 : ¬ ∃ a, m = ({3, 4, a} : Multiset ℕ) := by
    rintro ⟨a, h⟩; rw [h] at e4; exact e4 ((mem_triple 3 4 a 4).2 (Or.inr (Or.inl rfl)))
  rw [hw1, if_neg hdsb, if_neg hr, if_neg hsr, if_neg hts', if_neg hc1, if_neg hc2,
    if_neg hc3, if_neg hc4, if_neg hc5, if_neg hc6, if_neg hc7]
include hdia hbigv hspade hreg hnv hw1 in
private theorem w1_478 (b : Bool) : w1 b ({4, 7, 8} : Multiset ℕ) 7 = 1 := by
  have hnd : ¬ isDia ({4, 7, 8} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h' <;> exact absurd h' (by decide)
  have hnb : ¬ isBigV ({4, 7, 8} : Multiset ℕ) := fun h => by
    obtain ⟨M, hM, _⟩ := (hbigv _).1 h
    rw [mem_triple] at hM; omega
  have hns : ¬ isSpade ({4, 7, 8} : Multiset ℕ) := fun h => by
    have := spade_numeric 4 7 8 (by omega) (by omega) ((hspade _).1 h); omega
  have hr : isReg ({4, 7, 8} : Multiset ℕ) := by
    refine (hreg _).2 ?_
    iterate 13 refine Or.inr ?_
    exact Or.inl rfl
  have h45 : ¬ ∃ c, 8 ≤ c ∧ c ≤ 18 ∧ c ≠ 11 ∧ ({4, 7, 8} : Multiset ℕ) = {4, 5, c} := by
    rintro ⟨c, hc1, hc2, _, h⟩
    obtain ⟨d1, d2, d3⟩ := triple_sorted 4 7 8 4 5 c (by omega) (by omega) h
    omega
  have hnvv : nv ({4, 7, 8} : Multiset ℕ) = 7 := by
    rw [hnv, if_neg (by decide), if_neg h45, if_pos (Or.inl rfl)]
  rw [hw1, if_neg (by rintro (h | h | h); exacts [hnd h, hns h, hnb h]), if_pos hr, hnvv,
    if_pos rfl]
include hdia hbigv hspade hreg hnv hw1 in
private theorem w1_479 (b : Bool) : w1 b ({4, 7, 9} : Multiset ℕ) 7 = 1 := by
  have hnd : ¬ isDia ({4, 7, 9} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h' <;> exact absurd h' (by decide)
  have hnb : ¬ isBigV ({4, 7, 9} : Multiset ℕ) := fun h => by
    obtain ⟨M, hM, _⟩ := (hbigv _).1 h
    rw [mem_triple] at hM; omega
  have hns : ¬ isSpade ({4, 7, 9} : Multiset ℕ) := fun h => by
    have := spade_numeric 4 7 9 (by omega) (by omega) ((hspade _).1 h); omega
  have hr : isReg ({4, 7, 9} : Multiset ℕ) := by
    refine (hreg _).2 ?_
    iterate 14 refine Or.inr ?_
    exact Or.inl rfl
  have h45 : ¬ ∃ c, 8 ≤ c ∧ c ≤ 18 ∧ c ≠ 11 ∧ ({4, 7, 9} : Multiset ℕ) = {4, 5, c} := by
    rintro ⟨c, hc1, hc2, _, h⟩
    obtain ⟨d1, d2, d3⟩ := triple_sorted 4 7 9 4 5 c (by omega) (by omega) h
    omega
  have hnvv : nv ({4, 7, 9} : Multiset ℕ) = 7 := by
    rw [hnv, if_neg (by decide), if_neg h45, if_pos (Or.inr rfl)]
  rw [hw1, if_neg (by rintro (h | h | h); exacts [hnd h, hns h, hnb h]), if_pos hr, hnvv,
    if_pos rfl]
include hdia hbigv hspade hreg hsemireg hts hw1 in
private theorem w1_3447 (b : Bool) : w1 b ({3, 3, 4, 7} : Multiset ℕ) 7 = 1/2 := by
  have hnd : ¬ isDia ({3, 3, 4, 7} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h'
    · exact quad_ne_triple 3 3 4 7 5 6 7 h'
    · exact absurd h' (by decide)
  have hnb : ¬ isBigV ({3, 3, 4, 7} : Multiset ℕ) := fun h => by
    obtain ⟨M, hM, _⟩ := (hbigv _).1 h
    rw [mem_quad] at hM; omega
  have hns : ¬ isSpade ({3, 3, 4, 7} : Multiset ℕ) := fun h => by
    rcases (hspade _).1 h with ⟨a, _, _, hh⟩ | ⟨a, _, _, hh⟩ | ⟨a, _, _, _, hh⟩
      | ⟨a, _, _, hh⟩ | ⟨a, _, _, hh⟩ | ⟨a, _, hh⟩ | ⟨a, _, _, _, _, _, _, hh⟩ | ⟨a, _, hh⟩
      | ⟨a, _, _, hh⟩ | hh | hh | ⟨a, _, hh⟩ | ⟨a, _, hh⟩
    all_goals
      first
        | exact quad_ne_triple 3 3 4 7 _ _ _ hh
        | (obtain ⟨c1, c2, c3, c4, c5⟩ := quad_facts 3 3 4 7 _ _ _ _ hh; omega)
  have hnr : ¬ isReg ({3, 3, 4, 7} : Multiset ℕ) := fun h => by
    rcases (hreg _).1 h with ⟨a, ha1, ha2, ha3, hh⟩ | hh | hh | ⟨a, ha1, ha2, ha3, hh⟩
      | ⟨a, ha1, ha2, ha3, hh⟩ | ⟨a, ha1, ha2, ha3, hh⟩ | ⟨a, ha1, ha2, ha3, hh⟩
      | ⟨a, ha1, ha2, hh⟩ | hh | ⟨a, ha1, hh⟩ | ⟨a, ha1, ha2, ha3, hh⟩ | hh | hh | hh | hh
      | ⟨a, ha1, ha2, ha3, hh⟩ | hh
    all_goals
      first
        | exact quad_ne_triple 3 3 4 7 _ _ _ hh
        | (obtain ⟨c1, c2, c3, c4, c5⟩ := quad_facts 3 3 4 7 _ _ _ _ hh; omega)
  have hnsr : ¬ isSemiReg ({3, 3, 4, 7} : Multiset ℕ) := fun h => by
    rcases (hsemireg _).1 h with hh | ⟨a, ha1, ha2, hh⟩ | hh | hh | hh | hh | hh | hh | hh
    all_goals exact quad_ne_triple 3 3 4 7 _ _ _ hh
  have hnts : ¬ isTS ({3, 3, 4, 7} : Multiset ℕ) := fun h => by
    have := (hts _).1 h 7 (by simp); omega
  have hc1 : ({3, 3, 4, 7} : Multiset ℕ) ≠ {3, 3, 11} := quad_ne_triple 3 3 4 7 3 3 11
  have hc2 : ({3, 3, 4, 7} : Multiset ℕ) ≠ {3, 3, 3, 11} := by decide
  rw [hw1, if_neg (by rintro (h | h | h); exacts [hnd h, hns h, hnb h]), if_neg hnr,
    if_neg hnsr, if_neg hnts, if_neg hc1, if_neg hc2, if_pos rfl, if_pos rfl]
include hok hdia hbigv hspade hreg hsemireg hts hw1 in
private theorem w1_347 (b : Bool) : w1 b ({3, 4, 7} : Multiset ℕ) 7 = 1/2 := by
  have hok' : ok 7 := (hok 7).2 (Or.inr (Or.inl rfl))
  have hnd : ¬ isDia ({3, 4, 7} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h'
    · exact absurd h' (by decide)
    · exact triple_ne_quad 3 4 7 3 3 5 7 h'
  have hnb : ¬ isBigV ({3, 4, 7} : Multiset ℕ) := fun h => by
    obtain ⟨M, hM, _⟩ := (hbigv _).1 h
    rw [mem_triple] at hM; omega
  have hns : ¬ isSpade ({3, 4, 7} : Multiset ℕ) := fun h => by
    have := spade_numeric 3 4 7 (by omega) (by omega) ((hspade _).1 h); omega
  have hnr : ¬ isReg ({3, 4, 7} : Multiset ℕ) := fun h => by
    have := reg_numeric 3 4 7 (by omega) (by omega) ((hreg _).1 h); omega
  have hnsr : ¬ isSemiReg ({3, 4, 7} : Multiset ℕ) := fun h => by
    have := semireg_numeric 3 4 7 (by omega) (by omega) ((hsemireg _).1 h); omega
  have hnts : ¬ isTS ({3, 4, 7} : Multiset ℕ) := fun h => by
    have := (hts _).1 h 7 (by simp); omega
  have hc1 : ({3, 4, 7} : Multiset ℕ) ≠ {3, 3, 11} := by decide
  have hc2 : ¬ (({3, 4, 7} : Multiset ℕ) = {3, 3, 4, 5} ∨ ({3, 4, 7} : Multiset ℕ) = {4, 5, 6}) := by
    rintro (h | h)
    · exact triple_ne_quad 3 4 7 3 3 4 5 h
    · exact absurd h (by decide)
  have hc3 : ¬ (({3, 4, 7} : Multiset ℕ) = {3, 7, 8} ∨ ({3, 4, 7} : Multiset ℕ) = {3, 7, 9}) := by
    rintro (h | h) <;> exact absurd h (by decide)
  have hc4 : ¬ (({3, 4, 7} : Multiset ℕ) = {3, 4, 6} ∨ ({3, 4, 7} : Multiset ℕ) = {3, 4, 8} ∨
      ({3, 4, 7} : Multiset ℕ) = {3, 4, 9} ∨ ({3, 4, 7} : Multiset ℕ) = {3, 4, 10} ∨
      ({3, 4, 7} : Multiset ℕ) = {3, 4, 12}) := by
    rintro (h | h | h | h | h) <;> exact absurd h (by decide)
  rw [hw1, if_neg (by rintro (h | h | h); exacts [hnd h, hns h, hnb h]), if_neg hnr,
    if_neg hnsr, if_neg hnts, if_neg hc1, if_neg (triple_ne_quad 3 4 7 3 3 3 11),
    if_neg (triple_ne_quad 3 4 7 3 3 4 7), if_neg hc2, if_neg hc3, if_neg hc4,
    if_pos ⟨7, rfl⟩, if_pos hok']
include hdia hbigv hspade hreg hnv hw1 in
private theorem w1_447 (b : Bool) : w1 b ({4, 4, 7} : Multiset ℕ) 7 = 1 := by
  have hnd : ¬ isDia ({4, 4, 7} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h' <;> exact absurd h' (by decide)
  have hnb : ¬ isBigV ({4, 4, 7} : Multiset ℕ) := fun h => by
    obtain ⟨M, hM, _⟩ := (hbigv _).1 h
    rw [mem_triple] at hM; omega
  have hns : ¬ isSpade ({4, 4, 7} : Multiset ℕ) := fun h => by
    have := spade_numeric 4 4 7 (by omega) (by omega) ((hspade _).1 h); omega
  have hr : isReg ({4, 4, 7} : Multiset ℕ) := by
    refine (hreg _).2 ?_
    iterate 9 refine Or.inr ?_
    exact Or.inl ⟨7, by omega, rfl⟩
  have h3112 : ({4, 4, 7} : Multiset ℕ) ≠ {3, 11, 12} := by decide
  have h45 : ¬ ∃ c, 8 ≤ c ∧ c ≤ 18 ∧ c ≠ 11 ∧ ({4, 4, 7} : Multiset ℕ) = {4, 5, c} := by
    rintro ⟨c, hc1, hc2, _, h⟩
    obtain ⟨d1, d2, d3⟩ := triple_sorted 4 4 7 4 5 c (by omega) (by omega) h
    omega
  have h47 : ¬ (({4, 4, 7} : Multiset ℕ) = {4, 7, 8} ∨ ({4, 4, 7} : Multiset ℕ) = {4, 7, 9}) := by
    rintro (h | h)
    · obtain ⟨d1, d2, d3⟩ := triple_sorted 4 4 7 4 7 8 (by omega) (by omega) h
      omega
    · obtain ⟨d1, d2, d3⟩ := triple_sorted 4 4 7 4 7 9 (by omega) (by omega) h
      omega
  have hnvv : nv ({4, 4, 7} : Multiset ℕ) = 7 := by
    rw [hnv, if_neg h3112, if_neg h45, if_neg h47, sup_triple]; omega
  rw [hw1, if_neg (by rintro (h | h | h); exacts [hnd h, hns h, hnb h]), if_pos hr, hnvv,
    if_pos rfl]
include hok hdia hbigv hspade hreg hsemireg hw1 in
private theorem w1_457 (b : Bool) : w1 b ({4, 5, 7} : Multiset ℕ) 7 = 1/2 := by
  have hok' : ok 7 := (hok 7).2 (Or.inr (Or.inl rfl))
  have hnd : ¬ isDia ({4, 5, 7} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h' <;> exact absurd h' (by decide)
  have hnb : ¬ isBigV ({4, 5, 7} : Multiset ℕ) := fun h => by
    obtain ⟨M, hM, _⟩ := (hbigv _).1 h
    rw [mem_triple] at hM; omega
  have hns : ¬ isSpade ({4, 5, 7} : Multiset ℕ) := fun h => by
    have := spade_numeric 4 5 7 (by omega) (by omega) ((hspade _).1 h); omega
  have hnr : ¬ isReg ({4, 5, 7} : Multiset ℕ) := fun h => by
    have := reg_numeric 4 5 7 (by omega) (by omega) ((hreg _).1 h); omega
  have hsr : isSemiReg ({4, 5, 7} : Multiset ℕ) := by
    refine (hsemireg _).2 ?_
    iterate 5 refine Or.inr ?_
    exact Or.inl rfl
  have hc1 : ({4, 5, 7} : Multiset ℕ) ≠ {3, 5, 11} := by decide
  have hc2 : ¬ ∃ a, 20 ≤ a ∧ a ≤ 39 ∧ ({4, 5, 7} : Multiset ℕ) = {3, 5, a} := by
    rintro ⟨a, ha1, ha2, h⟩
    obtain ⟨d1, d2, d3⟩ := triple_sorted 4 5 7 3 5 a (by omega) (by omega) h
    omega
  have hc3 : ({4, 5, 7} : Multiset ℕ) ≠ {3, 11, 13} := by decide
  have hc4 : ({4, 5, 7} : Multiset ℕ) ≠ {4, 5, 19} := by decide
  rw [hw1, if_neg (by rintro (h | h | h); exacts [hnd h, hns h, hnb h]), if_neg hnr,
    if_pos hsr, if_neg hc1, if_neg hc2, if_neg hc3, if_neg hc4, if_pos hok']
include hdia hbigv hspade hreg hnv hw1 in
private theorem w1_467 (b : Bool) : w1 b ({4, 6, 7} : Multiset ℕ) 7 = 1 := by
  have hnd : ¬ isDia ({4, 6, 7} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h' <;> exact absurd h' (by decide)
  have hnb : ¬ isBigV ({4, 6, 7} : Multiset ℕ) := fun h => by
    obtain ⟨M, hM, _⟩ := (hbigv _).1 h
    rw [mem_triple] at hM; omega
  have hns : ¬ isSpade ({4, 6, 7} : Multiset ℕ) := fun h => by
    have := spade_numeric 4 6 7 (by omega) (by omega) ((hspade _).1 h); omega
  have hr : isReg ({4, 6, 7} : Multiset ℕ) := by
    refine (hreg _).2 ?_
    iterate 11 refine Or.inr ?_
    exact Or.inl rfl
  have h3112 : ({4, 6, 7} : Multiset ℕ) ≠ {3, 11, 12} := by decide
  have h45 : ¬ ∃ c, 8 ≤ c ∧ c ≤ 18 ∧ c ≠ 11 ∧ ({4, 6, 7} : Multiset ℕ) = {4, 5, c} := by
    rintro ⟨c, hc1, hc2, _, h⟩
    obtain ⟨d1, d2, d3⟩ := triple_sorted 4 6 7 4 5 c (by omega) (by omega) h
    omega
  have h47 : ¬ (({4, 6, 7} : Multiset ℕ) = {4, 7, 8} ∨ ({4, 6, 7} : Multiset ℕ) = {4, 7, 9}) := by
    rintro (h | h)
    · obtain ⟨d1, d2, d3⟩ := triple_sorted 4 6 7 4 7 8 (by omega) (by omega) h
      omega
    · obtain ⟨d1, d2, d3⟩ := triple_sorted 4 6 7 4 7 9 (by omega) (by omega) h
      omega
  have hnvv : nv ({4, 6, 7} : Multiset ℕ) = 7 := by
    rw [hnv, if_neg h3112, if_neg h45, if_neg h47, sup_triple]; omega
  rw [hw1, if_neg (by rintro (h | h | h); exacts [hnd h, hns h, hnb h]), if_pos hr, hnvv,
    if_pos rfl]
include hok hdia hbigv hspade hreg hsemireg hw1 in
private theorem w1_477 (b : Bool) : w1 b ({4, 7, 7} : Multiset ℕ) 7 = 1/2 := by
  have hok' : ok 7 := (hok 7).2 (Or.inr (Or.inl rfl))
  have hnd : ¬ isDia ({4, 7, 7} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h' <;> exact absurd h' (by decide)
  have hnb : ¬ isBigV ({4, 7, 7} : Multiset ℕ) := fun h => by
    obtain ⟨M, hM, _⟩ := (hbigv _).1 h
    rw [mem_triple] at hM; omega
  have hns : ¬ isSpade ({4, 7, 7} : Multiset ℕ) := fun h => by
    have := spade_numeric 4 7 7 (by omega) (by omega) ((hspade _).1 h); omega
  have hnr : ¬ isReg ({4, 7, 7} : Multiset ℕ) := fun h => by
    have := reg_numeric 4 7 7 (by omega) (by omega) ((hreg _).1 h); omega
  have hsr : isSemiReg ({4, 7, 7} : Multiset ℕ) := by
    refine (hsemireg _).2 ?_
    iterate 8 refine Or.inr ?_
    exact rfl
  have hc1 : ({4, 7, 7} : Multiset ℕ) ≠ {3, 5, 11} := by decide
  have hc2 : ¬ ∃ a, 20 ≤ a ∧ a ≤ 39 ∧ ({4, 7, 7} : Multiset ℕ) = {3, 5, a} := by
    rintro ⟨a, ha1, ha2, h⟩
    obtain ⟨d1, d2, d3⟩ := triple_sorted 4 7 7 3 5 a (by omega) (by omega) h
    omega
  have hc3 : ({4, 7, 7} : Multiset ℕ) ≠ {3, 11, 13} := by decide
  have hc4 : ({4, 7, 7} : Multiset ℕ) ≠ {4, 5, 19} := by decide
  rw [hw1, if_neg (by rintro (h | h | h); exacts [hnd h, hns h, hnb h]), if_neg hnr,
    if_pos hsr, if_neg hc1, if_neg hc2, if_neg hc3, if_neg hc4, if_pos hok']
include hdia hbigv hspade hreg hsemireg hts hw1 in
private theorem w1_378 (b : Bool) : w1 b ({3, 7, 8} : Multiset ℕ) 7 = 1/2 := by
  have hnd : ¬ isDia ({3, 7, 8} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h' <;> exact absurd h' (by decide)
  have hnb : ¬ isBigV ({3, 7, 8} : Multiset ℕ) := fun h => by
    obtain ⟨M, hM, _⟩ := (hbigv _).1 h
    rw [mem_triple] at hM; omega
  have hns : ¬ isSpade ({3, 7, 8} : Multiset ℕ) := fun h => by
    have := spade_numeric 3 7 8 (by omega) (by omega) ((hspade _).1 h); omega
  have hnr : ¬ isReg ({3, 7, 8} : Multiset ℕ) := fun h => by
    have := reg_numeric 3 7 8 (by omega) (by omega) ((hreg _).1 h); omega
  have hnsr : ¬ isSemiReg ({3, 7, 8} : Multiset ℕ) := fun h => by
    have := semireg_numeric 3 7 8 (by omega) (by omega) ((hsemireg _).1 h); omega
  have hnts : ¬ isTS ({3, 7, 8} : Multiset ℕ) := fun h => by
    have := (hts _).1 h 7 (by simp); omega
  have hc1 : ({3, 7, 8} : Multiset ℕ) ≠ {3, 3, 11} := by decide
  have hc2 : ({3, 7, 8} : Multiset ℕ) ≠ {3, 3, 3, 11} := triple_ne_quad 3 7 8 3 3 3 11
  have hc3 : ({3, 7, 8} : Multiset ℕ) ≠ {3, 3, 4, 7} := triple_ne_quad 3 7 8 3 3 4 7
  have hc4 : ¬ (({3, 7, 8} : Multiset ℕ) = {3, 3, 4, 5} ∨ ({3, 7, 8} : Multiset ℕ) = {4, 5, 6}) := by
    rintro (h | h)
    · exact triple_ne_quad 3 7 8 3 3 4 5 h
    · exact absurd h (by decide)
  rw [hw1, if_neg (by rintro (h | h | h); exacts [hnd h, hns h, hnb h]), if_neg hnr,
    if_neg hnsr, if_neg hnts, if_neg hc1, if_neg hc2, if_neg hc3, if_neg hc4,
    if_pos (Or.inl rfl), if_pos rfl]
include hdia hbigv hspade hreg hsemireg hts hw1 in
private theorem w1_379 (b : Bool) : w1 b ({3, 7, 9} : Multiset ℕ) 7 = 1/2 := by
  have hnd : ¬ isDia ({3, 7, 9} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h' <;> exact absurd h' (by decide)
  have hnb : ¬ isBigV ({3, 7, 9} : Multiset ℕ) := fun h => by
    obtain ⟨M, hM, _⟩ := (hbigv _).1 h
    rw [mem_triple] at hM; omega
  have hns : ¬ isSpade ({3, 7, 9} : Multiset ℕ) := fun h => by
    have := spade_numeric 3 7 9 (by omega) (by omega) ((hspade _).1 h); omega
  have hnr : ¬ isReg ({3, 7, 9} : Multiset ℕ) := fun h => by
    have := reg_numeric 3 7 9 (by omega) (by omega) ((hreg _).1 h); omega
  have hnsr : ¬ isSemiReg ({3, 7, 9} : Multiset ℕ) := fun h => by
    have := semireg_numeric 3 7 9 (by omega) (by omega) ((hsemireg _).1 h); omega
  have hnts : ¬ isTS ({3, 7, 9} : Multiset ℕ) := fun h => by
    have := (hts _).1 h 7 (by simp); omega
  have hc1 : ({3, 7, 9} : Multiset ℕ) ≠ {3, 3, 11} := by decide
  have hc2 : ({3, 7, 9} : Multiset ℕ) ≠ {3, 3, 3, 11} := triple_ne_quad 3 7 9 3 3 3 11
  have hc3 : ({3, 7, 9} : Multiset ℕ) ≠ {3, 3, 4, 7} := triple_ne_quad 3 7 9 3 3 4 7
  have hc4 : ¬ (({3, 7, 9} : Multiset ℕ) = {3, 3, 4, 5} ∨ ({3, 7, 9} : Multiset ℕ) = {4, 5, 6}) := by
    rintro (h | h)
    · exact triple_ne_quad 3 7 9 3 3 4 5 h
    · exact absurd h (by decide)
  rw [hw1, if_neg (by rintro (h | h | h); exacts [hnd h, hns h, hnb h]), if_neg hnr,
    if_neg hnsr, if_neg hnts, if_neg hc1, if_neg hc2, if_neg hc3, if_neg hc4,
    if_pos (Or.inr rfl), if_pos rfl]
include hok hdia hbigv hspade hreg hsemireg hts hnv hw1 hqq in
private theorem spec7 (r : Equiv.Perm G.Dart) (b : Bool) (v : Fin n)
    (φ : Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (A : Finset (Quot (faceSuccessor r).SameCycle ⊕ Bool))
    (rem : Quot (faceSuccessor r).SameCycle ⊕ Bool) (s1v d1v : ℚ) (m : Multiset ℕ)
    (hphi : ∀ τ, φ τ =
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then w1 b m (faceSize r d) else 0))
      + (if τ = Sum.inr false then s1v else 0)
      + (if τ = Sum.inr true then d1v else 0)
      + (∑ t ∈ A, if t = τ then qq m else 0)
      + (if τ = rem then (cap m - (A.card : ℚ)) * qq m else 0))
    (hm : Multiset.map (faceSize r)
      (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val = m)
    (hAsz : ∀ t ∈ A, ∀ σ', t = Sum.inl σ' →
      Quot.lift (faceSize r) (faceSize_const r) σ' = 11 ∨
        (14 ≤ Quot.lift (faceSize r) (faceSize_const r) σ' ∧
          Quot.lift (faceSize r) (faceSize_const r) σ' ≠ 19))
    (hremsz : ∀ σ', rem = Sum.inl σ' → Quot.lift (faceSize r) (faceSize_const r) σ' = 5)
    (hcapA : (A.card : ℚ) ≤ cap m)
    (σ : Quot (faceSuccessor r).SameCycle)
    (hk : Quot.lift (faceSize r) (faceSize_const r) σ = 7)
    (hd : ∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) :
    (4 ∉ m → 8 ∉ m → 9 ∉ m → φ (Sum.inl σ) = 0) ∧
      (m = {4, 7, 8} ∨ m = {4, 7, 9} → φ (Sum.inl σ) = 1) ∧
      (m = {3, 3, 4, 7} → 1 / 2 ≤ φ (Sum.inl σ)) ∧
      (m = {3, 4, 7} ∨ m = {4, 4, 7} ∨ m = {4, 5, 7} ∨ m = {4, 6, 7} ∨ m = {4, 7, 7} ∨
        m = {3, 7, 8} ∨ m = {3, 7, 9} → 1 / 2 ≤ φ (Sum.inl σ)) := by
  obtain ⟨d0, hd0, hσ⟩ := hd
  have hsz : faceSize r d0 = 7 := faceSize_of_quot r σ 7 hk d0 hσ
  have hA : ∀ t ∈ A, t ≠ Sum.inl σ := fun t ht =>
    legal_target_ne r σ 7 hk t (fun σ' hts' => by
      rcases hAsz t ht σ' hts' with h | ⟨h1, h2⟩ <;> omega)
  have hrem : rem ≠ Sum.inl σ :=
    legal_target_ne r σ 7 hk rem (fun σ' hts' => by rw [hremsz σ' hts']; omega)
  have h7m : (7 : ℕ) ∈ m := by
    rw [← hm]; exact Multiset.mem_map.2 ⟨d0, by simp [hd0], hsz⟩
  have key : ∀ hc : Multiset.count 7 m = 1, φ (Sum.inl σ) = w1 b m 7 :=
    fun hc => spec_exact r v φ A rem (w1 b m) s1v d1v (qq m) (cap m) hphi m hm σ d0 7 hd0 hσ
      hsz hc hA hrem
  refine ⟨fun n4 n8 n9 => ?_, fun hmm => ?_, fun hmm => ?_, fun hmm => ?_⟩
  · exact spec_zero r v φ A rem (w1 b m) s1v d1v (qq m) (cap m) hphi σ hA hrem (fun d hdv hdq => by
      rw [faceSize_of_quot r σ 7 hk d hdq]
      exact w1_zero_7 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
        (isSemiReg := isSemiReg) (isTS := isTS) (nv := nv) (w1 := w1) (hreg := hreg)
        (hsemireg := hsemireg) (hnv := hnv) (hw1 := hw1) (b := b) (m := m) (h7 := h7m)
        (e4 := n4) (e8 := n8) (e9 := n9))
  · rcases hmm with hmm | hmm
    · rw [key (by rw [hmm]; decide), hmm]
      exact w1_478 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
        (nv := nv) (w1 := w1) (hdia := hdia) (hbigv := hbigv) (hspade := hspade) (hreg := hreg)
        (hnv := hnv) (hw1 := hw1) (b := b)
    · rw [key (by rw [hmm]; decide), hmm]
      exact w1_479 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
        (nv := nv) (w1 := w1) (hdia := hdia) (hbigv := hbigv) (hspade := hspade) (hreg := hreg)
        (hnv := hnv) (hw1 := hw1) (b := b)
  · rw [key (by rw [hmm]; decide), hmm,
      w1_3447 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
        (isSemiReg := isSemiReg) (isTS := isTS) (w1 := w1) (hdia := hdia) (hbigv := hbigv)
        (hspade := hspade) (hreg := hreg) (hsemireg := hsemireg) (hts := hts) (hw1 := hw1)
        (b := b)]
  · rcases hmm with hmm | hmm | hmm | hmm | hmm | hmm | hmm
    · rw [key (by rw [hmm]; decide), hmm,
        w1_347 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
          (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (w1 := w1) (hok := hok)
          (hdia := hdia) (hbigv := hbigv) (hspade := hspade) (hreg := hreg)
          (hsemireg := hsemireg) (hts := hts) (hw1 := hw1) (b := b)]
    · rw [key (by rw [hmm]; decide), hmm,
        w1_447 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
          (nv := nv) (w1 := w1) (hdia := hdia) (hbigv := hbigv) (hspade := hspade)
          (hreg := hreg) (hnv := hnv) (hw1 := hw1) (b := b)]
      norm_num
    · rw [key (by rw [hmm]; decide), hmm,
        w1_457 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
          (isSemiReg := isSemiReg) (ok := ok) (w1 := w1) (hok := hok) (hdia := hdia)
          (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hsemireg := hsemireg)
          (hw1 := hw1) (b := b)]
    · rw [key (by rw [hmm]; decide), hmm,
        w1_467 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
          (nv := nv) (w1 := w1) (hdia := hdia) (hbigv := hbigv) (hspade := hspade)
          (hreg := hreg) (hnv := hnv) (hw1 := hw1) (b := b)]
      norm_num
    · subst hmm
      have low : w1 b ({4, 7, 7} : Multiset ℕ) 7 ≤ φ (Sum.inl σ) :=
        spec_lower r v φ A rem (w1 b ({4, 7, 7} : Multiset ℕ)) s1v d1v (qq ({4, 7, 7} : Multiset ℕ))
          (cap ({4, 7, 7} : Multiset ℕ)) hphi
          (fun j => w1_nonneg (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
            (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv)
            (w1 := w1) (hw1 := hw1) (b := b) (m := ({4, 7, 7} : Multiset ℕ)) (j := j))
          (qq_nonneg (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
            (isSemiReg := isSemiReg) (isTS := isTS) (qq := qq) (hqq := hqq)
            (m := ({4, 7, 7} : Multiset ℕ)))
          hcapA σ d0 7 hd0 hσ hsz
      rwa [w1_477 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
        (isSemiReg := isSemiReg) (ok := ok) (w1 := w1) (hok := hok) (hdia := hdia)
        (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hsemireg := hsemireg)
        (hw1 := hw1) (b := b)] at low
    · rw [key (by rw [hmm]; decide), hmm,
        w1_378 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
          (isSemiReg := isSemiReg) (isTS := isTS) (w1 := w1) (hdia := hdia) (hbigv := hbigv)
          (hspade := hspade) (hreg := hreg) (hsemireg := hsemireg) (hts := hts) (hw1 := hw1)
          (b := b)]
    · rw [key (by rw [hmm]; decide), hmm,
        w1_379 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
          (isSemiReg := isSemiReg) (isTS := isTS) (w1 := w1) (hdia := hdia) (hbigv := hbigv)
          (hspade := hspade) (hreg := hreg) (hsemireg := hsemireg) (hts := hts) (hw1 := hw1)
          (b := b)]
private theorem spec7_absent (r : Equiv.Perm G.Dart) (b : Bool) (v : Fin n)
    (φ : Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (A : Finset (Quot (faceSuccessor r).SameCycle ⊕ Bool))
    (rem : Quot (faceSuccessor r).SameCycle ⊕ Bool) (s1v d1v : ℚ) (m : Multiset ℕ)
    (hphi : ∀ τ, φ τ =
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then w1 b m (faceSize r d) else 0))
      + (if τ = Sum.inr false then s1v else 0)
      + (if τ = Sum.inr true then d1v else 0)
      + (∑ t ∈ A, if t = τ then qq m else 0)
      + (if τ = rem then (cap m - (A.card : ℚ)) * qq m else 0))
    (hAsz : ∀ t ∈ A, ∀ σ', t = Sum.inl σ' →
      Quot.lift (faceSize r) (faceSize_const r) σ' = 11 ∨
        (14 ≤ Quot.lift (faceSize r) (faceSize_const r) σ' ∧
          Quot.lift (faceSize r) (faceSize_const r) σ' ≠ 19))
    (hremsz : ∀ σ', rem = Sum.inl σ' → Quot.lift (faceSize r) (faceSize_const r) σ' = 5)
    (σ : Quot (faceSuccessor r).SameCycle)
    (hk : Quot.lift (faceSize r) (faceSize_const r) σ = 7)
    (hno : ¬ ∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) :
    φ (Sum.inl σ) = 0 := by
  have hA : ∀ t ∈ A, t ≠ Sum.inl σ := fun t ht =>
    legal_target_ne r σ 7 hk t (fun σ' hts' => by
      rcases hAsz t ht σ' hts' with h | ⟨h1, h2⟩ <;> omega)
  have hrem : rem ≠ Sum.inl σ :=
    legal_target_ne r σ 7 hk rem (fun σ' hts' => by rw [hremsz σ' hts']; omega)
  refine spec_zero r v φ A rem (w1 b m) s1v d1v (qq m) (cap m) hphi σ hA hrem ?_
  intro d hdv hdq
  exact absurd ⟨d, hdv, hdq⟩ hno
include hdia hbigv hspade hreg hnv hw1 in
private theorem w1_35N (b : Bool) (N : ℕ) (hN1 : N = 40 ∨ N = 41) :
    w1 b ({3, 5, N} : Multiset ℕ) N = 1 := by
  have h40 : 40 ≤ N := by rcases hN1 with rfl | rfl <;> norm_num
  have h41 : N ≤ 41 := by rcases hN1 with rfl | rfl <;> norm_num
  have hnd : ¬ isDia ({3, 5, N} : Multiset ℕ) := fun h => by
    rcases (hdia _).1 h with h' | h'
    · have hsum := congrArg Multiset.sum h'
      simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
      omega
    · exact triple_ne_quad 3 5 N 3 3 5 7 h'
  have hnb : ¬ isBigV ({3, 5, N} : Multiset ℕ) := fun h => by
    obtain ⟨M, hM, _⟩ := (hbigv _).1 h
    rw [mem_triple] at hM; omega
  have hns : ¬ isSpade ({3, 5, N} : Multiset ℕ) := fun h => by
    have := spade_numeric 3 5 N (by omega) (by omega) ((hspade _).1 h); omega
  have hr : isReg ({3, 5, N} : Multiset ℕ) := by
    rcases hN1 with rfl | rfl
    · exact (hreg _).2 (Or.inr (Or.inl rfl))
    · exact (hreg _).2 (Or.inr (Or.inr (Or.inl rfl)))
  have h45 : ¬ ∃ c, 8 ≤ c ∧ c ≤ 18 ∧ c ≠ 11 ∧ ({3, 5, N} : Multiset ℕ) = {4, 5, c} := by
    rintro ⟨c, hc1, hc2, _, h⟩
    have hsum := congrArg Multiset.sum h
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
    omega
  have h3112 : ({3, 5, N} : Multiset ℕ) ≠ {3, 11, 12} := by
    intro h
    have hsum := congrArg Multiset.sum h
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
    omega
  have h47 : ¬ (({3, 5, N} : Multiset ℕ) = {4, 7, 8} ∨ ({3, 5, N} : Multiset ℕ) = {4, 7, 9}) := by
    rintro (h | h) <;>
    · have hsum := congrArg Multiset.sum h
      simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
      omega
  have hnvv : nv ({3, 5, N} : Multiset ℕ) = N := by
    rw [hnv, if_neg h3112, if_neg h45, if_neg h47, sup_triple]; omega
  rw [hw1, if_neg (by rintro (h | h | h); exacts [hnd h, hns h, hnb h]), if_pos hr, hnvv,
    if_pos rfl]
include hok hdia hbigv hspade hreg hsemireg hts hnv hw1 hqq in
private theorem spec4041 (r : Equiv.Perm G.Dart) (b : Bool) (v : Fin n) (N : ℕ)
    (hN1 : N = 40 ∨ N = 41)
    (φ : Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (A : Finset (Quot (faceSuccessor r).SameCycle ⊕ Bool))
    (rem : Quot (faceSuccessor r).SameCycle ⊕ Bool) (s1v d1v : ℚ) (m : Multiset ℕ)
    (hphi : ∀ τ, φ τ =
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then w1 b m (faceSize r d) else 0))
      + (if τ = Sum.inr false then s1v else 0)
      + (if τ = Sum.inr true then d1v else 0)
      + (∑ t ∈ A, if t = τ then qq m else 0)
      + (if τ = rem then (cap m - (A.card : ℚ)) * qq m else 0))
    (hm : Multiset.map (faceSize r)
      (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val = m)
    (hcapA : (A.card : ℚ) ≤ cap m)
    (σ : Quot (faceSuccessor r).SameCycle)
    (hk : Quot.lift (faceSize r) (faceSize_const r) σ = N)
    (hd : ∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) :
    ((3 : ℕ) ∉ m → φ (Sum.inl σ) = 0)
      ∧ (m = {3, 3, N} ∨ m = {3, 5, N} ∨ m = {3, 6, N} ∨ m = {3, 3, 3, N} →
        1 ≤ φ (Sum.inl σ))
      ∧ (m = {3, 4, N} → 1/2 ≤ φ (Sum.inl σ))
      ∧ (m = {3, 7, N} → φ (Sum.inl σ) = 1) := by
  obtain ⟨d0, hd0, hσ⟩ := hd
  have h40 : 40 ≤ N := by rcases hN1 with rfl | rfl <;> norm_num
  have h41 : N ≤ 41 := by rcases hN1 with rfl | rfl <;> norm_num
  have h19 : N ≠ 19 := by omega
  have hsz : faceSize r d0 = N := faceSize_of_quot r σ N hk d0 hσ
  have hNm : N ∈ m := by
    rw [← hm, ← hsz]
    exact Multiset.mem_map_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ d0, hd0⟩)
  have low : w1 b m N ≤ φ (Sum.inl σ) :=
    spec_lower r v φ A rem (w1 b m) s1v d1v (qq m) (cap m) hphi
      (fun j => w1_nonneg (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
        (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv)
        (w1 := w1) (hw1 := hw1) (b := b) (m := m) (j := j))
      (qq_nonneg (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
        (isSemiReg := isSemiReg) (isTS := isTS) (qq := qq) (hqq := hqq) (m := m))
      hcapA σ d0 N hd0 hσ hsz
  have key0 : Multiset.count N m = 1 → qq m = 0 → φ (Sum.inl σ) = w1 b m N :=
    fun hc hq0 => spec_exact_qq0 r v φ A rem (w1 b m) s1v d1v (qq m) (cap m) hphi m hm σ d0 N
      hd0 hσ hsz hc hq0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h3
    have hz : w1 b m N = 0 := w1_zero_no3g (isDia := isDia) (isSpade := isSpade)
      (isBigV := isBigV) (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok)
      (nv := nv) (hreg := hreg) (hsemireg := hsemireg) (hts := hts) (hnv := hnv) (w1 := w1)
      (hw1 := hw1) (b := b) (N := N) (hN1 := by omega) (hN2 := by omega) (hN3 := h19)
      (m := m) (h3 := h3) (hNm := hNm)
    have hqz : qq m = 0 := qq_zero_no3g (isDia := isDia) (isSpade := isSpade)
      (isBigV := isBigV) (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS)
      (hts := hts) (qq := qq) (hqq := hqq) (N := N) (hN1 := by omega) (m := m) (h3 := h3)
      (hNm := hNm)
    have hface := phi_inl_qq0 r v φ A rem (fun d => w1 b m (faceSize r d)) s1v d1v (qq m)
      (cap m) hphi σ hqz
    rw [hface]
    refine Finset.sum_eq_zero fun d _ => ?_
    by_cases hq : (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
        Quot (faceSuccessor r).SameCycle ⊕ Bool) = Sum.inl σ
    · rw [if_pos hq]
      have hfd : faceSize r d = N := faceSize_of_quot r σ N hk d (by simpa using hq)
      rw [hfd, hz]
    · exact if_neg hq
  · have hr6 : isReg ({3, 6, N} : Multiset ℕ) := by
      refine (hreg _).2 ?_
      iterate 3 refine Or.inr ?_
      exact Or.inl ⟨N, by omega, by omega, h19, rfl⟩
    rintro (hmm | hmm | hmm | hmm)
    · subst hmm
      rwa [w1_33N (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
        (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hdia := hdia)
        (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hnv := hnv) (hw1 := hw1) (b := b)
        (N := N) (hN1 := by omega) (hN2 := by omega) (hN3 := h19)] at low
    · subst hmm
      rwa [w1_35N (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
        (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hdia := hdia)
        (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hnv := hnv) (hw1 := hw1) (b := b)
        (N := N) (hN1 := hN1)] at low
    · subst hmm
      rwa [w1_3aN (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
        (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hdia := hdia)
        (hbigv := hbigv) (hspade := hspade) (hnv := hnv) (hw1 := hw1) (b := b)
        (a := 6) (N := N) (ha1 := by omega) (ha2 := by omega) (hN1 := by omega)
        (hN2 := by omega) (hN3 := h19) (hr := hr6)] at low
    · subst hmm
      rwa [w1_333N (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
        (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hdia := hdia)
        (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hnv := hnv) (hw1 := hw1) (b := b)
        (N := N) (hN1 := by omega) (hN2 := by omega) (hN3 := h19)] at low
  · intro hmm
    subst hmm
    rwa [w1_34N (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
      (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hok := hok)
      (hdia := hdia) (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hsemireg := hsemireg)
      (hts := hts) (hw1 := hw1) (b := b) (N := N) (hN1 := by omega) (hN2 := by omega)] at low
  · intro hmm
    subst hmm
    have hr7 : isReg ({3, 7, N} : Multiset ℕ) := by
      refine (hreg _).2 ?_
      iterate 4 refine Or.inr ?_
      exact Or.inl ⟨N, by omega, by omega, h19, rfl⟩
    have hv : w1 b ({3, 7, N} : Multiset ℕ) N = 1 :=
      w1_3aN (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
        (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (hdia := hdia)
        (hbigv := hbigv) (hspade := hspade) (hnv := hnv) (hw1 := hw1) (b := b)
        (a := 7) (N := N) (ha1 := by omega) (ha2 := by omega) (hN1 := by omega)
        (hN2 := by omega) (hN3 := h19) (hr := hr7)
    have hq0 : qq ({3, 7, N} : Multiset ℕ) = 0 :=
      qq_zero_of_reg isDia isSpade isBigV isReg isSemiReg isTS qq hqq _ hr7
    have hcount : Multiset.count N ({3, 7, N} : Multiset ℕ) = 1 := by
      rw [count_triple]; split_ifs <;> omega
    rw [key0 hcount hq0, hv]
include hreg hnv in
private theorem nv_legal (m : Multiset ℕ) (hr : isReg m) (j : ℕ)
    (hj : j = 3 ∨ j = 4 ∨ j = 6 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 12) : nv m ≠ j := by
  rw [hnv]
  split_ifs with h1 h2 h3
  · omega
  · omega
  · omega
  rcases (hreg m).1 hr with ⟨a, ha1, ha2, ha3, h⟩ | h | h | ⟨a, ha1, ha2, ha3, h⟩
    | ⟨a, ha1, ha2, ha3, h⟩ | ⟨a, ha1, ha2, ha3, h⟩ | ⟨a, ha1, ha2, ha3, h⟩ | ⟨a, ha1, ha2, h⟩
    | h | ⟨a, ha1, h⟩ | ⟨a, ha1, ha2, ha3, h⟩ | h | h | h | h | ⟨a, ha1, ha2, ha3, h⟩ | h
  · rw [h, sup_triple]; omega
  · rw [h, sup_triple]; omega
  · rw [h, sup_triple]; omega
  · rw [h, sup_triple]; omega
  · rw [h, sup_triple]; omega
  · have ha12 : a ≠ 12 := by
      rintro rfl
      exact h1 (h.trans (by decide))
    rw [h, sup_triple]; omega
  · rw [h, sup_triple]; omega
  · rw [h, sup_triple]; omega
  · rw [h, sup_triple]; omega
  · rw [h, sup_triple]; rcases ha1 with h' | h' | h' | h' | h' <;> omega
  · exact absurd ⟨a, ha1, ha2, ha3, h⟩ h2
  · rw [h, sup_triple]; omega
  · rw [h, sup_triple]; omega
  · exact absurd (Or.inl h) h3
  · exact absurd (Or.inr h) h3
  · rw [h, sup_quad]; omega
  · rw [h, sup_quad]; omega
include hok hreg hnv hw1 in
private theorem clause_b_tabled (r : Equiv.Perm G.Dart) (b : Bool) (v : Fin n)
    (φ : Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (A : Finset (Quot (faceSuccessor r).SameCycle ⊕ Bool))
    (rem : Quot (faceSuccessor r).SameCycle ⊕ Bool) (s1v d1v : ℚ) (m : Multiset ℕ)
    (hphi : ∀ τ, φ τ =
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then w1 b m (faceSize r d) else 0))
      + (if τ = Sum.inr false then s1v else 0)
      + (if τ = Sum.inr true then d1v else 0)
      + (∑ t ∈ A, if t = τ then qq m else 0)
      + (if τ = rem then (cap m - (A.card : ℚ)) * qq m else 0))
    (hAleg : ∀ t ∈ A, ∀ σ', t = Sum.inl σ' →
      11 ≤ Quot.lift (faceSize r) (faceSize_const r) σ' ∧
      Quot.lift (faceSize r) (faceSize_const r) σ' ≠ 12)
    (hremleg : ∀ σ', rem = Sum.inl σ' →
      Quot.lift (faceSize r) (faceSize_const r) σ' = 5 ∨
      (11 ≤ Quot.lift (faceSize r) (faceSize_const r) σ' ∧
        Quot.lift (faceSize r) (faceSize_const r) σ' ≠ 12))
    (σ : Quot (faceSuccessor r).SameCycle)
    (hσ : Quot.lift (faceSize r) (faceSize_const r) σ ∈ ({3, 4, 6, 8, 9, 10, 12} : Finset ℕ)) :
    φ (Sum.inl σ) = 0 := by
  classical
  set k := Quot.lift (faceSize r) (faceSize_const r) σ with hk
  have hj : k = 3 ∨ k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 12 := by
    simpa using hσ
  refine phi_inl_zero r v φ A rem (fun d => w1 b m (faceSize r d)) s1v d1v (qq m) (cap m)
    hphi σ ?_ ?_ ?_
  · intro t ht
    refine legal_target_ne r σ k hk.symm t fun σ' hts => ?_
    obtain ⟨h11, h12⟩ := hAleg t ht σ' hts
    omega
  · refine legal_target_ne r σ k hk.symm rem fun σ' hts => ?_
    rcases hremleg σ' hts with h5 | ⟨h11, h12⟩ <;> omega
  · intro d hd hdq
    have hsz : faceSize r d = k := by rw [hk, ← hdq]
    rw [hsz]
    exact w1_zero_excluded (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
      (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv)
      (w1 := w1) (hok := hok) (hw1 := hw1) (b := b) (m := m) (j := k)
      (hnvl := fun hr => nv_legal (isReg := isReg) (nv := nv) (hreg := hreg) (hnv := hnv)
        (m := m) (hr := hr) (j := k) (hj := hj))
      (hj := hj)
include hdia hspade hreg hsemireg in
private theorem vector_classify (m : Multiset ℕ) (K : ℚ)
    (hK : K = 1 - (m.card : ℚ) / 2 + (m.map (fun j : ℕ => ((j : ℚ))⁻¹)).sum)
    (hpos : 0 < K) (h3 : ∀ x ∈ m, 3 ≤ x) (h41 : ∀ x ∈ m, x ≤ 41) (hc3 : 3 ≤ m.card) :
    isDia m ∨ isSpade m ∨ isReg m ∨ isSemiReg m ∨ (10627 : ℚ) / 1045000 ≤ K := by
  have hcard5 : m.card ≤ 5 := by
    by_contra hcc
    push_neg at hcc
    have hsum : (m.map (fun j : ℕ => ((j : ℚ))⁻¹)).sum ≤ (m.card : ℚ) / 3 := by
      have h1 : ∀ x ∈ m.map (fun j : ℕ => ((j : ℚ))⁻¹), x ≤ (1 : ℚ) / 3 := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hx
        have := inv_le_one_div_of_le j 3 (by norm_num) (h3 j hj)
        norm_num at this ⊢
        exact this
      have h2 := Multiset.sum_le_card_nsmul _ _ h1
      rw [Multiset.card_map] at h2
      calc (m.map (fun j : ℕ => ((j : ℚ))⁻¹)).sum ≤ m.card • ((1 : ℚ) / 3) := h2
        _ = (m.card : ℚ) / 3 := by rw [nsmul_eq_mul]; ring
    have hc6 : (6 : ℚ) ≤ (m.card : ℚ) := by exact_mod_cast hcc
    rw [hK] at hpos
    linarith
  have hcases : m.card = 3 ∨ m.card = 4 ∨ m.card = 5 := by omega
  rcases hcases with hc | hc | hc
  · obtain ⟨x, y, z, hxy, hyz, hm⟩ := sorted_triple_of_card m hc
    subst hm
    rw [curv_triple_val] at hK
    rw [hK] at hpos
    have hx3 : 3 ≤ x := h3 x (by simp)
    have hz41 : z ≤ 41 := h41 z (by simp)
    have hx5 : x ≤ 5 := by
      by_contra hcx
      push_neg at hcx
      have e1 : (x : ℚ)⁻¹ ≤ 1 / ((6 : ℕ) : ℚ) := inv_le_one_div_of_le x 6 (by norm_num) (by omega)
      have e2 : (y : ℚ)⁻¹ ≤ 1 / ((6 : ℕ) : ℚ) := inv_le_one_div_of_le y 6 (by norm_num) (by omega)
      have e3 : (z : ℚ)⁻¹ ≤ 1 / ((6 : ℕ) : ℚ) := inv_le_one_div_of_le z 6 (by norm_num) (by omega)
      norm_num at e1 e2 e3
      linarith
    interval_cases x
    · have hy11 : y ≤ 11 := by
        by_contra hcy
        push_neg at hcy
        have e2 : (y : ℚ)⁻¹ ≤ 1 / ((12 : ℕ) : ℚ) :=
          inv_le_one_div_of_le y 12 (by norm_num) (by omega)
        have e3 : (z : ℚ)⁻¹ ≤ 1 / ((12 : ℕ) : ℚ) :=
          inv_le_one_div_of_le z 12 (by norm_num) (by omega)
        norm_num at e2 e3
        linarith
      interval_cases y
      · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
        have e3 : (1 : ℚ) / ((41 : ℕ) : ℚ) ≤ (z : ℚ)⁻¹ :=
          one_div_le_inv_of_le z 41 (by omega) hz41
        norm_num at e3
        rw [hK]; norm_num; linarith
      · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
        have e3 : (1 : ℚ) / ((41 : ℕ) : ℚ) ≤ (z : ℚ)⁻¹ :=
          one_div_le_inv_of_le z 41 (by omega) hz41
        norm_num at e3
        rw [hK]; norm_num; linarith
      · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
        have e3 : (1 : ℚ) / ((41 : ℕ) : ℚ) ≤ (z : ℚ)⁻¹ :=
          one_div_le_inv_of_le z 41 (by omega) hz41
        norm_num at e3
        rw [hK]; norm_num; linarith
      · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
        have e3 : (1 : ℚ) / ((41 : ℕ) : ℚ) ≤ (z : ℚ)⁻¹ :=
          one_div_le_inv_of_le z 41 (by omega) hz41
        norm_num at e3
        rw [hK]; norm_num; linarith
      · rcases (by omega : z ≤ 13 ∨ 14 ≤ z) with hz | hz
        · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
          have e3 : (1 : ℚ) / ((13 : ℕ) : ℚ) ≤ (z : ℚ)⁻¹ :=
            one_div_le_inv_of_le z 13 (by omega) hz
          norm_num at e3
          rw [hK]; norm_num; linarith
        · rcases eq_or_ne z 19 with rfl | hz19
          · have hrow : ∃ a, (a = 3 ∨ a = 6 ∨ a = 7 ∨ a = 8) ∧
                ({3, 7, 19} : Multiset ℕ) = {3, a, 19} := ⟨7, by omega, rfl⟩
            exact Or.inr (Or.inl ((hspade _).2 (by exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hrow))))))))
          · have hrow : ∃ a, 14 ≤ a ∧ a ≤ 41 ∧ a ≠ 19 ∧
                ({3, 7, z} : Multiset ℕ) = {3, 7, a} := ⟨z, by omega, by omega, hz19, rfl⟩
            exact Or.inr (Or.inr (Or.inl ((hreg _).2 (by exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hrow))))))))
      · rcases (by omega : z ≤ 13 ∨ 14 ≤ z) with hz | hz
        · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
          have e3 : (1 : ℚ) / ((13 : ℕ) : ℚ) ≤ (z : ℚ)⁻¹ :=
            one_div_le_inv_of_le z 13 (by omega) hz
          norm_num at e3
          rw [hK]; norm_num; linarith
        · have hz24 : z ≤ 23 := by
            by_contra hcz
            push_neg at hcz
            have e3 : (z : ℚ)⁻¹ ≤ 1 / ((24 : ℕ) : ℚ) :=
              inv_le_one_div_of_le z 24 (by norm_num) (by omega)
            norm_num at e3
            linarith
          rcases eq_or_ne z 19 with rfl | hz19
          · have hrow : ∃ a, (a = 3 ∨ a = 6 ∨ a = 7 ∨ a = 8) ∧
                ({3, 8, 19} : Multiset ℕ) = {3, a, 19} := ⟨8, by omega, rfl⟩
            exact Or.inr (Or.inl ((hspade _).2 (by exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hrow))))))))
          · have hrow : ∃ a, 14 ≤ a ∧ a ≤ 23 ∧ a ≠ 19 ∧
                ({3, 8, z} : Multiset ℕ) = {3, 8, a} := ⟨z, by omega, hz24, hz19, rfl⟩
            exact Or.inr (Or.inr (Or.inl ((hreg _).2 (by exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hrow))))))))))
      · rcases (by omega : z ≤ 13 ∨ 14 ≤ z) with hz | hz
        · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
          have e3 : (1 : ℚ) / ((13 : ℕ) : ℚ) ≤ (z : ℚ)⁻¹ :=
            one_div_le_inv_of_le z 13 (by omega) hz
          norm_num at e3
          rw [hK]; norm_num; linarith
        · have hz17 : z ≤ 17 := by
            by_contra hcz
            push_neg at hcz
            have e3 : (z : ℚ)⁻¹ ≤ 1 / ((18 : ℕ) : ℚ) :=
              inv_le_one_div_of_le z 18 (by norm_num) (by omega)
            norm_num at e3
            linarith
          have hrow : ∃ a, 14 ≤ a ∧ a ≤ 17 ∧
              ({3, 9, z} : Multiset ℕ) = {3, 9, a} := ⟨z, by omega, hz17, rfl⟩
          exact Or.inr (Or.inr (Or.inl ((hreg _).2 (by exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hrow)))))))))))
      · rcases (by omega : z ≤ 13 ∨ 14 ≤ z) with hz | hz
        · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
          have e3 : (1 : ℚ) / ((13 : ℕ) : ℚ) ≤ (z : ℚ)⁻¹ :=
            one_div_le_inv_of_le z 13 (by omega) hz
          norm_num at e3
          rw [hK]; norm_num; linarith
        · have hz14 : z ≤ 14 := by
            by_contra hcz
            push_neg at hcz
            have e3 : (z : ℚ)⁻¹ ≤ 1 / ((15 : ℕ) : ℚ) :=
              inv_le_one_div_of_le z 15 (by norm_num) (by omega)
            norm_num at e3
            linarith
          have hz14' : z = 14 := by omega
          subst hz14'
          have hrow : ({3, 10, 14} : Multiset ℕ) = {3, 10, 14} := rfl
          exact Or.inr (Or.inr (Or.inl ((hreg _).2 (by exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hrow))))))))))))
      · have hz13 : z ≤ 13 := by
          by_contra hcz
          push_neg at hcz
          have e3 : (z : ℚ)⁻¹ ≤ 1 / ((14 : ℕ) : ℚ) :=
            inv_le_one_div_of_le z 14 (by norm_num) (by omega)
          norm_num at e3
          linarith
        interval_cases z
        · have hrow : ({3, 11, 11} : Multiset ℕ) = {3, 11, 11} := rfl
          exact Or.inr (Or.inr (Or.inr (Or.inl ((hsemireg _).2 (by exact Or.inr (Or.inr (Or.inl hrow)))))))
        · have hrow : ∃ a, 6 ≤ a ∧ a ≤ 12 ∧ a ≠ 11 ∧
              ({3, 11, 12} : Multiset ℕ) = {3, a, 11} :=
            ⟨12, by omega, by omega, by omega, by decide⟩
          exact Or.inr (Or.inr (Or.inl ((hreg _).2 (by exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hrow)))))))))
        · have hrow : ({3, 11, 13} : Multiset ℕ) = {3, 11, 13} := rfl
          exact Or.inr (Or.inr (Or.inr (Or.inl ((hsemireg _).2 (by exact Or.inr (Or.inr (Or.inr (Or.inl hrow))))))))
    · have hy7 : y ≤ 7 := by
        by_contra hcy
        push_neg at hcy
        have e2 : (y : ℚ)⁻¹ ≤ 1 / ((8 : ℕ) : ℚ) :=
          inv_le_one_div_of_le y 8 (by norm_num) (by omega)
        have e3 : (z : ℚ)⁻¹ ≤ 1 / ((8 : ℕ) : ℚ) :=
          inv_le_one_div_of_le z 8 (by norm_num) (by omega)
        norm_num at e2 e3
        linarith
      interval_cases y
      · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
        have e3 : (1 : ℚ) / ((41 : ℕ) : ℚ) ≤ (z : ℚ)⁻¹ :=
          one_div_le_inv_of_le z 41 (by omega) hz41
        norm_num at e3
        rw [hK]; norm_num; linarith
      · rcases (by omega : z ≤ 16 ∨ 17 ≤ z) with hz | hz
        · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
          have e3 : (1 : ℚ) / ((16 : ℕ) : ℚ) ≤ (z : ℚ)⁻¹ :=
            one_div_le_inv_of_le z 16 (by omega) hz
          norm_num at e3
          rw [hK]; norm_num; linarith
        · have hz19 : z ≤ 19 := by
            by_contra hcz
            push_neg at hcz
            have e3 : (z : ℚ)⁻¹ ≤ 1 / ((20 : ℕ) : ℚ) :=
              inv_le_one_div_of_le z 20 (by norm_num) (by omega)
            norm_num at e3
            linarith
          rcases eq_or_ne z 19 with rfl | hne
          · have hrow : ({4, 5, 19} : Multiset ℕ) = {4, 5, 19} := rfl
            exact Or.inr (Or.inr (Or.inr (Or.inl ((hsemireg _).2 (by exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hrow))))))))))))
          · have hrow : ∃ a, 8 ≤ a ∧ a ≤ 18 ∧ a ≠ 11 ∧
                ({4, 5, z} : Multiset ℕ) = {4, 5, a} := ⟨z, by omega, by omega, by omega, rfl⟩
            exact Or.inr (Or.inr (Or.inl ((hreg _).2 (by exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hrow))))))))))))))
      · rcases (by omega : z ≤ 10 ∨ 11 ≤ z) with hz | hz
        · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
          have e3 : (1 : ℚ) / ((10 : ℕ) : ℚ) ≤ (z : ℚ)⁻¹ :=
            one_div_le_inv_of_le z 10 (by omega) hz
          norm_num at e3
          rw [hK]; norm_num; linarith
        · have hz11 : z ≤ 11 := by
            by_contra hcz
            push_neg at hcz
            have e3 : (z : ℚ)⁻¹ ≤ 1 / ((12 : ℕ) : ℚ) :=
              inv_le_one_div_of_le z 12 (by norm_num) (by omega)
            norm_num at e3
            linarith
          have : z = 11 := by omega
          subst this
          have hrow : ({4, 6, 11} : Multiset ℕ) = {4, 6, 11} := rfl
          exact Or.inr (Or.inr (Or.inl ((hreg _).2 (by exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hrow))))))))))))))))
      · rcases (by omega : z ≤ 8 ∨ 9 ≤ z) with hz | hz
        · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
          have e3 : (1 : ℚ) / ((8 : ℕ) : ℚ) ≤ (z : ℚ)⁻¹ :=
            one_div_le_inv_of_le z 8 (by omega) hz
          norm_num at e3
          rw [hK]; norm_num; linarith
        · have hz9 : z ≤ 9 := by
            by_contra hcz
            push_neg at hcz
            have e3 : (z : ℚ)⁻¹ ≤ 1 / ((10 : ℕ) : ℚ) :=
              inv_le_one_div_of_le z 10 (by norm_num) (by omega)
            norm_num at e3
            linarith
          have : z = 9 := by omega
          subst this
          have hrow : ({4, 7, 9} : Multiset ℕ) = {4, 7, 9} := rfl
          exact Or.inr (Or.inr (Or.inl ((hreg _).2 (by exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hrow))))))))))))))))))
    · have hy6 : y ≤ 6 := by
        by_contra hcy
        push_neg at hcy
        have e2 : (y : ℚ)⁻¹ ≤ 1 / ((7 : ℕ) : ℚ) :=
          inv_le_one_div_of_le y 7 (by norm_num) (by omega)
        have e3 : (z : ℚ)⁻¹ ≤ 1 / ((7 : ℕ) : ℚ) :=
          inv_le_one_div_of_le z 7 (by norm_num) (by omega)
        norm_num at e2 e3
        linarith
      interval_cases y
      · have hz9 : z ≤ 9 := by
          by_contra hcz
          push_neg at hcz
          have e3 : (z : ℚ)⁻¹ ≤ 1 / ((10 : ℕ) : ℚ) :=
            inv_le_one_div_of_le z 10 (by norm_num) (by omega)
          norm_num at e3
          linarith
        refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
        have e3 : (1 : ℚ) / ((9 : ℕ) : ℚ) ≤ (z : ℚ)⁻¹ :=
          one_div_le_inv_of_le z 9 (by omega) hz9
        norm_num at e3
        rw [hK]; norm_num; linarith
      · have hz7 : z ≤ 7 := by
          by_contra hcz
          push_neg at hcz
          have e3 : (z : ℚ)⁻¹ ≤ 1 / ((8 : ℕ) : ℚ) :=
            inv_le_one_div_of_le z 8 (by norm_num) (by omega)
          norm_num at e3
          linarith
        interval_cases z
        · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
          rw [hK]; norm_num
        · have hrow : ({5, 6, 7} : Multiset ℕ) = {5, 6, 7} := rfl
          exact Or.inl ((hdia _).2 (by exact Or.inl hrow))
  · obtain ⟨w, x, y, z, hwx, hxy, hyz, hm⟩ := sorted_quad_of_card m hc
    subst hm
    rw [curv_quad_val] at hK
    rw [hK] at hpos
    have hw3 : 3 ≤ w := h3 w (by simp)
    have hz41 : z ≤ 41 := h41 z (by simp)
    have hw3' : w = 3 := by
      by_contra hcw
      have e1 : (w : ℚ)⁻¹ ≤ 1 / ((4 : ℕ) : ℚ) := inv_le_one_div_of_le w 4 (by norm_num) (by omega)
      have e2 : (x : ℚ)⁻¹ ≤ 1 / ((4 : ℕ) : ℚ) := inv_le_one_div_of_le x 4 (by norm_num) (by omega)
      have e3 : (y : ℚ)⁻¹ ≤ 1 / ((4 : ℕ) : ℚ) := inv_le_one_div_of_le y 4 (by norm_num) (by omega)
      have e4 : (z : ℚ)⁻¹ ≤ 1 / ((4 : ℕ) : ℚ) := inv_le_one_div_of_le z 4 (by norm_num) (by omega)
      norm_num at e1 e2 e3 e4
      linarith
    subst hw3'
    have hx4 : x ≤ 4 := by
      by_contra hcx
      push_neg at hcx
      have e2 : (x : ℚ)⁻¹ ≤ 1 / ((5 : ℕ) : ℚ) := inv_le_one_div_of_le x 5 (by norm_num) (by omega)
      have e3 : (y : ℚ)⁻¹ ≤ 1 / ((5 : ℕ) : ℚ) := inv_le_one_div_of_le y 5 (by norm_num) (by omega)
      have e4 : (z : ℚ)⁻¹ ≤ 1 / ((5 : ℕ) : ℚ) := inv_le_one_div_of_le z 5 (by norm_num) (by omega)
      norm_num at e2 e3 e4
      linarith
    have hx3 : 3 ≤ x := by omega
    interval_cases x
    · have hy5 : y ≤ 5 := by
        by_contra hcy
        push_neg at hcy
        have e3 : (y : ℚ)⁻¹ ≤ 1 / ((6 : ℕ) : ℚ) := inv_le_one_div_of_le y 6 (by norm_num) (by omega)
        have e4 : (z : ℚ)⁻¹ ≤ 1 / ((6 : ℕ) : ℚ) := inv_le_one_div_of_le z 6 (by norm_num) (by omega)
        norm_num at e3 e4
        linarith
      interval_cases y
      · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
        have e4 : (1 : ℚ) / ((41 : ℕ) : ℚ) ≤ (z : ℚ)⁻¹ :=
          one_div_le_inv_of_le z 41 (by omega) hz41
        norm_num at e4
        rw [hK]; norm_num; linarith
      · rcases (by omega : z ≤ 10 ∨ 11 ≤ z) with hz | hz
        · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
          have e4 : (1 : ℚ) / ((10 : ℕ) : ℚ) ≤ (z : ℚ)⁻¹ :=
            one_div_le_inv_of_le z 10 (by omega) hz
          norm_num at e4
          rw [hK]; norm_num; linarith
        · have hz11 : z ≤ 11 := by
            by_contra hcz
            push_neg at hcz
            have e4 : (z : ℚ)⁻¹ ≤ 1 / ((12 : ℕ) : ℚ) :=
              inv_le_one_div_of_le z 12 (by norm_num) (by omega)
            norm_num at e4
            linarith
          have : z = 11 := by omega
          subst this
          have hrow : ({3, 3, 4, 11} : Multiset ℕ) = {3, 3, 4, 11} := rfl
          exact Or.inr (Or.inr (Or.inl ((hreg _).2 (by exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hrow))))))))))))))))))))
      · rcases (by omega : z ≤ 6 ∨ 7 ≤ z) with hz | hz
        · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
          have e4 : (1 : ℚ) / ((6 : ℕ) : ℚ) ≤ (z : ℚ)⁻¹ :=
            one_div_le_inv_of_le z 6 (by omega) hz
          norm_num at e4
          rw [hK]; norm_num; linarith
        · have hz7 : z ≤ 7 := by
            by_contra hcz
            push_neg at hcz
            have e4 : (z : ℚ)⁻¹ ≤ 1 / ((8 : ℕ) : ℚ) :=
              inv_le_one_div_of_le z 8 (by norm_num) (by omega)
            norm_num at e4
            linarith
          have : z = 7 := by omega
          subst this
          have hrow : ({3, 3, 5, 7} : Multiset ℕ) = {3, 3, 5, 7} := rfl
          exact Or.inl ((hdia _).2 (by exact Or.inr (hrow)))
    · have hy4 : y ≤ 4 := by
        by_contra hcy
        push_neg at hcy
        have e3 : (y : ℚ)⁻¹ ≤ 1 / ((5 : ℕ) : ℚ) := inv_le_one_div_of_le y 5 (by norm_num) (by omega)
        have e4 : (z : ℚ)⁻¹ ≤ 1 / ((5 : ℕ) : ℚ) := inv_le_one_div_of_le z 5 (by norm_num) (by omega)
        norm_num at e3 e4
        linarith
      have hy4' : y = 4 := by omega
      subst hy4'
      have hz5 : z ≤ 5 := by
        by_contra hcz
        push_neg at hcz
        have e4 : (z : ℚ)⁻¹ ≤ 1 / ((6 : ℕ) : ℚ) :=
          inv_le_one_div_of_le z 6 (by norm_num) (by omega)
        norm_num at e4
        linarith
      refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
      have e4 : (1 : ℚ) / ((5 : ℕ) : ℚ) ≤ (z : ℚ)⁻¹ :=
        one_div_le_inv_of_le z 5 (by omega) hz5
      norm_num at e4
      rw [hK]; norm_num; linarith
  · obtain ⟨a, b, c, d, e, hab, hbc, hcd, hde, hm⟩ := sorted_quint_of_card m hc
    subst hm
    rw [curv_quint_val] at hK
    rw [hK] at hpos
    have ha3 : 3 ≤ a := h3 a (by simp)
    have hd3 : d = 3 := by
      by_contra hcd'
      have e1 : (a : ℚ)⁻¹ ≤ 1 / ((3 : ℕ) : ℚ) := inv_le_one_div_of_le a 3 (by norm_num) (by omega)
      have e2 : (b : ℚ)⁻¹ ≤ 1 / ((3 : ℕ) : ℚ) := inv_le_one_div_of_le b 3 (by norm_num) (by omega)
      have e3 : (c : ℚ)⁻¹ ≤ 1 / ((3 : ℕ) : ℚ) := inv_le_one_div_of_le c 3 (by norm_num) (by omega)
      have e4 : (d : ℚ)⁻¹ ≤ 1 / ((4 : ℕ) : ℚ) := inv_le_one_div_of_le d 4 (by norm_num) (by omega)
      have e5 : (e : ℚ)⁻¹ ≤ 1 / ((4 : ℕ) : ℚ) := inv_le_one_div_of_le e 4 (by norm_num) (by omega)
      norm_num at e1 e2 e3 e4 e5
      linarith
    have ha3' : a = 3 := by omega
    have hb3 : b = 3 := by omega
    have hc3' : c = 3 := by omega
    subst ha3'; subst hb3; subst hc3'; subst hd3
    have he5 : e ≤ 5 := by
      by_contra hce
      push_neg at hce
      have e5 : (e : ℚ)⁻¹ ≤ 1 / ((6 : ℕ) : ℚ) :=
        inv_le_one_div_of_le e 6 (by norm_num) (by omega)
      norm_num at e5
      linarith
    refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    have e5 : (1 : ℚ) / ((5 : ℕ) : ℚ) ≤ (e : ℚ)⁻¹ :=
      one_div_le_inv_of_le e 5 (by omega) he5
    norm_num at e5
    rw [hK]; norm_num; linarith
include hspade in
private theorem spade_curv_lower (m : Multiset ℕ) (K : ℚ)
    (hK : K = 1 - (m.card : ℚ) / 2 + (m.map (fun j : ℕ => ((j : ℚ))⁻¹)).sum)
    (hsp : isSpade m) : (10627 : ℚ) / 1045000 ≤ K := by
  rcases (hspade m).1 hsp with ⟨a, ha1, ha2, h⟩ | ⟨a, ha1, ha2, h⟩ | ⟨a, ha1, ha2, ha3, h⟩
    | ⟨a, ha1, ha2, h⟩ | ⟨a, ha1, ha2, h⟩ | ⟨a, ha1, h⟩
    | ⟨a, ha1, ha2, ha3, ha4, ha5, ha6, h⟩ | ⟨a, ha1, h⟩ | ⟨a, ha1, ha2, h⟩ | h | h
    | ⟨a, ha1, h⟩ | ⟨a, ha1, h⟩
  · subst h
    rw [curv_triple_val] at hK
    have hinv : (0 : ℚ) ≤ ((a : ℚ))⁻¹ := by positivity
    rw [hK]; norm_num; linarith
  · subst h
    rw [curv_triple_val] at hK
    have hinv : (0 : ℚ) ≤ ((a : ℚ))⁻¹ := by positivity
    rw [hK]; norm_num; linarith
  · subst h
    rw [curv_triple_val] at hK
    have h1 : (1 : ℚ) / ((10 : ℕ) : ℚ) ≤ (a : ℚ)⁻¹ := one_div_le_inv_of_le a 10 (by omega) ha2
    norm_num at h1
    rw [hK]; norm_num; linarith
  · subst h
    rw [curv_triple_val] at hK
    have h1 : (1 : ℚ) / ((10 : ℕ) : ℚ) ≤ (a : ℚ)⁻¹ := one_div_le_inv_of_le a 10 (by omega) ha2
    norm_num at h1
    rw [hK]; norm_num; linarith
  · subst h
    rw [curv_triple_val] at hK
    have h1 : (1 : ℚ) / ((10 : ℕ) : ℚ) ≤ (a : ℚ)⁻¹ := one_div_le_inv_of_le a 10 (by omega) ha2
    norm_num at h1
    rw [hK]; norm_num; linarith
  · rcases ha1 with rfl | rfl | rfl | rfl <;>
      · subst h
        rw [curv_triple_val] at hK
        rw [hK]; norm_num
  · subst h
    rw [curv_triple_val] at hK
    have h1 : (1 : ℚ) / ((41 : ℕ) : ℚ) ≤ (a : ℚ)⁻¹ := one_div_le_inv_of_le a 41 (by omega) ha2
    norm_num at h1
    rw [hK]; norm_num; linarith
  · rcases ha1 with rfl | rfl | rfl | rfl <;>
      · subst h
        rw [curv_triple_val] at hK
        rw [hK]; norm_num
  · subst h
    rw [curv_triple_val] at hK
    have h1 : (1 : ℚ) / ((9 : ℕ) : ℚ) ≤ (a : ℚ)⁻¹ := one_div_le_inv_of_le a 9 (by omega) ha2
    norm_num at h1
    rw [hK]; norm_num; linarith
  · subst h
    rw [curv_triple_val] at hK
    rw [hK]; norm_num
  · subst h
    rw [curv_quad_val] at hK
    rw [hK]; norm_num
  · rcases ha1 with rfl | rfl | rfl <;>
      · subst h
        rw [curv_quad_val] at hK
        rw [hK]; norm_num
  · rcases ha1 with rfl | rfl <;>
      · subst h
        rw [curv_quad_val] at hK
        rw [hK]; norm_num
include hok hts hbigv hspade hreg hsemireg hnv hw1 hd1 hqq hcap hs1 in
private theorem s1_curv_bound (b : Bool) (m : Multiset ℕ) (K : ℚ)
    (hK : K = 1 - (m.card : ℚ) / 2 + (m.map (fun j : ℕ => ((j : ℚ))⁻¹)).sum)
    (h3 : ∀ x ∈ m, 3 ≤ x) (h41 : ∀ x ∈ m, x ≤ 41)
    (hclass : isDia m ∨ isSpade m ∨ isReg m ∨ isSemiReg m ∨ (10627 : ℚ) / 1045000 ≤ K) :
    s1 b m = 0 ∨ (6 : ℚ) / 10000 ≤ (K - 2 / 209) * s1 b m := by
  classical
  by_cases hdi : isDia m
  · left
    have hw : (m.map (w1 b m)).sum = 0 :=
      w1_sum_zero_of w1 b m (fun j => by rw [hw1, if_pos (Or.inl hdi)])
    have hq : cap m * qq m = 0 := by rw [hqq, if_pos (Or.inl hdi), mul_zero]
    rw [hs1, hw, hq, hd1, if_pos hdi]
    norm_num
  by_cases hsp : isSpade m
  · right
    have hlead : isDia m ∨ isSpade m ∨ isBigV m := Or.inr (Or.inl hsp)
    have h5 : isDia m ∨ isSpade m ∨ isBigV m ∨ isReg m ∨ isSemiReg m := Or.inr (Or.inl hsp)
    have hw : (m.map (w1 b m)).sum = 0 :=
      w1_sum_zero_of w1 b m (fun j => by rw [hw1, if_pos hlead])
    have hq : cap m * qq m = 0 := by rw [hqq, if_pos h5, mul_zero]
    have hv : s1 b m = 1 := by rw [hs1, hw, hq, hd1, if_neg hdi]; norm_num
    have hthr : (10627 : ℚ) / 1045000 ≤ K := spade_curv_lower isSpade hspade m K hK hsp
    rw [hv, mul_one]
    linarith
  by_cases hbv : isBigV m
  · obtain ⟨N, hN, h42⟩ := (hbigv m).1 hbv
    have := h41 N hN
    omega
  have hlead : ¬ (isDia m ∨ isSpade m ∨ isBigV m) := by
    rintro (hh | hh | hh)
    exacts [hdi hh, hsp hh, hbv hh]
  have hd : d1 m = 0 := by rw [hd1, if_neg hdi]
  by_cases hrg : isReg m
  · left
    have h5 : isDia m ∨ isSpade m ∨ isBigV m ∨ isReg m ∨ isSemiReg m :=
      Or.inr (Or.inr (Or.inr (Or.inl hrg)))
    have hq : cap m * qq m = 0 := by rw [hqq, if_pos h5, mul_zero]
    have hmap : m.map (w1 b m) = m.map (fun j => if j = nv m then (1 : ℚ) else 0) :=
      Multiset.map_congr rfl fun j _ => by rw [hw1, if_neg hlead, if_pos hrg]
    have hcount : (m.count (nv m) : ℚ) = 1 := by
      rw [reg_count_one isReg nv hreg hnv m hrg]; norm_num
    rw [hs1, hmap, sum_map_indicator, hcount, hq, hd]
    norm_num
  by_cases hsr : isSemiReg m
  · have h5 : isDia m ∨ isSpade m ∨ isBigV m ∨ isReg m ∨ isSemiReg m :=
      Or.inr (Or.inr (Or.inr (Or.inr hsr)))
    have hq : cap m * qq m = 0 := by rw [hqq, if_pos h5, mul_zero]
    have hbase : ∀ j, w1 b m j =
        (if m = {3, 5, 11} then (if j = 11 then 1/2 else 0)
         else if ∃ a, 20 ≤ a ∧ a ≤ 39 ∧ m = {3, 5, a} then (if 13 ≤ j then 1/2 else 0)
         else if m = {3, 11, 13} then
           (if j = 11 then (if b then 3/7 else 1/7)
            else if j = 13 then (if b then 4/7 else 6/7) else 0)
         else if m = {4, 5, 19} then (if j = 5 then 3/4 else if j = 19 then 1/4 else 0)
         else (if ok j then 1/2 else 0)) := fun j => by
      rw [hw1, if_neg hlead, if_neg hrg, if_pos hsr]
    have ho3 : ¬ ok 3 := by rw [hok]; omega
    have ho4 : ¬ ok 4 := by rw [hok]; omega
    have ho5 : ok 5 := by rw [hok]; omega
    have ho7 : ok 7 := by rw [hok]; omega
    have ho11 : ok 11 := by rw [hok]; omega
    rcases (hsemireg m).1 hsr with h | ⟨a, ha1, ha2, h⟩ | h | h | h | h | h | h | h
    · subst h
      right
      have hsum : ((({3, 5, 11} : Multiset ℕ)).map (w1 b {3, 5, 11})).sum = 1/2 := by
        rw [sum_triple_of 3 5 11 _ (fun j => if j = 11 then (1 : ℚ)/2 else 0)
          (fun j => by rw [hbase j, if_pos rfl])]
        norm_num
      have hv : s1 b ({3, 5, 11} : Multiset ℕ) = 1/2 := by rw [hs1, hsum, hq, hd]; norm_num
      rw [curv_triple_val] at hK
      rw [hv, hK]
      norm_num
    · subst h
      have hne11 : ¬ (({3, 5, a} : Multiset ℕ) = {3, 5, 11}) := by
        intro hh
        obtain ⟨c1, c2, c3⟩ := triple_sorted 3 5 a 3 5 11 (by omega) (by omega) hh
        omega
      have hne1113 : ¬ (({3, 5, a} : Multiset ℕ) = {3, 11, 13}) := by
        intro hh
        obtain ⟨c1, c2, c3⟩ := triple_sorted 3 5 a 3 11 13 (by omega) (by omega) hh
        omega
      have hne4519 : ¬ (({3, 5, a} : Multiset ℕ) = {4, 5, 19}) := by
        intro hh
        obtain ⟨c1, c2, c3⟩ := triple_sorted 3 5 a 4 5 19 (by omega) (by omega) hh
        omega
      rw [curv_triple_val] at hK
      by_cases ha20 : 20 ≤ a
      · right
        have hrow : ∃ a', 20 ≤ a' ∧ a' ≤ 39 ∧ ({3, 5, a} : Multiset ℕ) = {3, 5, a'} :=
          ⟨a, ha20, ha2, rfl⟩
        have h13 : (13 : ℕ) ≤ a := by omega
        have hsum : ((({3, 5, a} : Multiset ℕ)).map (w1 b {3, 5, a})).sum = 1/2 := by
          rw [sum_triple_of 3 5 a _ (fun j => if 13 ≤ j then (1 : ℚ)/2 else 0)
            (fun j => by rw [hbase j, if_neg hne11, if_pos hrow])]
          norm_num [h13]
        have hv : s1 b ({3, 5, a} : Multiset ℕ) = 1/2 := by rw [hs1, hsum, hq, hd]; norm_num
        have h1 : (1 : ℚ) / ((39 : ℕ) : ℚ) ≤ (a : ℚ)⁻¹ := one_div_le_inv_of_le a 39 (by omega) ha2
        norm_num at h1
        rw [hv, hK]
        norm_num
        linarith
      · left
        have hnrow : ¬ ∃ a', 20 ≤ a' ∧ a' ≤ 39 ∧ ({3, 5, a} : Multiset ℕ) = {3, 5, a'} := by
          rintro ⟨a', h1', h2', hh⟩
          obtain ⟨c1, c2, c3⟩ := triple_sorted 3 5 a 3 5 a' (by omega) (by omega) hh
          omega
        have hoa : ok a := by rw [hok]; omega
        have hsum : ((({3, 5, a} : Multiset ℕ)).map (w1 b {3, 5, a})).sum = 1 := by
          rw [sum_triple_of 3 5 a _ (fun j => if ok j then (1 : ℚ)/2 else 0)
            (fun j => by rw [hbase j, if_neg hne11, if_neg hnrow, if_neg hne1113, if_neg hne4519]),
            if_neg ho3, if_pos ho5, if_pos hoa]
          norm_num
        rw [hs1, hsum, hq, hd]
        norm_num
    · subst h
      left
      have hnrow : ¬ ∃ a', 20 ≤ a' ∧ a' ≤ 39 ∧ ({3, 11, 11} : Multiset ℕ) = {3, 5, a'} := by
        rintro ⟨a', h1', h2', hh⟩
        obtain ⟨c1, c2, c3⟩ := triple_sorted 3 11 11 3 5 a' (by omega) (by omega) hh
        omega
      have hsum : ((({3, 11, 11} : Multiset ℕ)).map (w1 b {3, 11, 11})).sum = 1 := by
        rw [sum_triple_of 3 11 11 _ (fun j => if ok j then (1 : ℚ)/2 else 0)
          (fun j => by
            rw [hbase j, if_neg (by decide), if_neg hnrow, if_neg (by decide),
              if_neg (by decide)]),
          if_neg ho3, if_pos ho11]
        norm_num
      rw [hs1, hsum, hq, hd]
      norm_num
    · subst h
      left
      have hnrow : ¬ ∃ a', 20 ≤ a' ∧ a' ≤ 39 ∧ ({3, 11, 13} : Multiset ℕ) = {3, 5, a'} := by
        rintro ⟨a', h1', h2', hh⟩
        obtain ⟨c1, c2, c3⟩ := triple_sorted 3 11 13 3 5 a' (by omega) (by omega) hh
        omega
      have hsum : ((({3, 11, 13} : Multiset ℕ)).map (w1 b {3, 11, 13})).sum = 1 := by
        rw [sum_triple_of 3 11 13 _
          (fun j => if j = 11 then (if b then (3 : ℚ)/7 else 1/7)
            else if j = 13 then (if b then (4 : ℚ)/7 else 6/7) else 0)
          (fun j => by rw [hbase j, if_neg (by decide), if_neg hnrow, if_pos rfl])]
        cases b <;> norm_num
      rw [hs1, hsum, hq, hd]
      norm_num
    · subst h
      left
      have hnrow : ¬ ∃ a', 20 ≤ a' ∧ a' ≤ 39 ∧ ({4, 5, 5} : Multiset ℕ) = {3, 5, a'} := by
        rintro ⟨a', h1', h2', hh⟩
        obtain ⟨c1, c2, c3⟩ := triple_sorted 4 5 5 3 5 a' (by omega) (by omega) hh
        omega
      have hsum : ((({4, 5, 5} : Multiset ℕ)).map (w1 b {4, 5, 5})).sum = 1 := by
        rw [sum_triple_of 4 5 5 _ (fun j => if ok j then (1 : ℚ)/2 else 0)
          (fun j => by
            rw [hbase j, if_neg (by decide), if_neg hnrow, if_neg (by decide),
              if_neg (by decide)]),
          if_neg ho4, if_pos ho5]
        norm_num
      rw [hs1, hsum, hq, hd]
      norm_num
    · subst h
      left
      have hnrow : ¬ ∃ a', 20 ≤ a' ∧ a' ≤ 39 ∧ ({4, 5, 7} : Multiset ℕ) = {3, 5, a'} := by
        rintro ⟨a', h1', h2', hh⟩
        obtain ⟨c1, c2, c3⟩ := triple_sorted 4 5 7 3 5 a' (by omega) (by omega) hh
        omega
      have hsum : ((({4, 5, 7} : Multiset ℕ)).map (w1 b {4, 5, 7})).sum = 1 := by
        rw [sum_triple_of 4 5 7 _ (fun j => if ok j then (1 : ℚ)/2 else 0)
          (fun j => by
            rw [hbase j, if_neg (by decide), if_neg hnrow, if_neg (by decide),
              if_neg (by decide)]),
          if_neg ho4, if_pos ho5, if_pos ho7]
        norm_num
      rw [hs1, hsum, hq, hd]
      norm_num
    · subst h
      left
      have hnrow : ¬ ∃ a', 20 ≤ a' ∧ a' ≤ 39 ∧ ({4, 5, 11} : Multiset ℕ) = {3, 5, a'} := by
        rintro ⟨a', h1', h2', hh⟩
        obtain ⟨c1, c2, c3⟩ := triple_sorted 4 5 11 3 5 a' (by omega) (by omega) hh
        omega
      have hsum : ((({4, 5, 11} : Multiset ℕ)).map (w1 b {4, 5, 11})).sum = 1 := by
        rw [sum_triple_of 4 5 11 _ (fun j => if ok j then (1 : ℚ)/2 else 0)
          (fun j => by
            rw [hbase j, if_neg (by decide), if_neg hnrow, if_neg (by decide),
              if_neg (by decide)]),
          if_neg ho4, if_pos ho5, if_pos ho11]
        norm_num
      rw [hs1, hsum, hq, hd]
      norm_num
    · subst h
      left
      have hnrow : ¬ ∃ a', 20 ≤ a' ∧ a' ≤ 39 ∧ ({4, 5, 19} : Multiset ℕ) = {3, 5, a'} := by
        rintro ⟨a', h1', h2', hh⟩
        obtain ⟨c1, c2, c3⟩ := triple_sorted 4 5 19 3 5 a' (by omega) (by omega) hh
        omega
      have hsum : ((({4, 5, 19} : Multiset ℕ)).map (w1 b {4, 5, 19})).sum = 1 := by
        rw [sum_triple_of 4 5 19 _
          (fun j => if j = 5 then (3 : ℚ)/4 else if j = 19 then (1 : ℚ)/4 else 0)
          (fun j => by
            rw [hbase j, if_neg (by decide), if_neg hnrow, if_neg (by decide), if_pos rfl])]
        norm_num
      rw [hs1, hsum, hq, hd]
      norm_num
    · subst h
      left
      have hnrow : ¬ ∃ a', 20 ≤ a' ∧ a' ≤ 39 ∧ ({4, 7, 7} : Multiset ℕ) = {3, 5, a'} := by
        rintro ⟨a', h1', h2', hh⟩
        obtain ⟨c1, c2, c3⟩ := triple_sorted 4 7 7 3 5 a' (by omega) (by omega) hh
        omega
      have hsum : ((({4, 7, 7} : Multiset ℕ)).map (w1 b {4, 7, 7})).sum = 1 := by
        rw [sum_triple_of 4 7 7 _ (fun j => if ok j then (1 : ℚ)/2 else 0)
          (fun j => by
            rw [hbase j, if_neg (by decide), if_neg hnrow, if_neg (by decide),
              if_neg (by decide)]),
          if_neg ho4, if_pos ho7]
        norm_num
      rw [hs1, hsum, hq, hd]
      norm_num
  have h5 : ¬ (isDia m ∨ isSpade m ∨ isBigV m ∨ isReg m ∨ isSemiReg m) := by
    rintro (hh | hh | hh | hh | hh)
    exacts [hdi hh, hsp hh, hbv hh, hrg hh, hsr hh]
  by_cases hT : isTS m
  · left
    have hw : (m.map (w1 b m)).sum = 0 :=
      w1_sum_zero_of w1 b m (fun j => by
        rw [hw1, if_neg hlead, if_neg hrg, if_neg hsr, if_pos hT])
    have hq : cap m * qq m = 1 := by
      rw [hqq, if_neg h5, if_pos hT, hcap, if_neg h5, if_pos hT]; norm_num
    rw [hs1, hw, hq, hd]
    norm_num
  have hbase : ∀ j, w1 b m j =
      (if m = {3, 3, 11} then (if j = 11 then 1/2 else 0)
       else if m = {3, 3, 3, 11} then (if j = 11 then 1/3 else 0)
       else if m = {3, 3, 4, 7} then (if j = 7 then 1/2 else 0)
       else if m = {3, 3, 4, 5} ∨ m = {4, 5, 6} then (if j = 5 then 1/2 else 0)
       else if m = {3, 7, 8} ∨ m = {3, 7, 9} then (if j = 7 then 1/2 else 0)
       else if m = {3, 4, 6} ∨ m = {3, 4, 8} ∨ m = {3, 4, 9} ∨ m = {3, 4, 10} ∨ m = {3, 4, 12}
         then 0
       else if ∃ a, m = {3, 4, a} then (if ok j then 1/2 else 0)
       else 0) := fun j => by
    rw [hw1, if_neg hlead, if_neg hrg, if_neg hsr, if_neg hT]
  have hqbase : qq m =
      (if m = {3, 3, 11} then 1/2
       else if m = {3, 3, 12} then 1
       else if m = {3, 4, 6} then 1/2
       else if m = {3, 4, 8} ∨ m = {3, 4, 9} ∨ m = {3, 4, 10} ∨ m = {3, 4, 12} then 1
       else if ∃ a, m = {3, 4, a} then 1/2
       else if m = {3, 6, 7} then 1
       else if m = {3, 7, 8} ∨ m = {3, 7, 9} then 1/2
       else if m = {3, 7, 7} ∨ m = {3, 7, 10} ∨ (∃ a b, 8 ≤ a ∧ a ≤ b ∧ b ≤ 10 ∧ m = {3, a, b})
         then 1
       else if m = {4, 5, 6} then 1/2
       else if m = {3, 3, 3, 11} then 1/3
       else if m = {3, 3, 3, 12} then 1/2
       else if ∃ a, 5 ≤ a ∧ a ≤ 10 ∧ m = {3, 3, 3, a} then 1
       else if m = {3, 3, 4, 5} ∨ m = {3, 3, 4, 6} then 1/2
       else if m = {3, 3, 4, 7} then 1/2
       else if m = {3, 4, 4, 5} then 1
       else if m = {3, 3, 3, 3, 5} then 1
       else 0) := by
    rw [hqq, if_neg h5, if_neg hT]
  have hcbase : cap m =
      (if m = {3, 4, 6} ∨ m = {3, 3, 3, 11} ∨ m = {3, 3, 3, 12} ∨ m = {3, 3, 4, 6} then 2
       else 1) := by
    rw [hcap, if_neg h5, if_neg hT]
  have hwz0 : m ≠ {3, 3, 11} → m ≠ {3, 3, 3, 11} → m ≠ {3, 3, 4, 7} → m ≠ {3, 3, 4, 5} →
      m ≠ {4, 5, 6} → m ≠ {3, 7, 8} → m ≠ {3, 7, 9} → (¬ ∃ a, m = {3, 4, a}) →
      (m.map (w1 b m)).sum = 0 := by
    intro g1 g2 g3 g4 g5 g6 g7 g8
    refine w1_sum_zero_of w1 b m (fun j => ?_)
    have g34 : ¬ (m = {3, 4, 6} ∨ m = {3, 4, 8} ∨ m = {3, 4, 9} ∨ m = {3, 4, 10}
        ∨ m = {3, 4, 12}) := by
      rintro (hx | hx | hx | hx | hx)
      exacts [g8 ⟨6, hx⟩, g8 ⟨8, hx⟩, g8 ⟨9, hx⟩, g8 ⟨10, hx⟩, g8 ⟨12, hx⟩]
    rw [hbase j, if_neg g1, if_neg g2, if_neg g3, if_neg (not_or_intro g4 g5),
      if_neg (not_or_intro g6 g7), if_neg g34, if_neg g8]
  have hwz34 : m ≠ {3, 3, 11} → m ≠ {3, 3, 3, 11} → m ≠ {3, 3, 4, 7} → m ≠ {3, 3, 4, 5} →
      m ≠ {4, 5, 6} → m ≠ {3, 7, 8} → m ≠ {3, 7, 9} →
      (m = {3, 4, 6} ∨ m = {3, 4, 8} ∨ m = {3, 4, 9} ∨ m = {3, 4, 10} ∨ m = {3, 4, 12}) →
      (m.map (w1 b m)).sum = 0 := by
    intro g1 g2 g3 g4 g5 g6 g7 grow
    refine w1_sum_zero_of w1 b m (fun j => ?_)
    rw [hbase j, if_neg g1, if_neg g2, if_neg g3, if_neg (not_or_intro g4 g5),
      if_neg (not_or_intro g6 g7), if_pos grow]
  by_cases q1 : m = ({3, 3, 11} : Multiset ℕ)
  · left
    rw [if_pos q1] at hqbase
    subst q1
    have hsum : ((({3, 3, 11} : Multiset ℕ)).map (w1 b {3, 3, 11})).sum = 1/2 := by
      rw [sum_triple_of 3 3 11 _ (fun j => if j = 11 then (1 : ℚ)/2 else 0)
        (fun j => by rw [hbase j, if_pos rfl])]
      norm_num
    rw [hs1, hsum, hd, hqbase, hcbase, if_neg (by decide)]
    norm_num
  rw [if_neg q1] at hqbase
  by_cases q2 : m = ({3, 3, 12} : Multiset ℕ)
  · left
    rw [if_pos q2] at hqbase
    subst q2
    have hn34 : ¬ ∃ a, ({3, 3, 12} : Multiset ℕ) = {3, 4, a} := by
      rintro ⟨a, hx⟩
      obtain ⟨c1, c2, c3⟩ := triple_sorted 3 3 12 3 4 a (by omega) (by omega) hx
      omega
    have hsum := hwz0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hn34
    rw [hs1, hsum, hd, hqbase, hcbase, if_neg (by decide)]
    norm_num
  rw [if_neg q2] at hqbase
  by_cases q3 : m = ({3, 4, 6} : Multiset ℕ)
  · left
    rw [if_pos q3] at hqbase
    subst q3
    have hsum := hwz34 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (Or.inl rfl)
    rw [hs1, hsum, hd, hqbase, hcbase, if_pos (Or.inl rfl)]
    norm_num
  rw [if_neg q3] at hqbase
  by_cases q4 : m = ({3, 4, 8} : Multiset ℕ) ∨ m = {3, 4, 9} ∨ m = {3, 4, 10} ∨ m = {3, 4, 12}
  · left
    rw [if_pos q4] at hqbase
    rcases q4 with h | h | h | h <;>
      · subst h
        have hsum := hwz34 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
        rw [hs1, hsum, hd, hqbase, hcbase, if_neg (by decide)]
        norm_num
  rw [if_neg q4] at hqbase
  by_cases q5 : ∃ a, m = ({3, 4, a} : Multiset ℕ)
  · left
    rw [if_pos q5] at hqbase
    obtain ⟨a, ha⟩ := q5
    subst ha
    have ha6 : a ≠ 6 := fun hx => q3 (by rw [hx])
    have ha8 : a ≠ 8 := fun hx => q4 (Or.inl (by rw [hx]))
    have ha9 : a ≠ 9 := fun hx => q4 (Or.inr (Or.inl (by rw [hx])))
    have ha10 : a ≠ 10 := fun hx => q4 (Or.inr (Or.inr (Or.inl (by rw [hx]))))
    have ha12 : a ≠ 12 := fun hx => q4 (Or.inr (Or.inr (Or.inr (by rw [hx]))))
    have ha3 : 3 ≤ a := h3 a (by simp)
    have ho3 : ¬ ok 3 := by rw [hok]; omega
    have ho4 : ¬ ok 4 := by rw [hok]; omega
    have hoa : ok a := by
      rw [hok]
      by_contra hcon
      push_neg at hcon
      refine hT ((hts _).2 (fun x hx => ?_))
      rw [mem_triple] at hx
      omega
    have hne1 : ({3, 4, a} : Multiset ℕ) ≠ {3, 3, 11} := by
      intro hx
      have := (triple_facts 3 4 a 3 3 11 hx).2.2.1
      omega
    have hne456 : ({3, 4, a} : Multiset ℕ) ≠ {4, 5, 6} := by
      intro hx
      have := (triple_facts 3 4 a 4 5 6 hx).2.1
      omega
    have hne378 : ({3, 4, a} : Multiset ℕ) ≠ {3, 7, 8} := by
      intro hx
      have := (triple_facts 3 4 a 3 7 8 hx).2.2.1
      omega
    have hne379 : ({3, 4, a} : Multiset ℕ) ≠ {3, 7, 9} := by
      intro hx
      have := (triple_facts 3 4 a 3 7 9 hx).2.2.1
      omega
    have hsumeq : ∀ c : ℕ, ({3, 4, a} : Multiset ℕ) = {3, 4, c} → a = c := fun c hx => by
      have := (triple_facts 3 4 a 3 4 c hx).1; omega
    have hw6 : ¬ (({3, 4, a} : Multiset ℕ) = {3, 4, 6} ∨ ({3, 4, a} : Multiset ℕ) = {3, 4, 8}
        ∨ ({3, 4, a} : Multiset ℕ) = {3, 4, 9} ∨ ({3, 4, a} : Multiset ℕ) = {3, 4, 10}
        ∨ ({3, 4, a} : Multiset ℕ) = {3, 4, 12}) := by
      rintro (hx | hx | hx | hx | hx)
      exacts [ha6 (hsumeq 6 hx), ha8 (hsumeq 8 hx), ha9 (hsumeq 9 hx), ha10 (hsumeq 10 hx),
        ha12 (hsumeq 12 hx)]
    have hcnot : ¬ (({3, 4, a} : Multiset ℕ) = {3, 4, 6}
        ∨ ({3, 4, a} : Multiset ℕ) = {3, 3, 3, 11} ∨ ({3, 4, a} : Multiset ℕ) = {3, 3, 3, 12}
        ∨ ({3, 4, a} : Multiset ℕ) = {3, 3, 4, 6}) := by
      rintro (hx | hx | hx | hx)
      exacts [ha6 (hsumeq 6 hx), triple_ne_quad 3 4 a 3 3 3 11 hx,
        triple_ne_quad 3 4 a 3 3 3 12 hx, triple_ne_quad 3 4 a 3 3 4 6 hx]
    have hsum : ((({3, 4, a} : Multiset ℕ)).map (w1 b {3, 4, a})).sum = 1/2 := by
      rw [sum_triple_of 3 4 a _ (fun j => if ok j then (1 : ℚ)/2 else 0)
        (fun j => by
          rw [hbase j, if_neg hne1, if_neg (triple_ne_quad 3 4 a 3 3 3 11),
            if_neg (triple_ne_quad 3 4 a 3 3 4 7),
            if_neg (not_or_intro (triple_ne_quad 3 4 a 3 3 4 5) hne456),
            if_neg (not_or_intro hne378 hne379), if_neg hw6, if_pos ⟨a, rfl⟩]),
        if_neg ho3, if_neg ho4, if_pos hoa]
      norm_num
    rw [hs1, hsum, hd, hqbase, hcbase, if_neg hcnot]
    norm_num
  rw [if_neg q5] at hqbase
  by_cases q6 : m = ({3, 6, 7} : Multiset ℕ)
  · left
    rw [if_pos q6] at hqbase
    subst q6
    have hn34 : ¬ ∃ a, ({3, 6, 7} : Multiset ℕ) = {3, 4, a} := by
      rintro ⟨a, hx⟩
      obtain ⟨c1, c2, c3⟩ := triple_sorted 3 6 7 3 4 a (by omega) (by omega) hx
      omega
    have hsum := hwz0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hn34
    rw [hs1, hsum, hd, hqbase, hcbase, if_neg (by decide)]
    norm_num
  rw [if_neg q6] at hqbase
  by_cases q7 : m = ({3, 7, 8} : Multiset ℕ) ∨ m = {3, 7, 9}
  · left
    rw [if_pos q7] at hqbase
    rcases q7 with h | h
    · subst h
      have hsum : ((({3, 7, 8} : Multiset ℕ)).map (w1 b {3, 7, 8})).sum = 1/2 := by
        rw [sum_triple_of 3 7 8 _ (fun j => if j = 7 then (1 : ℚ)/2 else 0)
          (fun j => by
            rw [hbase j, if_neg (by decide), if_neg (by decide), if_neg (by decide),
              if_neg (by decide), if_pos (Or.inl rfl)])]
        norm_num
      rw [hs1, hsum, hd, hqbase, hcbase, if_neg (by decide)]
      norm_num
    · subst h
      have hsum : ((({3, 7, 9} : Multiset ℕ)).map (w1 b {3, 7, 9})).sum = 1/2 := by
        rw [sum_triple_of 3 7 9 _ (fun j => if j = 7 then (1 : ℚ)/2 else 0)
          (fun j => by
            rw [hbase j, if_neg (by decide), if_neg (by decide), if_neg (by decide),
              if_neg (by decide), if_pos (Or.inr rfl)])]
        norm_num
      rw [hs1, hsum, hd, hqbase, hcbase, if_neg (by decide)]
      norm_num
  rw [if_neg q7] at hqbase
  by_cases q8 : m = ({3, 7, 7} : Multiset ℕ) ∨ m = {3, 7, 10}
      ∨ (∃ a b, 8 ≤ a ∧ a ≤ b ∧ b ≤ 10 ∧ m = {3, a, b})
  · left
    rw [if_pos q8] at hqbase
    rcases q8 with h | h | ⟨a, c, ha8, hac, hc10, h⟩
    · subst h
      have hn34 : ¬ ∃ a, ({3, 7, 7} : Multiset ℕ) = {3, 4, a} := by
        rintro ⟨a, hx⟩
        obtain ⟨c1, c2, c3⟩ := triple_sorted 3 7 7 3 4 a (by omega) (by omega) hx
        omega
      have hsum := hwz0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) hn34
      rw [hs1, hsum, hd, hqbase, hcbase, if_neg (by decide)]
      norm_num
    · subst h
      have hn34 : ¬ ∃ a, ({3, 7, 10} : Multiset ℕ) = {3, 4, a} := by
        rintro ⟨a, hx⟩
        obtain ⟨c1, c2, c3⟩ := triple_sorted 3 7 10 3 4 a (by omega) (by omega) hx
        omega
      have hsum := hwz0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) hn34
      rw [hs1, hsum, hd, hqbase, hcbase, if_neg (by decide)]
      norm_num
    · subst h
      have e1 : ({3, a, c} : Multiset ℕ) ≠ {3, 3, 11} := by
        intro hx
        obtain ⟨c1, c2, c3⟩ := triple_sorted 3 a c 3 3 11 (by omega) hac hx
        omega
      have e5 : ({3, a, c} : Multiset ℕ) ≠ {4, 5, 6} := by
        intro hx
        obtain ⟨c1, c2, c3⟩ := triple_sorted 3 a c 4 5 6 (by omega) hac hx
        omega
      have e6 : ({3, a, c} : Multiset ℕ) ≠ {3, 7, 8} := by
        intro hx
        obtain ⟨c1, c2, c3⟩ := triple_sorted 3 a c 3 7 8 (by omega) hac hx
        omega
      have e7 : ({3, a, c} : Multiset ℕ) ≠ {3, 7, 9} := by
        intro hx
        obtain ⟨c1, c2, c3⟩ := triple_sorted 3 a c 3 7 9 (by omega) hac hx
        omega
      have hn34 : ¬ ∃ d, ({3, a, c} : Multiset ℕ) = {3, 4, d} := by
        rintro ⟨d, hx⟩
        obtain ⟨c1, c2, c3⟩ := triple_sorted 3 a c 3 4 d (by omega) hac hx
        omega
      have hcn : ¬ (({3, a, c} : Multiset ℕ) = {3, 4, 6}
          ∨ ({3, a, c} : Multiset ℕ) = {3, 3, 3, 11} ∨ ({3, a, c} : Multiset ℕ) = {3, 3, 3, 12}
          ∨ ({3, a, c} : Multiset ℕ) = {3, 3, 4, 6}) := by
        rintro (hx | hx | hx | hx)
        exacts [hn34 ⟨6, hx⟩, triple_ne_quad 3 a c 3 3 3 11 hx,
          triple_ne_quad 3 a c 3 3 3 12 hx, triple_ne_quad 3 a c 3 3 4 6 hx]
      have hsum := hwz0 e1 (triple_ne_quad 3 a c 3 3 3 11) (triple_ne_quad 3 a c 3 3 4 7)
        (triple_ne_quad 3 a c 3 3 4 5) e5 e6 e7 hn34
      rw [hs1, hsum, hd, hqbase, hcbase, if_neg hcn]
      norm_num
  rw [if_neg q8] at hqbase
  by_cases q9 : m = ({4, 5, 6} : Multiset ℕ)
  · left
    rw [if_pos q9] at hqbase
    subst q9
    have hsum : ((({4, 5, 6} : Multiset ℕ)).map (w1 b {4, 5, 6})).sum = 1/2 := by
      rw [sum_triple_of 4 5 6 _ (fun j => if j = 5 then (1 : ℚ)/2 else 0)
        (fun j => by
          rw [hbase j, if_neg (by decide), if_neg (by decide), if_neg (by decide),
            if_pos (Or.inr rfl)])]
      norm_num
    rw [hs1, hsum, hd, hqbase, hcbase, if_neg (by decide)]
    norm_num
  rw [if_neg q9] at hqbase
  by_cases q10 : m = ({3, 3, 3, 11} : Multiset ℕ)
  · left
    rw [if_pos q10] at hqbase
    subst q10
    have hsum : ((({3, 3, 3, 11} : Multiset ℕ)).map (w1 b {3, 3, 3, 11})).sum = 1/3 := by
      rw [sum_quad_of 3 3 3 11 _ (fun j => if j = 11 then (1 : ℚ)/3 else 0)
        (fun j => by rw [hbase j, if_neg (by decide), if_pos rfl])]
      norm_num
    rw [hs1, hsum, hd, hqbase, hcbase, if_pos (Or.inr (Or.inl rfl))]
    norm_num
  rw [if_neg q10] at hqbase
  by_cases q11 : m = ({3, 3, 3, 12} : Multiset ℕ)
  · left
    rw [if_pos q11] at hqbase
    subst q11
    have hsum := hwz0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (not_exists_triple_quad 3 3 3 12 3 4)
    rw [hs1, hsum, hd, hqbase, hcbase, if_pos (Or.inr (Or.inr (Or.inl rfl)))]
    norm_num
  rw [if_neg q11] at hqbase
  by_cases q12 : ∃ a, 5 ≤ a ∧ a ≤ 10 ∧ m = ({3, 3, 3, a} : Multiset ℕ)
  · left
    rw [if_pos q12] at hqbase
    obtain ⟨a, ha5, ha10, ha⟩ := q12
    subst ha
    have e2 : ({3, 3, 3, a} : Multiset ℕ) ≠ {3, 3, 3, 11} := by
      intro hx
      have := (quad_facts 3 3 3 a 3 3 3 11 hx).1
      omega
    have e3 : ({3, 3, 3, a} : Multiset ℕ) ≠ {3, 3, 4, 7} := by
      intro hx
      have := (quad_facts 3 3 3 a 3 3 4 7 hx).2.2.2.1
      omega
    have e4 : ({3, 3, 3, a} : Multiset ℕ) ≠ {3, 3, 4, 5} := by
      intro hx
      have := (quad_facts 3 3 3 a 3 3 4 5 hx).2.2.2.1
      omega
    have ecap : ¬ (({3, 3, 3, a} : Multiset ℕ) = {3, 4, 6}
        ∨ ({3, 3, 3, a} : Multiset ℕ) = {3, 3, 3, 11} ∨ ({3, 3, 3, a} : Multiset ℕ) = {3, 3, 3, 12}
        ∨ ({3, 3, 3, a} : Multiset ℕ) = {3, 3, 4, 6}) := by
      rintro (hx | hx | hx | hx)
      · exact quad_ne_triple 3 3 3 a 3 4 6 hx
      · exact e2 hx
      · have := (quad_facts 3 3 3 a 3 3 3 12 hx).1; omega
      · have := (quad_facts 3 3 3 a 3 3 4 6 hx).2.2.2.1; omega
    have hsum := hwz0 (quad_ne_triple 3 3 3 a 3 3 11) e2 e3 e4 (quad_ne_triple 3 3 3 a 4 5 6)
      (quad_ne_triple 3 3 3 a 3 7 8) (quad_ne_triple 3 3 3 a 3 7 9)
      (not_exists_triple_quad 3 3 3 a 3 4)
    rw [hs1, hsum, hd, hqbase, hcbase, if_neg ecap]
    norm_num
  rw [if_neg q12] at hqbase
  by_cases q13 : m = ({3, 3, 4, 5} : Multiset ℕ) ∨ m = {3, 3, 4, 6}
  · left
    rw [if_pos q13] at hqbase
    rcases q13 with h | h
    · subst h
      have hsum : ((({3, 3, 4, 5} : Multiset ℕ)).map (w1 b {3, 3, 4, 5})).sum = 1/2 := by
        rw [sum_quad_of 3 3 4 5 _ (fun j => if j = 5 then (1 : ℚ)/2 else 0)
          (fun j => by
            rw [hbase j, if_neg (by decide), if_neg (by decide), if_neg (by decide),
              if_pos (Or.inl rfl)])]
        norm_num
      rw [hs1, hsum, hd, hqbase, hcbase, if_neg (by decide)]
      norm_num
    · subst h
      have hsum := hwz0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (not_exists_triple_quad 3 3 4 6 3 4)
      rw [hs1, hsum, hd, hqbase, hcbase, if_pos (Or.inr (Or.inr (Or.inr rfl)))]
      norm_num
  rw [if_neg q13] at hqbase
  by_cases q14 : m = ({3, 3, 4, 7} : Multiset ℕ)
  · left
    rw [if_pos q14] at hqbase
    subst q14
    have hsum : ((({3, 3, 4, 7} : Multiset ℕ)).map (w1 b {3, 3, 4, 7})).sum = 1/2 := by
      rw [sum_quad_of 3 3 4 7 _ (fun j => if j = 7 then (1 : ℚ)/2 else 0)
        (fun j => by rw [hbase j, if_neg (by decide), if_neg (by decide), if_pos rfl])]
      norm_num
    rw [hs1, hsum, hd, hqbase, hcbase, if_neg (by decide)]
    norm_num
  rw [if_neg q14] at hqbase
  by_cases q15 : m = ({3, 4, 4, 5} : Multiset ℕ)
  · left
    rw [if_pos q15] at hqbase
    subst q15
    have hsum := hwz0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (not_exists_triple_quad 3 4 4 5 3 4)
    rw [hs1, hsum, hd, hqbase, hcbase, if_neg (by decide)]
    norm_num
  rw [if_neg q15] at hqbase
  by_cases q16 : m = ({3, 3, 3, 3, 5} : Multiset ℕ)
  · left
    rw [if_pos q16] at hqbase
    subst q16
    have hsum := hwz0 (quint_ne_triple 3 3 3 3 5 3 3 11) (quint_ne_quad 3 3 3 3 5 3 3 3 11)
      (quint_ne_quad 3 3 3 3 5 3 3 4 7) (quint_ne_quad 3 3 3 3 5 3 3 4 5)
      (quint_ne_triple 3 3 3 3 5 4 5 6) (quint_ne_triple 3 3 3 3 5 3 7 8)
      (quint_ne_triple 3 3 3 3 5 3 7 9) (not_exists_triple_quint 3 3 3 3 5 3 4)
    have hcn : ¬ (({3, 3, 3, 3, 5} : Multiset ℕ) = {3, 4, 6}
        ∨ ({3, 3, 3, 3, 5} : Multiset ℕ) = {3, 3, 3, 11}
        ∨ ({3, 3, 3, 3, 5} : Multiset ℕ) = {3, 3, 3, 12}
        ∨ ({3, 3, 3, 3, 5} : Multiset ℕ) = {3, 3, 4, 6}) := by
      rintro (hx | hx | hx | hx)
      exacts [quint_ne_triple 3 3 3 3 5 3 4 6 hx, quint_ne_quad 3 3 3 3 5 3 3 3 11 hx,
        quint_ne_quad 3 3 3 3 5 3 3 3 12 hx, quint_ne_quad 3 3 3 3 5 3 3 4 6 hx]
    rw [hs1, hsum, hd, hqbase, hcbase, if_neg hcn]
    norm_num
  rw [if_neg q16] at hqbase
  right
  have hsum := hwz0 q1 q10 q14 (fun hx => q13 (Or.inl hx)) q9 (fun hx => q7 (Or.inl hx))
    (fun hx => q7 (Or.inr hx)) q5
  have hv : s1 b m = 1 := by rw [hs1, hsum, hd, hqbase, mul_zero]; norm_num
  rcases hclass with hh | hh | hh | hh | hh
  · exact absurd hh hdi
  · exact absurd hh hsp
  · exact absurd hh hrg
  · exact absurd hh hsr
  · rw [hv, mul_one]
    linarith
private theorem mset_swap3b (x y z : ℕ) : ({x, y, z} : Multiset ℕ) = {x, z, y} := by
  ext j
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  ring
include hdia hbigv hspade hreg hsemireg hts in
private theorem apex_not_typed (x y : ℕ) (hx7 : 7 ≤ x) (hxy : x ≤ y) (hy10 : y ≤ 10) :
    ¬ (isDia ({3, x, y} : Multiset ℕ) ∨ isSpade ({3, x, y} : Multiset ℕ) ∨
        isBigV ({3, x, y} : Multiset ℕ) ∨ isReg ({3, x, y} : Multiset ℕ) ∨
        isSemiReg ({3, x, y} : Multiset ℕ))
      ∧ ¬ isTS ({3, x, y} : Multiset ℕ) := by
  constructor
  · rintro (h | h | h | h | h)
    · rcases (hdia _).1 h with h' | h'
      · obtain ⟨-, -, -, -, -, m5, -⟩ := triple_facts 3 x y 5 6 7 h'
        omega
      · exact triple_ne_quad 3 x y 3 3 5 7 h'
    · have := spade_numeric 3 x y (by omega) hxy ((hspade _).1 h)
      omega
    · obtain ⟨M, hM, hM42⟩ := (hbigv _).1 h
      rw [mem_triple] at hM
      omega
    · have := reg_numeric 3 x y (by omega) hxy ((hreg _).1 h)
      omega
    · have := semireg_numeric 3 x y (by omega) hxy ((hsemireg _).1 h)
      omega
  · intro h
    have := (hts _).1 h x (by simp)
    omega
include hdia hbigv hspade hreg hsemireg hts hqq in
private theorem apex_qq_pos (x y : ℕ) (hx7 : 7 ≤ x) (hxy : x ≤ y) (hy10 : y ≤ 10) :
    qq ({3, x, y} : Multiset ℕ) ≠ 0 := by
  obtain ⟨hg1, hg2⟩ := apex_not_typed (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
    (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (hdia := hdia) (hbigv := hbigv)
    (hspade := hspade) (hreg := hreg) (hsemireg := hsemireg) (hts := hts)
    (x := x) (y := y) (hx7 := hx7) (hxy := hxy) (hy10 := hy10)
  have n1 : ({3, x, y} : Multiset ℕ) ≠ {3, 3, 11} := fun h => by
    obtain ⟨-, -, -, -, -, -, m6⟩ := triple_facts 3 x y 3 3 11 h
    omega
  have n2 : ({3, x, y} : Multiset ℕ) ≠ {3, 3, 12} := fun h => by
    obtain ⟨-, -, -, -, -, -, m6⟩ := triple_facts 3 x y 3 3 12 h
    omega
  have n3 : ({3, x, y} : Multiset ℕ) ≠ {3, 4, 6} := fun h => by
    obtain ⟨-, -, -, -, -, m5, -⟩ := triple_facts 3 x y 3 4 6 h
    omega
  have n4 : ¬ (({3, x, y} : Multiset ℕ) = {3, 4, 8} ∨ ({3, x, y} : Multiset ℕ) = {3, 4, 9} ∨
      ({3, x, y} : Multiset ℕ) = {3, 4, 10} ∨ ({3, x, y} : Multiset ℕ) = {3, 4, 12}) := by
    rintro (h | h | h | h)
    · obtain ⟨-, -, -, -, -, m5, -⟩ := triple_facts 3 x y 3 4 8 h
      omega
    · obtain ⟨-, -, -, -, -, m5, -⟩ := triple_facts 3 x y 3 4 9 h
      omega
    · obtain ⟨-, -, -, -, -, m5, -⟩ := triple_facts 3 x y 3 4 10 h
      omega
    · obtain ⟨-, -, -, -, -, m5, -⟩ := triple_facts 3 x y 3 4 12 h
      omega
  have n5 : ¬ ∃ a, ({3, x, y} : Multiset ℕ) = {3, 4, a} := by
    rintro ⟨a, h⟩
    obtain ⟨-, -, -, -, -, m5, -⟩ := triple_facts 3 x y 3 4 a h
    omega
  have n6 : ({3, x, y} : Multiset ℕ) ≠ {3, 6, 7} := fun h => by
    obtain ⟨-, -, -, -, -, m5, -⟩ := triple_facts 3 x y 3 6 7 h
    omega
  by_cases g : ({3, x, y} : Multiset ℕ) = {3, 7, 8} ∨ ({3, x, y} : Multiset ℕ) = {3, 7, 9}
  · rw [hqq, if_neg hg1, if_neg hg2, if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_neg n5,
      if_neg n6, if_pos g]
    norm_num
  · have g2 : ({3, x, y} : Multiset ℕ) = {3, 7, 7} ∨ ({3, x, y} : Multiset ℕ) = {3, 7, 10} ∨
        (∃ a b, 8 ≤ a ∧ a ≤ b ∧ b ≤ 10 ∧ ({3, x, y} : Multiset ℕ) = {3, a, b}) := by
      rcases (by omega : x = 7 ∨ 8 ≤ x) with rfl | hx8
      · interval_cases y
        · exact Or.inl rfl
        · exact absurd (Or.inl rfl) g
        · exact absurd (Or.inr rfl) g
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨x, y, hx8, hxy, hy10, rfl⟩)
    rw [hqq, if_neg hg1, if_neg hg2, if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_neg n5,
      if_neg n6, if_neg g, if_pos g2]
    norm_num
include hdia hbigv hspade hreg hsemireg hts hcap in
private theorem apex_cap_one (x y : ℕ) (hx7 : 7 ≤ x) (hxy : x ≤ y) (hy10 : y ≤ 10) :
    cap ({3, x, y} : Multiset ℕ) = 1 := by
  obtain ⟨hg1, hg2⟩ := apex_not_typed (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
    (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (hdia := hdia) (hbigv := hbigv)
    (hspade := hspade) (hreg := hreg) (hsemireg := hsemireg) (hts := hts)
    (x := x) (y := y) (hx7 := hx7) (hxy := hxy) (hy10 := hy10)
  have n3 : ¬ (({3, x, y} : Multiset ℕ) = {3, 4, 6} ∨
      ({3, x, y} : Multiset ℕ) = {3, 3, 3, 11} ∨ ({3, x, y} : Multiset ℕ) = {3, 3, 3, 12} ∨
      ({3, x, y} : Multiset ℕ) = {3, 3, 4, 6}) := by
    rintro (h | h | h | h)
    · obtain ⟨-, -, -, -, -, m5, -⟩ := triple_facts 3 x y 3 4 6 h
      omega
    · exact triple_ne_quad 3 x y 3 3 3 11 h
    · exact triple_ne_quad 3 x y 3 3 3 12 h
    · exact triple_ne_quad 3 x y 3 3 4 6 h
  rw [hcap, if_neg hg1, if_neg hg2, if_neg n3]
private theorem inv_le_bound (k m : ℕ) (c : ℚ) (hk : 0 < k) (h : k ≤ m)
    (hc : ((k : ℕ) : ℚ)⁻¹ ≤ c) : ((m : ℚ))⁻¹ ≤ c := by
  have h1 : ((m : ℚ))⁻¹ = 1 / (m : ℚ) := (one_div _).symm
  rw [h1]
  exact le_trans (one_div_le_inv_of_le k m hk h) hc
private theorem apex_no_quad (K : ℚ) (b x a : ℕ) (hb : 7 ≤ b) (hx : 3 ≤ x) (ha : 7 ≤ a)
    (hK : K = ((3 : ℕ) : ℚ)⁻¹ + (b : ℚ)⁻¹ + (x : ℚ)⁻¹ + (a : ℚ)⁻¹ - 1) : K ≤ 0 := by
  have e3 : (((3 : ℕ)) : ℚ)⁻¹ = 1 / 3 := by norm_num
  have h1 := inv_le_bound 7 b (1 / 7) (by norm_num) hb (by norm_num)
  have h2 := inv_le_bound 3 x (1 / 3) (by norm_num) hx (by norm_num)
  have h3 := inv_le_bound 7 a (1 / 7) (by norm_num) ha (by norm_num)
  rw [hK, e3]
  linarith
private theorem apex_no_quint (K : ℚ) (b x y a : ℕ) (hb : 7 ≤ b) (hx : 3 ≤ x) (hy : 3 ≤ y)
    (ha : 7 ≤ a)
    (hK : K = ((3 : ℕ) : ℚ)⁻¹ + (b : ℚ)⁻¹ + (x : ℚ)⁻¹ + (y : ℚ)⁻¹ + (a : ℚ)⁻¹ - 3 / 2) :
    K ≤ 0 := by
  have e3 : (((3 : ℕ)) : ℚ)⁻¹ = 1 / 3 := by norm_num
  have h1 := inv_le_bound 7 b (1 / 7) (by norm_num) hb (by norm_num)
  have h2 := inv_le_bound 3 x (1 / 3) (by norm_num) hx (by norm_num)
  have h3 := inv_le_bound 3 y (1 / 3) (by norm_num) hy (by norm_num)
  have h4 := inv_le_bound 7 a (1 / 7) (by norm_num) ha (by norm_num)
  rw [hK, e3]
  linarith
private theorem three_le_of_mem (r : Equiv.Perm G.Dart) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r)
      (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val = m)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (j : ℕ) (hj : j ∈ m) : 3 ≤ j := by
  rw [← hm] at hj
  obtain ⟨d, -, hd⟩ := Multiset.mem_map.1 hj
  rw [← hd]
  exact hf d
private theorem apex_deg3 (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (x da : G.Dart) (hda : da.fst = x.fst) (p q c : ℕ)
    (hp : faceSize r x = p) (hq : faceSize r (r x) = q) (hc : faceSize r da = c)
    (hpq : p ≠ q) (hpc : p ≠ c) (hqc : q ≠ c)
    (hS : (p : ℚ)⁻¹ + (q : ℚ)⁻¹ + (c : ℚ)⁻¹ ≤ 2 / 3) :
    Nat.card (G.neighborSet x.fst) = 3 ∧ faceSize r (r (r x)) = c := by
  classical
  have hrx : (r x).fst = x.fst := rotation_preserves_fst r hrot x
  have h12 : x ≠ r x := fun h => hpq (by rw [← hp, ← hq, ← h])
  have h13 : x ≠ da := fun h => hpc (by rw [← hp, ← hc, ← h])
  have h23 : r x ≠ da := fun h => hqc (by rw [← hq, ← hc, ← h])
  obtain ⟨hsum, hcard⟩ := darts_sum_split_three r x.fst x (r x) da rfl hrx hda h12 h13 h23
  rw [hp, hq, hc] at hsum
  have hdeg3 : Nat.card (G.neighborSet x.fst) = 3 := by
    revert hsum hcard
    generalize ((Finset.univ.filter (fun d : G.Dart => d.fst = x.fst)) \
      ({x, r x, da} : Finset G.Dart)) = S
    intro hsum hcard
    have hrest : ∑ d ∈ S, (faceSize r d : ℚ)⁻¹ ≤ (S.card : ℚ) * (1 / 3) := by
      calc ∑ d ∈ S, (faceSize r d : ℚ)⁻¹ ≤ ∑ _d ∈ S, (1 : ℚ) / 3 :=
            Finset.sum_le_sum (fun d _ =>
              inv_le_bound 3 (faceSize r d) (1 / 3) (by norm_num) (hf d) (by norm_num))
        _ = (S.card : ℚ) * (1 / 3) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hKeq := curvature_eq r x.fst
    rw [hsum] at hKeq
    have hdq : ((Nat.card (G.neighborSet x.fst) : ℚ)) = (S.card : ℚ) + 3 := by
      rw [← hcard]
      push_cast
      ring
    rw [hdq] at hKeq
    by_contra hne
    have hS1 : (1 : ℚ) ≤ (S.card : ℚ) := by
      have h1 : 1 ≤ S.card := by omega
      exact_mod_cast h1
    have hKpos := hk x.fst
    linarith
  refine ⟨hdeg3, ?_⟩
  have hvec := star_deg_three r hrot x hdeg3
  have hmem : c ∈ ({faceSize r x, faceSize r (r x), faceSize r (r (r x))} : Multiset ℕ) := by
    rw [← hvec, ← hc]
    exact Multiset.mem_map.2 ⟨da, by simp [Finset.mem_filter, hda], rfl⟩
  rw [mem_triple, hp, hq] at hmem
  omega
include hok hdia hbigv hspade hreg hsemireg hts hnv hw1 hqq hcap in
private theorem sec6_estimate (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (Φ : Fin n → Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ) (bb : Fin n → Bool)
    (A : Fin n → Finset (Quot (faceSuccessor r).SameCycle ⊕ Bool))
    (rem : Fin n → Quot (faceSuccessor r).SameCycle ⊕ Bool)
    (s1v d1v : Fin n → ℚ) (mv : Fin n → Multiset ℕ)
    (hmv : ∀ v, Multiset.map (faceSize r)
      (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val = mv v)
    (hphi : ∀ v τ, Φ v τ =
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then w1 (bb v) (mv v) (faceSize r d)
          else 0))
      + (if τ = Sum.inr false then s1v v else 0)
      + (if τ = Sum.inr true then d1v v else 0)
      + (∑ t ∈ A v, if t = τ then qq (mv v) else 0)
      + (if τ = rem v then (cap (mv v) - ((A v).card : ℚ)) * qq (mv v) else 0))
    (hnn : ∀ v τ, 0 ≤ Φ v τ)
    (hcapA : ∀ v, ((A v).card : ℚ) ≤ cap (mv v))
    (hAsz : ∀ v, ∀ t ∈ A v, ∀ σ' : Quot (faceSuccessor r).SameCycle, t = Sum.inl σ' →
      Quot.lift (faceSize r) (faceSize_const r) σ' ≠ 5)
    (hremnot : ∀ v, ∀ σ' : Quot (faceSuccessor r).SameCycle, rem v = Sum.inl σ' →
      mv v = {3, 4, 4, 5})
    (hrem3445 : ∀ v, mv v = {3, 4, 4, 5} → ∃ e : G.Dart, e.fst = v ∧ faceSize r e = 5 ∧
      rem v = Sum.inl (Quot.mk (faceSuccessor r).SameCycle e))
    (hA3445 : ∀ v, mv v = {3, 4, 4, 5} → ∀ g p : G.Dart, g.fst = v → faceSize r g = 5 →
      faceSuccessor r p = g →
      (∃ e : G.Dart, (e.fst = g.snd ∨ e.fst = p.fst) ∧ 14 ≤ faceSize r e ∧
        faceSize r e ≤ 19) → A v = ∅)
    (σ : Quot (faceSuccessor r).SameCycle) (d : G.Dart)
    (hd : Quot.mk (faceSuccessor r).SameCycle d = σ) (h5 : faceSize r d = 5)
    (hne : (∑ᶠ v, Φ v (Sum.inl σ)) ≠ 0) :
    (0.002 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * Φ v (Sum.inl σ) := by
  classical
  have hk : Quot.lift (faceSize r) (faceSize_const r) σ = 5 := by rw [← hd]; exact h5
  have hA : ∀ v : Fin n, ∀ t ∈ A v, t ≠ Sum.inl σ := fun v t ht =>
    legal_target_ne r σ 5 hk t (fun σ' hts' => hAsz v t ht σ' hts')
  refine sec6_count r hrot hf hpos hdeg3 σ d hd h5 (fun v => Φ v (Sum.inl σ))
    (fun v => hnn v _) ?_ ?_ hne
  ·
    intro v hv
    refine spec_zero r v (Φ v) (A v) (rem v) (w1 (bb v) (mv v)) (s1v v) (d1v v)
      (qq (mv v)) (cap (mv v)) (hphi v) σ (hA v) ?_ ?_
    · intro hrm
      obtain ⟨e, he, _, hreme⟩ := hrem3445 v (hremnot v σ hrm)
      rw [hrm] at hreme
      exact hv ⟨e, he, (Sum.inl.inj hreme).symm⟩
    · intro g hg hgσ
      exact absurd ⟨g, hg, hgσ⟩ hv
  ·
    intro v m hm hinc
    have hmm : mv v = m := (hmv v).symm.trans hm
    subst hmm
    obtain ⟨e0, he0, he0σ⟩ := hinc
    have h5e0 : faceSize r e0 = 5 := faceSize_of_quot r σ 5 hk e0 he0σ
    have h5mem : (5 : ℕ) ∈ mv v := pent_five_mem r e0 h5e0 (mv v) (by rw [he0]; exact hmv v)
    have hspec3445 : mv v = {3, 4, 4, 5} →
        (Φ v (Sum.inl σ) = 0 ∨ Φ v (Sum.inl σ) = 1) ∧ (A v = ∅ → Φ v (Sum.inl σ) = 1) :=
      fun h3445 => spec5_3445 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
        (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv)
        (w1 := w1) (qq := qq) (cap := cap) (hdia := hdia) (hbigv := hbigv) (hspade := hspade)
        (hreg := hreg) (hsemireg := hsemireg) (hts := hts) (hw1 := hw1) (hqq := hqq)
        (hcap := hcap) (r := r) (b := bb v) (v := v) (φ := Φ v) (A := A v) (rem := rem v)
        (s1v := s1v v) (d1v := d1v v) (m := mv v) (hphi := hphi v) (hm := hmv v)
        (hcapA := hcapA v) (hAsz := hAsz v) (σ := σ) (hk := hk) (hd := ⟨e0, he0, he0σ⟩)
        (h3445 := h3445) (hrem3445 := hrem3445 v h3445)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    ·
      intro h4m hnot
      exact spec5_zero (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
        (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv)
        (w1 := w1) (qq := qq) (cap := cap) (hdia := hdia) (hbigv := hbigv) (hspade := hspade)
        (hreg := hreg) (hsemireg := hsemireg) (hts := hts) (hnv := hnv) (hw1 := hw1) (r := r)
        (b := bb v) (v := v) (φ := Φ v) (A := A v) (rem := rem v) (s1v := s1v v)
        (d1v := d1v v) (m := mv v) (hphi := hphi v) (hm := hmv v) (hAsz := hAsz v)
        (hremnot := hremnot v) (σ := σ) (hk := hk) (hd := ⟨e0, he0, he0σ⟩) (h4m := h4m)
        (hnot := hnot)
    ·
      intro h
      exact spec5_45a (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
        (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv)
        (w1 := w1) (qq := qq) (cap := cap) (hdia := hdia) (hbigv := hbigv) (hspade := hspade)
        (hreg := hreg) (hnv := hnv) (hw1 := hw1) (hqq := hqq) (r := r) (b := bb v) (v := v)
        (φ := Φ v) (A := A v) (rem := rem v) (s1v := s1v v) (d1v := d1v v) (m := mv v)
        (hphi := hphi v) (hm := hmv v) (σ := σ) (hk := hk) (hd := ⟨e0, he0, he0σ⟩) (h := h)
    ·
      intro h
      exact spec5_4519 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
        (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv)
        (w1 := w1) (qq := qq) (cap := cap) (hdia := hdia) (hbigv := hbigv) (hspade := hspade)
        (hreg := hreg) (hsemireg := hsemireg) (hw1 := hw1) (hqq := hqq) (r := r) (b := bb v)
        (v := v) (φ := Φ v) (A := A v) (rem := rem v) (s1v := s1v v) (d1v := d1v v)
        (m := mv v) (hphi := hphi v) (hm := hmv v) (σ := σ) (hk := hk)
        (hd := ⟨e0, he0, he0σ⟩) (h := h)
    ·
      exact fun h3445 => (hspec3445 h3445).1
    ·
      intro h3445 hwit
      obtain ⟨g, e1, hgσ, hcase, h14, h19⟩ := hwit
      have h5g : faceSize r g = 5 := faceSize_of_quot r σ 5 hk g hgσ
      refine (hspec3445 h3445).2 ?_
      rcases hcase with ⟨hgv, hev⟩ | ⟨hgv, hev⟩
      · refine hA3445 v h3445 g ((r.symm g).symm) hgv h5g ?_ ⟨e1, Or.inl hev, h14, h19⟩
        show r ((r.symm g).symm).symm = g
        rw [SimpleGraph.Dart.symm_symm]
        exact r.apply_symm_apply g
      · refine hA3445 v h3445 (faceSuccessor r g) g ?_ ?_ rfl ⟨e1, Or.inr hev, h14, h19⟩
        · rw [faceSuccessor_fst_eq_snd r hrot g]; exact hgv
        · have hit := faceSize_iterate r g 1
          simpa using hit.trans h5g
    ·
      intro _ _ _ hn3445 hor
      have hcls : (∃ c, 3 ≤ c ∧ c ≤ 19 ∧ mv v = {4, 5, c}) ∨ mv v = {3, 3, 4, 5}
          ∨ (∃ a, 14 ≤ a ∧ a ≤ 19 ∧ mv v = {3, 5, a}) := by
        rcases hor with h4 | h35
        · rcases pent_vertex_classify r hf hpos hdeg3 v (mv v) (hmv v) h4 h5mem with
            h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact absurd h hn3445
        · exact Or.inr (Or.inr h35)
      exact spec5_half (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
        (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv)
        (w1 := w1) (qq := qq) (cap := cap) (hok := hok) (hdia := hdia) (hbigv := hbigv)
        (hspade := hspade) (hreg := hreg) (hsemireg := hsemireg) (hts := hts) (hnv := hnv)
        (hw1 := hw1) (hqq := hqq) (r := r) (b := bb v) (v := v) (φ := Φ v) (A := A v)
        (rem := rem v) (s1v := s1v v) (d1v := d1v v) (m := mv v) (hphi := hphi v)
        (hcapA := hcapA v) (σ := σ) (hk := hk) (hd := ⟨e0, he0, he0σ⟩) (hcls := hcls)
include hok hdia hbigv hspade hreg hsemireg hts hnv hw1 in
private theorem sec9_estimate (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (Φ : Fin n → Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ) (bb : Fin n → Bool)
    (A : Fin n → Finset (Quot (faceSuccessor r).SameCycle ⊕ Bool))
    (rem : Fin n → Quot (faceSuccessor r).SameCycle ⊕ Bool)
    (s1v d1v : Fin n → ℚ) (mv : Fin n → Multiset ℕ)
    (hmv : ∀ v, Multiset.map (faceSize r)
      (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val = mv v)
    (hphi : ∀ v τ, Φ v τ =
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then w1 (bb v) (mv v) (faceSize r d)
          else 0))
      + (if τ = Sum.inr false then s1v v else 0)
      + (if τ = Sum.inr true then d1v v else 0)
      + (∑ t ∈ A v, if t = τ then qq (mv v) else 0)
      + (if τ = rem v then (cap (mv v) - ((A v).card : ℚ)) * qq (mv v) else 0))
    (hb : ∀ v, bb v = true ↔ ∃ d : G.Dart, (d.fst = v ∨ d.snd = v) ∧
      faceSize r d = 11 ∧ faceSize r d.symm = 13 ∧
      ∀ w, (w = d.fst ∨ w = d.snd) → ∃ t : G.Dart, t.fst = w ∧ faceSize r t = 3 ∧
        faceSize r (faceSuccessor r t).symm = 11)
    (hAsz : ∀ v, ∀ t ∈ A v, ∀ σ' : Quot (faceSuccessor r).SameCycle, t = Sum.inl σ' →
      Quot.lift (faceSize r) (faceSize_const r) σ' = 11 ∨
        (14 ≤ Quot.lift (faceSize r) (faceSize_const r) σ' ∧
          Quot.lift (faceSize r) (faceSize_const r) σ' ≠ 19))
    (hremsz : ∀ v, ∀ σ' : Quot (faceSuccessor r).SameCycle, rem v = Sum.inl σ' →
      Quot.lift (faceSize r) (faceSize_const r) σ' = 5)
    (σ : Quot (faceSuccessor r).SameCycle) (d : G.Dart)
    (hd : Quot.mk (faceSuccessor r).SameCycle d = σ) (h13 : faceSize r d = 13) :
    (0.00003 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * Φ v (Sum.inl σ) := by
  classical
  have hk : Quot.lift (faceSize r) (faceSize_const r) σ = 13 := by rw [← hd]; exact h13
  refine sec9_count r hrot hf hpos hdeg3 Φ σ (fun v => bb v = true) hb d hd h13 ?_ ?_
  ·
    intro v m hm hinc
    have hmm : mv v = m := (hmv v).symm.trans hm
    subst hmm
    exact spec13 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
      (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (qq := qq)
      (cap := cap) (hok := hok) (hdia := hdia) (hbigv := hbigv) (hspade := hspade)
      (hreg := hreg) (hsemireg := hsemireg) (hts := hts) (hnv := hnv) (hw1 := hw1) (r := r)
      (b := bb v) (v := v) (B := bb v = true) (hb := Iff.rfl) (φ := Φ v) (A := A v)
      (rem := rem v) (s1v := s1v v) (d1v := d1v v) (m := mv v) (hphi := hphi v) (hm := hmv v)
      (hAsz := hAsz v) (hremsz := hremsz v) (σ := σ) (hk := hk) (hd := hinc)
  ·
    intro v hv
    exact spec13_absent (w1 := w1) (qq := qq) (cap := cap) (r := r) (b := bb v) (v := v)
      (φ := Φ v) (A := A v) (rem := rem v) (s1v := s1v v) (d1v := d1v v) (m := mv v)
      (hphi := hphi v) (hAsz := hAsz v) (hremsz := hremsz v) (σ := σ) (hk := hk) (hno := hv)
variable (r : Equiv.Perm G.Dart) (mv : Fin n → Multiset ℕ) (P : Fin n → Prop)
  (B A : Fin n → Finset (Quot (faceSuccessor r).SameCycle ⊕ Bool))
  (rem : Fin n → Quot (faceSuccessor r).SameCycle ⊕ Bool)
variable
  (hB : ∀ v, B v = (((Finset.univ.filter
      (fun d : G.Dart => d.fst = v ∧ (faceSize r d = 3 ∨ faceSize r d = 4))).biUnion
      (fun d => ({(faceSuccessor r d).symm,
        ((faceSuccessor r)^[faceSize r d - 2] d).symm} : Finset G.Dart))).filter
      (fun e => faceSize r e = 11 ∨ (14 ≤ faceSize r e ∧ faceSize r e ≠ 19))).image
      (fun e => (Sum.inl (Quot.mk (faceSuccessor r).SameCycle e) :
        Quot (faceSuccessor r).SameCycle ⊕ Bool)))
  (hA : ∀ v, A v = if ((B v).card : ℚ) ≤ cap (mv v) ∧ P v then B v else ∅)
  (hrm : ∀ v, rem v = if h : mv v = {3, 4, 4, 5} ∧
      ∃ e : G.Dart, e.fst = v ∧ faceSize r e = 5
    then Sum.inl (Quot.mk (faceSuccessor r).SameCycle h.2.choose) else Sum.inr false)
include hA in
private theorem glue_capA (hcapnn : ∀ v, 0 ≤ cap (mv v)) (v : Fin n) :
    ((A v).card : ℚ) ≤ cap (mv v) := by
  by_cases hc : ((B v).card : ℚ) ≤ cap (mv v) ∧ P v
  · rw [hA, if_pos hc]; exact hc.1
  · rw [hA, if_neg hc]; simpa using hcapnn v
include hA hB in
private theorem glue_Asz (v : Fin n) :
    ∀ t ∈ A v, ∀ σ' : Quot (faceSuccessor r).SameCycle, t = Sum.inl σ' →
      Quot.lift (faceSize r) (faceSize_const r) σ' = 11 ∨
        (14 ≤ Quot.lift (faceSize r) (faceSize_const r) σ' ∧
          Quot.lift (faceSize r) (faceSize_const r) σ' ≠ 19) := by
  intro t ht σ' hts
  rw [hA] at ht
  split_ifs at ht with hc
  · rw [hB, Finset.mem_image] at ht
    obtain ⟨e, he, hee⟩ := ht
    rw [Finset.mem_filter] at he
    have hq : Quot.mk (faceSuccessor r).SameCycle e = σ' := by
      rw [hts] at hee; exact Sum.inl.inj hee
    have hsz : faceSize r e = Quot.lift (faceSize r) (faceSize_const r) σ' :=
      faceSize_of_quot r σ' _ rfl e hq
    rw [hsz] at he
    exact he.2
  · exact absurd ht (Finset.notMem_empty t)
include hA hB in
private theorem glue_Asymb (v : Fin n) (b : Bool) :
    (Sum.inr b : Quot (faceSuccessor r).SameCycle ⊕ Bool) ∉ A v := by
  intro ht
  rw [hA] at ht
  split_ifs at ht with hc
  · rw [hB, Finset.mem_image] at ht
    obtain ⟨e, -, hee⟩ := ht
    exact absurd hee (by simp)
  · exact absurd ht (Finset.notMem_empty _)
include hA in
private theorem glue_A3445
    (hP3445 : ∀ v, mv v = {3, 4, 4, 5} →
      (∃ g p : G.Dart, g.fst = v ∧ faceSize r g = 5 ∧ faceSuccessor r p = g ∧
        ∃ e : G.Dart, (e.fst = g.snd ∨ e.fst = p.fst) ∧ 14 ≤ faceSize r e ∧
          faceSize r e ≤ 19) → ¬ P v)
    (v : Fin n) : mv v = {3, 4, 4, 5} → ∀ g p : G.Dart, g.fst = v → faceSize r g = 5 →
      faceSuccessor r p = g →
      (∃ e : G.Dart, (e.fst = g.snd ∨ e.fst = p.fst) ∧ 14 ≤ faceSize r e ∧
        faceSize r e ≤ 19) → A v = ∅ := by
  intro h3445 g p hg h5 hpg he
  rw [hA, if_neg]
  rintro ⟨-, hp⟩
  exact hP3445 v h3445 ⟨g, p, hg, h5, hpg, he⟩ hp
include hA hB in
private theorem glue_mem (v : Fin n) (d : G.Dart) (hd : d.fst = v)
    (h34 : faceSize r d = 3 ∨ faceSize r d = 4)
    (hc : ((B v).card : ℚ) ≤ cap (mv v)) (hp : P v)
    (htg : faceSize r ((faceSuccessor r d).symm) = 11 ∨
      (14 ≤ faceSize r ((faceSuccessor r d).symm) ∧
        faceSize r ((faceSuccessor r d).symm) ≠ 19)) :
    (Sum.inl (Quot.mk (faceSuccessor r).SameCycle ((faceSuccessor r d).symm)) :
      Quot (faceSuccessor r).SameCycle ⊕ Bool) ∈ A v := by
  rw [hA, if_pos ⟨hc, hp⟩, hB, Finset.mem_image]
  refine ⟨(faceSuccessor r d).symm, ?_, rfl⟩
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_biUnion.2 ⟨d, ?_, ?_⟩, htg⟩
  · rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ d, hd, h34⟩
  · exact Finset.mem_insert_self _ _
include hB in
private theorem glue_card_le (v : Fin n) :
    (B v).card ≤ 2 * (Finset.univ.filter
      (fun d : G.Dart => d.fst = v ∧ (faceSize r d = 3 ∨ faceSize r d = 4))).card := by
  rw [hB]
  refine le_trans (Finset.card_image_le) (le_trans (Finset.card_filter_le _ _) ?_)
  refine le_trans (Finset.card_biUnion_le) ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => 2) fun d _ =>
    le_trans (Finset.card_insert_le _ _) (by simp)) ?_
  rw [Finset.sum_const, smul_eq_mul, mul_comm]
include hB in
private theorem glue_card_one (v : Fin n) (d : G.Dart) (hd : d.fst = v)
    (h3 : faceSize r d = 3)
    (huniq : ∀ e : G.Dart, e.fst = v → (faceSize r e = 3 ∨ faceSize r e = 4) → e = d) :
    (B v).card ≤ 1 := by
  have hsub : B v ⊆ {(Sum.inl (Quot.mk (faceSuccessor r).SameCycle
      ((faceSuccessor r d).symm)) : Quot (faceSuccessor r).SameCycle ⊕ Bool)} := by
    intro t ht
    rw [hB, Finset.mem_image] at ht
    obtain ⟨e, he, hee⟩ := ht
    rw [Finset.mem_filter, Finset.mem_biUnion] at he
    obtain ⟨⟨x, hx, hex⟩, -⟩ := he
    rw [Finset.mem_filter] at hx
    have hxd : x = d := huniq x hx.2.1 hx.2.2
    subst hxd
    have h1 : faceSize r x - 2 = 1 := by omega
    rw [h1, Function.iterate_one] at hex
    simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at hex
    rw [← hee, hex]
    exact Finset.mem_singleton_self _
  exact le_trans (Finset.card_le_card hsub) (by simp)
include hrm in
private theorem glue_remnot (v : Fin n) :
    ∀ σ' : Quot (faceSuccessor r).SameCycle, rem v = Sum.inl σ' → mv v = {3, 4, 4, 5} := by
  intro σ' h
  by_cases hc : mv v = {3, 4, 4, 5} ∧ ∃ e : G.Dart, e.fst = v ∧ faceSize r e = 5
  · exact hc.1
  · rw [hrm, dif_neg hc] at h
    exact absurd h (by simp)
include hrm in
private theorem glue_remdia (v : Fin n) :
    rem v ≠ (Sum.inr true : Quot (faceSuccessor r).SameCycle ⊕ Bool) := by
  by_cases hc : mv v = {3, 4, 4, 5} ∧ ∃ e : G.Dart, e.fst = v ∧ faceSize r e = 5
  · rw [hrm, dif_pos hc]; simp
  · rw [hrm, dif_neg hc]; simp
include hrm in
private theorem glue_remsz (v : Fin n) :
    ∀ σ' : Quot (faceSuccessor r).SameCycle, rem v = Sum.inl σ' →
      Quot.lift (faceSize r) (faceSize_const r) σ' = 5 := by
  intro σ' h
  by_cases hc : mv v = {3, 4, 4, 5} ∧ ∃ e : G.Dart, e.fst = v ∧ faceSize r e = 5
  · rw [hrm, dif_pos hc] at h
    have hq := Sum.inl.inj h
    rw [← hq]
    exact hc.2.choose_spec.2
  · rw [hrm, dif_neg hc] at h
    exact absurd h (by simp)
include hrm in
private theorem glue_rem3445
    (hmv : ∀ v, Multiset.map (faceSize r)
      (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val = mv v)
    (v : Fin n) : mv v = {3, 4, 4, 5} → ∃ e : G.Dart, e.fst = v ∧ faceSize r e = 5 ∧
      rem v = Sum.inl (Quot.mk (faceSuccessor r).SameCycle e) := by
  intro h3445
  have h5 : (5 : ℕ) ∈ mv v := by rw [h3445]; simp
  rw [← hmv v, Multiset.mem_map] at h5
  obtain ⟨e0, he0, hsz⟩ := h5
  simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and] at he0
  have hc : mv v = {3, 4, 4, 5} ∧ ∃ e : G.Dart, e.fst = v ∧ faceSize r e = 5 :=
    ⟨h3445, ⟨e0, he0, hsz⟩⟩
  refine ⟨hc.2.choose, hc.2.choose_spec.1, hc.2.choose_spec.2, ?_⟩
  rw [hrm, dif_pos hc]
private theorem glue_P_of_ne (v : Fin n) (h : mv v ≠ ({3, 4, 4, 5} : Multiset ℕ)) :
    (mv v = {3, 4, 4, 5} → ¬ ∃ g p : G.Dart, g.fst = v ∧ faceSize r g = 5 ∧
      faceSuccessor r p = g ∧ ∃ e : G.Dart, (e.fst = g.snd ∨ e.fst = p.fst) ∧
        14 ≤ faceSize r e ∧ faceSize r e ≤ 19) := fun hx => absurd hx h
private theorem glue_P_3445 (v : Fin n) (h3445 : mv v = {3, 4, 4, 5})
    (hex : ∃ g p : G.Dart, g.fst = v ∧ faceSize r g = 5 ∧ faceSuccessor r p = g ∧
      ∃ e : G.Dart, (e.fst = g.snd ∨ e.fst = p.fst) ∧ 14 ≤ faceSize r e ∧
        faceSize r e ≤ 19) :
    ¬ (mv v = {3, 4, 4, 5} → ¬ ∃ g p : G.Dart, g.fst = v ∧ faceSize r g = 5 ∧
      faceSuccessor r p = g ∧ ∃ e : G.Dart, (e.fst = g.snd ∨ e.fst = p.fst) ∧
        14 ≤ faceSize r e ∧ faceSize r e ≤ 19) := fun hp => hp h3445 hex
include hdia hbigv hspade hreg hsemireg hts hqq hcap hA hB in
private theorem apex_clause
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (Φ : Fin n → Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (wv : Fin n → G.Dart → ℚ) (s1v d1v : Fin n → ℚ)
    (hphi : ∀ v τ, Φ v τ =
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then wv v d else 0))
      + (if τ = Sum.inr false then s1v v else 0)
      + (if τ = Sum.inr true then d1v v else 0)
      + (∑ t ∈ A v, if t = τ then qq (mv v) else 0)
      + (if τ = rem v then (cap (mv v) - (((A v).card : ℚ))) * qq (mv v) else 0))
    (hmv : ∀ v, Multiset.map (faceSize r)
      (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val = mv v)
    (hPne : ∀ v, mv v ≠ ({3, 4, 4, 5} : Multiset ℕ) → P v)
    (hremsz : ∀ v, ∀ σ' : Quot (faceSuccessor r).SameCycle, rem v = Sum.inl σ' →
      Quot.lift (faceSize r) (faceSize_const r) σ' = 5)
    (σ : Quot (faceSuccessor r).SameCycle) (N : ℕ) (hN14 : 14 ≤ N) (hN19 : N ≠ 19)
    (hσN : Quot.lift (faceSize r) (faceSize_const r) σ = N)
    (e : G.Dart) (he : Quot.mk (faceSuccessor r).SameCycle e = σ)
    (he3 : faceSize r e.symm = 3)
    (hea : ∃ d : G.Dart, d.fst = e.fst ∧ 7 ≤ faceSize r d ∧ faceSize r d ≤ 10)
    (heb : ∃ d : G.Dart, d.fst = e.snd ∧ 7 ≤ faceSize r d ∧ faceSize r d ≤ 10)
    (u : Fin n) (hu : (faceSuccessor r e.symm).snd = u) :
    (23 : ℚ) / 1000 ≤ (curvature r u - 2 / 209) * Φ u (Sum.inl σ) := by
  classical
  obtain ⟨da, hda, ha7, ha10⟩ := hea
  obtain ⟨db, hdb, hb7, hb10⟩ := heb
  have heN : faceSize r e = N := faceSize_of_quot r σ N hσN e he
  have hvN : ((N : ℚ))⁻¹ ≤ 1 / 14 := inv_le_bound 14 N (1 / 14) (by norm_num) hN14 (by norm_num)
  have hva : ((faceSize r da : ℚ))⁻¹ ≤ 1 / 7 :=
    inv_le_bound 7 (faceSize r da) (1 / 7) (by norm_num) ha7 (by norm_num)
  have hvb : ((faceSize r db : ℚ))⁻¹ ≤ 1 / 7 :=
    inv_le_bound 7 (faceSize r db) (1 / 7) (by norm_num) hb7 (by norm_num)
  have e3q : (((3 : ℕ)) : ℚ)⁻¹ = 1 / 3 := by norm_num
  have hre3 : faceSize r (r e) = 3 := by rw [faceSize_rotation_eq_symm r e]; exact he3
  obtain ⟨hdeg1, hsa⟩ := apex_deg3 r hrot hf hk e da hda N 3 (faceSize r da) heN hre3 rfl
    (by omega) (by omega) (by omega) (by rw [e3q]; linarith)
  have hsymmfst : (e.symm).fst = e.snd := rfl
  have hrse : faceSize r (r e.symm) = N := by
    rw [faceSize_rotation_eq_symm r e.symm, SimpleGraph.Dart.symm_symm]
    exact heN
  obtain ⟨hdeg2, hsb⟩ := apex_deg3 r hrot hf hk e.symm db (by rw [hsymmfst]; exact hdb)
    3 N (faceSize r db) he3 hrse rfl (by omega) (by omega) (by omega) (by rw [e3q]; linarith)
  obtain ⟨d, hdeq⟩ : ∃ d : G.Dart, d = faceSuccessor r (faceSuccessor r e.symm) := ⟨_, rfl⟩
  have hdfst : d.fst = u := by
    rw [hdeq, faceSuccessor_fst_eq_snd r hrot (faceSuccessor r e.symm), hu]
  have hd3 : faceSize r d = 3 := by
    rw [hdeq]
    exact (faceSize_iterate r e.symm 2).trans he3
  have hclose : faceSuccessor r d = e.symm := by
    have h := dσ_returns_after_faceSize r e.symm
    rw [he3] at h
    rw [hdeq]
    exact h
  have hdsymm : d.symm = r (r e.symm) := by
    have hrd : r d.symm = e.symm := hclose
    have h3it : r (r (r e.symm)) = e.symm := by
      have h := rotation_iterate_deg r hrot e.symm
      rw [hdeg2] at h
      exact h
    exact r.injective (by rw [hrd, h3it])
  have hpsymm : faceSize r ((faceSuccessor r e.symm).symm) = faceSize r da := by
    have h : faceSuccessor r e.symm = r e := by
      show r (e.symm).symm = r e
      rw [SimpleGraph.Dart.symm_symm]
    rw [h, ← faceSize_rotation_eq_symm r (r e)]
    exact hsa
  have hdsz : faceSize r d.symm = faceSize r db := by rw [hdsymm]; exact hsb
  have hstep : faceSuccessor r (faceSuccessor r e.symm) = d := hdeq.symm
  have hcc := corner_cases r hrot (faceSuccessor r e.symm) d hstep
    (by rw [hdfst]; exact hdeg3 u) (by rw [hdfst]; exact deg_le_five r u hf (hk u))
  rw [hdfst, hd3, hdsz, hpsymm, hmv u] at hcc
  have hmvu : mv u = ({3, faceSize r db, faceSize r da} : Multiset ℕ) := by
    rcases hcc with h | ⟨z, h⟩ | ⟨z, w, h⟩
    · exact h
    · exfalso
      have hz3 : 3 ≤ z := three_le_of_mem r u (mv u) (hmv u) hf z (by rw [h]; simp)
      have hKq := curv_quad r u 3 (faceSize r db) z (faceSize r da) (by rw [hmv u]; exact h)
      have := apex_no_quad (curvature r u) (faceSize r db) z (faceSize r da) hb7 hz3 ha7 hKq
      linarith [hk u]
    · exfalso
      have hz3 : 3 ≤ z := three_le_of_mem r u (mv u) (hmv u) hf z (by rw [h]; simp)
      have hw3 : 3 ≤ w := three_le_of_mem r u (mv u) (hmv u) hf w (by rw [h]; simp)
      have hKq := curv_quint r u 3 (faceSize r db) z w (faceSize r da) (by rw [hmv u]; exact h)
      have := apex_no_quint (curvature r u) (faceSize r db) z w (faceSize r da) hb7 hz3 hw3 ha7
        hKq
      linarith [hk u]
  have hqqu : qq (mv u) ≠ 0 := by
    rw [hmvu]
    rcases le_total (faceSize r db) (faceSize r da) with hle | hle
    · exact apex_qq_pos (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
        (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (qq := qq) (hdia := hdia)
        (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hsemireg := hsemireg) (hts := hts)
        (hqq := hqq) (x := faceSize r db) (y := faceSize r da) (hx7 := hb7) (hxy := hle)
        (hy10 := ha10)
    · rw [mset_swap3b 3 (faceSize r db) (faceSize r da)]
      exact apex_qq_pos (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
        (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (qq := qq) (hdia := hdia)
        (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hsemireg := hsemireg) (hts := hts)
        (hqq := hqq) (x := faceSize r da) (y := faceSize r db) (hx7 := ha7) (hxy := hle)
        (hy10 := hb10)
  have hcapu : cap (mv u) = 1 := by
    rw [hmvu]
    rcases le_total (faceSize r db) (faceSize r da) with hle | hle
    · exact apex_cap_one (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
        (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (cap := cap) (hdia := hdia)
        (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hsemireg := hsemireg) (hts := hts)
        (hcap := hcap) (x := faceSize r db) (y := faceSize r da) (hx7 := hb7) (hxy := hle)
        (hy10 := ha10)
    · rw [mset_swap3b 3 (faceSize r db) (faceSize r da)]
      exact apex_cap_one (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
        (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (cap := cap) (hdia := hdia)
        (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hsemireg := hsemireg) (hts := hts)
        (hcap := hcap) (x := faceSize r da) (y := faceSize r db) (hx7 := ha7) (hxy := hle)
        (hy10 := hb10)
  have hsmall : ∀ z : G.Dart, z.fst = u → (faceSize r z = 3 ∨ faceSize r z = 4) → z = d := by
    intro z hz h34
    rcases h34 with h3 | h4
    · have hcnt : Multiset.count 3 (mv u) = 1 := by
        have hb : ¬ (3 = faceSize r db) := by omega
        have ha : ¬ (3 = faceSize r da) := by omega
        rw [hmvu, count_triple]
        simp [hb, ha]
      exact dart_unique_of_count_one r u (mv u) (hmv u) 3 hcnt z d hz hdfst h3 hd3
    · exfalso
      have hmem : (4 : ℕ) ∈ mv u := by
        rw [← hmv u]
        exact Multiset.mem_map.2 ⟨z, by simp [hz], h4⟩
      rw [hmvu, mem_triple] at hmem
      omega
  have hcardB : ((B u).card : ℚ) ≤ cap (mv u) := by
    have h1 : (B u).card ≤ 1 :=
      glue_card_one (r := r) (B := B) (hB := hB) (v := u) (d := d) (hd := hdfst) (h3 := hd3)
        (huniq := hsmall)
    rw [hcapu]
    exact_mod_cast h1
  have hPu : P u := by
    refine hPne u ?_
    rw [hmvu]
    exact triple_ne_quad 3 (faceSize r db) (faceSize r da) 3 4 4 5
  have hFd : (faceSuccessor r d).symm = e := by rw [hclose, SimpleGraph.Dart.symm_symm]
  have hmemA : (Sum.inl σ : Quot (faceSuccessor r).SameCycle ⊕ Bool) ∈ A u := by
    have h := glue_mem (cap := cap) (mv := mv) (P := P) (r := r) (B := B) (A := A) (hA := hA)
      (hB := hB) (v := u) (d := d) (hd := hdfst) (h34 := Or.inl hd3) (hc := hcardB) (hp := hPu)
      (htg := by rw [hFd, heN]; exact Or.inr ⟨hN14, hN19⟩)
    rw [hFd, he] at h
    exact h
  have hremne : rem u ≠ (Sum.inl σ : Quot (faceSuccessor r).SameCycle ⊕ Bool) := by
    intro hcon
    have := hremsz u σ hcon
    rw [hσN] at this
    omega
  have hval : Φ u (Sum.inl σ) = qq (mv u) := by
    have c1 : (Sum.inl σ : Quot (faceSuccessor r).SameCycle ⊕ Bool) ≠ Sum.inr false := by simp
    have c2 : (Sum.inl σ : Quot (faceSuccessor r).SameCycle ⊕ Bool) ≠ Sum.inr true := by simp
    have c3 : (Sum.inl σ : Quot (faceSuccessor r).SameCycle ⊕ Bool) ≠ rem u :=
      fun h => hremne h.symm
    have c0 : (∑ z ∈ Finset.univ.filter (fun z : G.Dart => z.fst = u),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle z) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = Sum.inl σ then wv u z else 0)) = 0 := by
      refine Finset.sum_eq_zero fun z hz => if_neg ?_
      intro hh
      have hq : Quot.mk (faceSuccessor r).SameCycle z = σ := by simpa using hh
      have hszz : faceSize r z = N := faceSize_of_quot r σ N hσN z hq
      have hzu : z.fst = u := (Finset.mem_filter.1 hz).2
      have hmem : faceSize r z ∈ mv u := by
        rw [← hmv u]
        exact Multiset.mem_map.2 ⟨z, by simp [hzu], rfl⟩
      rw [hmvu, mem_triple, hszz] at hmem
      omega
    have c4 : (∑ t ∈ A u, if t = (Sum.inl σ : Quot (faceSuccessor r).SameCycle ⊕ Bool)
        then qq (mv u) else 0) = if (Sum.inl σ : Quot (faceSuccessor r).SameCycle ⊕ Bool) ∈ A u
          then qq (mv u) else 0 :=
      Finset.sum_ite_eq' (A u) (Sum.inl σ : Quot (faceSuccessor r).SameCycle ⊕ Bool)
        (fun _ => qq (mv u))
    rw [hphi, if_neg c1, if_neg c2, if_neg c3, c0, c4, if_pos hmemA]
    ring
  have hKu : curvature r u = 1 - ((mv u).card : ℚ) / 2
      + ((mv u).map (fun j : ℕ => ((j : ℚ))⁻¹)).sum :=
    curvature_vector r u (mv u) (hmv u)
  rcases qq_curv_bound (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
    (isSemiReg := isSemiReg) (isTS := isTS) (qq := qq) (hts := hts) (hqq := hqq) (m := mv u)
    (K := curvature r u) (hK := hKu) (hpos := hk u) with h0 | hbd
  · exact absurd h0 hqqu
  · rw [hval]
    exact hbd
include hok hdia hbigv hspade hreg hsemireg hts hnv hw1 hd1 hqq hcap hs1 hB hA hrm in
private theorem main_core
    (hG : IsPCC G) (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (heuler : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (Φ : Fin n → Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ) (bb : Fin n → Bool)
    (hmv : ∀ v, Multiset.map (faceSize r)
      (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val = mv v)
    (hphi : ∀ v τ, Φ v τ =
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
        (if (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d) :
            Quot (faceSuccessor r).SameCycle ⊕ Bool) = τ then w1 (bb v) (mv v) (faceSize r d)
          else 0))
      + (if τ = Sum.inr false then s1 (bb v) (mv v) else 0)
      + (if τ = Sum.inr true then d1 (mv v) else 0)
      + (∑ t ∈ A v, if t = τ then qq (mv v) else 0)
      + (if τ = rem v then (cap (mv v) - ((A v).card : ℚ)) * qq (mv v) else 0))
    (hb : ∀ v, bb v = true ↔ ∃ d : G.Dart, (d.fst = v ∨ d.snd = v) ∧
      faceSize r d = 11 ∧ faceSize r d.symm = 13 ∧
      ∀ w, (w = d.fst ∨ w = d.snd) → ∃ t : G.Dart, t.fst = w ∧ faceSize r t = 3 ∧
        faceSize r (faceSuccessor r t).symm = 11)
    (hPne : ∀ v, mv v ≠ ({3, 4, 4, 5} : Multiset ℕ) → P v)
    (hP3445 : ∀ v, mv v = {3, 4, 4, 5} →
      (∃ g p : G.Dart, g.fst = v ∧ faceSize r g = 5 ∧ faceSuccessor r p = g ∧
        ∃ e : G.Dart, (e.fst = g.snd ∨ e.fst = p.fst) ∧ 14 ≤ faceSize r e ∧
          faceSize r e ≤ 19) → ¬ P v)
    (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
    (∀ v σ, 0 ≤ Φ v σ) ∧
    (∀ v σ, Quot.lift (faceSize r) (faceSize_const r) σ ∈
        ({3, 4, 6, 8, 9, 10, 12} : Finset ℕ) → Φ v (Sum.inl σ) = 0) ∧
    (∀ v, ∑ᶠ σ, Φ v σ = 1) ∧
    (∀ σ, (∑ᶠ v, Φ v (Sum.inl σ)) ≠ 0 →
      (Quot.lift (faceSize r) (faceSize_const r) σ = 5 →
        (0.002 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * Φ v (Sum.inl σ)) ∧
      (Quot.lift (faceSize r) (faceSize_const r) σ = 7 →
        (0.0095 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * Φ v (Sum.inl σ)) ∧
      (Quot.lift (faceSize r) (faceSize_const r) σ = 11 →
        (0.0003 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * Φ v (Sum.inl σ)) ∧
      (Quot.lift (faceSize r) (faceSize_const r) σ = 13 →
        (0.00003 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * Φ v (Sum.inl σ)) ∧
      (14 ≤ Quot.lift (faceSize r) (faceSize_const r) σ →
        Quot.lift (faceSize r) (faceSize_const r) σ ≤ 39 →
        Quot.lift (faceSize r) (faceSize_const r) σ ≠ 19 →
        (0.0002 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * Φ v (Sum.inl σ)) ∧
      (Quot.lift (faceSize r) (faceSize_const r) σ = 19 →
        (0.0065 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * Φ v (Sum.inl σ)) ∧
      ((Quot.lift (faceSize r) (faceSize_const r) σ = 40 ∨
          Quot.lift (faceSize r) (faceSize_const r) σ = 41) →
        (0.011 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * Φ v (Sum.inl σ))) ∧
    ((∑ᶠ v, Φ v (Sum.inr false)) ≠ 0 →
      (0.0006 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * Φ v (Sum.inr false)) ∧
    ((∑ᶠ v, Φ v (Sum.inr true)) ≠ 0 →
      (-2 / 209 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * Φ v (Sum.inr true)) := by
  classical
  have hcapnn : ∀ v, 0 ≤ cap (mv v) := fun v => by rw [hcap]; split_ifs <;> norm_num
  have hcapv : ∀ v, cap (mv v) = 0 ∨ cap (mv v) = 1 ∨ cap (mv v) = 2 ∨ cap (mv v) = 3 :=
    fun v => by rw [hcap]; split_ifs <;> norm_num
  have hqqnn : ∀ v, 0 ≤ qq (mv v) := fun v =>
    qq_nonneg (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
      (isSemiReg := isSemiReg) (isTS := isTS) (qq := qq) (hqq := hqq) (m := mv v)
  have hs1nn : ∀ v, 0 ≤ s1 (bb v) (mv v) := fun v =>
    s1_nonneg_of (w1 := w1) (s1 := s1) (d1 := d1) (qq := qq) (cap := cap) (hs1 := hs1)
      (b := bb v) (m := mv v)
      (h := mass_le_all (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
        (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv)
        (w1 := w1) (d1 := d1) (qq := qq) (cap := cap) (hok := hok) (hdia := hdia)
        (hbigv := hbigv) (hspade := hspade) (hreg := hreg) (hsemireg := hsemireg) (hts := hts)
        (hnv := hnv) (hw1 := hw1) (hd1 := hd1) (hqq := hqq) (hcap := hcap) (b := bb v)
        (m := mv v))
  have hcapA : ∀ v, ((A v).card : ℚ) ≤ cap (mv v) := fun v =>
    glue_capA (cap := cap) (r := r) (mv := mv) (P := P) (B := B) (A := A) (hA := hA)
      (hcapnn := hcapnn) (v := v)
  have hAsz : ∀ v, ∀ t ∈ A v, ∀ σ' : Quot (faceSuccessor r).SameCycle, t = Sum.inl σ' →
      Quot.lift (faceSize r) (faceSize_const r) σ' = 11 ∨
        (14 ≤ Quot.lift (faceSize r) (faceSize_const r) σ' ∧
          Quot.lift (faceSize r) (faceSize_const r) σ' ≠ 19) := fun v =>
    glue_Asz (cap := cap) (r := r) (mv := mv) (P := P) (B := B) (A := A) (hB := hB) (hA := hA)
      (v := v)
  have hremsz : ∀ v, ∀ σ' : Quot (faceSuccessor r).SameCycle, rem v = Sum.inl σ' →
      Quot.lift (faceSize r) (faceSize_const r) σ' = 5 := fun v =>
    glue_remsz (r := r) (mv := mv) (rem := rem) (hrm := hrm) (v := v)
  have hremnot : ∀ v, ∀ σ' : Quot (faceSuccessor r).SameCycle, rem v = Sum.inl σ' →
      mv v = {3, 4, 4, 5} := fun v =>
    glue_remnot (r := r) (mv := mv) (rem := rem) (hrm := hrm) (v := v)
  have hK : ∀ v, curvature r v
      = 1 - ((mv v).card : ℚ) / 2 + ((mv v).map (fun j : ℕ => ((j : ℚ))⁻¹)).sum :=
    fun v => curvature_vector r v (mv v) (hmv v)
  have h41 : ∀ d : G.Dart, faceSize r d ≤ 41 := (h1 G hG r hrot heuler hf hpos).1
  have hm41 : ∀ v, ∀ x ∈ mv v, x ≤ 41 := by
    intro v x hx
    rw [← hmv v] at hx
    obtain ⟨d, -, rfl⟩ := Multiset.mem_map.1 hx
    exact h41 d
  have hm3 : ∀ v, ∀ x ∈ mv v, 3 ≤ x :=
    fun v x hx => mem_face_vector_ge_three r hf v (mv v) (hmv v) x hx
  have hQ : ∀ v, qq (mv v) = 0 ∨ (23 : ℚ) / 1000 ≤ (curvature r v - 2 / 209) * qq (mv v) :=
    fun v => qq_curv_bound (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
      (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (qq := qq) (hts := hts)
      (hqq := hqq) (m := mv v) (K := curvature r v) (hK := hK v) (hpos := hpos v)
  have hS : ∀ v, s1 (bb v) (mv v) = 0 ∨
      (6 : ℚ) / 10000 ≤ (curvature r v - 2 / 209) * s1 (bb v) (mv v) := by
    intro v
    refine s1_curv_bound (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
      (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1)
      (s1 := s1) (d1 := d1) (qq := qq) (cap := cap) (hok := hok) (hts := hts) (hbigv := hbigv)
      (hspade := hspade) (hreg := hreg) (hsemireg := hsemireg) (hnv := hnv) (hw1 := hw1)
      (hd1 := hd1) (hqq := hqq) (hcap := hcap) (hs1 := hs1) (b := bb v) (m := mv v)
      (K := curvature r v) (hK := hK v) (h3 := hm3 v) (h41 := hm41 v) (hclass := ?_)
    exact vector_classify (isDia := isDia) (isSpade := isSpade) (isReg := isReg)
      (isSemiReg := isSemiReg) (hdia := hdia) (hspade := hspade) (hreg := hreg)
      (hsemireg := hsemireg) (m := mv v) (K := curvature r v) (hK := hK v) (hpos := hpos v)
      (h3 := hm3 v) (h41 := hm41 v)
      (hc3 := by rw [face_vector_card r v (mv v) (hmv v)]; exact hdeg3 v)
  have hnn : ∀ v τ, 0 ≤ Φ v τ := fun v =>
    phi_nonneg r v (Φ v) (A v) (rem v) (fun d => w1 (bb v) (mv v) (faceSize r d))
      (s1 (bb v) (mv v)) (d1 (mv v)) (qq (mv v)) (cap (mv v)) (hphi v)
      (fun d => w1_nonneg (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
        (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv)
        (w1 := w1) (hw1 := hw1) (b := bb v) (m := mv v) (j := faceSize r d))
      (hs1nn v)
      (d1_nonneg (isDia := isDia) (d1 := d1) (hd1 := hd1) (m := mv v)) (hqqnn v) (hcapA v)
  have hremne : ∀ (σ : Quot (faceSuccessor r).SameCycle) (k : ℕ),
      Quot.lift (faceSize r) (faceSize_const r) σ = k → k ≠ 5 → ∀ v, rem v ≠ Sum.inl σ := by
    intro σ k hk hk5 v
    exact legal_target_ne r σ k hk (rem v) (fun σ' h => by rw [hremsz v σ' h]; omega)
  have habsent : ∀ (σ : Quot (faceSuccessor r).SameCycle) (k : ℕ),
      Quot.lift (faceSize r) (faceSize_const r) σ = k → k ≠ 5 → ∀ v,
      (¬ ∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
      Φ v (Sum.inl σ) = 0 ∨
        (0.023 : ℚ) ≤ (curvature r v - 2 / 209) * Φ v (Sum.inl σ) := by
    intro σ k hk hk5 v hv
    have hsplit := phi_absent r v (Φ v) (A v) (rem v)
      (fun d => w1 (bb v) (mv v) (faceSize r d)) (s1 (bb v) (mv v)) (d1 (mv v)) (qq (mv v))
      (cap (mv v)) (hphi v) σ (hremne σ k hk hk5 v) (fun d hd hq => hv ⟨d, hd, hq⟩)
    rcases hsplit with h | h
    · exact Or.inl h
    rcases hQ v with hq | hq
    · exact Or.inl (h.trans hq)
    refine Or.inr ?_
    rw [h, show (0.023 : ℚ) = 23 / 1000 by norm_num]
    exact hq
  refine ⟨hnn, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro v σ hσ
    exact clause_b_tabled (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
      (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv)
      (w1 := w1) (qq := qq) (cap := cap) (hok := hok) (hreg := hreg) (hnv := hnv) (hw1 := hw1)
      (r := r) (b := bb v) (v := v) (φ := Φ v) (A := A v) (rem := rem v)
      (s1v := s1 (bb v) (mv v)) (d1v := d1 (mv v)) (m := mv v) (hphi := hphi v)
      (hAleg := fun t ht σ' hts' => by
        rcases hAsz v t ht σ' hts' with h | ⟨h1', h2'⟩ <;> omega)
      (hremleg := fun σ' hts' => Or.inl (hremsz v σ' hts')) (σ := σ) (hσ := hσ)
  ·
    intro v
    rw [phi_total r v (Φ v) (A v) (rem v) (fun d => w1 (bb v) (mv v) (faceSize r d))
        (s1 (bb v) (mv v)) (d1 (mv v)) (qq (mv v)) (cap (mv v)) (hphi v),
      slot_sum_eq r v (mv v) (w1 (bb v) (mv v)) (hmv v)]
    exact mass_all (w1 := w1) (s1 := s1) (d1 := d1) (qq := qq) (cap := cap) (hs1 := hs1)
      (b := bb v) (m := mv v)
  ·
    intro σ hne
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    ·
      intro hk
      obtain ⟨d, hd⟩ := Quot.exists_rep σ
      exact sec6_estimate (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
        (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv)
        (w1 := w1) (qq := qq) (cap := cap) (hok := hok) (hdia := hdia) (hbigv := hbigv)
        (hspade := hspade) (hreg := hreg) (hsemireg := hsemireg) (hts := hts) (hnv := hnv)
        (hw1 := hw1) (hqq := hqq) (hcap := hcap) (r := r) (hrot := hrot) (hf := hf)
        (hpos := hpos) (hdeg3 := hdeg3) (Φ := Φ) (bb := bb) (A := A) (rem := rem)
        (s1v := fun v => s1 (bb v) (mv v)) (d1v := fun v => d1 (mv v)) (mv := mv)
        (hmv := hmv) (hphi := hphi) (hnn := hnn) (hcapA := hcapA)
        (hAsz := fun v t ht σ' hts' => by
          rcases hAsz v t ht σ' hts' with h | ⟨h1', h2'⟩ <;> omega)
        (hremnot := hremnot)
        (hrem3445 := fun v => glue_rem3445 (r := r) (mv := mv) (rem := rem) (hrm := hrm)
          (hmv := hmv) (v := v))
        (hA3445 := fun v => glue_A3445 (cap := cap) (r := r) (mv := mv) (P := P) (B := B)
          (A := A) (hA := hA) (hP3445 := hP3445) (v := v))
        (σ := σ) (d := d) (hd := hd) (h5 := faceSize_of_quot r σ 5 hk d hd) (hne := hne)
    ·
      intro hk
      refine ((h1 G hG r hrot heuler hf hpos).2 Φ).2 σ hk hne (fun v hv => ?_) (fun v m hm hinc
        => ?_)
      · exact spec7_absent (w1 := w1) (qq := qq) (cap := cap) (r := r) (b := bb v) (v := v)
          (φ := Φ v) (A := A v) (rem := rem v) (s1v := s1 (bb v) (mv v)) (d1v := d1 (mv v))
          (m := mv v) (hphi := hphi v) (hAsz := hAsz v) (hremsz := hremsz v) (σ := σ)
          (hk := hk) (hno := hv)
      · have hmm : mv v = m := (hmv v).symm.trans hm
        subst hmm
        exact spec7 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
          (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (qq := qq)
          (cap := cap) (hok := hok) (hdia := hdia) (hbigv := hbigv) (hspade := hspade)
          (hreg := hreg) (hsemireg := hsemireg) (hts := hts) (hnv := hnv) (hw1 := hw1)
          (hqq := hqq) (r := r) (b := bb v) (v := v) (φ := Φ v) (A := A v) (rem := rem v)
          (s1v := s1 (bb v) (mv v)) (d1v := d1 (mv v)) (m := mv v) (hphi := hphi v)
          (hm := hmv v) (hAsz := hAsz v) (hremsz := hremsz v) (hcapA := hcapA v) (σ := σ)
          (hk := hk) (hd := hinc)
    ·
      intro hk
      refine h2 G hG r hrot heuler hf hpos Φ σ (fun v => bb v = true) hb hk hne
        (habsent σ 11 hk (by omega)) (fun v m hm hinc => ?_)
      have hmm : mv v = m := (hmv v).symm.trans hm
      subst hmm
      exact spec11 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
        (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (qq := qq)
        (cap := cap) (hok := hok) (hdia := hdia) (hbigv := hbigv) (hspade := hspade)
        (hreg := hreg) (hsemireg := hsemireg) (hts := hts) (hnv := hnv) (hw1 := hw1)
        (hqq := hqq) (r := r) (b := bb v) (v := v) (Bv := bb v = true) (hb := Iff.rfl)
        (φ := Φ v) (A := A v) (rem := rem v) (s1v := s1 (bb v) (mv v)) (d1v := d1 (mv v))
        (m := mv v) (hphi := hphi v) (hm := hmv v) (hcapA := hcapA v) (σ := σ) (hk := hk)
        (hd := hinc)
    ·
      intro hk
      obtain ⟨d, hd⟩ := Quot.exists_rep σ
      exact sec9_estimate (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
        (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv)
        (w1 := w1) (qq := qq) (cap := cap) (hok := hok) (hdia := hdia) (hbigv := hbigv)
        (hspade := hspade) (hreg := hreg) (hsemireg := hsemireg) (hts := hts) (hnv := hnv)
        (hw1 := hw1) (r := r) (hrot := hrot) (hf := hf) (hpos := hpos) (hdeg3 := hdeg3)
        (Φ := Φ) (bb := bb) (A := A) (rem := rem) (s1v := fun v => s1 (bb v) (mv v))
        (d1v := fun v => d1 (mv v)) (mv := mv) (hmv := hmv) (hphi := hphi) (hb := hb)
        (hAsz := hAsz) (hremsz := hremsz) (σ := σ) (d := d) (hd := hd)
        (h13 := faceSize_of_quot r σ 13 hk d hd)
    ·
      intro hk14 hk39 hk19
      refine h4 G hG r hrot heuler hf hpos Φ σ (Quot.lift (faceSize r) (faceSize_const r) σ)
        hk14 hk39 hk19 rfl hne (habsent σ _ rfl (by omega)) (fun e he he3 hea heb => ?_)
        (fun v m hm hinc => ?_)
      · rw [show (0.023 : ℚ) = 23 / 1000 by norm_num]
        exact apex_clause (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
          (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (qq := qq) (cap := cap)
          (hdia := hdia) (hbigv := hbigv) (hspade := hspade) (hreg := hreg)
          (hsemireg := hsemireg) (hts := hts) (hqq := hqq) (hcap := hcap) (r := r) (mv := mv)
          (P := P) (B := B) (A := A) (rem := rem) (hB := hB) (hA := hA) (hrot := hrot)
          (hf := hf) (hk := hpos) (hdeg3 := hdeg3) (Φ := Φ)
          (wv := fun v d => w1 (bb v) (mv v) (faceSize r d))
          (s1v := fun v => s1 (bb v) (mv v)) (d1v := fun v => d1 (mv v)) (hphi := hphi)
          (hmv := hmv) (hPne := hPne) (hremsz := hremsz) (σ := σ)
          (N := Quot.lift (faceSize r) (faceSize_const r) σ) (hN14 := hk14) (hN19 := hk19)
          (hσN := rfl) (e := e) (he := he) (he3 := he3) (hea := hea) (heb := heb)
          (u := (faceSuccessor r e.symm).snd) (hu := rfl)
      · have hmm : mv v = m := (hmv v).symm.trans hm
        subst hmm
        exact spec1439 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV)
          (isReg := isReg) (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv)
          (w1 := w1) (qq := qq) (cap := cap) (hok := hok) (hdia := hdia) (hbigv := hbigv)
          (hspade := hspade) (hreg := hreg) (hsemireg := hsemireg) (hts := hts) (hnv := hnv)
          (hw1 := hw1) (hqq := hqq) (r := r) (b := bb v) (v := v)
          (N := Quot.lift (faceSize r) (faceSize_const r) σ) (hN1 := hk14) (hN2 := hk39)
          (hN3 := hk19) (φ := Φ v) (A := A v) (rem := rem v) (s1v := s1 (bb v) (mv v))
          (d1v := d1 (mv v)) (m := mv v) (hphi := hphi v) (hm := hmv v) (hcapA := hcapA v)
          (σ := σ) (hk := rfl) (hd := hinc)
    ·
      intro hk
      refine (h3 G hG r hrot heuler hf hpos Φ).1 σ hk hne (fun v m hm hinc => ?_)
        (fun v hv => ?_)
      · have hmm : mv v = m := (hmv v).symm.trans hm
        subst hmm
        exact spec19 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
          (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (qq := qq)
          (cap := cap) (hok := hok) (hdia := hdia) (hbigv := hbigv) (hspade := hspade)
          (hreg := hreg) (hsemireg := hsemireg) (hts := hts) (hnv := hnv) (hw1 := hw1)
          (r := r) (b := bb v) (v := v) (φ := Φ v) (A := A v) (rem := rem v)
          (s1v := s1 (bb v) (mv v)) (d1v := d1 (mv v)) (m := mv v) (hphi := hphi v)
          (hm := hmv v) (hAsz := hAsz v) (hremsz := hremsz v) (σ := σ) (hk := hk) (hd := hinc)
      · exact spec19_absent (w1 := w1) (qq := qq) (cap := cap) (r := r) (b := bb v) (v := v)
          (φ := Φ v) (A := A v) (rem := rem v) (s1v := s1 (bb v) (mv v)) (d1v := d1 (mv v))
          (m := mv v) (hphi := hphi v) (hAsz := hAsz v) (hremsz := hremsz v) (σ := σ)
          (hk := hk) (hno := hv)
    ·
      intro hk
      refine (h3 G hG r hrot heuler hf hpos Φ).2 σ
        (Quot.lift (faceSize r) (faceSize_const r) σ) hk rfl hne
        (habsent σ _ rfl (by rcases hk with h | h <;> omega)) (fun v m hm hinc => ?_)
      have hmm : mv v = m := (hmv v).symm.trans hm
      subst hmm
      exact spec4041 (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
        (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (qq := qq)
        (cap := cap) (hok := hok) (hdia := hdia) (hbigv := hbigv) (hspade := hspade)
        (hreg := hreg) (hsemireg := hsemireg) (hts := hts) (hnv := hnv) (hw1 := hw1)
        (hqq := hqq) (r := r) (b := bb v) (v := v)
        (N := Quot.lift (faceSize r) (faceSize_const r) σ) (hN1 := hk) (φ := Φ v) (A := A v)
        (rem := rem v) (s1v := s1 (bb v) (mv v)) (d1v := d1 (mv v)) (m := mv v)
        (hphi := hphi v) (hm := hmv v) (hcapA := hcapA v) (σ := σ) (hk := rfl) (hd := hinc)
  ·
    intro hne
    exact sec14_estimate r Φ A rem (fun v d => w1 (bb v) (mv v) (faceSize r d))
      (fun v => s1 (bb v) (mv v)) (fun v => d1 (mv v)) (fun v => qq (mv v))
      (fun v => cap (mv v)) hphi hs1nn hqqnn hcapA hcapv hS hQ hne
  ·
    intro hne
    refine ((h1 G hG r hrot heuler hf hpos).2 Φ).1 (fun v m hm => ?_) hne
    have hmm : mv v = m := (hmv v).symm.trans hm
    subst hmm
    exact spec_dia r v (Φ v) (A v) (rem v) (fun d => w1 (bb v) (mv v) (faceSize r d))
      (s1 (bb v) (mv v)) (d1 (mv v)) (qq (mv v)) (cap (mv v)) (hphi v)
      (glue_Asymb (cap := cap) (r := r) (mv := mv) (P := P) (B := B) (A := A) (hB := hB)
        (hA := hA) v true)
      (glue_remdia (r := r) (mv := mv) (rem := rem) (hrm := hrm) v)
      isDia (mv v) (hdia (mv v)) (hd1 (mv v))
end Tables
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2.H1 := by
  intro h1 h2 h3 h4 n G hG r hrot heuler hf hpos
  classical
  obtain ⟨isDia, hdia⟩ : ∃ p : Multiset ℕ → Prop,
      ∀ m, p m ↔ (m = {5, 6, 7} ∨ m = {3, 3, 5, 7}) := ⟨_, fun m => Iff.rfl⟩
  obtain ⟨isBigV, hbigv⟩ : ∃ p : Multiset ℕ → Prop, ∀ m, p m ↔ ∃ N ∈ m, 42 ≤ N :=
    ⟨_, fun m => Iff.rfl⟩
  obtain ⟨isTS, hts⟩ : ∃ p : Multiset ℕ → Prop, ∀ m, p m ↔ ∀ x ∈ m, x = 3 ∨ x = 4 :=
    ⟨_, fun m => Iff.rfl⟩
  obtain ⟨isSpade, hspade⟩ : ∃ p : Multiset ℕ → Prop, ∀ m, p m ↔
    ((∃ a, 5 ≤ a ∧ a ≤ 10 ∧ m = {3, 3, a})
      ∨ (∃ a, 5 ≤ a ∧ a ≤ 10 ∧ m = {3, 5, a})
      ∨ (∃ a, 6 ≤ a ∧ a ≤ 10 ∧ a ≠ 7 ∧ m = {3, 6, a})
      ∨ (∃ a, 5 ≤ a ∧ a ≤ 10 ∧ m = {3, a, 12})
      ∨ (∃ a, 5 ≤ a ∧ a ≤ 10 ∧ m = {3, a, 13})
      ∨ (∃ a, (a = 3 ∨ a = 6 ∨ a = 7 ∨ a = 8) ∧ m = {3, a, 19})
      ∨ (∃ a, 6 ≤ a ∧ a ≤ 41 ∧ a ≠ 7 ∧ a ≠ 11 ∧ a ≠ 13 ∧ a ≠ 19 ∧ m = {4, 4, a})
      ∨ (∃ a, (a = 6 ∨ a = 8 ∨ a = 9 ∨ a = 10) ∧ m = {4, 6, a})
      ∨ (∃ a, 5 ≤ a ∧ a ≤ 9 ∧ m = {5, 5, a})
      ∨ m = {5, 6, 6}
      ∨ m = {3, 3, 3, 19}
      ∨ (∃ a, (a = 8 ∨ a = 9 ∨ a = 10) ∧ m = {3, 3, 4, a})
      ∨ (∃ a, (a = 5 ∨ a = 6) ∧ m = {3, 3, 5, a})) := ⟨_, fun m => Iff.rfl⟩
  obtain ⟨isReg, hreg⟩ : ∃ p : Multiset ℕ → Prop, ∀ m, p m ↔
    ((∃ a, 13 ≤ a ∧ a ≤ 41 ∧ a ≠ 19 ∧ m = {3, 3, a})
      ∨ m = {3, 5, 40} ∨ m = {3, 5, 41}
      ∨ (∃ a, 14 ≤ a ∧ a ≤ 41 ∧ a ≠ 19 ∧ m = {3, 6, a})
      ∨ (∃ a, 14 ≤ a ∧ a ≤ 41 ∧ a ≠ 19 ∧ m = {3, 7, a})
      ∨ (∃ a, 6 ≤ a ∧ a ≤ 12 ∧ a ≠ 11 ∧ m = {3, a, 11})
      ∨ (∃ a, 14 ≤ a ∧ a ≤ 23 ∧ a ≠ 19 ∧ m = {3, 8, a})
      ∨ (∃ a, 14 ≤ a ∧ a ≤ 17 ∧ m = {3, 9, a})
      ∨ m = {3, 10, 14}
      ∨ (∃ a, (a = 5 ∨ a = 7 ∨ a = 11 ∨ a = 13 ∨ a = 19) ∧ m = {4, 4, a})
      ∨ (∃ a, 8 ≤ a ∧ a ≤ 18 ∧ a ≠ 11 ∧ m = {4, 5, a})
      ∨ m = {4, 6, 7} ∨ m = {4, 6, 11} ∨ m = {4, 7, 8} ∨ m = {4, 7, 9}
      ∨ (∃ a, 13 ≤ a ∧ a ≤ 41 ∧ a ≠ 19 ∧ m = {3, 3, 3, a})
      ∨ m = {3, 3, 4, 11}) := ⟨_, fun m => Iff.rfl⟩
  obtain ⟨isSemiReg, hsemireg⟩ : ∃ p : Multiset ℕ → Prop, ∀ m, p m ↔
    (m = {3, 5, 11}
      ∨ (∃ a, 14 ≤ a ∧ a ≤ 39 ∧ m = {3, 5, a})
      ∨ m = {3, 11, 11} ∨ m = {3, 11, 13}
      ∨ m = {4, 5, 5} ∨ m = {4, 5, 7} ∨ m = {4, 5, 11} ∨ m = {4, 5, 19}
      ∨ m = {4, 7, 7}) := ⟨_, fun m => Iff.rfl⟩
  obtain ⟨ok, hok⟩ : ∃ p : ℕ → Prop, ∀ j, p j ↔ (j = 5 ∨ j = 7 ∨ j = 11 ∨ 13 ≤ j) :=
    ⟨_, fun j => Iff.rfl⟩
  obtain ⟨nv, hnv⟩ : ∃ f : Multiset ℕ → ℕ, ∀ m, f m =
    if m = {3, 11, 12} then 11
    else if ∃ a, 8 ≤ a ∧ a ≤ 18 ∧ a ≠ 11 ∧ m = {4, 5, a} then 5
    else if m = {4, 7, 8} ∨ m = {4, 7, 9} then 7
    else m.sup := ⟨_, fun m => rfl⟩
  obtain ⟨w1, hw1⟩ : ∃ f : Bool → Multiset ℕ → ℕ → ℚ, ∀ b m j, f b m j =
    if isDia m ∨ isSpade m ∨ isBigV m then 0
    else if isReg m then (if j = nv m then 1 else 0)
    else if isSemiReg m then
      (if m = {3, 5, 11} then (if j = 11 then 1/2 else 0)
       else if ∃ a, 20 ≤ a ∧ a ≤ 39 ∧ m = {3, 5, a} then (if 13 ≤ j then 1/2 else 0)
       else if m = {3, 11, 13} then
         (if j = 11 then (if b then 3/7 else 1/7)
          else if j = 13 then (if b then 4/7 else 6/7) else 0)
       else if m = {4, 5, 19} then (if j = 5 then 3/4 else if j = 19 then 1/4 else 0)
       else (if ok j then 1/2 else 0))
    else if isTS m then 0
    else if m = {3, 3, 11} then (if j = 11 then 1/2 else 0)
    else if m = {3, 3, 3, 11} then (if j = 11 then 1/3 else 0)
    else if m = {3, 3, 4, 7} then (if j = 7 then 1/2 else 0)
    else if m = {3, 3, 4, 5} ∨ m = {4, 5, 6} then (if j = 5 then 1/2 else 0)
    else if m = {3, 7, 8} ∨ m = {3, 7, 9} then (if j = 7 then 1/2 else 0)
    else if m = {3, 4, 6} ∨ m = {3, 4, 8} ∨ m = {3, 4, 9} ∨ m = {3, 4, 10} ∨ m = {3, 4, 12}
      then 0
    else if ∃ a, m = {3, 4, a} then (if ok j then 1/2 else 0)
    else 0 := ⟨_, fun b m j => rfl⟩
  obtain ⟨d1, hd1⟩ : ∃ f : Multiset ℕ → ℚ, ∀ m, f m = if isDia m then 1 else 0 :=
    ⟨_, fun m => rfl⟩
  obtain ⟨qq, hqq⟩ : ∃ f : Multiset ℕ → ℚ, ∀ m, f m =
    if isDia m ∨ isSpade m ∨ isBigV m ∨ isReg m ∨ isSemiReg m then 0
    else if isTS m then 1/3
    else if m = {3, 3, 11} then 1/2
    else if m = {3, 3, 12} then 1
    else if m = {3, 4, 6} then 1/2
    else if m = {3, 4, 8} ∨ m = {3, 4, 9} ∨ m = {3, 4, 10} ∨ m = {3, 4, 12} then 1
    else if ∃ a, m = {3, 4, a} then 1/2
    else if m = {3, 6, 7} then 1
    else if m = {3, 7, 8} ∨ m = {3, 7, 9} then 1/2
    else if m = {3, 7, 7} ∨ m = {3, 7, 10} ∨ (∃ a b, 8 ≤ a ∧ a ≤ b ∧ b ≤ 10 ∧ m = {3, a, b})
      then 1
    else if m = {4, 5, 6} then 1/2
    else if m = {3, 3, 3, 11} then 1/3
    else if m = {3, 3, 3, 12} then 1/2
    else if ∃ a, 5 ≤ a ∧ a ≤ 10 ∧ m = {3, 3, 3, a} then 1
    else if m = {3, 3, 4, 5} ∨ m = {3, 3, 4, 6} then 1/2
    else if m = {3, 3, 4, 7} then 1/2
    else if m = {3, 4, 4, 5} then 1
    else if m = {3, 3, 3, 3, 5} then 1
    else 0 := ⟨_, fun m => rfl⟩
  obtain ⟨cap, hcap⟩ : ∃ f : Multiset ℕ → ℚ, ∀ m, f m =
    if isDia m ∨ isSpade m ∨ isBigV m ∨ isReg m ∨ isSemiReg m then 0
    else if isTS m then 3
    else if m = {3, 4, 6} ∨ m = {3, 3, 3, 11} ∨ m = {3, 3, 3, 12} ∨ m = {3, 3, 4, 6} then 2
    else 1 := ⟨_, fun m => rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ f : Bool → Multiset ℕ → ℚ, ∀ b m,
      f b m = 1 - (m.map (w1 b m)).sum - d1 m - cap m * qq m := ⟨_, fun b m => rfl⟩
  obtain ⟨mv, hmv⟩ : ∃ f : Fin n → Multiset ℕ, ∀ v, Multiset.map (faceSize r)
      (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val = f v := ⟨_, fun v => rfl⟩
  obtain ⟨P, hP⟩ : ∃ p : Fin n → Prop, ∀ v, p v ↔ (mv v = {3, 4, 4, 5} → ¬ ∃ g p : G.Dart,
    g.fst = v ∧ faceSize r g = 5 ∧ faceSuccessor r p = g ∧
      ∃ e : G.Dart, (e.fst = g.snd ∨ e.fst = p.fst) ∧ 14 ≤ faceSize r e ∧ faceSize r e ≤ 19) :=
    ⟨_, fun v => Iff.rfl⟩
  obtain ⟨B, hB⟩ : ∃ f : Fin n → Finset (Quot (faceSuccessor r).SameCycle ⊕ Bool), ∀ v, f v =
    (((Finset.univ.filter
      (fun d : G.Dart => d.fst = v ∧ (faceSize r d = 3 ∨ faceSize r d = 4))).biUnion
      (fun d => ({(faceSuccessor r d).symm,
        ((faceSuccessor r)^[faceSize r d - 2] d).symm} : Finset G.Dart))).filter
      (fun e => faceSize r e = 11 ∨ (14 ≤ faceSize r e ∧ faceSize r e ≠ 19))).image
      (fun e => (Sum.inl (Quot.mk (faceSuccessor r).SameCycle e) :
        Quot (faceSuccessor r).SameCycle ⊕ Bool)) := ⟨_, fun v => rfl⟩
  obtain ⟨A, hA⟩ : ∃ f : Fin n → Finset (Quot (faceSuccessor r).SameCycle ⊕ Bool), ∀ v,
      f v = if ((B v).card : ℚ) ≤ cap (mv v) ∧ P v then B v else ∅ := ⟨_, fun v => rfl⟩
  obtain ⟨rem, hrm⟩ : ∃ f : Fin n → Quot (faceSuccessor r).SameCycle ⊕ Bool, ∀ v, f v =
      if h : mv v = {3, 4, 4, 5} ∧ ∃ e : G.Dart, e.fst = v ∧ faceSize r e = 5
      then Sum.inl (Quot.mk (faceSuccessor r).SameCycle h.2.choose)
      else Sum.inr false := ⟨_, fun v => rfl⟩
  refine ⟨_, main_core (isDia := isDia) (isSpade := isSpade) (isBigV := isBigV) (isReg := isReg)
    (isSemiReg := isSemiReg) (isTS := isTS) (ok := ok) (nv := nv) (w1 := w1) (s1 := s1)
    (d1 := d1) (qq := qq) (cap := cap) (hok := hok) (hdia := hdia)
    (hbigv := hbigv) (hts := hts) (hspade := hspade) (hreg := hreg) (hsemireg := hsemireg)
    (hnv := hnv) (hw1 := hw1) (hd1 := hd1) (hqq := hqq) (hcap := hcap) (hs1 := hs1)
    (r := r) (mv := mv) (P := P) (B := B) (A := A) (rem := rem) (hB := hB) (hA := hA)
    (hrm := hrm)
    (hG := hG) (hrot := hrot) (heuler := heuler) (hf := hf) (hpos := hpos)
    (hdeg3 := hG.2.1) (bb := fun v => if (∃ d : G.Dart, (d.fst = v ∨ d.snd = v) ∧
        faceSize r d = 11 ∧ faceSize r d.symm = 13 ∧
        ∀ w, (w = d.fst ∨ w = d.snd) → ∃ t : G.Dart, t.fst = w ∧ faceSize r t = 3 ∧
          faceSize r (faceSuccessor r t).symm = 11) then true else false)
    (hmv := hmv) (hphi := fun v τ => rfl)
    (hb := fun v => by
      by_cases h : (∃ d : G.Dart, (d.fst = v ∨ d.snd = v) ∧
        faceSize r d = 11 ∧ faceSize r d.symm = 13 ∧
        ∀ w, (w = d.fst ∨ w = d.snd) → ∃ t : G.Dart, t.fst = w ∧ faceSize r t = 3 ∧
          faceSize r (faceSuccessor r t).symm = 11) <;> simp [h])
    (hPne := fun v h => (hP v).2 (glue_P_of_ne (r := r) (mv := mv) (v := v) (h := h)))
    (hP3445 := fun v h3445 hex => fun hpv => glue_P_3445 (r := r) (mv := mv) (v := v)
      (h3445 := h3445) (hex := hex) ((hP v).1 hpv))
    (h1 := h1) (h2 := h2) (h3 := h3) (h4 := h4)⟩
end OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2_H1_R2
