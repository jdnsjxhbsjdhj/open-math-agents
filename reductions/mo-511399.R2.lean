import OMAStatements.S_mo_511399

/-!
Factor each reciprocal system into two fixed positive products. Each divisor
row determines three coordinates differing by the two products. Six rows at
positive integral steps from a seventh give the required integral model.
For fixed K the search over all V is finite, since n < K/(k+l).
-/

namespace OMA.R_mo_511399_R2

/-- Two reciprocal rows on one pair of products give a square product whenever
the three ratios of their coordinates are the three requested integral factors. -/
def H1 : Prop :=
  ∀ K V k l n w s k' l' n' w' s' a b c x : ℕ,
    0 < l → 0 < n → 0 < w →
    k*l = K → n*w = V → k*w*s = n*l*(k+w) →
    k'*l' = K → n'*w' = V → k'*w'*s' = n'*l'*(k'+w') →
    l'*(k'+w') = l*(k+w)*(a*x+1) →
    l'*w' = l*w*(b*x+1) → w'*s' = w*s*(c*x+1) →
    IsSquare ((a*x+1)*(b*x+1)*(c*x+1))

/-- Find divisor pairs for two products with six right coordinates in positive
integral steps from a seventh. All conditions are integer factorizations,
equalities, inequalities and distinctness. -/
def H2 : Prop :=
  ∃ K V S a b c : ℕ, ∃ k l n w s : Fin 7 → ℕ, ∃ x : Fin 6 → ℕ,
    0 < a ∧ a < b ∧ b < c ∧ Function.Injective x ∧ (∀ i, 0 < x i) ∧
    (∀ i, 0 < l i ∧ 0 < n i ∧ 0 < w i ∧ k i*l i = K ∧ n i*w i = V ∧
      n i+s i = l i ∧ k i*w i*s i = n i*l i*(k i+w i)) ∧
    a*(l 0*(k 0+w 0)) = S ∧ b*(l 0*w 0) = S ∧ c*(w 0*s 0) = S ∧
    ∀ i : Fin 6, l i.succ*(k i.succ+w i.succ) = l 0*(k 0+w 0)+S*x i

theorem main : H1 → H2 → type_of% @OMA.S_mo_511399.main := by
  intro squareAt data
  obtain ⟨K,V,S,a,b,c,k,l,n,w,s,x,ha,hab,hbc,hx,hpos,rows,sa,sb,sc,shift⟩ := data
  let coeff : Fin 3 → ℕ := ![a,b,c]
  refine ⟨coeff, ?_, ?_, ?_⟩
  · intro i j eqij
    fin_cases i <;> fin_cases j <;> simp [coeff] at * <;> omega
  · intro i
    fin_cases i <;> simp [coeff] <;> omega
  · let marks : Finset ℕ := Finset.univ.map ⟨x,hx⟩
    have card : marks.card = 6 := by simp [marks]
    have gap1 (j : Fin 7) : l j*(k j+w j) = K+l j*w j := by
      obtain ⟨_,_,_,h,_,_,_⟩ := rows j
      rw [← h]
      ring
    have gap2 (j : Fin 7) : l j*w j = V+w j*s j := by
      obtain ⟨_,_,_,_,h,he,_⟩ := rows j
      calc l j*w j = (n j+s j)*w j := by rw [he]
           _ = n j*w j+w j*s j := by ring
           _ = V+w j*s j := by rw [h]
    have sub : (↑marks : Set ℕ) ⊆
        {z : ℕ | 0 < z ∧ IsSquare (∏ i, (coeff i*z+1))} := by
      intro z hz
      change z ∈ Finset.univ.map ⟨x,hx⟩ at hz
      obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hz
      change x i = z at hi
      subst z
      refine ⟨hpos i, ?_⟩
      have c1 := shift i
      have c2 : l i.succ*w i.succ = l 0*w 0+S*x i := by
        rw [gap1 i.succ,gap1 0] at c1
        omega
      have c3 : w i.succ*s i.succ = w 0*s 0+S*x i := by
        rw [gap2 i.succ,gap2 0] at c2
        omega
      have d1 : l i.succ*(k i.succ+w i.succ) = l 0*(k 0+w 0)*(a*x i+1) := by
        rw [shift i,← sa]
        ring
      have d2 : l i.succ*w i.succ = l 0*w 0*(b*x i+1) := by
        rw [c2,← sb]
        ring
      have d3 : w i.succ*s i.succ = w 0*s 0*(c*x i+1) := by
        rw [c3,← sc]
        ring
      obtain ⟨hl,hn,hw,pk,pv,_,pr⟩ := rows 0
      obtain ⟨_,_,_,qk,qv,_,qr⟩ := rows i.succ
      have result := squareAt K V (k 0) (l 0) (n 0) (w 0) (s 0)
        (k i.succ) (l i.succ) (n i.succ) (w i.succ) (s i.succ)
        a b c (x i) hl hn hw pk pv pr qk qv qr d1 d2 d3
      simpa [coeff,Fin.prod_univ_succ,mul_assoc] using result
    simpa only [Set.encard_coe_eq_coe_finsetCard,card,Nat.cast_ofNat] using
      Set.encard_le_encard sub

end OMA.R_mo_511399_R2
