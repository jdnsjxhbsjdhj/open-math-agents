import OMAStatements.S_arxiv_2601_04353
noncomputable section
open OMA.S_arxiv_2601_04353 ExteriorAlgebra MvPolynomial
variable {g s : ℕ}
abbrev oV (g s : ℕ) := Fin (2*g*s) → ℚ
abbrev oP (s : ℕ) := MvPolynomial (Sym2 (Fin s)) ℚ
abbrev oRow (g s : ℕ) := Fin g × Fin s
def oW (p : oRow g s) j := eGen g s p.1 p.2 * fGen g s p.1 j

lemma oSwap (x y : oV g s) : ι ℚ x * ι ℚ y = -(ι ℚ y * ι ℚ x) :=
  eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _)

lemma oCen (x y : oV g s) z : Commute (ι ℚ x * ι ℚ y) z :=
  ExteriorAlgebra.induction (fun r => (Algebra.commutes r _).symm) (fun t => by
    show _ * _ = _ * _
    rw [mul_assoc (ι ℚ x), oSwap y t, mul_neg, ← mul_assoc, oSwap x t]
    simp [mul_assoc]) (fun _ _ => .mul_right) (fun _ _ => .add_right) z

lemma oSame (p : oRow g s) i j : oW p i * oW p j = 0 := by
  unfold oW eGen fGen
  rw [mul_assoc, ← (oCen _ _ _).eq]
  simp [← mul_assoc]

def oF : List (oRow g s) → Cohom g s → oP s
  | [], z => C (intForm g s z)
  | p :: l, z => oF l z + ∑ j, X s(p.2,j) * oF l (z * oW p j)

lemma oEval (x : Sym2 (Fin s) → ℚ) l z :
    eval x (oF l z) = intForm g s (z * (l.map fun p => 1 + ∑ j, x s(p.2,j) • oW p j).prod) := by
  induction l generalizing z <;> simp [oF, *, add_mul, Finset.sum_mul, Finset.mul_sum, mul_add, mul_assoc]

lemma oAdd l (a b : Cohom g s) : oF l (a+b) = oF l a + oF l b :=
  funext fun x => by simp [oEval, add_mul]

def oD I (p : oRow g s) := ∑ j, if s(p.2,j) = I then oW p j else 0

def oT I (l : List (oRow g s)) := (l.map (oD I)).sum

lemma oDer (I : Sym2 (Fin s)) l (z : Cohom g s) : pderiv I (oF l z) = oF l (z * oT I l) := by
  induction l generalizing z with
  | nil => simp [oF, oT]
  | cons p l ih =>
    have h : oF l (z * oD I p) = ∑ j, oF l (z * oW p j) * pderiv I (X s(p.2,j) : oP s) :=
      funext fun x => by
        simp only [map_sum, map_mul, oEval, oD, Finset.mul_sum, Finset.sum_mul]
        congr 1
        ext j
        by_cases e : s(p.2,j) = I <;> simp [e]
    have hz j : oD I p * oW p j = 0 := by simp [oD, Finset.sum_mul, ite_mul, oSame]
    have hc j : oW p j * oT I l = oT I l * oW p j := oCen _ _ _
    simp only [oF, show oT I (p::l) = oD I p + oT I l from rfl, mul_add, add_mul, oAdd, map_add,
      map_sum, ih, Derivation.leibniz, smul_eq_mul, mul_assoc, hz, hc, mul_zero, h,
      Finset.sum_add_distrib, zero_add]
    ring

def oRows (g s : ℕ) := (List.finRange (g*s)).map finProdFinEquiv.symm

lemma oTot I : oT I (oRows g s) = eta g s I := by
  rw [oT, oRows, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn, Function.comp_def,
    Equiv.sum_comp, Fintype.sum_prod_type]
  induction I using Sym2.inductionOn with
  | _ i j =>
    simp only [eta, Sym2.lift_mk]
    split_ifs with h
    · subst j
      congr 1
      ext r
      rw [Fintype.sum_eq_single i fun k hk => by simp [oD, hk]]
      simp [oD, oW]
    · congr 1
      ext r
      rw [Fintype.sum_eq_add i j h fun k hk => by simp [oD, hk.1, hk.2]]
      simp [oD, oW, h, Ne.symm h]

def oDiv (g : ℕ) I (n : ℕ) := (n.factorial : ℚ)⁻¹ • eta g s I ^ n

lemma oStep I (a : Sym2 (Fin s) →₀ ℕ) (ha : a I = 0) (n : ℕ) z :
    coeff (a + Finsupp.single I n) (oF (oRows g s) z) =
    coeff a (oF (oRows g s) (z * oDiv g I n)) := by
  induction n generalizing z with
  | zero => simp [oDiv]
  | succ n ih =>
    have hd := coeff_pderiv (i := I) (oF (oRows g s) z) (a + Finsupp.single I n)
    simp [oDer, oTot, ih, add_assoc, ← Finsupp.single_add, ha] at hd
    have he : z * oDiv g I (n+1) = ((n:ℚ)+1)⁻¹ • (z * eta g s I * oDiv g I n) := by
      simp [oDiv, Nat.factorial_succ, pow_succ', smul_smul, mul_assoc, mul_comm]
    have hs (c : ℚ) (w : Cohom g s) : oF (oRows g s) (c • w) = c • oF (oRows g s) w :=
      funext fun x => by simp [oEval]
    rw [he, hs, coeff_smul, hd, smul_eq_mul]
    field_simp

lemma oExt l (hl : List.Nodup l) (a : Sym2 (Fin s) →₀ ℕ) (ha : ∀ i ∉ l, a i = 0) z :
    coeff a (oF (oRows g s) z) = intForm g s (z * (l.map fun i => oDiv g i (a i)).prod) := by
  induction l generalizing a z with
  | nil =>
    obtain rfl : a = 0 := Finsupp.ext fun i => ha i (by simp)
    simpa [eval_zero, constantCoeff_eq] using oEval 0 (oRows g s) z
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.1 hl
    conv_lhs => rw [← Finsupp.erase_add_single i a]
    rw [oStep i (a.erase i) (by simp), ih hl, List.map_cons, List.prod_cons, mul_assoc z]
    · congr 4
      exact List.map_congr_left fun j hj => by simp [show j ≠ i by grind]
    · intro j hj
      by_cases e : j = i <;> simp [e, ha, hj]

def oPairs (s : ℕ) := (sym2Pairs s).map fun p => s(p.1,p.2)

lemma oMem I : I ∈ oPairs s := by
  induction I using Sym2.inductionOn with
  | _ i j =>
    simp [oPairs, sym2Pairs]
    rcases le_total i j with h|h
    · exact ⟨i,j,h,by simp⟩
    · exact ⟨j,i,h,by simp⟩

lemma oNd : (oPairs s).Nodup := by
  simp only [oPairs, sym2Pairs, List.map_flatMap, List.map_map, List.nodup_flatMap]
  exact ⟨fun i _ => ((List.nodup_finRange s).filter _).map fun j k h => by simp at h; grind,
    (List.nodup_finRange s).pairwise_of_forall_ne fun i _ j _ h =>
      List.disjoint_left.2 fun a ha hb => by simp at ha hb; grind [Sym2.eq]⟩

lemma oLow (l : List (oV g s)) (h : l.length < 2*g*s) : intForm g s (l.map (ι ℚ)).prod = 0 := by
  rw [show (l.map (ι ℚ)).prod = ιMulti ℚ l.length l.get by simp [ιMulti_apply], intForm,
    liftAlternating_apply_ιMulti, dif_neg h.ne]
  rfl

lemma oTop (u v : oRow g s → oV g s) (l : List (oRow g s)) (b : List (oV g s))
    (h : b.length + 2*l.length ≤ 2*g*s) :
    intForm g s ((b.map (ι ℚ)).prod * (l.map fun p => 1 + ι ℚ (u p) * ι ℚ (v p)).prod) =
    if b.length + 2*l.length = 2*g*s then
      intForm g s ((b.map (ι ℚ)).prod * (l.map fun p => ι ℚ (u p) * ι ℚ (v p)).prod)
    else 0 := by
  induction l generalizing b with
  | nil =>
    simp at h ⊢
    exact fun e => oLow _ (by omega)
  | cons p l ih =>
    have h₂ := ih (b ++ [u p, v p]) (by simp at h ⊢; omega)
    simp at h h₂ ⊢
    rw [add_mul, one_mul, mul_add, map_add, (ih b (by omega)).trans (if_neg (by omega)), zero_add]
    split_ifs at h₂ ⊢ <;> first | omega | simpa [mul_assoc] using h₂

abbrev oB (g s : ℕ) := Fin s × Fin g

def oPos : oB g s ⊕ oB g s → Fin (2*g*s)
  | .inl p => idxE g s p.2 p.1
  | .inr p => idxF g s p.2 p.1

def oPerm (g s : ℕ) : oB g s ⊕ oB g s ≃ Fin (2*g*s) :=
  Equiv.ofBijective oPos <| (Fintype.bijective_iff_injective_and_card _).2 ⟨by
    have aux (a b : oB g s) (h : a.2.val*s + a.1.val = b.2.val*s + b.1.val) : a = b :=
      (Equiv.prodComm _ _).injective <| finProdFinEquiv.injective <| Fin.ext <| by
        simpa [finProdFinEquiv, Nat.mul_comm, Nat.add_comm] using h
    rintro (a|a) (b|b) h <;> apply_fun Fin.val at h <;>
      simp only [oPos, idxE, idxF] at h <;> first | omega | exact congrArg _ (aux a b (by omega)),
    by simp [oB]; ring⟩

def oU (p : oRow g s) : oV g s := Pi.single (idxE g s p.1 p.2) 1

def oY (x : Sym2 (Fin s) → ℚ) (p : oRow g s) : oV g s :=
  ∑ j, x s(p.2,j) • Pi.single (idxF g s p.1 j) (1 : ℚ)

def oBig (g : ℕ) (x : Sym2 (Fin s) → ℚ) :=
  Matrix.reindex (oPerm g s) (oPerm g s)
    (Matrix.fromBlocks 1 0 0 (Matrix.blockDiagonal fun _ : Fin g => (formalSymMatrix s).map (eval x)))

lemma oDet x : (oBig g x).det = eval x ((formalSymMatrix s).det ^ g) := by
  rw [oBig, Matrix.det_reindex_self, map_pow, RingHom.map_det]
  simp [RingHom.mapMatrix_apply]

lemma oBigE x (p : oRow g s) : oBig g x (idxE g s p.1 p.2) = oU p := by
  change oBig g x (oPerm g s (.inl (p.2,p.1))) = Pi.single (oPerm g s (.inl (p.2,p.1))) 1
  ext k
  obtain ⟨a|a,rfl⟩ := (oPerm g s).surjective k <;>
    simp [oBig, Matrix.one_apply, Pi.single_apply, eq_comm]

lemma oBigF x (p : oRow g s) : oBig g x (idxF g s p.1 p.2) = oY x p := by
  change oBig g x (oPerm g s (.inr (p.2,p.1))) =
    ∑ j, x s(p.2,j) • Pi.single (oPerm g s (.inr (j,p.1))) (1 : ℚ)
  ext k
  obtain ⟨a|a,rfl⟩ := (oPerm g s).surjective k <;>
    simp [oBig, Pi.single_apply, Matrix.blockDiagonal_apply, formalSymMatrix]
  rcases a with ⟨i,r⟩
  by_cases e : p.1 = r
  · simp [e]
  · simp [e, Ne.symm e]

lemma oFull x : ιMulti ℚ (2*g*s) (fun i j => oBig g x i j) =
    ((oRows g s).map fun p => ι ℚ (oU p) * ι ℚ (oY x p)).prod := by
  rw [ιMulti_apply, List.ofFn_congr (show 2*g*s = g*s*2 by ring), List.ofFn_mul,
    List.prod_flatten, List.ofFn_eq_map, oRows, List.map_map, List.map_map]
  congr 2
  ext k
  obtain ⟨p,rfl⟩ := (finProdFinEquiv : oRow g s ≃ Fin (g*s)).surjective k
  simp only [Function.comp_apply, Equiv.symm_apply_apply, List.ofFn_succ, List.ofFn_zero,
    List.prod_cons, List.prod_nil, mul_one]
  rw [← oBigE x p, ← oBigF x p]
  congr 4 <;> apply congrArg (fun k => oBig g x k) <;> apply Fin.ext <;>
    simp [finProdFinEquiv, idxE, idxF] <;> ring

lemma oId : oF (oRows g s) 1 = (formalSymMatrix s).det ^ g := funext fun x => by
  have hn : 2 * (oRows g s).length = 2*g*s := by simp [oRows, mul_assoc]
  have ht := oTop oU (oY x) (oRows g s) [] (by simp [hn])
  have hw (p : oRow g s) : ι ℚ (oU p) * ι ℚ (oY x p) = ∑ j, x s(p.2,j) • oW p j := by
    simp [oU, oY, oW, eGen, fGen, Finset.mul_sum]
  rw [← oFull] at ht
  simp [hn, hw] at ht
  rw [oEval, one_mul, ht, ← oDet, intForm, liftAlternating_apply_ιMulti, dif_pos rfl]
  rfl

end

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_04353.main := by
  intro g s a
  rw [← oId, oExt (oPairs s) oNd a (fun i h => (h (oMem i)).elim), one_mul, oPairs, List.map_map]
  rfl
