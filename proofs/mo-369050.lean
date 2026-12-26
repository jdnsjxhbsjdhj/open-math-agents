import OMAStatements.S_mo_369050

namespace MO369050

open OMA.S_mo_369050

section LaurentHelpers

variable {R S : Type} [CommRing R] [CommRing S]

lemma lcoeff_zero (m : ℤ) : (0 : LaurentPolynomial R).coeff m = 0 := rfl

lemma lcoeff_add (f g : LaurentPolynomial R) (m : ℤ) :
    (f + g).coeff m = f.coeff m + g.coeff m := rfl

lemma lcoeff_sub (f g : LaurentPolynomial R) (m : ℤ) :
    (f - g).coeff m = f.coeff m - g.coeff m := rfl

lemma lcoeff_C_mul_T (r : R) (n m : ℤ) :
    (LaurentPolynomial.C r * LaurentPolynomial.T n).coeff m = if n = m then r else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  exact Finsupp.single_apply

lemma lcoeff_C_mul (r : R) (f : LaurentPolynomial R) (m : ℤ) :
    (LaurentPolynomial.C r * f).coeff m = r * f.coeff m := by
  rw [← LaurentPolynomial.smul_eq_C_mul]
  rfl

lemma lcoeff_sum {ι : Type} (s : Finset ι) (f : ι → LaurentPolynomial R) (m : ℤ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lcoeff_add, ih]

lemma toLaurentPos_monomial (n : ℕ) (r : R) :
    toLaurentPos R (Polynomial.monomial n r) =
      LaurentPolynomial.C r * LaurentPolynomial.T (n : ℤ) := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, toLaurentPos, Polynomial.toLaurent_C_mul_X_pow]

lemma toLaurentPos_coeff (p : Polynomial R) (m : ℤ) :
    (toLaurentPos R p).coeff m = if 0 ≤ m then p.coeff m.toNat else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, lcoeff_add, Polynomial.coeff_add, hp, hq]
    split_ifs <;> simp
  | monomial n r =>
    rw [toLaurentPos_monomial, lcoeff_C_mul_T, Polynomial.coeff_monomial]
    split_ifs <;> first | rfl | omega

lemma toLaurentNeg_monomial (n : ℕ) (r : R) :
    toLaurentNeg R (Polynomial.monomial n r) =
      LaurentPolynomial.C r * LaurentPolynomial.T (-(n : ℤ)) := by
  change Polynomial.eval₂ LaurentPolynomial.C (LaurentPolynomial.T (-1))
      (Polynomial.monomial n r) = _
  rw [Polynomial.eval₂_monomial, LaurentPolynomial.T_pow]
  simp

lemma toLaurentNeg_coeff (p : Polynomial R) (m : ℤ) :
    (toLaurentNeg R p).coeff m = if m ≤ 0 then p.coeff (-m).toNat else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, lcoeff_add, Polynomial.coeff_add, hp, hq]
    split_ifs <;> simp
  | monomial n r =>
    rw [toLaurentNeg_monomial, lcoeff_C_mul_T, Polynomial.coeff_monomial]
    split_ifs <;> first | rfl | omega

lemma toLaurentPos_injective : Function.Injective (toLaurentPos R) := by
  intro p q h
  ext n
  have := congrArg (fun f : LaurentPolynomial R => f.coeff (n : ℤ)) h
  simpa [toLaurentPos_coeff] using this

lemma toLaurentNeg_injective : Function.Injective (toLaurentNeg R) := by
  intro p q h
  ext n
  have := congrArg (fun f : LaurentPolynomial R => f.coeff (-(n : ℤ))) h
  simpa [toLaurentNeg_coeff] using this

lemma coeff_T_mul (d m : ℤ) (v : LaurentPolynomial R) :
    (LaurentPolynomial.T d * v).coeff m = v.coeff (m - d) := by
  induction v using LaurentPolynomial.induction_on' with
  | C_mul_T n r =>
    rw [mul_left_comm, ← LaurentPolynomial.T_add, lcoeff_C_mul_T, lcoeff_C_mul_T]
    split_ifs <;> first | rfl | omega
  | add a b ha hb =>
    rw [mul_add, lcoeff_add, lcoeff_add, ha, hb]

lemma map_eval_eq (φ : R →+* S) (r : R) (f : Polynomial R) :
    φ (Polynomial.eval r f) = Polynomial.eval (φ r) (Polynomial.map φ f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval_add, map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.eval_monomial, map_mul, map_pow, Polynomial.map_monomial,
      Polynomial.eval_monomial]

lemma exists_pos_shift_toLaurentPos (v : LaurentPolynomial R) :
    ∃ (d : ℕ) (p : Polynomial R), LaurentPolynomial.T (d : ℤ) * v = toLaurentPos R p := by
  classical
  let s := v.coeff.support
  let d : ℕ := s.sup (fun m : ℤ => (-m).toNat)
  have hge : ∀ m ∈ s, -(d : ℤ) ≤ m := by
    intro m hm
    have hle : (-m).toNat ≤ d := Finset.le_sup (f := fun m : ℤ => (-m).toNat) hm
    omega
  let p : Polynomial R :=
    ∑ m ∈ s, Polynomial.monomial (m + (d : ℤ)).toNat (v.coeff m)
  refine ⟨d, p, ?_⟩
  ext n
  rw [coeff_T_mul, toLaurentPos_coeff]
  by_cases hn : 0 ≤ n
  · rw [if_pos hn]
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hmem : n - (d : ℤ) ∈ s
    · rw [Finset.sum_eq_single (n - (d : ℤ))]
      · have h1 : (n - (d : ℤ) + (d : ℤ)).toNat = n.toNat := by omega
        rw [if_pos h1]
      · intro m hm hne
        have hmd := hge m hm
        have hne2 : (m + (d : ℤ)).toNat ≠ n.toNat := by omega
        rw [if_neg hne2]
      · intro h; exact (h hmem).elim
    · rw [Finset.sum_eq_zero]
      · exact Finsupp.notMem_support_iff.mp hmem
      · intro m hm
        have hmd := hge m hm
        have hne2 : (m + (d : ℤ)).toNat ≠ n.toNat := by
          intro heq
          apply hmem
          have : m = n - (d : ℤ) := by omega
          exact this ▸ hm
        rw [if_neg hne2]
  · rw [if_neg hn]
    by_contra hne
    have hmem : n - (d : ℤ) ∈ s := Finsupp.mem_support_iff.mpr hne
    have := hge (n - (d : ℤ)) hmem
    omega

lemma exists_neg_shift_toLaurentNeg (v : LaurentPolynomial R) :
    ∃ (d : ℕ) (p : Polynomial R), LaurentPolynomial.T (-(d : ℤ)) * v = toLaurentNeg R p := by
  classical
  let s := v.coeff.support
  let d : ℕ := s.sup (fun m : ℤ => m.toNat)
  have hle : ∀ m ∈ s, m ≤ (d : ℤ) := by
    intro m hm
    have h1 : m.toNat ≤ d := Finset.le_sup (f := fun m : ℤ => m.toNat) hm
    omega
  let p : Polynomial R :=
    ∑ m ∈ s, Polynomial.monomial ((d : ℤ) - m).toNat (v.coeff m)
  refine ⟨d, p, ?_⟩
  ext n
  rw [coeff_T_mul, toLaurentNeg_coeff]
  have hsub : n - -(d : ℤ) = n + (d : ℤ) := by ring
  rw [hsub]
  by_cases hn : n ≤ 0
  · rw [if_pos hn]
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hmem : n + (d : ℤ) ∈ s
    · rw [Finset.sum_eq_single (n + (d : ℤ))]
      · have h1 : ((d : ℤ) - (n + (d : ℤ))).toNat = (-n).toNat := by omega
        rw [if_pos h1]
      · intro m hm hne
        have hmd := hle m hm
        have hne2 : ((d : ℤ) - m).toNat ≠ (-n).toNat := by omega
        rw [if_neg hne2]
      · intro h; exact (h hmem).elim
    · rw [Finset.sum_eq_zero]
      · exact Finsupp.notMem_support_iff.mp hmem
      · intro m hm
        have hmd := hle m hm
        have hne2 : ((d : ℤ) - m).toNat ≠ (-n).toNat := by
          intro heq
          apply hmem
          have : m = n + (d : ℤ) := by omega
          exact this ▸ hm
        rw [if_neg hne2]
  · rw [if_neg hn]
    by_contra hne
    have hmem : n + (d : ℤ) ∈ s := Finsupp.mem_support_iff.mpr hne
    have := hle (n + (d : ℤ)) hmem
    omega

lemma laurentMap_coeff (f : R →+* S) (v : LaurentPolynomial R) (m : ℤ) :
    (laurentMap f v).coeff m = f (v.coeff m) :=
  AddMonoidAlgebra.coeff_mapRingHom f v m

lemma laurentMap_C (f : R →+* S) (r : R) :
    laurentMap f (LaurentPolynomial.C r) = LaurentPolynomial.C (f r) := by
  ext m; rw [laurentMap_coeff, LaurentPolynomial.C_apply, LaurentPolynomial.C_apply]
  split_ifs <;> simp

lemma laurentMap_T (f : R →+* S) (n : ℤ) :
    laurentMap f (LaurentPolynomial.T n) = LaurentPolynomial.T n := by
  ext m; rw [laurentMap_coeff, LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
  split_ifs <;> simp

lemma laurentMap_toLaurentPos (f : R →+* S) (p : Polynomial R) :
    laurentMap f (toLaurentPos R p) = toLaurentPos S (Polynomial.map f p) := by
  ext m
  rw [laurentMap_coeff, toLaurentPos_coeff, toLaurentPos_coeff, Polynomial.coeff_map]
  split_ifs <;> simp

lemma laurentMap_toLaurentNeg (f : R →+* S) (p : Polynomial R) :
    laurentMap f (toLaurentNeg R p) = toLaurentNeg S (Polynomial.map f p) := by
  ext m
  rw [laurentMap_coeff, toLaurentNeg_coeff, toLaurentNeg_coeff, Polynomial.coeff_map]
  split_ifs <;> simp

/-- Base-change universal property for `R →+* S` on rank-1 free modules `M = R`, `N = S`. -/
lemma isBaseChangeAlong_ringHom (φ : R →+* S) :
    IsBaseChangeAlong (M := R) (N := S) φ φ.toAddMonoidHom := by
  refine ⟨fun r m => map_mul φ r m, ?_⟩
  intro P _ _ f hf
  refine ⟨{ toFun := fun s => s • f 1
            map_add' := fun a b => add_smul a b (f 1)
            map_smul' := fun a b => mul_smul a b (f 1) }, ?_, ?_⟩
  · intro m
    change φ m • f 1 = f m
    have := hf m 1
    simpa using this.symm
  · intro F hF
    apply LinearMap.ext
    intro s
    have h1 : F 1 = f 1 := by
      have := hF 1
      simpa using this
    calc F s = F (s • (1 : S)) := by simp
      _ = s • F 1 := F.map_smul s 1
      _ = s • f 1 := by rw [h1]

/-- Base-change universal property for `R →+* S` on rank-2 free modules `R × R → S × S`. -/
lemma isBaseChangeAlong_prod (φ : R →+* S) :
    IsBaseChangeAlong (M := R × R) (N := S × S) φ
      (AddMonoidHom.prodMap φ.toAddMonoidHom φ.toAddMonoidHom) := by
  refine ⟨fun r m => Prod.ext (map_mul φ r m.1) (map_mul φ r m.2), ?_⟩
  intro P _ _ f hf
  refine ⟨{ toFun := fun s => s.1 • f (1, 0) + s.2 • f (0, 1)
            map_add' := fun a b => by
              simp only [Prod.fst_add, Prod.snd_add, add_smul]
              abel
            map_smul' := fun c a => by
              simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_add, mul_smul]
              rfl }, ?_, ?_⟩
  · intro m
    change φ m.1 • f (1, 0) + φ m.2 • f (0, 1) = f m
    have h1 : f (m.1 • (1, 0)) = φ m.1 • f (1, 0) := hf m.1 (1, 0)
    have h2 : f (m.2 • (0, 1)) = φ m.2 • f (0, 1) := hf m.2 (0, 1)
    rw [← h1, ← h2, ← map_add]
    congr 1
    ext <;> simp
  · intro F hF
    apply LinearMap.ext
    intro s
    have h1 : F (1, 0) = f (1, 0) := by
      have := hF (1, 0)
      simpa using this
    have h2 : F (0, 1) = f (0, 1) := by
      have := hF (0, 1)
      simpa using this
    have hs : s = s.1 • ((1 : S), (0 : S)) + s.2 • ((0 : S), (1 : S)) := by
      ext <;> simp
    conv_lhs => rw [hs]
    rw [map_add, F.map_smul, F.map_smul, h1, h2]
    rfl

/-- Tensor product universal property when second factor is `R`. -/
lemma isTensorOver_self_right {M : Type} [AddCommGroup M] [Module R M] :
    IsTensorOver (R := R) (M := M) (N := R) (T := M)
      (LinearMap.mk₂ R (fun m r => r • m)
        (fun _ _ _ => smul_add _ _ _)
        (fun _ _ _ => smul_comm _ _ _)
        (fun _ _ _ => add_smul _ _ _)
        (fun _ _ _ => mul_smul _ _ _)) := by
  intro P _ _ f
  refine ⟨{ toFun := fun m => f m 1
            map_add' := fun a b => by simp
            map_smul' := fun c a => by simp }, ?_, ?_⟩
  · intro m r
    change f (r • m) 1 = f m r
    rw [map_smul, LinearMap.smul_apply, ← LinearMap.map_smul, smul_eq_mul, mul_one]
  · intro F hF
    ext m
    have := hF m 1
    simpa using this

end LaurentHelpers

section CounterexampleSheaves

variable (k : Type) [Field k]

/-- Line bundle `O(d)` on `ℙ¹_k`. -/
noncomputable def lineP1 (d : ℤ) : CohP1 k where
  M0 := Polynomial k
  M1 := Polynomial k
  M01 := LaurentPolynomial k
  res0 := { toFun := fun p => LaurentPolynomial.T (-d) * toLaurentPos k p
            map_zero' := by simp
            map_add' := fun a b => by rw [map_add, mul_add] }
  res1 := (toLaurentNeg k).toAddMonoidHom
  loc0 := by
    refine ⟨?_, ?_, ?_⟩
    · intro r p
      change LaurentPolynomial.T (-d) * toLaurentPos k (r * p) =
        toLaurentPos k r * (LaurentPolynomial.T (-d) * toLaurentPos k p)
      rw [map_mul]; ring
    · intro v
      obtain ⟨m, p, hp⟩ := exists_pos_shift_toLaurentPos (LaurentPolynomial.T d * v)
      refine ⟨m, p, ?_⟩
      change toLaurentPos k (Polynomial.X ^ m) * v =
        LaurentPolynomial.T (-d) * toLaurentPos k p
      rw [map_pow, show toLaurentPos k Polynomial.X = LaurentPolynomial.T 1 from
        Polynomial.toLaurent_X, LaurentPolynomial.T_pow, mul_one]
      rw [← hp, ← mul_assoc, ← mul_assoc, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
      have : -d + (m : ℤ) + d = (m : ℤ) := by ring
      rw [this]
    · intro p hp
      refine ⟨0, ?_⟩
      have hmul : LaurentPolynomial.T d * (LaurentPolynomial.T (-d) * toLaurentPos k p) = 0 := by
        change LaurentPolynomial.T (-d) * toLaurentPos k p = 0 at hp
        rw [hp, mul_zero]
      rw [← mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
        one_mul] at hmul
      have hp0 : p = 0 := toLaurentPos_injective (hmul.trans (map_zero _).symm)
      simp [hp0]
  loc1 := by
    refine ⟨?_, ?_, ?_⟩
    · intro r p; exact map_mul (toLaurentNeg k) r p
    · intro v
      obtain ⟨m, p, hp⟩ := exists_neg_shift_toLaurentNeg v
      refine ⟨m, p, ?_⟩
      change toLaurentNeg k (Polynomial.X ^ m) * v = toLaurentNeg k p
      rw [map_pow, show toLaurentNeg k Polynomial.X = LaurentPolynomial.T (-1) by
          simp [toLaurentNeg], LaurentPolynomial.T_pow]
      simpa using hp
    · intro p hp
      refine ⟨0, ?_⟩
      have hp0 : p = 0 := toLaurentNeg_injective (hp.trans (map_zero _).symm)
      simp [hp0]

/-- Direct sum of two coherent sheaves on `ℙ¹_k`. -/
noncomputable def sumP1 (A B : CohP1 k) : CohP1 k where
  M0 := A.M0 × B.M0
  M1 := A.M1 × B.M1
  M01 := A.M01 × B.M01
  res0 := AddMonoidHom.prodMap A.res0 B.res0
  res1 := AddMonoidHom.prodMap A.res1 B.res1
  loc0 := by
    refine ⟨fun r m => Prod.ext (A.loc0.1 r m.1) (B.loc0.1 r m.2), ?_, ?_⟩
    · intro n
      obtain ⟨d1, m1, h1⟩ := A.loc0.2.1 n.1
      obtain ⟨d2, m2, h2⟩ := B.loc0.2.1 n.2
      refine ⟨d1 + d2, ((Polynomial.X : Polynomial k) ^ d2 • m1,
        (Polynomial.X : Polynomial k) ^ d1 • m2), Prod.ext ?_ ?_⟩
      · change toLaurentPos k (Polynomial.X ^ (d1 + d2)) • n.1 =
          A.res0 ((Polynomial.X : Polynomial k) ^ d2 • m1)
        rw [pow_add, mul_comm, map_mul, mul_smul, h1, A.loc0.1]
      · change toLaurentPos k (Polynomial.X ^ (d1 + d2)) • n.2 =
          B.res0 ((Polynomial.X : Polynomial k) ^ d1 • m2)
        rw [pow_add, map_mul, mul_smul, h2, B.loc0.1]
    · intro m hm
      obtain ⟨d1, h1⟩ := A.loc0.2.2 m.1 (congrArg Prod.fst hm)
      obtain ⟨d2, h2⟩ := B.loc0.2.2 m.2 (congrArg Prod.snd hm)
      refine ⟨d1 + d2, Prod.ext ?_ ?_⟩
      · change Polynomial.X ^ (d1 + d2) • m.1 = 0
        rw [pow_add, mul_comm, mul_smul, h1, smul_zero]
      · change Polynomial.X ^ (d1 + d2) • m.2 = 0
        rw [pow_add, mul_smul, h2, smul_zero]
  loc1 := by
    refine ⟨fun r m => Prod.ext (A.loc1.1 r m.1) (B.loc1.1 r m.2), ?_, ?_⟩
    · intro n
      obtain ⟨d1, m1, h1⟩ := A.loc1.2.1 n.1
      obtain ⟨d2, m2, h2⟩ := B.loc1.2.1 n.2
      refine ⟨d1 + d2, ((Polynomial.X : Polynomial k) ^ d2 • m1,
        (Polynomial.X : Polynomial k) ^ d1 • m2), Prod.ext ?_ ?_⟩
      · change toLaurentNeg k (Polynomial.X ^ (d1 + d2)) • n.1 =
          A.res1 ((Polynomial.X : Polynomial k) ^ d2 • m1)
        rw [pow_add, mul_comm, map_mul, mul_smul, h1, A.loc1.1]
      · change toLaurentNeg k (Polynomial.X ^ (d1 + d2)) • n.2 =
          B.res1 ((Polynomial.X : Polynomial k) ^ d1 • m2)
        rw [pow_add, map_mul, mul_smul, h2, B.loc1.1]
    · intro m hm
      obtain ⟨d1, h1⟩ := A.loc1.2.2 m.1 (congrArg Prod.fst hm)
      obtain ⟨d2, h2⟩ := B.loc1.2.2 m.2 (congrArg Prod.snd hm)
      refine ⟨d1 + d2, Prod.ext ?_ ?_⟩
      · change Polynomial.X ^ (d1 + d2) • m.1 = 0
        rw [pow_add, mul_comm, mul_smul, h1, smul_zero]
      · change Polynomial.X ^ (d1 + d2) • m.2 = 0
        rw [pow_add, mul_smul, h2, smul_zero]

/-- Helper: horizontal positive localization on `B00 k → Bh k`. -/
lemma isLocAlong_hPos_shift (a : ℤ) :
    IsLocAlong (M := B00 k) (N := Bh k) (hPos k) (Polynomial.C Polynomial.X)
      { toFun := fun f => Polynomial.C (LaurentPolynomial.T (-a)) * hPos k f
        map_zero' := by simp
        map_add' := fun x y => by rw [map_add, mul_add] } := by
  refine ⟨?_, ?_, ?_⟩
  · intro r f
    change Polynomial.C (LaurentPolynomial.T (-a)) * hPos k (r * f) =
      hPos k r * (Polynomial.C (LaurentPolynomial.T (-a)) * hPos k f)
    rw [map_mul]; ring
  · intro g
    classical
    -- Clear x-denominators across all finitely many t-coefficients of C (T a) * g
    let g' : Bh k := Polynomial.C (LaurentPolynomial.T a) * g
    have hcoeff : ∀ n : ℕ, ∃ (d : ℕ) (p : Polynomial k),
        LaurentPolynomial.T (d : ℤ) * g'.coeff n = toLaurentPos k p :=
      fun n => exists_pos_shift_toLaurentPos (g'.coeff n)
    choose dn pn hpn using hcoeff
    let D : ℕ := g'.support.sup dn
    let f : B00 k := ∑ n ∈ g'.support,
      Polynomial.monomial n (Polynomial.X ^ (D - dn n) * pn n)
    refine ⟨D, f, ?_⟩
    change hPos k (Polynomial.C Polynomial.X ^ D) * g =
      Polynomial.C (LaurentPolynomial.T (-a)) * hPos k f
    apply Polynomial.ext
    intro n
    rw [Polynomial.coeff_C_mul, show hPos k (Polynomial.C Polynomial.X ^ D) =
        Polynomial.C (LaurentPolynomial.T (D : ℤ)) by
      rw [map_pow, hPos, Polynomial.coe_mapRingHom, Polynomial.map_C,
        show toLaurentPos k Polynomial.X = LaurentPolynomial.T 1 from Polynomial.toLaurent_X,
        ← map_pow, LaurentPolynomial.T_pow, mul_one]]
    rw [Polynomial.coeff_C_mul]
    have hLHS : LaurentPolynomial.T (D : ℤ) * g.coeff n =
        LaurentPolynomial.T (-a) * (LaurentPolynomial.T (D : ℤ) * g'.coeff n) := by
      rw [show g'.coeff n = LaurentPolynomial.T a * g.coeff n from Polynomial.coeff_C_mul _]
      rw [← mul_assoc, ← mul_assoc, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
      have : -a + (D : ℤ) + a = (D : ℤ) := by ring
      rw [this]
    rw [hLHS]
    congr 1
    change LaurentPolynomial.T (D : ℤ) * g'.coeff n = (Polynomial.map (toLaurentPos k) f).coeff n
    rw [Polynomial.coeff_map]
    simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hmem : n ∈ g'.support
    · rw [Finset.sum_eq_single n]
      · rw [if_pos rfl, map_mul, map_pow,
          show toLaurentPos k Polynomial.X = LaurentPolynomial.T 1 from Polynomial.toLaurent_X,
          LaurentPolynomial.T_pow, mul_one, ← hpn n, ← mul_assoc, ← LaurentPolynomial.T_add]
        have hle : dn n ≤ D := Finset.le_sup (f := dn) hmem
        have : ((D - dn n : ℕ) : ℤ) + (dn n : ℤ) = (D : ℤ) := by omega
        rw [this]
      · intro m _ hne; rw [if_neg hne]
      · intro h; exact (h hmem).elim
    · rw [Finset.sum_eq_zero, map_zero, Polynomial.notMem_support_iff.mp hmem, mul_zero]
      intro m hm; rw [if_neg (fun (heq : m = n) => hmem (heq ▸ hm))]
  · intro f hf
    refine ⟨0, ?_⟩
    have hmul : Polynomial.C (LaurentPolynomial.T a) *
        (Polynomial.C (LaurentPolynomial.T (-a)) * hPos k f) = 0 := by
      change Polynomial.C (LaurentPolynomial.T (-a)) * hPos k f = 0 at hf
      rw [hf, mul_zero]
    rw [← mul_assoc, ← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel,
      LaurentPolynomial.T_zero, map_one, one_mul] at hmul
    have hf0 : f = 0 := by
      apply Polynomial.ext
      intro n
      have := congrArg (fun g : Bh k => g.coeff n) hmul
      rw [hPos, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero] at this
      exact toLaurentPos_injective (this.trans (map_zero _).symm)
    simp [hf0]

lemma isLocAlong_hNeg :
    IsLocAlong (M := B00 k) (N := Bh k) (hNeg k) (Polynomial.C Polynomial.X)
      (hNeg k).toAddMonoidHom := by
  refine ⟨fun r f => map_mul (hNeg k) r f, ?_, ?_⟩
  · intro g
    classical
    have hcoeff : ∀ n : ℕ, ∃ (d : ℕ) (p : Polynomial k),
        LaurentPolynomial.T (-(d : ℤ)) * g.coeff n = toLaurentNeg k p :=
      fun n => exists_neg_shift_toLaurentNeg (g.coeff n)
    choose dn pn hpn using hcoeff
    let D : ℕ := g.support.sup dn
    let f : B00 k := ∑ n ∈ g.support,
      Polynomial.monomial n (Polynomial.X ^ (D - dn n) * pn n)
    refine ⟨D, f, ?_⟩
    change hNeg k (Polynomial.C Polynomial.X ^ D) * g = hNeg k f
    apply Polynomial.ext
    intro n
    rw [show hNeg k (Polynomial.C Polynomial.X ^ D) =
        Polynomial.C (LaurentPolynomial.T (-(D : ℤ))) by
      rw [map_pow, hNeg, Polynomial.coe_mapRingHom, Polynomial.map_C,
        show toLaurentNeg k Polynomial.X = LaurentPolynomial.T (-1) by simp [toLaurentNeg],
        ← map_pow, LaurentPolynomial.T_pow]; simp]
    rw [Polynomial.coeff_C_mul]
    change LaurentPolynomial.T (-(D : ℤ)) * g.coeff n = (Polynomial.map (toLaurentNeg k) f).coeff n
    rw [Polynomial.coeff_map]
    simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hmem : n ∈ g.support
    · rw [Finset.sum_eq_single n]
      · rw [if_pos rfl, map_mul, map_pow,
          show toLaurentNeg k Polynomial.X = LaurentPolynomial.T (-1) by simp [toLaurentNeg],
          LaurentPolynomial.T_pow, ← hpn n, ← mul_assoc, ← LaurentPolynomial.T_add]
        have hle : dn n ≤ D := Finset.le_sup (f := dn) hmem
        have : (D - dn n : ℕ) * (-1 : ℤ) + -(dn n : ℤ) = -(D : ℤ) := by omega
        rw [this]
      · intro m _ hne; rw [if_neg hne]
      · intro h; exact (h hmem).elim
    · rw [Finset.sum_eq_zero, map_zero, Polynomial.notMem_support_iff.mp hmem, mul_zero]
      intro m hm; rw [if_neg (fun (heq : m = n) => hmem (heq ▸ hm))]
  · intro f hf
    refine ⟨0, ?_⟩
    have hf0 : f = 0 := by
      apply Polynomial.ext
      intro n
      have := congrArg (fun g : Bh k => g.coeff n) hf
      change (hNeg k f).coeff n = (0 : Bh k).coeff n at this
      rw [hNeg, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero] at this
      exact toLaurentNeg_injective (this.trans (map_zero _).symm)
    simp [hf0]

lemma isLocAlong_vPos_shift (R : Type) [CommRing R] (b : ℤ) :
    IsLocAlong (M := Polynomial R) (N := LaurentPolynomial R)
      (toLaurentPos R) Polynomial.X
      { toFun := fun f => LaurentPolynomial.T (-b) * toLaurentPos R f
        map_zero' := by simp
        map_add' := fun x y => by rw [map_add, mul_add] } := by
  refine ⟨?_, ?_, ?_⟩
  · intro r p
    change LaurentPolynomial.T (-b) * toLaurentPos R (r * p) =
      toLaurentPos R r * (LaurentPolynomial.T (-b) * toLaurentPos R p)
    rw [map_mul]; ring
  · intro v
    obtain ⟨m, p, hp⟩ := exists_pos_shift_toLaurentPos (LaurentPolynomial.T b * v)
    refine ⟨m, p, ?_⟩
    change toLaurentPos R (Polynomial.X ^ m) * v =
      LaurentPolynomial.T (-b) * toLaurentPos R p
    rw [map_pow, show toLaurentPos R Polynomial.X = LaurentPolynomial.T 1 from
      Polynomial.toLaurent_X, LaurentPolynomial.T_pow, mul_one, ← hp, ← mul_assoc, ← mul_assoc,
      ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
    have : -b + (m : ℤ) + b = (m : ℤ) := by ring
    rw [this]
  · intro p hp
    refine ⟨0, ?_⟩
    have hmul : LaurentPolynomial.T b * (LaurentPolynomial.T (-b) * toLaurentPos R p) = 0 := by
      change LaurentPolynomial.T (-b) * toLaurentPos R p = 0 at hp
      rw [hp, mul_zero]
    rw [← mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
      one_mul] at hmul
    have hp0 : p = 0 := toLaurentPos_injective (hmul.trans (map_zero _).symm)
    simp [hp0]

lemma isLocAlong_vNeg (R : Type) [CommRing R] :
    IsLocAlong (M := Polynomial R) (N := LaurentPolynomial R)
      (toLaurentNeg R) Polynomial.X (toLaurentNeg R).toAddMonoidHom := by
  refine ⟨fun r p => map_mul (toLaurentNeg R) r p, ?_, ?_⟩
  · intro v
    obtain ⟨m, p, hp⟩ := exists_neg_shift_toLaurentNeg v
    refine ⟨m, p, ?_⟩
    change toLaurentNeg R (Polynomial.X ^ m) * v = toLaurentNeg R p
    rw [map_pow, show toLaurentNeg R Polynomial.X = LaurentPolynomial.T (-1) by simp [toLaurentNeg],
      LaurentPolynomial.T_pow]
    simpa using hp
  · intro p hp
    refine ⟨0, ?_⟩
    have hp0 : p = 0 := toLaurentNeg_injective (hp.trans (map_zero _).symm)
    simp [hp0]

lemma isLocAlong_hvFromVPos_shift (a : ℤ) :
    IsLocAlong (M := Bv k) (N := Bhv k) (hvFromVPos k) (LaurentPolynomial.C Polynomial.X)
      { toFun := fun f => LaurentPolynomial.C (LaurentPolynomial.T (-a)) * hvFromVPos k f
        map_zero' := by simp
        map_add' := fun x y => by rw [map_add, mul_add] } := by
  refine ⟨?_, ?_, ?_⟩
  · intro r f
    change LaurentPolynomial.C (LaurentPolynomial.T (-a)) * hvFromVPos k (r * f) =
      hvFromVPos k r * (LaurentPolynomial.C (LaurentPolynomial.T (-a)) * hvFromVPos k f)
    rw [map_mul]; ring
  · intro g
    classical
    let g' : Bhv k := LaurentPolynomial.C (LaurentPolynomial.T a) * g
    have hcoeff : ∀ m : ℤ, ∃ (d : ℕ) (p : Polynomial k),
        LaurentPolynomial.T (d : ℤ) * g'.coeff m = toLaurentPos k p :=
      fun m => exists_pos_shift_toLaurentPos (g'.coeff m)
    choose dm pm hpm using hcoeff
    let D : ℕ := g'.coeff.support.sup dm
    let f : Bv k := ∑ m ∈ g'.coeff.support,
      LaurentPolynomial.C (Polynomial.X ^ (D - dm m) * pm m) * LaurentPolynomial.T m
    refine ⟨D, f, ?_⟩
    change hvFromVPos k (LaurentPolynomial.C Polynomial.X ^ D) * g =
      LaurentPolynomial.C (LaurentPolynomial.T (-a)) * hvFromVPos k f
    apply LaurentPolynomial.ext
    intro m
    rw [show hvFromVPos k (LaurentPolynomial.C Polynomial.X ^ D) =
        LaurentPolynomial.C (LaurentPolynomial.T (D : ℤ)) by
      rw [map_pow, hvFromVPos, laurentMap_C,
        show toLaurentPos k Polynomial.X = LaurentPolynomial.T 1 from Polynomial.toLaurent_X,
        ← map_pow, LaurentPolynomial.T_pow, mul_one]]
    rw [lcoeff_C_mul, lcoeff_C_mul]
    have hLHS : LaurentPolynomial.T (D : ℤ) * g.coeff m =
        LaurentPolynomial.T (-a) * (LaurentPolynomial.T (D : ℤ) * g'.coeff m) := by
      rw [show g'.coeff m = LaurentPolynomial.T a * g.coeff m from lcoeff_C_mul _ _ _]
      rw [← mul_assoc, ← mul_assoc, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
      have : -a + (D : ℤ) + a = (D : ℤ) := by ring
      rw [this]
    rw [hLHS]
    congr 1
    rw [hvFromVPos, laurentMap_coeff]
    simp only [f, lcoeff_sum, lcoeff_C_mul_T]
    by_cases hmem : m ∈ g'.coeff.support
    · rw [Finset.sum_eq_single m]
      · rw [if_pos rfl, map_mul, map_pow,
          show toLaurentPos k Polynomial.X = LaurentPolynomial.T 1 from Polynomial.toLaurent_X,
          LaurentPolynomial.T_pow, mul_one, ← hpm m, ← mul_assoc, ← LaurentPolynomial.T_add]
        have hle : dm m ≤ D := Finset.le_sup (f := dm) hmem
        have : ((D - dm m : ℕ) : ℤ) + (dm m : ℤ) = (D : ℤ) := by omega
        rw [this]
      · intro l _ hne; rw [if_neg hne]
      · intro h; exact (h hmem).elim
    · rw [Finset.sum_eq_zero, map_zero, Finsupp.notMem_support_iff.mp hmem, mul_zero]
      intro l hl; rw [if_neg (fun (heq : l = m) => hmem (heq ▸ hl))]
  · intro f hf
    refine ⟨0, ?_⟩
    have hmul : LaurentPolynomial.C (LaurentPolynomial.T a) *
        (LaurentPolynomial.C (LaurentPolynomial.T (-a)) * hvFromVPos k f) = 0 := by
      change LaurentPolynomial.C (LaurentPolynomial.T (-a)) * hvFromVPos k f = 0 at hf
      rw [hf, mul_zero]
    rw [← mul_assoc, ← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel,
      LaurentPolynomial.T_zero, map_one, one_mul] at hmul
    have hf0 : f = 0 := by
      apply LaurentPolynomial.ext
      intro m
      have := congrArg (fun g : Bhv k => g.coeff m) hmul
      rw [hvFromVPos, laurentMap_coeff, lcoeff_zero] at this
      exact toLaurentPos_injective (this.trans (map_zero _).symm)
    simp [hf0]

lemma isLocAlong_hvFromVNeg :
    IsLocAlong (M := Bv k) (N := Bhv k) (hvFromVNeg k) (LaurentPolynomial.C Polynomial.X)
      (hvFromVNeg k).toAddMonoidHom := by
  refine ⟨fun r f => map_mul (hvFromVNeg k) r f, ?_, ?_⟩
  · intro g
    classical
    have hcoeff : ∀ m : ℤ, ∃ (d : ℕ) (p : Polynomial k),
        LaurentPolynomial.T (-(d : ℤ)) * g.coeff m = toLaurentNeg k p :=
      fun m => exists_neg_shift_toLaurentNeg (g.coeff m)
    choose dm pm hpm using hcoeff
    let D : ℕ := g.coeff.support.sup dm
    let f : Bv k := ∑ m ∈ g.coeff.support,
      LaurentPolynomial.C (Polynomial.X ^ (D - dm m) * pm m) * LaurentPolynomial.T m
    refine ⟨D, f, ?_⟩
    change hvFromVNeg k (LaurentPolynomial.C Polynomial.X ^ D) * g = hvFromVNeg k f
    apply LaurentPolynomial.ext
    intro m
    rw [show hvFromVNeg k (LaurentPolynomial.C Polynomial.X ^ D) =
        LaurentPolynomial.C (LaurentPolynomial.T (-(D : ℤ))) by
      rw [map_pow, hvFromVNeg, laurentMap_C,
        show toLaurentNeg k Polynomial.X = LaurentPolynomial.T (-1) by simp [toLaurentNeg],
        ← map_pow, LaurentPolynomial.T_pow]; simp]
    rw [lcoeff_C_mul, hvFromVNeg, laurentMap_coeff]
    simp only [f, lcoeff_sum, lcoeff_C_mul_T]
    by_cases hmem : m ∈ g.coeff.support
    · rw [Finset.sum_eq_single m]
      · rw [if_pos rfl, map_mul, map_pow,
          show toLaurentNeg k Polynomial.X = LaurentPolynomial.T (-1) by simp [toLaurentNeg],
          LaurentPolynomial.T_pow, ← hpm m, ← mul_assoc, ← LaurentPolynomial.T_add]
        have hle : dm m ≤ D := Finset.le_sup (f := dm) hmem
        have : (D - dm m : ℕ) * (-1 : ℤ) + -(dm m : ℤ) = -(D : ℤ) := by omega
        rw [this]
      · intro l _ hne; rw [if_neg hne]
      · intro h; exact (h hmem).elim
    · rw [Finset.sum_eq_zero, map_zero, Finsupp.notMem_support_iff.mp hmem, mul_zero]
      intro l hl; rw [if_neg (fun (heq : l = m) => hmem (heq ▸ hl))]
  · intro f hf
    refine ⟨0, ?_⟩
    have hf0 : f = 0 := by
      apply LaurentPolynomial.ext
      intro m
      have := congrArg (fun g : Bhv k => g.coeff m) hf
      change (hvFromVNeg k f).coeff m = (0 : Bhv k).coeff m at this
      rw [hvFromVNeg, laurentMap_coeff, lcoeff_zero] at this
      exact toLaurentNeg_injective (this.trans (map_zero _).symm)
    simp [hf0]

/-- Line bundle `O(a, b) = O_X(a) ⊠ O_S(b)` on `ℙ¹_k × ℙ¹_k`. -/
noncomputable def lineP1P1 (a b : ℤ) : CohP1P1 k where
  M00 := B00 k
  M10 := B00 k
  M01 := B00 k
  M11 := B00 k
  Mh0 := Bh k
  Mh1 := Bh k
  Mv0 := Bv k
  Mv1 := Bv k
  Mhv := Bhv k
  rh00 := { toFun := fun f => Polynomial.C (LaurentPolynomial.T (-a)) * hPos k f
            map_zero' := by simp
            map_add' := fun x y => by rw [map_add, mul_add] }
  rh10 := (hNeg k).toAddMonoidHom
  rh01 := { toFun := fun f => Polynomial.C (LaurentPolynomial.T (-a)) * hPos k f
            map_zero' := by simp
            map_add' := fun x y => by rw [map_add, mul_add] }
  rh11 := (hNeg k).toAddMonoidHom
  rv00 := { toFun := fun f => LaurentPolynomial.T (-b) * vPos k f
            map_zero' := by simp
            map_add' := fun x y => by rw [map_add, mul_add] }
  rv01 := (vNeg k).toAddMonoidHom
  rv10 := { toFun := fun f => LaurentPolynomial.T (-b) * vPos k f
            map_zero' := by simp
            map_add' := fun x y => by rw [map_add, mul_add] }
  rv11 := (vNeg k).toAddMonoidHom
  rhvH0 := { toFun := fun f => LaurentPolynomial.T (-b) * hvFromHPos k f
             map_zero' := by simp
             map_add' := fun x y => by rw [map_add, mul_add] }
  rhvH1 := (hvFromHNeg k).toAddMonoidHom
  rhvV0 := { toFun := fun f => LaurentPolynomial.C (LaurentPolynomial.T (-a)) * hvFromVPos k f
             map_zero' := by simp
             map_add' := fun x y => by rw [map_add, mul_add] }
  rhvV1 := (hvFromVNeg k).toAddMonoidHom
  locH00 := isLocAlong_hPos_shift k a
  locH10 := isLocAlong_hNeg k
  locH01 := isLocAlong_hPos_shift k a
  locH11 := isLocAlong_hNeg k
  locV00 := isLocAlong_vPos_shift (Polynomial k) b
  locV01 := isLocAlong_vNeg (Polynomial k)
  locV10 := isLocAlong_vPos_shift (Polynomial k) b
  locV11 := isLocAlong_vNeg (Polynomial k)
  locHVH0 := isLocAlong_vPos_shift (LaurentPolynomial k) b
  locHVH1 := isLocAlong_vNeg (LaurentPolynomial k)
  locHVV0 := isLocAlong_hvFromVPos_shift k a
  locHVV1 := isLocAlong_hvFromVNeg k
  comm00 := fun f => by
    change LaurentPolynomial.T (-b) *
        hvFromHPos k (Polynomial.C (LaurentPolynomial.T (-a)) * hPos k f) =
      LaurentPolynomial.C (LaurentPolynomial.T (-a)) *
        hvFromVPos k (LaurentPolynomial.T (-b) * vPos k f)
    rw [map_mul, map_mul, hvFromHPos, toLaurentPos, Polynomial.toLaurent_C,
      hvFromVPos, vPos, laurentMap_T, laurentMap_toLaurentPos]
    change LaurentPolynomial.T (-b) *
        (LaurentPolynomial.C (LaurentPolynomial.T (-a)) *
          toLaurentPos (LaurentPolynomial k) (Polynomial.map (toLaurentPos k) f)) = _
    ring
  comm10 := fun f => by
    change LaurentPolynomial.T (-b) * hvFromHPos k (hNeg k f) =
      hvFromVNeg k (LaurentPolynomial.T (-b) * vPos k f)
    rw [map_mul, hvFromVNeg, vPos, laurentMap_T, laurentMap_toLaurentPos]
    rfl
  comm01 := fun f => by
    change hvFromHNeg k (Polynomial.C (LaurentPolynomial.T (-a)) * hPos k f) =
      LaurentPolynomial.C (LaurentPolynomial.T (-a)) * hvFromVPos k (vNeg k f)
    rw [map_mul, hvFromHNeg,
      show toLaurentNeg (LaurentPolynomial k) (Polynomial.C (LaurentPolynomial.T (-a))) =
        LaurentPolynomial.C (LaurentPolynomial.T (-a)) from Polynomial.eval₂_C _ _,
      hvFromVPos, vNeg, laurentMap_toLaurentNeg]
    rfl
  comm11 := fun f => by
    change hvFromHNeg k (hNeg k f) = hvFromVNeg k (vNeg k f)
    rw [hvFromVNeg, vNeg, laurentMap_toLaurentNeg]
    rfl

/-- Helper: `IsLocAlong` on a product of two modules. -/
lemma isLocAlong_prod {R S M1 M2 N1 N2 : Type} [CommRing R] [CommRing S]
    [AddCommGroup M1] [Module R M1] [AddCommGroup M2] [Module R M2]
    [AddCommGroup N1] [Module S N1] [AddCommGroup N2] [Module S N2]
    {φ : R →+* S} {f : R} {r1 : M1 →+ N1} {r2 : M2 →+ N2}
    (h1 : IsLocAlong φ f r1) (h2 : IsLocAlong φ f r2) :
    IsLocAlong φ f (AddMonoidHom.prodMap r1 r2) := by
  refine ⟨fun r m => Prod.ext (h1.1 r m.1) (h2.1 r m.2), ?_, ?_⟩
  · intro n
    obtain ⟨d1, m1, hm1⟩ := h1.2.1 n.1
    obtain ⟨d2, m2, hm2⟩ := h2.2.1 n.2
    refine ⟨d1 + d2, (f ^ d2 • m1, f ^ d1 • m2), Prod.ext ?_ ?_⟩
    · change φ (f ^ (d1 + d2)) • n.1 = r1 (f ^ d2 • m1)
      rw [pow_add, mul_comm, map_mul, mul_smul, hm1, h1.1]
    · change φ (f ^ (d1 + d2)) • n.2 = r2 (f ^ d1 • m2)
      rw [pow_add, map_mul, mul_smul, hm2, h2.1]
  · intro m hm
    obtain ⟨d1, hm1⟩ := h1.2.2 m.1 (congrArg Prod.fst hm)
    obtain ⟨d2, hm2⟩ := h2.2.2 m.2 (congrArg Prod.snd hm)
    refine ⟨d1 + d2, Prod.ext ?_ ?_⟩
    · change f ^ (d1 + d2) • m.1 = 0
      rw [pow_add, mul_comm, mul_smul, hm1, smul_zero]
    · change f ^ (d1 + d2) • m.2 = 0
      rw [pow_add, mul_smul, hm2, smul_zero]

/-- Direct sum of two coherent sheaves on `ℙ¹_k × ℙ¹_k`. -/
noncomputable def sumP1P1 (A B : CohP1P1 k) : CohP1P1 k where
  M00 := A.M00 × B.M00
  M10 := A.M10 × B.M10
  M01 := A.M01 × B.M01
  M11 := A.M11 × B.M11
  Mh0 := A.Mh0 × B.Mh0
  Mh1 := A.Mh1 × B.Mh1
  Mv0 := A.Mv0 × B.Mv0
  Mv1 := A.Mv1 × B.Mv1
  Mhv := A.Mhv × B.Mhv
  rh00 := AddMonoidHom.prodMap A.rh00 B.rh00
  rh10 := AddMonoidHom.prodMap A.rh10 B.rh10
  rh01 := AddMonoidHom.prodMap A.rh01 B.rh01
  rh11 := AddMonoidHom.prodMap A.rh11 B.rh11
  rv00 := AddMonoidHom.prodMap A.rv00 B.rv00
  rv01 := AddMonoidHom.prodMap A.rv01 B.rv01
  rv10 := AddMonoidHom.prodMap A.rv10 B.rv10
  rv11 := AddMonoidHom.prodMap A.rv11 B.rv11
  rhvH0 := AddMonoidHom.prodMap A.rhvH0 B.rhvH0
  rhvH1 := AddMonoidHom.prodMap A.rhvH1 B.rhvH1
  rhvV0 := AddMonoidHom.prodMap A.rhvV0 B.rhvV0
  rhvV1 := AddMonoidHom.prodMap A.rhvV1 B.rhvV1
  locH00 := isLocAlong_prod A.locH00 B.locH00
  locH10 := isLocAlong_prod A.locH10 B.locH10
  locH01 := isLocAlong_prod A.locH01 B.locH01
  locH11 := isLocAlong_prod A.locH11 B.locH11
  locV00 := isLocAlong_prod A.locV00 B.locV00
  locV01 := isLocAlong_prod A.locV01 B.locV01
  locV10 := isLocAlong_prod A.locV10 B.locV10
  locV11 := isLocAlong_prod A.locV11 B.locV11
  locHVH0 := isLocAlong_prod A.locHVH0 B.locHVH0
  locHVH1 := isLocAlong_prod A.locHVH1 B.locHVH1
  locHVV0 := isLocAlong_prod A.locHVV0 B.locHVV0
  locHVV1 := isLocAlong_prod A.locHVV1 B.locHVV1
  comm00 := fun m => Prod.ext (A.comm00 m.1) (B.comm00 m.2)
  comm10 := fun m => Prod.ext (A.comm10 m.1) (B.comm10 m.2)
  comm01 := fun m => Prod.ext (A.comm01 m.1) (B.comm01 m.2)
  comm11 := fun m => Prod.ext (A.comm11 m.1) (B.comm11 m.2)

/-- Our concrete counterexample objects over `k`. -/
noncomputable abbrev E0 : CohP1 k := lineP1 k 0
noncomputable abbrev F0 : CohP1 k := sumP1 k (lineP1 k 0) (lineP1 k (-2))
noncomputable abbrev calF0 : CohP1P1 k := sumP1P1 k (lineP1P1 k 0 1) (lineP1P1 k (-2) 0)
noncomputable abbrev qE0 : CohP1P1 k := lineP1P1 k 0 0
noncomputable abbrev R0_0 : CohP1 k := lineP1 k 1
noncomputable abbrev R1_0 : CohP1 k := lineP1 k 0
noncomputable abbrev T0_0 : CohP1P1 k := lineP1P1 k 0 1
noncomputable abbrev T1_0 : CohP1P1 k := lineP1P1 k 0 0

lemma isLocallyFreeP1_E0 : IsLocallyFreeP1 (E0 k) :=
  ⟨1, ⟨(LinearEquiv.funUnique (Fin 1) (Polynomial k) (Polynomial k)).symm⟩,
      ⟨(LinearEquiv.funUnique (Fin 1) (Polynomial k) (Polynomial k)).symm⟩⟩

lemma isLocallyFreeP1_F0 : IsLocallyFreeP1 (F0 k) :=
  ⟨2, ⟨(LinearEquiv.finTwoArrow (Polynomial k) (Polynomial k)).symm⟩,
      ⟨(LinearEquiv.finTwoArrow (Polynomial k) (Polynomial k)).symm⟩⟩

lemma isLocallyFreeP1P1_calF0 : IsLocallyFreeP1P1 (calF0 k) :=
  ⟨2, ⟨(LinearEquiv.finTwoArrow (B00 k) (B00 k)).symm⟩,
      ⟨(LinearEquiv.finTwoArrow (B00 k) (B00 k)).symm⟩,
      ⟨(LinearEquiv.finTwoArrow (B00 k) (B00 k)).symm⟩,
      ⟨(LinearEquiv.finTwoArrow (B00 k) (B00 k)).symm⟩⟩

/-- Key 1-variable lemma: `toLaurentPos p = toLaurentNeg q ↔ ∃ c, p = C c ∧ q = C c`. -/
lemma toLaurentPos_eq_toLaurentNeg_iff {p q : Polynomial k} :
    toLaurentPos k p = toLaurentNeg k q ↔ ∃ c : k, p = Polynomial.C c ∧ q = Polynomial.C c := by
  constructor
  · intro h
    refine ⟨p.coeff 0, ?_, ?_⟩
    · ext n
      cases n with
      | zero => simp
      | succ n =>
        have h1 := congrArg (fun v : LaurentPolynomial k => v.coeff ((n + 1 : ℕ) : ℤ)) h
        rw [toLaurentPos_coeff, toLaurentNeg_coeff] at h1
        have hpos : (0 : ℤ) ≤ (n + 1 : ℕ) := by omega
        have hnpos : ¬ ((n + 1 : ℕ) : ℤ) ≤ 0 := by omega
        rw [if_pos hpos, if_neg hnpos] at h1
        simpa [Polynomial.coeff_C] using h1
    · ext n
      cases n with
      | zero =>
        have h0 := congrArg (fun v : LaurentPolynomial k => v.coeff 0) h
        simpa [toLaurentPos_coeff, toLaurentNeg_coeff] using h0.symm
      | succ n =>
        have h1 := congrArg (fun v : LaurentPolynomial k => v.coeff (-((n + 1 : ℕ) : ℤ))) h
        rw [toLaurentPos_coeff, toLaurentNeg_coeff] at h1
        have hnpos : ¬ (0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) := by omega
        have hneg : -((n + 1 : ℕ) : ℤ) ≤ 0 := by omega
        rw [if_neg hnpos, if_pos hneg] at h1
        simpa [Polynomial.coeff_C] using h1.symm
  · rintro ⟨c, rfl, rfl⟩
    ext m
    rw [toLaurentPos_coeff, toLaurentNeg_coeff]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · by_cases hpos : 0 ≤ m
      · rw [if_pos hpos, if_neg (by omega), Polynomial.coeff_C, if_neg (by omega)]
      · rw [if_neg hpos, if_pos (by omega), Polynomial.coeff_C, if_neg (by omega)]

/-- Key 1-variable lemma: `T 2 * toLaurentPos p = toLaurentNeg q ↔ p = 0 ∧ q = 0`. -/
lemma T_two_mul_toLaurentPos_eq_toLaurentNeg_iff {p q : Polynomial k} :
    LaurentPolynomial.T 2 * toLaurentPos k p = toLaurentNeg k q ↔ p = 0 ∧ q = 0 := by
  constructor
  · intro h
    constructor
    · ext n
      have h1 := congrArg (fun v : LaurentPolynomial k => v.coeff ((n + 2 : ℕ) : ℤ)) h
      rw [coeff_T_mul, toLaurentPos_coeff, toLaurentNeg_coeff] at h1
      have hpos : (0 : ℤ) ≤ ((n + 2 : ℕ) : ℤ) - 2 := by omega
      have hnpos : ¬ ((n + 2 : ℕ) : ℤ) ≤ 0 := by omega
      rw [if_pos hpos, if_neg hnpos] at h1
      have hto : (((n + 2 : ℕ) : ℤ) - 2).toNat = n := by omega
      rw [hto] at h1; simpa using h1
    · ext n
      have h1 := congrArg (fun v : LaurentPolynomial k => v.coeff (-(n : ℤ))) h
      rw [coeff_T_mul, toLaurentPos_coeff, toLaurentNeg_coeff] at h1
      have hnpos : ¬ (0 : ℤ) ≤ -(n : ℤ) - 2 := by omega
      have hneg : -(n : ℤ) ≤ 0 := by omega
      rw [if_neg hnpos, if_pos hneg] at h1
      have hto : (-(-(n : ℤ))).toNat = n := by omega
      rw [hto] at h1; simpa using h1.symm
  · rintro ⟨rfl, rfl⟩; simp

/-- Every `v : k[T, T⁻¹]` splits as `toLaurentPos p - toLaurentNeg q`. -/
lemma exists_split_deg0 (v : LaurentPolynomial k) :
    ∃ (p q : Polynomial k), toLaurentPos k p - toLaurentNeg k q = v := by
  classical
  let p : Polynomial k :=
    ∑ m ∈ v.coeff.support.filter (0 ≤ ·), Polynomial.monomial m.toNat (v.coeff m)
  let q : Polynomial k :=
    ∑ m ∈ v.coeff.support.filter (· < 0), Polynomial.monomial (-m).toNat (-v.coeff m)
  refine ⟨p, q, ?_⟩
  ext n
  rw [lcoeff_sub, toLaurentPos_coeff, toLaurentNeg_coeff]
  by_cases hn : 0 ≤ n
  · rw [if_pos hn]
    have hq0 : (if n ≤ 0 then q.coeff (-n).toNat else 0) = 0 := by
      split_ifs with hle
      · have hn0 : n = 0 := le_antisymm hle hn
        subst hn0
        simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        refine Finset.sum_eq_zero fun m hm => ?_
        have hlt : m < 0 := (Finset.mem_filter.mp hm).2
        rw [if_neg (by omega)]
      · rfl
    rw [hq0, sub_zero]
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hmem : n ∈ v.coeff.support
    · rw [Finset.sum_eq_single n]
      · simp
      · intro m hm hne
        have hm0 : 0 ≤ m := (Finset.mem_filter.mp hm).2
        rw [if_neg (by omega)]
      · intro h; exact (h (Finset.mem_filter.mpr ⟨hmem, hn⟩)).elim
    · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hmem]
      intro m hm
      have hm0 : 0 ≤ m := (Finset.mem_filter.mp hm).2
      rw [if_neg (fun (heq : m.toNat = n.toNat) =>
        hmem ((show m = n by omega) ▸ (Finset.mem_filter.mp hm).1))]
  · rw [if_neg hn, if_pos (by omega), zero_sub]
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hmem : n ∈ v.coeff.support
    · rw [Finset.sum_eq_single n]
      · simp
      · intro m hm hne
        have hm0 : m < 0 := (Finset.mem_filter.mp hm).2
        rw [if_neg (by omega)]
      · intro h; exact (h (Finset.mem_filter.mpr ⟨hmem, by omega⟩)).elim
    · rw [Finset.sum_eq_zero, neg_zero, Finsupp.notMem_support_iff.mp hmem]
      intro m hm
      have hm0 : m < 0 := (Finset.mem_filter.mp hm).2
      rw [if_neg (fun (heq : (-m).toNat = (-n).toNat) =>
        hmem ((show m = n by omega) ▸ (Finset.mem_filter.mp hm).1))]

/-- Every `v : k[T, T⁻¹]` with `v.coeff 1 = 0` splits as `T 2 * toLaurentPos p - toLaurentNeg q`. -/
lemma exists_split_degNeg2_iff (v : LaurentPolynomial k) :
    (∃ (p q : Polynomial k), LaurentPolynomial.T 2 * toLaurentPos k p - toLaurentNeg k q = v) ↔
      v.coeff 1 = 0 := by
  constructor
  · rintro ⟨p, q, rfl⟩
    rw [lcoeff_sub, coeff_T_mul, toLaurentPos_coeff, toLaurentNeg_coeff]
    simp
  · intro hv1
    classical
    let p : Polynomial k :=
      ∑ m ∈ v.coeff.support.filter (2 ≤ ·), Polynomial.monomial (m - 2).toNat (v.coeff m)
    let q : Polynomial k :=
      ∑ m ∈ v.coeff.support.filter (· ≤ 0), Polynomial.monomial (-m).toNat (-v.coeff m)
    refine ⟨p, q, ?_⟩
    ext n
    rw [lcoeff_sub, coeff_T_mul, toLaurentPos_coeff, toLaurentNeg_coeff]
    by_cases hn2 : 2 ≤ n
    · rw [if_pos (by omega), if_neg (by omega), sub_zero]
      simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hmem : n ∈ v.coeff.support
      · rw [Finset.sum_eq_single n]
        · simp
        · intro m hm hne
          have hm2 : 2 ≤ m := (Finset.mem_filter.mp hm).2
          rw [if_neg (by omega)]
        · intro h; exact (h (Finset.mem_filter.mpr ⟨hmem, hn2⟩)).elim
      · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hmem]
        intro m hm
        have hm2 : 2 ≤ m := (Finset.mem_filter.mp hm).2
        rw [if_neg (fun (heq : (m - 2).toNat = (n - 2).toNat) =>
          hmem ((show m = n by omega) ▸ (Finset.mem_filter.mp hm).1))]
    · by_cases hn0 : n ≤ 0
      · rw [if_neg (by omega), if_pos hn0, zero_sub]
        simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        by_cases hmem : n ∈ v.coeff.support
        · rw [Finset.sum_eq_single n]
          · simp
          · intro m hm hne
            have hm0 : m ≤ 0 := (Finset.mem_filter.mp hm).2
            rw [if_neg (by omega)]
          · intro h; exact (h (Finset.mem_filter.mpr ⟨hmem, hn0⟩)).elim
        · rw [Finset.sum_eq_zero, neg_zero, Finsupp.notMem_support_iff.mp hmem]
          intro m hm
          have hm0 : m ≤ 0 := (Finset.mem_filter.mp hm).2
          rw [if_neg (fun (heq : (-m).toNat = (-n).toNat) =>
            hmem ((show m = n by omega) ▸ (Finset.mem_filter.mp hm).1))]
      · have hn1 : n = 1 := by omega
        subst hn1
        simp [hv1]

lemma hasRHomKPlusKShift_E0_F0 : HasRHomKPlusKShift (E0 k) (F0 k) := by
  refine ⟨F0 k, ?_, ?_, ?_⟩
  · -- IsInternalHomP1 E0 F0 F0
    refine ⟨(LinearMap.ringLmapEquivSelf (Polynomial k) (Polynomial k) (F0 k).M0).symm,
            (LinearMap.ringLmapEquivSelf (Polynomial k) (Polynomial k) (F0 k).M1).symm,
            (LinearMap.ringLmapEquivSelf (LaurentPolynomial k) (LaurentPolynomial k)
              (F0 k).M01).symm, ?_, ?_⟩
    · intro h (m : Polynomial k)
      change (LaurentPolynomial.T (-0) * toLaurentPos k m) • (F0 k).res0 h =
        (F0 k).res0 (m • h)
      simp only [neg_zero, LaurentPolynomial.T_zero, one_mul]
      exact ((F0 k).loc0.1 m h).symm
    · intro h (m : Polynomial k)
      change toLaurentNeg k m • (F0 k).res1 h = (F0 k).res1 (m • h)
      exact ((F0 k).loc1.1 m h).symm
  · -- finrank k (cechH0 F0) = 1
    let toH0 : k → cechH0 (F0 k) := fun c =>
      ⟨((Polynomial.C c, (0 : Polynomial k)), (Polynomial.C c, (0 : Polynomial k))), by
        rw [LinearMap.mem_ker]
        refine Prod.ext ?_ ?_
        · change (LaurentPolynomial.T (-0) * toLaurentPos k (Polynomial.C c)) -
            toLaurentNeg k (Polynomial.C c) = 0
          simp [toLaurentPos, toLaurentNeg]
        · change (LaurentPolynomial.T (-(-2)) * toLaurentPos k 0) - toLaurentNeg k 0 = 0
          simp⟩
    let e : k ≃ₗ[k] cechH0 (F0 k) :=
      LinearEquiv.ofBijective
        { toFun := toH0
          map_add' := fun a b => by
            apply Subtype.ext
            refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
            · change Polynomial.C (a + b) = Polynomial.C a + Polynomial.C b; exact map_add _ _ _
            · change (0 : Polynomial k) = 0 + 0; simp
            · change Polynomial.C (a + b) = Polynomial.C a + Polynomial.C b; exact map_add _ _ _
            · change (0 : Polynomial k) = 0 + 0; simp
          map_smul' := fun a b => by
            apply Subtype.ext
            refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
            · change Polynomial.C (a * b) = a • Polynomial.C b
              rw [Polynomial.smul_eq_C_mul, map_mul]
            · change (0 : Polynomial k) = a • (0 : Polynomial k); simp
            · change Polynomial.C (a * b) = a • Polynomial.C b
              rw [Polynomial.smul_eq_C_mul, map_mul]
            · change (0 : Polynomial k) = a • (0 : Polynomial k); simp }
        ⟨fun a b h => by
          have h1 : (toH0 a).1.1.1 = (toH0 b).1.1.1 := congrArg (fun x => x.1.1.1) h
          have h0 := congrArg (fun p : Polynomial k => p.coeff 0) h1
          simpa [toH0] using h0,
         fun ⟨⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩, hmem⟩ => by
          rw [LinearMap.mem_ker] at hmem
          have h1 : toLaurentPos k p1 = toLaurentNeg k q1 := by
            have := congrArg Prod.fst hmem
            change LaurentPolynomial.T (-0) * toLaurentPos k p1 - toLaurentNeg k q1 = 0 at this
            simp only [neg_zero, LaurentPolynomial.T_zero, one_mul] at this
            exact sub_eq_zero.mp this
          have h2 : LaurentPolynomial.T 2 * toLaurentPos k p2 = toLaurentNeg k q2 := by
            have := congrArg Prod.snd hmem
            change LaurentPolynomial.T (-(-2)) * toLaurentPos k p2 - toLaurentNeg k q2 = 0 at this
            simp only [neg_neg] at this
            exact sub_eq_zero.mp this
          obtain ⟨c, rfl, rfl⟩ := (toLaurentPos_eq_toLaurentNeg_iff k).mp h1
          obtain ⟨rfl, rfl⟩ := (T_two_mul_toLaurentPos_eq_toLaurentNeg_iff k).mp h2
          exact ⟨c, rfl⟩⟩
    rw [← e.finrank_eq, Module.finrank_self]
  · -- finrank k (cechH1 F0) = 1
    let φ0 : (LaurentPolynomial k × LaurentPolynomial k) →ₗ[k] k :=
      { toFun := fun v => v.2.coeff 1
        map_add' := fun a b => lcoeff_add a.2 b.2 1
        map_smul' := fun c a => by
          change (c • a.2).coeff 1 = c * a.2.coeff 1
          rw [LaurentPolynomial.smul_eq_C_mul]
          exact lcoeff_C_mul c a.2 1 }
    let φ : (F0 k).M01 →ₗ[k] k := φ0
    have hker : LinearMap.ker φ = LinearMap.range (cechDiffP1 (F0 k)) := by
      apply SetLike.ext
      rintro ⟨(v1 : LaurentPolynomial k), (v2 : LaurentPolynomial k)⟩
      change v2.coeff 1 = 0 ↔
        ∃ x : (F0 k).M0 × (F0 k).M1, (F0 k).res0 x.1 - (F0 k).res1 x.2 = (v1, v2)
      constructor
      · intro hv2
        obtain ⟨p1, q1, h1⟩ := exists_split_deg0 k v1
        obtain ⟨p2, q2, h2⟩ := (exists_split_degNeg2_iff k v2).mpr hv2
        refine ⟨((p1, p2), (q1, q2)), Prod.ext ?_ ?_⟩
        · change LaurentPolynomial.T (-0) * toLaurentPos k p1 - toLaurentNeg k q1 = v1
          simpa using h1
        · change LaurentPolynomial.T (-(-2)) * toLaurentPos k p2 - toLaurentNeg k q2 = v2
          simpa using h2
      · rintro ⟨⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩, h⟩
        have h2 := congrArg Prod.snd h
        change LaurentPolynomial.T (-(-2)) * toLaurentPos k p2 - toLaurentNeg k q2 = v2 at h2
        exact (exists_split_degNeg2_iff k v2).mp ⟨p2, q2, by simpa using h2⟩
    have hsurj : Function.Surjective φ := fun c =>
      ⟨((0 : LaurentPolynomial k), LaurentPolynomial.C c * LaurentPolynomial.T 1), by
        change (LaurentPolynomial.C c * LaurentPolynomial.T 1).coeff 1 = c
        rw [lcoeff_C_mul_T, if_pos rfl]⟩
    let e : cechH1 (F0 k) ≃ₗ[k] k :=
      (Submodule.quotEquivOfEq _ _ hker.symm).trans
        (φ.quotKerEquivOfSurjective hsurj)
    rw [e.finrank_eq, Module.finrank_self]

lemma isFiberAt_calF0 (s : P1Point k) : IsFiberAt (calF0 k) s (F0 k) := by
  cases s with
  | affine a =>
    let ev0 := Polynomial.evalRingHom (Polynomial.C a)
    let ev01 := Polynomial.evalRingHom (LaurentPolynomial.C a)
    have hpos_ev : ∀ f : B00 k, toLaurentPos k (ev0 f) = ev01 (hPos k f) := fun f => by
      change toLaurentPos k (Polynomial.eval (Polynomial.C a) f) =
        Polynomial.eval (LaurentPolynomial.C a) (Polynomial.map (toLaurentPos k) f)
      rw [map_eval_eq (toLaurentPos k) (Polynomial.C a) f, toLaurentPos, Polynomial.toLaurent_C]
    have hneg_ev : ∀ f : B00 k, toLaurentNeg k (ev0 f) = ev01 (hNeg k f) := fun f => by
      change toLaurentNeg k (Polynomial.eval (Polynomial.C a) f) =
        Polynomial.eval (LaurentPolynomial.C a) (Polynomial.map (toLaurentNeg k) f)
      rw [map_eval_eq (toLaurentNeg k) (Polynomial.C a) f]
      congr 1
      exact Polynomial.eval₂_C _ _
    refine ⟨AddMonoidHom.prodMap ev0.toAddMonoidHom ev0.toAddMonoidHom,
            AddMonoidHom.prodMap ev0.toAddMonoidHom ev0.toAddMonoidHom,
            AddMonoidHom.prodMap ev01.toAddMonoidHom ev01.toAddMonoidHom,
            isBaseChangeAlong_prod ev0, isBaseChangeAlong_prod ev0,
            isBaseChangeAlong_prod ev01, ?_, ?_⟩
    · rintro ⟨(f1 : B00 k), (f2 : B00 k)⟩
      refine Prod.ext ?_ ?_
      · change LaurentPolynomial.T (-0) * toLaurentPos k (ev0 f1) =
          ev01 (Polynomial.C (LaurentPolynomial.T (-0)) * hPos k f1)
        rw [map_mul, show ev01 (Polynomial.C (LaurentPolynomial.T (-0))) =
          LaurentPolynomial.T (-0) from Polynomial.eval_C, hpos_ev]
      · change LaurentPolynomial.T (-(-2)) * toLaurentPos k (ev0 f2) =
          ev01 (Polynomial.C (LaurentPolynomial.T (-(-2))) * hPos k f2)
        rw [map_mul, show ev01 (Polynomial.C (LaurentPolynomial.T (-(-2)))) =
          LaurentPolynomial.T (-(-2)) from Polynomial.eval_C, hpos_ev]
    · rintro ⟨(f1 : B00 k), (f2 : B00 k)⟩
      exact Prod.ext (hneg_ev f1) (hneg_ev f2)
  | infty =>
    let ev0 := Polynomial.evalRingHom (0 : Polynomial k)
    let ev01 := Polynomial.evalRingHom (0 : LaurentPolynomial k)
    have hpos_ev : ∀ f : B00 k, toLaurentPos k (ev0 f) = ev01 (hPos k f) := fun f => by
      change toLaurentPos k (Polynomial.eval 0 f) =
        Polynomial.eval 0 (Polynomial.map (toLaurentPos k) f)
      rw [map_eval_eq (toLaurentPos k) 0 f, map_zero]
    have hneg_ev : ∀ f : B00 k, toLaurentNeg k (ev0 f) = ev01 (hNeg k f) := fun f => by
      change toLaurentNeg k (Polynomial.eval 0 f) =
        Polynomial.eval 0 (Polynomial.map (toLaurentNeg k) f)
      rw [map_eval_eq (toLaurentNeg k) 0 f, map_zero]
    refine ⟨AddMonoidHom.prodMap ev0.toAddMonoidHom ev0.toAddMonoidHom,
            AddMonoidHom.prodMap ev0.toAddMonoidHom ev0.toAddMonoidHom,
            AddMonoidHom.prodMap ev01.toAddMonoidHom ev01.toAddMonoidHom,
            isBaseChangeAlong_prod ev0, isBaseChangeAlong_prod ev0,
            isBaseChangeAlong_prod ev01, ?_, ?_⟩
    · rintro ⟨(f1 : B00 k), (f2 : B00 k)⟩
      refine Prod.ext ?_ ?_
      · change LaurentPolynomial.T (-0) * toLaurentPos k (ev0 f1) =
          ev01 (Polynomial.C (LaurentPolynomial.T (-0)) * hPos k f1)
        rw [map_mul, show ev01 (Polynomial.C (LaurentPolynomial.T (-0))) =
          LaurentPolynomial.T (-0) from Polynomial.eval_C, hpos_ev]
      · change LaurentPolynomial.T (-(-2)) * toLaurentPos k (ev0 f2) =
          ev01 (Polynomial.C (LaurentPolynomial.T (-(-2))) * hPos k f2)
        rw [map_mul, show ev01 (Polynomial.C (LaurentPolynomial.T (-(-2)))) =
          LaurentPolynomial.T (-(-2)) from Polynomial.eval_C, hpos_ev]
    · rintro ⟨(f1 : B00 k), (f2 : B00 k)⟩
      exact Prod.ext (hneg_ev f1) (hneg_ev f2)

lemma isPullbackQ_E0 : IsPullbackQ (E0 k) (qE0 k) := by
  refine ⟨(qRingMap k).toAddMonoidHom, (qRingMap k).toAddMonoidHom,
          (qRingMap k).toAddMonoidHom, (qRingMap k).toAddMonoidHom,
          (Polynomial.C : LaurentPolynomial k →+* Bh k).toAddMonoidHom,
          (Polynomial.C : LaurentPolynomial k →+* Bh k).toAddMonoidHom,
          (LaurentPolynomial.C : Polynomial k →+* Bv k).toAddMonoidHom,
          (LaurentPolynomial.C : Polynomial k →+* Bv k).toAddMonoidHom,
          (LaurentPolynomial.C : LaurentPolynomial k →+* Bhv k).toAddMonoidHom,
          isBaseChangeAlong_ringHom _, isBaseChangeAlong_ringHom _,
          isBaseChangeAlong_ringHom _, isBaseChangeAlong_ringHom _,
          isBaseChangeAlong_ringHom _, isBaseChangeAlong_ringHom _,
          isBaseChangeAlong_ringHom _, isBaseChangeAlong_ringHom _,
          isBaseChangeAlong_ringHom _,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro (m : Polynomial k)
    change Polynomial.C (LaurentPolynomial.T (-0)) * hPos k (Polynomial.C m) =
      Polynomial.C (LaurentPolynomial.T (-0) * toLaurentPos k m)
    simp [hPos, Polynomial.map_C]
  · intro (m : Polynomial k)
    change hNeg k (Polynomial.C m) = Polynomial.C (toLaurentNeg k m)
    simp [hNeg, Polynomial.map_C]
  · intro (m : Polynomial k)
    change Polynomial.C (LaurentPolynomial.T (-0)) * hPos k (Polynomial.C m) =
      Polynomial.C (LaurentPolynomial.T (-0) * toLaurentPos k m)
    simp [hPos, Polynomial.map_C]
  · intro (m : Polynomial k)
    change hNeg k (Polynomial.C m) = Polynomial.C (toLaurentNeg k m)
    simp [hNeg, Polynomial.map_C]
  · intro (m : Polynomial k)
    change LaurentPolynomial.T (-0) * vPos k (Polynomial.C m) = LaurentPolynomial.C m
    simp [vPos, toLaurentPos]
  · intro (m : Polynomial k)
    change vNeg k (Polynomial.C m) = LaurentPolynomial.C m
    simp [vNeg, toLaurentNeg, Polynomial.eval₂_C]
  · intro (m : Polynomial k)
    change LaurentPolynomial.T (-0) * vPos k (Polynomial.C m) = LaurentPolynomial.C m
    simp [vPos, toLaurentPos]
  · intro (m : Polynomial k)
    change vNeg k (Polynomial.C m) = LaurentPolynomial.C m
    simp [vNeg, toLaurentNeg, Polynomial.eval₂_C]
  · intro (m : LaurentPolynomial k)
    change LaurentPolynomial.T (-0) * hvFromHPos k (Polynomial.C m) = LaurentPolynomial.C m
    simp [hvFromHPos, toLaurentPos]
  · intro (m : LaurentPolynomial k)
    change hvFromHNeg k (Polynomial.C m) = LaurentPolynomial.C m
    simp [hvFromHNeg, toLaurentNeg, Polynomial.eval₂_C]

lemma isInternalHomP1P1_qE0_calF0 : IsInternalHomP1P1 (qE0 k) (calF0 k) (calF0 k) := by
  refine ⟨(LinearMap.ringLmapEquivSelf (B00 k) (B00 k) (calF0 k).M00).symm,
          (LinearMap.ringLmapEquivSelf (B00 k) (B00 k) (calF0 k).M10).symm,
          (LinearMap.ringLmapEquivSelf (B00 k) (B00 k) (calF0 k).M01).symm,
          (LinearMap.ringLmapEquivSelf (B00 k) (B00 k) (calF0 k).M11).symm,
          (LinearMap.ringLmapEquivSelf (Bh k) (Bh k) (calF0 k).Mh0).symm,
          (LinearMap.ringLmapEquivSelf (Bh k) (Bh k) (calF0 k).Mh1).symm,
          (LinearMap.ringLmapEquivSelf (Bv k) (Bv k) (calF0 k).Mv0).symm,
          (LinearMap.ringLmapEquivSelf (Bv k) (Bv k) (calF0 k).Mv1).symm,
          (LinearMap.ringLmapEquivSelf (Bhv k) (Bhv k) (calF0 k).Mhv).symm,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h (a : B00 k)
    change (Polynomial.C (LaurentPolynomial.T (-0)) * hPos k a) • (calF0 k).rh00 h =
      (calF0 k).rh00 (a • h)
    simp only [neg_zero, LaurentPolynomial.T_zero, map_one, one_mul]
    exact ((calF0 k).locH00.1 a h).symm
  · intro h (a : B00 k)
    exact ((calF0 k).locH10.1 a h).symm
  · intro h (a : B00 k)
    change (Polynomial.C (LaurentPolynomial.T (-0)) * hPos k a) • (calF0 k).rh01 h =
      (calF0 k).rh01 (a • h)
    simp only [neg_zero, LaurentPolynomial.T_zero, map_one, one_mul]
    exact ((calF0 k).locH01.1 a h).symm
  · intro h (a : B00 k)
    exact ((calF0 k).locH11.1 a h).symm
  · intro h (a : B00 k)
    change (LaurentPolynomial.T (-0) * vPos k a) • (calF0 k).rv00 h = (calF0 k).rv00 (a • h)
    simp only [neg_zero, LaurentPolynomial.T_zero, one_mul]
    exact ((calF0 k).locV00.1 a h).symm
  · intro h (a : B00 k)
    exact ((calF0 k).locV01.1 a h).symm
  · intro h (a : B00 k)
    change (LaurentPolynomial.T (-0) * vPos k a) • (calF0 k).rv10 h = (calF0 k).rv10 (a • h)
    simp only [neg_zero, LaurentPolynomial.T_zero, one_mul]
    exact ((calF0 k).locV10.1 a h).symm
  · intro h (a : B00 k)
    exact ((calF0 k).locV11.1 a h).symm
  · intro h (a : Bh k)
    change (LaurentPolynomial.T (-0) * hvFromHPos k a) • (calF0 k).rhvH0 h =
      (calF0 k).rhvH0 (a • h)
    simp only [neg_zero, LaurentPolynomial.T_zero, one_mul]
    exact ((calF0 k).locHVH0.1 a h).symm
  · intro h (a : Bh k)
    exact ((calF0 k).locHVH1.1 a h).symm

lemma isPullbackPi_lineP1 (b : ℤ) : IsPullbackPi (lineP1 k b) (lineP1P1 k 0 b) := by
  have hhPos : ∀ m : Polynomial k, hPos k (piRingMap k m) = piRingMapH k m := fun m => by
    apply Polynomial.ext; intro n
    change (Polynomial.map (toLaurentPos k) (Polynomial.map Polynomial.C m)).coeff n =
      (Polynomial.map LaurentPolynomial.C m).coeff n
    rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_map, toLaurentPos,
      Polynomial.toLaurent_C]
  have hhNeg : ∀ m : Polynomial k, hNeg k (piRingMap k m) = piRingMapH k m := fun m => by
    apply Polynomial.ext; intro n
    change (Polynomial.map (toLaurentNeg k) (Polynomial.map Polynomial.C m)).coeff n =
      (Polynomial.map LaurentPolynomial.C m).coeff n
    rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_map]
    exact Polynomial.eval₂_C _ _
  refine ⟨(piRingMap k).toAddMonoidHom, (piRingMap k).toAddMonoidHom,
          (piRingMap k).toAddMonoidHom, (piRingMap k).toAddMonoidHom,
          (piRingMapH k).toAddMonoidHom, (piRingMapH k).toAddMonoidHom,
          (piRingMapV k).toAddMonoidHom, (piRingMapV k).toAddMonoidHom,
          (piRingMapHV k).toAddMonoidHom,
          isBaseChangeAlong_ringHom _, isBaseChangeAlong_ringHom _,
          isBaseChangeAlong_ringHom _, isBaseChangeAlong_ringHom _,
          isBaseChangeAlong_ringHom _, isBaseChangeAlong_ringHom _,
          isBaseChangeAlong_ringHom _, isBaseChangeAlong_ringHom _,
          isBaseChangeAlong_ringHom _,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro (m : Polynomial k)
    change Polynomial.C (LaurentPolynomial.T (-0)) * hPos k (piRingMap k m) = piRingMapH k m
    simp only [neg_zero, LaurentPolynomial.T_zero, map_one, one_mul, hhPos]
  · intro (m : Polynomial k); exact hhNeg m
  · intro (m : Polynomial k)
    change Polynomial.C (LaurentPolynomial.T (-0)) * hPos k (piRingMap k m) = piRingMapH k m
    simp only [neg_zero, LaurentPolynomial.T_zero, map_one, one_mul, hhPos]
  · intro (m : Polynomial k); exact hhNeg m
  · intro (m : Polynomial k)
    change LaurentPolynomial.T (-b) * vPos k (piRingMap k m) =
      piRingMapV k (LaurentPolynomial.T (-b) * toLaurentPos k m)
    rw [map_mul, piRingMapV, vPos, laurentMap_T, laurentMap_toLaurentPos]
    rfl
  · intro (m : Polynomial k)
    change vNeg k (piRingMap k m) = piRingMapV k (toLaurentNeg k m)
    rw [piRingMapV, vNeg, laurentMap_toLaurentNeg]
    rfl
  · intro (m : Polynomial k)
    change LaurentPolynomial.T (-b) * vPos k (piRingMap k m) =
      piRingMapV k (LaurentPolynomial.T (-b) * toLaurentPos k m)
    rw [map_mul, piRingMapV, vPos, laurentMap_T, laurentMap_toLaurentPos]
    rfl
  · intro (m : Polynomial k)
    change vNeg k (piRingMap k m) = piRingMapV k (toLaurentNeg k m)
    rw [piRingMapV, vNeg, laurentMap_toLaurentNeg]
    rfl
  · intro (m : LaurentPolynomial k)
    change LaurentPolynomial.C (LaurentPolynomial.T (-0)) * hvFromVPos k (piRingMapV k m) =
      piRingMapHV k m
    simp only [neg_zero, LaurentPolynomial.T_zero, map_one, one_mul]
    apply LaurentPolynomial.ext; intro n
    rw [hvFromVPos, piRingMapV, piRingMapHV, laurentMap_coeff, laurentMap_coeff, laurentMap_coeff,
      toLaurentPos, Polynomial.toLaurent_C]
  · intro (m : LaurentPolynomial k)
    change hvFromVNeg k (piRingMapV k m) = piRingMapHV k m
    apply LaurentPolynomial.ext; intro n
    rw [hvFromVNeg, piRingMapV, piRingMapHV, laurentMap_coeff, laurentMap_coeff, laurentMap_coeff]
    exact Polynomial.eval₂_C _ _

lemma isTensorP1P1_qE0 (A : CohP1P1 k) : IsTensorP1P1 A (qE0 k) A := by
  let mk {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] : M →ₗ[R] R →ₗ[R] M :=
    LinearMap.mk₂ R (fun m r => r • m)
      (fun _ _ _ => smul_add _ _ _) (fun _ _ _ => smul_comm _ _ _)
      (fun _ _ _ => add_smul _ _ _) (fun _ _ _ => mul_smul _ _ _)
  refine ⟨mk, mk, mk, mk, mk, mk, mk, mk, mk,
          isTensorOver_self_right, isTensorOver_self_right, isTensorOver_self_right,
          isTensorOver_self_right, isTensorOver_self_right, isTensorOver_self_right,
          isTensorOver_self_right, isTensorOver_self_right, isTensorOver_self_right,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a (b : B00 k)
    change A.rh00 (b • a) = (Polynomial.C (LaurentPolynomial.T (-0)) * hPos k b) • A.rh00 a
    simp only [neg_zero, LaurentPolynomial.T_zero, map_one, one_mul]
    exact A.locH00.1 b a
  · intro a (b : B00 k); exact A.locH10.1 b a
  · intro a (b : B00 k)
    change A.rh01 (b • a) = (Polynomial.C (LaurentPolynomial.T (-0)) * hPos k b) • A.rh01 a
    simp only [neg_zero, LaurentPolynomial.T_zero, map_one, one_mul]
    exact A.locH01.1 b a
  · intro a (b : B00 k); exact A.locH11.1 b a
  · intro a (b : B00 k)
    change A.rv00 (b • a) = (LaurentPolynomial.T (-0) * vPos k b) • A.rv00 a
    simp only [neg_zero, LaurentPolynomial.T_zero, one_mul]
    exact A.locV00.1 b a
  · intro a (b : B00 k); exact A.locV01.1 b a
  · intro a (b : B00 k)
    change A.rv10 (b • a) = (LaurentPolynomial.T (-0) * vPos k b) • A.rv10 a
    simp only [neg_zero, LaurentPolynomial.T_zero, one_mul]
    exact A.locV10.1 b a
  · intro a (b : B00 k); exact A.locV11.1 b a
  · intro a (b : Bh k)
    change A.rhvH0 (b • a) = (LaurentPolynomial.T (-0) * hvFromHPos k b) • A.rhvH0 a
    simp only [neg_zero, LaurentPolynomial.T_zero, one_mul]
    exact A.locHVH0.1 b a
  · intro a (b : Bh k); exact A.locHVH1.1 b a

/-- `R^0 π_* calF0 = O(1)` and `R^1 π_* calF0 = O(0)`! -/
lemma isRPushforward_calF0 : IsRPushforward (calF0 k) (R0_0 k) (R1_0 k) := by
  let j0 : Polynomial k →+ (B00 k × B00 k) × (B00 k × B00 k) :=
    { toFun := fun p => ((piRingMap k p, 0), (piRingMap k p, 0))
      map_zero' := by simp
      map_add' := fun a b => by simp [map_add] }
  let j01 : LaurentPolynomial k →+ (Bv k × Bv k) × (Bv k × Bv k) :=
    { toFun := fun p => ((piRingMapV k p, 0), (piRingMapV k p, 0))
      map_zero' := by simp
      map_add' := fun a b => by simp [map_add] }
  let coeff1Hom : LaurentPolynomial k →+ k :=
    { toFun := fun v => v.coeff 1
      map_zero' := by simp
      map_add' := fun a b => lcoeff_add a b 1 }
  let qPoly : Bh k × Bh k →+ Polynomial k :=
    { toFun := fun x =>
        ∑ n ∈ x.2.support, Polynomial.monomial n ((x.2.coeff n).coeff 1)
      map_zero' := by simp
      map_add' := fun a b => by
        ext n
        have hc (g : Bh k) :
            (∑ m ∈ g.support, Polynomial.monomial m ((g.coeff m).coeff 1)).coeff n =
              (g.coeff n).coeff 1 := by
          simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
          by_cases hmem : n ∈ g.support
          · rw [Finset.sum_eq_single n]
            · simp
            · intro m _ hne; rw [if_neg hne]
            · intro h; exact (h hmem).elim
          · rw [Finset.sum_eq_zero, Polynomial.notMem_support_iff.mp hmem,
              lcoeff_zero]
            intro m hm; rw [if_neg (fun (heq : m = n) => hmem (heq ▸ hm))]
        rw [Polynomial.coeff_add, hc, hc, hc, Prod.snd_add, Polynomial.coeff_add,
          lcoeff_add] }
  have hqPoly_coeff : ∀ (x : Bh k × Bh k) (n : ℕ),
      (qPoly x).coeff n = (x.2.coeff n).coeff 1 := by
    intro x n
    dsimp [qPoly]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hmem : n ∈ x.2.support
    · rw [Finset.sum_eq_single n]
      · simp
      · intro m _ hne; rw [if_neg hne]
      · intro h; exact (h hmem).elim
    · rw [Finset.sum_eq_zero, Polynomial.notMem_support_iff.mp hmem,
        lcoeff_zero]
      intro m hm; rw [if_neg (fun (heq : m = n) => hmem (heq ▸ hm))]
  let qLaur : Bhv k × Bhv k →+ LaurentPolynomial k :=
    { toFun := fun x =>
        ∑ m ∈ x.2.coeff.support, LaurentPolynomial.C ((x.2.coeff m).coeff 1) * LaurentPolynomial.T m
      map_zero' := by simp
      map_add' := fun a b => by
        ext m
        have hc (g : Bhv k) :
            (∑ l ∈ g.coeff.support, LaurentPolynomial.C ((g.coeff l).coeff 1) *
              LaurentPolynomial.T l).coeff m = (g.coeff m).coeff 1 := by
          simp only [lcoeff_sum, lcoeff_C_mul_T]
          by_cases hmem : m ∈ g.coeff.support
          · rw [Finset.sum_eq_single m]
            · simp
            · intro l _ hne; rw [if_neg hne]
            · intro h; exact (h hmem).elim
          · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hmem,
              lcoeff_zero]
            intro l hl; rw [if_neg (fun (heq : l = m) => hmem (heq ▸ hl))]
        rw [lcoeff_add, hc, hc, hc, Prod.snd_add, lcoeff_add,
          lcoeff_add] }
  have hqLaur_coeff : ∀ (x : Bhv k × Bhv k) (m : ℤ),
      (qLaur x).coeff m = (x.2.coeff m).coeff 1 := by
    intro x m
    dsimp [qLaur]
    simp only [lcoeff_sum, lcoeff_C_mul_T]
    by_cases hmem : m ∈ x.2.coeff.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro l _ hne; rw [if_neg hne]
      · intro h; exact (h hmem).elim
    · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hmem,
        lcoeff_zero]
      intro l hl; rw [if_neg (fun (heq : l = m) => hmem (heq ▸ hl))]
  -- Prove common kernel/cokernel lemmas for V0/V1 and V01
  have hker_poly : ∀ z : (B00 k × B00 k) × (B00 k × B00 k),
      (∃ r : Polynomial k, j0 r = z) ↔
        (Polynomial.C (LaurentPolynomial.T (-0)) * hPos k z.1.1,
         Polynomial.C (LaurentPolynomial.T (-(-2))) * hPos k z.1.2) =
        (hNeg k z.2.1, hNeg k z.2.2) := by
    rintro ⟨⟨f1, f2⟩, ⟨g1, g2⟩⟩
    constructor
    · rintro ⟨r, hr⟩
      have hf1 : f1 = piRingMap k r := (congrArg (fun x => x.1.1) hr).symm
      have hf2 : f2 = 0 := (congrArg (fun x => x.1.2) hr).symm
      have hg1 : g1 = piRingMap k r := (congrArg (fun x => x.2.1) hr).symm
      have hg2 : g2 = 0 := (congrArg (fun x => x.2.2) hr).symm
      subst hf1 hf2 hg1 hg2
      refine Prod.ext ?_ (by simp)
      simp only [neg_zero, LaurentPolynomial.T_zero, map_one, one_mul]
      apply Polynomial.ext; intro n
      change (Polynomial.map (toLaurentPos k) (Polynomial.map Polynomial.C r)).coeff n =
        (Polynomial.map (toLaurentNeg k) (Polynomial.map Polynomial.C r)).coeff n
      rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_map,
        toLaurentPos, Polynomial.toLaurent_C]
      exact (Polynomial.eval₂_C _ _).symm
    · intro h
      have h1 : hPos k f1 = hNeg k g1 := by simpa using congrArg Prod.fst h
      have h2 : Polynomial.C (LaurentPolynomial.T 2) * hPos k f2 = hNeg k g2 := by
        simpa using congrArg Prod.snd h
      have hfg2 : f2 = 0 ∧ g2 = 0 := by
        constructor
        · apply Polynomial.ext; intro n
          have hn := congrArg (fun u : Bh k => u.coeff n) h2
          rw [Polynomial.coeff_C_mul, hPos, hNeg, Polynomial.coe_mapRingHom,
            Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_map] at hn
          exact ((T_two_mul_toLaurentPos_eq_toLaurentNeg_iff k).mp hn).1
        · apply Polynomial.ext; intro n
          have hn := congrArg (fun u : Bh k => u.coeff n) h2
          rw [Polynomial.coeff_C_mul, hPos, hNeg, Polynomial.coe_mapRingHom,
            Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_map] at hn
          exact ((T_two_mul_toLaurentPos_eq_toLaurentNeg_iff k).mp hn).2
      have hcoeff1 : ∀ n : ℕ, ∃ c : k,
          f1.coeff n = Polynomial.C c ∧ g1.coeff n = Polynomial.C c := by
        intro n
        have hn := congrArg (fun u : Bh k => u.coeff n) h1
        rw [hPos, hNeg, Polynomial.coe_mapRingHom, Polynomial.coe_mapRingHom,
          Polynomial.coeff_map, Polynomial.coeff_map] at hn
        exact (toLaurentPos_eq_toLaurentNeg_iff k).mp hn
      let r : Polynomial k := ∑ n ∈ f1.support, Polynomial.monomial n ((f1.coeff n).coeff 0)
      refine ⟨r, ?_⟩
      have hr_eq : ∀ n : ℕ, r.coeff n = (f1.coeff n).coeff 0 := by
        intro n
        simp only [r, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        by_cases hmem : n ∈ f1.support
        · rw [Finset.sum_eq_single n]
          · simp
          · intro m _ hne; rw [if_neg hne]
          · intro h; exact (h hmem).elim
        · rw [Finset.sum_eq_zero, Polynomial.notMem_support_iff.mp hmem, Polynomial.coeff_zero]
          intro m hm; rw [if_neg (fun (heq : m = n) => hmem (heq ▸ hm))]
      have hf1 : piRingMap k r = f1 := by
        apply Polynomial.ext; intro n
        rw [piRingMap, Polynomial.coe_mapRingHom, Polynomial.coeff_map, hr_eq n]
        obtain ⟨c, hc1, _⟩ := hcoeff1 n
        rw [hc1, Polynomial.coeff_C_zero]
      have hg1 : piRingMap k r = g1 := by
        apply Polynomial.ext; intro n
        rw [piRingMap, Polynomial.coe_mapRingHom, Polynomial.coeff_map, hr_eq n]
        obtain ⟨c, hc1, hc2⟩ := hcoeff1 n
        rw [hc1, hc2, Polynomial.coeff_C_zero]
      exact Prod.ext (Prod.ext hf1 hfg2.1.symm) (Prod.ext hg1 hfg2.2.symm)
  have hker_laur : ∀ z : (Bv k × Bv k) × (Bv k × Bv k),
      (∃ r : LaurentPolynomial k, j01 r = z) ↔
        (LaurentPolynomial.C (LaurentPolynomial.T (-0)) * hvFromVPos k z.1.1,
         LaurentPolynomial.C (LaurentPolynomial.T (-(-2))) * hvFromVPos k z.1.2) =
        (hvFromVNeg k z.2.1, hvFromVNeg k z.2.2) := by
    rintro ⟨⟨f1, f2⟩, ⟨g1, g2⟩⟩
    constructor
    · rintro ⟨r, hr⟩
      have hf1 : f1 = piRingMapV k r := (congrArg (fun x => x.1.1) hr).symm
      have hf2 : f2 = 0 := (congrArg (fun x => x.1.2) hr).symm
      have hg1 : g1 = piRingMapV k r := (congrArg (fun x => x.2.1) hr).symm
      have hg2 : g2 = 0 := (congrArg (fun x => x.2.2) hr).symm
      subst hf1 hf2 hg1 hg2
      refine Prod.ext ?_ (by simp)
      apply LaurentPolynomial.ext; intro m
      simp only [neg_zero, LaurentPolynomial.T_zero, map_one, one_mul, hvFromVPos, hvFromVNeg,
        piRingMapV, laurentMap_coeff, toLaurentPos, Polynomial.toLaurent_C]
      exact (Polynomial.eval₂_C _ _).symm
    · intro h
      have h1 : hvFromVPos k f1 = hvFromVNeg k g1 := by simpa using congrArg Prod.fst h
      have h2 :
          LaurentPolynomial.C (LaurentPolynomial.T 2) * hvFromVPos k f2 = hvFromVNeg k g2 := by
        simpa using congrArg Prod.snd h
      have hfg2 : f2 = 0 ∧ g2 = 0 := by
        constructor
        · apply LaurentPolynomial.ext; intro m
          have hm := congrArg (fun u : Bhv k => u.coeff m) h2
          rw [lcoeff_C_mul, hvFromVPos, hvFromVNeg, laurentMap_coeff,
            laurentMap_coeff] at hm
          exact ((T_two_mul_toLaurentPos_eq_toLaurentNeg_iff k).mp hm).1 ▸ rfl
        · apply LaurentPolynomial.ext; intro m
          have hm := congrArg (fun u : Bhv k => u.coeff m) h2
          rw [lcoeff_C_mul, hvFromVPos, hvFromVNeg, laurentMap_coeff,
            laurentMap_coeff] at hm
          exact ((T_two_mul_toLaurentPos_eq_toLaurentNeg_iff k).mp hm).2 ▸ rfl
      have hcoeff1 : ∀ m : ℤ, ∃ c : k,
          f1.coeff m = Polynomial.C c ∧ g1.coeff m = Polynomial.C c := by
        intro m
        have hm := congrArg (fun u : Bhv k => u.coeff m) h1
        rw [hvFromVPos, hvFromVNeg, laurentMap_coeff, laurentMap_coeff] at hm
        exact (toLaurentPos_eq_toLaurentNeg_iff k).mp hm
      let r : LaurentPolynomial k :=
        ∑ m ∈ f1.coeff.support, LaurentPolynomial.C ((f1.coeff m).coeff 0) * LaurentPolynomial.T m
      refine ⟨r, ?_⟩
      have hr_eq : ∀ m : ℤ, r.coeff m = (f1.coeff m).coeff 0 := by
        intro m
        simp only [r, lcoeff_sum, lcoeff_C_mul_T]
        by_cases hmem : m ∈ f1.coeff.support
        · rw [Finset.sum_eq_single m]
          · simp
          · intro l _ hne; rw [if_neg hne]
          · intro h; exact (h hmem).elim
        · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hmem, Polynomial.coeff_zero]
          intro l hl; rw [if_neg (fun (heq : l = m) => hmem (heq ▸ hl))]
      have hf1 : piRingMapV k r = f1 := by
        apply LaurentPolynomial.ext; intro m
        rw [piRingMapV, laurentMap_coeff, hr_eq m]
        obtain ⟨c, hc1, _⟩ := hcoeff1 m
        rw [hc1, Polynomial.coeff_C_zero]
      have hg1 : piRingMapV k r = g1 := by
        apply LaurentPolynomial.ext; intro m
        rw [piRingMapV, laurentMap_coeff, hr_eq m]
        obtain ⟨c, hc1, hc2⟩ := hcoeff1 m
        rw [hc1, hc2, Polynomial.coeff_C_zero]
      exact Prod.ext (Prod.ext hf1 hfg2.1.symm) (Prod.ext hg1 hfg2.2.symm)
  have hcoker_poly : ∀ x : Bh k × Bh k,
      qPoly x = 0 ↔ ∃ (m0 m1 : B00 k × B00 k),
        (Polynomial.C (LaurentPolynomial.T (-0)) * hPos k m0.1,
         Polynomial.C (LaurentPolynomial.T (-(-2))) * hPos k m0.2) -
        (hNeg k m1.1, hNeg k m1.2) = x := by
    rintro ⟨x1, x2⟩
    constructor
    · intro hq0
      have hx2 : ∀ n : ℕ, (x2.coeff n).coeff 1 = 0 := fun n => by
        have := congrArg (fun p : Polynomial k => p.coeff n) hq0
        rwa [hqPoly_coeff, Polynomial.coeff_zero] at this
      choose p1 q1 hpq1 using fun n => exists_split_deg0 k (x1.coeff n)
      choose p2 q2 hpq2 using fun n => (exists_split_degNeg2_iff k (x2.coeff n)).mpr (hx2 n)
      let f1 : B00 k := ∑ n ∈ x1.support, Polynomial.monomial n (p1 n)
      let g1 : B00 k := ∑ n ∈ x1.support, Polynomial.monomial n (q1 n)
      let f2 : B00 k := ∑ n ∈ x2.support, Polynomial.monomial n (p2 n)
      let g2 : B00 k := ∑ n ∈ x2.support, Polynomial.monomial n (q2 n)
      refine ⟨(f1, f2), (g1, g2), Prod.ext ?_ ?_⟩
      · change Polynomial.C (LaurentPolynomial.T (-0)) * hPos k f1 - hNeg k g1 = x1
        apply Polynomial.ext; intro n
        simp only [neg_zero, LaurentPolynomial.T_zero, map_one, one_mul, Polynomial.coeff_sub,
          hPos, hNeg, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
          f1, g1, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        by_cases hmem : n ∈ x1.support
        · rw [Finset.sum_eq_single n, Finset.sum_eq_single n]
          · simp [hpq1 n]
          · intro m _ hne; rw [if_neg hne]
          · intro h; exact (h hmem).elim
          · intro m _ hne; rw [if_neg hne]
          · intro h; exact (h hmem).elim
        · rw [Finset.sum_eq_zero, Finset.sum_eq_zero, map_zero, map_zero, sub_self,
            Polynomial.notMem_support_iff.mp hmem]
          · intro m hm; rw [if_neg (fun (heq : m = n) => hmem (heq ▸ hm))]
          · intro m hm; rw [if_neg (fun (heq : m = n) => hmem (heq ▸ hm))]
      · change Polynomial.C (LaurentPolynomial.T (-(-2))) * hPos k f2 - hNeg k g2 = x2
        apply Polynomial.ext; intro n
        simp only [neg_neg, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          hPos, hNeg, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
          f2, g2, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        by_cases hmem : n ∈ x2.support
        · rw [Finset.sum_eq_single n, Finset.sum_eq_single n]
          · rw [if_pos rfl, if_pos rfl]; exact hpq2 n
          · intro m _ hne; rw [if_neg hne]
          · intro h; exact (h hmem).elim
          · intro m _ hne; rw [if_neg hne]
          · intro h; exact (h hmem).elim
        · rw [Finset.sum_eq_zero, Finset.sum_eq_zero, map_zero, map_zero, mul_zero, sub_self,
            Polynomial.notMem_support_iff.mp hmem]
          · intro m hm; rw [if_neg (fun (heq : m = n) => hmem (heq ▸ hm))]
          · intro m hm; rw [if_neg (fun (heq : m = n) => hmem (heq ▸ hm))]
    · rintro ⟨⟨f1, f2⟩, ⟨g1, g2⟩, h⟩
      have h2 : Polynomial.C (LaurentPolynomial.T (-(-2))) * hPos k f2 - hNeg k g2 = x2 :=
        congrArg Prod.snd h
      ext n
      rw [hqPoly_coeff, Polynomial.coeff_zero]
      have hn := congrArg (fun u : Bh k => u.coeff n) h2
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hPos, hNeg, Polynomial.coe_mapRingHom,
        Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_map, neg_neg] at hn
      exact (exists_split_degNeg2_iff k (x2.coeff n)).mp ⟨f2.coeff n, g2.coeff n, hn⟩
  have hcoker_laur : ∀ x : Bhv k × Bhv k,
      qLaur x = 0 ↔ ∃ (m0 m1 : Bv k × Bv k),
        (LaurentPolynomial.C (LaurentPolynomial.T (-0)) * hvFromVPos k m0.1,
         LaurentPolynomial.C (LaurentPolynomial.T (-(-2))) * hvFromVPos k m0.2) -
        (hvFromVNeg k m1.1, hvFromVNeg k m1.2) = x := by
    rintro ⟨x1, x2⟩
    constructor
    · intro hq0
      have hx2 : ∀ m : ℤ, (x2.coeff m).coeff 1 = 0 := fun m => by
        have := congrArg (fun p : LaurentPolynomial k => p.coeff m) hq0
        rwa [hqLaur_coeff, lcoeff_zero] at this
      choose p1 q1 hpq1 using fun m => exists_split_deg0 k (x1.coeff m)
      choose p2 q2 hpq2 using fun m => (exists_split_degNeg2_iff k (x2.coeff m)).mpr (hx2 m)
      let f1 : Bv k := ∑ m ∈ x1.coeff.support, LaurentPolynomial.C (p1 m) * LaurentPolynomial.T m
      let g1 : Bv k := ∑ m ∈ x1.coeff.support, LaurentPolynomial.C (q1 m) * LaurentPolynomial.T m
      let f2 : Bv k := ∑ m ∈ x2.coeff.support, LaurentPolynomial.C (p2 m) * LaurentPolynomial.T m
      let g2 : Bv k := ∑ m ∈ x2.coeff.support, LaurentPolynomial.C (q2 m) * LaurentPolynomial.T m
      refine ⟨(f1, f2), (g1, g2), Prod.ext ?_ ?_⟩
      · change LaurentPolynomial.C (LaurentPolynomial.T (-0)) * hvFromVPos k f1 -
          hvFromVNeg k g1 = x1
        apply LaurentPolynomial.ext; intro m
        simp only [neg_zero, LaurentPolynomial.T_zero, map_one, one_mul,
          lcoeff_sub, hvFromVPos, hvFromVNeg, laurentMap_coeff,
          f1, g1, lcoeff_sum, lcoeff_C_mul_T]
        by_cases hmem : m ∈ x1.coeff.support
        · rw [Finset.sum_eq_single m, Finset.sum_eq_single m]
          · simp [hpq1 m]
          · intro l _ hne; rw [if_neg hne]
          · intro h; exact (h hmem).elim
          · intro l _ hne; rw [if_neg hne]
          · intro h; exact (h hmem).elim
        · rw [Finset.sum_eq_zero, Finset.sum_eq_zero, map_zero, map_zero, sub_self,
            Finsupp.notMem_support_iff.mp hmem]
          · intro l hl; rw [if_neg (fun (heq : l = m) => hmem (heq ▸ hl))]
          · intro l hl; rw [if_neg (fun (heq : l = m) => hmem (heq ▸ hl))]
      · change LaurentPolynomial.C (LaurentPolynomial.T (-(-2))) * hvFromVPos k f2 -
          hvFromVNeg k g2 = x2
        apply LaurentPolynomial.ext; intro m
        rw [neg_neg, lcoeff_sub, lcoeff_C_mul, hvFromVPos, hvFromVNeg,
          laurentMap_coeff, laurentMap_coeff]
        simp only [f2, g2, lcoeff_sum, lcoeff_C_mul_T]
        by_cases hmem : m ∈ x2.coeff.support
        · rw [Finset.sum_eq_single m, Finset.sum_eq_single m]
          · rw [if_pos rfl, if_pos rfl]; exact hpq2 m
          · intro l _ hne; rw [if_neg hne]
          · intro h; exact (h hmem).elim
          · intro l _ hne; rw [if_neg hne]
          · intro h; exact (h hmem).elim
        · rw [Finset.sum_eq_zero, Finset.sum_eq_zero, map_zero, map_zero, mul_zero, sub_self,
            Finsupp.notMem_support_iff.mp hmem]
          · intro l hl; rw [if_neg (fun (heq : l = m) => hmem (heq ▸ hl))]
          · intro l hl; rw [if_neg (fun (heq : l = m) => hmem (heq ▸ hl))]
    · rintro ⟨⟨f1, f2⟩, ⟨g1, g2⟩, h⟩
      have h2 : LaurentPolynomial.C (LaurentPolynomial.T (-(-2))) * hvFromVPos k f2 -
          hvFromVNeg k g2 = x2 := congrArg Prod.snd h
      ext m
      rw [hqLaur_coeff, lcoeff_zero]
      have hm := congrArg (fun u : Bhv k => u.coeff m) h2
      rw [lcoeff_sub, lcoeff_C_mul, hvFromVPos, hvFromVNeg,
        laurentMap_coeff, laurentMap_coeff, neg_neg] at hm
      exact (exists_split_degNeg2_iff k (x2.coeff m)).mp ⟨f2.coeff m, g2.coeff m, hm⟩
  refine ⟨j0, j0, j01, qPoly, qPoly, qLaur,
          ?_, ?_, hker_poly, ?_, ?_, hker_poly, ?_, ?_, hker_laur, ?_, ?_,
          ?_, ?_, hcoker_poly, ?_, ?_, hcoker_poly, ?_, ?_, hcoker_laur, ?_, ?_⟩
  · intro (p : Polynomial k) (r : Polynomial k)
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · change piRingMap k (p * r) = piRingMap k p * piRingMap k r; exact map_mul _ _ _
    · change (0 : B00 k) = piRingMap k p * 0; simp
    · change piRingMap k (p * r) = piRingMap k p * piRingMap k r; exact map_mul _ _ _
    · change (0 : B00 k) = piRingMap k p * 0; simp
  · intro (a : Polynomial k) (b : Polynomial k) h
    have h1 : piRingMap k a = piRingMap k b := congrArg (fun x => x.1.1) h
    apply Polynomial.ext; intro n
    have hn := congrArg (fun f : B00 k => (f.coeff n).coeff 0) h1
    simpa [piRingMap, Polynomial.coeff_map] using hn
  · intro (p : Polynomial k) (r : Polynomial k)
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · change piRingMap k (p * r) = piRingMap k p * piRingMap k r; exact map_mul _ _ _
    · change (0 : B00 k) = piRingMap k p * 0; simp
    · change piRingMap k (p * r) = piRingMap k p * piRingMap k r; exact map_mul _ _ _
    · change (0 : B00 k) = piRingMap k p * 0; simp
  · intro (a : Polynomial k) (b : Polynomial k) h
    have h1 : piRingMap k a = piRingMap k b := congrArg (fun x => x.1.1) h
    apply Polynomial.ext; intro n
    have hn := congrArg (fun f : B00 k => (f.coeff n).coeff 0) h1
    simpa [piRingMap, Polynomial.coeff_map] using hn
  · intro (p : LaurentPolynomial k) (r : LaurentPolynomial k)
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · change piRingMapV k (p * r) = piRingMapV k p * piRingMapV k r; exact map_mul _ _ _
    · change (0 : Bv k) = piRingMapV k p * 0; simp
    · change piRingMapV k (p * r) = piRingMapV k p * piRingMapV k r; exact map_mul _ _ _
    · change (0 : Bv k) = piRingMapV k p * 0; simp
  · intro (a : LaurentPolynomial k) (b : LaurentPolynomial k) h
    have h1 : piRingMapV k a = piRingMapV k b := congrArg (fun x => x.1.1) h
    apply LaurentPolynomial.ext; intro m
    have hm := congrArg (fun f : Bv k => (f.coeff m).coeff 0) h1
    simpa [piRingMapV, laurentMap_coeff] using hm
  · -- R0.res0 compatibility: b = 1!
    intro (r : Polynomial k)
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · change piRingMapV k (LaurentPolynomial.T (-1) * toLaurentPos k r) =
        LaurentPolynomial.T (-1) * vPos k (piRingMap k r)
      rw [map_mul, piRingMapV, vPos, laurentMap_T, laurentMap_toLaurentPos]; rfl
    · change (0 : Bv k) = LaurentPolynomial.T (-0) * vPos k 0; simp
    · change piRingMapV k (LaurentPolynomial.T (-1) * toLaurentPos k r) =
        LaurentPolynomial.T (-1) * vPos k (piRingMap k r)
      rw [map_mul, piRingMapV, vPos, laurentMap_T, laurentMap_toLaurentPos]; rfl
    · change (0 : Bv k) = LaurentPolynomial.T (-0) * vPos k 0; simp
  · -- R0.res1 compatibility
    intro (r : Polynomial k)
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · change piRingMapV k (toLaurentNeg k r) = vNeg k (piRingMap k r)
      rw [piRingMapV, vNeg, laurentMap_toLaurentNeg]; rfl
    · change (0 : Bv k) = vNeg k 0; simp
    · change piRingMapV k (toLaurentNeg k r) = vNeg k (piRingMap k r)
      rw [piRingMapV, vNeg, laurentMap_toLaurentNeg]; rfl
    · change (0 : Bv k) = vNeg k 0; simp
  · -- q0 linearity
    intro (p : Polynomial k) (x : Bh k × Bh k)
    change qPoly (piRingMapH k p * x.1, piRingMapH k p * x.2) = p * qPoly x
    apply Polynomial.ext; intro n
    rw [hqPoly_coeff, Polynomial.coeff_mul, Polynomial.coeff_mul]
    rw [show (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          (piRingMapH k p).coeff ij.1 * x.2.coeff ij.2).coeff 1 =
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          ((piRingMapH k p).coeff ij.1 * x.2.coeff ij.2).coeff 1 from
      map_sum coeff1Hom _ _]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [piRingMapH, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
      lcoeff_C_mul, hqPoly_coeff]
  · -- q0 surjective
    intro (p : Polynomial k)
    refine ⟨((0 : Bh k), Polynomial.C (LaurentPolynomial.T 1) * piRingMapH k p), ?_⟩
    change qPoly (0, Polynomial.C (LaurentPolynomial.T 1) * piRingMapH k p) = p
    apply Polynomial.ext; intro n
    rw [hqPoly_coeff, Polynomial.coeff_C_mul, piRingMapH, Polynomial.coe_mapRingHom,
      Polynomial.coeff_map, coeff_T_mul]
    simp
  · -- q1 linearity
    intro (p : Polynomial k) (x : Bh k × Bh k)
    change qPoly (piRingMapH k p * x.1, piRingMapH k p * x.2) = p * qPoly x
    apply Polynomial.ext; intro n
    rw [hqPoly_coeff, Polynomial.coeff_mul, Polynomial.coeff_mul]
    rw [show (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          (piRingMapH k p).coeff ij.1 * x.2.coeff ij.2).coeff 1 =
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          ((piRingMapH k p).coeff ij.1 * x.2.coeff ij.2).coeff 1 from
      map_sum coeff1Hom _ _]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [piRingMapH, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
      lcoeff_C_mul, hqPoly_coeff]
  · -- q1 surjective
    intro (p : Polynomial k)
    refine ⟨((0 : Bh k), Polynomial.C (LaurentPolynomial.T 1) * piRingMapH k p), ?_⟩
    change qPoly (0, Polynomial.C (LaurentPolynomial.T 1) * piRingMapH k p) = p
    apply Polynomial.ext; intro n
    rw [hqPoly_coeff, Polynomial.coeff_C_mul, piRingMapH, Polynomial.coe_mapRingHom,
      Polynomial.coeff_map, coeff_T_mul]
    simp
  · -- q01 linearity
    intro (p : LaurentPolynomial k) (x : Bhv k × Bhv k)
    change qLaur (piRingMapHV k p * x.1, piRingMapHV k p * x.2) = p * qLaur x
    apply LaurentPolynomial.ext; intro m
    rw [hqLaur_coeff]
    dsimp only
    induction p using LaurentPolynomial.induction_on' generalizing m with
    | C_mul_T l c =>
      have hpi : piRingMapHV k (LaurentPolynomial.C c * LaurentPolynomial.T l) =
          LaurentPolynomial.C (LaurentPolynomial.C c) * LaurentPolynomial.T l := by
        rw [map_mul, piRingMapHV, laurentMap_C, laurentMap_T]
      rw [hpi, mul_assoc, lcoeff_C_mul, coeff_T_mul,
        lcoeff_C_mul, mul_assoc, lcoeff_C_mul, coeff_T_mul,
        hqLaur_coeff]
    | add a b ha hb =>
      rw [map_add, add_mul, add_mul, lcoeff_add, lcoeff_add,
        lcoeff_add, ha, hb]
  · -- q01 surjective
    intro (p : LaurentPolynomial k)
    refine ⟨((0 : Bhv k), LaurentPolynomial.C (LaurentPolynomial.T 1) * piRingMapHV k p), ?_⟩
    change qLaur (0, LaurentPolynomial.C (LaurentPolynomial.T 1) * piRingMapHV k p) = p
    apply LaurentPolynomial.ext; intro m
    rw [hqLaur_coeff, lcoeff_C_mul, piRingMapHV, laurentMap_coeff, coeff_T_mul]
    simp
  · -- R1.res0 compatibility: b = 0!
    intro (x : Bh k × Bh k)
    change LaurentPolynomial.T (-0) * toLaurentPos k (qPoly x) =
      qLaur (LaurentPolynomial.T (-1) * hvFromHPos k x.1,
             LaurentPolynomial.T (-0) * hvFromHPos k x.2)
    apply LaurentPolynomial.ext; intro m
    rw [hqLaur_coeff]
    simp only [neg_zero, LaurentPolynomial.T_zero, one_mul, toLaurentPos_coeff, hvFromHPos]
    split_ifs with hm
    · rw [hqPoly_coeff]
    · rfl
  · -- R1.res1 compatibility
    intro (x : Bh k × Bh k)
    change toLaurentNeg k (qPoly x) = qLaur (hvFromHNeg k x.1, hvFromHNeg k x.2)
    apply LaurentPolynomial.ext; intro m
    rw [hqLaur_coeff, toLaurentNeg_coeff, hvFromHNeg, toLaurentNeg_coeff]
    split_ifs with hm
    · rw [hqPoly_coeff]
    · rfl

end CounterexampleSheaves

section K0Invariant

/-! ### Step 4: Generic-fiber Euler characteristic `chiGen : K0P1P1 k →+ ℤ` -/

/-- Finite-dimensionality from finite-dimensional kernel and range of a linear map. -/
lemma finiteDimensional_of_ker_range {L V W : Type} [Field L]
    [AddCommGroup V] [Module L V] [AddCommGroup W] [Module L W]
    (f : V →ₗ[L] W) [hker : FiniteDimensional L (LinearMap.ker f)]
    [hran : FiniteDimensional L (LinearMap.range f)] :
    FiniteDimensional L V := by
  classical
  obtain ⟨s1, hs1⟩ := hker.fg_top
  obtain ⟨s2, hs2⟩ := hran.fg_top
  have hpre : ∀ w : LinearMap.range f, ∃ v : V, f v = w.1 := fun w => w.2
  choose pre hpre using hpre
  let s : Finset V := s1.image Subtype.val ∪ s2.image pre
  refine Module.Finite.of_fg_top ⟨s, eq_top_iff.mpr fun v _ => ?_⟩
  have hfv : (⟨f v, ⟨v, rfl⟩⟩ : LinearMap.range f) ∈
      Submodule.span L (s2 : Set (LinearMap.range f)) := by
    rw [hs2]; trivial
  have hex_all : ∀ w : LinearMap.range f,
      w ∈ Submodule.span L (s2 : Set (LinearMap.range f)) →
        ∃ u ∈ Submodule.span L (s : Set V), f u = w.1 := by
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · intro y hy
      refine ⟨pre y, Submodule.subset_span ?_, hpre y⟩
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem pre hy)
    · exact ⟨0, Submodule.zero_mem _, map_zero f⟩
    · rintro w1 w2 _ _ ⟨u1, hu1, hf1⟩ ⟨u2, hu2, hf2⟩
      exact ⟨u1 + u2, Submodule.add_mem _ hu1 hu2, by rw [map_add, hf1, hf2]; rfl⟩
    · rintro c y _ ⟨u, hu, hfu⟩
      exact ⟨c • u, Submodule.smul_mem _ c hu, by rw [map_smul, hfu]; rfl⟩
  have hex : ∃ u ∈ Submodule.span L (s : Set V), f u = f v :=
    hex_all ⟨f v, ⟨v, rfl⟩⟩ hfv
  obtain ⟨u, hu, hfu⟩ := hex
  have hdiff_ker : v - u ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, map_sub, hfu, sub_self]
  have hdiff_in : (⟨v - u, hdiff_ker⟩ : LinearMap.ker f) ∈
      Submodule.span L (s1 : Set (LinearMap.ker f)) := by
    rw [hs1]; trivial
  have hdiff_span : v - u ∈ Submodule.span L (s : Set V) := by
    have hmap : ∀ x : LinearMap.ker f,
        x ∈ Submodule.span L (s1 : Set (LinearMap.ker f)) →
          x.1 ∈ Submodule.span L (s : Set V) := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · intro y hy
        exact Submodule.subset_span
          (Finset.mem_union_left _ (Finset.mem_image_of_mem Subtype.val hy))
      · exact Submodule.zero_mem _
      · intro y1 y2 _ _ h1 h2; exact Submodule.add_mem _ h1 h2
      · intro c y _ h1; exact Submodule.smul_mem _ c h1
    exact hmap ⟨v - u, hdiff_ker⟩ hdiff_in
  have : v = (v - u) + u := by abel
  rw [this]
  exact Submodule.add_mem _ hdiff_span hu

/-- Every finitely generated torsion `L[X]`-module is finite-dimensional over `L`. -/
lemma finiteDimensional_torsion_submodule {L M : Type} [Field L]
    [AddCommGroup M] [Module (Polynomial L) M] [Module.Finite (Polynomial L) M]
    [Module L M] [IsScalarTower L (Polynomial L) M] :
    FiniteDimensional L (Submodule.restrictScalars L (Submodule.torsion (Polynomial L) M)) := by
  classical
  let T : Submodule (Polynomial L) M := Submodule.torsion (Polynomial L) M
  have hTfg : T.FG := IsNoetherian.noetherian T
  obtain ⟨s, hs⟩ := hTfg
  have hmem_s : ∀ e : s, ∃ q : Polynomial L, q ≠ 0 ∧ q • (e : M) = 0 := by
    intro e
    have he : (e : M) ∈ T := by rw [← hs]; exact Submodule.subset_span e.2
    obtain ⟨⟨q, hq⟩, hqe⟩ := he
    exact ⟨q, nonZeroDivisors.ne_zero hq, hqe⟩
  choose qe hqe_ne hqe_zero using hmem_s
  let q : Polynomial L := ∏ e : s, qe e
  have hq_ne : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun e _ => hqe_ne e
  have hq_ann : ∀ m ∈ T, q • m = 0 := by
    intro m hm
    rw [← hs] at hm
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
    · intro x hx
      have hdvd : qe ⟨x, hx⟩ ∣ q := Finset.dvd_prod_of_mem qe (Finset.mem_univ (⟨x, hx⟩ : s))
      obtain ⟨r, hr⟩ := hdvd
      rw [hr, mul_comm, mul_smul, hqe_zero ⟨x, hx⟩, smul_zero]
    · simp
    · intro a b _ _ ha hb; rw [smul_add, ha, hb, add_zero]
    · intro p a _ ha; rw [smul_comm, ha, smul_zero]
  let TL := Submodule.restrictScalars L T
  let gen : Finset TL :=
    s.attach.biUnion fun e =>
      (Finset.range (q.natDegree + 1)).image fun j =>
        ⟨(Polynomial.X ^ j : Polynomial L) • (e : M),
          T.smul_mem _ (by rw [← hs]; exact Submodule.subset_span e.2)⟩
  refine Module.Finite.of_fg_top ⟨gen, eq_top_iff.mpr fun x _ => ?_⟩
  -- Wait: let's replace `hsp` cleanly with the stronger statement without dummy branch!
  have hsp' : ∀ m : M, m ∈ Submodule.span (Polynomial L) (s : Set M) →
      (∃ h : m ∈ T, (⟨m, h⟩ : TL) ∈ Submodule.span L (gen : Set TL)) := by
    intro m hm
    have hpow_gen : ∀ (e : s) (r : Polynomial L),
        (⟨r • (e : M), T.smul_mem _ (by rw [← hs]; exact Submodule.subset_span e.2)⟩ : TL) ∈
          Submodule.span L (gen : Set TL) := by
      intro e r
      have heT : (e : M) ∈ T := by rw [← hs]; exact Submodule.subset_span e.2
      have hdiv := EuclideanDomain.div_add_mod r q
      have hr_eq : r • (e : M) = (r % q) • (e : M) := by
        conv_lhs => rw [← hdiv]
        rw [add_smul, mul_comm, mul_smul, hq_ann e heT, smul_zero, zero_add]
      have hdeg : (r % q).degree < q.degree := Polynomial.degree_mod_lt r hq_ne
      have hnd : ∀ n ∈ (r % q).support, n < q.natDegree + 1 := by
        intro n hn
        have hle : (n : WithBot ℕ) ≤ (r % q).degree := Polynomial.le_degree_of_mem_supp n hn
        have hlt : (n : WithBot ℕ) < (q.natDegree : WithBot ℕ) := by
          rw [← Polynomial.degree_eq_natDegree hq_ne]
          exact lt_of_le_of_lt hle hdeg
        exact Nat.lt_succ_of_lt (WithBot.coe_lt_coe.mp hlt)
      have heq : (⟨r • (e : M), T.smul_mem _ heT⟩ : TL) =
          ∑ n ∈ (r % q).support, ((r % q).coeff n) •
            (⟨(Polynomial.X ^ n : Polynomial L) • (e : M), T.smul_mem _ heT⟩ : TL) := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        simp only [Submodule.coe_smul]
        change r • (e : M) = ∑ n ∈ (r % q).support,
          ((r % q).coeff n) • ((Polynomial.X ^ n : Polynomial L) • (e : M))
        conv_lhs => rw [hr_eq, Polynomial.as_sum_support_C_mul_X_pow (r % q)]
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [mul_smul, ← Polynomial.algebraMap_eq, algebraMap_smul]
      rw [heq]
      refine Submodule.sum_mem _ fun n hn => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_attach _ _,
        Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (hnd n hn), rfl⟩⟩
    obtain ⟨c, hc⟩ := Finsupp.mem_span_iff_linearCombination (Polynomial L) (s : Set M) m |>.mp hm
    have hmT : m ∈ T := by rw [← hs]; exact hm
    refine ⟨hmT, ?_⟩
    have heq : (⟨m, hmT⟩ : TL) =
        ∑ e ∈ c.support, (⟨c e • (e : M),
          T.smul_mem _ (by rw [← hs]; exact Submodule.subset_span e.2)⟩ : TL) := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      change m = ∑ e ∈ c.support, c e • (e : M)
      rw [← hc, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [heq]
    exact Submodule.sum_mem _ fun e _ => hpow_gen e (c e)
  have hxT : x.1 ∈ Submodule.span (Polynomial L) (s : Set M) := by rw [hs]; exact x.2
  obtain ⟨_, hxmem⟩ := hsp' x.1 hxT
  exact hxmem

/-- Serre finiteness for `H^1(ℙ¹_L, N)`. -/
lemma finiteDimensional_cechH1 {L : Type} [Field L] (N : CohP1 L) :
    FiniteDimensional L (cechH1 N) := by
  classical
  obtain ⟨s0, hs0⟩ := N.fin0.fg_top
  have hclear : ∀ e : s0, ∃ (d : ℕ) (m1 : N.M1),
      (LaurentPolynomial.T (-(d : ℤ)) : LaurentPolynomial L) • N.res0 (e : N.M0) = N.res1 m1 := by
    intro e
    obtain ⟨d, m1, hm1⟩ := N.loc1.2.1 (N.res0 (e : N.M0))
    refine ⟨d, m1, ?_⟩
    rw [← hm1]
    congr 1
    rw [map_pow,
      show toLaurentNeg L (Polynomial.X : Polynomial L) = LaurentPolynomial.T (-1) by
        simp [toLaurentNeg],
      LaurentPolynomial.T_pow]
    simp
  choose de me hme using hclear
  let D : ℕ := s0.attach.sup de + 1
  let q := Submodule.mkQ (LinearMap.range (cechDiffP1 N))
  let gen : Finset (cechH1 N) :=
    s0.attach.biUnion fun e =>
      (Finset.Ico (-(D : ℤ)) 0).image fun m =>
        q ((LaurentPolynomial.T m : LaurentPolynomial L) • N.res0 (e : N.M0))
  have hT_mem : ∀ (e : s0) (m : ℤ),
      q ((LaurentPolynomial.T m : LaurentPolynomial L) • N.res0 (e : N.M0)) ∈
        Submodule.span L (gen : Set (cechH1 N)) := by
    intro e m
    by_cases hpos : 0 ≤ m
    · have hzero : q ((LaurentPolynomial.T m : LaurentPolynomial L) • N.res0 (e : N.M0)) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        refine ⟨((Polynomial.X ^ m.toNat : Polynomial L) • (e : N.M0), 0), ?_⟩
        change N.res0 ((Polynomial.X ^ m.toNat : Polynomial L) • (e : N.M0)) - N.res1 0 = _
        rw [map_zero, sub_zero, N.loc0.1, map_pow,
          show toLaurentPos L (Polynomial.X : Polynomial L) = LaurentPolynomial.T 1 from
            Polynomial.toLaurent_X,
          LaurentPolynomial.T_pow, mul_one, Int.toNat_of_nonneg hpos]
      rw [hzero]; exact Submodule.zero_mem _
    · by_cases hneg : m < -(D : ℤ)
      · have hle : de e ≤ s0.attach.sup de := Finset.le_sup (f := de) (Finset.mem_attach _ e)
        let r : ℕ := (-(de e : ℤ) - m).toNat
        have hrm : (-(r : ℤ)) + -(de e : ℤ) = m := by omega
        have hzero : q ((LaurentPolynomial.T m : LaurentPolynomial L) • N.res0 (e : N.M0)) = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          refine ⟨(0, -((Polynomial.X ^ r : Polynomial L) • me e)), ?_⟩
          change N.res0 0 - N.res1 (-((Polynomial.X ^ r : Polynomial L) • me e)) = _
          rw [map_zero, map_neg, zero_sub, neg_neg, N.loc1.1, map_pow,
            show toLaurentNeg L (Polynomial.X : Polynomial L) = LaurentPolynomial.T (-1) by
              simp [toLaurentNeg],
            LaurentPolynomial.T_pow, ← hme e, ← mul_smul, ← LaurentPolynomial.T_add]
          congr 2
          have : (r : ℤ) * (-1) + -(de e : ℤ) = m := by omega
          exact this
        rw [hzero]; exact Submodule.zero_mem _
      · exact Submodule.subset_span (Finset.mem_biUnion.mpr ⟨e, Finset.mem_attach _ _,
          Finset.mem_image.mpr ⟨m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩⟩)
  refine Module.Finite.of_fg_top ⟨gen, eq_top_iff.mpr fun x _ => ?_⟩
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨k, m0, hm0⟩ := N.loc0.2.1 v
  have hv_eq : v = (LaurentPolynomial.T (-(k : ℤ)) : LaurentPolynomial L) • N.res0 m0 := by
    have h1 : (LaurentPolynomial.T (k : ℤ) : LaurentPolynomial L) • v = N.res0 m0 := by
      rw [← hm0]; congr 1
      rw [map_pow, show toLaurentPos L (Polynomial.X : Polynomial L) = LaurentPolynomial.T 1 from
        Polynomial.toLaurent_X, LaurentPolynomial.T_pow, mul_one]
    rw [← h1, ← mul_smul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero,
      one_smul]
  have hm0_sp : m0 ∈ Submodule.span (Polynomial L) (s0 : Set N.M0) := by rw [hs0]; trivial
  obtain ⟨c, hc⟩ :=
    Finsupp.mem_span_iff_linearCombination (Polynomial L) (s0 : Set N.M0) m0 |>.mp hm0_sp
  rw [hv_eq, ← hc, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.smul_sum, map_sum]
  refine Submodule.sum_mem _ fun e _ => ?_
  rw [N.loc0.1, ← mul_smul]
  have hlaur : ∀ (w : LaurentPolynomial L),
      q (w • N.res0 (e : N.M0)) ∈ Submodule.span L (gen : Set (cechH1 N)) := by
    intro w
    induction w using LaurentPolynomial.induction_on' with
    | C_mul_T n a =>
      rw [← LaurentPolynomial.smul_eq_C_mul, smul_assoc, map_smul]
      exact Submodule.smul_mem _ a (hT_mem e n)
    | add a b ha hb =>
      rw [add_smul, map_add]
      exact Submodule.add_mem _ ha hb
  exact hlaur _

/-- Degree-bounded subspace `O_D ⊆ FractionRing (Polynomial L)` at `∞`. -/
def degAtInftyLe (L : Type) [Field L] (D : ℤ) (x : FractionRing (Polynomial L)) : Prop :=
  ∃ (P Q : Polynomial L), Q ≠ 0 ∧
    x * algebraMap (Polynomial L) (FractionRing (Polynomial L)) Q =
      algebraMap (Polynomial L) (FractionRing (Polynomial L)) P ∧
    (P = 0 ∨ (P.natDegree : ℤ) ≤ (Q.natDegree : ℤ) + D)

lemma degAtInftyLe_zero {L : Type} [Field L] (D : ℤ) :
    degAtInftyLe L D 0 :=
  ⟨0, 1, one_ne_zero, by simp, Or.inl rfl⟩

lemma degAtInftyLe_add {L : Type} [Field L] {D : ℤ} {x y : FractionRing (Polynomial L)}
    (hx : degAtInftyLe L D x) (hy : degAtInftyLe L D y) :
    degAtInftyLe L D (x + y) := by
  obtain ⟨P1, Q1, hQ1, h1, hd1⟩ := hx
  obtain ⟨P2, Q2, hQ2, h2, hd2⟩ := hy
  refine ⟨P1 * Q2 + P2 * Q1, Q1 * Q2, mul_ne_zero hQ1 hQ2, ?_, ?_⟩
  · rw [map_mul, add_mul, map_add, map_mul, map_mul]
    calc x * (algebraMap _ _ Q1 * algebraMap _ _ Q2) +
          y * (algebraMap _ _ Q1 * algebraMap _ _ Q2)
      = (x * algebraMap _ _ Q1) * algebraMap _ _ Q2 +
          (y * algebraMap _ _ Q2) * algebraMap _ _ Q1 := by ring
      _ = algebraMap _ _ P1 * algebraMap _ _ Q2 +
          algebraMap _ _ P2 * algebraMap _ _ Q1 := by rw [h1, h2]
  · by_cases hsum : P1 * Q2 + P2 * Q1 = 0
    · exact Or.inl hsum
    · right
      have hQ12 : (Q1 * Q2).natDegree = Q1.natDegree + Q2.natDegree :=
        Polynomial.natDegree_mul hQ1 hQ2
      have hle := Polynomial.natDegree_add_le (P1 * Q2) (P2 * Q1)
      have h1' : ((P1 * Q2).natDegree : ℤ) ≤ (Q1.natDegree : ℤ) + (Q2.natDegree : ℤ) + D := by
        rcases hd1 with rfl | hd1
        · simp at hsum ⊢
          rcases hd2 with rfl | hd2
          · simp at hsum
          · have : (P2 * Q1).natDegree = P2.natDegree + Q1.natDegree :=
              Polynomial.natDegree_mul (by rintro rfl; simp at hsum) hQ1
            omega
        · by_cases hP1 : P1 = 0
          · subst hP1; simp at hsum ⊢
            rcases hd2 with rfl | hd2
            · simp at hsum
            · omega
          · rw [Polynomial.natDegree_mul hP1 hQ2]; omega
      have h2' : ((P2 * Q1).natDegree : ℤ) ≤ (Q1.natDegree : ℤ) + (Q2.natDegree : ℤ) + D := by
        rcases hd2 with rfl | hd2
        · simp at hsum ⊢
          rcases hd1 with rfl | hd1
          · simp at hsum
          · omega
        · by_cases hP2 : P2 = 0
          · subst hP2; simp at hsum ⊢
            rcases hd1 with rfl | hd1
            · simp at hsum
            · omega
          · rw [Polynomial.natDegree_mul hP2 hQ1]; omega
      rw [hQ12]
      have hmax : (max (P1 * Q2).natDegree (P2 * Q1).natDegree : ℤ) ≤
          (Q1.natDegree : ℤ) + (Q2.natDegree : ℤ) + D := by
        exact max_le h1' h2'
      omega

lemma degAtInftyLe_mul {L : Type} [Field L] {D1 D2 : ℤ} {x y : FractionRing (Polynomial L)}
    (hx : degAtInftyLe L D1 x) (hy : degAtInftyLe L D2 y) :
    degAtInftyLe L (D1 + D2) (x * y) := by
  obtain ⟨P1, Q1, hQ1, h1, hd1⟩ := hx
  obtain ⟨P2, Q2, hQ2, h2, hd2⟩ := hy
  refine ⟨P1 * P2, Q1 * Q2, mul_ne_zero hQ1 hQ2, ?_, ?_⟩
  · rw [map_mul, map_mul]
    calc x * y * (algebraMap _ _ Q1 * algebraMap _ _ Q2)
      = (x * algebraMap _ _ Q1) * (y * algebraMap _ _ Q2) := by ring
      _ = algebraMap _ _ P1 * algebraMap _ _ P2 := by rw [h1, h2]
  · rcases hd1 with rfl | hd1
    · exact Or.inl (zero_mul _)
    · rcases hd2 with rfl | hd2
      · exact Or.inl (mul_zero _)
      · by_cases hP1 : P1 = 0
        · exact Or.inl (by simp [hP1])
        · by_cases hP2 : P2 = 0
          · exact Or.inl (by simp [hP2])
          · right
            rw [Polynomial.natDegree_mul hP1 hP2, Polynomial.natDegree_mul hQ1 hQ2]
            omega

lemma degAtInftyLe_mono {L : Type} [Field L] {D1 D2 : ℤ} (h : D1 ≤ D2)
    {x : FractionRing (Polynomial L)} (hx : degAtInftyLe L D1 x) :
    degAtInftyLe L D2 x := by
  obtain ⟨P, Q, hQ, heq, hd⟩ := hx
  exact ⟨P, Q, hQ, heq, hd.imp id fun h1 => by omega⟩

lemma exists_degAtInftyLe {L : Type} [Field L] (x : FractionRing (Polynomial L)) :
    ∃ D : ℤ, degAtInftyLe L D x := by
  induction x using Localization.induction_on with
  | H rs =>
    rcases rs with ⟨P, ⟨Q, hQ⟩⟩
    refine ⟨(P.natDegree : ℤ) - (Q.natDegree : ℤ), P, Q, nonZeroDivisors.ne_zero hQ, ?_,
      Or.inr (by omega)⟩
    rw [FractionRing.mk_eq_div, div_mul_cancel₀]
    exact (map_ne_zero_iff _
      (IsFractionRing.injective (Polynomial L) (FractionRing (Polynomial L)))).mpr
      (nonZeroDivisors.ne_zero hQ)

lemma poly_deg_of_degAtInftyLe {L : Type} [Field L] {D : ℤ} (hD : 0 ≤ D) {P : Polynomial L}
    (h : degAtInftyLe L D (algebraMap (Polynomial L) (FractionRing (Polynomial L)) P)) :
    P.natDegree ≤ D.toNat := by
  obtain ⟨P', Q, hQ, heq, hd⟩ := h
  rw [← map_mul] at heq
  have hPQ : P * Q = P' := IsFractionRing.injective (Polynomial L) (FractionRing (Polynomial L)) heq
  by_cases hP : P = 0
  · simp [hP]
  · rcases hd with hP0 | hle
    · rw [hP0] at hPQ
      exact absurd hPQ (mul_ne_zero hP hQ)
    · rw [← hPQ, Polynomial.natDegree_mul hP hQ] at hle
      omega

/-- Serre finiteness for `H^0(ℙ¹_L, N)`. -/
lemma finiteDimensional_cechH0 {L : Type} [Field L] (N : CohP1 L) :
    FiniteDimensional L (cechH0 N) := by
  classical
  let T0 := Submodule.torsion (Polynomial L) N.M0
  let T1 := Submodule.torsion (Polynomial L) N.M1
  have hfinT0 : FiniteDimensional L (Submodule.restrictScalars L T0) :=
    finiteDimensional_torsion_submodule
  have hfinT1 : FiniteDimensional L (Submodule.restrictScalars L T1) :=
    finiteDimensional_torsion_submodule
  let F0 := N.M0 ⧸ T0
  have : Module.Finite (Polynomial L) F0 := Module.Finite.of_surjective T0.mkQ T0.mkQ_surjective
  obtain ⟨sF, hsF⟩ := (inferInstance : Module.Finite (Polynomial L) F0).fg_top
  obtain ⟨r, b⟩ : Σ r : ℕ, Module.Basis (Fin r) (Polynomial L) F0 :=
    Module.basisOfFiniteTypeTorsionFree (s := (Subtype.val : sF → F0))
      (by simpa [Subtype.range_coe] using hsF)
  let K := FractionRing (Polynomial L)
  let alg : Polynomial L →+* K := algebraMap (Polynomial L) K
  have halg_inj : Function.Injective alg := IsFractionRing.injective (Polynomial L) K
  have hX_ne : alg Polynomial.X ≠ 0 :=
    (map_ne_zero_iff alg halg_inj).mpr Polynomial.X_ne_zero
  -- Map `ι0 : N.M0 → (Fin r → K)` factoring through `F0 = N.M0 ⧸ T0`
  let ι0 : N.M0 → (Fin r → K) := fun m0 i => alg (b.repr (T0.mkQ m0) i)
  have hι0_add : ∀ a b0 : N.M0, ι0 (a + b0) = ι0 a + ι0 b0 := fun a b0 => by
    ext i; simp [ι0, map_add]
  have hι0_smul : ∀ (p : Polynomial L) (m0 : N.M0), ι0 (p • m0) = fun i => alg p * ι0 m0 i := by
    intro p m0; ext i; simp [ι0, map_smul, map_mul]
  -- Extend `ι0` to `ι01 : N.M01 → (Fin r → K)`
  have hex_loc0 : ∀ v : N.M01, ∃ (d : ℕ) (m0 : N.M0),
      (LaurentPolynomial.T (d : ℤ) : LaurentPolynomial L) • v = N.res0 m0 := by
    intro v
    obtain ⟨d, m0, hm0⟩ := N.loc0.2.1 v
    refine ⟨d, m0, ?_⟩
    rw [← hm0]; congr 1
    rw [map_pow, show toLaurentPos L (Polynomial.X : Polynomial L) = LaurentPolynomial.T 1 from
      Polynomial.toLaurent_X, LaurentPolynomial.T_pow, mul_one]
  choose dv mv hmv using hex_loc0
  let ι01 : N.M01 → (Fin r → K) := fun v i => (alg Polynomial.X ^ dv v)⁻¹ * ι0 (mv v) i
  have hι01_eq : ∀ (v : N.M01) (d : ℕ) (m0 : N.M0),
      (LaurentPolynomial.T (d : ℤ) : LaurentPolynomial L) • v = N.res0 m0 →
      ∀ i, ι01 v i = (alg Polynomial.X ^ d)⁻¹ * ι0 m0 i := by
    intro v d m0 hdm i
    have hres : N.res0 ((Polynomial.X ^ d : Polynomial L) • mv v -
        (Polynomial.X ^ dv v : Polynomial L) • m0) = 0 := by
      rw [map_sub, N.loc0.1, N.loc0.1, map_pow, map_pow,
        show toLaurentPos L (Polynomial.X : Polynomial L) = LaurentPolynomial.T 1 from
          Polynomial.toLaurent_X,
        LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, mul_one, mul_one,
        ← hmv v, ← hdm, ← mul_smul, ← mul_smul, ← LaurentPolynomial.T_add,
        ← LaurentPolynomial.T_add,
        add_comm (d : ℤ) (dv v : ℤ), sub_self]
    obtain ⟨e, he⟩ := N.loc0.2.2 _ hres
    have h0 : ι0 ((Polynomial.X ^ e : Polynomial L) • ((Polynomial.X ^ d : Polynomial L) • mv v -
        (Polynomial.X ^ dv v : Polynomial L) • m0)) i = 0 := by
      rw [he]; simp [ι0]
    rw [hι0_smul, sub_eq_add_neg, hι0_add] at h0
    dsimp only at h0
    rw [Pi.add_apply, hι0_smul] at h0
    dsimp only at h0
    have hneg : ι0 (-((Polynomial.X ^ dv v : Polynomial L) • m0)) i =
        -(alg (Polynomial.X ^ dv v) * ι0 m0 i) := by
      have : -((Polynomial.X ^ dv v : Polynomial L) • m0) =
          (-(Polynomial.X ^ dv v : Polynomial L)) • m0 := by simp
      rw [this, hι0_smul, map_neg]
      dsimp only
      rw [neg_mul]
    rw [hneg] at h0
    have hXe : alg (Polynomial.X ^ e) ≠ 0 := by rw [map_pow]; exact pow_ne_zero e hX_ne
    have hsub0 : alg (Polynomial.X ^ d) * ι0 (mv v) i -
        alg (Polynomial.X ^ dv v) * ι0 m0 i = 0 := by
      have := mul_eq_zero.mp h0
      rcases this with h1 | h1
      · exact absurd h1 hXe
      · exact h1
    have heq := sub_eq_zero.mp hsub0
    rw [map_pow, map_pow] at heq
    have hXd : alg Polynomial.X ^ d ≠ 0 := pow_ne_zero d hX_ne
    have hXdv : alg Polynomial.X ^ dv v ≠ 0 := pow_ne_zero (dv v) hX_ne
    dsimp [ι01]
    have h1 : (alg Polynomial.X ^ dv v)⁻¹ * ι0 (mv v) i =
        (alg Polynomial.X ^ dv v)⁻¹ * ((alg Polynomial.X ^ d)⁻¹ *
          (alg Polynomial.X ^ d * ι0 (mv v) i)) := by
      rw [← mul_assoc (alg Polynomial.X ^ d)⁻¹, inv_mul_cancel₀ hXd, one_mul]
    rw [h1, heq, mul_left_comm, ← mul_assoc (alg Polynomial.X ^ dv v)⁻¹,
      inv_mul_cancel₀ hXdv, one_mul]
  have hι01_res0 : ∀ (m0 : N.M0) (i : Fin r), ι01 (N.res0 m0) i = ι0 m0 i := by
    intro m0 i
    rw [hι01_eq (N.res0 m0) 0 m0 (by simp) i]
    simp
  have hι01_add : ∀ (v1 v2 : N.M01) (i : Fin r), ι01 (v1 + v2) i = ι01 v1 i + ι01 v2 i := by
    intro v1 v2 i
    have hsum : (LaurentPolynomial.T ((dv v1 + dv v2 : ℕ) : ℤ) : LaurentPolynomial L) • (v1 + v2) =
        N.res0 ((Polynomial.X ^ dv v2 : Polynomial L) • mv v1 +
          (Polynomial.X ^ dv v1 : Polynomial L) • mv v2) := by
      rw [map_add, N.loc0.1, N.loc0.1, map_pow, map_pow,
        show toLaurentPos L (Polynomial.X : Polynomial L) = LaurentPolynomial.T 1 from
          Polynomial.toLaurent_X,
        LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, mul_one, mul_one,
        ← hmv v1, ← hmv v2, ← mul_smul, ← mul_smul, ← LaurentPolynomial.T_add,
        ← LaurentPolynomial.T_add, smul_add]
      have h1 : (dv v2 : ℤ) + (dv v1 : ℤ) = ((dv v1 + dv v2 : ℕ) : ℤ) := by omega
      have h2 : (dv v1 : ℤ) + (dv v2 : ℤ) = ((dv v1 + dv v2 : ℕ) : ℤ) := by omega
      rw [h1, h2]
    rw [hι01_eq (v1 + v2) (dv v1 + dv v2) _ hsum i, hι0_add, Pi.add_apply, hι0_smul, hι0_smul,
      map_pow, map_pow]
    have hX1 : alg Polynomial.X ^ dv v1 ≠ 0 := pow_ne_zero _ hX_ne
    have hX2 : alg Polynomial.X ^ dv v2 ≠ 0 := pow_ne_zero _ hX_ne
    dsimp [ι01]
    rw [pow_add, mul_inv, mul_add]
    have h1 : (alg Polynomial.X ^ dv v1)⁻¹ * (alg Polynomial.X ^ dv v2)⁻¹ *
        (alg Polynomial.X ^ dv v2 * ι0 (mv v1) i) =
          (alg Polynomial.X ^ dv v1)⁻¹ * ι0 (mv v1) i := by
      rw [mul_assoc, ← mul_assoc (alg Polynomial.X ^ dv v2)⁻¹, inv_mul_cancel₀ hX2, one_mul]
    have h2 : (alg Polynomial.X ^ dv v1)⁻¹ * (alg Polynomial.X ^ dv v2)⁻¹ *
        (alg Polynomial.X ^ dv v1 * ι0 (mv v2) i) =
          (alg Polynomial.X ^ dv v2)⁻¹ * ι0 (mv v2) i := by
      rw [mul_comm (alg Polynomial.X ^ dv v1)⁻¹, mul_assoc,
        ← mul_assoc (alg Polynomial.X ^ dv v1)⁻¹, inv_mul_cancel₀ hX1, one_mul]
    rw [h1, h2]
  have hι01_T : ∀ (n : ℤ) (v : N.M01) (i : Fin r),
      ι01 ((LaurentPolynomial.T n : LaurentPolynomial L) • v) i =
        alg Polynomial.X ^ n * ι01 v i := by
    intro n v i
    let d : ℕ := (dv v : ℤ).toNat + (-n).toNat
    have hdn : 0 ≤ (d : ℤ) + n - (dv v : ℤ) := by omega
    let k0 : ℕ := ((d : ℤ) + n - (dv v : ℤ)).toNat
    have hEq : (LaurentPolynomial.T (d : ℤ) : LaurentPolynomial L) •
        ((LaurentPolynomial.T n : LaurentPolynomial L) • v) =
        N.res0 ((Polynomial.X ^ k0 : Polynomial L) • mv v) := by
      rw [N.loc0.1, map_pow,
        show toLaurentPos L (Polynomial.X : Polynomial L) = LaurentPolynomial.T 1 from
        Polynomial.toLaurent_X, LaurentPolynomial.T_pow, mul_one, ← hmv v, ← mul_smul,
        ← mul_smul, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
      congr 2; omega
    rw [hι01_eq _ d _ hEq i, hι0_smul, map_pow]
    dsimp [ι01]
    have hpow : alg Polynomial.X ^ k0 = alg Polynomial.X ^ (d : ℤ) * alg Polynomial.X ^ n *
        (alg Polynomial.X ^ dv v)⁻¹ := by
      rw [← zpow_natCast, ← zpow_natCast (alg Polynomial.X) (dv v), ← zpow_neg,
        ← zpow_add₀ hX_ne, ← zpow_add₀ hX_ne]
      congr 1; omega
    rw [hpow, zpow_natCast]
    have hXd : alg Polynomial.X ^ d ≠ 0 := pow_ne_zero _ hX_ne
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hXd, one_mul, mul_assoc]
  have hι01_C : ∀ (c : L) (v : N.M01) (i : Fin r),
      ι01 ((LaurentPolynomial.C c : LaurentPolynomial L) • v) i =
        alg (Polynomial.C c) * ι01 v i := by
    intro c v i
    have hEq : (LaurentPolynomial.T (dv v : ℤ) : LaurentPolynomial L) •
        ((LaurentPolynomial.C c : LaurentPolynomial L) • v) =
        N.res0 (Polynomial.C c • mv v) := by
      rw [N.loc0.1, toLaurentPos, Polynomial.toLaurent_C, ← hmv v, ← mul_smul, ← mul_smul,
        mul_comm (LaurentPolynomial.C c)]
    rw [hι01_eq _ (dv v) _ hEq i, hι0_smul]
    dsimp [ι01]; ring
  -- Evaluation of `p : Polynomial L` at `X⁻¹` in `K` has `degAtInftyLe L 0`!
  let evalInv : Polynomial L →+* K :=
    Polynomial.eval₂RingHom (alg.comp Polynomial.C) (alg Polynomial.X)⁻¹
  have hevalInv_deg : ∀ p : Polynomial L, degAtInftyLe L 0 (evalInv p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact degAtInftyLe_add ha hb
    | monomial n c =>
      have h1 : evalInv (Polynomial.monomial n c) =
          alg (Polynomial.C c) * (alg Polynomial.X)⁻¹ ^ n :=
        Polynomial.eval₂_monomial _ _
      rw [h1]
      refine ⟨Polynomial.C c, Polynomial.X ^ n, pow_ne_zero n Polynomial.X_ne_zero, ?_, ?_⟩
      · rw [map_pow, mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero n hX_ne), mul_one]
      · right
        rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega
  have hι01_res1_smul : ∀ (p : Polynomial L) (u : N.M1) (i : Fin r),
      ι01 (N.res1 (p • u)) i = evalInv p * ι01 (N.res1 u) i := by
    intro p u i
    rw [N.loc1.1]
    induction p using Polynomial.induction_on' with
    | add a b ha hb =>
      rw [map_add, map_add, add_smul, hι01_add, ha, hb, add_mul]
    | monomial n c =>
      rw [toLaurentNeg_monomial, mul_smul, hι01_C, hι01_T,
        show evalInv (Polynomial.monomial n c) = alg (Polynomial.C c) * (alg Polynomial.X)⁻¹ ^ n
          from Polynomial.eval₂_monomial _ _, zpow_neg, zpow_natCast, inv_pow, mul_assoc]
  -- Pick finite generators of `N.M1` and bound degree at `∞`!
  obtain ⟨s1, hs1⟩ := N.fin1.fg_top
  have hdeg_gen : ∀ (e : s1) (i : Fin r), ∃ D : ℤ, degAtInftyLe L D (ι01 (N.res1 (e : N.M1)) i) :=
    fun e i => exists_degAtInftyLe _
  choose Dei hDei using hdeg_gen
  -- Use `Dnat` as the maximum nonnegative degree bound across generators
  let Dnat : ℕ := (s1.attach ×ˢ (Finset.univ : Finset (Fin r))).sup fun p => (Dei p.1 p.2).toNat
  have hbound : ∀ (e : s1) (i : Fin r), degAtInftyLe L (Dnat : ℤ) (ι01 (N.res1 (e : N.M1)) i) := by
    intro e i
    have hle : (Dei e i).toNat ≤ Dnat :=
      Finset.le_sup (s := s1.attach ×ˢ Finset.univ)
        (f := fun p : s1 × Fin r => (Dei p.1 p.2).toNat)
        (b := (e, i))
        (Finset.mem_product.mpr ⟨Finset.mem_attach _ e, Finset.mem_univ i⟩)
    exact degAtInftyLe_mono (by omega) (hDei e i)
  -- Now for any `(m0, m1) ∈ cechH0 N`, every `b.repr (T0.mkQ m0) i` has `natDegree ≤ Dnat`!
  have hdeg_H0 : ∀ (x : cechH0 N) (i : Fin r),
      (b.repr (T0.mkQ x.1.1) i).natDegree ≤ Dnat := by
    intro x i
    have hx : N.res0 x.1.1 = N.res1 x.1.2 := sub_eq_zero.mp (LinearMap.mem_ker.mp x.2)
    have hmem1 : x.1.2 ∈ Submodule.span (Polynomial L) (s1 : Set N.M1) := by rw [hs1]; trivial
    obtain ⟨c, hc⟩ :=
      Finsupp.mem_span_iff_linearCombination (Polynomial L) (s1 : Set N.M1) x.1.2 |>.mp hmem1
    have hι_eq : ι0 x.1.1 i = ∑ e ∈ c.support, evalInv (c e) * ι01 (N.res1 (e : N.M1)) i := by
      rw [← hι01_res0, hx, ← hc, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      have hsum : ∀ {α : Type} (t : Finset α) (f : α → N.M01),
          ι01 (∑ e ∈ t, f e) i = ∑ e ∈ t, ι01 (f e) i := by
        intro α t f
        induction t using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          have h0 := hι01_res0 0 i
          rw [map_zero] at h0
          rw [h0]; simp [ι0]
        | insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, hι01_add, ih]
      rw [hsum]
      refine Finset.sum_congr rfl fun e _ => hι01_res1_smul (c e) e i
    have hdeg_sum : degAtInftyLe L (Dnat : ℤ) (ι0 x.1.1 i) := by
      rw [hι_eq]
      induction c.support using Finset.induction_on with
      | empty => simpa using degAtInftyLe_zero (D := (Dnat : ℤ))
      | insert a t ha ih =>
        rw [Finset.sum_insert ha]
        have hterm := degAtInftyLe_mul (hevalInv_deg (c a)) (hbound a i)
        rw [zero_add] at hterm
        exact degAtInftyLe_add hterm ih
    have := poly_deg_of_degAtInftyLe (D := (Dnat : ℤ)) (by omega) hdeg_sum
    simpa using this
  -- Project `fstH0 : cechH0 N →ₗ[L] N.M0`: kernel injects into `T1`,
  -- range maps into `Fin r × Fin (Dnat + 1) → L` with kernel injecting into `T0`.
  let fstH0 : cechH0 N →ₗ[L] N.M0 :=
    { toFun := fun x => x.1.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker_fst : FiniteDimensional L (LinearMap.ker fstH0) := by
    let π1 : LinearMap.ker fstH0 →ₗ[L] Submodule.restrictScalars L T1 :=
      { toFun := fun x => ⟨x.1.1.2, by
          have hx0 : x.1.1.1 = 0 := LinearMap.mem_ker.mp x.2
          have hres : N.res1 x.1.1.2 = 0 := by
            have hker := LinearMap.mem_ker.mp x.1.2
            change N.res0 x.1.1.1 - N.res1 x.1.1.2 = 0 at hker
            rw [hx0, map_zero, zero_sub, neg_eq_zero] at hker
            exact hker
          obtain ⟨d, hd⟩ := N.loc1.2.2 x.1.1.2 hres
          exact ⟨⟨Polynomial.X ^ d, mem_nonZeroDivisors_of_ne_zero
            (pow_ne_zero d Polynomial.X_ne_zero)⟩, hd⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hπ1_inj : Function.Injective π1 := by
      intro x y hxy
      have hy2 : x.1.1.2 = y.1.1.2 := congrArg Subtype.val hxy
      have hx1 : x.1.1.1 = 0 := LinearMap.mem_ker.mp x.2
      have hy1 : y.1.1.1 = 0 := LinearMap.mem_ker.mp y.2
      apply Subtype.ext; apply Subtype.ext
      exact Prod.ext (hx1.trans hy1.symm) hy2
    exact @FiniteDimensional.of_injective L _ _ _ _ _ _ _ π1 hπ1_inj hfinT1
  let ψ : LinearMap.range fstH0 →ₗ[L] (Fin r × Fin (Dnat + 1) → L) :=
    { toFun := fun m p => (b.repr (T0.mkQ m.1) p.1).coeff p.2.1
      map_add' := fun x y => by ext p; simp [map_add]
      map_smul' := fun c x => by
        ext p
        change (b.repr (T0.mkQ (c • x.1)) p.1).coeff p.2.1 =
          c * (b.repr (T0.mkQ x.1) p.1).coeff p.2.1
        rw [← algebraMap_smul (Polynomial L) c x.1, map_smul, map_smul, Finsupp.coe_smul,
          Pi.smul_apply, Polynomial.algebraMap_eq, smul_eq_mul, Polynomial.coeff_C_mul] }
  have hker_ψ : FiniteDimensional L (LinearMap.ker ψ) := by
    let π0 : LinearMap.ker ψ →ₗ[L] Submodule.restrictScalars L T0 :=
      { toFun := fun m => ⟨m.1.1, by
          obtain ⟨x, hx⟩ := m.1.2
          have hq0 : T0.mkQ m.1.1 = 0 := by
            apply b.repr.injective
            rw [map_zero]
            apply Finsupp.ext; intro i
            apply Polynomial.ext; intro n
            rw [Finsupp.coe_zero, Pi.zero_apply, Polynomial.coeff_zero]
            by_cases hn : n < Dnat + 1
            · have hm0 := LinearMap.mem_ker.mp m.2
              exact congrArg (fun f : Fin r × Fin (Dnat + 1) → L => f (i, ⟨n, hn⟩)) hm0
            · have hdeg := hdeg_H0 x i
              have hx' : x.1.1 = m.1.1 := hx
              rw [hx'] at hdeg
              exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega))
          exact (Submodule.Quotient.mk_eq_zero T0).mp hq0⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hπ0_inj : Function.Injective π0 := fun x y h => by
      have h1 : x.1.1 = y.1.1 :=
        congrArg (Subtype.val : Submodule.restrictScalars L T0 → N.M0) h
      exact Subtype.ext (Subtype.ext h1)
    exact @FiniteDimensional.of_injective L _ _ _ _ _ _ _ π0 hπ0_inj hfinT0
  have hran_ψ : FiniteDimensional L (LinearMap.range ψ) :=
    Submodule.finiteDimensional_of_le le_top
  have hran_fst : FiniteDimensional L (LinearMap.range fstH0) :=
    @finiteDimensional_of_ker_range L _ _ _ _ _ _ _ ψ hker_ψ hran_ψ
  exact @finiteDimensional_of_ker_range L _ _ _ _ _ _ _ fstH0 hker_fst hran_fst

/-- Euler characteristic of a coherent sheaf on `ℙ¹_L`. -/
noncomputable def chiP1 {L : Type} [Field L] (N : CohP1 L) : ℤ :=
  (Module.finrank L (cechH0 N) : ℤ) - (Module.finrank L (cechH1 N) : ℤ)

/-- 6-term Snake Lemma additivity of Euler characteristic on a short exact sequence of
2-term complexes of `L`-vector spaces with finite-dimensional cohomology. -/
lemma chi_add_of_shortExact_complex {L : Type} [Field L]
    {A0 B0 C0 A1 B1 C1 : Type}
    [AddCommGroup A0] [Module L A0] [AddCommGroup B0] [Module L B0] [AddCommGroup C0] [Module L C0]
    [AddCommGroup A1] [Module L A1] [AddCommGroup B1] [Module L B1] [AddCommGroup C1] [Module L C1]
    (dA : A0 →ₗ[L] A1) (dB : B0 →ₗ[L] B1) (dC : C0 →ₗ[L] C1)
    (α0 : A0 →ₗ[L] B0) (β0 : B0 →ₗ[L] C0) (α1 : A1 →ₗ[L] B1) (β1 : B1 →ₗ[L] C1)
    (hα0 : Function.Injective α0) (hβ0 : Function.Surjective β0)
    (hex0 : LinearMap.range α0 = LinearMap.ker β0)
    (hα1 : Function.Injective α1) (hβ1 : Function.Surjective β1)
    (hex1 : LinearMap.range α1 = LinearMap.ker β1)
    (hcommα : ∀ a, dB (α0 a) = α1 (dA a)) (hcommβ : ∀ b, dC (β0 b) = β1 (dB b))
    [FiniteDimensional L (LinearMap.ker dA)] [FiniteDimensional L (A1 ⧸ LinearMap.range dA)]
    [FiniteDimensional L (LinearMap.ker dB)] [FiniteDimensional L (B1 ⧸ LinearMap.range dB)]
    [FiniteDimensional L (LinearMap.ker dC)] [FiniteDimensional L (C1 ⧸ LinearMap.range dC)] :
    (Module.finrank L (LinearMap.ker dB) : ℤ) - (Module.finrank L (B1 ⧸ LinearMap.range dB) : ℤ) =
    ((Module.finrank L (LinearMap.ker dA) : ℤ) - (Module.finrank L (A1 ⧸ LinearMap.range dA) : ℤ)) +
    ((Module.finrank L (LinearMap.ker dC) : ℤ) -
      (Module.finrank L (C1 ⧸ LinearMap.range dC) : ℤ)) := by
  classical
  -- 1. `i0 : ker dA → ker dB`
  let i0 : LinearMap.ker dA →ₗ[L] LinearMap.ker dB :=
    { toFun := fun a => ⟨α0 a.1, by
        rw [LinearMap.mem_ker, hcommα, LinearMap.mem_ker.mp a.2, map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add α0 x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul α0 c x.1) }
  have hi0_inj : Function.Injective i0 := fun x y h =>
    Subtype.ext (hα0 (congrArg Subtype.val h))
  -- 2. `p0 : ker dB → ker dC`
  let p0 : LinearMap.ker dB →ₗ[L] LinearMap.ker dC :=
    { toFun := fun b => ⟨β0 b.1, by
        rw [LinearMap.mem_ker, hcommβ, LinearMap.mem_ker.mp b.2, map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add β0 x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul β0 c x.1) }
  have hker_p0 : LinearMap.range i0 = LinearMap.ker p0 := by
    ext ⟨b, hb⟩
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨a, ha⟩, h⟩
      have hab : α0 a = b := congrArg Subtype.val h
      apply Subtype.ext
      change β0 b = 0
      rw [← hab]
      exact LinearMap.mem_ker.mp (hex0 ▸ ⟨a, rfl⟩)
    · intro hβb
      have hb_ker : b ∈ LinearMap.ker β0 := congrArg Subtype.val hβb
      obtain ⟨a, ha⟩ := hex0.symm ▸ hb_ker
      have ha_ker : a ∈ LinearMap.ker dA := by
        rw [LinearMap.mem_ker]
        apply hα1
        rw [← hcommα, ha, LinearMap.mem_ker.mp hb, map_zero]
      exact ⟨⟨a, ha_ker⟩, Subtype.ext ha⟩
  -- 3. Snake connecting map `δ : ker dC → A1 ⧸ range dA`
  let qA := Submodule.mkQ (LinearMap.range dA)
  have hlift : ∀ c : LinearMap.ker dC, ∃ (b : B0) (a1 : A1), β0 b = c.1 ∧ α1 a1 = dB b := by
    intro c
    obtain ⟨b, hb⟩ := hβ0 c.1
    have hdb_ker : dB b ∈ LinearMap.ker β1 := by
      rw [LinearMap.mem_ker, ← hcommβ, hb, LinearMap.mem_ker.mp c.2]
    obtain ⟨a1, ha1⟩ := hex1.symm ▸ hdb_ker
    exact ⟨b, a1, hb, ha1⟩
  have hδ_wd : ∀ {c : LinearMap.ker dC} {b b' : B0} {a1 a1' : A1},
      β0 b = c.1 → α1 a1 = dB b → β0 b' = c.1 → α1 a1' = dB b' → qA a1 = qA a1' := by
    intro c b b' a1 a1' hb ha1 hb' ha1'
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    have hdiff : b - b' ∈ LinearMap.ker β0 := by
      rw [LinearMap.mem_ker, map_sub, hb, hb', sub_self]
    obtain ⟨a0, ha0⟩ := hex0.symm ▸ hdiff
    refine ⟨a0, ?_⟩
    apply hα1
    rw [← hcommα, ha0, map_sub, map_sub, ha1, ha1']
  choose bC aC hbC haC using hlift
  let δ : LinearMap.ker dC →ₗ[L] (A1 ⧸ LinearMap.range dA) :=
    { toFun := fun c => qA (aC c)
      map_add' := fun c1 c2 => by
        rw [← map_add]
        exact hδ_wd (b' := bC c1 + bC c2) (a1' := aC c1 + aC c2) (hbC (c1 + c2)) (haC (c1 + c2))
          (by rw [map_add, hbC, hbC]; rfl) (by rw [map_add, map_add, haC, haC])
      map_smul' := fun r c => by
        rw [RingHom.id_apply, ← map_smul]
        exact hδ_wd (b' := r • bC c) (a1' := r • aC c) (hbC (r • c)) (haC (r • c))
          (by rw [map_smul, hbC]; rfl) (by rw [map_smul, map_smul, haC]) }
  have hker_δ : LinearMap.range p0 = LinearMap.ker δ := by
    ext c
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨b, hb⟩, rfl⟩
      exact (hδ_wd (hbC _) (haC _) rfl
        (by rw [map_zero, LinearMap.mem_ker.mp hb])).trans (map_zero qA)
    · intro hδc
      have ha_mem : aC c ∈ LinearMap.range dA := (Submodule.Quotient.mk_eq_zero _).mp hδc
      obtain ⟨a0, ha0⟩ := ha_mem
      refine ⟨⟨bC c - α0 a0, ?_⟩, Subtype.ext ?_⟩
      · rw [LinearMap.mem_ker, map_sub, hcommα, ha0, haC c, sub_self]
      · change β0 (bC c - α0 a0) = c.1
        rw [map_sub, hbC c, LinearMap.mem_ker.mp (hex0 ▸ ⟨a0, rfl⟩), sub_zero]
  -- 4. `i1 : (A1 ⧸ range dA) → (B1 ⧸ range dB)`
  let i1 : (A1 ⧸ LinearMap.range dA) →ₗ[L] (B1 ⧸ LinearMap.range dB) :=
    Submodule.mapQ (LinearMap.range dA) (LinearMap.range dB) α1 (by
      rintro _ ⟨a0, rfl⟩; exact ⟨α0 a0, hcommα a0⟩)
  have hker_i1 : LinearMap.range δ = LinearMap.ker i1 := by
    ext x
    obtain ⟨a1, rfl⟩ := Submodule.mkQ_surjective _ x
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨c, hc⟩
      rw [← hc]
      change Submodule.Quotient.mk (α1 (aC c)) = (0 : B1 ⧸ LinearMap.range dB)
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨bC c, (haC c).symm⟩
    · intro hi1
      have hmem : α1 a1 ∈ LinearMap.range dB := (Submodule.Quotient.mk_eq_zero _).mp hi1
      obtain ⟨b, hb⟩ := hmem
      have hc_ker : β0 b ∈ LinearMap.ker dC := by
        rw [LinearMap.mem_ker, hcommβ, hb]
        exact LinearMap.mem_ker.mp (hex1 ▸ ⟨a1, rfl⟩)
      refine ⟨⟨β0 b, hc_ker⟩, ?_⟩
      exact hδ_wd (hbC ⟨β0 b, hc_ker⟩) (haC ⟨β0 b, hc_ker⟩) rfl hb.symm
  -- 5. `p1 : (B1 ⧸ range dB) → (C1 ⧸ range dC)`
  let p1 : (B1 ⧸ LinearMap.range dB) →ₗ[L] (C1 ⧸ LinearMap.range dC) :=
    Submodule.mapQ (LinearMap.range dB) (LinearMap.range dC) β1 (by
      rintro _ ⟨b0, rfl⟩; exact ⟨β0 b0, hcommβ b0⟩)
  have hp1_surj : Function.Surjective p1 := by
    intro x
    obtain ⟨c1, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨b1, rfl⟩ := hβ1 c1
    exact ⟨Submodule.Quotient.mk b1, rfl⟩
  have hker_p1 : LinearMap.range i1 = LinearMap.ker p1 := by
    ext x
    obtain ⟨b1, rfl⟩ := Submodule.mkQ_surjective _ x
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨a1, rfl⟩ := Submodule.mkQ_surjective _ y
      rw [← hy]
      change Submodule.Quotient.mk (β1 (α1 a1)) = (0 : C1 ⧸ LinearMap.range dC)
      rw [LinearMap.mem_ker.mp (hex1 ▸ ⟨a1, rfl⟩), Submodule.Quotient.mk_zero]
    · intro hp1
      have hmem : β1 b1 ∈ LinearMap.range dC := (Submodule.Quotient.mk_eq_zero _).mp hp1
      obtain ⟨c0, hc0⟩ := hmem
      obtain ⟨b0, rfl⟩ := hβ0 c0
      have hdiff : b1 - dB b0 ∈ LinearMap.ker β1 := by
        rw [LinearMap.mem_ker, map_sub, ← hcommβ, hc0, sub_self]
      obtain ⟨a1, ha1⟩ := hex1.symm ▸ hdiff
      refine ⟨Submodule.Quotient.mk a1, ?_⟩
      change Submodule.Quotient.mk (α1 a1) = Submodule.Quotient.mk b1
      rw [Submodule.Quotient.eq, ha1]
      have : b1 - dB b0 - b1 = -(dB b0) := by abel
      rw [this]
      exact Submodule.neg_mem _ ⟨b0, rfl⟩
  -- Rank-nullity on the 5 maps!
  have hr_i0 : Module.finrank L (LinearMap.range i0) = Module.finrank L (LinearMap.ker dA) :=
    LinearMap.finrank_range_of_inj hi0_inj
  have hr_p0 := LinearMap.finrank_range_add_finrank_ker p0
  have hr_δ := LinearMap.finrank_range_add_finrank_ker δ
  have hr_i1 := LinearMap.finrank_range_add_finrank_ker i1
  have hr_p1 := LinearMap.finrank_range_add_finrank_ker p1
  have htop_p1 : Module.finrank L (LinearMap.range p1) =
      Module.finrank L (C1 ⧸ LinearMap.range dC) := by
    rw [LinearMap.range_eq_top.mpr hp1_surj, finrank_top]
  rw [← hker_p0, hr_i0] at hr_p0
  rw [← hker_δ] at hr_δ
  rw [← hker_i1] at hr_i1
  rw [← hker_p1, htop_p1] at hr_p1
  omega

/-! ### Generic fiber functor `CohP1P1 k → CohP1 (FractionRing (Polynomial k))` -/

noncomputable abbrev GenSubmon (k : Type) [Field k] : Submonoid (Polynomial k) :=
  nonZeroDivisors (Polynomial k)

abbrev GenField (k : Type) [Field k] : Type :=
  FractionRing (Polynomial k)

/-- Wrapper restricting a `B00 k`-module along `qRingMap k : Polynomial k →+* B00 k`. -/
structure Restr0 (k : Type) [Field k] (M : Type) [AddCommGroup M] [Module (B00 k) M] where
  val : M

noncomputable instance {k : Type} [Field k] (M : Type) [AddCommGroup M] [Module (B00 k) M] :
    AddCommGroup (Restr0 k M) :=
  let e : Restr0 k M ≃ M := ⟨Restr0.val, Restr0.mk, fun _ => rfl, fun _ => rfl⟩
  e.addCommGroup

noncomputable instance {k : Type} [Field k] (M : Type) [AddCommGroup M] [Module (B00 k) M] :
    Module (Polynomial k) (Restr0 k M) where
  smul r a := ⟨Polynomial.C r • a.val⟩
  one_smul a := congrArg Restr0.mk (by simp)
  mul_smul r s a := congrArg Restr0.mk (by
    change Polynomial.C (r * s) • a.val = Polynomial.C r • (Polynomial.C s • a.val)
    rw [map_mul, mul_smul])
  smul_zero r := congrArg Restr0.mk (smul_zero _)
  smul_add r a b := congrArg Restr0.mk (smul_add _ _ _)
  add_smul r s a := congrArg Restr0.mk (by
    change Polynomial.C (r + s) • a.val = Polynomial.C r • a.val + Polynomial.C s • a.val
    rw [map_add, add_smul])
  zero_smul a := congrArg Restr0.mk (by simp)

/-- Wrapper restricting a `Bv k`-module along `LaurentPolynomial.C : Polynomial k →+* Bv k`. -/
structure RestrV (k : Type) [Field k] (M : Type) [AddCommGroup M] [Module (Bv k) M] where
  val : M

noncomputable instance {k : Type} [Field k] (M : Type) [AddCommGroup M] [Module (Bv k) M] :
    AddCommGroup (RestrV k M) :=
  let e : RestrV k M ≃ M := ⟨RestrV.val, RestrV.mk, fun _ => rfl, fun _ => rfl⟩
  e.addCommGroup

noncomputable instance {k : Type} [Field k] (M : Type) [AddCommGroup M] [Module (Bv k) M] :
    Module (Polynomial k) (RestrV k M) where
  smul r a := ⟨LaurentPolynomial.C r • a.val⟩
  one_smul a := congrArg RestrV.mk (by simp)
  mul_smul r s a := congrArg RestrV.mk (by
    change LaurentPolynomial.C (r * s) • a.val =
      LaurentPolynomial.C r • (LaurentPolynomial.C s • a.val)
    rw [map_mul, mul_smul])
  smul_zero r := congrArg RestrV.mk (smul_zero _)
  smul_add r a b := congrArg RestrV.mk (smul_add _ _ _)
  add_smul r s a := congrArg RestrV.mk (by
    change LaurentPolynomial.C (r + s) • a.val =
      LaurentPolynomial.C r • a.val + LaurentPolynomial.C s • a.val
    rw [map_add, add_smul])
  zero_smul a := congrArg RestrV.mk (by simp)

/-- `GenField k`-linear localization functor on `Polynomial k`-modules. -/
noncomputable def locMapL (k : Type) [Field k] {M N : Type}
    [AddCommGroup M] [Module (Polynomial k) M] [AddCommGroup N] [Module (Polynomial k) N]
    (f : M →ₗ[Polynomial k] N) :
    LocalizedModule (GenSubmon k) M →ₗ[GenField k] LocalizedModule (GenSubmon k) N where
  toFun := IsLocalizedModule.map (GenSubmon k)
    (LocalizedModule.mkLinearMap (GenSubmon k) M)
    (LocalizedModule.mkLinearMap (GenSubmon k) N) f
  map_add' := map_add _
  map_smul' c x := by
    induction c using Localization.induction_on with
    | H rs =>
      rcases rs with ⟨r, u⟩
      induction x using LocalizedModule.induction_on with
      | h m s =>
        rw [RingHom.id_apply, LocalizedModule.mk_smul_mk,
          IsLocalizedModule.map_LocalizedModules, IsLocalizedModule.map_LocalizedModules,
          LocalizedModule.mk_smul_mk, map_smul]

lemma locMapL_mk {k : Type} [Field k] {M N : Type}
    [AddCommGroup M] [Module (Polynomial k) M] [AddCommGroup N] [Module (Polynomial k) N]
    (f : M →ₗ[Polynomial k] N) (m : M) (s : GenSubmon k) :
    locMapL k f (LocalizedModule.mk m s) = LocalizedModule.mk (f m) s :=
  IsLocalizedModule.map_LocalizedModules (GenSubmon k) f m s

abbrev Loc0 (k : Type) [Field k] (M : Type) [AddCommGroup M] [Module (B00 k) M] : Type :=
  LocalizedModule (GenSubmon k) (Restr0 k M)

abbrev LocV (k : Type) [Field k] (M : Type) [AddCommGroup M] [Module (Bv k) M] : Type :=
  LocalizedModule (GenSubmon k) (RestrV k M)

/-- Endomorphism `m ↦ X • m` on `Loc0 k M`. -/
noncomputable def xEnd0 (k : Type) [Field k] (M : Type) [AddCommGroup M] [Module (B00 k) M] :
    Module.End (GenField k) (Loc0 k M) :=
  locMapL k
    { toFun := fun a => ⟨(Polynomial.X : B00 k) • a.val⟩
      map_add' := fun _ _ => congrArg Restr0.mk (smul_add _ _ _)
      map_smul' := fun _ _ => congrArg Restr0.mk (smul_comm _ _ _) }

/-- `Polynomial (GenField k)`-algebra action on `Loc0 k M`. -/
noncomputable def polyAct0 (k : Type) [Field k] (M : Type) [AddCommGroup M] [Module (B00 k) M] :
    Polynomial (GenField k) →ₐ[GenField k] Module.End (GenField k) (Loc0 k M) :=
  Polynomial.aeval (xEnd0 k M)

lemma polyAct0_map_mk {k : Type} [Field k] {M : Type} [AddCommGroup M] [Module (B00 k) M]
    (f : B00 k) (m : M) (s : GenSubmon k) :
    polyAct0 k M (Polynomial.map (algebraMap (Polynomial k) (GenField k)) f)
      (LocalizedModule.mk (⟨m⟩ : Restr0 k M) s) =
      LocalizedModule.mk (⟨f • m⟩ : Restr0 k M) s := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, map_add, LinearMap.add_apply, hp, hq, add_smul,
      LocalizedModule.mk_add_mk]
    rw [← LocalizedModule.mk_cancel_common_left s s (⟨p • m + q • m⟩ : Restr0 k M)]
    congr 1
    exact congrArg Restr0.mk (by
      change Polynomial.C s.1 • (p • m) + Polynomial.C s.1 • (q • m) =
        Polynomial.C s.1 • (p • m + q • m)
      rw [smul_add])
  | monomial n r =>
    rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, polyAct0, map_mul, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_X, Module.End.mul_apply]
    have hpow : ∀ (j : ℕ) (a : M), ((xEnd0 k M) ^ j) (LocalizedModule.mk (⟨a⟩ : Restr0 k M) s) =
        LocalizedModule.mk ⟨(Polynomial.X ^ j : B00 k) • a⟩ s := by
      intro j a
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', Module.End.mul_apply, ih, xEnd0, locMapL_mk]
        congr 1
        exact congrArg Restr0.mk (by rw [← mul_smul, ← pow_succ'])
    rw [hpow, Module.algebraMap_end_apply]
    change (Localization.mk r 1 : GenField k) •
        LocalizedModule.mk (⟨(Polynomial.X ^ n : B00 k) • m⟩ : Restr0 k M) s = _
    rw [LocalizedModule.mk_smul_mk, one_mul]
    congr 1
    exact congrArg Restr0.mk (by
      change Polynomial.C r • (Polynomial.X ^ n : B00 k) • m = _
      rw [← mul_smul, Polynomial.C_mul_X_pow_eq_monomial])

/-- Unit endomorphism `n ↦ T 1 • n` on `LocV k N`. -/
noncomputable def tUnitV (k : Type) [Field k] (N : Type) [AddCommGroup N] [Module (Bv k) N] :
    (Module.End (GenField k) (LocV k N))ˣ where
  val := locMapL k
    { toFun := fun a => ⟨(LaurentPolynomial.T 1 : Bv k) • a.val⟩
      map_add' := fun _ _ => congrArg RestrV.mk (smul_add _ _ _)
      map_smul' := fun _ _ => congrArg RestrV.mk (smul_comm _ _ _) }
  inv := locMapL k
    { toFun := fun a => ⟨(LaurentPolynomial.T (-1) : Bv k) • a.val⟩
      map_add' := fun _ _ => congrArg RestrV.mk (smul_add _ _ _)
      map_smul' := fun _ _ => congrArg RestrV.mk (smul_comm _ _ _) }
  val_inv := by
    apply LinearMap.ext; intro x
    induction x using LocalizedModule.induction_on with
    | h a s =>
      rw [Module.End.mul_apply, locMapL_mk, locMapL_mk, Module.End.one_apply]
      congr 1
      apply congrArg RestrV.mk
      change (LaurentPolynomial.T 1 : Bv k) • ((LaurentPolynomial.T (-1) : Bv k) • a.val) = a.val
      rw [← mul_smul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, one_smul]
  inv_val := by
    apply LinearMap.ext; intro x
    induction x using LocalizedModule.induction_on with
    | h a s =>
      rw [Module.End.mul_apply, locMapL_mk, locMapL_mk, Module.End.one_apply]
      congr 1
      apply congrArg RestrV.mk
      change (LaurentPolynomial.T (-1) : Bv k) • ((LaurentPolynomial.T 1 : Bv k) • a.val) = a.val
      rw [← mul_smul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, one_smul]

/-- `LaurentPolynomial (GenField k)`-algebra action on `LocV k N` via `AddMonoidAlgebra.lift`. -/
noncomputable def laurActV (k : Type) [Field k] (N : Type) [AddCommGroup N] [Module (Bv k) N] :
    LaurentPolynomial (GenField k) →ₐ[GenField k] Module.End (GenField k) (LocV k N) :=
  AddMonoidAlgebra.lift (GenField k) (Module.End (GenField k) (LocV k N)) ℤ
    { toFun := fun n => ((tUnitV k N) ^ (Multiplicative.toAdd n)).val
      map_one' := by simp
      map_mul' := fun a b => by
        change ((tUnitV k N) ^ (Multiplicative.toAdd a + Multiplicative.toAdd b)).val = _
        rw [zpow_add, Units.val_mul] }

lemma laurActV_T_mk {k : Type} [Field k] {N : Type} [AddCommGroup N] [Module (Bv k) N]
    (d : ℤ) (n : N) (s : GenSubmon k) :
    laurActV k N (LaurentPolynomial.T d) (LocalizedModule.mk (⟨n⟩ : RestrV k N) s) =
      LocalizedModule.mk (⟨(LaurentPolynomial.T d : Bv k) • n⟩ : RestrV k N) s := by
  have hT : laurActV k N (LaurentPolynomial.T d) = ((tUnitV k N) ^ d).val := by
    change AddMonoidAlgebra.lift _ _ _ _ (AddMonoidAlgebra.single d (1 : GenField k)) = _
    rw [AddMonoidAlgebra.lift_single, one_smul]
    rfl
  rw [hT]
  have hpos : ∀ (j : ℕ) (a : N),
      (((tUnitV k N) ^ (j : ℤ)).val) (LocalizedModule.mk (⟨a⟩ : RestrV k N) s) =
        LocalizedModule.mk ⟨(LaurentPolynomial.T (j : ℤ) : Bv k) • a⟩ s := by
    intro j a
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ih, tUnitV, locMapL_mk]
      congr 1
      apply congrArg RestrV.mk
      change (LaurentPolynomial.T 1 : Bv k) • ((LaurentPolynomial.T (j : ℤ) : Bv k) • a) = _
      rw [← mul_smul, ← LaurentPolynomial.T_add]; congr 2; omega
  have hneg : ∀ (j : ℕ) (a : N),
      (((tUnitV k N) ^ (-(j : ℤ))).val) (LocalizedModule.mk (⟨a⟩ : RestrV k N) s) =
        LocalizedModule.mk ⟨(LaurentPolynomial.T (-(j : ℤ)) : Bv k) • a⟩ s := by
    intro j a
    rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      change (tUnitV k N).inv
        (LocalizedModule.mk ⟨(LaurentPolynomial.T (-(j : ℤ)) : Bv k) • a⟩ s) = _
      rw [tUnitV, locMapL_mk]
      congr 1
      apply congrArg RestrV.mk
      change (LaurentPolynomial.T (-1) : Bv k) • ((LaurentPolynomial.T (-(j : ℤ)) : Bv k) • a) = _
      rw [← mul_smul, ← LaurentPolynomial.T_add]; congr 2; omega
  cases d with
  | ofNat j => exact hpos j n
  | negSucc j =>
    have : Int.negSucc j = -((j + 1 : ℕ) : ℤ) := by omega
    rw [this]; exact hneg (j + 1) n

lemma laurActV_C {k : Type} [Field k] {N : Type} [AddCommGroup N] [Module (Bv k) N]
    (c : GenField k) (x : LocV k N) :
    laurActV k N (LaurentPolynomial.C c) x = c • x := by
  have hC : laurActV k N (LaurentPolynomial.C c) =
      c • (1 : Module.End (GenField k) (LocV k N)) := by
    change AddMonoidAlgebra.lift _ _ _ _ (AddMonoidAlgebra.single (0 : ℤ) c) = _
    rw [AddMonoidAlgebra.lift_single]
    simp
  rw [hC, LinearMap.smul_apply, Module.End.one_apply]

lemma finite_loc0 (k : Type) [Field k] (M : Type)
    [AddCommGroup M] [Module (B00 k) M] [hfin : Module.Finite (B00 k) M] :
    @Module.Finite (Polynomial (GenField k)) (Loc0 k M) _ _
      (Module.compHom (Loc0 k M) (polyAct0 k M).toRingHom) := by
  classical
  let _ : Module (Polynomial (GenField k)) (Loc0 k M) :=
    Module.compHom (Loc0 k M) (polyAct0 k M).toRingHom
  obtain ⟨s, hs⟩ := hfin.fg_top
  let imgs : Finset (Loc0 k M) := s.image (fun m => LocalizedModule.mk (⟨m⟩ : Restr0 k M) 1)
  refine Module.Finite.of_fg_top ⟨imgs, eq_top_iff.mpr fun x _ => ?_⟩
  have hspan : ∀ m : M, m ∈ Submodule.span (B00 k) (s : Set M) →
      LocalizedModule.mk (⟨m⟩ : Restr0 k M) 1 ∈
        Submodule.span (Polynomial (GenField k)) (imgs : Set (Loc0 k M)) := by
    intro m hm
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
    · intro e he
      exact Submodule.subset_span (Finset.mem_image_of_mem _ he)
    · change LocalizedModule.mk (0 : Restr0 k M) 1 ∈ _
      rw [LocalizedModule.zero_mk]; exact Submodule.zero_mem _
    · intro m1 m2 _ _ h1 h2
      have hadd : LocalizedModule.mk (⟨m1 + m2⟩ : Restr0 k M) 1 =
          LocalizedModule.mk ⟨m1⟩ 1 + LocalizedModule.mk ⟨m2⟩ 1 :=
        (@LocalizedModule.mkLinearMap (Polynomial k) _ (GenSubmon k) (Restr0 k M) _ _).map_add
          ⟨m1⟩ ⟨m2⟩
      rw [hadd]; exact Submodule.add_mem _ h1 h2
    · intro f m0 _ hm0
      have hsm : (LocalizedModule.mk (⟨f • m0⟩ : Restr0 k M) (1 : GenSubmon k) : Loc0 k M) =
          (Polynomial.map (algebraMap (Polynomial k) (GenField k)) f) •
            (LocalizedModule.mk (⟨m0⟩ : Restr0 k M) (1 : GenSubmon k) : Loc0 k M) :=
        (polyAct0_map_mk f m0 1).symm
      rw [hsm]; exact Submodule.smul_mem _ _ hm0
  induction x using LocalizedModule.induction_on with
  | h a u =>
    have hsmul : LocalizedModule.mk a u =
        Polynomial.C (Localization.mk 1 u : GenField k) • LocalizedModule.mk a 1 := by
      change LocalizedModule.mk a u =
        (Polynomial.aeval (xEnd0 k M) (Polynomial.C (Localization.mk 1 u : GenField k)))
          (LocalizedModule.mk a 1)
      rw [Polynomial.aeval_C, Module.algebraMap_end_apply, LocalizedModule.mk_smul_mk,
        one_smul, mul_one]
    rw [hsmul]
    exact Submodule.smul_mem _ _ (hspan a.val (by rw [hs]; trivial))

/-- Generic fiber functor `CohP1P1 k → CohP1 (GenField k)`. -/
noncomputable def genFiber {k : Type} [Field k] (G : CohP1P1 k) : CohP1 (GenField k) := by
  letI mod0 : Module (Polynomial (GenField k)) (Loc0 k G.M00) :=
    Module.compHom (Loc0 k G.M00) (polyAct0 k G.M00).toRingHom
  letI mod1 : Module (Polynomial (GenField k)) (Loc0 k G.M01) :=
    Module.compHom (Loc0 k G.M01) (polyAct0 k G.M01).toRingHom
  letI mod01 : Module (LaurentPolynomial (GenField k)) (LocV k G.Mv0) :=
    Module.compHom (LocV k G.Mv0) (laurActV k G.Mv0).toRingHom
  letI fin0 : Module.Finite (Polynomial (GenField k)) (Loc0 k G.M00) := finite_loc0 k G.M00
  letI fin1 : Module.Finite (Polynomial (GenField k)) (Loc0 k G.M01) := finite_loc0 k G.M01
  letI tow0 : IsScalarTower (GenField k) (Polynomial (GenField k)) (Loc0 k G.M00) :=
    ⟨fun c p x => by
      change (polyAct0 k G.M00 (c • p)) x = c • (polyAct0 k G.M00 p) x
      rw [map_smul]; rfl⟩
  letI tow1 : IsScalarTower (GenField k) (Polynomial (GenField k)) (Loc0 k G.M01) :=
    ⟨fun c p x => by
      change (polyAct0 k G.M01 (c • p)) x = c • (polyAct0 k G.M01 p) x
      rw [map_smul]; rfl⟩
  letI tow01 : IsScalarTower (GenField k) (LaurentPolynomial (GenField k)) (LocV k G.Mv0) :=
    ⟨fun c p x => by
      change (laurActV k G.Mv0 (c • p)) x = c • (laurActV k G.Mv0 p) x
      rw [map_smul]; rfl⟩
  let rv00Lin : Restr0 k G.M00 →ₗ[Polynomial k] RestrV k G.Mv0 :=
    { toFun := fun a => ⟨G.rv00 a.val⟩
      map_add' := fun a b => congrArg RestrV.mk (G.rv00.map_add a.val b.val)
      map_smul' := fun r a => congrArg RestrV.mk (by
        change G.rv00 (Polynomial.C r • a.val) = LaurentPolynomial.C r • G.rv00 a.val
        rw [G.locV00.1, vPos, toLaurentPos, Polynomial.toLaurent_C]) }
  let rv01Lin : Restr0 k G.M01 →ₗ[Polynomial k] RestrV k G.Mv0 :=
    { toFun := fun a => ⟨G.rv01 a.val⟩
      map_add' := fun a b => congrArg RestrV.mk (G.rv01.map_add a.val b.val)
      map_smul' := fun r a => congrArg RestrV.mk (by
        change G.rv01 (Polynomial.C r • a.val) = LaurentPolynomial.C r • G.rv01 a.val
        rw [G.locV01.1, vNeg, show toLaurentNeg (Polynomial k) (Polynomial.C r) =
          LaurentPolynomial.C r from Polynomial.eval₂_C _ _]) }
  let res0L := locMapL k rv00Lin
  let res1L := locMapL k rv01Lin
  refine
    { M0 := Loc0 k G.M00
      M1 := Loc0 k G.M01
      M01 := LocV k G.Mv0
      res0 := res0L.toAddMonoidHom
      res1 := res1L.toAddMonoidHom
      loc0 := ?_
      loc1 := ?_ }
  · refine ⟨?_, ?_, ?_⟩
    · intro p x
      induction p using Polynomial.induction_on' with
      | add a b ha hb => rw [add_smul, map_add, map_add, add_smul, ha, hb]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, toLaurentPos, Polynomial.toLaurent_C_mul_X_pow,
          mul_smul, mul_smul, ← Polynomial.algebraMap_eq, algebraMap_smul]
        change res0L (c • ((Polynomial.X ^ n : Polynomial (GenField k)) • x)) =
          laurActV k G.Mv0 (LaurentPolynomial.C c)
            ((LaurentPolynomial.T (n : ℤ) : LaurentPolynomial (GenField k)) • res0L x)
        rw [laurActV_C, res0L.map_smul]
        congr 1
        induction x using LocalizedModule.induction_on with
        | h a s =>
          have hpow : (Polynomial.X ^ n : Polynomial (GenField k)) • LocalizedModule.mk a s =
              LocalizedModule.mk ⟨(Polynomial.X ^ n : B00 k) • a.val⟩ s := by
            have h0 := polyAct0_map_mk (Polynomial.X ^ n : B00 k) a.val s
            rw [Polynomial.map_pow, Polynomial.map_X] at h0
            exact h0
          rw [hpow, locMapL_mk, locMapL_mk]
          change LocalizedModule.mk ⟨G.rv00 ((Polynomial.X ^ n : B00 k) • a.val)⟩ s =
            laurActV k G.Mv0 (LaurentPolynomial.T (n : ℤ)) (LocalizedModule.mk ⟨G.rv00 a.val⟩ s)
          rw [laurActV_T_mk]
          congr 1
          exact congrArg RestrV.mk (by
            rw [G.locV00.1, map_pow, vPos, toLaurentPos, Polynomial.toLaurent_X,
              LaurentPolynomial.T_pow, mul_one])
    · intro y
      induction y using LocalizedModule.induction_on with
      | h a s =>
        obtain ⟨d, m, hm⟩ := G.locV00.2.1 a.val
        refine ⟨d, LocalizedModule.mk ⟨m⟩ s, ?_⟩
        rw [show res0L.toAddMonoidHom _ = res0L _ from rfl, locMapL_mk, map_pow,
          show toLaurentPos (GenField k) Polynomial.X = LaurentPolynomial.T 1 from
            Polynomial.toLaurent_X, LaurentPolynomial.T_pow, mul_one]
        change laurActV k G.Mv0 (LaurentPolynomial.T (d : ℤ)) (LocalizedModule.mk a s) = _
        rw [laurActV_T_mk]
        congr 1
        exact congrArg RestrV.mk (by
          rw [← hm]; congr 1
          rw [map_pow, vPos, toLaurentPos, Polynomial.toLaurent_X,
            LaurentPolynomial.T_pow, mul_one])
    · intro x hx
      induction x using LocalizedModule.induction_on with
      | h a s =>
        rw [show res0L.toAddMonoidHom _ = res0L _ from rfl, locMapL_mk,
          ← LocalizedModule.zero_mk (1 : GenSubmon k), LocalizedModule.mk_eq] at hx
        obtain ⟨u, hu⟩ := hx
        have hrv0 : G.rv00 (Polynomial.C u.1 • a.val) = 0 := by
          have hval : LaurentPolynomial.C u.1 • G.rv00 a.val = 0 := by
            have h0 := congrArg RestrV.val hu
            change LaurentPolynomial.C u.1 • (LaurentPolynomial.C 1 • G.rv00 a.val) =
              LaurentPolynomial.C u.1 • (LaurentPolynomial.C s.1 • (0 : G.Mv0)) at h0
            simpa using h0
          rw [G.locV00.1, vPos, toLaurentPos, Polynomial.toLaurent_C]
          exact hval
        obtain ⟨d, hd⟩ := G.locV00.2.2 _ hrv0
        refine ⟨d, ?_⟩
        have hpow : (Polynomial.X ^ d : Polynomial (GenField k)) • LocalizedModule.mk a s =
            LocalizedModule.mk ⟨(Polynomial.X ^ d : B00 k) • a.val⟩ s := by
          have h0 := polyAct0_map_mk (Polynomial.X ^ d : B00 k) a.val s
          rw [Polynomial.map_pow, Polynomial.map_X] at h0
          exact h0
        rw [hpow, ← LocalizedModule.zero_mk (1 : GenSubmon k), LocalizedModule.mk_eq]
        refine ⟨u, congrArg Restr0.mk ?_⟩
        change Polynomial.C u.1 • ((1 : B00 k) • ((Polynomial.X ^ d : B00 k) • a.val)) =
          Polynomial.C u.1 • (Polynomial.C s.1 • (0 : G.M00))
        rw [one_smul, smul_zero, smul_zero, smul_comm]
        exact hd
  · refine ⟨?_, ?_, ?_⟩
    · intro p x
      induction p using Polynomial.induction_on' with
      | add a b ha hb => rw [add_smul, map_add, map_add, add_smul, ha, hb]
      | monomial n c =>
        rw [toLaurentNeg_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, mul_smul, mul_smul,
          ← Polynomial.algebraMap_eq, algebraMap_smul]
        change res1L (c • ((Polynomial.X ^ n : Polynomial (GenField k)) • x)) =
          laurActV k G.Mv0 (LaurentPolynomial.C c)
            ((LaurentPolynomial.T (-(n : ℤ)) : LaurentPolynomial (GenField k)) • res1L x)
        rw [laurActV_C, res1L.map_smul]
        congr 1
        induction x using LocalizedModule.induction_on with
        | h a s =>
          have hpow : (Polynomial.X ^ n : Polynomial (GenField k)) • LocalizedModule.mk a s =
              LocalizedModule.mk ⟨(Polynomial.X ^ n : B00 k) • a.val⟩ s := by
            have h0 := polyAct0_map_mk (Polynomial.X ^ n : B00 k) a.val s
            rw [Polynomial.map_pow, Polynomial.map_X] at h0
            exact h0
          rw [hpow, locMapL_mk, locMapL_mk]
          change LocalizedModule.mk ⟨G.rv01 ((Polynomial.X ^ n : B00 k) • a.val)⟩ s =
            laurActV k G.Mv0 (LaurentPolynomial.T (-(n : ℤ))) (LocalizedModule.mk ⟨G.rv01 a.val⟩ s)
          rw [laurActV_T_mk]
          congr 1
          exact congrArg RestrV.mk (by
            rw [G.locV01.1, map_pow, vNeg, show toLaurentNeg (Polynomial k) Polynomial.X =
              LaurentPolynomial.T (-1) by simp [toLaurentNeg], LaurentPolynomial.T_pow]
            simp)
    · intro y
      induction y using LocalizedModule.induction_on with
      | h a s =>
        obtain ⟨d, m, hm⟩ := G.locV01.2.1 a.val
        refine ⟨d, LocalizedModule.mk ⟨m⟩ s, ?_⟩
        rw [show res1L.toAddMonoidHom _ = res1L _ from rfl, locMapL_mk, map_pow,
          show toLaurentNeg (GenField k) Polynomial.X = LaurentPolynomial.T (-1) by
            simp [toLaurentNeg], LaurentPolynomial.T_pow]
        change laurActV k G.Mv0 (LaurentPolynomial.T ((d : ℤ) * -1)) (LocalizedModule.mk a s) = _
        rw [laurActV_T_mk]
        congr 1
        exact congrArg RestrV.mk (by
          rw [← hm]; congr 1
          rw [map_pow, vNeg, show toLaurentNeg (Polynomial k) Polynomial.X =
            LaurentPolynomial.T (-1) by simp [toLaurentNeg], LaurentPolynomial.T_pow])
    · intro x hx
      induction x using LocalizedModule.induction_on with
      | h a s =>
        rw [show res1L.toAddMonoidHom _ = res1L _ from rfl, locMapL_mk,
          ← LocalizedModule.zero_mk (1 : GenSubmon k), LocalizedModule.mk_eq] at hx
        obtain ⟨u, hu⟩ := hx
        have hrv0 : G.rv01 (Polynomial.C u.1 • a.val) = 0 := by
          have hval : LaurentPolynomial.C u.1 • G.rv01 a.val = 0 := by
            have h0 := congrArg RestrV.val hu
            change LaurentPolynomial.C u.1 • (LaurentPolynomial.C 1 • G.rv01 a.val) =
              LaurentPolynomial.C u.1 • (LaurentPolynomial.C s.1 • (0 : G.Mv0)) at h0
            simpa using h0
          rw [G.locV01.1, vNeg, show toLaurentNeg (Polynomial k) (Polynomial.C u.1) =
            LaurentPolynomial.C u.1 from Polynomial.eval₂_C _ _]
          exact hval
        obtain ⟨d, hd⟩ := G.locV01.2.2 _ hrv0
        refine ⟨d, ?_⟩
        have hpow : (Polynomial.X ^ d : Polynomial (GenField k)) • LocalizedModule.mk a s =
            LocalizedModule.mk ⟨(Polynomial.X ^ d : B00 k) • a.val⟩ s := by
          have h0 := polyAct0_map_mk (Polynomial.X ^ d : B00 k) a.val s
          rw [Polynomial.map_pow, Polynomial.map_X] at h0
          exact h0
        rw [hpow, ← LocalizedModule.zero_mk (1 : GenSubmon k), LocalizedModule.mk_eq]
        refine ⟨u, congrArg Restr0.mk ?_⟩
        change Polynomial.C u.1 • ((1 : B00 k) • ((Polynomial.X ^ d : B00 k) • a.val)) =
          Polynomial.C u.1 • (Polynomial.C s.1 • (0 : G.M01))
        rw [one_smul, smul_zero, smul_zero, smul_comm]
        exact hd

/-- Exactness on `fv0` from `IsShortExact`. -/
lemma shortExact_fv0 {k : Type} [Field k] {A B C : CohP1P1 k}
    {f : CohP1P1Hom A B} {g : CohP1P1Hom B C} (hse : IsShortExact f g) :
    Function.Injective f.fv0 ∧ Function.Surjective g.fv0 ∧
      LinearMap.range f.fv0 = LinearMap.ker g.fv0 := by
  rcases hse with ⟨hf00, hg00, hex00, _⟩
  have hT_pow : ∀ d : ℕ,
      vPos k (Polynomial.X ^ d) = (LaurentPolynomial.T (d : ℤ) : Bv k) := fun d => by
    rw [map_pow, vPos, toLaurentPos, Polynomial.toLaurent_X, LaurentPolynomial.T_pow, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · intro a1 a2 h
    have h0 : f.fv0 (a1 - a2) = 0 := by rw [map_sub, h, sub_self]
    obtain ⟨d, m, hm⟩ := A.locV00.2.1 (a1 - a2)
    have hrv : B.rv00 (f.f00 m) = 0 := by
      rw [f.map_rv00, ← hm, map_smul, h0, smul_zero]
    obtain ⟨e, he⟩ := B.locV00.2.2 _ hrv
    have hm0 : (Polynomial.X ^ e : B00 k) • m = 0 := hf00 (by rw [map_smul, he, map_zero])
    have ha0 : (LaurentPolynomial.T ((e + d : ℕ) : ℤ) : Bv k) • (a1 - a2) = 0 := by
      have h1 : (LaurentPolynomial.T (e : ℤ) : Bv k) •
          ((LaurentPolynomial.T (d : ℤ) : Bv k) • (a1 - a2)) = 0 := by
        rw [← hT_pow d, hm, ← hT_pow e, ← A.locV00.1, hm0, map_zero]
      rw [← mul_smul, ← LaurentPolynomial.T_add] at h1
      simpa using h1
    have := congrArg ((LaurentPolynomial.T (-((e + d : ℕ) : ℤ)) : Bv k) • ·) ha0
    rw [← mul_smul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero,
      one_smul, smul_zero] at this
    exact sub_eq_zero.mp this
  · intro c
    obtain ⟨d, mc, hmc⟩ := C.locV00.2.1 c
    obtain ⟨mb, rfl⟩ := hg00 mc
    refine ⟨(LaurentPolynomial.T (-(d : ℤ)) : Bv k) • B.rv00 mb, ?_⟩
    rw [map_smul, ← g.map_rv00, ← hmc, hT_pow d, ← mul_smul, ← LaurentPolynomial.T_add,
      neg_add_cancel, LaurentPolynomial.T_zero, one_smul]
  · ext b
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨d, m, hm⟩ := A.locV00.2.1 a
      have h0 : (LaurentPolynomial.T (d : ℤ) : Bv k) • g.fv0 (f.fv0 a) = 0 := by
        rw [← map_smul, ← map_smul, ← hT_pow d, hm, ← f.map_rv00, ← g.map_rv00]
        have hgfm : g.f00 (f.f00 m) = 0 := LinearMap.mem_ker.mp (hex00 ▸ ⟨m, rfl⟩)
        rw [hgfm, map_zero]
      have := congrArg ((LaurentPolynomial.T (-(d : ℤ)) : Bv k) • ·) h0
      rw [← mul_smul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero,
        one_smul, smul_zero] at this
      exact this
    · intro hgb
      obtain ⟨d, mb, hmb⟩ := B.locV00.2.1 b
      have hrv : C.rv00 (g.f00 mb) = 0 := by
        rw [g.map_rv00, ← hmb, map_smul, hgb, smul_zero]
      obtain ⟨e, he⟩ := C.locV00.2.2 _ hrv
      have hker : (Polynomial.X ^ e : B00 k) • mb ∈ LinearMap.ker g.f00 := by
        rw [LinearMap.mem_ker, map_smul, he]
      obtain ⟨ma, hma⟩ := hex00.symm ▸ hker
      refine ⟨(LaurentPolynomial.T (-((e + d : ℕ) : ℤ)) : Bv k) • A.rv00 ma, ?_⟩
      rw [map_smul, ← f.map_rv00, hma, B.locV00.1, hT_pow e, ← hmb, hT_pow d, ← mul_smul,
        ← mul_smul, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
      have : -((e + d : ℕ) : ℤ) + (e : ℤ) + (d : ℤ) = 0 := by omega
      rw [this, LaurentPolynomial.T_zero, one_smul]

/-- Additivity of `chiP1 (genFiber G)` on short exact sequences in `CohP1P1 k`. -/
lemma chiP1_genFiber_add {k : Type} [Field k] {A B C : CohP1P1 k}
    {f : CohP1P1Hom A B} {g : CohP1P1Hom B C} (hse : IsShortExact f g) :
    chiP1 (genFiber B) = chiP1 (genFiber A) + chiP1 (genFiber C) := by
  have _ : FiniteDimensional (GenField k) (cechH0 (genFiber A)) := finiteDimensional_cechH0 _
  have _ : FiniteDimensional (GenField k) (cechH1 (genFiber A)) := finiteDimensional_cechH1 _
  have _ : FiniteDimensional (GenField k) (cechH0 (genFiber B)) := finiteDimensional_cechH0 _
  have _ : FiniteDimensional (GenField k) (cechH1 (genFiber B)) := finiteDimensional_cechH1 _
  have _ : FiniteDimensional (GenField k) (cechH0 (genFiber C)) := finiteDimensional_cechH0 _
  have _ : FiniteDimensional (GenField k) (cechH1 (genFiber C)) := finiteDimensional_cechH1 _
  obtain ⟨hfv0, hgv0, hexv0⟩ := shortExact_fv0 hse
  rcases hse with ⟨hf00, hg00, hex00, _, _, _, hf01, hg01, hex01, _⟩
  let f00R : Restr0 k A.M00 →ₗ[Polynomial k] Restr0 k B.M00 :=
    { toFun := fun a => ⟨f.f00 a.val⟩
      map_add' := fun a b => congrArg Restr0.mk (map_add f.f00 a.val b.val)
      map_smul' := fun r a => congrArg Restr0.mk (map_smul f.f00 (Polynomial.C r) a.val) }
  let g00R : Restr0 k B.M00 →ₗ[Polynomial k] Restr0 k C.M00 :=
    { toFun := fun a => ⟨g.f00 a.val⟩
      map_add' := fun a b => congrArg Restr0.mk (map_add g.f00 a.val b.val)
      map_smul' := fun r a => congrArg Restr0.mk (map_smul g.f00 (Polynomial.C r) a.val) }
  let f01R : Restr0 k A.M01 →ₗ[Polynomial k] Restr0 k B.M01 :=
    { toFun := fun a => ⟨f.f01 a.val⟩
      map_add' := fun a b => congrArg Restr0.mk (map_add f.f01 a.val b.val)
      map_smul' := fun r a => congrArg Restr0.mk (map_smul f.f01 (Polynomial.C r) a.val) }
  let g01R : Restr0 k B.M01 →ₗ[Polynomial k] Restr0 k C.M01 :=
    { toFun := fun a => ⟨g.f01 a.val⟩
      map_add' := fun a b => congrArg Restr0.mk (map_add g.f01 a.val b.val)
      map_smul' := fun r a => congrArg Restr0.mk (map_smul g.f01 (Polynomial.C r) a.val) }
  let fv0R : RestrV k A.Mv0 →ₗ[Polynomial k] RestrV k B.Mv0 :=
    { toFun := fun a => ⟨f.fv0 a.val⟩
      map_add' := fun a b => congrArg RestrV.mk (map_add f.fv0 a.val b.val)
      map_smul' := fun r a => congrArg RestrV.mk (map_smul f.fv0 (LaurentPolynomial.C r) a.val) }
  let gv0R : RestrV k B.Mv0 →ₗ[Polynomial k] RestrV k C.Mv0 :=
    { toFun := fun a => ⟨g.fv0 a.val⟩
      map_add' := fun a b => congrArg RestrV.mk (map_add g.fv0 a.val b.val)
      map_smul' := fun r a => congrArg RestrV.mk (map_smul g.fv0 (LaurentPolynomial.C r) a.val) }
  let α00 : Loc0 k A.M00 →ₗ[GenField k] Loc0 k B.M00 := locMapL k f00R
  let β00 : Loc0 k B.M00 →ₗ[GenField k] Loc0 k C.M00 := locMapL k g00R
  let α01 : Loc0 k A.M01 →ₗ[GenField k] Loc0 k B.M01 := locMapL k f01R
  let β01 : Loc0 k B.M01 →ₗ[GenField k] Loc0 k C.M01 := locMapL k g01R
  let α1 : LocV k A.Mv0 →ₗ[GenField k] LocV k B.Mv0 := locMapL k fv0R
  let β1 : LocV k B.Mv0 →ₗ[GenField k] LocV k C.Mv0 := locMapL k gv0R
  have hex_loc00 : LinearMap.range α00 = LinearMap.ker β00 := by
    have h := LocalizedModule.map_exact (GenSubmon k) f00R g00R (fun b => by
      constructor
      · intro h0
        have hb : b.val ∈ LinearMap.ker g.f00 := congrArg Restr0.val h0
        obtain ⟨a, ha⟩ := hex00.symm ▸ hb
        exact ⟨⟨a⟩, congrArg Restr0.mk ha⟩
      · rintro ⟨a, rfl⟩
        exact congrArg Restr0.mk (LinearMap.mem_ker.mp (hex00 ▸ ⟨a.val, rfl⟩)))
    ext x; exact (h x).symm
  have hex_loc01 : LinearMap.range α01 = LinearMap.ker β01 := by
    have h := LocalizedModule.map_exact (GenSubmon k) f01R g01R (fun b => by
      constructor
      · intro h0
        have hb : b.val ∈ LinearMap.ker g.f01 := congrArg Restr0.val h0
        obtain ⟨a, ha⟩ := hex01.symm ▸ hb
        exact ⟨⟨a⟩, congrArg Restr0.mk ha⟩
      · rintro ⟨a, rfl⟩
        exact congrArg Restr0.mk (LinearMap.mem_ker.mp (hex01 ▸ ⟨a.val, rfl⟩)))
    ext x; exact (h x).symm
  have hex_loc1 : LinearMap.range α1 = LinearMap.ker β1 := by
    have h := LocalizedModule.map_exact (GenSubmon k) fv0R gv0R (fun b => by
      constructor
      · intro h0
        have hb : b.val ∈ LinearMap.ker g.fv0 := congrArg RestrV.val h0
        obtain ⟨a, ha⟩ := hexv0.symm ▸ hb
        exact ⟨⟨a⟩, congrArg RestrV.mk ha⟩
      · rintro ⟨a, rfl⟩
        exact congrArg RestrV.mk (LinearMap.mem_ker.mp (hexv0 ▸ ⟨a.val, rfl⟩)))
    ext x; exact (h x).symm
  have hα00_inj : Function.Injective α00 :=
    IsLocalizedModule.map_injective (GenSubmon k) _ _ f00R (fun x y h =>
      congrArg Restr0.mk (hf00 (congrArg Restr0.val h)))
  have hβ00_surj : Function.Surjective β00 :=
    IsLocalizedModule.map_surjective (GenSubmon k) _ _ g00R (fun c =>
      let ⟨b, hb⟩ := hg00 c.val; ⟨⟨b⟩, congrArg Restr0.mk hb⟩)
  have hα01_inj : Function.Injective α01 :=
    IsLocalizedModule.map_injective (GenSubmon k) _ _ f01R (fun x y h =>
      congrArg Restr0.mk (hf01 (congrArg Restr0.val h)))
  have hβ01_surj : Function.Surjective β01 :=
    IsLocalizedModule.map_surjective (GenSubmon k) _ _ g01R (fun c =>
      let ⟨b, hb⟩ := hg01 c.val; ⟨⟨b⟩, congrArg Restr0.mk hb⟩)
  have hα1_inj : Function.Injective α1 :=
    IsLocalizedModule.map_injective (GenSubmon k) _ _ fv0R (fun x y h =>
      congrArg RestrV.mk (hfv0 (congrArg RestrV.val h)))
  have hβ1_surj : Function.Surjective β1 :=
    IsLocalizedModule.map_surjective (GenSubmon k) _ _ gv0R (fun c =>
      let ⟨b, hb⟩ := hgv0 c.val; ⟨⟨b⟩, congrArg RestrV.mk hb⟩)
  let α0 : (genFiber A).M0 × (genFiber A).M1 →ₗ[GenField k] (genFiber B).M0 × (genFiber B).M1 :=
    { toFun := fun p => (α00 p.1, α01 p.2)
      map_add' := fun p q => Prod.ext (map_add α00 p.1 q.1) (map_add α01 p.2 q.2)
      map_smul' := fun c p => Prod.ext (map_smul α00 c p.1) (map_smul α01 c p.2) }
  let β0 : (genFiber B).M0 × (genFiber B).M1 →ₗ[GenField k] (genFiber C).M0 × (genFiber C).M1 :=
    { toFun := fun p => (β00 p.1, β01 p.2)
      map_add' := fun p q => Prod.ext (map_add β00 p.1 q.1) (map_add β01 p.2 q.2)
      map_smul' := fun c p => Prod.ext (map_smul β00 c p.1) (map_smul β01 c p.2) }
  let α1' : (genFiber A).M01 →ₗ[GenField k] (genFiber B).M01 := α1
  let β1' : (genFiber B).M01 →ₗ[GenField k] (genFiber C).M01 := β1
  refine chi_add_of_shortExact_complex (cechDiffP1 (genFiber A)) (cechDiffP1 (genFiber B))
    (cechDiffP1 (genFiber C)) α0 β0 α1' β1' ?_ ?_ ?_ hα1_inj hβ1_surj ?_ ?_ ?_
  · intro x y h
    exact Prod.ext (hα00_inj (congrArg Prod.fst h)) (hα01_inj (congrArg Prod.snd h))
  · rintro ⟨(c0 : Loc0 k C.M00), (c1 : Loc0 k C.M01)⟩
    obtain ⟨b0, rfl⟩ := hβ00_surj c0
    obtain ⟨b1, rfl⟩ := hβ01_surj c1
    exact ⟨(b0, b1), rfl⟩
  · apply SetLike.ext
    rintro ⟨(b0 : Loc0 k B.M00), (b1 : Loc0 k B.M01)⟩
    change (∃ p : Loc0 k A.M00 × Loc0 k A.M01, (α00 p.1, α01 p.2) = (b0, b1)) ↔
      (β00 b0, β01 b1) = ((0 : Loc0 k C.M00), (0 : Loc0 k C.M01))
    constructor
    · rintro ⟨⟨a0, a1⟩, h⟩
      refine Prod.ext ?_ ?_
      · exact LinearMap.mem_ker.mp (hex_loc00 ▸ ⟨a0, congrArg Prod.fst h⟩)
      · exact LinearMap.mem_ker.mp (hex_loc01 ▸ ⟨a1, congrArg Prod.snd h⟩)
    · intro h
      have h0 : b0 ∈ LinearMap.ker β00 := LinearMap.mem_ker.mpr (congrArg Prod.fst h)
      have h1 : b1 ∈ LinearMap.ker β01 := LinearMap.mem_ker.mpr (congrArg Prod.snd h)
      obtain ⟨a0, ha0⟩ := hex_loc00.symm ▸ h0
      obtain ⟨a1, ha1⟩ := hex_loc01.symm ▸ h1
      exact ⟨(a0, a1), Prod.ext ha0 ha1⟩
  · apply SetLike.ext
    intro (b : LocV k B.Mv0)
    change (∃ a : LocV k A.Mv0, α1 a = b) ↔ β1 b = 0
    have := SetLike.ext_iff.mp hex_loc1 b
    simpa [LinearMap.mem_range, LinearMap.mem_ker] using this
  · rintro ⟨(x0 : Loc0 k A.M00), (x1 : Loc0 k A.M01)⟩
    have h0 : ∀ x : Loc0 k A.M00, (genFiber B).res0 (α00 x) = α1 ((genFiber A).res0 x) := by
      intro x
      induction x using LocalizedModule.induction_on with
      | h a s =>
        change locMapL k _ (locMapL k f00R (LocalizedModule.mk a s)) =
          locMapL k fv0R (locMapL k _ (LocalizedModule.mk a s))
        rw [locMapL_mk, locMapL_mk, locMapL_mk, locMapL_mk]
        exact congrArg (fun v => LocalizedModule.mk v s) (congrArg RestrV.mk (f.map_rv00 a.val))
    have h1 : ∀ x : Loc0 k A.M01, (genFiber B).res1 (α01 x) = α1 ((genFiber A).res1 x) := by
      intro x
      induction x using LocalizedModule.induction_on with
      | h a s =>
        change locMapL k _ (locMapL k f01R (LocalizedModule.mk a s)) =
          locMapL k fv0R (locMapL k _ (LocalizedModule.mk a s))
        rw [locMapL_mk, locMapL_mk, locMapL_mk, locMapL_mk]
        exact congrArg (fun v => LocalizedModule.mk v s) (congrArg RestrV.mk (f.map_rv01 a.val))
    change (genFiber B).res0 (α00 x0) - (genFiber B).res1 (α01 x1) =
      α1' ((genFiber A).res0 x0 - (genFiber A).res1 x1)
    rw [map_sub α1']
    exact congrArg₂ (· - ·) (h0 x0) (h1 x1)
  · rintro ⟨(x0 : Loc0 k B.M00), (x1 : Loc0 k B.M01)⟩
    have h0 : ∀ x : Loc0 k B.M00, (genFiber C).res0 (β00 x) = β1 ((genFiber B).res0 x) := by
      intro x
      induction x using LocalizedModule.induction_on with
      | h a s =>
        change locMapL k _ (locMapL k g00R (LocalizedModule.mk a s)) =
          locMapL k gv0R (locMapL k _ (LocalizedModule.mk a s))
        rw [locMapL_mk, locMapL_mk, locMapL_mk, locMapL_mk]
        exact congrArg (fun v => LocalizedModule.mk v s) (congrArg RestrV.mk (g.map_rv00 a.val))
    have h1 : ∀ x : Loc0 k B.M01, (genFiber C).res1 (β01 x) = β1 ((genFiber B).res1 x) := by
      intro x
      induction x using LocalizedModule.induction_on with
      | h a s =>
        change locMapL k _ (locMapL k g01R (LocalizedModule.mk a s)) =
          locMapL k gv0R (locMapL k _ (LocalizedModule.mk a s))
        rw [locMapL_mk, locMapL_mk, locMapL_mk, locMapL_mk]
        exact congrArg (fun v => LocalizedModule.mk v s) (congrArg RestrV.mk (g.map_rv01 a.val))
    change (genFiber C).res0 (β00 x0) - (genFiber C).res1 (β01 x1) =
      β1' ((genFiber B).res0 x0 - (genFiber B).res1 x1)
    rw [map_sub β1']
    exact congrArg₂ (· - ·) (h0 x0) (h1 x1)

/-- The additive invariant `chiGen : K0P1P1 k →+ ℤ`. -/
noncomputable def chiGen (k : Type) [Field k] : K0P1P1 k →+ ℤ :=
  QuotientAddGroup.lift (K0Rel k)
    (FreeAbelianGroup.lift fun G : CohP1P1 k => chiP1 (genFiber G))
    (by
      intro x hx
      refine AddSubgroup.closure_induction ?_ (AddSubgroup.zero_mem _)
        (fun _ _ _ _ ha hb => AddSubgroup.add_mem _ ha hb)
        (fun _ _ ha => AddSubgroup.neg_mem _ ha) hx
      rintro _ ⟨A, B, C, f, g, hse, rfl⟩
      change (FreeAbelianGroup.lift fun G : CohP1P1 k => chiP1 (genFiber G))
        (FreeAbelianGroup.of A - FreeAbelianGroup.of B + FreeAbelianGroup.of C) = 0
      simp only [map_add, map_sub, FreeAbelianGroup.lift_apply_of]
      rw [chiP1_genFiber_add hse]
      ring)

lemma chiGen_k0Class (k : Type) [Field k] (G : CohP1P1 k) :
    chiGen k (k0Class G) = chiP1 (genFiber G) := by
  simp [chiGen, k0Class]

/-- Congruence of `chiP1` under `L`-linear isomorphisms of the Čech complex. -/
lemma chiP1_congr {L : Type} [Field L] {N1 N2 : CohP1 L}
    (e0 : N1.M0 ≃ₗ[L] N2.M0) (e1 : N1.M1 ≃ₗ[L] N2.M1) (e01 : N1.M01 ≃ₗ[L] N2.M01)
    (h0 : ∀ m, e01 (N1.res0 m) = N2.res0 (e0 m))
    (h1 : ∀ m, e01 (N1.res1 m) = N2.res1 (e1 m)) :
    chiP1 N1 = chiP1 N2 := by
  have hcomm : ∀ p : N1.M0 × N1.M1, e01 (cechDiffP1 N1 p) = cechDiffP1 N2 (e0 p.1, e1 p.2) := by
    intro p; change e01 (N1.res0 p.1 - N1.res1 p.2) = N2.res0 (e0 p.1) - N2.res1 (e1 p.2)
    rw [map_sub, h0, h1]
  let toH0 : cechH0 N1 → cechH0 N2 := fun x =>
    ⟨(e0 x.1.1, e1 x.1.2), by
      rw [LinearMap.mem_ker, ← hcomm, LinearMap.mem_ker.mp x.2, map_zero]⟩
  let eH0 : cechH0 N1 ≃ₗ[L] cechH0 N2 :=
    LinearEquiv.ofBijective
      { toFun := toH0
        map_add' := fun x y =>
          Subtype.ext (Prod.ext (map_add e0 x.1.1 y.1.1) (map_add e1 x.1.2 y.1.2))
        map_smul' := fun c x => Subtype.ext (Prod.ext (map_smul e0 c x.1.1) (map_smul e1 c x.1.2)) }
      ⟨fun x y h => Subtype.ext (Prod.ext (e0.injective (congrArg (fun z => z.1.1) h))
          (e1.injective (congrArg (fun z => z.1.2) h))),
       fun ⟨⟨y0, y1⟩, hy⟩ => ⟨⟨(e0.symm y0, e1.symm y1), by
          rw [LinearMap.mem_ker]
          apply e01.injective
          rw [hcomm, map_zero, e0.apply_symm_apply, e1.apply_symm_apply, LinearMap.mem_ker.mp hy]⟩,
        Subtype.ext (Prod.ext (e0.apply_symm_apply y0) (e1.apply_symm_apply y1))⟩⟩
  let eH1 : cechH1 N1 ≃ₗ[L] cechH1 N2 :=
    LinearEquiv.ofLinearMap
      (Submodule.mapQ _ _ e01.toLinearMap (by
        rintro _ ⟨p, rfl⟩; exact ⟨(e0 p.1, e1 p.2), (hcomm p).symm⟩))
      (Submodule.mapQ _ _ e01.symm.toLinearMap (by
        rintro _ ⟨⟨y0, y1⟩, rfl⟩
        refine ⟨(e0.symm y0, e1.symm y1), ?_⟩
        apply e01.injective
        change e01 (cechDiffP1 N1 _) = e01 (e01.symm _)
        rw [e01.apply_symm_apply, hcomm, e0.apply_symm_apply, e1.apply_symm_apply]))
      (by
        apply LinearMap.ext; intro x
        obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ x
        change Submodule.Quotient.mk (e01 (e01.symm v)) = Submodule.Quotient.mk v
        rw [e01.apply_symm_apply])
      (by
        apply LinearMap.ext; intro x
        obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ x
        change Submodule.Quotient.mk (e01.symm (e01 v)) = Submodule.Quotient.mk v
        rw [e01.symm_apply_apply])
  simp [chiP1, eH0.finrank_eq, eH1.finrank_eq]

/-- `genFiber (lineP1P1 k 0 b)` has the same Euler characteristic as `lineP1 (GenField k) b`. -/
lemma chiP1_genFiber_lineP1P1_zero (k : Type) [Field k] (b : ℤ) :
    chiP1 (genFiber (lineP1P1 k 0 b)) = chiP1 (lineP1 (GenField k) b) := by
  classical
  let alg : Polynomial k →+* GenField k := algebraMap (Polynomial k) (GenField k)
  have halg_inj : Function.Injective alg := IsFractionRing.injective (Polynomial k) (GenField k)
  have hsmul_poly : ∀ (r : Polynomial k) (p : Polynomial (GenField k)),
      r • p = Polynomial.C (alg r) * p := fun r p => by
    rw [← algebraMap_smul (GenField k) r p, Polynomial.smul_eq_C_mul]
  have hsmul_laur : ∀ (r : Polynomial k) (v : LaurentPolynomial (GenField k)),
      r • v = LaurentPolynomial.C (alg r) * v := fun r v => by
    rw [← algebraMap_smul (GenField k) r v, LaurentPolynomial.smul_eq_C_mul]
  -- `e0 : Loc0 k (B00 k) ≃ₗ[GenField k] Polynomial (GenField k)`
  let φ0 : Restr0 k (B00 k) →ₗ[Polynomial k] Polynomial (GenField k) :=
    { toFun := fun a => Polynomial.map alg a.val
      map_add' := fun a b => Polynomial.map_add alg
      map_smul' := fun r a => by
        change Polynomial.map alg (Polynomial.C r * a.val) = r • Polynomial.map alg a.val
        rw [Polynomial.map_mul, Polynomial.map_C, hsmul_poly] }
  have hu0 : ∀ s : GenSubmon k,
      IsUnit (algebraMap (Polynomial k)
        (Module.End (Polynomial k) (Polynomial (GenField k))) s.1) := by
    intro s
    have hs : alg s.1 ≠ 0 := (map_ne_zero_iff alg halg_inj).mpr (nonZeroDivisors.ne_zero s.2)
    let inv0 : Module.End (Polynomial k) (Polynomial (GenField k)) :=
      { toFun := fun p => Polynomial.C (alg s.1)⁻¹ * p
        map_add' := fun x y => mul_add _ _ _
        map_smul' := fun r p => by
          rw [RingHom.id_apply, hsmul_poly, hsmul_poly]; ring }
    refine ⟨⟨algebraMap (Polynomial k)
      (Module.End (Polynomial k) (Polynomial (GenField k))) s.1, inv0, ?_, ?_⟩, rfl⟩
    · apply LinearMap.ext; intro p
      change s.1 • (Polynomial.C (alg s.1)⁻¹ * p) = p
      rw [hsmul_poly, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hs, map_one, one_mul]
    · apply LinearMap.ext; intro p
      change Polynomial.C (alg s.1)⁻¹ * (s.1 • p) = p
      rw [hsmul_poly, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hs, map_one, one_mul]
  have hlift0_mk : ∀ (a0 : Restr0 k (B00 k)) (s0 : GenSubmon k),
      LocalizedModule.lift (GenSubmon k) φ0 hu0 (LocalizedModule.mk a0 s0) =
        Polynomial.C (alg s0.1)⁻¹ * Polynomial.map alg a0.val := by
    intro a0 s0
    have hs0 : alg s0.1 ≠ 0 := (map_ne_zero_iff alg halg_inj).mpr (nonZeroDivisors.ne_zero s0.2)
    have hmul : Polynomial.C (alg s0.1) *
        LocalizedModule.lift (GenSubmon k) φ0 hu0 (LocalizedModule.mk a0 s0) =
          Polynomial.map alg a0.val := by
      rw [← hsmul_poly, ← map_smul, LocalizedModule.smul'_mk,
        show LocalizedModule.mk (s0.1 • a0) s0 = LocalizedModule.mk a0 1 by
          rw [LocalizedModule.mk_eq]
          refine ⟨1, ?_⟩
          change (1 : Polynomial k) • ((1 : Polynomial k) • (s0.1 • a0)) =
            (1 : Polynomial k) • (s0.1 • a0)
          simp [one_smul],
        LocalizedModule.lift_mk]
      have hu1 : (hu0 1).unit = 1 := by
        ext p; simp
      rw [hu1, inv_one]; rfl
    calc LocalizedModule.lift (GenSubmon k) φ0 hu0 (LocalizedModule.mk a0 s0)
      = Polynomial.C (alg s0.1)⁻¹ * (Polynomial.C (alg s0.1) *
          LocalizedModule.lift (GenSubmon k) φ0 hu0 (LocalizedModule.mk a0 s0)) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hs0, map_one, one_mul]
      _ = Polynomial.C (alg s0.1)⁻¹ * Polynomial.map alg a0.val := by rw [hmul]
  let Φ0 : Loc0 k (B00 k) →ₗ[GenField k] Polynomial (GenField k) :=
    { toFun := LocalizedModule.lift (GenSubmon k) φ0 hu0
      map_add' := map_add _
      map_smul' := fun c x => by
        induction c using Localization.induction_on with
        | H rs =>
          rcases rs with ⟨r, u⟩
          induction x using LocalizedModule.induction_on with
          | h a s =>
            rw [RingHom.id_apply, LocalizedModule.mk_smul_mk, hlift0_mk, hlift0_mk]
            change Polynomial.C (alg (u.1 * s.1))⁻¹ * Polynomial.map alg (Polynomial.C r * a.val) =
              Localization.mk r u • (Polynomial.C (alg s.1)⁻¹ * Polynomial.map alg a.val)
            rw [map_mul, mul_inv, Polynomial.map_mul, Polynomial.map_C, Polynomial.smul_eq_C_mul,
              FractionRing.mk_eq_div, div_eq_mul_inv, map_mul, map_mul]
            ring }
  have hΦ0_mk : ∀ (f : B00 k) (s : GenSubmon k),
      Φ0 (LocalizedModule.mk (⟨f⟩ : Restr0 k (B00 k)) s) =
        Polynomial.C (alg s.1)⁻¹ * Polynomial.map alg f := fun f s => hlift0_mk ⟨f⟩ s
  have hΦ0_bij : Function.Bijective Φ0 := by
    constructor
    · intro x y hxy
      induction x using LocalizedModule.induction_on with
      | h a s =>
        induction y using LocalizedModule.induction_on with
        | h b t =>
          rw [hΦ0_mk, hΦ0_mk] at hxy
          have hs : alg s.1 ≠ 0 := (map_ne_zero_iff alg halg_inj).mpr (nonZeroDivisors.ne_zero s.2)
          have ht : alg t.1 ≠ 0 := (map_ne_zero_iff alg halg_inj).mpr (nonZeroDivisors.ne_zero t.2)
          have hmul : Polynomial.map alg (Polynomial.C t.1 * a.val) =
              Polynomial.map alg (Polynomial.C s.1 * b.val) := by
            rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C]
            have h1 := congrArg (Polynomial.C (alg s.1 * alg t.1) * ·) hxy
            simp only [map_mul] at h1
            have hL : Polynomial.C (alg s.1) * Polynomial.C (alg t.1) *
                (Polynomial.C (alg s.1)⁻¹ * Polynomial.map alg a.val) =
                Polynomial.C (alg t.1) * Polynomial.map alg a.val := by
              rw [mul_assoc, mul_left_comm (Polynomial.C (alg t.1)), ← mul_assoc, ← map_mul,
                mul_inv_cancel₀ hs, map_one, one_mul]
            have hR : Polynomial.C (alg s.1) * Polynomial.C (alg t.1) *
                (Polynomial.C (alg t.1)⁻¹ * Polynomial.map alg b.val) =
                Polynomial.C (alg s.1) * Polynomial.map alg b.val := by
              rw [mul_assoc, ← mul_assoc (Polynomial.C (alg t.1)), ← map_mul,
                mul_inv_cancel₀ ht, map_one, one_mul]
            rw [← hL, h1, hR]
          have heq : Polynomial.C t.1 * a.val = Polynomial.C s.1 * b.val :=
            Polynomial.map_injective alg halg_inj hmul
          rw [LocalizedModule.mk_eq]
          refine ⟨1, congrArg Restr0.mk ?_⟩
          change Polynomial.C 1 • (Polynomial.C t.1 • a.val) =
            Polynomial.C 1 • (Polynomial.C s.1 • b.val)
          simpa using heq
    · intro p
      have hc : ∀ n : ℕ, ∃ (a : Polynomial k) (s : GenSubmon k),
          p.coeff n = Localization.mk a s := fun n => by
        induction p.coeff n using Localization.induction_on with
        | H rs => exact ⟨rs.1, rs.2, rfl⟩
      choose an sn hsn using hc
      let D : GenSubmon k := ∏ n ∈ p.support, sn n
      let f : B00 k := ∑ n ∈ p.support,
        Polynomial.monomial n ((∏ m ∈ p.support.erase n, (sn m).1) * an n)
      refine ⟨LocalizedModule.mk ⟨f⟩ D, ?_⟩
      rw [hΦ0_mk]
      have hDne : alg D.1 ≠ 0 := (map_ne_zero_iff alg halg_inj).mpr (nonZeroDivisors.ne_zero D.2)
      apply Polynomial.ext; intro n
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
      simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hmem : n ∈ p.support
      · rw [Finset.sum_eq_single n]
        · rw [if_pos rfl, hsn n, FractionRing.mk_eq_div]
          have hDsplit : D.1 = (sn n).1 * ∏ m ∈ p.support.erase n, (sn m).1 := by
            rw [show D.1 = ∏ m ∈ p.support, (sn m).1 from
              Submonoid.coe_finsetProd (GenSubmon k) sn p.support]
            exact (Finset.mul_prod_erase p.support (fun m => (sn m).1) hmem).symm
          rw [hDsplit, map_mul, map_mul]
          have hsn_ne : alg (sn n).1 ≠ 0 :=
            (map_ne_zero_iff alg halg_inj).mpr (nonZeroDivisors.ne_zero (sn n).2)
          have hprod_ne : alg (∏ m ∈ p.support.erase n, (sn m).1) ≠ 0 := by
            intro h0; rw [hDsplit, map_mul, h0, mul_zero] at hDne; exact hDne rfl
          field_simp [hsn_ne, hprod_ne]
          dsimp only [alg]; ring
        · intro m _ hne; rw [if_neg hne]
        · intro h; exact (h hmem).elim
      · rw [Finset.sum_eq_zero, map_zero, mul_zero, Polynomial.notMem_support_iff.mp hmem]
        intro m hm; rw [if_neg (fun (heq : m = n) => hmem (heq ▸ hm))]
  let e0 : (genFiber (lineP1P1 k 0 b)).M0 ≃ₗ[GenField k] (lineP1 (GenField k) b).M0 :=
    LinearEquiv.ofBijective Φ0 hΦ0_bij
  -- `e01 : LocV k (Bv k) ≃ₗ[GenField k] LaurentPolynomial (GenField k)`
  let φV : RestrV k (Bv k) →ₗ[Polynomial k] LaurentPolynomial (GenField k) :=
    { toFun := fun a => laurentMap alg a.val
      map_add' := fun a b => map_add _ _ _
      map_smul' := fun r a => by
        change laurentMap alg (LaurentPolynomial.C r * a.val) = r • laurentMap alg a.val
        rw [map_mul, laurentMap_C, hsmul_laur] }
  have huV : ∀ s : GenSubmon k,
      IsUnit (algebraMap (Polynomial k)
        (Module.End (Polynomial k) (LaurentPolynomial (GenField k))) s.1) := by
    intro s
    have hs : alg s.1 ≠ 0 := (map_ne_zero_iff alg halg_inj).mpr (nonZeroDivisors.ne_zero s.2)
    let invV : Module.End (Polynomial k) (LaurentPolynomial (GenField k)) :=
      { toFun := fun v => LaurentPolynomial.C (alg s.1)⁻¹ * v
        map_add' := fun x y => mul_add _ _ _
        map_smul' := fun r v => by
          rw [RingHom.id_apply, hsmul_laur, hsmul_laur]; ring }
    refine ⟨⟨algebraMap (Polynomial k)
      (Module.End (Polynomial k) (LaurentPolynomial (GenField k))) s.1, invV, ?_, ?_⟩, rfl⟩
    · apply LinearMap.ext; intro v
      change s.1 • (LaurentPolynomial.C (alg s.1)⁻¹ * v) = v
      rw [hsmul_laur, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hs, map_one, one_mul]
    · apply LinearMap.ext; intro v
      change LaurentPolynomial.C (alg s.1)⁻¹ * (s.1 • v) = v
      rw [hsmul_laur, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hs, map_one, one_mul]
  have hliftV_mk : ∀ (a0 : RestrV k (Bv k)) (s0 : GenSubmon k),
      LocalizedModule.lift (GenSubmon k) φV huV (LocalizedModule.mk a0 s0) =
        LaurentPolynomial.C (alg s0.1)⁻¹ * laurentMap alg a0.val := by
    intro a0 s0
    have hs0 : alg s0.1 ≠ 0 := (map_ne_zero_iff alg halg_inj).mpr (nonZeroDivisors.ne_zero s0.2)
    have hmul : LaurentPolynomial.C (alg s0.1) *
        LocalizedModule.lift (GenSubmon k) φV huV (LocalizedModule.mk a0 s0) =
          laurentMap alg a0.val := by
      rw [← hsmul_laur, ← map_smul, LocalizedModule.smul'_mk,
        show LocalizedModule.mk (s0.1 • a0) s0 = LocalizedModule.mk a0 1 by
          rw [LocalizedModule.mk_eq]
          refine ⟨1, ?_⟩
          change (1 : Polynomial k) • ((1 : Polynomial k) • (s0.1 • a0)) =
            (1 : Polynomial k) • (s0.1 • a0)
          simp [one_smul],
        LocalizedModule.lift_mk]
      have hu1 : (huV 1).unit = 1 := by
        ext p; simp
      rw [hu1, inv_one]; rfl
    calc LocalizedModule.lift (GenSubmon k) φV huV (LocalizedModule.mk a0 s0)
      = LaurentPolynomial.C (alg s0.1)⁻¹ * (LaurentPolynomial.C (alg s0.1) *
          LocalizedModule.lift (GenSubmon k) φV huV (LocalizedModule.mk a0 s0)) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hs0, map_one, one_mul]
      _ = LaurentPolynomial.C (alg s0.1)⁻¹ * laurentMap alg a0.val := by rw [hmul]
  let ΦV : LocV k (Bv k) →ₗ[GenField k] LaurentPolynomial (GenField k) :=
    { toFun := LocalizedModule.lift (GenSubmon k) φV huV
      map_add' := map_add _
      map_smul' := fun c x => by
        induction c using Localization.induction_on with
        | H rs =>
          rcases rs with ⟨r, u⟩
          induction x using LocalizedModule.induction_on with
          | h a s =>
            rw [RingHom.id_apply, LocalizedModule.mk_smul_mk, hliftV_mk, hliftV_mk]
            change LaurentPolynomial.C (alg (u.1 * s.1))⁻¹ *
                laurentMap alg (LaurentPolynomial.C r * a.val) =
              Localization.mk r u • (LaurentPolynomial.C (alg s.1)⁻¹ * laurentMap alg a.val)
            rw [map_mul alg, mul_inv, map_mul LaurentPolynomial.C, map_mul (laurentMap alg),
              laurentMap_C, LaurentPolynomial.smul_eq_C_mul, FractionRing.mk_eq_div, div_eq_mul_inv,
              map_mul LaurentPolynomial.C]
            ring }
  have hΦV_mk : ∀ (f : Bv k) (s : GenSubmon k),
      ΦV (LocalizedModule.mk (⟨f⟩ : RestrV k (Bv k)) s) =
        LaurentPolynomial.C (alg s.1)⁻¹ * laurentMap alg f := fun f s => hliftV_mk ⟨f⟩ s
  have hΦV_bij : Function.Bijective ΦV := by
    constructor
    · intro x y hxy
      induction x using LocalizedModule.induction_on with
      | h a s =>
        induction y using LocalizedModule.induction_on with
        | h b t =>
          rw [hΦV_mk, hΦV_mk] at hxy
          have hs : alg s.1 ≠ 0 := (map_ne_zero_iff alg halg_inj).mpr (nonZeroDivisors.ne_zero s.2)
          have ht : alg t.1 ≠ 0 := (map_ne_zero_iff alg halg_inj).mpr (nonZeroDivisors.ne_zero t.2)
          have hmul : laurentMap alg (LaurentPolynomial.C t.1 * a.val) =
              laurentMap alg (LaurentPolynomial.C s.1 * b.val) := by
            rw [map_mul, map_mul, laurentMap_C, laurentMap_C]
            have h1 := congrArg (LaurentPolynomial.C (alg s.1 * alg t.1) * ·) hxy
            simp only [map_mul] at h1
            have hL : LaurentPolynomial.C (alg s.1) * LaurentPolynomial.C (alg t.1) *
                (LaurentPolynomial.C (alg s.1)⁻¹ * laurentMap alg a.val) =
                LaurentPolynomial.C (alg t.1) * laurentMap alg a.val := by
              rw [mul_assoc, mul_left_comm (LaurentPolynomial.C (alg t.1)), ← mul_assoc, ← map_mul,
                mul_inv_cancel₀ hs, map_one, one_mul]
            have hR : LaurentPolynomial.C (alg s.1) * LaurentPolynomial.C (alg t.1) *
                (LaurentPolynomial.C (alg t.1)⁻¹ * laurentMap alg b.val) =
                LaurentPolynomial.C (alg s.1) * laurentMap alg b.val := by
              rw [mul_assoc, ← mul_assoc (LaurentPolynomial.C (alg t.1)), ← map_mul,
                mul_inv_cancel₀ ht, map_one, one_mul]
            rw [← hL, h1, hR]
          have heq : LaurentPolynomial.C t.1 * a.val = LaurentPolynomial.C s.1 * b.val := by
            apply LaurentPolynomial.ext; intro m
            have hm := congrArg (fun v : LaurentPolynomial (GenField k) => v.coeff m) hmul
            rw [laurentMap_coeff, laurentMap_coeff] at hm
            exact halg_inj hm
          rw [LocalizedModule.mk_eq]
          refine ⟨1, congrArg RestrV.mk ?_⟩
          change LaurentPolynomial.C 1 • (LaurentPolynomial.C t.1 • a.val) =
            LaurentPolynomial.C 1 • (LaurentPolynomial.C s.1 • b.val)
          simpa using heq
    · intro v
      have hc : ∀ m : ℤ, ∃ (a : Polynomial k) (s : GenSubmon k),
          v.coeff m = Localization.mk a s := fun m => by
        induction v.coeff m using Localization.induction_on with
        | H rs => exact ⟨rs.1, rs.2, rfl⟩
      choose am sm hsm using hc
      let D : GenSubmon k := ∏ m ∈ v.coeff.support, sm m
      let f : Bv k := ∑ m ∈ v.coeff.support,
        LaurentPolynomial.C ((∏ l ∈ v.coeff.support.erase m, (sm l).1) * am m) *
          LaurentPolynomial.T m
      refine ⟨LocalizedModule.mk ⟨f⟩ D, ?_⟩
      rw [hΦV_mk]
      have hDne : alg D.1 ≠ 0 := (map_ne_zero_iff alg halg_inj).mpr (nonZeroDivisors.ne_zero D.2)
      apply LaurentPolynomial.ext; intro m
      rw [lcoeff_C_mul, laurentMap_coeff]
      simp only [f, lcoeff_sum, lcoeff_C_mul_T]
      by_cases hmem : m ∈ v.coeff.support
      · rw [Finset.sum_eq_single m]
        · rw [if_pos rfl, hsm m, FractionRing.mk_eq_div]
          have hDsplit : D.1 = (sm m).1 * ∏ l ∈ v.coeff.support.erase m, (sm l).1 := by
            rw [show D.1 = ∏ l ∈ v.coeff.support, (sm l).1 from
              Submonoid.coe_finsetProd (GenSubmon k) sm v.coeff.support]
            exact (Finset.mul_prod_erase v.coeff.support (fun l => (sm l).1) hmem).symm
          rw [hDsplit, map_mul, map_mul]
          have hsm_ne : alg (sm m).1 ≠ 0 :=
            (map_ne_zero_iff alg halg_inj).mpr (nonZeroDivisors.ne_zero (sm m).2)
          have hprod_ne : alg (∏ l ∈ v.coeff.support.erase m, (sm l).1) ≠ 0 := by
            intro h0; rw [hDsplit, map_mul, h0, mul_zero] at hDne; exact hDne rfl
          field_simp [hsm_ne, hprod_ne]
          dsimp only [alg]; ring
        · intro l _ hne; rw [if_neg hne]
        · intro h; exact (h hmem).elim
      · rw [Finset.sum_eq_zero, map_zero, mul_zero, Finsupp.notMem_support_iff.mp hmem]
        intro l hl; rw [if_neg (fun (heq : l = m) => hmem (heq ▸ hl))]
  let e01 : (genFiber (lineP1P1 k 0 b)).M01 ≃ₗ[GenField k] (lineP1 (GenField k) b).M01 :=
    LinearEquiv.ofBijective ΦV hΦV_bij
  refine chiP1_congr e0 e0 e01 ?_ ?_
  · intro (x : Loc0 k (B00 k))
    induction x using LocalizedModule.induction_on with
    | h a s =>
      have hres : (genFiber (lineP1P1 k 0 b)).res0 (LocalizedModule.mk a s) =
          LocalizedModule.mk (⟨LaurentPolynomial.T (-b) * vPos k a.val⟩ : RestrV k (Bv k)) s := by
        exact locMapL_mk (M := Restr0 k (lineP1P1 k 0 b).M00)
          (N := RestrV k (lineP1P1 k 0 b).Mv0) _ a s
      change ΦV ((genFiber (lineP1P1 k 0 b)).res0 (LocalizedModule.mk a s)) =
        LaurentPolynomial.T (-b) * toLaurentPos (GenField k) (Φ0 (LocalizedModule.mk a s))
      rw [hres, hΦV_mk, hΦ0_mk]
      rw [map_mul, laurentMap_T, vPos, laurentMap_toLaurentPos, map_mul, toLaurentPos,
        Polynomial.toLaurent_C]
      ring
  · intro (x : Loc0 k (B00 k))
    induction x using LocalizedModule.induction_on with
    | h a s =>
      have hres : (genFiber (lineP1P1 k 0 b)).res1 (LocalizedModule.mk a s) =
          LocalizedModule.mk (⟨vNeg k a.val⟩ : RestrV k (Bv k)) s := by
        exact locMapL_mk (M := Restr0 k (lineP1P1 k 0 b).M01)
          (N := RestrV k (lineP1P1 k 0 b).Mv0) _ a s
      change ΦV ((genFiber (lineP1P1 k 0 b)).res1 (LocalizedModule.mk a s)) =
        toLaurentNeg (GenField k) (Φ0 (LocalizedModule.mk a s))
      rw [hres, hΦV_mk, hΦ0_mk]
      rw [vNeg, laurentMap_toLaurentNeg, map_mul,
        show toLaurentNeg (GenField k) (Polynomial.C (alg s.1)⁻¹) =
          LaurentPolynomial.C (alg s.1)⁻¹ from Polynomial.eval₂_C _ _]

/-- `chiP1 (lineP1 L 0) = 1`. -/
lemma chiP1_lineP1_zero (L : Type) [Field L] : chiP1 (lineP1 L 0) = 1 := by
  let toH0 : L → cechH0 (lineP1 L 0) := fun c =>
    ⟨(Polynomial.C c, Polynomial.C c), by
      rw [LinearMap.mem_ker]
      change LaurentPolynomial.T (-0) * toLaurentPos L (Polynomial.C c) -
        toLaurentNeg L (Polynomial.C c) = 0
      simp [toLaurentPos, toLaurentNeg, Polynomial.eval₂_C]⟩
  let e0 : L ≃ₗ[L] cechH0 (lineP1 L 0) :=
    LinearEquiv.ofBijective
      { toFun := toH0
        map_add' := fun a b => Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
        map_smul' := fun a b => Subtype.ext (Prod.ext
          (by change Polynomial.C (a * b) = a • Polynomial.C b
              rw [Polynomial.smul_eq_C_mul, map_mul])
          (by change Polynomial.C (a * b) = a • Polynomial.C b
              rw [Polynomial.smul_eq_C_mul, map_mul])) }
      ⟨fun a b h => by
        have h1 : Polynomial.C a = Polynomial.C b := congrArg (fun x => x.1.1) h
        exact Polynomial.C_injective h1,
       fun ⟨⟨(p : Polynomial L), (q : Polynomial L)⟩, hmem⟩ => by
        rw [LinearMap.mem_ker] at hmem
        have h1 : toLaurentPos L p = toLaurentNeg L q := by
          change LaurentPolynomial.T (-0) * toLaurentPos L p - toLaurentNeg L q = 0 at hmem
          simp only [neg_zero, LaurentPolynomial.T_zero, one_mul] at hmem
          exact sub_eq_zero.mp hmem
        obtain ⟨c, rfl, rfl⟩ := (toLaurentPos_eq_toLaurentNeg_iff L).mp h1
        exact ⟨c, rfl⟩⟩
  have hH0 : Module.finrank L (cechH0 (lineP1 L 0)) = 1 := by
    rw [← e0.finrank_eq, Module.finrank_self]
  have hH1 : Module.finrank L (cechH1 (lineP1 L 0)) = 0 := by
    have : Subsingleton (cechH1 (lineP1 L 0)) := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ y
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      let v' : LaurentPolynomial L := v
      let w' : LaurentPolynomial L := w
      obtain ⟨p, q, hpq⟩ := exists_split_deg0 L (v' - w')
      refine ⟨(p, q), ?_⟩
      change LaurentPolynomial.T (-0) * toLaurentPos L p - toLaurentNeg L q = v' - w'
      simp only [neg_zero, LaurentPolynomial.T_zero, one_mul]
      exact hpq
    exact Module.finrank_zero_of_subsingleton
  simp [chiP1, hH0, hH1]

/-- `chiP1 (lineP1 L 1) = 2`. -/
lemma chiP1_lineP1_one (L : Type) [Field L] : chiP1 (lineP1 L 1) = 2 := by
  let toH0 : L × L → cechH0 (lineP1 L 1) := fun ab =>
    ⟨(Polynomial.C ab.1 + Polynomial.C ab.2 * Polynomial.X,
      Polynomial.C ab.2 + Polynomial.C ab.1 * Polynomial.X), by
      rw [LinearMap.mem_ker]
      change LaurentPolynomial.T (-1) *
          toLaurentPos L (Polynomial.C ab.1 + Polynomial.C ab.2 * Polynomial.X) -
        toLaurentNeg L (Polynomial.C ab.2 + Polynomial.C ab.1 * Polynomial.X) = 0
      apply LaurentPolynomial.ext; intro m
      rw [lcoeff_sub, coeff_T_mul, toLaurentPos_coeff, toLaurentNeg_coeff, lcoeff_zero]
      have hsub : m - -1 = m + 1 := by ring
      rw [hsub]
      by_cases hm0 : m = 0
      · subst hm0; simp [Polynomial.coeff_X]
      · by_cases hm1 : m = -1
        · subst hm1; simp [Polynomial.coeff_X]
        · by_cases hpos : 0 ≤ m + 1
          · rw [if_pos hpos, if_neg (by omega), sub_zero]
            simp [Polynomial.coeff_C, Polynomial.coeff_X, show (m + 1).toNat ≠ 0 by omega,
              show 1 ≠ (m + 1).toNat by omega]
          · rw [if_neg hpos, if_pos (by omega), zero_sub, neg_eq_zero]
            simp [Polynomial.coeff_C, Polynomial.coeff_X, show (-m).toNat ≠ 0 by omega,
              show 1 ≠ (-m).toNat by omega]⟩
  let e0 : (L × L) ≃ₗ[L] cechH0 (lineP1 L 1) :=
    LinearEquiv.ofBijective
      { toFun := toH0
        map_add' := fun a b => by
          apply Subtype.ext; refine Prod.ext ?_ ?_
          · change Polynomial.C (a.1 + b.1) + Polynomial.C (a.2 + b.2) * Polynomial.X =
              (Polynomial.C a.1 + Polynomial.C a.2 * Polynomial.X) +
              (Polynomial.C b.1 + Polynomial.C b.2 * Polynomial.X)
            simp only [map_add, add_mul]; abel
          · change Polynomial.C (a.2 + b.2) + Polynomial.C (a.1 + b.1) * Polynomial.X =
              (Polynomial.C a.2 + Polynomial.C a.1 * Polynomial.X) +
              (Polynomial.C b.2 + Polynomial.C b.1 * Polynomial.X)
            simp only [map_add, add_mul]; abel
        map_smul' := fun c a => by
          apply Subtype.ext; refine Prod.ext ?_ ?_
          · change Polynomial.C (c * a.1) + Polynomial.C (c * a.2) * Polynomial.X =
              c • ((Polynomial.C a.1 + Polynomial.C a.2 * Polynomial.X) : Polynomial L)
            rw [Polynomial.smul_eq_C_mul]; simp only [map_mul, mul_add, mul_assoc]
          · change Polynomial.C (c * a.2) + Polynomial.C (c * a.1) * Polynomial.X =
              c • ((Polynomial.C a.2 + Polynomial.C a.1 * Polynomial.X) : Polynomial L)
            rw [Polynomial.smul_eq_C_mul]; simp only [map_mul, mul_add, mul_assoc] }
      ⟨fun a b h => by
        have h1 : Polynomial.C a.1 + Polynomial.C a.2 * Polynomial.X =
            Polynomial.C b.1 + Polynomial.C b.2 * Polynomial.X := congrArg (fun x => x.1.1) h
        have hc0 := congrArg (fun p : Polynomial L => p.coeff 0) h1
        have hc1 := congrArg (fun p : Polynomial L => p.coeff 1) h1
        simp [Polynomial.coeff_X] at hc0 hc1
        exact Prod.ext hc0 hc1,
       fun ⟨⟨(p : Polynomial L), (q : Polynomial L)⟩, hmem⟩ => by
        rw [LinearMap.mem_ker] at hmem
        have h1 : LaurentPolynomial.T (-1) * toLaurentPos L p = toLaurentNeg L q := by
          change LaurentPolynomial.T (-1) * toLaurentPos L p - toLaurentNeg L q = 0 at hmem
          exact sub_eq_zero.mp hmem
        refine ⟨(p.coeff 0, p.coeff 1), Subtype.ext (Prod.ext ?_ ?_)⟩
        · change Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X = p
          apply Polynomial.ext; intro n
          rcases n with _ | _ | n
          · simp [Polynomial.coeff_C]
          · simp [Polynomial.coeff_C, Polynomial.coeff_mul_X]
          · have hm := congrArg (fun v : LaurentPolynomial L => v.coeff ((n + 1 : ℕ) : ℤ)) h1
            rw [coeff_T_mul, toLaurentPos_coeff, toLaurentNeg_coeff] at hm
            have hpos : (0 : ℤ) ≤ ((n + 1 : ℕ) : ℤ) - -1 := by omega
            have hneg : ¬ ((n + 1 : ℕ) : ℤ) ≤ 0 := by omega
            rw [if_pos hpos, if_neg hneg] at hm
            have hto : (((n + 1 : ℕ) : ℤ) - -1).toNat = n + 2 := by omega
            rw [hto] at hm
            simp [Polynomial.coeff_mul_X, hm]
        · change Polynomial.C (p.coeff 1) + Polynomial.C (p.coeff 0) * Polynomial.X = q
          apply Polynomial.ext; intro n
          rcases n with _ | _ | n
          · have hm := congrArg (fun v : LaurentPolynomial L => v.coeff 0) h1
            rw [coeff_T_mul, toLaurentPos_coeff, toLaurentNeg_coeff] at hm
            simpa [Polynomial.coeff_C, Polynomial.coeff_mul_X] using hm
          · have hm := congrArg (fun v : LaurentPolynomial L => v.coeff (-1)) h1
            rw [coeff_T_mul, toLaurentPos_coeff, toLaurentNeg_coeff] at hm
            simpa [Polynomial.coeff_C, Polynomial.coeff_mul_X] using hm
          · have hm := congrArg (fun v : LaurentPolynomial L => v.coeff (-((n + 2 : ℕ) : ℤ))) h1
            rw [coeff_T_mul, toLaurentPos_coeff, toLaurentNeg_coeff] at hm
            have hpos : ¬ (0 : ℤ) ≤ -((n + 2 : ℕ) : ℤ) - -1 := by omega
            have hneg : -((n + 2 : ℕ) : ℤ) ≤ 0 := by omega
            rw [if_neg hpos, if_pos hneg] at hm
            have hto : (-(-((n + 2 : ℕ) : ℤ))).toNat = n + 2 := by omega
            rw [hto] at hm
            simp [Polynomial.coeff_mul_X, hm.symm]⟩
  have hH0 : Module.finrank L (cechH0 (lineP1 L 1)) = 2 := by
    rw [← e0.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hH1 : Module.finrank L (cechH1 (lineP1 L 1)) = 0 := by
    have : Subsingleton (cechH1 (lineP1 L 1)) := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ y
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      let v' : LaurentPolynomial L := v
      let w' : LaurentPolynomial L := w
      obtain ⟨p, q, hpq⟩ := exists_split_deg0 L (LaurentPolynomial.T 1 * (v' - w'))
      refine ⟨(p, Polynomial.X * q), ?_⟩
      change LaurentPolynomial.T (-1) * toLaurentPos L p -
        toLaurentNeg L (Polynomial.X * q) = v' - w'
      rw [map_mul, show toLaurentNeg L Polynomial.X = LaurentPolynomial.T (-1) by
          simp [toLaurentNeg], ← mul_sub, hpq, ← mul_assoc, ← LaurentPolynomial.T_add,
        neg_add_cancel, LaurentPolynomial.T_zero, one_mul]
    exact Module.finrank_zero_of_subsingleton
  simp [chiP1, hH0, hH1]

end K0Invariant

/-- Disproof of MO 369050. -/
theorem disproof_mo369050 : ¬ (type_of% @OMA.S_mo_369050.main) := by
  intro hmain
  have hzero := hmain ℂ (E0 ℂ) (F0 ℂ) (calF0 ℂ) (qE0 ℂ) (calF0 ℂ)
    (R0_0 ℂ) (R1_0 ℂ) (T0_0 ℂ) (T1_0 ℂ) (T0_0 ℂ) (T1_0 ℂ)
    (isLocallyFreeP1_E0 ℂ) (isLocallyFreeP1_F0 ℂ) (isLocallyFreeP1P1_calF0 ℂ)
    (hasRHomKPlusKShift_E0_F0 ℂ) (isFiberAt_calF0 ℂ) (isPullbackQ_E0 ℂ)
    (isInternalHomP1P1_qE0_calF0 ℂ) (isRPushforward_calF0 ℂ)
    (isPullbackPi_lineP1 ℂ 1) (isPullbackPi_lineP1 ℂ 0)
    (isTensorP1P1_qE0 ℂ (T0_0 ℂ)) (isTensorP1P1_qE0 ℂ (T1_0 ℂ))
  have hchi := congrArg (chiGen ℂ) hzero
  rw [map_sub, map_zero, chiGen_k0Class, chiGen_k0Class,
    chiP1_genFiber_lineP1P1_zero ℂ 1, chiP1_genFiber_lineP1P1_zero ℂ 0,
    chiP1_lineP1_one, chiP1_lineP1_zero] at hchi
  norm_num at hchi

end MO369050

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369050.main) :=
  MO369050.disproof_mo369050
