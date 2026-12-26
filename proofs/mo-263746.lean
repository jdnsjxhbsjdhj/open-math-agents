import OMAStatements.S_mo_263746
import Mathlib

open OMA.S_mo_263746

namespace OMA.S_mo_263746.HiggsProof

variable {K : Type} (F : DiscreteField K)

abbrev ringOf : CommRing K :=
  letI : Add K := ⟨F.add⟩
  letI : Mul K := ⟨F.mul⟩
  letI : Neg K := ⟨F.neg⟩
  letI : Zero K := ⟨F.zero⟩
  letI : One K := ⟨F.one⟩
  CommRing.ofMinimalAxioms F.add_assoc F.zero_add F.add_left_neg F.mul_assoc
    F.mul_comm F.one_mul F.left_distrib

structure Compat [CommRing K] : Prop where
  z : F.zero = 0
  o : F.one = 1
  a : ∀ x y, F.add x y = x + y
  m : ∀ x y, F.mul x y = x * y

section
variable [CommRing K] {F : DiscreteField K} (h : Compat F)
include h

lemma conv (f g : OMA.S_mo_263746.LaurentSeries K F) (n : ℤ) :
    (lsMul f g).coeff n = ∑ᶠ i : ℤ, f.coeff i * g.coeff (n-i) := by
  let t (j : ℕ) := f.minDeg + (j : ℤ)
  let d := (n - f.minDeg - g.minDeg + 1).toNat
  have aux (m : ℕ) : lsConvSum f g f.minDeg n m =
      ∑ j ∈ Finset.range m, f.coeff (t j) * g.coeff (n - t j) := by
    induction m with
    | zero => simp [lsConvSum, h.z]
    | succ m ih => rw [lsConvSum, h.a, h.m, ih, Finset.sum_range_succ]
  rw [finsum_eq_sum_of_support_subset _ (s := (Finset.range d).image t)]
  · rw [Finset.sum_image, ← aux]
    · simp only [lsMul]
      split
      · rw [show d = 0 by unfold d; omega, lsConvSum]
      · congr 1
        unfold d
        omega
    · intro i _ j _ e
      unfold t at e
      omega
  · intro i hi
    change f.coeff i * g.coeff (n-i) ≠ 0 at hi
    have l : f.minDeg ≤ i := by
      by_contra! e
      exact hi (by rw [f.vanish_below i e, h.z, zero_mul])
    have u : g.minDeg ≤ n-i := by
      by_contra! e
      exact hi (by rw [g.vanish_below _ e, h.z, mul_zero])
    exact Finset.mem_image.mpr ⟨(i-f.minDeg).toNat,
      Finset.mem_range.mpr (by unfold d; omega), by unfold t; omega⟩

lemma coeffSum (r : ℕ) (f : Fin r → LaurentSeries K F) (n : ℤ) :
    (lsFinSum F r f).coeff n = ∑ i, (f i).coeff n := by
  induction r with
  | zero => simp [lsFinSum, lsZero, h.z]
  | succ r ih =>
    rw [lsFinSum, Fin.sum_univ_castSucc]
    simp only [lsAdd, h.a, ih, Fin.last]

lemma pole (f : LaurentSeries K F) (c : K) (n : ℤ) :
    (lsMul f (lsShift (-1) (lsConst F c))).coeff n = f.coeff (n+1) * c := by
  rw [conv h, finsum_eq_single _ (n+1)]
  · simp [lsShift, lsConst]
  · intro x hx
    simp [lsShift, lsConst, show n - x + 1 ≠ 0 by omega, h.z]

lemma obstruction {r : ℕ} (hr : 0 < r) (G H : Mat r (LaurentSeries K F))
    (inv : MatLSEq (matMulLS F H G) (matIdLS F r))
    (reg : MatRegular (matMulLS F (matMulLS F G (matUInvScale F (matE00 F r))) H)) :
    False := by
  let z : Fin r := ⟨0, hr⟩
  let B := matMulLS F G (matUInvScale F (matE00 F r))
  have b (i j : Fin r) (n : ℤ) :
      (B i j).coeff n = if j = z then (G i z).coeff (n+1) else 0 := by
    unfold B matMulLS matUInvScale
    rw [coeffSum h, Finset.sum_eq_single z]
    · rw [pole h]
      by_cases hj : j = z
      · subst j
        simp [matE00, z, h.o]
      · have hj' : j.val ≠ 0 := fun e => hj (Fin.ext e)
        simp [matE00, hj, hj', h.z]
    · intro k _ hk
      have hk' : k.val ≠ 0 := fun e => hk (Fin.ext e)
      simp [pole h, matE00, hk', h.z]
    · simp
  have v (i : Fin r) : (lsMul (H z i) (G i z)).coeff 0 = F.zero := by
    have e : (lsFinSum F r (fun j => lsMul (B i j) (H j i))).coeff (-1) = F.zero :=
      reg i i (-1) (by decide)
    rw [coeffSum h, Finset.sum_eq_single z] at e
    · rw [← e, conv h, conv h]
      apply finsum_eq_of_bijective (fun x : ℤ => -1-x)
        (Function.Involutive.bijective (by intro x; dsimp; omega))
      intro x
      simp only [b, if_true]
      rw [show -1 - x + 1 = 0 - x by omega, show -1 - (-1 - x) = x by omega, mul_comm]
    · intro j _ hj
      simp [conv h, b, hj]
    · simp
  have w := inv z z 0
  simp only [matMulLS, coeffSum h, v, matIdLS, if_true, lsConst, h.z, Finset.sum_const_zero] at w
  exact F.zero_ne_one (h.z.trans w)

lemma sumK (r : ℕ) (f : Fin r → K) : fieldFinSum F r f = ∑ i, f i := by
  induction r with
  | zero => simp [fieldFinSum, h.z]
  | succ r ih => rw [fieldFinSum, h.a, ih, Fin.sum_univ_castSucc]; rfl

variable {r : ℕ}

lemma mult (A B : Mat r K) :
    Matrix.of (matMulK F A B) = Matrix.of A * Matrix.of B := by
  ext i j
  simp [matMulK, Matrix.mul_apply, sumK h, h.m]

lemma ident : Matrix.of (matIdK F r) = 1 := by
  ext i j
  simp [matIdK, Matrix.one_apply, h.o, h.z]

lemma power (A : Mat r K) (n : ℕ) : Matrix.of (matPowK F A n) = Matrix.of A ^ n := by
  induction n with
  | zero => rw [matPowK, ident h, pow_zero]
  | succ n ih => rw [matPowK, mult h, ih, pow_succ']

lemma coord (A : Mat r K) (m : Fin r) :
    hitchinMap F r A m = (Matrix.of A ^ (m.val+1)).trace := by
  rw [← power h]
  exact sumK h _ _

lemma invariant (A G H : Mat r K) (u : matMulK F G H = matIdK F r)
    (v : matMulK F H G = matIdK F r) (m : Fin r) :
    hitchinMap F r (matMulK F (matMulK F G A) H) m = hitchinMap F r A m := by
  have gh : Matrix.of G * Matrix.of H = 1 := by rw [← mult h, u, ident h]
  have hg : Matrix.of H * Matrix.of G = 1 := by rw [← mult h, v, ident h]
  have p (n : ℕ) : (Matrix.of G * Matrix.of A * Matrix.of H) ^ n =
      Matrix.of G * Matrix.of A ^ n * Matrix.of H := by
    induction n with
    | zero => simp [gh]
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [mul_assoc, ← mul_assoc (Matrix.of H) (Matrix.of G), hg, one_mul]
  rw [coord h, coord h, mult h, mult h, p, Matrix.trace_mul_comm,
    ← mul_assoc, hg, one_mul]

lemma scaling (t : K) (A : Mat r K) (m : Fin r) :
    hitchinMap F r (matSmulK F t A) m =
    F.mul (fieldPow F t (m.val+1)) (hitchinMap F r A m) := by
  have p (n : ℕ) : fieldPow F t n = t ^ n := by
    induction n with
    | zero => rw [fieldPow, h.o, pow_zero]
    | succ n ih => rw [fieldPow, h.m, ih, pow_succ']
  have e : Matrix.of (matSmulK F t A) = t • Matrix.of A := by
    ext i j
    exact h.m _ _
  rw [coord h, coord h, e, smul_pow, Matrix.trace_smul, smul_eq_mul, h.m, p]

lemma values (hr : 0 < r) :
    hitchinMap F r (matE00 F r) ⟨0, hr⟩ = F.one ∧
    hitchinMap F r (matZeroK F r) ⟨0, hr⟩ = F.zero := by
  let z : Fin r := ⟨0, hr⟩
  have e (i : Fin r) : i.val = 0 ↔ i = z := ⟨fun h => Fin.ext h, by rintro rfl; rfl⟩
  simp [coord h, Matrix.trace, Matrix.diag, matE00, matZeroK, e, h.z]

end

lemma scalar (s : BundleEndSystem K F) (st : IsSlopeStable s.bundle) (f : s.EndE) :
    ∃ c : K, f = s.smulEnd c s.idEnd := by
  obtain ⟨c, hc⟩ := s.hasEigenvalue f
  refine ⟨c, (s.sub_zero_iff _ _).mp ?_⟩
  rcases s.endTrichotomy (s.subEnd f (s.smulEnd c s.idEnd)) with hz | hi | ⟨a,b,r,d⟩
  · exact hz
  · exact (hc hi).elim
  · have l := st a
    have m := st b
    unfold slopeLt at l m
    have t := mul_le_mul_of_nonneg_right d (Int.natCast_nonneg s.bundle.inv.rk)
    have u := congrArg (fun x : ℕ => (x : ℤ)) r
    push_cast at u
    nlinarith [congrArg (fun x : ℤ => s.bundle.inv.deg * x) u]

lemma stable (E : FilteredBundle) (hg : Nat.gcd E.inv.rk E.inv.deg.natAbs = 1) :
    IsSlopeSemistable E ↔ IsSlopeStable E := by
  refine ⟨fun h s => lt_of_le_of_ne (h s) ?_, fun h s => (h s).le⟩
  intro e
  have t := congrArg Int.natAbs e
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at t
  have cp : E.inv.rk.Coprime E.inv.deg.natAbs := hg
  exact (Nat.not_le_of_lt (E.sub_rk_lt s)) (Nat.le_of_dvd (E.subInv s).rk_pos
    (cp.dvd_of_dvd_mul_left (t ▸ dvd_mul_left _ (E.subInv s).deg.natAbs)))

lemma doubled (m : ℕ) (k : ℤ) (hm : 0 < m) :
    ∃ E : FilteredBundle, E.inv.rk = 2*m ∧ E.inv.deg = 2*k ∧
      IsSlopeSemistable E ∧ ¬ IsSlopeStable E := by
  refine ⟨⟨⟨2*m,2*k,by omega⟩, Unit, fun _ => ⟨m,k,hm⟩, fun _ => by dsimp; omega⟩,
    rfl, rfl, ?_, ?_⟩
  · intro s
    simp [slopeLe]
    nlinarith
  · intro st
    have t := st ()
    simp [slopeLt] at t
    nlinarith

lemma normalize {N : ℕ} (p : ProjHiggsPoint N K F) :
    ∃ q : ProjHiggsPoint N K F, ProjShiftEquiv p q ∧ IsProjRegular q := by
  classical
  let P (n : ℤ) := p.lam.coeff n ≠ F.zero ∨ ∃ i, (p.phi i).coeff n ≠ F.zero
  have bd : ∃ b : ℤ, ∀ n, P n → b ≤ n := by
    obtain ⟨b,hb⟩ := (Set.finite_range (fun i => (p.phi i).minDeg)).bddBelow
    refine ⟨min p.lam.minDeg b, fun n hn => ?_⟩
    rcases hn with l | ⟨i,hi⟩
    · exact le_trans (min_le_left _ _) (le_of_not_gt fun e => l (p.lam.vanish_below n e))
    · exact le_trans (min_le_right _ _) (le_trans (hb (Set.mem_range_self i))
        (le_of_not_gt fun e => hi ((p.phi i).vanish_below n e)))
  obtain ⟨d,hd,lo⟩ := Int.exists_least_of_bdd bd ⟨p.witDeg,p.wit_nonzero⟩
  have w : (lsShift (-d) p.lam).coeff 0 ≠ F.zero ∨
      ∃ i, (lsShift (-d) (p.phi i)).coeff 0 ≠ F.zero := by simpa [lsShift, P] using hd
  refine ⟨⟨lsShift (-d) p.lam, fun i => lsShift (-d) (p.phi i), 0, w⟩,
    ⟨-d, fun _ => rfl, fun _ _ => rfl⟩, ?_, ?_, w⟩
  · intro n hn
    by_contra e
    have := lo (n - -d) (Or.inl e)
    omega
  · intro i n hn
    by_contra e
    have := lo (n - -d) (Or.inr ⟨i,e⟩)
    omega

lemma infinity {N : ℕ} (a : Fin N → K) (ha : ∃ i, a i ≠ F.zero) :
    ∃ q : ProjHiggsPoint N K F, ProjShiftEquiv (affineOrbitPoint F a) q ∧
      IsProjRegular q ∧ LimitAtInfinity q := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨q,⟨k,l,v⟩,reg⟩ := normalize F (affineOrbitPoint F a)
  refine ⟨q, ⟨k,l,v⟩, reg, ?_⟩
  have hk : 0 < k := by
    by_contra! e
    have t := (v i (k-1)).symm.trans (reg.2.1 i _ (by omega))
    exact hi (by simpa [affineOrbitPoint, lsShift, lsConst] using t)
  unfold LimitAtInfinity
  rw [l]
  simp [affineOrbitPoint, lsShift, lsConst, hk.ne']

def rational : DiscreteField ℚ where
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  inv := Inv.inv
  decEq := inferInstance
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add
  zero_ne_one := zero_ne_one
  mul_inv_cancel := fun _ h => mul_inv_cancel₀ h
  inv_zero := inv_zero

end OMA.S_mo_263746.HiggsProof

open OMA.S_mo_263746.HiggsProof

theorem OMA.solution : type_of% @OMA.S_mo_263746.main := by
  refine ⟨⟨ℚ, ⟨rational⟩⟩, ?_⟩
  intro K F
  letI := ringOf F
  have h : Compat F := ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ⟨stable, doubled, ?_⟩, fun _ => infinity F, fun _ => HiggsProof.normalize F⟩
  · intro s st
    refine ⟨scalar F s st, fun a b => ⟨?_, ?_⟩⟩
    · rintro ⟨g,hg,e⟩
      obtain ⟨c,rfl⟩ := scalar F s st g
      exact (s.conj_scalar c hg a).symm.trans e
    · rintro rfl
      exact ⟨_, s.one_isIso, s.conj_scalar _ _ _⟩
  · rintro N a ⟨i,hi⟩ ⟨b,reg,e⟩
    exact hi (by simpa [lsShift, lsConst] using
      ((e i (-1)).symm.trans (reg i (-1) (by decide))))
  · rintro r hr ⟨A,G,H,reg,_,v,e⟩
    apply obstruction h hr G H v
    intro i j n hn
    exact (e i j n).symm.trans (reg i j n hn)
  · intro r hr
    have t := values h hr
    refine ⟨invariant h, scaling h, t, ?_⟩
    intro rigid
    have e := rigid _ rfl (matE00 F r) (matZeroK F r)
    exact F.zero_ne_one (t.2.symm.trans (e.symm.trans t.1))
  · exact ⟨⟨1,0,fun _ _ => F.one⟩, by change (1 + 0 : ℤ) * 1 < 1 * 2; decide, Ne.symm F.zero_ne_one⟩
