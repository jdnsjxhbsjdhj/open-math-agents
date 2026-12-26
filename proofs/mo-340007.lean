import OMAStatements.S_mo_340007
import Mathlib

open OMA.S_mo_340007

namespace OMA.Mo340007Sol

private lemma mul_assoc_mat (A B C : Mat2Z) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  simp only [matMul, Mat2Z.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

private lemma det_mul (A B : Mat2Z) :
    matDet (matMul A B) = matDet A * matDet B := by
  unfold matDet matMul
  dsimp
  ring

private lemma inv_cancel (g : SL2Z) (M : Mat2Z) :
    matMul g.invMat (matMul g.mat M) = M := by
  have h : matMul g.invMat g.mat = ⟨1, 0, 0, 1⟩ := by
    have hg := g.det_eq_one
    simp only [matDet] at hg
    simp only [SL2Z.invMat, matMul, Mat2Z.mk.injEq]
    exact ⟨by linarith, by ring, by ring, by linarith⟩
  rw [← mul_assoc_mat, h]
  simp [matMul]

private lemma prim_mul {n : Nat} {M : Mat2Z} (hM : IsPrimDet n M) (g : SL2Z) :
    IsPrimDet n (matMul g.mat M) := by
  refine ⟨by rw [det_mul, g.det_eq_one, one_mul, hM.1], ?_⟩
  intro k hk ha hb hc hd
  have lin (x y : Int) {z w : Int} (hz : (k : Int) ∣ z) (hw : (k : Int) ∣ w) :
      (k : Int) ∣ x * z + y * w :=
    dvd_add (dvd_mul_of_dvd_right hz x) (dvd_mul_of_dvd_right hw y)
  apply hM.2 k hk
  all_goals rw [← inv_cancel g M]
  · exact lin g.invMat.a g.invMat.b ha hc
  · exact lin g.invMat.a g.invMat.b hb hd
  · exact lin g.invMat.c g.invMat.d ha hc
  · exact lin g.invMat.c g.invMat.d hb hd

private lemma hnf_exists (n : Nat) (hn : n ≥ 1) (M : Mat2Z) (hM : IsPrimDet n M) :
    ∃ H : Mat2Z, IsHNF n H ∧ SL2ZEquiv M H := by
  let k : Int := Int.gcd M.a M.c
  have hk : 0 < k := by
    have hnz : Int.gcd M.a M.c ≠ 0 := by
      intro hz
      obtain ⟨ha, hc⟩ := Int.gcd_eq_zero_iff.mp hz
      have hd := hM.1
      simp only [matDet, ha, hc, zero_mul, mul_zero, sub_zero] at hd
      omega
    unfold k
    omega
  obtain ⟨a, ha⟩ : k ∣ M.a := Int.gcd_dvd_left ..
  obtain ⟨c, hc⟩ : k ∣ M.c := Int.gcd_dvd_right ..
  let u := Int.gcdA M.a M.c
  let v := Int.gcdB M.a M.c
  have bez : k = M.a * u + M.c * v := Int.gcd_eq_gcd_ab _ _
  have hdet : u * a - v * (-c) = 1 := by
    apply mul_left_cancel₀ hk.ne'
    calc
      k * (u * a - v * (-c)) = k * a * u + k * c * v := by ring
      _ = k * 1 := by rw [← ha, ← hc, ← bez, mul_one]
  let g : SL2Z := ⟨⟨u, v, -c, a⟩, hdet⟩
  let T := matMul g.mat M
  have hA : T.a = k := by
    change u * M.a + v * M.c = k
    linarith only [bez]
  have hC : T.c = 0 := by
    change -c * M.a + a * M.c = 0
    rw [ha, hc]
    ring
  have hD : 0 < T.d := by
    have ht : matDet T = (n : Int) := (prim_mul hM g).1
    rw [matDet, hA, hC, mul_zero, sub_zero] at ht
    have hn' : 0 < (n : Int) := by omega
    exact pos_of_mul_pos_right (ht.symm ▸ hn' : 0 < k * T.d) hk.le
  let s : SL2Z := ⟨⟨1, -(T.b / T.d), 0, 1⟩, by simp [matDet]⟩
  let G : SL2Z := ⟨matMul s.mat g.mat, by rw [det_mul, s.det_eq_one, g.det_eq_one, one_mul]⟩
  have hs : matMul s.mat T = ⟨k, T.b % T.d, 0, T.d⟩ := by
    simp only [s, matMul, hC, hA, one_mul, zero_mul, mul_zero, add_zero, zero_add,
      Mat2Z.mk.injEq, Int.emod_def]
    refine ⟨trivial, ?_, trivial, trivial⟩
    ring
  refine ⟨matMul s.mat T, ⟨prim_mul (prim_mul hM g) s, ?_⟩, G, mul_assoc_mat _ _ _⟩
  rw [hs]
  exact ⟨rfl, hk, hD, Int.emod_nonneg _ hD.ne', Int.emod_lt_of_pos _ hD⟩

private lemma hnf_unique (n : Nat) (A B : Mat2Z)
    (hA : IsHNF n A) (hB : IsHNF n B) (he : SL2ZEquiv A B) : A = B := by
  obtain ⟨⟨⟨p, q, r, s⟩, hdet⟩, rfl⟩ := he
  obtain ⟨_, hc, ha, _, hb, hbd⟩ := hA
  obtain ⟨_, hc', ha', _, hb', hbd'⟩ := hB
  simp only [matMul, hc, mul_zero, add_zero] at hc' ha' hb' hbd' ⊢
  have hr := (mul_eq_zero.mp hc').resolve_right ha.ne'
  subst r
  simp only [matDet, mul_zero, sub_zero] at hdet
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [one_mul, zero_mul, zero_add] at hb' hbd' ⊢
    have heq : A.b + q * A.d = A.b := by
      calc
        _ = (A.b + q * A.d) % A.d := (Int.emod_eq_of_lt hb' hbd').symm
        _ = A.b % A.d := by rw [Int.add_mul_emod_self_right]
        _ = A.b := Int.emod_eq_of_lt hb hbd
    rw [heq, ← hc]
  · simp only [neg_one_mul] at ha'
    omega

private def primeHNF (p : Nat) (i : Fin (p + 1)) : Mat2Z :=
  if i.val < p then ⟨1, i.val, 0, p⟩ else ⟨p, 0, 0, 1⟩

private lemma prime_spec (p : Nat) (hp : IsPrimeNat p) :
    (∀ i : Fin (p + 1), IsHNF p (primeHNF p i)) ∧
    (∀ i j : Fin (p + 1), primeHNF p i = primeHNF p j → i = j) ∧
    (∀ H : Mat2Z, IsHNF p H → ∃ i : Fin (p + 1), primeHNF p i = H) := by
  have hp2 := hp.1
  refine ⟨?_, ?_, ?_⟩
  · intro i
    unfold primeHNF
    split
    · refine ⟨⟨by simp [matDet], ?_⟩, rfl, by norm_num, by simpa using (show 0 < p by omega),
        Int.natCast_nonneg _, ?_⟩
      · intro k _ h _ _ _
        have : (k : Int) = 1 := Int.eq_one_of_dvd_one (Int.natCast_nonneg _) h
        omega
      · change (i.val : Int) < (p : Int)
        omega
    · refine ⟨⟨by simp [matDet], ?_⟩, rfl, by simpa using (show 0 < p by omega),
        by norm_num, by norm_num, by norm_num⟩
      intro k _ _ _ _ h
      have : (k : Int) = 1 := Int.eq_one_of_dvd_one (Int.natCast_nonneg _) h
      omega
  · intro i j hij
    apply Fin.ext
    unfold primeHNF at hij
    split at hij <;> split at hij <;> simp only [Mat2Z.mk.injEq] at hij <;> omega
  · rintro ⟨a, b, c, d⟩ ⟨⟨hdet, _⟩, hc, ha, hd, hb, hbd⟩
    change c = 0 at hc
    subst c
    simp only [matDet, mul_zero, sub_zero] at hdet
    change 0 < a at ha
    change 0 < d at hd
    change 0 ≤ b at hb
    change b < d at hbd
    have hmul : a.toNat * d.toNat = p := by
      apply Int.natCast_inj.mp
      rw [Int.natCast_mul, Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hd.le, hdet]
    rcases hp.2 a.toNat ⟨d.toNat, hmul.symm⟩ with h | h
    · have ha1 : a = 1 := by omega
      subst a
      rw [one_mul] at hdet
      subst d
      have hlt : b.toNat < p := by omega
      refine ⟨⟨b.toNat, by omega⟩, ?_⟩
      simp [primeHNF, hlt, Int.toNat_of_nonneg hb]
    · have hap : a = (p : Int) := by omega
      have hd1 : d = 1 := by
        apply mul_left_cancel₀ ha.ne'
        rw [mul_one, hdet, hap]
      have hb0 : b = 0 := by omega
      refine ⟨⟨p, Nat.lt_succ_self p⟩, ?_⟩
      simp [primeHNF, hap, hb0, hd1]

private lemma disc_conj (g : SL2Z) (M : Mat2Z) :
    matDisc (matMul (matMul g.mat M) g.invMat) = matDisc M := by
  have htr : matTrace (matMul (matMul g.mat M) g.invMat) = matDet g.mat * matTrace M := by
    simp only [SL2Z.invMat, matMul, matTrace, matDet]
    ring
  have hi : matDet g.invMat = matDet g.mat := by
    simp only [SL2Z.invMat, matDet]
    ring
  unfold matDisc
  rw [htr, det_mul, det_mul, hi, g.det_eq_one, one_mul, one_mul, mul_one]

private lemma disc_mod (M : Mat2Z) : matDisc M % 4 = 0 ∨ matDisc M % 4 = 1 := by
  unfold matDisc
  generalize matTrace M = t
  obtain ⟨u, hu⟩ : ∃ u : Int, t = 2 * u ∨ t = 2 * u + 1 := ⟨t / 2, by omega⟩
  rcases hu with rfl | rfl
  · left
    rw [show 2 * u * (2 * u) - 4 * matDet M = 4 * (u * u - matDet M) by ring]
    omega
  · right
    rw [show (2 * u + 1) * (2 * u + 1) - 4 * matDet M =
      4 * (u * u + u - matDet M) + 1 by ring]
    omega

private lemma disc_bound (t : Int) (h : t * t < 20) : -4 ≤ t ∧ t ≤ 4 := by
  constructor <;> nlinarith

private lemma mul_inv (C : AbGroup) (x : C.G) : C.mul x (C.inv x) = C.one := by
  rw [C.mul_comm, C.inv_mul]

private lemma inv_unique (C : AbGroup) (x y : C.G) (h : C.mul x y = C.one) :
    C.inv x = y := by
  calc
    C.inv x = C.mul (C.inv x) C.one := by rw [C.mul_comm, C.one_mul]
    _ = C.mul (C.inv x) (C.mul x y) := by rw [h]
    _ = y := by rw [← C.mul_assoc, C.inv_mul, C.one_mul]

private lemma inv_inv_ab (C : AbGroup) (x : C.G) : C.inv (C.inv x) = x :=
  inv_unique C _ _ (C.inv_mul x)

private lemma cancel_pair (C : AbGroup) (x y : C.G) :
    C.mul (C.mul x y) (C.mul (C.inv x) (C.inv y)) = C.one := by
  rw [C.mul_assoc, C.mul_comm (C.inv x), ← C.mul_assoc y, mul_inv, C.one_mul, mul_inv]

private lemma inv_prod (C : AbGroup) (x y : C.G) :
    C.inv (C.mul x y) = C.mul (C.inv x) (C.inv y) :=
  inv_unique C _ _ (cancel_pair C x y)

private lemma comm_bit (C : AbGroup) (x y : GenDih C) : (gdComm C x y).2 = false := by
  rcases x with ⟨x, b⟩
  rcases y with ⟨y, c⟩
  cases b <;> cases c <;> rfl

private lemma comm_zero (C : AbGroup) (u v : GenDih C) (hu : u.2 = false) (hv : v.2 = false) :
    gdComm C u v = gdOne C := by
  rcases u with ⟨x, b⟩
  rcases v with ⟨y, c⟩
  change b = false at hu
  change c = false at hv
  subst b
  subst c
  exact Prod.ext (cancel_pair C x y) rfl

private lemma no_root (p q : Int) (hq : q ≠ 0)
    (he : p * p - 1264000 * p * q - 681472000 * q * q = 0) : False := by
  have hs : (p - 632000 * q) * (p - 632000 * q) = 400105472000 * (q * q) := by
    linarith only [he]
  have hns : ¬ IsSquare (400105472000 : ℚ) := by norm_num
  apply hns
  refine ⟨((p - 632000 * q : Int) : ℚ) / (q : ℚ), ?_⟩
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hq' hq')]
  exact_mod_cast hs.symm

end OMA.Mo340007Sol

open OMA.Mo340007Sol

theorem OMA.solution : type_of% @OMA.S_mo_340007.main := by
  refine ⟨fun n hn => ⟨hnf_exists n hn, hnf_unique n⟩,
    fun p hp => ⟨primeHNF p, prime_spec p hp⟩,
    ⟨disc_conj, disc_mod, ?_, ?_, ?_, ?_⟩,
    ⟨fun C => ⟨?_, ?_, ?_, comm_bit C⟩, ?_⟩, ⟨?_, no_root⟩⟩
  · intro n M hd
    rw [matDisc, hd, sub_neg]
  · intro M hd h
    rw [matDisc, hd] at h ⊢
    generalize matTrace M = t at h ⊢
    obtain ⟨hl, hu⟩ := disc_bound t (by omega)
    interval_cases t <;> first | decide | norm_num at h
  · intro M hd h
    rw [matDisc, hd] at h ⊢
    generalize matTrace M = t at h ⊢
    obtain ⟨hl, hu⟩ := disc_bound t (by omega)
    interval_cases t <;> first | decide | norm_num at h
  · intro M hd h
    rw [matDisc, hd] at h ⊢
    generalize matTrace M = t at h ⊢
    obtain ⟨hl, hu⟩ := disc_bound t (by omega)
    interval_cases t <;> first | decide | norm_num at h
  · rintro ⟨x, b⟩ ⟨y, c⟩ ⟨z, d⟩
    cases b <;> cases c <;> cases d <;>
      simp [gdMul, inv_prod, inv_inv_ab, C.mul_assoc]
  · rintro ⟨x, b⟩
    simp [gdMul, gdOne, C.one_mul]
  · rintro ⟨x, b⟩
    cases b <;> simp [gdMul, gdInv, gdOne, C.inv_mul, mul_inv]
  · intro k Cs x y z w i
    exact comm_zero _ _ _ (comm_bit _ _ _) (comm_bit _ _ _)
  · intro x
    unfold phi2
    ring
