import OMAReductions.R_mo_319036_R1

-- Reduction mo-319036.R1.H2.R1 of step mo-319036.R1.H2
-- Credit: @marksbuild

/-!
# Power matrices in dimensions one, two and three

Theorem powerSmall answers the original question for all dimensions up to three.
The exponent need not be supplied. The theorem uses the dimension-dependent
prime bound in UlteriorAI's parent reduction (PR 112032) together with our
uniform recognition of prime roots in these dimensions, including squares.

For an arbitrary fixed n we treat scalar inputs and all inputs with independent
powers I, M, ..., M^(n-1). The latter use the coefficient idea suggested by
François Brunault on https://mathoverflow.net/questions/319036. The common
spectral, linear algebra and computability lemmas are included from my work
on the square step (PR 326389) so that this file has no dependency on that PR.
The new argument for exponent k, with k part of the input, is as follows.

In size three the remaining nonscalar inputs are integral translates of rank-one
matrices. Find an integral basis putting M in the form
  [ c d 0 ]
  [ 0 s 0 ]
  [ 0 0 s ].
Every k-th root preserves the first coordinate line. Let a be the action on
that line and B the lower right block with trace t and determinant e.
The lower right block of the k-th power has the form P B + Q I, and the top
right row is the original top right row times P I + S (B + (a - t) I).
The three coefficients depend only on a,t,e,k. If P is nonzero, B is scalar.
Otherwise S divides d, and one may use the replacement block
  [ a  a(t-a)-e ]
  [ 1     t-a   ]
with top right row (0,v), where S v = d. This gives a bounded representative
even when the full set of roots has unbounded entries. The search for a basis
is total because its applicability is tested first.

Only nonscalar, noncyclic inputs in dimension at least four remain.
-/

namespace OMA.R_mo_319036_R1_H2_R1

section
open Matrix Polynomial
variable {n : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/112032 (UlteriorAI, parent reduction, via LTS Wiki)
theorem measure_le_of_spectrum (A : Matrix (Fin n) (Fin n) ℤ)
    {b : ℝ} (hb : 1 ≤ b)
    (h : ∀ z ∈ spectrum ℂ ((Int.castRingHom ℂ).mapMatrix A), ‖z‖ ≤ b) :
    (A.charpoly.map (Int.castRingHom ℂ)).mahlerMeasure ≤ b ^ n := by
  let B := (Int.castRingHom ℂ).mapMatrix A
  have hc : B.charpoly = A.charpoly.map (Int.castRingHom ℂ) := A.charpoly_map _
  rw [← hc, mahlerMeasure_eq_leadingCoeff_mul_prod_roots, B.charpoly_monic.leadingCoeff,
    norm_one, one_mul]
  have hprod (s : Multiset ℂ) (hs : ∀ x ∈ s, ‖x‖ ≤ b) :
      (s.map (fun x => max 1 ‖x‖)).prod ≤ b ^ s.card := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
      refine mul_le_mul (max_le hb (hs x (Multiset.mem_cons_self ..)))
        (ih (fun y hy => hs y (Multiset.mem_cons_of_mem hy))) ?_ (by linarith)
      apply Multiset.prod_nonneg
      simp
  have he := hprod B.charpoly.roots fun z hz => h z (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
    ((Polynomial.mem_roots B.charpoly_monic.ne_zero).mp hz))
  simpa only [← (IsAlgClosed.splits _).natDegree_eq_card_roots, B.charpoly_natDegree_eq_dim,
    Fintype.card_fin] using he
theorem spectrum_bound (M : Matrix (Fin n) (Fin n) ℤ) {b : ℕ}
    (hb : ∀ i j, (M i j).natAbs ≤ b) {z : ℂ}
    (hz : z ∈ spectrum ℂ ((Int.castRingHom ℂ).mapMatrix M)) : ‖z‖ ≤ (((n + 1) * b : ℕ) : ℝ) := by
  let B := (Int.castRingHom ℂ).mapMatrix M
  have hentry (i j : Fin n) : ‖B i j‖ ≤ (b : ℝ) := by
    change ‖((M i j : ℤ) : ℂ)‖ ≤ (b : ℝ)
    rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast hb i j
  have he : Module.End.HasEigenvalue B.toLin' z :=
    Module.End.hasEigenvalue_iff_mem_spectrum.mpr (by simpa only [Matrix.spectrum_toLin'] using hz)
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball he
  rw [Metric.mem_closedBall, dist_eq_norm] at hk
  let s := Finset.univ.erase k
  have hsum : ∑ j ∈ s, ‖B k j‖ ≤ (n : ℝ) * b := calc
    _ ≤ ∑ _j ∈ s, (b : ℝ) := Finset.sum_le_sum (fun j _ => hentry k j)
    _ = (s.card : ℝ) * b := by simp
    _ ≤ (n : ℝ) * b := by
      gcongr
      exact_mod_cast (show s.card ≤ n by simpa using s.card_le_univ)
  push_cast
  linarith [norm_sub_norm_le z (B k k), hentry k k, hk.trans hsum]

theorem entry_pow_bound (M : Matrix (Fin n) (Fin n) ℤ) {b : ℕ}
    (hb : ∀ i j, (M i j).natAbs ≤ b) (k : ℕ) (i j : Fin n) :
    ((M ^ k) i j).natAbs ≤ (n * b + 1) ^ k := by
  induction k generalizing i j with
  | zero => by_cases h : i = j <;> simp [h]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    calc
      _ ≤ ∑ a, ((M ^ k) i a * M a j).natAbs := Int.natAbs_sum_le _ _
      _ ≤ ∑ _a : Fin n, (n * b + 1) ^ k * b := by
        apply Finset.sum_le_sum
        intro a _
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (ih i a) (hb a j)
      _ = n * ((n * b + 1) ^ k * b) := by simp
      _ = (n * b + 1) ^ k * (n * b) := by ring
      _ ≤ (n * b + 1) ^ (k + 1) := by
        rw [pow_succ]
        exact Nat.mul_le_mul_left _ (Nat.le_succ _)

theorem computable_height (n : ℕ) :
    ∃ H : (Fin n → Fin n → ℤ) → ℕ, Computable H ∧ ∀ M i j, (M i j).natAbs ≤ H M := by
  let a (i j : Fin n) (M : Fin n → Fin n → ℤ) := Encodable.encode (M i j)
  have ha (i j : Fin n) : Computable (a i j) := Computable.encode.comp
    (Computable.fin_app.comp (Computable.fin_app.comp Computable.id (Computable.const i))
      (Computable.const j))
  have hsum {ι : Type} (s : Finset ι) (f : ι → (Fin n → Fin n → ℤ) → ℕ)
      (hf : ∀ i, Computable (f i)) : Computable (fun M => ∑ i ∈ s, f i M) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (Computable.const (α := Fin n → Fin n → ℤ) 0)
    | insert i s hi ih => simpa [hi] using Primrec.nat_add.to_comp.comp (hf i) ih
  refine ⟨fun M => ∑ i, ∑ j, a i j M, hsum _ _ (fun i => hsum _ _ (ha i)), ?_⟩
  intro M i j
  have habs (x : ℤ) : x.natAbs ≤ Encodable.encode x := by
    cases x with
    | ofNat m => change m ≤ 2 * m; omega
    | negSucc m => change m + 1 ≤ 2 * m + 1; omega
  exact (habs (M i j)).trans <| (Finset.single_le_sum (f := fun u => a i u M)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans <| Finset.single_le_sum
    (f := fun v => ∑ u, a v u M) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- The coefficient bound is uniform even in the positive exponent. -/
theorem rootCoeff (A : Matrix (Fin n) (Fin n) ℤ) {b k : ℕ} (hk : 0 < k)
    (hb : ∀ i j, ((A ^ k) i j).natAbs ≤ b) (t : ℕ) :
    (A.charpoly.coeff t).natAbs ≤ 2 ^ n * ((n + 1) * b + 1) ^ n := by
  let r := (n + 1) * b + 1
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by dsimp [r]; omega)
  have he := measure_le_of_spectrum A hr (by
    intro z hz
    by_cases hz1 : ‖z‖ ≤ 1
    · exact hz1.trans hr
    have hz' := spectrum.pow_mem_pow _ k hz
    rw [← map_pow] at hz'
    have h := spectrum_bound _ hb hz'
    rw [norm_pow] at h
    exact (le_self_pow₀ (le_of_not_ge hz1) hk.ne').trans (h.trans
      (by exact_mod_cast Nat.le_succ ((n + 1) * b))))
  let p := A.charpoly.map (Int.castRingHom ℂ)
  have hdeg : p.natDegree = n := by
    simp [p, A.charpoly_monic.natDegree_map]
  have hc := p.norm_coeff_le_choose_mul_mahlerMeasure t
  rw [hdeg] at hc
  have hl : ‖p.coeff t‖ = ((A.charpoly.coeff t).natAbs : ℝ) := by
    simp only [p, coeff_map, Int.coe_castRingHom, Complex.norm_intCast]
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [hl] at hc
  have he' : p.mahlerMeasure ≤ (r : ℝ)^n := he
  have hu := hc.trans (mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg _))
  have hu' : (A.charpoly.coeff t).natAbs ≤ n.choose t * r ^ n := by exact_mod_cast hu
  exact hu'.trans (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow n t))

/-- Coordinates of any power on the first n powers. No independence is assumed. -/
theorem powerExpansion (A : Matrix (Fin n) (Fin n) ℤ) {C : ℕ}
    (hc : ∀ i, (A.charpoly.coeff i).natAbs ≤ C) (d : ℕ) :
    ∃ v : Fin n → ℤ, A ^ d = ∑ i, v i • A ^ i.val ∧ ∀ i, (v i).natAbs ≤ (n * C + 1) ^ d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd : d < n
    · let j : Fin n := ⟨d,hd⟩
      refine ⟨fun i => if i = j then 1 else 0, ?_, ?_⟩
      · simp [ite_smul, j]
      · intro i
        dsimp only
        split
        · exact Nat.one_le_pow _ _ (by omega)
        · simp
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hd)
    have hrec (i : Fin n) := ih (i.val+k) (by omega)
    choose v he hv using hrec
    let u (j : Fin n) := ∑ i : Fin n, (- A.charpoly.coeff i.val) * v i j
    refine ⟨u, ?_, ?_⟩
    · have hch := A.aeval_self_charpoly
      have hdeg : A.charpoly.natDegree = n := by simp
      have hmon : A.charpoly.coeff n = 1 := by
        simpa [Polynomial.leadingCoeff, hdeg] using A.charpoly_monic.leadingCoeff
      rw [aeval_eq_sum_range, hdeg, Finset.sum_range_succ, hmon, one_smul,
        ← Fin.sum_univ_eq_sum_range] at hch
      have ha : A ^ n = -∑ i : Fin n, A.charpoly.coeff i.val • A ^ i.val :=
        eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hch)
      rw [pow_add, ha, ← Finset.sum_neg_distrib, Finset.sum_mul]
      simp_rw [← neg_smul, smul_mul_assoc, ← pow_add, he, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [u, Finset.sum_smul]
    · intro j
      refine (Int.natAbs_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _i : Fin n, C * (n * C + 1) ^ (n + k - 1) := by
          apply Finset.sum_le_sum
          intro i _
          rw [Int.natAbs_mul, Int.natAbs_neg]
          apply Nat.mul_le_mul (hc _)
          exact (hv i j).trans (Nat.pow_le_pow_right (by omega) (by omega))
        _ = n * C * (n * C + 1) ^ (n + k - 1) := by simp [Nat.mul_assoc]
        _ ≤ (n * C + 1) * (n * C + 1) ^ (n + k - 1) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by have hj := j.isLt; rw [← pow_succ']; congr 1; omega

end

section
open Matrix
variable {n : ℕ}

theorem detLimit (T : Matrix (Fin n) (Fin n) ℤ) {B : ℕ} (ht : ∀ i j, (T i j).natAbs ≤ B) :
    T.det.natAbs ≤ n.factorial * B ^ n := by
  rw [det_apply']
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), B ^ n := by
      apply Finset.sum_le_sum
      intro σ _
      rw [Int.cast_id, Int.natAbs_mul, Int.units_natAbs, one_mul]
      have hp (s : Finset (Fin n)) :
          (∏ i ∈ s, T (σ i) i).natAbs ≤ B ^ s.card := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Int.natAbs_mul, pow_succ']
          exact Nat.mul_le_mul (ht _ _) ih
      simpa using hp Finset.univ
    _ = _ := by simp [Fintype.card_perm]

theorem cramerLimit (T : Matrix (Fin n) (Fin n) ℤ) (h : T.det ≠ 0)
    (v : Fin n → ℤ) {B : ℕ} (ht : ∀ i j, (T i j).natAbs ≤ B)
    (hw : ∀ i, ((T *ᵥ v) i).natAbs ≤ B) (j : Fin n) :
    (v j).natAbs ≤ n.factorial * B ^ n := by
  have he : T.cramer (T *ᵥ v) = T.det • v := by
    rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  have hl := detLimit (T.updateCol j (T *ᵥ v)) (B := B) (by
    intro i k
    rw [updateCol_apply]
    split
    · exact hw _
    · exact ht _ _)
  rw [← cramer_apply, he, Pi.smul_apply, smul_eq_mul, Int.natAbs_mul] at hl
  exact (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr h)).trans hl

theorem independence (T : Matrix (Fin n) (Fin n) ℤ)
    (U V : Fin n → Matrix (Fin n) (Fin n) ℤ)
    (he : ∀ i, U i = ∑ j, T i j • V j) (hi : LinearIndependent ℤ U) : T.det ≠ 0 := by
  intro hd
  obtain ⟨v,hv,hz⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hd
  have hs : ∑ i, v i • U i = 0 := by
    simp_rw [he, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [← Finset.sum_smul]
    have hz' : ∑ i, v i * T i j = 0 := congrFun hz j
    rw [hz', zero_smul]
  exact hv (funext ((Fintype.linearIndependent_iff.mp hi) v hs))

end

section
open Matrix
variable {n : ℕ}

/-- An explicit height bound for every k-th root, when I,M,...,M^(n-1) are independent. -/
theorem rootHeight (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ) {b k : ℕ}
    (hk : 0 < k) (hb : ∀ i j, ((A ^ k) i j).natAbs ≤ b)
    (hi : LinearIndependent ℤ (fun i : Fin n => (A ^ k) ^ i.val)) (x y : Fin n) :
    (A x y).natAbs ≤ n.factorial *
      ((n * (2 ^ n * ((n + 1) * b + 1) ^ n) + 1) ^ (k*n) + (n*b+1)^n) ^ n := by
  let C := 2 ^ n * ((n+1)*b+1)^n
  let D := (n*C+1)^(k*n)
  let E := (n*b+1)^n
  let U (i : Fin n) := (A ^ k) ^ i.val
  let V (j : Fin n) := A ^ j.val
  have he (i : Fin n) := powerExpansion A (rootCoeff A hk hb) (k*i.val)
  choose t ht hl using he
  let T := Matrix.of t
  have ht' (i : Fin n) : U i = ∑ j, T i j • V j := by
    dsimp only [U]
    rw [← pow_mul]
    exact ht i
  have hd := independence T U V ht' hi
  let v (i : Fin n) := V i x y
  have hw (i : Fin n) : (T *ᵥ v) i = U i x y := by
    rw [ht' i, Matrix.sum_apply]
    simp only [mulVec, dotProduct, v, Matrix.smul_apply, smul_eq_mul]
  have hT (i j : Fin n) : (T i j).natAbs ≤ D + E := by
    refine (hl i j).trans (le_trans ?_ (Nat.le_add_right D E))
    exact Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_left k i.isLt.le)
  have hU (i : Fin n) : ((T *ᵥ v) i).natAbs ≤ D + E := by
    rw [hw]
    exact (entry_pow_bound _ hb i.val x y).trans
      ((Nat.pow_le_pow_right (Nat.succ_pos _) i.isLt.le).trans (Nat.le_add_left E D))
  have hfin := cramerLimit T hd v hT hU ⟨1,hn⟩
  simpa only [v,V,pow_one] using hfin

end

section
open Matrix Encodable

variable {α β : Type} [Primcodable α] [Primcodable β] {n : ℕ}

theorem separateSigns {f : α → ℤ} :
    Primrec f ↔ ∃ u v : α → ℕ, Primrec u ∧ Primrec v ∧ ∀ x, f x = (u x : ℤ) - v x := by
  constructor
  · intro hf
    let a (x : α) := encode (f x)
    have ha : Primrec a := Primrec.encode.comp hf
    have hc := Primrec.eq.comp (Primrec.nat_mod.comp ha (.const 2)) (.const 0)
    have hh := Primrec.nat_div.comp ha (.const 2)
    refine ⟨_,_, Primrec.ite hc hh (.const 0),
      Primrec.ite hc (.const 0) (Primrec.nat_add.comp hh (.const 1)), ?_⟩
    intro x
    have aux (z : ℤ) :
        z = ↑(if encode z % 2 = 0 then encode z / 2 else 0 : ℕ) -
          ↑(if encode z % 2 = 0 then 0 else encode z / 2 + 1 : ℕ) := by
      cases z with
      | ofNat m =>
        change (m : ℤ) = ↑(if 2*m%2=0 then 2*m/2 else 0 : ℕ) -
          ↑(if 2*m%2=0 then 0 else 2*m/2+1 : ℕ)
        split_ifs <;> omega
      | negSucc m =>
        change Int.negSucc m = ↑(if (2*m+1)%2=0 then (2*m+1)/2 else 0 : ℕ) -
          ↑(if (2*m+1)%2=0 then 0 else (2*m+1)/2+1 : ℕ)
        split_ifs <;> omega
    exact aux (f x)
  · rintro ⟨u,v,hu,hv,he⟩
    apply Primrec.encode_iff.mp
    apply (Primrec.ite (Primrec.nat_le.comp hv hu)
      (Primrec.nat_mul.comp (.const 2) (Primrec.nat_sub.comp hu hv))
      (Primrec.nat_sub.comp (Primrec.nat_mul.comp (.const 2) (Primrec.nat_sub.comp hv hu))
        (.const 1))).of_eq
    intro x
    have h := he x
    cases hf : f x with
    | ofNat m =>
      rw [hf] at h
      change (m : ℤ) = (u x : ℤ) - v x at h
      change _ = 2*m
      split <;> omega
    | negSucc m =>
      change _ = 2*m+1
      split <;> omega

theorem signedAdd {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f x + g x) := by
  obtain ⟨a,b,ha,hb,h⟩ := separateSigns.mp hf
  obtain ⟨c,d,hc,hd,k⟩ := separateSigns.mp hg
  refine separateSigns.mpr ⟨_,_,Primrec.nat_add.comp ha hc,Primrec.nat_add.comp hb hd,?_⟩
  intro x
  rw [h, k]
  push_cast
  ring

theorem signedMul {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f x * g x) := by
  obtain ⟨a,b,ha,hb,h⟩ := separateSigns.mp hf
  obtain ⟨c,d,hc,hd,k⟩ := separateSigns.mp hg
  refine separateSigns.mpr ⟨_,_,
    Primrec.nat_add.comp (Primrec.nat_mul.comp ha hc) (Primrec.nat_mul.comp hb hd),
    Primrec.nat_add.comp (Primrec.nat_mul.comp ha hd) (Primrec.nat_mul.comp hb hc),?_⟩
  intro x
  rw [h, k]
  push_cast
  ring

theorem coordinatewise {f : α → Fin n → β} (h : ∀ i, Primrec (fun x => f x i)) : Primrec f :=
  Primrec.fin_curry.mpr (Primrec₂.swap (Primrec.fin_curry₁.mpr h))

theorem evalTwo {f : α → Fin n → Fin n → β} (h : Primrec f) (i j : Fin n) :
    Primrec (fun x => f x i j) :=
  Primrec.fin_app.comp (Primrec.fin_app.comp h (.const i)) (.const j)

theorem primMatrixMul {f g : α → Fin n → Fin n → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x i j => (Matrix.of (f x) * Matrix.of (g x)) i j) := by
  apply coordinatewise
  intro i
  apply coordinatewise
  intro j
  simp only [Matrix.mul_apply, Matrix.of_apply]
  have hs (s : Finset (Fin n)) : Primrec (fun x => ∑ k ∈ s, f x i k * g x k j) := by
    induction s using Finset.induction_on with
    | empty => simpa using Primrec.const (α := α) (0 : ℤ)
    | insert k s hk ih =>
      simpa only [Finset.sum_insert hk] using
        signedAdd (signedMul (evalTwo hf i k) (evalTwo hg k j)) ih
  exact hs Finset.univ

theorem primMatrixPow {f : α → Fin n → Fin n → ℤ} {k : α → ℕ}
    (hf : Primrec f) (hk : Primrec k) :
    Primrec (fun x i j => (Matrix.of (f x) ^ k x) i j) := by
  let step (x : α) (a : Fin n → Fin n → ℤ) (i j : Fin n) :=
    (Matrix.of a * Matrix.of (f x)) i j
  have hc : Primrec₂ step := (primMatrixMul Primrec.snd (hf.comp Primrec.fst)).to₂
  let u := fun (i j : Fin n) => (1 : Matrix (Fin n) (Fin n) ℤ) i j
  apply (Primrec.nat_iterate hk (.const u) hc).of_eq
  intro x
  generalize k x = m
  induction m with
  | zero => simp [u]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]
    rfl

end

section
open Matrix
variable {α : Type} [Primcodable α] {n : ℕ}

theorem finiteInterval {Q : ℤ → α → Prop} (hq : PrimrecRel Q)
    {b : α → ℕ} (hb : Primrec b) :
    PrimrecPred (fun x => ∃ z : ℤ, z.natAbs ≤ b x ∧ Q z x) := by
  let R (u : ℕ) (x : α) := Q (↑u - (b x : ℤ)) x
  have hr : PrimrecRel R := hq.comp
    (separateSigns.mpr ⟨_,_, Primrec.fst, hb.comp Primrec.snd, fun _ => rfl⟩) Primrec.snd
  have hl := hr.exists_mem_list.comp
    (Primrec.list_range.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) hb)
      (.const 1))) Primrec.id
  apply hl.of_eq
  intro x
  simp only [R,List.mem_range,id_eq]
  constructor
  · rintro ⟨u,hu,h⟩
    exact ⟨_,by omega,h⟩
  · rintro ⟨z,hz,h⟩
    refine ⟨(z + (b x : ℤ)).toNat,by omega,?_⟩
    rwa [show (((z + (b x : ℤ)).toNat : ℤ) - b x) = z by omega]

/-- Search one new entry at a time, keeping unused positions zero. -/
theorem finiteBox (s : Finset (Fin n × Fin n)) {b : α → ℕ} (hb : Primrec b)
    {P : (Fin n → Fin n → ℤ) → α → Prop} (hp : PrimrecRel P) :
    PrimrecPred (fun x => ∃ f : Fin n → Fin n → ℤ,
      (∀ i j, (f i j).natAbs ≤ b x ∧ ((i,j) ∉ s → f i j = 0)) ∧ P f x) := by
  induction s using Finset.induction_on generalizing α with
  | empty =>
    apply (hp.comp (.const 0) Primrec.id).of_eq
    intro x
    constructor
    · exact fun h => ⟨0, by simp,h⟩
    · rintro ⟨f,hf,h⟩
      have hz : f = 0 := funext fun i => funext fun j => (hf i j).2 (by simp)
      rwa [hz] at h
  | @insert p s _ ih =>
    let changeAt (z : ℤ) (f : Fin n → Fin n → ℤ) (i j : Fin n) :=
      if (i,j) = p then z else f i j
    let Q (f : Fin n → Fin n → ℤ) (t : ℤ × α) := P (changeAt t.1 f) t.2
    have hc : Primrec (fun w : (Fin n → Fin n → ℤ) × (ℤ × α) => changeAt w.2.1 w.1) := by
      apply coordinatewise
      intro i
      apply coordinatewise
      intro j
      by_cases h : (i,j) = p
      · simpa only [changeAt,if_pos h] using
          (show Primrec (fun w : (Fin n → Fin n → ℤ) × (ℤ × α) => w.2.1) from
            Primrec.fst.comp Primrec.snd)
      · simpa only [changeAt,if_neg h] using
          (evalTwo (Primrec.fst (β := ℤ × α)) i j)
    have hq : PrimrecRel Q := hp.comp hc (Primrec.snd.comp Primrec.snd)
    have hs := ih (hb.comp (Primrec.snd (α := ℤ))) hq
    have hsr : PrimrecRel (fun z x => ∃ f : Fin n → Fin n → ℤ,
        (∀ i j, (f i j).natAbs ≤ b x ∧ ((i,j) ∉ s → f i j = 0)) ∧ Q f (z,x)) := hs
    apply (finiteInterval hsr hb).of_eq
    intro x
    constructor
    · rintro ⟨z,hz,f,hf,h⟩
      refine ⟨changeAt z f,?_,h⟩
      intro i j
      by_cases e : (i,j) = p
      · simp [changeAt,e,hz]
      · simp only [changeAt,if_neg e]
        exact ⟨(hf i j).1,fun h => (hf i j).2 (fun h' => h (Finset.mem_insert_of_mem h'))⟩
    · rintro ⟨f,hf,h⟩
      refine ⟨f p.1 p.2,(hf _ _).1,changeAt 0 f,?_,?_⟩
      · intro i j
        by_cases e : (i,j) = p
        · simp [changeAt,e]
        · simp only [changeAt,if_neg e]
          exact ⟨(hf i j).1, fun h => (hf i j).2 (by simp [e,h])⟩
      · have he : changeAt (f p.1 p.2) (changeAt 0 f) = f := by
          funext i j
          by_cases e : (i,j) = p
          · subst p
            simp [changeAt]
          · simp [changeAt,e]
        dsimp only [Q]
        rwa [he]

/-- Exponent and search radius both part of the input. -/
theorem powerSearch {M : α → Fin n → Fin n → ℤ} {b k : α → ℕ}
    (hm : Primrec M) (hb : Primrec b) (hk : Primrec k) :
    PrimrecPred (fun x => ∃ A : Matrix (Fin n) (Fin n) ℤ,
        A ^ k x = Matrix.of (M x) ∧ ∀ i j, (A i j).natAbs ≤ b x) := by
  let P (f : Fin n → Fin n → ℤ) (x : α) := Matrix.of f ^ k x = Matrix.of (M x)
  have hp : PrimrecRel P := by
    exact (Primrec.eq (α := Fin n → Fin n → ℤ)).comp (primMatrixPow (Primrec.fst (α := Fin n → Fin n → ℤ)) (hk.comp Primrec.snd)) (hm.comp Primrec.snd)
  apply (finiteBox Finset.univ hb hp).of_eq
  intro x
  simp only [Finset.mem_univ, not_true_eq_false, false_implies, and_true, P]
  constructor
  · rintro ⟨f,hf,h⟩
    exact ⟨Matrix.of f,h,hf⟩
  · rintro ⟨A,h,hA⟩
    exact ⟨fun i j => A i j,hA,h⟩

end

section
open Matrix
variable {n : ℕ}

theorem sizeTwo (M : Matrix (Fin 2) (Fin 2) ℤ)
    (h : ¬ LinearIndependent ℤ (fun i : Fin 2 => M ^ i.val)) :
    ∃ a : ℤ, M = a • (1 : Matrix _ _ ℤ) := by
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨v,hv,i,hi⟩ := h
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero,pow_one] at hv
  have he (x y : Fin 2) :
      v 0 * (if x = y then 1 else 0) + v 1 * M x y = 0 := by
    simpa only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply,
      smul_eq_mul] using congrFun (congrFun hv x) y
  have h0 := he 0 0
  simp only [if_true,mul_one] at h0
  have hv1 : v 1 ≠ 0 := by
    intro hz
    rw [hz,zero_mul,add_zero] at h0
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> contradiction
  refine ⟨M 0 0,?_⟩
  ext i j
  apply mul_left_cancel₀ hv1
  have hx := he i j
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases e : i = j
  · rw [if_pos e,mul_one] at hx ⊢
    exact add_left_cancel (hx.trans h0.symm)
  · simpa only [if_neg e,mul_zero,zero_add] using hx

theorem smallOrScalar (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℤ)
    (h : ¬ LinearIndependent ℤ (fun i : Fin n => M ^ i.val))
    (hs : ¬ ∃ a : ℤ, M = a • (1 : Matrix _ _ ℤ)) : 3 ≤ n := by
  by_contra ht
  have hd : n = 1 ∨ n = 2 := by omega
  apply hs
  rcases hd with rfl|rfl
  · refine ⟨M 0 0,?_⟩
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.smul_apply,
      smul_eq_mul,Matrix.one_apply,if_pos rfl,mul_one]
  · exact sizeTwo M h

end

section
open Matrix
variable {n : ℕ}

/-- Remove the gcd and simultaneously construct an integral dual. -/
theorem primitivePair (x : Fin n → ℤ) (hx : x ≠ 0) :
    ∃ (d : ℤ) (u f : Fin n → ℤ), d ≠ 0 ∧ x = d • u ∧ f ⬝ᵥ u = 1 := by
  let d := Finset.univ.gcd x
  have hd : d ≠ 0 := by
    intro hz
    exact hx <| funext fun i => (Finset.gcd_eq_zero_iff.mp hz) i (Finset.mem_univ _)
  have he (i : Fin n) : d ∣ x i := Finset.gcd_dvd (Finset.mem_univ i)
  choose u hu using he
  have ht : x = d • u := funext hu
  obtain ⟨f,hf⟩ := Finset.univ.gcd_eq_sum_mul x
  refine ⟨d,u,f,hd,ht,?_⟩
  have hk : d = x ⬝ᵥ f := hf
  rw [ht,smul_dotProduct,smul_eq_mul,dotProduct_comm] at hk
  exact mul_left_cancel₀ hd (hk.symm.trans (mul_one d).symm)

/-- No field extension is needed to factor an integral matrix with vanishing two-row minors. -/
theorem outerFactor (M : Matrix (Fin n) (Fin n) ℤ) (hne : M ≠ 0)
    (hm : ∀ i j k l, M i j * M k l = M i l * M k j) :
    ∃ u v f : Fin n → ℤ, M = vecMulVec u v ∧ f ⬝ᵥ u = 1 ∧ v ≠ 0 := by
  obtain ⟨i,j,hij⟩ : ∃ i j, M i j ≠ 0 := by
    by_contra! h
    exact hne (Matrix.ext h)
  let x (k : Fin n) := M k j
  obtain ⟨d,u,f,_,he,hf⟩ := primitivePair x (fun h => hij (congrFun h i))
  let v (l : Fin n) := f ⬝ᵥ (fun k => M k l)
  have hu (k) : M k j = d * u k := congrFun he k
  have hv (l) : M i j * v l = M i l * d := by
    have hh : M i j • (fun k => M k l) = M i l • x := funext fun k => hm i j k l
    have ha := congrArg (fun y => f ⬝ᵥ y) hh
    simp only [he,dotProduct_smul,hf,smul_eq_mul,mul_one] at ha
    exact ha
  have hM : M = vecMulVec u v := by
    ext k l
    rw [vecMulVec_apply]
    apply mul_left_cancel₀ hij
    rw [hm,hu, mul_left_comm (M i j), hv]
    ring
  exact ⟨u,v,f,hM,hf,fun h => hne (by rw [hM,h,vecMulVec_zero])⟩

theorem thirdDirection (hn : 3 ≤ n) (u f z b : Fin n → ℤ)
    (hfu : f ⬝ᵥ u = 1) (hfz : f ⬝ᵥ z = 0) (hbu : b ⬝ᵥ u = 0) (hbz : b ⬝ᵥ z = 1) :
    ∃ w g : Fin n → ℤ, f ⬝ᵥ w = 0 ∧ b ⬝ᵥ w = 0 ∧ g ⬝ᵥ u = 0 ∧ g ⬝ᵥ z = 0 ∧ g ⬝ᵥ w = 1 := by
  let y (i : Fin n) := Pi.single i (1 : ℤ) - f i • u - b i • z
  have hnz : ∃ i, y i ≠ 0 := by
    by_contra! h
    have he (i : Fin n) : f i * u i + b i * z i = 1 := by
      have hh := congrFun (h i) i
      simp only [y,Pi.sub_apply,Pi.single_eq_same,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hh
      omega
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => he i)
    rw [Finset.sum_add_distrib] at hsum
    change f ⬝ᵥ u + b ⬝ᵥ z = _ at hsum
    simp [hfu,hbz] at hsum
    omega
  obtain ⟨i,hi⟩ := hnz
  obtain ⟨d,w,a,hd,hy,hw⟩ := primitivePair (y i) hi
  have hfw : f ⬝ᵥ w = 0 := by
    have h : f ⬝ᵥ y i = 0 := by simp [-zsmul_eq_mul,y,hfu,hfz,dotProduct_single]
    rw [hy,dotProduct_smul,smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hd
  have hbw : b ⬝ᵥ w = 0 := by
    have h : b ⬝ᵥ y i = 0 := by simp [-zsmul_eq_mul,y,hbu,hbz,dotProduct_single]
    rw [hy,dotProduct_smul,smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hd
  refine ⟨w,a - (a ⬝ᵥ u) • f - (a ⬝ᵥ z) • b,hfw,hbw,?_,?_,?_⟩ <;>
    simp [-zsmul_eq_mul,hfu,hfz,hbu,hbz,hfw,hbw,hw]

end

section
open Matrix
variable {n : ℕ}

theorem secondDirection (u f v : Fin 3 → ℤ) (hfu : f ⬝ᵥ u = 1) :
    ∃ (d : ℤ) (b z : Fin 3 → ℤ), v = (v ⬝ᵥ u) • f + d • b ∧
      f ⬝ᵥ z = 0 ∧ b ⬝ᵥ u = 0 ∧ b ⬝ᵥ z = 1 := by
  let y := v - (v ⬝ᵥ u) • f
  have he : ∃ (k : ℤ) (x : Fin 3 → ℤ), x ≠ 0 ∧ y = k • x ∧ x ⬝ᵥ u = 0 := by
    by_cases h : y = 0
    · obtain ⟨i,hi⟩ : ∃ i : Fin 3, Pi.single i (1 : ℤ) - u i • f ≠ 0 := by
        by_contra! h
        have h1 (i) : f i * u i = 1 := by
          have h2 := congrFun (h i) i
          simp only [Pi.sub_apply,Pi.single_eq_same,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h2
          rw [mul_comm]
          omega
        simp [dotProduct,h1] at hfu
      refine ⟨0,_,hi,by simp [h],?_⟩
      simp [-zsmul_eq_mul,single_dotProduct,hfu]
    · refine ⟨1,y,h,(one_smul _ _).symm,?_⟩
      simp [-zsmul_eq_mul,y,hfu]
  obtain ⟨k,x,hx,hy,hxu⟩ := he
  obtain ⟨d,b,c,hd,he,hc⟩ := primitivePair _ hx
  have hbu : b ⬝ᵥ u = 0 := by
    rw [he,smul_dotProduct,smul_eq_mul] at hxu
    exact (mul_eq_zero.mp hxu).resolve_left hd
  refine ⟨k*d,b,c - (f ⬝ᵥ c) • u,?_,?_,hbu,?_⟩
  · rw [he,smul_smul] at hy
    exact (sub_eq_iff_eq_add'.mp hy)
  · simp [-zsmul_eq_mul,hfu]
  · simp [-zsmul_eq_mul,hbu,dotProduct_comm b c,hc]

end

section
open Matrix
variable {n : ℕ}

theorem scalarFromRelation (M : Matrix (Fin n) (Fin n) ℤ) (i : Fin n)
    (a b : ℤ) (h : a • M = b • (1 : Matrix _ _ ℤ)) (ha : a ≠ 0) :
    ∃ t : ℤ, M = t • (1 : Matrix _ _ ℤ) := by
  refine ⟨M i i,?_⟩
  have he (j k) := congrFun (congrFun h j) k
  simp only [Matrix.smul_apply,smul_eq_mul] at he
  have hh := he i i
  rw [Matrix.one_apply, if_pos rfl,mul_one] at hh
  ext j k
  rw [Matrix.smul_apply,smul_eq_mul]
  apply mul_left_cancel₀ ha
  rw [he, ← mul_assoc, hh]

set_option maxHeartbeats 600000 in
theorem adjThree (M : Matrix (Fin 3) (Fin 3) ℤ) :
    ∃ r : ℤ, M.adjugate = (M ^ 2 - M.trace • M) + r • (1 : Matrix _ _ ℤ) := by
  refine ⟨(M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
    (M 1 1 * M 2 2 - M 1 2 * M 2 1),?_⟩
  rw [Matrix.adjugate_fin_three]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    pow_two, Matrix.mul_apply,Matrix.trace, Matrix.diag_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ] <;> ring

theorem scalarAdj (M : Matrix (Fin 3) (Fin 3) ℤ) (a b c : ℤ)
    (he : a • (1 : Matrix _ _ ℤ) + b • M + c • M ^ 2 = 0) :
    ∃ r : ℤ, (c • M - (c*M.trace + b) • (1 : Matrix _ _ ℤ)).adjugate =
      r • (1 : Matrix _ _ ℤ) := by
  let s := c*M.trace + b
  let N := c • M - s • (1 : Matrix _ _ ℤ)
  obtain ⟨r,hr⟩ := adjThree N
  have ht : N.trace = c*M.trace - 3*s := by
    simp only [N,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,
      Fintype.card_fin,Nat.cast_ofNat,mul_comm s]
  refine ⟨-a*c+s*c*M.trace-2*s^2+r,?_⟩
  change N.adjugate = _
  rw [hr,ht]
  ext i j
  have hx := congrFun (congrFun he i) j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply,pow_two] at hx
  simp only [N,pow_two,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,
    Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,s]
  linear_combination c * hx

theorem adjMinors (N : Matrix (Fin 3) (Fin 3) ℤ) (h : N.adjugate = 0) :
    ∀ i j k l, N i j * N k l = N i l * N k j := by
  have he (i j k l : Fin 3) (hi : i < k) (hj : j < l) :
      N i j * N k l = N i l * N k j := by
    have hh (i j) := congrFun (congrFun h i) j
    rw [Matrix.adjugate_fin_three] at hh
    have hp (i j : Fin 3) (hij : i < j) : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨
        (i = 1 ∧ j = 2) := by omega
    have h00 := hh 0 0
    have h01 := hh 0 1
    have h02 := hh 0 2
    have h10 := hh 1 0
    have h11 := hh 1 1
    have h12 := hh 1 2
    have h20 := hh 2 0
    have h21 := hh 2 1
    have h22 := hh 2 2
    simp at h00 h01 h02 h10 h11 h12 h20 h21 h22
    rcases hp i k hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases hp j l hj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have hf (i j k l : Fin 3) (hi : i < k) : N i j * N k l = N i l * N k j := by
    rcases lt_trichotomy j l with hj|rfl|hj
    · exact he _ _ _ _ hi hj
    · rfl
    · exact (he _ _ _ _ hi hj).symm
  intro i j k l
  rcases lt_trichotomy i k with hi|rfl|hi
  · exact hf _ _ _ _ hi
  · exact mul_comm _ _
  · rw [mul_comm,mul_comm (N i l)]
    exact hf _ _ _ _ hi

end

section
open Matrix
variable {n : ℕ}

/-- A denominator in a scalar translate with zero two-row minors must divide the numerator. -/
theorem clearShift (M : Matrix (Fin 3) (Fin 3) ℤ) (c s : ℤ) (hc : c ≠ 0)
    (h : ∀ i j k l, (c*M i j - s*(if i=j then 1 else 0)) * (c*M k l - s*(if k=l then 1 else 0)) =
      (c*M i l - s*(if i=l then 1 else 0)) * (c*M k j - s*(if k=j then 1 else 0))) : c ∣ s := by
  obtain ⟨d,u,f,hd,he,hf⟩ := primitivePair ![c,s] (by
    intro hz
    exact hc (congrFun hz 0))
  have h0 : c = d * u 0 := congrFun he 0
  have h1 : s = d * u 1 := congrFun he 1
  have hh := h 0 0 1 1
  simp only [h0,h1,if_true,mul_one,if_neg (by decide : (0 : Fin 3) ≠ 1),
    if_neg (by decide : (1 : Fin 3) ≠ 0),mul_zero,sub_zero] at hh
  have hdiv : u 0 ∣ u 1 ^ 2 := by
    refine ⟨u 1 * (M 0 0 + M 1 1) + u 0 * (M 0 1 * M 1 0 - M 0 0 * M 1 1),?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    linear_combination hh
  rw [h0,h1]
  apply mul_dvd_mul_left
  rw [dotProduct,Fin.sum_univ_two] at hf
  obtain ⟨q,hq⟩ := hdiv
  refine ⟨f 0 * u 1 + f 1 * q,?_⟩
  linear_combination -u 1 * hf + f 1 * hq

theorem dependentThree (M : Matrix (Fin 3) (Fin 3) ℤ)
    (h : ¬ LinearIndependent ℤ (fun i : Fin 3 => M ^ i.val))
    (hs : ¬ ∃ s : ℤ, M = s • (1 : Matrix _ _ ℤ)) :
    ∃ t : ℤ, ∀ i j k l, (M - t • (1 : Matrix (Fin 3) (Fin 3) ℤ)) i j * (M - t • (1 : Matrix (Fin 3) (Fin 3) ℤ)) k l =
       (M - t • (1 : Matrix (Fin 3) (Fin 3) ℤ)) i l * (M - t • (1 : Matrix (Fin 3) (Fin 3) ℤ)) k j := by
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨v,hv,i,hi⟩ := h
  have he : v 0 • (1 : Matrix _ _ ℤ) + v 1 • M + v 2 • M ^ 2 = 0 := by
    simpa [Fin.sum_univ_succ,add_assoc] using hv
  have hc : v 2 ≠ 0 := by
    intro h2
    rw [h2,zero_smul,add_zero] at he
    have h1 : v 1 = 0 := by
      by_contra hb
      exact hs (scalarFromRelation M 0 (v 1) (-(v 0)) (by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_right he) hb)
    rw [h1,zero_smul,add_zero] at he
    have h0 := congrFun (congrFun he 0) 0
    rw [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,if_pos rfl,mul_one,Matrix.zero_apply] at h0
    fin_cases i <;> simp_all
  let c := v 2
  let s := c*M.trace + v 1
  let N := c • M - s • (1 : Matrix _ _ ℤ)
  obtain ⟨r,hr⟩ := scalarAdj M _ _ _ he
  change N.adjugate = _ at hr
  have hz : r = 0 := by
    by_contra hr0
    have hh := Matrix.adjugate_mul N
    rw [hr,smul_mul_assoc,one_mul] at hh
    obtain ⟨a,ha⟩ := scalarFromRelation N 0 r _ hh hr0
    have he' : c • M = (a+s) • (1 : Matrix _ _ ℤ) := by
      rw [add_smul]
      exact sub_eq_iff_eq_add.mp ha
    exact hs (scalarFromRelation M 0 _ _ he' hc)
  rw [hz,zero_smul] at hr
  have hm := adjMinors N hr
  obtain ⟨t,ht⟩ := clearShift M c s hc (by
    simpa only [N,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply] using hm)
  refine ⟨t,?_⟩
  have hn : N = c • (M - t • (1 : Matrix _ _ ℤ)) := by
    dsimp only [N]
    rw [ht,smul_sub,smul_smul]
  intro i j k l
  have hh := hm i j k l
  simp only [hn,Matrix.smul_apply,smul_eq_mul] at hh
  apply mul_left_cancel₀ (pow_ne_zero 2 hc)
  change c ^ 2 * _ = c ^ 2 * _
  linear_combination hh

end

section
open Matrix
variable {n : ℕ} {α : Type} [Primcodable α]

theorem primFinite {ι : Type} [Fintype ι] {P : ι → α → Prop}
    (h : ∀ i, PrimrecPred (P i)) : PrimrecPred (fun x => ∀ i, P i x) := by
  classical
  have hs (s : Finset ι) : PrimrecPred (fun x => ∀ i ∈ s, P i x) := by
    induction s using Finset.induction_on with
    | empty => exact (Primrec.eq.comp (.const (0:ℕ)) (.const 0)).of_eq fun _ => by simp
    | insert i s hi ih => exact ((h i).and ih).of_eq fun _ => by simp
  simpa using hs Finset.univ

theorem primMinors {M : α → Fin n → Fin n → ℤ} (hm : Primrec M) :
    PrimrecPred (fun x => ∀ i j k l, M x i j * M x k l = M x i l * M x k j) := by
  apply primFinite
  intro i
  apply primFinite
  intro j
  apply primFinite
  intro k
  apply primFinite
  intro l
  exact Primrec.eq.comp (signedMul (evalTwo hm i j) (evalTwo hm k l))
    (signedMul (evalTwo hm i l) (evalTwo hm k j))

theorem shiftBound (hn : 3 ≤ n) (M : Matrix (Fin n) (Fin n) ℤ) (s : ℤ)
    (hm : let T := M - s • (1 : Matrix (Fin n) (Fin n) ℤ)
          ∀ i j k l, T i j * T k l = T i l * T k j)
    {b : ℕ} (hb : ∀ i j, (M i j).natAbs ≤ b) : s.natAbs ≤ b + b := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hne : i ≠ j := by simp [i,j]
  have he := hm i i j j
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    if_true,if_neg hne,if_neg (Ne.symm hne),mul_zero,mul_one,sub_zero] at he
  have hp := congrArg Int.natAbs he
  rw [Int.natAbs_mul,Int.natAbs_mul] at hp
  by_contra ht
  have hd (k) : b < (M k k - s).natAbs := by have := hb k k; omega
  exact (Nat.mul_lt_mul_of_lt_of_lt (hd i) (hd j)).not_ge
    (hp.trans_le (Nat.mul_le_mul (hb _ _) (hb _ _)))

end

section
open Matrix
variable {n : ℕ}

theorem composeTest {α β : Type} [Primcodable α] [Primcodable β] {P : β → Prop}
    (hp : PrimrecPred P) {f : α → β} (hf : Computable f) : ComputablePred (fun x => P (f x)) := by
  classical
  exact (hp.decide.to_comp.comp hf).computablePred

end

section
open Matrix
/- Uniform power formula. The top right row is (r,u) times
P I + S (B + (a - t) I), with B the bottom right square. -/
set_option maxHeartbeats 800000 in
theorem triangularPowers (a t e : ℤ) (k : ℕ) :
    ∃ P Q S : ℤ, ∀ r u x y z w : ℤ, x + w = t → x*w - y*z = e →
    (!![a,r,u; 0,x,y; 0,z,w] : Matrix (Fin 3) (Fin 3) ℤ) ^ k =
    !![a^k, P*r + S*((a-w)*r+z*u), P*u + S*(y*r+(a-x)*u);
       0, P*x+Q, P*y; 0, P*z, P*w+Q] ∧
    (!![x,y;z,w] : Matrix (Fin 2) (Fin 2) ℤ)^k = !![P*x+Q,P*y;P*z,P*w+Q] := by
  induction k with
  | zero =>
    refine ⟨0,1,0,?_⟩
    intro r u x y z w _ _
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    obtain ⟨P,Q,S,h⟩ := ih
    refine ⟨t*P+Q,-e*P,a*S+P,?_⟩
    intro r u x y z w ht he
    obtain ⟨h3,h2⟩ := h r u x y z w ht he
    subst t e
    constructor
    · rw [pow_succ',h3]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ,pow_succ'] <;> ring
    · rw [pow_succ',h2]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem traceDetBound (x y z w s : ℤ) {k b : ℕ} (hk : 0 < k) (hs : s.natAbs ≤ b)
    (h : (!![x,y;z,w] : Matrix (Fin 2) (Fin 2) ℤ)^k = !![s,0;0,s]) :
    (x+w).natAbs ≤ 4*(3*b+1)^2 ∧ (x*w-y*z).natAbs ≤ 4*(3*b+1)^2 := by
  let B := (!![x,y;z,w] : Matrix (Fin 2) (Fin 2) ℤ)
  have hc : ∀ i j, ((B ^ k) i j).natAbs ≤ b := by
    intro i j
    rw [show B ^ k = _ from h]
    fin_cases i <;> fin_cases j <;> simp [hs]
  constructor
  · have ht : x+w = B.trace := by simp [B,Matrix.trace, Fin.sum_univ_two]
    rw [ht,Matrix.trace_eq_neg_charpoly_coeff,Int.natAbs_neg]
    exact rootCoeff B hk hc _
  · have he : x*w-y*z = B.det := by simp [B,Matrix.det_fin_two]
    rw [he,Matrix.det_eq_sign_charpoly_coeff]
    simpa using rootCoeff B hk hc 0

theorem absBase (a : ℤ) {k : ℕ} (hk : 0 < k) : a.natAbs ≤ (a ^ k).natAbs := by
  rw [Int.natAbs_pow]
  cases h : a.natAbs with
  | zero => exact Nat.zero_le _
  | succ m => exact le_self_pow₀ (Nat.succ_pos _) hk.ne'

theorem shrinkFactor (d r c : ℤ) (h : c*r = d) : ∃ t : ℤ, c*t = d ∧ t.natAbs ≤ d.natAbs := by
  by_cases hd : d = 0
  · exact ⟨0,by simp [hd],by simp⟩
  exact ⟨r,h,Int.natAbs_le_of_dvd_ne_zero ⟨c,h.symm.trans (mul_comm c r)⟩ hd⟩

end

section
open Matrix

/-- An adapted unimodular basis for a scalar translate of a rank-one matrix. -/
theorem adapted (M : Matrix (Fin 3) (Fin 3) ℤ) (s : ℤ)
    (hm : let T := M - s • (1 : Matrix (Fin 3) (Fin 3) ℤ)
          ∀ i j k l, T i j * T k l = T i l * T k j) :
    ∃ U V : Matrix (Fin 3) (Fin 3) ℤ, V * U = 1 ∧
      ∃ c d : ℤ, V * M * U = !![c,d,0;0,s,0;0,0,s] := by
  by_cases hz : M - s • (1 : Matrix _ _ ℤ) = 0
  · refine ⟨1,1,by simp,s,0,?_⟩
    rw [sub_eq_zero.mp hz,one_mul,mul_one]
    ext i j
    rw [Matrix.smul_apply,smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp
  obtain ⟨u,v,f,h,hfu,hv⟩ := outerFactor _ hz hm
  obtain ⟨d,b,z,he,hfz,hbu,hbz⟩ := secondDirection u f v hfu
  obtain ⟨w,g,hfw,hbw,hgu,hgz,hgw⟩ := thirdDirection (by decide) u f z b hfu hfz hbu hbz
  let U := Matrix.of (fun i j => ![u,z,w] j i)
  let V := Matrix.of ![f,b,g]
  have hi : V * U = 1 := by
    ext i j
    change (![f,b,g] i) ⬝ᵥ (![u,z,w] j) = _
    fin_cases i <;> fin_cases j <;> simp [hfu,hfz,hfw,hbu,hbz,hbw,hgu,hgz,hgw]
  refine ⟨U,V,hi,s+v ⬝ᵥ u,d,?_⟩
  have haze : v ⬝ᵥ z = d := by rw [he]; simp [-zsmul_eq_mul,hfz,hbz]
  have hvw : v ⬝ᵥ w = 0 := by rw [he]; simp [-zsmul_eq_mul,hfw,hbw]
  have hc : V *ᵥ u = ![1,0,0] := by
    funext j
    change (![f,b,g] j) ⬝ᵥ u = _
    fin_cases j <;> simp [hfu,hbu,hgu]
  have hd : v ᵥ* U = ![v ⬝ᵥ u,d,0] := by
    funext j
    change v ⬝ᵥ (![u,z,w] j) = _
    fin_cases j <;> simp [haze,hvw]
  rw [sub_eq_iff_eq_add'.mp h,mul_add,mul_smul_comm,mul_one,add_mul,smul_mul_assoc,hi,
    mul_vecMulVec,vecMulVec_mul,hc,hd]
  ext i j
  rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply]

end

section
open Matrix

/- On the canonical nonscalar shape, every positive exponent admits a small
witness when it admits any witness. This bound is independent of the exponent. -/
set_option maxHeartbeats 1200000 in
theorem normalRoot (k : ℕ) (hk : 0 < k) (c d s : ℤ)
    (hns : c ≠ s ∨ d ≠ 0) {b : ℕ}
    (hc : c.natAbs ≤ b) (hd : d.natAbs ≤ b) (hs : s.natAbs ≤ b)
    (A : Matrix (Fin 3) (Fin 3) ℤ) (ha : A ^ k = !![c,d,0;0,s,0;0,0,s]) :
    ∃ B : Matrix (Fin 3) (Fin 3) ℤ, B ^ k = !![c,d,0;0,s,0;0,0,s] ∧
      ∀ i j, (B i j).natAbs ≤ (b + 4*(3*b+1)^2 + 1)^2 := by
  let M := (!![c,d,0;0,s,0;0,0,s] : Matrix (Fin 3) (Fin 3) ℤ)
  have he : A * M = M * A := by
    rw [show M = A^k from ha.symm]
    rw [← pow_succ',← pow_succ]
  have h0 (i : Fin 3) (hi : i ≠ 0) : A i 0 = 0 := by
    have e0 := congrFun (congrFun he i) 0
    have e1 := congrFun (congrFun he i) 1
    have ez : i = 1 ∨ i = 2 := by omega
    rcases ez with rfl|rfl <;>
      simp [M,Matrix.mul_apply,Fin.sum_univ_succ] at e0 e1 <;> rcases hns with h|h
    all_goals
      first
      | exact (mul_eq_zero.mp (show A _ 0 * (c-s) = 0 by linear_combination e0)).resolve_right
          (sub_ne_zero.mpr h)
      | exact (mul_eq_zero.mp (show A _ 0 * d = 0 by linear_combination e1)).resolve_right h
  let a := A 0 0
  let r := A 0 1
  let u := A 0 2
  let x := A 1 1
  let y := A 1 2
  let z := A 2 1
  let w := A 2 2
  have heq : A = !![a,r,u;0,x,y;0,z,w] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a,r,u,x,y,z,w,h0]
  obtain ⟨P,Q,S,h⟩ := triangularPowers a (x+w) (x*w-y*z) k
  obtain ⟨hh,h2⟩ := h r u x y z w rfl rfl
  rw [heq,hh] at ha
  have ea : a^k = c := congrFun (congrFun ha 0) 0
  have ed : P*r + S*((a-w)*r+z*u) = d := congrFun (congrFun ha 0) 1
  have ex : P*x+Q = s := congrFun (congrFun ha 1) 1
  have ew : P*w+Q = s := congrFun (congrFun ha 2) 2
  have ey : P*y = 0 := congrFun (congrFun ha 1) 2
  have ez : P*z = 0 := congrFun (congrFun ha 2) 1
  rw [ex,ey,ez,ew] at h2
  obtain ⟨ht,he'⟩ := traceDetBound x y z w s hk hs h2
  have haa := (absBase a hk).trans (by rw [ea]; exact hc : (a^k).natAbs ≤ b)
  let C := 4*(3*b+1)^2
  let L := b+C+1
  have hL : L ≤ L^2 := le_self_pow₀ (show 1 ≤ L by dsimp [L]; omega) (by decide)
  have hl : b ≤ L ^ 2 := le_trans (by dsimp [L]; omega) hL
  by_cases hp : P = 0
  · have eq : Q = s := by simpa [hp] using ex
    rw [hp,zero_mul,zero_add] at ed
    obtain ⟨v,hv,hbound⟩ := shrinkFactor _ _ _ ed
    let W := (x+w)-a
    let Y := a*W-(x*w-y*z)
    have hw : W.natAbs ≤ C+b := (Int.natAbs_sub_le _ _).trans (Nat.add_le_add ht haa)
    have hy : Y.natAbs ≤ L^2 := by
      refine (Int.natAbs_sub_le _ _).trans ?_
      rw [Int.natAbs_mul]
      exact (Nat.add_le_add (Nat.mul_le_mul haa hw) he').trans
        (by change b*(C+b)+C ≤ (b+C+1)^2; nlinarith only [Nat.zero_le (b*C),Nat.zero_le (C*C),Nat.zero_le C,Nat.zero_le b])
    have hw' : W.natAbs ≤ L^2 := hw.trans (le_trans (by dsimp [L]; omega) hL)
    have h1 : 1 ≤ L^2 := Nat.one_le_pow _ _ (by dsimp [L]; omega)
    refine ⟨!![a,0,v;0,a,Y;0,1,W],?_,?_⟩
    · have h' := (h 0 v a Y 1 W (by dsimp [W];ring) (by dsimp [Y];ring)).1
      rw [h']
      simp [hp,ea,eq,hv]
    · have ha' := haa.trans hl
      have hv' := hbound.trans (hd.trans hl)
      change ∀ i j, _ ≤ L^2
      intro i j
      fin_cases i <;> fin_cases j <;> simp [ha',hv',hy,hw',h1]
  · have hy := (mul_eq_zero.mp ey).resolve_left hp
    have hz := (mul_eq_zero.mp ez).resolve_left hp
    have hw : w = x := mul_left_cancel₀ hp (add_right_cancel (ew.trans ex.symm))
    have hr : (P+S*(a-x))*r = d := by rw [hw,hz] at ed; linear_combination ed
    obtain ⟨v,hv,hbound⟩ := shrinkFactor _ _ _ hr
    have hx : x.natAbs ≤ L^2 := by
      rw [hw] at ht
      have hxx : x.natAbs ≤ C := by dsimp [C]; omega
      exact hxx.trans (le_trans (by dsimp [L]; omega) hL)
    refine ⟨!![a,v,0;0,x,y;0,z,w],?_,?_⟩
    · rw [(h v 0 x y z w rfl rfl).1]
      have hv' : P*v + S*((a-w)*v+z*0) = d := by rw [hw]; linear_combination hv
      simp only [ea,ex,ey,ez,ew,hv']
      simp [hy]
    · have ha' := haa.trans hl
      have hv' := hbound.trans (hd.trans hl)
      change ∀ i j, _ ≤ L^2
      intro i j
      fin_cases i <;> fin_cases j <;> simp [ha',hv',hx,hw,hy,hz]

end

section
open Matrix
variable {n : ℕ} {α : Type} [Primcodable α]

theorem searchMatrix {b : α → ℕ} (hb : Primrec b)
    {P : (Fin n → Fin n → ℤ) → α → Prop} (hp : PrimrecRel P) :
    PrimrecPred (fun x => ∃ f : Fin n → Fin n → ℤ,
      (∀ i j, (f i j).natAbs ≤ b x) ∧ P f x) := by
  simpa only [Finset.mem_univ,not_true_eq_false,false_implies,and_true] using
    finiteBox Finset.univ hb hp

theorem hasShiftTest {M : α → Fin 3 → Fin 3 → ℤ} {b : α → ℕ}
    (hm : Primrec M) (hb : Primrec b) :
    PrimrecPred (fun x => ∃ s : ℤ, s.natAbs ≤ b x + b x ∧
      (let T := Matrix.of (M x) - s • (1 : Matrix (Fin 3) (Fin 3) ℤ)
       ∀ i j k l, T i j * T k l = T i l * T k j)) := by
  apply finiteInterval _ (Primrec.nat_add.comp hb hb)
  let T (x : ℤ × α) := Matrix.of (M x.2) - x.1 • (1 : Matrix (Fin 3) (Fin 3) ℤ)
  refine primMinors (M := fun x i j => T x i j) ?_
  apply coordinatewise
  intro i
  apply coordinatewise
  intro j
  apply (signedAdd ((evalTwo hm i j).comp (Primrec.snd (α := ℤ)))
    (signedMul Primrec.fst (.const (-((1 : Matrix (Fin 3) (Fin 3) ℤ) i j))))).of_eq
  intro x
  simp only [T,Matrix.sub_apply,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem shapeTest {M : α → Fin 3 → Fin 3 → ℤ} (hm : Primrec M) :
    PrimrecPred (fun x => ∃ c d s : ℤ, Matrix.of (M x) = !![c,d,0;0,s,0;0,0,s]) := by
  have he (i j : Fin 3) := Primrec.eq.comp (evalTwo hm i j) (.const 0)
  apply ((he 0 2).and ((he 1 0).and ((he 1 2).and ((he 2 0).and ((he 2 1).and
    (Primrec.eq.comp (evalTwo hm 1 1) (evalTwo hm 2 2))))))).of_eq
  intro x
  constructor
  · rintro ⟨a,b,c,d,e,f⟩
    refine ⟨M x 0 0,M x 0 1,M x 1 1,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a,b,c,d,e,f]
  · rintro ⟨c,d,s,h⟩
    have hh (i j) : M x i j = (!![c,d,0;0,s,0;0,0,s] : Matrix (Fin 3) (Fin 3) ℤ) i j :=
      congrFun (congrFun h i) j
    simp [hh]

theorem primFrame {M : α → Fin 3 → Fin 3 → ℤ} {b : α → ℕ}
    (hm : Primrec M) (hb : Primrec b) :
    PrimrecPred (fun x =>
      ∃ U : Fin 3 → Fin 3 → ℤ, (∀ i j, (U i j).natAbs ≤ b x) ∧
      ∃ V : Fin 3 → Fin 3 → ℤ, (∀ i j, (V i j).natAbs ≤ b x) ∧
      Matrix.of V * Matrix.of U = 1 ∧
      ∃ c d s : ℤ, Matrix.of V * Matrix.of (M x) * Matrix.of U = !![c,d,0;0,s,0;0,0,s]) := by
  apply searchMatrix hb
  apply searchMatrix (hb.comp (Primrec.snd (α := Fin 3 → Fin 3 → ℤ)))
  have hv : Primrec (fun p : (Fin 3 → Fin 3 → ℤ) × (Fin 3 → Fin 3 → ℤ) × α => p.1) :=
    Primrec.fst
  have hu : Primrec (fun p : (Fin 3 → Fin 3 → ℤ) × (Fin 3 → Fin 3 → ℤ) × α => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  exact ((Primrec.eq (α := Fin 3 → Fin 3 → ℤ)).comp (primMatrixMul hv hu)
      (.const (fun i j => (1 : Matrix (Fin 3) (Fin 3) ℤ) i j))).and
    (shapeTest (primMatrixMul (primMatrixMul hv (hm.comp (Primrec.snd.comp Primrec.snd))) hu))

theorem frameLimit :
    ∃ B : (Fin 3 → Fin 3 → ℤ) → ℕ, Computable B ∧ ∀ M : Fin 3 → Fin 3 → ℤ,
      ¬ LinearIndependent ℤ (fun i : Fin 3 => Matrix.of M ^ i.val) →
      (¬ ∃ a : ℤ, Matrix.of M = a • (1 : Matrix _ _ ℤ)) →
      ∃ U V : Matrix (Fin 3) (Fin 3) ℤ, (∀ i j, (U i j).natAbs ≤ B M) ∧
        (∀ i j, (V i j).natAbs ≤ B M) ∧ V * U = 1 ∧
        ∃ c d s : ℤ, V * Matrix.of M * U = !![c,d,0;0,s,0;0,0,s] := by
  classical
  obtain ⟨H,hH,hh⟩ := computable_height 3
  let S (M : Fin 3 → Fin 3 → ℤ) := ∃ s : ℤ, s.natAbs ≤ H M + H M ∧
    (let T := Matrix.of M - s • (1 : Matrix (Fin 3) (Fin 3) ℤ)
     ∀ i j k l, T i j * T k l = T i l * T k j)
  let P (M : Fin 3 → Fin 3 → ℤ) (b : ℕ) := ¬ S M ∨
      ∃ U : Fin 3 → Fin 3 → ℤ, (∀ i j, (U i j).natAbs ≤ b) ∧
      ∃ V : Fin 3 → Fin 3 → ℤ, (∀ i j, (V i j).natAbs ≤ b) ∧
      Matrix.of V * Matrix.of U = 1 ∧
      ∃ c d s : ℤ, Matrix.of V * Matrix.of M * Matrix.of U = !![c,d,0;0,s,0;0,0,s]
  have hm : Primrec (fun t : (Fin 3 → Fin 3 → ℤ) × ℕ => t.1) := Primrec.fst
  have hS : ComputablePred S :=
    composeTest (hasShiftTest hm Primrec.snd) (Computable.id.pair hH)
  have hc : ComputablePred (fun p : (Fin 3 → Fin 3 → ℤ) × ℕ => P p.1 p.2) := by
    refine ComputablePred.computable_iff.mpr ⟨_, Primrec.or.to_comp.comp
      (hS.not.decide.comp Computable.fst) (primFrame hm Primrec.snd).decide.to_comp,?_⟩
    funext p
    simp [P]
  have he (M) : ∃ b, P M b := by
    by_cases h : S M
    · obtain ⟨s,_,hs⟩ := h
      obtain ⟨U,V,hi,c,d,hc⟩ := adapted _ _ hs
      let F := fun i j => U i j
      let G := fun i j => V i j
      refine ⟨H F + H G, Or.inr ⟨F,fun i j => ?_,G,fun i j => ?_,hi,c,d,s,hc⟩⟩
      · exact (hh F i j).trans (Nat.le_add_right _ _)
      · exact (hh G i j).trans (Nat.le_add_left _ _)
    · exact ⟨0,Or.inl h⟩
  refine ⟨_,Computable.find hc he,?_⟩
  intro M hi hs
  obtain ⟨s,hmin⟩ := dependentThree _ hi hs
  have hx : S M := ⟨s,shiftBound (by decide) _ _ hmin (hh M),hmin⟩
  obtain ⟨U,hu,V,hv,hvu,ht⟩ := (Nat.find_spec (he M)).resolve_left (not_not.mpr hx)
  exact ⟨Matrix.of U,Matrix.of V,hu,hv,hvu,ht⟩

end

section
open Matrix
variable {n : ℕ}

theorem conjugatePower (U V A : Matrix (Fin n) (Fin n) ℤ) (hv : V * U = 1) (k : ℕ) :
    (V * A * U) ^ k = V * A ^ k * U := by
  induction k with
  | zero => simp [hv]
  | succ k ih =>
    have hu := mul_eq_one_comm.mp hv
    rw [pow_succ, ih, pow_succ]
    simp only [← Matrix.mul_assoc,Matrix.mul_assoc (V * A ^ k) U V,hu,mul_one]

theorem productLimit (A B : Matrix (Fin n) (Fin n) ℤ) {a b : ℕ}
    (ha : ∀ i j, (A i j).natAbs ≤ a) (hb : ∀ i j, (B i j).natAbs ≤ b)
    (i j : Fin n) : ((A * B) i j).natAbs ≤ n*(a*b) := by
  rw [Matrix.mul_apply]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, a*b := Finset.sum_le_sum (by
      intro k _
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (ha _ _) (hb _ _))
    _ = _ := by simp

theorem conjugateLimit (U V A : Matrix (Fin n) (Fin n) ℤ) {a b : ℕ}
    (hu : ∀ i j, (U i j).natAbs ≤ b) (hv : ∀ i j, (V i j).natAbs ≤ b)
    (ha : ∀ i j, (A i j).natAbs ≤ a) (i j : Fin n) :
    ((V * A * U) i j).natAbs ≤ n * ((n * (b*a))*b) :=
  productLimit _ _ (productLimit _ _ hv ha) hu i j

theorem adaptedLimit :
    ∃ B : (Fin 3 → Fin 3 → ℤ) → ℕ, Computable B ∧ ∀ M : Fin 3 → Fin 3 → ℤ,
      ¬ LinearIndependent ℤ (fun i : Fin 3 => Matrix.of M ^ i.val) →
      (¬ ∃ a : ℤ, Matrix.of M = a • (1 : Matrix _ _ ℤ)) →
      ∀ k : ℕ, 0 < k → (∃ A : Matrix (Fin 3) (Fin 3) ℤ, A ^ k = Matrix.of M) →
      ∃ A : Matrix (Fin 3) (Fin 3) ℤ, A ^ k = Matrix.of M ∧ ∀ i j, (A i j).natAbs ≤ B M := by
  obtain ⟨H,hH,hh⟩ := computable_height 3
  obtain ⟨F,hF,hf⟩ := frameLimit
  let L (M : Fin 3 → Fin 3 → ℤ) := 3 * ((3 * (F M * H M)) * F M)
  let D (M : Fin 3 → Fin 3 → ℤ) := (L M + 4*(3*L M+1)^2 + 1)^2
  have hc {G : (Fin 3 → Fin 3 → ℤ) → ℕ} (hg : Computable G) :
      Computable (fun M => 3 * ((3 * (F M * G M)) * F M)) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 3) (Primrec.nat_mul.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 3)
        (Primrec.nat_mul.to_comp.comp hF hg)) hF)
  have hl : Computable L := hc hH
  have hp : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
    (Primrec₂.unpaired'.mp Nat.Primrec.pow).to_comp
  have hD : Computable D := hp.comp (Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp hl (Primrec.nat_mul.to_comp.comp (Computable.const 4)
      (hp.comp (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp
        (Computable.const 3) hl) (Computable.const 1)) (Computable.const 2))))
      (Computable.const 1)) (Computable.const 2)
  refine ⟨_,hc hD,?_⟩
  rintro M hi hs k hk ⟨A,hA⟩
  obtain ⟨U,V,hu,hv,hvu,c,d,s,he⟩ := hf M hi hs
  have huv := mul_eq_one_comm.mp hvu
  have hns : c ≠ s ∨ d ≠ 0 := by
    by_contra! h
    obtain ⟨rfl,rfl⟩ := h
    have hc : V * Matrix.of M * U = c • (1 : Matrix _ _ ℤ) := by
      rw [he]
      ext i j
      rw [Matrix.smul_apply,smul_eq_mul]
      fin_cases i <;> fin_cases j <;> simp
    apply hs
    refine ⟨c,?_⟩
    have hh := congrArg (fun X => U * X * V) hc
    rwa [← Matrix.mul_assoc,← Matrix.mul_assoc,huv,one_mul,Matrix.mul_assoc,huv,mul_one,
      mul_smul_comm,mul_one,smul_mul_assoc,huv] at hh
  have ht (i j) : ((V * Matrix.of M * U) i j).natAbs ≤ L M :=
    conjugateLimit U V _ hu hv (hh M) i j
  rw [he] at ht
  have hp' : (V * A * U)^k = !![c,d,0;0,s,0;0,0,s] := by
    rw [conjugatePower U V A hvu,hA,he]
  obtain ⟨B,hB,hb⟩ := normalRoot k hk c d s hns (b:=L M) (ht 0 0) (ht 0 1) (ht 1 1) _ hp'
  refine ⟨U * B * V,?_,conjugateLimit V U B hv hu hb⟩
  rw [conjugatePower V U B huv,hB,← he,← Matrix.mul_assoc,← Matrix.mul_assoc,huv,
    one_mul,Matrix.mul_assoc,huv,mul_one]

end

section
open Matrix
open scoped Fin.NatCast
variable {n : ℕ}

theorem scalarFromDet (s D : ℤ) {p : ℕ} (hp : 1 < p)
    (h : Nat.Coprime n p) (hd : D ^ p = s ^ n) : ∃ t : ℤ, t ^ p = s := by
  by_cases hs : s = 0
  · exact ⟨0,by rw [zero_pow (by omega : p ≠ 0),hs]⟩
  obtain ⟨a,_,ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime h hp
  let q := n*a/p
  have he : n*a = q*p+1 := by
    have := Nat.mod_add_div (n*a) p
    rw [ha,mul_comm p] at this
    dsimp only [q]
    omega
  have hD : (D^a)^p = (s^q)^p*s := by
    rw [pow_right_comm,hd,← pow_mul,he,pow_succ,pow_mul]
  have hdiv : s ^ q ∣ D ^ a := by
    apply (Int.pow_dvd_pow_iff (by omega : p ≠ 0)).mp
    rw [hD]
    exact dvd_mul_right _ _
  obtain ⟨t,ht⟩ := hdiv
  rw [ht,mul_pow] at hD
  exact ⟨t,mul_left_cancel₀ (pow_ne_zero p (pow_ne_zero q hs)) hD⟩

theorem scalarCycle (s : ℤ) (p : ℕ) [NeZero p] :
    ∃ B : Matrix (Fin p) (Fin p) ℤ, B ^ p = s • (1 : Matrix _ _ ℤ) ∧
      ∀ i j, (B i j).natAbs ≤ s.natAbs + 1 := by
  let f (i : Fin p) := if i=0 then s else 1
  let B := Matrix.of (fun i j : Fin p => if i+1=j then f i else 0)
  have he (k : ℕ) (i j : Fin p) : (B ^ k) i j =
      if i+(k : Fin p)=j then ∏ t ∈ Finset.range k, f (i + (t : Fin p)) else 0 := by
    induction k generalizing i j with
    | zero => simp [Matrix.one_apply]
    | succ k ih =>
      rw [pow_succ,Matrix.mul_apply,Finset.sum_eq_single (i + (k : Fin p))]
      · rw [ih, if_pos rfl,Finset.prod_range_succ]
        simp [B,add_assoc,mul_ite]
      · intro t _ h
        rw [ih,if_neg (Ne.symm h),zero_mul]
      · simp
  have hp (i : Fin p) : ∏ t ∈ Finset.range p, f (i + (t : Fin p)) = s := by
    rw [← Fin.prod_univ_eq_prod_range]
    have heq : ∏ j : Fin p, f (i + (j.val : Fin p)) = ∏ j : Fin p, f j := by
      simpa using Equiv.prod_comp (Equiv.addLeft i) f
    rw [heq]
    simp [f]
  refine ⟨B,?_,?_⟩
  · ext i j
    rw [he,hp,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [mul_ite]
  · intro i j
    dsimp only [B,Matrix.of_apply,f]
    split_ifs <;> simp

theorem scalarMultiple (s : ℤ) {p : ℕ} (hp : 0 < p) (h : p ∣ n) :
    ∃ B : Matrix (Fin n) (Fin n) ℤ, B ^ p = s • (1 : Matrix _ _ ℤ) ∧
      ∀ i j, (B i j).natAbs ≤ s.natAbs + 1 := by
  have : NeZero p := ⟨hp.ne'⟩
  obtain ⟨m,rfl⟩ := h
  obtain ⟨B,hB,hb⟩ := scalarCycle s p
  let W := blockDiagonal (fun _ : Fin m => B)
  let F := reindexAlgEquiv ℤ ℤ (finProdFinEquiv (m:=p) (n:=m))
  refine ⟨F W,?_,?_⟩
  · have hx : (fun _ : Fin m => B) ^ p = s • (1 : Fin m → Matrix (Fin p) (Fin p) ℤ) :=
      funext fun _ => hB
    rw [← map_pow, show W ^ p = _ from (blockDiagonal_pow _ _).symm,hx,
      blockDiagonal_smul,blockDiagonal_one,map_smul,map_one]
  · intro i j
    change (W (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)).natAbs ≤ _
    dsimp only [W]; rw [blockDiagonal_apply]
    split
    · exact hb _ _
    · simp

theorem scalarPrime (s : ℤ) {p : ℕ} (hp : p.Prime) (A : Matrix (Fin n) (Fin n) ℤ)
    (ha : A ^ p = s • (1 : Matrix _ _ ℤ)) :
    ∃ B : Matrix (Fin n) (Fin n) ℤ, B ^ p = s • (1 : Matrix _ _ ℤ) ∧
      ∀ i j, (B i j).natAbs ≤ s.natAbs + 1 := by
  by_cases h : p ∣ n
  · exact scalarMultiple s hp.pos h
  have hd := congrArg Matrix.det ha
  rw [det_pow,det_smul,Fintype.card_fin,det_one,mul_one] at hd
  obtain ⟨t,rfl⟩ := scalarFromDet s _ hp.one_lt (hp.coprime_iff_not_dvd.mpr h).symm hd
  refine ⟨t • (1 : Matrix _ _ ℤ),by rw [smul_pow,one_pow],?_⟩
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  split
  · rw [mul_one]
    exact (absBase t hp.pos).trans (Nat.le_succ _)
  · simp

end

section
open Matrix

theorem primeTest : PrimrecPred Nat.Prime := by
  let R (d m : ℕ) := m % d = 0 → d = 1
  have hr : PrimrecRel R := by
    apply PrimrecRel.of_eq (r:=fun d m : ℕ => ¬m%d = 0 ∨ d = 1) (((Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd Primrec.fst)
      (.const 0)).not).or (Primrec.eq.comp Primrec.fst (.const 1)))
    intro d m
    simp only [R]; tauto
  refine ((Primrec.nat_le.comp (.const 2) Primrec.id).and
    (hr.forall_mem_list.comp Primrec.list_range Primrec.id)).of_eq ?_
  intro m
  simp only [Nat.prime_def_lt,List.mem_range,R,id_eq,Nat.dvd_iff_mod_eq_zero]

theorem limitForInput (n : ℕ) {H : (Fin n → Fin n → ℤ) → ℕ} (h : Computable H) :
    Computable (fun x : (Fin n → Fin n → ℤ) × ℕ => n.factorial *
      ((n * (2 ^ n * ((n + 1) * H x.1 + 1) ^ n) + 1) ^ (x.2*n) + (n*H x.1+1)^n) ^ n) := by
  have hp : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
    (Primrec₂.unpaired'.mp Nat.Primrec.pow).to_comp
  have h' := h.comp (Computable.fst (β := ℕ))
  have ha := Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const (n+1)) h') (Computable.const 1)
  have hc := Primrec.nat_mul.to_comp.comp (Computable.const (2^n))
    (hp.comp ha (Computable.const n))
  have hd := Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const n) hc) (Computable.const 1)
  have he := Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const n) h') (Computable.const 1)
  exact Primrec.nat_mul.to_comp.comp (Computable.const n.factorial)
    (hp.comp (Primrec.nat_add.to_comp.comp
      (hp.comp hd (Primrec.nat_mul.to_comp.comp Computable.snd (Computable.const n)))
      (hp.comp he (Computable.const n))) (Computable.const n))

end

section
open Matrix
variable {n : ℕ}

theorem sizeThreeBound (n : ℕ) :
    ∃ B : (Fin n → Fin n → ℤ) → ℕ, Computable B ∧
     (n = 3 → ∀ M : Fin n → Fin n → ℤ,
      ¬ LinearIndependent ℤ (fun i : Fin n => Matrix.of M ^ i.val) →
      (¬ ∃ a : ℤ, Matrix.of M = a • (1 : Matrix _ _ ℤ)) →
      ∀ k : ℕ, 0 < k → (∃ A : Matrix (Fin n) (Fin n) ℤ, A ^ k = Matrix.of M) →
      ∃ A : Matrix (Fin n) (Fin n) ℤ, A ^ k = Matrix.of M ∧ ∀ i j, (A i j).natAbs ≤ B M) := by
  by_cases hn : n = 3
  · subst n
    obtain ⟨B,hb,h⟩ := adaptedLimit
    exact ⟨B,hb,fun _ => h⟩
  · exact ⟨_,Computable.const 0,fun h => (hn h).elim⟩

theorem primeSolver (hn : 0 < n) (l : ℕ) (B : (Fin n → Fin n → ℤ) × ℕ → ℕ) (hb : Computable B)
    (hB : 4 ≤ n → ∀ (M : Fin n → Fin n → ℤ) (p : ℕ), l < p → p.Prime →
      ¬ LinearIndependent ℤ (fun i : Fin n => Matrix.of M ^ i.val) →
      (¬ ∃ a : ℤ, Matrix.of M = a • (1 : Matrix _ _ ℤ)) →
      (∃ A : Matrix (Fin n) (Fin n) ℤ, A ^ p = Matrix.of M) →
      ∃ A : Matrix (Fin n) (Fin n) ℤ, A ^ p = Matrix.of M ∧ ∀ i j, (A i j).natAbs ≤ B (M,p)) :
    ComputablePred (fun x : (Fin n → Fin n → ℤ) × ℕ => l < x.2 ∧ x.2.Prime ∧
      ∃ A : Matrix (Fin n) (Fin n) ℤ, A ^ x.2 = Matrix.of x.1) := by
  obtain ⟨H,hH,hentry⟩ := computable_height n
  obtain ⟨G,hG,hg⟩ := sizeThreeBound n
  let L (x : (Fin n → Fin n → ℤ) × ℕ) := n.factorial *
      ((n * (2 ^ n * ((n + 1) * H x.1 + 1) ^ n) + 1) ^ (x.2*n) + (n*H x.1+1)^n) ^ n
  have hL : Computable L := limitForInput n hH
  let F (x : (Fin n → Fin n → ℤ) × ℕ) := (H x.1 + 1) + L x + G x.1 + B x
  have hF : Computable F := Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp (hH.comp Computable.fst) (Computable.const 1)) hL)
      (hG.comp Computable.fst)) hb
  have hm : Primrec (fun t : ((Fin n → Fin n → ℤ) × ℕ) × ℕ => t.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hp : Primrec (fun t : ((Fin n → Fin n → ℤ) × ℕ) × ℕ => t.1.2) :=
    Primrec.snd.comp Primrec.fst
  have ht := (Primrec.nat_lt.comp (.const l) hp).and
    ((primeTest.comp hp).and (powerSearch hm Primrec.snd hp))
  apply (composeTest ht (Computable.id.pair hF)).of_eq
  rintro ⟨M,p⟩
  dsimp only [id]
  have hM (i j) : ((Matrix.of M) i j).natAbs ≤ H M := hentry M i j
  constructor
  · exact fun ⟨h,hp,A,hA,_⟩ => ⟨h,hp,A,hA⟩
  rintro ⟨hl,hh,A,hA⟩
  refine ⟨hl,hh,?_⟩
  by_cases hs : ∃ a : ℤ, Matrix.of M = a • (1 : Matrix _ _ ℤ)
  · obtain ⟨a,hs⟩ := hs
    obtain ⟨C,hC,hc⟩ := scalarPrime a hh A (hA.trans hs)
    have h := hM ⟨0,hn⟩ ⟨0,hn⟩
    rw [hs,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,if_pos rfl,mul_one] at h
    exact ⟨C,hC.trans hs.symm,fun i j => (hc i j).trans (by dsimp [F]; omega)⟩
  have hn2 : 2 ≤ n := by
    by_contra ht'
    have h1 : n = 1 := by omega
    subst n
    apply hs
    refine ⟨M 0 0,?_⟩
    ext i j
    rw [Subsingleton.elim i 0,Subsingleton.elim j 0, Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply,if_pos rfl,mul_one,Matrix.of_apply]
  by_cases hi : LinearIndependent ℤ (fun i : Fin n => Matrix.of M ^ i.val)
  · have hlim (i j) : (A i j).natAbs ≤ L (M,p) :=
      rootHeight hn2 A (k:=p) (b:=H M) hh.pos (by rw [hA]; exact hM)
        (by rw [hA]; exact hi) i j
    exact ⟨A,hA,fun i j => (hlim i j).trans (by dsimp [F]; omega)⟩
  have hn3 := smallOrScalar hn (Matrix.of M) hi hs
  by_cases he : n = 3
  · obtain ⟨C,hC,hc⟩ := hg he M hi hs p hh.pos ⟨A,hA⟩
    exact ⟨C,hC,fun i j => (hc i j).trans (by dsimp [F]; omega)⟩
  obtain ⟨C,hC,hc⟩ := hB (by omega) M p hl hh hi hs ⟨A,hA⟩
  exact ⟨C,hC,fun i j => (hc i j).trans (by dsimp [F]; omega)⟩

theorem primeSmall (hn : 0 < n) (hu : n ≤ 3) (l : ℕ) :
    ComputablePred (fun x : (Fin n → Fin n → ℤ) × ℕ => l < x.2 ∧ x.2.Prime ∧
      ∃ A : Matrix (Fin n) (Fin n) ℤ, A ^ x.2 = Matrix.of x.1) :=
  primeSolver hn l _ (Computable.const 0) (by intro h; omega)

end

section
open Matrix
variable {n : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/112032 (UlteriorAI, parent reduction, via LTS Wiki)
private theorem bounded_decision {α : Type} [Primcodable α] {P : α → Prop} {Q : α × ℕ → Prop}
    {b : α → ℕ} (hP : ComputablePred P) (hQ : ComputablePred Q) (hb : Computable b) :
    ComputablePred (fun x => P x ∨ ∃ j < b x, Q (x, j)) := by
  classical
  let step (x : α) (u : ℕ × Bool) := u.2 || decide (Q (x, u.1))
  have hc : Computable₂ step := (Primrec.or.to_comp.comp (Computable.snd.comp Computable.snd)
    (hQ.decide.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))).to₂
  let test (x : α) := Nat.rec (motive := fun _ => Bool) (decide (P x)) (fun j v => step x (j, v))
  have ht : Computable (fun x => test x (b x)) := Computable.nat_rec hb hP.decide hc
  have htest (x : α) (k : ℕ) : test x k = true ↔ P x ∨ ∃ j < k, Q (x, j) := by
    induction k with
    | zero => simp [test]
    | succ k ih =>
      change ((test x k) || decide (Q (x, k))) = true ↔ _
      rw [Bool.or_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro ((hp | ⟨j, hj, hq⟩) | hq)
        · exact Or.inl hp
        · exact Or.inr ⟨j, by omega, hq⟩
        · exact Or.inr ⟨k, by omega, hq⟩
      · rintro (hp | ⟨j, hj, hq⟩)
        · exact Or.inl (Or.inl hp)
        · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
          · exact Or.inl (Or.inr ⟨j, h, hq⟩)
          · exact Or.inr hq
  exact ComputablePred.computable_iff.mpr ⟨_, ht, funext fun x => propext (htest x _).symm⟩

/-- Original power problem in dimensions one, two and three, with the exponent unknown. -/
theorem powerSmall (hn : 0 < n) (hu : n ≤ 3) : ComputablePred (OMA.S_mo_319036.IsPow n) := by
  obtain ⟨K,hK,he⟩ := OMA.R_mo_319036_R1.exists_computable_prime_bound n hn
  have hf : ComputablePred (fun _ : Fin n → Fin n → ℤ => False) :=
    ((Primrec.eq.comp (.const (0:ℕ)) (.const 1)).of_eq fun _ => by simp).computablePred
  have ht := bounded_decision hf (primeSmall hn hu 1)
    (Primrec.nat_add.to_comp.comp hK (Computable.const 1))
  apply ht.of_eq
  intro M
  constructor
  · rintro (h|⟨p,hp,_,hprime,A,hA⟩)
    · contradiction
    exact (he M).mpr ⟨p,Nat.le_of_lt_succ hp,hprime,A,hA⟩
  · intro h
    obtain ⟨p,hp,hprime,A,hA⟩ := (he M).mp h
    exact Or.inr ⟨p,Nat.lt_succ_of_le hp,hprime.one_lt,hprime,A,hA⟩

end

/-- A computable witness-height bound on the singular exceptional inputs. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n →
  ∃ B : (Fin n → Fin n → ℤ) × ℕ → ℕ, Computable B ∧ ∀ (M : Fin n → Fin n → ℤ) (p : ℕ),
    2 < p → p.Prime → (Matrix.of M).det = 0 →
    ¬ LinearIndependent ℤ (fun i : Fin n => Matrix.of M ^ i.val) →
    (¬ ∃ a : ℤ, Matrix.of M = a • (1 : Matrix _ _ ℤ)) →
    (∃ A : Matrix (Fin n) (Fin n) ℤ, A ^ p = Matrix.of M) →
    ∃ A : Matrix (Fin n) (Fin n) ℤ, A ^ p = Matrix.of M ∧ ∀ i j, (A i j).natAbs ≤ B (M,p)

/-- A computable witness-height bound on the nonsingular exceptional inputs. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n →
  ∃ B : (Fin n → Fin n → ℤ) × ℕ → ℕ, Computable B ∧ ∀ (M : Fin n → Fin n → ℤ) (p : ℕ),
    2 < p → p.Prime → (Matrix.of M).det ≠ 0 →
    ¬ LinearIndependent ℤ (fun i : Fin n => Matrix.of M ^ i.val) →
    (¬ ∃ a : ℤ, Matrix.of M = a • (1 : Matrix _ _ ℤ)) →
    (∃ A : Matrix (Fin n) (Fin n) ℤ, A ^ p = Matrix.of M) →
    ∃ A : Matrix (Fin n) (Fin n) ℤ, A ^ p = Matrix.of M ∧ ∀ i j, (A i j).natAbs ≤ B (M,p)

theorem main : H1 → H2 → OMA.R_mo_319036_R1.H2 := by
  intro h₁ h₂ n hn
  by_cases hu : n ≤ 3
  · exact primeSmall hn hu 2
  obtain ⟨B,hB,hb⟩ := h₁ n (by omega)
  obtain ⟨C,hC,hc⟩ := h₂ n (by omega)
  refine primeSolver hn 2 _ (Primrec.nat_add.to_comp.comp hB hC) ?_
  intro _ M p hl hp hi hs he
  by_cases hd : (Matrix.of M).det = 0
  · obtain ⟨A,hA,h⟩ := hb M p hl hp hd hi hs he
    exact ⟨A,hA,fun i j => (h i j).trans (Nat.le_add_right _ _)⟩
  · obtain ⟨A,hA,h⟩ := hc M p hl hp hd hi hs he
    exact ⟨A,hA,fun i j => (h i j).trans (Nat.le_add_left _ _)⟩

end OMA.R_mo_319036_R1_H2_R1
