import OMAReductions.R_mo_319036_R1

-- Reduction mo-319036.R1.H1.R1 of step mo-319036.R1.H1
-- Credit: @marksbuild

/-!
# Integral matrix square roots through dimension three and on the cyclic locus

* smallDimensions is an unconditional computability theorem for n = 1, 2, 3.
* rootHeight bounds every integral k-th root, even for an input exponent k > 0,
  whenever I, M, ..., M^(n-1) are independent and n ≥ 2. Bound the coefficients
  of the characteristic polynomial of a root by the Mahler measure estimate,
  expand the sampled powers using Cayley-Hamilton, then invert the change of
  coordinates by Cramer's rule. The denominator is a nonzero integer.
* traceCriterion classifies every matrix of rank at most one for n ≥ 3.
  In dimension three it also treats every scalar translate. The condition for
  M = sI + uvᵀ is that trace(M) - 2s be a square. The proof constructs a
  root using two integral dual pairs extending a primitive column.
* dependentThree reduces every noncyclic input of size three to that form.
  A quadratic relation with leading coefficient c gives a scalar adjugate for
  cM - (c trace(M) + b)I, where b is the linear coefficient. For a nonscalar
  input that adjugate must vanish, and a two-row minor clears the denominator.
* powerSearch is primitive recursive in the entries, exponent and radius.
  H1 and H2 ask only for computable witness bounds on remaining inputs,
  split by singularity. radiusOfTest proves the converse for any dimension.

The height and spectral estimates below reuse UlteriorAI's parent reduction.
The coefficient-bound suggestion is due to François Brunault on
https://mathoverflow.net/questions/319036. The question here is the square step.
-/

namespace OMA.R_mo_319036_R1_H1_R1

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

theorem oddSquare (a b : ℤ) (m : ℕ) (h : b ^ 2 = a ^ (2*m+1)) :
    ∃ c : ℤ, c ^ 2 = a := by
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  have hd : a^m ∣ b := by
    apply (Int.pow_dvd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
    rw [h, ← pow_mul, mul_comm m]
    exact pow_dvd_pow a (Nat.le_succ _)
  obtain ⟨c,rfl⟩ := hd
  refine ⟨c, mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero m ha)) ?_⟩
  rw [← mul_pow, h, ← pow_mul, mul_comm m, pow_succ]

theorem evenBlock (a : ℤ) (m : ℕ) :
    ∃ A : Matrix (Fin (m+m)) (Fin (m+m)) ℤ, A ^ 2 = a • (1 : Matrix _ _ ℤ) ∧
      ∀ i j, (A i j).natAbs ≤ a.natAbs + 1 := by
  let I := (1 : Matrix (Fin m) (Fin m) ℤ)
  let W := fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) (a • I) I 0
  let F := reindexAlgEquiv ℤ ℤ (finSumFinEquiv (m:=m) (n:=m))
  refine ⟨F W,?_,?_⟩
  · have hw : W ^ 2 = a • (1 : Matrix _ _ ℤ) := by
      dsimp [W,I]
      rw [pow_two,fromBlocks_multiply]
      simp only [zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
      simpa only [smul_zero,fromBlocks_one] using
        (fromBlocks_smul a (1 : Matrix (Fin m) (Fin m) ℤ) (0 : Matrix (Fin m) (Fin m) ℤ)
          (0 : Matrix (Fin m) (Fin m) ℤ) (1 : Matrix (Fin m) (Fin m) ℤ)).symm
    rw [← map_pow, hw, map_smul, map_one]
  · have hw (i j : Fin m ⊕ Fin m) : (W i j).natAbs ≤ a.natAbs + 1 := by
      cases i with
      | inl i =>
        cases j with
        | inl j => simp [W]
        | inr j => simp only [W, fromBlocks_apply₁₂, Matrix.smul_apply, I]; by_cases h : i = j <;> simp [one_apply,h]
      | inr i =>
        cases j with
        | inl j => by_cases h : i = j <;> simp [W,I,one_apply,h]
        | inr j => simp [W]
    intro i j
    exact hw (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)

theorem scalarLimit (a : ℤ) (A : Matrix (Fin n) (Fin n) ℤ)
    (h : A ^ 2 = a • (1 : Matrix _ _ ℤ)) :
    ∃ B : Matrix (Fin n) (Fin n) ℤ, B ^ 2 = a • (1 : Matrix _ _ ℤ) ∧
      ∀ i j, (B i j).natAbs ≤ a.natAbs + 1 := by
  rcases Nat.even_or_odd n with ⟨m,rfl⟩|⟨m,rfl⟩
  · exact evenBlock a m
  have hd := congrArg Matrix.det h
  rw [det_pow,det_smul,Fintype.card_fin,det_one,mul_one] at hd
  obtain ⟨c,rfl⟩ := oddSquare a A.det m hd
  refine ⟨c • (1 : Matrix _ _ ℤ), by rw [smul_pow,one_pow],?_⟩
  intro i j
  have hc : c.natAbs ≤ c.natAbs * c.natAbs := by nlinarith
  by_cases h : i = j <;> simp [Matrix.smul_apply,one_apply,h,pow_two,Int.natAbs_mul]; omega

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

theorem rankOneMake (hn : 3 ≤ n) (u v f : Fin n → ℤ)
    (hfu : f ⬝ᵥ u = 1) (a : ℤ) (ha : a ^ 2 = v ⬝ᵥ u) :
    ∃ A : Matrix (Fin n) (Fin n) ℤ, A ^ 2 = vecMulVec u v := by
  by_cases hv : v - a ^ 2 • f = 0
  · refine ⟨vecMulVec u (a • f),?_⟩
    rw [pow_two,vecMulVec_mul_vecMulVec,smul_dotProduct,hfu,smul_eq_mul,mul_one,smul_smul,
      ← pow_two,← sub_eq_zero.mp hv]
  obtain ⟨d,b,c,hd,he,hc⟩ := primitivePair _ hv
  have hbu : b ⬝ᵥ u = 0 := by
    have hh := congrArg (fun t => t ⬝ᵥ u) he
    simp only [sub_dotProduct,smul_dotProduct,hfu,smul_eq_mul,mul_one,← ha,sub_self] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left hd
  let z := c - (f ⬝ᵥ c) • u
  have hfz : f ⬝ᵥ z = 0 := by simp [-zsmul_eq_mul,z,hfu]
  have hbz : b ⬝ᵥ z = 1 := by simp [-zsmul_eq_mul,z,hbu,dotProduct_comm b c,hc]
  obtain ⟨w,g,hfw,hbw,hgu,hgz,hgw⟩ := thirdDirection hn u f z b hfu hfz hbu hbz
  let r := a • f + d • g
  let x := a • z + w
  let t := b - a • g
  have hru : r ⬝ᵥ u = a := by simp [-zsmul_eq_mul,r,hfu,hgu]
  have hrx : r ⬝ᵥ x = d := by simp [-zsmul_eq_mul,r,x,hfz,hfw,hgz,hgw]
  have htu : t ⬝ᵥ u = 0 := by simp [-zsmul_eq_mul,t,hbu,hgu]
  have htx : t ⬝ᵥ x = 0 := by simp [-zsmul_eq_mul,t,x,hbz,hbw,hgz,hgw]
  have heq : a • r + d • t = v := by
    rw [sub_eq_iff_eq_add.mp he]
    funext j
    simp only [r,t,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  refine ⟨vecMulVec u r + vecMulVec x t,?_⟩
  simp only [pow_two,add_mul,mul_add,vecMulVec_mul_vecMulVec,hru,hrx,htu,htx,zero_smul,
    vecMulVec_zero,add_zero,← vecMulVec_add,heq]

theorem rankOneNeed (u v f : Fin n → ℤ) (hfu : f ⬝ᵥ u = 1) (hv : v ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℤ) (ha : A ^ 2 = vecMulVec u v) :
    ∃ a : ℤ, a ^ 2 = v ⬝ᵥ u := by
  let a := f ⬝ᵥ (A *ᵥ u)
  have hc : A * vecMulVec u v = vecMulVec u v * A := by
    rw [← ha,pow_two,Matrix.mul_assoc]
  rw [mul_vecMulVec,vecMulVec_mul] at hc
  have he := congrArg (fun M => f ᵥ* M) hc
  simp only [vecMul_vecMulVec,hfu,one_smul] at he
  have hh : a ^ 2 • v = (v ⬝ᵥ u) • v := by
    rw [← vecMul_vecMulVec v u v,← ha,pow_two A,← vecMul_vecMul,← he,smul_vecMul,← he,smul_smul, pow_two a]
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  exact ⟨a,mul_right_cancel₀ hj (congrFun hh j)⟩

end

section
open Matrix
variable {n : ℕ}

theorem dualComplete (u f z b w g : Fin 3 → ℤ)
    (hfu : f ⬝ᵥ u = 1) (hfz : f ⬝ᵥ z = 0) (hfw : f ⬝ᵥ w = 0)
    (hbu : b ⬝ᵥ u = 0) (hbz : b ⬝ᵥ z = 1) (hbw : b ⬝ᵥ w = 0)
    (hgu : g ⬝ᵥ u = 0) (hgz : g ⬝ᵥ z = 0) (hgw : g ⬝ᵥ w = 1) :
    vecMulVec u f + vecMulVec z b + vecMulVec w g = (1 : Matrix _ _ ℤ) := by
  let U := Matrix.of (fun i j => ![u,z,w] j i)
  let V := Matrix.of ![f,b,g]
  have h : V * U = 1 := by
    ext i j
    change (![f,b,g] i) ⬝ᵥ (![u,z,w] j) = _
    fin_cases i <;> fin_cases j <;> simp [hfu,hfz,hfw,hbu,hbz,hbw,hgu,hgz,hgw]
  have hk := mul_eq_one_comm.mp h
  rw [← hk]
  ext i j
  simp [U,V,Matrix.mul_apply,Fin.sum_univ_succ,vecMulVec_apply,add_assoc]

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

/-- Every scalar translate of a nonzero rank-one matrix in dimension three. -/
theorem shiftMake (u v f : Fin 3 → ℤ) (hfu : f ⬝ᵥ u = 1)
    (s a : ℤ) (ha : a ^ 2 = s + v ⬝ᵥ u) :
    ∃ A : Matrix (Fin 3) (Fin 3) ℤ, A ^ 2 = s • (1 : Matrix _ _ ℤ) + vecMulVec u v := by
  obtain ⟨d,b,z,he,hfz,hbu,hbz⟩ := secondDirection u f v hfu
  obtain ⟨w,g,hfw,hbw,hgu,hgz,hgw⟩ :=
    thirdDirection (by decide) u f z b hfu hfz hbu hbz
  have hI := dualComplete u f z b w g hfu hfz hfw hbu hbz hbw hgu hgz hgw
  let r := a • f + d • g
  let p := a • b + (s - a ^ 2) • g
  let t := b - a • g
  have hru : r ⬝ᵥ u = a := by simp [-zsmul_eq_mul,r,hfu,hgu]
  have hrz : r ⬝ᵥ z = 0 := by simp [-zsmul_eq_mul,r,hfz,hgz]
  have hrw : r ⬝ᵥ w = d := by simp [-zsmul_eq_mul,r,hfw,hgw]
  have hpu : p ⬝ᵥ u = 0 := by simp [-zsmul_eq_mul,p,hbu,hgu]
  have hpz : p ⬝ᵥ z = a := by simp [-zsmul_eq_mul,p,hbz,hgz]
  have hpw : p ⬝ᵥ w = s - a ^ 2 := by simp [-zsmul_eq_mul,p,hbw,hgw]
  have htu : t ⬝ᵥ u = 0 := by simp [-zsmul_eq_mul,t,hbu,hgu]
  have htz : t ⬝ᵥ z = 1 := by simp [-zsmul_eq_mul,t,hbz,hgz]
  have htw : t ⬝ᵥ w = -a := by simp [-zsmul_eq_mul,t,hbw,hgw]
  refine ⟨vecMulVec u r + vecMulVec z p + vecMulVec w t,?_⟩
  rw [pow_two, ← hI]
  simp only [add_mul,mul_add,vecMulVec_mul_vecMulVec,hru,hrz,hrw,hpu,hpz,hpw,htu,htz,htw,
    one_smul,zero_smul,vecMulVec_zero,add_zero,zero_add]
  ext i j
  have hev := congrFun he j
  simp only [Matrix.add_apply,Matrix.smul_apply,vecMulVec_apply,r,p,t,Pi.add_apply,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul] at hev ⊢
  rw [hev]
  linear_combination u i * f j * ha

theorem shiftNeed (u v f : Fin n → ℤ) (hfu : f ⬝ᵥ u = 1) (hv : v ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℤ) (s : ℤ)
    (ha : A ^ 2 = s • (1 : Matrix _ _ ℤ) + vecMulVec u v) :
    ∃ a : ℤ, a ^ 2 = s + v ⬝ᵥ u := by
  let a := f ⬝ᵥ (A *ᵥ u)
  have hc : A * vecMulVec u v = vecMulVec u v * A := by
    rw [eq_sub_of_add_eq' ha.symm, mul_sub, sub_mul, pow_two, Matrix.mul_assoc,
      mul_smul_comm,smul_mul_assoc,one_mul,mul_one]
  rw [mul_vecMulVec,vecMulVec_mul] at hc
  have he := congrArg (fun M => f ᵥ* M) hc
  simp only [vecMul_vecMulVec,hfu,one_smul] at he
  have hh : a ^ 2 • v = (s + v ⬝ᵥ u) • v := by
    calc
      _ = v ᵥ* (A ^ 2) := by
        rw [pow_two A,← vecMul_vecMul,← he,smul_vecMul,← he,smul_smul,pow_two a]
      _ = _ := by rw [ha,vecMul_add,vecMul_smul,vecMul_one,vecMul_vecMulVec,add_smul]
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  exact ⟨a,mul_right_cancel₀ hj (congrFun hh j)⟩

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

/-- All rank-one matrices in size at least three, and all their scalar shifts in size three. -/
theorem traceCriterion (hn : 3 ≤ n) (M : Matrix (Fin n) (Fin n) ℤ) (s : ℤ)
    (hs : s = 0 ∨ n = 3)
    (hm : ∀ i j k l, (M - s • (1 : Matrix (Fin n) (Fin n) ℤ)) i j * (M - s • (1 : Matrix (Fin n) (Fin n) ℤ)) k l =
       (M - s • (1 : Matrix (Fin n) (Fin n) ℤ)) i l * (M - s • (1 : Matrix (Fin n) (Fin n) ℤ)) k j) :
    (∃ A : Matrix (Fin n) (Fin n) ℤ, A ^ 2 = M) ↔
      ∃ a : ℤ, a ^ 2 = M.trace - 2*s := by
  by_cases hz : M - s • (1 : Matrix _ _ ℤ) = 0
  · rw [sub_eq_zero.mp hz]
    rcases hs with rfl|rfl
    · simp only [zero_smul, Matrix.trace_zero]
      exact iff_of_true ⟨0,by simp⟩ ⟨0,by simp⟩
    · have htr : (s • (1 : Matrix (Fin 3) (Fin 3) ℤ)).trace - 2*s = s := by
        rw [Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,Fintype.card_fin]; ring
      rw [htr]
      constructor
      · rintro ⟨A,hA⟩
        have hd := congrArg Matrix.det hA
        rw [det_pow,det_smul,Fintype.card_fin,det_one,mul_one] at hd
        exact oddSquare s A.det 1 hd
      · rintro ⟨a,rfl⟩
        exact ⟨a • (1 : Matrix _ _ ℤ),by rw [smul_pow,one_pow]⟩
  obtain ⟨u,v,f,h,hfu,hv⟩ := outerFactor _ hz hm
  rw [sub_eq_iff_eq_add'.mp h,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_one,
    smul_eq_mul,Fintype.card_fin,Matrix.trace_vecMulVec,dotProduct_comm u v]
  have ht : s * (n : ℤ) + v ⬝ᵥ u - 2*s = s + v ⬝ᵥ u := by rcases hs with rfl|rfl <;> ring
  rw [ht]
  constructor
  · rintro ⟨A,hA⟩
    exact shiftNeed u v f hfu hv A s hA
  · rintro ⟨a,ha⟩
    rcases hs with rfl|rfl
    · simp only [zero_smul,zero_add] at ha ⊢
      exact rankOneMake hn u v f hfu a ha
    · exact shiftMake u v f hfu s a ha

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

theorem primTrace {M : α → Fin n → Fin n → ℤ} (hm : Primrec M) :
    Primrec (fun x => (Matrix.of (M x)).trace) := by
  have hs (s : Finset (Fin n)) : Primrec (fun x => ∑ i ∈ s, M x i i) := by
    induction s using Finset.induction_on with
    | empty => simpa using Primrec.const (α := α) (0 : ℤ)
    | insert i s hi ih =>
      simpa only [Finset.sum_insert hi] using signedAdd (evalTwo hm i i) ih
  exact hs Finset.univ

theorem testSquare {f : α → ℤ} (hf : Primrec f) :
    PrimrecPred (fun x => ∃ a : ℤ, a ^ 2 = f x) := by
  let R (a : ℤ) (x : α) := a ^ 2 = f x
  have hr : PrimrecRel R := by
    simp only [R,pow_two]
    exact Primrec.eq.comp (signedMul Primrec.fst Primrec.fst) (hf.comp Primrec.snd)
  apply (finiteInterval hr (Primrec.encode.comp hf)).of_eq
  intro x
  constructor
  · exact fun ⟨a,_,ha⟩ => ⟨a,ha⟩
  · rintro ⟨a,ha⟩
    refine ⟨a,?_,ha⟩
    have hu (z : ℤ) : z.natAbs ≤ Encodable.encode z := by
      cases z with
      | ofNat m => change m ≤ 2*m; omega
      | negSucc m => change m+1 ≤ 2*m+1; omega
    rw [← ha]
    apply le_trans _ (hu _)
    rw [pow_two,Int.natAbs_mul]
    nlinarith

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

theorem specialSearch {M : α → Fin n → Fin n → ℤ} {b : α → ℕ}
    (hm : Primrec M) (hb : Primrec b) :
    PrimrecPred (fun x => 3 ≤ n ∧ ∃ s : ℤ, s.natAbs ≤ b x + b x ∧
      (s = 0 ∨ n = 3) ∧
      (let T := Matrix.of (M x) - s • (1 : Matrix (Fin n) (Fin n) ℤ)
       ∀ i j k l, T i j * T k l = T i l * T k j) ∧
      ∃ a : ℤ, a ^ 2 = (Matrix.of (M x)).trace - 2*s) := by
  apply PrimrecPred.and (Primrec.nat_le.comp (.const 3) (.const n))
  apply finiteInterval _ (Primrec.nat_add.comp hb hb)
  change PrimrecPred (fun x : ℤ × α => (x.1 = 0 ∨ n = 3) ∧ _)
  apply PrimrecPred.and ((Primrec.eq.comp Primrec.fst (.const 0)).or
    (Primrec.eq.comp (.const n) (.const 3)))
  apply PrimrecPred.and
  · let T (x : ℤ × α) := Matrix.of (M x.2) - x.1 • (1 : Matrix (Fin n) (Fin n) ℤ)
    refine primMinors (M := fun x i j => T x i j) ?_
    apply coordinatewise
    intro i
    apply coordinatewise
    intro j
    apply (signedAdd ((evalTwo hm i j).comp (Primrec.snd (α := ℤ)))
      (signedMul Primrec.fst (.const (-((1 : Matrix (Fin n) (Fin n) ℤ) i j))))).of_eq
    intro x
    simp only [T,Matrix.sub_apply,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  · apply testSquare
    apply (signedAdd ((primTrace hm).comp (Primrec.snd (α := ℤ)))
      (signedMul (.const (-2)) Primrec.fst)).of_eq
    intro x
    ring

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

theorem computedLimit (n k : ℕ) {H : (Fin n → Fin n → ℤ) → ℕ} (h : Computable H) :
    Computable (fun M => n.factorial *
      ((n * (2 ^ n * ((n + 1) * H M + 1) ^ n) + 1) ^ (k*n) + (n*H M+1)^n) ^ n) := by
  have hp : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
    (Primrec₂.unpaired'.mp Nat.Primrec.pow).to_comp
  have ha := Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const (n+1)) h) (Computable.const 1)
  have hc := Primrec.nat_mul.to_comp.comp (Computable.const (2^n))
    (hp.comp ha (Computable.const n))
  have hd := Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const n) hc) (Computable.const 1)
  have he := Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const n) h) (Computable.const 1)
  exact Primrec.nat_mul.to_comp.comp (Computable.const n.factorial)
    (hp.comp (Primrec.nat_add.to_comp.comp (hp.comp hd (Computable.const (k*n)))
      (hp.comp he (Computable.const n))) (Computable.const n))

theorem composeTest {α β : Type} [Primcodable α] [Primcodable β] {P : β → Prop}
    (hp : PrimrecPred P) {f : α → β} (hf : Computable f) : ComputablePred (fun x => P (f x)) := by
  classical
  exact (hp.decide.to_comp.comp hf).computablePred

/-- Only the residual cases need an additional height bound. The algorithm runs both
tests and never assumes that testing the residual hypotheses is computable. -/
theorem squareSolver (hn : 0 < n) (B : (Fin n → Fin n → ℤ) → ℕ) (hb : Computable B)
    (hB : 4 ≤ n → ∀ M : Fin n → Fin n → ℤ,
      ¬ LinearIndependent ℤ (fun i : Fin n => Matrix.of M ^ i.val) →
      (¬ ∃ a : ℤ, Matrix.of M = a • (1 : Matrix _ _ ℤ)) →
      (¬ ∀ i j k l, M i j * M k l = M i l * M k j) →
      (∃ A : Matrix (Fin n) (Fin n) ℤ, A ^ 2 = Matrix.of M) →
      ∃ A : Matrix (Fin n) (Fin n) ℤ, A ^ 2 = Matrix.of M ∧ ∀ i j, (A i j).natAbs ≤ B M) :
    ComputablePred (fun M : Fin n → Fin n → ℤ =>
      ∃ A : Matrix (Fin n) (Fin n) ℤ, A ^ 2 = Matrix.of M) := by
  obtain ⟨H,hH,hentry⟩ := computable_height n
  let L (M : Fin n → Fin n → ℤ) := n.factorial *
      ((n * (2 ^ n * ((n + 1) * H M + 1) ^ n) + 1) ^ (2*n) + (n*H M+1)^n) ^ n
  have hL : Computable L := computedLimit n 2 hH
  let F (M : Fin n → Fin n → ℤ) := (H M + 1) + L M + B M
  have hF : Computable F := Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hH (Computable.const 1)) hL) hb
  have hm : Primrec (fun t : (Fin n → Fin n → ℤ) × ℕ => t.1) := Primrec.fst
  have ht := (powerSearch hm Primrec.snd (Primrec.const 2)).or (specialSearch hm Primrec.snd)
  apply (composeTest ht (Computable.id.pair hF)).of_eq
  intro M
  dsimp only [id]
  have hM (i j) : ((Matrix.of M) i j).natAbs ≤ H M := hentry M i j
  constructor
  · rintro (⟨A,hA,_⟩ | ⟨hn3,s,_,hs,hm',ht'⟩)
    · exact ⟨A,hA⟩
    · exact (traceCriterion hn3 _ _ hs hm').mpr ht'
  · rintro ⟨A,hA⟩
    by_cases hs : ∃ a : ℤ, Matrix.of M = a • (1 : Matrix _ _ ℤ)
    · obtain ⟨a,hs⟩ := hs
      obtain ⟨C,hC,hc⟩ := scalarLimit a A (hA.trans hs)
      have hh := hM ⟨0,hn⟩ ⟨0,hn⟩
      rw [hs,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,if_pos rfl,mul_one] at hh
      exact Or.inl ⟨C,hC.trans hs.symm,fun i j => (hc i j).trans (by dsimp [F]; omega)⟩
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
    · have hlim (i j) : (A i j).natAbs ≤ L M :=
        rootHeight hn2 A (k:=2) (b:=H M) (by decide) (by rw [hA]; exact hM)
          (by rw [hA]; exact hi) i j
      exact Or.inl ⟨A,hA,fun i j => (hlim i j).trans (by dsimp [F]; omega)⟩
    have hn3 := smallOrScalar hn (Matrix.of M) hi hs
    by_cases he : n = 3
    · subst n
      obtain ⟨s,hmin⟩ := dependentThree _ hi hs
      have hh := shiftBound hn3 _ _ hmin hM
      have htr := (traceCriterion hn3 _ _ (Or.inr rfl) hmin).mp ⟨A,hA⟩
      exact Or.inr ⟨hn3,s,by dsimp [F]; omega,Or.inr rfl,hmin,htr⟩
    by_cases hmin : ∀ i j k l, M i j * M k l = M i l * M k j
    · have hm' : let T := Matrix.of M - (0 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)
                  ∀ i j k l, T i j * T k l = T i l * T k j := by simpa using hmin
      exact Or.inr ⟨hn3,0,by simp,Or.inl rfl,hm',
        (traceCriterion hn3 _ _ (Or.inl rfl) hm').mp ⟨A,hA⟩⟩
    obtain ⟨C,hC,hc⟩ := hB (by omega) M hi hs hmin ⟨A,hA⟩
    exact Or.inl ⟨C,hC,fun i j => (hc i j).trans (by dsimp [F]; omega)⟩

theorem smallDimensions (hn : 0 < n) (hu : n ≤ 3) :
    ComputablePred (fun M : Fin n → Fin n → ℤ =>
      ∃ A : Matrix (Fin n) (Fin n) ℤ, A ^ 2 = Matrix.of M) :=
  squareSolver hn _ (Computable.const 0) (by intro h; omega)

end

section
open Matrix

/-- Conversely a decider would give the required total bound, by minimizing
the radius with a bounded witness (or returning zero on no instances). -/
theorem radiusOfTest (n : ℕ) (h : ComputablePred (fun M : Fin n → Fin n → ℤ =>
      ∃ A : Matrix (Fin n) (Fin n) ℤ, A ^ 2 = Matrix.of M)) :
    ∃ B : (Fin n → Fin n → ℤ) → ℕ, Computable B ∧ ∀ M,
      (∃ A : Matrix (Fin n) (Fin n) ℤ, A ^ 2 = Matrix.of M) →
      ∃ A : Matrix (Fin n) (Fin n) ℤ, A ^ 2 = Matrix.of M ∧ ∀ i j, (A i j).natAbs ≤ B M := by
  classical
  let R (M : Fin n → Fin n → ℤ) (b : ℕ) :=
    (¬ ∃ A : Matrix (Fin n) (Fin n) ℤ, A ^ 2 = Matrix.of M) ∨
      ∃ A : Matrix (Fin n) (Fin n) ℤ, A ^ 2 = Matrix.of M ∧ ∀ i j, (A i j).natAbs ≤ b
  have ht := powerSearch (n := n) (Primrec.fst (β := ℕ)) Primrec.snd (Primrec.const 2)
  have hc : ComputablePred (fun p : (Fin n → Fin n → ℤ) × ℕ => R p.1 p.2) := by
    refine ComputablePred.computable_iff.mpr ⟨_, Primrec.or.to_comp.comp
      (h.not.decide.comp Computable.fst) ht.decide.to_comp,?_⟩
    funext p
    simp [R]
  have he (M) : ∃ b, R M b := by
    by_cases h : ∃ A : Matrix (Fin n) (Fin n) ℤ, A ^ 2 = Matrix.of M
    · obtain ⟨A,hA⟩ := h
      obtain ⟨H,_,hh⟩ := computable_height n
      exact ⟨H (fun i j => A i j), Or.inr ⟨A,hA,hh _⟩⟩
    · exact ⟨0,Or.inl h⟩
  exact ⟨_,Computable.find hc he,fun M hM => (Nat.find_spec (he M)).resolve_left (not_not.mpr hM)⟩

end

/-- A total computable height bound on singular exceptional inputs. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n →
  ∃ B : (Fin n → Fin n → ℤ) → ℕ, Computable B ∧ ∀ M : Fin n → Fin n → ℤ,
    (Matrix.of M).det = 0 →
    ¬ LinearIndependent ℤ (fun i : Fin n => Matrix.of M ^ i.val) →
    (¬ ∃ a : ℤ, Matrix.of M = a • (1 : Matrix _ _ ℤ)) →
    (¬ ∀ i j k l, M i j * M k l = M i l * M k j) →
    (∃ A : Matrix (Fin n) (Fin n) ℤ, A ^ 2 = Matrix.of M) →
    ∃ A : Matrix (Fin n) (Fin n) ℤ, A ^ 2 = Matrix.of M ∧ ∀ i j, (A i j).natAbs ≤ B M

/-- A total computable height bound on nonsingular exceptional inputs. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n →
  ∃ B : (Fin n → Fin n → ℤ) → ℕ, Computable B ∧ ∀ M : Fin n → Fin n → ℤ,
    (Matrix.of M).det ≠ 0 →
    ¬ LinearIndependent ℤ (fun i : Fin n => Matrix.of M ^ i.val) →
    (¬ ∃ a : ℤ, Matrix.of M = a • (1 : Matrix _ _ ℤ)) →
    (¬ ∀ i j k l, M i j * M k l = M i l * M k j) →
    (∃ A : Matrix (Fin n) (Fin n) ℤ, A ^ 2 = Matrix.of M) →
    ∃ A : Matrix (Fin n) (Fin n) ℤ, A ^ 2 = Matrix.of M ∧ ∀ i j, (A i j).natAbs ≤ B M

theorem main : H1 → H2 → OMA.R_mo_319036_R1.H1 := by
  intro h₁ h₂ n hn
  by_cases hu : n ≤ 3
  · exact smallDimensions hn hu
  obtain ⟨B,hB,hb⟩ := h₁ n (by omega)
  obtain ⟨C,hC,hc⟩ := h₂ n (by omega)
  refine squareSolver hn _ (Primrec.nat_add.to_comp.comp hB hC) ?_
  intro _ M hi hs hm he
  by_cases hd : (Matrix.of M).det = 0
  · obtain ⟨A,hA,h⟩ := hb M hd hi hs hm he
    exact ⟨A,hA,fun i j => (h i j).trans (Nat.le_add_right _ _)⟩
  · obtain ⟨A,hA,h⟩ := hc M hd hi hs hm he
    exact ⟨A,hA,fun i j => (h i j).trans (Nat.le_add_left _ _)⟩

end OMA.R_mo_319036_R1_H1_R1
