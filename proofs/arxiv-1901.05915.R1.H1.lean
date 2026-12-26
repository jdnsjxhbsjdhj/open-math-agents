-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_1901_05915_R1

namespace OMA.P_arxiv_1901_05915_R1_H1

open scoped BigOperators
open MvPolynomial OMA.S_arxiv_1901_05915 OMA.R_arxiv_1901_05915_R1

/-! ### Section 1: General multivariate polynomial helpers -/

private lemma eval_smul_of_isHomogeneous {σ : Type*} {p : MvPolynomial σ ℂ} {n : ℕ}
    (hp : p.IsHomogeneous n) (c : ℂ) (z : σ → ℂ) :
    eval (c • z) p = c ^ n * eval z p := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq => simp [hp, hq, mul_add]
  | monomial m r hm =>
    simp only [eval_monomial, Pi.smul_apply, smul_eq_mul, mul_pow]
    have hprod :
        Finsupp.prod m (fun i k => c ^ k * z i ^ k) =
          (Finsupp.prod m fun _ k => c ^ k) * Finsupp.prod m (fun i k => z i ^ k) :=
      Finsupp.prod_mul
    have hcpow : (Finsupp.prod m fun _ k => c ^ k) = c ^ n := by
      rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]
      congr 1
      simpa [Finsupp.weight_apply, Finsupp.sum] using hm
    rw [hprod, hcpow]
    ring

private lemma polynomial_eval_aeval {σ : Type*} (u : σ → Polynomial ℂ) (t : ℂ)
    (p : MvPolynomial σ ℂ) :
    Polynomial.eval t (aeval u p) = eval (fun j => Polynomial.eval t (u j)) p := by
  have h : (Polynomial.aeval t).comp (MvPolynomial.aeval u) =
      MvPolynomial.aeval (fun j => Polynomial.eval t (u j)) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp
  have h' := AlgHom.congr_fun h p
  simpa [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] using h'

private lemma aeval_scale_of_isHomogeneous {p : PlanePolynomial} {n : ℕ}
    (hp : p.IsHomogeneous n) (z : Fin 3 → ℂ) :
    aeval (fun j : Fin 3 => Polynomial.C (z j) * Polynomial.X) p =
      Polynomial.C (eval z p) * Polynomial.X ^ n := by
  apply Polynomial.funext
  intro t
  rw [polynomial_eval_aeval]
  have hvec : (fun j : Fin 3 => Polynomial.eval t (Polynomial.C (z j) * Polynomial.X)) =
      t • z := by
    ext j
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [hvec, eval_smul_of_isHomogeneous hp]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

private lemma eq_zero_of_isHomogeneous_dvd_lt {p q : PlanePolynomial} {m n : ℕ}
    (hp : p.IsHomogeneous m) (hq : q.IsHomogeneous n) (hmn : m < n) (hdvd : q ∣ p) :
    p = 0 := by
  by_contra hp0
  have hex : ∃ z : Fin 3 → ℂ, eval z p ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hp0 (hp.eq_zero_of_forall_eval_eq_zero hall)
  obtain ⟨z, hz⟩ := hex
  obtain ⟨c, hc⟩ := hdvd
  let g : Fin 3 → Polynomial ℂ := fun j => Polynomial.C (z j) * Polynomial.X
  have hpoly := congrArg (aeval g) hc
  rw [map_mul, aeval_scale_of_isHomogeneous hp, aeval_scale_of_isHomogeneous hq] at hpoly
  have hcoeff := congrArg (fun r : Polynomial ℂ => r.coeff m) hpoly
  have hlhs : (Polynomial.C (eval z p) * Polynomial.X ^ m).coeff m = eval z p := by
    simp
  have hrhs :
      (Polynomial.C (eval z q) * Polynomial.X ^ n * aeval g c).coeff m = 0 := by
    have hrw :
        Polynomial.C (eval z q) * Polynomial.X ^ n * aeval g c =
          Polynomial.X ^ n * (Polynomial.C (eval z q) * aeval g c) := by ring
    rw [hrw, Polynomial.coeff_X_pow_mul']
    simp [Nat.not_le.mpr hmn]
  rw [hlhs, hrhs] at hcoeff
  exact hz hcoeff

private lemma prime_of_algEquiv {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (e : A ≃ₐ[ℂ] B) {x : A} (hx : Prime (e x)) :
    Prime x := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    apply hx.ne_zero
    simp [h0]
  · intro hu
    exact hx.not_isUnit (hu.map e.toRingHom)
  · intro a b hab
    have hdvd : e x ∣ e a * e b := by
      rw [← map_mul]
      exact map_dvd e.toRingHom hab
    rcases hx.dvd_or_dvd hdvd with ha | hb
    · left
      simpa using map_dvd e.symm.toRingHom ha
    · right
      simpa using map_dvd e.symm.toRingHom hb

private lemma prime_X_zero : Prime (X (0 : Fin 3) : PlanePolynomial) := by
  apply prime_of_algEquiv (finSuccEquiv ℂ 2)
  rw [finSuccEquiv_X_zero]
  exact Polynomial.prime_X

private lemma prime_X_two : Prime (X (2 : Fin 3) : PlanePolynomial) := by
  apply prime_of_algEquiv (renameEquiv ℂ (Equiv.swap (0 : Fin 3) 2))
  simpa using prime_X_zero

private lemma pderiv_prod {ι : Type*} [DecidableEq ι] (j : Fin 3) (s : Finset ι)
    (g : ι → PlanePolynomial) :
    pderiv j (∏ i ∈ s, g i) = ∑ i ∈ s, pderiv j (g i) * ∏ m ∈ s.erase i, g m := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, pderiv_mul, ih, Finset.mul_sum, Finset.sum_insert ha]
    have herase : (insert a s).erase a = s := Finset.erase_insert ha
    rw [herase]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    have hnot : a ∉ s.erase i := fun h => ha (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert hnot]
    ring

private lemma homogeneousComponent_mul_of_isHomogeneous {c Q : PlanePolynomial} {k m : ℕ}
    (hQ : Q.IsHomogeneous m) (hmk : m ≤ k) :
    homogeneousComponent k (c * Q) = homogeneousComponent (k - m) c * Q := by
  conv_lhs => rw [← sum_homogeneousComponent c]
  rw [Finset.sum_mul, map_sum]
  have hterm :
      ∀ r ∈ Finset.range (c.totalDegree + 1),
        homogeneousComponent k (homogeneousComponent r c * Q) =
          if r = k - m then homogeneousComponent r c * Q else 0 := by
    intro r _
    have hhom : (homogeneousComponent r c * Q).IsHomogeneous (r + m) :=
      (homogeneousComponent_isHomogeneous r c).mul hQ
    rw [homogeneousComponent_of_mem hhom]
    have hiff : k = r + m ↔ r = k - m := by omega
    simp [hiff]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · rw [Finset.mem_range] at hmem
    have hlt : c.totalDegree < k - m := by omega
    rw [homogeneousComponent_eq_zero (k - m) c hlt, zero_mul]

private lemma natDegree_aeval_le_of_isHomogeneous {p : PlanePolynomial} {n : ℕ}
    (hp : p.IsHomogeneous n) (u : Fin 3 → Polynomial ℂ) (hu : ∀ j, (u j).natDegree ≤ 1) :
    (aeval u p).natDegree ≤ n := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq =>
    rw [map_add]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le hp hq)
  | monomial d r hd =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one]
    have hC : r • (1 : Polynomial ℂ) = Polynomial.C r := by simp [Polynomial.smul_eq_C_mul]
    rw [hC]
    refine (Polynomial.natDegree_C_mul_le r _).trans ?_
    rw [Finsupp.prod]
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hsum : ∑ i ∈ d.support, (u i ^ d i).natDegree ≤ ∑ i ∈ d.support, d i := by
      apply Finset.sum_le_sum
      intro i _
      exact (Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left (d i) (hu i))
    have hdeg : ∑ i ∈ d.support, d i = n := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hd
    exact hsum.trans_eq hdeg

private lemma isHomogeneous_fin2_eq_zero_of_eval_one {r : MvPolynomial (Fin 2) ℂ} {n : ℕ}
    (hr : r.IsHomogeneous n) (h1 : ∀ s : ℂ, eval ![s, 1] r = 0) :
    r = 0 := by
  apply hr.eq_zero_of_forall_eval_eq_zero
  intro u
  let h : Polynomial ℂ := aeval ![Polynomial.C (u 0), Polynomial.X] r
  have hX : h * Polynomial.X = 0 := by
    apply Polynomial.funext
    intro t
    by_cases ht : t = 0
    · simp [ht]
    · simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_zero]
      have hev : Polynomial.eval t h = eval ![u 0, t] r := by
        rw [polynomial_eval_aeval]
        refine congrArg (fun v => eval v r) ?_
        ext j
        fin_cases j <;> simp
      have hvec : ![u 0, t] = t • ![u 0 / t, 1] := by
        ext j
        fin_cases j
        · simp [mul_div_cancel₀ _ ht]
        · simp
      rw [hev, hvec, eval_smul_of_isHomogeneous hr, h1 (u 0 / t), mul_zero, zero_mul]
  have hh0 : h = 0 := by
    rcases mul_eq_zero.mp hX with h0 | hX0
    · exact h0
    · exact absurd hX0 Polynomial.X_ne_zero
  have hu : eval u r = Polynomial.eval (u 1) h := by
    rw [polynomial_eval_aeval]
    refine congrArg (fun v => eval v r) ?_
    ext j
    fin_cases j <;> simp
  rw [hu, hh0, Polynomial.eval_zero]

/-! ### Section 2: Vandermonde generic line arrangement -/

private noncomputable def L (d : ℕ) (i : Fin d) : PlanePolynomial :=
  X 0 + C (i.val : ℂ) * X 1 + C ((i.val : ℂ) ^ 2) * X 2

private noncomputable def fPoly (d : ℕ) : PlanePolynomial :=
  ∏ i : Fin d, L d i

private def P (d : ℕ) (i j : Fin d) : Fin 3 → ℂ :=
  ![(i.val : ℂ) * (j.val : ℂ), -((i.val : ℂ) + (j.val : ℂ)), 1]

private noncomputable def QPair (d : ℕ) (i j : Fin d) : PlanePolynomial :=
  ∏ m ∈ (Finset.univ.erase i).erase j, L d m

private abbrev Pairs (d : ℕ) := { p : Fin d × Fin d // p.1 < p.2 }

private lemma L_isHomogeneous (d : ℕ) (i : Fin d) : (L d i).IsHomogeneous 1 :=
  ((isHomogeneous_X ℂ (0 : Fin 3)).add (isHomogeneous_C_mul_X _ _)).add
    (isHomogeneous_C_mul_X _ _)

private lemma L_ne_zero (d : ℕ) (i : Fin d) : L d i ≠ 0 := by
  intro h
  have h1 := congrArg (eval ![1, 0, 0]) h
  simp [L] at h1

private lemma fPoly_isHomogeneous (d : ℕ) : (fPoly d).IsHomogeneous d := by
  have h := IsHomogeneous.prod Finset.univ (fun i : Fin d => L d i) (fun _ => 1)
    (fun i _ => L_isHomogeneous d i)
  simpa [fPoly] using h

private lemma fPoly_ne_zero (d : ℕ) : fPoly d ≠ 0 := by
  unfold fPoly
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact L_ne_zero d i

private lemma fPoly_isLineArrangement (d : ℕ) : IsLineArrangement (fPoly d) d :=
  ⟨L d, fun i => ⟨L_ne_zero d i, L_isHomogeneous d i⟩, rfl⟩

private lemma eval_P_L (d : ℕ) (i j m : Fin d) :
    eval (P d i j) (L d m) = ((m.val : ℂ) - (i.val : ℂ)) * ((m.val : ℂ) - (j.val : ℂ)) := by
  simp [L, P]
  ring

private lemma eval_P_L_eq_zero_iff (d : ℕ) (i j m : Fin d) :
    eval (P d i j) (L d m) = 0 ↔ m = i ∨ m = j := by
  rw [eval_P_L, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  simp [Fin.ext_iff]

private lemma not_L_dvd_L {d : ℕ} {i j : Fin d} (hij : i ≠ j) : ¬ (L d i ∣ L d j) := by
  rintro ⟨c, hc⟩
  have hev := congrArg (eval ![-(i.val : ℂ), 1, 0]) hc
  have hl : eval ![-(i.val : ℂ), 1, 0] (L d i) = 0 := by simp [L]
  have hr : eval ![-(i.val : ℂ), 1, 0] (L d j) = (j.val : ℂ) - (i.val : ℂ) := by
    simp [L]; ring
  rw [map_mul, hl, zero_mul, hr, sub_eq_zero] at hev
  exact hij (Fin.ext (Nat.cast_inj.mp hev.symm))

private noncomputable def shiftFwd (d : ℕ) (i : Fin d) :
    PlanePolynomial →ₐ[ℂ] PlanePolynomial :=
  aeval ![L d i, X 1, X 2]

private noncomputable def shiftInv (d : ℕ) (i : Fin d) :
    PlanePolynomial →ₐ[ℂ] PlanePolynomial :=
  aeval ![X 0 - C (i.val : ℂ) * X 1 - C ((i.val : ℂ) ^ 2) * X 2, X 1, X 2]

private noncomputable def shiftEquiv (d : ℕ) (i : Fin d) :
    PlanePolynomial ≃ₐ[ℂ] PlanePolynomial :=
  AlgEquiv.ofAlgHom (shiftFwd d i) (shiftInv d i)
    (by
      apply MvPolynomial.algHom_ext
      intro j
      fin_cases j
      · change shiftFwd d i (shiftInv d i (X 0)) = X 0
        simp only [shiftFwd, shiftInv, aeval_X, Matrix.cons_val_zero, map_sub, map_mul,
          aeval_C, algebraMap_eq, Matrix.cons_val_one, Matrix.cons_val, L]
        ring
      · simp [shiftFwd, shiftInv]
      · simp [shiftFwd, shiftInv])
    (by
      apply MvPolynomial.algHom_ext
      intro j
      fin_cases j
      · change shiftInv d i (shiftFwd d i (X 0)) = X 0
        simp only [shiftFwd, shiftInv, aeval_X, Matrix.cons_val_zero, map_add, map_mul,
          aeval_C, algebraMap_eq, Matrix.cons_val_one, Matrix.cons_val, L]
        ring
      · simp [shiftFwd, shiftInv]
      · simp [shiftFwd, shiftInv])

private lemma shiftEquiv_X_zero (d : ℕ) (i : Fin d) :
    shiftEquiv d i (X 0) = L d i := by
  change shiftFwd d i (X 0) = L d i
  simp [shiftFwd]

private lemma shiftEquiv_symm_isHomogeneous (d : ℕ) (i : Fin d) {p : PlanePolynomial} {n : ℕ}
    (hp : p.IsHomogeneous n) :
    ((shiftEquiv d i).symm p).IsHomogeneous n := by
  change (shiftInv d i p).IsHomogeneous n
  let v : Fin 3 → PlanePolynomial :=
    ![X 0 - C (i.val : ℂ) * X 1 - C ((i.val : ℂ) ^ 2) * X 2, X 1, X 2]
  have h := hp.aeval (n := 1) v (fun j => by
    fin_cases j
    · change (X (0 : Fin 3) - C (i.val : ℂ) * X 1 - C ((i.val : ℂ) ^ 2) * X 2).IsHomogeneous 1
      exact ((isHomogeneous_X ℂ (0 : Fin 3)).sub (isHomogeneous_C_mul_X _ _)).sub
        (isHomogeneous_C_mul_X _ _)
    · change (X (1 : Fin 3) : PlanePolynomial).IsHomogeneous 1
      exact isHomogeneous_X ℂ (1 : Fin 3)
    · change (X (2 : Fin 3) : PlanePolynomial).IsHomogeneous 1
      exact isHomogeneous_X ℂ (2 : Fin 3))
  simpa only [shiftInv, v, one_mul] using h

private lemma eval_shiftEquiv_symm (d : ℕ) (i : Fin d) (s : ℂ) (p : PlanePolynomial) :
    eval ![0, s, 1] ((shiftEquiv d i).symm p) =
      eval ![-(i.val : ℂ) * s - (i.val : ℂ) ^ 2, s, 1] p := by
  change eval ![0, s, 1] (shiftInv d i p) = _
  have h : (aeval ![0, s, 1]).comp (shiftInv d i) =
      aeval ![-(i.val : ℂ) * s - (i.val : ℂ) ^ 2, s, 1] := by
    apply MvPolynomial.algHom_ext
    intro j
    fin_cases j
    · change ((aeval ![0, s, 1]).comp (shiftInv d i)) (X 0) =
        (aeval ![-(i.val : ℂ) * s - (i.val : ℂ) ^ 2, s, 1]) (X 0)
      simp [shiftInv]
    · simp [shiftInv]
    · simp [shiftInv]
  have h' := AlgHom.congr_fun h p
  simpa [AlgHom.comp_apply, aeval_eq_eval] using h'

private lemma prime_L (d : ℕ) (i : Fin d) : Prime (L d i) := by
  apply prime_of_algEquiv (shiftEquiv d i).symm
  have h : (shiftEquiv d i).symm (L d i) = X 0 := by
    rw [← shiftEquiv_X_zero d i, AlgEquiv.symm_apply_apply]
  rw [h]
  exact prime_X_zero

private lemma not_L_dvd_prod {d : ℕ} {i : Fin d} {s : Finset (Fin d)} (hi : i ∉ s) :
    ¬ (L d i ∣ ∏ m ∈ s, L d m) := by
  intro hdvd
  obtain ⟨m, hm, hdiv⟩ := ((prime_L d i).dvd_finsetProd_iff (L d)).mp hdvd
  have him : i ≠ m := fun h => hi (h ▸ hm)
  exact not_L_dvd_L him hdiv

private lemma squarefree_mul_of_prime {p q : PlanePolynomial}
    (hp : Prime p) (hq : Squarefree q) (hndvd : ¬ (p ∣ q)) :
    Squarefree (p * q) := by
  intro x hx
  by_cases hpx : p ∣ x
  · obtain ⟨y, rfl⟩ := hpx
    obtain ⟨z, hz⟩ := hx
    have hmul : p * q = p * (p * y * y * z) := by linear_combination hz
    have hqeq : q = p * (y * y * z) := by
      have := mul_left_cancel₀ hp.ne_zero hmul
      linear_combination this
    exact absurd ⟨y * y * z, hqeq⟩ hndvd
  · obtain ⟨z, hz⟩ := hx
    have hdiv : p ∣ x * x * z := ⟨q, hz.symm⟩
    have hpz : p ∣ z := by
      rcases hp.dvd_or_dvd hdiv with hxx | hz'
      · rcases hp.dvd_or_dvd hxx with h | h <;> exact absurd h hpx
      · exact hz'
    obtain ⟨w, rfl⟩ := hpz
    have hmul : p * q = p * (x * x * w) := by linear_combination hz
    have hqeq : q = x * x * w := mul_left_cancel₀ hp.ne_zero hmul
    exact hq x ⟨w, hqeq⟩

private lemma squarefree_prod_L (d : ℕ) (s : Finset (Fin d)) :
    Squarefree (∏ i ∈ s, L d i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact squarefree_mul_of_prime (prime_L d a) ih (not_L_dvd_prod ha)

private lemma fPoly_squarefree (d : ℕ) : Squarefree (fPoly d) :=
  squarefree_prod_L d Finset.univ

private lemma prod_L_dvd_of_forall_dvd {d : ℕ} (s : Finset (Fin d)) {g : PlanePolynomial}
    (hg : ∀ i ∈ s, L d i ∣ g) :
    (∏ i ∈ s, L d i) ∣ g := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hPs : (∏ i ∈ s, L d i) ∣ g := ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
    obtain ⟨c, rfl⟩ := hPs
    have ha_dvd : L d a ∣ (∏ i ∈ s, L d i) * c := hg a (Finset.mem_insert_self a s)
    rcases (prime_L d a).dvd_or_dvd ha_dvd with hprod | hc
    · exact absurd hprod (not_L_dvd_prod ha)
    · obtain ⟨w, rfl⟩ := hc
      exact ⟨w, by ring⟩

private lemma fPoly_dvd_of_forall_L_dvd {d : ℕ} {g : PlanePolynomial}
    (hg : ∀ i : Fin d, L d i ∣ g) :
    fPoly d ∣ g :=
  prod_L_dvd_of_forall_dvd Finset.univ fun i _ => hg i

private lemma L_dvd_of_eval_P_eq_zero {d : ℕ} {p : PlanePolynomial} {n : ℕ}
    (hp : p.IsHomogeneous n) (hn : n < d - 1) (i : Fin d)
    (heval : ∀ j : Fin d, j ≠ i → eval (P d i j) p = 0) :
    L d i ∣ p := by
  let u : Fin 3 → Polynomial ℂ :=
    ![Polynomial.C (-(i.val : ℂ)) * Polynomial.X - Polynomial.C ((i.val : ℂ) ^ 2),
      Polynomial.X, 1]
  have hu : ∀ j : Fin 3, (u j).natDegree ≤ 1 := by
    intro j
    fin_cases j
    · dsimp [u]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · dsimp [u]; simp
    · dsimp [u]; simp
  let g : Polynomial ℂ := aeval u p
  have hg_deg : g.natDegree ≤ n := natDegree_aeval_le_of_isHomogeneous hp u hu
  have hg_zero : g = 0 := by
    by_contra hg0
    let S : Finset ℂ := (Finset.univ.erase i).image (fun j : Fin d => -((i.val : ℂ) + (j.val : ℂ)))
    have hcard : S.card = d - 1 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        have h1 : (a.val : ℂ) = (b.val : ℂ) := by linear_combination -hab
        exact Fin.ext (Nat.cast_inj.mp h1)
    have hsub : S.val ⊆ g.roots := by
      intro s hs
      rw [Finset.mem_val, Finset.mem_image] at hs
      obtain ⟨j, hj, rfl⟩ := hs
      rw [Polynomial.mem_roots hg0, Polynomial.IsRoot.def, polynomial_eval_aeval]
      have hvec : (fun t : Fin 3 => Polynomial.eval (-((i.val : ℂ) + (j.val : ℂ))) (u t)) =
          P d i j := by
        ext t
        fin_cases t
        · simp [u, P]; ring
        · simp [u, P]
        · simp [u, P]
      rw [hvec]
      exact heval j (Finset.ne_of_mem_erase hj)
    have hle : S.card ≤ g.roots.card :=
      Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr hsub)
    have hdeg_le := Polynomial.card_roots' g
    omega
  let q : PlanePolynomial := (shiftEquiv d i).symm p
  have hq : q.IsHomogeneous n := shiftEquiv_symm_isHomogeneous d i hp
  let r : MvPolynomial (Fin 2) ℂ := (finSuccEquiv ℂ 2 q).coeff 0
  have hr_hom : r.IsHomogeneous n :=
    hq.finSuccEquiv_coeff_isHomogeneous 0 n (zero_add n)
  have hr_eval : ∀ s : ℂ, eval ![s, 1] r = 0 := by
    intro s
    have h1 : eval (Fin.cons 0 ![s, 1]) q = eval ![s, 1] r := by
      rw [eval_eq_eval_mv_eval', ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
    have hcons : (Fin.cons 0 ![s, 1] : Fin 3 → ℂ) = ![0, s, 1] := by
      ext t
      fin_cases t <;> rfl
    rw [← h1, hcons, eval_shiftEquiv_symm]
    have h2 : eval ![-(i.val : ℂ) * s - (i.val : ℂ) ^ 2, s, 1] p = Polynomial.eval s g := by
      rw [polynomial_eval_aeval]
      refine congrArg (fun v => eval v p) ?_
      ext t
      fin_cases t <;> simp [u]
    rw [h2, hg_zero, Polynomial.eval_zero]
  have hr0 : r = 0 := isHomogeneous_fin2_eq_zero_of_eval_one hr_hom hr_eval
  have hXdvd : Polynomial.X ∣ finSuccEquiv ℂ 2 q := Polynomial.X_dvd_iff.mpr hr0
  have hX0dvd : X (0 : Fin 3) ∣ q := by
    have := map_dvd (finSuccEquiv ℂ 2).symm.toRingHom hXdvd
    have hX0 : (finSuccEquiv ℂ 2).symm Polynomial.X = X (0 : Fin 3) := by
      rw [← finSuccEquiv_X_zero, AlgEquiv.symm_apply_apply]
    simpa [hX0] using this
  have hLdvd := map_dvd (shiftEquiv d i).toRingHom hX0dvd
  simpa [q, shiftEquiv_X_zero] using hLdvd

private lemma pderiv_L (d : ℕ) (i : Fin d) (j : Fin 3) :
    pderiv j (L d i) = C ((i.val : ℂ) ^ (j : ℕ)) := by
  fin_cases j
  · simp [L]
  · simp [L]
  · simp [L]

private lemma pderiv_fPoly (d : ℕ) (j : Fin 3) :
    pderiv j (fPoly d) =
      ∑ i : Fin d, C ((i.val : ℂ) ^ (j : ℕ)) * ∏ m ∈ Finset.univ.erase i, L d m := by
  unfold fPoly
  rw [pderiv_prod]
  apply Finset.sum_congr rfl
  intro i _
  rw [pderiv_L]

private lemma sum_mul_pderiv_fPoly (d : ℕ) (a : Fin 3 → PlanePolynomial) :
    ∑ j : Fin 3, a j * pderiv j (fPoly d) =
      ∑ i : Fin d,
        (a 0 + C (i.val : ℂ) * a 1 + C ((i.val : ℂ) ^ 2) * a 2) *
          ∏ m ∈ Finset.univ.erase i, L d m := by
  simp_rw [pderiv_fPoly, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, pow_zero, map_one, one_mul, Fin.val_one, pow_one, Fin.val_two]
  ring

/-! ### Section 3: Exact minimal syzygy degree `d - 2` -/

private lemma hasSyzygy_fPoly (d : ℕ) (hd : 4 ≤ d) :
    HasSyzygy (fPoly d) (d - 2) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    simp [i₀, i₁] at this
  let U : Finset (Fin d) := (Finset.univ.erase i₀).erase i₁
  have hU_card : U.card = d - 2 := by
    have hmem : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, Fintype.card_fin]
    omega
  let Q : PlanePolynomial := ∏ m ∈ U, L d m
  let S : PlanePolynomial :=
    ∑ i ∈ U, C (eval (P d i₀ i₁) (L d i)) * ∏ m ∈ U.erase i, L d m
  let a : Fin 3 → PlanePolynomial :=
    fun j => C (P d i₀ i₁ j) * Q - C ((d : ℂ)⁻¹) * S * X j
  refine ⟨a, ?_, ?_, ?_⟩
  · intro ha0
    have ha1 : a 1 = 0 := congrFun ha0 1
    have hev := congrArg (eval (P d i₀ i₁)) ha1
    have hQ_ne : eval (P d i₀ i₁) Q ≠ 0 := by
      rw [map_prod, Finset.prod_ne_zero_iff]
      intro m hm
      have hm1 : m ≠ i₁ := Finset.ne_of_mem_erase hm
      have hm0 : m ≠ i₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
      rw [ne_eq, eval_P_L_eq_zero_iff]
      push Not
      exact ⟨hm0, hm1⟩
    have hS_ev : eval (P d i₀ i₁) S = ((d - 2 : ℕ) : ℂ) * eval (P d i₀ i₁) Q := by
      simp only [S, map_sum, map_mul, eval_C, map_prod]
      have hterm : ∀ i ∈ U,
          eval (P d i₀ i₁) (L d i) * ∏ m ∈ U.erase i, eval (P d i₀ i₁) (L d m) =
            eval (P d i₀ i₁) Q := by
        intro i hi
        rw [Finset.mul_prod_erase U (fun m => eval (P d i₀ i₁) (L d m)) hi, ← map_prod]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hU_card]
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast : ((d - 2 : ℕ) : ℂ) = (d : ℂ) - 2 := by
      rw [Nat.cast_sub (by omega)]
      simp
    simp only [a, map_sub, map_mul, eval_C, eval_X, map_zero] at hev
    have hP1 : P d i₀ i₁ 1 = -1 := by simp [P, i₀, i₁]
    rw [hP1, hS_ev, hcast] at hev
    have hcalc :
        (-1 : ℂ) * eval (P d i₀ i₁) Q - (d : ℂ)⁻¹ * (((d : ℂ) - 2) * eval (P d i₀ i₁) Q) * (-1) =
          (-2 * (d : ℂ)⁻¹) * eval (P d i₀ i₁) Q := by
      field_simp [hd_ne]
      ring
    rw [hcalc] at hev
    rcases mul_eq_zero.mp hev with hc | hq
    · have h2d : (-2 : ℂ) * (d : ℂ)⁻¹ ≠ 0 := mul_ne_zero (by norm_num) (inv_ne_zero hd_ne)
      exact h2d hc
    · exact hQ_ne hq
  · intro j
    have hQ_hom : Q.IsHomogeneous (d - 2) := by
      have h := IsHomogeneous.prod U (fun m => L d m) (fun _ => 1)
        (fun m _ => L_isHomogeneous d m)
      simpa [Q, hU_card] using h
    have hS_hom : S.IsHomogeneous (d - 3) := by
      apply IsHomogeneous.sum
      intro i hi
      apply IsHomogeneous.C_mul
      have hcard_er : (U.erase i).card = d - 3 := by
        rw [Finset.card_erase_of_mem hi, hU_card]
        omega
      have h := IsHomogeneous.prod (U.erase i) (fun m => L d m) (fun _ => 1)
        (fun m _ => L_isHomogeneous d m)
      simpa [hcard_er] using h
    have hterm1 : (C (P d i₀ i₁ j) * Q).IsHomogeneous (d - 2) := hQ_hom.C_mul _
    have hterm2 : (C ((d : ℂ)⁻¹) * S * X j).IsHomogeneous (d - 2) := by
      have h := (hS_hom.C_mul ((d : ℂ)⁻¹)).mul (isHomogeneous_X ℂ j)
      have hdeg : d - 3 + 1 = d - 2 := by omega
      rwa [hdeg] at h
    exact hterm1.sub hterm2
  · have hsum1 :
        ∑ j : Fin 3, (C (P d i₀ i₁ j) * Q) * pderiv j (fPoly d) = fPoly d * S := by
      rw [sum_mul_pderiv_fPoly]
      have hrew :
          ∀ i : Fin d,
            (C (P d i₀ i₁ 0) * Q + C (i.val : ℂ) * (C (P d i₀ i₁ 1) * Q) +
              C ((i.val : ℂ) ^ 2) * (C (P d i₀ i₁ 2) * Q)) =
              C (eval (P d i₀ i₁) (L d i)) * Q := by
        intro i
        have hL : eval (P d i₀ i₁) (L d i) =
            P d i₀ i₁ 0 + (i.val : ℂ) * P d i₀ i₁ 1 + (i.val : ℂ) ^ 2 * P d i₀ i₁ 2 := by
          simp [L]
        rw [hL]
        simp only [map_add, map_mul]
        ring
      simp_rw [hrew]
      have hsub :
          ∑ i : Fin d, C (eval (P d i₀ i₁) (L d i)) * Q * ∏ m ∈ Finset.univ.erase i, L d m =
            ∑ i ∈ U, C (eval (P d i₀ i₁) (L d i)) * Q * ∏ m ∈ Finset.univ.erase i, L d m := by
        symm
        apply Finset.sum_subset (Finset.subset_univ U)
        intro i _ hiU
        have hor : i = i₀ ∨ i = i₁ := by
          by_contra h
          push Not at h
          exact hiU (Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, Finset.mem_univ i⟩⟩)
        have hev0 : eval (P d i₀ i₁) (L d i) = 0 := (eval_P_L_eq_zero_iff d i₀ i₁ i).mpr hor
        simp [hev0]
      rw [hsub, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hQf : Q * ∏ m ∈ Finset.univ.erase i, L d m = fPoly d * ∏ m ∈ U.erase i, L d m := by
        have hQsplit : L d i * ∏ m ∈ U.erase i, L d m = Q := Finset.mul_prod_erase U (L d) hi
        have hfsplit : L d i * ∏ m ∈ Finset.univ.erase i, L d m = fPoly d :=
          Finset.mul_prod_erase Finset.univ (L d) (Finset.mem_univ i)
        rw [← hQsplit, ← hfsplit]
        ring
      calc
        C (eval (P d i₀ i₁) (L d i)) * Q * ∏ m ∈ Finset.univ.erase i, L d m
            = C (eval (P d i₀ i₁) (L d i)) * (Q * ∏ m ∈ Finset.univ.erase i, L d m) := by ring
        _ = C (eval (P d i₀ i₁) (L d i)) * (fPoly d * ∏ m ∈ U.erase i, L d m) := by rw [hQf]
        _ = fPoly d * (C (eval (P d i₀ i₁) (L d i)) * ∏ m ∈ U.erase i, L d m) := by ring
    have heuler : ∑ j : Fin 3, X j * pderiv j (fPoly d) = C (d : ℂ) * fPoly d := by
      have h := (fPoly_isHomogeneous d).sum_X_mul_pderiv
      rw [nsmul_eq_mul, ← map_natCast C d] at h
      exact h
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc
      ∑ j : Fin 3, a j * pderiv j (fPoly d)
          = ∑ j : Fin 3, (C (P d i₀ i₁ j) * Q) * pderiv j (fPoly d) -
              C ((d : ℂ)⁻¹) * S * ∑ j : Fin 3, X j * pderiv j (fPoly d) := by
            simp_rw [a, sub_mul, Finset.sum_sub_distrib, mul_assoc, Finset.mul_sum]
      _ = fPoly d * S - C ((d : ℂ)⁻¹) * S * (C (d : ℂ) * fPoly d) := by rw [hsum1, heuler]
      _ = fPoly d * S - C ((d : ℂ)⁻¹ * (d : ℂ)) * (fPoly d * S) := by
            rw [map_mul]; ring
      _ = 0 := by rw [inv_mul_cancel₀ hd_ne, map_one, one_mul, sub_self]

private lemma not_hasSyzygy_lt (d : ℕ) (hd : 4 ≤ d) {k : ℕ} (hk : k < d - 2) :
    ¬ HasSyzygy (fPoly d) k := by
  rintro ⟨a, ha_ne, ha_hom, hsyz⟩
  have hsum :
      ∑ i : Fin d,
        (a 0 + C (i.val : ℂ) * a 1 + C ((i.val : ℂ) ^ 2) * a 2) *
          ∏ m ∈ Finset.univ.erase i, L d m = 0 := by
    rw [← sum_mul_pderiv_fPoly]
    exact hsyz
  have hLdvd : ∀ i : Fin d,
      L d i ∣ a 0 + C (i.val : ℂ) * a 1 + C ((i.val : ℂ) ^ 2) * a 2 := by
    intro i
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun r : Fin d =>
        (a 0 + C (r.val : ℂ) * a 1 + C ((r.val : ℂ) ^ 2) * a 2) *
          ∏ m ∈ Finset.univ.erase r, L d m)
      (Finset.mem_univ i)
    rw [hsum] at hsplit
    have hdiv_sum :
        L d i ∣
          ∑ r ∈ Finset.univ.erase i,
            (a 0 + C (r.val : ℂ) * a 1 + C ((r.val : ℂ) ^ 2) * a 2) *
              ∏ m ∈ Finset.univ.erase r, L d m := by
      apply Finset.dvd_sum
      intro r hr
      have hir : i ∈ Finset.univ.erase r :=
        Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hr).symm, Finset.mem_univ i⟩
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hir) _
    have hdiv_prod :
        L d i ∣
          (a 0 + C (i.val : ℂ) * a 1 + C ((i.val : ℂ) ^ 2) * a 2) *
            ∏ m ∈ Finset.univ.erase i, L d m := by
      have heq :
          (a 0 + C (i.val : ℂ) * a 1 + C ((i.val : ℂ) ^ 2) * a 2) *
            ∏ m ∈ Finset.univ.erase i, L d m =
          -(∑ r ∈ Finset.univ.erase i,
            (a 0 + C (r.val : ℂ) * a 1 + C ((r.val : ℂ) ^ 2) * a 2) *
              ∏ m ∈ Finset.univ.erase r, L d m) :=
        eq_neg_of_add_eq_zero_left hsplit
      rw [heq]
      exact dvd_neg.mpr hdiv_sum
    rcases (prime_L d i).dvd_or_dvd hdiv_prod with h1 | h2
    · exact h1
    · exact absurd h2 (not_L_dvd_prod (Finset.notMem_erase i Finset.univ))
  let b : Fin 3 → PlanePolynomial :=
    ![a 1 * X 2 - a 2 * X 1, a 2 * X 0 - a 0 * X 2, a 0 * X 1 - a 1 * X 0]
  have hb_hom : ∀ m : Fin 3, (b m).IsHomogeneous (k + 1) := by
    intro m
    fin_cases m <;>
      exact ((ha_hom _).mul (isHomogeneous_X ℂ _)).sub ((ha_hom _).mul (isHomogeneous_X ℂ _))
  have hb_eval : ∀ (m : Fin 3) (i j : Fin d), j ≠ i → eval (P d i j) (b m) = 0 := by
    intro m i j hji
    obtain ⟨ci, hci⟩ := hLdvd i
    obtain ⟨cj, hcj⟩ := hLdvd j
    have heqi :
        eval (P d i j) (a 0) + (i.val : ℂ) * eval (P d i j) (a 1) +
          (i.val : ℂ) ^ 2 * eval (P d i j) (a 2) = 0 := by
      have h := congrArg (eval (P d i j)) hci
      have hLi : eval (P d i j) (L d i) = 0 := (eval_P_L_eq_zero_iff d i j i).mpr (Or.inl rfl)
      simpa [hLi] using h
    have heqj :
        eval (P d i j) (a 0) + (j.val : ℂ) * eval (P d i j) (a 1) +
          (j.val : ℂ) ^ 2 * eval (P d i j) (a 2) = 0 := by
      have h := congrArg (eval (P d i j)) hcj
      have hLj : eval (P d i j) (L d j) = 0 := (eval_P_L_eq_zero_iff d i j j).mpr (Or.inr rfl)
      simpa [hLj] using h
    have hdiff_ne : (j.val : ℂ) - (i.val : ℂ) ≠ 0 := by
      intro h0
      exact hji (Fin.ext (Nat.cast_inj.mp (sub_eq_zero.mp h0)))
    have hdiff :
        ((j.val : ℂ) - (i.val : ℂ)) *
          (eval (P d i j) (a 1) + ((i.val : ℂ) + (j.val : ℂ)) * eval (P d i j) (a 2)) = 0 := by
      linear_combination heqj - heqi
    have ha1_eq :
        eval (P d i j) (a 1) = -((i.val : ℂ) + (j.val : ℂ)) * eval (P d i j) (a 2) := by
      have h0 := (mul_eq_zero.mp hdiff).resolve_left hdiff_ne
      linear_combination h0
    have ha0_eq :
        eval (P d i j) (a 0) = (i.val : ℂ) * (j.val : ℂ) * eval (P d i j) (a 2) := by
      linear_combination heqi - (i.val : ℂ) * ha1_eq
    fin_cases m
    · change eval (P d i j) (a 1 * X 2 - a 2 * X 1) = 0
      rw [map_sub, map_mul, map_mul, eval_X, eval_X, ha1_eq]
      simp only [P, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
      ring
    · change eval (P d i j) (a 2 * X 0 - a 0 * X 2) = 0
      rw [map_sub, map_mul, map_mul, eval_X, eval_X, ha0_eq]
      simp only [P, Matrix.cons_val_zero, Matrix.cons_val]
      ring
    · change eval (P d i j) (a 0 * X 1 - a 1 * X 0) = 0
      rw [map_sub, map_mul, map_mul, eval_X, eval_X, ha0_eq, ha1_eq]
      simp only [P, Matrix.cons_val_one, Matrix.cons_val_zero]
      ring
  have hb_zero : ∀ m : Fin 3, b m = 0 := by
    intro m
    have hfdvd : fPoly d ∣ b m :=
      fPoly_dvd_of_forall_L_dvd fun i =>
        L_dvd_of_eval_P_eq_zero (hb_hom m) (by omega) i (fun j hji => hb_eval m i j hji)
    exact eq_zero_of_isHomogeneous_dvd_lt (hb_hom m) (fPoly_isHomogeneous d) (by omega) hfdvd
  have h01 : a 1 * X 2 = a 2 * X 1 := sub_eq_zero.mp (hb_zero 0)
  have h02 : a 2 * X 0 = a 0 * X 2 := sub_eq_zero.mp (hb_zero 1)
  have hX2_ndvd_X0 : ¬ (X (2 : Fin 3) ∣ (X (0 : Fin 3) : PlanePolynomial)) := by
    rintro ⟨c, hc⟩
    have h := congrArg (eval ![1, 0, 0]) hc
    simp at h
  have hX2_dvd_a2 : X (2 : Fin 3) ∣ a 2 := by
    have hdvd : X (2 : Fin 3) ∣ a 2 * X 0 := ⟨a 0, by linear_combination h02⟩
    exact (prime_X_two.dvd_or_dvd hdvd).resolve_right hX2_ndvd_X0
  obtain ⟨c, hc2⟩ := hX2_dvd_a2
  have hX2_ne : (X (2 : Fin 3) : PlanePolynomial) ≠ 0 := prime_X_two.ne_zero
  have hc0 : a 0 = c * X 0 := by
    apply mul_right_cancel₀ hX2_ne
    calc
      a 0 * X 2 = a 2 * X 0 := h02.symm
      _ = (X 2 * c) * X 0 := by rw [hc2]
      _ = (c * X 0) * X 2 := by ring
  have hc1 : a 1 = c * X 1 := by
    apply mul_right_cancel₀ hX2_ne
    calc
      a 1 * X 2 = a 2 * X 1 := h01
      _ = (X 2 * c) * X 1 := by rw [hc2]
      _ = (c * X 1) * X 2 := by ring
  have hc_all : ∀ j : Fin 3, a j = c * X j := by
    intro j
    fin_cases j
    · exact hc0
    · exact hc1
    · change a 2 = c * X 2
      rw [hc2, mul_comm]
  have heuler : ∑ j : Fin 3, X j * pderiv j (fPoly d) = C (d : ℂ) * fPoly d := by
    have h := (fPoly_isHomogeneous d).sum_X_mul_pderiv
    rw [nsmul_eq_mul, ← map_natCast C d] at h
    exact h
  have hcf : c * (C (d : ℂ) * fPoly d) = 0 := by
    rw [← heuler, Finset.mul_sum]
    simpa [hc_all, mul_assoc] using hsyz
  have hCd_ne : (C (d : ℂ) : PlanePolynomial) ≠ 0 := by
    intro h0
    have := congrArg (eval 0) h0
    simp [Nat.cast_ne_zero.mpr (by omega : d ≠ 0)] at this
  have hc_zero : c = 0 := by
    rcases mul_eq_zero.mp hcf with hc0' | hcdf
    · exact hc0'
    · rcases mul_eq_zero.mp hcdf with hCd | hf
      · exact absurd hCd hCd_ne
      · exact absurd hf (fPoly_ne_zero d)
  apply ha_ne
  ext j
  simp [hc_all j, hc_zero]

private lemma isLeast_hasSyzygy_fPoly (d : ℕ) (hd : 4 ≤ d) :
    IsLeast {k : ℕ | HasSyzygy (fPoly d) k} (d - 2) := by
  refine ⟨hasSyzygy_fPoly d hd, ?_⟩
  intro k hk
  by_contra hlt
  exact not_hasSyzygy_lt d hd (Nat.lt_of_not_ge hlt) hk

/-! ### Section 4: Eventual Hilbert function and Tjurina bound -/

private lemma tjurinaBound_sub_two (d : ℕ) (hd : 4 ≤ d) :
    tjurinaBound d (d - 2) = (d.choose 2 : ℤ) := by
  unfold tjurinaBound
  have harg : 2 * (d - 2) + 2 - d = d - 2 := by omega
  rw [harg]
  have htwo1 : 2 * (d.choose 2) = d * (d - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self d).two_dvd
  have htwo2 : 2 * ((d - 2).choose 2) = (d - 2) * (d - 3) := by
    rw [Nat.choose_two_right]
    have hsub : d - 2 - 1 = d - 3 := by omega
    rw [hsub]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (d - 2)).two_dvd
  have hz1 : (2 : ℤ) * (d.choose 2 : ℤ) = (d : ℤ) * ((d : ℤ) - 1) := by
    have := congrArg (Nat.cast (R := ℤ)) htwo1
    push_cast [Nat.cast_sub (by omega : 1 ≤ d)] at this
    exact this
  have hz2 : (2 : ℤ) * ((d - 2).choose 2 : ℤ) = ((d : ℤ) - 2) * ((d : ℤ) - 3) := by
    have := congrArg (Nat.cast (R := ℤ)) htwo2
    push_cast [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_sub (by omega : 3 ≤ d)] at this
    exact this
  have hcast : ((d - 2 : ℕ) : ℤ) = (d : ℤ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    simp
  rw [hcast]
  linarith

private lemma card_pairs (d : ℕ) : Fintype.card (Pairs d) = d.choose 2 := by
  have h1 : Fintype.card (Pairs d) = (Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2)).card :=
    Fintype.card_subtype _
  rw [h1]
  have h2 :
      (Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2)).card =
        ∑ j : Fin d, (Finset.univ.filter (fun i : Fin d => i < j)).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [show (Finset.univ : Finset (Fin d × Fin d)) = Finset.univ ×ˢ Finset.univ from rfl]
    rw [Finset.sum_product_right]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [h2]
  have h3 : ∀ j : Fin d, (Finset.univ.filter (fun i : Fin d => i < j)).card = j.val := by
    intro j
    have heq :
        (Finset.univ.filter (fun i : Fin d => i < j)).image Fin.val = Finset.range j.val := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨i, hij, rfl⟩
        exact hij
      · intro hk
        exact ⟨⟨k, lt_trans hk j.isLt⟩, hk, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]
  simp_rw [h3]
  have hrange : ∑ j : Fin d, j.val = ∑ k ∈ Finset.range d, k := Fin.sum_univ_eq_sum_range id d
  rw [hrange, Finset.sum_range_id, Nat.choose_two_right]

private lemma QPair_isHomogeneous {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    (QPair d i j).IsHomogeneous (d - 2) := by
  have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hcard : ((Finset.univ.erase i).erase j).card = d - 2 := by
    rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega
  have h := IsHomogeneous.prod ((Finset.univ.erase i).erase j) (fun m => L d m) (fun _ => 1)
    (fun m _ => L_isHomogeneous d m)
  simpa [QPair, hcard] using h

private lemma eval_P_QPair_ne_zero {d : ℕ} {i j : Fin d} :
    eval (P d i j) (QPair d i j) ≠ 0 := by
  unfold QPair
  rw [map_prod, Finset.prod_ne_zero_iff]
  intro m hm
  have hmj : m ≠ j := Finset.ne_of_mem_erase hm
  have hmi : m ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
  rw [ne_eq, eval_P_L_eq_zero_iff]
  push Not
  exact ⟨hmi, hmj⟩

private lemma eval_P_QPair_eq_zero_of_ne {d : ℕ} {p q : Pairs d} (hpq : q ≠ p) :
    eval (P d q.1.1 q.1.2) (QPair d p.1.1 p.1.2) = 0 := by
  unfold QPair
  rw [map_prod, Finset.prod_eq_zero_iff]
  have hnot : ¬ ((q.1.1 = p.1.1 ∨ q.1.1 = p.1.2) ∧ (q.1.2 = p.1.1 ∨ q.1.2 = p.1.2)) := by
    rintro ⟨h1, h2⟩
    apply hpq
    apply Subtype.ext
    apply Prod.ext
    · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) (ne_of_lt q.2)
      · exact h1
      · have : p.1.2 < p.1.1 := h1 ▸ h2 ▸ q.2
        exact absurd this (not_lt.mpr (le_of_lt p.2))
      · exact absurd (h1.trans h2.symm) (ne_of_lt q.2)
    · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) (ne_of_lt q.2)
      · exact h2
      · have : p.1.2 < p.1.1 := h1 ▸ h2 ▸ q.2
        exact absurd this (not_lt.mpr (le_of_lt p.2))
      · exact absurd (h1.trans h2.symm) (ne_of_lt q.2)
  rw [not_and_or] at hnot
  rcases hnot with h1 | h2
  · push Not at h1
    refine ⟨q.1.1, Finset.mem_erase.mpr ⟨h1.2, Finset.mem_erase.mpr ⟨h1.1, Finset.mem_univ _⟩⟩, ?_⟩
    exact (eval_P_L_eq_zero_iff d q.1.1 q.1.2 q.1.1).mpr (Or.inl rfl)
  · push Not at h2
    refine ⟨q.1.2, Finset.mem_erase.mpr ⟨h2.2, Finset.mem_erase.mpr ⟨h2.1, Finset.mem_univ _⟩⟩, ?_⟩
    exact (eval_P_L_eq_zero_iff d q.1.1 q.1.2 q.1.2).mpr (Or.inr rfl)

private lemma fPoly_mem_jacobianIdeal (d : ℕ) (hd : 4 ≤ d) :
    fPoly d ∈ jacobianIdeal (fPoly d) := by
  have heuler : ∑ j : Fin 3, X j * pderiv j (fPoly d) = C (d : ℂ) * fPoly d := by
    have h := (fPoly_isHomogeneous d).sum_X_mul_pderiv
    rw [nsmul_eq_mul, ← map_natCast C d] at h
    exact h
  have hmem : C (d : ℂ) * fPoly d ∈ jacobianIdeal (fPoly d) := by
    rw [← heuler]
    apply Ideal.sum_mem
    intro j _
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul := Ideal.mul_mem_left (jacobianIdeal (fPoly d)) (C ((d : ℂ)⁻¹)) hmem
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hd_ne, map_one, one_mul] at hmul

private lemma L_mul_QPair_sq_mem_jacobianIdeal {d : ℕ} (hd : 4 ≤ d) {i j : Fin d} (hij : i ≠ j) :
    L d i * QPair d i j ^ 2 ∈ jacobianIdeal (fPoly d) ∧
      L d j * QPair d i j ^ 2 ∈ jacobianIdeal (fPoly d) := by
  let U : Finset (Fin d) := (Finset.univ.erase i).erase j
  have hprod_i : ∏ m ∈ Finset.univ.erase i, L d m = L d j * QPair d i j := by
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    exact (Finset.mul_prod_erase (Finset.univ.erase i) (L d) hj).symm
  have hprod_j : ∏ m ∈ Finset.univ.erase j, L d m = L d i * QPair d i j := by
    have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    have hcomm : (Finset.univ.erase j).erase i = (Finset.univ.erase i).erase j :=
      Finset.erase_right_comm
    rw [← Finset.mul_prod_erase (Finset.univ.erase j) (L d) hi, hcomm]
    rfl
  have hsplit : ∀ k : Fin 3,
      C ((i.val : ℂ) ^ (k : ℕ)) * (L d j * QPair d i j ^ 2) +
        C ((j.val : ℂ) ^ (k : ℕ)) * (L d i * QPair d i j ^ 2) ∈ jacobianIdeal (fPoly d) := by
    intro k
    have hQp : QPair d i j * pderiv k (fPoly d) ∈ jacobianIdeal (fPoly d) :=
      Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
    rw [pderiv_fPoly, Finset.mul_sum] at hQp
    have h1 := Finset.add_sum_erase Finset.univ
      (fun r : Fin d => QPair d i j * (C ((r.val : ℂ) ^ (k : ℕ)) * ∏ m ∈ Finset.univ.erase r, L d m))
      (Finset.mem_univ i)
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have h2 := Finset.add_sum_erase (Finset.univ.erase i)
      (fun r : Fin d => QPair d i j * (C ((r.val : ℂ) ^ (k : ℕ)) * ∏ m ∈ Finset.univ.erase r, L d m))
      hj_mem
    have hU_mem :
        ∑ r ∈ U, QPair d i j * (C ((r.val : ℂ) ^ (k : ℕ)) * ∏ m ∈ Finset.univ.erase r, L d m) ∈
          jacobianIdeal (fPoly d) := by
      apply Ideal.sum_mem
      intro r hr
      have hQf : QPair d i j * ∏ m ∈ Finset.univ.erase r, L d m =
          fPoly d * ∏ m ∈ U.erase r, L d m := by
        have hQsplit : L d r * ∏ m ∈ U.erase r, L d m = QPair d i j :=
          Finset.mul_prod_erase U (L d) hr
        have hfsplit : L d r * ∏ m ∈ Finset.univ.erase r, L d m = fPoly d :=
          Finset.mul_prod_erase Finset.univ (L d) (Finset.mem_univ r)
        rw [← hQsplit, ← hfsplit]
        ring
      have hrw :
          QPair d i j * (C ((r.val : ℂ) ^ (k : ℕ)) * ∏ m ∈ Finset.univ.erase r, L d m) =
            (C ((r.val : ℂ) ^ (k : ℕ)) * ∏ m ∈ U.erase r, L d m) * fPoly d := by
        calc
          QPair d i j * (C ((r.val : ℂ) ^ (k : ℕ)) * ∏ m ∈ Finset.univ.erase r, L d m)
              = C ((r.val : ℂ) ^ (k : ℕ)) * (QPair d i j * ∏ m ∈ Finset.univ.erase r, L d m) := by ring
          _ = C ((r.val : ℂ) ^ (k : ℕ)) * (fPoly d * ∏ m ∈ U.erase r, L d m) := by rw [hQf]
          _ = (C ((r.val : ℂ) ^ (k : ℕ)) * ∏ m ∈ U.erase r, L d m) * fPoly d := by ring
      rw [hrw]
      exact Ideal.mul_mem_left _ _ (fPoly_mem_jacobianIdeal d hd)
    have hsub := Ideal.sub_mem _ hQp hU_mem
    have hdiff :
        ∑ r : Fin d, QPair d i j * (C ((r.val : ℂ) ^ (k : ℕ)) * ∏ m ∈ Finset.univ.erase r, L d m) -
          ∑ r ∈ U, QPair d i j * (C ((r.val : ℂ) ^ (k : ℕ)) * ∏ m ∈ Finset.univ.erase r, L d m) =
        C ((i.val : ℂ) ^ (k : ℕ)) * (L d j * QPair d i j ^ 2) +
          C ((j.val : ℂ) ^ (k : ℕ)) * (L d i * QPair d i j ^ 2) := by
      rw [← h1, ← h2, hprod_i, hprod_j]
      change QPair d i j * (C ((i.val : ℂ) ^ (k : ℕ)) * (L d j * QPair d i j)) +
          (QPair d i j * (C ((j.val : ℂ) ^ (k : ℕ)) * (L d i * QPair d i j)) +
            ∑ r ∈ U, QPair d i j * (C ((r.val : ℂ) ^ (k : ℕ)) * ∏ m ∈ Finset.univ.erase r, L d m)) -
          ∑ r ∈ U, QPair d i j * (C ((r.val : ℂ) ^ (k : ℕ)) * ∏ m ∈ Finset.univ.erase r, L d m) = _
      ring
    rwa [hdiff] at hsub
  have hu : L d j * QPair d i j ^ 2 + L d i * QPair d i j ^ 2 ∈ jacobianIdeal (fPoly d) := by
    simpa using hsplit 0
  have hv :
      C (i.val : ℂ) * (L d j * QPair d i j ^ 2) + C (j.val : ℂ) * (L d i * QPair d i j ^ 2) ∈
        jacobianIdeal (fPoly d) := by
    simpa using hsplit 1
  have hne : (j.val : ℂ) - (i.val : ℂ) ≠ 0 := by
    intro h0
    exact hij (Fin.ext (Nat.cast_inj.mp (sub_eq_zero.mp h0)).symm)
  constructor
  · have h1 := Ideal.sub_mem _ hv (Ideal.mul_mem_left _ (C (i.val : ℂ)) hu)
    have h2 :
        C (i.val : ℂ) * (L d j * QPair d i j ^ 2) + C (j.val : ℂ) * (L d i * QPair d i j ^ 2) -
          C (i.val : ℂ) * (L d j * QPair d i j ^ 2 + L d i * QPair d i j ^ 2) =
        C ((j.val : ℂ) - (i.val : ℂ)) * (L d i * QPair d i j ^ 2) := by
      rw [map_sub]; ring
    rw [h2] at h1
    have h3 := Ideal.mul_mem_left _ (C (((j.val : ℂ) - (i.val : ℂ))⁻¹)) h1
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul] at h3
  · have h1 := Ideal.sub_mem _ (Ideal.mul_mem_left _ (C (j.val : ℂ)) hu) hv
    have h2 :
        C (j.val : ℂ) * (L d j * QPair d i j ^ 2 + L d i * QPair d i j ^ 2) -
          (C (i.val : ℂ) * (L d j * QPair d i j ^ 2) + C (j.val : ℂ) * (L d i * QPair d i j ^ 2)) =
        C ((j.val : ℂ) - (i.val : ℂ)) * (L d j * QPair d i j ^ 2) := by
      rw [map_sub]; ring
    rw [h2] at h1
    have h3 := Ideal.mul_mem_left _ (C (((j.val : ℂ) - (i.val : ℂ))⁻¹)) h1
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul] at h3

private lemma zeroLocus_QPair_sq_eq_zero (d : ℕ) (hd : 4 ≤ d) :
    MvPolynomial.zeroLocus ℂ
      (Ideal.span (Set.range (fun p : Pairs d => QPair d p.1.1 p.1.2 ^ 2))) ⊆ {0} := by
  intro z hz
  rw [Set.mem_singleton_iff]
  let Z : Finset (Fin d) := Finset.univ.filter (fun m : Fin d => eval z (L d m) = 0)
  have hZ_ge : 3 ≤ Z.card := by
    by_contra hlt
    have hle : Z.card ≤ 2 := by omega
    have hex_pair : ∃ p : Pairs d, ∀ m ∈ Z, m = p.1.1 ∨ m = p.1.2 := by
      rcases Nat.le_iff_lt_or_eq.mp hle with hlt2 | heq2
      · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt2) with hlt1 | heq1
        · have h0 : Z = ∅ := Finset.card_eq_zero.mp (by omega)
          refine ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by show (0 : ℕ) < 1; omega⟩, fun m hm => ?_⟩
          rw [h0] at hm
          exact absurd hm (Finset.notMem_empty m)
        · obtain ⟨a, hZa⟩ := Finset.card_eq_one.mp heq1
          by_cases ha0 : a.val = 0
          · refine ⟨⟨(a, ⟨1, by omega⟩), by change a.val < 1; omega⟩, fun m hm => ?_⟩
            rw [hZa] at hm
            exact Or.inl (Finset.mem_singleton.mp hm)
          · refine ⟨⟨(⟨0, by omega⟩, a), by change 0 < a.val; omega⟩, fun m hm => ?_⟩
            rw [hZa] at hm
            exact Or.inr (Finset.mem_singleton.mp hm)
      · obtain ⟨a, b, hab, hZab⟩ := Finset.card_eq_two.mp heq2
        rcases lt_or_gt_of_ne hab with hlt_ab | hgt_ab
        · refine ⟨⟨(a, b), hlt_ab⟩, fun m hm => ?_⟩
          rw [hZab] at hm
          simpa using hm
        · refine ⟨⟨(b, a), hgt_ab⟩, fun m hm => ?_⟩
          rw [hZab] at hm
          simpa [or_comm] using hm
    obtain ⟨p, hpZ⟩ := hex_pair
    have hQ0 : aeval z (QPair d p.1.1 p.1.2 ^ 2) = 0 :=
      hz _ (Ideal.subset_span ⟨p, rfl⟩)
    rw [aeval_eq_eval, map_pow, sq_eq_zero_iff] at hQ0
    unfold QPair at hQ0
    rw [map_prod, Finset.prod_eq_zero_iff] at hQ0
    obtain ⟨m, hm, hm0⟩ := hQ0
    have hmZ : m ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm0⟩
    rcases hpZ m hmZ with rfl | rfl
    · exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm) rfl
    · exact Finset.ne_of_mem_erase hm rfl
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :
      ∃ a ∈ Z, ∃ b ∈ Z, ∃ c ∈ Z, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    have hne1 : Z.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := hne1
    have hne2 : (Z.erase a).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, hb⟩ := hne2
    have hne3 : ((Z.erase a).erase b).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega
    obtain ⟨c, hc⟩ := hne3
    exact ⟨a, ha, b, Finset.mem_of_mem_erase hb,
      c, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc),
      (Finset.ne_of_mem_erase hb).symm,
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)).symm,
      (Finset.ne_of_mem_erase hc).symm⟩
  have hZa : z 0 + (a.val : ℂ) * z 1 + (a.val : ℂ) ^ 2 * z 2 = 0 := by
    simpa [L] using (Finset.mem_filter.mp ha).2
  have hZb : z 0 + (b.val : ℂ) * z 1 + (b.val : ℂ) ^ 2 * z 2 = 0 := by
    simpa [L] using (Finset.mem_filter.mp hb).2
  have hZc : z 0 + (c.val : ℂ) * z 1 + (c.val : ℂ) ^ 2 * z 2 = 0 := by
    simpa [L] using (Finset.mem_filter.mp hc).2
  have hba_ne : (b.val : ℂ) - (a.val : ℂ) ≠ 0 := fun h =>
    hab (Fin.ext (Nat.cast_inj.mp (sub_eq_zero.mp h)).symm)
  have hca_ne : (c.val : ℂ) - (a.val : ℂ) ≠ 0 := fun h =>
    hac (Fin.ext (Nat.cast_inj.mp (sub_eq_zero.mp h)).symm)
  have hcb_ne : (c.val : ℂ) - (b.val : ℂ) ≠ 0 := fun h =>
    hbc (Fin.ext (Nat.cast_inj.mp (sub_eq_zero.mp h)).symm)
  have h1 : z 1 + ((a.val : ℂ) + (b.val : ℂ)) * z 2 = 0 := by
    have h : ((b.val : ℂ) - (a.val : ℂ)) * (z 1 + ((a.val : ℂ) + (b.val : ℂ)) * z 2) = 0 := by
      linear_combination hZb - hZa
    exact (mul_eq_zero.mp h).resolve_left hba_ne
  have h2 : z 1 + ((a.val : ℂ) + (c.val : ℂ)) * z 2 = 0 := by
    have h : ((c.val : ℂ) - (a.val : ℂ)) * (z 1 + ((a.val : ℂ) + (c.val : ℂ)) * z 2) = 0 := by
      linear_combination hZc - hZa
    exact (mul_eq_zero.mp h).resolve_left hca_ne
  have hz2 : z 2 = 0 := by
    have h : ((c.val : ℂ) - (b.val : ℂ)) * z 2 = 0 := by linear_combination h2 - h1
    exact (mul_eq_zero.mp h).resolve_left hcb_ne
  have hz1 : z 1 = 0 := by linear_combination h1 - ((a.val : ℂ) + (b.val : ℂ)) * hz2
  have hz0 : z 0 = 0 := by linear_combination hZa - (a.val : ℂ) * hz1 - (a.val : ℂ) ^ 2 * hz2
  ext j
  fin_cases j
  · exact hz0
  · exact hz1
  · exact hz2

private lemma exists_pow_X_mem_I_Q (d : ℕ) (hd : 4 ≤ d) :
    ∃ M : ℕ, ∀ j : Fin 3,
      X j ^ M ∈ Ideal.span (Set.range (fun p : Pairs d => QPair d p.1.1 p.1.2 ^ 2)) := by
  let IQ : Ideal PlanePolynomial :=
    Ideal.span (Set.range (fun p : Pairs d => QPair d p.1.1 p.1.2 ^ 2))
  have hrad : ∀ j : Fin 3, ∃ m : ℕ, X j ^ m ∈ IQ := by
    intro j
    have hmem : X j ∈ MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ IQ) := by
      intro z hz
      have hz0 : z = 0 := Set.mem_singleton_iff.mp (zeroLocus_QPair_sq_eq_zero d hd hz)
      simp [hz0]
    rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hmem
    exact hmem
  choose m hm using hrad
  refine ⟨max (m 0) (max (m 1) (m 2)), fun j => ?_⟩
  have hle : m j ≤ max (m 0) (max (m 1) (m 2)) := by
    fin_cases j
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hpow : (X j : PlanePolynomial) ^ max (m 0) (max (m 1) (m 2)) =
      (X j : PlanePolynomial) ^ (max (m 0) (max (m 1) (m 2)) - m j) *
        (X j : PlanePolynomial) ^ m j := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow]
  exact Ideal.mul_mem_left IQ _ (hm j)

private lemma mem_span_L_pair_of_eval_P_eq_zero {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    {h : PlanePolynomial} {n : ℕ} (hh : h.IsHomogeneous n) (heval : eval (P d i j) h = 0) :
    h ∈ Ideal.span ({L d i, L d j} : Set PlanePolynomial) := by
  let α : ℂ := (i.val : ℂ)
  let β : ℂ := (j.val : ℂ)
  have hba : β - α ≠ 0 := fun h0 =>
    hij (Fin.ext (Nat.cast_inj.mp (sub_eq_zero.mp h0)).symm)
  let δ : ℂ := (β - α)⁻¹
  have hδ : (β - α) * δ = 1 := mul_inv_cancel₀ hba
  let vψ : Fin 3 → PlanePolynomial :=
    ![C (δ * β) * X 0 - C (δ * α) * X 1 + C (α * β) * X 2,
      -C δ * X 0 + C δ * X 1 - C (α + β) * X 2, X 2]
  let φ : PlanePolynomial →ₐ[ℂ] PlanePolynomial := aeval ![L d i, L d j, X 2]
  let ψ : PlanePolynomial →ₐ[ℂ] PlanePolynomial := aeval vψ
  have hφψ : φ.comp ψ = AlgHom.id ℂ PlanePolynomial := by
    apply MvPolynomial.algHom_ext
    intro t
    fin_cases t
    · change φ (ψ (X 0)) = X 0
      simp only [φ, ψ, vψ, aeval_X, Matrix.cons_val_zero, map_add, map_sub, map_mul,
        aeval_C, algebraMap_eq, Matrix.cons_val_one, Matrix.cons_val, L]
      have h1 :
          (C (δ * β) : PlanePolynomial) * (X 0 + C α * X 1 + C (α ^ 2) * X 2) -
            (C (δ * α) : PlanePolynomial) * (X 0 + C β * X 1 + C (β ^ 2) * X 2) +
            (C (α * β) : PlanePolynomial) * X 2 =
          (C ((β - α) * δ) : PlanePolynomial) * X 0 +
            (C (α * β - α * β * ((β - α) * δ)) : PlanePolynomial) * X 2 := by
        simp only [map_sub, map_mul, map_pow]
        ring
      have h2 : α * β - α * β * ((β - α) * δ) = 0 := by rw [hδ]; ring
      simpa [α, β, hδ, h2] using h1
    · change φ (ψ (X 1)) = X 1
      simp only [φ, ψ, vψ, aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, map_add, map_sub,
        map_mul, map_neg, aeval_C, algebraMap_eq, Matrix.cons_val, L]
      have h1 :
          -((C δ : PlanePolynomial) * (X 0 + C α * X 1 + C (α ^ 2) * X 2)) +
            (C δ : PlanePolynomial) * (X 0 + C β * X 1 + C (β ^ 2) * X 2) -
            (C (α + β) : PlanePolynomial) * X 2 =
          (C ((β - α) * δ) : PlanePolynomial) * X 1 +
            (C ((α + β) * ((β - α) * δ - 1)) : PlanePolynomial) * X 2 := by
        simp only [map_add, map_sub, map_mul, map_pow, map_one]
        ring
      have h2 : (α + β) * ((β - α) * δ - 1) = 0 := by rw [hδ]; ring
      simpa [α, β, hδ, h2] using h1
    · simp [φ, ψ, vψ]
  let q : PlanePolynomial := ψ h
  have hhq : φ q = h := by
    have := AlgHom.congr_fun hφψ h
    simpa [q, AlgHom.comp_apply] using this
  have hq_hom : q.IsHomogeneous n := by
    have h1 := hh.aeval (n := 1) vψ (fun t => by
      fin_cases t
      · change (C (δ * β) * X (0 : Fin 3) - C (δ * α) * X 1 + C (α * β) * X 2).IsHomogeneous 1
        exact ((isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)).add
          (isHomogeneous_C_mul_X _ _)
      · change (-C δ * X (0 : Fin 3) + C δ * X 1 - C (α + β) * X 2).IsHomogeneous 1
        have hneg : (-C δ * X (0 : Fin 3) : PlanePolynomial) = -(C δ * X (0 : Fin 3)) := by ring
        rw [hneg]
        exact (((isHomogeneous_C_mul_X _ _).neg).add (isHomogeneous_C_mul_X _ _)).sub
          (isHomogeneous_C_mul_X _ _)
      · change (X (2 : Fin 3) : PlanePolynomial).IsHomogeneous 1
        exact isHomogeneous_X ℂ (2 : Fin 3))
    simpa only [q, ψ, one_mul] using h1
  have hq_eval : eval ![0, 0, 1] q = 0 := by
    have hcomp : (aeval ![0, 0, 1]).comp ψ = aeval (P d i j) := by
      apply MvPolynomial.algHom_ext
      intro t
      fin_cases t <;> simp [ψ, vψ, P, α, β]
    have h' := AlgHom.congr_fun hcomp h
    simpa [q, AlgHom.comp_apply, aeval_eq_eval, heval] using h'
  have hcoeff_single : coeff (Finsupp.single 2 n) q = 0 := by
    have hev : eval ![0, 0, 1] q = coeff (Finsupp.single 2 n) q := by
      conv_lhs => rw [← q.support_sum_monomial_coeff]
      rw [map_sum]
      have hterm : ∀ m ∈ q.support,
          eval ![0, 0, 1] (monomial m (coeff m q)) =
            if m = Finsupp.single 2 n then coeff m q else 0 := by
        intro m hm
        have hdeg : m 0 + m 1 + m 2 = n := by
          have hwt := hq_hom (mem_support_iff.mp hm)
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
            Fin.sum_univ_three] at hwt
          simpa [add_assoc] using hwt
        rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow, mul_one]
        by_cases h01 : m 0 = 0 ∧ m 1 = 0
        · have hm2 : m 2 = n := by omega
          have hmeq : m = Finsupp.single 2 n := by
            ext t
            fin_cases t
            · simp [h01.1]
            · simp [h01.2]
            · simp [hm2]
          simp [hmeq]
        · have hmne : m ≠ Finsupp.single 2 n := by
            intro hmeq
            apply h01
            rw [hmeq]
            simp
          rw [if_neg hmne]
          rw [not_and_or] at h01
          rcases h01 with h0 | h1
          · rw [zero_pow h0, zero_mul, mul_zero]
          · rw [zero_pow h1, mul_zero, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      split_ifs with hmem
      · rfl
      · exact (notMem_support_iff.mp hmem).symm
    rw [← hev, hq_eval]
  have hq_mem : q ∈ Ideal.span ({X (0 : Fin 3), X (1 : Fin 3)} : Set PlanePolynomial) := by
    rw [← q.support_sum_monomial_coeff]
    apply Ideal.sum_mem
    intro m hm
    have hdeg : m 0 + m 1 + m 2 = n := by
      have hwt := hq_hom (mem_support_iff.mp hm)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
        Fin.sum_univ_three] at hwt
      simpa [add_assoc] using hwt
    have h01 : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      have hm2 : m 2 = n := by omega
      have hmeq : m = Finsupp.single 2 n := by
        ext t
        fin_cases t
        · simp [hboth.1]
        · simp [hboth.2]
        · simp [hm2]
      rw [hmeq] at hm
      exact mem_support_iff.mp hm hcoeff_single
    rcases h01 with h0 | h1
    · have hfac : monomial m (coeff m q) =
          monomial (m - Finsupp.single 0 1) (coeff m q) * X 0 := by
        rw [X, monomial_mul, mul_one]
        refine congrArg (fun e => monomial e (coeff m q)) ?_
        ext t
        fin_cases t
        · simp; omega
        · simp
        · simp
      rw [hfac]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · have hfac : monomial m (coeff m q) =
          monomial (m - Finsupp.single 1 1) (coeff m q) * X 1 := by
        rw [X, monomial_mul, mul_one]
        refine congrArg (fun e => monomial e (coeff m q)) ?_
        ext t
        fin_cases t
        · simp
        · simp; omega
        · simp
      rw [hfac]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  rw [Ideal.mem_span_pair] at hq_mem ⊢
  obtain ⟨u, v, huv⟩ := hq_mem
  refine ⟨φ u, φ v, ?_⟩
  have hmap := congrArg φ huv
  rw [hhq] at hmap
  simpa [φ] using hmap

private lemma jacobianHilbert_eventually_eq (d : ℕ) (hd : 4 ≤ d) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → jacobianHilbert (fPoly d) k = d.choose 2 := by
  obtain ⟨M, hM⟩ := exists_pow_X_mem_I_Q d hd
  let IQ : Ideal PlanePolynomial :=
    Ideal.span (Set.range (fun p : Pairs d => QPair d p.1.1 p.1.2 ^ 2))
  refine ⟨max (3 * M) (2 * (d - 2)), fun k hk => ?_⟩
  have hkM : 3 * M ≤ k := le_trans (le_max_left _ _) hk
  have hk2d : 2 * (d - 2) ≤ k := le_trans (le_max_right _ _) hk
  have hkd : d - 2 ≤ k := by omega
  let H := homogeneousSubmodule (Fin 3) ℂ k
  let J := Submodule.restrictScalars ℂ (jacobianIdeal (fPoly d))
  let ev : H →ₗ[ℂ] (Pairs d → ℂ) :=
    { toFun := fun g p => eval (P d p.1.1 p.1.2) g.1
      map_add' := fun g₁ g₂ => by ext p; simp
      map_smul' := fun c g => by ext p; simp [smul_eq_C_mul] }
  have hsurj : Function.Surjective ev := by
    intro y
    let lag : Pairs d → PlanePolynomial := fun p =>
      C ((eval (P d p.1.1 p.1.2) (QPair d p.1.1 p.1.2))⁻¹) *
        QPair d p.1.1 p.1.2 * X 2 ^ (k - (d - 2))
    have hlag_hom : ∀ p : Pairs d, (lag p).IsHomogeneous k := by
      intro p
      have h1 := ((QPair_isHomogeneous (ne_of_lt p.2)).C_mul
        ((eval (P d p.1.1 p.1.2) (QPair d p.1.1 p.1.2))⁻¹)).mul
        (isHomogeneous_X_pow (R := ℂ) (2 : Fin 3) (k - (d - 2)))
      rwa [Nat.add_sub_cancel' hkd] at h1
    let g : PlanePolynomial := ∑ p : Pairs d, C (y p) * lag p
    have hg_hom : g.IsHomogeneous k :=
      IsHomogeneous.sum Finset.univ _ k fun p _ => (hlag_hom p).C_mul _
    refine ⟨⟨g, hg_hom⟩, ?_⟩
    ext q
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, g, map_sum, map_mul, eval_C]
    have hterm : ∀ p : Pairs d,
        y p * eval (P d q.1.1 q.1.2) (lag p) = if p = q then y p else 0 := by
      intro p
      have hX2 : eval (P d q.1.1 q.1.2) (X 2 ^ (k - (d - 2))) = 1 := by simp [P]
      simp only [lag, map_mul, eval_C, hX2, mul_one]
      by_cases hpq : p = q
      · subst hpq
        rw [if_pos rfl, inv_mul_cancel₀ eval_P_QPair_ne_zero, mul_one]
      · rw [if_neg hpq, eval_P_QPair_eq_zero_of_ne (Ne.symm hpq), mul_zero, mul_zero]
    rw [Finset.sum_congr rfl fun p _ => hterm p]
    simp
  have hker : J.comap H.subtype = LinearMap.ker ev := by
    apply le_antisymm
    · intro g hg
      rw [LinearMap.mem_ker]
      ext p
      have hmem : g.1 ∈ jacobianIdeal (fPoly d) := hg
      have hsub : jacobianIdeal (fPoly d) ≤ RingHom.ker (eval (P d p.1.1 p.1.2)) := by
        rw [jacobianIdeal, Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker]
        dsimp only
        rw [pderiv_fPoly, map_sum]
        apply Finset.sum_eq_zero
        intro r _
        rw [map_mul, map_prod]
        have hprod0 : ∏ m ∈ Finset.univ.erase r, eval (P d p.1.1 p.1.2) (L d m) = 0 := by
          rw [Finset.prod_eq_zero_iff]
          by_cases hr : r = p.1.1
          · refine ⟨p.1.2, Finset.mem_erase.mpr ⟨hr ▸ (ne_of_lt p.2).symm, Finset.mem_univ _⟩, ?_⟩
            exact (eval_P_L_eq_zero_iff d p.1.1 p.1.2 p.1.2).mpr (Or.inr rfl)
          · refine ⟨p.1.1, Finset.mem_erase.mpr ⟨Ne.symm hr, Finset.mem_univ _⟩, ?_⟩
            exact (eval_P_L_eq_zero_iff d p.1.1 p.1.2 p.1.1).mpr (Or.inl rfl)
        rw [hprod0, mul_zero]
      exact hsub hmem
    · intro g hg
      rw [LinearMap.mem_ker] at hg
      have hg_eval : ∀ p : Pairs d, eval (P d p.1.1 p.1.2) g.1 = 0 := fun p => congrFun hg p
      have hg_hom : g.1.IsHomogeneous k := g.2
      have hg_IQ : g.1 ∈ IQ := by
        rw [← g.1.support_sum_monomial_coeff]
        apply Ideal.sum_mem
        intro s hs
        have hdeg : s 0 + s 1 + s 2 = k := by
          have hwt := hg_hom (mem_support_iff.mp hs)
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
            Fin.sum_univ_three] at hwt
          simpa [add_assoc] using hwt
        have hex_j : ∃ j : Fin 3, M ≤ s j := by
          by_contra hall
          push Not at hall
          have h0 := hall 0
          have h1 := hall 1
          have h2 := hall 2
          omega
        obtain ⟨j, hj⟩ := hex_j
        have hfac : monomial s (coeff s g.1) =
            monomial (s - Finsupp.single j M) (coeff s g.1) * X j ^ M := by
          rw [X_pow_eq_monomial, monomial_mul, mul_one]
          refine congrArg (fun e => monomial e (coeff s g.1)) ?_
          ext t
          by_cases htj : t = j
          · subst htj; simp; omega
          · simp [htj]
        rw [hfac]
        exact Ideal.mul_mem_left IQ _ (hM j)
      rw [Ideal.mem_span_range_iff_exists_fun] at hg_IQ
      obtain ⟨c, hc⟩ := hg_IQ
      let h : Pairs d → PlanePolynomial :=
        fun p => homogeneousComponent (k - 2 * (d - 2)) (c p)
      have hh_hom : ∀ p : Pairs d, (h p).IsHomogeneous (k - 2 * (d - 2)) := fun p =>
        homogeneousComponent_isHomogeneous _ _
      have hg_eq : g.1 = ∑ p : Pairs d, h p * QPair d p.1.1 p.1.2 ^ 2 := by
        have hcomp := congrArg (homogeneousComponent k) hc.symm
        rw [homogeneousComponent_eq_self hg_hom, map_sum] at hcomp
        rw [hcomp]
        apply Finset.sum_congr rfl
        intro p _
        have hQ2_hom : (QPair d p.1.1 p.1.2 ^ 2).IsHomogeneous (2 * (d - 2)) := by
          have := (QPair_isHomogeneous (ne_of_lt p.2)).pow 2
          rwa [mul_comm] at this
        exact homogeneousComponent_mul_of_isHomogeneous hQ2_hom hk2d
      change g.1 ∈ jacobianIdeal (fPoly d)
      rw [hg_eq]
      apply Ideal.sum_mem
      intro q _
      have hhq_eval : eval (P d q.1.1 q.1.2) (h q) = 0 := by
        have hev := congrArg (eval (P d q.1.1 q.1.2)) hg_eq
        rw [hg_eval q, map_sum] at hev
        have hterm : ∀ p : Pairs d,
            eval (P d q.1.1 q.1.2) (h p * QPair d p.1.1 p.1.2 ^ 2) =
              if p = q then
                eval (P d q.1.1 q.1.2) (h q) * eval (P d q.1.1 q.1.2) (QPair d q.1.1 q.1.2) ^ 2
              else 0 := by
          intro p
          rw [map_mul, map_pow]
          by_cases hpq : p = q
          · subst hpq; simp
          · rw [if_neg hpq, eval_P_QPair_eq_zero_of_ne (Ne.symm hpq)]
            simp
        rw [Finset.sum_congr rfl fun p _ => hterm p] at hev
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hev
        exact (mul_eq_zero.mp hev.symm).resolve_right (pow_ne_zero 2 eval_P_QPair_ne_zero)
      have hhq_mem :
          h q ∈ Ideal.span ({L d q.1.1, L d q.1.2} : Set PlanePolynomial) :=
        mem_span_L_pair_of_eval_P_eq_zero (ne_of_lt q.2) (hh_hom q) hhq_eval
      rw [Ideal.mem_span_pair] at hhq_mem
      obtain ⟨u, v, huv⟩ := hhq_mem
      have hLJ := L_mul_QPair_sq_mem_jacobianIdeal hd (ne_of_lt q.2)
      have hrew :
          h q * QPair d q.1.1 q.1.2 ^ 2 =
            u * (L d q.1.1 * QPair d q.1.1 q.1.2 ^ 2) +
              v * (L d q.1.2 * QPair d q.1.1 q.1.2 ^ 2) := by
        rw [← huv]; ring
      rw [hrew]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ u hLJ.1) (Ideal.mul_mem_left _ v hLJ.2)
  unfold jacobianHilbert
  change Module.finrank ℂ (H ⧸ J.comap H.subtype) = d.choose 2
  have e1 : (H ⧸ J.comap H.subtype) ≃ₗ[ℂ] (H ⧸ LinearMap.ker ev) :=
    Submodule.quotEquivOfEq _ _ hker
  have e2 : (H ⧸ LinearMap.ker ev) ≃ₗ[ℂ] (Pairs d → ℂ) :=
    LinearMap.quotKerEquivOfSurjective ev hsurj
  rw [(e1.trans e2).finrank_eq, Module.finrank_pi, card_pairs]

end OMA.P_arxiv_1901_05915_R1_H1

theorem OMA.solution : OMA.R_arxiv_1901_05915_R1.H1 := by
  intro d hd
  refine ⟨OMA.P_arxiv_1901_05915_R1_H1.fPoly d, ?_,
    OMA.P_arxiv_1901_05915_R1_H1.fPoly_isLineArrangement d⟩
  refine ⟨OMA.P_arxiv_1901_05915_R1_H1.fPoly_ne_zero d,
    OMA.P_arxiv_1901_05915_R1_H1.fPoly_isHomogeneous d,
    OMA.P_arxiv_1901_05915_R1_H1.fPoly_squarefree d,
    OMA.P_arxiv_1901_05915_R1_H1.isLeast_hasSyzygy_fPoly d hd, ?_⟩
  obtain ⟨N, hN⟩ := OMA.P_arxiv_1901_05915_R1_H1.jacobianHilbert_eventually_eq d hd
  refine ⟨N, fun k hk => ?_⟩
  rw [hN k hk, OMA.P_arxiv_1901_05915_R1_H1.tjurinaBound_sub_two d hd]
