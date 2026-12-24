import OMAStatements.S_mo_76036

open OMA.S_mo_76036

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_76036.main := by
  intro M l h
  rw [Matrix.charpoly_fin_two] at h
  have h0 := congrArg (fun p => Polynomial.coeff p 0) h
  have h1 := congrArg (fun p => Polynomial.coeff p 1) h
  simp [mul_sub, sub_mul] at h0 h1
  rw [Matrix.det_fin_two, Matrix.trace_fin_two] at *
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [hu, Finset.prod_pair (by decide)]
  simp [Matrix.det_fin_two]
  have e11 : M 1 1 = l 0 + l 1 - M 0 0 := by linear_combination -h1
  rw [e11]
  have e01 : M 0 1 * M 1 0 = M 0 0 * (l 0 + l 1 - M 0 0) - l 0 * l 1 := by
    rw [← e11]; linear_combination -h0
  rw [e01]
  ring

namespace OMA.S_mo_76036.Orbit

open MvPolynomial
variable {n : ℕ} {R : Type*} [CommRing R]

theorem symmetric (p : MvPolynomial (Fin n) R) : IsSymmetric (orbit p) := by
  intro e
  unfold orbit
  rw [map_prod]
  simp only [rename_rename]
  exact Equiv.prod_comp (Equiv.mulLeft e) (fun σ : Equiv.Perm (Fin n) => rename σ p)

/-- Express the orbit product in the elementary symmetric generators. -/
noncomputable def formula (p : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  (esymmAlgEquiv (Fin n) R (Fintype.card_fin n)).symm ⟨orbit p, symmetric p⟩

theorem expand (p : MvPolynomial (Fin n) R) :
    aeval (fun i : Fin n => esymm (Fin n) R (i.val+1)) (formula p) = orbit p := by
  rw [← esymmAlgHom_apply]
  exact congrArg Subtype.val ((esymmAlgEquiv (Fin n) R (Fintype.card_fin n)).apply_symm_apply
    ⟨orbit p, symmetric p⟩)

theorem evaluate (p : MvPolynomial (Fin n) R) (l : Fin n → R) :
    aeval (fun i : Fin n => (Finset.univ.val.map l).esymm (i.val+1)) (formula p) =
      ∏ σ : Equiv.Perm (Fin n), aeval (l ∘ σ) p := by
  let e := fun i : Fin n => esymm (Fin n) R (i.val+1)
  have h : (aeval (R := R) l).comp (aeval e) =
      aeval (R := R) (fun i : Fin n => (Finset.univ.val.map l).esymm (i.val+1)) := by
    ext i
    simp only [AlgHom.comp_apply, aeval_X, e, aeval_esymm_eq_multiset_esymm]
  rw [← h, AlgHom.comp_apply]
  unfold e
  rw [expand, orbit, map_prod]
  simp only [aeval_rename]

theorem data_eq (M : Matrix (Fin n) (Fin n) R) (l : Fin n → R)
    (h : M.charpoly = ∏ i, (Polynomial.X - Polynomial.C (l i))) :
    data M = fun i : Fin n => (Finset.univ.val.map l).esymm (i.val+1) := by
  funext i
  let s := Finset.univ.val.map l
  have hs : s.card = n := by simp [s]
  have hc := s.prod_X_sub_C_coeff (k := n-(i.val+1)) (by omega)
  rw [hs, Nat.sub_sub_self (by omega : i.val+1 ≤ n)] at hc
  have he : M.charpoly = (s.map fun t => Polynomial.X - Polynomial.C t).prod := by
    rw [h]
    unfold s
    rw [Multiset.map_map, Finset.prod_map_val]
    rfl
  rw [data, he, hc, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]

theorem eval_det (M : Matrix (Fin n) (Fin n) R) (l : Fin n → R) :
    aeval l (detPoly M) = (M - Matrix.diagonal l).det := by
  rw [detPoly, AlgHom.map_det]
  congr 1
  ext i j
  change aeval l (M.map C i j - Matrix.diagonal X i j) = M i j - Matrix.diagonal l i j
  by_cases h : i = j <;> simp [h]

/-- A formula in matrix entries only, for all sizes, including repeated roots.
The hypothesis is an arbitrary splitting with multiplicities. -/
theorem product_eq (M : Matrix (Fin n) (Fin n) R) (l : Fin n → R)
    (h : M.charpoly = ∏ i, (Polynomial.X - Polynomial.C (l i))) :
    (∏ σ : Equiv.Perm (Fin n), (M - Matrix.diagonal (fun i => l (σ i))).det) =
      aeval (data M) (formula (detPoly M)) := by
  rw [data_eq M l h, evaluate]
  simp only [eval_det, Function.comp_def]

end OMA.S_mo_76036.Orbit


noncomputable section
namespace OMA.S_mo_76036.Tower
open Polynomial Equiv
variable {R K : Type} [CommRing R] [Field K] {n : ℕ}

def splitPoly (a : Fin n → K) := ∏ i, (X - C (a i))

lemma norm_split (a : Fin n → K) (g : K[X]) (d : ℕ) (hg : g.natDegree ≤ d) :
    resultant (splitPoly a) g n d = ∏ i, g.eval (a i) := by
  have hn : (splitPoly a).natDegree = n := by
    unfold splitPoly
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (a i))]
    simp
  conv_lhs => arg 3; rw [← hn]
  unfold splitPoly
  rw [resultant_prod_left _ _ _ _ (by simp) hg]
  simp [resultant_X_sub_C_left _ _ _ hg]

def rest (a : Fin (n+1) → K) (i : Fin (n+1)) (j : Fin n) :=
  a (swap 0 i j.succ)

lemma peel (a : Fin (n+1) → K) (i : Fin (n+1)) :
    splitPoly a = (X - C (a i)) * splitPoly (rest a i) := by
  unfold splitPoly rest
  rw [← Equiv.prod_comp (swap 0 i) (fun j => X - C (a j)), Fin.prod_univ_succ]
  simp

def nextPoly (f : R[X]) : R[X][X] :=
  f.map C /ₘ (X - C X)

lemma specialize (φ : R →+* K) (f : R[X]) (a : Fin (n+1) → K)
    (hf : f.map φ = splitPoly a) (i : Fin (n+1)) :
    (nextPoly f).map (eval₂RingHom φ (a i)) = splitPoly (rest a i) := by
  have h : (eval₂RingHom φ (a i)).comp C = φ := by ext; simp
  unfold nextPoly
  rw [map_divByMonic _ (monic_X_sub_C _), map_map, h, hf, peel a i]
  simp [mul_divByMonic_cancel_left _ (monic_X_sub_C _)]

-- A polynomial expression evaluated after any change of coefficient ring.
abbrev Expr (R : Type) [CommRing R] (n : ℕ) :=
  ∀ (S : Type) [CommRing S], (R →+* S) → (Fin n → S) → S

def plug (p : Expr R (n+1)) : Expr R[X] n :=
  fun _ _ ψ x => p _ (ψ.comp C) (Fin.cons (ψ X) x)

def tower : (n : ℕ) → {R : Type} → [CommRing R] → R[X] → Expr R n → R
  | 0, R, _, _, p => p R (RingHom.id R) Fin.elim0
  | n+1, _, _, f, p =>
    let g := tower n (nextPoly f) (plug p)
    resultant f g (n+1) g.natDegree

def NaturalAt (p : Expr R n) (K : Type) [Field K] : Prop :=
  ∀ (S : Type) [CommRing S] (ψ : R →+* S) (φ : S →+* K) (x : Fin n → S),
    φ (p S ψ x) = p K (φ.comp ψ) (φ ∘ x)

lemma plug_nat {p : Expr R (n+1)} (hp : NaturalAt p K) :
    NaturalAt (plug p) K := by
  intro S inst ψ φ x
  unfold plug
  rw [hp]
  congr 1
  funext j
  cases j using Fin.cases <;> simp

theorem tower_spec (n : ℕ) {R : Type} [CommRing R] (φ : R →+* K)
    (f : R[X]) (p : Expr R n) (a : Fin n → K)
    (hf : f.map φ = splitPoly a) (hp : NaturalAt p K) :
    φ (tower n f p) = ∏ σ : Perm (Fin n), p K φ (a ∘ σ) := by
  induction n generalizing R with
  | zero =>
    rw [tower, hp]
    simp [Subsingleton.elim (φ ∘ (Fin.elim0 : Fin 0 → R)) a]
  | succ n ih =>
    rw [tower]
    let g := tower n (nextPoly f) (plug p)
    change φ (resultant f g (n+1) g.natDegree) = _
    rw [← resultant_map_map, hf, norm_split _ _ _ natDegree_map_le,
      ← Equiv.prod_comp (Perm.decomposeFin (n := n)).symm
        (fun σ : Perm (Fin (n+1)) => p K φ (a ∘ σ)), Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [eval_map]
    change eval₂RingHom φ (a i) g = _
    unfold g
    rw [ih _ _ _ _ (specialize φ f a hf i) (plug_nat hp)]
    refine Finset.prod_congr rfl fun σ _ => ?_
    have he : (eval₂RingHom φ (a i)).comp C = φ := by ext; simp
    unfold plug
    rw [he]
    congr 1
    funext j
    cases j using Fin.cases <;> simp [rest, Perm.decomposeFin_symm_apply_zero,
      Perm.decomposeFin_symm_apply_succ]

def detExpr (M : Matrix (Fin n) (Fin n) R) : Expr R n :=
  fun _ _ ψ x => (M.map ψ - Matrix.diagonal x).det

lemma det_nat (M : Matrix (Fin n) (Fin n) R) : NaturalAt (detExpr M) K := by
  intro S inst ψ φ x
  unfold detExpr
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h]

theorem matrix_resultant (M : Matrix (Fin n) (Fin n) K) (a : Fin n → K)
    (ha : M.charpoly = splitPoly a) :
    tower n M.charpoly (detExpr M) =
      ∏ σ : Perm (Fin n), (M - Matrix.diagonal (a ∘ σ)).det := by
  simpa [detExpr] using tower_spec n (RingHom.id K) M.charpoly (detExpr M) a
    (by simpa using ha) (det_nat M)


abbrev Mat (K : Type) := Matrix (Fin 3) (Fin 3) K

def cubicG {K : Type} [CommRing K] (M : Mat K) (e₁ e₂ t : K) : K :=
  let s := e₁ - t
  let q := e₂ - t*s
  let A := M 0 0*q - (M 1 1*M 2 2 - M 1 2*M 2 1)*t
  let B := M 2 2*t - (M 0 0*M 2 2 - M 0 2*M 2 0)
  let D := M 1 1*t - (M 0 0*M 1 1 - M 0 1*M 1 0)
  A^2 + A*(B+D)*s + B*D*s^2 + (B-D)^2*q

def G (M : Mat K) (e₁ e₂ : K) : K[X] :=
  cubicG (M.map C) (C e₁) (C e₂) X

lemma pair (M : Mat K) (t u v : K) (hd : M.det = t*u*v) :
    (M - Matrix.diagonal ![t,u,v]).det * (M - Matrix.diagonal ![t,v,u]).det =
    (G M (t+u+v) (t*u+t*v+u*v)).eval t := by
  let H := fun y z : K =>
    M 0 0*(y*z) - (M 1 1*M 2 2 - M 1 2*M 2 1)*t +
    (M 2 2*t - (M 0 0*M 2 2 - M 0 2*M 2 0))*y +
    (M 1 1*t - (M 0 0*M 1 1 - M 0 1*M 1 0))*z
  have h (y z : K) (hy : M.det = t*y*z) :
      (M - Matrix.diagonal ![t,y,z]).det = H y z := by
    calc
      _ = H y z + (M.det - t*y*z) := by
        simp [Matrix.det_fin_three, H]
        ring
      _ = _ := by rw [hy, sub_self, add_zero]
  rw [h u v hd, h v u (by rw [hd]; ring)]
  simp [G, cubicG, H]
  ring


lemma six (F : (Fin 3 → K) → K) (a : Fin 3 → K) :
    ∏ σ : Perm (Fin 3), F (a ∘ σ) =
    F ![a 0,a 1,a 2] * F ![a 0,a 2,a 1] *
    (F ![a 1,a 0,a 2] * F ![a 1,a 2,a 0]) *
    (F ![a 2,a 1,a 0] * F ![a 2,a 0,a 1]) := by
  have two (f : Perm (Fin 2) → K) :
      ∏ σ, f σ = f 1 * f (swap 0 1) := by
    have h : (Finset.univ : Finset (Perm (Fin 2))) = {1,swap 0 1} := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      have hn : (1 : Perm (Fin 2)) ≠ swap 0 1 := by decide
      simp [hn, Fintype.card_perm]
    rw [h, Finset.prod_insert (by decide), Finset.prod_singleton]
  rw [← Equiv.prod_comp (Perm.decomposeFin (n := 2)).symm
        (fun σ : Perm (Fin 3) => F (a ∘ σ)), Fintype.prod_prod_type,
        Fin.prod_univ_three, two, two, two]
  repeat' first | apply congrArg F | apply congrArg₂ (· * ·)
  all_goals funext j; refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k))) j <;> rfl

theorem cubic (M : Mat K) (a : Fin 3 → K) (ha : M.charpoly = splitPoly a) :
    let g := G M (a 0+a 1+a 2) (a 0*a 1+a 0*a 2+a 1*a 2)
    (∏ σ : Perm (Fin 3), (M - Matrix.diagonal (a ∘ σ)).det) =
      resultant M.charpoly g 3 g.natDegree := by
  have hd : M.det = a 0*a 1*a 2 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, ha]
    simp [splitPoly, Fin.prod_univ_three]
    ring
  dsimp only
  rw [six (fun x => (M - Matrix.diagonal x).det) a, ha, norm_split _ _ _ le_rfl,
    Fin.prod_univ_three, pair M _ _ _ hd,
    pair M (a 1) (a 0) (a 2) (by rw [hd]; ring),
    pair M (a 2) (a 1) (a 0) (by rw [hd]; ring)]
  ring_nf

def witness : Mat ℚ := !![2,-1,-1; 1,0,-1; 3,-2,-1]

def disc3 (a : Fin 3 → ℚ) :=
  (a 0-a 1)^2 * (a 0-a 2)^2 * (a 1-a 2)^2

theorem repeated :
    let a : Fin 3 → ℚ := ![0,0,1]
    witness.charpoly = splitPoly a ∧ disc3 a = 0 ∧
    (∏ σ : Perm (Fin 3), (witness - Matrix.diagonal (a ∘ σ)).det) = 4 := by
  intro a
  have h : witness.charpoly = splitPoly a := by
    simp [Matrix.charpoly, Matrix.det_fin_three, map_ofNat,
      witness, splitPoly, Fin.prod_univ_three, a]
    ring
  refine ⟨h, by simp [disc3, a], ?_⟩
  rw [cubic witness a h]
  rw [h, norm_split _ _ _ le_rfl, Fin.prod_univ_three]
  simp [G, cubicG, witness, a]
  norm_num


theorem cubic_coeff (M : Mat K) (a : Fin 3 → K) (ha : M.charpoly = splitPoly a) :
    let g := G M (-M.charpoly.coeff 2) (M.charpoly.coeff 1)
    (∏ σ : Perm (Fin 3), (M - Matrix.diagonal (a ∘ σ)).det) =
      resultant M.charpoly g 3 g.natDegree := by
  have h : M.charpoly = X^3 - C (a 0+a 1+a 2)*X^2 +
      C (a 0*a 1+a 0*a 2+a 1*a 2)*X - C (a 0*a 1*a 2) := by
    rw [ha, splitPoly, Fin.prod_univ_three]
    simp only [map_add, map_mul]
    ring
  have s : -M.charpoly.coeff 2 = a 0+a 1+a 2 := by
    rw [h]
    simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul_X_pow,
      coeff_mul_X, coeff_C]
    norm_num
  have q : M.charpoly.coeff 1 = a 0*a 1+a 0*a 2+a 1*a 2 := by
    rw [h]
    simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul_X_pow,
      coeff_mul_X, coeff_C]
    norm_num
  dsimp only
  rw [s, q]
  exact cubic M a ha

theorem no_disc_factor :
    ¬ ∃ H : Mat ℚ → ℚ, ∀ (M : Mat ℚ) (a : Fin 3 → ℚ), M.charpoly = splitPoly a →
      (∏ σ : Perm (Fin 3), (M - Matrix.diagonal (a ∘ σ)).det) = disc3 a * H M := by
  rintro ⟨H, h⟩
  have e := h witness ![0,0,1] repeated.1
  rw [repeated.2.1, repeated.2.2, zero_mul] at e
  norm_num at e

end OMA.S_mo_76036.Tower
end
/- General counterexample in dimension n+3. J has a unit superdiagonal
and a single 1 in the second diagonal position. U has identical rows
of sum zero, so Q and P are inverses. Q has a nowhere-zero last row,
and P has a nowhere-zero first column. -/
noncomputable section
namespace OMA.S_mo_76036.Tower.General
open Matrix Polynomial Equiv
variable {K : Type} [Field K] {n : ℕ}
abbrev I (n : ℕ) := Fin (n+3)
abbrev L (n : ℕ) : I n := Fin.last (n+2)
def w (i : I n) : K := 1 - if i = L n then (↑(n+3 : ℕ) : K) else 0
def U (n : ℕ) (K : Type) [Field K] : Matrix (I n) (I n) K :=
  of fun _ j => w j
def P (n : ℕ) (K : Type) [Field K] := (1 : Matrix (I n) (I n) K) + U n K
def Q (n : ℕ) (K : Type) [Field K] := (1 : Matrix (I n) (I n) K) - U n K
lemma qp : Q n K * P n K = 1 := by
  have h : U n K * U n K = 0 := by
    ext i j
    simp only [mul_apply, U, of_apply, ← Finset.sum_mul]
    simp [w, Finset.sum_sub_distrib, I]
  rw [Q, P, sub_mul, one_mul, mul_add, mul_one, h, add_zero, add_sub_cancel_right]

def rootsV (i : I n) : K := if i.val = 1 then 1 else 0

def J (n : ℕ) (K : Type) [Field K] : Matrix (I n) (I n) K :=
  of (fun i j => if i.val + 1 = j.val then 1 else 0) + diagonal rootsV

def A (n : ℕ) (K : Type) [Field K] := P n K * J n K * Q n K

lemma spectrum : (A n K).charpoly = splitPoly (rootsV (n := n)) := by
  rw [A, charpoly_mul_comm, ← mul_assoc, qp, one_mul, charpoly_of_isUpperTriangular]
  · simp [J, splitPoly]
  · intro i j h
    have h₁ : i ≠ j := ne_of_gt h
    have h₂ : i.val + 1 ≠ j.val := by exact ne_of_gt (lt_trans (show j.val < i.val from h) (Nat.lt_succ_self _))
    simp [J, h₁, h₂]

lemma row (x : I n → K) (i : Fin (n+2)) :
    (J n K *ᵥ x) i.castSucc = x i.succ + rootsV i.castSucc * x i.castSucc := by
  rw [J, add_mulVec, Pi.add_apply, mulVec_diagonal]
  congr 1
  have he (j : I n) : i.castSucc.val + 1 = j.val ↔ i.succ = j := (Fin.ext_iff (a := i.succ) (b := j)).symm
  simp only [mulVec, dotProduct, of_apply, he, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma lastRow (x : I n → K) : (J n K *ᵥ x) (L n) = 0 := by
  have h (j : I n) : n + 2 + 1 ≠ j.val := by omega
  simp [mulVec, dotProduct, J, h, diagonal_apply, rootsV, L]

lemma kernel (x : I n → K) (hx : J n K *ᵥ x = 0) :
    x = Pi.single 0 (x 0) := by
  have hz : x (Fin.succ (0 : Fin (n+2))) = 0 := by
    simpa [hx, rootsV] using (row x 0).symm
  funext j
  cases j using Fin.cases with
  | zero => simp
  | succ i =>
    have h := row x i
    rw [hx, Pi.zero_apply] at h
    by_cases hi : i.val = 1
    · have e : i.castSucc = Fin.succ (0 : Fin (n+2)) := Fin.ext hi
      rw [e, hz, mul_zero, add_zero] at h
      simp [← h]
    · simp [rootsV, hi] at h
      simp [← h]

variable [CharZero K]

lemma left_ne (i : I n) : Q n K (L n) i ≠ 0 := by
  by_cases h : i = L n
  · subst i
    simpa [Q, U, w] using (Nat.cast_ne_zero (R := K)).mpr (show n+3 ≠ 0 by omega)
  · simp [Q, U, w, one_apply, h, Ne.symm h]

lemma right_ne (i : I n) : P n K i 0 ≠ 0 := by
  have h : (0 : I n) ≠ L n := by intro e; have := congrArg Fin.val e; simp [L] at this
  by_cases hi : i = 0 <;> simp [P, U, w, one_apply, h, hi, one_add_one_eq_two]

lemma nonsing (i : I n) :
    (A n K - diagonal (Pi.single i 1)).det ≠ 0 := by
  intro hd
  obtain ⟨x,hx,e⟩ := exists_mulVec_eq_zero_iff.mpr hd
  rw [sub_mulVec, sub_eq_zero] at e
  have d : diagonal (Pi.single i (1 : K)) *ᵥ x = Pi.single i (x i) := by
    ext j
    by_cases h : j = i <;> simp [mulVec_diagonal, h]
  rw [d] at e
  have he := congrArg (fun y => Q n K *ᵥ y) e
  simp only [A, mulVec_mulVec, ← mul_assoc, qp, one_mul] at he
  rw [← mulVec_mulVec, mulVec_single] at he
  have hi := congrFun he (L n)
  rw [lastRow] at hi
  change 0 = Q n K (L n) i * x i at hi
  have hz := (mul_eq_zero.mp hi.symm).resolve_left (left_ne i)
  rw [hz] at he
  simp at he
  let y := Q n K *ᵥ x
  have hy : J n K *ᵥ y = 0 := by unfold y; rw [mulVec_mulVec]; exact he
  have ex : x = P n K *ᵥ Pi.single 0 (y 0) := by
    rw [← kernel y hy]
    unfold y
    rw [mulVec_mulVec, mul_eq_one_comm.mp qp, one_mulVec]
  rw [ex, mulVec_single] at hz
  change P n K i 0 * y 0 = 0 at hz
  have h0 := (mul_eq_zero.mp hz).resolve_left (right_ne i)
  apply hx
  rw [ex, h0]
  simp

lemma factor (σ : Perm (I n)) :
    (A n K - diagonal (rootsV ∘ σ)).det ≠ 0 := by
  let k : I n := ⟨1, by omega⟩
  have h : (rootsV ∘ σ : I n → K) = Pi.single (σ.symm k) 1 := by
    ext j
    have e : (σ j).val = 1 ↔ j = σ.symm k := by
      change (σ j).val = k.val ↔ _
      rw [← Fin.ext_iff, Equiv.eq_symm_apply]
    simp [rootsV, e, Pi.single_apply]
  rw [h]
  exact nonsing _

omit [CharZero K] in
lemma vanishes : (A n K).charpoly.discr = 0 := by
  let a : I n → K := rootsV
  let f := splitPoly a
  have hn : f.natDegree = n+3 := by
    unfold f splitPoly
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (a i))]
    simp
  have hm : f.Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C (a i))
  have he : (derivative f).eval (a 0) = 0 := by
    unfold f
    rw [peel a 0, peel (rest a 0) (Fin.last (n+1))]
    have h : rest a 0 (Fin.last (n+1)) = 0 := by simp [rest, a, rootsV]
    have h0 : a 0 = 0 := by simp [a, rootsV]
    simp [h, h0, derivative_mul]
  have hp := resultant_deriv (f := f) (natDegree_pos_iff_degree_pos.mp (by rw [hn]; omega))
  have hg := natDegree_derivative_le f
  rw [hn] at hp hg
  rw [norm_split a _ _ hg, Finset.prod_eq_zero (f := fun i => (derivative f).eval (a i)) (Finset.mem_univ _) he,
    hm.leadingCoeff, mul_one] at hp
  rw [spectrum]
  exact (mul_eq_zero.mp hp.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

theorem counterexample (K : Type) [Field K] [CharZero K] (m : ℕ) (hm : 3 ≤ m) :
    ∃ (M : Matrix (Fin m) (Fin m) K) (a : Fin m → K),
      M.charpoly = splitPoly a ∧ M.charpoly.discr = 0 ∧
      (∏ σ : Perm (Fin m), (M - diagonal (a ∘ σ)).det) ≠ 0 := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm] at hr
  subst m
  exact ⟨A r K, rootsV, spectrum, vanishes, Finset.prod_ne_zero_iff.mpr (fun σ _ => factor σ)⟩

theorem no_factor (K : Type) [Field K] [CharZero K] (m : ℕ) (hm : 3 ≤ m) :
    ¬ ∃ H : Matrix (Fin m) (Fin m) K → K,
      ∀ (M : Matrix (Fin m) (Fin m) K) (a : Fin m → K), M.charpoly = splitPoly a →
        (∏ σ : Perm (Fin m), (M - diagonal (a ∘ σ)).det) = M.charpoly.discr * H M := by
  rintro ⟨H,h⟩
  obtain ⟨M,a,ha,hd,hp⟩ := counterexample K m hm
  exact hp (by rw [h M a ha, hd, zero_mul])


/-- Any polynomial representatives of the discriminant and the orbit product
on split matrices satisfy non-divisibility in the polynomial ring itself. -/
theorem polynomial_not_dvd (m : ℕ) (hm : 3 ≤ m)
    (D F : MvPolynomial (Fin m × Fin m) K)
    (hd : ∀ M : Matrix (Fin m) (Fin m) K,
      MvPolynomial.eval (fun ij => M ij.1 ij.2) D = M.charpoly.discr)
    (hf : ∀ (M : Matrix (Fin m) (Fin m) K) (a : Fin m → K),
      M.charpoly = splitPoly a →
      MvPolynomial.eval (fun ij => M ij.1 ij.2) F =
        ∏ σ : Perm (Fin m), (M - diagonal (a ∘ σ)).det) :
    ¬ D ∣ F := by
  rintro ⟨H,rfl⟩
  apply no_factor K m hm
  refine ⟨fun M => MvPolynomial.eval (fun ij => M ij.1 ij.2) H, ?_⟩
  intro M a ha
  rw [← hf M a ha, map_mul, hd M]

theorem tower_not_dvd (K : Type) [Field K] [CharZero K] (m : ℕ) (hm : 3 ≤ m) :
    ¬ (fun M : Matrix (Fin m) (Fin m) K => M.charpoly.discr) ∣
      (fun M => tower m M.charpoly (detExpr M)) := by
  rintro ⟨H,h⟩
  apply no_factor K m hm
  refine ⟨H, ?_⟩
  intro M a ha
  rw [← matrix_resultant M a ha]
  exact congrFun h M

end OMA.S_mo_76036.Tower.General
end
