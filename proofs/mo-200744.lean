import OMAStatements.S_mo_200744

/-!
# A singly exponential bound for the square packing optimum

Source https://mathoverflow.net/questions/200744 by user5810, CC BY-SA.
The question and its discussion mention real quantifier elimination
and the work of Basu, Pollack and Roy. For general algebraic bounds
on extrema see also Jeronimo, Perrucci and Tsigaridas, arXiv:1112.0544.
We give a direct proof including the size of an isolating interval.

1. For parameter s tending to zero, penalize the positive parts of
   the violated inequalities quadratically. Add s times the squared
   side length and a smaller quartic regularizer. This gives interior
   stationary points approaching an optimum, without any regularity
   hypothesis on the active constraints.
2. With K = 1/s, fixing the violated set gives cubics specializing
   to the pure cubes at K = 0. Use a Macaulay matrix in homogeneous
   degree 2d+1. Each monomial has either a cube to replace or a
   homogenizing variable to which the side-length equation applies.
   The matrix is nonsingular at K = 0 and trial side length 2.
3. The highest nonzero coefficient in K vanishes at the limiting
   side length. We choose one recurrent set of violated constraints,
   avoiding multiplication over the possible sets. This keeps the
   polynomial degree independent of the number of inequalities.
4. To bracket the root, apply the determinant estimate again to a
   matrix whose eigenvalues include scaled differences of roots.
   A lower bound for nonzero roots then suffices, with no assumption
   of squarefreeness.

With N = (3d+1 choose 2d+1), d = 2n+1, the proved bounds give
O(n N²) bits for a dense polynomial and O(n N³) for the bracket
by k! ≤ k^k and N ≤ 2^(3d+1). Both are singly exponential in n.
-/

/-!
## Eliminating a parameter with explicit coefficient bounds

We will have a matrix with entries a+bK+cK²+dX. A permutation
and a choice of one of the four terms in each column specify a
single monomial in the determinant expansion.
-/


-- Source: https://github.com/asieke/open-math-agents/blob/17d82fdb7c6f734704eea94f7a0b950f57a39846/proofs/mo-200744.lean
-- Source: https://github.com/asieke/open-math-agents/blob/17d82fdb7c6f734704eea94f7a0b950f57a39846/statements/mo-200744.lean
-- The packing and root separation arguments are from this author's previous
-- version. We now bound the binary lengths uniformly for the merged statement.

namespace PackingBound


open Polynomial
noncomputable section

abbrev Coord (n : ℕ) := Option (Fin n × Bool)

def Fits {n : ℕ} (x : Coord n → ℝ) : Prop :=
  (∀ i, 1 ≤ x (some i) ∧ x (some i) + 1 ≤ x none) ∧
  ∀ i j : Fin n, i ≠ j →
    4 ≤ (x (some (i,false))-x (some (j,false)))^2 +
        (x (some (i,true))-x (some (j,true)))^2

def size (n : ℕ) : ℕ := 2*n+1
def degreeBound (n : ℕ) : ℕ := (3*size n+1).choose (2*size n+1)
def entryBound (n : ℕ) : ℕ := 1+128*(n*n+4*n)*(size n+1)^3
def heightBound (n : ℕ) : ℕ :=
  (degreeBound n).factorial * 4^degreeBound n * entryBound n ^ degreeBound n

def denominator (d H : ℕ) : ℕ :=
  4*(d*d*((d*d).factorial * 4^(d*d) * (2*H)^(d*d)) + 1)

/-- The interval [(m−1)/q, (m+1)/q] has x strictly inside
and contains no other real root. -/
def Bracket (n H : ℕ) (p : ℤ[X]) (x : ℝ) : Prop :=
  let q := denominator p.natDegree H
  ∃ m : ℕ, m ≤ q*(2*n) ∧ |(q:ℝ)*x-m| < 1 ∧
    ∀ y : ℝ, aeval y p = 0 → |(q:ℝ)*y-m| ≤ 1 → y = x

end
end PackingBound

open Filter Topology Polynomial Matrix OMA.S_mo_200744
noncomputable section
namespace PackingBound

def Small (N H : ℕ) (x : ℝ) : Prop :=
  ∃ p : ℤ[X], p ≠ 0 ∧ aeval x p = 0 ∧ p.natDegree ≤ N ∧
    ∀ i : ℕ, |p.coeff i| ≤ (H:ℤ)

variable {ι : Type} [Fintype ι] {B D E : ℕ}

lemma sum_abs {t : ι → ℤ} (ht : ∀ i, |t i| ≤ (B:ℤ)) :
    |∑ i, t i| ≤ ((Fintype.card ι * B : ℕ):ℤ) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact (Finset.sum_le_sum (g := fun _ => (B:ℤ)) (fun i _ => ht i)).trans_eq (by simp)

lemma collect_terms (w : ι → ℤ) (a b : ι → ℕ) (hw : ∀ i, |w i| ≤ (B:ℤ))
    (ha : ∀ i, a i ≤ E) (hb : ∀ i, b i ≤ D) :
    ∃ P : ℕ → ℤ[X], (∀ j, (P j).natDegree ≤ D) ∧
      (∀ j m, |(P j).coeff m| ≤ ((Fintype.card ι * B : ℕ):ℤ)) ∧
      ∀ K x : ℝ, (∑ i, (w i:ℝ)*K^(a i)*x^(b i)) =
        ∑ j ∈ Finset.range (E+1), K^j * aeval x (P j) := by
  let P := fun j : ℕ => ∑ i, C (if j = a i then w i else 0) * X^(b i)
  have hc (j m : ℕ) : (P j).coeff m =
      ∑ i, if m = b i then (if j = a i then w i else 0) else 0 := by
    simp only [P,finsetSum_coeff,coeff_C_mul_X_pow]
  refine ⟨P,?_,?_,?_⟩
  · intro j
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro m hm
    rw [hc]
    exact Finset.sum_eq_zero (fun i _ => if_neg ((hb i).trans_lt hm).ne')
  · intro j m
    rw [hc]
    apply sum_abs
    intro i
    split_ifs <;> simp [hw]
  intro K x
  simp only [P,map_sum, map_mul,map_pow,aeval_C,aeval_X,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single_of_mem (a i) (Finset.mem_range.mpr (Nat.lt_succ_of_le (ha i)))]
  · simp
    ring
  intro j _ hne
  simp [hne]

lemma eliminate (P : ℕ → ℤ[X]) (hP : ∀ j, (P j).natDegree ≤ D)
    (hc : ∀ j m, |(P j).coeff m| ≤ (B:ℤ))
    (hne : ∃ K x : ℝ, (∑ j ∈ Finset.range (E+1), K^j * aeval x (P j)) ≠ 0)
    {s y : ℕ → ℝ} {x : ℝ} (hs : Tendsto s atTop (𝓝 0)) (hs' : ∀ i, 0 < s i)
    (hy : Tendsto y atTop (𝓝 x))
    (he : ∃ᶠ i in atTop, (∑ j ∈ Finset.range (E+1), (s i)⁻¹ ^ j * aeval (y i) (P j)) = 0) :
    Small D B x := by
  classical
  let S := (Finset.range (E+1)).filter fun j => P j ≠ 0
  have hn : S.Nonempty := by
    obtain ⟨K,t,h⟩ := hne
    by_contra hem
    apply h
    apply Finset.sum_eq_zero
    intro j hj
    have hp : P j = 0 := by
      by_contra hh
      exact hem ⟨j,Finset.mem_filter.mpr ⟨hj,hh⟩⟩
    rw [hp,map_zero,mul_zero]
  let m := S.max' hn
  have hm : m ∈ S := S.max'_mem hn
  refine ⟨P m,(Finset.mem_filter.mp hm).2,?_,hP _,hc _⟩
  let R := fun t u : ℝ => ∑ j ∈ Finset.range (E+1), t^(m-j)*aeval u (P j)
  have hr : R 0 x = aeval x (P m) := by
    unfold R
    rw [Finset.sum_eq_single_of_mem m (Finset.mem_filter.mp hm).1]
    · simp
    intro j hj hne'
    by_cases hp : P j = 0
    · simp [hp]
    have hle : j ≤ m := S.le_max' j (Finset.mem_filter.mpr ⟨hj,hp⟩)
    rw [zero_pow (by omega : m-j ≠ 0),zero_mul]
  have ht : Tendsto (fun i => R (s i) (y i)) atTop (𝓝 (R 0 x)) := by
    unfold R
    apply tendsto_finsetSum
    intro j _
    exact (hs.pow _).mul ((show Continuous (fun u : ℝ => aeval u (P j)) by
      simp_rw [aeval_eq_sum_range]
      fun_prop).continuousAt.tendsto.comp hy)
  rw [hr] at ht
  by_contra hh
  obtain ⟨i,hi,hp⟩ := (he.and_eventually (ht.eventually (isOpen_ne.mem_nhds hh))).exists
  apply hp
  unfold R
  rw [← zero_mul ((s i)^m), ← hi, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hw : P j = 0
  · simp [hw]
  have hle : j ≤ m := S.le_max' j (Finset.mem_filter.mpr ⟨hj,hw⟩)
  have hv := (hs' i).ne'
  rw [pow_sub₀ _ hv hle,inv_pow]
  ring

end PackingBound
end

noncomputable section
namespace PackingBound

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Four (ι : Type) := ι → ι → Fin 4 → ℤ

def pencil (A : Four ι) (t x : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (A i j 0:ℝ) + t*A i j 1 + t^2*A i j 2 + x*A i j 3

def kt (a : Fin 4) := if a.val < 3 then a.val else 0
def xt (a : Fin 4) := if a.val = 3 then 1 else 0

omit [Fintype ι] [DecidableEq ι] in
lemma expand_entry (A : Four ι) (t x : ℝ) (i j : ι) :
    pencil A t x i j = ∑ a : Fin 4, (A i j a:ℝ)*t^(kt a)*x^(xt a) := by
  norm_num [pencil,Fin.sum_univ_succ,kt,xt]
  rw [show Fin.succ (2 : Fin 3) = (3 : Fin 4) by rfl]
  ring

abbrev Choice (ι : Type) := Equiv.Perm ι × (ι → Fin 4)

def weight (A : Four ι) (c : Choice ι) : ℤ :=
  (Equiv.Perm.sign c.1:ℤ) * ∏ i, A (c.1 i) i (c.2 i)

def kp (c : Choice ι) := ∑ i, kt (c.2 i)
def xp (c : Choice ι) := ∑ i, xt (c.2 i)

lemma expand_det (A : Four ι) (t x : ℝ) :
    (pencil A t x).det =
      ∑ c : Choice ι, (weight A c:ℝ)*t^(kp c)*x^(xp c) := by
  rw [Matrix.det_apply', Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro σ _
  simp_rw [expand_entry]
  rw [Fintype.prod_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp only [weight,kp,xp,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
    Int.cast_mul,Int.cast_prod]
  ring

def height (N E : ℕ) := N.factorial * 4^N * E^N

lemma det_small {A : Four ι} {E : ℕ}
    (ha : ∀ i j a, |A i j a| ≤ (E:ℤ))
    (hn : ∃ u : ℝ, (pencil A 0 u).det ≠ 0)
    {s y : ℕ → ℝ} {x : ℝ} (hs : Tendsto s atTop (𝓝 0)) (hs' : ∀ i, 0 < s i)
    (hy : Tendsto y atTop (𝓝 x))
    (he : ∃ᶠ i in atTop, (pencil A (s i)⁻¹ (y i)).det = 0) :
    Small (Fintype.card ι) (height (Fintype.card ι) E) x := by
  let N := Fintype.card ι
  have hw (c : Choice ι) : |weight A c| ≤ ((E^N:ℕ):ℤ) := by
    have hσ : |(Equiv.Perm.sign c.1:ℤ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign c.1) with h|h <;> simp [h]
    rw [weight, abs_mul, hσ,one_mul, Finset.abs_prod]
    apply le_trans (Finset.prod_le_prod (g := fun _ => (E:ℤ))
      (fun i _ => abs_nonneg _) (fun i _ => ha _ _ _))
    simp [N]
  have hkp (c : Choice ι) : kp c ≤ 2*N := by
    have h (a : Fin 4) : kt a ≤ 2 := by unfold kt; split <;> omega
    exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h (c.2 i))).trans_eq
      (by simp [N,mul_comm])
  have hxp (c : Choice ι) : xp c ≤ N := by
    have h (a : Fin 4) : xt a ≤ 1 := by unfold xt; split <;> omega
    exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h (c.2 i))).trans_eq
      (by simp [N])
  obtain ⟨P,hP,hc,heq⟩ := collect_terms _ _ _ hw hkp hxp
  have hd (t u : ℝ) := (expand_det A t u).trans (heq t u)
  have hcard : Fintype.card (Choice ι) = N.factorial * 4^N := by
    simp [Choice,N,Fintype.card_perm]
  rw [hcard] at hc
  obtain ⟨u,hn⟩ := hn
  apply eliminate P hP hc ⟨0,u,by rwa [← hd]⟩ hs hs' hy
  exact he.mono fun i hi => (hd _ _).symm.trans hi

end PackingBound
end

/-!
## Homogeneous monomials of degree 2d+1

Use an extra coordinate equal to one. Each monomial contains that
coordinate or contains a cube of an ordinary variable.
-/

noncomputable section
namespace PackingBound

abbrev Triple (J : Type) := Option J × Option J × Option J
abbrev Cubic (J : Type) := J → Triple J → ℤ

variable {J : Type}

def Y (x : J → ℝ) : Option J → ℝ
  | none => 1
  | some j => x j

def val (x : J → ℝ) (s : Multiset (Option J)) := (s.map (Y x)).prod

def term (t : Triple J) (x : J → ℝ) : ℝ :=
  Y x t.1 * Y x t.2.1 * Y x t.2.2

def pref (s : Multiset (Option J)) (t : Triple J) :=
  t.1 ::ₘ t.2.1 ::ₘ t.2.2 ::ₘ s

lemma val_pref (x : J → ℝ) (s : Multiset (Option J)) (t : Triple J) :
    val x (pref s t) = term t x * val x s := by
  simp [val,pref,term,mul_assoc]

variable [Fintype J] [DecidableEq J]

def Critical (l : J) (c : Cubic J) (t : ℝ) (x : J → ℝ) : Prop :=
  ∀ i, x i^3 + t*(if i = l then x i else 0) +
    t^2 * (∑ a : Triple J, (c i a:ℝ)*term a x) = 0

abbrev total (J : Type) [Fintype J] := 2*Fintype.card J+1
abbrev Index (J : Type) [Fintype J] := Sym (Option J) (total J)

def vector (x : J → ℝ) (m : Index J) := val x m.val

omit [DecidableEq J] in
lemma vector_ne (x : J → ℝ) : vector x ≠ 0 := by
  intro h
  have e := congrFun h (Sym.replicate (total J) none)
  simp [vector,val,Y,Sym.replicate] at e

lemma index_split (m : Index J) :
    (∃ s : Multiset (Option J), m.val = none ::ₘ s) ∨
    ∃ (i : J) (s : Multiset (Option J)), m.val = some i ::ₘ some i ::ₘ some i ::ₘ s := by
  by_cases he : none ∈ m.val
  · exact .inl ⟨_,(Multiset.cons_erase he).symm⟩
  right
  have hb : ∃ i : J, 3 ≤ m.val.count (some i) := by
    by_contra! hn
    have hh : m.val.card ≤ ∑ a : Option J, m.val.count a := by
      rw [← Multiset.toFinset_sum_count_eq m.val]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; omega)
    rw [Fintype.sum_option, Multiset.count_eq_zero.mpr he,zero_add] at hh
    have hu := Finset.sum_le_sum (s := Finset.univ)
      (g := fun _ : J => 2) (fun i _ => Nat.le_of_lt_succ (hn i))
    simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at hu
    have hcard : m.val.card = 2*Fintype.card J+1 := m.prop
    omega
  obtain ⟨i,hi⟩ := hb
  let u := some i
  have h₁ : u ∈ m.val := Multiset.count_pos.mp (by unfold u; omega)
  have h₂ : u ∈ m.val.erase u := Multiset.count_pos.mp (by
    rw [Multiset.count_erase_self]; unfold u; omega)
  have h₃ : u ∈ (m.val.erase u).erase u := Multiset.count_pos.mp (by
    rw [Multiset.count_erase_self,Multiset.count_erase_self]; unfold u; omega)
  exact ⟨i,_,by rw [Multiset.cons_erase h₃,Multiset.cons_erase h₂,Multiset.cons_erase h₁]⟩

abbrev Row (J : Type) [Fintype J] := Index J → Fin 4 → ℤ

def run (a : Row J) (t X : ℝ) (v : Index J → ℝ) :=
  ∑ j, ((a j 0:ℝ) + t*a j 1 + t^2*a j 2 + X*a j 3)*v j

def GoodRow (l : J) (c : Cubic J) (B : ℕ) (m : Index J) (a : Row J) : Prop :=
  (∀ j r, |a j r| ≤ (B:ℤ)) ∧
  (∀ v : Index J → ℝ, run a 0 2 v = 0 → (∀ j, |v j| ≤ |v m|) → v m = 0) ∧
  ∀ (t : ℝ) (x : J → ℝ), Critical l c t x → run a t (x l) (vector x) = 0

def kron {α : Type} [DecidableEq α] (j i : α) : ℤ := if j = i then 1 else 0

lemma kron_bound {α : Type} [DecidableEq α] (j i : α) : |kron j i| ≤ 1 := by
  unfold kron
  split <;> simp

lemma kron_sum {α : Type} [Fintype α] [DecidableEq α] (i : α) (v : α → ℝ) :
    (∑ j, (kron j i:ℝ)*v j) = v i := by simp [kron]

lemma run_eq (a b c d : Index J → ℤ) (t X : ℝ) (v : Index J → ℝ) :
    run (fun j => ![a j,b j,c j,d j]) t X v =
      (∑ j, (a j:ℝ)*v j) + t*(∑ j, (b j:ℝ)*v j) +
      t^2*(∑ j, (c j:ℝ)*v j) + X*(∑ j, (d j:ℝ)*v j) := by
  simp only [run, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp
  ring

end PackingBound
end

/-!
## A matrix for the cubic system

Rows divisible by a variable cube use the corresponding equation,
multiplied by the remaining factors. All other rows impose X=xₗ.
At parameter zero and X=2 every row is strictly diagonally dominant.
-/

noncomputable section
namespace PackingBound

variable {J : Type} [Fintype J] [DecidableEq J] {l : J} {c : Cubic J} {B : ℕ}

lemma scalar_row (l : J) (c : Cubic J) (B : ℕ) (m : Index J)
    (s : Multiset (Option J)) (hm : m.val = none ::ₘ s) :
    ∃ a, GoodRow l c (1+B) m a := by
  have hs : (some l ::ₘ s).card = total J := by
    rw [← m.prop,hm]
    simp
  let u : Index J := Sym.mk _ hs
  let a : Row J := fun j => ![-kron j u,0,0,kron j m]
  have hr (t X : ℝ) (v : Index J → ℝ) : run a t X v = -v u + X*v m := by
    unfold a
    rw [run_eq (fun j => -kron j u) (fun _ => 0) (fun _ => 0) (fun j => kron j m)]
    simp [kron_sum, Finset.sum_neg_distrib]
  refine ⟨a,?_,?_,?_⟩
  · intro j r
    have h₁ := kron_bound j u
    have h₂ := kron_bound j m
    fin_cases r <;> simp [a] <;> omega
  · intro v he hmax
    rw [hr] at he
    have h := hmax u
    rw [show v u = 2*v m by linarith, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
    exact abs_eq_zero.mp (by linarith [abs_nonneg (v m)])
  intro t x _
  rw [hr]
  change -val x u.val + x l*val x m.val = 0
  rw [hm]
  simp [u,val,Y]

lemma cubic_row (l : J) (c : Cubic J) (hc : ∀ i a, |c i a| ≤ (B:ℤ))
    (m : Index J) (i : J) (s : Multiset (Option J))
    (hm : m.val = some i ::ₘ some i ::ₘ some i ::ₘ s) :
    ∃ a, GoodRow l c (1+Fintype.card (Triple J)*B) m a := by
  have hs (a : Triple J) : (pref s a).card = total J := by
    rw [← m.prop,hm]
    simp [pref]
  let u : Triple J → Index J := fun a => Sym.mk _ (hs a)
  let w := u (some i,none,none)
  let d := fun j => if i = l then kron j w else 0
  let e := fun j => ∑ a, c i a * kron j (u a)
  let A : Row J := fun j => ![kron j m,d j,e j,0]
  have he (j : Index J) : |e j| ≤ ((Fintype.card (Triple J)*B:ℕ):ℤ) := by
    apply sum_abs
    intro a
    simp only [kron]
    split <;> simp [hc]
  have hr (t X : ℝ) (v : Index J → ℝ) :
      run A t X v = v m + t*(if i = l then v w else 0) +
        t^2*(∑ a, (c i a:ℝ)*v (u a)) := by
    have hd : (∑ j, (d j:ℝ)*v j) = if i = l then v w else 0 := by
      by_cases h : i = l <;> simp [d,h,kron_sum]
    have h₁ : (∑ j, (e j:ℝ)*v j) = ∑ a, (c i a:ℝ)*v (u a) := by
      simp only [e,Int.cast_sum,Finset.sum_mul,Int.cast_mul]
      rw [Finset.sum_comm]
      simp_rw [mul_assoc, ← Finset.mul_sum, kron_sum]
    unfold A
    rw [run_eq (fun j => kron j m) d e (fun _ => 0)]
    simp [hd,h₁,kron_sum]
  refine ⟨A,?_,?_,?_⟩
  · intro j r
    have hd : |d j| ≤ 1 := by unfold d; split; exact kron_bound _ _; simp
    have hk := kron_bound j m
    have ht := he j
    fin_cases r
    · change |kron j m| ≤ _
      omega
    · change |d j| ≤ _
      omega
    · change |e j| ≤ _
      omega
    · change |(0:ℤ)| ≤ _
      rw [abs_zero]
      positivity
  · intro v eq _
    simpa [hr] using eq
  intro t x ht
  rw [hr]
  have hval (a : Triple J) : vector x (u a) = term a x * val x s := val_pref _ _ _
  have hm' : vector x m = x i^3*val x s := by
    change val x m.val = _
    rw [hm]
    simp [val,Y]
    ring
  have hw : vector x w = x i * val x s := by
    unfold w
    rw [hval]
    simp [term,Y]
  rw [hm',hw]
  simp_rw [hval, ← mul_assoc, ← Finset.sum_mul]
  rw [show (if i = l then x i*val x s else 0) = (if i = l then x i else 0)*val x s by
    split <;> simp]
  linear_combination val x s * ht i

lemma make_matrix (l : J) (c : Cubic J) (hc : ∀ i a, |c i a| ≤ (B:ℤ)) :
    ∃ A : Four (Index J), (∀ i j a, |A i j a| ≤ ((1+Fintype.card (Triple J)*B:ℕ):ℤ)) ∧
      (pencil A 0 2).det ≠ 0 ∧
      ∀ t x, Critical l c t x → (pencil A t (x l)).det = 0 := by
  have hrow (m : Index J) : ∃ a, GoodRow l c (1+Fintype.card (Triple J)*B) m a := by
    rcases index_split m with ⟨s,hs⟩|⟨i,s,hs⟩
    · exact scalar_row l c _ m s hs
    · exact cubic_row l c hc m i s hs
  choose A ha using hrow
  refine ⟨A,fun i => (ha i).1,?_,?_⟩
  · intro he
    obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
    obtain ⟨m,_,hm⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|)
      ⟨j,Finset.mem_univ _⟩
    have hzero := (ha m).2.1 v (congrFun he m) (fun i => hm i (Finset.mem_univ _))
    have h := hm j (Finset.mem_univ _)
    rw [hzero,abs_zero] at h
    exact hj (abs_nonpos_iff.mp h)
  intro t x ht
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨vector x,vector_ne _,funext
    (fun i => (ha i).2.2 t x ht)⟩

end PackingBound
end

/-!
## Quadratic constraints and the penalty derivative
-/

noncomputable section
namespace PackingBound

abbrev Quad (J : Type) := Option J → Option J → ℤ

variable {J C : Type} [Fintype J] [DecidableEq J] [Fintype C]

def Q (A : Quad J) (x : J → ℝ) :=
  ∑ p, ∑ q, (A p q:ℝ)*Y x p*Y x q

def grad (A : Quad J) (i : J) (x : J → ℝ) :=
  ∑ r, ((A (some i) r + A r (some i):ℤ):ℝ)*Y x r

def move (x : J → ℝ) (i : J) (t : ℝ) (j : J) := x j + if j = i then t else 0

omit [Fintype J] in
lemma move_zero (x : J → ℝ) (i : J) : move x i 0 = x := by ext; simp [move]

omit [Fintype J] in
lemma dmove (x : J → ℝ) (i j : J) :
    HasDerivAt (fun t => move x i t j) (if j = i then 1 else 0) 0 := by
  by_cases e : j = i
  · simpa [move,e] using (hasDerivAt_id' (0:ℝ)).const_add (x i)
  simpa [move,e] using hasDerivAt_const (0:ℝ) (x j)

omit [Fintype J] in
lemma dY (x : J → ℝ) (i : J) (j : Option J) :
    HasDerivAt (fun t => Y (move x i t) j) (if j = some i then 1 else 0) 0 := by
  cases j with
  | none => exact hasDerivAt_const _ _
  | some j => simpa [Y] using dmove x i j

lemma dQ (A : Quad J) (i : J) (x : J → ℝ) :
    HasDerivAt (fun t => Q A (move x i t)) (grad A i x) 0 := by
  let d := fun p : Option J => if p = some i then (1:ℝ) else 0
  have hd : HasDerivAt (fun t => Q A (move x i t))
      (∑ p, ∑ q, ((A p q:ℝ)*d p*Y x q+(A p q:ℝ)*Y x p*d q)) 0 := by
    apply HasDerivAt.fun_sum
    intro p _
    apply HasDerivAt.fun_sum
    intro q _
    simpa only [move_zero,d] using (((dY x i p).const_mul (A p q:ℝ)).fun_mul (dY x i q))
  convert! hd using 1
  simp only [grad,Int.cast_add,add_mul,Finset.sum_add_distrib]
  congr 1
  · simp [d, mul_ite,ite_mul]
  · simp [d,mul_ite]

omit [DecidableEq J] in
lemma contQ (A : Quad J) : Continuous (Q A) := by
  have h (i : Option J) : Continuous (fun x : J → ℝ => Y x i) := by
    cases i <;> simp [Y] <;> fun_prop
  unfold Q
  fun_prop

def hinge (x : ℝ) := (max x 0)^2

lemma dhinge (x : ℝ) :
    HasDerivAt hinge (if 0 < x then 2*x else 0) x := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · rw [if_neg (not_lt.mpr h.le)]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy
    simp [hinge,max_eq_right hy.le]
  · rw [if_neg (lt_irrefl _),hasDerivAt_iff_tendsto_slope_zero]
    have e : (fun t : ℝ => t⁻¹ • (hinge (0+t) - hinge 0)) = fun t => max t 0 := by
      funext t
      rcases le_or_gt t 0 with ht|ht
      · simp [hinge,max_eq_right ht]
      simp [hinge,max_eq_left ht.le, pow_two, ht.ne']
    rw [e]
    have hc : ContinuousWithinAt (fun t : ℝ => max t 0) {0}ᶜ 0 := by fun_prop
    simpa only [max_self] using hc.tendsto
  · rw [if_pos h]
    have hd : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
      simpa using (hasDerivAt_id' x).fun_pow 2
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y hy
    simp [hinge,max_eq_left hy.le]

def active (A : C → Quad J) (x : J → ℝ) (a : C) : Bool := decide (0 < Q (A a) x)

def cubic (A : C → Quad J) (mask : C → Bool) : Cubic J :=
  fun i t => ∑ a, if mask a then
    A a t.1 t.2.1 * (A a (some i) t.2.2 + A a t.2.2 (some i)) else 0

omit [DecidableEq J] in
lemma cubic_expand (A : C → Quad J) (mask : C → Bool) (x : J → ℝ) (i : J) :
    (∑ a, if mask a then Q (A a) x * grad (A a) i x else 0) =
      ∑ t : Triple J, (cubic A mask i t:ℝ)*term t x := by
  simp only [cubic,Int.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Triple J)))]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : mask a = true
  · simp only [ha, if_true, Int.cast_mul,Q,grad,Fintype.sum_prod_type,term,
      Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro r _
    ring
  simp [ha]

omit [DecidableEq J] [Fintype J] in
lemma cubic_bound {A : C → Quad J} (ha : ∀ a p q, |A a p q| ≤ 8)
    (mask : C → Bool) (i : J) (t : Triple J) :
    |cubic A mask i t| ≤ ((Fintype.card C*128:ℕ):ℤ) := by
  apply sum_abs
  intro a
  split
  · rw [abs_mul]
    exact (mul_le_mul (ha _ _ _) ((abs_add_le _ _).trans (add_le_add (ha _ _ _) (ha _ _ _)))
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  norm_num

end PackingBound
end

noncomputable section
namespace PackingBound

variable {J C : Type} [Fintype J] [DecidableEq J] [Fintype C]

def cost (A : C → Quad J) (x : J → ℝ) := ∑ a, hinge (Q (A a) x)
def reg (x : J → ℝ) := (∑ j, x j^4)/2

def objective (l : J) (A : C → Quad J) (s : ℝ) (x : J → ℝ) :=
  cost A x + s*x l^2 + s^2*reg x

def Feasible (A : C → Quad J) (x : J → ℝ) := ∀ a, Q (A a) x ≤ 0

omit [DecidableEq J] in
lemma cost_nn (A : C → Quad J) (x : J → ℝ) : 0 ≤ cost A x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq J] in
lemma reg_nn (x : J → ℝ) : 0 ≤ reg x := by
  unfold reg
  positivity

omit [DecidableEq J] in
lemma cost_zero {A : C → Quad J} {x : J → ℝ} : cost A x = 0 ↔ Feasible A x := by
  unfold cost Feasible hinge
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp

omit [DecidableEq J] in
lemma cont_cost (A : C → Quad J) : Continuous (cost A) := by
  unfold cost hinge
  apply continuous_finsetSum
  exact fun _ _ => ((contQ _).max continuous_const).pow _

omit [DecidableEq J] in
lemma cont_obj (l : J) (A : C → Quad J) (s : ℝ) :
    Continuous (objective l A s) := by
  have := cont_cost A
  unfold objective reg
  fun_prop

lemma dcost (A : C → Quad J) (x : J → ℝ) (i : J) :
    HasDerivAt (fun t => cost A (move x i t))
      (2*(∑ a : Triple J, (cubic A (active A x) i a:ℝ)*term a x)) 0 := by
  rw [← cubic_expand,Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro a _
  have h := (dhinge (Q (A a) (move x i 0))).comp (0:ℝ) (dQ (A a) i x)
  rw [move_zero] at h
  convert! h using 1
  simp only [active,decide_eq_true_eq]
  split <;> ring

omit [Fintype C] in
lemma dreg (x : J → ℝ) (i : J) :
    HasDerivAt (fun t => reg (move x i t)) (2*x i^3) 0 := by
  have h := (HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (dmove x i j).fun_pow 4)).div_const 2
  convert! h using 1
  simp [move_zero,mul_ite]
  ring

lemma crit (l : J) (A : C → Quad J) {x : J → ℝ} {s : ℝ}
    (hs : 0 < s) (hx : IsLocalMin (objective l A s) x) :
    Critical l (cubic A (active A x)) s⁻¹ x := by
  intro i
  have hm : Tendsto (move x i) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (move x i) := by
      apply continuous_pi
      intro j
      by_cases e : j = i <;> simp [move,e] <;> fun_prop
    simpa only [move_zero] using hc.tendsto 0
  have hmin : IsLocalMin (fun t => objective l A s (move x i t)) 0 := by
    filter_upwards [hm.eventually hx] with t ht
    simpa only [move_zero] using ht
  have he := hmin.hasDerivAt_eq_zero
    (((dcost A x i).fun_add (((dmove x i l).fun_pow 2).const_mul s)).fun_add
      ((dreg x i).const_mul (s^2)))
  norm_num [move_zero] at he
  apply mul_left_cancel₀ (show (2:ℝ)*s^2 ≠ 0 by positivity)
  field_simp
  by_cases h : i = l
  · subst i
    simp at he ⊢
    linarith
  · simp [h,Ne.symm h] at he ⊢
    linarith

lemma critical_bound (l : J) {A : C → Quad J} (ha : ∀ a p q, |A a p q| ≤ 8)
    {s : ℕ → ℝ} {y : ℕ → J → ℝ} {x : J → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (hs' : ∀ i, 0 < s i)
    (hy : Tendsto y atTop (𝓝 x))
    (he : ∀ᶠ i in atTop, IsLocalMin (objective l A (s i)) (y i)) :
    Small (Fintype.card (Index J))
      (height (Fintype.card (Index J)) (1+Fintype.card (Triple J)*(Fintype.card C*128))) (x l) := by
  have hh : ∃ᶠ i in atTop, ∃ m : C → Bool, Critical l (cubic A m) (s i)⁻¹ (y i) :=
    (he.mono fun i hi => ⟨_,crit l A (hs' i) hi⟩).frequently
  obtain ⟨m,hm⟩ := frequently_exists.mp hh
  obtain ⟨M,hM,hn,hv⟩ := make_matrix l _ (cubic_bound ha m)
  exact det_small hM ⟨2,hn⟩ hs hs' (tendsto_pi_nhds.mp hy l) (hm.mono fun i hi => hv _ _ hi)

end PackingBound
end

/-!
## Removing the penalty

For s tending to zero through positive values, first the violations
vanish, then comparison with any feasible point bounds the limit of
the squared side. The fourth powers have the smaller weight s².
-/

open Set
noncomputable section
namespace PackingBound

variable {J C : Type} [Fintype J] [DecidableEq J] [Fintype C]

lemma optimum (l : J) {A : C → Quad J} (ha : ∀ a p q, |A a p q| ≤ 8)
    {S : Set (J → ℝ)} (hc : IsCompact S)
    (w : J → ℝ) (hw : w ∈ S) (hf : Feasible A w) :
    ∃ x ∈ S, Feasible A x ∧ (∀ y ∈ S, Feasible A y → x l^2 ≤ y l^2) ∧
      (x ∈ interior S → Small (Fintype.card (Index J))
        (height (Fintype.card (Index J)) (1+Fintype.card (Triple J)*(Fintype.card C*128))) (x l)) := by
  let s := fun i : ℕ => (1:ℝ)/(i+1)
  have hmin (i : ℕ) : ∃ u ∈ S, IsMinOn (objective l A (s i)) S u :=
    hc.exists_isMinOn ⟨w,hw⟩ (cont_obj l A _).continuousOn
  choose u hu he using hmin
  obtain ⟨x,hx,φ,hφ,ht⟩ := hc.tendsto_subseq hu
  let v := u ∘ φ
  let t := s ∘ φ
  have hpos (i : ℕ) : 0 < t i := by simp [t,s]; positivity
  have hs : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have cmp (i : ℕ) (y : J → ℝ) (hy : y ∈ S) (hfy : Feasible A y) :
      cost A (v i) + t i*(v i l)^2 ≤ t i*(y l)^2 + t i^2*reg y := by
    have h : objective l A (t i) (v i) ≤ objective l A (t i) y := he (φ i) hy
    unfold objective at h
    rw [cost_zero.mpr hfy,zero_add] at h
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (reg_nn _))) h
  refine ⟨x,hx,cost_zero.mp ?_,?_,?_⟩
  · have hm := (hs.mul_const (w l^2)).add ((hs.pow 2).mul_const (reg w))
    rw [zero_mul,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero] at hm
    apply le_antisymm _ (cost_nn _ _)
    exact le_of_tendsto_of_tendsto ((cont_cost A).continuousAt.tendsto.comp ht) hm
      (Eventually.of_forall fun i => le_trans
        (le_add_of_nonneg_right (mul_nonneg (hpos i).le (sq_nonneg _))) (cmp i _ hw hf))
  · intro y hy hfy
    have hm := (hs.mul_const (reg y)).const_add (y l^2)
    rw [zero_mul,add_zero] at hm
    apply le_of_tendsto_of_tendsto ((tendsto_pi_nhds.mp ht l).pow 2) hm
    apply Eventually.of_forall
    intro i
    change v i l ^ 2 ≤ y l ^ 2 + t i * reg y
    apply le_of_mul_le_mul_left _ (hpos i)
    rw [mul_add,← mul_assoc (t i) (t i),← pow_two]
    exact le_trans (le_add_of_nonneg_left (cost_nn _ _)) (cmp i y hy hfy)
  intro hi
  apply critical_bound l ha hs hpos ht
  filter_upwards [ht.eventually (isOpen_interior.eventually_mem hi)] with i hvi
  exact (he (φ i)).isLocalMin (mem_interior_iff_mem_nhds.mp hvi)

end PackingBound
end

/-!
## Unit disks in a square
-/

noncomputable section
namespace PackingBound

variable {J : Type} [Fintype J] [DecidableEq J]

def outer (i j : Option J) : Quad J :=
  fun p q => kron p i * kron q j

def gap (i j : J) : Quad J := fun p q =>
  (kron p (some i)-kron p (some j))*(kron q (some i)-kron q (some j))

lemma q_outer (i j : Option J) (x : J → ℝ) :
    Q (outer i j) x = Y x i*Y x j := by
  simp [Q,outer,kron,ite_mul,mul_ite]

lemma q_gap (i j : J) (x : J → ℝ) : Q (gap i j) x = (x i-x j)^2 := by
  have he : (∑ q, (((kron q (some i)-kron q (some j):ℤ):ℝ)*Y x q)) = x i-x j := by
    simp only [Int.cast_sub,sub_mul,Finset.sum_sub_distrib,kron_sum,Y]
  unfold Q gap
  simp only [Int.cast_mul]
  rw [pow_two,← he,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  ring

omit [DecidableEq J] in
lemma q_sub (A B : Quad J) (x : J → ℝ) : Q (A-B) x = Q A x - Q B x := by
  simp only [Q,Pi.sub_apply,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]

omit [DecidableEq J] in
lemma q_four (A : Quad J) (x : J → ℝ) :
    Q (fun p q => 4*A p q) x = 4*Q A x := by
  simp only [Q,Int.cast_mul,Int.cast_ofNat,Finset.mul_sum,mul_assoc]

omit [Fintype J] in
lemma outer_small (i j p q : Option J) : |outer i j p q| ≤ 1 := by
  unfold outer
  rw [abs_mul]
  exact (mul_le_mul (kron_bound _ _) (kron_bound _ _) (abs_nonneg _) zero_le_one).trans_eq
    (by norm_num)

omit [Fintype J] in
lemma gap_small (i j : J) (p q : Option J) : |gap i j p q| ≤ 1 := by
  have e (a : Option J) : |kron a (some i)-kron a (some j)| ≤ 1 := by
    unfold kron
    split_ifs <;> norm_num
  rw [gap,abs_mul]
  exact (mul_le_mul (e _) (e _) (abs_nonneg _) zero_le_one).trans_eq (by norm_num)

abbrev Rule (n : ℕ) := (Fin n × Bool) ⊕ (Fin n × Bool) ⊕ (Fin n × Fin n)

variable {n : ℕ}

def rules (n : ℕ) : Rule n → Quad (Coord n)
  | .inl i => outer none none - outer (some (some i)) none
  | .inr (.inl i) => outer (some (some i)) none + outer none none - outer (some none) none
  | .inr (.inr (i,j)) =>
    if i = j then 0 else
    (fun p q => 4*outer none none p q) -
      gap (some (i,false)) (some (j,false)) - gap (some (i,true)) (some (j,true))

lemma rules_small (n : ℕ) (r : Rule n) (p q : Option (Coord n)) :
    |rules n r p q| ≤ 8 := by
  have h := outer_small none none p q
  rcases r with i|i|⟨i,j⟩
  · have hi := outer_small (some (some i)) none p q
    simp only [rules,Pi.sub_apply]
    simp only [abs_le] at *
    omega
  · have hi := outer_small (some (some i)) none p q
    have hj := outer_small (some none) none p q
    simp only [rules,Pi.sub_apply,Pi.add_apply]
    simp only [abs_le] at *
    omega
  · by_cases he : i = j
    · simp [rules,he]
    have hi := gap_small (some (i,false)) (some (j,false)) p q
    have hj := gap_small (some (i,true)) (some (j,true)) p q
    simp only [rules,if_neg he,Pi.sub_apply]
    simp only [abs_le] at *
    omega

omit [DecidableEq J] in
lemma q_add (A B : Quad J) (x : J → ℝ) : Q (A+B) x = Q A x + Q B x := by
  simp only [Q,Pi.add_apply,Int.cast_add,add_mul,Finset.sum_add_distrib]

lemma fits_iff (x : Coord n → ℝ) : Feasible (rules n) x ↔ Fits x := by
  constructor
  · intro h
    constructor
    · intro i
      have h₁ := h (.inl i)
      have h₂ := h (.inr (.inl i))
      simp [rules,q_sub,q_add,q_outer,Y] at h₁ h₂
      exact ⟨by linarith,by linarith⟩
    intro i j hij
    have he := h (.inr (.inr (i,j)))
    simp only [rules,if_neg hij,q_sub,q_four,q_outer,q_gap,Y] at he
    linarith
  intro h r
  rcases r with i|i|⟨i,j⟩
  · simp [rules,q_sub,q_outer,Y]
    linarith [(h.1 i).1]
  · simp [rules,q_sub,q_add,q_outer,Y]
    linarith [(h.1 i).2]
  · by_cases he : i = j
    · simp [rules,he,Q]
    simp only [rules,if_neg he,q_sub,q_four,q_outer,q_gap,Y]
    linarith [h.2 i j he]

lemma size_coord (n : ℕ) : Fintype.card (Coord n) = size n := by
  simp [Coord,size,mul_comm]

lemma size_rule (n : ℕ) : Fintype.card (Rule n) = n*n+4*n := by
  simp [Rule]
  ring

lemma size_index (n : ℕ) : Fintype.card (Index (Coord n)) = degreeBound n := by
  unfold Index total degreeBound
  rw [Sym.card_sym_eq_choose,Fintype.card_option,size_coord]
  congr 1
  omega

lemma size_entry (n : ℕ) :
    1+Fintype.card (Triple (Coord n))*(Fintype.card (Rule n)*128) = entryBound n := by
  rw [size_rule,entryBound]
  simp [Triple,Coord,size]
  ring

end PackingBound
end

noncomputable section
namespace PackingBound

variable {n : ℕ}

def rowPacking (n : ℕ) : Coord n → ℝ
  | none => 2*n
  | some (i,false) => 1+2*i.val
  | some (_,true) => 1

lemma row_fits (n : ℕ) : Fits (rowPacking n) := by
  constructor
  · rintro ⟨i,b⟩
    have hi : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
    cases b <;> simp only [rowPacking] <;> constructor <;> linarith
  intro i j hij
  simp only [rowPacking,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero]
  rcases lt_or_gt_of_ne (show i.val ≠ j.val by omega) with h|h
  · have h' : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
    nlinarith
  have h' : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast h
  nlinarith

lemma side_pos (hn : 0 < n) {x : Coord n → ℝ} (hx : Fits x) : 0 < x none := by
  obtain ⟨h,h'⟩ := hx.1 (⟨0,hn⟩,true)
  linarith

def box (n : ℕ) : Set (Coord n → ℝ) := Set.Icc (fun _ => -(2*(n:ℝ)+2)) (fun _ => 2*n+2)

lemma inside (hn : 0 < n) {x : Coord n → ℝ} (hx : Fits x) (hs : x none ≤ 2*n) :
    x ∈ interior (box n) := by
  apply mem_interior_iff_mem_nhds.mpr
  have hb (i : Coord n) : x i ∈ Ioo (-(2*(n:ℝ)+2)) (2*n+2) := by
    cases i with
    | none => exact ⟨by linarith [side_pos hn hx],by linarith⟩
    | some i =>
      obtain ⟨h,h'⟩ := hx.1 i
      exact ⟨by linarith,by linarith⟩
  have hu : ∀ᶠ y in 𝓝 x, ∀ i, y i ∈ Ioo (-(2*(n:ℝ)+2)) (2*n+2) :=
    eventually_all.mpr fun i =>
      (continuous_apply i).continuousAt.eventually (isOpen_Ioo.eventually_mem (hb i))
  exact hu.mono fun y hy => ⟨fun i => (hy i).1.le,fun i => (hy i).2.le⟩

lemma packing (n : ℕ) (hn : 0 < n) : ∃ x : Coord n → ℝ,
    Fits x ∧ (∀ y : Coord n → ℝ, Fits y → x none ≤ y none) ∧
      x none ≤ 2*n ∧ Small (degreeBound n) (heightBound n) (x none) := by
  have hw := interior_subset (inside hn (row_fits n) le_rfl)
  obtain ⟨x,_,hx,hmin,hs⟩ := optimum (none : Coord n) (rules_small n)
    (isCompact_Icc : IsCompact (box n)) _ hw ((fits_iff _).mpr (row_fits n))
  have hf := (fits_iff x).mp hx
  have hp := side_pos hn hf
  have he : x none ≤ 2*n := by
    have h : x none ^ 2 ≤ (2*(n:ℝ))^2 := hmin _ hw ((fits_iff _).mpr (row_fits n))
    nlinarith
  specialize hs (inside hn hf he)
  rw [size_index,size_entry] at hs
  refine ⟨x,hf,?_,he,hs⟩
  intro y hy
  rcases le_total (2*(n:ℝ)) (y none) with hh|hh
  · exact he.trans hh
  have hm := hmin y (interior_subset (inside hn hy hh)) ((fits_iff _).mpr hy)
  nlinarith [side_pos hn hy]

end PackingBound
end

/-!
## Isolating the root

We first bound nonzero roots away from zero. This will be used
on a polynomial for differences, so its constant term may vanish.
-/

noncomputable section
namespace PackingBound

lemma real_sum (q : ℤ[X]) (x : ℝ) :
    aeval x q = ∑ i ∈ Finset.range (q.natDegree+1), (q.coeff i:ℝ)*x^i := by
  simp only [aeval_eq_sum_range,zsmul_eq_mul]

lemma root_size {D H : ℕ} {x : ℝ} (hx : x ≠ 0)
    (q : ℤ[X]) (hq : q ≠ 0) (hr : aeval x q = 0) (hd : q.natDegree ≤ D)
    (hc : ∀ i, |q.coeff i| ≤ (H:ℤ)) :
    1 ≤ ((D:ℝ)*H+1)*|x| := by
  by_cases h : q.coeff 0 = 0
  · have he := divX_mul_X_add q
    rw [h,map_zero,add_zero] at he
    have hn : q.divX ≠ 0 := by
      intro hz
      rw [hz,zero_mul] at he
      exact hq he.symm
    have hroot : aeval x q.divX = 0 := by
      apply (mul_eq_zero.mp _).resolve_right hx
      simpa only [map_mul,aeval_X,hr] using congrArg (aeval x) he
    have hpos : 0 < q.natDegree := by
      by_contra! hz
      exact hq ((eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hz)).trans
        (by rw [h,map_zero]))
    exact root_size hx q.divX hn hroot (natDegree_divX_le.trans hd)
      (fun i => by rw [coeff_divX]; exact hc _)
  rcases le_total 1 |x| with ha|ha
  · rw [add_mul,one_mul]
    exact ha.trans (le_add_of_nonneg_left (by positivity))
  rw [real_sum,Finset.sum_range_succ',pow_zero,mul_one] at hr
  have hb : 1 ≤ |(q.coeff 0:ℝ)| := by exact_mod_cast Int.one_le_abs h
  rw [eq_neg_of_add_eq_zero_right hr,abs_neg] at hb
  apply hb.trans
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (g := fun _ => (H:ℝ)*|x|) ?_).trans
  · simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (Nat.cast_nonneg H)).trans
      (le_add_of_nonneg_right zero_le_one)
  intro i _
  rw [abs_mul,abs_pow]
  exact mul_le_mul (by exact_mod_cast hc (i+1))
    (pow_le_of_le_one (abs_nonneg _) ha (Nat.succ_ne_zero i)) (by positivity) (by positivity)
termination_by q.natDegree
decreasing_by rw [natDegree_divX_eq_natDegree_tsub_one]; omega

end PackingBound
end

noncomputable section
namespace PackingBound

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma eigen_small {B : ι → ι → ℤ} {E : ℕ} (hb : ∀ i j, |B i j| ≤ (E:ℤ))
    {a : ℤ} (ha : a ≠ 0) (ha' : |a| ≤ (E:ℤ)) {x : ℝ} {v : ι → ℝ} (hv : v ≠ 0)
    (he : ∀ i, (∑ j, (B i j:ℝ)*v j) = (a:ℝ)*x*v i) :
    Small (Fintype.card ι) (height (Fintype.card ι) E) x := by
  let A : Four ι := fun i j => ![B i j,0,0,if i = j then -a else 0]
  have hc (i j : ι) (r : Fin 4) : |A i j r| ≤ (E:ℤ) := by
    fin_cases r <;> simp [A,hb]
    split <;> simp [ha']
  have eq (t u : ℝ) (w : ι → ℝ) (i : ι) :
      (pencil A t u).mulVec w i = (∑ j, (B i j:ℝ)*w j) - (a:ℝ)*u*w i := by
    simp [mulVec,dotProduct,pencil,A,add_mul,mul_ite,ite_mul,Finset.sum_add_distrib]
    ring
  let N := Fintype.card ι
  let L : ℝ := N*E+1
  have hL : 0 < L := by unfold L; positivity
  have hn : (pencil A 0 L).det ≠ 0 := by
    intro hs
    obtain ⟨w,hw,hw'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hs
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => |w i|)
      ⟨j,Finset.mem_univ _⟩
    have hp : 0 < |w i| := (abs_pos.mpr (show w j ≠ 0 from hj)).trans_le (hi j (Finset.mem_univ _))
    have h : (∑ k, (B i k:ℝ)*w k) = (a:ℝ)*L*w i := by
      apply sub_eq_zero.mp
      rw [← eq 0,hw',Pi.zero_apply]
    have hu : 1 ≤ |(a:ℝ)| := by exact_mod_cast Int.one_le_abs ha
    have hf : L*|w i| ≤ (N:ℝ)*E*|w i| := by
      calc
        _ ≤ |(a:ℝ)| * L*|w i| := by gcongr; exact le_mul_of_one_le_left hL.le hu
        _ = |(a:ℝ)*L*w i| := by rw [abs_mul,abs_mul,abs_of_pos hL]
        _ ≤ ∑ _k : ι, (E:ℝ)*|w i| := by
          rw [← h]
          apply (Finset.abs_sum_le_sum_abs _ _).trans
          apply Finset.sum_le_sum
          intro k hk
          rw [abs_mul]
          exact mul_le_mul (by exact_mod_cast hb i k) (hi k hk) (abs_nonneg _) (by positivity)
        _ = _ := by simp [N,mul_assoc]
    unfold L at hf
    linarith
  have hs : ∀ t, (pencil A t x).det = 0 := by
    intro t
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨v,hv,funext fun i => ?_⟩
    rw [eq,he,sub_self,Pi.zero_apply]
  exact det_small hc ⟨L,hn⟩ tendsto_one_div_add_atTop_nhds_zero_nat
    (fun i => by positivity) (tendsto_const_nhds (x := x))
    (Eventually.frequently (Eventually.of_forall fun i => hs _))

end PackingBound
end

noncomputable section
namespace PackingBound

def companion (p : ℤ[X]) (i j : Fin p.natDegree) : ℤ :=
  if i.val+1 < p.natDegree then
    if j.val = i.val+1 then p.leadingCoeff else 0
  else -p.coeff j.val

lemma companion_eq {p : ℤ[X]} {x : ℝ} (hx : aeval x p = 0) (i : Fin p.natDegree) :
    (∑ j, (companion p i j:ℝ)*x^j.val) = (p.leadingCoeff:ℝ)*x*x^i.val := by
  by_cases hi : i.val+1 < p.natDegree
  · let k : Fin p.natDegree := ⟨i.val+1,hi⟩
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · simp [companion,hi,k,pow_succ]
      ring
    intro j _ hj
    have h : j.val ≠ i.val+1 := fun he => hj (Fin.ext he)
    simp [companion,hi,h]
  have hi' : p.natDegree = i.val+1 := by omega
  simp only [companion,if_neg hi,Int.cast_neg,neg_mul,Finset.sum_neg_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun j => (p.coeff j:ℝ)*x^j)]
  rw [real_sum,Finset.sum_range_succ,coeff_natDegree] at hx
  rw [neg_eq_of_add_eq_zero_right hx,congrArg (fun n : ℕ => x^n) hi',pow_succ]
  ring

lemma diff_small {p : ℤ[X]} {H : ℕ} (hp : p ≠ 0) (hc : ∀ i, |p.coeff i| ≤ (H:ℤ))
    {x y : ℝ} (hx : aeval x p = 0) (hy : aeval y p = 0) :
    Small (p.natDegree*p.natDegree) (height (p.natDegree*p.natDegree) (2*H)) (x-y) := by
  have hl : |p.leadingCoeff| ≤ (H:ℤ) := hc _
  have hpos : 0 < p.natDegree := by
    by_contra! hz
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hz),aeval_C] at hx
    have hn : p.coeff 0 = 0 := by simpa using hx
    exact hp ((eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hz)).trans (by rw [hn,map_zero]))
  let I := Fin p.natDegree × Fin p.natDegree
  let v : I → ℝ := fun i => x^i.1.val*y^i.2.val
  let B : I → I → ℤ := fun i j =>
    (if i.2 = j.2 then companion p i.1 j.1 else 0) -
      (if i.1 = j.1 then companion p i.2 j.2 else 0)
  have hb (i j : I) : |B i j| ≤ ((2*H:ℕ):ℤ) := by
    have h (k l : Fin p.natDegree) : |companion p k l| ≤ (H:ℤ) := by
      unfold companion
      split_ifs <;> simp [hl,hc]
    unfold B
    apply (abs_sub _ _).trans
    rw [Nat.cast_mul,Nat.cast_ofNat,two_mul]
    gcongr <;> split <;> simp [h]
  have hv : v ≠ 0 := by
    intro he
    have h := congrFun he (⟨0,hpos⟩,⟨0,hpos⟩)
    simp [v] at h
  have he (i : I) : (∑ j, (B i j:ℝ)*v j) = (p.leadingCoeff:ℝ)*(x-y)*v i := by
    simp only [B,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_comm
      (f := fun a b => (((if i.1 = a then companion p i.2 b else 0):ℤ):ℝ)*v (a,b))]
    simp [v,ite_mul,← mul_assoc,← Finset.sum_mul,companion_eq hx]
    simp_rw [mul_right_comm _ (x^i.1.val),← Finset.sum_mul,companion_eq hy]
    ring
  have h := eigen_small hb (leadingCoeff_ne_zero.mpr hp)
    (by rw [Nat.cast_mul,Nat.cast_ofNat]; omega) hv he
  simpa [I] using h

end PackingBound
end

noncomputable section
namespace PackingBound

lemma isolate {p : ℤ[X]} {n H : ℕ} (hp : p ≠ 0) (hc : ∀ i, |p.coeff i| ≤ (H:ℤ))
    {x : ℝ} (hx : aeval x p = 0) (hl : 0 ≤ x) (hu : x ≤ 2*n) : Bracket n H p x := by
  let d := p.natDegree
  let q := denominator d H
  let m := ⌊(q:ℝ)*x⌋₊
  have hu' : (q:ℝ)*x ≤ ((q*(2*n):ℕ):ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)
  have hm : m ≤ q*(2*n) := (Nat.floor_mono hu').trans_eq (Nat.floor_natCast _)
  have h₁ : (m:ℝ) ≤ q*x := Nat.floor_le (by positivity)
  have h₂ : (q:ℝ)*x < m+1 := Nat.lt_floor_add_one _
  refine ⟨m,hm,abs_lt.mpr ⟨by linarith,by linarith⟩,?_⟩
  intro y hy he
  by_contra h
  obtain ⟨r,hr,hr',ht,ht'⟩ := diff_small hp hc hx hy
  have hb := root_size (sub_ne_zero.mpr (Ne.symm h)) r hr hr' ht ht'
  have hs : 4 ≤ (q:ℝ)*|x-y| := by
    change 4 ≤ ((4*(d*d*height (d*d) (2*H)+1):ℕ):ℝ)*|x-y|
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,Nat.cast_mul,mul_assoc]
    exact (show (4:ℝ) = 4*1 by ring).le.trans (mul_le_mul_of_nonneg_left hb (by norm_num))
  rw [← abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q),← abs_mul,mul_sub] at hs
  have hlow : |(q:ℝ)*y-m| ≤ 1 := he
  rw [abs_le] at hlow
  exact (not_lt_of_ge hs) (abs_lt.mpr ⟨by linarith,by linarith⟩)

end PackingBound
end

/-!
## Uniform bounds for the binary representation

We work over pairs (n,d), where n is positive and d is any admissible
polynomial degree. A quantity with an ExpSize bound is itself at most
singly exponential. For an ExpBits bound, its binary length is at most
singly exponential. All constants are uniform in the choice of the pair.
-/

namespace PackingBound
open OMA.S_mo_200744 Polynomial

structure Param where
  n : ℕ
  d : ℕ
  pos : 1 ≤ n
  bound : d ≤ degreeBound n

def ExpSize (f : Param → ℕ) : Prop :=
  ∃ C : ℕ, ∀ i : Param, f i ≤ 2 ^ (C * i.n)

def ExpBits (f : Param → ℕ) : Prop :=
  ∃ g : Param → ℕ, ExpSize g ∧ ∀ i, f i ≤ 2 ^ g i

variable {f g : Param → ℕ}

lemma add_bound {a b A B : ℕ} (ha : a ≤ 2^A) (hb : b ≤ 2^B) :
    a + b ≤ 2^(A+B+1) := by
  rw [pow_succ, mul_two]
  exact Nat.add_le_add
    (ha.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right A B)))
    (hb.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left B A)))

lemma const_size (k : ℕ) : ExpSize (fun _ => k) := by
  refine ⟨k, fun i => (Nat.lt_two_pow_self (n := k)).le.trans ?_⟩
  exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ i.pos)

lemma ExpSize.add (hf : ExpSize f) (hg : ExpSize g) : ExpSize (fun i => f i + g i) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b+1, fun i => (add_bound (ha i) (hb i)).trans ?_⟩
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left i.pos _)

lemma ExpSize.mul (hf : ExpSize f) (hg : ExpSize g) : ExpSize (fun i => f i * g i) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b, fun i => ?_⟩
  rw [Nat.add_mul,pow_add]
  exact Nat.mul_le_mul (ha i) (hb i)

lemma ExpSize.bits (hf : ExpSize f) : ExpBits f :=
  ⟨f,hf,fun i => (Nat.lt_two_pow_self (n := f i)).le⟩

lemma ExpBits.mul (hf : ExpBits f) (hg : ExpBits g) : ExpBits (fun i => f i * g i) := by
  obtain ⟨a,ha,fa⟩ := hf
  obtain ⟨b,hb,gb⟩ := hg
  refine ⟨_,ha.add hb,fun i => ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul (fa i) (gb i)

lemma ExpBits.add (hf : ExpBits f) (hg : ExpBits g) : ExpBits (fun i => f i + g i) := by
  obtain ⟨a,ha,fa⟩ := hf
  obtain ⟨b,hb,gb⟩ := hg
  exact ⟨_,(ha.add hb).add (const_size 1),fun i => add_bound (fa i) (gb i)⟩

lemma ExpBits.pow (hf : ExpBits f) (hg : ExpSize g) : ExpBits (fun i => f i ^ g i) := by
  obtain ⟨a,ha,fa⟩ := hf
  refine ⟨_,ha.mul hg,fun i => ?_⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left (fa i) _

lemma ExpSize.fac (hf : ExpSize f) : ExpBits (fun i => (f i).factorial) := by
  obtain ⟨a,ha,fa⟩ := hf.bits.pow hf
  exact ⟨a,ha,fun i => (Nat.factorial_le_pow _).trans (fa i)⟩

lemma n_size : ExpSize Param.n :=
  ⟨1,fun i => by rw [one_mul]; exact (Nat.lt_two_pow_self (n := i.n)).le⟩

lemma deg_size : ExpSize (fun i => degreeBound i.n) := by
  refine ⟨10,fun i => ?_⟩
  unfold degreeBound size
  have hi := i.pos
  exact (Nat.choose_lt_two_pow _ _ (by omega)).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))

lemma d_size : ExpSize Param.d := by
  obtain ⟨a,ha⟩ := deg_size
  exact ⟨a,fun i => i.bound.trans (ha i)⟩

lemma entry_size : ExpSize (fun i => entryBound i.n) := by
  have hs : ExpSize (fun i => size i.n + 1) :=
    (((const_size 2).mul n_size).add (const_size 1)).add (const_size 1)
  simp only [entryBound, pow_succ, pow_zero, one_mul]
  exact (const_size 1).add
    (((const_size 128).mul ((n_size.mul n_size).add ((const_size 4).mul n_size))).mul
      ((hs.mul hs).mul hs))

lemma height_bits : ExpBits (fun i => heightBound i.n) :=
  (deg_size.fac.mul ((const_size 4).bits.pow deg_size)).mul (entry_size.bits.pow deg_size)

def qBound (i : Param) : ℕ := denominator i.d (heightBound i.n)

lemma denominator_bits : ExpBits qBound := by
  have ds := d_size.mul d_size
  have h := (const_size 2).bits.mul height_bits
  have r := (ds.fac.mul ((const_size 4).bits.pow ds)).mul (h.pow ds)
  exact (const_size 4).bits.mul ((ds.bits.mul r).add (const_size 1).bits)

lemma numerator_bits : ExpBits (fun i => qBound i * (2*i.n) + 1) :=
  (denominator_bits.mul ((const_size 2).mul n_size).bits).add (const_size 1).bits

lemma bits_nat {a k : ℕ} (ha : a ≤ 2^k) : natBits a ≤ k+1 := by
  unfold natBits
  rw [Nat.log2_eq_log_two]
  exact Nat.add_le_add_right ((Nat.log_mono_right ha).trans_eq (Nat.log_pow (by decide) k)) _

lemma bits_int {a : ℤ} {k : ℕ} (ha : a.natAbs ≤ 2^k) : intBits a ≤ k+2 :=
  Nat.add_le_add_right (bits_nat ha) 1

/-- Reduction to lowest terms cannot increase either absolute value. -/
lemma bits_rat {a : ℤ} {q A B : ℕ} (hq : 0 < q)
    (ha : a.natAbs ≤ 2^A) (hb : q ≤ 2^B) :
    ratBits ((a:ℚ)/q) ≤ (A+2) + (B+1) := by
  rw [← Int.cast_natCast, Rat.intCast_div_eq_divInt]
  have hq' : (q:ℤ) ≠ 0 := by positivity
  cases e : Rat.divInt a q using Rat.casesOn with
  | mk' u v hv hr =>
    obtain ⟨m,hm,hu,he⟩ := Rat.divInt_num_den hq' e
    have hn := congrArg Int.natAbs he
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at hn
    have hu' := congrArg Int.natAbs hu
    rw [Int.natAbs_mul] at hu'
    rw [hu'] at ha
    rw [hn] at hb
    exact Nat.add_le_add
      (bits_int ((Nat.le_mul_of_pos_right u.natAbs (Int.natAbs_pos.mpr hm)).trans ha))
      (bits_nat ((Nat.le_mul_of_pos_right v (Int.natAbs_pos.mpr hm)).trans hb))

lemma total_bits :
    ∃ C : ℕ, ∀ (n : ℕ), 1 ≤ n → ∀ (p : ℤ[X]),
      p.natDegree ≤ degreeBound n →
      (∀ j, |p.coeff j| ≤ (heightBound n:ℤ)) →
      let q := denominator p.natDegree (heightBound n)
      ∀ m : ℕ, m ≤ q*(2*n) →
        representationBits p ((((m:ℤ)-1:ℤ):ℚ)/q) ((((m:ℤ)+1:ℤ):ℚ)/q) ≤ 2^(C*n) := by
  obtain ⟨a,ha,ha'⟩ := height_bits
  obtain ⟨b,hb,hb'⟩ := numerator_bits
  obtain ⟨c,hc,hc'⟩ := denominator_bits
  have poly := (d_size.add (const_size 1)).mul (ha.add (const_size 2))
  have rat := (hb.add (const_size 2)).add (hc.add (const_size 1))
  obtain ⟨C,hC⟩ := (poly.add rat).add rat
  refine ⟨C,fun n hn p hd hcoeff => ?_⟩
  intro q m hm
  let i : Param := ⟨n,p.natDegree,hn,hd⟩
  have hq : 0 < q := by unfold q denominator; positivity
  have hq' : q ≤ 2^c i := hc' i
  have hm' : m + 1 ≤ 2^b i := (Nat.add_le_add_right hm _).trans (hb' i)
  have hcoeff' (j : ℕ) : intBits (p.coeff j) ≤ a i + 2 := by
    apply bits_int
    have t : (p.coeff j).natAbs ≤ heightBound n := by
      apply Int.ofNat_le.mp
      rw [Int.natCast_natAbs]
      exact hcoeff j
    exact t.trans (ha' i)
  have hs := Finset.sum_le_card_nsmul (Finset.range (p.natDegree+1))
    (fun j => intBits (p.coeff j)) (a i + 2) (fun j _ => hcoeff' j)
  rw [Finset.card_range,smul_eq_mul] at hs
  have hl : ((m:ℤ)-1).natAbs ≤ 2^b i := by omega
  have hr : ((m:ℤ)+1).natAbs ≤ 2^b i := by omega
  exact (Nat.add_le_add (Nat.add_le_add hs (bits_rat hq hl hq'))
    (bits_rat hq hr hq')).trans (hC i)

lemma packing_minimum {n : ℕ} {x : Coord n → ℝ} (hn : 0 < n)
    (hx : Fits x) (hm : ∀ y : Coord n → ℝ, Fits y → x none ≤ y none) :
    IsLeast {s : ℝ | fits n s} (x none) := by
  constructor
  · refine ⟨(side_pos hn hx).le,fun i => x (some (i,false)),fun i => x (some (i,true)),
        fun i => ?_,hx.2⟩
    exact ⟨(hx.1 (i,false)).1,(hx.1 (i,false)).2,hx.1 (i,true)⟩
  · intro s hs
    obtain ⟨_,u,v,hbox,hgap⟩ := hs
    let y : Coord n → ℝ
      | none => s
      | some (i,false) => u i
      | some (i,true) => v i
    apply hm y
    refine ⟨?_,hgap⟩
    rintro ⟨i,b⟩
    cases b
    · exact ⟨(hbox i).1,(hbox i).2.1⟩
    · exact (hbox i).2.2

lemma isolates_interval {p : ℤ[X]} {z : ℝ} {m q : ℕ} (hq : 0 < q)
    (hp : p ≠ 0) (hr : aeval z p = 0) (hi : |(q:ℝ)*z-m| < 1)
    (hu : ∀ y : ℝ, aeval y p = 0 → |(q:ℝ)*y-m| ≤ 1 → y = z) :
    isolates p ((((m:ℤ)-1:ℤ):ℚ)/q) ((((m:ℤ)+1:ℤ):ℚ)/q) z := by
  have hq' : (0:ℝ) < q := by positivity
  unfold isolates
  push_cast
  rw [abs_lt] at hi
  refine ⟨hp,(div_lt_iff₀ hq').mpr ?_,(lt_div_iff₀ hq').mpr ?_,hr,?_⟩
  · linarith
  · linarith
  · intro t ht ht' he
    rw [div_lt_iff₀ hq'] at ht
    rw [lt_div_iff₀ hq'] at ht'
    exact hu t he (abs_le.mpr ⟨by linarith,by linarith⟩)

end PackingBound

open PackingBound

theorem OMA.solution : type_of% @OMA.S_mo_200744.main := by
  obtain ⟨C,hC⟩ := total_bits
  refine ⟨C,fun n hn => ?_⟩
  obtain ⟨x,hx,hm,hu,p,hp,hr,hd,hc⟩ := packing n hn
  obtain ⟨m,hb,hi,his⟩ := isolate hp hc hr (side_pos hn hx).le hu
  have hq : 0 < denominator p.natDegree (heightBound n) := by
    unfold denominator
    positivity
  exact ⟨x none,p,_,_,packing_minimum hn hx hm,isolates_interval hq hp hr hi his,
    hC n hn p hd hc m hb⟩
