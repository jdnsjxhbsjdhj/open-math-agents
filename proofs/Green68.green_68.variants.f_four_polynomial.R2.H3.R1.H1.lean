import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1

/-!
# Cap bound on quadric hypersurfaces in four-dimensional prime space

We prove `OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1.H1`: any cap `B` in
`(Fin 4 → ZMod p)` (meeting every affine line in at most 2 points) contained in the zero locus
`Q` of a nonzero polynomial `F` of total degree at most 2 satisfies `B.card ≤ 16 * p ^ 2`, and
hence `(B.card : ℝ) ≤ 16 * (p : ℝ) ^ (2 + ε)` for every `ε > 0`.

For `p = 2`, the whole space has 16 points. For odd primes `p`, Schwartz-Zippel gives
`Q.card ≤ 2 * p ^ 3`, and `F` decomposes explicitly into its homogeneous quadratic part `q`,
associated symmetric bilinear form `B_q`, linear part `ℓ`, and constant `c`, satisfying
`eval (x + t • v) F = eval x F + t * (B_q x v + ℓ v) + t ^ 2 * q v`.
We split into three geometric cases:
1. Nonzero common radical `v ∈ rad(B_q) ∩ ker(ℓ)`: `Q` is translation-invariant along `v`,
   so double counting lines in direction `v` yields `p * B.card ≤ 2 * Q.card`.
2. Nonzero `e ∈ rad(B_q)` with `ℓ e ≠ 0` (paraboloid): `ker(ℓ)` is 3-dimensional, so it
   contains a nonzero isotropic vector `v₀` of `q`; the lifted directions
   `v(x) = v₀ - (B_q x v₀ / ℓ e) • e` partition `Q` into lines, giving `p * B.card ≤ 2 * Q.card`.
3. Nondegenerate `B_q`: completing the square shifts `F` to `q(x - x₀) + c'`.
   - If `c' = 0` (cone), radial lines through `x₀` give `(p - 1) * (B.erase x₀).card ≤ 2 * Q.card`.
   - If `c' ≠ 0` (smooth quadric), for every `x ∈ Q` the tangent space `(x - x₀)⊥` is a
     3-dimensional nondegenerate quadratic space over `ZMod p`, which has exactly `p ^ 2 - 1`
     nonzero isotropic vectors. Summing the translation-invariance bound along every nonzero
     isotropic direction `v` cancels `p ^ 2 - 1` and yields `p * B.card ≤ 2 * Q.card`.
-/

namespace Green68Quadric

open Finset MvPolynomial

section CapLines

variable {p : ℕ} [Fact p.Prime]

lemma cap_subset_line_card_le_two {B S : Finset (Fin 4 → ZMod p)}
    (hB : Green68.MeetsLinesInAtMost 2 B) (hSB : S ⊆ B)
    (a v : Fin 4 → ZMod p) (hline : ∀ x ∈ S, ∃ t : ZMod p, x = a + t • v) :
    S.card ≤ 2 := by
  by_contra hlt
  have h3 : 3 ≤ S.card := by omega
  obtain ⟨s, hsS, hscard⟩ := Finset.exists_subset_card_eq h3
  refine hB s (hsS.trans hSB) hscard ?_
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, v, fun x hx => ?_⟩
  obtain ⟨t, rfl⟩ := hline x (hsS hx)
  exact ⟨t, by simp [vadd_eq_add, add_comm]⟩

omit [Fact p.Prime] in
lemma cap_rel_bound {B Q : Finset (Fin 4 → ZMod p)}
    (R : (Fin 4 → ZMod p) → (Fin 4 → ZMod p) → Prop) [DecidableRel R] (m : ℕ)
    (hlow : ∀ x ∈ B, m ≤ (Q.filter (fun y => R x y)).card)
    (hhigh : ∀ y ∈ Q, (B.filter (fun x => R x y)).card ≤ 2) :
    m * B.card ≤ 2 * Q.card := by
  have h1 : m * B.card ≤ ∑ x ∈ B, (Q.filter (fun y => R x y)).card := by
    calc
      m * B.card = ∑ _x ∈ B, m := by simp [mul_comm]
      _ ≤ ∑ x ∈ B, (Q.filter (fun y => R x y)).card := Finset.sum_le_sum hlow
  have h2 : ∑ x ∈ B, (Q.filter (fun y => R x y)).card =
      ∑ y ∈ Q, (B.filter (fun x => R x y)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have h3 : ∑ y ∈ Q, (B.filter (fun x => R x y)).card ≤ 2 * Q.card := by
    calc
      ∑ y ∈ Q, (B.filter (fun x => R x y)).card ≤ ∑ _y ∈ Q, 2 := Finset.sum_le_sum hhigh
      _ = 2 * Q.card := by simp [mul_comm]
  omega

lemma cap_foliation_bound {B Q : Finset (Fin 4 → ZMod p)}
    (hB : Green68.MeetsLinesInAtMost 2 B) (hBQ : B ⊆ Q)
    (v : (Fin 4 → ZMod p) → (Fin 4 → ZMod p))
    (hne : ∀ x ∈ Q, v x ≠ 0)
    (hinv : ∀ x ∈ Q, ∀ t : ZMod p, x + t • v x ∈ Q)
    (hconst : ∀ x ∈ Q, ∀ t : ZMod p, v (x + t • v x) = v x) :
    p * B.card ≤ 2 * Q.card := by
  classical
  let R : (Fin 4 → ZMod p) → (Fin 4 → ZMod p) → Prop :=
    fun x y => ∃ t : ZMod p, y = x + t • v x
  refine cap_rel_bound R p (fun x hx => ?_) (fun y hy => ?_)
  · have hxQ : x ∈ Q := hBQ hx
    calc
      p = (univ : Finset (ZMod p)).card := by simp [ZMod.card]
      _ ≤ (Q.filter (fun y => R x y)).card := by
          refine Finset.card_le_card_of_injOn (fun t : ZMod p => x + t • v x) ?_ ?_
          · intro t _
            exact Finset.mem_filter.mpr ⟨hinv x hxQ t, ⟨t, rfl⟩⟩
          · intro t₁ _ t₂ _ heq
            have hsub : (t₁ - t₂) • v x = 0 := by
              have h1 : t₁ • v x = t₂ • v x := add_left_cancel heq
              rw [sub_smul, h1, sub_self]
            rcases smul_eq_zero.mp hsub with ht | hv0
            · exact sub_eq_zero.mp ht
            · exact absurd hv0 (hne x hxQ)
  · refine cap_subset_line_card_le_two hB (Finset.filter_subset (fun x => R x y) B) y (v y) ?_
    intro x hx
    obtain ⟨_, t, rfl⟩ := Finset.mem_filter.mp hx
    refine ⟨-t, ?_⟩
    rw [hconst x (hBQ (Finset.mem_filter.mp hx).1) t]
    simp [neg_smul]

lemma cap_translation_bound {B Q : Finset (Fin 4 → ZMod p)}
    (hB : Green68.MeetsLinesInAtMost 2 B) (hBQ : B ⊆ Q)
    (v : Fin 4 → ZMod p) (hv : v ≠ 0)
    (hinv : ∀ x ∈ Q, ∀ t : ZMod p, x + t • v ∈ Q) :
    p * B.card ≤ 2 * Q.card :=
  cap_foliation_bound hB hBQ (fun _ => v) (fun _ _ => hv) hinv (fun _ _ _ => rfl)

end CapLines

section SchwartzZippel

variable {p : ℕ} [Fact p.Prime]

lemma card_univariate_roots_le (P : Polynomial (ZMod p)) (hP : P ≠ 0) :
    ((univ : Finset (ZMod p)).filter (fun t => P.eval t = 0)).card ≤ P.natDegree := by
  have hsub : (univ : Finset (ZMod p)).filter (fun t => P.eval t = 0) ⊆ P.roots.toFinset := by
    intro t ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def]
    exact (Finset.mem_filter.mp ht).2
  calc
    ((univ : Finset (ZMod p)).filter (fun t => P.eval t = 0)).card
        ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P

lemma finSuccEquiv_natDegree_add_leadingCoeff_totalDegree_le {n : ℕ}
    (F : MvPolynomial (Fin (n + 1)) (ZMod p)) (hF : F ≠ 0) :
    let P := MvPolynomial.finSuccEquiv (ZMod p) n F
    P.natDegree + P.leadingCoeff.totalDegree ≤ F.totalDegree := by
  intro P
  have hP : P ≠ 0 := by
    intro h0
    exact hF ((MvPolynomial.finSuccEquiv (ZMod p) n).injective (by simpa [P] using h0))
  have hL : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hne : P.leadingCoeff.support.Nonempty := MvPolynomial.support_nonempty.mpr hL
  have hdeg : ∀ m ∈ P.leadingCoeff.support,
      P.natDegree + m.sum (fun _ k => k) ≤ F.totalDegree := by
    intro m hm
    have hcoeff : F.coeff (Finsupp.cons P.natDegree m) ≠ 0 := by
      have h1 : (P.coeff P.natDegree).coeff m = F.coeff (Finsupp.cons P.natDegree m) := by
        simpa [P] using MvPolynomial.finSuccEquiv_coeff_coeff (R := ZMod p) (n := n) m F P.natDegree
      rw [← h1]
      exact MvPolynomial.mem_support_iff.mp hm
    have hmem : Finsupp.cons P.natDegree m ∈ F.support :=
      MvPolynomial.mem_support_iff.mpr hcoeff
    have hle := MvPolynomial.le_totalDegree hmem
    have hsum : (Finsupp.cons P.natDegree m).sum (fun _ k => k) =
        P.natDegree + m.sum (fun _ k => k) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
      rw [Fin.sum_univ_succ]
      simp [Finsupp.cons_zero, Finsupp.cons_succ]
    omega
  obtain ⟨m₀, hm₀⟩ := hne
  have hk : P.natDegree ≤ F.totalDegree := by
    have := hdeg m₀ hm₀
    omega
  have hLle : P.leadingCoeff.totalDegree ≤ F.totalDegree - P.natDegree := by
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun m hm => ?_
    have := hdeg m hm
    omega
  omega

lemma schwartz_zippel :
    ∀ (n : ℕ) (F : MvPolynomial (Fin n) (ZMod p)), F ≠ 0 →
      p * ((univ : Finset (Fin n → ZMod p)).filter (fun x => MvPolynomial.eval x F = 0)).card ≤
        F.totalDegree * p ^ n
  | 0, F, hF => by
      have h0 : ((univ : Finset (Fin 0 → ZMod p)).filter (fun x => MvPolynomial.eval x F = 0)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _ hev
        have hF0 : F = MvPolynomial.C (F.coeff 0) := by
          have hd : F.totalDegree = 0 := by
            rw [MvPolynomial.totalDegree]
            exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m _ => by
              have : m = 0 := by ext i; exact Fin.elim0 i
              simp [this])
          exact MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd
        rw [hF0, MvPolynomial.eval_C] at hev
        rw [hev, map_zero] at hF0
        exact hF hF0
      rw [h0]
      simp
  | n + 1, F, hF => by
      let P := MvPolynomial.finSuccEquiv (ZMod p) n F
      have hP : P ≠ 0 := by
        intro h0
        exact hF ((MvPolynomial.finSuccEquiv (ZMod p) n).injective (by simpa [P] using h0))
      let k := P.natDegree
      let L := P.leadingCoeff
      have hL : L ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
      have hdeg := finSuccEquiv_natDegree_add_leadingCoeff_totalDegree_le F hF
      have heval : ∀ (t : ZMod p) (y : Fin n → ZMod p),
          MvPolynomial.eval (Fin.cons t y) F = (P.map (MvPolynomial.eval y)).eval t := by
        intro t y
        have h1 := MvPolynomial.eval_eq_eval_mv_eval' (s := y) (y := t) (f := F)
        simpa [P] using h1
      let S := (univ : Finset (Fin (n + 1) → ZMod p)).filter (fun x => MvPolynomial.eval x F = 0)
      have hcard_eq : S.card =
          ∑ y : Fin n → ZMod p,
            ((univ : Finset (ZMod p)).filter (fun t => MvPolynomial.eval (Fin.cons t y) F = 0)).card := by
        have h1 : S.card = ((univ : Finset (ZMod p × (Fin n → ZMod p))).filter
            (fun z => MvPolynomial.eval (Fin.cons z.1 z.2) F = 0)).card := by
          refine Finset.card_bij (fun x _ => (x 0, Fin.tail x)) ?_ ?_ ?_
          · intro x hx
            rw [Finset.mem_filter] at hx ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            simpa [Fin.cons_self_tail] using hx.2
          · intro x₁ _ x₂ _ h
            have h0 : x₁ 0 = x₂ 0 := congrArg Prod.fst h
            have ht : Fin.tail x₁ = Fin.tail x₂ := congrArg Prod.snd h
            rw [← Fin.cons_self_tail x₁, ← Fin.cons_self_tail x₂, h0, ht]
          · intro z hz
            rw [Finset.mem_filter] at hz
            refine ⟨Fin.cons z.1 z.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.2⟩, ?_⟩
            ext <;> simp
        rw [h1]
        simp_rw [Finset.card_filter]
        rw [Fintype.sum_prod_type_right]
      let Z := (univ : Finset (Fin n → ZMod p)).filter (fun y => MvPolynomial.eval y L = 0)
      let U := (univ : Finset (Fin n → ZMod p)).filter (fun y => MvPolynomial.eval y L ≠ 0)
      have hsplit : S.card =
          (∑ y ∈ Z, ((univ : Finset (ZMod p)).filter (fun t => MvPolynomial.eval (Fin.cons t y) F = 0)).card) +
          (∑ y ∈ U, ((univ : Finset (ZMod p)).filter (fun t => MvPolynomial.eval (Fin.cons t y) F = 0)).card) := by
        rw [hcard_eq, ← Finset.sum_filter_add_sum_filter_not univ (fun y => MvPolynomial.eval y L = 0)]
      have hZ : ∑ y ∈ Z, ((univ : Finset (ZMod p)).filter (fun t => MvPolynomial.eval (Fin.cons t y) F = 0)).card ≤
          Z.card * p := by
        calc
          _ ≤ ∑ _y ∈ Z, p := Finset.sum_le_sum fun y _ => by
                simpa [ZMod.card] using Finset.card_filter_le (univ : Finset (ZMod p)) _
          _ = Z.card * p := by simp
      have hU : ∑ y ∈ U, ((univ : Finset (ZMod p)).filter (fun t => MvPolynomial.eval (Fin.cons t y) F = 0)).card ≤
          k * p ^ n := by
        have hstep : ∀ y ∈ U,
            ((univ : Finset (ZMod p)).filter (fun t => MvPolynomial.eval (Fin.cons t y) F = 0)).card ≤ k := by
          intro y hy
          have hLy : MvPolynomial.eval y L ≠ 0 := (Finset.mem_filter.mp hy).2
          let Qy := P.map (MvPolynomial.eval y)
          have hQy_coeff : Qy.coeff k ≠ 0 := by
            simpa [Qy, Polynomial.coeff_map, L, k] using hLy
          have hQy_ne : Qy ≠ 0 := by
            intro h0
            rw [h0, Polynomial.coeff_zero] at hQy_coeff
            exact hQy_coeff rfl
          have hQy_deg : Qy.natDegree ≤ k := Polynomial.natDegree_map_le
          have hfilt : (univ : Finset (ZMod p)).filter (fun t => MvPolynomial.eval (Fin.cons t y) F = 0) =
              (univ : Finset (ZMod p)).filter (fun t => Qy.eval t = 0) := by
            ext t
            simp [heval, Qy]
          rw [hfilt]
          exact (card_univariate_roots_le Qy hQy_ne).trans hQy_deg
        calc
          _ ≤ ∑ _y ∈ U, k := Finset.sum_le_sum hstep
          _ = U.card * k := by simp
          _ ≤ (univ : Finset (Fin n → ZMod p)).card * k :=
              Nat.mul_le_mul_right k (Finset.card_le_univ U)
          _ = k * p ^ n := by simp [ZMod.card, mul_comm]
      have hIH := schwartz_zippel n L hL
      have h1 : p * S.card ≤ p * (Z.card * p) + p * (k * p ^ n) := by
        rw [hsplit, Nat.mul_add]
        exact Nat.add_le_add (Nat.mul_le_mul_left p hZ) (Nat.mul_le_mul_left p hU)
      have h2 : p * (Z.card * p) ≤ L.totalDegree * p ^ (n + 1) := by
        calc
          p * (Z.card * p) = (p * Z.card) * p := by ring
          _ ≤ (L.totalDegree * p ^ n) * p := Nat.mul_le_mul_right p hIH
          _ = L.totalDegree * p ^ (n + 1) := by rw [pow_succ]; ring
      have h3 : p * (k * p ^ n) = k * p ^ (n + 1) := by rw [pow_succ]; ring
      calc
        p * S.card ≤ L.totalDegree * p ^ (n + 1) + k * p ^ (n + 1) := by omega
        _ = (k + L.totalDegree) * p ^ (n + 1) := by ring
        _ ≤ F.totalDegree * p ^ (n + 1) := Nat.mul_le_mul_right _ hdeg

end SchwartzZippel

section QuadDecomp

variable {p : ℕ} [Fact p.Prime]

noncomputable def qCoeff (F : MvPolynomial (Fin 4) (ZMod p)) (i j : Fin 4) : ZMod p :=
  if i = j then F.coeff (Finsupp.single i 2)
  else if i < j then F.coeff (Finsupp.single i 1 + Finsupp.single j 1)
  else 0

noncomputable def qForm (F : MvPolynomial (Fin 4) (ZMod p)) (x : Fin 4 → ZMod p) : ZMod p :=
  ∑ i : Fin 4, ∑ j : Fin 4, qCoeff F i j * x i * x j

noncomputable def qBilin (F : MvPolynomial (Fin 4) (ZMod p)) (x v : Fin 4 → ZMod p) : ZMod p :=
  ∑ i : Fin 4, ∑ j : Fin 4, qCoeff F i j * (x i * v j + x j * v i)

noncomputable def qLin (F : MvPolynomial (Fin 4) (ZMod p)) (x : Fin 4 → ZMod p) : ZMod p :=
  ∑ i : Fin 4, F.coeff (Finsupp.single i 1) * x i

noncomputable def qConst (F : MvPolynomial (Fin 4) (ZMod p)) : ZMod p :=
  F.coeff 0

noncomputable def qDer (F : MvPolynomial (Fin 4) (ZMod p)) (x v : Fin 4 → ZMod p) : ZMod p :=
  qBilin F x v + qLin F v

lemma qForm_zero (F : MvPolynomial (Fin 4) (ZMod p)) : qForm F 0 = 0 := by
  simp [qForm]

lemma qForm_smul (F : MvPolynomial (Fin 4) (ZMod p)) (t : ZMod p) (x : Fin 4 → ZMod p) :
    qForm F (t • x) = t ^ 2 * qForm F x := by
  simp only [qForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma qForm_add (F : MvPolynomial (Fin 4) (ZMod p)) (x v : Fin 4 → ZMod p) :
    qForm F (x + v) = qForm F x + qBilin F x v + qForm F v := by
  simp only [qForm, qBilin, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma qForm_add_smul (F : MvPolynomial (Fin 4) (ZMod p)) (x v : Fin 4 → ZMod p) (t : ZMod p) :
    qForm F (x + t • v) = qForm F x + t * qBilin F x v + t ^ 2 * qForm F v := by
  simp only [qForm, qBilin, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma qBilin_symm (F : MvPolynomial (Fin 4) (ZMod p)) (x v : Fin 4 → ZMod p) :
    qBilin F x v = qBilin F v x := by
  simp only [qBilin]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma qBilin_self (F : MvPolynomial (Fin 4) (ZMod p)) (v : Fin 4 → ZMod p) :
    qBilin F v v = 2 * qForm F v := by
  simp only [qBilin, qForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma qBilin_add_right (F : MvPolynomial (Fin 4) (ZMod p)) (x v w : Fin 4 → ZMod p) :
    qBilin F x (v + w) = qBilin F x v + qBilin F x w := by
  simp only [qBilin, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma qBilin_add_left (F : MvPolynomial (Fin 4) (ZMod p)) (x y v : Fin 4 → ZMod p) :
    qBilin F (x + y) v = qBilin F x v + qBilin F y v := by
  rw [qBilin_symm, qBilin_add_right, qBilin_symm F v x, qBilin_symm F v y]

lemma qBilin_smul_right (F : MvPolynomial (Fin 4) (ZMod p)) (x v : Fin 4 → ZMod p) (t : ZMod p) :
    qBilin F x (t • v) = t * qBilin F x v := by
  simp only [qBilin, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma qBilin_smul_left (F : MvPolynomial (Fin 4) (ZMod p)) (x v : Fin 4 → ZMod p) (t : ZMod p) :
    qBilin F (t • x) v = t * qBilin F x v := by
  rw [qBilin_symm, qBilin_smul_right, qBilin_symm]

lemma qBilin_sub_left (F : MvPolynomial (Fin 4) (ZMod p)) (x y v : Fin 4 → ZMod p) :
    qBilin F (x - y) v = qBilin F x v - qBilin F y v := by
  rw [sub_eq_add_neg, qBilin_add_left, ← neg_one_smul (ZMod p) y, qBilin_smul_left]
  ring

lemma qBilin_sub_right (F : MvPolynomial (Fin 4) (ZMod p)) (x v w : Fin 4 → ZMod p) :
    qBilin F x (v - w) = qBilin F x v - qBilin F x w := by
  rw [qBilin_symm, qBilin_sub_left, qBilin_symm F v x, qBilin_symm F w x]

lemma qBilin_zero_right (F : MvPolynomial (Fin 4) (ZMod p)) (x : Fin 4 → ZMod p) :
    qBilin F x 0 = 0 := by
  simp [qBilin]

lemma qBilin_zero_left (F : MvPolynomial (Fin 4) (ZMod p)) (v : Fin 4 → ZMod p) :
    qBilin F 0 v = 0 := by
  simp [qBilin]

lemma qLin_add (F : MvPolynomial (Fin 4) (ZMod p)) (x v : Fin 4 → ZMod p) :
    qLin F (x + v) = qLin F x + qLin F v := by
  simp only [qLin, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma qLin_smul (F : MvPolynomial (Fin 4) (ZMod p)) (t : ZMod p) (v : Fin 4 → ZMod p) :
    qLin F (t • v) = t * qLin F v := by
  simp only [qLin, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma qLin_sub (F : MvPolynomial (Fin 4) (ZMod p)) (x v : Fin 4 → ZMod p) :
    qLin F (x - v) = qLin F x - qLin F v := by
  rw [sub_eq_add_neg, qLin_add, ← neg_one_smul (ZMod p) v, qLin_smul]
  ring

lemma qBilin_eq_sum_single (F : MvPolynomial (Fin 4) (ZMod p)) (x v : Fin 4 → ZMod p) :
    qBilin F x v = ∑ k : Fin 4, qBilin F x (Pi.single k 1) * v k := by
  have hv : v = ∑ k : Fin 4, v k • Pi.single k (1 : ZMod p) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  have hsum : ∀ (s : Finset (Fin 4)),
      qBilin F x (∑ k ∈ s, v k • Pi.single k 1) =
        ∑ k ∈ s, qBilin F x (Pi.single k 1) * v k := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp [qBilin_zero_right]
    | cons a s ha ih =>
        rw [Finset.sum_cons, qBilin_add_right, qBilin_smul_right, ih, Finset.sum_cons]
        ring
  exact hsum univ

lemma qDer_add_smul (F : MvPolynomial (Fin 4) (ZMod p)) (x v w : Fin 4 → ZMod p) (t : ZMod p) :
    qDer F (x + t • v) w = qDer F x w + t * qBilin F v w := by
  simp only [qDer, qBilin_add_left, qBilin_smul_left]
  ring

private def deg2Pairs : Finset (Fin 4 × Fin 4) :=
  (univ : Finset (Fin 4 × Fin 4)).filter (fun ij => ij.1 < ij.2)

private noncomputable def s0 : Finset (Fin 4 →₀ ℕ) := {0}
private noncomputable def s1 : Finset (Fin 4 →₀ ℕ) := univ.image (fun i : Fin 4 => Finsupp.single i 1)
private noncomputable def s2d : Finset (Fin 4 →₀ ℕ) := univ.image (fun i : Fin 4 => Finsupp.single i 2)
private noncomputable def s2m : Finset (Fin 4 →₀ ℕ) :=
  deg2Pairs.image (fun ij => Finsupp.single ij.1 1 + Finsupp.single ij.2 1)

private noncomputable def deg2Set : Finset (Fin 4 →₀ ℕ) := s0 ∪ s1 ∪ s2d ∪ s2m

private lemma mem_deg2Set_of_sum_le_two (d : Fin 4 →₀ ℕ) (hd : ∑ i : Fin 4, d i ≤ 2) :
    d ∈ deg2Set := by
  rw [Fin.sum_univ_four] at hd
  have hmk : ∀ (m : Fin 4 →₀ ℕ), d 0 = m 0 → d 1 = m 1 → d 2 = m 2 → d 3 = m 3 → d = m := by
    intro m hm0 hm1 hm2 hm3
    ext i
    fin_cases i <;> assumption
  have hin0 : (0 : Fin 4 →₀ ℕ) ∈ deg2Set := by simp [deg2Set, s0]
  have hin1 : ∀ i : Fin 4, Finsupp.single i 1 ∈ deg2Set := fun i => by simp [deg2Set, s1]
  have hin2 : ∀ i : Fin 4, Finsupp.single i 2 ∈ deg2Set := fun i => by simp [deg2Set, s2d]
  have hinm : ∀ a b : Fin 4, a < b → Finsupp.single a 1 + Finsupp.single b 1 ∈ deg2Set :=
    fun a b hab => Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, rfl⟩)
  rcases h0 : d 0 with _ | _ | _ | _
  · rcases h1 : d 1 with _ | _ | _ | _
    · rcases h2 : d 2 with _ | _ | _ | _
      · rcases h3 : d 3 with _ | _ | _ | _
        · rw [hmk 0 (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3])]; exact hin0
        · rw [hmk (Finsupp.single 3 1) (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3])]; exact hin1 3
        · rw [hmk (Finsupp.single 3 2) (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3])]; exact hin2 3
        · omega
      · rcases h3 : d 3 with _ | _ | _
        · rw [hmk (Finsupp.single 2 1) (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3])]; exact hin1 2
        · rw [hmk (Finsupp.single 2 1 + Finsupp.single 3 1) (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3])]; exact hinm 2 3 (by decide)
        · omega
      · have h3 : d 3 = 0 := by omega
        rw [hmk (Finsupp.single 2 2) (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3])]; exact hin2 2
      · omega
    · rcases h2 : d 2 with _ | _ | _
      · rcases h3 : d 3 with _ | _ | _
        · rw [hmk (Finsupp.single 1 1) (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3])]; exact hin1 1
        · rw [hmk (Finsupp.single 1 1 + Finsupp.single 3 1) (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3])]; exact hinm 1 3 (by decide)
        · omega
      · have h3 : d 3 = 0 := by omega
        rw [hmk (Finsupp.single 1 1 + Finsupp.single 2 1) (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3])]; exact hinm 1 2 (by decide)
      · omega
    · have h2 : d 2 = 0 := by omega
      have h3 : d 3 = 0 := by omega
      rw [hmk (Finsupp.single 1 2) (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3])]; exact hin2 1
    · omega
  · rcases h1 : d 1 with _ | _ | _
    · rcases h2 : d 2 with _ | _ | _
      · rcases h3 : d 3 with _ | _ | _
        · rw [hmk (Finsupp.single 0 1) (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3])]; exact hin1 0
        · rw [hmk (Finsupp.single 0 1 + Finsupp.single 3 1) (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3])]; exact hinm 0 3 (by decide)
        · omega
      · have h3 : d 3 = 0 := by omega
        rw [hmk (Finsupp.single 0 1 + Finsupp.single 2 1) (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3])]; exact hinm 0 2 (by decide)
      · omega
    · have h2 : d 2 = 0 := by omega
      have h3 : d 3 = 0 := by omega
      rw [hmk (Finsupp.single 0 1 + Finsupp.single 1 1) (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3])]; exact hinm 0 1 (by decide)
    · omega
  · have h1 : d 1 = 0 := by omega
    have h2 : d 2 = 0 := by omega
    have h3 : d 3 = 0 := by omega
    rw [hmk (Finsupp.single 0 2) (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3])]; exact hin2 0
  · omega

lemma eval_eq_quad_decomp (F : MvPolynomial (Fin 4) (ZMod p)) (hdeg : F.totalDegree ≤ 2)
    (x : Fin 4 → ZMod p) :
    MvPolynomial.eval x F = qForm F x + qLin F x + qConst F := by
  have hsub : F.support ⊆ deg2Set := by
    intro d hd
    have hle := MvPolynomial.le_totalDegree hd
    have hsum : d.sum (fun _ k => k) = ∑ i : Fin 4, d i :=
      Finsupp.sum_fintype _ _ (fun _ => rfl)
    exact mem_deg2Set_of_sum_le_two d (by omega)
  rw [MvPolynomial.eval_eq']
  rw [Finset.sum_subset hsub (fun d _ hnd => by
    have : F.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hnd
    simp [this])]
  have hdisj01 : Disjoint s0 s1 := by
    rw [Finset.disjoint_left]
    intro d hd0 hd1
    simp only [s0, Finset.mem_singleton] at hd0
    rcases Finset.mem_image.mp hd1 with ⟨i, _, hi⟩
    have := congrArg (fun f : Fin 4 →₀ ℕ => f i) (hd0.symm.trans hi.symm)
    simp at this
  have hdisj01_2d : Disjoint (s0 ∪ s1) s2d := by
    rw [Finset.disjoint_left]
    intro d hd01 hd2
    rcases Finset.mem_image.mp hd2 with ⟨j, _, rfl⟩
    rcases Finset.mem_union.mp hd01 with hd0 | hd1
    · simp only [s0, Finset.mem_singleton] at hd0
      have := congrArg (fun f : Fin 4 →₀ ℕ => f j) hd0
      simp at this
    · rcases Finset.mem_image.mp hd1 with ⟨i, _, hi⟩
      have := congrArg (fun f : Fin 4 →₀ ℕ => f j) hi
      by_cases hij : i = j
      · subst hij; simp at this
      · simp [hij] at this
  have hdisj012d_2m : Disjoint (s0 ∪ s1 ∪ s2d) s2m := by
    rw [Finset.disjoint_left]
    intro d hdL hdR
    rcases Finset.mem_image.mp hdR with ⟨⟨a, b⟩, hab, rfl⟩
    have hlt : a < b := (Finset.mem_filter.mp hab).2
    have hne : a ≠ b := ne_of_lt hlt
    have hsum2 : ∑ i : Fin 4, (Finsupp.single a 1 + Finsupp.single b 1 : Fin 4 →₀ ℕ) i = 2 := by
      simp [Finset.sum_add_distrib]
    rcases Finset.mem_union.mp hdL with hd01 | hd2
    · rcases Finset.mem_union.mp hd01 with hd0 | hd1
      · simp only [s0, Finset.mem_singleton] at hd0
        have := congrArg (fun f : Fin 4 →₀ ℕ => f a) hd0
        simp at this
      · rcases Finset.mem_image.mp hd1 with ⟨i, _, hi⟩
        have h1 : ∑ k : Fin 4, (Finsupp.single i 1 : Fin 4 →₀ ℕ) k = 1 := by
          simp
        have hEq := congrArg (fun f : Fin 4 →₀ ℕ => ∑ k : Fin 4, f k) hi
        dsimp only at hEq
        rw [h1, hsum2] at hEq
        omega
    · rcases Finset.mem_image.mp hd2 with ⟨i, _, hi⟩
      have hval := congrArg (fun f : Fin 4 →₀ ℕ => f i) hi
      simp only [Finsupp.single_eq_same, Finsupp.add_apply, Finsupp.single_apply] at hval
      by_cases hia : a = i <;> by_cases hib : b = i
      · exact hne (hia.trans hib.symm)
      · simp [hia, hib] at hval
      · simp [hia, hib] at hval
      · simp [hia, hib] at hval
  simp only [deg2Set, Finset.sum_union hdisj012d_2m, Finset.sum_union hdisj01_2d,
    Finset.sum_union hdisj01]
  have hs0 : ∑ d ∈ s0, F.coeff d * ∏ i : Fin 4, x i ^ d i = qConst F := by
    simp [s0, qConst]
  have hs1 : ∑ d ∈ s1, F.coeff d * ∏ i : Fin 4, x i ^ d i = qLin F x := by
    rw [s1, Finset.sum_image (fun i _ j _ h => by
      have := congrArg (fun f : Fin 4 →₀ ℕ => f i) h
      by_contra hne
      simp [Ne.symm hne] at this)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp : (∏ k : Fin 4, x k ^ (Finsupp.single i 1) k) = x i := by
      rw [Finset.prod_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hp]
  have hs2d : ∑ d ∈ s2d, F.coeff d * ∏ i : Fin 4, x i ^ d i =
      ∑ i : Fin 4, F.coeff (Finsupp.single i 2) * x i * x i := by
    rw [s2d, Finset.sum_image (fun i _ j _ h => by
      have := congrArg (fun f : Fin 4 →₀ ℕ => f i) h
      by_contra hne
      simp [Ne.symm hne] at this)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp : (∏ k : Fin 4, x k ^ (Finsupp.single i 2) k) = x i ^ 2 := by
      rw [Finset.prod_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hp]; ring
  have hs2m : ∑ d ∈ s2m, F.coeff d * ∏ i : Fin 4, x i ^ d i =
      ∑ ij ∈ deg2Pairs, F.coeff (Finsupp.single ij.1 1 + Finsupp.single ij.2 1) * x ij.1 * x ij.2 := by
    rw [s2m, Finset.sum_image]
    · refine Finset.sum_congr rfl fun ij hij => ?_
      have hp : (∏ k : Fin 4, x k ^ (Finsupp.single ij.1 1 + Finsupp.single ij.2 1 : Fin 4 →₀ ℕ) k) =
          x ij.1 * x ij.2 := by
        have h1 : ∀ k : Fin 4,
            x k ^ (Finsupp.single ij.1 1 + Finsupp.single ij.2 1 : Fin 4 →₀ ℕ) k =
              x k ^ (Finsupp.single ij.1 1 : Fin 4 →₀ ℕ) k *
                x k ^ (Finsupp.single ij.2 1 : Fin 4 →₀ ℕ) k := fun k => by
          rw [Finsupp.add_apply, pow_add]
        simp_rw [h1, Finset.prod_mul_distrib]
        have hp1 : (∏ k : Fin 4, x k ^ (Finsupp.single ij.1 1 : Fin 4 →₀ ℕ) k) = x ij.1 := by
          rw [Finset.prod_eq_single ij.1]
          · simp
          · intro k _ hki; simp [Ne.symm hki]
          · intro hi; exact absurd (Finset.mem_univ ij.1) hi
        have hp2 : (∏ k : Fin 4, x k ^ (Finsupp.single ij.2 1 : Fin 4 →₀ ℕ) k) = x ij.2 := by
          rw [Finset.prod_eq_single ij.2]
          · simp
          · intro k _ hki; simp [Ne.symm hki]
          · intro hi; exact absurd (Finset.mem_univ ij.2) hi
        rw [hp1, hp2]
      rw [hp]; ring
    · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      have hlt1 : a₁ < b₁ := (Finset.mem_filter.mp h₁).2
      have hlt2 : a₂ < b₂ := (Finset.mem_filter.mp h₂).2
      have ha1 := congrArg (fun f : Fin 4 →₀ ℕ => f a₁) heq
      have hb1 := congrArg (fun f : Fin 4 →₀ ℕ => f b₁) heq
      simp only [Finsupp.add_apply, Finsupp.single_apply] at ha1 hb1
      have h1a : a₁ = a₂ ∨ a₁ = b₂ := by
        by_contra h
        push Not at h
        simp [Ne.symm h.1, Ne.symm h.2] at ha1
      have h1b : b₁ = a₂ ∨ b₁ = b₂ := by
        by_contra h
        push Not at h
        simp [Ne.symm h.1, Ne.symm h.2] at hb1
      have : a₁ = a₂ ∧ b₁ = b₂ := by omega
      exact Prod.ext this.1 this.2
  have hqForm_split :
      qForm F x =
        (∑ i : Fin 4, F.coeff (Finsupp.single i 2) * x i * x i) +
        (∑ ij ∈ deg2Pairs, F.coeff (Finsupp.single ij.1 1 + Finsupp.single ij.2 1) * x ij.1 * x ij.2) := by
    unfold qForm qCoeff deg2Pairs
    rw [← Fintype.sum_prod_type']
    have hsplit : (univ : Finset (Fin 4 × Fin 4)) =
        (univ.filter (fun ij : Fin 4 × Fin 4 => ij.1 = ij.2)) ∪
        (univ.filter (fun ij : Fin 4 × Fin 4 => ij.1 < ij.2)) ∪
        (univ.filter (fun ij : Fin 4 × Fin 4 => ij.2 < ij.1)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy a b with h1 | h2 | h3
      · exact Or.inl (Or.inr h1)
      · exact Or.inl (Or.inl h2)
      · exact Or.inr h3
    have hd1 : Disjoint (univ.filter (fun ij : Fin 4 × Fin 4 => ij.1 = ij.2))
        (univ.filter (fun ij : Fin 4 × Fin 4 => ij.1 < ij.2)) := by
      rw [Finset.disjoint_left]
      intro ij h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hd2 : Disjoint ((univ.filter (fun ij : Fin 4 × Fin 4 => ij.1 = ij.2)) ∪
        (univ.filter (fun ij : Fin 4 × Fin 4 => ij.1 < ij.2)))
        (univ.filter (fun ij : Fin 4 × Fin 4 => ij.2 < ij.1)) := by
      rw [Finset.disjoint_left]
      intro ij h1 h2
      have hgt := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with ha | hb
      · have := (Finset.mem_filter.mp ha).2; omega
      · have := (Finset.mem_filter.mp hb).2; omega
    conv_lhs => rw [hsplit]
    rw [Finset.sum_union hd2, Finset.sum_union hd1]
    have hzero : ∑ ij ∈ univ.filter (fun ij : Fin 4 × Fin 4 => ij.2 < ij.1),
        (if ij.1 = ij.2 then F.coeff (Finsupp.single ij.1 2)
          else if ij.1 < ij.2 then F.coeff (Finsupp.single ij.1 1 + Finsupp.single ij.2 1)
          else 0) * x ij.1 * x ij.2 = 0 := by
      refine Finset.sum_eq_zero fun ij hij => ?_
      have hgt := (Finset.mem_filter.mp hij).2
      have hne : ij.1 ≠ ij.2 := ne_of_gt hgt
      have hnotlt : ¬ ij.1 < ij.2 := not_lt_of_gt hgt
      simp [hne, hnotlt]
    rw [hzero, add_zero]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_bij (fun ij _ => ij.1) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ij₁ h₁ ij₂ h₂ heq
        have e₁ := (Finset.mem_filter.mp h₁).2
        have e₂ := (Finset.mem_filter.mp h₂).2
        exact Prod.ext heq (e₁.symm.trans (heq.trans e₂))
      · intro i _
        exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      · intro ij hij
        have heq := (Finset.mem_filter.mp hij).2
        simp [heq]
    · refine Finset.sum_congr rfl fun ij hij => ?_
      have hlt := (Finset.mem_filter.mp hij).2
      have hne : ij.1 ≠ ij.2 := ne_of_lt hlt
      simp [hne, hlt]
  rw [hs0, hs1, hs2d, hs2m, hqForm_split]
  ring

lemma eval_add_smul (F : MvPolynomial (Fin 4) (ZMod p)) (hdeg : F.totalDegree ≤ 2)
    (x v : Fin 4 → ZMod p) (t : ZMod p) :
    MvPolynomial.eval (x + t • v) F =
      MvPolynomial.eval x F + t * qDer F x v + t ^ 2 * qForm F v := by
  rw [eval_eq_quad_decomp F hdeg (x + t • v), eval_eq_quad_decomp F hdeg x,
    qForm_add_smul, qLin_add, qLin_smul]
  unfold qDer
  ring

end QuadDecomp

section ThreeDimQuadratic

variable {p : ℕ} [Fact p.Prime]

lemma two_ne_zero_of_three_le (hp3 : 3 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

lemma card_image_quad_ge (a b : ZMod p) (ha : a ≠ 0) :
    p + 1 ≤ 2 * ((univ : Finset (ZMod p)).image (fun x => a * x ^ 2 + b)).card := by
  let f : ZMod p → ZMod p := fun x => a * x ^ 2 + b
  let S := (univ : Finset (ZMod p)).image f
  have hfib : ∀ y ∈ S, ((univ : Finset (ZMod p)).filter (fun x => f x = y)).card ≤ 2 := by
    intro y hy
    obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hy
    have hsub : (univ : Finset (ZMod p)).filter (fun x => f x = f x₀) ⊆ {x₀, -x₀} := by
      intro x hx
      have heq : a * x ^ 2 + b = a * x₀ ^ 2 + b := (Finset.mem_filter.mp hx).2
      have h1 : a * (x ^ 2 - x₀ ^ 2) = 0 := by linear_combination heq
      have h2 : (x - x₀) * (x + x₀) = 0 := by
        have hsq := (mul_eq_zero.mp h1).resolve_left ha
        linear_combination hsq
      rcases mul_eq_zero.mp h2 with hminus | hplus
      · simp [sub_eq_zero.mp hminus]
      · simp [eq_neg_of_add_eq_zero_left hplus]
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  have hfib0 : ((univ : Finset (ZMod p)).filter (fun x => f x = b)).card = 1 := by
    have heq : (univ : Finset (ZMod p)).filter (fun x => f x = b) = {0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, f]
      constructor
      · intro hx
        have h1 : a * x ^ 2 = 0 := by linear_combination hx
        have h2 : x * x = 0 := by
          have := (mul_eq_zero.mp h1).resolve_left ha
          simpa [sq] using this
        exact (mul_eq_zero.mp h2).elim id id
      · rintro rfl; simp
    rw [heq, Finset.card_singleton]
  have hbS : b ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [f]⟩
  have hsum : ∑ y ∈ S, ((univ : Finset (ZMod p)).filter (fun x => f x = y)).card = p := by
    have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := (univ : Finset (ZMod p))) (t := S)
      (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    simpa [ZMod.card] using h.symm
  have hsplit := Finset.add_sum_erase S
    (fun y => ((univ : Finset (ZMod p)).filter (fun x => f x = y)).card) hbS
  have herase : ∑ y ∈ S.erase b, ((univ : Finset (ZMod p)).filter (fun x => f x = y)).card ≤
      2 * (S.card - 1) := by
    calc
      _ ≤ ∑ _y ∈ S.erase b, 2 := Finset.sum_le_sum fun y hy => hfib y (Finset.mem_of_mem_erase hy)
      _ = 2 * (S.erase b).card := by simp [mul_comm]
      _ = 2 * (S.card - 1) := by rw [Finset.card_erase_of_mem hbS]
  have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨b, hbS⟩
  rw [hfib0, hsum] at hsplit
  change p + 1 ≤ 2 * S.card
  omega

structure Quad3 (p : ℕ) [Fact p.Prime] where
  q : (Fin 3 → ZMod p) → ZMod p
  B : (Fin 3 → ZMod p) → (Fin 3 → ZMod p) → ZMod p
  q_add : ∀ u v, q (u + v) = q u + B u v + q v
  q_smul : ∀ t u, q (t • u) = t ^ 2 * q u
  B_symm : ∀ u v, B u v = B v u
  B_add_right : ∀ u v w, B u (v + w) = B u v + B u w
  B_smul_right : ∀ u v t, B u (t • v) = t * B u v
  B_self : ∀ u, B u u = 2 * q u

lemma Quad3.B_add_left (Q : Quad3 p) (u v w : Fin 3 → ZMod p) :
    Q.B (u + v) w = Q.B u w + Q.B v w := by
  rw [Q.B_symm, Q.B_add_right, Q.B_symm w u, Q.B_symm w v]

lemma Quad3.B_smul_left (Q : Quad3 p) (u v : Fin 3 → ZMod p) (t : ZMod p) :
    Q.B (t • u) v = t * Q.B u v := by
  rw [Q.B_symm, Q.B_smul_right, Q.B_symm]

lemma Quad3.B_sub_right (Q : Quad3 p) (u v w : Fin 3 → ZMod p) :
    Q.B u (v - w) = Q.B u v - Q.B u w := by
  rw [sub_eq_add_neg, Q.B_add_right, ← neg_one_smul (ZMod p) w, Q.B_smul_right]
  ring

lemma Quad3.B_sub_left (Q : Quad3 p) (u v w : Fin 3 → ZMod p) :
    Q.B (u - v) w = Q.B u w - Q.B v w := by
  rw [Q.B_symm, Q.B_sub_right, Q.B_symm v w, Q.B_symm u w]

lemma exists_isotropic_fin3 (hp3 : 3 ≤ p) (Q : Quad3 p) :
    ∃ u : Fin 3 → ZMod p, u ≠ 0 ∧ Q.q u = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_of_three_le hp3
  let u₁ : Fin 3 → ZMod p := ![1, 0, 0]
  have hu₁ : u₁ ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [u₁] at this
  by_cases hq1 : Q.q u₁ = 0
  · exact ⟨u₁, hu₁, hq1⟩
  have hB11 : Q.B u₁ u₁ ≠ 0 := by
    rw [Q.B_self]
    exact mul_ne_zero h2 hq1
  let e2 : Fin 3 → ZMod p := ![0, 1, 0]
  let u₂ : Fin 3 → ZMod p := e2 - (Q.B u₁ e2 * (Q.B u₁ u₁)⁻¹) • u₁
  have hu₂_1 : u₂ 1 = 1 := by simp [u₂, e2, u₁]
  have hu₂ : u₂ ≠ 0 := by
    intro h
    have := congrFun h 1
    rw [hu₂_1] at this
    exact one_ne_zero this
  have hB12 : Q.B u₁ u₂ = 0 := by
    simp only [u₂, Q.B_sub_right, Q.B_smul_right]
    rw [mul_assoc, inv_mul_cancel₀ hB11, mul_one, sub_self]
  by_cases hq2 : Q.q u₂ = 0
  · exact ⟨u₂, hu₂, hq2⟩
  have hB22 : Q.B u₂ u₂ ≠ 0 := by
    rw [Q.B_self]
    exact mul_ne_zero h2 hq2
  let e3 : Fin 3 → ZMod p := ![0, 0, 1]
  let u₃ : Fin 3 → ZMod p :=
    e3 - (Q.B u₁ e3 * (Q.B u₁ u₁)⁻¹) • u₁ - (Q.B u₂ e3 * (Q.B u₂ u₂)⁻¹) • u₂
  have hu₁_2 : u₁ 2 = 0 := rfl
  have he₂_2 : e2 2 = 0 := rfl
  have he₃_2 : e3 2 = 1 := rfl
  have hu₂_2 : u₂ 2 = 0 := by simp [u₂, he₂_2, hu₁_2]
  have hu₃_2 : u₃ 2 = 1 := by simp [u₃, he₃_2, hu₁_2, hu₂_2]
  have hu₃ : u₃ ≠ 0 := by
    intro h
    have := congrFun h 2
    rw [hu₃_2] at this
    exact one_ne_zero this
  have hB13 : Q.B u₁ u₃ = 0 := by
    simp only [u₃, Q.B_sub_right, Q.B_smul_right, hB12, mul_zero, sub_zero]
    rw [mul_assoc, inv_mul_cancel₀ hB11, mul_one, sub_self]
  have hB23 : Q.B u₂ u₃ = 0 := by
    have hB21 : Q.B u₂ u₁ = 0 := by rw [Q.B_symm]; exact hB12
    simp only [u₃, Q.B_sub_right, Q.B_smul_right, hB21, mul_zero, sub_zero]
    rw [mul_assoc, inv_mul_cancel₀ hB22, mul_one, sub_self]
  by_cases hq3 : Q.q u₃ = 0
  · exact ⟨u₃, hu₃, hq3⟩
  let S₁ := (univ : Finset (ZMod p)).image (fun x => Q.q u₁ * x ^ 2 + 0)
  let S₂ := (univ : Finset (ZMod p)).image (fun y => (-Q.q u₂) * y ^ 2 + (-Q.q u₃))
  have hS1 : p + 1 ≤ 2 * S₁.card := card_image_quad_ge (Q.q u₁) 0 hq1
  have hS2 : p + 1 ≤ 2 * S₂.card := card_image_quad_ge (-Q.q u₂) (-Q.q u₃) (neg_ne_zero.mpr hq2)
  have hnonempty : (S₁ ∩ S₂).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_iff_inter_eq_empty.mpr hemp
    have hle : (S₁ ∪ S₂).card ≤ p := by
      simpa [ZMod.card] using Finset.card_le_univ (S₁ ∪ S₂)
    rw [Finset.card_union_of_disjoint hdisj] at hle
    omega
  obtain ⟨z, hz⟩ := hnonempty
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).1
  obtain ⟨y, _, hy⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).2
  have hxy : Q.q u₁ * x ^ 2 + Q.q u₂ * y ^ 2 + Q.q u₃ = 0 := by
    have heq : Q.q u₁ * x ^ 2 + 0 = (-Q.q u₂) * y ^ 2 + (-Q.q u₃) := hx.trans hy.symm
    linear_combination heq
  let w : Fin 3 → ZMod p := x • u₁ + y • u₂ + u₃
  have hw2 : w 2 = 1 := by simp [w, hu₁_2, hu₂_2, hu₃_2]
  have hwne : w ≠ 0 := by
    intro h
    have := congrFun h 2
    rw [hw2] at this
    exact one_ne_zero this
  have hqw : Q.q w = 0 := by
    simp only [w, Q.q_add, Q.q_smul, Q.B_add_left, Q.B_smul_left, Q.B_smul_right,
      hB12, hB13, hB23]
    linear_combination hxy
  exact ⟨w, hwne, hqw⟩

lemma card_hyperbolic_zeros (α : ZMod p) (hα : α ≠ 0) :
    ((univ : Finset (Fin 3 → ZMod p)).filter
      (fun t => t 0 * t 1 + α * t 2 ^ 2 = 0)).card = p ^ 2 := by
  let S := (univ : Finset (Fin 3 → ZMod p)).filter (fun t => t 0 * t 1 + α * t 2 ^ 2 = 0)
  let S0 := S.filter (fun t => t 0 = 0)
  let S1 := S.filter (fun t => t 0 ≠ 0)
  have hsplit : S.card = S0.card + S1.card := by
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro t h0 h1
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h0).2
    have hunion : S = S0 ∪ S1 := by
      ext t
      simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
      by_cases ht : t 0 = 0 <;> simp [ht]
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hS0 : S0.card = p := by
    have hbij : S0.card = (univ : Finset (ZMod p)).card := by
      refine Finset.card_bij (fun t _ => t 1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro t₁ h₁ t₂ h₂ heq
        have ht10 : t₁ 0 = 0 := (Finset.mem_filter.mp h₁).2
        have ht20 : t₂ 0 = 0 := (Finset.mem_filter.mp h₂).2
        have he1 : t₁ 0 * t₁ 1 + α * t₁ 2 ^ 2 = 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
        have he2 : t₂ 0 * t₂ 1 + α * t₂ 2 ^ 2 = 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2
        rw [ht10, zero_mul, zero_add] at he1
        rw [ht20, zero_mul, zero_add] at he2
        have ht12 : t₁ 2 = 0 := (mul_eq_zero.mp (by simpa [sq] using (mul_eq_zero.mp he1).resolve_left hα)).elim id id
        have ht22 : t₂ 2 = 0 := (mul_eq_zero.mp (by simpa [sq] using (mul_eq_zero.mp he2).resolve_left hα)).elim id id
        ext i
        fin_cases i
        · exact ht10.trans ht20.symm
        · exact heq
        · exact ht12.trans ht22.symm
      · intro b _
        refine ⟨![0, b, 0], ?_, rfl⟩
        simp [S0, S]
    simpa [ZMod.card] using hbij
  have hS1 : S1.card = (p - 1) * p := by
    have hbij : S1.card = ((univ : Finset (ZMod p)).erase 0 ×ˢ (univ : Finset (ZMod p))).card := by
      refine Finset.card_bij (fun t _ => (t 0, t 2)) ?_ ?_ ?_
      · intro t ht
        refine Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp ht).2, Finset.mem_univ _⟩,
          Finset.mem_univ _⟩
      · intro t₁ h₁ t₂ h₂ heq
        have h0 : t₁ 0 = t₂ 0 := congrArg Prod.fst heq
        have h2 : t₁ 2 = t₂ 2 := congrArg Prod.snd heq
        have hne : t₁ 0 ≠ 0 := (Finset.mem_filter.mp h₁).2
        have he1 : t₁ 0 * t₁ 1 + α * t₁ 2 ^ 2 = 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
        have he2 : t₂ 0 * t₂ 1 + α * t₂ 2 ^ 2 = 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2
        have h1 : t₁ 1 = t₂ 1 := by
          have hz : t₁ 0 * (t₁ 1 - t₂ 1) = 0 := by
            rw [h0]
            rw [h0, h2] at he1
            linear_combination he1 - he2
          exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hne)
        ext i
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
      · rintro ⟨a, c⟩ hac
        have ha : a ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hac).1).1
        refine ⟨![a, -(α * c ^ 2) * a⁻¹, c], ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ha⟩
        change a * (-(α * c ^ 2) * a⁻¹) + α * c ^ 2 = 0
        have : a * (-(α * c ^ 2) * a⁻¹) = -(α * c ^ 2) := by
          rw [mul_comm a, mul_assoc, inv_mul_cancel₀ ha, mul_one]
        rw [this, neg_add_cancel]
    rw [hbij, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ 0)]
    simp [ZMod.card]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  rw [hsplit, hS0, hS1]
  zify [hp1]
  ring

lemma card_isotropic_fin3 (hp3 : 3 ≤ p) (Q : Quad3 p)
    (hnd : ∀ u : Fin 3 → ZMod p, (∀ v, Q.B u v = 0) → u = 0) :
    ((univ : Finset (Fin 3 → ZMod p)).filter (fun u => Q.q u = 0)).card = p ^ 2 := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_of_three_le hp3
  obtain ⟨e₁, he₁_ne, hqe₁⟩ := exists_isotropic_fin3 hp3 Q
  have hexu : ∃ u : Fin 3 → ZMod p, Q.B e₁ u ≠ 0 := by
    by_contra hall
    push Not at hall
    exact he₁_ne (hnd e₁ hall)
  obtain ⟨u₀, hu₀⟩ := hexu
  let u : Fin 3 → ZMod p := (Q.B e₁ u₀)⁻¹ • u₀
  have hBe1u : Q.B e₁ u = 1 := by
    simp only [u, Q.B_smul_right]
    exact inv_mul_cancel₀ hu₀
  let e₂ : Fin 3 → ZMod p := u - Q.q u • e₁
  have hBe1e2 : Q.B e₁ e₂ = 1 := by
    have hBe1e1 : Q.B e₁ e₁ = 0 := by rw [Q.B_self, hqe₁, mul_zero]
    simp only [e₂, Q.B_sub_right, Q.B_smul_right, hBe1u, hBe1e1, mul_zero, sub_zero]
  have hqe₂ : Q.q e₂ = 0 := by
    have h1 : e₂ = u + (-Q.q u) • e₁ := by simp [e₂, sub_eq_add_neg]
    have hBue1 : Q.B u e₁ = 1 := by rw [Q.B_symm]; exact hBe1u
    rw [h1, Q.q_add, Q.q_smul (-Q.q u) e₁, Q.B_smul_right, hBue1, hqe₁]
    ring
  have hBe2e2 : Q.B e₂ e₂ = 0 := by rw [Q.B_self, hqe₂, mul_zero]
  have hBe1e1 : Q.B e₁ e₁ = 0 := by rw [Q.B_self, hqe₁, mul_zero]
  have hlt : Fintype.card (Fin 2 → ZMod p) < Fintype.card (Fin 3 → ZMod p) := by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
    exact Nat.pow_lt_pow_right hp1 (by decide)
  let L : (Fin 3 → ZMod p) → (Fin 2 → ZMod p) := fun v => ![Q.B e₁ v, Q.B e₂ v]
  obtain ⟨w₁, w₂, hwne, hLw⟩ := Fintype.exists_ne_map_eq_of_card_lt L hlt
  let e₃ : Fin 3 → ZMod p := w₁ - w₂
  have he₃_ne : e₃ ≠ 0 := sub_ne_zero.mpr hwne
  have hBe1e3 : Q.B e₁ e₃ = 0 := by
    rw [Q.B_sub_right]
    have h0 := congrFun hLw 0
    simp only [L, Matrix.cons_val_zero] at h0
    exact sub_eq_zero.mpr h0
  have hBe2e3 : Q.B e₂ e₃ = 0 := by
    rw [Q.B_sub_right]
    have h1 := congrFun hLw 1
    simp only [L, Matrix.cons_val_one] at h1
    exact sub_eq_zero.mpr h1
  let Φ : (Fin 3 → ZMod p) → (Fin 3 → ZMod p) := fun t => t 0 • e₁ + t 1 • e₂ + t 2 • e₃
  have hΦ_inj : Function.Injective Φ := by
    intro t₁ t₂ heq
    have hsub : (t₁ 0 - t₂ 0) • e₁ + (t₁ 1 - t₂ 1) • e₂ + (t₁ 2 - t₂ 2) • e₃ = 0 := by
      ext i
      have hi := congrFun heq i
      simp only [Φ, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
      linear_combination hi
    have hB0 : ∀ x, Q.B x 0 = 0 := fun x => by
      have := Q.B_smul_right x 0 0
      simpa using this
    have ht1 : t₁ 1 = t₂ 1 := by
      have h1 := congrArg (Q.B e₁) hsub
      simp only [Q.B_add_right, Q.B_smul_right, hBe1e1, hBe1e2, hBe1e3, hB0] at h1
      exact sub_eq_zero.mp (by linear_combination h1)
    have ht0 : t₁ 0 = t₂ 0 := by
      have h0 := congrArg (Q.B e₂) hsub
      have hBe2e1 : Q.B e₂ e₁ = 1 := by rw [Q.B_symm]; exact hBe1e2
      simp only [Q.B_add_right, Q.B_smul_right, hBe2e1, hBe2e2, hBe2e3, hB0] at h0
      exact sub_eq_zero.mp (by linear_combination h0)
    have ht2 : t₁ 2 = t₂ 2 := by
      simp only [ht0, ht1, sub_self, zero_smul, zero_add] at hsub
      rcases smul_eq_zero.mp hsub with hc | he30
      · exact sub_eq_zero.mp hc
      · exact absurd he30 he₃_ne
    ext i
    fin_cases i
    · exact ht0
    · exact ht1
    · exact ht2
  have hΦ_bij : Function.Bijective Φ := Finite.injective_iff_bijective.mp hΦ_inj
  have hqe₃_ne : Q.q e₃ ≠ 0 := by
    intro hq0
    have hBe3e3 : Q.B e₃ e₃ = 0 := by rw [Q.B_self, hq0, mul_zero]
    have hall : ∀ v, Q.B e₃ v = 0 := by
      intro v
      obtain ⟨t, rfl⟩ := hΦ_bij.2 v
      have h1 : Q.B e₃ e₁ = 0 := by rw [Q.B_symm]; exact hBe1e3
      have h2' : Q.B e₃ e₂ = 0 := by rw [Q.B_symm]; exact hBe2e3
      simp only [Φ, Q.B_add_right, Q.B_smul_right, h1, h2', hBe3e3]
      ring
    exact he₃_ne (hnd e₃ hall)
  have hqΦ : ∀ t : Fin 3 → ZMod p, Q.q (Φ t) = t 0 * t 1 + Q.q e₃ * t 2 ^ 2 := by
    intro t
    simp only [Φ, Q.q_add, Q.q_smul, Q.B_add_left, Q.B_smul_left, Q.B_smul_right,
      hqe₁, hqe₂, hBe1e2, hBe1e3, hBe2e3]
    ring
  have hcard_eq : ((univ : Finset (Fin 3 → ZMod p)).filter (fun u => Q.q u = 0)).card =
      ((univ : Finset (Fin 3 → ZMod p)).filter (fun t => t 0 * t 1 + Q.q e₃ * t 2 ^ 2 = 0)).card := by
    symm
    refine Finset.card_bij (fun t _ => Φ t) ?_ ?_ ?_
    · intro t ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hqΦ]
      exact (Finset.mem_filter.mp ht).2
    · intro t₁ _ t₂ _ heq
      exact hΦ_inj heq
    · intro u hu
      obtain ⟨t, rfl⟩ := hΦ_bij.2 u
      refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [← hqΦ]
      exact (Finset.mem_filter.mp hu).2
  rw [hcard_eq]
  exact card_hyperbolic_zeros (Q.q e₃) hqe₃_ne

end ThreeDimQuadratic

section HyperplaneParam

variable {p : ℕ} [Fact p.Prime]

def kerParam (a : Fin 4 → ZMod p) (k : Fin 4) (u : Fin 3 → ZMod p) : Fin 4 → ZMod p :=
  ∑ j : Fin 3, u j • (Pi.single (k.succAbove j) (1 : ZMod p) -
    (a (k.succAbove j) * (a k)⁻¹) • Pi.single k (1 : ZMod p))

lemma kerParam_add (a : Fin 4 → ZMod p) (k : Fin 4) (u v : Fin 3 → ZMod p) :
    kerParam a k (u + v) = kerParam a k u + kerParam a k v := by
  simp only [kerParam, Pi.add_apply, add_smul, Finset.sum_add_distrib]

lemma kerParam_smul (a : Fin 4 → ZMod p) (k : Fin 4) (t : ZMod p) (u : Fin 3 → ZMod p) :
    kerParam a k (t • u) = t • kerParam a k u := by
  simp only [kerParam, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

lemma kerParam_succAbove (a : Fin 4 → ZMod p) (k : Fin 4) (u : Fin 3 → ZMod p) (j : Fin 3) :
    kerParam a k u (k.succAbove j) = u j := by
  simp only [kerParam, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · have hne : k.succAbove j ≠ k := Fin.succAbove_ne k j
    simp [hne]
  · intro j' _ hj'
    have hne1 : k.succAbove j ≠ k.succAbove j' := fun h => hj' (Fin.succAbove_right_injective h).symm
    have hne2 : k.succAbove j ≠ k := Fin.succAbove_ne k j
    simp [hne1, hne2]
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma kerParam_k (a : Fin 4 → ZMod p) (k : Fin 4) (u : Fin 3 → ZMod p) :
    kerParam a k u k = -(a k)⁻¹ * ∑ j : Fin 3, a (k.succAbove j) * u j := by
  simp only [kerParam, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hterm : ∀ j : Fin 3,
      u j * ((Pi.single (k.succAbove j) (1 : ZMod p) : Fin 4 → ZMod p) k -
        a (k.succAbove j) * (a k)⁻¹ * (Pi.single k (1 : ZMod p) : Fin 4 → ZMod p) k) =
      -(a k)⁻¹ * (a (k.succAbove j) * u j) := by
    intro j
    have hne : k ≠ k.succAbove j := (Fin.succAbove_ne k j).symm
    simp only [Pi.single_apply, hne, ↓reduceIte, mul_one, zero_sub]
    ring
  simp_rw [hterm, ← Finset.mul_sum]

lemma kerParam_mem (a : Fin 4 → ZMod p) (k : Fin 4) (hak : a k ≠ 0) (u : Fin 3 → ZMod p) :
    ∑ i : Fin 4, a i * kerParam a k u i = 0 := by
  rw [Fin.sum_univ_succAbove _ k]
  simp_rw [kerParam_succAbove, kerParam_k]
  have h1 : a k * (-(a k)⁻¹ * ∑ j : Fin 3, a (k.succAbove j) * u j) =
      -(∑ j : Fin 3, a (k.succAbove j) * u j) := by
    rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hak, neg_one_mul]
  rw [h1, neg_add_cancel]

lemma kerParam_zero (a : Fin 4 → ZMod p) (k : Fin 4) : kerParam a k 0 = 0 := by
  simp [kerParam]

lemma kerParam_inj (a : Fin 4 → ZMod p) (k : Fin 4) :
    Function.Injective (kerParam a k) := by
  intro u₁ u₂ heq
  ext j
  have := congrFun heq (k.succAbove j)
  simpa [kerParam_succAbove] using this

lemma kerParam_surj (a : Fin 4 → ZMod p) (k : Fin 4) (hak : a k ≠ 0)
    (v : Fin 4 → ZMod p) (hv : ∑ i : Fin 4, a i * v i = 0) :
    ∃ u : Fin 3 → ZMod p, kerParam a k u = v := by
  refine ⟨fun j => v (k.succAbove j), ?_⟩
  ext i
  by_cases hik : i = k
  · subst hik
    rw [kerParam_k]
    rw [Fin.sum_univ_succAbove _ i] at hv
    have h1 : a i * v i = -(∑ j : Fin 3, a (i.succAbove j) * v (i.succAbove j)) :=
      eq_neg_of_add_eq_zero_left hv
    have h2 : (a i)⁻¹ * (a i * v i) = -(a i)⁻¹ * ∑ j : Fin 3, a (i.succAbove j) * v (i.succAbove j) := by
      rw [h1]; ring
    rw [← mul_assoc, inv_mul_cancel₀ hak, one_mul] at h2
    exact h2.symm
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
    exact kerParam_succAbove a k (fun j => v (k.succAbove j)) j

noncomputable def pullQuad3 (F : MvPolynomial (Fin 4) (ZMod p)) (a : Fin 4 → ZMod p) (k : Fin 4) : Quad3 p where
  q := fun u => qForm F (kerParam a k u)
  B := fun u v => qBilin F (kerParam a k u) (kerParam a k v)
  q_add := fun u v => by rw [kerParam_add, qForm_add]
  q_smul := fun t u => by rw [kerParam_smul, qForm_smul]
  B_symm := fun u v => qBilin_symm F _ _
  B_add_right := fun u v w => by rw [kerParam_add, qBilin_add_right]
  B_smul_right := fun u v t => by rw [kerParam_smul, qBilin_smul_right]
  B_self := fun u => qBilin_self F _

end HyperplaneParam

section MainBound

variable {p : ℕ} [Fact p.Prime]

lemma card_cap_on_quadric_le (B : Finset (Fin 4 → ZMod p))
    (hB : Green68.MeetsLinesInAtMost 2 B)
    (F : MvPolynomial (Fin 4) (ZMod p)) (hF : F ≠ 0) (hdeg : F.totalDegree ≤ 2)
    (hvan : ∀ x ∈ B, MvPolynomial.eval x F = 0) :
    B.card ≤ 16 * p ^ 2 := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  by_cases hp2 : p = 2
  · subst hp2
    have hle : B.card ≤ Fintype.card (Fin 4 → ZMod 2) := Finset.card_le_univ B
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hle
    omega
  have hp3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_of_three_le hp3
  let Q : Finset (Fin 4 → ZMod p) :=
    (univ : Finset (Fin 4 → ZMod p)).filter (fun x => MvPolynomial.eval x F = 0)
  have hBQ : B ⊆ Q := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvan x hx⟩
  have hQcard : Q.card ≤ 2 * p ^ 3 := by
    have hsz := schwartz_zippel 4 F hF
    have h1 : p * Q.card ≤ 2 * p ^ 4 :=
      hsz.trans (Nat.mul_le_mul_right _ hdeg)
    have h2 : p * Q.card ≤ p * (2 * p ^ 3) := by
      calc p * Q.card ≤ 2 * p ^ 4 := h1
        _ = p * (2 * p ^ 3) := by ring
    exact Nat.le_of_mul_le_mul_left h2 hp_pos
  -- Case 1: nonzero common radical v with B_q(·, v) = 0 and ℓ(v) = 0
  by_cases hR : ∃ v : Fin 4 → ZMod p, v ≠ 0 ∧ (∀ x, qBilin F x v = 0) ∧ qLin F v = 0
  · obtain ⟨v, hvne, hBv, hlv⟩ := hR
    have hqv : qForm F v = 0 := by
      have h1 : 2 * qForm F v = 0 := by rw [← qBilin_self, hBv v]
      exact (mul_eq_zero.mp h1).resolve_left h2ne
    have hinv : ∀ x ∈ Q, ∀ t : ZMod p, x + t • v ∈ Q := by
      intro x hx t
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [eval_add_smul F hdeg x v t, hx.2, hqv]
      simp [qDer, hBv x, hlv]
    have hbound := cap_translation_bound hB hBQ v hvne hinv
    have hmul : p * B.card ≤ p * (4 * p ^ 2) := by
      calc p * B.card ≤ 2 * Q.card := hbound
        _ ≤ 2 * (2 * p ^ 3) := Nat.mul_le_mul_left 2 hQcard
        _ = p * (4 * p ^ 2) := by ring
    have hle4 : B.card ≤ 4 * p ^ 2 := Nat.le_of_mul_le_mul_left hmul hp_pos
    omega
  -- Case 2: nonzero radical vector e of B_q (automatically ℓ(e) ≠ 0)
  by_cases hRad : ∃ e : Fin 4 → ZMod p, e ≠ 0 ∧ ∀ x, qBilin F x e = 0
  · obtain ⟨e, hene, hBe⟩ := hRad
    have hle_ne : qLin F e ≠ 0 := by
      intro h0
      exact hR ⟨e, hene, hBe, h0⟩
    have hqe : qForm F e = 0 := by
      have h1 : 2 * qForm F e = 0 := by rw [← qBilin_self, hBe e]
      exact (mul_eq_zero.mp h1).resolve_left h2ne
    let a : Fin 4 → ZMod p := fun i => F.coeff (Finsupp.single i 1)
    have hexk : ∃ k : Fin 4, a k ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hle_ne
      simp [qLin, a, hall]
    obtain ⟨k, hak⟩ := hexk
    obtain ⟨u₀, hu₀_ne, hqu₀⟩ := exists_isotropic_fin3 hp3 (pullQuad3 F a k)
    let v₀ : Fin 4 → ZMod p := kerParam a k u₀
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      exact hu₀_ne (kerParam_inj a k (h0.trans (kerParam_zero a k).symm))
    have hqv₀ : qForm F v₀ = 0 := hqu₀
    have hlv₀ : qLin F v₀ = 0 := kerParam_mem a k hak u₀
    let dir : (Fin 4 → ZMod p) → (Fin 4 → ZMod p) :=
      fun x => v₀ - (qBilin F x v₀ * (qLin F e)⁻¹) • e
    have hdir_ne : ∀ x ∈ Q, dir x ≠ 0 := by
      intro x _ h0
      have hv0_eq : v₀ = (qBilin F x v₀ * (qLin F e)⁻¹) • e := sub_eq_zero.mp h0
      have hl : qLin F v₀ = (qBilin F x v₀ * (qLin F e)⁻¹) * qLin F e := by
        conv_lhs => rw [hv0_eq]
        exact qLin_smul F _ e
      rw [hlv₀] at hl
      have hc : qBilin F x v₀ * (qLin F e)⁻¹ = 0 := (mul_eq_zero.mp hl.symm).resolve_right hle_ne
      rw [hc, zero_smul] at hv0_eq
      exact hv₀_ne hv0_eq
    have hqdir : ∀ x, qForm F (dir x) = 0 := by
      intro x
      have h1 : dir x = v₀ + (-(qBilin F x v₀ * (qLin F e)⁻¹)) • e := by
        simp [dir, sub_eq_add_neg]
      rw [h1, qForm_add_smul, hqv₀, hBe v₀, hqe]
      ring
    have hDdir : ∀ x, qDer F x (dir x) = 0 := by
      intro x
      simp only [qDer, dir, qBilin_sub_right, qBilin_smul_right, qLin_sub, qLin_smul,
        hBe x, hlv₀, mul_zero, sub_zero, zero_sub]
      rw [mul_assoc, inv_mul_cancel₀ hle_ne, mul_one, add_neg_cancel]
    have hinv : ∀ x ∈ Q, ∀ t : ZMod p, x + t • dir x ∈ Q := by
      intro x hx t
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [eval_add_smul F hdeg x (dir x) t, hx.2, hDdir x, hqdir x]
      ring
    have hconst : ∀ x ∈ Q, ∀ t : ZMod p, dir (x + t • dir x) = dir x := by
      intro x _ t
      have hBvv : qBilin F (dir x) v₀ = 0 := by
        have hBv0v0 : qBilin F v₀ v₀ = 0 := by rw [qBilin_self, hqv₀, mul_zero]
        have hBev0 : qBilin F e v₀ = 0 := by rw [qBilin_symm]; exact hBe v₀
        simp only [dir, qBilin_sub_left, qBilin_smul_left, hBv0v0, hBev0, mul_zero, sub_zero]
      have hBstep : qBilin F (x + t • dir x) v₀ = qBilin F x v₀ := by
        rw [qBilin_add_left, qBilin_smul_left, hBvv, mul_zero, add_zero]
      simp only [dir, hBstep]
    have hbound := cap_foliation_bound hB hBQ dir hdir_ne hinv hconst
    have hmul : p * B.card ≤ p * (4 * p ^ 2) := by
      calc p * B.card ≤ 2 * Q.card := hbound
        _ ≤ 2 * (2 * p ^ 3) := Nat.mul_le_mul_left 2 hQcard
        _ = p * (4 * p ^ 2) := by ring
    have hle4 : B.card ≤ 4 * p ^ 2 := Nat.le_of_mul_le_mul_left hmul hp_pos
    omega
  -- Case 3: B_q is nondegenerate on Fin 4 → ZMod p
  have hBnd : ∀ v : Fin 4 → ZMod p, (∀ x, qBilin F x v = 0) → v = 0 := by
    intro v hv
    by_contra hne
    exact hRad ⟨v, hne, hv⟩
  let Bmat : (Fin 4 → ZMod p) → (Fin 4 → ZMod p) := fun x k => qBilin F x (Pi.single k 1)
  have hBmat_inj : Function.Injective Bmat := by
    intro x₁ x₂ heq
    have hsub : ∀ v, qBilin F v (x₁ - x₂) = 0 := by
      intro v
      rw [qBilin_symm, qBilin_eq_sum_single]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hk := congrFun heq k
      simp only [Bmat] at hk
      rw [qBilin_sub_left, hk, sub_self, zero_mul]
    exact sub_eq_zero.mp (hBnd (x₁ - x₂) hsub)
  have hBmat_surj : Function.Surjective Bmat := (Finite.injective_iff_bijective.mp hBmat_inj).2
  obtain ⟨x₀, hx₀⟩ := hBmat_surj (fun k => -F.coeff (Finsupp.single k 1))
  have hBx₀ : ∀ v, qBilin F x₀ v = -qLin F v := by
    intro v
    rw [qBilin_eq_sum_single]
    simp only [qLin, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := congrFun hx₀ k
    simp only [Bmat] at hk
    rw [hk]
    ring
  have hDx₀ : ∀ v, qDer F x₀ v = 0 := by
    intro v
    simp [qDer, hBx₀ v]
  let c' : ZMod p := MvPolynomial.eval x₀ F
  have heval_shift : ∀ x, MvPolynomial.eval x F = c' + qForm F (x - x₀) := by
    intro x
    have hx : x = x₀ + (1 : ZMod p) • (x - x₀) := by simp
    conv_lhs => rw [hx]
    rw [eval_add_smul F hdeg x₀ (x - x₀) 1, hDx₀]
    simp [c']
  have hDer_shift : ∀ x v, qDer F x v = qBilin F (x - x₀) v := by
    intro x v
    unfold qDer
    have hx : x = (x - x₀) + x₀ := by simp
    conv_lhs => rw [hx, qBilin_add_left, hBx₀ v]
    ring
  -- Subcase 3a: cone (c' = 0)
  by_cases hc' : c' = 0
  · let B' := B.erase x₀
    let Q' := Q.erase x₀
    have hB'Q' : B' ⊆ Q' := Finset.erase_subset_erase x₀ hBQ
    let Rel : (Fin 4 → ZMod p) → (Fin 4 → ZMod p) → Prop :=
      fun x y => ∃ t : ZMod p, t ≠ 0 ∧ y = x₀ + t • (x - x₀)
    have hcone : (p - 1) * B'.card ≤ 2 * Q'.card := by
      classical
      refine cap_rel_bound Rel (p - 1) (fun x hx => ?_) (fun y hy => ?_)
      · have hxne : x ≠ x₀ := (Finset.mem_erase.mp hx).1
        have hxQ : x ∈ Q := hBQ (Finset.mem_of_mem_erase hx)
        have hqx : qForm F (x - x₀) = 0 := by
          have := (Finset.mem_filter.mp hxQ).2
          rw [heval_shift, hc', zero_add] at this
          exact this
        have hcard : p - 1 = ((univ : Finset (ZMod p)).erase 0).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ 0)]
          simp [ZMod.card]
        rw [hcard]
        refine Finset.card_le_card_of_injOn (fun t : ZMod p => x₀ + t • (x - x₀)) ?_ ?_
        · intro t ht
          have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
          have hmemQ : x₀ + t • (x - x₀) ∈ Q := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [heval_shift, hc', zero_add, add_sub_cancel_left, qForm_smul, hqx, mul_zero]
          have hne0 : x₀ + t • (x - x₀) ≠ x₀ := by
            intro h
            have h1 : t • (x - x₀) = 0 := by simpa using congrArg (· - x₀) h
            rcases smul_eq_zero.mp h1 with ht' | hx'
            · exact ht0 ht'
            · exact hxne (sub_eq_zero.mp hx')
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne0, hmemQ⟩, ⟨t, ht0, rfl⟩⟩
        · intro t₁ _ t₂ _ heq
          have h1 : (t₁ - t₂) • (x - x₀) = 0 := by
            rw [sub_smul, add_left_cancel heq, sub_self]
          rcases smul_eq_zero.mp h1 with ht | hx'
          · exact sub_eq_zero.mp ht
          · exact absurd (sub_eq_zero.mp hx') hxne
      · refine cap_subset_line_card_le_two hB
          ((Finset.filter_subset (fun x => Rel x y) B').trans (Finset.erase_subset x₀ B)) x₀ (y - x₀) ?_
        intro x hx
        obtain ⟨_, t, ht0, hrel⟩ := Finset.mem_filter.mp hx
        refine ⟨t⁻¹, ?_⟩
        have h1 : y - x₀ = t • (x - x₀) := by rw [hrel, add_sub_cancel_left]
        have h2 : t⁻¹ • (y - x₀) = x - x₀ := by
          rw [h1, smul_smul, inv_mul_cancel₀ ht0, one_smul]
        rw [h2, add_comm, sub_add_cancel]
    have hQ'le : Q'.card ≤ Q.card := Finset.card_le_card (Finset.erase_subset x₀ Q)
    have h2p : p ≤ 2 * (p - 1) := by omega
    have hmul : p * B'.card ≤ p * (8 * p ^ 2) := by
      calc p * B'.card ≤ (2 * (p - 1)) * B'.card := Nat.mul_le_mul_right _ h2p
        _ = 2 * ((p - 1) * B'.card) := by ring
        _ ≤ 2 * (2 * Q'.card) := Nat.mul_le_mul_left 2 hcone
        _ ≤ 2 * (2 * Q.card) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 hQ'le)
        _ ≤ 2 * (2 * (2 * p ^ 3)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 hQcard)
        _ = p * (8 * p ^ 2) := by ring
    have hB'le : B'.card ≤ 8 * p ^ 2 := Nat.le_of_mul_le_mul_left hmul hp_pos
    have hBsplit : B.card ≤ B'.card + 1 := by
      change B.card ≤ (B.erase x₀).card + 1
      by_cases hx₀B : x₀ ∈ B
      · have := Finset.card_erase_add_one hx₀B
        omega
      · rw [Finset.erase_eq_of_notMem hx₀B]
        omega
    have hp2_ge : 1 ≤ p ^ 2 := by nlinarith
    omega
  -- Subcase 3b: smooth quadric (c' ≠ 0)
  let Nq : Finset (Fin 4 → ZMod p) :=
    (univ : Finset (Fin 4 → ZMod p)).filter (fun v => v ≠ 0 ∧ qForm F v = 0)
  have hper_v : ∀ v ∈ Nq,
      p * (B.filter (fun x => qDer F x v = 0)).card ≤
        2 * (Q.filter (fun x => qDer F x v = 0)).card := by
    intro v hv
    obtain ⟨hvne, hqv⟩ := (Finset.mem_filter.mp hv).2
    refine cap_translation_bound
      (fun s hs hcard => hB s (hs.trans (Finset.filter_subset _ _)) hcard)
      (Finset.filter_subset_filter _ hBQ) v hvne ?_
    intro x hx t
    obtain ⟨hxQ, hDxv⟩ := Finset.mem_filter.mp hx
    have hFx : MvPolynomial.eval x F = 0 := (Finset.mem_filter.mp hxQ).2
    have hBvv : qBilin F v v = 0 := by rw [qBilin_self, hqv, mul_zero]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [eval_add_smul F hdeg x v t, hFx, hDxv, hqv]; ring
    · rw [qDer_add_smul, hDxv, hBvv]; ring
  have hsum_ineq :
      p * ∑ x ∈ B, (Nq.filter (fun v => qDer F x v = 0)).card ≤
        2 * ∑ x ∈ Q, (Nq.filter (fun v => qDer F x v = 0)).card := by
    have hL : ∑ v ∈ Nq, (B.filter (fun x => qDer F x v = 0)).card =
        ∑ x ∈ B, (Nq.filter (fun v => qDer F x v = 0)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hR' : ∑ v ∈ Nq, (Q.filter (fun x => qDer F x v = 0)).card =
        ∑ x ∈ Q, (Nq.filter (fun v => qDer F x v = 0)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [← hL, ← hR', Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum hper_v
  have hcount_x : ∀ x ∈ Q, (Nq.filter (fun v => qDer F x v = 0)).card = p ^ 2 - 1 := by
    intro x hx
    let y : Fin 4 → ZMod p := x - x₀
    have hqy : qForm F y = -c' := by
      have hFx : MvPolynomial.eval x F = 0 := (Finset.mem_filter.mp hx).2
      rw [heval_shift] at hFx
      exact eq_neg_of_add_eq_zero_right hFx
    have hByy : qBilin F y y ≠ 0 := by
      rw [qBilin_self, hqy]
      exact mul_ne_zero h2ne (neg_ne_zero.mpr hc')
    let a : Fin 4 → ZMod p := fun k => qBilin F y (Pi.single k 1)
    have hD_eq : ∀ v, qDer F x v = ∑ k : Fin 4, a k * v k := by
      intro v
      rw [hDer_shift, qBilin_eq_sum_single]
    have hexk : ∃ k : Fin 4, a k ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hByy
      rw [qBilin_eq_sum_single]
      exact Finset.sum_eq_zero fun k _ => by simp [a, hall k]
    obtain ⟨k, hak⟩ := hexk
    let Q3 := pullQuad3 F a k
    have hQ3_nd : ∀ u : Fin 3 → ZMod p, (∀ w, Q3.B u w = 0) → u = 0 := by
      intro u hu
      let w0 : Fin 4 → ZMod p := kerParam a k u
      have hw0_orth : qBilin F y w0 = 0 := by
        rw [qBilin_eq_sum_single]
        exact kerParam_mem a k hak u
      have hall : ∀ z : Fin 4 → ZMod p, qBilin F z w0 = 0 := by
        intro z
        let t : ZMod p := qBilin F y z * (qBilin F y y)⁻¹
        let z' : Fin 4 → ZMod p := z - t • y
        have hz'_orth : ∑ j : Fin 4, a j * z' j = 0 := by
          rw [← qBilin_eq_sum_single]
          simp only [z', qBilin_sub_right, qBilin_smul_right, t]
          rw [mul_assoc, inv_mul_cancel₀ hByy, mul_one, sub_self]
        obtain ⟨u', hu'⟩ := kerParam_surj a k hak z' hz'_orth
        have hBz' : qBilin F z' w0 = 0 := by
          rw [← hu', qBilin_symm]
          exact hu u'
        have hz_eq : z = z' + t • y := by simp [z']
        rw [hz_eq, qBilin_add_left, qBilin_smul_left, hBz', hw0_orth, mul_zero, add_zero]
      have hw0_zero : w0 = 0 := hBnd w0 hall
      exact kerParam_inj a k (hw0_zero.trans (kerParam_zero a k).symm)
    have hcard3 : ((univ : Finset (Fin 3 → ZMod p)).filter (fun u => Q3.q u = 0)).card = p ^ 2 :=
      card_isotropic_fin3 hp3 Q3 hQ3_nd
    let Zall : Finset (Fin 4 → ZMod p) :=
      (univ : Finset (Fin 4 → ZMod p)).filter (fun v => qDer F x v = 0 ∧ qForm F v = 0)
    have hZall_card : Zall.card = p ^ 2 := by
      rw [← hcard3]
      symm
      refine Finset.card_bij (fun u _ => kerParam a k u) ?_ ?_ ?_
      · intro u hu
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, (Finset.mem_filter.mp hu).2⟩
        rw [hD_eq]
        exact kerParam_mem a k hak u
      · intro u₁ _ u₂ _ heq
        exact kerParam_inj a k heq
      · intro v hv
        obtain ⟨hDv, hqv⟩ := (Finset.mem_filter.mp hv).2
        rw [hD_eq] at hDv
        obtain ⟨u, rfl⟩ := kerParam_surj a k hak v hDv
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqv⟩, rfl⟩
    have h0mem : (0 : Fin 4 → ZMod p) ∈ Zall := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, qForm_zero F⟩
      rw [hDer_shift, qBilin_zero_right]
    have hNq_eq : Nq.filter (fun v => qDer F x v = 0) = Zall.erase 0 := by
      ext v
      simp only [Nq, Zall, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
      tauto
    rw [hNq_eq, Finset.card_erase_of_mem h0mem, hZall_card]
  have hsumB : ∑ x ∈ B, (Nq.filter (fun v => qDer F x v = 0)).card = B.card * (p ^ 2 - 1) := by
    rw [Finset.sum_congr rfl (fun x hx => hcount_x x (hBQ hx)), Finset.sum_const, smul_eq_mul]
  have hsumQ : ∑ x ∈ Q, (Nq.filter (fun v => qDer F x v = 0)).card = Q.card * (p ^ 2 - 1) := by
    rw [Finset.sum_congr rfl hcount_x, Finset.sum_const, smul_eq_mul]
  rw [hsumB, hsumQ] at hsum_ineq
  have hp2_pos : 0 < p ^ 2 - 1 := by
    have : 2 ≤ p ^ 2 := by nlinarith
    omega
  have hcancel : p * B.card ≤ 2 * Q.card := by
    have h1 : (p * B.card) * (p ^ 2 - 1) ≤ (2 * Q.card) * (p ^ 2 - 1) := by
      simpa [mul_assoc] using hsum_ineq
    exact Nat.le_of_mul_le_mul_right h1 hp2_pos
  have hmul : p * B.card ≤ p * (4 * p ^ 2) := by
    calc p * B.card ≤ 2 * Q.card := hcancel
      _ ≤ 2 * (2 * p ^ 3) := Nat.mul_le_mul_left 2 hQcard
      _ = p * (4 * p ^ 2) := by ring
  have hle4 : B.card ≤ 4 * p ^ 2 := Nat.le_of_mul_le_mul_left hmul hp_pos
  omega

end MainBound

end Green68Quadric

/-- Main solution proving `OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1.H1`. -/
theorem OMA.solution :
    OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1.H1 := by
  intro ε hε
  refine ⟨16, fun p hp B hB F hF hdeg hvan => ?_⟩
  have hnat : B.card ≤ 16 * p ^ 2 :=
    Green68Quadric.card_cap_on_quadric_le B hB F hF hdeg hvan
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
    have : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    exact_mod_cast this
  have hrpow : ((p ^ 2 : ℕ) : ℝ) ≤ (p : ℝ) ^ (2 + ε) := by
    calc
      ((p ^ 2 : ℕ) : ℝ) = (p : ℝ) ^ (2 : ℝ) := by
        rw [Nat.cast_pow, Real.rpow_two]
      _ ≤ (p : ℝ) ^ (2 + ε) :=
        Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  calc
    (B.card : ℝ) ≤ ((16 * p ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = 16 * ((p ^ 2 : ℕ) : ℝ) := by push_cast; ring
    _ ≤ 16 * (p : ℝ) ^ (2 + ε) := by
      exact mul_le_mul_of_nonneg_left hrpow (by norm_num)
