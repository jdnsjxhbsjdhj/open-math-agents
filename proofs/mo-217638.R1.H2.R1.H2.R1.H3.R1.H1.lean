import OMAReductions.R_mo_217638_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
Proof of `mo-217638.R1.H2.R1.H2.R1.H3.R1.H1`: ultraproduct and countable-subfield embedding
collapse for the five-axiom countable-field invariant `Good`.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_mo_217638_R1_H2_R1_H2_R1_H3_R1_H1

open MvPolynomial
open scoped Polynomial

private def IsPrimeToPClosed (p : ℕ) (M : Type) [Field M] : Prop :=
  ∀ g : M[X], 1 ≤ g.natDegree → ¬ p ∣ g.natDegree → ∃ r : M, g.eval r = 0

private def IsC32UpTo (p D : ℕ) (M : Type) [Field M] : Prop :=
  ∀ d, 2 ≤ d → d ≤ D → p ∣ d →
    ∀ f : MvPolynomial (Fin (Nat.sqrt (d ^ 3) + 1)) M, f.IsHomogeneous d →
      ∃ x : Fin (Nat.sqrt (d ^ 3) + 1) → M, x ≠ 0 ∧ eval x f = 0

private def Good (p n0 D : ℕ) (K : Type) [Field K] (F : MvPolynomial (Fin n0) K) : Prop :=
  ∃ (M : Type) (_ : Field M) (ψ : K →+* M),
    IsPrimeToPClosed p M ∧
    IsC32UpTo p D M ∧
    ∀ x : Fin n0 → M, x ≠ 0 → eval x (map ψ F) ≠ 0

private lemma countable_subfield_closure {M : Type} [Field M] {s : Set M} (hs : s.Countable) :
    Countable (Subfield.closure s) := by
  have : Countable s := hs.to_subtype
  have h1 : Cardinal.mk (Subfield.closure s) ≤ max (Cardinal.mk s) Cardinal.aleph0 :=
    Subfield.cardinalMk_closure_le_max s
  have h2 : Cardinal.mk s ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  exact Cardinal.mk_le_aleph0_iff.mp (h1.trans (max_le h2 le_rfl))

private lemma eval_map_apply {K L : Type} [CommSemiring K] [CommSemiring L] {n : ℕ}
    (φ : K →+* L) (x : Fin n → K) (f : MvPolynomial (Fin n) K) :
    eval (fun i => φ (x i)) (map φ f) = φ (eval x f) := by
  rw [eval_map]
  exact (hom_eval₂ f (RingHom.id K) φ x).symm

private lemma deg_pos_of_irreducible {K : Type} [Field K] {g : K[X]} (hg : Irreducible g) :
    1 ≤ g.natDegree := by
  by_contra h
  have h0 : g.natDegree = 0 := by omega
  have hC : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
  have hc0 : g.coeff 0 ≠ 0 := by
    intro hc
    apply hg.ne_zero
    rw [hC, hc, map_zero]
  have hu : IsUnit g := by
    rw [hC]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
  exact hg.not_isUnit hu

private def ultIdeal (M : ℕ → Type) [∀ m, Field (M m)] (U : Ultrafilter ℕ) :
    Ideal (∀ m, M m) where
  carrier := {a | {m | a m = 0} ∈ U}
  add_mem' {a b} ha hb := by
    have hsub : {m | a m = 0} ∩ {m | b m = 0} ⊆ {m | (a + b) m = 0} := by
      intro m ⟨hma, hmb⟩
      change a m + b m = 0
      rw [hma, hmb, add_zero]
    exact Filter.mem_of_superset (Filter.inter_mem ha hb) hsub
  zero_mem' := by
    change {m : ℕ | (0 : ∀ k, M k) m = 0} ∈ U
    have hset : {m : ℕ | (0 : ∀ k, M k) m = 0} = Set.univ := by
      ext m
      simp
    rw [hset]
    exact Filter.univ_mem
  smul_mem' c {a} ha := by
    have hsub : {m | a m = 0} ⊆ {m | (c • a) m = 0} := by
      intro m hma
      change c m * a m = 0
      rw [hma, mul_zero]
    exact Filter.mem_of_superset ha hsub

private lemma ultIdeal_isMaximal (M : ℕ → Type) [∀ m, Field (M m)] (U : Ultrafilter ℕ) :
    (ultIdeal M U).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · intro h1
    have hemp : {m : ℕ | (1 : ∀ k, M k) m = 0} = ∅ := by
      ext m
      simp
    have hmem : (∅ : Set ℕ) ∈ U := by
      change {m : ℕ | (1 : ∀ k, M k) m = 0} ∈ U at h1
      rwa [hemp] at h1
    exact Ultrafilter.empty_notMem hmem
  · intro J x hIJ hxI hxJ
    have hnot : {m | x m = 0} ∉ U := hxI
    have hne : {m | x m ≠ 0} ∈ U := by
      have hc : {m | x m = 0}ᶜ ∈ U := (Ultrafilter.compl_mem_iff_notMem).2 hnot
      exact hc
    let y : ∀ m, M m := fun m => (x m)⁻¹
    have h1sub : 1 - y * x ∈ ultIdeal M U := by
      have hsub : {m | x m ≠ 0} ⊆ {m | (1 - y * x) m = 0} := by
        intro m hm
        change 1 - (x m)⁻¹ * x m = 0
        rw [inv_mul_cancel₀ hm, sub_self]
      exact Filter.mem_of_superset hne hsub
    have h1J : 1 - y * x ∈ J := hIJ h1sub
    have hyxJ : y * x ∈ J := J.mul_mem_left y hxJ
    have hadd : (1 - y * x) + y * x ∈ J := J.add_mem h1J hyxJ
    simpa using hadd

private lemma ult_mk_eq_iff {M : ℕ → Type} [∀ m, Field (M m)] {U : Ultrafilter ℕ}
    (a b : ∀ m, M m) :
    Ideal.Quotient.mk (ultIdeal M U) a = Ideal.Quotient.mk (ultIdeal M U) b ↔
      {m | a m = b m} ∈ U := by
  rw [Ideal.Quotient.eq]
  change {m | (a - b) m = 0} ∈ U ↔ {m | a m = b m} ∈ U
  have hset : {m | (a - b) m = 0} = {m | a m = b m} := by
    ext m
    simp [sub_eq_zero]
  rw [hset]

private lemma ult_mk_eq_zero_iff {M : ℕ → Type} [∀ m, Field (M m)] {U : Ultrafilter ℕ}
    (a : ∀ m, M m) :
    Ideal.Quotient.mk (ultIdeal M U) a = 0 ↔ {m | a m = 0} ∈ U := by
  simpa using (ult_mk_eq_iff (U := U) a 0)

private lemma ult_mk_ne_zero_iff {M : ℕ → Type} [∀ m, Field (M m)] {U : Ultrafilter ℕ}
    (a : ∀ m, M m) :
    Ideal.Quotient.mk (ultIdeal M U) a ≠ 0 ↔ {m | a m ≠ 0} ∈ U := by
  rw [ne_eq, ult_mk_eq_zero_iff]
  simpa [Set.compl_def] using (Ultrafilter.compl_mem_iff_notMem (f := U) (s := {m | a m = 0})).symm

private lemma hyperfilter_tail_mem (m : ℕ) : {k : ℕ | m ≤ k} ∈ Filter.hyperfilter ℕ := by
  have hcof : {k : ℕ | m ≤ k} ∈ (Filter.cofinite : Filter ℕ) := by
    rw [Filter.mem_cofinite]
    have hcompl : {k : ℕ | m ≤ k}ᶜ = {k : ℕ | k < m} := by
      ext k
      simp [not_le]
    rw [hcompl]
    exact Set.finite_lt_nat m
  exact Filter.hyperfilter_le_cofinite hcof

private def chainTrans {G : ℕ → Type} [∀ m, Field (G m)]
    (s : ∀ m, G m →+* G (m + 1)) (m : ℕ) : ∀ k : ℕ, m ≤ k → G m →+* G k
  | 0, h => by
      have hm : m = 0 := Nat.eq_zero_of_le_zero h
      subst hm
      exact RingHom.id (G 0)
  | k + 1, h =>
      if hle : m ≤ k then
        (s k).comp (chainTrans s m k hle)
      else by
        have hm : m = k + 1 := by omega
        subst hm
        exact RingHom.id (G (k + 1))

private lemma chainTrans_comp_ι {L : Type} [Field L]
    {G : ℕ → Type} [∀ m, Field (G m)]
    (s : ∀ m, G m →+* G (m + 1)) (ι : ∀ m, G m →+* L)
    (hcomp : ∀ m, (ι (m + 1)).comp (s m) = ι m) :
    ∀ m k (h : m ≤ k), (ι k).comp (chainTrans s m k h) = ι m := by
  intro m k
  induction k with
  | zero =>
      intro h
      have hm : m = 0 := Nat.eq_zero_of_le_zero h
      subst hm
      simp [chainTrans]
  | succ k ih =>
      intro h
      by_cases hle : m ≤ k
      · simp only [chainTrans, hle, ↓reduceDIte]
        rw [← RingHom.comp_assoc, hcomp k, ih hle]
      · have hm : m = k + 1 := by omega
        subst hm
        simp [chainTrans, hle]

private lemma chainTrans_zero_map_F {n0 : ℕ} {G : ℕ → Type} [∀ m, Field (G m)]
    (s : ∀ m, G m →+* G (m + 1)) (F : ∀ m, MvPolynomial (Fin n0) (G m))
    (hFstep : ∀ m, map (s m) (F m) = F (m + 1)) :
    ∀ k, map (chainTrans s 0 k (Nat.zero_le k)) (F 0) = F k := by
  intro k
  induction k with
  | zero =>
      simp [chainTrans, map_id]
  | succ k ih =>
      have hle : 0 ≤ k := Nat.zero_le k
      simp only [chainTrans, hle, ↓reduceDIte]
      rw [← map_map, ih, hFstep k]

private lemma ult_isPrimeToPClosed {p : ℕ} {M : ℕ → Type} [∀ m, Field (M m)]
    (U : Ultrafilter ℕ) (hMcl : ∀ m, IsPrimeToPClosed p (M m)) :
    letI : (ultIdeal M U).IsMaximal := ultIdeal_isMaximal M U
    letI : Field ((∀ m, M m) ⧸ ultIdeal M U) := Ideal.Quotient.field (ultIdeal M U)
    IsPrimeToPClosed p ((∀ m, M m) ⧸ ultIdeal M U) := by
  let : (ultIdeal M U).IsMaximal := ultIdeal_isMaximal M U
  let : Field ((∀ m, M m) ⧸ ultIdeal M U) := Ideal.Quotient.field (ultIdeal M U)
  let mk : (∀ m, M m) →+* ((∀ m, M m) ⧸ ultIdeal M U) := Ideal.Quotient.mk (ultIdeal M U)
  intro g hgdeg hgndiv
  set e := g.natDegree
  have hrep : ∀ j : ℕ, ∃ c : ∀ m, M m, mk c = g.coeff j :=
    fun j => Ideal.Quotient.mk_surjective (g.coeff j)
  choose c hc using hrep
  let gk : ∀ m, (M m)[X] := fun m =>
    ∑ j ∈ Finset.range (e + 1), Polynomial.monomial j (c j m)
  have hce : mk (c e) ≠ 0 := by
    rw [hc e]
    exact Polynomial.leadingCoeff_ne_zero.mpr (by
      intro hg0
      have he0 : e = 0 := by
        change g.natDegree = 0
        rw [hg0, Polynomial.natDegree_zero]
      omega)
  have hgood : {m | c e m ≠ 0} ∈ U := (ult_mk_ne_zero_iff (c e)).1 hce
  have hdeg_gk : ∀ m, c e m ≠ 0 → (gk m).natDegree = e := by
    intro m hm
    have hcoeff_e : (gk m).coeff e = c e m := by
      simp [gk, Polynomial.coeff_monomial]
    have hle : (gk m).natDegree ≤ e := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
      intro j hj
      have hjle : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact (Polynomial.natDegree_monomial_le (c j m)).trans hjle
    have hge : e ≤ (gk m).natDegree :=
      Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_e]; exact hm)
    exact le_antisymm hle hge
  have hroot_m : ∀ m, ∃ r : M m, c e m ≠ 0 → (gk m).eval r = 0 := by
    intro m
    by_cases hm : c e m ≠ 0
    · have hd : (gk m).natDegree = e := hdeg_gk m hm
      rcases hMcl m (gk m) (by rw [hd]; exact hgdeg) (by rw [hd]; exact hgndiv) with ⟨r, hr⟩
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h => (hm h).elim⟩
  choose r hr using hroot_m
  refine ⟨mk r, ?_⟩
  have hgsum : g = ∑ j ∈ Finset.range (e + 1), Polynomial.monomial j (mk (c j)) := by
    rw [Polynomial.as_sum_range_C_mul_X_pow g]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [hc j, Polynomial.C_mul_X_pow_eq_monomial]
  have heval_eq : g.eval (mk r) = mk (fun m => (gk m).eval (r m)) := by
    rw [hgsum, Polynomial.eval_finsetSum]
    have hterm : ∀ j ∈ Finset.range (e + 1),
        (Polynomial.monomial j (mk (c j))).eval (mk r) =
          mk (fun m => (Polynomial.monomial j (c j m)).eval (r m)) := by
      intro j _
      rw [Polynomial.eval_monomial, ← map_pow, ← map_mul]
      congr 1
      ext m
      simp [Polynomial.eval_monomial]
    rw [Finset.sum_congr rfl hterm, ← map_sum]
    congr 1
    ext m
    simp [gk, Polynomial.eval_finsetSum]
  rw [heval_eq, ult_mk_eq_zero_iff]
  exact Filter.mem_of_superset hgood (fun m hm => hr m hm)

private lemma ult_isC32UpTo {p D : ℕ} {M : ℕ → Type} [∀ m, Field (M m)]
    (U : Ultrafilter ℕ) (hMc32 : ∀ m, IsC32UpTo p D (M m)) :
    letI : (ultIdeal M U).IsMaximal := ultIdeal_isMaximal M U
    letI : Field ((∀ m, M m) ⧸ ultIdeal M U) := Ideal.Quotient.field (ultIdeal M U)
    IsC32UpTo p D ((∀ m, M m) ⧸ ultIdeal M U) := by
  let : (ultIdeal M U).IsMaximal := ultIdeal_isMaximal M U
  let : Field ((∀ m, M m) ⧸ ultIdeal M U) := Ideal.Quotient.field (ultIdeal M U)
  let mk : (∀ m, M m) →+* ((∀ m, M m) ⧸ ultIdeal M U) := Ideal.Quotient.mk (ultIdeal M U)
  intro d hd2 hdD hpdiv
  set N := Nat.sqrt (d ^ 3) + 1
  intro f hfhom
  have hrep : ∀ μ : Fin N →₀ ℕ, ∃ c : ∀ m, M m, mk c = coeff μ f :=
    fun μ => Ideal.Quotient.mk_surjective (coeff μ f)
  choose c hc using hrep
  let fseq : MvPolynomial (Fin N) (∀ m, M m) :=
    ∑ μ ∈ f.support, monomial μ (c μ)
  have hfmap : map mk fseq = f := by
    rw [map_sum]
    conv_rhs => rw [← support_sum_monomial_coeff f]
    refine Finset.sum_congr rfl ?_
    intro μ _
    rw [map_monomial, hc μ]
  let fk : ∀ m, MvPolynomial (Fin N) (M m) := fun m =>
    map (Pi.evalRingHom M m) fseq
  have hfkhom : ∀ m, (fk m).IsHomogeneous d := by
    intro m
    have hseq : fseq.IsHomogeneous d := by
      refine IsHomogeneous.sum f.support (fun μ => monomial μ (c μ)) d ?_
      intro μ hμ
      exact isWeightedHomogeneous_monomial 1 μ (c μ) (hfhom (mem_support_iff.mp hμ))
    exact hseq.map (Pi.evalRingHom M m)
  have hsol_m : ∀ m, ∃ x : Fin N → M m, x ≠ 0 ∧ eval x (fk m) = 0 :=
    fun m => hMc32 m d hd2 hdD hpdiv (fk m) (hfkhom m)
  choose xm hxm_ne hxm_ev using hsol_m
  let S : Set (Set ℕ) := Set.range (fun i : Fin N => {m : ℕ | xm m i ≠ 0})
  have hSfin : S.Finite := Set.finite_range _
  have hSunion : ⋃₀ S = Set.univ := by
    ext m
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true, S, Set.mem_range]
    have hex : ∃ i : Fin N, xm m i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hxm_ne m
      ext i
      exact hall i
    rcases hex with ⟨i, hi⟩
    exact ⟨{k | xm k i ≠ 0}, ⟨i, rfl⟩, hi⟩
  have hSmem : ⋃₀ S ∈ U := by
    rw [hSunion]
    exact Filter.univ_mem
  rcases (Ultrafilter.finite_sUnion_mem_iff hSfin).1 hSmem with ⟨t, ⟨i0, rfl⟩, hi0⟩
  let xseq : Fin N → (∀ m, M m) := fun i m => xm m i
  refine ⟨fun i => mk (xseq i), ?_, ?_⟩
  · intro h0
    have hi0_eq : mk (xseq i0) = 0 := congr_fun h0 i0
    have hi0_not : mk (xseq i0) ≠ 0 := (ult_mk_ne_zero_iff (xseq i0)).2 hi0
    exact hi0_not hi0_eq
  · rw [← hfmap, eval_map_apply, ult_mk_eq_zero_iff]
    have hev_k : ∀ m, (eval xseq fseq) m = 0 := by
      intro m
      have h1 : (Pi.evalRingHom M m) (eval xseq fseq) =
          eval (fun i => (Pi.evalRingHom M m) (xseq i)) (map (Pi.evalRingHom M m) fseq) :=
        (eval_map_apply (Pi.evalRingHom M m) xseq fseq).symm
      simpa [fk, xseq] using h1.trans (hxm_ev m)
    have hset : {m | (eval xseq fseq) m = 0} = Set.univ := by
      ext m
      simp [hev_k m]
    rw [hset]
    exact Filter.univ_mem

private lemma good_chain {p d0 n0 D : ℕ}
    (L : Type) [Field L] [Countable L]
    (G : ℕ → Type) [∀ m, Field (G m)] [∀ m, Countable (G m)]
    (s : ∀ m, G m →+* G (m + 1)) (ι : ∀ m, G m →+* L)
    (hcomp : ∀ m, (ι (m + 1)).comp (s m) = ι m)
    (hsurj : ∀ x : L, ∃ m y, ι m y = x)
    (F : ∀ m, MvPolynomial (Fin n0) (G m)) (_hF0hom : (F 0).IsHomogeneous d0)
    (hFstep : ∀ m, map (s m) (F m) = F (m + 1))
    (hgood : ∀ m, Good p n0 D (G m) (F m)) :
    Good p n0 D L (map (ι 0) (F 0)) := by
  choose M instM ψ hMcl hMc32 hFaniso using hgood
  let : ∀ m, Field (M m) := instM
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  let : (ultIdeal M U).IsMaximal := ultIdeal_isMaximal M U
  let : Field ((∀ m, M m) ⧸ ultIdeal M U) := Ideal.Quotient.field (ultIdeal M U)
  let Ult := (∀ m, M m) ⧸ ultIdeal M U
  let mk : (∀ m, M m) →+* Ult := Ideal.Quotient.mk (ultIdeal M U)
  let raw : L → (∀ m, M m) := fun x =>
    let m := (hsurj x).choose
    let y := (hsurj x).choose_spec.choose
    fun k => if h : m ≤ k then ψ k (chainTrans s m k h y) else 0
  have hraw_eq : ∀ (x : L) (m : ℕ) (y : G m), ι m y = x →
      {k : ℕ | ∃ h : m ≤ k, raw x k = ψ k (chainTrans s m k h y)} ∈ U := by
    intro x m y hy
    let m0 := (hsurj x).choose
    let y0 := (hsurj x).choose_spec.choose
    have hy0 : ι m0 y0 = x := (hsurj x).choose_spec.choose_spec
    have htail : {k : ℕ | max m m0 ≤ k} ∈ U := hyperfilter_tail_mem (max m m0)
    refine Filter.mem_of_superset htail ?_
    intro k hk
    have hmk : m ≤ k := le_trans (le_max_left m m0) hk
    have hm0k : m0 ≤ k := le_trans (le_max_right m m0) hk
    refine ⟨hmk, ?_⟩
    have hιeq : ι k (chainTrans s m0 k hm0k y0) = ι k (chainTrans s m k hmk y) := by
      have h1 := RingHom.congr_fun (chainTrans_comp_ι s ι hcomp m0 k hm0k) y0
      have h2 := RingHom.congr_fun (chainTrans_comp_ι s ι hcomp m k hmk) y
      dsimp only [RingHom.comp_apply] at h1 h2
      rw [h1, h2, hy0, hy]
    have hteq : chainTrans s m0 k hm0k y0 = chainTrans s m k hmk y := (ι k).injective hιeq
    simp only [raw, m0, y0, hm0k, ↓reduceDIte, hteq]
  let Ψ : L →+* Ult :=
    { toFun := fun x => mk (raw x)
      map_one' := by
        rw [← map_one mk, ult_mk_eq_iff]
        refine Filter.mem_of_superset (hraw_eq 1 0 1 (map_one (ι 0))) ?_
        intro k ⟨hk, hval⟩
        change raw 1 k = 1
        rw [hval, map_one, map_one]
      map_zero' := by
        rw [← map_zero mk, ult_mk_eq_iff]
        refine Filter.mem_of_superset (hraw_eq 0 0 0 (map_zero (ι 0))) ?_
        intro k ⟨hk, hval⟩
        change raw 0 k = 0
        rw [hval, map_zero, map_zero]
      map_add' := fun x1 x2 => by
        rcases hsurj x1 with ⟨m1, y1, hy1⟩
        rcases hsurj x2 with ⟨m2, y2, hy2⟩
        let M0 := max m1 m2
        have h1M : m1 ≤ M0 := le_max_left m1 m2
        have h2M : m2 ≤ M0 := le_max_right m1 m2
        let z : G M0 := chainTrans s m1 M0 h1M y1 + chainTrans s m2 M0 h2M y2
        have hz : ι M0 z = x1 + x2 := by
          have h1 := RingHom.congr_fun (chainTrans_comp_ι s ι hcomp m1 M0 h1M) y1
          have h2 := RingHom.congr_fun (chainTrans_comp_ι s ι hcomp m2 M0 h2M) y2
          dsimp only [RingHom.comp_apply] at h1 h2
          dsimp only [z]
          rw [map_add, h1, h2, hy1, hy2]
        rw [← map_add mk, ult_mk_eq_iff]
        have h12 := Filter.inter_mem (hraw_eq x1 m1 y1 hy1) (hraw_eq x2 m2 y2 hy2)
        have hall := Filter.inter_mem (hraw_eq (x1 + x2) M0 z hz) h12
        refine Filter.mem_of_superset hall ?_
        intro k ⟨⟨hkM, hvz⟩, ⟨hk1, hv1⟩, ⟨hk2, hv2⟩⟩
        have hιeq : ι k (chainTrans s M0 k hkM z) =
            ι k (chainTrans s m1 k hk1 y1 + chainTrans s m2 k hk2 y2) := by
          have ha := RingHom.congr_fun (chainTrans_comp_ι s ι hcomp M0 k hkM) z
          have hb := RingHom.congr_fun (chainTrans_comp_ι s ι hcomp m1 k hk1) y1
          have hc := RingHom.congr_fun (chainTrans_comp_ι s ι hcomp m2 k hk2) y2
          dsimp only [RingHom.comp_apply] at ha hb hc
          rw [ha, hz, map_add, hb, hc, hy1, hy2]
        have hteq := (ι k).injective hιeq
        change raw (x1 + x2) k = raw x1 k + raw x2 k
        rw [hvz, hv1, hv2, hteq, map_add]
      map_mul' := fun x1 x2 => by
        rcases hsurj x1 with ⟨m1, y1, hy1⟩
        rcases hsurj x2 with ⟨m2, y2, hy2⟩
        let M0 := max m1 m2
        have h1M : m1 ≤ M0 := le_max_left m1 m2
        have h2M : m2 ≤ M0 := le_max_right m1 m2
        let z : G M0 := chainTrans s m1 M0 h1M y1 * chainTrans s m2 M0 h2M y2
        have hz : ι M0 z = x1 * x2 := by
          have h1 := RingHom.congr_fun (chainTrans_comp_ι s ι hcomp m1 M0 h1M) y1
          have h2 := RingHom.congr_fun (chainTrans_comp_ι s ι hcomp m2 M0 h2M) y2
          dsimp only [RingHom.comp_apply] at h1 h2
          dsimp only [z]
          rw [map_mul, h1, h2, hy1, hy2]
        rw [← map_mul mk, ult_mk_eq_iff]
        have h12 := Filter.inter_mem (hraw_eq x1 m1 y1 hy1) (hraw_eq x2 m2 y2 hy2)
        have hall := Filter.inter_mem (hraw_eq (x1 * x2) M0 z hz) h12
        refine Filter.mem_of_superset hall ?_
        intro k ⟨⟨hkM, hvz⟩, ⟨hk1, hv1⟩, ⟨hk2, hv2⟩⟩
        have hιeq : ι k (chainTrans s M0 k hkM z) =
            ι k (chainTrans s m1 k hk1 y1 * chainTrans s m2 k hk2 y2) := by
          have ha := RingHom.congr_fun (chainTrans_comp_ι s ι hcomp M0 k hkM) z
          have hb := RingHom.congr_fun (chainTrans_comp_ι s ι hcomp m1 k hk1) y1
          have hc := RingHom.congr_fun (chainTrans_comp_ι s ι hcomp m2 k hk2) y2
          dsimp only [RingHom.comp_apply] at ha hb hc
          rw [ha, hz, map_mul, hb, hc, hy1, hy2]
        have hteq := (ι k).injective hιeq
        change raw (x1 * x2) k = raw x1 k * raw x2 k
        rw [hvz, hv1, hv2, hteq, map_mul] }
  refine ⟨Ult, inferInstance, Ψ, ult_isPrimeToPClosed U hMcl, ult_isC32UpTo U hMc32, ?_⟩
  let Φ0 : G 0 →+* (∀ k, M k) :=
    RingHom.pi (fun k => (ψ k).comp (chainTrans s 0 k (Nat.zero_le k)))
  have hcomp0 : Ψ.comp (ι 0) = mk.comp Φ0 := by
    ext y
    change mk (raw (ι 0 y)) = mk (Φ0 y)
    rw [ult_mk_eq_iff]
    refine Filter.mem_of_superset (hraw_eq (ι 0 y) 0 y rfl) ?_
    intro k ⟨_hk, hval⟩
    change raw (ι 0 y) k = ψ k (chainTrans s 0 k (Nat.zero_le k) y)
    exact hval
  intro x hxne
  have hrep : ∀ i : Fin n0, ∃ a : ∀ k, M k, mk a = x i :=
    fun i => Ideal.Quotient.mk_surjective (x i)
  choose a ha using hrep
  have hx_eq : x = fun i => mk (a i) := by
    ext i
    exact (ha i).symm
  have hex : ∃ i : Fin n0, mk (a i) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hxne
    ext i
    rw [← ha i]
    exact hall i
  rcases hex with ⟨i0, hi0⟩
  have hi0_mem : {k | a i0 k ≠ 0} ∈ U := (ult_mk_ne_zero_iff (a i0)).1 hi0
  rw [map_map, hcomp0, ← map_map, hx_eq, eval_map_apply, ult_mk_ne_zero_iff]
  refine Filter.mem_of_superset hi0_mem ?_
  intro k hk
  have hev_k : (eval a (map Φ0 (F 0))) k =
      eval (fun i => a i k) (map (ψ k) (F k)) := by
    have h1 := (eval_map_apply (Pi.evalRingHom M k) a (map Φ0 (F 0))).symm
    have h2 : (Pi.evalRingHom M k).comp Φ0 =
        (ψ k).comp (chainTrans s 0 k (Nat.zero_le k)) := by
      ext y
      rfl
    rw [map_map, h2, ← map_map, chainTrans_zero_map_F s F hFstep k] at h1
    exact h1
  change (eval a (map Φ0 (F 0))) k ≠ 0
  rw [hev_k]
  apply hFaniso k (fun i => a i k)
  intro h0
  exact hk (congr_fun h0 i0)

end OMA.P_mo_217638_R1_H2_R1_H2_R1_H3_R1_H1

open MvPolynomial
open scoped Polynomial

theorem OMA.solution : OMA.R_mo_217638_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro p d0 n0 D _hp _hd0 _hlt hmodel
  rcases hmodel with ⟨M, instFM, hMcl, hMc32, F, hFhom, hFaniso⟩
  let : Field M := instFM
  refine ⟨OMA.P_mo_217638_R1_H2_R1_H2_R1_H3_R1_H1.Good p n0 D, ?_, ?_, ?_, ?_, ?_⟩
  · let s : Set M := Set.range (fun μ : F.support => coeff μ.1 F)
    have hs : s.Countable := Set.countable_range _
    let K0 : Subfield M := Subfield.closure s
    have : Countable K0 :=
      OMA.P_mo_217638_R1_H2_R1_H2_R1_H3_R1_H1.countable_subfield_closure hs
    let F0 : MvPolynomial (Fin n0) K0 :=
      ∑ μ ∈ F.support.attach,
        monomial μ.1 ⟨coeff μ.1 F, Subfield.subset_closure ⟨μ, rfl⟩⟩
    have hF0map : map K0.subtype F0 = F := by
      rw [map_sum]
      conv_rhs => rw [← support_sum_monomial_coeff F]
      rw [← Finset.sum_attach F.support (fun μ => monomial μ (coeff μ F))]
      refine Finset.sum_congr rfl ?_
      intro μ _
      rw [map_monomial]
      rfl
    have hF0hom : F0.IsHomogeneous d0 := by
      refine IsHomogeneous.sum F.support.attach _ d0 ?_
      intro μ _
      exact isWeightedHomogeneous_monomial 1 μ.1 _ (hFhom (mem_support_iff.mp μ.2))
    refine ⟨K0, inferInstance, inferInstance, F0, hF0hom,
      M, instFM, K0.subtype, hMcl, hMc32, ?_⟩
    simpa [hF0map] using hFaniso
  · intro K _ F' ⟨M', instFM', ψ, _, _, hFaniso'⟩ x hxne h0
    let : Field M' := instFM'
    have hψx : (fun i => ψ (x i)) ≠ 0 := by
      intro hzero
      apply hxne
      ext i
      exact ψ.injective (by simpa using congr_fun hzero i)
    apply hFaniso' (fun i => ψ (x i)) hψx
    rw [OMA.P_mo_217638_R1_H2_R1_H2_R1_H3_R1_H1.eval_map_apply, h0, map_zero]
  · intro K instFK instCK F' _hF'hom ⟨M', instFM', ψ, hMcl', hMc32', hFaniso'⟩ g hgirr hgndiv
    let : Field K := instFK
    let : Countable K := instCK
    let : Field M' := instFM'
    have hdeg1 : 1 ≤ g.natDegree :=
      OMA.P_mo_217638_R1_H2_R1_H2_R1_H3_R1_H1.deg_pos_of_irreducible hgirr
    have hmapdeg : (g.map ψ).natDegree = g.natDegree :=
      Polynomial.natDegree_map_eq_of_injective ψ.injective g
    rcases hMcl' (g.map ψ) (by rw [hmapdeg]; exact hdeg1) (by rw [hmapdeg]; exact hgndiv) with
      ⟨r, hr⟩
    have hr2 : Polynomial.eval₂ ψ r g = 0 := by
      simpa [Polynomial.eval_map] using hr
    let s : Set M' := Set.range ψ ∪ {r}
    have hs : s.Countable := (Set.countable_range ψ).union (Set.countable_singleton r)
    let L : Subfield M' := Subfield.closure s
    have : Countable L :=
      OMA.P_mo_217638_R1_H2_R1_H2_R1_H3_R1_H1.countable_subfield_closure hs
    let φ : K →+* L :=
      ψ.codRestrict L (fun a => Subfield.subset_closure (Or.inl ⟨a, rfl⟩))
    have hcompL : L.subtype.comp φ = ψ := by
      ext a
      rfl
    let rL : L := ⟨r, Subfield.subset_closure (Or.inr rfl)⟩
    refine ⟨L, inferInstance, inferInstance, φ, ⟨rL, ?_⟩,
      M', instFM', L.subtype, hMcl', hMc32', ?_⟩
    · apply L.subtype.injective
      rw [Polynomial.hom_eval₂, hcompL, map_zero]
      exact hr2
    · rw [map_map, hcompL]
      exact hFaniso'
  · intro L _ _ G _ _ s ι hcomp hsurj Fseq hF0hom hFstep hgood
    exact OMA.P_mo_217638_R1_H2_R1_H2_R1_H3_R1_H1.good_chain
      L G s ι hcomp hsurj Fseq hF0hom hFstep hgood
  · intro K instFK instCK F' _hF'hom _hclK ⟨M', instFM', ψ, hMcl', hMc32', hFaniso'⟩
      d hd2 hdD hpdiv N f hfhom _hfirr _hfaniso
    let : Field K := instFK
    let : Countable K := instCK
    let : Field M' := instFM'
    rcases hMc32' d hd2 hdD hpdiv (map ψ f) (hfhom.map ψ) with ⟨x, hxne, hxev⟩
    let s : Set M' := Set.range ψ ∪ Set.range x
    have hs : s.Countable := (Set.countable_range ψ).union (Set.countable_range x)
    let L : Subfield M' := Subfield.closure s
    have : Countable L :=
      OMA.P_mo_217638_R1_H2_R1_H2_R1_H3_R1_H1.countable_subfield_closure hs
    let φ : K →+* L :=
      ψ.codRestrict L (fun a => Subfield.subset_closure (Or.inl ⟨a, rfl⟩))
    have hcompL : L.subtype.comp φ = ψ := by
      ext a
      rfl
    let xL : Fin N → L := fun i => ⟨x i, Subfield.subset_closure (Or.inr ⟨i, rfl⟩)⟩
    refine ⟨L, inferInstance, inferInstance, φ, ⟨xL, ?_, ?_⟩,
      M', instFM', L.subtype, hMcl', hMc32', ?_⟩
    · intro h0
      apply hxne
      ext i
      exact congr_arg Subtype.val (congr_fun h0 i)
    · apply L.subtype.injective
      rw [← OMA.P_mo_217638_R1_H2_R1_H2_R1_H3_R1_H1.eval_map_apply, map_map, hcompL, map_zero]
      exact hxev
    · rw [map_map, hcompL]
      exact hFaniso'
