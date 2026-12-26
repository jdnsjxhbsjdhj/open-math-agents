import OMAStatements.S_mo_27935
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_27935

section gen
variable {B : Type} [CommRing B] {K : Type} [Field K] [Algebra B K]

lemma mem_chart {J : Ideal B} {a j : B} (h : j ∈ J) :
    algebraMap B K j / algebraMap B K a ∈ chart K J a :=
  Algebra.subset_adjoin ⟨j, h, rfl⟩

lemma nchart_sub {J J' : Ideal B} {a b : B}
    (h : ∀ j ∈ J, IsIntegral (chart K J' b) (algebraMap B K j / algebraMap B K a)) :
    nchart K J a ⊆ nchart K J' b := by
  intro z hz
  have hle : ∀ x ∈ chart K J a, x ∈ integralClosure (chart K J' b) K := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨j, hj, rfl⟩ := hx; exact h j hj
    | algebraMap r =>
      exact (integralClosure (chart K J' b) K).algebraMap_mem (algebraMap B (chart K J' b) r)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  let i : chart K J a →+* integralClosure (chart K J' b) K :=
    { toFun := fun x => ⟨x.1, hle x.1 x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h1 : IsIntegral (integralClosure (chart K J' b) K) z :=
    IsIntegral.map_of_comp_eq i (RingHom.id K) (by ext x; rfl) hz
  exact isIntegral_trans (R := chart K J' b) z h1

lemma int_of_mem {J : Ideal B} {z : K} {b : B} (h : z ∈ chart K J b) :
    IsIntegral (chart K J b) z :=
  isIntegral_algebraMap (R := chart K J b) (A := K) (x := ⟨z, h⟩)

lemma red_int {J J' : Ideal B} {n : ℕ} (hfg : J'.FG) (hle : J ≤ J')
    (hr : J * J' ^ n = J' ^ (n + 1)) {a : B} (ha : a ∈ J) (ha0 : algebraMap B K a ≠ 0)
    {j : B} (hj : j ∈ J') : IsIntegral (chart K J a) (algebraMap B K j / algebraMap B K a) := by
  let N : Submodule (chart K J a) K := Submodule.span _ (algebraMap B K '' (J' ^ n : Ideal B))
  have hNfg : N.FG := by
    obtain ⟨S, hS⟩ := hfg.pow (n := n)
    classical
    refine ⟨S.image (algebraMap B K), ?_⟩
    apply le_antisymm
    · apply Submodule.span_le.2
      intro x hx
      simp only [Finset.coe_image, Set.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact Submodule.subset_span ⟨y, by rw [← hS]; exact Submodule.subset_span hy, rfl⟩
    · apply Submodule.span_le.2
      rintro _ ⟨y, hy, rfl⟩
      rw [← hS] at hy
      change y ∈ Submodule.span B _ at hy
      induction hy using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span (by simpa using ⟨x, hx, rfl⟩)
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul c x _ hx =>
        rw [smul_eq_mul, map_mul]
        exact Submodule.smul_mem _ (algebraMap B (chart K J a) c) hx
  have hN0 : N ≠ ⊥ := by
    intro h0
    have : algebraMap B K (a ^ n) ∈ N :=
      Submodule.subset_span ⟨_, Ideal.pow_mem_pow (hle ha) n, rfl⟩
    rw [h0, Submodule.mem_bot, map_pow] at this
    exact pow_ne_zero n ha0 this
  refine isIntegral_of_smul_mem_submodule N hN0 hNfg _ ?_
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    have h1 : j * y ∈ J * J' ^ n := by
      rw [hr, pow_succ']; exact Ideal.mul_mem_mul hj hy
    have h2 : ∀ w ∈ J * J' ^ n, algebraMap B K w / algebraMap B K a ∈ N := by
      intro w hw
      induction hw using Submodule.mul_induction_on' with
      | mem_mul_mem p hp q hq =>
        have := N.smul_mem ⟨_, mem_chart (K := K) (a := a) hp⟩ (Submodule.subset_span ⟨q, hq, rfl⟩)
        convert this using 1
        change _ = (algebraMap B K p / algebraMap B K a) * algebraMap B K q
        rw [map_mul]; ring
      | add p _ q _ h1 h2 => rw [map_add, add_div]; exact add_mem h1 h2
    have := h2 _ h1
    rw [map_mul] at this
    rw [smul_eq_mul]
    convert this using 1
    ring
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_comm]; exact N.smul_mem c hx

lemma pow_chart {J : Ideal B} {a : B} (n : ℕ) :
    ∀ y ∈ J ^ n, algebraMap B K y / algebraMap B K a ^ n ∈ chart K J a := by
  induction n with
  | zero => intro y _; simpa using (chart K J a).algebraMap_mem y
  | succ n ih =>
    intro y hy
    rw [pow_succ] at hy
    induction hy using Submodule.mul_induction_on' with
    | mem_mul_mem p hp q hq =>
      have := mul_mem (ih p hp) (mem_chart (K := K) (a := a) hq)
      rw [map_mul, pow_succ, mul_div_mul_comm]
      exact this
    | add p _ q _ h1 h2 => rw [map_add, add_div]; exact add_mem h1 h2

lemma red_one {J J' : Ideal B} {n : ℕ}
    (hr : J * J' ^ n = J' ^ (n + 1)) {a : B} (ha : a ∈ J') (ha0 : algebraMap B K a ≠ 0) :
    (1 : K) ∈ Submodule.span (chart K J' a)
      {z | ∃ j ∈ J, z = algebraMap B K j / algebraMap B K a} := by
  have h2 : ∀ w ∈ J * J' ^ n, algebraMap B K w / algebraMap B K a ^ (n + 1) ∈
      Submodule.span (chart K J' a) {z | ∃ j ∈ J, z = algebraMap B K j / algebraMap B K a} := by
    intro w hw
    induction hw using Submodule.mul_induction_on' with
    | mem_mul_mem p hp q hq =>
      have := Submodule.smul_mem (Submodule.span (chart K J' a)
        {z | ∃ j ∈ J, z = algebraMap B K j / algebraMap B K a})
        ⟨_, pow_chart (K := K) (a := a) n q hq⟩ (Submodule.subset_span ⟨p, hp, rfl⟩)
      convert this using 1
      change _ = (algebraMap B K q / algebraMap B K a ^ n) * (algebraMap B K p / algebraMap B K a)
      rw [map_mul, pow_succ, ← mul_div_mul_comm, mul_comm (algebraMap B K p)]
    | add p _ q _ h1 h2 => rw [map_add, add_div]; exact add_mem h1 h2
  have := h2 (a ^ (n + 1)) (by rw [hr]; exact Ideal.pow_mem_pow ha _)
  rwa [map_pow, div_self (pow_ne_zero _ ha0)] at this

lemma pow_eq {J : Ideal B} {e : ℕ} (he : 1 ≤ e) {a : B} (ha : a ∈ J)
    (ha0 : algebraMap B K a ≠ 0) : chart K (J ^ e) (a ^ e) = chart K J a := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨y, hy, rfl⟩
    rw [map_pow]; exact pow_chart e y hy
  · apply Algebra.adjoin_le
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
    have := mem_chart (K := K) (a := a ^ (f + 1)) (J := J ^ (f + 1)) (j := a ^ f * y)
      (by rw [pow_succ]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow ha f) hy)
    have key : algebraMap B K (a ^ f * y) / algebraMap B K (a ^ (f + 1)) =
        algebraMap B K y / algebraMap B K a := by
      rw [map_mul, map_pow, map_pow, pow_succ, mul_div_mul_left _ _ (pow_ne_zero f ha0)]
    rw [key] at this
    exact this

lemma pair_int {p q b : B} {J' : Ideal B} {a : B}
    (hp : IsIntegral (chart K J' b) (algebraMap B K p / algebraMap B K a))
    (hq : IsIntegral (chart K J' b) (algebraMap B K q / algebraMap B K a)) :
    ∀ j ∈ Ideal.span {p, q}, IsIntegral (chart K J' b) (algebraMap B K j / algebraMap B K a) := by
  intro j hj
  obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.1 hj
  have hc : ∀ c : B, IsIntegral (chart K J' b) (algebraMap B K c) := fun c =>
    isIntegral_algebraMap (R := chart K J' b) (A := K) (x := algebraMap B (chart K J' b) c)
  have := ((hc c).mul hp).add ((hc d).mul hq)
  rw [map_add, map_mul, map_mul, add_div, mul_div_assoc, mul_div_assoc]
  exact this

lemma pair_pow {p q a : B} {e : ℕ} (he : 1 ≤ e) :
    nchart K (Ideal.span {p ^ e, q ^ e}) (a ^ e) = nchart K (Ideal.span {p, q}) a := by
  have hp : p ∈ Ideal.span {p, q} := Ideal.subset_span (by simp)
  have hq : q ∈ Ideal.span {p, q} := Ideal.subset_span (by simp)
  have hp' : p ^ e ∈ Ideal.span {p ^ e, q ^ e} := Ideal.subset_span (by simp)
  have hq' : q ^ e ∈ Ideal.span {p ^ e, q ^ e} := Ideal.subset_span (by simp)
  apply Set.Subset.antisymm
  · apply nchart_sub
    apply pair_int
    · rw [map_pow, map_pow, ← div_pow]
      exact (int_of_mem (mem_chart hp)).pow e
    · rw [map_pow, map_pow, ← div_pow]
      exact (int_of_mem (mem_chart hq)).pow e
  · apply nchart_sub
    apply pair_int
    · apply IsIntegral.of_pow (n := e) (by omega)
      rw [div_pow, ← map_pow, ← map_pow]
      exact int_of_mem (mem_chart hp')
    · apply IsIntegral.of_pow (n := e) (by omega)
      rw [div_pow, ← map_pow, ← map_pow]
      exact int_of_mem (mem_chart hq')

end gen

section node
open MvPolynomial
variable (k : Type) [Field k] (m e : ℕ)

lemma e3 (hm : 2 ≤ m) (he : 2 ≤ e) (a b c : ℕ) :
    (a + (e * m - 1) * b + e * c - (a + c / m) - e * (c % m)) / (e * m - 1) = b + c / m := by
  have h4 : 4 ≤ e * m := Nat.mul_le_mul he hm
  have hc := Nat.div_add_mod c m
  generalize c / m = q at *
  generalize c % m = r at *
  obtain ⟨f, hf⟩ : ∃ f, e * m = f + 1 := ⟨e * m - 1, by omega⟩
  have h5 : e * c = f * q + q + e * r := by
    rw [← hc, mul_add, ← mul_assoc, hf]; ring
  rw [h5, hf, Nat.add_sub_cancel]
  apply Nat.div_eq_of_eq_mul_right (by omega)
  rw [mul_add]; omega

noncomputable def psi : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 2) k :=
  aeval ![X 0 ^ m * X 1, X 1 ^ (e * m - 1), X 0 * X 1 ^ e]

lemma psi_rel (hm : 2 ≤ m) (he : 2 ≤ e) :
    psi k m e (X 0 * X 1 - X 2 ^ m) = 0 := by
  have : 1 ≤ e * m := Nat.mul_pos (by omega) (by omega)
  obtain ⟨f, hf⟩ : ∃ f, e * m = f + 1 := ⟨e * m - 1, by omega⟩
  simp only [psi, map_sub, map_mul, map_pow, aeval_X]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_pow, ← pow_mul, hf]
  simp only [Nat.add_sub_cancel]
  ring

lemma psi_mon (a b c : ℕ) : psi k m e (X 0 ^ a * X 1 ^ b * X 2 ^ c) =
        X 0 ^ (m * a + c) * X 1 ^ (a + (e * m - 1) * b + e * c) := by
  simp only [psi, map_mul, map_pow, aeval_X]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma node_mon {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x y z : R)
    (h : f (z ^ m) = f (x * y)) (a b c : ℕ) :
    f (x ^ (a + c / m) * y ^ (b + c / m) * z ^ (c % m)) = f (x ^ a * y ^ b * z ^ c) := by
  conv_rhs => rw [← Nat.div_add_mod c m, pow_add, pow_mul]
  rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_pow _ (z ^ m), h]
  simp only [map_mul, map_pow]
  ring

noncomputable def nq : MvPolynomial (Fin 3) k →ₐ[k] Node k m :=
  Ideal.Quotient.mkₐ k (Ideal.span {(X 0 * X 1 - X 2 ^ m : MvPolynomial (Fin 3) k)})

lemma nq_rel : nq k m (X 2 ^ m) = nq k m (X 0 * X 1) := by
  have h : (X 0 * X 1 - X 2 ^ m : MvPolynomial (Fin 3) k) ∈
    Ideal.span {(X 0 * X 1 - X 2 ^ m : MvPolynomial (Fin 3) k)} :=
    Ideal.subset_span (Set.mem_singleton _)
  exact ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 h).symm

noncomputable def sig : MvPolynomial (Fin 2) k →ₗ[k] Node k m :=
  (basisMonomials (Fin 2) k).constr k (fun s =>
    nq k m (X 0 ^ (s 0 / m) * X 1 ^ ((s 1 - s 0 / m - e * (s 0 % m)) / (e * m - 1))
      * X 2 ^ (s 0 % m)))

lemma sig_mon (i j : ℕ) : sig k m e (X 0 ^ i * X 1 ^ j) =
    nq k m (X 0 ^ (i / m) * X 1 ^ ((j - i / m - e * (i % m)) / (e * m - 1))
      * X 2 ^ (i % m)) := by
  have h : (X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) k) =
      basisMonomials (Fin 2) k (Finsupp.single 0 i + Finsupp.single 1 j) := by
    rw [coe_basisMonomials, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]
  rw [h, sig, Module.Basis.constr_basis]
  simp

lemma sig_psi_mon (hm : 2 ≤ m) (he : 2 ≤ e) (a b c : ℕ) :
    sig k m e (psi k m e (X 0 ^ a * X 1 ^ b * X 2 ^ c)) =
      nq k m (X 0 ^ a * X 1 ^ b * X 2 ^ c) := by
  have h1 : (m * a + c) / m = a + c / m := Nat.mul_add_div (by omega) _ _
  have h2 : (m * a + c) % m = c % m := Nat.mul_add_mod _ _ _
  rw [psi_mon, sig_mon, h1, h2, e3 m e hm he]
  exact node_mon m (nq k m).toRingHom (X 0) (X 1) (X 2) (nq_rel k m) a b c

lemma sig_psi (hm : 2 ≤ m) (he : 2 ≤ e) (p : MvPolynomial (Fin 3) k) :
    sig k m e (psi k m e p) = nq k m p := by
  have H : (sig k m e) ∘ₗ (psi k m e).toLinearMap = (nq k m).toLinearMap := by
    refine (basisMonomials (Fin 3) k).ext fun s => ?_
    have hs : basisMonomials (Fin 3) k s = X 0 ^ s 0 * X 1 ^ s 1 * X 2 ^ s 2 := by
      change monomial s 1 = _
      rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp),
        Fin.prod_univ_three, C_1, one_mul]
    rw [hs]
    exact sig_psi_mon k m e hm he _ _ _
  exact LinearMap.congr_fun H p

noncomputable def phi (hm : 2 ≤ m) (he : 2 ≤ e) : Node k m →+* MvPolynomial (Fin 2) k :=
  Ideal.Quotient.lift _ (psi k m e).toRingHom (by
    intro a ha
    have : Ideal.span {(X 0 * X 1 - X 2 ^ m : MvPolynomial (Fin 3) k)} ≤
        RingHom.ker (psi k m e).toRingHom := by
      rw [Ideal.span_singleton_le_iff_mem]
      exact psi_rel k m e hm he
    exact this ha)

lemma phi_inj (hm : 2 ≤ m) (he : 2 ≤ e) : Function.Injective (phi k m e hm he) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  have h : psi k m e p = 0 := ha
  have h2 := sig_psi k m e hm he p
  rw [h, map_zero] at h2
  exact h2.symm

lemma phi_u (hm : 2 ≤ m) (he : 2 ≤ e) : phi k m e hm he (u k m) = X 0 ^ m * X 1 := by
  change psi k m e (X 0) = _
  simp [psi]

lemma phi_t (hm : 2 ≤ m) (he : 2 ≤ e) : phi k m e hm he (t k m) = X 0 * X 1 ^ e := by
  change psi k m e (X 2) = _
  simp [psi]

lemma int_range {P L K B : Type} [CommRing P] [IsDomain P] [IsIntegrallyClosed P] [Field L]
    [Algebra P L] [IsFractionRing P L] [Field K] [CommRing B] [Algebra B K]
    (C : Subalgebra B K) (g : K →+* L) (h : ∀ c ∈ C, ∃ p, algebraMap P L p = g c)
    {z : K} (hz : IsIntegral C z) : ∃ p, algebraMap P L p = g z := by
  have hinj := IsFractionRing.injective P L
  choose f hf using h
  let i : C →+* P :=
    { toFun := fun c => f c.1 c.2
      map_one' := hinj (by rw [hf]; simp)
      map_mul' := fun x y => hinj (by rw [map_mul, hf, hf, hf]; simp)
      map_zero' := hinj (by rw [hf]; simp)
      map_add' := fun x y => hinj (by rw [map_add, hf, hf, hf]; simp) }
  have : IsIntegral P (g z) :=
    IsIntegral.map_of_comp_eq i g (by ext c; exact hf c.1 c.2) hz
  exact IsIntegrallyClosed.isIntegral_iff.1 this

lemma f1 {L : Type} [Field L] {p x y : L} (hx : x ≠ 0) (hy : y ≠ 0) (m e : ℕ) :
    p * x ^ (m + 1) = y * (y ^ e * (p * (x ^ (m + 2) * y / (x * y ^ (e + 2))))) := by
  field_simp
  ring

lemma f2 {L : Type} [Field L] {p x y : L} (hx : x ≠ 0) (hy : y ≠ 0) (m e : ℕ) :
    p * y ^ (e + 1) = x * (x ^ m * (p * (x ^ (m + 2) * y / (x * y ^ (e + 2)))⁻¹)) := by
  field_simp
  ring

lemma f3 {L : Type} [Field L] {c d x y : L} (hx : x ≠ 0) (hy : y ≠ 0) (m e f : ℕ)
    (hf : m * e = f + 1) :
    c * x ^ f + d = (c * (x ^ m * y) ^ e + d * (x * y ^ e)) / (x * y ^ e) := by
  rw [mul_pow, ← pow_mul, hf, pow_succ]
  field_simp

lemma part4 (hm : 2 ≤ m) (he : 2 ≤ e) (K : Type) [Field K] [Algebra (Node k m) K]
    [IsFractionRing (Node k m) K] (s1 s2 : K)
    (h1 : s1 ∈ nchart K (Ideal.span {u k m ^ e, t k m}) (t k m))
    (h2 : s2 ∈ nchart K (Ideal.span {u k m ^ e, t k m}) (t k m)) (h12 : s1 + s2 = 1)
    (h3 : s1 * (algebraMap (Node k m) K (u k m) / algebraMap (Node k m) K (t k m)) ∈
      nchart K (Ideal.span {u k m ^ e, t k m}) (t k m))
    (h4 : s2 * (algebraMap (Node k m) K (u k m) / algebraMap (Node k m) K (t k m))⁻¹ ∈
      nchart K (Ideal.span {u k m ^ e, t k m}) (t k m)) : False := by
  let P := MvPolynomial (Fin 2) k
  let L := FractionRing P
  have hinj : Function.Injective (algebraMap P L) := IsFractionRing.injective P L
  have hg0 : Function.Injective ((algebraMap P L).comp (phi k m e hm he)) :=
    hinj.comp (phi_inj k m e hm he)
  haveI : IsDomain (Node k m) := (phi_inj k m e hm he).isDomain _
  let g : K →+* L := IsFractionRing.lift hg0
  have hg : ∀ b, g (algebraMap (Node k m) K b) = algebraMap P L (phi k m e hm he b) := fun b =>
    IsFractionRing.lift_algebraMap hg0 b
  have hx : algebraMap P L (X 0) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ hinj]; exact X_ne_zero _
  have hy : algebraMap P L (X 1) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ hinj]; exact X_ne_zero _
  have hu : g (algebraMap (Node k m) K (u k m)) =
      algebraMap P L (X 0) ^ m * algebraMap P L (X 1) := by
    rw [hg, phi_u, ← map_pow, ← map_mul]
  have ht : g (algebraMap (Node k m) K (t k m)) =
      algebraMap P L (X 0) * algebraMap P L (X 1) ^ e := by
    rw [hg, phi_t, ← map_pow, ← map_mul]
  have hC : ∀ c ∈ chart K (Ideal.span {u k m ^ e, t k m}) (t k m),
      ∃ p, algebraMap P L p = g c := by
    intro c hc
    induction hc using Algebra.adjoin_induction with
    | mem x hx' =>
      obtain ⟨j, hj, rfl⟩ := hx'
      obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.1 hj
      have h4 : 4 ≤ m * e := Nat.mul_le_mul hm he
      obtain ⟨f, hf⟩ : ∃ f, m * e = f + 1 := ⟨m * e - 1, by omega⟩
      refine ⟨phi k m e hm he c * X 0 ^ f + phi k m e hm he d, ?_⟩
      have := f3 (c := algebraMap P L (phi k m e hm he c)) (d := algebraMap P L (phi k m e hm he d))
        hx hy m e f hf
      rw [← hu, ← ht, ← hg, ← hg] at this
      rw [map_div₀, map_add (algebraMap (Node k m) K), map_mul (algebraMap (Node k m) K),
        map_mul (algebraMap (Node k m) K), map_pow (algebraMap (Node k m) K), map_add g,
        map_mul g, map_mul g, map_pow g, ← this, hg, hg]
      exact (map_add (algebraMap P L) _ _).trans (congrArg (· + _)
        ((map_mul (algebraMap P L) _ _).trans (congrArg (_ * ·) (map_pow (algebraMap P L) _ _))))
    | algebraMap r => exact ⟨_, (hg r).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, hp⟩ := hx
      obtain ⟨q, hq⟩ := hy
      exact ⟨p + q, by rw [map_add, map_add, hp, hq]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨p, hp⟩ := hx
      obtain ⟨q, hq⟩ := hy
      exact ⟨p * q, by rw [map_mul, map_mul, hp, hq]⟩
  obtain ⟨p1, hp1⟩ := int_range _ g hC h1
  obtain ⟨p2, hp2⟩ := int_range _ g hC h2
  obtain ⟨p3, hp3⟩ := int_range _ g hC h3
  obtain ⟨p4, hp4⟩ := int_range _ g hC h4
  rw [map_mul, map_div₀, hu, ht, ← hp1] at hp3
  rw [map_mul, map_inv₀, map_div₀, hu, ht, ← hp2] at hp4
  have q3 : p1 + p2 = 1 := by
    apply hinj
    rw [map_add, hp1, hp2, ← map_add, h12, map_one, map_one]
  clear hC hu ht h1 h2 h3 h4
  obtain ⟨m', hm'⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  obtain ⟨e', he'⟩ : ∃ e', e = e' + 2 := ⟨e - 2, by omega⟩
  rw [hm', he'] at hp3 hp4
  have q1 : p1 * X 0 ^ (m' + 1) = X 1 * (X 1 ^ e' * p3) := by
    apply hinj
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, hp3]
    exact f1 hx hy m' e'
  have q2 : p2 * X 1 ^ (e' + 1) = X 0 * (X 0 ^ m' * p4) := by
    apply hinj
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, hp4]
    exact f2 hx hy m' e'
  have ne : ∀ i j : Fin 2, i ≠ j → ¬ (X i : MvPolynomial (Fin 2) k) ∣ X j := by
    intro i j hij h
    rw [X_dvd_X] at h
    simp_all
  have pr : ∀ i : Fin 2, Prime (X i : MvPolynomial (Fin 2) k) := fun i => X_prime
  have d1 : (X 1 : MvPolynomial (Fin 2) k) ∣ p1 := by
    rcases (pr 1).dvd_or_dvd (Dvd.intro _ q1.symm) with h | h
    · exact h
    · exact absurd ((pr 1).dvd_of_dvd_pow h) (ne 1 0 (by decide))
  have d2 : (X 0 : MvPolynomial (Fin 2) k) ∣ p2 := by
    rcases (pr 0).dvd_or_dvd (Dvd.intro _ q2.symm) with h | h
    · exact h
    · exact absurd ((pr 0).dvd_of_dvd_pow h) (ne 0 1 (by decide))
  obtain ⟨a, ha⟩ := d1
  obtain ⟨b, hb⟩ := d2
  rw [ha, hb] at q3
  have := congrArg (constantCoeff (σ := Fin 2) (R := k)) q3
  rw [map_add, map_mul, map_mul, constantCoeff_X, constantCoeff_X, map_one] at this
  simp at this

end node
end OMA_Helpers

open OMA.S_mo_27935 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_27935.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A B K _ _ _ _ φ I a
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro _ ⟨j, hj, rfl⟩
      change j ∈ Submodule.span B _ at hj
      induction hj using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, hi, rfl⟩ := hx
        exact Algebra.subset_adjoin ⟨i, hi, rfl⟩
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, add_div]; exact add_mem hx hy
      | smul c x _ hx =>
        rw [smul_eq_mul, map_mul, mul_div_assoc]
        exact mul_mem (Subalgebra.algebraMap_mem _ c) hx
    · apply Algebra.adjoin_mono
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨φ i, Ideal.mem_map_of_mem φ hi, rfl⟩
  · intro B K _ _ _ J J' n hfg hle hr
    refine ⟨fun a ha ha0 => ?_, fun a ha ha0 => red_one hr ha ha0⟩
    apply Set.Subset.antisymm
    · exact nchart_sub fun j hj => int_of_mem (mem_chart (hle hj))
    · exact nchart_sub fun j hj => red_int hfg hle hr ha ha0 hj
  · intro B K _ _ _ J e he a ha ha0
    exact pow_eq he ha ha0
  · intro A B K _ _ _ _ φ x s u e j he hx hu hs
    have h : (Ideal.span {x, s ^ (e * j)}).map φ = Ideal.span {u ^ e, (φ s ^ j) ^ e} := by
      rw [Ideal.map_span, Set.image_pair, hx, map_pow, ← pow_mul, mul_comm e j]
    rw [h, hx, map_pow, mul_comm e j, pow_mul]
    exact ⟨pair_pow he, pair_pow he⟩
  · intro k _ m e hm he
    refine ⟨(phi_inj k m e hm he).isDomain _, ?_⟩
    intro K _ _ _ r
    rintro ⟨s1, h1, s2, h2, h12, h3, h4⟩
    exact part4 k m e hm he K s1 s2 h1 h2 h12 h3 h4
