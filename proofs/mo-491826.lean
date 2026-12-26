import OMAStatements.S_mo_491826

/-!
# The first linear slice of the graph gives the pushforward

Credit: @Cameron-Lyons (Codex)

Here is how to compute the presentation from finite input. Form the
saturated graph ideal in k[X,Y]. For each bihomogeneous generator of
X-degree one, take the column of its X-coefficients. For each generator
h(Y) of X-degree zero, take h(Y) times each standard basis vector.
Take the cokernel over k[Y], with all row generators in degree zero.
Indeed the bidegree (1,d) component of any ideal expression can involve
only these columns, by projecting each multiplier to its required
bidegree. Higher X-degrees cannot contribute. This computes exactly the
span of 'relations' in the theorem, independently of the generator list.

A homogeneous relation holding on a single standard chart can be made
global by a power of that chart's variable. This is proved twice locally:
first pass to the intersection using homogeneity, then clear denominators
on the other chart. The maximum of the exponents works everywhere.
-/

section

open MvPolynomial OMA.S_mo_491826

namespace GraphSlice

variable {k I J : Type} [Field k]

lemma scale_form {D : Type} [CommRing D] (f g : MvPolynomial J k →+* D) (ρ : D)
    (hc : ∀ c, f (C c) = g (C c)) (hy : ∀ j, f (X j) = ρ * g (X j))
    {p : MvPolynomial J k} {d : ℕ} (hp : p.IsHomogeneous d) :
    f p = ρ ^ d * g p := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | monomial m c hm =>
    rw [monomial_eq, Finsupp.prod, map_mul, map_mul, hc, map_prod, map_prod]
    simp_rw [map_pow, hy, mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply,
      Finsupp.degree_eq_weight_one, ← Pi.one_def, hm, mul_left_comm]
  | _ => simp_all [mul_add]

/-- Homogenize with a specified variable up to any sufficient degree. -/
lemma lift_form {A : Type} [CommRing A] (f : MvPolynomial J k →+* A)
    {j : J} (hj : f (X j) = 1) (p : MvPolynomial J k) (d : ℕ)
    (hd : p.totalDegree ≤ d) :
    ∃ q : MvPolynomial J k, q.IsHomogeneous d ∧ f q = f p := by
  refine ⟨∑ i ∈ Finset.range (p.totalDegree + 1), X j ^ (d - i) * homogeneousComponent i p,
    IsHomogeneous.sum _ _ _ fun i hi => ?_,
    by simpa [hj] using congrArg f (sum_homogeneousComponent p)⟩
  convert (isHomogeneous_X_pow j (d - i)).mul (homogeneousComponent_isHomogeneous i p)
  simp at hi
  omega

lemma hom_smul {p : I → MvPolynomial J k} {d : ℕ} (hp : Homogeneous p d)
    (j : J) (n : ℕ) : Homogeneous ((X j : MvPolynomial J k) ^ n • p) (n + d) :=
  fun i => (isHomogeneous_X_pow j n).mul (hp i)

lemma hom_sub {p q : I → MvPolynomial J k} {d : ℕ}
    (hp : Homogeneous p d) (hq : Homogeneous q d) : Homogeneous (p - q) d :=
  fun i => (hp i).sub (hq i)

variable [Fintype I]

section Transition
variable {A D B V T W : Type} [CommRing A] [CommRing D] [CommRing B]
    [AddCommGroup V] [AddCommGroup T] [AddCommGroup W]
    [Module A V] [Module D T] [Module B W]
    {j l : J} {f : MvPolynomial J k →+* A} {g : MvPolynomial J k →+* D}
    {x : I → V} {z : I → T} {a : A →+* B} {b : D →+* B}
    {u : V →ₛₗ[a] W} {v : T →ₛₗ[b] W}

lemma value_smul (h : MvPolynomial J k) (p : I → MvPolynomial J k) :
    value f x (h • p) = f h • value f x p := by
  simp [value, mul_smul, Finset.smul_sum]

lemma value_sub (p q : I → MvPolynomial J k) :
    value f x (p - q) = value f x p - value f x q := by
  simp [value, sub_smul, Finset.sum_sub_distrib]

lemma transition (o : Overlap j l f g x z a b u v)
    {p : I → MvPolynomial J k} {d : ℕ} (hp : Homogeneous p d) :
    u (value f x p) = a (f (X l)) ^ d • v (value g z p) := by
  simp only [value, map_sum, Finset.smul_sum, map_smulₛₗ, o.2.2.2.1, mul_smul,
    show ∀ i, a (f (p i)) = a (f (X l)) ^ d * b (g (p i)) from
      fun i => scale_form (a.comp f) (b.comp g) _ o.1 o.2.1 (hp i)]

/-- The twisted chart condition is a vanishing after restriction. -/
lemma twisted (o : Overlap j l f g x z a b u v) (hj : f (X j) = 1)
    (r s t : ℕ) (p q : I → MvPolynomial J k) (hq : Homogeneous q (r + t)) :
    (a (f (X l)) ^ s • u (value f x p) = a (f (X l)) ^ r • v (value g z q)) ↔
    (∃ n, f (X l) ^ n • value f x
      (X (R := k) l ^ (s + t) • p - X (R := k) j ^ (s + t) • q) = 0) := by
  rw [← o.2.2.2.2.1, value_sub, value_smul, value_smul, map_pow, map_pow, hj,
    one_pow, one_smul, map_sub, map_smulₛₗ, map_pow, transition o hq, sub_eq_zero,
    add_comm s, add_comm r, pow_add, pow_add, mul_smul, mul_smul,
    (o.2.2.1.pow t).smul_left_cancel]

end Transition

end GraphSlice

open GraphSlice

theorem OMA.solution : type_of% @OMA.S_mo_491826.main := by
  intro k I J _ _ _ A V _ _ _ f x hf hy hx B W _ _ _ a b u v ho
  let K := Submodule.span (MvPolynomial J k) (relations f x)
  have rel_vanish (j) {p} (hp : p ∈ K) : value (f j) (x j) p = 0 := by
    induction hp using Submodule.span_induction with
    | mem p hp => exact hp.2 j
    | smul a p _ ih => rw [value_smul, ih, smul_zero]
    | _ => simp_all [value, add_smul, Finset.sum_add_distrib]
  obtain ⟨G, hG, hK⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset _).1 (IsNoetherian.noetherian K)
  refine ⟨G, hG, hK, ?_⟩
  rw [← hK]
  have globalize (j) {p d} (hp : Homogeneous p d) (h : value (f j) (x j) p = 0) :
      ∃ n, X (R := k) j ^ n • p ∈ K := by
    choose n hn using fun l => ((ho j l).2.2.2.2.2 (value (f l) (x l) p)).1 <|
      ((ho j l).2.2.1.pow d).smul_left_cancel.1 <| by
        rw [← transition (ho j l) hp, h, map_zero, smul_zero]
    refine ⟨Finset.univ.sup n, Submodule.subset_span ⟨⟨_, hom_smul hp j _⟩, fun l => ?_⟩⟩
    rw [value_smul, map_pow, ← pow_sub_mul_pow _ (Finset.le_sup (Finset.mem_univ l)), mul_smul,
      hn l, smul_zero]
  refine ⟨fun r w => ?_, fun j d e p q hp hq => ⟨fun heq => globalize j
    (hom_sub (hom_smul hp j e) (add_comm d e ▸ hom_smul hq j d))
    (by simp [value_sub, value_smul, hy, heq]), fun ⟨N, hN⟩ => by
    simpa [value_smul, hy, value_sub, sub_eq_zero] using rel_vanish j hN⟩,
    fun r s t p hp => forall₂_congr fun j l =>
    (twisted (ho j l) (hy j) r s t (p j) (p l) (hp l)).trans ⟨fun ⟨n, hn⟩ => ?_,
    fun ⟨n, hn⟩ => ⟨n, by simpa [value_smul, hy] using rel_vanish j hn⟩⟩⟩
  · choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun _).1
      (Submodule.eq_top_iff'.1 (hx j) (w j))
    choose q hq using fun j i => hf j (c j i)
    obtain ⟨t, ht⟩ := Finite.exists_le fun ji : J × I => (q ji.1 ji.2).totalDegree
    choose p hp he using fun j i => lift_form (f j) (hy j) (q j i) (r + t) (le_add_left (ht (j, i)))
    exact ⟨t, p, fun j => ⟨hp j, by simp only [value, he, hq, hc]⟩⟩
  obtain ⟨m, hm⟩ := globalize j (hom_smul (hom_sub (hom_smul (hp j) l (s + t))
    (hom_smul (hp l) j (s + t))) l n) (by rwa [value_smul, map_pow])
  exact ⟨m + n, by convert K.smul_mem (X j ^ n * X l ^ m) hm using 1; module⟩

end
