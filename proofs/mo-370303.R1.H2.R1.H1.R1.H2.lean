import OMAReductions.R_mo_370303_R1_H2_R1_H1_R1

/-!
Proof of `OMA.R_mo_370303_R1_H2_R1_H1_R1.H2`:
Every smooth cubic surface `V(f) ⊂ ℙ³_K` over an algebraically closed field `K`
(of arbitrary characteristic, including characteristics 2 and 3) contains a projective line.

Proof outline (elementary, characteristic-free):
1. For any homogeneous cubic `f ∈ K[x₀, x₁, x₂, x₃]` and any `p, v`, expand
   `f(t p + u v) = t³ f(p) + t² u D₁(p, v) + t u² D₂(p, v) + u³ f(v)`
   over any `K`-algebra `R`, where `D₁(p, v) = ∑ i, (∂ᵢ f)(p) vᵢ` and `D₂(p, v) = D₁(v, p)`.
2. For each ordered pair `(d, b)` of distinct indices in `Fin 4`, let `(a, c)` be the remaining
   two indices and define `u_{d,b} = g_b e_a - g_a e_b`, `w_{d,b} = g_b e_c - g_c e_b` in the
   tangent space `D₁(X, ·) = 0`, where `g_i = ∂ᵢ f`.
   Form the 5 × 5 Sylvester resultant `Φ_{d,b}` (homogeneous of degree 27) of the binary quadratic
   `s, t ↦ D₂(X, s u_{d,b} + t w_{d,b})` and the binary cubic `s, t ↦ f(s u_{d,b} + t w_{d,b})`.
3. In the integral domain `A = K[x₀, x₁, x₂, x₃] ⧸ (f)`, shift-invariance and `GL₂`-covariance
   (weight 6) of the Sylvester resultant yield the gluing identity
     `(X_{d'} g_{b'})⁶ Φ_{d,b} = (X_d g_b)⁶ Φ_{d',b'}` in `A`
   for all distinct pairs `(d, b)` and `(d', b')`.
4. If `V(f)` contains no line, then at every nonzero `p ∈ V(f)` some `p_d g_b(p) ≠ 0` (by
   smoothness and Euler's identity) and `Φ_{d,b}(p) ≠ 0` (otherwise the Sylvester resultant
   vanishes, yielding a common nonzero root `(s, t)` and hence a line through `p` in `V(f)`).
   By Hilbert's Nullstellensatz, every monomial of degree `≥ 4 N` lies in `(f, {Φ_{d,b}})`.
5. Multiplication by `θ = A_{d₀,b₀} / Φ_{d₀,b₀} ∈ Frac(A)` (nonzero of degree `-9`) then maps
   the homogeneous degree-`d` subspace `V_d ⊂ Frac(A)` injectively into `V_{d - 9}` for `d ≥ 4 N`.
   Iterating gives `dim_K V_{4N + 9k} ≤ dim_K V_{4N}` for all `k`, contradicting
   `dim_K V_d ≥ d + 1` for `d ≥ 3`.
-/

namespace OMA.P_mo_370303_R1_H2_R1_H1_R1_H2

open OMA.S_mo_370303 MvPolynomial
open scoped BigOperators Matrix

/-! ### Section 1: Basic homogeneity, `aeval`, and cubic/quadratic expansions -/

private lemma weight_one_eq_degree {ι : Type*} (m : ι →₀ ℕ) :
    Finsupp.weight (1 : ι → ℕ) m = m.degree := by
  rw [Finsupp.degree_eq_weight_one]
  rfl

private lemma pderiv_isHomogeneous {K : Type} [Field K] {n k : ℕ} {f : Forms K n}
    (hf : f.IsHomogeneous k) (i : Fin n) :
    (pderiv i f).IsHomogeneous (k - 1) := by
  intro m hm
  rw [coeff_pderiv] at hm
  have hne : coeff (m + Finsupp.single i 1) f ≠ 0 := by
    intro h0
    apply hm
    simp [h0]
  have hdeg := hf hne
  rw [weight_one_eq_degree] at hdeg ⊢
  rw [map_add, Finsupp.degree_single] at hdeg
  omega

private noncomputable def evalA {K : Type} [Field K] {R : Type*} [CommRing R] [Algebra K R]
    (f : Forms K 4) (p : Fin 4 → R) : R :=
  aeval p f

private noncomputable def D1 {K : Type} [Field K] {R : Type*} [CommRing R] [Algebra K R]
    (f : Forms K 4) (p v : Fin 4 → R) : R :=
  ∑ i : Fin 4, aeval p (pderiv i f) * v i

private noncomputable def D2 {K : Type} [Field K] {R : Type*} [CommRing R] [Algebra K R]
    (f : Forms K 4) (p v : Fin 4 → R) : R :=
  D1 f v p

private noncomputable def B2 {K : Type} [Field K] {R : Type*} [CommRing R] [Algebra K R]
    (f : Forms K 4) (p u w : Fin 4 → R) : R :=
  ∑ i : Fin 4, p i * ∑ j : Fin 4, aeval u (pderiv j (pderiv i f)) * w j

private lemma D1_add_right {K : Type} [Field K] {R : Type*} [CommRing R] [Algebra K R]
    (f : Forms K 4) (p u w : Fin 4 → R) :
    D1 f p (u + w) = D1 f p u + D1 f p w := by
  simp only [D1, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma D1_smul_right {K : Type} [Field K] {R : Type*} [CommRing R] [Algebra K R]
    (f : Forms K 4) (p v : Fin 4 → R) (c : R) :
    D1 f p (c • v) = c * D1 f p v := by
  simp only [D1, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma D1_add_left {K : Type} [Field K] {R : Type*} [CommRing R] [Algebra K R]
    (f g : Forms K 4) (p v : Fin 4 → R) :
    D1 (f + g) p v = D1 f p v + D1 g p v := by
  simp only [D1, map_add, add_mul, Finset.sum_add_distrib]

private lemma D2_add_left {K : Type} [Field K] {R : Type*} [CommRing R] [Algebra K R]
    (f g : Forms K 4) (p v : Fin 4 → R) :
    D2 (f + g) p v = D2 f p v + D2 g p v :=
  D1_add_left f g v p

private lemma map_evalA {K : Type} [Field K] {R S : Type*} [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (φ : R →ₐ[K] S) (f : Forms K 4) (p : Fin 4 → R) :
    φ (evalA f p) = evalA f (fun i => φ (p i)) := by
  dsimp [evalA]
  rw [← AlgHom.comp_apply]
  congr 1
  ext i
  simp

private lemma map_D1 {K : Type} [Field K] {R S : Type*} [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (φ : R →ₐ[K] S) (f : Forms K 4) (p v : Fin 4 → R) :
    φ (D1 f p v) = D1 f (fun i => φ (p i)) (fun i => φ (v i)) := by
  dsimp [D1]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul]
  congr 1
  exact map_evalA φ (pderiv i f) p

private lemma map_D2 {K : Type} [Field K] {R S : Type*} [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (φ : R →ₐ[K] S) (f : Forms K 4) (p v : Fin 4 → R) :
    φ (D2 f p v) = D2 f (fun i => φ (p i)) (fun i => φ (v i)) :=
  map_D1 φ f v p

private lemma map_B2 {K : Type} [Field K] {R S : Type*} [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (φ : R →ₐ[K] S) (f : Forms K 4) (p u w : Fin 4 → R) :
    φ (B2 f p u w) = B2 f (fun i => φ (p i)) (fun i => φ (u i)) (fun i => φ (w i)) := by
  dsimp [B2]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul]
  congr 1
  exact map_evalA φ (pderiv j (pderiv i f)) u

private lemma aeval_euler {K : Type} [Field K] {R : Type*} [CommRing R] [Algebra K R]
    {k : ℕ} {f : Forms K 4} (hf : f.IsHomogeneous k) (p : Fin 4 → R) :
    D1 f p p = (k : R) * evalA f p := by
  have hsum : ∀ (s : Finset (Fin 4 →₀ ℕ)),
      (∀ m ∈ s, m.degree = k) →
      D1 (∑ m ∈ s, monomial m (coeff m f)) p p =
        (k : R) * evalA (∑ m ∈ s, monomial m (coeff m f)) p := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => simp [D1, evalA]
    | insert m s hm ih =>
      rw [Finset.sum_insert hm, D1_add_left, evalA, map_add, mul_add]
      have ih' := ih (fun m' hm' => hs m' (Finset.mem_insert_of_mem hm'))
      dsimp only [evalA] at ih'
      rw [ih']
      congr 1
      have hdeg : m.degree = k := hs m (Finset.mem_insert_self m s)
      have hterm : ∀ i : Fin 4,
          aeval p (pderiv i (monomial m (coeff m f))) * p i =
            (m i : R) * aeval p (monomial m (coeff m f)) := by
        intro i
        have hX := congrArg (aeval p) (X_mul_pderiv_monomial (i := i) (m := m) (r := coeff m f))
        simp only [map_mul, aeval_X, nsmul_eq_mul, map_natCast] at hX
        rw [mul_comm]
        exact hX
      simp only [D1, hterm, ← Finset.sum_mul]
      have hsum_deg : (∑ i : Fin 4, (m i : R)) = (k : R) := by
        rw [← Nat.cast_sum]
        congr 1
        rw [← hdeg, Finsupp.degree_apply]
        exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
          Finsupp.notMem_support_iff.mp hi).symm
      rw [hsum_deg]
  rw [f.as_sum]
  exact hsum f.support fun m hm => by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (mem_support_iff.mp hm)

private lemma D1_X_eq {K : Type} [Field K] {R : Type*} [CommRing R] [Algebra K R]
    (t : Fin 4) (p v : Fin 4 → R) :
    D1 (X t : Forms K 4) p v = v t := by
  simp only [D1, pderiv_X]
  rw [Finset.sum_eq_single t]
  · simp
  · intro i _ hit
    simp [Pi.single_eq_of_ne hit.symm]
  · intro ht
    exact (ht (Finset.mem_univ t)).elim

private lemma D1_mul {K : Type} [Field K] {R : Type*} [CommRing R] [Algebra K R]
    (f g : Forms K 4) (p v : Fin 4 → R) :
    D1 (f * g) p v = evalA f p * D1 g p v + evalA g p * D1 f p v := by
  simp only [D1, evalA, pderiv_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  rw [add_comm]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring

private lemma D1_C_mul {K : Type} [Field K] {R : Type*} [CommRing R] [Algebra K R]
    (c : K) (f : Forms K 4) (p v : Fin 4 → R) :
    D1 (C c * f) p v = algebraMap K R c * D1 f p v := by
  simp only [D1, pderiv_C_mul, map_mul, aeval_C, mul_assoc, Finset.mul_sum]

private lemma aeval_quad_expansion {K : Type} [Field K] {R : Type*} [CommRing R] [Algebra K R]
    {g : Forms K 4} (hg : g.IsHomogeneous 2) (s t : R) (u w : Fin 4 → R) :
    evalA g (s • u + t • w) =
      s ^ 2 * evalA g u + s * t * D1 g u w + t ^ 2 * evalA g w := by
  classical
  have hsum : ∀ (S : Finset (Fin 4 →₀ ℕ)),
      (∀ m ∈ S, m.degree = 2) →
      evalA (∑ m ∈ S, monomial m (coeff m g)) (s • u + t • w) =
        s ^ 2 * evalA (∑ m ∈ S, monomial m (coeff m g)) u +
        s * t * D1 (∑ m ∈ S, monomial m (coeff m g)) u w +
        t ^ 2 * evalA (∑ m ∈ S, monomial m (coeff m g)) w := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp [evalA, D1]
    | insert m S hm ih =>
      rw [Finset.sum_insert hm, D1_add_left]
      simp only [evalA, map_add] at ih ⊢
      rw [ih (fun m' hm' => hS m' (Finset.mem_insert_of_mem hm'))]
      suffices hsingle :
          aeval (s • u + t • w) (monomial m (coeff m g)) =
            s ^ 2 * aeval u (monomial m (coeff m g)) +
            s * t * D1 (monomial m (coeff m g)) u w +
            t ^ 2 * aeval w (monomial m (coeff m g)) by
        rw [hsingle]
        ring
      have hdeg : m.degree = 2 := hS m (Finset.mem_insert_self m S)
      obtain ⟨m1, hm1le, hm1⟩ := Finsupp.exists_le_degree_eq m 1 (by omega)
      have hsum_m : m1 + (m - m1) = m := by
        ext i
        simpa only [Finsupp.add_apply, Finsupp.tsub_apply] using Nat.add_sub_of_le (hm1le i)
      have hm2 : (m - m1).degree = 1 := by
        have he := congrArg Finsupp.degree hsum_m
        rw [map_add, hm1, hdeg] at he
        omega
      have hm1' : m1 ∈ Set.range (fun i : Fin 4 => Finsupp.single i (1 : ℕ)) := by
        rw [Finsupp.range_single_one]
        exact hm1
      have hm2' : m - m1 ∈ Set.range (fun i : Fin 4 => Finsupp.single i (1 : ℕ)) := by
        rw [Finsupp.range_single_one]
        exact hm2
      obtain ⟨a, ha⟩ := hm1'
      obtain ⟨b, hb⟩ := hm2'
      have hm_eq : m = Finsupp.single a 1 + Finsupp.single b 1 :=
        hsum_m.symm.trans (congrArg₂ (· + ·) ha.symm hb.symm)
      have hmon : monomial m (coeff m g) = C (coeff m g) * X a * X b := by
        conv_lhs => arg 1; rw [hm_eq]
        rw [monomial_add_single, ← C_mul_X_pow_eq_monomial, pow_one, pow_one]
      rw [hmon, D1_mul, D1_C_mul, D1_X_eq, D1_X_eq]
      simp only [evalA, map_mul, aeval_C, aeval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  rw [g.as_sum]
  exact hsum g.support fun m hm => by
    rw [Finsupp.degree_eq_weight_one]
    exact hg (mem_support_iff.mp hm)

private lemma D2_quad_expansion {K : Type} [Field K] {R : Type*} [CommRing R] [Algebra K R]
    {f : Forms K 4} (hf : f.IsHomogeneous 3) (s t : R) (p u w : Fin 4 → R) :
    D2 f p (s • u + t • w) =
      s ^ 2 * D2 f p u + s * t * B2 f p u w + t ^ 2 * D2 f p w := by
  have h1 : ∀ i : Fin 4,
      aeval (s • u + t • w) (pderiv i f) * p i =
        s ^ 2 * (aeval u (pderiv i f) * p i) +
        s * t * (p i * ∑ j : Fin 4, aeval u (pderiv j (pderiv i f)) * w j) +
        t ^ 2 * (aeval w (pderiv i f) * p i) := by
    intro i
    have hq := aeval_quad_expansion (pderiv_isHomogeneous hf i) s t u w
    dsimp only [evalA, D1] at hq
    rw [hq]
    ring
  dsimp only [D2, D1, B2]
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma aeval_cubic_expansion {K : Type} [Field K] {R : Type*} [CommRing R] [Algebra K R]
    {f : Forms K 4} (hf : f.IsHomogeneous 3) (t u : R) (p v : Fin 4 → R) :
    evalA f (t • p + u • v) =
      t ^ 3 * evalA f p + t ^ 2 * u * D1 f p v + t * u ^ 2 * D2 f p v + u ^ 3 * evalA f v := by
  classical
  have hsum : ∀ (S : Finset (Fin 4 →₀ ℕ)),
      (∀ m ∈ S, m.degree = 3) →
      evalA (∑ m ∈ S, monomial m (coeff m f)) (t • p + u • v) =
        t ^ 3 * evalA (∑ m ∈ S, monomial m (coeff m f)) p +
        t ^ 2 * u * D1 (∑ m ∈ S, monomial m (coeff m f)) p v +
        t * u ^ 2 * D2 (∑ m ∈ S, monomial m (coeff m f)) p v +
        u ^ 3 * evalA (∑ m ∈ S, monomial m (coeff m f)) v := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp [evalA, D1, D2]
    | insert m S hm ih =>
      rw [Finset.sum_insert hm, D1_add_left, D2_add_left]
      simp only [evalA, map_add] at ih ⊢
      rw [ih (fun m' hm' => hS m' (Finset.mem_insert_of_mem hm'))]
      suffices hsingle :
          aeval (t • p + u • v) (monomial m (coeff m f)) =
            t ^ 3 * aeval p (monomial m (coeff m f)) +
            t ^ 2 * u * D1 (monomial m (coeff m f)) p v +
            t * u ^ 2 * D2 (monomial m (coeff m f)) p v +
            u ^ 3 * aeval v (monomial m (coeff m f)) by
        rw [hsingle]
        ring
      have hdeg : m.degree = 3 := hS m (Finset.mem_insert_self m S)
      obtain ⟨m1, hm1le, hm1⟩ := Finsupp.exists_le_degree_eq m 1 (by omega)
      have hsum1 : m1 + (m - m1) = m := by
        ext i
        simpa only [Finsupp.add_apply, Finsupp.tsub_apply] using Nat.add_sub_of_le (hm1le i)
      have hrem1 : (m - m1).degree = 2 := by
        have he := congrArg Finsupp.degree hsum1
        rw [map_add, hm1, hdeg] at he
        omega
      obtain ⟨m2, hm2le, hm2⟩ := Finsupp.exists_le_degree_eq (m - m1) 1 (by omega)
      have hsum2 : m2 + ((m - m1) - m2) = m - m1 := by
        ext i
        simpa only [Finsupp.add_apply, Finsupp.tsub_apply] using Nat.add_sub_of_le (hm2le i)
      have hrem2 : ((m - m1) - m2).degree = 1 := by
        have he := congrArg Finsupp.degree hsum2
        rw [map_add, hm2, hrem1] at he
        omega
      have hm1' : m1 ∈ Set.range (fun i : Fin 4 => Finsupp.single i (1 : ℕ)) := by
        rw [Finsupp.range_single_one]
        exact hm1
      have hm2' : m2 ∈ Set.range (fun i : Fin 4 => Finsupp.single i (1 : ℕ)) := by
        rw [Finsupp.range_single_one]
        exact hm2
      have hrem2' : (m - m1) - m2 ∈ Set.range (fun i : Fin 4 => Finsupp.single i (1 : ℕ)) := by
        rw [Finsupp.range_single_one]
        exact hrem2
      obtain ⟨a, ha⟩ := hm1'
      obtain ⟨b, hb⟩ := hm2'
      obtain ⟨c, hc⟩ := hrem2'
      have hm_eq : m = Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1 := by
        calc m = m1 + (m - m1) := hsum1.symm
          _ = m1 + (m2 + ((m - m1) - m2)) := by rw [hsum2]
          _ = Finsupp.single a 1 + (Finsupp.single b 1 + Finsupp.single c 1) := by
            rw [← hc, ← hb, ← ha]
          _ = Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1 := by rw [add_assoc]
      have hmon : monomial m (coeff m f) = C (coeff m f) * X a * X b * X c := by
        conv_lhs => arg 1; rw [hm_eq]
        rw [monomial_add_single, monomial_add_single, ← C_mul_X_pow_eq_monomial, pow_one, pow_one, pow_one]
      have hD1_C : ∀ (r : K) (q1 q2 : Fin 4 → R), D1 (C r) q1 q2 = 0 := by
        intro r q1 q2; simp [D1]
      simp only [hmon, D2, D1_mul, hD1_C, D1_X_eq, evalA, map_mul, aeval_C, aeval_X,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  rw [f.as_sum]
  exact hsum f.support fun m hm => by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (mem_support_iff.mp hm)

/-! ### Section 2: Straight line implies `ContainsProjectiveLine` -/

private lemma line_implies_containsProjectiveLine {K : Type} [Field K]
    {I : Ideal (Forms K 4)} {f : Forms K 4} (hf : f.IsHomogeneous 3) (hI : I = Ideal.span {f})
    {p v : Vec K 4}
    (hlin : ∀ s t : K, s • p + t • v = 0 → s = 0 ∧ t = 0)
    (hfp : eval p f = 0) (hd1 : derivAt f p v = 0)
    (hd2 : derivAt f v p = 0) (hfv : eval v f = 0) :
    ContainsProjectiveLine I := by
  let F : Fin 4 → Forms K 2 := fun i => C (p i) * X 0 + C (v i) * X 1
  have himg : ∀ x : Vec K 2, (fun i => eval x (F i)) = x 0 • p + x 1 • v := by
    intro x; ext i; simp [F, mul_comm]
  have hderivF : ∀ x w : Vec K 2, (fun i => derivAt (F i) x w) = w 0 • p + w 1 • v := by
    intro x w; ext i
    simp only [F, derivAt, map_add, pderiv_C_mul, pderiv_X, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Fin.sum_univ_two]
    simp [mul_comm]
  refine ⟨1, Nat.one_pos, F, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (IsHomogeneous.C_mul (isHomogeneous_X K 0) (p i)).add
      (IsHomogeneous.C_mul (isHomogeneous_X K 1) (v i))
  · intro x hx
    dsimp only
    rw [himg x]
    refine ⟨?_, fun g hg => ?_⟩
    · intro h0
      obtain ⟨h00, h01⟩ := hlin (x 0) (x 1) h0
      exact hx (funext fun j => Fin.cases h00 (fun j' => by rw [Fin.eq_zero j']; exact h01) j)
    · rw [hI, Ideal.mem_span_singleton] at hg
      obtain ⟨q, rfl⟩ := hg
      have hfval : eval (x 0 • p + x 1 • v) f = 0 := by
        have hexp := aeval_cubic_expansion (R := K) hf (x 0) (x 1) p v
        change eval (x 0 • p + x 1 • v) f =
          x 0 ^ 3 * eval p f + x 0 ^ 2 * x 1 * derivAt f p v +
          x 0 * x 1 ^ 2 * derivAt f v p + x 1 ^ 3 * eval v f at hexp
        rw [hexp, hfp, hd1, hd2, hfv]
        ring
      simp [hfval]
  · intro x y _ _ a hya
    dsimp only at hya
    rw [himg x, himg y] at hya
    have hsub : (y 0 - a * x 0) • p + (y 1 - a * x 1) • v = 0 := by
      ext i
      have hi := congrFun hya i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      linear_combination hi
    obtain ⟨h0, h1⟩ := hlin _ _ hsub
    refine ⟨a, ?_⟩
    ext j
    exact Fin.cases (sub_eq_zero.mp h0) (fun j' => by rw [Fin.eq_zero j']; exact sub_eq_zero.mp h1) j
  · intro x w _ a hwa
    dsimp only at hwa
    rw [himg x, hderivF x w] at hwa
    have hsub : (w 0 - a * x 0) • p + (w 1 - a * x 1) • v = 0 := by
      ext i
      have hi := congrFun hwa i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      linear_combination hi
    obtain ⟨h0, h1⟩ := hlin _ _ hsub
    refine ⟨a, ?_⟩
    ext j
    exact Fin.cases (sub_eq_zero.mp h0) (fun j' => by rw [Fin.eq_zero j']; exact sub_eq_zero.mp h1) j

/-! ### Section 3: Sylvester resultant of a binary quadratic and binary cubic -/

private def sylMat {R : Type*} [CommRing R] (a b c α β γ δ : R) : Matrix (Fin 5) (Fin 5) R :=
  !![a, b, c, 0, 0;
     0, a, b, c, 0;
     0, 0, a, b, c;
     α, β, γ, δ, 0;
     0, α, β, γ, δ]

private def syl23 {R : Type*} [CommRing R] (a b c α β γ δ : R) : R :=
  (sylMat a b c α β γ δ).det

private lemma map_syl23 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b c α β γ δ : R) :
    φ (syl23 a b c α β γ δ) = syl23 (φ a) (φ b) (φ c) (φ α) (φ β) (φ γ) (φ δ) := by
  dsimp only [syl23]
  rw [RingHom.map_det]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sylMat]

private lemma syl23_shift {R : Type*} [CommRing R] (a b c α β γ δ l m : R) :
    syl23 a b c (α + l * a) (β + l * b + m * a) (γ + l * c + m * b) (δ + m * c) =
      syl23 a b c α β γ δ := by
  let L : Matrix (Fin 5) (Fin 5) R :=
    !![1, 0, 0, 0, 0;
       0, 1, 0, 0, 0;
       0, 0, 1, 0, 0;
       l, m, 0, 1, 0;
       0, l, m, 0, 1]
  have hmul : sylMat a b c (α + l * a) (β + l * b + m * a) (γ + l * c + m * b) (δ + m * c) =
      L * sylMat a b c α β γ δ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, sylMat, Matrix.mul_apply, Fin.sum_univ_five] <;> ring
  have hL : L.IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
    fin_cases i <;> fin_cases j <;> simp_all [L]
  have hdetL : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL, Fin.prod_univ_five]
    simp [L]
  dsimp only [syl23]
  rw [hmul, Matrix.det_mul, hdetL, one_mul]

private lemma syl23_swap {R : Type*} [CommRing R] (a b c α β γ δ : R) :
    syl23 c b a δ γ β α = syl23 a b c α β γ δ := by
  let σr : Equiv.Perm (Fin 5) := Equiv.swap 0 2 * Equiv.swap 3 4
  let σc : Equiv.Perm (Fin 5) := Equiv.swap 0 4 * Equiv.swap 1 3
  have hsub : sylMat c b a δ γ β α = (sylMat a b c α β γ δ).submatrix σr σc := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sylMat, σr, σc, Equiv.swap_apply_def]
  have hsignr : Equiv.Perm.sign σr = 1 := by
    simp [σr]
  have hsignc : Equiv.Perm.sign σc = 1 := by
    simp [σc]
  dsimp only [syl23]
  rw [hsub]
  have h1 : ((sylMat a b c α β γ δ).submatrix σr σc).det =
      ((sylMat a b c α β γ δ).submatrix σr id).det := by
    have := Matrix.det_permute' σc ((sylMat a b c α β γ δ).submatrix σr id)
    simpa [Matrix.submatrix_submatrix, hsignc] using this
  rw [h1]
  have h2 := Matrix.det_permute σr (sylMat a b c α β γ δ)
  simpa [hsignr] using h2

private lemma syl23_diag {F : Type*} [Field F] (a b c α β γ δ l m : F)
    (hl : l ≠ 0) (hm : m ≠ 0) :
    syl23 (l ^ 2 * a) (l * m * b) (m ^ 2 * c)
      (l ^ 3 * α) (l ^ 2 * m * β) (l * m ^ 2 * γ) (m ^ 3 * δ) =
      (l * m) ^ 6 * syl23 a b c α β γ δ := by
  let DL : Matrix (Fin 5) (Fin 5) F := Matrix.diagonal ![l ^ 2, l * m, m ^ 2, l, m]
  let DR : Matrix (Fin 5) (Fin 5) F :=
    Matrix.diagonal ![l ^ 4, l ^ 3 * m, l ^ 2 * m ^ 2, l * m ^ 3, m ^ 4]
  have hmul : DL * sylMat (l ^ 2 * a) (l * m * b) (m ^ 2 * c)
      (l ^ 3 * α) (l ^ 2 * m * β) (l * m ^ 2 * γ) (m ^ 3 * δ) =
      sylMat a b c α β γ δ * DR := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [DL, DR, sylMat, Matrix.mul_apply, Fin.sum_univ_five] <;> ring
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    Fin.prod_univ_five, Fin.prod_univ_five] at hdet
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hdet
  have hne : l ^ 4 * m ^ 4 ≠ 0 := mul_ne_zero (pow_ne_zero 4 hl) (pow_ne_zero 4 hm)
  apply mul_left_cancel₀ hne
  dsimp only [syl23]
  linear_combination hdet

private lemma syl23_upper {R : Type*} [CommRing R] (a b c α β γ δ r : R) :
    syl23 a (2 * r * a + b) (r ^ 2 * a + r * b + c)
      α (3 * r * α + β) (3 * r ^ 2 * α + 2 * r * β + γ) (r ^ 3 * α + r ^ 2 * β + r * γ + δ) =
      syl23 a b c α β γ δ := by
  let U21 : Matrix (Fin 5) (Fin 5) R :=
    !![1, 2 * r, r ^ 2, 0, 0;
       0, 1, r, 0, 0;
       0, 0, 1, 0, 0;
       0, 0, 0, 1, r;
       0, 0, 0, 0, 1]
  let U4 : Matrix (Fin 5) (Fin 5) R :=
    !![1, 4 * r, 6 * r ^ 2, 4 * r ^ 3, r ^ 4;
       0, 1, 3 * r, 3 * r ^ 2, r ^ 3;
       0, 0, 1, 2 * r, r ^ 2;
       0, 0, 0, 1, r;
       0, 0, 0, 0, 1]
  have hmul : U21 * sylMat a (2 * r * a + b) (r ^ 2 * a + r * b + c)
      α (3 * r * α + β) (3 * r ^ 2 * α + 2 * r * β + γ) (r ^ 3 * α + r ^ 2 * β + r * γ + δ) =
      sylMat a b c α β γ δ * U4 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U21, U4, sylMat, Matrix.mul_apply, Fin.sum_univ_five] <;> ring
  have hU21 : U21.IsUpperTriangular := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [U21]
  have hU4 : U4.IsUpperTriangular := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [U4]
  have hd1 : U21.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU21, Fin.prod_univ_five]; simp [U21]
  have hd2 : U4.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU4, Fin.prod_univ_five]; simp [U4]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_mul, hd1, hd2, one_mul, mul_one] at hdet
  exact hdet

private lemma syl23_degenerate {F : Type*} [Field F] (q k r1 r2 : F) :
    syl23 (q * r1 ^ 2) (2 * q * r1 * r2) (q * r2 ^ 2)
      (k * r1 ^ 3) (3 * k * r1 ^ 2 * r2) (3 * k * r1 * r2 ^ 2) (k * r2 ^ 3) = 0 := by
  by_cases h12 : r1 = 0 ∧ r2 = 0
  · obtain ⟨rfl, rfl⟩ := h12
    dsimp only [syl23]
    have hz : sylMat (q * (0 : F) ^ 2) (2 * q * 0 * 0) (q * 0 ^ 2)
        (k * 0 ^ 3) (3 * k * 0 ^ 2 * 0) (3 * k * 0 * 0 ^ 2) (k * 0 ^ 3) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sylMat]
    rw [hz, Matrix.det_zero]
  · refine Matrix.exists_mulVec_eq_zero_iff.mp ?_
    refine ⟨![r2 ^ 4, -(r2 ^ 3 * r1), r2 ^ 2 * r1 ^ 2, -(r2 * r1 ^ 3), r1 ^ 4], ?_, ?_⟩
    · intro h0
      apply h12
      have h00 : r2 ^ 4 = 0 := by simpa using congrFun h0 0
      have h04 : r1 ^ 4 = 0 := by simpa using congrFun h0 4
      exact ⟨eq_zero_of_pow_eq_zero h04, eq_zero_of_pow_eq_zero h00⟩
    · ext i
      fin_cases i <;> simp [sylMat, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> ring

private def sylAction {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (a b c α β γ δ : R) : R × R × R × R × R × R × R :=
  let m00 := M 0 0; let m01 := M 0 1; let m10 := M 1 0; let m11 := M 1 1
  ( a * m00 ^ 2 + b * m00 * m10 + c * m10 ^ 2,
    2 * a * m00 * m01 + b * (m00 * m11 + m01 * m10) + 2 * c * m10 * m11,
    a * m01 ^ 2 + b * m01 * m11 + c * m11 ^ 2,
    α * m00 ^ 3 + β * m00 ^ 2 * m10 + γ * m00 * m10 ^ 2 + δ * m10 ^ 3,
    3 * α * m00 ^ 2 * m01 + β * (2 * m00 * m01 * m10 + m00 ^ 2 * m11) +
      γ * (m01 * m10 ^ 2 + 2 * m00 * m10 * m11) + 3 * δ * m10 ^ 2 * m11,
    3 * α * m00 * m01 ^ 2 + β * (m01 ^ 2 * m10 + 2 * m00 * m01 * m11) +
      γ * (2 * m01 * m10 * m11 + m00 * m11 ^ 2) + 3 * δ * m10 * m11 ^ 2,
    α * m01 ^ 3 + β * m01 ^ 2 * m11 + γ * m01 * m11 ^ 2 + δ * m11 ^ 3 )

private lemma sylAction_mul {R : Type*} [CommRing R] (M1 M2 : Matrix (Fin 2) (Fin 2) R)
    (a b c α β γ δ : R) :
    let t := sylAction M1 a b c α β γ δ
    sylAction M2 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2 =
      sylAction (M1 * M2) a b c α β γ δ := by
  dsimp only [sylAction]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
    (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))))

private lemma syl23_gl2 {F : Type*} [Field F] (M : Matrix (Fin 2) (Fin 2) F)
    (hdet : M.det ≠ 0) (a b c α β γ δ : F) :
    let t := sylAction M a b c α β γ δ
    syl23 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2 =
      M.det ^ 6 * syl23 a b c α β γ δ := by
  have hswap : ∀ (x1 x2 x3 y1 y2 y3 y4 : F),
      let t := sylAction !![(0 : F), 1; 1, 0] x1 x2 x3 y1 y2 y3 y4
      syl23 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2 =
        syl23 x1 x2 x3 y1 y2 y3 y4 := by
    intro x1 x2 x3 y1 y2 y3 y4
    simp only [sylAction, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    convert syl23_swap x1 x2 x3 y1 y2 y3 y4 using 1
    ring
  have hupper : ∀ (r x1 x2 x3 y1 y2 y3 y4 : F),
      let t := sylAction !![(1 : F), r; 0, 1] x1 x2 x3 y1 y2 y3 y4
      syl23 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2 =
        syl23 x1 x2 x3 y1 y2 y3 y4 := by
    intro r x1 x2 x3 y1 y2 y3 y4
    simp only [sylAction, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    convert syl23_upper x1 x2 x3 y1 y2 y3 y4 r using 1
    ring
  have hdiag : ∀ (l m : F), l ≠ 0 → m ≠ 0 → ∀ (x1 x2 x3 y1 y2 y3 y4 : F),
      let t := sylAction !![l, 0; 0, m] x1 x2 x3 y1 y2 y3 y4
      syl23 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2 =
        (l * m) ^ 6 * syl23 x1 x2 x3 y1 y2 y3 y4 := by
    intro l m hl hm x1 x2 x3 y1 y2 y3 y4
    simp only [sylAction, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    convert syl23_diag x1 x2 x3 y1 y2 y3 y4 l m hl hm using 1
    ring
  have hlower : ∀ (r x1 x2 x3 y1 y2 y3 y4 : F),
      let t := sylAction !![(1 : F), 0; r, 1] x1 x2 x3 y1 y2 y3 y4
      syl23 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2 =
        syl23 x1 x2 x3 y1 y2 y3 y4 := by
    intro r x1 x2 x3 y1 y2 y3 y4
    have hfac : (!![(1 : F), 0; r, 1] : Matrix (Fin 2) (Fin 2) F) =
        !![0, 1; 1, 0] * (!![1, r; 0, 1] * !![0, 1; 1, 0]) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    dsimp only
    rw [hfac, ← sylAction_mul, ← sylAction_mul, hswap, hupper, hswap]
  rw [Matrix.det_fin_two] at hdet ⊢
  by_cases hm00 : M 0 0 ≠ 0
  · let D : F := M 0 0 * M 1 1 - M 0 1 * M 1 0
    have hD : D ≠ 0 := hdet
    have hfac : M = !![1, 0; M 1 0 / M 0 0, 1] *
        (!![M 0 0, 0; 0, D / M 0 0] * !![1, M 0 1 / M 0 0; 0, 1]) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two]
      all_goals field_simp [hm00]; try ring
    dsimp only
    conv_lhs => rw [hfac]
    rw [← sylAction_mul, ← sylAction_mul, hupper,
      hdiag (M 0 0) (D / M 0 0) hm00 (div_ne_zero hD hm00), hlower, mul_div_cancel₀ _ hm00]
  · push Not at hm00
    have hm01 : M 0 1 ≠ 0 := by
      intro h0
      apply hdet
      rw [hm00, h0]
      ring
    have hm10 : M 1 0 ≠ 0 := by
      intro h0
      apply hdet
      rw [hm00, h0]
      ring
    have hfac : M = !![0, 1; 1, 0] * (!![M 1 0, 0; 0, M 0 1] * !![1, M 1 1 / M 1 0; 0, 1]) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp [hm00, Matrix.mul_apply, Fin.sum_univ_two]; try field_simp [hm10])
    dsimp only
    conv_lhs => rw [hfac]
    rw [← sylAction_mul, ← sylAction_mul, hupper, hdiag (M 1 0) (M 0 1) hm10 hm01, hswap, hm00]
    ring

private lemma syl23_eq_zero_exists_root {K : Type} [Field K] [IsAlgClosed K]
    (a b c α β γ δ : K) (hdet : syl23 a b c α β γ δ = 0) :
    ∃ s t : K, (s ≠ 0 ∨ t ≠ 0) ∧
      a * s ^ 2 + b * s * t + c * t ^ 2 = 0 ∧
      α * s ^ 3 + β * s ^ 2 * t + γ * s * t ^ 2 + δ * t ^ 3 = 0 := by
  by_cases haα : a = 0 ∧ α = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by simp [haα.1], by simp [haα.2]⟩
  have hdetT : (sylMat a b c α β γ δ)ᵀ.det = 0 := by
    rw [Matrix.det_transpose]
    exact hdet
  obtain ⟨w, hw0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  open Polynomial in
  let P1 : Polynomial K :=
    Polynomial.C (w 0) * Polynomial.X ^ 2 + Polynomial.C (w 1) * Polynomial.X + Polynomial.C (w 2)
  let R1 : Polynomial K := Polynomial.C (w 3) * Polynomial.X + Polynomial.C (w 4)
  let Q1 : Polynomial K :=
    Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  let C1 : Polynomial K :=
    Polynomial.C α * Polynomial.X ^ 3 + Polynomial.C β * Polynomial.X ^ 2 +
    Polynomial.C γ * Polynomial.X + Polynomial.C δ
  have hrow : ∀ j : Fin 5, ((sylMat a b c α β γ δ)ᵀ *ᵥ w) j = 0 := fun j => congrFun hmul j
  have hcol0 : w 0 * a + w 3 * α = 0 := by
    have h := hrow 0
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sylMat, Fin.sum_univ_five,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have hcol1 : w 0 * b + w 1 * a + w 3 * β + w 4 * α = 0 := by
    have h := hrow 1
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sylMat, Fin.sum_univ_five,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have hcol2 : w 0 * c + w 1 * b + w 2 * a + w 3 * γ + w 4 * β = 0 := by
    have h := hrow 2
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sylMat, Fin.sum_univ_five,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have hcol3 : w 1 * c + w 2 * b + w 3 * δ + w 4 * γ = 0 := by
    have h := hrow 3
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sylMat, Fin.sum_univ_five,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have hcol4 : w 2 * c + w 4 * δ = 0 := by
    have h := hrow 4
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sylMat, Fin.sum_univ_five,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have hpoly : P1 * Q1 + R1 * C1 = 0 := by
    have hexp : P1 * Q1 + R1 * C1 =
        Polynomial.C (w 0 * a + w 3 * α) * Polynomial.X ^ 4 +
        Polynomial.C (w 0 * b + w 1 * a + w 3 * β + w 4 * α) * Polynomial.X ^ 3 +
        Polynomial.C (w 0 * c + w 1 * b + w 2 * a + w 3 * γ + w 4 * β) * Polynomial.X ^ 2 +
        Polynomial.C (w 1 * c + w 2 * b + w 3 * δ + w 4 * γ) * Polynomial.X +
        Polynomial.C (w 2 * c + w 4 * δ) := by
      dsimp only [P1, Q1, R1, C1]
      simp only [map_add, map_mul]
      ring
    rw [hexp, hcol0, hcol1, hcol2, hcol3, hcol4]
    simp
  have hP1R1 : P1 ≠ 0 ∨ R1 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hw0
    ext i
    have hP0 : ∀ k, P1.coeff k = 0 := fun k => by rw [hboth.1, Polynomial.coeff_zero]
    have hR0 : ∀ k, R1.coeff k = 0 := fun k => by rw [hboth.2, Polynomial.coeff_zero]
    fin_cases i
    · simpa [P1] using hP0 2
    · simpa [P1] using hP0 1
    · simpa [P1] using hP0 0
    · simpa [R1] using hR0 1
    · simpa [R1] using hR0 0
  have hevalQ : ∀ r : K, Q1.eval r = a * r ^ 2 + b * r + c := by
    intro r; simp [Q1]
  have hevalC : ∀ r : K, C1.eval r = α * r ^ 3 + β * r ^ 2 + γ * r + δ := by
    intro r; simp [C1]
  by_cases ha0 : a = 0
  · have hα0 : α ≠ 0 := fun h => haα ⟨ha0, h⟩
    by_cases hb0 : b = 0
    · by_cases hc0 : c = 0
      · have hdegC : C1.degree ≠ 0 := by
          have hc3 : C1.coeff 3 = α := by simp [C1]
          have hle : (3 : WithBot ℕ) ≤ C1.degree := Polynomial.le_degree_of_ne_zero (hc3 ▸ hα0)
          intro h0
          rw [h0] at hle
          exact absurd hle (by decide)
        obtain ⟨r, hr⟩ := IsAlgClosed.exists_root C1 hdegC
        refine ⟨r, 1, Or.inr one_ne_zero, ?_, ?_⟩
        · simp [ha0, hb0, hc0]
        · simpa [hevalC] using hr
      · exfalso
        have hw3 : w 3 = 0 := by
          rw [ha0, mul_zero, zero_add] at hcol0
          exact (mul_eq_zero.mp hcol0).resolve_right hα0
        have hw4 : w 4 = 0 := by
          rw [ha0, hb0, hw3] at hcol1
          have : w 4 * α = 0 := by linear_combination hcol1
          exact (mul_eq_zero.mp this).resolve_right hα0
        have hR0 : R1 = 0 := by simp [R1, hw3, hw4]
        have hQ0 : Q1 = Polynomial.C c := by simp [Q1, ha0, hb0]
        rw [hR0, zero_mul, add_zero, hQ0] at hpoly
        have hP0 : P1 = 0 := (mul_eq_zero.mp hpoly).resolve_right (Polynomial.C_ne_zero.mpr hc0)
        rcases hP1R1 with h | h <;> contradiction
    · have hw3 : w 3 = 0 := by
        rw [ha0, mul_zero, zero_add] at hcol0
        exact (mul_eq_zero.mp hcol0).resolve_right hα0
      have hw4 : w 4 ≠ 0 := by
        intro hw40
        have hR0 : R1 = 0 := by simp [R1, hw3, hw40]
        rw [hR0, zero_mul, add_zero] at hpoly
        have hQne : Q1 ≠ 0 := by
          intro hQ0
          have := congrArg (fun p => Polynomial.coeff p 1) hQ0
          simp [Q1, ha0] at this
          exact hb0 this
        have hP0 : P1 = 0 := (mul_eq_zero.mp hpoly).resolve_right hQne
        rcases hP1R1 with h | h <;> contradiction
      let r : K := -(c / b)
      have hQr : Q1.eval r = 0 := by
        rw [hevalQ, ha0]
        dsimp [r]
        field_simp [hb0]
        ring
      have hev := congrArg (Polynomial.eval r) hpoly
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_zero, hQr, mul_zero,
        zero_add] at hev
      have hRr : R1.eval r = w 4 := by simp [R1, hw3]
      rw [hRr] at hev
      have hCr : C1.eval r = 0 := (mul_eq_zero.mp hev).resolve_left hw4
      refine ⟨r, 1, Or.inr one_ne_zero, ?_, ?_⟩
      · simpa [hevalQ] using hQr
      · simpa [hevalC] using hCr
  · have hdegQ : Q1.degree ≠ 0 := by
      have hc2 : Q1.coeff 2 = a := by simp [Q1]
      have hle : (2 : WithBot ℕ) ≤ Q1.degree := Polynomial.le_degree_of_ne_zero (hc2 ▸ ha0)
      intro h0
      rw [h0] at hle
      exact absurd hle (by decide)
    obtain ⟨r1, hr1⟩ := IsAlgClosed.exists_root Q1 hdegQ
    have hQr1 : a * r1 ^ 2 + b * r1 + c = 0 := by simpa [hevalQ] using hr1
    by_cases hCr1 : C1.eval r1 = 0
    · refine ⟨r1, 1, Or.inr one_ne_zero, ?_, ?_⟩
      · simpa [hevalQ] using hr1
      · simpa [hevalC] using hCr1
    · have hev1 := congrArg (Polynomial.eval r1) hpoly
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_zero,
        Polynomial.IsRoot.def.mp hr1, mul_zero, zero_add] at hev1
      have hRr1 : R1.eval r1 = 0 := (mul_eq_zero.mp hev1).resolve_right hCr1
      have hw4eq : w 4 = -(w 3 * r1) := by
        have : w 3 * r1 + w 4 = 0 := by simpa [R1] using hRr1
        linear_combination this
      have hRfac : R1 = Polynomial.C (w 3) * (Polynomial.X - Polynomial.C r1) := by
        dsimp only [R1]
        rw [hw4eq]
        simp only [map_neg, map_mul]
        ring
      have hw3ne : w 3 ≠ 0 := by
        intro hw30
        have hR0 : R1 = 0 := by rw [hRfac, hw30, map_zero, zero_mul]
        rw [hR0, zero_mul, add_zero] at hpoly
        have hQne : Q1 ≠ 0 := by
          intro hQ0
          have := congrArg (fun p => Polynomial.coeff p 2) hQ0
          simp [Q1] at this
          exact ha0 this
        have hP0 : P1 = 0 := (mul_eq_zero.mp hpoly).resolve_right hQne
        rcases hP1R1 with h | h <;> contradiction
      let r2 : K := -(b / a + r1)
      have hQfac : Q1 = Polynomial.C a * (Polynomial.X - Polynomial.C r1) *
          (Polynomial.X - Polynomial.C r2) := by
        have hceq : c = a * r1 * r2 := by
          dsimp [r2]
          field_simp [ha0]
          linear_combination hQr1
        have hbeq : b = -a * (r1 + r2) := by
          dsimp [r2]
          field_simp [ha0]
          ring
        dsimp only [Q1]
        rw [hbeq, hceq]
        simp only [map_neg, map_mul, map_add]
        ring
      have hfac0 : (Polynomial.X - Polynomial.C r1) *
          (P1 * (Polynomial.C a * (Polynomial.X - Polynomial.C r2)) + Polynomial.C (w 3) * C1) = 0 := by
        linear_combination hpoly - P1 * hQfac - C1 * hRfac
      have hXne : (Polynomial.X - Polynomial.C r1 : Polynomial K) ≠ 0 :=
        Polynomial.X_sub_C_ne_zero r1
      have hred : P1 * (Polynomial.C a * (Polynomial.X - Polynomial.C r2)) +
          Polynomial.C (w 3) * C1 = 0 :=
        (mul_eq_zero.mp hfac0).resolve_left hXne
      have hev2 := congrArg (Polynomial.eval r2) hred
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_self, mul_zero, zero_add, Polynomial.eval_zero] at hev2
      have hCr2 : C1.eval r2 = 0 := (mul_eq_zero.mp hev2).resolve_left hw3ne
      have hQr2 : Q1.eval r2 = 0 := by
        rw [hQfac]
        simp
      refine ⟨r2, 1, Or.inr one_ne_zero, ?_, ?_⟩
      · simpa [hevalQ] using hQr2
      · simpa [hevalC] using hCr2

/-! ### Section 4: Shift and linear transformation of `(Q, C)` coefficients -/

private noncomputable def patchSyl {K : Type} [Field K] {R : Type*} [CommRing R] [Algebra K R]
    (f : Forms K 4) (p u w : Fin 4 → R) : R :=
  syl23 (D2 f p u) (B2 f p u w) (D2 f p w) (evalA f u) (D1 f u w) (D2 f u w) (evalA f w)

private lemma map_patchSyl {K : Type} [Field K] {R S : Type*} [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (φ : R →ₐ[K] S) (f : Forms K 4) (p u w : Fin 4 → R) :
    φ (patchSyl f p u w) =
      patchSyl f (fun i => φ (p i)) (fun i => φ (u i)) (fun i => φ (w i)) := by
  dsimp only [patchSyl]
  change φ.toRingHom (syl23 _ _ _ _ _ _ _) = _
  rw [map_syl23 φ.toRingHom]
  change syl23 (φ _) (φ _) (φ _) (φ _) (φ _) (φ _) (φ _) = _
  rw [map_D2 φ f p u, map_B2 φ f p u w, map_D2 φ f p w,
    map_evalA φ f u, map_D1 φ f u w, map_D2 φ f u w, map_evalA φ f w]

private lemma mon2_eq {R : Type*} [CommRing R] (a b : ℕ) (r : R) :
    MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b) r =
      MvPolynomial.C r * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b := by
  rw [monomial_add_single, ← C_mul_X_pow_eq_monomial]

private lemma mon3_eq {R : Type*} [CommRing R] (a b c : ℕ) (r : R) :
    MvPolynomial.monomial (Finsupp.single (0 : Fin 3) a + Finsupp.single 1 b + Finsupp.single 2 c) r =
      MvPolynomial.C r * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c := by
  rw [monomial_add_single, monomial_add_single, ← C_mul_X_pow_eq_monomial]

private lemma single2_ne {a b a' b' : ℕ} (h : a ≠ a' ∨ b ≠ b') :
    Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b ≠
      Finsupp.single (0 : Fin 2) a' + Finsupp.single 1 b' := by
  intro heq
  rcases h with h | h
  · exact h (by simpa using DFunLike.congr_fun heq 0)
  · exact h (by simpa using DFunLike.congr_fun heq 1)

private lemma single3_ne {a b c a' b' c' : ℕ} (h : a ≠ a' ∨ b ≠ b' ∨ c ≠ c') :
    Finsupp.single (0 : Fin 3) a + Finsupp.single 1 b + Finsupp.single 2 c ≠
      Finsupp.single (0 : Fin 3) a' + Finsupp.single 1 b' + Finsupp.single 2 c' := by
  intro heq
  rcases h with h | h | h
  · exact h (by simpa using DFunLike.congr_fun heq 0)
  · exact h (by simpa using DFunLike.congr_fun heq 1)
  · exact h (by simpa using DFunLike.congr_fun heq 2)

private lemma patchSyl_shift {K : Type} [Field K] {R : Type*} [CommRing R] [Algebra K R]
    {f : Forms K 4} (hf : f.IsHomogeneous 3) (p u w : Fin 4 → R) (l m : R)
    (hfp : evalA f p = 0) (hu : D1 f p u = 0) (hw : D1 f p w = 0) :
    patchSyl f p (u + l • p) (w + m • p) = patchSyl f p u w := by
  let S := MvPolynomial (Fin 3) R
  let φ : R →ₐ[K] S :=
    { toRingHom := MvPolynomial.C
      commutes' := fun _ => rfl }
  have hφ : ∀ r : R, φ r = MvPolynomial.C r := fun _ => rfl
  let pC : Fin 4 → S := fun i => φ (p i)
  let uC : Fin 4 → S := fun i => φ (u i)
  let wC : Fin 4 → S := fun i => φ (w i)
  let u' : Fin 4 → R := u + l • p
  let w' : Fin 4 → R := w + m • p
  let u'C : Fin 4 → S := fun i => φ (u' i)
  let w'C : Fin 4 → S := fun i => φ (w' i)
  let T : S := MvPolynomial.X 0
  let X1 : S := MvPolynomial.X 1
  let X2 : S := MvPolynomial.X 2
  have heqV : T • pC + (1 : S) • (X1 • u'C + X2 • w'C) =
      (T + MvPolynomial.C l * X1 + MvPolynomial.C m * X2) • pC + (1 : S) • (X1 • uC + X2 • wC) := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, pC, uC, wC, u'C, w'C, u', w',
      hφ, map_add, map_mul]
    ring
  have hfpC : evalA f pC = 0 := by
    rw [← map_evalA φ f p, hfp, map_zero]
  have hD1uC : D1 f pC uC = 0 := by
    rw [← map_D1 φ f p u, hu, map_zero]
  have hD1wC : D1 f pC wC = 0 := by
    rw [← map_D1 φ f p w, hw, map_zero]
  have hD1pC : D1 f pC pC = 0 := by
    rw [aeval_euler hf, hfpC, mul_zero]
  have hD1u'C : D1 f pC u'C = 0 := by
    have hu'C : u'C = uC + (MvPolynomial.C l : S) • pC := by
      funext i; simp [u'C, u', uC, pC, hφ, map_add, map_mul]
    rw [hu'C, D1_add_right, D1_smul_right, hD1uC, hD1pC, mul_zero, add_zero]
  have hD1w'C : D1 f pC w'C = 0 := by
    have hw'C : w'C = wC + (MvPolynomial.C m : S) • pC := by
      funext i; simp [w'C, w', wC, pC, hφ, map_add, map_mul]
    rw [hw'C, D1_add_right, D1_smul_right, hD1wC, hD1pC, mul_zero, add_zero]
  have hlhs := aeval_cubic_expansion hf T 1 pC (X1 • u'C + X2 • w'C)
  have hrhs := aeval_cubic_expansion hf (T + MvPolynomial.C l * X1 + MvPolynomial.C m * X2) 1
    pC (X1 • uC + X2 • wC)
  rw [heqV] at hlhs
  have hD1_1 : D1 f pC (X1 • u'C + X2 • w'C) = 0 := by
    rw [D1_add_right, D1_smul_right, D1_smul_right, hD1u'C, hD1w'C, mul_zero, mul_zero, add_zero]
  have hD1_2 : D1 f pC (X1 • uC + X2 • wC) = 0 := by
    rw [D1_add_right, D1_smul_right, D1_smul_right, hD1uC, hD1wC, mul_zero, mul_zero, add_zero]
  simp only [hfpC, hD1_1, mul_zero, zero_add, one_pow, mul_one, one_mul,
    D2_quad_expansion hf X1 X2 pC u'C w'C, aeval_cubic_expansion hf X1 X2 u'C w'C] at hlhs
  simp only [hfpC, hD1_2, mul_zero, zero_add, one_pow, mul_one, one_mul,
    D2_quad_expansion hf X1 X2 pC uC wC, aeval_cubic_expansion hf X1 X2 uC wC] at hrhs
  have hpoly :
      T * (X1 ^ 2 * D2 f pC u'C + X1 * X2 * B2 f pC u'C w'C + X2 ^ 2 * D2 f pC w'C) +
      (X1 ^ 3 * evalA f u'C + X1 ^ 2 * X2 * D1 f u'C w'C + X1 * X2 ^ 2 * D2 f u'C w'C +
        X2 ^ 3 * evalA f w'C) =
      (T + MvPolynomial.C l * X1 + MvPolynomial.C m * X2) *
        (X1 ^ 2 * D2 f pC uC + X1 * X2 * B2 f pC uC wC + X2 ^ 2 * D2 f pC wC) +
      (X1 ^ 3 * evalA f uC + X1 ^ 2 * X2 * D1 f uC wC + X1 * X2 ^ 2 * D2 f uC wC +
        X2 ^ 3 * evalA f wC) := hlhs.symm.trans hrhs
  have hC_D2u' : D2 f pC u'C = MvPolynomial.C (D2 f p u') := (map_D2 φ f p u').symm
  have hC_B2' : B2 f pC u'C w'C = MvPolynomial.C (B2 f p u' w') := (map_B2 φ f p u' w').symm
  have hC_D2w' : D2 f pC w'C = MvPolynomial.C (D2 f p w') := (map_D2 φ f p w').symm
  have hC_eu' : evalA f u'C = MvPolynomial.C (evalA f u') := (map_evalA φ f u').symm
  have hC_D1' : D1 f u'C w'C = MvPolynomial.C (D1 f u' w') := (map_D1 φ f u' w').symm
  have hC_D2uw' : D2 f u'C w'C = MvPolynomial.C (D2 f u' w') := (map_D2 φ f u' w').symm
  have hC_ew' : evalA f w'C = MvPolynomial.C (evalA f w') := (map_evalA φ f w').symm
  have hC_D2u : D2 f pC uC = MvPolynomial.C (D2 f p u) := (map_D2 φ f p u).symm
  have hC_B2 : B2 f pC uC wC = MvPolynomial.C (B2 f p u w) := (map_B2 φ f p u w).symm
  have hC_D2w : D2 f pC wC = MvPolynomial.C (D2 f p w) := (map_D2 φ f p w).symm
  have hC_eu : evalA f uC = MvPolynomial.C (evalA f u) := (map_evalA φ f u).symm
  have hC_D1 : D1 f uC wC = MvPolynomial.C (D1 f u w) := (map_D1 φ f u w).symm
  have hC_D2uw : D2 f uC wC = MvPolynomial.C (D2 f u w) := (map_D2 φ f u w).symm
  have hC_ew : evalA f wC = MvPolynomial.C (evalA f w) := (map_evalA φ f w).symm
  rw [hC_D2u', hC_B2', hC_D2w', hC_eu', hC_D1', hC_D2uw', hC_ew',
    hC_D2u, hC_B2, hC_D2w, hC_eu, hC_D1, hC_D2uw, hC_ew] at hpoly
  let e3 : ℕ → ℕ → ℕ → (Fin 3 →₀ ℕ) := fun a b c =>
    Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c
  have hpoly2 :
      MvPolynomial.monomial (e3 1 2 0) (D2 f p u') +
      MvPolynomial.monomial (e3 1 1 1) (B2 f p u' w') +
      MvPolynomial.monomial (e3 1 0 2) (D2 f p w') +
      MvPolynomial.monomial (e3 0 3 0) (evalA f u') +
      MvPolynomial.monomial (e3 0 2 1) (D1 f u' w') +
      MvPolynomial.monomial (e3 0 1 2) (D2 f u' w') +
      MvPolynomial.monomial (e3 0 0 3) (evalA f w') =
      MvPolynomial.monomial (e3 1 2 0) (D2 f p u) +
      MvPolynomial.monomial (e3 1 1 1) (B2 f p u w) +
      MvPolynomial.monomial (e3 1 0 2) (D2 f p w) +
      MvPolynomial.monomial (e3 0 3 0) (evalA f u + l * D2 f p u) +
      MvPolynomial.monomial (e3 0 2 1) (D1 f u w + l * B2 f p u w + m * D2 f p u) +
      MvPolynomial.monomial (e3 0 1 2) (D2 f u w + l * D2 f p w + m * B2 f p u w) +
      MvPolynomial.monomial (e3 0 0 3) (evalA f w + m * D2 f p w) := by
    simp only [e3, mon3_eq, map_add, map_mul]
    dsimp only [T, X1, X2] at hpoly
    linear_combination hpoly
  have hcs : ∀ (μ : Fin 3 →₀ ℕ) (r : R), MvPolynomial.coeff μ (MvPolynomial.monomial μ r) = r :=
    fun μ r => by simp [MvPolynomial.coeff_monomial]
  have hcm : ∀ (a b c a' b' c' : ℕ) (r : R),
      a ≠ a' ∨ b ≠ b' ∨ c ≠ c' →
      MvPolynomial.coeff (e3 a' b' c') (MvPolynomial.monomial (e3 a b c) r) = 0 := by
    intro a b c a' b' c' r hne
    rw [MvPolynomial.coeff_monomial, if_neg (single3_ne hne)]
  have hcoeff := fun a b c => congrArg (MvPolynomial.coeff (e3 a b c)) hpoly2
  have ha' : D2 f p u' = D2 f p u := by
    have h := hcoeff 1 2 0
    simp only [MvPolynomial.coeff_add, hcs,
      hcm 1 1 1 1 2 0 _ (by omega), hcm 1 0 2 1 2 0 _ (by omega),
      hcm 0 3 0 1 2 0 _ (by omega), hcm 0 2 1 1 2 0 _ (by omega),
      hcm 0 1 2 1 2 0 _ (by omega), hcm 0 0 3 1 2 0 _ (by omega), add_zero] at h
    exact h
  have hb' : B2 f p u' w' = B2 f p u w := by
    have h := hcoeff 1 1 1
    simp only [MvPolynomial.coeff_add, hcs,
      hcm 1 2 0 1 1 1 _ (by omega), hcm 1 0 2 1 1 1 _ (by omega),
      hcm 0 3 0 1 1 1 _ (by omega), hcm 0 2 1 1 1 1 _ (by omega),
      hcm 0 1 2 1 1 1 _ (by omega), hcm 0 0 3 1 1 1 _ (by omega), add_zero, zero_add] at h
    exact h
  have hc' : D2 f p w' = D2 f p w := by
    have h := hcoeff 1 0 2
    simp only [MvPolynomial.coeff_add, hcs,
      hcm 1 2 0 1 0 2 _ (by omega), hcm 1 1 1 1 0 2 _ (by omega),
      hcm 0 3 0 1 0 2 _ (by omega), hcm 0 2 1 1 0 2 _ (by omega),
      hcm 0 1 2 1 0 2 _ (by omega), hcm 0 0 3 1 0 2 _ (by omega), add_zero, zero_add] at h
    exact h
  have hα' : evalA f u' = evalA f u + l * D2 f p u := by
    have h := hcoeff 0 3 0
    simp only [MvPolynomial.coeff_add, hcs,
      hcm 1 2 0 0 3 0 _ (by omega), hcm 1 1 1 0 3 0 _ (by omega),
      hcm 1 0 2 0 3 0 _ (by omega), hcm 0 2 1 0 3 0 _ (by omega),
      hcm 0 1 2 0 3 0 _ (by omega), hcm 0 0 3 0 3 0 _ (by omega), add_zero, zero_add] at h
    exact h
  have hβ' : D1 f u' w' = D1 f u w + l * B2 f p u w + m * D2 f p u := by
    have h := hcoeff 0 2 1
    simp only [MvPolynomial.coeff_add, hcs,
      hcm 1 2 0 0 2 1 _ (by omega), hcm 1 1 1 0 2 1 _ (by omega),
      hcm 1 0 2 0 2 1 _ (by omega), hcm 0 3 0 0 2 1 _ (by omega),
      hcm 0 1 2 0 2 1 _ (by omega), hcm 0 0 3 0 2 1 _ (by omega), add_zero, zero_add] at h
    exact h
  have hγ' : D2 f u' w' = D2 f u w + l * D2 f p w + m * B2 f p u w := by
    have h := hcoeff 0 1 2
    simp only [MvPolynomial.coeff_add, hcs,
      hcm 1 2 0 0 1 2 _ (by omega), hcm 1 1 1 0 1 2 _ (by omega),
      hcm 1 0 2 0 1 2 _ (by omega), hcm 0 3 0 0 1 2 _ (by omega),
      hcm 0 2 1 0 1 2 _ (by omega), hcm 0 0 3 0 1 2 _ (by omega), add_zero, zero_add] at h
    exact h
  have hδ' : evalA f w' = evalA f w + m * D2 f p w := by
    have h := hcoeff 0 0 3
    simp only [MvPolynomial.coeff_add, hcs,
      hcm 1 2 0 0 0 3 _ (by omega), hcm 1 1 1 0 0 3 _ (by omega),
      hcm 1 0 2 0 0 3 _ (by omega), hcm 0 3 0 0 0 3 _ (by omega),
      hcm 0 2 1 0 0 3 _ (by omega), hcm 0 1 2 0 0 3 _ (by omega), zero_add] at h
    exact h
  dsimp only [patchSyl]
  change syl23 (D2 f p u') (B2 f p u' w') (D2 f p w') (evalA f u') (D1 f u' w') (D2 f u' w')
      (evalA f w') = _
  rw [ha', hb', hc', hα', hβ', hγ', hδ']
  exact syl23_shift _ _ _ _ _ _ _ l m

private lemma patchSyl_gl2 {K : Type} [Field K] {F : Type*} [Field F] [Algebra K F]
    {f : Forms K 4} (hf : f.IsHomogeneous 3) (p u w : Fin 4 → F)
    (M : Matrix (Fin 2) (Fin 2) F) (hdet : M.det ≠ 0) :
    patchSyl f p (M 0 0 • u + M 1 0 • w) (M 0 1 • u + M 1 1 • w) =
      M.det ^ 6 * patchSyl f p u w := by
  let S := MvPolynomial (Fin 2) F
  let φ : F →ₐ[K] S :=
    { toRingHom := MvPolynomial.C
      commutes' := fun _ => rfl }
  have hφ : ∀ r : F, φ r = MvPolynomial.C r := fun _ => rfl
  let pC : Fin 4 → S := fun i => φ (p i)
  let uC : Fin 4 → S := fun i => φ (u i)
  let wC : Fin 4 → S := fun i => φ (w i)
  let u1 : Fin 4 → F := M 0 0 • u + M 1 0 • w
  let w1 : Fin 4 → F := M 0 1 • u + M 1 1 • w
  let u1C : Fin 4 → S := fun i => φ (u1 i)
  let w1C : Fin 4 → S := fun i => φ (w1 i)
  let X0 : S := MvPolynomial.X 0
  let X1 : S := MvPolynomial.X 1
  have heq : X0 • u1C + X1 • w1C =
      (MvPolynomial.C (M 0 0) * X0 + MvPolynomial.C (M 0 1) * X1) • uC +
      (MvPolynomial.C (M 1 0) * X0 + MvPolynomial.C (M 1 1) * X1) • wC := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u1C, w1C, u1, w1, uC, wC, hφ, map_add, map_mul]
    ring
  have hQ1 := D2_quad_expansion hf X0 X1 pC u1C w1C
  have hQ2 := D2_quad_expansion hf (MvPolynomial.C (M 0 0) * X0 + MvPolynomial.C (M 0 1) * X1)
    (MvPolynomial.C (M 1 0) * X0 + MvPolynomial.C (M 1 1) * X1) pC uC wC
  rw [heq] at hQ1
  have hQeq := hQ1.symm.trans hQ2
  have hC1 := aeval_cubic_expansion hf X0 X1 u1C w1C
  have hC2 := aeval_cubic_expansion hf (MvPolynomial.C (M 0 0) * X0 + MvPolynomial.C (M 0 1) * X1)
    (MvPolynomial.C (M 1 0) * X0 + MvPolynomial.C (M 1 1) * X1) uC wC
  rw [heq] at hC1
  have hCeq := hC1.symm.trans hC2
  rw [(map_D2 φ f p u1).symm, (map_B2 φ f p u1 w1).symm, (map_D2 φ f p w1).symm,
    (map_D2 φ f p u).symm, (map_B2 φ f p u w).symm, (map_D2 φ f p w).symm] at hQeq
  rw [(map_evalA φ f u1).symm, (map_D1 φ f u1 w1).symm, (map_D2 φ f u1 w1).symm,
    (map_evalA φ f w1).symm, (map_evalA φ f u).symm, (map_D1 φ f u w).symm,
    (map_D2 φ f u w).symm, (map_evalA φ f w).symm] at hCeq
  simp only [hφ] at hQeq hCeq
  let t := sylAction M (D2 f p u) (B2 f p u w) (D2 f p w) (evalA f u) (D1 f u w) (D2 f u w) (evalA f w)
  let e2 : ℕ → ℕ → (Fin 2 →₀ ℕ) := fun a b => Finsupp.single 0 a + Finsupp.single 1 b
  have hQmon :
      MvPolynomial.monomial (e2 2 0) (D2 f p u1) +
      MvPolynomial.monomial (e2 1 1) (B2 f p u1 w1) +
      MvPolynomial.monomial (e2 0 2) (D2 f p w1) =
      MvPolynomial.monomial (e2 2 0) t.1 +
      MvPolynomial.monomial (e2 1 1) t.2.1 +
      MvPolynomial.monomial (e2 0 2) t.2.2.1 := by
    dsimp only [t, sylAction]
    simp only [e2, mon2_eq, map_add, map_mul, map_pow, map_ofNat]
    dsimp only [X0, X1] at hQeq
    linear_combination hQeq
  have hCmon :
      MvPolynomial.monomial (e2 3 0) (evalA f u1) +
      MvPolynomial.monomial (e2 2 1) (D1 f u1 w1) +
      MvPolynomial.monomial (e2 1 2) (D2 f u1 w1) +
      MvPolynomial.monomial (e2 0 3) (evalA f w1) =
      MvPolynomial.monomial (e2 3 0) t.2.2.2.1 +
      MvPolynomial.monomial (e2 2 1) t.2.2.2.2.1 +
      MvPolynomial.monomial (e2 1 2) t.2.2.2.2.2.1 +
      MvPolynomial.monomial (e2 0 3) t.2.2.2.2.2.2 := by
    dsimp only [t, sylAction]
    simp only [e2, mon2_eq, map_add, map_mul, map_pow, map_ofNat]
    dsimp only [X0, X1] at hCeq
    linear_combination hCeq
  have hcs2 : ∀ (μ : Fin 2 →₀ ℕ) (r : F), MvPolynomial.coeff μ (MvPolynomial.monomial μ r) = r :=
    fun μ r => by simp [MvPolynomial.coeff_monomial]
  have hcm2 : ∀ (a b a' b' : ℕ) (r : F),
      a ≠ a' ∨ b ≠ b' →
      MvPolynomial.coeff (e2 a' b') (MvPolynomial.monomial (e2 a b) r) = 0 := by
    intro a b a' b' r hne
    rw [MvPolynomial.coeff_monomial, if_neg (single2_ne hne)]
  have hQc := fun a b => congrArg (MvPolynomial.coeff (e2 a b)) hQmon
  have hCc := fun a b => congrArg (MvPolynomial.coeff (e2 a b)) hCmon
  have h1 : D2 f p u1 = t.1 := by
    have h := hQc 2 0
    simp only [MvPolynomial.coeff_add, hcs2,
      hcm2 1 1 2 0 _ (by omega), hcm2 0 2 2 0 _ (by omega), add_zero] at h
    exact h
  have h2 : B2 f p u1 w1 = t.2.1 := by
    have h := hQc 1 1
    simp only [MvPolynomial.coeff_add, hcs2,
      hcm2 2 0 1 1 _ (by omega), hcm2 0 2 1 1 _ (by omega), add_zero, zero_add] at h
    exact h
  have h3 : D2 f p w1 = t.2.2.1 := by
    have h := hQc 0 2
    simp only [MvPolynomial.coeff_add, hcs2,
      hcm2 2 0 0 2 _ (by omega), hcm2 1 1 0 2 _ (by omega), zero_add] at h
    exact h
  have h4 : evalA f u1 = t.2.2.2.1 := by
    have h := hCc 3 0
    simp only [MvPolynomial.coeff_add, hcs2,
      hcm2 2 1 3 0 _ (by omega), hcm2 1 2 3 0 _ (by omega),
      hcm2 0 3 3 0 _ (by omega), add_zero] at h
    exact h
  have h5 : D1 f u1 w1 = t.2.2.2.2.1 := by
    have h := hCc 2 1
    simp only [MvPolynomial.coeff_add, hcs2,
      hcm2 3 0 2 1 _ (by omega), hcm2 1 2 2 1 _ (by omega),
      hcm2 0 3 2 1 _ (by omega), add_zero, zero_add] at h
    exact h
  have h6 : D2 f u1 w1 = t.2.2.2.2.2.1 := by
    have h := hCc 1 2
    simp only [MvPolynomial.coeff_add, hcs2,
      hcm2 3 0 1 2 _ (by omega), hcm2 2 1 1 2 _ (by omega),
      hcm2 0 3 1 2 _ (by omega), add_zero, zero_add] at h
    exact h
  have h7 : evalA f w1 = t.2.2.2.2.2.2 := by
    have h := hCc 0 3
    simp only [MvPolynomial.coeff_add, hcs2,
      hcm2 3 0 0 3 _ (by omega), hcm2 2 1 0 3 _ (by omega),
      hcm2 1 2 0 3 _ (by omega), zero_add] at h
    exact h
  dsimp only [patchSyl]
  change syl23 (D2 f p u1) (B2 f p u1 w1) (D2 f p w1) (evalA f u1) (D1 f u1 w1) (D2 f u1 w1)
    (evalA f w1) = _
  rw [h1, h2, h3, h4, h5, h6, h7]
  exact syl23_gl2 M hdet _ _ _ _ _ _ _

private lemma patchSyl_collinear {K : Type} [Field K] {F : Type*} [Field F] [Algebra K F]
    {f : Forms K 4} (hf : f.IsHomogeneous 3) (p e : Fin 4 → F) (r1 r2 : F) :
    patchSyl f p (r1 • e) (r2 • e) = 0 := by
  let S := MvPolynomial (Fin 2) F
  let φ : F →ₐ[K] S :=
    { toRingHom := MvPolynomial.C
      commutes' := fun _ => rfl }
  have hφ : ∀ r : F, φ r = MvPolynomial.C r := fun _ => rfl
  let pC : Fin 4 → S := fun i => φ (p i)
  let eC : Fin 4 → S := fun i => φ (e i)
  let u1 : Fin 4 → F := r1 • e
  let w1 : Fin 4 → F := r2 • e
  let u1C : Fin 4 → S := fun i => φ (u1 i)
  let w1C : Fin 4 → S := fun i => φ (w1 i)
  let X0 : S := MvPolynomial.X 0
  let X1 : S := MvPolynomial.X 1
  have heq : X0 • u1C + X1 • w1C = (MvPolynomial.C r1 * X0 + MvPolynomial.C r2 * X1) • eC + (0 : S) • eC := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, u1C, w1C, u1, w1, eC, hφ, map_mul]
    ring
  have hQ1 := D2_quad_expansion hf X0 X1 pC u1C w1C
  have hQ2 := D2_quad_expansion hf (MvPolynomial.C r1 * X0 + MvPolynomial.C r2 * X1) 0 pC eC eC
  rw [heq] at hQ1
  have hQeq := hQ1.symm.trans hQ2
  have hC1 := aeval_cubic_expansion hf X0 X1 u1C w1C
  have hC2 := aeval_cubic_expansion hf (MvPolynomial.C r1 * X0 + MvPolynomial.C r2 * X1) 0 eC eC
  rw [heq] at hC1
  have hCeq := hC1.symm.trans hC2
  rw [(map_D2 φ f p u1).symm, (map_B2 φ f p u1 w1).symm, (map_D2 φ f p w1).symm,
    (map_D2 φ f p e).symm] at hQeq
  rw [(map_evalA φ f u1).symm, (map_D1 φ f u1 w1).symm, (map_D2 φ f u1 w1).symm,
    (map_evalA φ f w1).symm, (map_evalA φ f e).symm] at hCeq
  simp only [hφ] at hQeq hCeq
  let e2 : ℕ → ℕ → (Fin 2 →₀ ℕ) := fun a b => Finsupp.single 0 a + Finsupp.single 1 b
  have hQmon :
      MvPolynomial.monomial (e2 2 0) (D2 f p u1) +
      MvPolynomial.monomial (e2 1 1) (B2 f p u1 w1) +
      MvPolynomial.monomial (e2 0 2) (D2 f p w1) =
      MvPolynomial.monomial (e2 2 0) (D2 f p e * r1 ^ 2) +
      MvPolynomial.monomial (e2 1 1) (2 * D2 f p e * r1 * r2) +
      MvPolynomial.monomial (e2 0 2) (D2 f p e * r2 ^ 2) := by
    simp only [e2, mon2_eq, map_mul, map_pow, map_ofNat]
    dsimp only [X0, X1] at hQeq
    linear_combination hQeq
  have hCmon :
      MvPolynomial.monomial (e2 3 0) (evalA f u1) +
      MvPolynomial.monomial (e2 2 1) (D1 f u1 w1) +
      MvPolynomial.monomial (e2 1 2) (D2 f u1 w1) +
      MvPolynomial.monomial (e2 0 3) (evalA f w1) =
      MvPolynomial.monomial (e2 3 0) (evalA f e * r1 ^ 3) +
      MvPolynomial.monomial (e2 2 1) (3 * evalA f e * r1 ^ 2 * r2) +
      MvPolynomial.monomial (e2 1 2) (3 * evalA f e * r1 * r2 ^ 2) +
      MvPolynomial.monomial (e2 0 3) (evalA f e * r2 ^ 3) := by
    simp only [e2, mon2_eq, map_mul, map_pow, map_ofNat]
    dsimp only [X0, X1] at hCeq
    linear_combination hCeq
  have hcs2 : ∀ (μ : Fin 2 →₀ ℕ) (r : F), MvPolynomial.coeff μ (MvPolynomial.monomial μ r) = r :=
    fun μ r => by simp [MvPolynomial.coeff_monomial]
  have hcm2 : ∀ (a b a' b' : ℕ) (r : F),
      a ≠ a' ∨ b ≠ b' →
      MvPolynomial.coeff (e2 a' b') (MvPolynomial.monomial (e2 a b) r) = 0 := by
    intro a b a' b' r hne
    rw [MvPolynomial.coeff_monomial, if_neg (single2_ne hne)]
  have hQc := fun a b => congrArg (MvPolynomial.coeff (e2 a b)) hQmon
  have hCc := fun a b => congrArg (MvPolynomial.coeff (e2 a b)) hCmon
  have h1 : D2 f p u1 = D2 f p e * r1 ^ 2 := by
    have h := hQc 2 0
    simp only [MvPolynomial.coeff_add, hcs2,
      hcm2 1 1 2 0 _ (by omega), hcm2 0 2 2 0 _ (by omega), add_zero] at h
    exact h
  have h2 : B2 f p u1 w1 = 2 * D2 f p e * r1 * r2 := by
    have h := hQc 1 1
    simp only [MvPolynomial.coeff_add, hcs2,
      hcm2 2 0 1 1 _ (by omega), hcm2 0 2 1 1 _ (by omega), add_zero, zero_add] at h
    exact h
  have h3 : D2 f p w1 = D2 f p e * r2 ^ 2 := by
    have h := hQc 0 2
    simp only [MvPolynomial.coeff_add, hcs2,
      hcm2 2 0 0 2 _ (by omega), hcm2 1 1 0 2 _ (by omega), zero_add] at h
    exact h
  have h4 : evalA f u1 = evalA f e * r1 ^ 3 := by
    have h := hCc 3 0
    simp only [MvPolynomial.coeff_add, hcs2,
      hcm2 2 1 3 0 _ (by omega), hcm2 1 2 3 0 _ (by omega),
      hcm2 0 3 3 0 _ (by omega), add_zero] at h
    exact h
  have h5 : D1 f u1 w1 = 3 * evalA f e * r1 ^ 2 * r2 := by
    have h := hCc 2 1
    simp only [MvPolynomial.coeff_add, hcs2,
      hcm2 3 0 2 1 _ (by omega), hcm2 1 2 2 1 _ (by omega),
      hcm2 0 3 2 1 _ (by omega), add_zero, zero_add] at h
    exact h
  have h6 : D2 f u1 w1 = 3 * evalA f e * r1 * r2 ^ 2 := by
    have h := hCc 1 2
    simp only [MvPolynomial.coeff_add, hcs2,
      hcm2 3 0 1 2 _ (by omega), hcm2 2 1 1 2 _ (by omega),
      hcm2 0 3 1 2 _ (by omega), add_zero, zero_add] at h
    exact h
  have h7 : evalA f w1 = evalA f e * r2 ^ 3 := by
    have h := hCc 0 3
    simp only [MvPolynomial.coeff_add, hcs2,
      hcm2 3 0 0 3 _ (by omega), hcm2 2 1 0 3 _ (by omega),
      hcm2 1 2 0 3 _ (by omega), zero_add] at h
    exact h
  dsimp only [patchSyl]
  change syl23 (D2 f p u1) (B2 f p u1 w1) (D2 f p w1) (evalA f u1) (D1 f u1 w1) (D2 f u1 w1)
    (evalA f w1) = 0
  rw [h1, h2, h3, h4, h5, h6, h7]
  exact syl23_degenerate (D2 f p e) (evalA f e) r1 r2

/-! ### Section 5: The 12 tangent patches, 4 × 4 determinant, and gluing identity -/

private def otherPair : Fin 4 → Fin 4 → Fin 4 × Fin 4
  | 0, 1 => (2, 3) | 0, 2 => (1, 3) | 0, 3 => (1, 2)
  | 1, 0 => (2, 3) | 1, 2 => (0, 3) | 1, 3 => (0, 2)
  | 2, 0 => (1, 3) | 2, 1 => (0, 3) | 2, 3 => (0, 1)
  | 3, 0 => (1, 2) | 3, 1 => (0, 2) | 3, 2 => (0, 1)
  | _, _ => (0, 0)

private def uVec {R : Type*} [CommRing R] (g : Fin 4 → R) (d b : Fin 4) : Fin 4 → R :=
  let a := (otherPair d b).1
  g b • Pi.single a 1 - g a • Pi.single b 1

private def wVec {R : Type*} [CommRing R] (g : Fin 4 → R) (d b : Fin 4) : Fin 4 → R :=
  let c := (otherPair d b).2
  g b • Pi.single c 1 - g c • Pi.single b 1

private lemma dot_uVec {R : Type*} [CommRing R] (g : Fin 4 → R) (d b : Fin 4) :
    ∑ i : Fin 4, g i * uVec g d b i = 0 := by
  fin_cases d <;> fin_cases b <;>
    simp [uVec, otherPair, Fin.sum_univ_four, Pi.single_apply] <;> ring

private lemma dot_wVec {R : Type*} [CommRing R] (g : Fin 4 → R) (d b : Fin 4) :
    ∑ i : Fin 4, g i * wVec g d b i = 0 := by
  fin_cases d <;> fin_cases b <;>
    simp [wVec, otherPair, Fin.sum_univ_four, Pi.single_apply] <;> ring

private lemma det_fin_four {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 -
               M 1 2 * M 2 1 * M 3 3 + M 1 2 * M 2 3 * M 3 1 +
               M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 -
               M 1 2 * M 2 0 * M 3 3 + M 1 2 * M 2 3 * M 3 0 +
               M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 -
               M 1 1 * M 2 0 * M 3 3 + M 1 1 * M 2 3 * M 3 0 +
               M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 -
               M 1 1 * M 2 0 * M 3 2 + M 1 1 * M 2 2 * M 3 0 +
               M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,
    Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]
  have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  have hc2 : Fin.castSucc (2 : Fin 3) = (2 : Fin 4) := rfl
  norm_num
  simp only [hs2, hc2]
  ring

private lemma det_patch_basis {R : Type*} [CommRing R] (d b : Fin 4) (hdb : d ≠ b)
    (p g v : Fin 4 → R) (heuler : ∑ i : Fin 4, p i * g i = 0) :
    ∃ ε : R, (ε = 1 ∨ ε = -1) ∧
      (Matrix.of ![p, uVec g d b, wVec g d b, v]).det =
        ε * p d * g b * (∑ i : Fin 4, g i * v i) := by
  have hcase : ∀ (d b : Fin 4), d ≠ b →
      (Matrix.of ![p, uVec g d b, wVec g d b, v]).det =
        p d * g b * (∑ i : Fin 4, g i * v i) ∨
      (Matrix.of ![p, uVec g d b, wVec g d b, v]).det =
        -(p d * g b * (∑ i : Fin 4, g i * v i)) := by
    intro d b hdb
    rw [Fin.sum_univ_four] at heuler ⊢
    have hmul : g b * v d * (p 0 * g 0 + p 1 * g 1 + p 2 * g 2 + p 3 * g 3) = 0 := by
      rw [heuler, mul_zero]
    fin_cases d <;> fin_cases b
    all_goals try exact (hdb rfl).elim
    all_goals
      rw [det_fin_four]
      simp [Matrix.of_apply, uVec, wVec, otherPair] at hmul ⊢
      first
      | (left; linear_combination hmul)
      | (left; linear_combination -hmul)
      | (right; linear_combination hmul)
  rcases hcase d b hdb with h1 | h2
  · exact ⟨1, Or.inl rfl, by simpa using h1⟩
  · exact ⟨-1, Or.inr rfl, by linear_combination h2⟩

private noncomputable def A_poly {K : Type} [Field K] (f : Forms K 4) (d b : Fin 4) : Forms K 4 :=
  (X d * pderiv b f) ^ 6

private noncomputable def Phi_poly {K : Type} [Field K] (f : Forms K 4) (d b : Fin 4) : Forms K 4 :=
  let g : Fin 4 → Forms K 4 := fun i => pderiv i f
  patchSyl f (fun i => X i) (uVec g d b) (wVec g d b)

private lemma A_poly_isHomogeneous {K : Type} [Field K] {f : Forms K 4} (hf : f.IsHomogeneous 3)
    (d b : Fin 4) : (A_poly f d b).IsHomogeneous 18 := by
  have h1 : (X d * pderiv b f : Forms K 4).IsHomogeneous 3 := by
    have hp := pderiv_isHomogeneous hf b
    simpa using (isHomogeneous_X K d).mul hp
  simpa [A_poly] using h1.pow 6

private lemma uVec_isHomogeneous {K : Type} [Field K] {f : Forms K 4} (hf : f.IsHomogeneous 3)
    (d b i : Fin 4) : (uVec (fun j => pderiv j f) d b i).IsHomogeneous 2 := by
  dsimp only [uVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  refine IsHomogeneous.sub ?_ ?_
  · split_ifs
    · simpa using pderiv_isHomogeneous hf b
    · simpa using isHomogeneous_zero (Fin 4) K 2
  · split_ifs
    · simpa using pderiv_isHomogeneous hf (otherPair d b).1
    · simpa using isHomogeneous_zero (Fin 4) K 2

private lemma wVec_isHomogeneous {K : Type} [Field K] {f : Forms K 4} (hf : f.IsHomogeneous 3)
    (d b i : Fin 4) : (wVec (fun j => pderiv j f) d b i).IsHomogeneous 2 := by
  dsimp only [wVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  refine IsHomogeneous.sub ?_ ?_
  · split_ifs
    · simpa using pderiv_isHomogeneous hf b
    · simpa using isHomogeneous_zero (Fin 4) K 2
  · split_ifs
    · simpa using pderiv_isHomogeneous hf (otherPair d b).2
    · simpa using isHomogeneous_zero (Fin 4) K 2

private lemma syl23_isHomogeneous {K : Type} [Field K]
    {a b c α β γ δ : Forms K 4}
    (ha : a.IsHomogeneous 5) (hb : b.IsHomogeneous 5) (hc : c.IsHomogeneous 5)
    (hα : α.IsHomogeneous 6) (hβ : β.IsHomogeneous 6) (hγ : γ.IsHomogeneous 6)
    (hδ : δ.IsHomogeneous 6) :
    (syl23 a b c α β γ δ).IsHomogeneous 27 := by
  dsimp only [syl23]
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine IsHomogeneous.sum Finset.univ _ _ fun σ _ => ?_
  have hrow : ∀ i : Fin 5,
      ((sylMat a b c α β γ δ)ᵀ (σ i) i).IsHomogeneous (if i.val < 3 then 5 else 6) := by
    intro i
    have h0 := isHomogeneous_zero (Fin 4) K 5
    have h0' := isHomogeneous_zero (Fin 4) K 6
    generalize σ i = j
    fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.transpose_apply, sylMat, Matrix.of_apply, Nat.lt_irrefl, Nat.reduceLT,
        ↓reduceIte]
       first | exact ha | exact hb | exact hc | exact hα | exact hβ | exact hγ | exact hδ | exact h0 | exact h0')
  have hprod := IsHomogeneous.prod Finset.univ _ (fun i : Fin 5 => if i.val < 3 then 5 else 6)
    (fun i _ => hrow i)
  have hsum27 : (∑ i : Fin 5, if i.val < 3 then 5 else 6) = 27 := by decide
  rw [hsum27] at hprod
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
  · simpa [h1] using hprod
  · simpa [hm1] using hprod.neg

private lemma Phi_poly_isHomogeneous {K : Type} [Field K] {f : Forms K 4} (hf : f.IsHomogeneous 3)
    (d b : Fin 4) : (Phi_poly f d b).IsHomogeneous 27 := by
  let g : Fin 4 → Forms K 4 := fun i => pderiv i f
  have hu : ∀ i, (uVec g d b i).IsHomogeneous 2 := uVec_isHomogeneous hf d b
  have hw : ∀ i, (wVec g d b i).IsHomogeneous 2 := wVec_isHomogeneous hf d b
  have hD2 : ∀ (v : Fin 4 → Forms K 4), (∀ i, (v i).IsHomogeneous 2) →
      (D2 f (fun i => X i) v).IsHomogeneous 5 := by
    intro v hv
    dsimp only [D2, D1]
    refine IsHomogeneous.sum Finset.univ _ _ fun i _ => ?_
    have hp := (pderiv_isHomogeneous hf i).aeval v hv
    simpa using hp.mul (isHomogeneous_X K i)
  have hB2 : (B2 f (fun i => X i) (uVec g d b) (wVec g d b)).IsHomogeneous 5 := by
    dsimp only [B2]
    refine IsHomogeneous.sum Finset.univ _ _ fun i _ => ?_
    have hinner : (∑ j : Fin 4, aeval (uVec g d b) (pderiv j (pderiv i f)) * wVec g d b j).IsHomogeneous 4 := by
      refine IsHomogeneous.sum Finset.univ _ _ fun j _ => ?_
      have hp2 := pderiv_isHomogeneous (pderiv_isHomogeneous hf i) j
      have haev := hp2.aeval (uVec g d b) hu
      simpa using haev.mul (hw j)
    simpa using (isHomogeneous_X K i).mul hinner
  have hev : ∀ (v : Fin 4 → Forms K 4), (∀ i, (v i).IsHomogeneous 2) →
      (evalA f v).IsHomogeneous 6 := by
    intro v hv
    simpa [evalA] using hf.aeval v hv
  have hD1 : ∀ (v1 v2 : Fin 4 → Forms K 4),
      (∀ i, (v1 i).IsHomogeneous 2) → (∀ i, (v2 i).IsHomogeneous 2) →
      (D1 f v1 v2).IsHomogeneous 6 := by
    intro v1 v2 hv1 hv2
    dsimp only [D1]
    refine IsHomogeneous.sum Finset.univ _ _ fun i _ => ?_
    have hp := (pderiv_isHomogeneous hf i).aeval v1 hv1
    simpa using hp.mul (hv2 i)
  exact syl23_isHomogeneous (hD2 _ hu) hB2 (hD2 _ hw) (hev _ hu) (hD1 _ _ hu hw)
    (hD1 _ _ hw hu) (hev _ hw)

private lemma map_uVec {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (g : Fin 4 → R) (d b : Fin 4) :
    (fun i => φ (uVec g d b i)) = uVec (fun i => φ (g i)) d b := by
  ext i
  simp [uVec, Pi.single_apply]
  split_ifs <;> simp

private lemma map_wVec {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (g : Fin 4 → R) (d b : Fin 4) :
    (fun i => φ (wVec g d b i)) = wVec (fun i => φ (g i)) d b := by
  ext i
  simp [wVec, Pi.single_apply]
  split_ifs <;> simp

private lemma map_Phi_poly {K : Type} [Field K] {R : Type*} [CommRing R] [Algebra K R]
    (f : Forms K 4) (p : Fin 4 → R) (d b : Fin 4) :
    aeval p (Phi_poly f d b) =
      patchSyl f p (uVec (fun i => aeval p (pderiv i f)) d b)
        (wVec (fun i => aeval p (pderiv i f)) d b) := by
  dsimp only [Phi_poly]
  rw [map_patchSyl (aeval p)]
  congr 1
  · ext i; simp
  · exact map_uVec (aeval p).toRingHom (fun i => pderiv i f) d b
  · exact map_wVec (aeval p).toRingHom (fun i => pderiv i f) d b

private lemma gluing_in_field {K : Type} [Field K] {F : Type*} [Field F] [Algebra K F]
    {f : Forms K 4} (hf : f.IsHomogeneous 3) (p : Fin 4 → F)
    (hfp : evalA f p = 0) (hdeg_pos : ∀ x : Fin 4, p x ≠ 0)
    (d b d' b' : Fin 4) (hdb : d ≠ b) (hdb' : d' ≠ b') :
    let g : Fin 4 → F := fun i => aeval p (pderiv i f)
    (p d' * g b') ^ 6 * patchSyl f p (uVec g d b) (wVec g d b) =
      (p d * g b) ^ 6 * patchSyl f p (uVec g d' b') (wVec g d' b') := by
  classical
  intro g
  have heuler : ∑ i : Fin 4, p i * g i = 0 := by
    have he := aeval_euler hf p
    rw [hfp, mul_zero] at he
    exact (Finset.sum_congr rfl fun i _ => mul_comm (p i) (g i)).trans he
  by_cases hgb : g b = 0
  · have hcol : patchSyl f p (uVec g d b) (wVec g d b) = 0 := by
      have hu : uVec g d b = (-g (otherPair d b).1) • (Pi.single b (1 : F)) := by
        ext i; simp [uVec, hgb]
      have hw : wVec g d b = (-g (otherPair d b).2) • (Pi.single b (1 : F)) := by
        ext i; simp [wVec, hgb]
      rw [hu, hw]
      exact patchSyl_collinear hf p (Pi.single b 1) (-g (otherPair d b).1) (-g (otherPair d b).2)
    rw [hgb, hcol]
    ring
  by_cases hgb' : g b' = 0
  · have hcol : patchSyl f p (uVec g d' b') (wVec g d' b') = 0 := by
      have hu : uVec g d' b' = (-g (otherPair d' b').1) • (Pi.single b' (1 : F)) := by
        ext i; simp [uVec, hgb']
      have hw : wVec g d' b' = (-g (otherPair d' b').2) • (Pi.single b' (1 : F)) := by
        ext i; simp [wVec, hgb']
      rw [hu, hw]
      exact patchSyl_collinear hf p (Pi.single b' 1) (-g (otherPair d' b').1) (-g (otherPair d' b').2)
    rw [hgb', hcol]
    ring
  have hpd : p d ≠ 0 := hdeg_pos d
  have hpd' : p d' ≠ 0 := hdeg_pos d'
  let eb : Fin 4 → F := Pi.single b 1
  obtain ⟨ε1, hε1, hdet1⟩ := det_patch_basis d b hdb p g eb heuler
  obtain ⟨ε2, hε2, hdet2⟩ := det_patch_basis d' b' hdb' p g eb heuler
  have hgeb : ∑ i : Fin 4, g i * eb i = g b := by
    simp [eb, Pi.single_apply]
  rw [hgeb] at hdet1 hdet2
  let B1 : Matrix (Fin 4) (Fin 4) F := Matrix.of ![p, uVec g d b, wVec g d b, eb]
  have hB1_det : B1.det ≠ 0 := by
    rw [hdet1]
    have hε1ne : ε1 ≠ 0 := by
      rcases hε1 with rfl | rfl
      · exact one_ne_zero
      · exact neg_ne_zero.mpr one_ne_zero
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hε1ne hpd) hgb) hgb
  have hspan_H : ∀ z : Fin 4 → F, (∑ i : Fin 4, g i * z i = 0) →
      ∃ c0 c1 c2 : F, z = c0 • p + c1 • uVec g d b + c2 • wVec g d b := by
    intro z hz
    have hB1T : B1ᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
    let c : Fin 4 → F := B1ᵀ⁻¹ *ᵥ z
    have hcz : B1ᵀ *ᵥ c = z := by
      dsimp only [c]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB1T),
        Matrix.one_mulVec]
    have hz_eq : z = c 0 • p + c 1 • uVec g d b + c 2 • wVec g d b + c 3 • eb := by
      ext j
      have hj := congrFun hcz j
      simp only [B1, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
      linear_combination -hj
    have hgz : ∑ i : Fin 4, g i * z i = c 3 * g b := by
      rw [hz_eq]
      have hp_dot : ∑ i : Fin 4, g i * p i = 0 :=
        (Finset.sum_congr rfl fun i _ => mul_comm (g i) (p i)).trans heuler
      have hu_dot : ∑ i : Fin 4, g i * uVec g d b i = 0 := dot_uVec g d b
      have hw_dot : ∑ i : Fin 4, g i * wVec g d b i = 0 := dot_wVec g d b
      have he_dot : ∑ i : Fin 4, g i * eb i = g b := hgeb
      calc ∑ i : Fin 4, g i * (c 0 • p + c 1 • uVec g d b + c 2 • wVec g d b + c 3 • eb) i
          = ∑ i : Fin 4, (c 0 * (g i * p i) + c 1 * (g i * uVec g d b i) +
              c 2 * (g i * wVec g d b i) + c 3 * (g i * eb i)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
        _ = c 0 * (∑ i, g i * p i) + c 1 * (∑ i, g i * uVec g d b i) +
            c 2 * (∑ i, g i * wVec g d b i) + c 3 * (∑ i, g i * eb i) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = c 3 * g b := by rw [hp_dot, hu_dot, hw_dot, he_dot]; ring
    have hc3 : c 3 = 0 := (mul_eq_zero.mp (hgz.symm.trans hz)).resolve_right hgb
    rw [hc3, zero_smul, add_zero] at hz_eq
    exact ⟨c 0, c 1, c 2, hz_eq⟩
  obtain ⟨l, m00, m10, hu'⟩ := hspan_H (uVec g d' b') (dot_uVec g d' b')
  obtain ⟨m, m01, m11, hw'⟩ := hspan_H (wVec g d' b') (dot_wVec g d' b')
  let M : Matrix (Fin 2) (Fin 2) F := !![m00, m01; m10, m11]
  let T : Matrix (Fin 4) (Fin 4) F :=
    !![1, 0, 0, 0;
       l, m00, m10, 0;
       m, m01, m11, 0;
       0, 0, 0, 1]
  let B2M : Matrix (Fin 4) (Fin 4) F := Matrix.of ![p, uVec g d' b', wVec g d' b', eb]
  have hTB : B2M = T * B1 := by
    ext i j
    fin_cases i
    · simp only [B2M, T, B1, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four,
        Fin.mk_zero, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        one_mul, zero_mul, add_zero]
    · have hj := congrFun hu' j
      change uVec g d' b' j = (T * B1) 1 j
      simp only [T, B1, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hj ⊢
      linear_combination hj
    · have hj := congrFun hw' j
      change wVec g d' b' j = (T * B1) 2 j
      simp only [T, B1, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hj ⊢
      linear_combination hj
    · change eb j = (T * B1) 3 j
      simp only [T, B1, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        one_mul, zero_mul, zero_add]
  have hdetT : T.det = M.det := by
    rw [det_fin_four, Matrix.det_fin_two]
    simp only [T, M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hdet_eq : ε2 * p d' * g b' * g b = M.det * (ε1 * p d * g b * g b) := by
    have h := congrArg Matrix.det hTB
    rw [Matrix.det_mul, hdetT] at h
    dsimp only [B2M, B1] at h
    rw [hdet2, hdet1] at h
    exact h
  have hdet_cancel : ε2 * p d' * g b' = M.det * (ε1 * p d * g b) := by
    apply mul_right_cancel₀ hgb
    linear_combination hdet_eq
  have hMdet_ne : M.det ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdet_cancel
    have hε2ne : ε2 ≠ 0 := by
      rcases hε2 with rfl | rfl
      · exact one_ne_zero
      · exact neg_ne_zero.mpr one_ne_zero
    exact mul_ne_zero (mul_ne_zero hε2ne hpd') hgb' hdet_cancel
  have hMdet6 : M.det ^ 6 * (p d * g b) ^ 6 = (p d' * g b') ^ 6 := by
    have h6 := congrArg (fun x : F => x ^ 6) hdet_cancel
    have hε1_6 : ε1 ^ 6 = 1 := by rcases hε1 with rfl | rfl <;> ring
    have hε2_6 : ε2 ^ 6 = 1 := by rcases hε2 with rfl | rfl <;> ring
    calc M.det ^ 6 * (p d * g b) ^ 6
        = ε1 ^ 6 * (M.det ^ 6 * (p d * g b) ^ 6) := by rw [hε1_6, one_mul]
      _ = (M.det * (ε1 * p d * g b)) ^ 6 := by ring
      _ = (ε2 * p d' * g b') ^ 6 := h6.symm
      _ = ε2 ^ 6 * (p d' * g b') ^ 6 := by ring
      _ = (p d' * g b') ^ 6 := by rw [hε2_6, one_mul]
  have hu'_eq : uVec g d' b' = (M 0 0 • uVec g d b + M 1 0 • wVec g d b) + l • p := by
    ext i
    have hi := congrFun hu' i
    simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linear_combination hi
  have hw'_eq : wVec g d' b' = (M 0 1 • uVec g d b + M 1 1 • wVec g d b) + m • p := by
    ext i
    have hi := congrFun hw' i
    simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linear_combination hi
  have hD1_u : D1 f p (uVec g d b) = 0 := dot_uVec g d b
  have hD1_w : D1 f p (wVec g d b) = 0 := dot_wVec g d b
  have hD1_u1 : D1 f p (M 0 0 • uVec g d b + M 1 0 • wVec g d b) = 0 := by
    rw [D1_add_right, D1_smul_right, D1_smul_right, hD1_u, hD1_w, mul_zero, mul_zero, add_zero]
  have hD1_w1 : D1 f p (M 0 1 • uVec g d b + M 1 1 • wVec g d b) = 0 := by
    rw [D1_add_right, D1_smul_right, D1_smul_right, hD1_u, hD1_w, mul_zero, mul_zero, add_zero]
  have hpatch : patchSyl f p (uVec g d' b') (wVec g d' b') =
      M.det ^ 6 * patchSyl f p (uVec g d b) (wVec g d b) := by
    rw [hu'_eq, hw'_eq, patchSyl_shift hf p _ _ l m hfp hD1_u1 hD1_w1,
      patchSyl_gl2 hf p (uVec g d b) (wVec g d b) M hMdet_ne]
  rw [hpatch]
  linear_combination -(patchSyl f p (uVec g d b) (wVec g d b)) * hMdet6

private lemma gluing_in_fractionRing {K : Type} [Field K] {I : Ideal (Forms K 4)} {f : Forms K 4}
    (hf : f.IsHomogeneous 3) (hI : I = Ideal.span {f}) [hprime : I.IsPrime]
    (d b d' b' : Fin 4) (hdb : d ≠ b) (hdb' : d' ≠ b') :
    let π := Ideal.Quotient.mkₐ K I
    let ι : (Forms K 4 ⧸ I) →ₐ[K] FractionRing (Forms K 4 ⧸ I) :=
      IsScalarTower.toAlgHom K (Forms K 4 ⧸ I) (FractionRing (Forms K 4 ⧸ I))
    let ψ : Forms K 4 →ₐ[K] FractionRing (Forms K 4 ⧸ I) := ι.comp π
    ψ (A_poly f d' b') * ψ (Phi_poly f d b) = ψ (A_poly f d b) * ψ (Phi_poly f d' b') := by
  classical
  let A := Forms K 4 ⧸ I
  let F := FractionRing A
  let π : Forms K 4 →ₐ[K] A := Ideal.Quotient.mkₐ K I
  let ι : A →ₐ[K] F := IsScalarTower.toAlgHom K A F
  let ψ : Forms K 4 →ₐ[K] F := ι.comp π
  change ψ (A_poly f d' b') * ψ (Phi_poly f d b) = ψ (A_poly f d b) * ψ (Phi_poly f d' b')
  let p : Fin 4 → F := fun i => ψ (X i)
  let g : Fin 4 → F := fun i => aeval p (pderiv i f)
  have hψ_eq : ψ = aeval p := by
    ext i; simp [p]
  have hfp : evalA f p = 0 := by
    dsimp only [evalA]
    rw [← hψ_eq]
    have hfI : f ∈ I := hI ▸ Ideal.subset_span (Set.mem_singleton f)
    have hπf : π f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hfI
    change ι (π f) = 0
    rw [hπf, map_zero]
  have hA : ∀ x y : Fin 4, ψ (A_poly f x y) = (p x * g y) ^ 6 := by
    intro x y
    dsimp only [A_poly]
    rw [map_pow, map_mul]
    congr 1
    dsimp only [p, g]
    conv_lhs => rw [hψ_eq]
    rw [aeval_X]
  have hPhi : ∀ x y : Fin 4, ψ (Phi_poly f x y) = patchSyl f p (uVec g x y) (wVec g x y) := by
    intro x y
    rw [hψ_eq]
    exact map_Phi_poly f p x y
  have hdeg_pos : ∀ x : Fin 4, p x ≠ 0 := by
    intro x hx0
    have hπx : π (X x) = 0 := by
      have hinj : Function.Injective (algebraMap A F) := IsFractionRing.injective A F
      exact hinj (by simpa [p, ψ, ι] using hx0)
    have hxI : (X x : Forms K 4) ∈ Ideal.span {f} := by
      rw [← hI]
      exact Ideal.Quotient.eq_zero_iff_mem.mp hπx
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hxI
    have hq0 : q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hq
      exact MvPolynomial.X_ne_zero x hq
    have hf0 : f ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hq
      exact MvPolynomial.X_ne_zero x hq
    have hXhom : (X x : Forms K 4).IsHomogeneous 1 := isHomogeneous_X K x
    have hsup : ∃ μ ∈ (f * q).support, 3 ≤ μ.degree := by
      have hne : (f * q).support.Nonempty := MvPolynomial.support_nonempty.mpr (mul_ne_zero hf0 hq0)
      obtain ⟨μ, hμ⟩ := hne
      refine ⟨μ, hμ, ?_⟩
      have hcoeff : coeff μ (f * q) ≠ 0 := mem_support_iff.mp hμ
      rw [coeff_mul] at hcoeff
      obtain ⟨⟨m1, m2⟩, hmem, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hmem
      have hm1 : coeff m1 f ≠ 0 := left_ne_zero_of_mul hprod
      have hm1d : m1.degree = 3 := by
        rw [← weight_one_eq_degree]
        exact hf hm1
      rw [← hmem, map_add, hm1d]
      omega
    obtain ⟨μ, hμ, hge3⟩ := hsup
    rw [← hq] at hμ
    have hμ1 : μ.degree = 1 := by
      rw [← weight_one_eq_degree]
      exact hXhom (mem_support_iff.mp hμ)
    omega
  rw [hA d' b', hA d b, hPhi d b, hPhi d' b']
  exact gluing_in_field hf p hfp hdeg_pos d b d' b' hdb hdb'

/-! ### Section 6: Homogeneous component projection and dimension lower bound -/

private lemma homogeneousComponent_mul_of_isHomogeneous {K : Type} [Field K] {n k d : ℕ}
    {q p : Forms K n} (hp : p.IsHomogeneous k) (hkd : k ≤ d) :
    homogeneousComponent d (q * p) = homogeneousComponent (d - k) q * p := by
  ext μ
  rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
  split_ifs with hμ
  · refine Finset.sum_congr rfl fun xy hxy => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
    rw [coeff_homogeneousComponent]
    by_cases hp2 : coeff xy.2 p = 0
    · simp [hp2]
    · have hd2 : xy.2.degree = k := by
        rw [← weight_one_eq_degree]
        exact hp hp2
      have hd1 : xy.1.degree = d - k := by
        have hsum : xy.1.degree + xy.2.degree = d := by rw [← map_add, hxy, hμ]
        omega
      simp [hd1]
  · symm
    refine Finset.sum_eq_zero fun xy hxy => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
    rw [coeff_homogeneousComponent]
    by_cases hp2 : coeff xy.2 p = 0
    · simp [hp2]
    · have hd2 : xy.2.degree = k := by
        rw [← weight_one_eq_degree]
        exact hp hp2
      split_ifs with hd1
      · exfalso
        apply hμ
        rw [← hxy, map_add, hd1, hd2]
        omega
      · simp

private abbrev degSet (m : ℕ) : Set (Fin 4 →₀ ℕ) :=
  {μ : Fin 4 →₀ ℕ | μ.degree = m}

private lemma degSet_finite (m : ℕ) : Set.Finite (degSet m) := by
  refine (Set.Finite.subset ((Set.Finite.pi' fun _ : Fin 4 => Set.finite_le_nat m).preimage
    DFunLike.coe_injective.injOn) ?_)
  intro μ hμ i
  have h1 : μ i ≤ μ.degree := by
    rw [Finsupp.degree_apply]
    by_cases hi : i ∈ μ.support
    · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
    · rw [Finsupp.notMem_support_iff.mp hi]
      exact Nat.zero_le _
  exact h1.trans (le_of_eq hμ)

private lemma homogeneous_card_step (d : ℕ) (hd : 3 ≤ d)
    [Fintype (degSet (d - 3))] [Fintype (degSet d)] :
    Fintype.card (degSet (d - 3)) + (d + 1) ≤ Fintype.card (degSet d) := by
  let inj : degSet (d - 3) ⊕ Fin (d + 1) → degSet d := fun x =>
    match x with
    | Sum.inl μ =>
        ⟨μ.1 + Finsupp.single 0 3, by
          dsimp only [degSet]
          rw [Set.mem_ofPred_eq, map_add, Finsupp.degree_single, μ.2]
          omega⟩
    | Sum.inr j =>
        ⟨Finsupp.single 1 j.val + Finsupp.single 2 (d - j.val), by
          dsimp only [degSet]
          rw [Set.mem_ofPred_eq, map_add, Finsupp.degree_single, Finsupp.degree_single]
          omega⟩
  have hinj : Function.Injective inj := by
    intro x y hxy
    cases x with
    | inl μ =>
      cases y with
      | inl ν =>
        congr 1
        apply Subtype.ext
        have hval := congrArg Subtype.val hxy
        exact add_right_cancel hval
      | inr j =>
        exfalso
        have h0 := congrArg (fun z : degSet d => z.1 0) hxy
        simp [inj] at h0
    | inr j =>
      cases y with
      | inl ν =>
        exfalso
        have h0 := congrArg (fun z : degSet d => z.1 0) hxy
        simp [inj] at h0
      | inr k =>
        congr 1
        apply Fin.ext
        have h1 := congrArg (fun z : degSet d => z.1 1) hxy
        simpa [inj] using h1
  have hle := Fintype.card_le_of_injective inj hinj
  simpa [Fintype.card_sum, Fintype.card_fin] using hle

private lemma finrank_homogeneousSubmodule_ge (K : Type) [Field K] (d : ℕ) (hd : 3 ≤ d) :
    Module.finrank K (homogeneousSubmodule (Fin 4) K (d - 3)) + (d + 1) ≤
      Module.finrank K (homogeneousSubmodule (Fin 4) K d) := by
  have hcard : ∀ (m : ℕ) [Fintype (degSet m)],
      Module.finrank K (homogeneousSubmodule (Fin 4) K m) = Fintype.card (degSet m) := by
    intro m _
    have hsub : homogeneousSubmodule (Fin 4) K m = AddMonoidAlgebra.supported K K (degSet m) :=
      homogeneousSubmodule_eq_finsupp_supported (Fin 4) K m
    rw [hsub]
    rw [LinearEquiv.finrank_eq (AddMonoidAlgebra.supportedEquivFinsupp (R := K) (S := K) (degSet m))]
    exact Module.finrank_finsupp_self K
  let _ : Fintype (degSet d) := (degSet_finite d).fintype
  let _ : Fintype (degSet (d - 3)) := (degSet_finite (d - 3)).fintype
  rw [hcard d, hcard (d - 3)]
  exact homogeneous_card_step d hd

/-! ### Section 7: Smoothness helper and main theorem -/

private lemma grad_ne_zero_of_smooth_cubic {K : Type} [Field K]
    {I : Ideal (Forms K 4)} {f : Forms K 4}
    (hs : SmoothProjective I 2) (hI : I = Ideal.span {f})
    {x : Vec K 4} (hx : Cone I x) :
    ∃ i : Fin 4, eval x (pderiv i f) ≠ 0 := by
  by_contra hall
  push Not at hall
  have hfx : eval x f = 0 := hx.2 f (hI ▸ Ideal.subset_span (Set.mem_singleton f))
  have hnorm : ((fun g : Forms K 4 => fun i => eval x (pderiv i g)) '' (I : Set (Forms K 4))) ⊆
      ({0} : Set (Vec K 4)) := by
    rintro _ ⟨g, hg, rfl⟩
    rw [SetLike.mem_coe, hI, Ideal.mem_span_singleton] at hg
    obtain ⟨h, rfl⟩ := hg
    rw [Set.mem_singleton_iff]
    ext i
    simp [hfx, hall i]
  have hspan : Submodule.span K
      ((fun g : Forms K 4 => fun i => eval x (pderiv i g)) '' (I : Set (Forms K 4))) = ⊥ :=
    le_antisymm ((Submodule.span_mono hnorm).trans (by simp)) bot_le
  have hsm := hs.2.2.2.2 x hx
  dsimp only at hsm
  rw [hspan, finrank_bot, zero_add] at hsm
  omega

private lemma exists_distinct_patch_at' {K : Type} [Field K]
    {I : Ideal (Forms K 4)} {f : Forms K 4}
    (hs : SmoothProjective I 2) (hf : f.IsHomogeneous 3) (hI : I = Ideal.span {f})
    {p : Vec K 4} (hp : Cone I p) :
    ∃ d b : Fin 4, d ≠ b ∧ p d ≠ 0 ∧ eval p (pderiv b f) ≠ 0 := by
  have hp_coord : ∃ d : Fin 4, p d ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hp.1 (funext hall)
  obtain ⟨d, hpd⟩ := hp_coord
  obtain ⟨i0, hi0⟩ := grad_ne_zero_of_smooth_cubic hs hI hp
  by_cases hother : ∃ b : Fin 4, b ≠ d ∧ eval p (pderiv b f) ≠ 0
  · obtain ⟨b, hbd, hgb⟩ := hother
    exact ⟨d, b, hbd.symm, hpd, hgb⟩
  · push Not at hother
    exfalso
    have hfx : eval p f = 0 := hp.2 f (hI ▸ Ideal.subset_span (Set.mem_singleton f))
    have heuler : ∑ i : Fin 4, eval p (pderiv i f) * p i = 0 := by
      have h := aeval_euler (R := K) hf p
      change ∑ i : Fin 4, eval p (pderiv i f) * p i = (3 : K) * eval p f at h
      rw [h, hfx, mul_zero]
    have hsum : ∑ i : Fin 4, eval p (pderiv i f) * p i = eval p (pderiv d f) * p d := by
      rw [Finset.sum_eq_single d]
      · intro j _ hjd
        rw [hother j hjd, zero_mul]
      · intro hmem
        exact (hmem (Finset.mem_univ d)).elim
    rw [hsum] at heuler
    have hgd0 : eval p (pderiv d f) = 0 := (mul_eq_zero.mp heuler).resolve_right hpd
    by_cases hid : i0 = d
    · exact hi0 (hid ▸ hgd0)
    · exact hi0 (hother i0 hid)

private lemma smooth_cubic_contains_line (K : Type) [Field K] [IsAlgClosed K]
    (I : Ideal (Forms K 4)) (hs : SmoothProjective I 2)
    (hcube : ∃ f : Forms K 4, f.IsHomogeneous 3 ∧ I = Ideal.span {f}) :
    ContainsProjectiveLine I := by
  classical
  obtain ⟨f, hf, hI⟩ := hcube
  by_contra hno_line
  let pairs : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun q => q.1 ≠ q.2
  have hPhi_ne : ∀ (p : Vec K 4), Cone I p →
      ∀ (d b : Fin 4), d ≠ b → p d ≠ 0 → eval p (pderiv b f) ≠ 0 →
        eval p (Phi_poly f d b) ≠ 0 := by
    intro p hp d b hdb hpd hgb hPhi0
    have hfx : eval p f = 0 := hp.2 f (hI ▸ Ideal.subset_span (Set.mem_singleton f))
    let g : Vec K 4 := fun i => eval p (pderiv i f)
    have hPhi_eq : patchSyl f p (uVec g d b) (wVec g d b) = 0 := by
      have hm := map_Phi_poly (R := K) f p d b
      change eval p (Phi_poly f d b) = patchSyl f p (uVec g d b) (wVec g d b) at hm
      exact hm.symm.trans hPhi0
    obtain ⟨s, t, hst, hQ0, hC0⟩ := syl23_eq_zero_exists_root _ _ _ _ _ _ _ hPhi_eq
    let v : Vec K 4 := s • uVec g d b + t • wVec g d b
    have heuler : ∑ i : Fin 4, p i * g i = 0 := by
      have h := aeval_euler (R := K) hf p
      change ∑ i : Fin 4, g i * p i = (3 : K) * eval p f at h
      rw [hfx, mul_zero] at h
      simpa [mul_comm] using h
    let eb : Vec K 4 := Pi.single b (1 : K)
    obtain ⟨ε, hε, hdet⟩ := det_patch_basis d b hdb p g eb heuler
    have hgeb : ∑ i : Fin 4, g i * eb i = g b := by
      simp [eb, Pi.single_apply]
    rw [hgeb] at hdet
    have hdet_ne : (Matrix.of ![p, uVec g d b, wVec g d b, eb]).det ≠ 0 := by
      rw [hdet]
      have hεne : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hεne hpd) hgb) hgb
    have hpv_lin : ∀ c0 c1 : K, c0 • p + c1 • v = 0 → c0 = 0 ∧ c1 = 0 := by
      intro c0 c1 hcomb
      let rvec : Fin 4 → K := ![c0, c1 * s, c1 * t, 0]
      have hmul0 : (Matrix.of ![p, uVec g d b, wVec g d b, eb])ᵀ *ᵥ rvec = 0 := by
        ext i
        have hi := congrFun hcomb i
        simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
          Fin.sum_univ_four, rvec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Pi.zero_apply]
        linear_combination hi
      have hdetT : (Matrix.of ![p, uVec g d b, wVec g d b, eb])ᵀ.det ≠ 0 := by
        rwa [Matrix.det_transpose]
      have hr0 : rvec = 0 := by
        by_contra hrne
        exact hdetT (Matrix.exists_mulVec_eq_zero_iff.mp ⟨rvec, hrne, hmul0⟩)
      have hc0 : c0 = 0 := by simpa [rvec] using congrFun hr0 0
      have hc1s : c1 * s = 0 := by simpa [rvec] using congrFun hr0 1
      have hc1t : c1 * t = 0 := by simpa [rvec] using congrFun hr0 2
      have hc1 : c1 = 0 := by
        rcases hst with hs0 | ht0
        · exact (mul_eq_zero.mp hc1s).resolve_right hs0
        · exact (mul_eq_zero.mp hc1t).resolve_right ht0
      exact ⟨hc0, hc1⟩
    have hd1 : derivAt f p v = 0 := by
      change D1 f p (s • uVec g d b + t • wVec g d b) = 0
      rw [D1_add_right, D1_smul_right, D1_smul_right]
      have h1 : D1 f p (uVec g d b) = 0 := by simpa [D1, g] using dot_uVec g d b
      have h2 : D1 f p (wVec g d b) = 0 := by simpa [D1, g] using dot_wVec g d b
      rw [h1, h2, mul_zero, mul_zero, add_zero]
    have hd2 : derivAt f v p = 0 := by
      change D2 f p (s • uVec g d b + t • wVec g d b) = 0
      rw [D2_quad_expansion hf s t p (uVec g d b) (wVec g d b)]
      linear_combination hQ0
    have hfv : eval v f = 0 := by
      change evalA f (s • uVec g d b + t • wVec g d b) = 0
      rw [aeval_cubic_expansion hf s t (uVec g d b) (wVec g d b)]
      linear_combination hC0
    exact hno_line (line_implies_containsProjectiveLine hf hI hpv_lin hfx hd1 hd2 hfv)
  let gens : Set (Forms K 4) := insert f ((fun q : Fin 4 × Fin 4 => Phi_poly f q.1 q.2) '' (pairs : Set (Fin 4 × Fin 4)))
  let J : Ideal (Forms K 4) := Ideal.span gens
  have hzero : ∀ p : Vec K 4, p ∈ MvPolynomial.zeroLocus K J → p = 0 := by
    intro p hpJ
    by_contra hp0
    have hfp : eval p f = 0 := by
      have := hpJ f (Ideal.subset_span (Set.mem_insert f _))
      simpa [MvPolynomial.aeval_eq_eval] using this
    have hpCone : Cone I p := ⟨hp0, fun g hg => by
      rw [hI, Ideal.mem_span_singleton] at hg
      obtain ⟨q, rfl⟩ := hg
      simp [hfp]⟩
    obtain ⟨d, b, hdb, hpd, hgb⟩ := exists_distinct_patch_at' hs hf hI hpCone
    have hmem : Phi_poly f d b ∈ J := by
      refine Ideal.subset_span (Set.mem_insert_of_mem f ⟨(d, b), ?_, rfl⟩)
      simp [pairs, hdb]
    have hPhi0 : eval p (Phi_poly f d b) = 0 := by
      have := hpJ (Phi_poly f d b) hmem
      simpa [MvPolynomial.aeval_eq_eval] using this
    exact hPhi_ne p hpCone d b hdb hpd hgb hPhi0
  have hXi_rad : ∀ i : Fin 4, ∃ n : ℕ, (X i : Forms K 4) ^ n ∈ J := by
    intro i
    have hmem : (X i : Forms K 4) ∈ MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K J) := by
      intro p hpJ
      rw [hzero p hpJ]
      simp
    rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hmem
    exact hmem
  choose n_i hn_i using hXi_rad
  let N : ℕ := max 7 (Finset.univ.sup n_i)
  have hX_pow_mem : ∀ i : Fin 4, (X i : Forms K 4) ^ N ∈ J := by
    intro i
    have hle : n_i i ≤ N := le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right _ _)
    rw [← Nat.add_sub_of_le hle, pow_add]
    exact J.mul_mem_right _ (hn_i i)
  have h4N_ge27 : 27 ≤ 4 * N := by
    have : 7 ≤ N := le_max_left _ _
    omega
  have hmon_mem : ∀ (μ : Fin 4 →₀ ℕ), 4 * N ≤ μ.degree → monomial μ (1 : K) ∈ J := by
    intro μ hμ
    have hex : ∃ i : Fin 4, N ≤ μ i := by
      by_contra hall
      push Not at hall
      have hsum : μ.degree = ∑ i : Fin 4, μ i := by
        rw [Finsupp.degree_apply]
        exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
          (Finsupp.notMem_support_iff (f := μ)).mp hi
      rw [hsum, Fin.sum_univ_four] at hμ
      have h0 := hall 0; have h1 := hall 1; have h2 := hall 2; have h3 := hall 3
      omega
    obtain ⟨i, hi⟩ := hex
    have hfac : monomial μ (1 : K) = (X i : Forms K 4) ^ N * monomial (μ - Finsupp.single i N) (1 : K) := by
      have hXp : (X i : Forms K 4) ^ N = monomial (Finsupp.single i N) 1 := by
        rw [← C_mul_X_pow_eq_monomial, map_one, one_mul]
      have hμeq : μ = Finsupp.single i N + (μ - Finsupp.single i N) := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [Nat.add_sub_of_le hi]
        · simp [Ne.symm hji]
      rw [hXp, monomial_mul, one_mul, ← hμeq]
    rw [hfac]
    exact J.mul_mem_right _ (hX_pow_mem i)
  have hhom_mem : ∀ {d : ℕ} {h : Forms K 4}, 4 * N ≤ d → h.IsHomogeneous d → h ∈ J := by
    intro d h hd hh
    rw [h.as_sum]
    refine J.sum_mem fun μ hμ => ?_
    have hdeg : μ.degree = d := by
      rw [← weight_one_eq_degree]
      exact hh (mem_support_iff.mp hμ)
    have heq : monomial μ (coeff μ h) = C (coeff μ h) * monomial μ (1 : K) := by
      rw [C_mul_monomial, mul_one]
    rw [heq]
    exact J.mul_mem_left _ (hmon_mem μ (hdeg.symm ▸ hd))
  have hmem_span_decomp : ∀ g ∈ J, ∃ (qf : Forms K 4) (q : Fin 4 × Fin 4 → Forms K 4),
      g = qf * f + ∑ p ∈ pairs, q p * Phi_poly f p.1 p.2 := by
    intro g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | ⟨p, hp, rfl⟩
      · exact ⟨1, fun _ => 0, by simp⟩
      · refine ⟨0, fun r => if r = p then 1 else 0, ?_⟩
        simp only [zero_mul, zero_add]
        rw [Finset.sum_eq_single p]
        · simp
        · intro r _ hrp; simp [hrp]
        · intro hnot; exact (hnot hp).elim
    · exact ⟨0, fun _ => 0, by simp⟩
    · rintro x y _ _ ⟨qfx, qx, rfl⟩ ⟨qfy, qy, rfl⟩
      refine ⟨qfx + qfy, fun p => qx p + qy p, ?_⟩
      simp only [add_mul, Finset.sum_add_distrib]
      ring
    · rintro r x _ ⟨qf, q, rfl⟩
      refine ⟨r * qf, fun p => r * q p, ?_⟩
      simp only [smul_eq_mul, mul_add, mul_assoc, Finset.mul_sum]
  have hhom_decomp : ∀ {d : ℕ} {h : Forms K 4}, 4 * N ≤ d → h.IsHomogeneous d →
      ∃ (qf : Forms K 4) (r : Fin 4 × Fin 4 → Forms K 4),
        (∀ p ∈ pairs, (r p).IsHomogeneous (d - 27)) ∧
        h = qf * f + ∑ p ∈ pairs, r p * Phi_poly f p.1 p.2 := by
    intro d h hd hh
    obtain ⟨qf, q, hEq⟩ := hmem_span_decomp h (hhom_mem hd hh)
    have hhc := congrArg (homogeneousComponent d) hEq
    rw [homogeneousComponent_eq_self hh, map_add, map_sum,
      homogeneousComponent_mul_of_isHomogeneous hf (by omega)] at hhc
    have hsum_eq : ∑ p ∈ pairs, homogeneousComponent d (q p * Phi_poly f p.1 p.2) =
        ∑ p ∈ pairs, homogeneousComponent (d - 27) (q p) * Phi_poly f p.1 p.2 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      exact homogeneousComponent_mul_of_isHomogeneous (Phi_poly_isHomogeneous hf p.1 p.2) (by omega)
    rw [hsum_eq] at hhc
    exact ⟨homogeneousComponent (d - 3) qf, fun p => homogeneousComponent (d - 27) (q p),
      fun p _ => homogeneousComponent_isHomogeneous (d - 27) (q p), hhc⟩
  have : I.IsPrime := hs.1
  let A := Forms K 4 ⧸ I
  let F := FractionRing A
  let π : Forms K 4 →ₐ[K] A := Ideal.Quotient.mkₐ K I
  let ι : A →ₐ[K] F := IsScalarTower.toAlgHom K A F
  let ψ : Forms K 4 →ₐ[K] F := ι.comp π
  obtain ⟨x0, hx0⟩ := hs.2.2.1
  obtain ⟨d0, b0, hdb0, hx0d, hx0g⟩ := exists_distinct_patch_at' hs hf hI hx0
  have hA0_ne : ψ (A_poly f d0 b0) ≠ 0 := by
    intro h0
    have hinj : Function.Injective (algebraMap A F) := IsFractionRing.injective A F
    have hπ0 : π (A_poly f d0 b0) = 0 := hinj (by simpa [ψ, ι] using h0)
    have hmemI : A_poly f d0 b0 ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hπ0
    have hev0 : eval x0 (A_poly f d0 b0) = 0 := hx0.2 _ hmemI
    rw [A_poly, map_pow, map_mul, eval_X] at hev0
    exact mul_ne_zero hx0d hx0g (eq_zero_of_pow_eq_zero hev0)
  have hPhi0_ne : ψ (Phi_poly f d0 b0) ≠ 0 := by
    intro h0
    have hinj : Function.Injective (algebraMap A F) := IsFractionRing.injective A F
    have hπ0 : π (Phi_poly f d0 b0) = 0 := hinj (by simpa [ψ, ι] using h0)
    have hmemI : Phi_poly f d0 b0 ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hπ0
    exact hPhi_ne x0 hx0 d0 b0 hdb0 hx0d hx0g (hx0.2 _ hmemI)
  let θ : F := ψ (A_poly f d0 b0) / ψ (Phi_poly f d0 b0)
  have hθ_ne : θ ≠ 0 := div_ne_zero hA0_ne hPhi0_ne
  have hθ_mul : ∀ p ∈ pairs, ψ (Phi_poly f p.1 p.2) * θ = ψ (A_poly f p.1 p.2) := by
    intro p hp
    have hdb : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    have hglue : ψ (A_poly f d0 b0) * ψ (Phi_poly f p.1 p.2) =
        ψ (A_poly f p.1 p.2) * ψ (Phi_poly f d0 b0) :=
      gluing_in_fractionRing hf hI p.1 p.2 d0 b0 hdb hdb0
    dsimp only [θ]
    rw [mul_div_assoc', div_eq_iff hPhi0_ne, mul_comm]
    exact hglue
  let V : ℕ → Submodule K F := fun d =>
    (homogeneousSubmodule (Fin 4) K d).map ψ.toLinearMap
  have hstep : ∀ d : ℕ, 4 * N ≤ d → ∀ z ∈ V d, z * θ ∈ V (d - 9) := by
    intro d hd z hz
    rcases Submodule.mem_map.mp hz with ⟨h, hh, rfl⟩
    obtain ⟨qf, r, hr_hom, hEq⟩ := hhom_decomp hd hh
    have hψf : ψ f = 0 := by
      have hfI : f ∈ I := hI ▸ Ideal.subset_span (Set.mem_singleton f)
      have hπf : π f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hfI
      change ι (π f) = 0
      rw [hπf, map_zero]
    let h' : Forms K 4 := ∑ p ∈ pairs, r p * A_poly f p.1 p.2
    have hh'_hom : h'.IsHomogeneous (d - 9) := by
      refine IsHomogeneous.sum pairs _ _ fun p hp => ?_
      have hmul := (hr_hom p hp).mul (A_poly_isHomogeneous hf p.1 p.2)
      have hdeg : d - 27 + 18 = d - 9 := by omega
      rwa [hdeg] at hmul
    have hval : ψ h * θ = ψ h' := by
      rw [hEq, map_add, map_mul, hψf, mul_zero, zero_add, map_sum, Finset.sum_mul]
      dsimp only [h']
      rw [map_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [map_mul, map_mul, mul_assoc, hθ_mul p hp]
    refine Submodule.mem_map.mpr ⟨h', hh'_hom, hval.symm⟩
  have hiter : ∀ k : ℕ, ∀ z ∈ V (4 * N + 9 * k), z * θ ^ k ∈ V (4 * N) := by
    intro k
    induction k with
    | zero =>
      intro z hz
      simpa using hz
    | succ k ih =>
      intro z hz
      have h1 := hstep (4 * N + 9 * (k + 1)) (by omega) z hz
      have hdeg : 4 * N + 9 * (k + 1) - 9 = 4 * N + 9 * k := by omega
      rw [hdeg] at h1
      have h2 := ih (z * θ) h1
      have heq : z * θ ^ (k + 1) = z * θ * θ ^ k := by
        rw [pow_succ']
        ring
      rwa [heq]
  have hV_fin : ∀ d : ℕ, Module.Finite K (V d) := by
    intro d
    have : Module.Finite K (homogeneousSubmodule (Fin 4) K d) :=
      Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin 4) K d)
    exact Module.Finite.map (homogeneousSubmodule (Fin 4) K d) ψ.toLinearMap
  have hrank_le : ∀ k : ℕ, Module.finrank K (V (4 * N + 9 * k)) ≤ Module.finrank K (V (4 * N)) := by
    intro k
    have := hV_fin (4 * N + 9 * k)
    have := hV_fin (4 * N)
    let L : V (4 * N + 9 * k) →ₗ[K] V (4 * N) :=
      { toFun := fun z => ⟨z.1 * θ ^ k, hiter k z.1 z.2⟩
        map_add' := fun x y => by ext; simp [add_mul]
        map_smul' := fun c x => by ext; simp [Algebra.smul_def, mul_assoc] }
    have hLinj : Function.Injective L := by
      intro x y hxy
      apply Subtype.ext
      have hval : x.1 * θ ^ k = y.1 * θ ^ k := congrArg Subtype.val hxy
      exact mul_right_cancel₀ (pow_ne_zero k hθ_ne) hval
    exact LinearMap.finrank_le_finrank_of_injective hLinj
  have hrank_ge : ∀ d : ℕ, 3 ≤ d → d + 1 ≤ Module.finrank K (V d) := by
    intro d hd
    have : Module.Finite K (homogeneousSubmodule (Fin 4) K d) :=
      Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin 4) K d)
    have : Module.Finite K (homogeneousSubmodule (Fin 4) K (d - 3)) :=
      Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin 4) K (d - 3))
    let res : homogeneousSubmodule (Fin 4) K d →ₗ[K] F :=
      ψ.toLinearMap.comp (homogeneousSubmodule (Fin 4) K d).subtype
    have hrange : LinearMap.range res = V d := by
      ext z
      simp [res, V, Submodule.mem_map]
    let mulF : homogeneousSubmodule (Fin 4) K (d - 3) →ₗ[K] homogeneousSubmodule (Fin 4) K d :=
      { toFun := fun q => ⟨q.1 * f, by
          have := q.2.mul hf
          have hdeg : d - 3 + 3 = d := by omega
          rwa [hdeg] at this⟩
        map_add' := fun x y => by ext; simp [add_mul]
        map_smul' := fun c x => by ext; simp }
    have hker_le : LinearMap.ker res ≤ LinearMap.range mulF := by
      intro x hx
      have hψ0 : ψ x.1 = 0 := hx
      have hinj : Function.Injective (algebraMap A F) := IsFractionRing.injective A F
      have hπ0 : π x.1 = 0 := hinj (by simpa [ψ, ι] using hψ0)
      have hxI : x.1 ∈ Ideal.span {f} := by
        rw [← hI]
        exact Ideal.Quotient.eq_zero_iff_mem.mp hπ0
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hxI
      have hhc := congrArg (homogeneousComponent d) hq
      rw [homogeneousComponent_eq_self x.2, mul_comm f q,
        homogeneousComponent_mul_of_isHomogeneous hf hd] at hhc
      refine ⟨⟨homogeneousComponent (d - 3) q, homogeneousComponent_isHomogeneous (d - 3) q⟩, ?_⟩
      apply Subtype.ext
      exact hhc.symm
    have hker_rank : Module.finrank K (LinearMap.ker res) ≤
        Module.finrank K (homogeneousSubmodule (Fin 4) K (d - 3)) :=
      (Submodule.finrank_mono hker_le).trans (LinearMap.finrank_range_le mulF)
    have hsum := LinearMap.finrank_range_add_finrank_ker res
    rw [hrange] at hsum
    have hdiff := finrank_homogeneousSubmodule_ge K d hd
    omega
  let k : ℕ := Module.finrank K (V (4 * N))
  have h1 := hrank_ge (4 * N + 9 * k) (by omega)
  have h2 := hrank_le k
  omega

end OMA.P_mo_370303_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_370303_R1_H2_R1_H1_R1.H2 :=
  OMA.P_mo_370303_R1_H2_R1_H1_R1_H2.smooth_cubic_contains_line
