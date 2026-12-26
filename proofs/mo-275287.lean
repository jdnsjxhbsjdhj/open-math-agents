import OMAStatements.S_mo_275287

/-!
# Frobenius fixed points and exterior powers, for the cohomology of an abelian variety at `p`

Source: https://mathoverflow.net/questions/275287
Credit: @Kay0k1
-/

namespace Mo275287

open OMA.S_mo_275287 Module exteriorPower

section

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [CharP K p]

section

variable {W : Type} [AddCommGroup W] [Module K W]

lemma mem_fixed (F : W →ₛₗ[frobenius K p] W) (x : W) : x ∈ fixed F ↔ F x = x := Iff.rfl

lemma coe_smul_fixed (F : W →ₛₗ[frobenius K p] W) (c : ZMod p) (x : fixed F) :
    ((c • x : fixed F) : W) = (ZMod.castHom (dvd_refl p) K c) • (x : W) := by
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective c
  rw [Nat.cast_smul_eq_nsmul, AddSubgroup.coe_nsmul, map_natCast, Nat.cast_smul_eq_nsmul]

lemma exists_cast {x : K} (h : x ^ p = x) : ∃ c : ZMod p, ZMod.castHom (dvd_refl p) K c = x := by
  have h1 : x ∈ (⊥ : Subfield K) := (Subfield.mem_bot_iff_pow_eq_self K p).2 h
  rw [← ZMod.fieldRange_castHom_eq_bot p] at h1
  exact h1

/-- Fixed vectors independent over the prime field are independent over `K`. -/
lemma indep (F : W →ₛₗ[frobenius K p] W) {I : Type} (b : I → fixed F)
    (hb : LinearIndependent (ZMod p) b) : LinearIndependent K fun i => (b i : W) := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    intro g hg
    have hga : g a = 0 := by
      by_contra hne
      have h1 : ∑ i ∈ insert a s, (g i / g a) • (b i : W) = 0 := by
        have h2 := congrArg (fun x => (g a)⁻¹ • x) hg
        simp only [Finset.smul_sum, smul_zero, smul_smul] at h2
        rw [← h2]
        exact Finset.sum_congr rfl fun i _ => by rw [div_eq_inv_mul]
      have h2 : ∑ i ∈ insert a s, (g i / g a) ^ p • (b i : W) = 0 := by
        have h3 := congrArg F h1
        rw [map_sum, map_zero] at h3
        rw [← h3]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [LinearMap.map_smulₛₗ, frobenius_def, (mem_fixed F _).1 (b i).2]
      have h3 : ∑ i ∈ s, ((g i / g a) ^ p - g i / g a) • (b i : W) = 0 := by
        rw [Finset.sum_insert ha, div_self hne] at h1 h2
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [one_pow] at h2
        rw [eq_neg_of_add_eq_zero_right h1, eq_neg_of_add_eq_zero_right h2, sub_self]
      have h4 : ∀ i ∈ insert a s, ∃ c : ZMod p, ZMod.castHom (dvd_refl p) K c = g i / g a := by
        intro i hi
        apply exists_cast
        rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [div_self hne, one_pow]
        · exact sub_eq_zero.1 (ih _ h3 i hi)
      choose! c hc using h4
      have h5 : ∑ i ∈ insert a s, c i • b i = 0 := by
        apply Subtype.ext
        rw [AddSubgroup.coe_zero, ← h1, AddSubgroup.val_finsetSum]
        exact Finset.sum_congr rfl fun i hi => by rw [coe_smul_fixed, hc i hi]
      have h6 := linearIndependent_iff'.1 hb _ _ h5 a (Finset.mem_insert_self a s)
      have h7 := hc a (Finset.mem_insert_self a s)
      rw [h6, map_zero, div_self hne] at h7
      exact zero_ne_one h7
    rw [Finset.sum_insert ha, hga, zero_smul, zero_add] at hg
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hga
    · exact ih g hg i hi

end

section

variable [IsAlgClosed K]

open Polynomial in
/-- The coefficients of the fixed vector, as polynomials in the last of them. -/
noncomputable def poly (p : ℕ) (a : ℕ → K) : ℕ → K[X]
  | 0 => X ^ p * C (a 0)
  | n + 1 => poly p a n ^ p + X ^ p * C (a (n + 1))

open Polynomial in
omit [CharP K p] [IsAlgClosed K] in
lemma poly_dvd (a : ℕ → K) (n : ℕ) : (X ^ p : K[X]) ∣ poly p a n := by
  induction n with
  | zero => exact dvd_mul_right _ _
  | succ n ih => exact dvd_add (ih.trans (dvd_pow_self _ hp.out.ne_zero)) (dvd_mul_right _ _)

open Polynomial in
omit [CharP K p] [IsAlgClosed K] in
lemma poly_zero (a : ℕ → K) (n : ℕ) (h : poly p a n = 0) : ∀ i ≤ n, a i = 0 := by
  induction n with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    have h1 := congrArg (coeff · p) h
    simpa [poly, coeff_X_pow_mul'] using h1
  | succ n ih =>
    have h1 : a (n + 1) = 0 := by
      have h2 := congrArg (coeff · p) h
      have h3 : (poly p a n ^ p).coeff p = 0 := by
        obtain ⟨r, hr⟩ := poly_dvd (p := p) a n
        rw [hr, mul_pow, ← pow_mul, coeff_X_pow_mul', if_neg]
        have := hp.out.two_le
        nlinarith
      simpa [poly, coeff_X_pow_mul', h3] using h2
    have h4 : poly p a n = 0 := by
      rw [poly, h1, C_0, mul_zero, add_zero] at h
      exact eq_zero_of_pow_eq_zero h
    intro i hi
    rcases Nat.lt_or_ge n i with h5 | h5
    · obtain rfl : i = n + 1 := by omega
      exact h1
    · exact ih h4 i h5

open Polynomial in
omit [CharP K p] in
lemma exists_coeff (a : ℕ → K) (n : ℕ) (h : ∃ i ≤ n, a i ≠ 0) :
    ∃ x : ℕ → K, x 0 = x n ^ p * a 0 ∧ (∀ i, x (i + 1) = x i ^ p + x n ^ p * a (i + 1)) ∧ x n ≠ 0 := by
  obtain ⟨i, hi, hai⟩ := h
  have h0 : poly p a n ≠ 0 := fun h => hai (poly_zero a n h i hi)
  obtain ⟨r, hr⟩ := poly_dvd (p := p) a n
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact h0 (by rw [hr, mul_zero])
  have hp2 := hp.out.two_le
  have hd : 0 < (X ^ (p - 1) * r : K[X]).degree := by
    rw [degree_mul, degree_X_pow, degree_eq_natDegree hr0]
    norm_cast
    omega
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (X ^ (p - 1) * r - C 1) (by
    rw [degree_sub_C hd]
    exact hd.ne')
  have hy1 : y ^ (p - 1) * r.eval y = 1 := by
    have h1 : eval y (X ^ (p - 1) * r - C 1) = 0 := hy
    simpa [sub_eq_zero] using h1
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), zero_mul] at hy1
    exact zero_ne_one hy1
  have hyn : (poly p a n).eval y = y := by
    have h1 : y ^ p = y * y ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hr, eval_mul, eval_pow, eval_X, h1, mul_assoc, hy1, mul_one]
  refine ⟨fun i => (poly p a i).eval y, ?_, fun i => ?_, ?_⟩
  · simp only [hyn]
    simp [poly]
    ring
  · simp only [hyn]
    simp [poly]
    ring
  · simp only [hyn]
    exact hy0

variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (F : V →ₛₗ[frobenius K p] V)

/-- A vector which never enters `W` yields a vector outside of `W` which is fixed modulo `W`. -/
lemma exists_fixed_mod (W : Submodule K V) (v : V) (hv : ∀ n, F^[n] v ∉ W) :
    ∃ u, u ∉ W ∧ F u - u ∈ W := by
  classical
  let S : ℕ → Submodule K V := fun m =>
    W ⊔ Submodule.span K ((fun i => F^[i] v) '' (Finset.range m : Set ℕ))
  have hS : Monotone S := fun a b hab => sup_le_sup_left (Submodule.span_mono
    (Set.image_mono (by exact_mod_cast Finset.range_mono hab))) _
  have hex : ∃ m, F^[m] v ∈ S m := by
    obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr
      (inferInstance : IsNoetherian K V) ⟨S, hS⟩
    refine ⟨n, ?_⟩
    have h1 : S n = S (n + 1) := hn (n + 1) (Nat.le_succ n)
    rw [h1]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨n, by simp, rfl⟩)
  have hm := Nat.find_spec hex
  have hmin : ∀ k < Nat.find hex, F^[k] v ∉ S k := fun k hk => Nat.find_min hex hk
  generalize Nat.find hex = m at hm hmin
  rcases m with _ | n
  · exact absurd (by simpa [S] using hm) (hv 0)
  obtain ⟨w, hw, z, hz, hwz⟩ := Submodule.mem_sup.1 hm
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' K).1 hz
  have ha : ∃ i ≤ n, a i ≠ 0 := by
    by_contra h
    push Not at h
    apply hv (n + 1)
    rw [← hwz, Finset.sum_eq_zero, add_zero]
    · exact hw
    · intro i hi
      rw [h i (by simpa [Nat.lt_succ_iff] using hi), zero_smul]
  obtain ⟨x, hx0, hx1, hxn⟩ := exists_coeff (p := p) a n ha
  refine ⟨∑ i ∈ Finset.range (n + 1), x i • F^[i] v, fun hu => ?_, ?_⟩
  · apply hmin n (Nat.lt_succ_self n)
    rw [Finset.sum_range_succ] at hu
    have h1 : ∑ i ∈ Finset.range n, x i • F^[i] v ∈ S n :=
      Submodule.mem_sup_right (Submodule.sum_mem _ fun i hi =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by simpa using hi, rfl⟩))
    have h2 : x n • F^[n] v ∈ S n := by
      have h3 := (S n).sub_mem (Submodule.mem_sup_left hu) h1
      rwa [add_sub_cancel_left] at h3
    exact (Submodule.smul_mem_iff _ hxn).1 h2
  · have h1 : F (∑ i ∈ Finset.range (n + 1), x i • F^[i] v) =
        ∑ i ∈ Finset.range (n + 1), x i ^ p • F^[i + 1] v := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.map_smulₛₗ, frobenius_def, Function.iterate_succ_apply']
    have h2 : F (∑ i ∈ Finset.range (n + 1), x i • F^[i] v) -
        ∑ i ∈ Finset.range (n + 1), x i • F^[i] v = x n ^ p • w := by
      rw [h1, Finset.sum_range_succ, ← hwz, Finset.sum_range_succ' (fun i => a i • F^[i] v),
        Finset.sum_range_succ' (fun i => x i • F^[i] v), hx0]
      simp only [hx1, add_smul, Finset.sum_add_distrib, smul_add, Finset.smul_sum, smul_smul]
      abel
    rw [h2]
    exact W.smul_mem _ hw

/-- The span of the fixed vectors. -/
def spanFixed : Submodule K V := Submodule.span K (fixed F : Set V)

omit [FiniteDimensional K V] in
lemma solve (w : V) (hw : w ∈ spanFixed F) : ∀ c : K, ∃ t ∈ spanFixed F, F t - t = c • w := by
  induction hw using Submodule.span_induction with
  | mem e he =>
    intro c
    have hp2 := hp.out.two_le
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root
      (Polynomial.X ^ p - Polynomial.X - Polynomial.C c : Polynomial K) (by
        have h1 : (Polynomial.X ^ p - Polynomial.X : Polynomial K).degree = p := by
          rw [Polynomial.degree_sub_eq_left_of_degree_lt] <;>
            simp only [Polynomial.degree_X_pow, Polynomial.degree_X]
          exact_mod_cast hp2
        rw [Polynomial.degree_sub_C, h1]
        · exact_mod_cast hp.out.ne_zero
        · rw [h1]
          exact_mod_cast hp.out.pos)
    have hx1 : x ^ p - x = c := by simpa [sub_eq_zero] using hx
    refine ⟨x • e, Submodule.smul_mem _ _ (Submodule.subset_span he), ?_⟩
    rw [LinearMap.map_smulₛₗ, frobenius_def, (mem_fixed F e).1 he, ← sub_smul, hx1]
  | zero => exact fun c => ⟨0, Submodule.zero_mem _, by simp⟩
  | add a b _ _ iha ihb =>
    intro c
    obtain ⟨s, hs, h1⟩ := iha c
    obtain ⟨t, ht, h2⟩ := ihb c
    refine ⟨s + t, Submodule.add_mem _ hs ht, ?_⟩
    rw [map_add, smul_add, ← h1, ← h2]
    abel
  | smul d a _ ih =>
    intro c
    obtain ⟨s, hs, h1⟩ := ih (c * d)
    exact ⟨s, hs, by rw [h1, smul_smul]⟩

omit [IsAlgClosed K] [FiniteDimensional K V] in
lemma span_stable (w : V) (hw : w ∈ spanFixed F) : F w ∈ spanFixed F := by
  induction hw using Submodule.span_induction with
  | mem e he =>
    rw [(mem_fixed F e).1 he]
    exact Submodule.subset_span he
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ iha ihb => rw [map_add]; exact Submodule.add_mem _ iha ihb
  | smul d a _ ih => rw [LinearMap.map_smulₛₗ]; exact Submodule.smul_mem _ _ ih

lemma eventually_span (v : V) : ∃ n, F^[n] v ∈ spanFixed F := by
  by_contra h
  push Not at h
  obtain ⟨u, hu, hu1⟩ := exists_fixed_mod F (spanFixed F) v h
  obtain ⟨t, ht, ht1⟩ := solve F _ hu1 (-1)
  apply hu
  have h1 : u + t ∈ spanFixed F := by
    apply Submodule.subset_span
    change F (u + t) = u + t
    rw [neg_one_smul] at ht1
    rw [map_add, ← sub_eq_zero]
    have h2 : F u + F t - (u + t) = (F u - u) + (F t - t) := by abel
    rw [h2, ht1, add_neg_cancel]
  have h2 := Submodule.sub_mem _ h1 ht
  rwa [add_sub_cancel_right] at h2

omit [IsAlgClosed K] [FiniteDimensional K V] in
lemma iterate_span {v : V} {n : ℕ} (h : F^[n] v ∈ spanFixed F) (k : ℕ) :
    F^[k + n] v ∈ spanFixed F := by
  induction k with
  | zero => rwa [zero_add]
  | succ k ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply']
    exact span_stable F _ ih

lemma eventually_span_fin (r : ℕ) (v : Fin r → V) : ∃ n, ∀ i, F^[n] (v i) ∈ spanFixed F := by
  choose n hn using fun i => eventually_span F (v i)
  refine ⟨∑ i, n i, fun i => ?_⟩
  have h : n i ≤ ∑ i, n i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [← Nat.sub_add_cancel h]
  exact iterate_span F (hn i) _

end

section

variable {V : Type} [AddCommGroup V] [Module K V] (F : V →ₛₗ[frobenius K p] V)

/-- The space `W` with scalars acting through Frobenius. -/
def Twist (_ : ℕ) (_ : Type) (W : Type) : Type := W

instance (p : ℕ) (K W : Type) [h : AddCommGroup W] : AddCommGroup (Twist p K W) := h

noncomputable instance (W : Type) [AddCommGroup W] [h : Module K W] : Module K (Twist p K W) :=
  Module.compHom W (frobenius K p)

/-- The alternating map `v ↦ F v₁ ∧ … ∧ F vᵣ`. -/
noncomputable def altPow (r : ℕ) : V [⋀^Fin r]→ₗ[K] Twist p K (⋀[K]^r V) where
  toFun v := (ιMulti K r fun i => F (v i) : ⋀[K]^r V)
  map_update_add' := by
    intro inst v i x y
    have h : ∀ z, (fun j => F (Function.update v i z j)) = Function.update (fun j => F (v j)) i (F z) :=
      fun z => funext fun j => Function.apply_update (fun _ => F) v i z j
    simp only [h, map_add]
    exact (ιMulti K r).map_update_add _ i (F x) (F y)
  map_update_smul' := by
    intro inst v i c x
    have h : ∀ z, (fun j => F (Function.update v i z j)) = Function.update (fun j => F (v j)) i (F z) :=
      fun z => funext fun j => Function.apply_update (fun _ => F) v i z j
    simp only [h, LinearMap.map_smulₛₗ]
    exact (ιMulti K r).map_update_smul _ i (frobenius K p c) (F x)
  map_eq_zero_of_eq' v i j h hij :=
    (ιMulti K r).map_eq_zero_of_eq (fun i => F (v i)) (congrArg F h) hij

/-- The semilinear map on the exterior power. -/
noncomputable def pow (r : ℕ) : ⋀[K]^r V →ₛₗ[frobenius K p] ⋀[K]^r V where
  toFun := alternatingMapLinearEquiv (altPow F r)
  map_add' := map_add (alternatingMapLinearEquiv (altPow F r))
  map_smul' := map_smul (alternatingMapLinearEquiv (altPow F r))

lemma pow_ιMulti (r : ℕ) (v : Fin r → V) :
    pow F r (ιMulti K r v) = ιMulti K r fun i => F (v i) :=
  alternatingMapLinearEquiv_apply_ιMulti (altPow F r) v

lemma pow_unique (r : ℕ) (Φ : ⋀[K]^r V →ₛₗ[frobenius K p] ⋀[K]^r V)
    (h : ∀ v : Fin r → V, Φ (ιMulti K r v) = ιMulti K r fun i => F (v i)) : Φ = pow F r := by
  ext1 x
  have hx : x ∈ Submodule.span K (Set.range (ιMulti K r (M := V))) := by
    rw [ιMulti_span]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, rfl⟩ := hy
    rw [h, pow_ιMulti]
  | zero => rw [map_zero, map_zero]
  | add a b _ _ iha ihb => rw [map_add, map_add, iha, ihb]
  | smul c a _ ih => rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, ih]

lemma pow_iterate (r n : ℕ) (v : Fin r → V) :
    (pow F r)^[n] (ιMulti K r v) = ιMulti K r fun i => F^[n] (v i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_ιMulti]
    simp only [Function.iterate_succ_apply']

lemma iterate_smul {W : Type} [AddCommGroup W] [Module K W] (G : W →ₛₗ[frobenius K p] W) (n : ℕ)
    (Z : Submodule K W) (c : K) (x : W) (h : G^[n] x ∈ Z) : G^[n] (c • x) ∈ Z := by
  have h1 : ∀ n, ∃ d : K, G^[n] (c • x) = d • G^[n] x := by
    intro n
    induction n with
    | zero => exact ⟨c, rfl⟩
    | succ n ih =>
      obtain ⟨d, hd⟩ := ih
      exact ⟨frobenius K p d, by
        rw [Function.iterate_succ_apply', hd, LinearMap.map_smulₛₗ, Function.iterate_succ_apply']⟩
  obtain ⟨d, hd⟩ := h1 n
  rw [hd]
  exact Z.smul_mem _ h

variable [IsAlgClosed K] [FiniteDimensional K V]

/-- After enough steps every element of the exterior power comes from fixed vectors. -/
lemma eventually_pow (r : ℕ) (Z : Submodule K (⋀[K]^r V)) (hZ : ∀ z ∈ Z, pow F r z ∈ Z)
    (hZ1 : ∀ v : Fin r → V, (∀ i, v i ∈ spanFixed F) → ιMulti K r v ∈ Z) (x : ⋀[K]^r V) :
    ∃ n, (pow F r)^[n] x ∈ Z := by
  have hk : ∀ (k n : ℕ) (y : ⋀[K]^r V), (pow F r)^[n] y ∈ Z → (pow F r)^[k + n] y ∈ Z := by
    intro k n y h
    induction k with
    | zero => rwa [zero_add]
    | succ k ih =>
      rw [Nat.succ_add, Function.iterate_succ_apply']
      exact hZ _ ih
  have hadd : ∀ (n : ℕ) (a b : ⋀[K]^r V),
      (pow F r)^[n] (a + b) = (pow F r)^[n] a + (pow F r)^[n] b := by
    intro n a b
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]
  have hx : x ∈ Submodule.span K (Set.range (ιMulti K r (M := V))) := by
    rw [ιMulti_span]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, rfl⟩ := hy
    obtain ⟨n, hn⟩ := eventually_span_fin F r v
    exact ⟨n, by rw [pow_iterate]; exact hZ1 _ hn⟩
  | zero => exact ⟨0, Z.zero_mem⟩
  | add a b _ _ iha ihb =>
    obtain ⟨m, hm⟩ := iha
    obtain ⟨n, hn⟩ := ihb
    refine ⟨m + n, ?_⟩
    rw [hadd]
    exact Z.add_mem (by rw [add_comm]; exact hk n m a hm) (hk m n b hn)
  | smul c a _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n, iterate_smul _ n Z c a hn⟩

/-- The natural map on exterior powers of the fixed points, as an alternating map. -/
noncomputable def altFixed (r : ℕ) : fixed F [⋀^Fin r]→ₗ[ZMod p] fixed (pow F r) where
  toFun v := ⟨ιMulti K r fun i => (v i : V), by
    rw [mem_fixed, pow_ιMulti]
    exact congrArg _ (funext fun i => (v i).2)⟩
  map_update_add' := by
    intro inst v i x y
    have h : ∀ z : fixed F, (fun j => ((Function.update v i z j : fixed F) : V)) =
        Function.update (fun j => (v j : V)) i (z : V) :=
      fun z => funext fun j => Function.apply_update (fun _ (w : fixed F) => (w : V)) v i z j
    apply Subtype.ext
    simp only [h, AddSubgroup.coe_add]
    exact (ιMulti K r).map_update_add _ i (x : V) (y : V)
  map_update_smul' := by
    intro inst v i c x
    have h : ∀ z : fixed F, (fun j => ((Function.update v i z j : fixed F) : V)) =
        Function.update (fun j => (v j : V)) i (z : V) :=
      fun z => funext fun j => Function.apply_update (fun _ (w : fixed F) => (w : V)) v i z j
    apply Subtype.ext
    simp only [h, coe_smul_fixed]
    exact (ιMulti K r).map_update_smul _ i _ (x : V)
  map_eq_zero_of_eq' v i j h hij := Subtype.ext
    ((ιMulti K r).map_eq_zero_of_eq (fun i => (v i : V)) (congrArg Subtype.val h) hij)

omit [IsAlgClosed K] in
lemma finite_fixed : Module.Finite (ZMod p) (fixed F) ∧ finrank (ZMod p) (fixed F) ≤ finrank K V := by
  let b := Module.Free.chooseBasis (ZMod p) (fixed F)
  have h1 := indep F b b.linearIndependent
  have : Finite (Module.Free.ChooseBasisIndex (ZMod p) (fixed F)) := h1.finite_of_isNoetherian
  have := Fintype.ofFinite (Module.Free.ChooseBasisIndex (ZMod p) (fixed F))
  refine ⟨Module.Finite.of_basis b, ?_⟩
  rw [finrank_eq_card_basis b]
  exact h1.fintype_card_le_finrank

lemma exists_equiv (r : ℕ) : ∃ e : ⋀[ZMod p]^r (fixed F) ≃ₗ[ZMod p] fixed (pow F r),
    ∀ v : Fin r → fixed F, (e (ιMulti (ZMod p) r v) : ⋀[K]^r V) = ιMulti K r fun i => (v i : V) := by
  have := (finite_fixed F).1
  let b := Module.finBasis (ZMod p) (fixed F)
  let b' : Fin (finrank (ZMod p) (fixed F)) → V := fun i => (b i : V)
  have hb' : LinearIndependent K b' := indep F b b.linearIndependent
  let ψ : ⋀[ZMod p]^r (fixed F) →ₗ[ZMod p] fixed (pow F r) := alternatingMapLinearEquiv (altFixed F r)
  have hψ : ∀ v : Fin r → fixed F,
      (ψ (ιMulti (ZMod p) r v) : ⋀[K]^r V) = ιMulti K r fun i => (v i : V) := fun v =>
    congrArg Subtype.val (alternatingMapLinearEquiv_apply_ιMulti (altFixed F r) v)
  let E : Set.powersetCard (Fin (finrank (ZMod p) (fixed F))) r → fixed (pow F r) :=
    fun s => ψ (ιMulti_family (ZMod p) r b s)
  have hE : ∀ s, (E s : ⋀[K]^r V) = ιMulti_family K r b' s := fun s => hψ _
  have hind : LinearIndependent K fun s => (E s : ⋀[K]^r V) := by
    have h1 := ιMulti_family_linearIndependent_field (n := r) hb'
    have h2 : (fun s => (E s : ⋀[K]^r V)) = ιMulti_family K r b' := funext hE
    rw [h2]
    exact h1
  have hspan : spanFixed F ≤ Submodule.span K (Set.range b') := by
    refine Submodule.span_le.2 fun x hx => ?_
    have h1 : (⟨x, hx⟩ : fixed F) = ∑ i, b.repr ⟨x, hx⟩ i • b i := (b.sum_repr _).symm
    have h2 := congrArg Subtype.val h1
    rw [AddSubgroup.val_finsetSum] at h2
    change x = _ at h2
    rw [h2]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [coe_smul_fixed]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let Z : Submodule K (⋀[K]^r V) := Submodule.span K (Set.range (ιMulti_family K r b'))
  have hZ1 : ∀ v : Fin r → V, (∀ i, v i ∈ spanFixed F) → ιMulti K r v ∈ Z := by
    intro v hv
    change _ ∈ Submodule.span K (Set.range (ιMulti_family K r b'))
    rw [← ιMulti_family_span]
    refine ⟨ιMulti K r fun i => ⟨v i, hspan (hv i)⟩, ?_⟩
    rw [map_apply_ιMulti]
    rfl
  have hZ : ∀ z ∈ Z, pow F r z ∈ Z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨s, rfl⟩ := hy
      have h1 := (mem_fixed _ _).1 (E s).2
      rw [hE] at h1
      rw [h1]
      exact Submodule.subset_span ⟨s, rfl⟩
    | zero => rw [map_zero]; exact Z.zero_mem
    | add a b _ _ iha ihb => rw [map_add]; exact Z.add_mem iha ihb
    | smul c a _ ih => rw [LinearMap.map_smulₛₗ]; exact Z.smul_mem _ ih
  have hli : LinearIndependent (ZMod p) E := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have h1 := congrArg Subtype.val hg
    rw [AddSubgroup.val_finsetSum] at h1
    simp only [coe_smul_fixed] at h1
    have h2 := linearIndependent_iff'.1 hind s _ h1 i hi
    exact (map_eq_zero _).1 h2
  have hsp : ⊤ ≤ Submodule.span (ZMod p) (Set.range E) := by
    rintro ⟨x, hx⟩ -
    have hx1 : pow F r x = x := hx
    obtain ⟨n, hn⟩ := eventually_pow F r Z hZ hZ1 x
    rw [Function.iterate_fixed hx1] at hn
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hn
    simp only [← hE] at hc
    have h1 : ∑ s, (c s ^ p - c s) • (E s : ⋀[K]^r V) = 0 := by
      rw [Finset.sum_congr rfl fun s _ => sub_smul (c s ^ p) (c s) (E s : ⋀[K]^r V),
        Finset.sum_sub_distrib, hc, sub_eq_zero]
      conv_rhs => rw [← hx1, ← hc, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [LinearMap.map_smulₛₗ, frobenius_def, (mem_fixed _ _).1 (E s).2]
    have h2 : ∀ s, ∃ d : ZMod p, ZMod.castHom (dvd_refl p) K d = c s := fun s =>
      exists_cast (sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hind _ h1 s))
    choose d hd using h2
    have h3 : (⟨x, hx⟩ : fixed (pow F r)) = ∑ s, d s • E s := by
      apply Subtype.ext
      rw [AddSubgroup.val_finsetSum]
      simp only [coe_smul_fixed, hd]
      exact hc.symm
    rw [h3]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  let B := Basis.mk hli hsp
  let e := (b.exteriorPower r).equiv B (Equiv.refl _)
  have he : e.toLinearMap = ψ := by
    refine (b.exteriorPower r).ext fun s => ?_
    have h1 : e (b.exteriorPower r s) = B s := by
      change ((b.exteriorPower r).equiv B (Equiv.refl _)) _ = _
      rw [Basis.equiv_apply]
      rfl
    rw [LinearEquiv.coe_coe, h1, Basis.mk_apply, coe_basis]
  refine ⟨e, fun v => ?_⟩
  rw [← hψ, ← he]
  rfl

end

end

end Mo275287

open OMA.S_mo_275287 Mo275287 in
theorem OMA.solution : type_of% @OMA.S_mo_275287.main := by
  intro p _ K _ _ _ V _ _ _ F
  exact ⟨(finite_fixed F).2, fun r => ⟨pow F r, pow_ιMulti F r, pow_unique F r, exists_equiv F r⟩⟩
