import OMAStatements.S_mo_241981

/-!
Passing from the associated graded ring to the filtered ring, and change of orientation.
-/

namespace OMA.S_mo_241981

open Polynomial

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]

lemma smul_mem' (I : Ideal R) (c : k) {y : R} (hy : y ∈ I) : c • y ∈ I := by
  rw [Algebra.smul_def]; exact I.mul_mem_left _ hy

lemma pow_mem_F (F : ℕ → Ideal R) (h0 : F 0 = ⊤) (hm : ∀ i j, F i * F j ≤ F (i + j)) (g : R)
    (hg : g ∈ F 1) (i : ℕ) : g ^ i ∈ F i := by
  induction i with
  | zero => rw [h0]; trivial
  | succ i ih => rw [pow_succ]; exact hm i 1 (Ideal.mul_mem_mul ih hg)

lemma surj (n : ℕ) (F : ℕ → Ideal R) (h0 : F 0 = ⊤) (hb : F (n + 1) = ⊥) (g : R)
    (hg : SymbolGenerator (k := k) F n g) : Function.Surjective (aeval (R := k) g) := by
  have key : ∀ j ≤ n + 1, ∀ y ∈ F (n + 1 - j), ∃ p : k[X], aeval g p = y := by
    intro j
    induction j with
    | zero =>
      intro _ y hy
      rw [Nat.sub_zero, hb, Ideal.mem_bot] at hy
      exact ⟨0, by simp [hy]⟩
    | succ j ih =>
      intro hj y hy
      obtain ⟨c, hc⟩ := (hg.2 (n + 1 - (j + 1)) (by omega)).1 y hy
      rw [show n + 1 - (j + 1) + 1 = n + 1 - j by omega] at hc
      obtain ⟨p, hp⟩ := ih (by omega) _ hc
      refine ⟨p + C c * X ^ (n + 1 - (j + 1)), ?_⟩
      simp [hp, Algebra.smul_def]
  intro y
  exact key (n + 1) le_rfl y (by rw [Nat.sub_self, h0]; trivial)

lemma ker_eq (n : ℕ) (F : ℕ → Ideal R) (h0 : F 0 = ⊤) (hm : ∀ i j, F i * F j ≤ F (i + j))
    (hb : F (n + 1) = ⊥) (g : R) (hg : SymbolGenerator (k := k) F n g) :
    RingHom.ker (aeval (R := k) g) = Ideal.span {(X : k[X]) ^ (n + 1)} := by
  apply le_antisymm
  · intro p hp
    rw [RingHom.mem_ker] at hp
    rw [Ideal.mem_span_singleton]
    have key : ∀ i ≤ n + 1, (X : k[X]) ^ i ∣ p := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        obtain ⟨q, rfl⟩ := ih (by omega)
        have hq : q = X * q.divX + C (q.coeff 0) := (X_mul_divX_add q).symm
        have h1 : (q.coeff 0) • g ^ i = - (g ^ i * g * aeval g q.divX) := by
          have h2 := hp
          rw [hq] at h2
          simp only [map_mul, map_pow, map_add, aeval_X, aeval_C] at h2
          rw [Algebra.smul_def]
          linear_combination h2
        have h3 : q.coeff 0 = 0 := by
          apply (hg.2 i (by omega)).2
          rw [h1]
          refine neg_mem (Ideal.mul_mem_right _ _ ?_)
          rw [← pow_succ]
          exact pow_mem_F F h0 hm g hg.1 (i + 1)
        rw [h3, C_0, add_zero] at hq
        rw [hq]
        exact Dvd.intro q.divX (by ring)
    exact key (n + 1) le_rfl
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    have h := pow_mem_F F h0 hm g hg.1 (n + 1)
    rw [hb, Ideal.mem_bot] at h
    simpa using h

lemma pow_sub (F : ℕ → Ideal R) (h0 : F 0 = ⊤) (hm : ∀ i j, F i * F j ≤ F (i + j)) (g x : R)
    (hg : g ∈ F 1) (hx : x ∈ F 1) (u : k) (h : x - u • g ∈ F 2) (i : ℕ) :
    x ^ i - u ^ i • g ^ i ∈ F (i + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e : x ^ (i + 1) - u ^ (i + 1) • g ^ (i + 1) =
        x ^ i * (x - u • g) + (x ^ i - u ^ i • g ^ i) * (u • g) := by
      simp only [Algebra.smul_def, map_pow]; ring
    rw [e]
    refine add_mem (hm i 2 (Ideal.mul_mem_mul (pow_mem_F F h0 hm x hx i) h)) ?_
    exact hm (i + 1) 1 (Ideal.mul_mem_mul ih (smul_mem' _ _ hg))

lemma change (n : ℕ) (F : ℕ → Ideal R) (h0 : F 0 = ⊤) (hd : ∀ i, F (i + 1) ≤ F i)
    (hm : ∀ i j, F i * F j ≤ F (i + j)) (g x : R) (hg : SymbolGenerator (k := k) F n g)
    (u : kˣ) (h : x - (u : k) • g ∈ F 2) : SymbolGenerator (k := k) F n x := by
  have hx : x ∈ F 1 := by
    have := add_mem (hd 1 h) (smul_mem' (F 1) (u : k) hg.1)
    simpa using this
  have hp := pow_sub F h0 hm g x hg.1 hx (u : k) h
  refine ⟨hx, fun i hi => ⟨fun y hy => ?_, fun c hc => ?_⟩⟩
  · obtain ⟨c, hc⟩ := (hg.2 i hi).1 y hy
    refine ⟨c * ((u⁻¹ : kˣ) : k) ^ i, ?_⟩
    have e : y - (c * ((u⁻¹ : kˣ) : k) ^ i) • x ^ i =
        (y - c • g ^ i) - (c * ((u⁻¹ : kˣ) : k) ^ i) • (x ^ i - (u : k) ^ i • g ^ i) := by
      rw [smul_sub, smul_smul, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
      ring
    rw [e]
    exact sub_mem hc (smul_mem' _ _ (hp i))
  · have h1 : (c * (u : k) ^ i) • g ^ i ∈ F (i + 1) := by
      have e : (c * (u : k) ^ i) • g ^ i = c • x ^ i - c • (x ^ i - (u : k) ^ i • g ^ i) := by
        rw [smul_sub, smul_smul]; ring
      rw [e]
      exact sub_mem hc (smul_mem' _ _ (hp i))
    have h2 := (hg.2 i hi).2 _ h1
    exact ((u ^ i).mul_left_eq_zero).1 (by simpa using h2)

lemma unit_of (n : ℕ) (hn : 1 ≤ n) (F : ℕ → Ideal R) (g x : R)
    (hg : SymbolGenerator (k := k) F n g) (hx : SymbolGenerator (k := k) F n x) :
    ∃ u : kˣ, x - (u : k) • g ∈ F 2 := by
  obtain ⟨c, hc⟩ := (hg.2 1 hn).1 x hx.1
  obtain ⟨d, hd⟩ := (hx.2 1 hn).1 g hg.1
  rw [pow_one] at hc hd
  have h1 : (1 - d * c) • g ^ 1 ∈ F (1 + 1) := by
    have e : (1 - d * c) • g ^ 1 = (g - d • x) + d • (x - c • g) := by
      rw [pow_one, sub_smul, one_smul, smul_sub, smul_smul]; ring
    rw [e]
    exact add_mem hd (smul_mem' _ _ hc)
  have h2 := (hg.2 1 hn).2 _ h1
  have h3 : c * d = 1 := by linear_combination -h2
  exact ⟨⟨c, d, h3, by rw [mul_comm]; exact h3⟩, hc⟩

end OMA.S_mo_241981

open OMA.S_mo_241981 in
theorem OMA.solution : type_of% @OMA.S_mo_241981.main := by
  constructor
  · intro k R _ _ _ n F h0 hd hm hb g hg
    refine ⟨?_, fun hn x => ⟨fun hx => unit_of n hn F g x hg hx,
      fun ⟨u, hu⟩ => change n F h0 hd hm g x hg u hu⟩⟩
    have hs := surj n F h0 hb g hg
    have hk := ker_eq n F h0 hm hb g hg
    refine ⟨(Ideal.quotientEquivAlgOfEq k hk.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective hs), ?_⟩
    simp
  · intro v x
    have hv : MvPolynomial.IsWeightedHomogeneous (![-2, 2] : Fin 2 → ℤ) v (-2) := by
      simpa using MvPolynomial.isWeightedHomogeneous_X ℤ (![-2, 2] : Fin 2 → ℤ) 0
    have hx : MvPolynomial.IsWeightedHomogeneous (![-2, 2] : Fin 2 → ℤ) x 2 := by
      simpa using MvPolynomial.isWeightedHomogeneous_X ℤ (![-2, 2] : Fin 2 → ℤ) 1
    refine ⟨hx, ?_, ?_, ?_⟩
    · have h2 := hv.mul (hx.pow 2)
      have e : (-2 : ℤ) + 2 • 2 = 2 := by norm_num
      rw [e] at h2
      exact hx.add h2
    · rw [add_sub_cancel_left]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · rw [add_sub_cancel_left, Ideal.mem_span_singleton]
      rintro ⟨q, hq⟩
      have hx0 : x ≠ 0 := MvPolynomial.X_ne_zero 1
      have h1 : v = x * q := by
        apply mul_right_cancel₀ (pow_ne_zero 2 hx0)
        rw [hq]; ring
      have h2 := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℤ)) h1
      simp [v, x] at h2
