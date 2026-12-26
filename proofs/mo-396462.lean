import OMAStatements.S_mo_396462

private lemma exists_factor_not_mem {A : Type*} [CommRing A] (π : A)
    (hsep : (⨅ n : ℕ, (Ideal.span {π}) ^ n) = ⊥) {a : A} (ha : a ≠ 0) :
    ∃ (m : ℕ) (b : A), a = π ^ m * b ∧ b ∉ Ideal.span {π} := by
  classical
  have hex : ∃ n : ℕ, a ∉ (Ideal.span {π}) ^ n := by
    by_contra h
    push_neg at h
    have hmem : a ∈ (⨅ n : ℕ, (Ideal.span {π}) ^ n) := Ideal.mem_iInf.mpr h
    rw [hsep] at hmem
    exact ha hmem
  let n0 := Nat.find hex
  have hn0 : a ∉ (Ideal.span {π}) ^ n0 := Nat.find_spec hex
  have hn0_pos : 0 < n0 := by
    by_contra h0
    have heq : n0 = 0 := by omega
    rw [heq, pow_zero, Ideal.one_eq_top] at hn0
    exact hn0 (Submodule.mem_top)
  let m := n0 - 1
  have hm_lt : m < n0 := by omega
  have hmem_m : a ∈ (Ideal.span {π}) ^ m := by
    by_contra hnot
    exact Nat.find_min hex hm_lt hnot
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem_m
  rcases hmem_m with ⟨b, hb⟩
  refine ⟨m, b, hb, ?_⟩
  intro hbmem
  rw [Ideal.mem_span_singleton] at hbmem
  rcases hbmem with ⟨c, hc⟩
  apply hn0
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  refine ⟨c, ?_⟩
  have hsucc : n0 = m + 1 := by omega
  rw [hsucc, pow_succ, mul_assoc, ← hc, ← hb]

private lemma pow_nzd {A : Type*} [CommRing A] (π : A)
    (hπ : ∀ x : A, π * x = 0 → x = 0) (n : ℕ) (x : A) (hx : π ^ n * x = 0) : x = 0 := by
  induction n with
  | zero => simpa using hx
  | succ k ih =>
    apply ih
    apply hπ
    rw [← mul_assoc, mul_comm π (π ^ k), ← pow_succ]
    exact hx

theorem OMA.solution : type_of% @OMA.S_mo_396462.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: frobenius injective <-> IsReduced in char p
    intro S _ p _ _
    constructor
    · intro hinj
      refine ⟨fun x ⟨n, hn⟩ => ?_⟩
      induction n generalizing x with
      | zero =>
        rw [pow_zero] at hn
        haveI : Subsingleton S := subsingleton_of_zero_eq_one hn.symm
        exact Subsingleton.elim x 0
      | succ k ih =>
        have hstep : ∀ y : S, y ^ p = 0 → y = 0 := fun y hy =>
          hinj (by simpa [frobenius_def, zero_pow (Fact.out : p.Prime).ne_zero] using hy)
        have hpow : ∀ m : ℕ, x ^ (p ^ m) = 0 → x = 0 := by
          intro m
          induction m with
          | zero => simpa using id
          | succ j ihj =>
            intro hxj
            apply ihj
            apply hstep
            rw [← pow_mul, ← pow_succ]
            exact hxj
        have hle : k + 1 ≤ p ^ (k + 1) := by
          have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
          exact le_trans (Nat.le_of_lt (Nat.lt_two_pow_self)) (Nat.pow_le_pow_left hp2 (k + 1))
        apply hpow (k + 1)
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        rw [hd, pow_add, hn, zero_mul]
    · intro hred x y hxy
      have hdiff : (x - y) ^ p = 0 := by
        have : (frobenius S p) (x - y) = 0 := by
          rw [map_sub, hxy, sub_self]
        simpa [frobenius_def] using this
      have h0 : x - y = 0 := IsNilpotent.eq_zero ⟨p, hdiff⟩
      exact sub_eq_zero.mp h0
  · -- Part 2: Deformation of reducedness
    intro A _ π hπ hsep hred
    refine ⟨fun a ⟨k, hk⟩ => ?_⟩
    by_contra ha
    obtain ⟨m, b, rfl, hb⟩ := exists_factor_not_mem π hsep ha
    have hpow0 : π ^ (m * k) * b ^ k = 0 := by
      have : (π ^ m * b) ^ k = π ^ (m * k) * b ^ k := by
        rw [mul_pow, ← pow_mul]
      rw [← this]
      exact hk
    have hbk : b ^ k = 0 := pow_nzd π hπ (m * k) (b ^ k) hpow0
    have hq0 : (Ideal.Quotient.mk (Ideal.span {π}) b) ^ k = 0 := by
      rw [← map_pow, hbk, map_zero]
    have hb0 : Ideal.Quotient.mk (Ideal.span {π}) b = 0 :=
      IsNilpotent.eq_zero ⟨k, hq0⟩
    exact hb ((Ideal.Quotient.eq_zero_iff_mem).mp hb0)
  · -- Part 3: Deformation of integrality
    intro A _ π hπ hsep hdom
    haveI : Nontrivial A := by
      refine ⟨⟨1, 0, ?_⟩⟩
      intro h10
      have : (1 : A ⧸ Ideal.span {π}) = 0 := by
        have := congr_arg (Ideal.Quotient.mk (Ideal.span {π})) h10
        simpa using this
      exact one_ne_zero this
    have hmul : ∀ {a b : A}, a * b = 0 → a = 0 ∨ b = 0 := fun {a b} hab => by
      by_cases ha : a = 0
      · exact Or.inl ha
      by_cases hb : b = 0
      · exact Or.inr hb
      exfalso
      obtain ⟨m, a', rfl, ha'⟩ := exists_factor_not_mem π hsep ha
      obtain ⟨n, b', rfl, hb'⟩ := exists_factor_not_mem π hsep hb
      have hprod0 : π ^ (m + n) * (a' * b') = 0 := by
        have : (π ^ m * a') * (π ^ n * b') = π ^ (m + n) * (a' * b') := by
          rw [pow_add]; ring
        rw [← this]
        exact hab
      have hab' : a' * b' = 0 := pow_nzd π hπ (m + n) (a' * b') hprod0
      have hq0 : (Ideal.Quotient.mk (Ideal.span {π}) a') *
          (Ideal.Quotient.mk (Ideal.span {π}) b') = 0 := by
        rw [← map_mul, hab', map_zero]
      rcases mul_eq_zero.mp hq0 with hqa | hqb
      · exact ha' ((Ideal.Quotient.eq_zero_iff_mem).mp hqa)
      · exact hb' ((Ideal.Quotient.eq_zero_iff_mem).mp hqb)
    haveI : NoZeroDivisors A := ⟨@hmul⟩
    exact NoZeroDivisors.to_isDomain A
  · -- Part 4: Special-fiber isomorphism lifting via Nakayama
    intro R M N _ _ _ _ _ _ _ _ _ π hπ htf φ hsurj hinj
    have htop_span : Ideal.span {π} ≤ IsLocalRing.maximalIdeal R := by
      rw [Ideal.span_singleton_le_iff_mem]
      exact hπ
    have hsurj' : Function.Surjective φ := by
      have hsup : Ideal.span {π} • (⊤ : Submodule R N) ⊔ LinearMap.range φ = ⊤ := by
        rw [eq_top_iff]
        intro y _
        obtain ⟨x, y', rfl⟩ := hsurj y
        rw [add_comm]
        apply Submodule.add_mem_sup
        · exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton π)) Submodule.mem_top
        · exact ⟨x, rfl⟩
      have hle_jac : Ideal.span {π} ≤ Ideal.jacobson ⊥ := by
        calc Ideal.span {π} ≤ IsLocalRing.maximalIdeal R := htop_span
          _ = Ideal.jacobson ⊥ := (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm
      have hrange_top : LinearMap.range φ = ⊤ := by
        let Q := N ⧸ LinearMap.range φ
        have hQfg : (⊤ : Submodule R Q).FG := Module.Finite.fg_top
        have hQle : (⊤ : Submodule R Q) ≤ Ideal.span {π} • (⊤ : Submodule R Q) := by
          intro q _
          induction q using Quotient.inductionOn' with
          | h y =>
            obtain ⟨x, y', rfl⟩ := hsurj y
            have hqeq : (Submodule.Quotient.mk (φ x + π • y') : Q) =
                π • (Submodule.Quotient.mk y' : Q) := by
              rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul,
                (Submodule.Quotient.mk_eq_zero (LinearMap.range φ)).mpr ⟨x, rfl⟩, zero_add]
            change (Submodule.Quotient.mk (φ x + π • y') : Q) ∈ _
            rw [hqeq]
            exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton π)) Submodule.mem_top
        have hQbot : (⊤ : Submodule R Q) = ⊥ :=
          Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {π}) ⊤ hQfg hQle hle_jac
        rw [eq_top_iff]
        intro y _
        have hy : (Submodule.Quotient.mk y : Q) ∈ (⊤ : Submodule R Q) := Submodule.mem_top
        rw [hQbot] at hy
        exact (Submodule.Quotient.mk_eq_zero _).mp hy
      exact LinearMap.range_eq_top.mp hrange_top
    have hinj' : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      let K : Submodule R M := LinearMap.ker φ
      have hKfg : K.FG := IsNoetherian.noetherian K
      have hKle : K ≤ Ideal.span {π} • K := by
        intro k hk
        have hfk : φ k = 0 := hk
        obtain ⟨k', hk'⟩ := hinj k ⟨0, by rw [hfk, smul_zero]⟩
        have hk'_ker : k' ∈ K := by
          change φ k' = 0
          apply htf
          rw [← map_smul, ← hk', hfk]
        rw [hk']
        exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton π)) hk'_ker
      have hle_jac : Ideal.span {π} ≤ Ideal.jacobson ⊥ := by
        calc Ideal.span {π} ≤ IsLocalRing.maximalIdeal R := htop_span
          _ = Ideal.jacobson ⊥ := (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm
      have hKbot : K = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {π}) K hKfg hKle hle_jac
      have hxK : x ∈ K := hx
      rw [hKbot] at hxK
      exact hxK
    exact ⟨hinj', hsurj'⟩
