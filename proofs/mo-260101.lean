import OMAStatements.S_mo_260101

open OMA.S_mo_260101

open nonZeroDivisors

namespace OMA.P260101

variable {R : Type} [CommRing R]

lemma part1 (p q : PrimeSpectrum R) (hpq : p < q) (M : Type) [AddCommGroup M] [Module R M] (j : ℕ) :
    Subsingleton (MixedTerm p q M j) := by
  obtain ⟨x, hxq, hxp⟩ : ∃ x ∈ q.asIdeal, x ∉ p.asIdeal := by
    by_contra h
    push Not at h
    exact absurd (show q ≤ p from h) (not_le_of_gt hpq)
  rw [LocalizedModule.subsingleton_iff]
  intro m
  refine ⟨x ^ (j + 1), p.asIdeal.primeCompl.pow_mem hxp _, ?_⟩
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hxq _) trivial

/-- Elements outside a maximal ideal are invertible modulo its powers. -/
lemma inv_mod {p : Ideal R} (hp : p.IsMaximal) {u : R} (hu : u ∉ p) (j : ℕ) :
    ∃ v, 1 - v * u ∈ p ^ j := by
  have h1 : IsCoprime (Ideal.span {u}) p := by
    rw [Ideal.isCoprime_iff_sup_eq, sup_comm]
    exact hp.out.2 _ (lt_of_le_of_ne le_sup_left fun h => hu (h ▸ (le_sup_right : _ ≤ p ⊔ Ideal.span {u})
      (Ideal.mem_span_singleton_self u)))
  have h2 : IsCoprime (Ideal.span {u}) (p ^ j) := h1.pow_right
  rw [Ideal.isCoprime_iff_exists] at h2
  obtain ⟨a, ha, b, hb, hab⟩ := h2
  obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  exact ⟨v, by rw [← hab]; simpa using hb⟩

lemma part2 (p : PrimeSpectrum R) (hp : p.asIdeal.IsMaximal) (M : Type) [AddCommGroup M] [Module R M]
    (j : ℕ) :
    (∀ m : M, LocalizedModule.mkLinearMap p.asIdeal.primeCompl M m ∈
          (p.asIdeal ^ j • ⊤ : Submodule R (Stalk p M)) ↔ m ∈ (p.asIdeal ^ j • ⊤ : Submodule R M)) ∧
        ∀ x : Stalk p M, ∃ m : M, x - LocalizedModule.mkLinearMap p.asIdeal.primeCompl M m ∈
          (p.asIdeal ^ j • ⊤ : Submodule R (Stalk p M)) := by
  set S := p.asIdeal.primeCompl
  set ι := LocalizedModule.mkLinearMap S M
  constructor
  · intro m
    constructor
    · intro h
      have key : ∀ x ∈ (p.asIdeal ^ j • ⊤ : Submodule R (Stalk p M)),
          ∃ u ∈ S, ∃ n ∈ (p.asIdeal ^ j • ⊤ : Submodule R M), u • x = ι n := by
        intro x hx
        induction hx using Submodule.smul_induction_on' with
        | smul r hr y _ =>
          obtain ⟨⟨n, u⟩, hu⟩ := IsLocalizedModule.surj S ι y
          refine ⟨u, u.2, r • n, Submodule.smul_mem_smul hr trivial, ?_⟩
          rw [map_smul, ← hu, smul_comm]
          rfl
        | add x _ y _ hx hy =>
          obtain ⟨u, hu, n, hn, h1⟩ := hx
          obtain ⟨u', hu', n', hn', h2⟩ := hy
          refine ⟨u * u', S.mul_mem hu hu', u' • n + u • n',
            add_mem (Submodule.smul_mem _ _ hn) (Submodule.smul_mem _ _ hn'), ?_⟩
          rw [map_add, map_smul, map_smul, ← h1, ← h2, smul_add, mul_smul, mul_smul, smul_comm u u' x]
      obtain ⟨u, hu, n, hn, h1⟩ := key _ h
      rw [← map_smul] at h1
      obtain ⟨w, hw⟩ := (IsLocalizedModule.eq_iff_exists S ι).1 h1
      have hw' : (w : R) • u • m = (w : R) • n := hw
      obtain ⟨v, hv⟩ := inv_mod hp (S.mul_mem w.2 hu) j
      have e : m = (1 - v * (w * u)) • m + v • (w : R) • n := by
        rw [← hw', sub_smul, one_smul, mul_smul, mul_smul]; abel
      rw [e]
      exact add_mem (Submodule.smul_mem_smul hv trivial)
        (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hn))
    · intro h
      have h1 := Submodule.mem_map_of_mem (f := ι) h
      rw [Submodule.map_smul''] at h1
      exact Submodule.smul_mono le_rfl le_top h1
  · intro x
    obtain ⟨⟨n, u⟩, hu⟩ := IsLocalizedModule.surj S ι x
    have hu' : (u : R) • x = ι n := hu
    obtain ⟨v, hv⟩ := inv_mod hp u.2 j
    refine ⟨v • n, ?_⟩
    have e : x - ι (v • n) = (1 - v * u) • x := by
      rw [map_smul, ← hu', sub_smul, one_smul, mul_smul]
    rw [e]
    exact Submodule.smul_mem_smul hv trivial

lemma of_eval {p : Ideal R} {N : Type} [AddCommGroup N] [Module R N] {n : N} {j : ℕ} :
    AdicCompletion.eval p N j (AdicCompletion.of p N n) = 0 ↔ n ∈ (p ^ j • ⊤ : Submodule R N) := by
  rw [AdicCompletion.eval_of, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

lemma of_eq_zero {p : Ideal R} {N : Type} [AddCommGroup N] [Module R N] {n : N} :
    AdicCompletion.of p N n = 0 ↔ ∀ j, n ∈ (p ^ j • ⊤ : Submodule R N) := by
  constructor
  · intro h j
    rw [← of_eval, h, map_zero]
  · intro h
    refine AdicCompletion.ext fun j => ?_
    exact of_eval.2 (h j)

/-- The intersection theorem of Krull for all maximal ideals. -/
lemma krull [IsNoetherianRing R] {N : Type} [AddCommGroup N] [Module R N] [Module.Finite R N] {n : N}
    (h : ∀ p : Ideal R, p.IsMaximal → ∀ j, n ∈ (p ^ j • ⊤ : Submodule R N)) : n = 0 := by
  by_contra h0
  have h1 : Submodule.span R {n} ≠ ⊥ := by rwa [Ne, Submodule.span_singleton_eq_bot]
  have h2 : (Submodule.span R {n}).annihilator ≠ ⊤ := by
    rwa [Ne, Submodule.annihilator_eq_top_iff]
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ h2
  have h3 : n ∈ (⨅ i : ℕ, p ^ i • ⊤ : Submodule R N) := (Submodule.mem_iInf _).2 (h p hp)
  obtain ⟨r, hr⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff p n).1 h3
  have h4 : 1 - (r : R) ∈ (Submodule.span R {n}).annihilator := by
    rw [Submodule.mem_annihilator_span_singleton, sub_smul, one_smul, hr, sub_self]
  refine hp.ne_top (p.eq_top_iff_one.2 ?_)
  have := p.add_mem (hle h4) r.2
  simpa using this

lemma part3 [IsNoetherianRing R] (M N : Type) [AddCommGroup M] [Module R M]
      [AddCommGroup N] [Module R N] [Module.Finite R N] (f : M →ₗ[R] N)
      (h : ∀ p : Ideal R, p.IsMaximal → AdicCompletion.map p f = 0) : f = 0 := by
  ext m
  refine krull (R := R) fun p hp => of_eq_zero.1 ?_
  rw [← AdicCompletion.map_of, h p hp, LinearMap.zero_apply]

lemma genMap_mk {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (m : M) : genMap f (LocalizedModule.mkLinearMap R⁰ M m) =
      LocalizedModule.mkLinearMap R⁰ N (f m) := IsLocalizedModule.map_apply _ _ _ _ _

section domain

variable [IsDomain R] [IsNoetherianRing R]

lemma smul_inj {N : Type} [AddCommGroup N] [Module R N] [Module.Finite R N]
    (hN : ∀ (t : R) (n : N), t ≠ 0 → t • n = 0 → n = 0) (p : Ideal R) {t : R} (ht : t ≠ 0)
    {x : AdicCompletion p N} (hx : t • x = 0) : x = 0 := by
  have h1 : Function.Injective (LinearMap.lsmul R N t) := by
    rw [injective_iff_map_eq_zero]
    exact fun n hn => hN t n ht hn
  have h2 := AdicCompletion.map_injective p h1
  refine h2 ?_
  rw [map_zero, ← hx]
  refine AdicCompletion.ext fun j => ?_
  obtain ⟨n, hn⟩ := Submodule.Quotient.mk_surjective _ (x.val j)
  rw [AdicCompletion.map_val_apply]
  show _ = t • x.val j
  rw [← hn]
  rfl

lemma part4 (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N]
    (hN : ∀ (t : R) (n : N), t ≠ 0 → t • n = 0 → n = 0)
    (a : Gen R N) (b : ∀ p : MaximalSpectrum R, AdicCompletion p.asIdeal N)
    (hab : ∀ p : MaximalSpectrum R, faceGen p.asIdeal N a = faceClosed p.asIdeal N (b p)) :
    ∃! n : N, LocalizedModule.mkLinearMap R⁰ N n = a ∧ ∀ p : MaximalSpectrum R, AdicCompletion.of p.asIdeal N n = b p := by
  obtain ⟨⟨n, s⟩, hs⟩ := IsLocalizedModule.surj R⁰ (LocalizedModule.mkLinearMap R⁰ N) a
  have hs' : (s : R) • a = LocalizedModule.mkLinearMap R⁰ N n := hs
  have hs0 : (s : R) ≠ 0 := nonZeroDivisors.ne_zero s.2
  have h1 : ∀ p : MaximalSpectrum R, (s : R) • b p = AdicCompletion.of p.asIdeal N n := by
    intro p
    have h2 := congrArg (fun x => (s : R) • x) (hab p)
    simp only [← map_smul] at h2
    rw [hs'] at h2
    unfold faceGen at h2
    rw [genMap_mk] at h2
    obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_iff_exists R⁰ _).1 h2
    have ht' : (t : R) • AdicCompletion.of p.asIdeal N n = (t : R) • (s : R) • b p := ht
    refine (sub_eq_zero.1 (smul_inj hN p.asIdeal (nonZeroDivisors.ne_zero t.2) ?_)).symm
    rw [smul_sub, ht', sub_self]
  obtain ⟨n', hn'⟩ : ∃ n', (s : R) • n' = n := by
    let Q := N ⧸ (LinearMap.range (LinearMap.lsmul R N (s : R)))
    have h2 : (Submodule.Quotient.mk n : Q) = 0 := by
      refine krull (R := R) fun p hp j => ?_
      obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval p N j (b ⟨p, hp⟩))
      have h3 : n - (s : R) • m ∈ (p ^ j • ⊤ : Submodule R N) := by
        rw [← of_eval, map_sub, map_sub, ← h1 ⟨p, hp⟩, map_smul, map_smul, map_smul, ← hm,
          AdicCompletion.eval_of, Submodule.mkQ_apply, sub_self]
      have h4 := Submodule.mem_map_of_mem (f := Submodule.mkQ (LinearMap.range (LinearMap.lsmul R N (s : R)))) h3
      rw [Submodule.map_smul'', map_sub] at h4
      have h5 : Submodule.mkQ (LinearMap.range (LinearMap.lsmul R N (s : R))) ((s : R) • m) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨m, rfl⟩
      rw [h5, sub_zero] at h4
      exact Submodule.smul_mono le_rfl le_top h4
    obtain ⟨n', hn'⟩ := (Submodule.Quotient.mk_eq_zero _).1 h2
    exact ⟨n', hn'⟩
  refine ⟨n', ⟨?_, fun p => ?_⟩, ?_⟩
  · refine IsLocalizedModule.smul_injective (LocalizedModule.mkLinearMap R⁰ N) s ?_
    show (s : R) • _ = (s : R) • a
    rw [hs', ← map_smul, hn']
  · refine sub_eq_zero.1 (smul_inj hN p.asIdeal hs0 ?_)
    rw [smul_sub, h1, ← map_smul, hn', sub_self]
  · rintro n'' ⟨-, h3⟩
    refine sub_eq_zero.1 (krull (R := R) fun p hp => of_eq_zero.1 ?_)
    rw [map_sub, h3 ⟨p, hp⟩]
    have : AdicCompletion.of p N n' = b ⟨p, hp⟩ := by
      refine sub_eq_zero.1 (smul_inj hN p hs0 ?_)
      rw [smul_sub, h1 ⟨p, hp⟩, ← map_smul, hn', sub_self]
    rw [this, sub_self]

lemma part5 (M N : Type) [AddCommGroup M] [Module R M]
      [Module.Finite R M] [AddCommGroup N] [Module R N] [Module.Finite R N]
      (hN : ∀ (t : R) (n : N), t ≠ 0 → t • n = 0 → n = 0)
      (φ₀ : Gen R M →ₗ[R] Gen R N)
          (φ : ∀ p : MaximalSpectrum R,
            AdicCompletion p.asIdeal M →ₗ[AdicCompletion p.asIdeal R] AdicCompletion p.asIdeal N)
          (ψ : ∀ p : MaximalSpectrum R, Mix p.asIdeal M →ₗ[R] Mix p.asIdeal N)
          (h1 : ∀ (p : MaximalSpectrum R) a, ψ p (faceGen p.asIdeal M a) = faceGen p.asIdeal N (φ₀ a))
          (h2 : ∀ (p : MaximalSpectrum R) b, ψ p (faceClosed p.asIdeal M b) = faceClosed p.asIdeal N (φ p b)) :
            ∃! f : M →ₗ[R] N, genMap f = φ₀ ∧ ∀ p : MaximalSpectrum R, AdicCompletion.map p.asIdeal f = φ p := by
  have key := fun m : M => part4 N hN (φ₀ (LocalizedModule.mkLinearMap R⁰ M m))
    (fun p => φ p (AdicCompletion.of p.asIdeal M m)) (fun p => by
      rw [← h1, ← h2]
      exact congrArg _ (genMap_mk _ _))
  choose f hf hu using key
  have hr : ∀ (p : MaximalSpectrum R) (r : R) (x : AdicCompletion p.asIdeal M),
      φ p (r • x) = r • φ p x := fun p r x => LinearMap.map_smul_of_tower _ _ _
  let F : M →ₗ[R] N :=
    { toFun := f
      map_add' := fun x y => (hu _ _ ⟨by simp only [map_add, (hf x).1, (hf y).1],
        fun p => by simp only [map_add, (hf x).2, (hf y).2]⟩).symm
      map_smul' := fun r x => (hu _ _ ⟨by simp only [map_smul, (hf x).1, RingHom.id_apply],
        fun p => by simp only [map_smul, (hf x).2, RingHom.id_apply, hr]⟩).symm }
  refine ⟨F, ⟨?_, fun p => ?_⟩, ?_⟩
  · refine LinearMap.ext fun x => ?_
    obtain ⟨⟨m, s⟩, hs⟩ := IsLocalizedModule.surj R⁰ (LocalizedModule.mkLinearMap R⁰ M) x
    have hs' : (s : R) • x = LocalizedModule.mkLinearMap R⁰ M m := hs
    refine IsLocalizedModule.smul_injective (LocalizedModule.mkLinearMap R⁰ N) s ?_
    show (s : R) • (genMap F x) = (s : R) • (φ₀ x)
    rw [← map_smul, ← map_smul, hs', genMap_mk]
    exact (hf m).1
  · refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite p.asIdeal M x
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r m =>
      rw [AdicCompletion.ofTensorProduct_tmul, map_smul, map_smul, AdicCompletion.map_of]
      exact congrArg _ ((hf m).2 p)
  · rintro G ⟨h3, h4⟩
    refine LinearMap.ext fun m => hu m (G m) ⟨?_, fun p => ?_⟩
    · rw [← h3, genMap_mk]
    · rw [← h4, AdicCompletion.map_of]

lemma part6 (hR : ¬ IsField R) :
    (∀ p : MaximalSpectrum R, (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) < p.toPrimeSpectrum) ∧
      ¬ ∃ f : R →ₗ[R] R, genMap f = LinearMap.id ∧
        ∀ p : MaximalSpectrum R, AdicCompletion.map p.asIdeal f = 0 := by
  constructor
  · intro p
    have h1 : (⊥ : Ideal R) < p.asIdeal :=
      bot_lt_iff_ne_bot.2 (Ring.ne_bot_of_isMaximal_of_not_isField p.isMaximal hR)
    exact h1
  · rintro ⟨f, h1, h2⟩
    have h3 : f = 0 := part3 R R f fun p hp => h2 ⟨p, hp⟩
    have h4 := genMap_mk f 1
    rw [h1, h3, LinearMap.id_apply, LinearMap.zero_apply] at h4
    obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_iff_exists R⁰ _).1 h4
    have ht' : (t : R) • (1 : R) = (t : R) • (0 : R) := ht
    simp at ht'

end domain

end OMA.P260101

open OMA.P260101 in
theorem OMA.solution : type_of% @OMA.S_mo_260101.main :=
  ⟨fun R _ p q h M _ _ j => part1 p q h M j, fun R _ p hp M _ _ j => part2 p hp M j,
    fun R _ _ M N _ _ _ _ _ f h => part3 M N f h, fun R _ _ _ N _ _ _ hN a b h => part4 N hN a b h,
    fun R _ _ _ M N _ _ _ _ _ _ hN φ₀ φ ψ h1 h2 => part5 M N hN φ₀ φ ψ h1 h2,
    fun _ _ _ _ h => part6 h⟩
