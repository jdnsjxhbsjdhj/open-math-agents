import OMAStatements.S_mo_256250
import Mathlib

open OMA.S_mo_256250

namespace Aux256250

open scoped Pointwise

section
variable {F E V W : Type} [Field F] [Field E] [Algebra F E]
  [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
  [AddCommGroup W] [Module E W] [Module F W] [IsScalarTower F E W]

theorem str_add (a b : EvenEnd E V W) : str (a + b) = str a + str b := by simp [str]; ring
theorem str_smul (c : E) (a : EvenEnd E V W) : str (c • a) = c * str a := by simp [str]; ring

noncomputable def strL : EvenEnd E V W →ₗ[E] E where
  toFun := str
  map_add' := str_add
  map_smul' := str_smul

theorem mem_num (A : Subalgebra F (EvenEnd E V W)) (a : A) : a ∈ numIdeal A ↔ ∀ b : A, str (a.1 * b.1) = 0 := Iff.rfl

theorem str_nil (a : EvenEnd E V W) (h : IsNilpotent a) : str a = 0 := by
  have h1 := LinearMap.isNilpotent_trace_of_isNilpotent (h.map (RingHom.fst (Module.End E V) (Module.End E W)))
  have h2 := LinearMap.isNilpotent_trace_of_isNilpotent (h.map (RingHom.snd (Module.End E V) (Module.End E W)))
  simp only [str]
  rw [show LinearMap.trace E V a.1 = 0 from h1.eq_zero, show LinearMap.trace E W a.2 = 0 from h2.eq_zero, sub_zero]

variable [FiniteDimensional E V] [FiniteDimensional E W]

theorem fin (A : Subalgebra F (EvenEnd E V W)) (hr : ∀ a ∈ A, str a ∈ Set.range (algebraMap F E)) : Module.Finite F (A ⧸ numIdeal A) := by
  obtain ⟨s, hs, hsp⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := E) (A : Set (EvenEnd E V W))).1 (IsNoetherian.noetherian _)
  let L := LinearMap.range (Algebra.linearMap F E)
  let Φ : A →ₗ[F] (s → L) := LinearMap.pi fun i =>
    { toFun := fun a => ⟨str (a.1 * i.1), by
        obtain ⟨c, hc⟩ := hr _ (A.mul_mem a.2 (hs i.2)); exact ⟨c, hc⟩⟩
      map_add' := fun a b => by
        apply Subtype.ext
        change str ((a.1 + b.1) * i.1) = str (a.1 * i.1) + str (b.1 * i.1)
        rw [add_mul, str_add]
      map_smul' := fun c a => by
        apply Subtype.ext
        change str ((c • a.1) * i.1) = c • str (a.1 * i.1)
        rw [smul_mul_assoc, ← algebraMap_smul E c, str_smul, Algebra.smul_def] }
  have hker : ∀ a : A, Φ a = 0 → a ∈ numIdeal A := by
    intro a ha b
    have hb : b.1 ∈ Submodule.span E (s : Set (EvenEnd E V W)) := by
      rw [← hsp]; exact Submodule.subset_span b.2
    change str (a.1 * b.1) = 0
    generalize b.1 = z at hb ⊢
    induction hb using Submodule.span_induction with
    | mem x hx => exact congrArg Subtype.val (congrFun ha ⟨x, hx⟩)
    | zero => simp [str]
    | add x y _ _ h1 h2 => rw [mul_add, str_add, h1, h2, add_zero]
    | smul c x _ h1 => rw [mul_smul_comm, str_smul, h1, mul_zero]
  have hle : (numIdeal A).restrictScalars F ≤ LinearMap.ker Φ := by
    intro a ha
    rw [LinearMap.mem_ker]
    funext i
    exact Subtype.ext (ha ⟨i.1, hs i.2⟩)
  let Ψ := ((numIdeal A).restrictScalars F).liftQ Φ hle
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot]
    intro a ha; exact hker a ha
  have : Module.Finite F (A ⧸ (numIdeal A).restrictScalars F) := Module.Finite.of_injective Ψ hinj
  exact Module.Finite.equiv (Submodule.Quotient.restrictScalarsEquiv F (numIdeal A))

/-- for an algebra over E itself the numerical quotient is semisimple -/
theorem ssE (B : Subalgebra E (EvenEnd E V W)) : IsSemisimpleRing (B ⧸ numIdeal B) := by
  have : IsArtinianRing B := IsArtinianRing.of_finite E B
  have hle : Ring.jacobson B ≤ numIdeal B := by
    intro x hx b
    apply str_nil
    obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := B)
    have hxb : x * b ∈ Ring.jacobson B := Ideal.mul_mem_right b _ hx
    have : (x * b) ^ n = 0 := by
      have := Ideal.pow_mem_pow hxb n
      rw [hn] at this
      exact this
    exact ⟨n, congrArg Subtype.val this⟩
  exact RingHom.isSemisimpleRing_of_surjective (Ideal.Quotient.factor hle) (Ideal.Quotient.factor_surjective hle)

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
theorem ss (A : Subalgebra F (EvenEnd E V W)) (hr : ∀ a ∈ A, str a ∈ Set.range (algebraMap F E)) : IsSemisimpleRing (A ⧸ numIdeal A) := by
  have := fin A hr
  have : IsArtinianRing (A ⧸ numIdeal A) := IsArtinianRing.of_finite F _
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson, eq_bot_iff]
  obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := A ⧸ numIdeal A)
  let I : Ideal A := (Ring.jacobson (A ⧸ numIdeal A)).comap (Ideal.Quotient.mk (numIdeal A))
  have hI : ∀ x : A, x ∈ I ↔ Ideal.Quotient.mk (numIdeal A) x ∈ Ring.jacobson (A ⧸ numIdeal A) := fun x => Iff.rfl
  let S : Set (EvenEnd E V W) := Subtype.val '' (I : Set A)
  let B : Subalgebra E (EvenEnd E V W) := Algebra.adjoin E (A : Set (EvenEnd E V W))
  have hBs : ∀ c ∈ B, c ∈ Submodule.span E (A : Set (EvenEnd E V W)) := by
    intro c hc
    have : c ∈ Subalgebra.toSubmodule B := hc
    rw [Algebra.adjoin_eq_span] at this
    have e : (Submonoid.closure (A : Set (EvenEnd E V W)) : Set (EvenEnd E V W)) = A :=
      congrArg SetLike.coe (Submonoid.closure_eq A.toSubmonoid)
    rwa [e] at this
  -- elements of span S are nilpotent modulo the numerical ideal of B
  have hpow : ∀ m : ℕ, ∀ y ∈ S ^ m, ∃ a : A, a.1 = y ∧ Ideal.Quotient.mk (numIdeal A) a ∈ (Ring.jacobson (A ⧸ numIdeal A)) ^ m := by
    intro m
    induction m with
    | zero => intro y hy; rw [pow_zero, Set.mem_one] at hy; exact ⟨1, hy.symm, by rw [Submodule.pow_zero, Ideal.one_eq_top]; trivial⟩
    | succ m ih =>
      intro y hy
      rw [pow_succ', Set.mem_mul] at hy
      obtain ⟨v, ⟨v', hv', rfl⟩, u, hu, rfl⟩ := hy
      obtain ⟨a, rfl, ha⟩ := ih u hu
      refine ⟨v' * a, rfl, ?_⟩
      rw [map_mul, Ideal.IsTwoSided.pow_succ]
      exact Ideal.mul_mem_mul hv' ha
  have hN : ∀ y ∈ Submodule.span E S, ∀ c ∈ B, str (y ^ n * c) = 0 := by
    intro y hy c hc
    have h1 : y ^ n ∈ Submodule.span E (S ^ n) := by
      rw [← Submodule.span_pow]; exact Submodule.pow_mem_pow _ hy n
    have h2 := hBs c hc
    clear hc
    generalize y ^ n = w at h1 ⊢
    induction h1 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl, ha⟩ := hpow n x hx
      rw [hn] at ha
      have ha' : a ∈ numIdeal A := Ideal.Quotient.eq_zero_iff_mem.1 ha
      induction h2 using Submodule.span_induction with
      | mem z hz => exact ha' ⟨z, hz⟩
      | zero => simp [str]
      | add x y _ _ h1 h2 => rw [mul_add, str_add, h1, h2, add_zero]
      | smul c x _ h1 => rw [mul_smul_comm, str_smul, h1, mul_zero]
    | zero => simp [str]
    | add x y _ _ h1 h2 => rw [add_mul, str_add, h1, h2, add_zero]
    | smul c x _ h1 => rw [smul_mul_assoc, str_smul, h1, mul_zero]
  have hAB : ∀ a : A, a.1 ∈ B := fun a => Algebra.subset_adjoin a.2
  have hSl : ∀ c ∈ B, ∀ x ∈ S, c * x ∈ Submodule.span E S := by
    rintro c hc _ ⟨x, hx, rfl⟩
    have h2 := hBs c hc
    clear hc
    induction h2 using Submodule.span_induction with
    | mem z hz => exact Submodule.subset_span ⟨⟨z, hz⟩ * x, I.mul_mem_left _ hx, rfl⟩
    | zero => simp
    | add x y _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
    | smul c x _ h1 => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h1
  have hart : IsArtinianRing (B ⧸ numIdeal B) := by
    have : IsArtinianRing B := IsArtinianRing.of_finite E B
    infer_instance
  have hJ : Ring.jacobson (B ⧸ numIdeal B) = ⊥ := IsArtinianRing.isSemisimpleRing_iff_jacobson.1 (ssE B)
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have haS : a.1 ∈ S := ⟨a, hx, rfl⟩
  have key : Ideal.Quotient.mk (numIdeal B) ⟨a.1, hAB a⟩ ∈ Ring.jacobson (B ⧸ numIdeal B) := by
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
    intro y
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hnil : IsNilpotent (Ideal.Quotient.mk (numIdeal B) c * Ideal.Quotient.mk (numIdeal B) ⟨a.1, hAB a⟩) := by
      refine ⟨n, ?_⟩
      rw [← map_mul, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      intro d
      exact hN _ (hSl c.1 c.2 _ haS) d.1 d.2
    obtain ⟨z, hz⟩ := (hnil.isUnit_one_add).exists_left_inv
    refine ⟨z, ?_⟩
    rw [Ideal.mem_bot, mul_assoc, ← hz]
    noncomm_ring
  rw [hJ, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at key
  rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
  intro b
  exact key ⟨b.1, hAB b⟩

theorem tr0 [CharZero E] (e : Module.End E V) (he : e * e = e) (h : LinearMap.trace E V e = 0) : e = 0 := by
  have hp : LinearMap.IsProj (LinearMap.range e) e := by
    refine ⟨fun x => ⟨x, rfl⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact LinearMap.congr_fun he y
  have h1 := hp.trace
  rw [h] at h1
  have h2 : Module.finrank E (LinearMap.range e) = 0 := by exact_mod_cast h1.symm
  exact LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 h2)

theorem Diff (A : Subalgebra F (EvenEnd E V W)) (hr : ∀ a ∈ A, str a ∈ Set.range (algebraMap F E)) [CharZero F]
    (hp : ((1, 0) : EvenEnd E V W) ∈ A) : IsSemisimpleRing A ↔ numIdeal A = ⊥ := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  constructor
  · intro h
    obtain ⟨e, he, hI⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (numIdeal A)
    have hmem : e ∈ numIdeal A := by rw [hI]; exact Ideal.mem_span_singleton_self e
    have h1 : LinearMap.trace E V e.1.1 = 0 := by
      have := hmem ⟨_, hp⟩
      simpa [str] using this
    have h2 : LinearMap.trace E W e.1.2 = 0 := by
      have := hmem 1
      simpa [str, h1] using this
    have he' : e.1 * e.1 = e.1 := congrArg Subtype.val he
    have e0 : e = 0 := by
      apply Subtype.ext
      exact Prod.ext (tr0 _ (congrArg Prod.fst he') h1) (tr0 _ (congrArg Prod.snd he') h2)
    rw [hI, e0]; simp
  · intro h
    have := ss A hr
    let e := (RingEquiv.quotientBot A).symm
    have hle : numIdeal A ≤ ⊥ := h.le
    exact RingHom.isSemisimpleRing_of_surjective ((RingEquiv.quotientBot A : (A ⧸ (⊥ : Ideal A)) →+* A).comp (Ideal.Quotient.factor hle))
      ((RingEquiv.quotientBot A).surjective.comp (Ideal.Quotient.factor_surjective hle))
end

theorem ex1 (F : Type) [Field F] : ∃ A : Subalgebra F (EvenEnd F F F),
      (∀ a ∈ A, str a ∈ Set.range (algebraMap F F)) ∧ IsSemisimpleRing A ∧ numIdeal A = ⊤ := by
  have h0 : ∀ a ∈ (⊥ : Subalgebra F (EvenEnd F F F)), str a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 ha
    simp [str, Prod.algebraMap_apply]
  refine ⟨⊥, fun a _ => ⟨str a, rfl⟩, ?_, ?_⟩
  · exact RingHom.isSemisimpleRing_of_surjective ((Algebra.ofId F (⊥ : Subalgebra F (EvenEnd F F F))) : F →+* _) (by
      rintro ⟨a, ha⟩
      obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 ha
      exact ⟨c, rfl⟩)
  · rw [eq_top_iff]
    intro a _ b
    exact h0 _ (mul_mem a.2 b.2)

/-- upper triangular matrices -/
def T (F : Type) [Field F] : Subalgebra F (EvenEnd F (F × F) F) where
  carrier := {a | (a.1 (1, 0)).2 = 0}
  mul_mem' := fun {a b} (ha : (a.1 (1, 0)).2 = 0) (hb : (b.1 (1, 0)).2 = 0) => by
    change (a.1 (b.1 (1, 0))).2 = 0
    have : b.1 (1, 0) = (b.1 (1, 0)).1 • ((1, 0) : F × F) := by ext <;> simp [hb]
    rw [this, map_smul]; simp [ha]
  add_mem' := fun {a b} (ha : (a.1 (1, 0)).2 = 0) (hb : (b.1 (1, 0)).2 = 0) => by
    change (a.1 (1, 0) + b.1 (1, 0)).2 = 0
    simp [ha, hb]
  algebraMap_mem' := fun c => by
    change ((algebraMap F (Module.End F (F × F)) c) (1, 0)).2 = 0
    simp [Module.algebraMap_end_apply]

theorem nss {R : Type} [Ring R] [IsArtinianRing R] (x : R) (hx : x ≠ 0) (h : ∀ y : R, (y * x) * (y * x) = 0) : ¬ IsSemisimpleRing R := by
  intro hs
  have hJ := IsArtinianRing.isSemisimpleRing_iff_jacobson.1 hs
  apply hx
  rw [← Ideal.mem_bot, ← hJ, ← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  intro y
  refine ⟨1 - y * x, ?_⟩
  rw [Ideal.mem_bot, mul_assoc (1 - y * x) y, sub_mul, h y]
  simp

theorem ex2 (F : Type) [Field F] : ∃ A : Subalgebra F (EvenEnd F (F × F) F), Module.Finite F A ∧
      (∀ a ∈ A, str a ∈ Set.range (algebraMap F F)) ∧ ((1, 0) : EvenEnd F (F × F) F) ∈ A ∧ numIdeal A ≠ ⊥ ∧ ¬ IsSemisimpleRing A := by
  let x : EvenEnd F (F × F) F := ((LinearMap.inl F F F).comp (LinearMap.snd F F F), 0)
  have hx : x ∈ T F := by change ((LinearMap.inl F F F) ((LinearMap.snd F F F) (1, 0))).2 = 0; simp
  have hnil : ∀ b : T F, (x * b.1) * (x * b.1) = 0 := by
    intro b
    have hb : (b.1.1 (1, 0)).2 = 0 := b.2
    apply Prod.ext
    · apply LinearMap.ext
      intro v
      have : b.1.1 ((b.1.1 v).2, 0) = (b.1.1 v).2 • b.1.1 (1, 0) := by rw [← map_smul]; simp
      change (LinearMap.inl F F F) ((b.1.1 ((b.1.1 v).2, 0)).2) = 0
      rw [this]; simp [hb]
    · simp [x]
  have hx0 : (⟨x, hx⟩ : T F) ≠ 0 := by
    intro h
    have := LinearMap.congr_fun (congrArg (fun z : T F => z.1.1) h) (0, 1)
    simp [x] at this
  have hmem : (⟨x, hx⟩ : T F) ∈ numIdeal (T F) := fun b => str_nil _ ⟨2, by rw [pow_two]; exact hnil b⟩
  refine ⟨T F, inferInstance, fun a _ => ⟨str a, rfl⟩, ?_, ?_, ?_⟩
  · change ((1 : Module.End F (F × F)) (1, 0)).2 = 0; simp
  · intro h; rw [h] at hmem; exact hx0 hmem
  · have : IsArtinianRing (T F) := IsArtinianRing.of_finite F (T F)
    refine nss ⟨x, hx⟩ hx0 ?_
    intro y
    have h0 : x * y.1 * x = 0 := by
      have hb : (y.1.1 (1, 0)).2 = 0 := y.2
      apply Prod.ext
      · apply LinearMap.ext
        intro v
        have : y.1.1 (v.2, 0) = v.2 • y.1.1 (1, 0) := by rw [← map_smul]; simp
        change (LinearMap.inl F F F) ((y.1.1 (v.2, 0)).2) = 0
        rw [this]; simp [hb]
      · simp [x]
    apply Subtype.ext
    change y.1 * x * (y.1 * x) = 0
    rw [mul_assoc, ← mul_assoc x, h0, mul_zero]

end Aux256250

theorem OMA.solution : type_of% @OMA.S_mo_256250.main := by
  refine ⟨?_, Aux256250.ex1, Aux256250.ex2⟩
  intro F E V W _ _ _ _ _ _ _ _ _ _ _ _ _ A hr
  exact ⟨⟨Aux256250.fin A hr, Aux256250.ss A hr⟩, fun _ hp => Aux256250.Diff A hr hp⟩
