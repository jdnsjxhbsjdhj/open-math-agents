import OMAStatements.S_mo_372489
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Defs
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.Tactic

namespace OMA.S_mo_372489.Proof

open WittVector

-- Part 1a: Frobenius is a ring endomorphism in characteristic p.
lemma frobenius_ringHom (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p] :
    ∃ f : R →+* R, ∀ x : R, f x = x ^ p :=
  ⟨frobenius R p, fun _ => rfl⟩

-- Part 1b: In characteristic 0, x ↦ x^p is never additive for p ≥ 2.
lemma pow_not_additive_charZero (p : ℕ) (hp : 2 ≤ p) (R : Type) [CommRing R] [CharZero R] :
    ∃ x y : R, (x + y) ^ p ≠ x ^ p + y ^ p := by
  refine ⟨1, 1, ?_⟩
  intro h
  have h1 : ((2 ^ p : ℕ) : R) = ((2 : ℕ) : R) := by
    simpa [one_add_one_eq_two, Nat.cast_pow, Nat.cast_ofNat] using h
  have h2 : 2 ^ p = 2 := Nat.cast_injective h1
  have h3 : 4 ≤ 2 ^ p := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
  omega

-- Part 2a: Subterminality of ℚ in CommRing^op.
lemma subsingleton_rat_ringHom (R : Type) [CommRing R] : Subsingleton (ℚ →+* R) := by
  constructor
  intro f g
  ext q
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hinv_eq : f ((q.den : ℚ)⁻¹) = g ((q.den : ℚ)⁻¹) := by
    have hf : f ((q.den : ℚ)⁻¹) * f (q.den : ℚ) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hden, map_one]
    have hg : g (q.den : ℚ) * g ((q.den : ℚ)⁻¹) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hden, map_one]
    have hfg : f (q.den : ℚ) = g (q.den : ℚ) := by simp only [map_natCast]
    calc f ((q.den : ℚ)⁻¹)
        = f ((q.den : ℚ)⁻¹) * (g (q.den : ℚ) * g ((q.den : ℚ)⁻¹)) := by rw [hg, mul_one]
      _ = (f ((q.den : ℚ)⁻¹) * f (q.den : ℚ)) * g ((q.den : ℚ)⁻¹) := by rw [hfg, mul_assoc]
      _ = g ((q.den : ℚ)⁻¹) := by rw [hf, one_mul]
  have hq : q = (q.num : ℚ) * (q.den : ℚ)⁻¹ := by
    rw [← div_eq_mul_inv, Rat.num_div_den]
  rw [hq, map_mul, map_mul, map_intCast, map_intCast, hinv_eq]

-- Part 2b: Subterminal object has bijective diagonal.
lemma bijective_diag_of_subterminal (Obj : Type) (Hom : Obj → Obj → Type) (Q : Obj)
    (hQ : ∀ X, Subsingleton (Hom X Q)) (X : Obj) :
    Function.Bijective (fun f : Hom X Q => (f, f)) := by
  haveI := hQ X
  refine ⟨fun _ _ h => congrArg Prod.fst h, ?_⟩
  rintro ⟨f, g⟩
  exact ⟨f, Prod.ext rfl (Subsingleton.elim f g)⟩

-- Part 3: Inverse-limit perfection in characteristic p.
section PerfectionProof

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p]

private def perfAdd (x y : CharPPerfection R p) : CharPPerfection R p :=
  ⟨fun n => x.1 n + y.1 n, fun n => by
    rw [add_pow_char, x.2 n, y.2 n]⟩

private def perfMul (x y : CharPPerfection R p) : CharPPerfection R p :=
  ⟨fun n => x.1 n * y.1 n, fun n => by
    rw [mul_pow, x.2 n, y.2 n]⟩

private def perfNeg (x : CharPPerfection R p) : CharPPerfection R p :=
  ⟨fun n => -x.1 n, fun n => by
    have h := add_pow_char (p := p) (x.1 (n + 1)) (-x.1 (n + 1))
    rw [add_neg_cancel, zero_pow (Fact.out : p.Prime).ne_zero, x.2 n] at h
    exact eq_neg_of_add_eq_zero_right h.symm⟩

private def perfZero : CharPPerfection R p :=
  ⟨fun _ => 0, fun _ => zero_pow (Fact.out : p.Prime).ne_zero⟩

private def perfOne : CharPPerfection R p :=
  ⟨fun _ => 1, fun _ => one_pow p⟩

private def perfCommRing : CommRing (CharPPerfection R p) :=
  letI : Zero (CharPPerfection R p) := ⟨perfZero p R⟩
  letI : One (CharPPerfection R p) := ⟨perfOne p R⟩
  letI : Add (CharPPerfection R p) := ⟨perfAdd p R⟩
  letI : Mul (CharPPerfection R p) := ⟨perfMul p R⟩
  letI : Neg (CharPPerfection R p) := ⟨perfNeg p R⟩
  letI : Sub (CharPPerfection R p) := ⟨fun x y => perfAdd p R x (perfNeg p R y)⟩
  letI : SMul ℕ (CharPPerfection R p) := ⟨fun n a =>
    ⟨fun k => n • a.1 k, fun k => by
      have h : (n : R) ^ p = (n : R) := by
        induction n with
        | zero => simp [zero_pow (Fact.out : p.Prime).ne_zero]
        | succ m ih => rw [Nat.cast_succ, add_pow_char, ih, one_pow]
      simp only [nsmul_eq_mul, mul_pow, h, a.2 k]⟩⟩
  letI : SMul ℤ (CharPPerfection R p) := ⟨fun z a =>
    ⟨fun k => z • a.1 k, fun k => by
      have hnat : ∀ m : ℕ, ((m : R)) ^ p = (m : R) := by
        intro m
        induction m with
        | zero => simp [zero_pow (Fact.out : p.Prime).ne_zero]
        | succ m ih => rw [Nat.cast_succ, add_pow_char, ih, one_pow]
      have hint : (z : R) ^ p = (z : R) := by
        cases z with
        | ofNat m => simpa using hnat m
        | negSucc m =>
          have hsum := add_pow_char (p := p) ((m + 1 : ℕ) : R) (-((m + 1 : ℕ) : R))
          rw [add_neg_cancel, zero_pow (Fact.out : p.Prime).ne_zero, hnat (m + 1)] at hsum
          simpa [Int.cast_negSucc] using eq_neg_of_add_eq_zero_right hsum.symm
      simp only [zsmul_eq_mul, mul_pow, hint, a.2 k]⟩⟩
  letI : Pow (CharPPerfection R p) ℕ := ⟨fun a m =>
    ⟨fun k => a.1 k ^ m, fun k => by
      rw [← pow_mul, mul_comm, pow_mul, a.2 k]⟩⟩
  letI : NatCast (CharPPerfection R p) := ⟨fun n =>
    ⟨fun _ => (n : R), fun _ => by
      induction n with
      | zero => simp [zero_pow (Fact.out : p.Prime).ne_zero]
      | succ m ih => rw [Nat.cast_succ, add_pow_char, ih, one_pow]⟩⟩
  letI : IntCast (CharPPerfection R p) := ⟨fun z =>
    ⟨fun _ => (z : R), fun _ => by
      have hnat : ∀ m : ℕ, ((m : R)) ^ p = (m : R) := by
        intro m
        induction m with
        | zero => simp [zero_pow (Fact.out : p.Prime).ne_zero]
        | succ m ih => rw [Nat.cast_succ, add_pow_char, ih, one_pow]
      cases z with
      | ofNat m => simpa using hnat m
      | negSucc m =>
        have hsum := add_pow_char (p := p) ((m + 1 : ℕ) : R) (-((m + 1 : ℕ) : R))
        rw [add_neg_cancel, zero_pow (Fact.out : p.Prime).ne_zero, hnat (m + 1)] at hsum
        simpa [Int.cast_negSucc] using eq_neg_of_add_eq_zero_right hsum.symm⟩⟩
  Function.Injective.commRing (fun x : CharPPerfection R p => x.1) Subtype.val_injective
    rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => funext fun _ => (sub_eq_add_neg _ _).symm)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)

private lemma perf_pow_apply (x : CharPPerfection R p) (k n : ℕ) :
    letI := perfCommRing p R
    (x ^ k).1 n = x.1 n ^ k := by
  letI := perfCommRing p R
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    rfl
  | succ k ih =>
    rw [pow_succ, pow_succ]
    change (x ^ k).1 n * x.1 n = x.1 n ^ k * x.1 n
    rw [ih]

private lemma perf_natCast_apply (m n : ℕ) :
    letI := perfCommRing p R
    ((m : CharPPerfection R p)).1 n = (m : R) := by
  letI := perfCommRing p R
  induction m with
  | zero =>
    rw [Nat.cast_zero, Nat.cast_zero]
    rfl
  | succ m ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    change ((m : CharPPerfection R p)).1 n + 1 = (m : R) + 1
    rw [ih]

lemma perfection_universal :
    ∃ (instCR : CommRing (CharPPerfection R p))
      (π : @RingHom (CharPPerfection R p) R instCR.toNonAssocSemiring _),
      (∀ x, π x = perfectionProj x) ∧
      @CharP (CharPPerfection R p) instCR.toAddMonoidWithOne p ∧
      Function.Bijective (fun x : CharPPerfection R p =>
        @HPow.hPow _ _ _ (@instHPow _ _ instCR.toMonoid.toPow) x p) ∧
      (∀ (A : Type) [CommRing A] [CharP A p],
        Function.Bijective (fun a : A => a ^ p) →
        Function.Bijective (fun (g : @RingHom A (CharPPerfection R p) _ instCR.toNonAssocSemiring) => π.comp g)) := by
  letI : CommRing (CharPPerfection R p) := perfCommRing p R
  let π : CharPPerfection R p →+* R :=
    { toFun := perfectionProj
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨perfCommRing p R, π, fun _ => rfl, ?_, ?_, ?_⟩
  · constructor
    intro m
    constructor
    · intro hm
      have h0 : ((m : CharPPerfection R p)).1 0 = 0 := congrArg (fun x => x.1 0) hm
      rw [perf_natCast_apply] at h0
      exact (CharP.cast_eq_zero_iff R p m).mp h0
    · intro hdiv
      apply Subtype.ext
      funext n
      rw [perf_natCast_apply]
      exact (CharP.cast_eq_zero_iff R p m).mpr hdiv
  · constructor
    · intro x y hxy
      apply Subtype.ext
      funext n
      have h1 : (x ^ p).1 (n + 1) = (y ^ p).1 (n + 1) := congrArg (fun z => z.1 (n + 1)) hxy
      rw [perf_pow_apply, perf_pow_apply, x.2 n, y.2 n] at h1
      exact h1
    · intro y
      let y' : CharPPerfection R p := ⟨fun n => y.1 (n + 1), fun n => y.2 (n + 1)⟩
      refine ⟨y', ?_⟩
      apply Subtype.ext
      funext n
      dsimp only
      rw [perf_pow_apply p R y' p n]
      exact y.2 n
  · intro A _ _ hA
    -- Let `e : A ≃+* A` be the Frobenius automorphism of A.
    let e : A ≃+* A := RingEquiv.ofBijective (frobenius A p) hA
    have he : ∀ a : A, e a = a ^ p := fun _ => rfl
    have he_inv : ∀ a : A, (e.symm a) ^ p = a := fun a => e.apply_symm_apply a
    constructor
    · intro g₁ g₂ hcomp
      ext a
      apply Subtype.ext
      funext n
      induction n generalizing a with
      | zero =>
        exact RingHom.congr_fun hcomp a
      | succ n ih =>
        have hstep : ((g₁ (e.symm a)).1 (n + 1)) ^ p = ((g₂ (e.symm a)).1 (n + 1)) ^ p := by
          rw [(g₁ (e.symm a)).2 n, (g₂ (e.symm a)).2 n]
          exact ih (e.symm a)
        -- Wait: we need `(g₁ a).1 (n + 1) = (g₂ a).1 (n + 1)`.
        -- Apply `ih` to `e.symm a` at index `n`, and note `(g₁ (e.symm a))^p = g₁ a`!
        have hg1 : (g₁ a).1 (n + 1) = (g₁ (e.symm a)).1 n := by
          have hpow : g₁ ((e.symm a) ^ p) = (g₁ (e.symm a)) ^ p := map_pow g₁ (e.symm a) p
          rw [he_inv] at hpow
          have hc := congrArg (fun z => z.1 (n + 1)) hpow
          rw [perf_pow_apply, (g₁ (e.symm a)).2 n] at hc
          exact hc
        have hg2 : (g₂ a).1 (n + 1) = (g₂ (e.symm a)).1 n := by
          have hpow : g₂ ((e.symm a) ^ p) = (g₂ (e.symm a)) ^ p := map_pow g₂ (e.symm a) p
          rw [he_inv] at hpow
          have hc := congrArg (fun z => z.1 (n + 1)) hpow
          rw [perf_pow_apply, (g₂ (e.symm a)).2 n] at hc
          exact hc
        rw [hg1, hg2]
        exact ih (e.symm a)
    · intro f
      let g : A →+* CharPPerfection R p :=
        { toFun := fun a => ⟨fun n => f ((e.symm^[n]) a), fun n => by
            rw [← map_pow, Function.iterate_succ_apply', he_inv]⟩
          map_one' := Subtype.ext (funext fun n => by
            have h1 : (e.symm^[n]) (1 : A) = 1 := by
              induction n with
              | zero => rfl
              | succ n ih => rw [Function.iterate_succ_apply', ih, map_one]
            change f ((e.symm^[n]) 1) = 1
            rw [h1, map_one])
          map_mul' := fun a b => Subtype.ext (funext fun n => by
            have hm : (e.symm^[n]) (a * b) = (e.symm^[n]) a * (e.symm^[n]) b := by
              induction n with
              | zero => rfl
              | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                  Function.iterate_succ_apply', ih, map_mul]
            change f ((e.symm^[n]) (a * b)) = f ((e.symm^[n]) a) * f ((e.symm^[n]) b)
            rw [hm, map_mul])
          map_zero' := Subtype.ext (funext fun n => by
            have h0 : (e.symm^[n]) (0 : A) = 0 := by
              induction n with
              | zero => rfl
              | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]
            change f ((e.symm^[n]) 0) = 0
            rw [h0, map_zero])
          map_add' := fun a b => Subtype.ext (funext fun n => by
            have ha : (e.symm^[n]) (a + b) = (e.symm^[n]) a + (e.symm^[n]) b := by
              induction n with
              | zero => rfl
              | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                  Function.iterate_succ_apply', ih, map_add]
            change f ((e.symm^[n]) (a + b)) = f ((e.symm^[n]) a) + f ((e.symm^[n]) b)
            rw [ha, map_add]) }
      refine ⟨g, ?_⟩
      ext a
      rfl

end PerfectionProof

-- Part 4a: Explicit perfect integral domain of characteristic p with a nonzero non-unit.
section PerfectDomain

variable (p : ℕ) [Fact p.Prime]

/-- Additive submonoid `ℕ[1/p] ⊆ ℚ` of nonnegative `p`-adic rationals. -/
private def pDivisibleNonneg (p : ℕ) [Fact p.Prime] : AddSubmonoid ℚ where
  carrier := { q : ℚ | 0 ≤ q ∧ ∃ k m : ℕ, q = (m : ℚ) / (p : ℚ) ^ k }
  zero_mem' := ⟨le_refl 0, ⟨0, 0, by simp⟩⟩
  add_mem' := by
    rintro a b ⟨ha0, k₁, m₁, rfl⟩ ⟨hb0, k₂, m₂, rfl⟩
    refine ⟨add_nonneg ha0 hb0, k₁ + k₂, m₁ * p ^ k₂ + m₂ * p ^ k₁, ?_⟩
    have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    field_simp [hp]
    push_cast
    ring

private lemma pDivisibleNonneg_div_p (q : pDivisibleNonneg p) :
    (q.1 / (p : ℚ)) ∈ pDivisibleNonneg p := by
  rcases q.2 with ⟨hq0, k, m, hq⟩
  have hp_pos : (0 : ℚ) < (p : ℚ) := by
    exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨div_nonneg hq0 hp_pos.le, k + 1, m, ?_⟩
  rw [hq, div_div, pow_succ]

private lemma pDivisibleNonneg_one_mem : (1 : ℚ) ∈ pDivisibleNonneg p :=
  ⟨by norm_num, ⟨0, 1, by simp⟩⟩

private lemma pDivisibleNonneg_nsmul_div (q : pDivisibleNonneg p) :
    p • (⟨q.1 / (p : ℚ), pDivisibleNonneg_div_p p q⟩ : pDivisibleNonneg p) = q := by
  apply Subtype.ext
  have hp_ne : (p : ℚ) ≠ 0 := by
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  change (p : ℕ) • (q.1 / (p : ℚ)) = q.1
  rw [nsmul_eq_mul]
  field_simp [hp_ne]

lemma exists_perfect_domain_with_nonunit :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : CharP R p) (t : R),
      Function.Bijective (fun x : R => x ^ p) ∧ t ≠ 0 ∧ ¬ IsUnit t := by
  let M := pDivisibleNonneg p
  let R := AddMonoidAlgebra (ZMod p) M
  let t : R := AddMonoidAlgebra.single ⟨1, pDivisibleNonneg_one_mem p⟩ (1 : ZMod p)
  have hchar : CharP R p := by
    have hcast : ∀ m : ℕ, (m : R) = AddMonoidAlgebra.single (0 : M) (m : ZMod p) := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, ih, Nat.cast_succ, AddMonoidAlgebra.single_add]
        rfl
    constructor
    intro n
    constructor
    · intro hn
      have h0 : ((n : R).coeff 0 : ZMod p) = 0 := by rw [hn]; rfl
      rw [hcast n] at h0
      simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h0
      exact (CharP.cast_eq_zero_iff (ZMod p) p n).mp h0
    · intro hdiv
      have h0 : (n : ZMod p) = 0 := (CharP.cast_eq_zero_iff (ZMod p) p n).mpr hdiv
      have hcast' : (n : R) = algebraMap (ZMod p) R (n : ZMod p) := by rw [map_natCast]
      rw [hcast', h0, map_zero]
  haveI : CharP R p := hchar
  haveI : IsDomain R := inferInstance
  refine ⟨R, inferInstance, inferInstance, inferInstance, t, ?_, ?_, ?_⟩
  · -- Frobenius is bijective on AddMonoidAlgebra (ZMod p) M
    constructor
    · -- Injective because R is a domain of char p
      intro x y hxy
      dsimp only at hxy
      have hsub : (x - y) ^ p = 0 := by
        have h := add_pow_char (p := p) x (-y)
        rw [← sub_eq_add_neg] at h
        have hneg : (-y) ^ p = -(y ^ p) := by
          have h0 := add_pow_char (p := p) y (-y)
          rw [add_neg_cancel, zero_pow (Fact.out : p.Prime).ne_zero] at h0
          exact eq_neg_of_add_eq_zero_right h0.symm
        rw [h, hneg, hxy, add_neg_cancel]
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
    · -- Surjective because every monomial single q c = (single (q/p) c)^p
      intro x
      have hsurj : ∀ f : M →₀ ZMod p, ∃ u : R, u ^ p = ⟨f⟩ := by
        intro f
        refine Finsupp.induction_linear f ?_ ?_ ?_
        · refine ⟨0, ?_⟩
          rw [zero_pow (Fact.out : p.Prime).ne_zero]
          rfl
        · rintro a b ⟨u, hu⟩ ⟨v, hv⟩
          refine ⟨u + v, ?_⟩
          rw [add_pow_char, hu, hv]
          rfl
        · intro q c
          let q' : M := ⟨q.1 / (p : ℚ), pDivisibleNonneg_div_p p q⟩
          refine ⟨AddMonoidAlgebra.single q' c, ?_⟩
          rw [AddMonoidAlgebra.single_pow, pDivisibleNonneg_nsmul_div, ZMod.pow_card]
          rfl
      exact hsurj x.coeff
  · -- t ≠ 0
    intro ht
    have h1 : (t.coeff ⟨1, pDivisibleNonneg_one_mem p⟩ : ZMod p) = 0 := by
      rw [ht]; rfl
    simp only [t, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h1
    exact one_ne_zero h1
  · -- ¬ IsUnit t via augmentation homomorphism R →+* ZMod p
    intro hu
    letI : DecidableEq M := Classical.decEq M
    let f : Multiplicative M →* ZMod p :=
      { toFun := fun q => if Multiplicative.toAdd q = 0 then 1 else 0
        map_one' := by simp
        map_mul' := fun a b => by
          have ha0 : (0 : ℚ) ≤ (Multiplicative.toAdd a).1 := (Multiplicative.toAdd a).2.1
          have hb0 : (0 : ℚ) ≤ (Multiplicative.toAdd b).1 := (Multiplicative.toAdd b).2.1
          by_cases ha : Multiplicative.toAdd a = 0 <;> by_cases hb : Multiplicative.toAdd b = 0
          · simp [ha, hb]
          · simp [ha, hb]
          · simp [ha, hb]
          · have hab : Multiplicative.toAdd a + Multiplicative.toAdd b ≠ 0 := by
              intro h
              have hsum : (Multiplicative.toAdd a).1 + (Multiplicative.toAdd b).1 = 0 :=
                congrArg Subtype.val h
              have ha_eq : (Multiplicative.toAdd a).1 = 0 := by linarith
              exact ha (Subtype.ext ha_eq)
            simp [ha, hb, hab] }
    let aug : R →+* ZMod p := (AddMonoidAlgebra.lift (ZMod p) (ZMod p) M f).toRingHom
    have hu' : IsUnit (aug t) := hu.map aug
    have h0 : aug t = 0 := by
      change (AddMonoidAlgebra.lift (ZMod p) (ZMod p) M f)
        (AddMonoidAlgebra.single (⟨1, pDivisibleNonneg_one_mem p⟩ : M) (1 : ZMod p)) = 0
      rw [AddMonoidAlgebra.lift_apply, AddMonoidAlgebra.coeff_single]
      rw [Finsupp.sum_single_index (by simp)]
      simp only [smul_eq_mul, one_mul, f, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
      rw [if_neg]
      intro h
      have hval : (1 : ℚ) = 0 := congrArg Subtype.val h
      norm_num at hval
    rw [h0] at hu'
    exact not_isUnit_zero hu'

end PerfectDomain

-- Part 4b: Distinct untilt ideals in W(R) and Frobenius action.
section WittUntilt

variable (p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] [IsDomain R] [CharP R p]

private lemma map_frobenius_untiltElem (t : R) (n : ℕ) :
    WittVector.map (frobenius R p) (untiltElem p t n) = untiltElem p t (n + 1) := by
  unfold untiltElem
  rw [map_add, map_natCast, WittVector.map_teichmuller]
  congr 2
  change (t ^ (p ^ n)) ^ p = t ^ (p ^ (n + 1))
  rw [← pow_mul, ← pow_succ]

private lemma untiltElem_not_mem_span_of_lt (t : R) (ht0 : t ≠ 0) (htu : ¬ IsUnit t)
    {m n : ℕ} (hmn : m < n) :
    untiltElem p t n ∉ Ideal.span ({untiltElem p t m} : Set (WittVector p R)) := by
  rw [Ideal.mem_span_singleton]
  rintro ⟨u, hu⟩
  -- Compare coeff 0 using WittVector.constantCoeff
  have h0 := congrArg (WittVector.constantCoeff (p := p)) hu
  have hc_elem : ∀ k : ℕ, WittVector.constantCoeff (untiltElem p t k) = t ^ (p ^ k) := by
    intro k
    unfold untiltElem
    rw [map_add, map_natCast, CharP.cast_eq_zero R p, zero_add]
    exact WittVector.teichmuller_coeff_zero p (t ^ (p ^ k))
  rw [map_mul, hc_elem n, hc_elem m] at h0
  have hpm_lt : p ^ m < p ^ n := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hmn
  have hpow_split : t ^ (p ^ n) = t ^ (p ^ m) * t ^ (p ^ n - p ^ m) := by
    rw [← pow_add, Nat.add_sub_of_le hpm_lt.le]
  have hu0 : u.coeff 0 = t ^ (p ^ n - p ^ m) := by
    have htm_ne : t ^ (p ^ m) ≠ 0 := pow_ne_zero _ ht0
    have h0' : t ^ (p ^ m) * t ^ (p ^ n - p ^ m) = t ^ (p ^ m) * u.coeff 0 := by
      simpa [hpow_split, WittVector.constantCoeff_apply] using h0
    exact (mul_left_cancel₀ htm_ne h0').symm
  -- Decompose u = [u₀] + V(v) since (u - [u₀]).coeff 0 = 0
  set u₀ : R := u.coeff 0
  have hdiff0 : (u - WittVector.teichmuller p u₀).coeff 0 = 0 := by
    change WittVector.constantCoeff (u - WittVector.teichmuller p u₀) = 0
    rw [map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero, sub_self]
  obtain ⟨v, hv⟩ : ∃ v : WittVector p R, WittVector.verschiebung v = u - WittVector.teichmuller p u₀ := by
    refine ⟨WittVector.mk' (fun k => (u - WittVector.teichmuller p u₀).coeff (k + 1)), ?_⟩
    ext k
    cases k with
    | zero =>
      rw [WittVector.verschiebung_coeff_zero, hdiff0]
    | succ k =>
      rw [WittVector.verschiebung_coeff_succ]
  have hu_eq : u = WittVector.teichmuller p u₀ + WittVector.verschiebung v := by
    linear_combination -hv
  -- Express (p : 𝕎 R) = V 1 in char p
  have hp_eq : (p : WittVector p R) = WittVector.verschiebung 1 := by
    simpa [map_one, one_mul] using (WittVector.verschiebung_frobenius (1 : WittVector p R)).symm
  -- Rewrite hu using u = [u₀] + V v and p = V 1
  set a : R := t ^ (p ^ m)
  have hprod :
      (WittVector.verschiebung 1 + WittVector.teichmuller p a) *
        (WittVector.teichmuller p u₀ + WittVector.verschiebung v) =
      WittVector.teichmuller p (a * u₀) +
        WittVector.verschiebung (WittVector.frobenius (WittVector.teichmuller p u₀) +
          (p : WittVector p R) * v + WittVector.frobenius (WittVector.teichmuller p a) * v) := by
    have hV_mul : ∀ x y : WittVector p R,
        WittVector.verschiebung x * y = WittVector.verschiebung (x * WittVector.frobenius y) :=
      fun x y => (WittVector.verschiebung_mul_frobenius x y).symm
    have hmul_V : ∀ x y : WittVector p R,
        x * WittVector.verschiebung y = WittVector.verschiebung (WittVector.frobenius x * y) := by
      intro x y
      rw [mul_comm, hV_mul, mul_comm]
    have hV1_Vv : WittVector.verschiebung (1 : WittVector p R) * WittVector.verschiebung v =
        WittVector.verschiebung ((p : WittVector p R) * v) := by
      rw [← hp_eq, hmul_V, map_natCast]
    have hteich_mul : WittVector.teichmuller p a * WittVector.teichmuller p u₀ =
        WittVector.teichmuller p (a * u₀) :=
      ((WittVector.teichmuller p).map_mul a u₀).symm
    calc
      (WittVector.verschiebung 1 + WittVector.teichmuller p a) *
          (WittVector.teichmuller p u₀ + WittVector.verschiebung v)
          = WittVector.verschiebung 1 * WittVector.teichmuller p u₀ +
            WittVector.verschiebung 1 * WittVector.verschiebung v +
            WittVector.teichmuller p a * WittVector.teichmuller p u₀ +
            WittVector.teichmuller p a * WittVector.verschiebung v := by ring
      _ = WittVector.verschiebung (1 * WittVector.frobenius (WittVector.teichmuller p u₀)) +
            WittVector.verschiebung ((p : WittVector p R) * v) +
            WittVector.teichmuller p (a * u₀) +
            WittVector.verschiebung (WittVector.frobenius (WittVector.teichmuller p a) * v) := by
            rw [hV_mul, hV1_Vv, hteich_mul, hmul_V]
      _ = WittVector.teichmuller p (a * u₀) +
            (WittVector.verschiebung (WittVector.frobenius (WittVector.teichmuller p u₀)) +
              WittVector.verschiebung ((p : WittVector p R) * v) +
              WittVector.verschiebung (WittVector.frobenius (WittVector.teichmuller p a) * v)) := by
            rw [one_mul]; ring
      _ = WittVector.teichmuller p (a * u₀) +
            WittVector.verschiebung (WittVector.frobenius (WittVector.teichmuller p u₀) +
              (p : WittVector p R) * v + WittVector.frobenius (WittVector.teichmuller p a) * v) := by
            rw [← map_add, ← map_add]
  have hVeq : WittVector.verschiebung (1 : WittVector p R) =
      WittVector.verschiebung (WittVector.frobenius (WittVector.teichmuller p u₀) +
        (p : WittVector p R) * v + WittVector.frobenius (WittVector.teichmuller p a) * v) := by
    have hu' : WittVector.verschiebung 1 + WittVector.teichmuller p (t ^ (p ^ n)) =
        WittVector.teichmuller p (a * u₀) +
          WittVector.verschiebung (WittVector.frobenius (WittVector.teichmuller p u₀) +
            (p : WittVector p R) * v + WittVector.frobenius (WittVector.teichmuller p a) * v) := by
      have htmp := hu
      unfold untiltElem at htmp
      rw [hp_eq, hu_eq, hprod] at htmp
      exact htmp
    have hau : a * u₀ = t ^ (p ^ n) := by
      rw [hu0]
      exact hpow_split.symm
    rw [hau] at hu'
    linear_combination hu'
  have h1eq : (1 : WittVector p R) =
      WittVector.frobenius (WittVector.teichmuller p u₀) +
        (p : WittVector p R) * v + WittVector.frobenius (WittVector.teichmuller p a) * v := by
    ext k
    have hkc := congrArg (fun x : WittVector p R => x.coeff (k + 1)) hVeq
    rw [WittVector.verschiebung_coeff_succ, WittVector.verschiebung_coeff_succ] at hkc
    exact hkc
  -- Apply constantCoeff to both sides
  have h1c := congrArg (WittVector.constantCoeff (p := p)) h1eq
  have hfrob0 : ∀ x : WittVector p R,
      WittVector.constantCoeff (WittVector.frobenius x) = (WittVector.constantCoeff x) ^ p := by
    intro x
    rw [WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
        WittVector.coeff_frobenius_charP]
  simp only [map_one, map_add, map_mul, map_natCast, CharP.cast_eq_zero R p, zero_mul, add_zero,
    hfrob0, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero] at h1c
  -- Now 1 = u₀^p + a^p * v.coeff 0, and t divides both u₀^p and a^p!
  have hdvd_u0 : t ∣ u₀ ^ p := by
    rw [hu0]
    exact dvd_pow (dvd_pow_self t (Nat.sub_ne_zero_of_lt hpm_lt)) (Fact.out : p.Prime).ne_zero
  have hdvd_a : t ∣ a ^ p := by
    exact dvd_pow (dvd_pow_self t (pow_ne_zero m (Fact.out : p.Prime).ne_zero))
      (Fact.out : p.Prime).ne_zero
  have hdvd_one : t ∣ (1 : R) := by
    rw [h1c]
    exact dvd_add hdvd_u0 (dvd_mul_of_dvd_left hdvd_a _)
  exact htu (isUnit_of_dvd_one hdvd_one)

lemma untilt_ideals_injective (t : R) (ht0 : t ≠ 0) (htu : ¬ IsUnit t) :
    Function.Injective (fun n : ℕ => Ideal.span ({untiltElem p t n} : Set (WittVector p R))) := by
  intro m n hmn
  dsimp only at hmn
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : untiltElem p t n ∈ Ideal.span ({untiltElem p t m} : Set (WittVector p R)) := by
      rw [hmn]
      exact Ideal.subset_span rfl
    exact untiltElem_not_mem_span_of_lt p t ht0 htu hlt hmem
  · have hmem : untiltElem p t m ∈ Ideal.span ({untiltElem p t n} : Set (WittVector p R)) := by
      rw [← hmn]
      exact Ideal.subset_span rfl
    exact untiltElem_not_mem_span_of_lt p t ht0 htu hgt hmem

end WittUntilt

end OMA.S_mo_372489.Proof

theorem OMA.solution : type_of% @OMA.S_mo_372489.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p _ R _ _
    exact OMA.S_mo_372489.Proof.frobenius_ringHom p R
  · intro p hp R _ _
    exact OMA.S_mo_372489.Proof.pow_not_additive_charZero p hp R
  · intro R _
    exact OMA.S_mo_372489.Proof.subsingleton_rat_ringHom R
  · intro Obj Hom Q hQ X
    exact OMA.S_mo_372489.Proof.bijective_diag_of_subterminal Obj Hom Q hQ X
  · intro p _ R _ _
    exact OMA.S_mo_372489.Proof.perfection_universal p R
  · intro p _
    refine ⟨OMA.S_mo_372489.Proof.exists_perfect_domain_with_nonunit p, ?_⟩
    intro R _ _ _ t ht0 htu
    have hinj := OMA.S_mo_372489.Proof.untilt_ideals_injective p t ht0 htu
    refine ⟨fun n => OMA.S_mo_372489.Proof.map_frobenius_untiltElem p t n, hinj, ?_⟩
    intro hsurj
    let I₀ : Set.range (fun n : ℕ => Ideal.span ({OMA.S_mo_372489.untiltElem p t n} : Set (WittVector p R))) :=
      ⟨Ideal.span {OMA.S_mo_372489.untiltElem p t 0}, ⟨0, rfl⟩⟩
    let I₁ : Set.range (fun n : ℕ => Ideal.span ({OMA.S_mo_372489.untiltElem p t n} : Set (WittVector p R))) :=
      ⟨Ideal.span {OMA.S_mo_372489.untiltElem p t 1}, ⟨1, rfl⟩⟩
    obtain ⟨I, hI⟩ := hsurj (I₀, I₁)
    have h01 : I₀ = I₁ := (congrArg Prod.fst hI).symm.trans (congrArg Prod.snd hI)
    have h01' : Ideal.span ({OMA.S_mo_372489.untiltElem p t 0} : Set (WittVector p R)) =
        Ideal.span ({OMA.S_mo_372489.untiltElem p t 1} : Set (WittVector p R)) :=
      congrArg Subtype.val h01
    exact Nat.zero_ne_one (hinj h01')
