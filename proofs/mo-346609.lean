import OMAStatements.S_mo_346609
import Mathlib

namespace OMA_Helpers
open TensorProduct Coalgebra OMA.S_mo_346609

section gen
variable {R A : Type} [CommRing R] [CommRing A] [HopfAlgebra R A]

lemma cot_eq {x y : A} (hx : x ∈ aug R A) (hy : y ∈ aug R A) (h : x - y ∈ (aug R A) ^ 2) :
    (aug R A).toCotangent ⟨x, hx⟩ = (aug R A).toCotangent ⟨y, hy⟩ :=
  (Ideal.toCotangent_eq _).2 h

lemma mem_aug {a : A} : a ∈ aug R A ↔ counit (R := R) a = 0 := by
  rw [RingHom.mem_ker, Bialgebra.counitAlgHom_apply]

lemma sub_mem_aug (a : A) : a - algebraMap R A (counit a) ∈ aug R A := by
  rw [mem_aug, map_sub, Bialgebra.counit_algebraMap, sub_self]

lemma HT_eq (g : GroupLike R A) : HT R A g = diffOne R A g.val := by
  unfold HT diffOne
  congr 2
  rw [g.isGroupLikeElem_val.counit_eq_one, map_one]

lemma diffOne_add (a b : A) : diffOne R A (a + b) = diffOne R A a + diffOne R A b := by
  unfold diffOne
  rw [← map_add]
  congr 2
  simp only [map_add]
  ring

lemma diffOne_smul (r : R) (a : A) : diffOne R A (r • a) = r • diffOne R A a := by
  rw [← algebraMap_smul A r (diffOne R A a)]
  unfold diffOne
  rw [← map_smul]
  congr 2
  simp only [Algebra.smul_def, Bialgebra.counit_mul, Bialgebra.counit_algebraMap, map_mul,
    Algebra.algebraMap_self, RingHom.id_apply]
  ring

lemma diffOne_mul (a b : A) :
    diffOne R A (a * b) = a • diffOne R A b + b • diffOne R A a := by
  unfold diffOne
  rw [← map_smul, ← map_smul, ← map_add]
  refine cot_eq _ _ ?_
  have := Ideal.mul_mem_mul (sub_mem_aug (R := R) a) (sub_mem_aug (R := R) b)
  rw [← pow_two] at this
  convert neg_mem this using 1
  simp only [Bialgebra.counit_mul, map_mul, smul_eq_mul, Submodule.coe_smul]
  ring

lemma smul_eq (a : A) (h : counit (R := R) a = 1) (x : omega R A) : a • x = x := by
  have h1 : a - 1 ∈ aug R A := by rw [mem_aug, map_sub, h, Bialgebra.counit_one, sub_self]
  have := Ideal.Cotangent.smul_eq_zero_of_mem h1 x
  rwa [sub_smul, one_smul, sub_eq_zero] at this

lemma HT_mul (g h : GroupLike R A) : HT R A (g * h) = HT R A g + HT R A h := by
  rw [HT_eq, HT_eq, HT_eq, GroupLike.val_mul, diffOne_mul,
    smul_eq _ g.isGroupLikeElem_val.counit_eq_one, smul_eq _ h.isGroupLikeElem_val.counit_eq_one,
    add_comm]

lemma HT_one : HT R A 1 = 0 := by
  have := HT_mul (1 : GroupLike R A) 1
  rwa [one_mul, left_eq_add] at this

lemma HT_pow (g : GroupLike R A) (k : ℕ) : HT R A (g ^ k) = (k : R) • HT R A g := by
  induction k with
  | zero => rw [pow_zero, HT_one, Nat.cast_zero, zero_smul]
  | succ k ih => rw [pow_succ, HT_mul, ih, Nat.cast_succ, add_smul, one_smul]

lemma diffOne_surj (x : omega R A) : ∃ a : A, diffOne R A a = x := by
  obtain ⟨⟨a, ha⟩, rfl⟩ := Ideal.toCotangent_surjective _ x
  refine ⟨a, ?_⟩
  unfold diffOne
  congr 2
  rw [mem_aug.1 ha, map_zero, sub_zero]

noncomputable def der : Derivation R A (omega R A) :=
  Derivation.mk' { toFun := diffOne R A, map_add' := diffOne_add, map_smul' := diffOne_smul }
    diffOne_mul

end gen

/-- pushing forward along an algebra map compatible with counits. -/
lemma push {R S A B : Type} [CommRing R] [CommRing S] [Algebra R S] [CommRing A] [CommRing B]
    [HopfAlgebra R A] [HopfAlgebra S B] [Algebra R B] [IsScalarTower R S B] (f : A →ₐ[R] B)
    (hf : ∀ a, counit (R := S) (f a) = algebraMap R S (counit (R := R) a)) :
    ∃ φ : omega R A →ₗ[R] omega S B, ∀ a, φ (diffOne R A a) = diffOne S B (f a) := by
  refine ⟨Ideal.mapCotangent _ _ f ?_, ?_⟩
  · intro a ha
    rw [Ideal.mem_comap, mem_aug, hf, mem_aug.1 ha, map_zero]
  · intro a
    unfold diffOne
    rw [Ideal.mapCotangent_toCotangent]
    congr 2
    rw [map_sub, hf, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]

section bc
variable {R S A : Type} [CommRing R] [CommRing S] [Algebra R S] [CommRing A] [HopfAlgebra R A]

lemma counit_bc (a : A) :
    counit (R := S) ((1 : S) ⊗ₜ[R] a) = algebraMap R S (counit (R := R) a) := by
  simp [Algebra.algebraMap_eq_smul_one]

lemma gl_bc (g : GroupLike R A) : IsGroupLikeElem S ((1 : S) ⊗ₜ[R] g.val) where
  counit_eq_one := by rw [counit_bc, g.isGroupLikeElem_val.counit_eq_one, map_one]
  comul_eq_tmul_self := by
    rw [TensorProduct.comul_tmul, g.isGroupLikeElem_val.comul_eq_tmul_self]
    simp

noncomputable def bcHom : GroupLike R A →* GroupLike S (S ⊗[R] A) where
  toFun g := ⟨1 ⊗ₜ g.val, gl_bc g⟩
  map_one' := by apply GroupLike.val_injective; rfl
  map_mul' g h := by
    apply GroupLike.val_injective
    simp
end bc

section mu
variable (R : Type) [CommRing R] (n : ℕ)

noncomputable def psi : ZMod n →+ R ⧸ Ideal.span {(n : R)} :=
  ZMod.lift n ⟨Int.castAddHom _, by
    have : ((n : R) : R ⧸ Ideal.span {(n : R)}) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    simpa using this⟩

lemma psi_one : psi R n 1 = 1 := by
  have := ZMod.lift_coe n (A := R ⧸ Ideal.span {(n : R)}) ⟨Int.castAddHom _, by
    have : ((n : R) : R ⧸ Ideal.span {(n : R)}) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    simpa using this⟩ 1
  simpa [psi] using this

noncomputable def F : MonoidAlgebra R (Multiplicative (ZMod n)) →ₐ[R]
    DualNumber (R ⧸ Ideal.span {(n : R)}) :=
  MonoidAlgebra.lift R _ _
    { toFun := fun k => 1 + TrivSqZeroExt.inr (psi R n k.toAdd)
      map_one' := by simp
      map_mul' := fun a b => by
        ext <;> simp [add_comm] }

lemma F_fst (x : MonoidAlgebra R (Multiplicative (ZMod n))) :
    (F R n x).fst = algebraMap R _ (counit (R := R) x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single a r =>
    simp [F, MonoidAlgebra.lift_single, Algebra.smul_def]
    rfl

lemma F_sq {x : MonoidAlgebra R (Multiplicative (ZMod n))}
    (hx : x ∈ (aug R (MonoidAlgebra R (Multiplicative (ZMod n)))) ^ 2) : F R n x = 0 := by
  have : (aug R (MonoidAlgebra R (Multiplicative (ZMod n)))) ^ 2 ≤ RingHom.ker (F R n) := by
    rw [pow_two, Ideal.mul_le]
    intro a ha b hb
    have h1 := F_fst R n a
    have h2 := F_fst R n b
    rw [mem_aug.1 ha, map_zero] at h1
    rw [mem_aug.1 hb, map_zero] at h2
    rw [RingHom.mem_ker, map_mul]
    ext <;> simp [h1, h2]
  exact this hx

lemma mu_ann (r : R) : r • HT R _ (muChar R n) = 0 ↔ (n : R) ∣ r := by
  constructor
  · intro h
    rw [← algebraMap_smul (MonoidAlgebra R (Multiplicative (ZMod n))) r] at h
    unfold HT at h
    rw [← map_smul, Ideal.toCotangent_eq_zero] at h
    have h2 := congrArg TrivSqZeroExt.snd (F_sq R n h)
    have h3 : (F R n (muChar R n).val) = 1 + TrivSqZeroExt.inr 1 := by
      rw [← psi_one]
      exact MonoidAlgebra.lift_of _ _
    simp only [Submodule.coe_smul, smul_eq_mul, map_mul, map_sub, map_one, h3,
      AlgHom.commutes] at h2
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    simpa [TrivSqZeroExt.algebraMap_eq_inl'] using h2
  · rintro ⟨s, rfl⟩
    have : (muChar R n) ^ n = 1 := by
      apply GroupLike.val_injective
      change (MonoidAlgebra.of R _ (Multiplicative.ofAdd (1 : ZMod n))) ^ n = 1
      have h0 : (Multiplicative.ofAdd (1 : ZMod n)) ^ n = 1 := by
        rw [← ofAdd_nsmul]
        simp
      rw [← map_pow, h0, map_one]
    rw [mul_comm, mul_smul, ← HT_pow, this, HT_one, smul_zero]

noncomputable def chi : ZMod n →+ omega R (MonoidAlgebra R (Multiplicative (ZMod n))) where
  toFun z := HT R _ ⟨MonoidAlgebra.of R _ (Multiplicative.ofAdd z),
    MonoidAlgebra.isGroupLikeElem_of _⟩
  map_zero' := HT_one
  map_add' a b := by
    rw [← HT_mul]
    congr 1
    apply GroupLike.val_injective
    exact map_mul (MonoidAlgebra.of R _) (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)

lemma mu_gen (x : omega R (MonoidAlgebra R (Multiplicative (ZMod n)))) :
    ∃ r : R, x = r • HT R _ (muChar R n) := by
  obtain ⟨a, rfl⟩ := diffOne_surj x
  induction a using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by rw [zero_smul]; exact (der (R := R)).map_zero⟩
  | add x y hx hy =>
    obtain ⟨r, hr⟩ := hx
    obtain ⟨s, hs⟩ := hy
    exact ⟨r + s, by rw [diffOne_add, hr, hs, add_smul]⟩
  | single a r =>
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective a.toAdd
    have h1 : chi R n a.toAdd = (k : R) • HT R _ (muChar R n) := by
      rw [← hk, ← zsmul_one, map_zsmul, Int.cast_smul_eq_zsmul]
      rfl
    have h2 : chi R n a.toAdd = diffOne R _ (MonoidAlgebra.of R _ a) := HT_eq _
    refine ⟨r * k, ?_⟩
    rw [mul_smul, ← h1, h2, ← diffOne_smul]
    congr 1
    simp
end mu
end OMA_Helpers

open OMA_Helpers OMA.S_mo_346609 TensorProduct Coalgebra in
theorem OMA.solution : type_of% @OMA.S_mo_346609.main := by
  refine ⟨?_, fun R _ n => ⟨mu_gen R n, mu_ann R n⟩⟩
  intro R A _ _ _
  refine ⟨HT_mul, ⟨(der (R := R) (A := A)).liftKaehlerDifferential, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x
    obtain ⟨a, rfl⟩ := diffOne_surj x
    exact ⟨KaehlerDifferential.D R A a, Derivation.liftKaehlerDifferential_comp_D _ _⟩
  · intro a
    exact Derivation.liftKaehlerDifferential_comp_D _ _
  · intro g
    rw [map_smul, Derivation.liftKaehlerDifferential_comp_D,
      smul_eq _ (g⁻¹).isGroupLikeElem_val.counit_eq_one, HT_eq]
    rfl
  · intro B _ _ f
    obtain ⟨φ, hφ⟩ := push (S := R) (f : A →ₐ[R] B) (fun a => by simp)
    refine ⟨φ, hφ, fun g => ?_⟩
    rw [HT_eq, HT_eq, hφ]
    rfl
  · intro S _ _
    obtain ⟨β, hβ⟩ := push (S := S) (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A)
      (fun a => counit_bc a)
    refine ⟨bcHom, β, fun g => rfl, hβ, fun g => ?_⟩
    rw [HT_eq, HT_eq, hβ]
    rfl
