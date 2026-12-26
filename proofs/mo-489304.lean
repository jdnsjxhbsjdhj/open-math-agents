import OMAStatements.S_mo_489304
import Mathlib

namespace OMA_Helpers
open Polynomial OMA.S_mo_489304

lemma dim_ge {A S : Type} [CommRing A] [CommRing S] (f : A →+* S) (hf : f.IsIntegral) :
    ringKrullDim S ≤ ringKrullDim A := by
  letI := f.toAlgebra
  refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap f) ?_
  intro I J h
  have h' : I.asIdeal < J.asIdeal := h
  obtain ⟨hle, x, hxJ, hxI⟩ := SetLike.lt_iff_le_and_exists.mp h'
  exact Ideal.comap_lt_comap_of_integral_mem_sdiff (R := A) hle ⟨hxJ, hxI⟩ (hf x)

lemma dim_le {A : Type} [CommRing A] {I : Type} [Finite I] {S : I → Type} [∀ i, CommRing (S i)]
    (f : A →+* ∀ i, S i) (hf : f.IsIntegral) (hinj : Function.Injective f) (r : ℕ)
    (h : ∀ i, ringKrullDim (S i) ≤ r) : ringKrullDim A ≤ r := by
  refine iSup_le fun l => ?_
  obtain ⟨Q, hQ⟩ := hf.comap_surjective hinj l.head
  obtain ⟨i, q, hq⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq Q
  letI := ((Pi.evalRingHom S i).comp f).toAlgebra
  haveI : Algebra.IsIntegral A (S i) := ⟨fun x =>
    (hf.trans _ _ (RingHom.isIntegral_of_surjective (Pi.evalRingHom S i)
      (Function.surjective_eval i))) x⟩
  haveI : q.asIdeal.LiesOver (RelSeries.head l).asIdeal := ⟨by
    rw [← hQ, ← hq]; rfl⟩
  obtain ⟨L, hL, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l q.asIdeal
  rw [← hL]
  exact (le_iSup (fun L : LTSeries (PrimeSpectrum (S i)) => (L.length : WithBot ℕ∞)) L).trans (h i)

lemma extend_hom {p : ℕ} [Fact p.Prime] {A B : Type} [AddGroup A] [AddGroup B]
    (hA : ∀ x y : A, x + y = y + x) (hB : ∀ x y : B, x + y = y + x)
    (pA : ∀ x : A, p • x = 0) (pB : ∀ x : B, p • x = 0) (φ : A →+ B)
    (hφ : Function.Injective φ) (l : A →+ ZMod p) : ∃ m : B →+ ZMod p, m.comp φ = l := by
  letI : AddCommGroup A := { ‹AddGroup A› with add_comm := hA }
  letI : AddCommGroup B := { ‹AddGroup B› with add_comm := hB }
  letI : Module (ZMod p) A := AddCommGroup.zmodModule pA
  letI : Module (ZMod p) B := AddCommGroup.zmodModule pB
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (φ.toZModLinearMap p)
    (LinearMap.ker_eq_bot.mpr hφ)
  refine ⟨l.comp g.toAddMonoidHom, ?_⟩
  ext x
  exact congrArg l (LinearMap.congr_fun hg x)

lemma finrank_aux (p : ℕ) [Fact p.Prime] {A : Type} [AddCommGroup A] [Module (ZMod p) A]
    [Finite A] (s : ℕ) (h : Nat.card A = p ^ s) :
    Module.finrank (ZMod p) (A →+ ZMod p) = s := by
  haveI : Module.Finite (ZMod p) A := Module.Finite.of_finite
  haveI : Finite (A →+ ZMod p) := DFunLike.finite _
  haveI : Module.Finite (ZMod p) (A →+ ZMod p) := Module.Finite.of_finite
  have inj := Nat.pow_right_injective (Fact.out : p.Prime).two_le
  have h1 : Nat.card (A →+ ZMod p) = Nat.card (Module.Dual (ZMod p) A) :=
    Nat.card_congr (AddMonoidHom.toZModLinearMapEquiv p).toEquiv
  have h2 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := A)
  have h3 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := A →+ ZMod p)
  have h4 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Module.Dual (ZMod p) A)
  rw [Subspace.dual_finrank_eq, ← h2, h] at h4
  rw [h1, h4, Nat.card_zmod] at h3
  exact (inj h3).symm

lemma finrank_hom {p : ℕ} [Fact p.Prime] {A : Type} [i : AddGroup A] [Finite A]
    (hA : ∀ x y : A, x + y = y + x) (pA : ∀ x : A, p • x = 0) (s : ℕ) (h : Nat.card A = p ^ s) :
    Module.finrank (ZMod p) (A →+ ZMod p) = s :=
  letI j : AddCommGroup A := { i with add_comm := hA }
  @finrank_aux p _ A j (AddCommGroup.zmodModule pA) _ s h

lemma prod_hom {A B M : Type} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B] [CommMonoid M]
    (f : A →+ B) (hf : Function.Surjective f) (F : B → M) (k k' : ℕ)
    (h : Fintype.card A * k' = Fintype.card B * k) :
    (∏ a, F (f a)) ^ k' = (∏ b, F b) ^ k := by
  classical
  have hc : ∀ b, (Finset.univ.filter (fun a => f a = b)).card =
      (Finset.univ.filter (fun a => f a = 0)).card := fun b =>
    AddMonoidHom.card_fiber_eq_of_mem_range f (hf b) (hf 0)
  have h1 : ∏ a, F (f a) = (∏ b, F b) ^ (Finset.univ.filter (fun a => f a = 0)).card := by
    rw [← Finset.prod_fiberwise (s := Finset.univ) (g := f), ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [← hc b]
    refine Finset.prod_eq_pow_card fun a ha => ?_
    rw [(Finset.mem_filter.mp ha).2]
  have h2 : Fintype.card A = Fintype.card B * (Finset.univ.filter (fun a => f a = 0)).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (by simp)]
    simp [hc]
  rw [h1, ← pow_mul]
  congr 1
  rw [h2, mul_assoc] at h
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos h

lemma ea_comm {p : ℕ} {G : Type} [Group G] {E : Subgroup G} (h : IsElementaryAbelian p E)
    (x y : Additive E) : x + y = y + x :=
  Subtype.ext (h.1 _ x.toMul.2 _ y.toMul.2)

lemma ea_tors {p : ℕ} {G : Type} [Group G] {E : Subgroup G} (h : IsElementaryAbelian p E)
    (x : Additive E) : p • x = 0 :=
  Subtype.ext (h.2 _ x.toMul.2)

lemma dim_sym {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G] {E : Subgroup G}
    (h : IsElementaryAbelian p E) (s : ℕ) (hs : Nat.card E = p ^ s) :
    ringKrullDim (SymDual p E) = s := by
  have hf := finrank_hom (p := p) (ea_comm h) (ea_tors h) s hs
  haveI : Finite (DualGroup p E) := DFunLike.finite _
  haveI : Module.Finite (ZMod p) (DualGroup p E) := Module.Finite.of_finite
  have b := Module.finBasis (ZMod p) (DualGroup p E)
  rw [ringKrullDim_eq_of_ringEquiv (SymmetricAlgebra.equivMvPolynomial b).toRingEquiv,
    MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, Nat.card_fin, hf]
  simp

section
variable (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G]

abbrev Idx := {E : Subgroup G // IsElementaryAbelian p E}

noncomputable instance (E : Subgroup G) : Fintype (DualGroup p E) :=
  haveI : Finite (DualGroup p E) := DFunLike.finite _
  Fintype.ofFinite _

noncomputable instance : Fintype (Idx p G) := Fintype.ofFinite _

noncomputable def NN : ℕ := ∏ E : Idx p G, Fintype.card (DualGroup p E.1)

noncomputable def kk (E : Idx p G) : ℕ := NN p G / Fintype.card (DualGroup p E.1)

lemma kk_spec (E : Idx p G) : Fintype.card (DualGroup p E.1) * kk p G E = NN p G :=
  Nat.mul_div_cancel' (Finset.dvd_prod_of_mem _ (Finset.mem_univ E))

lemma NN_pos : 0 < NN p G := Finset.prod_pos fun _ _ => Fintype.card_pos

noncomputable def qq (E : Idx p G) : (SymDual p E.1)[X] :=
  (∏ w : DualGroup p E.1, (X - C (SymmetricAlgebra.ι (ZMod p) _ w))) ^ kk p G E

lemma qq_monic (E : Idx p G) : (qq p G E).Monic :=
  (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _).pow _

lemma qq_deg (E : Idx p G) : (qq p G E).natDegree = NN p G := by
  rw [qq, Monic.natDegree_pow (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _),
    natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  rw [mul_comm, kk_spec]

lemma qq_root (E : Idx p G) (w : DualGroup p E.1) :
    (qq p G E).eval (SymmetricAlgebra.ι (ZMod p) _ w) = 0 := by
  have hk : kk p G E ≠ 0 := by
    intro h
    have := kk_spec p G E
    rw [h] at this
    have := NN_pos p G
    omega
  rw [qq, eval_pow, eval_prod, Finset.prod_eq_zero (Finset.mem_univ w) (by simp), zero_pow hk]

lemma qq_compat (E E' : Idx p G) (g : G) (h : ∀ x ∈ E.1, g * x * g⁻¹ ∈ E'.1) :
    (qq p G E').map (restr p g E.1 E'.1 h).toRingHom = qq p G E := by
  have hs : Function.Surjective (dualMap p (conjHom g E.1 E'.1 h)).toAddMonoidHom := by
    intro l
    refine extend_hom (ea_comm E.2) (ea_comm E'.2) (ea_tors E.2) (ea_tors E'.2)
      (MonoidHom.toAdditive (conjHom g E.1 E'.1 h)) ?_ l
    intro x y hxy
    have h1 : g * (x.toMul : G) * g⁻¹ = g * (y.toMul : G) * g⁻¹ := congrArg Subtype.val hxy
    have h2 : x.toMul = y.toMul := Subtype.ext (mul_left_cancel (mul_right_cancel h1))
    exact h2
  have := prod_hom _ hs (fun w => (X - C (SymmetricAlgebra.ι (ZMod p) (DualGroup p E.1) w)))
    (kk p G E) (kk p G E') (by rw [kk_spec, kk_spec])
  rw [qq, qq, ← this, Polynomial.map_pow, Polynomial.map_prod]
  congr 1
  refine Finset.prod_congr rfl fun w _ => ?_
  simp [restr]

noncomputable def cc (i : ℕ) : limitRing p G :=
  ⟨fun E => (qq p G E).coeff i, fun E E' g h => by
    change restr p g E.1 E'.1 h ((qq p G E').coeff i) = (qq p G E).coeff i
    rw [← qq_compat p G E E' g h, coeff_map]; rfl⟩

lemma int_of_root (f : ∀ E : Idx p G, SymDual p E.1) (hf : ∀ E, (qq p G E).eval (f E) = 0) :
    IsIntegral (limitRing p G) f := by
  refine ⟨X ^ NN p G + ∑ i ∈ Finset.range (NN p G), C (cc p G i) * X ^ i, ?_, ?_⟩
  · refine monic_X_pow_add ?_
    refine (degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (by exact WithBot.bot_lt_coe _)]
    intro i hi
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast Finset.mem_range.mp hi)
  · funext E
    have h := hf E
    rw [eval_eq_sum_range, qq_deg, Finset.sum_range_succ, ← qq_deg p G E,
      (qq_monic p G E).coeff_natDegree, qq_deg, one_mul, add_comm] at h
    rw [eval₂_add, eval₂_finset_sum]
    simp only [eval₂_mul, eval₂_X_pow, eval₂_C, Pi.add_apply, Finset.sum_apply, Pi.mul_apply,
      Pi.pow_apply]
    exact h

lemma int_all : (algebraMap (limitRing p G) (∀ E : Idx p G, SymDual p E.1)).IsIntegral := by
  classical
  intro f
  change IsIntegral (limitRing p G) f
  rw [← Finset.univ_sum_single f]
  refine IsIntegral.sum _ fun E _ => ?_
  have h1 : IsIntegral (limitRing p G) (Pi.single E 1 : ∀ E : Idx p G, SymDual p E.1) := by
    refine ⟨X ^ 2 - X, ?_, ?_⟩
    · exact monic_X_pow_sub (degree_X_le.trans_lt (by norm_num))
    · simp [pow_two, ← Pi.single_mul]
  generalize f E = x
  induction x using SymmetricAlgebra.induction with
  | algebraMap r =>
    have : (Pi.single E (algebraMap (ZMod p) _ r) : ∀ E : Idx p G, SymDual p E.1) =
        algebraMap (limitRing p G) _ (algebraMap (ZMod p) _ r) * Pi.single E 1 := by
      funext F
      by_cases h : F = E
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    rw [this]
    exact isIntegral_algebraMap.mul h1
  | ι w =>
    refine int_of_root p G _ fun F => ?_
    by_cases h : F = E
    · subst h; simpa using qq_root p G F w
    · rw [Pi.single_eq_of_ne h]
      simpa using qq_root p G F 0
  | mul a b ha hb => rw [Pi.single_mul]; exact ha.mul hb
  | add a b ha hb => rw [Pi.single_add]; exact ha.add hb

end
end OMA_Helpers

open OMA_Helpers OMA.S_mo_489304 in
theorem OMA.solution : type_of% @OMA.S_mo_489304.main := by
  intro p _ G _ _ r ⟨E, hE, hr⟩ hmax
  refine le_antisymm ?_ ?_
  · refine dim_le _ (int_all p G) Subtype.val_injective r fun F => ?_
    obtain ⟨s, hs⟩ : ∃ s, Nat.card F.1 = p ^ s := by
      refine IsPGroup.iff_card.mp fun x => ⟨1, ?_⟩
      rw [pow_one]
      exact Subtype.ext (F.2.2 _ x.2)
    rw [dim_sym F.2 s hs]
    exact_mod_cast hmax F.1 s F.2 hs
  · rw [← dim_sym hE r hr]
    exact dim_ge ((Pi.evalRingHom (fun E : Idx p G => SymDual p E.1) ⟨E, hE⟩).comp
      (algebraMap (limitRing p G) _)) ((int_all p G).trans _ _
        (RingHom.isIntegral_of_surjective _ (Function.surjective_eval _)))
