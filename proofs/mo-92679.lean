import OMAStatements.S_mo_92679
import Mathlib

namespace OMA_Helpers
open WittVector OMA.S_mo_92679

section gen
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [IsAlgClosed k]

lemma cc_p : constantCoeff (p : WittVector p k) = 0 := by
  rw [map_natCast]; exact CharP.cast_eq_zero k p

lemma p_ne : (p : WittVector p k) ≠ 0 := WittVector.p_nonzero p k

lemma unit_of_cc {x : WittVector p k} (h : constantCoeff x ≠ 0) : IsUnit x :=
  WittVector.isUnit_of_coeff_zero_ne_zero x h

lemma p_jac : Ideal.span {(p : WittVector p k)} ≤ Ideal.jacobson ⊥ := by
  rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, Ideal.span_le, Set.singleton_subset_iff]
  intro h
  have := h.map (constantCoeff (p := p) (R := k))
  rw [cc_p] at this
  exact not_isUnit_zero this

section M
variable {M : Type} [AddCommGroup M] [Module (WittVector p k) M] [Module.Free (WittVector p k) M]
  [Module.Finite (WittVector p k) M]

lemma form_symm (D : Dieu p k M) (x y : M) : D.form x y = - D.form y x := by
  have h := D.form_self (x + y)
  simp only [map_add, LinearMap.add_apply, D.form_self, zero_add, add_zero] at h
  linear_combination h

lemma form_dvd (D : Dieu p k M) (y : M) (h : ∀ x, ∃ c, D.form y x = p * c) :
    ∃ z, y = (p : WittVector p k) • z := by
  choose c hc using h
  let g : M →ₗ[WittVector p k] WittVector p k :=
    { toFun := c
      map_add' := fun a b => by
        apply mul_left_cancel₀ (p_ne (p := p) (k := k))
        rw [mul_add, ← hc, ← hc, ← hc, map_add]
      map_smul' := fun a b => by
        apply mul_left_cancel₀ (p_ne (p := p) (k := k))
        rw [← hc, map_smul, hc]
        simp only [smul_eq_mul, RingHom.id_apply]; ring }
  obtain ⟨z, hz⟩ := D.form_perfect.2 g
  refine ⟨z, D.form_perfect.1 ?_⟩
  ext x
  rw [map_smul, hz, hc]; rfl

lemma part1 (D : Dieu p k M) (N : Submodule (WittVector p k) M) (hN : IsLift D N) (y : M) :
    y ∈ N ↔ ∀ x ∈ N, D.form x y = 0 := by
  refine ⟨fun hy x hx => hN.isotropic x hx y hy, ?_⟩
  let P : Submodule (WittVector p k) M :=
    { carrier := {y | ∀ x ∈ N, D.form x y = 0}
      add_mem' := fun {a b} ha hb x hx => by rw [map_add, ha x hx, hb x hx, add_zero]
      zero_mem' := fun x _ => map_zero _
      smul_mem' := fun c a ha x hx => by rw [map_smul, ha x hx, smul_zero] }
  suffices h : P ≤ N from fun hy => h hy
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := Ideal.span {(p : WittVector p k)})
    (IsNoetherian.noetherian P) p_jac ?_
  intro y hy
  have h1 : ∃ z, D.F y = (p : WittVector p k) • z := by
    apply form_dvd
    intro x
    obtain ⟨m, hm, w, hw⟩ := (hN.hodge (D.V x)).2 ⟨x, rfl⟩
    refine ⟨frobenius (D.form y w), ?_⟩
    rw [D.form_F, hw, map_add, map_smul, form_symm, hy m hm, neg_zero, zero_add, smul_eq_mul,
      map_mul, map_natCast]
  obtain ⟨z, hz⟩ := h1
  have h2 : y = D.V z := by
    have h3 : D.V (D.F y) = (p : WittVector p k) • D.V z := by
      rw [hz]
      have := D.V_smul (p : WittVector p k) z
      rwa [map_natCast] at this
    rw [D.V_F] at h3
    exact smul_right_injective M p_ne h3
  obtain ⟨m, hm, w, hw⟩ := (hN.hodge y).2 ⟨z, h2.symm⟩
  rw [hw]
  refine Submodule.add_mem_sup hm (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) ?_)
  intro x hx
  have h4 := hy x hx
  rw [hw, map_add, hN.isotropic x hx m hm, zero_add, map_smul, smul_eq_mul] at h4
  exact (mul_eq_zero.1 h4).resolve_left p_ne

lemma rank_half (D : Dieu p k M) (N : Submodule (WittVector p k) M) (hN : IsLift D N) :
    Module.finrank (WittVector p k) M = 2 * Module.finrank (WittVector p k) N := by
  obtain ⟨N', hc⟩ := hN.factor
  have e := (Submodule.prodEquivOfIsCompl N N' hc).finrank_eq
  rw [Module.finrank_prod] at e
  let g1 : N' →ₗ[WittVector p k] Module.Dual (WittVector p k) N :=
    ((LinearMap.lcomp (WittVector p k) (WittVector p k) N.subtype).comp D.form).comp N'.subtype
  let g2 : N →ₗ[WittVector p k] Module.Dual (WittVector p k) N' :=
    ((LinearMap.lcomp (WittVector p k) (WittVector p k) N'.subtype).comp D.form).comp N.subtype
  have i1 : Function.Injective g1 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have : (x : M) ∈ N := by
      rw [part1 D N hN]
      intro y hy
      rw [form_symm]
      have := LinearMap.congr_fun hx ⟨y, hy⟩
      simpa [g1] using this
    have h0 := Submodule.disjoint_def.1 hc.disjoint _ this x.2
    exact Subtype.ext h0
  have i2 : Function.Injective g2 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    apply D.form_perfect.1
    ext y
    have hy : y ∈ N ⊔ N' := by rw [hc.sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    have := LinearMap.congr_fun hx ⟨b, hb⟩
    have h5 : D.form x b = 0 := by simpa [g2] using this
    simp [hN.isotropic x x.2 a ha, h5]
  have l1 := LinearMap.finrank_le_finrank_of_injective i1
  have l2 := LinearMap.finrank_le_finrank_of_injective i2
  have d1 : Module.finrank (WittVector p k) (Module.Dual (WittVector p k) N) =
    Module.finrank (WittVector p k) N := Module.finrank_linearMap_self _ _ _
  have d2 : Module.finrank (WittVector p k) (Module.Dual (WittVector p k) N') =
    Module.finrank (WittVector p k) N' := Module.finrank_linearMap_self _ _ _
  omega

variable {M0 : Type} [AddCommGroup M0] [Module (WittVector p k) M0]
  [Module.Free (WittVector p k) M0] [Module.Finite (WittVector p k) M0]

lemma part2 (D1 : Dieu p k M) (D0 : Dieu p k M0) (f : M →ₗ[WittVector p k] M0)
    (hf : IsIsogeny D1 D0 f) (N0 : Submodule (WittVector p k) M0) (h0 : IsLift D0 N0)
    (N1 : Submodule (WittVector p k) M) (h1 : IsLift D1 N1) (hm : N1.map f ≤ N0) :
    N1 = N0.comap f := by
  have hle : N1 ≤ N0.comap f := Submodule.map_le_iff_le_comap.1 hm
  have r1 := rank_half D1 N1 h1
  have r0 := rank_half D0 N0 h0
  have e1 := LinearMap.finrank_le_finrank_of_injective hf.injective
  have e2 : Module.finrank (WittVector p k) M0 ≤ Module.finrank (WittVector p k) M := by
    obtain ⟨n, hn⟩ := hf.cofinite
    let g : M0 →ₗ[WittVector p k] LinearMap.range f :=
      ((p : WittVector p k) ^ n • LinearMap.id).codRestrict _ (fun x => by
        obtain ⟨y, hy⟩ := hn x
        exact ⟨y, hy⟩)
    have hg : Function.Injective g := by
      intro x y hxy
      have h := congrArg Subtype.val hxy
      exact smul_right_injective M0 (pow_ne_zero n p_ne) h
    exact (LinearMap.finrank_le_finrank_of_injective hg).trans (LinearMap.finrank_range_le f)
  let r : N0.comap f →ₗ[WittVector p k] N0 := f.restrict (fun x hx => hx)
  have e3 : Module.finrank (WittVector p k) (N0.comap f) ≤ Module.finrank (WittVector p k) N0 := by
    refine LinearMap.finrank_le_finrank_of_injective (f := r) ?_
    intro x y hxy
    exact Subtype.ext (hf.injective (congrArg Subtype.val hxy))
  obtain ⟨N', hc⟩ := h1.factor
  let s : (N1 × (N0.comap f ⊓ N' : Submodule (WittVector p k) M)) →ₗ[WittVector p k] N0.comap f :=
    LinearMap.coprod (Submodule.inclusion hle) (Submodule.inclusion inf_le_left)
  have hs : Function.Injective s := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨a, b⟩ hab
    have h : (a : M) + (b : M) = 0 := congrArg Subtype.val hab
    have ha : (a : M) ∈ N' := by
      rw [eq_neg_of_add_eq_zero_left h]; exact N'.neg_mem b.2.2
    have ha0 : (a : M) = 0 := Submodule.disjoint_def.1 hc.disjoint _ a.2 ha
    have hb0 : (b : M) = 0 := by rwa [ha0, zero_add] at h
    exact Prod.ext (Subtype.ext ha0) (Subtype.ext hb0)
  have e4 := LinearMap.finrank_le_finrank_of_injective hs
  rw [Module.finrank_prod] at e4
  have e5 : Module.finrank (WittVector p k) (N0.comap f ⊓ N' : Submodule (WittVector p k) M) = 0 := by
    omega
  have e6 : (N0.comap f ⊓ N' : Submodule (WittVector p k) M) = ⊥ := Submodule.finrank_eq_zero.1 e5
  refine le_antisymm hle fun y hy => ?_
  have hy' : y ∈ N1 ⊔ N' := by rw [hc.sup_eq_top]; trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy'
  have : b ∈ (N0.comap f ⊓ N' : Submodule (WittVector p k) M) :=
    ⟨((N0.comap f).add_mem_iff_right (hle ha)).1 hy, hb⟩
  rw [e6, Submodule.mem_bot] at this
  rw [this, add_zero]; exact ha
end M

lemma frob_frob (a : WittVector p (GaloisField p 2)) : frobenius (frobenius a) = a := by
  ext n
  rw [coeff_frobenius_charP, coeff_frobenius_charP, ← pow_mul, ← pow_two]
  haveI : Fintype (GaloisField p 2) := Fintype.ofFinite _
  have h := FiniteField.pow_card (a.coeff n)
  rwa [← Nat.card_eq_fintype_card, GaloisField.card p 2 two_ne_zero] at h

lemma exists_g : ∃ g : GaloisField p 2, g ^ p ≠ g := by
  by_contra! h
  haveI : Fintype (GaloisField p 2) := Fintype.ofFinite _
  have hp := (Fact.out : p.Prime).two_le
  have h2 := (FiniteField.forall_pow_eq_one_iff (GaloisField p 2) (p - 1)).1 (fun x => by
    apply Units.ext
    apply mul_right_cancel₀ x.ne_zero
    rw [Units.val_pow_eq_pow_val, ← pow_succ, Nat.sub_add_cancel (by omega), h]; simp)
  rw [← Nat.card_eq_fintype_card, GaloisField.card p 2 two_ne_zero] at h2
  have h3 := Nat.le_of_dvd (by omega) h2
  have : p < p ^ 2 := by nlinarith
  omega

variable (i : GaloisField p 2 →+* k)

/-- embedding on Witt vectors -/
noncomputable def ph : WittVector p (GaloisField p 2) →+* WittVector p k := WittVector.map i

lemma ph_frob (a : WittVector p (GaloisField p 2)) : ph i (frobenius a) = frobenius (ph i a) := by
  ext n; simp [ph, coeff_frobenius_charP]

lemma exists_t : ∃ t : WittVector p (GaloisField p 2), IsUnit (ph i t - ph i (frobenius t)) := by
  obtain ⟨g, hg⟩ := exists_g (p := p)
  refine ⟨teichmuller p g, unit_of_cc ?_⟩
  rw [map_sub, sub_ne_zero]
  intro h
  have h' : i g = i (g ^ p) := by
    simpa [ph, constantCoeff_apply, coeff_frobenius_charP, teichmuller_coeff_zero] using h
  exact hg (i.injective h').symm

/-- inverse Frobenius -/
noncomputable def si : WittVector p k ≃+* WittVector p k := (frobeniusEquiv p k).symm

lemma f_si (a : WittVector p k) : frobenius (si a) = a := (frobeniusEquiv p k).apply_symm_apply a
lemma si_f (a : WittVector p k) : si (frobenius a) = a := (frobeniusEquiv p k).symm_apply_apply a

lemma cast_cd {c d : ℕ} (hcd : c * d = p) : (p : WittVector p k) = c * d :=
  ((Nat.cast_mul c d).symm.trans (congrArg (Nat.cast : ℕ → WittVector p k) hcd)).symm

/-- the rank two Dieudonne modules -/
noncomputable def DD (c d : ℕ) (hcd : c * d = p) : Dieu p k (WittVector p k × WittVector p k) where
  F := { toFun := fun x => (c * frobenius x.2, -(d * frobenius x.1))
         map_zero' := by simp
         map_add' := fun x y => by ext1 <;> simp only [Prod.fst_add, Prod.snd_add, map_add] <;> ring }
  V := { toFun := fun x => (-(c * si x.2), d * si x.1)
         map_zero' := by simp
         map_add' := fun x y => by ext1 <;> simp only [Prod.fst_add, Prod.snd_add, map_add] <;> ring }
  form := LinearMap.mk₂ _ (fun x y => x.1 * y.2 - x.2 * y.1)
    (fun x y z => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun a x y => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun x y z => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun a x y => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
  act :=
    { toFun := fun a => LinearMap.prodMap (LinearMap.mulLeft _ (ph i a))
        (LinearMap.mulLeft _ (ph i (frobenius a)))
      map_one' := by ext x <;> simp
      map_zero' := by ext x <;> simp
      map_mul' := fun a b => by
        apply LinearMap.ext; intro x
        ext1 <;> simp [mul_assoc]
      map_add' := fun a b => by
        apply LinearMap.ext; intro x
        ext1 <;> simp [add_mul] }
  F_smul := fun a x => by
    ext1 <;> simp <;> ring
  V_smul := fun a x => by
    ext1 <;> simp [si_f] <;> ring
  F_V := fun x => by
    have h : (p : WittVector p k) = c * d := cast_cd hcd
    ext1 <;> simp [f_si, h] <;> ring
  V_F := fun x => by
    have h : (p : WittVector p k) = c * d := cast_cd hcd
    ext1 <;> simp [si_f, h] <;> ring
  form_self := fun x => by simp [mul_comm]
  form_perfect := by
    constructor
    · intro x y h
      have h1 := LinearMap.congr_fun h (0, 1)
      have h2 := LinearMap.congr_fun h (1, 0)
      simp at h1 h2
      exact Prod.ext h1 h2
    · intro g
      refine ⟨(g (0, 1), - g (1, 0)), ?_⟩
      ext <;> simp
  form_F := fun x y => by
    simp [f_si]; ring
  act_F := fun a x => by
    ext1 <;> simp [← ph_frob, frob_frob] <;> ring
  act_V := fun a x => by
    have h1 : si (ph i (frobenius a)) = ph i a := by rw [ph_frob, si_f]
    have h2 : si (ph i a) = ph i (frobenius a) := by
      conv_lhs => rw [← frob_frob a, ph_frob, si_f]
    ext1 <;> simp [h1, h2] <;> ring
  form_act := fun a x y => by
    simp [frob_frob]; ring

lemma DD_split (c d : ℕ) (hcd : c * d = p) (N : Submodule (WittVector p k) (WittVector p k × WittVector p k))
    (hN : IsLift (DD i c d hcd) N) (x : WittVector p k × WittVector p k) (hx : x ∈ N) :
    (x.1, 0) ∈ N ∧ (0, x.2) ∈ N := by
  obtain ⟨t, u, hu⟩ := exists_t i
  have h1 : ((x.1, 0) : WittVector p k × WittVector p k) ∈ N := by
    have h := N.smul_mem (↑u⁻¹) (N.sub_mem (hN.stable t x hx) (N.smul_mem (ph i (frobenius t)) hx))
    convert h using 1
    ext1
    · simp [DD, ← sub_mul, ← hu]
    · simp [DD]
  refine ⟨h1, ?_⟩
  have h := N.sub_mem hx h1
  convert h using 1
  ext1 <;> simp

lemma unit_one_sub {b y : WittVector p k} (h : 1 = b + p * y) : IsUnit b := by
  apply unit_of_cc
  have := congrArg constantCoeff h
  rw [map_add, map_mul, cc_p, zero_mul, add_zero, map_one] at this
  rw [← this]; exact one_ne_zero

lemma lift0 (hcd : p * 1 = p) (N : Submodule (WittVector p k) (WittVector p k × WittVector p k)) :
    IsLift (DD i p 1 hcd) N ↔ N = LinearMap.ker (LinearMap.fst _ _ _) := by
  constructor
  · intro hN
    obtain ⟨m, hm, y, hy⟩ := (hN.hodge (0, 1)).2 ⟨(1, 0), by simp [DD]⟩
    obtain ⟨u, hu⟩ := unit_one_sub (congrArg Prod.snd hy)
    have h01 : ((0, 1) : WittVector p k × WittVector p k) ∈ N := by
      have h := N.smul_mem (↑u⁻¹) (DD_split i _ _ _ N hN m hm).2
      convert h using 1
      ext1 <;> simp [← hu]
    ext x
    rw [part1 _ N hN, LinearMap.mem_ker]
    constructor
    · intro h
      simpa [DD] using h _ h01
    · intro h z hz
      have h2 := hN.isotropic _ h01 z hz
      simp [DD] at h h2 ⊢
      simp [h, h2]
  · rintro rfl
    refine ⟨⟨LinearMap.ker (LinearMap.snd _ _ _), ?_⟩, ?_, ?_, ?_⟩
    · rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff, eq_top_iff]
      refine ⟨fun x h1 h2 => Prod.ext h1 h2, fun x _ => ?_⟩
      exact Submodule.mem_sup.2 ⟨(0, x.2), by simp, (x.1, 0), by simp, by simp⟩
    · intro a x hx
      simp [DD] at hx ⊢
      simp [hx]
    · intro x hx y hy
      simp [DD] at hx hy ⊢
      simp [hx, hy]
    · intro x
      constructor
      · rintro ⟨m, hm, y, rfl⟩
        refine ⟨(frobenius (m.2 + (p : WittVector p k) * y.2), - frobenius y.1), ?_⟩
        simp at hm
        ext1 <;> simp [DD, si_f, hm]
      · rintro ⟨y, rfl⟩
        refine ⟨(0, si y.1), by simp, (- si y.2, 0), ?_⟩
        ext1 <;> simp [DD]

lemma lift1 (hcd : 1 * p = p) (N : Submodule (WittVector p k) (WittVector p k × WittVector p k)) :
    IsLift (DD i 1 p hcd) N ↔ N = LinearMap.ker (LinearMap.snd _ _ _) := by
  constructor
  · intro hN
    obtain ⟨m, hm, y, hy⟩ := (hN.hodge (1, 0)).2 ⟨(0, -1), by simp [DD]⟩
    obtain ⟨u, hu⟩ := unit_one_sub (congrArg Prod.fst hy)
    have h01 : ((1, 0) : WittVector p k × WittVector p k) ∈ N := by
      have h := N.smul_mem (↑u⁻¹) (DD_split i _ _ _ N hN m hm).1
      convert h using 1
      ext1 <;> simp [← hu]
    ext x
    rw [part1 _ N hN, LinearMap.mem_ker]
    constructor
    · intro h
      simpa [DD] using h _ h01
    · intro h z hz
      have h2 := hN.isotropic _ h01 z hz
      simp [DD] at h h2 ⊢
      simp [h, h2]
  · rintro rfl
    refine ⟨⟨LinearMap.ker (LinearMap.fst _ _ _), ?_⟩, ?_, ?_, ?_⟩
    · rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff, eq_top_iff]
      refine ⟨fun x h1 h2 => Prod.ext h2 h1, fun x _ => ?_⟩
      exact Submodule.mem_sup.2 ⟨(x.1, 0), by simp, (0, x.2), by simp, by simp⟩
    · intro a x hx
      simp [DD] at hx ⊢
      simp [hx]
    · intro x hx y hy
      simp [DD] at hx hy ⊢
      simp [hx, hy]
    · intro x
      constructor
      · rintro ⟨m, hm, y, rfl⟩
        refine ⟨(frobenius y.2, - frobenius (m.1 + (p : WittVector p k) * y.1)), ?_⟩
        simp at hm
        ext1 <;> simp [DD, si_f, hm]
      · rintro ⟨y, rfl⟩
        refine ⟨(- si y.2, 0), by simp, (0, si y.1), ?_⟩
        ext1 <;> simp [DD]

lemma isog (h1 : 1 * p = p) (h0 : p * 1 = p) :
    IsIsogeny (DD i 1 p h1) (DD i p 1 h0)
      (LinearMap.prodMap (LinearMap.mulLeft (WittVector p k) (p : WittVector p k)) LinearMap.id) where
  injective := fun x y h => by
    have ha := congrArg Prod.fst h
    have hb := congrArg Prod.snd h
    exact Prod.ext (mul_left_cancel₀ p_ne ha) hb
  map_F := fun x => by ext1 <;> simp [DD]
  map_V := fun x => by ext1 <;> simp [DD]
  map_act := fun a x => by
    ext1 <;> simp [DD]
    ring
  cofinite := ⟨1, fun x => ⟨(x.1, (p : WittVector p k) * x.2), by ext1 <;> simp⟩⟩

end gen
end OMA_Helpers

open OMA_Helpers OMA.S_mo_92679 in
theorem OMA.solution : type_of% @OMA.S_mo_92679.main := by
  intro p _ k _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro M _ _ _ _ D N hN y
    exact part1 D N hN y
  · intro M1 M0 _ _ _ _ _ _ _ _ D1 D0 f hf N0 h0
    refine ⟨fun N1 h1 hm => part2 D1 D0 f hf N0 h0 N1 h1 hm, ?_, ?_⟩
    · rintro ⟨N1, h1, hm⟩
      rw [← part2 D1 D0 f hf N0 h0 N1 h1 hm]; exact h1
    · intro h
      exact ⟨_, h, Submodule.map_comap_le _ _⟩
  · letI : Algebra (ZMod p) k := ZMod.algebra k p
    let i : GaloisField p 2 →+* k := (IsAlgClosed.lift : GaloisField p 2 →ₐ[ZMod p] k).toRingHom
    refine ⟨DD i 1 p (one_mul p), DD i p 1 (mul_one p), _, isog i _ _, ?_, ?_, ?_⟩
    · exact ⟨_, (lift1 i _ _).2 rfl, fun N h => (lift1 i _ _).1 h⟩
    · exact ⟨_, (lift0 i _ _).2 rfl, fun N h => (lift0 i _ _).1 h⟩
    · rintro ⟨N1, N0, h1, h0, hm⟩
      rw [lift1] at h1
      rw [lift0] at h0
      subst h1 h0
      have h := hm ⟨((1, 0) : WittVector p k × WittVector p k), by simp, rfl⟩
      have h2 : (p : WittVector p k) * 1 = 0 := h
      rw [mul_one] at h2
      exact p_ne h2
