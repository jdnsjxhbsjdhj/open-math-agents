import OMAStatements.S_mo_338334
import Mathlib

open OMA.S_mo_338334

namespace OMA338334

lemma part1 (Krel KX KU : ℤ → Type u)
    [∀ n, AddCommGroup (Krel n)] [∀ n, AddCommGroup (KX n)] [∀ n, AddCommGroup (KU n)]
    (δ : ∀ n, KU (n + 1) →+ Krel n) (i : ∀ n, Krel n →+ KX n) (j : ∀ n, KX n →+ KU n)
    (hex1 : ∀ n, (i n).ker = (δ n).range)
    (hex2 : ∀ n, (j n).ker = (i n).range)
    (hex3 : ∀ n, (δ n).ker = (j (n + 1)).range)
    (hKU : ∀ n : ℤ, n < 0 → Subsingleton (KU n)) :
    (∀ n : ℤ, n ≤ -2 → Function.Bijective (i n)) ∧
    Function.Surjective (i (-1)) ∧
    (Function.Surjective (j 0) → Function.Bijective (i (-1))) := by
  have hsurj : ∀ n : ℤ, n < 0 → Function.Surjective (i n) := by
    intro n hn y
    have hsub := hKU n hn
    have hy : y ∈ (j n).ker := by
      rw [AddMonoidHom.mem_ker]; exact Subsingleton.elim _ _
    rw [hex2 n] at hy
    exact hy
  refine ⟨?_, hsurj (-1) (by omega), ?_⟩
  · intro n hn
    refine ⟨?_, hsurj n (by omega)⟩
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : x ∈ (i n).ker := hx
    rw [hex1 n] at hx'
    obtain ⟨u, rfl⟩ := hx'
    have hsub := hKU (n + 1) (by omega)
    have hu : u = 0 := Subsingleton.elim _ _
    rw [hu, map_zero]
  · intro hj0
    refine ⟨?_, hsurj (-1) (by omega)⟩
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : x ∈ (i (-1)).ker := hx
    rw [hex1 (-1)] at hx'
    obtain ⟨u, rfl⟩ := hx'
    obtain ⟨v, hv⟩ := hj0 u
    have hker : u ∈ (δ (-1)).ker := by
      rw [hex3 (-1)]; exact ⟨v, hv⟩
    exact hker

lemma part2 (G : Type u) [AddCommGroup G]
    (φ : ∀ (M : Type 0) [AddCommGroup M] [Module ℤ M], G)
    (hφ : IsSESAdditive φ) (p k : ℕ) (hp : 0 < p) :
    φ (ZMod (p ^ k)) = k • φ (ZMod p) := by
  obtain ⟨heq, hadd⟩ := hφ
  induction k with
  | zero =>
    have hsub : Subsingleton (ZMod (p ^ 0)) := by
      rw [pow_zero]; infer_instance
    have hses : φ (ZMod (p ^ 0)) = φ (ZMod (p ^ 0)) + φ (ZMod (p ^ 0)) :=
      hadd _ _ _ (LinearMap.id) (LinearMap.id) Function.injective_id Function.surjective_id
        (by
          ext x
          have hx : x = 0 := Subsingleton.elim x 0
          rw [hx]; exact ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩)
    simp only [zero_smul]
    exact eq_of_sub_eq_zero (by
      have := congrArg (· - φ (ZMod (p ^ 0))) hses
      simpa using this.symm)
  | succ k ih =>
    -- Short exact sequence `0 → ZMod (p^k) →[×p] ZMod (p^(k+1)) →[cast] ZMod p → 0`.
    haveI : NeZero p := ⟨Nat.ne_of_gt hp⟩
    haveI : NeZero (p ^ k) := ⟨pow_ne_zero k (Nat.ne_of_gt hp)⟩
    haveI : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero (k + 1) (Nat.ne_of_gt hp)⟩
    let iFun : ZMod (p ^ k) → ZMod (p ^ (k + 1)) :=
      fun x => ((p * x.val : ℕ) : ZMod (p ^ (k + 1)))
    have hi_add : ∀ x y : ZMod (p ^ k), iFun (x + y) = iFun x + iFun y := by
      intro x y
      simp only [iFun, ZMod.val_add]
      rw [← Nat.cast_add, ← mul_add, ZMod.natCast_eq_natCast_iff]
      have hmod : (x.val + y.val) % p ^ k ≡ x.val + y.val [MOD p ^ k] := Nat.mod_modEq _ _
      rw [Nat.ModEq] at hmod ⊢
      calc (p * ((x.val + y.val) % p ^ k)) % p ^ (k + 1)
          = (p * ((x.val + y.val) % p ^ k)) % (p * p ^ k) := by rw [pow_succ']
        _ = p * (((x.val + y.val) % p ^ k) % p ^ k) := Nat.mul_mod_mul_left _ _ _
        _ = p * ((x.val + y.val) % p ^ k) := by rw [Nat.mod_mod]
        _ = (p * (x.val + y.val)) % (p * p ^ k) := (Nat.mul_mod_mul_left _ _ _).symm
        _ = (p * (x.val + y.val)) % p ^ (k + 1) := by rw [pow_succ']
    let iAdd : ZMod (p ^ k) →+ ZMod (p ^ (k + 1)) :=
      { toFun := iFun
        map_zero' := by simp [iFun]
        map_add' := hi_add }
    let i : ZMod (p ^ k) →ₗ[ℤ] ZMod (p ^ (k + 1)) := iAdd.toIntLinearMap
    let proj : ZMod (p ^ (k + 1)) →ₗ[ℤ] ZMod p :=
      (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p)).toAddMonoidHom.toIntLinearMap
    have hi_inj : Function.Injective i := by
      intro x y hxy
      change ((p * x.val : ℕ) : ZMod (p ^ (k + 1))) = ((p * y.val : ℕ) : ZMod (p ^ (k + 1))) at hxy
      have hval := congrArg ZMod.val hxy
      rw [ZMod.val_natCast, ZMod.val_natCast] at hval
      have hxlt : p * x.val < p ^ (k + 1) := by
        rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) hp
      have hylt : p * y.val < p ^ (k + 1) := by
        rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt y) hp
      rw [Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt] at hval
      exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hp hval)
    have hp_surj : Function.Surjective proj := by
      intro z
      refine ⟨(z.val : ZMod (p ^ (k + 1))), ?_⟩
      change ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p) (z.val : ZMod (p ^ (k + 1))) = z
      rw [map_natCast, ZMod.natCast_zmod_val]
    have hex : LinearMap.ker proj = LinearMap.range i := by
      ext y
      simp only [LinearMap.mem_ker, LinearMap.mem_range]
      constructor
      · intro hy
        change ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p) y = 0 at hy
        have hcast : ((y.val : ℕ) : ZMod p) = 0 := by
          rw [← ZMod.natCast_zmod_val y] at hy
          simpa using hy
        have hdvd : p ∣ y.val := (ZMod.natCast_eq_zero_iff y.val p).mp hcast
        obtain ⟨q, hq⟩ := hdvd
        have hqlt : q < p ^ k := by
          have := ZMod.val_lt y
          rw [hq, pow_succ'] at this
          exact Nat.lt_of_mul_lt_mul_left this
        refine ⟨(q : ZMod (p ^ k)), ?_⟩
        change ((p * (q : ZMod (p ^ k)).val : ℕ) : ZMod (p ^ (k + 1))) = y
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hqlt, ← hq, ZMod.natCast_zmod_val]
      · rintro ⟨x, rfl⟩
        change ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p) ((p * x.val : ℕ) : ZMod (p ^ (k + 1))) = 0
        rw [map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [hadd _ _ _ i proj hi_inj hp_surj hex, ih, succ_nsmul]

lemma schanuel {R : Type u} [Ring R]
    {M K₁ P₁ K₂ P₂ : Type u}
    [AddCommGroup M] [Module R M]
    [AddCommGroup K₁] [Module R K₁] [AddCommGroup P₁] [Module R P₁] [Module.Projective R P₁]
    [AddCommGroup K₂] [Module R K₂] [AddCommGroup P₂] [Module R P₂] [Module.Projective R P₂]
    (i₁ : K₁ →ₗ[R] P₁) (p₁ : P₁ →ₗ[R] M)
    (hi₁ : Function.Injective i₁) (hp₁ : Function.Surjective p₁)
    (hex₁ : LinearMap.ker p₁ = LinearMap.range i₁)
    (i₂ : K₂ →ₗ[R] P₂) (p₂ : P₂ →ₗ[R] M)
    (hi₂ : Function.Injective i₂) (hp₂ : Function.Surjective p₂)
    (hex₂ : LinearMap.ker p₂ = LinearMap.range i₂) :
    Nonempty ((K₁ × P₂) ≃ₗ[R] (K₂ × P₁)) := by
  let W : Submodule R (P₁ × P₂) := LinearMap.ker (p₁.comp (LinearMap.fst R P₁ P₂) - p₂.comp (LinearMap.snd R P₁ P₂))
  have hsplit : ∀ (Ka Pa Kb Pb : Type u)
      [AddCommGroup Ka] [Module R Ka] [AddCommGroup Pa] [Module R Pa] [Module.Projective R Pa]
      [AddCommGroup Kb] [Module R Kb] [AddCommGroup Pb] [Module R Pb]
      (ia : Ka →ₗ[R] Pa) (pa : Pa →ₗ[R] M)
      (ib : Kb →ₗ[R] Pb) (pb : Pb →ₗ[R] M)
      (hib : Function.Injective ib) (hpb : Function.Surjective pb)
      (hexb : LinearMap.ker pb = LinearMap.range ib),
      Nonempty ((LinearMap.ker (pa.comp (LinearMap.fst R Pa Pb) - pb.comp (LinearMap.snd R Pa Pb))) ≃ₗ[R] (Kb × Pa)) := by
    intro Ka Pa Kb Pb _ _ _ _ _ _ _ _ _ ia pa ib pb hib hpb hexb
    let Wab := LinearMap.ker (pa.comp (LinearMap.fst R Pa Pb) - pb.comp (LinearMap.snd R Pa Pb))
    let q : Wab →ₗ[R] Pa := (LinearMap.fst R Pa Pb).comp Wab.subtype
    have hq_surj : Function.Surjective q := by
      intro x
      obtain ⟨y, hy⟩ := hpb (pa x)
      refine ⟨⟨(x, y), ?_⟩, rfl⟩
      change pa x - pb y = 0; rw [hy, sub_self]
    obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id hq_surj
    let toF : (Kb × Pa) →ₗ[R] Wab :=
      { toFun := fun ⟨k, x⟩ =>
          ⟨(0, ib k), by
            change pa 0 - pb (ib k) = 0
            rw [map_zero, zero_sub, neg_eq_zero]
            have : ib k ∈ LinearMap.ker pb := by rw [hexb]; exact ⟨k, rfl⟩
            exact this⟩ + s x
        map_add' := fun ⟨k₁, x₁⟩ ⟨k₂, x₂⟩ => by
          ext <;> simp [map_add] <;> abel
        map_smul' := fun r ⟨k, x⟩ => by
          ext <;> simp [map_smul] }
    have hker_mem : ∀ w : Wab, (w - s (q w)).1.2 ∈ LinearMap.range ib := by
      intro w
      rw [← hexb, LinearMap.mem_ker]
      have hw : pa w.1.1 = pb w.1.2 := sub_eq_zero.mp w.2
      have hsw : pa (s (q w)).1.1 = pb (s (q w)).1.2 := sub_eq_zero.mp (s (q w)).2
      have hqs : (s (q w)).1.1 = w.1.1 := LinearMap.congr_fun hs (q w)
      change pb (w.1.2 - (s (q w)).1.2) = 0
      rw [map_sub, ← hw, ← hsw, hqs, sub_self]
    let kFun : Wab → Kb := fun w => (hker_mem w).choose
    have hkSpec : ∀ w : Wab, ib (kFun w) = (w - s (q w)).1.2 :=
      fun w => (hker_mem w).choose_spec
    let invF : Wab →ₗ[R] (Kb × Pa) :=
      { toFun := fun w => (kFun w, q w)
        map_add' := fun w₁ w₂ => by
          ext
          · apply hib
            change ib (kFun (w₁ + w₂)) = ib (kFun w₁ + kFun w₂)
            rw [map_add, hkSpec, hkSpec, hkSpec]
            change (w₁.1.2 + w₂.1.2) - (s (q (w₁ + w₂))).1.2 =
              (w₁.1.2 - (s (q w₁)).1.2) + (w₂.1.2 - (s (q w₂)).1.2)
            rw [map_add q, map_add s]
            change (w₁.1.2 + w₂.1.2) - ((s (q w₁)).1.2 + (s (q w₂)).1.2) =
              (w₁.1.2 - (s (q w₁)).1.2) + (w₂.1.2 - (s (q w₂)).1.2)
            abel
          · exact map_add q w₁ w₂
        map_smul' := fun r w => by
          ext
          · apply hib
            change ib (kFun (r • w)) = ib (r • kFun w)
            rw [map_smul, hkSpec, hkSpec]
            change (r • w.1.2) - (s (q (r • w))).1.2 = r • (w.1.2 - (s (q w)).1.2)
            rw [map_smul q, map_smul s, smul_sub]; rfl
          · exact map_smul q r w }
    refine ⟨LinearEquiv.ofLinearMap invF toF ?_ ?_⟩
    · apply LinearMap.ext; rintro ⟨k, x⟩
      apply Prod.ext
      · apply hib
        change ib (kFun (toF (k, x))) = ib k
        rw [hkSpec]
        have hqto : q (toF (k, x)) = x := by
          change 0 + (s x).1.1 = x
          rw [zero_add]
          exact LinearMap.congr_fun hs x
        rw [hqto]
        change (ib k + (s x).1.2) - (s x).1.2 = ib k
        exact add_sub_cancel_right _ _
      · change 0 + (s x).1.1 = x
        rw [zero_add]
        exact LinearMap.congr_fun hs x
    · apply LinearMap.ext; intro w
      apply Subtype.ext
      have hfst : (toF (invF w)).1.1 = w.1.1 := by
        change 0 + (s (q w)).1.1 = w.1.1
        rw [zero_add]
        exact LinearMap.congr_fun hs (q w)
      have hsnd : (toF (invF w)).1.2 = w.1.2 := by
        change ib (kFun w) + (s (q w)).1.2 = w.1.2
        rw [hkSpec]
        change (w.1.2 - (s (q w)).1.2) + (s (q w)).1.2 = w.1.2
        exact sub_add_cancel _ _
      exact Prod.ext hfst hsnd
  obtain ⟨e₁⟩ := hsplit K₁ P₁ K₂ P₂ i₁ p₁ i₂ p₂ hi₂ hp₂ hex₂
  obtain ⟨e₂⟩ := hsplit K₂ P₂ K₁ P₁ i₂ p₂ i₁ p₁ hi₁ hp₁ hex₁
  let swapW :
      (LinearMap.ker (p₂.comp (LinearMap.fst R P₂ P₁) - p₁.comp (LinearMap.snd R P₂ P₁))) ≃ₗ[R]
      (LinearMap.ker (p₁.comp (LinearMap.fst R P₁ P₂) - p₂.comp (LinearMap.snd R P₁ P₂))) :=
    { toFun := fun ⟨⟨y, x⟩, h⟩ => ⟨(x, y), by
        change p₁ x - p₂ y = 0
        change p₂ y - p₁ x = 0 at h
        rw [sub_eq_zero.mp h, sub_self]⟩
      invFun := fun ⟨⟨x, y⟩, h⟩ => ⟨(y, x), by
        change p₂ y - p₁ x = 0
        change p₁ x - p₂ y = 0 at h
        rw [sub_eq_zero.mp h, sub_self]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨e₂.symm.trans (swapW.trans e₁)⟩

lemma part3 (A : Type u) [CommRing A] [Nontrivial A] (d : ℕ) :
    ¬ @HasFinProjRes (TrivSqZeroExt A A) _ d A _ (dualResidueModule A) := by
  let R := TrivSqZeroExt A A
  letI : Module R A := dualResidueModule A
  let fstL : R →ₗ[R] A :=
    { toFun := fun r => r.fst
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have proj_of_retract : ∀ {X Y : Type u} [AddCommGroup X] [Module R X]
      [AddCommGroup Y] [Module R Y] [Module.Projective R Y]
      (incl : X →ₗ[R] Y) (ret : Y →ₗ[R] X),
      ret.comp incl = LinearMap.id → Module.Projective R X := by
    intro X Y _ _ _ _ _ incl ret hret
    refine Module.Projective.of_lifting_property' fun {E Z} _ _ _ _ f g hf => ?_
    obtain ⟨h, hh⟩ := Module.projective_lifting_property f (g.comp ret) hf
    refine ⟨h.comp incl, ?_⟩
    rw [← LinearMap.comp_assoc, hh, LinearMap.comp_assoc, hret, LinearMap.comp_id]
  let inrL : A →ₗ[R] R :=
    { toFun := fun a => TrivSqZeroExt.inr a
      map_add' := fun a b => TrivSqZeroExt.inr_add A a b
      map_smul' := fun r a => by
        have hmul : r * TrivSqZeroExt.inr a = TrivSqZeroExt.inr (TrivSqZeroExt.fst r * a) := by
          apply TrivSqZeroExt.ext
          · change TrivSqZeroExt.fst (r * TrivSqZeroExt.inr a) = 0
            rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inr, mul_zero]
          · change TrivSqZeroExt.snd (r * TrivSqZeroExt.inr a) = TrivSqZeroExt.fst r * a
            rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
              MulOpposite.op_zero, zero_smul, add_zero, smul_eq_mul]
        change TrivSqZeroExt.inr (TrivSqZeroExt.fst r * a) = r * TrivSqZeroExt.inr a
        exact hmul.symm }
  have hinr_inj : Function.Injective inrL := fun a b h => congrArg TrivSqZeroExt.snd h
  have hfst_surj : Function.Surjective fstL := fun a => ⟨TrivSqZeroExt.inl a, rfl⟩
  have hfst_ker : LinearMap.ker fstL = LinearMap.range inrL := by
    ext r
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hr
      refine ⟨r.snd, ?_⟩
      ext
      · exact hr.symm
      · rfl
    · rintro ⟨a, rfl⟩; rfl
  have hnot_proj : ¬ Module.Projective R A := by
    intro hP
    obtain ⟨s, hs⟩ := Module.projective_lifting_property fstL LinearMap.id hfst_surj
    have h1 : (s 1).fst = 1 := LinearMap.congr_fun hs 1
    have hzero : (TrivSqZeroExt.inr (1 : A) : R) • s 1 = 0 := by
      rw [← map_smul]
      have : (TrivSqZeroExt.inr (1 : A) : R) • (1 : A) = 0 := by
        change (TrivSqZeroExt.inr (1 : A)).fst * 1 = 0; simp
      rw [this, map_zero]
    have hsnd := congrArg TrivSqZeroExt.snd hzero
    simp [h1] at hsnd
  have proj_prod : ∀ {X Y : Type u} [AddCommGroup X] [Module R X]
      [AddCommGroup Y] [Module R Y],
      Module.Projective R X → Module.Projective R Y → Module.Projective R (X × Y) := by
    intro X Y _ _ _ _ hX hY
    refine Module.Projective.of_lifting_property' fun {E Z} _ _ _ _ f g hf => ?_
    have ⟨h1, hh1⟩ := (by
      letI : Module.Projective R X := hX
      exact Module.projective_lifting_property f (g.comp (LinearMap.inl R X Y)) hf :
      ∃ h : X →ₗ[R] E, f.comp h = g.comp (LinearMap.inl R X Y))
    have ⟨h2, hh2⟩ := (by
      letI : Module.Projective R Y := hY
      exact Module.projective_lifting_property f (g.comp (LinearMap.inr R X Y)) hf :
      ∃ h : Y →ₗ[R] E, f.comp h = g.comp (LinearMap.inr R X Y))
    refine ⟨h1.comp (LinearMap.fst R X Y) + h2.comp (LinearMap.snd R X Y), ?_⟩
    apply LinearMap.ext; rintro ⟨x, y⟩
    have hx := LinearMap.congr_fun hh1 x
    have hy := LinearMap.congr_fun hh2 y
    change f (h1 x + h2 y) = g (x, y)
    rw [map_add, show f (h1 x) = g (x, 0) from hx, show f (h2 y) = g (0, y) from hy]
    rw [← map_add]; congr 1; exact Prod.ext (add_zero x) (zero_add y)
  -- Strong reduction: if `HasFinProjRes R (d + 1) A`, then `HasFinProjRes R d A`.
  have hdrop : ∀ n : ℕ, HasFinProjRes R (n + 1) A → HasFinProjRes R n A := by
    intro n hn
    cases hn with
    | succ _ _ K P i p hi hp hex hK =>
      -- Compare `0 → K → P → A → 0` and `0 → A → R → A → 0` by Schanuel: `K × R ≃ A × P`.
      have hPR : Module.Projective R R := Module.Projective.of_basis (Module.Basis.singleton PUnit.{1} R)
      obtain ⟨eS⟩ := schanuel i p hi hp hex inrL fstL hinr_inj hfst_surj hfst_ker
      cases hK with
      | zero =>
        -- `K` is projective, so `K × R` is projective, hence `A × P`, hence `A`!
        rename_i hPK
        haveI : Module.Projective R (K × R) := proj_prod hPK hPR
        haveI : Module.Projective R (A × P) := Module.Projective.of_equiv eS
        have hPA : Module.Projective R A :=
          proj_of_retract (LinearMap.inl R A P) (LinearMap.fst R A P) (by ext a; rfl)
        exact absurd hPA hnot_proj
      | succ m _ K₁ P₁ i₁ p₁ hi₁ hp₁ hex₁ hK₁ =>
        -- Compose `P₁ × R →[p₁ × id] K × R ≃[eS] A × P` to get `0 → K₁ → Q → A → 0` with `Q` projective.
        let α : (P₁ × R) →ₗ[R] (A × P) :=
          eS.toLinearMap.comp (LinearMap.prodMap p₁ LinearMap.id)
        let π₁ : (P₁ × R) →ₗ[R] A := (LinearMap.fst R A P).comp α
        let π₂ : (P₁ × R) →ₗ[R] P := (LinearMap.snd R A P).comp α
        have hα_surj : Function.Surjective α :=
          eS.surjective.comp (hp₁.prodMap Function.surjective_id)
        have hπ₂_surj : Function.Surjective π₂ :=
          Prod.snd_surjective.comp hα_surj
        obtain ⟨sec, hsec⟩ := Module.projective_lifting_property π₂ LinearMap.id hπ₂_surj
        let Q := LinearMap.ker π₂
        have hPQ : Module.Projective R Q := by
          have hP1R : Module.Projective R (P₁ × R) := proj_prod inferInstance hPR
          let ret : (P₁ × R) →ₗ[R] Q :=
            LinearMap.codRestrict Q (LinearMap.id - sec.comp π₂) fun x => by
              rw [LinearMap.mem_ker]
              change π₂ (x - sec (π₂ x)) = 0
              rw [map_sub, show π₂ (sec (π₂ x)) = π₂ x from LinearMap.congr_fun hsec (π₂ x), sub_self]
          exact @proj_of_retract Q (P₁ × R) _ _ _ _ hP1R Q.subtype ret (by
            apply LinearMap.ext; rintro ⟨q, hq⟩
            apply Subtype.ext
            change q - sec (π₂ q) = q
            rw [LinearMap.mem_ker.mp hq, map_zero, sub_zero])
        let pQ : Q →ₗ[R] A := π₁.comp Q.subtype
        let iQ : K₁ →ₗ[R] Q :=
          LinearMap.codRestrict Q ((LinearMap.inl R P₁ R).comp i₁) fun k => by
            rw [LinearMap.mem_ker]
            change (eS (p₁ (i₁ k), 0)).2 = 0
            have h0 : p₁ (i₁ k) = 0 := by
              have : i₁ k ∈ LinearMap.ker p₁ := by rw [hex₁]; exact ⟨k, rfl⟩
              exact this
            rw [h0, show ((0 : K), (0 : R)) = 0 from rfl, map_zero]; rfl
        have hiQ_inj : Function.Injective iQ := fun a b hab =>
          hi₁ (congrArg (fun x : Q => x.1.1) hab)
        have hpQ_surj : Function.Surjective pQ := by
          intro a
          obtain ⟨x, hx⟩ := hα_surj (a, 0)
          refine ⟨⟨x, congrArg Prod.snd hx⟩, congrArg Prod.fst hx⟩
        have hexQ : LinearMap.ker pQ = LinearMap.range iQ := by
          ext ⟨⟨x₁, r⟩, hx2⟩
          simp only [LinearMap.mem_ker, LinearMap.mem_range]
          constructor
          · intro hx1
            have hα0 : α (x₁, r) = 0 := Prod.ext hx1 hx2
            have hp0 : (p₁ x₁, r) = 0 := eS.injective (hα0.trans (map_zero eS).symm)
            have hr0 : r = 0 := congrArg Prod.snd hp0
            have hx1_ker : x₁ ∈ LinearMap.ker p₁ := congrArg Prod.fst hp0
            rw [hex₁] at hx1_ker
            obtain ⟨k, hk⟩ := hx1_ker
            refine ⟨k, Subtype.ext (Prod.ext hk hr0.symm)⟩
          · rintro ⟨k, hk⟩
            have hk1 : x₁ = i₁ k := (congrArg (fun x : Q => x.1.1) hk).symm
            have hr0 : r = 0 := (congrArg (fun x : Q => x.1.2) hk).symm
            change (eS (p₁ x₁, r)).1 = 0
            rw [hk1, hr0]
            have h0 : p₁ (i₁ k) = 0 := by
              have : i₁ k ∈ LinearMap.ker p₁ := by rw [hex₁]; exact ⟨k, rfl⟩
              exact this
            rw [h0, show ((0 : K), (0 : R)) = 0 from rfl, map_zero]; rfl
        haveI : Module.Projective R Q := hPQ
        exact HasFinProjRes.succ m A K₁ Q iQ pQ hiQ_inj hpQ_surj hexQ hK₁
  induction d with
  | zero =>
    intro h0
    cases h0 with
    | zero _ => exact hnot_proj inferInstance
  | succ d ih =>
    intro h1
    exact ih (hdrop d h1)

end OMA338334

theorem OMA.solution : type_of% @OMA.S_mo_338334.main :=
  ⟨OMA338334.part1, OMA338334.part2, OMA338334.part3⟩
