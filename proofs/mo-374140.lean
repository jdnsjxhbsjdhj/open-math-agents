import OMAStatements.S_mo_374140
import Mathlib

namespace OMA_Helpers
open TensorProduct MulOpposite OMA.S_mo_374140

lemma act (k A : Type) [Field k] [Ring A] [Algebra k A] (a x : A) (b : Aᵐᵒᵖ) :
    ((a ⊗ₜ[k] b : A ⊗[k] Aᵐᵒᵖ) • x : A) = a * (x * b.unop) := rfl

lemma dvd (k R : Type) [Field k] [CommRing R] [Algebra k R] [IsLocalRing R] [Module.Finite k R] :
    ∀ (n : ℕ) (M : Type) [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M],
      HasPerfectResolution R n M → Module.finrank k R ∣ Module.finrank k M
  | 0, M, _, _, _, _, h => by
    obtain ⟨h1, h2⟩ := h
    haveI : Module.Free R M := Module.free_of_flat_of_isLocalRing
    exact ⟨_, (Module.finrank_mul_finrank k R M).symm⟩
  | n + 1, M, _, _, _, _, h => by
    obtain ⟨P, _, _, f, h1, h2, hf, h3⟩ := h
    letI : Module k P := Module.compHom P (algebraMap k R)
    haveI : IsScalarTower k R P := ⟨fun c r p => by
      change (c • r) • p = algebraMap k R c • (r • p)
      rw [Algebra.smul_def, mul_smul]⟩
    haveI : Module.Free R P := Module.free_of_flat_of_isLocalRing
    haveI : Module.Finite k P := Module.Finite.trans R P
    have hk := dvd k R n _ h3
    have hP : Module.finrank k R ∣ Module.finrank k P := ⟨_, (Module.finrank_mul_finrank k R P).symm⟩
    have e := LinearMap.finrank_range_add_finrank_ker (f.restrictScalars k)
    have e2 : LinearMap.range (f.restrictScalars k) = ⊤ := LinearMap.range_eq_top.2 hf
    rw [e2, finrank_top] at e
    change _ + Module.finrank k (LinearMap.ker f) = _ at e
    rw [← e] at hP
    exact (Nat.dvd_add_left hk).1 hP

def SN (k R : Type) [Field k] [CommRing R] [Algebra k R] (x : R) : Prop :=
  ∃ c : k, IsNilpotent (x - algebraMap k R c)

lemma SN.add {k R : Type} [Field k] [CommRing R] [Algebra k R] {x y : R}
    (hx : SN k R x) (hy : SN k R y) : SN k R (x + y) := by
  obtain ⟨c, hc⟩ := hx
  obtain ⟨d, hd⟩ := hy
  refine ⟨c + d, ?_⟩
  have := (Commute.all _ _).isNilpotent_add hc hd
  convert this using 1
  rw [map_add]; ring

lemma SN.mul {k R : Type} [Field k] [CommRing R] [Algebra k R] {x y : R}
    (hx : SN k R x) (hy : SN k R y) : SN k R (x * y) := by
  obtain ⟨c, hc⟩ := hx
  obtain ⟨d, hd⟩ := hy
  refine ⟨c * d, ?_⟩
  have h1 : IsNilpotent ((x - algebraMap k R c) * y) := (Commute.all _ _).isNilpotent_mul_right hc
  have h2 : IsNilpotent ((y - algebraMap k R d) * algebraMap k R c) :=
    (Commute.all _ _).isNilpotent_mul_right hd
  have := (Commute.all _ _).isNilpotent_add h1 h2
  convert this using 1
  rw [map_mul]; ring

lemma SN.map {k R S : Type} [Field k] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) {x : R} (hx : SN k R x) : SN k S (f x) := by
  obtain ⟨c, hc⟩ := hx
  refine ⟨c, ?_⟩
  have := hc.map f
  simpa using this

lemma loc (k R : Type) [Field k] [CommRing R] [Nontrivial R] [Algebra k R]
    (h : ∀ x, SN k R x) : IsLocalRing R := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  obtain ⟨c, hc⟩ := h x
  by_cases h0 : c = 0
  · right
    subst h0
    simp only [map_zero, sub_zero] at hc
    exact hc.isUnit_one_sub
  · left
    have := hc.isUnit_add_left_of_commute ((IsUnit.mk0 c h0).map (algebraMap k R)) (Commute.all _ _)
    simpa using this

lemma part3 (k A : Type) [Field k] [CommRing A] [Nontrivial A] [Algebra k A]
    (h : ∀ a : A, ∃ c : k, IsNilpotent (a - algebraMap k A c))
    (hD : DerivedFullyDualizable k A) : Function.Bijective (algebraMap k A) := by
  obtain ⟨hfin, n, hn⟩ := hD
  have hE : ∀ x : A ⊗[k] Aᵐᵒᵖ, SN k (A ⊗[k] Aᵐᵒᵖ) x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy => exact hx.add hy
    | tmul a b =>
      have h1 : SN k (A ⊗[k] Aᵐᵒᵖ) (a ⊗ₜ 1) :=
        SN.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] Aᵐᵒᵖ) (h a)
      have h2 : SN k (A ⊗[k] Aᵐᵒᵖ) (1 ⊗ₜ b) := by
        have hb : SN k Aᵐᵒᵖ b := by
          obtain ⟨c, j, hc⟩ := h b.unop
          exact ⟨c, j, unop_injective (by simpa using hc)⟩
        exact SN.map (Algebra.TensorProduct.includeRight : Aᵐᵒᵖ →ₐ[k] A ⊗[k] Aᵐᵒᵖ) hb
      have := h1.mul h2
      simpa using this
  haveI := loc k _ hE
  haveI : IsScalarTower k (A ⊗[k] Aᵐᵒᵖ) A := ⟨fun c e x => by
    induction e using TensorProduct.induction_on with
    | zero =>
      have h0 := zero_smul (A ⊗[k] Aᵐᵒᵖ) x
      rw [smul_zero]
      exact h0.trans ((congrArg (c • ·) h0).trans (smul_zero c)).symm
    | add e f he hf => rw [smul_add, add_smul, he, hf, add_smul, smul_add]
    | tmul a b => rw [TensorProduct.smul_tmul', act, act, smul_mul_assoc]⟩
  have hd := dvd k (A ⊗[k] Aᵐᵒᵖ) n A hn
  rw [Module.finrank_tensorProduct, MulOpposite.finrank] at hd
  have hpos : 0 < Module.finrank k A := Module.finrank_pos
  have h1 : Module.finrank k A = 1 := by
    have := Nat.le_of_dvd hpos hd
    nlinarith
  exact ⟨(algebraMap k A).injective, fun a => by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : A) one_ne_zero).1 h1 a
    exact ⟨c, by rw [← hc, Algebra.smul_def, mul_one]⟩⟩

lemma part4 (k : Type) [Field k] : Module.Finite k (DualNumber k) ∧
    ¬ DerivedFullyDualizable k (DualNumber k) := by
  refine ⟨inferInstanceAs (Module.Finite k (k × k)), fun h => ?_⟩
  have := part3 k (DualNumber k) (fun a => ⟨a.fst, 2, by
    rw [pow_two]; ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]⟩) h
  obtain ⟨c, hc⟩ := this.2 DualNumber.eps
  have := congrArg TrivSqZeroExt.snd hc
  simp [TrivSqZeroExt.algebraMap_eq_inl] at this

/-- modules on which the ring acts by a character with an idempotent -/
lemma projchar (k R K : Type) [Field k] [Ring R] [Algebra k R] [AddCommGroup K] [Module R K]
    [Module k K] [IsScalarTower k R K] [Module.Finite k K] (χ : R → k) (ε : R)
    (h1 : ∀ t, t * ε = χ t • ε) (h2 : χ ε = 1) (h : ∀ t (z : K), t • z = χ t • z) :
    Module.Finite R K ∧ Module.Projective R K := by
  refine ⟨Module.Finite.of_restrictScalars_finite k R K, ?_⟩
  let b := Module.finBasis k K
  let i : K →ₗ[R] (Fin (Module.finrank k K) → R) :=
    { toFun := fun z j => b.repr z j • ε
      map_add' := fun x y => by ext j; simp [add_smul]
      map_smul' := fun t x => by
        ext j
        simp [h, h1, mul_smul, mul_comm (χ t)] }
  let s : (Fin (Module.finrank k K) → R) →ₗ[R] K := Fintype.linearCombination R (fun j => b j)
  refine Module.Projective.of_split i s ?_
  ext z
  simp only [LinearMap.comp_apply, LinearMap.id_apply, s, i, Fintype.linearCombination_apply,
    LinearMap.coe_mk, AddHom.coe_mk, smul_assoc, h ε, h2, one_smul]
  exact b.sum_repr z

lemma onestep (k R A : Type) [Field k] [Ring R] [Algebra k R] [Module.Finite k R]
    [AddCommGroup A] [Module R A] (η : R) (hη : η * η = η) (a : A) (ha : η • a = a)
    (hs : ∀ x : A, ∃ r : R, r • a = x) (χ : R → k) (ε : R)
    (h1 : ∀ t, t * ε = χ t • ε) (h2 : χ ε = 1)
    (h : ∀ t z : R, z * η = z → z • a = 0 → t * z = χ t • z) : HasPerfectResolution R 1 A := by
  let P : Submodule R R := Submodule.span R {η}
  have hP : ∀ p : P, (p : R) * η = p := by
    rintro ⟨p, hp⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hp
    simp only [smul_eq_mul, mul_assoc, hη]
  let s : R →ₗ[R] P := LinearMap.toSpanSingleton _ _ ⟨η, Submodule.mem_span_singleton_self _⟩
  let μ : R →ₗ[R] A := LinearMap.toSpanSingleton _ _ a
  refine ⟨P, inferInstance, inferInstance, μ ∘ₗ P.subtype, ?_, ?_, ?_, ?_⟩
  · exact Module.Finite.iff_fg.2 (Submodule.fg_span_singleton _)
  · refine Module.Projective.of_split P.subtype s ?_
    refine LinearMap.ext fun p => Subtype.ext ?_
    exact hP p
  · intro x
    obtain ⟨r, hr⟩ := hs x
    refine ⟨s r, ?_⟩
    change (r * η) • a = x
    rw [mul_smul, ha, hr]
  · let K := LinearMap.ker (μ ∘ₗ P.subtype)
    haveI : Module.Finite k K := Module.Finite.of_injective
      ((P.subtype ∘ₗ K.subtype).restrictScalars k)
      (Subtype.val_injective.comp Subtype.val_injective)
    refine projchar k R K χ ε h1 h2 fun t z => ?_
    apply Subtype.ext
    apply Subtype.ext
    exact h t _ (hP z.1) z.2

variable {k : Type} [Field k] {m : ℕ}

lemma kext {x y : Kronecker k m} (h1 : x.a = y.a) (h2 : x.b = y.b)
    (h3 : ∀ i, x.v i = y.v i) : x = y := by
  cases x; cases y; simp only [Kronecker.mk.injEq]; exact ⟨h1, h2, funext h3⟩
@[simp] lemma mul_a (x y : Kronecker k m) : (x * y).a = x.a * y.a := rfl
@[simp] lemma mul_b (x y : Kronecker k m) : (x * y).b = x.b * y.b := rfl
@[simp] lemma mul_v (x y : Kronecker k m) (i) : (x * y).v i = x.a * y.v i + x.v i * y.b := rfl
@[simp] lemma add_a (x y : Kronecker k m) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : Kronecker k m) : (x + y).b = x.b + y.b := rfl
@[simp] lemma add_v (x y : Kronecker k m) (i) : (x + y).v i = x.v i + y.v i := rfl
@[simp] lemma smul_a (c : k) (y : Kronecker k m) : (c • y).a = c * y.a := rfl
@[simp] lemma smul_b (c : k) (y : Kronecker k m) : (c • y).b = c * y.b := rfl
@[simp] lemma smul_v (c : k) (y : Kronecker k m) (i) : (c • y).v i = c * y.v i := rfl
@[simp] lemma one_a : (1 : Kronecker k m).a = 1 := rfl
@[simp] lemma one_b : (1 : Kronecker k m).b = 1 := rfl
@[simp] lemma one_v (i) : (1 : Kronecker k m).v i = 0 := rfl
@[simp] lemma zero_a : (0 : Kronecker k m).a = 0 := rfl
@[simp] lemma zero_b : (0 : Kronecker k m).b = 0 := rfl
@[simp] lemma zero_v (i) : (0 : Kronecker k m).v i = 0 := rfl

def toP : Kronecker k m →ₗ[k] (k × k × (Fin m → k)) where
  toFun x := (x.a, x.b, x.v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma kfin : Module.Finite k (Kronecker k m) :=
  Module.Finite.of_injective (toP (k := k) (m := m)) fun x y h => by
    cases x; cases y; simpa [toP] using h

abbrev E (k : Type) [Field k] (m : ℕ) := Kronecker k m ⊗[k] (Kronecker k m)ᵐᵒᵖ

def la : Kronecker k m →ₗ[k] k := ⟨⟨fun x => x.a, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def lb : (Kronecker k m)ᵐᵒᵖ →ₗ[k] k := ⟨⟨fun x => x.unop.b, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def lv (i : Fin m) : (Kronecker k m)ᵐᵒᵖ →ₗ[k] k :=
  ⟨⟨fun x => x.unop.v i, fun _ _ => rfl⟩, fun _ _ => rfl⟩

noncomputable def pr (f : Kronecker k m →ₗ[k] k) (g : (Kronecker k m)ᵐᵒᵖ →ₗ[k] k) : E k m →ₗ[k] k :=
  LinearMap.mul' k k ∘ₗ TensorProduct.map f g

lemma pr_tmul (f : Kronecker k m →ₗ[k] k) (g : (Kronecker k m)ᵐᵒᵖ →ₗ[k] k) (x y) :
    pr f g (x ⊗ₜ y) = f x * g y := rfl

def u (i : Fin m) : Kronecker k m := ⟨0, 0, Pi.single i 1⟩

lemma notproj (hm : 0 < m) : ¬ Module.Projective (E k m) (Kronecker k m) := by
  intro hp
  let μ : E k m →ₗ[E k m] Kronecker k m := LinearMap.toSpanSingleton _ _ 1
  have hμ : Function.Surjective μ := fun x => ⟨x ⊗ₜ 1, by
    change ((x ⊗ₜ[k] 1 : E k m) • (1 : Kronecker k m)) = x
    rw [act]; simp⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property μ LinearMap.id hμ
  have hs1 : (s 1) • (1 : Kronecker k m) = 1 := LinearMap.congr_fun hs 1
  let i : Fin m := ⟨0, hm⟩
  have e1 : ((u i ⊗ₜ 1 : E k m)) * s 1 = (1 ⊗ₜ op (u i) : E k m) * s 1 := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, act, act]; simp
  have h1 : ∀ e : E k m, pr la (lv i) ((u i ⊗ₜ 1 : E k m) * e) = 0 := by
    intro e
    induction e using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [mul_add, map_add, hx, hy, add_zero]
    | tmul x y =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, pr_tmul]
      simp [la, u]
  have h2 : ∀ e : E k m, pr la (lv i) ((1 ⊗ₜ op (u i) : E k m) * e) = (e • (1 : Kronecker k m)).a := by
    intro e
    induction e using TensorProduct.induction_on with
    | zero =>
      rw [mul_zero, map_zero]
      exact (congrArg Kronecker.a (zero_smul (E k m) (1 : Kronecker k m))).symm
    | add x y hx hy => rw [mul_add, map_add, hx, hy, add_smul]; rfl
    | tmul x y =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, pr_tmul, act]
      simp [la, lv, u]
  have := h1 (s 1)
  rw [e1, h2, hs1] at this
  exact one_ne_zero this

def e1 : Kronecker k m := ⟨1, 0, 0⟩
def e2 : Kronecker k m := ⟨0, 1, 0⟩
noncomputable def η : E k m := e1 ⊗ₜ op e1 + e2 ⊗ₜ op e2
def rad (v : Fin m → k) : Kronecker k m := ⟨0, 0, v⟩

lemma η_idem : (η : E k m) * η = η := by
  have h1 : (e1 * e1 : Kronecker k m) = e1 := by apply kext <;> simp [e1]
  have h2 : (e2 * e2 : Kronecker k m) = e2 := by apply kext <;> simp [e2]
  have h3 : (e1 * e2 : Kronecker k m) = 0 := by apply kext <;> simp [e1, e2]
  have h4 : (e2 * e1 : Kronecker k m) = 0 := by apply kext <;> simp [e1, e2]
  simp [η, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, ← op_mul, h1, h2, h3, h4]

lemma η_one : (η : E k m) • (1 : Kronecker k m) = 1 := by
  rw [η, add_smul, act, act]; apply kext <;> simp [e1, e2]

lemma form (z : E k m) : ∃ p q : Kronecker k m, p.b = 0 ∧ q.a = 0 ∧
    z * η = e1 ⊗ₜ op p + q ⊗ₜ op e2 := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, rfl, rfl, by simp⟩
  | add x y hx hy =>
    obtain ⟨p, q, hp, hq, h⟩ := hx
    obtain ⟨p', q', hp', hq', h'⟩ := hy
    refine ⟨p + p', q + q', by simp [hp, hp'], by simp [hq, hq'], ?_⟩
    rw [add_mul, h, h', op_add, tmul_add, add_tmul]; abel
  | tmul x y =>
    refine ⟨x.a • (e1 * y.unop), y.unop.b • (x * e2), by simp [e1], by simp [e2], ?_⟩
    have h1 : x * e1 = x.a • e1 := by apply kext <;> simp [e1]
    have h2 : e2 * y.unop = y.unop.b • e2 := by apply kext <;> simp [e2, mul_comm]
    have h3 : y * op e1 = op (e1 * y.unop) := rfl
    have h4 : y * op e2 = op (e2 * y.unop) := rfl
    rw [η, mul_add, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      h3, h4, h1, h2, op_smul, op_smul, smul_tmul, tmul_smul, smul_tmul', tmul_smul, smul_tmul']

lemma form2 (z : E k m) (h : z * η = z) (h0 : z • (1 : Kronecker k m) = 0) :
    ∃ w, z = e1 ⊗ₜ op (rad w) - rad w ⊗ₜ op e2 := by
  obtain ⟨p, q, hp, hq, hz⟩ := form z
  rw [h] at hz
  rw [hz, add_smul, act, act] at h0
  have ha := congrArg Kronecker.a h0
  have hb := congrArg Kronecker.b h0
  have hv := fun i => congrFun (congrArg Kronecker.v h0) i
  simp [e1, e2, hp, hq] at ha hb hv
  have hpw : p = rad p.v := by apply kext <;> simp [rad, hp, ha]
  have hqw : q = -rad p.v := by
    rw [eq_neg_iff_add_eq_zero]
    refine kext (by simp [rad, hq]) (by simp [rad, hb]) fun i => ?_
    rw [add_comm]; exact hv i
  refine ⟨p.v, ?_⟩
  rw [sub_eq_add_neg, ← neg_tmul, ← hqw, ← hpw]
  exact hz

lemma char (t z : E k m) (h : z * η = z) (h0 : z • (1 : Kronecker k m) = 0) :
    t * z = pr la lb t • z := by
  obtain ⟨w, rfl⟩ := form2 z h h0
  clear h h0
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [add_mul, map_add, hx, hy, add_smul]
  | tmul x y =>
    have h1 : x * e1 = x.a • e1 := by apply kext <;> simp [e1]
    have h2 : y * op e2 = y.unop.b • op e2 := by
      apply unop_injective; apply kext <;> simp [e2, mul_comm]
    have h3 : x * rad w = x.a • rad w := by apply kext <;> simp [rad]
    have h4 : y * op (rad w) = y.unop.b • op (rad w) := by
      apply unop_injective; apply kext <;> simp [rad, mul_comm]
    rw [mul_sub, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      h1, h2, h3, h4, pr_tmul, smul_sub, smul_tmul_smul, smul_tmul_smul]
    rfl

lemma res : HasPerfectResolution (E k m) 1 (Kronecker k m) := by
  haveI : Module.Finite k (Kronecker k m) := kfin
  refine onestep k (E k m) (Kronecker k m) η η_idem 1 η_one (fun x => ⟨x ⊗ₜ 1, ?_⟩)
    (pr la lb) (e1 ⊗ₜ op e2) ?_ ?_ char
  · rw [act]; simp
  · intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [add_mul, map_add, hx, hy, add_smul]
    | tmul x y =>
      have h1 : x * e1 = x.a • e1 := by apply kext <;> simp [e1]
      have h2 : y * op e2 = y.unop.b • op e2 := by
        apply unop_injective; apply kext <;> simp [e2, mul_comm]
      rw [Algebra.TensorProduct.tmul_mul_tmul, h1, h2, pr_tmul, smul_tmul_smul]
      rfl
  · rw [pr_tmul]; simp [la, lb, e1, e2]

end OMA_Helpers

open OMA_Helpers OMA.S_mo_374140 TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_374140.main := by
  have h1 : ∀ (k A : Type) [Field k] [Ring A] [Algebra k A],
      UnderivedFullyDualizable k A → DerivedFullyDualizable k A := by
    intro k A _ _ _ h
    haveI := h.2
    exact ⟨h.1, 0, Module.Finite.of_surjective
      (LinearMap.toSpanSingleton (TensorProduct k A Aᵐᵒᵖ) A 1)
      (fun x => ⟨x ⊗ₜ[k] 1, by
        change ((x ⊗ₜ[k] 1 : TensorProduct k A Aᵐᵒᵖ) • (1 : A)) = x
        rw [act]; simp⟩), h.2⟩
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro k _ m hm
    exact ⟨⟨kfin, 1, res⟩, res, fun h => notproj hm h.2⟩
  · intro k A _ _ _ _ h hD
    exact part3 k A h hD
  · intro k _
    exact ⟨(part4 k).1, (part4 k).2, fun h => (part4 k).2 (h1 _ _ h)⟩
