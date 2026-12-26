import OMAStatements.S_mo_348443
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_348443

/-- Pairs of a group element and a commuting tuple centralised by it. -/
abbrev Q (p n : ℕ) (G : Type) [Group G] : Type :=
  {x : G × (Fin n → G) // x.2 ∈ PTuple p n G ∧ ∀ i, Commute x.1 (x.2 i)}

lemma conj_mem {p n : ℕ} {G : Type} [Group G] (g : G) {t : Fin n → G} (ht : t ∈ PTuple p n G) :
    (fun i => g * t i * g⁻¹) ∈ PTuple p n G := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · have h := (ht.1 i j).map (MulAut.conj g).toMonoidHom
    simpa using h
  · obtain ⟨k, hk⟩ := ht.2 i
    exact ⟨k, by rw [conj_pow, hk]; simp⟩

/-- Conjugation action. -/
def act (p n : ℕ) (G : Type) [Group G] : MulAction G (PTuple p n G) where
  smul g t := ⟨fun i => g * t.1 i * g⁻¹, conj_mem g t.2⟩
  one_smul t := Subtype.ext (funext fun i => by
    show 1 * t.1 i * 1⁻¹ = t.1 i
    simp)
  mul_smul g h t := Subtype.ext (funext fun i => by
    show (g * h) * t.1 i * (g * h)⁻¹ = g * (h * t.1 i * h⁻¹) * g⁻¹
    group)

lemma chi_mul (p n : ℕ) (G : Type) [Group G] :
    chi p n G * Nat.card G = Nat.card (Q p n G) := by
  letI := act p n G
  have e := MulAction.sigmaFixedByEquivOrbitsProdGroup G (PTuple p n G)
  have h1 : chi p n G = Nat.card (Quotient (MulAction.orbitRel G (PTuple p n G))) := by
    refine Nat.card_congr (Quotient.congr (Equiv.refl _) fun a b => ?_)
    constructor
    · rintro ⟨g, hg⟩
      refine (MulAction.orbitRel G (PTuple p n G)).symm ?_
      exact ⟨g, Subtype.ext (funext fun i => (hg i).symm)⟩
    · intro h
      obtain ⟨g, hg⟩ := (MulAction.orbitRel G (PTuple p n G)).symm h
      exact ⟨g, fun i => (congrFun (congrArg Subtype.val hg) i).symm⟩
  rw [h1, ← Nat.card_prod, ← Nat.card_congr e]
  have key : ∀ (g : G) (t : PTuple p n G), g • t = t ↔ ∀ i, Commute g (t.1 i) := by
    intro g t
    constructor
    · intro h i
      have := congrFun (congrArg Subtype.val h) i
      exact mul_inv_eq_iff_eq_mul.1 this
    · intro h
      exact Subtype.ext (funext fun i => mul_inv_eq_iff_eq_mul.2 (h i))
  exact Nat.card_congr
    { toFun := fun x => ⟨(x.1, x.2.1.1), x.2.1.2, (key _ _).1 x.2.2⟩
      invFun := fun x => ⟨x.1.1, ⟨⟨x.1.2, x.2.1⟩, (key _ _).2 x.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma cons_mem {p n : ℕ} {G : Type} [Group G] {g : G} {t : Fin n → G}
    (hg : ∃ k : ℕ, g ^ p ^ k = 1) (ht : t ∈ PTuple p n G) (hc : ∀ i, Commute g (t i)) :
    (Fin.cons g t : Fin (n + 1) → G) ∈ PTuple p (n + 1) G := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact Commute.refl _
    · simpa using hc j
    · simpa using (hc i).symm
    · simpa using ht.1 i j
  · refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hg
    · simpa using ht.2 i

lemma card_Q_pgroup (p n : ℕ) (G : Type) [Group G] (hG : IsPGroup p G) :
    Nat.card (Q p n G) = Nat.card (PTuple p (n + 1) G) :=
  Nat.card_congr
    { toFun := fun x => ⟨Fin.cons x.1.1 x.1.2, cons_mem (hG _) x.2.1 x.2.2⟩
      invFun := fun t => ⟨(t.1 0, fun i => t.1 i.succ),
        ⟨fun i j => t.2.1 _ _, fun i => t.2.2 _⟩, fun i => t.2.1 _ _⟩
      left_inv := fun x => by simp
      right_inv := fun t => Subtype.ext (Fin.cons_self_tail t.1) }

/-- Reduction on a circle. -/
def redEquiv (p n : ℕ) (G : Type) [Group G] :
    (Σ g : {g : G // ∃ k : ℕ, g ^ p ^ k = 1}, Q p n (Subgroup.centralizer ({g.1} : Set G))) ≃
      Q p (n + 1) G where
  toFun x := ⟨(x.2.1.1.1, Fin.cons x.1.1 fun i => (x.2.1.2 i).1),
    cons_mem x.1.2 ⟨fun i j => congrArg Subtype.val (x.2.2.1.1 i j), fun i => by
      obtain ⟨k, hk⟩ := x.2.2.1.2 i
      exact ⟨k, congrArg Subtype.val hk⟩⟩
      (fun i => (Subgroup.mem_centralizer_singleton_iff.1 (x.2.1.2 i).2).symm), fun i => by
      refine Fin.cases ?_ (fun i => ?_) i
      · exact Subgroup.mem_centralizer_singleton_iff.1 x.2.1.1.2
      · exact congrArg Subtype.val (x.2.2.2 i)⟩
  invFun y := ⟨⟨y.1.2 0, y.2.1.2 0⟩,
    ⟨(⟨y.1.1, Subgroup.mem_centralizer_singleton_iff.2 (y.2.2 0)⟩,
      fun i => ⟨y.1.2 i.succ, Subgroup.mem_centralizer_singleton_iff.2 (y.2.1.1 i.succ 0)⟩),
      ⟨fun i j => Subtype.ext (y.2.1.1 _ _), fun i => by
        obtain ⟨k, hk⟩ := y.2.1.2 i.succ
        exact ⟨k, Subtype.ext hk⟩⟩, fun i => Subtype.ext (y.2.2 i.succ)⟩⟩
  left_inv x := rfl
  right_inv y := Subtype.ext (Prod.ext rfl (Fin.cons_self_tail y.1.2))

/-- Holonomies. -/
def hol {p d : ℕ} {G : Type} [Group G] (hG : IsPGroup p G) (f : Flat d G) : PTuple p d G :=
  ⟨fun i => f (Pi.mulSingle i (Multiplicative.ofAdd 1)),
    fun _ _ => (Commute.all _ _).map f, fun _ => hG _⟩

lemma hol_bij {p d : ℕ} {G : Type} [Group G] (hG : IsPGroup p G) :
    Function.Bijective (hol (d := d) hG) := by
  constructor
  · intro f g h
    refine MonoidHom.pi_ext fun i x => ?_
    have h1 : (f.comp (MonoidHom.mulSingle (fun _ : Fin d => Multiplicative ℤ) i)) =
        g.comp (MonoidHom.mulSingle (fun _ : Fin d => Multiplicative ℤ) i) :=
      MonoidHom.ext_mint (congrFun (congrArg Subtype.val h) i)
    exact DFunLike.congr_fun h1 x
  · intro t
    have hc : Pairwise fun i j => ∀ x y, Commute (zpowersHom G (t.1 i) x) (zpowersHom G (t.1 j) y) :=
      fun i j _ x y => by
        simp only [zpowersHom_apply]
        exact (t.2.1 i j).zpow_zpow _ _
    refine ⟨MonoidHom.noncommPiCoprod (fun i => zpowersHom G (t.1 i)) hc, Subtype.ext (funext fun i => ?_)⟩
    show MonoidHom.noncommPiCoprod (fun i => zpowersHom G (t.1 i)) hc (Pi.mulSingle i _) = _
    rw [MonoidHom.noncommPiCoprod_mulSingle]
    simp

lemma finrank_states (p n : ℕ) (G : Type) [Group G] [Finite G] (hG : IsPGroup p G) :
    Module.finrank ℂ (States n G) = chi p n G := by
  classical
  let q : Flat n G → Quotient (conjSetoid p n G) := fun f => Quotient.mk _ (hol hG f)
  have hq : Function.Surjective q := Quotient.mk_surjective.comp (hol_bij hG).2
  have hr : States n G = LinearMap.range (LinearMap.funLeft ℂ ℂ q) := by
    ext ψ
    constructor
    · intro h
      have hf : ∀ a b, q a = q b → ψ a = ψ b := by
        intro a b hab
        obtain ⟨g, hg⟩ := Quotient.exact hab
        have : b = (MulAut.conj g).toMonoidHom.comp a :=
          (hol_bij hG).1 (Subtype.ext (funext hg))
        rw [this]
        exact (h g a).symm
      refine ⟨fun x => ψ (Function.surjInv hq x), funext fun f => ?_⟩
      exact hf _ _ (Function.surjInv_eq hq _)
    · rintro ⟨φ, rfl⟩ g f
      have hs : (conjSetoid p n G).r (hol hG f)
          (hol hG ((MulAut.conj g).toMonoidHom.comp f)) := ⟨g, fun i => rfl⟩
      have hs' : q f = q ((MulAut.conj g).toMonoidHom.comp f) :=
        Quotient.sound (s := conjSetoid p n G) hs
      exact (congrArg φ hs').symm
  haveI : Finite (Quotient (conjSetoid p n G)) := inferInstance
  letI := Fintype.ofFinite (Quotient (conjSetoid p n G))
  rw [hr, LinearMap.finrank_range_of_inj (LinearMap.funLeft_injective_of_surjective ℂ ℂ q hq),
    Module.finrank_fintype_fun_eq_card, chi, Nat.card_eq_fintype_card]

end OMA_Helpers

open OMA.S_mo_348443 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_348443.main := by
  intro p _ G _ _ n
  have h0 : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  refine ⟨fun hG => ⟨?_, finrank_states p n G hG⟩, ?_, fun hG hc => ?_, ?_⟩
  · rw [Z, eq_div_iff h0, Nat.card_congr (Equiv.ofBijective _ (hol_bij (d := n + 1) hG)),
      ← card_Q_pgroup p n G hG, ← chi_mul]
    push_cast
    rfl
  · classical
    letI := Fintype.ofFinite {g : G // ∃ k : ℕ, g ^ p ^ k = 1}
    have h := chi_mul p (n + 1) G
    rw [← Nat.card_congr (redEquiv p n G), Nat.card_sigma] at h
    simp only [← chi_mul] at h
    rw [finsum_eq_sum_of_fintype, ← mul_left_inj' h0, Finset.sum_mul]
    have h' := congrArg (Nat.cast : ℕ → ℚ) h
    push_cast at h'
    rw [h']
    refine Finset.sum_congr rfl fun g _ => ?_
    field_simp
  · have h := chi_mul p n G
    have e : Nat.card (Q p n G) = Nat.card (G × (Fin n → G)) :=
      Nat.card_congr (Equiv.subtypeUnivEquiv fun x =>
        ⟨⟨fun _ _ => hc _ _, fun _ => hG _⟩, fun _ => hc _ _⟩)
    rw [e, Nat.card_prod, Nat.card_fun, Nat.card_fin, mul_comm] at h
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h
  · have h := chi_mul p 0 G
    have e : Nat.card (Q p 0 G) = Nat.card (G × (Fin 0 → G)) :=
      Nat.card_congr (Equiv.subtypeUnivEquiv fun x =>
        ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩)
    rw [e, Nat.card_prod, Nat.card_fun, Nat.card_fin, mul_comm] at h
    simpa using Nat.eq_of_mul_eq_mul_left Nat.card_pos h
