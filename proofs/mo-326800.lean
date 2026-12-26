import OMAStatements.S_mo_326800

namespace OMA.P_mo_326800

open OMA.S_mo_326800 CategoryTheory Simplicial FirstOrder

universe u

section basic
variable (A : SRing.{u})

lemma d1s (a : A _⦋0⦌) : (A.δ 1).hom ((A.σ 0).hom a) = a := by
  have := A.δ_comp_σ_succ (i := (0 : Fin 1))
  exact congrArg (fun f => f.hom a) this
lemma d0s (a : A _⦋0⦌) : (A.δ 0).hom ((A.σ 0).hom a) = a := by
  have := A.δ_comp_σ_self (i := (0 : Fin 1))
  exact congrArg (fun f => f.hom a) this

def J : Ideal (A _⦋0⦌) where
  carrier := {a | Htpy A 0 a}
  zero_mem' := ⟨0, map_zero _, map_zero _⟩
  add_mem' := by
    rintro a b ⟨h, h1, h2⟩ ⟨k, k1, k2⟩
    exact ⟨h + k, by rw [map_add, h1, k1, add_zero], by rw [map_add, h2, k2]⟩
  smul_mem' := by
    rintro c a ⟨h, h1, h2⟩
    exact ⟨(A.σ 0).hom c * h, by rw [map_mul, h1, mul_zero], by rw [map_mul, h2, d0s]; rfl⟩

lemma span_eq : Ideal.span {a : A _⦋0⦌ | Htpy A 0 a} = J A := Ideal.span_eq (J A)

lemma htpy_iff (a b : A _⦋0⦌) : Htpy A a b ↔
    (Ideal.Quotient.mk (Ideal.span {a : A _⦋0⦌ | Htpy A 0 a}) a) = Ideal.Quotient.mk _ b := by
  rw [eq_comm, Ideal.Quotient.eq, span_eq]
  constructor
  · rintro ⟨h, h1, h2⟩
    exact ⟨h - (A.σ 0).hom a, by rw [map_sub, h1, d1s, sub_self], by rw [map_sub, h2, d0s]⟩
  · rintro ⟨h, h1, h2⟩
    exact ⟨h + (A.σ 0).hom a, by rw [map_add, h1, d1s, zero_add],
      by rw [map_add, h2, d0s, sub_add_cancel]⟩
end basic

lemma value_map {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) {β : Type}
    (t : Language.ring.Term β) (v : β → R) : f (value R t v) = value S t (fun i => f (v i)) := by
  letI := Ring.compatibleRingOfRing R
  letI := Ring.compatibleRingOfRing S
  unfold value
  induction t with
  | var i => rfl
  | func g ts ih =>
    simp only [Language.Term.realize]
    cases g with
    | add => exact (map_add f _ _).trans (congrArg₂ (· + ·) (ih 0) (ih 1))
    | mul => exact (map_mul f _ _).trans (congrArg₂ (· * ·) (ih 0) (ih 1))
    | neg => exact (map_neg f _).trans (congrArg (- ·) (ih 0))
    | zero => exact map_zero f
    | one => exact map_one f

lemma transport (A : SRing.{u}) {α : Type} {n : ℕ} (φ : Language.ring.BoundedFormula α n)
    (v : α → A _⦋0⦌) (xs : Fin n → A _⦋0⦌) :
    HTruth A φ v xs ↔
      Truth (Pi0 A) φ (fun i => Ideal.Quotient.mk _ (v i)) (fun i => Ideal.Quotient.mk _ (xs i)) := by
  induction φ with
  | falsum => exact Iff.rfl
  | equal s t =>
    refine (htpy_iff A _ _).trans ?_
    rw [value_map, value_map]
    have : (fun i => (Ideal.Quotient.mk (Ideal.span {a : A _⦋0⦌ | Htpy A 0 a})) (Sum.elim v xs i)) =
        Sum.elim (fun i => Ideal.Quotient.mk _ (v i)) (fun i => Ideal.Quotient.mk _ (xs i)) := by
      funext i; cases i <;> rfl
    rw [this]; exact Iff.rfl
  | rel r _ => exact Empty.elim r
  | imp φ ψ h1 h2 => exact imp_congr (h1 xs) (h2 xs)
  | all φ ih =>
    have key : ∀ x : A _⦋0⦌, (fun i => Ideal.Quotient.mk (Ideal.span {a : A _⦋0⦌ | Htpy A 0 a})
        ((Fin.snoc xs x : Fin _ → A _⦋0⦌) i)) =
        (Fin.snoc (fun i => Ideal.Quotient.mk _ (xs i)) (Ideal.Quotient.mk _ x) : Fin _ → Pi0 A) := by
      intro x; funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    constructor
    · intro h y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      have := (ih _).1 (h x)
      rw [key] at this; exact this
    · intro h x
      refine (ih _).2 ?_
      rw [key]; exact h (Ideal.Quotient.mk _ x)

lemma truth_equiv {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) {α : Type} {n : ℕ}
    (φ : Language.ring.BoundedFormula α n) (v : α → R) (xs : Fin n → R) :
    Truth R φ v xs ↔ Truth S φ (fun i => e (v i)) (fun i => e (xs i)) := by
  letI := Ring.compatibleRingOfRing R
  letI := Ring.compatibleRingOfRing S
  exact (Language.StrongHomClass.realize_boundedFormula (Ring.languageEquivEquivRingEquiv.symm e) φ).symm

lemma truth_sentence {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S)
    (φ : Language.ring.Sentence) (v : Empty → R) (xs : Fin 0 → R) (w : Empty → S) (ys : Fin 0 → S) :
    Truth R φ v xs ↔ Truth S φ w ys := by
  rw [truth_equiv e, Subsingleton.elim (fun i => e (v i)) w, Subsingleton.elim (fun i => e (xs i)) ys]

/-! ### The square-zero extension by a shifted module -/

section example_
variable (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M]

/-- Additive 1-cocycles on a simplex. -/
def Coc (X : Type) : Submodule R (X → X → M) where
  carrier := {c | ∀ i j k, c i j + c j k = c i k}
  zero_mem' := fun _ _ _ => add_zero _
  add_mem' := by
    intro a b ha hb i j k
    simp only [Pi.add_apply, ← ha i j k, ← hb i j k]; abel
  smul_mem' := by
    intro r a ha i j k
    simp only [Pi.smul_apply, ← ha i j k, smul_add]

variable {R M}
lemma Coc.self {X : Type} (c : Coc R M X) (i : X) : c.1 i i = 0 := by
  have := c.2 i i i; simpa using this

def pull {X Y : Type} (f : X → Y) : Coc R M Y →ₗ[R] Coc R M X where
  toFun c := ⟨fun i j => c.1 (f i) (f j), fun _ _ _ => c.2 _ _ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (R M)
local instance opMod (X : Type) : Module Rᵐᵒᵖ (Coc R M X) :=
  Module.compHom _ ((RingHom.id R).fromOpposite fun _ _ => mul_comm _ _)
local instance opCentral (X : Type) : IsCentralScalar R (Coc R M X) := ⟨fun _ _ => rfl⟩

def Ex : SRing.{u} where
  obj n := CommRingCat.of (TrivSqZeroExt R (Coc R M (Fin (n.unop.len + 1))))
  map f := CommRingCat.ofHom (TrivSqZeroExt.map (pull f.unop.toOrderHom)).toRingHom
  map_id n := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro x
    exact AlgHom.congr_fun (TrivSqZeroExt.map_id (R' := R) (M := Coc R M (Fin (n.unop.len + 1)))) x
  map_comp f g := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro x
    exact AlgHom.congr_fun (TrivSqZeroExt.map_comp_map (R' := R)
      (pull (M := M) f.unop.toOrderHom) (pull (M := M) g.unop.toOrderHom)) x

lemma dfst {n : ℕ} (i : Fin (n + 2)) (x : (Ex R M) _⦋n + 1⦌) :
    TrivSqZeroExt.fst (((Ex R M).δ i).hom x) = TrivSqZeroExt.fst x := TrivSqZeroExt.fst_map _ _
lemma dsnd {n : ℕ} (i : Fin (n + 2)) (x : (Ex R M) _⦋n + 1⦌) (a b : Fin (n + 1)) :
    (TrivSqZeroExt.snd (((Ex R M).δ i).hom x)).1 a b =
      (TrivSqZeroExt.snd x).1 (i.succAbove a) (i.succAbove b) :=
  congrArg (fun c => c.1 a b) (TrivSqZeroExt.snd_map (pull (SimplexCategory.δ i).toOrderHom) x)

lemma sub0 (x y : (Ex R M) _⦋0⦌) (h : TrivSqZeroExt.fst x = TrivSqZeroExt.fst y) : x = y := by
  refine TrivSqZeroExt.ext h (Subtype.ext ?_)
  funext i j
  obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
  rw [Coc.self, Coc.self]

lemma htpy_ex (x : (Ex R M) _⦋0⦌) (h : Htpy (Ex R M) 0 x) : x = 0 := by
  obtain ⟨k, h1, h2⟩ := h
  apply sub0
  exact (congrArg (TrivSqZeroExt.fst (R := R) (M := Coc R M (Fin 1))) h2).symm.trans ((dfst R M 0 k).trans
    ((dfst R M 1 k).symm.trans (congrArg (TrivSqZeroExt.fst (R := R) (M := Coc R M (Fin 1))) h1)))

def fstHom : (Ex R M) _⦋0⦌ →+* R := (TrivSqZeroExt.fstHom R R (Coc R M (Fin 1))).toRingHom

noncomputable def pi0Ex : Pi0 (Ex R M) ≃+* R := by
  have hs : Ideal.span {a : (Ex R M) _⦋0⦌ | Htpy (Ex R M) 0 a} = ⊥ :=
    Ideal.span_eq_bot.2 fun x hx => htpy_ex R M x hx
  refine (Ideal.quotEquivOfEq hs).trans ((RingEquiv.quotientBot _).trans
    (RingEquiv.ofBijective (fstHom R M) ⟨fun x y h => sub0 R M x y h, fun r => ?_⟩))
  exact ⟨TrivSqZeroExt.inl (M := Coc R M (Fin 1)) r, rfl⟩

/-- The value of a 1-simplex on the edge. -/
def ev : Z1 (Ex R M) →+ M where
  toFun x := (TrivSqZeroExt.snd (R := R) (M := Coc R M (Fin 2)) x.1).1 0 1
  map_zero' := rfl
  map_add' _ _ := rfl

lemma ev_inj : Function.Injective (ev R M) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h0 : ((Ex R M).δ 0).hom x.1 = 0 := x.2.1
  have hf : TrivSqZeroExt.fst (R := R) (M := Coc R M (Fin 2)) x.1 = 0 := by
    rw [← dfst R M 0 x.1, h0]; rfl
  have h01 : (TrivSqZeroExt.snd (R := R) (M := Coc R M (Fin 2)) x.1).1 0 1 = 0 := hx
  have h10 : (TrivSqZeroExt.snd (R := R) (M := Coc R M (Fin 2)) x.1).1 1 0 = 0 := by
    have := (TrivSqZeroExt.snd (R := R) (M := Coc R M (Fin 2)) x.1).2 1 0 1
    rw [h01, add_zero, Coc.self] at this; exact this
  refine Subtype.ext (TrivSqZeroExt.ext hf (Subtype.ext ?_))
  funext i j
  change Fin 2 at i
  change Fin 2 at j
  fin_cases i <;> fin_cases j
  · exact Coc.self _ _
  · exact h01
  · exact h10
  · exact Coc.self _ _

lemma ev_surj : Function.Surjective (ev R M) := by
  intro m
  let c : Coc R M (Fin 2) := ⟨fun i j => (if j = 1 then m else 0) - (if i = 1 then m else 0), by
    intro i j k; exact add_comm _ _ |>.trans (sub_add_sub_cancel _ _ _)⟩
  let x : (Ex R M) _⦋1⦌ := TrivSqZeroExt.inr (R := R) c
  have hx : ∀ i, ((Ex R M).δ (n := 0) i).hom x = 0 := fun i => sub0 R M _ _ (dfst R M i x)
  refine ⟨⟨x, hx 0, hx 1⟩, ?_⟩
  change (if (1 : Fin 2) = 1 then m else 0) - (if (0 : Fin 2) = 1 then m else 0) = m
  simp

lemma B1_ex : (B1 (Ex R M)).addSubgroupOf (Z1 (Ex R M)) = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨w, ⟨h0, h1⟩, h2⟩
  change x = 0
  apply ev_inj
  rw [map_zero]
  have h0 : ((Ex R M).δ (n := 1) 0).hom w = 0 := h0
  have h1 : ((Ex R M).δ (n := 1) 1).hom w = 0 := h1
  have h2 : ((Ex R M).δ (n := 1) 2).hom w = x.1 := h2
  change (TrivSqZeroExt.snd (R := R) (M := Coc R M (Fin 2)) x.1).1 0 1 = 0
  have e0 := dsnd R M (n := 1) 0 w 0 1
  have e1 := dsnd R M (n := 1) 1 w 0 1
  have e2 := dsnd R M (n := 1) 2 w 0 1
  rw [h0] at e0
  rw [h1] at e1
  rw [h2] at e2
  refine e2.trans ?_
  have hc := (TrivSqZeroExt.snd (R := R) (M := Coc R M (Fin 3)) w).2 0 1 2
  have e0' : (TrivSqZeroExt.snd (R := R) (M := Coc R M (Fin 3)) w).1 1 2 = 0 := e0.symm
  have e1' : (TrivSqZeroExt.snd (R := R) (M := Coc R M (Fin 3)) w).1 0 2 = 0 := e1.symm
  rw [e0', e1', add_zero] at hc
  exact hc

noncomputable def pi1Ex : Pi1 (Ex R M) ≃+ M :=
  (QuotientAddGroup.quotientAddEquivOfEq (B1_ex R M)).trans
    (QuotientAddGroup.quotientBot.trans (AddEquiv.ofBijective (ev R M) ⟨ev_inj R M, ev_surj R M⟩))
end example_

theorem solution : type_of% @OMA.S_mo_326800.main.{u} := by
  refine ⟨fun A α n φ v xs => transport A φ v xs, ?_, ?_⟩
  · rintro A B ⟨e⟩ φ
    rw [transport, transport]
    exact truth_sentence e φ _ _ _ _
  · intro R M _ _ _
    refine ⟨Ex R M, ⟨pi0Ex R M⟩, ⟨pi1Ex R M⟩, fun φ => ?_⟩
    rw [transport]
    exact truth_sentence (pi0Ex R M) φ _ _ _ _

end OMA.P_mo_326800

theorem OMA.solution : type_of% @OMA.S_mo_326800.main := OMA.P_mo_326800.solution
