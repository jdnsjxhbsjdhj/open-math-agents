import OMAStatements.S_mo_354087
import Mathlib

open OMA.S_mo_354087

namespace MO354087

lemma renSat (M : Struct) (φ : InfFormula) (ρ : Nat → M.Dom) (s : Nat → Nat) :
    Sat M ρ (renInf s φ) ↔ Sat M (ρ ∘ s) φ := by
  induction φ generalizing ρ s with
  | eq | mem | bot => simp [renInf, Sat]
  | imp _ _ ih ig => simp only [renInf, Sat, ih, ig]
  | bigConj _ ih => simp only [renInf, Sat, ih]
  | all φ ih =>
    simp only [renInf, Sat]
    apply forall_congr'
    intro a
    rw [ih]
    have e : consEnv a ρ ∘ liftRen s = consEnv a (ρ ∘ s) := by
      funext i
      cases i <;> rfl
    rw [e]

lemma sound (A : InfFormula → Prop) (φ : InfFormula) (h : Provable A φ) : Valid φ := by
  induction h <;> intro M ρ <;> try simp only [Sat, infNeg]
  case axK => exact fun a _ => a
  case axS => exact fun f g a => f a (g a)
  case axDNE => exact Classical.byContradiction
  case axEqSymm => exact Eq.symm
  case axEqTrans => exact Eq.trans
  case axEqMemL => exact fun e h => e ▸ h
  case axEqMemR => exact fun e h => e ▸ h
  case axAllInst φ v _ _ =>
    intro h
    rw [subst0Inf, renSat]
    convert h (ρ v) using 1
    funext i
    cases i <;> rfl
  case axBigConjElim f n _ _ => exact fun h => h n
  case mp ih ig =>
    have t := ih M ρ
    rw [Sat] at t
    exact t (ig M ρ)
  case allIntro ih =>
    intro h a
    have t := ih M (consEnv a ρ)
    rw [Sat, liftInf, renSat] at t
    exact t h
  case bigConjIntro ih =>
    intro h n
    have t := ih n M ρ
    rw [Sat] at t
    exact t h

lemma witness (A : InfFormula → Prop) (φ : InfFormula) :
    Provable A φ ↔ ∃ p, ProofChecks A p φ := by
  constructor
  · intro h
    induction h with
    | axK a b => exact ⟨.axK _ _, a, b, rfl⟩
    | axS a b c => exact ⟨.axS _ _ _, a, b, c, rfl⟩
    | axDNE a => exact ⟨.axDNE _, a, rfl⟩
    | axEqRefl i a => exact ⟨.axEqRefl i, a, rfl⟩
    | axEqSymm i j a b => exact ⟨.axEqSymm i j, a, b, rfl⟩
    | axEqTrans i j k a b c => exact ⟨.axEqTrans i j k, a, b, c, rfl⟩
    | axEqMemL i j k a b c => exact ⟨.axEqMemL i j k, a, b, c, rfl⟩
    | axEqMemR i j k a b c => exact ⟨.axEqMemR i j k, a, b, c, rfl⟩
    | axAllInst v a b => exact ⟨.axAllInst _ v, a, b, rfl⟩
    | axBigConjElim n a b => exact ⟨.axBigConjElim _ n, a, b, rfl⟩
    | @mp f g _ _ ih ig =>
      obtain ⟨p, hp⟩ := ih
      obtain ⟨q, hq⟩ := ig
      exact ⟨.mp f g p q, rfl, hp, hq⟩
    | allIntro a b _ ih =>
      obtain ⟨p, hp⟩ := ih
      exact ⟨.allIntro _ _ p, a, b, rfl, hp⟩
    | bigConjIntro a b _ ih =>
      choose ps hps using ih
      exact ⟨.bigConjIntro _ _ ps, a, b, rfl, hps⟩
  · rintro ⟨p, h⟩
    induction p generalizing φ <;> rw [ProofChecks] at h
    case axK => obtain ⟨a,b,rfl⟩ := h; exact .axK a b
    case axS => obtain ⟨a,b,c,rfl⟩ := h; exact .axS a b c
    case axDNE => obtain ⟨a,rfl⟩ := h; exact .axDNE a
    case axEqRefl => obtain ⟨a,rfl⟩ := h; exact .axEqRefl _ a
    case axEqSymm => obtain ⟨a,b,rfl⟩ := h; exact .axEqSymm _ _ a b
    case axEqTrans => obtain ⟨a,b,c,rfl⟩ := h; exact .axEqTrans _ _ _ a b c
    case axEqMemL => obtain ⟨a,b,c,rfl⟩ := h; exact .axEqMemL _ _ _ a b c
    case axEqMemR => obtain ⟨a,b,c,rfl⟩ := h; exact .axEqMemR _ _ _ a b c
    case axAllInst v => obtain ⟨a,b,rfl⟩ := h; exact .axAllInst v a b
    case axBigConjElim n => obtain ⟨a,b,rfl⟩ := h; exact .axBigConjElim n a b
    case mp ih ig =>
      obtain ⟨rfl,a,b⟩ := h
      exact .mp (ih _ a) (ig _ b)
    case allIntro ih =>
      obtain ⟨a,b,rfl,c⟩ := h
      exact .allIntro a b (ih _ c)
    case bigConjIntro ih =>
      obtain ⟨a,b,rfl,c⟩ := h
      exact .bigConjIntro a b (fun n => ih n _ (c n))

def ren (s : Nat → Nat) : FOFormula → FOFormula
  | .eq i j => .eq (s i) (s j)
  | .mem i j => .mem (s i) (s j)
  | .bot => .bot
  | .imp f g => .imp (ren s f) (ren s g)
  | .all f => .all (ren (liftRen s) f)

lemma renFO (M : Struct) (φ : FOFormula) (ρ : Nat → M.Dom) (s : Nat → Nat) :
    FOSat M ρ (ren s φ) ↔ FOSat M (ρ ∘ s) φ := by
  induction φ generalizing ρ s with
  | eq | mem | bot => simp [ren, FOSat]
  | imp _ _ ih ig => simp only [ren, FOSat, ih, ig]
  | all φ ih =>
    simp only [ren, FOSat]
    apply forall_congr'
    intro a
    rw [ih]
    have e : consEnv a ρ ∘ liftRen s = consEnv a (ρ ∘ s) := by
      funext i
      cases i <;> rfl
    rw [e]

lemma agree (M : Struct) (φ : FOFormula) (k : Nat) (ρ τ : Nat → M.Dom)
    (hc : FOClosedAt k φ) (h : ∀ i, i < k → ρ i = τ i) :
    FOSat M ρ φ ↔ FOSat M τ φ := by
  induction φ generalizing k ρ τ <;> rw [FOClosedAt] at hc <;> simp only [FOSat]
  case eq i j => rw [h i hc.1, h j hc.2]
  case mem i j => rw [h i hc.1, h j hc.2]
  case imp ih ig => rw [ih k ρ τ hc.1 h, ig k ρ τ hc.2 h]
  case all ih =>
    apply forall_congr'
    intro a
    apply ih _ _ _ hc
    rintro (_|i) hi
    · rfl
    · exact h i (Nat.lt_of_succ_lt_succ hi)

variable {M N : Struct}

def tr (I : Interp M N) : FOFormula → FOFormula
  | .eq i j => .eq i j
  | .mem i j => ren (consEnv i (fun _ => j)) I.relF
  | .bot => .bot
  | .imp f g => .imp (tr I f) (tr I g)
  | .all f => .all (.imp I.domF (tr I f))

lemma dom (I : Interp M N) (a : M.Dom) (ρ : Nat → M.Dom) :
    FOSat M (consEnv a ρ) I.domF ↔ ∃ x, I.map x = a := by
  rw [I.dom_spec]
  apply agree _ _ _ _ _ I.dom_closed
  intro i hi
  have : i = 0 := by omega
  subst i
  rfl

lemma translate (I : Interp M N) (f : FOFormula) (ρ : Nat → N.Dom) :
    FOSat M (I.map ∘ ρ) (tr I f) ↔ FOSat N ρ f := by
  induction f generalizing ρ with
  | eq i j =>
    simp only [tr, FOSat, Function.comp_apply]
    exact ⟨I.map_inj _ _, congrArg I.map⟩
  | mem i j =>
    rw [tr, renFO, FOSat, I.rel_spec]
    apply agree _ _ _ _ _ I.rel_closed
    intro n hn
    interval_cases n <;> rfl
  | bot => simp [tr, FOSat]
  | imp f g ih ig => simp only [tr, FOSat, ih, ig]
  | all f ih =>
    simp only [tr, FOSat, dom]
    have e (x : N.Dom) : consEnv (I.map x) (I.map ∘ ρ) = I.map ∘ consEnv x ρ := by
      funext i
      cases i <;> rfl
    constructor
    · intro h x
      rw [← ih, ← e]
      exact h _ ⟨x, rfl⟩
    · rintro h _ ⟨x, rfl⟩
      rw [e, ih]
      exact h x

def both (f g : FOFormula) : FOFormula := .imp (.imp f (.imp g .bot)) .bot

lemma transfer (I : Interp M N) (S : N.Dom → Prop) (h : IsDefinable N S) :
    IsDefinable M (fun a => ∃ x, I.map x = a ∧ S x) := by
  obtain ⟨f, p, hf⟩ := h
  refine ⟨both I.domF (tr I f), I.map ∘ p, fun a => ?_⟩
  have e (x : N.Dom) : consEnv (I.map x) (I.map ∘ p) = I.map ∘ consEnv x p := by
    funext i
    cases i <;> rfl
  simp only [both, FOSat, dom]
  constructor
  · rintro ⟨x, rfl, hx⟩ hn
    apply hn ⟨x, rfl⟩
    rw [e, translate, ← hf]
    exact hx
  · intro hn
    by_contra he
    apply hn
    rintro ⟨x, rfl⟩ ht
    rw [e, translate, ← hf] at ht
    exact he ⟨x, rfl, ht⟩

def mix (p q : Nat → M.Dom) (n : Nat) : M.Dom :=
  if n % 2 = 0 then p (n / 2) else q (n / 2)

def leftRen : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => 2 * n + 2

def rightRen : Nat → Nat
  | 0 => 0
  | n + 1 => 2 * n + 3

lemma liar (D : DiagSystem M) (f g : FOFormula) (p q : Nat → M.Dom) :
    ∃ σ, FOSat M (fun _ => M.d₀) σ ↔
      ∀ y, FOSat M (consEnv (D.code σ) (consEnv y p)) f →
        FOSat M (consEnv y q) g → False := by
  obtain ⟨σ, hs⟩ := D.diag (.all (.imp (ren leftRen f) (.imp (ren rightRen g) .bot)))
    (mix (M := M) p q)
  refine ⟨σ, hs.trans ?_⟩
  simp only [FOSat, renFO]
  apply forall_congr'
  intro y
  let r := consEnv y (consEnv (D.code σ) (mix (M := M) p q))
  have hl : r ∘ leftRen = consEnv (D.code σ) (consEnv y p) := by
    funext i
    match i with
    | 0 | 1 => rfl
    | n + 2 =>
      change mix (M := M) p q (2 * n) = p n
      simp [mix]
  have hr : r ∘ rightRen = consEnv y q := by
    funext i
    match i with
    | 0 => rfl
    | n + 1 =>
      change mix (M := M) p q (2 * n + 1) = q n
      unfold mix
      rw [if_neg (by omega), show (2 * n + 1) / 2 = n by omega]
  change (FOSat M (r ∘ leftRen) f → FOSat M (r ∘ rightRen) g → False) ↔ _
  rw [hl, hr]

lemma two (S : boolStruct.Dom → Prop) : IsDefinable boolStruct S := by
  change Bool → Prop at S
  by_cases a : S false <;> by_cases b : S true
  · refine ⟨.eq 0 0, fun _ => false, ?_⟩
    intro x
    change Bool at x
    cases x <;> simp [FOSat, a, b]
  · refine ⟨.eq 0 1, fun _ => false, ?_⟩
    intro x
    change Bool at x
    cases x <;> simp [FOSat, consEnv, a, b] <;> rfl
  · refine ⟨.eq 0 1, fun _ => true, ?_⟩
    intro x
    change Bool at x
    cases x <;> simp [FOSat, consEnv, a, b] <;> rfl
  · refine ⟨.bot, fun _ => false, ?_⟩
    intro x
    change Bool at x
    cases x <;> simp [FOSat, a, b]

end MO354087

open MO354087

theorem OMA.solution : type_of% @OMA.S_mo_354087.main := by
  refine ⟨sound, witness, ?_, fun _ _ I S => transfer I S, ?_, two⟩
  · rintro I Fs hc φ ⟨i, hi⟩
    constructor
    · intro hv
      obtain ⟨p, hp⟩ := (witness _ _).mp ((hc i φ hi).mp hv)
      exact ⟨i, p, hi, hp⟩
    · rintro ⟨j, p, hj, hp⟩
      exact (hc j φ hj).mpr ((witness _ _).mpr ⟨p, hp⟩)
  · rintro M D A c s hinj ha hv ⟨f, p, hf⟩ ⟨g, q, hg⟩
    obtain ⟨σ, hs⟩ := liar D f g p q
    let t := InfFormula.imp s (embedFO σ)
    have hn : ¬ Valid t := by
      intro h
      exact hs.mp ((hv σ).mpr h) (c t) ((hf σ _).mp rfl)
        ((hg _).mp ⟨t, ha σ, rfl, h⟩)
    apply hn
    apply (hv σ).mp
    apply hs.mpr
    intro y hy hgy
    obtain ⟨φ, _, he, hφ⟩ := (hg y).mpr hgy
    have e : φ = t := hinj _ _ (he.trans ((hf σ y).mpr hy))
    exact hn (e ▸ hφ)
