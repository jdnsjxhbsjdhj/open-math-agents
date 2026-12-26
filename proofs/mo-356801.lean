import OMAStatements.S_mo_356801
import Mathlib
open OMA.S_mo_356801 Or
open scoped Classical

variable {X : Type} {m : ℕ} (σ : Equiv.Perm X)

abbrev Thy := coloredDLOTheory

structure Dat (X : Type) where
  C : Type
  [o : LinearOrder C]
  [n : Nonempty C]
  c : C → X

instance (q : Dat X) : LinearOrder q.C := q.o

abbrev Str (q : Dat X) : FOStruct (coloredDLOLang X) :=
  ⟨q.C, q.n, fun
    | none, v => v (0 : Fin 2) < v (1 : Fin 2)
    | some x, v => x = q.c (v (0 : Fin 1))⟩

theorem skip {a b c d e : Prop} (h : e) : a ∨ b ∨ c ∨ d ∨ e := inr $ inr $ inr $ inr h

theorem cov {M v} k (f : Fin k → X) : eval M (coverDisjAux k f) v ↔ ∃ i, M.interp (some (f i)) fun _ => v 0 := by
  induction k <;> simp_all [coverDisjAux, eval, foOr, foNot, colorForm, Fin.exists_fin_succ, imp_iff_not_or]

theorem crit {q : Dat X} : Models (Str q) (Thy m X) ↔ ∀ x u, (∃ v < u, x = q.c v) ∧ (∃ v > u, x = q.c v) ∧ ∀ w > u, ∃ v > u, v < w ∧ x = q.c v := by
  simp [Models, coloredDLOTheory, or_imp, forall_and, ModelsSentence, eval, foEx, foAnd, foNot, foOr, ltForm, colorForm, coverSentence, cov, snocEnv, Equiv.surjective _ _, @forall_comm (FOSentence _)]
  grind

theorem norm (e : Fin m ≃ X) {M} (h : Models M (Thy m X)) : ∃ q, M = Str q := by
  let ⟨C, n, I⟩ := M
  have F : I = fun
    | none, v => I none ![v (0 : Fin 2), v (1 : Fin 2)]
    | some x, v => I (some x) ![v (0 : Fin 1)] := by
    funext r v
    cases r <;> congr <;> ext i <;> fin_cases i <;> rfl
  rw [F] at h ⊢
  choose c H using fun u => (cov _ _).1 (h _ (skip $ inr $ inr $ inr ⟨e, rfl⟩) u)
  let := @linearOrderOfSTO C (fun a b => I none ![a, b]) {
    irrefl := h _ (inl rfl)
    trans := h _ (inr $ inl rfl)
    trichotomous := fun a b g => not_imp_comm.1 (h _ (inr $ inr $ inl rfl) a b g) } _
  use ⟨C, e ∘ c⟩
  congr
  ext (_ | x) v; rfl
  exact ⟨fun g => by_contra fun k => h _ (inr $ inr $ inr $ inl ⟨_, _, k, rfl⟩) _ (· g (H _)), (· ▸ H _)⟩

theorem ef {n} (φ : FOFormula _ n) : ∀ {p q : Dat X}, Models (Str p) (Thy m X) → Models (Str q) (Thy m X) → ∀ (a : _ → p.C) (b : _ → q.C),
    (∀ i, p.c (a i) = q.c (b i) ∧ ∀ j, a i < a j ↔ b i < b j) → eval (Str p) φ a → eval (Str q) φ b := by
  induction φ with
  | eq => intros; simp_all [eval, le_antisymm_iff, ← not_lt]
  | rel r => cases r <;> intros <;> simp_all [eval]
  | bot => intros; assumption
  | imp _ _ i j => exact fun x y a b h k l => j x y a b h (k (i y x b a (by grind) l))
  | all φ i =>
    intro p q x y a b R H (v : q.C)
    by_contra N
    have K (u : p.C) (w : q.c v = p.c u) (k : ∀ i, (a i < u ↔ b i < v) ∧ (u < a i ↔ v < b i)) := N (i x y (snocEnv a u) (snocEnv b v) (by grind [snocEnv]) (H u))
    have h i (h : b i = v) := K (a i) (by grind) (by grind)
    have := p.n
    by_cases g : ∃ i, b i < v
    · by_cases f : ∃ i, v < b i
      · obtain ⟨i, o, _⟩ := Set.exists_max_image {i | b i < v} a (Set.toFinite _) g
        obtain ⟨j, z, _⟩ := Set.exists_min_image {i | v < b i} a (Set.toFinite _) f
        obtain ⟨u, _, _, w⟩ := (crit.1 x (q.c v) (a i)).2.2 (a j) (((R _).2 _).2 (lt_trans o z))
        exact K u w fun i => by grind
      let ⟨t, l⟩ := (Set.finite_range a).bddAbove
      let ⟨u, k, w⟩ := (crit.1 x (q.c v) t).2.1
      exact K u w fun i => by grind [l ⟨i, rfl⟩]
    let ⟨t, l⟩ := (Set.finite_range a).bddBelow
    let ⟨u, k, w⟩ := (crit.1 x (q.c v) t).1
    exact K u w fun i => by grind [l ⟨i, rfl⟩]

theorem p1 (h : 1 ≤ m) (e : Fin m ≃ X) : IsComplete (Thy m X) := by
  suffices k : IsConsistent (Thy m X) by
    have ⟨M, x⟩ := k
    have G {M N s} (x : Models M (Thy m X)) (y : Models N (Thy m X)) : ModelsSentence M s → ModelsSentence N s := by
      obtain ⟨p, rfl⟩ := norm e x
      obtain ⟨q, rfl⟩ := norm e y
      exact ef s x y _ _ nofun
    exact ⟨k, fun s => or_not.imp (fun h N y => G x y h) fun h N y g => h (G y x g)⟩
  let f (u : ℚ × X) : ℝ := u.1 + e.symm u.2 * √2
  let := LinearOrder.lift' f (by
    intro ⟨a, x⟩ ⟨b, y⟩ h
    by_cases k : y = x
    · simp_all [f]
    cases irrational_sqrt_two ⟨(a - b) / (e.symm y - e.symm x), by
      have : (e.symm y : ℝ) ≠ e.symm x := by simpa [Fin.val_inj]
      push_cast; grind⟩)
  have : Nonempty X := ⟨e ⟨0, h⟩⟩
  have G x s t (h : s < t) : ∃ u, s < f u ∧ f u < t ∧ x = u.2 :=
    let ⟨r, a, b⟩ := exists_rat_btwn (sub_lt_sub_right h (e.symm x * √2))
    ⟨(r, x), sub_lt_iff_lt_add.1 a, lt_sub_iff_add_lt.1 b, rfl⟩
  exact ⟨Str ⟨ℚ × X, Prod.snd⟩, crit.2 fun x u => ⟨let ⟨v, _, b⟩ := G x _ _ (sub_one_lt (f u)); ⟨v, b⟩, let ⟨v, a, _, b⟩ := G x _ _ (lt_add_one (f u)); ⟨v, a, b⟩, fun w => G x _ _⟩⟩

def Ren n := renameFormula (n := n) (coloredDLOLangIso σ)

theorem rc : ∀ k f, Ren σ _ (coverDisjAux k f) = coverDisjAux k (σ ∘ f)
  | 0, _ => rfl
  | k + 1, _ => congrArg (foOr _) (rc k _)

theorem rr {n} (φ : FOFormula _ n) : Ren σ _ (Ren σ.symm _ φ) = φ := by
  induction φ with
  | rel r v =>
    cases r
    · rfl
    · exact congrArg (fun y => @FOFormula.rel (coloredDLOLang X) _ (some y) v) (σ.apply_symm_apply _)
  | _ => simp_all [Ren, renameFormula]

theorem rt : ∀ φ, Thy m X φ → Thy m X (Ren σ _ φ) := by
  rintro _ (rfl | rfl | rfl | ⟨x, y, h, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨e, rfl⟩) <;> repeat first | exact inl rfl | exact inl ⟨_, rfl⟩ | exact inl ⟨_, _, by simpa, rfl⟩ | right
  exact ⟨e.trans σ, congrArg _ (rc σ _ _)⟩

theorem ren : renameTheory (coloredDLOLangIso σ) (Thy m X) = Thy m X :=
  funext fun φ => propext ⟨fun ⟨_, h, e⟩ => e ▸ rt σ _ h, fun h => ⟨_, rt σ.symm φ h, rr σ φ⟩⟩

theorem p2 (e : Fin m ≃ X) : HasFiniteOrderEquivModel (m := m) σ → σ = .refl X := by
  intro ⟨M, π, k, h, l, i, t⟩
  obtain ⟨q, rfl⟩ := norm e h
  injection t with _ E
  have I : ∀ k u, iterFn π k u = π^[k] u := fun k => k.rec (fun _ => rfl) fun _ h _ => h _
  have s : StrictMono π := fun a b h => (congr_fun₂ E none ![π a, π b]).mp (by
    change π.symm (π a) < π.symm (π b)
    simpa)
  obtain rfl : π = .refl _ := Equiv.ext fun u => (Function.Commute.id_right.iterate_pos_eq_iff_map_eq s.monotone strictMono_id l).1 (by simp [← I, i])
  ext x
  by_contra g
  let ⟨v, _, b⟩ := (crit.1 h x q.n.some).1
  exact g (σ.eq_symm_apply.1 (b.trans ((congr_fun₂ E (some x) fun _ => v).mpr b).symm))

theorem ultr {B M} : Models M (ultrafilterTheory B) ↔ ∀ u, IsUltrafilter B fun b => M.interp b fun _ => u := by
  simp [Models, ultrafilterTheory, or_imp, forall_and, ModelsSentence, eval, foNot, foOr, boolPred, IsUltrafilter, snocEnv, ← or_iff_not_imp_left, @forall_comm (FOSentence _), @forall_comm M.Carrier]

theorem ult {B U} (h : IsUltrafilter B U) : Models ⟨Unit, ⟨()⟩, fun b _ => U b⟩ (ultrafilterTheory B) := ultr.2 fun _ => h

theorem OMA.solution : type_of% @OMA.S_mo_356801.main := by
  refine ⟨fun m X h ⟨e⟩ => ⟨(p1 h e).1, p1 h e⟩, fun m X σ => ⟨ren σ, fun _ ⟨e⟩ => p2 σ e⟩, fun m X h ⟨e⟩ s => ?_, fun L E T s ⟨⟨M, x⟩, c⟩ => ?_, fun _ _ => ultr.1, fun B V h => ⟨_, ult h, (), fun _ => .rfl⟩, ?_⟩
  · obtain ⟨π, a, b⟩ := s.equivariant _ (p1 (by omega) e) (.swap (e ⟨0, by omega⟩) (e ⟨1, h⟩)) 2 two_pos (by simp [iterFn]) (ren _)
    simpa using p2 _ e ⟨_, π, 2, s.choose_models _ _, two_pos, a, b⟩
  · have H n : (∀ s, T s → lindenbaumStage E T n s) ∧ ∀ s, lindenbaumStage E T n s → Entails T s := by
      induction n with
      | zero => exact ⟨fun _ => id, fun s h M k => k s h⟩
      | succ n i => exact ⟨fun s h => inl (i.1 s h), fun s h => h.elim (i.2 s) fun ⟨k, N, g⟩ => k ▸ (c _).resolve_right fun h => h N (fun s h => g s (inl (i.1 s h))) (g _ (inr rfl))⟩
    have : canonComplete E T = Entails T := funext fun t => propext ⟨fun ⟨n, h⟩ => (H n).2 t h, fun h =>
      let ⟨n, k⟩ := s t
      ⟨n + 1, inr ⟨k.symm, M, fun t l => l.elim (fun l => (H n).2 t l M x) fun l => l.trans k ▸ h M x⟩⟩⟩
    rw [this]
    exact ⟨fun s h N k => k s h, ⟨⟨M, fun s h => h M x⟩, fun s => (c s).imp (fun h N k => k _ h) fun h N k => k _ h⟩, fun _ => .rfl⟩
  have ⟨a, b⟩ : IsUltrafilter boolAlg4 (·.1) ∧ IsUltrafilter boolAlg4 (·.2) := by simp +contextual [IsUltrafilter, boolAlg4]
  exact ⟨⟨_, ult a⟩, fun h => (h.2 (.all (boolPred (true, false)))).elim (fun h => nomatch h _ (ult b) ()) fun h => h _ (ult a) fun _ => rfl⟩
