import OMAReductions.R_Constant14_c14_le_7910_R1_H2_R2_H2_R1
import Mathlib
-- Credit: @bigdegenenergy

namespace OMA.P_Constant14_c14_le_7910_R1_H2_R2_H2_R1_H2

section PartA


/-! ### Head reduction and weak equality of combinator terms -/

abbrev Term := FreeMagma ℕ
def l (i : ℕ) : Term := .of i
def m (a b : Term) : Term := .mul a b

def step (D : List Term) : List Term → Option (List Term)
  | .mul f a :: r => some (f :: a :: r)
  | .of 0 :: x :: y :: z :: r => some (x :: z :: .mul y z :: r)
  | .of 1 :: x :: _ :: r => some (x :: r)
  | .of (i + 2) :: r => (D[i]?).map (· :: r)
  | _ => none

/-- Parallel weak reduction. -/
inductive Par (D : List Term) : Term → Term → Prop
  | leaf (i) : Par D (.of i) (.of i)
  | app {f f' a a'} : Par D f f' → Par D a a' → Par D (.mul f a) (.mul f' a')
  | k {x x'} (y) : Par D x x' → Par D (.mul (.mul (.of 1) x) y) x'
  | s {x x' y y' z z'} : Par D x x' → Par D y y' → Par D z z' →
      Par D (.mul (.mul (.mul (.of 0) x) y) z) (.mul (.mul x' z') (.mul y' z'))
  | ref {i t} : D[i]? = some t → Par D (.of (i+2)) t

theorem Par.refl (D : List Term) (t : Term) : Par D t t := by
  induction t with
  | of i => exact .leaf i
  | mul x y hx hy => exact .app hx hy

/-- One head step. -/
inductive Hd (D : List Term) : Term → Term → Prop
  | app {f f'} (a) : Hd D f f' → Hd D (.mul f a) (.mul f' a)
  | k (x y) : Hd D (.mul (.mul (.of 1) x) y) x
  | s (x y z) : Hd D (.mul (.mul (.mul (.of 0) x) y) z) (.mul (.mul x z) (.mul y z))
  | ref {i t} : D[i]? = some t → Hd D (.of (i+2)) t

inductive Inn (D : List Term) : Term → Term → Prop
  | leaf (i) : Inn D (.of i) (.of i)
  | app {f f' a a'} : Inn D f f' → Par D a a' → Inn D (.mul f a) (.mul f' a')

abbrev Hds (D : List Term) := Relation.ReflTransGen (Hd D)

theorem Inn.refl (D : List Term) (t : Term) : Inn D t t := by
  induction t with
  | of i => exact .leaf i
  | mul x y hx hy => exact .app hx (Par.refl D y)

theorem Hds.app {D : List Term} {f f' : Term} (h : Hds D f f') (a : Term) :
    Hds D (.mul f a) (.mul f' a) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (.app a h)

theorem Par.factor {D : List Term} {t u : Term} (h : Par D t u) :
    ∃ t', Hds D t t' ∧ Inn D t' u := by
  induction h with
  | leaf i => exact ⟨_, .refl, .leaf i⟩
  | app _ ha ihf _ =>
    obtain ⟨f0, h1, h2⟩ := ihf
    exact ⟨_, h1.app _, .app h2 ha⟩
  | k y _ ih =>
    obtain ⟨x0, h1, h2⟩ := ih
    exact ⟨x0, h1.head (.k _ _), h2⟩
  | s hx hy hz ihx _ _ =>
    obtain ⟨x0, h1, h2⟩ := ihx
    exact ⟨_, ((h1.app _).app _).head (.s _ _ _), .app (.app h2 hz) (.app hy hz)⟩
  | ref h => exact ⟨_, .single (.ref h), Inn.refl D _⟩

theorem Inn.lift {D : List Term} {u v : Term} (h : Hd D u v) :
    ∀ {t}, Inn D t u → ∃ t', Hd D t t' ∧ Par D t' v := by
  induction h with
  | app a _ ih =>
    intro t ht
    cases ht with
    | app hf ha =>
      obtain ⟨f0, h1, h2⟩ := ih hf
      exact ⟨_, .app _ h1, .app h2 ha⟩
  | k x y =>
    intro t ht
    cases ht with
    | app hf ha =>
      cases hf with
      | app hf hx => cases hf; exact ⟨_, .k _ _, hx⟩
  | s x y z =>
    intro t ht
    cases ht with
    | app hf hz =>
      cases hf with
      | app hf hy =>
        cases hf with
        | app hf hx => cases hf; exact ⟨_, .s _ _ _, .app (.app hx hz) (.app hy hz)⟩
  | ref h =>
    intro t ht
    cases ht
    exact ⟨_, .ref h, Par.refl D _⟩

theorem reach_back {D : List Term} {b u : Term} (hb : ∀ t, Inn D t b → t = b) (h : Hds D u b) :
    ∀ {t}, Par D t u → Hds D t b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro t ht
    obtain ⟨t', h1, h2⟩ := ht.factor
    exact hb _ h2 ▸ h1
  | head h _ ih =>
    intro t ht
    obtain ⟨t', h1, h2⟩ := ht.factor
    obtain ⟨t'', h3, h4⟩ := Inn.lift h h2
    exact h1.trans ((ih h4).head h3)

theorem Par.push {D : List Term} {t u : Term} (h : Par D t u) :
    ∀ {v}, Hd D t v → ∃ v', Par D v v' ∧ Hds D u v' := by
  induction h with
  | leaf i =>
    intro v hv
    cases hv with
    | ref h => exact ⟨_, Par.refl D _, .single (.ref h)⟩
  | app hf ha ihf _ =>
    intro v hv
    cases hv with
    | app _ h =>
      obtain ⟨v', h1, h2⟩ := ihf h
      exact ⟨_, .app h1 ha, h2.app _⟩
    | k _ _ =>
      cases hf with
      | app hf hx => cases hf; exact ⟨_, hx, .single (.k _ _)⟩
    | s _ _ _ =>
      cases hf with
      | app hf hy =>
        cases hf with
        | app hf hx =>
          cases hf
          exact ⟨_, .app (.app hx ha) (.app hy ha), .single (.s _ _ _)⟩
  | k y hx _ =>
    intro v hv
    cases hv with
    | app _ h => cases h with | app _ h => cases h
    | k _ _ => exact ⟨_, hx, .refl⟩
  | s hx hy hz _ _ _ =>
    intro v hv
    cases hv with
    | app _ h => cases h with | app _ h => cases h with | app _ h => cases h
    | s _ _ _ => exact ⟨_, .app (.app hx hz) (.app hy hz), .refl⟩
  | ref h =>
    intro v hv
    cases hv with
    | ref h' =>
      rw [h] at h'
      cases h'
      exact ⟨_, Par.refl D _, .refl⟩

theorem reach_fwd {D : List Term} {b t : Term} (hb : ∀ v, Par D b v → v = b) (h : Hds D t b) :
    ∀ {u}, Par D t u → Hds D u b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro u hu; exact hb _ hu ▸ .refl
  | head h _ ih =>
    intro u hu
    obtain ⟨v', h1, h2⟩ := hu.push h
    exact h2.trans (ih h1)

/-- A leaf without a definition is reached by head reduction from each weakly equal term. -/
theorem reach_inert {D : List Term} {i : ℕ} (hi : D[i]? = none) {t : Term}
    (h : Relation.EqvGen (Par D) t (.of (i+2))) : Hds D t (.of (i+2)) := by
  have hb1 : ∀ t, Inn D t (.of (i+2)) → t = .of (i+2) := by
    intro t ht; cases ht; rfl
  have hb2 : ∀ v, Par D (.of (i+2)) v → v = .of (i+2) := by
    intro t ht
    cases ht with
    | leaf => rfl
    | ref h => rw [hi] at h; cases h
  have key : ∀ t u, Relation.EqvGen (Par D) t u → (Hds D t (.of (i+2)) ↔ Hds D u (.of (i+2))) := by
    intro t u h
    induction h with
    | rel t u h => exact ⟨fun h' => reach_fwd hb2 h' h, fun h' => reach_back hb1 h' h⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact (key _ _ h).mpr .refl

abbrev Stp (D : List Term) (c c' : List Term) : Prop := step D c = some c'
abbrev Stps (D : List Term) := Relation.ReflTransGen (Stp D)

theorem sh {D c c' e} (h : step D c = some c') (h2 : Stps D c' e) : Stps D c e := h2.head h

def flat (h : Term) : List Term → Term
  | [] => h
  | a :: r => flat (.mul h a) r

/-- Substitution for inert leaves. -/
def sbt (σ : ℕ → Term) : Term → Term
  | .of i => σ i
  | .mul a b => .mul (sbt σ a) (sbt σ b)

/-- The stack machine follows a head step, for each spine tail. -/
theorem hd_sim {D : List Term} {t u : Term} (h : Hd D t u) (σ : ℕ → Term)
    (hσ : ∀ i < D.length + 2, σ i = .of i)
    (hD : ∀ (i : ℕ) t, D[i]? = some t → sbt σ t = t) (r : List Term) :
    ∃ c, Stps D (sbt σ t :: r) c ∧ Stps D (sbt σ u :: r) c := by
  induction h generalizing r with
  | app a _ ih =>
    obtain ⟨c, h1, h2⟩ := ih (sbt σ a :: r)
    exact ⟨c, h1.head rfl, h2.head rfl⟩
  | k x y =>
    refine ⟨_, ?_, .refl⟩
    have h1 : σ 1 = .of 1 := hσ 1 (by omega)
    simp only [sbt, h1]
    exact sh rfl (sh rfl (sh rfl .refl))
  | s x y z =>
    refine ⟨sbt σ x :: sbt σ z :: .mul (sbt σ y) (sbt σ z) :: r, ?_, ?_⟩
    · have h1 : σ 0 = .of 0 := hσ 0 (by omega)
      simp only [sbt, h1]
      exact sh rfl (sh rfl (sh rfl (sh rfl .refl)))
    · simp only [sbt]
      exact sh rfl (sh rfl .refl)
  | @ref i t h =>
    refine ⟨_, ?_, .refl⟩
    have hi : i < D.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at h; cases h
    simp only [sbt, hσ (i+2) (by omega), hD i t h]
    refine Relation.ReflTransGen.single ?_
    show step D _ = _
    simp [step, h]

theorem stps_total {D : List Term} {a b c : List Term} (h1 : Stps D a b) (h2 : Stps D a c) :
    Stps D b c ∨ Stps D c b := by
  refine Relation.ReflTransGen.total_of_right_unique ?_ h1 h2
  intro a b c h h'
  exact Option.some.inj (h.symm.trans h')

/-- Joinability of stack configurations. -/
def Join (D : List Term) (a b : List Term) : Prop := ∃ c, Stps D a c ∧ Stps D b c

theorem Join.trans {D : List Term} {a b c : List Term} (h : Join D a b) (h' : Join D b c) :
    Join D a c := by
  obtain ⟨x, h1, h2⟩ := h
  obtain ⟨y, h3, h4⟩ := h'
  rcases stps_total h2 h3 with h | h
  · exact ⟨y, h1.trans h, h4⟩
  · exact ⟨x, h1, h4.trans h⟩

theorem hds_join {D : List Term} {t u : Term} (h : Hds D t u) (σ : ℕ → Term)
    (hσ : ∀ i < D.length + 2, σ i = .of i)
    (hD : ∀ (i : ℕ) t, D[i]? = some t → sbt σ t = t) :
    Join D [sbt σ t] [sbt σ u] := by
  induction h with
  | refl => exact ⟨_, .refl, .refl⟩
  | tail _ h ih => exact ih.trans (hd_sim h σ hσ hD [])

/-! ### The program -/

def p_main : Term := (m (l 3) (l 7))
def p_loop : Term := (m (m (l 0) (m (m (l 0) (l 9)) (m (l 1) (l 1)))) (m (m (l 4) (l 3)) (l 8)))
def p_B : Term := (m (m (l 0) (m (l 1) (l 0))) (l 1))
def p_C : Term := (m (m (l 0) (m (m (l 0) (m (l 1) (m (m (l 0) (m (l 1) (l 0))) (l 1)))) (l 0))) (m (l 1) (l 1)))
def p_I : Term := (m (m (l 0) (l 1)) (l 1))
def p_O : Term := (l 1)
def p_Sc : Term := (m (m (l 4) (l 1)) (m (l 5) (l 6)))
def p_stage : Term := (m (m (l 5) (m (m (l 4) (l 35)) (m (m (l 0) (m (m (l 4) (l 0)) (m (m (l 4) (m (l 4) (l 29))) (m (m (l 5) (m (m (l 4) (l 5)) (m (m (l 5) (m (m (l 4) (l 5)) (m (m (l 5) (m (m (l 4) (l 5)) (m (m (l 5) (m (m (l 4) (l 5)) (l 166))) (l 7)))) (l 11)))) (l 7)))) (l 11))))) (m (m (l 4) (m (l 5) (m (m (l 4) (l 34)) (m (m (l 4) (m (l 5) (l 103))) (m (m (l 4) (l 75)) (m (m (l 4) (l 43)) (l 159))))))) (m (m (l 4) (l 36)) (l 8)))))) (m (l 163) (l 26)))
def p_F : Term := (m (l 1) (l 6))
def p_Nil : Term := (l 1)
def p_Co : Term := (m (m (l 4) (m (l 4) (l 1))) (m (m (l 4) (l 5)) (m (l 5) (l 6))))
def p_P : Term := (m (m (l 4) (l 5)) (m (l 5) (l 6)))
def p_not : Term := (m (m (l 5) (m (m (l 5) (l 6)) (l 10))) (l 1))
def p_v0 : Term := (l 7)
def p_v1 : Term := (m (l 8) (l 15))
def p_v2 : Term := (m (l 8) (l 16))
def p_v3 : Term := (m (l 8) (l 17))
def p_v4 : Term := (m (l 8) (l 18))
def p_v5 : Term := (m (l 8) (l 19))
def p_v6 : Term := (m (l 8) (l 20))
def p_v7 : Term := (m (l 8) (l 21))
def p_add : Term := (m (m (l 5) (l 0)) (m (m (l 4) (m (l 4) (l 8))) (m (l 5) (l 23))))
def p_mul : Term := (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 5) (l 6)) (l 7)))) (m (m (l 0) (m (m (l 4) (l 4)) (l 23))) (m (l 5) (l 24))))
def p_ten : Term := (m (m (l 23) (l 20)) (l 20))
def p_N : Term := (m (m (l 24) (l 25)) (m (m (l 24) (l 22)) (m (m (l 23) (m (m (l 24) (l 25)) (l 25))) (m (m (l 23) (l 25)) (l 18)))))
def p_eqn : Term := (m (m (l 5) (m (m (l 4) (l 0)) (m (m (l 5) (l 4)) (m (m (l 5) (m (m (l 5) (l 6)) (l 1))) (m (l 1) (l 10)))))) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 5) (l 6)) (l 10)))) (l 27)))
def p_lt : Term := (m (m (l 4) (m (l 5) (m (m (l 5) (l 6)) (l 10)))) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 5) (l 6)) (l 1)))) (m (l 5) (l 28))))
def p_or : Term := (m (m (l 5) (l 6)) (l 1))
def p_and : Term := (m (m (l 5) (l 5)) (l 10))
def p_app : Term := (m (m (l 5) (l 0)) (m (m (l 4) (m (l 5) (m (m (l 4) (l 4)) (l 12)))) (m (l 5) (l 31))))
def p_map : Term := (m (m (l 4) (m (l 5) (m (m (l 5) (l 6)) (l 11)))) (m (m (l 0) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 4))) (m (l 4) (l 12))))) (l 32)))
def p_bind : Term := (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 5) (l 6)) (l 11)))) (m (m (l 0) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 4))) (m (l 4) (l 31))))) (m (l 5) (l 33))))
def p_any : Term := (m (m (l 4) (m (l 5) (m (m (l 5) (l 6)) (l 10)))) (m (m (l 0) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 4))) (m (l 4) (l 29))))) (l 34)))
def p_all : Term := (m (m (l 4) (m (l 5) (m (m (l 5) (l 6)) (l 1)))) (m (m (l 0) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 4))) (m (l 4) (l 30))))) (l 35)))
def p_upto : Term := (m (m (l 5) (m (m (l 5) (l 6)) (l 11))) (m (m (l 0) (l 12)) (l 36)))
def p_nth : Term := (m (m (l 5) (m (m (l 4) (l 4)) (l 0))) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 4) (l 5)) (m (l 4) (l 4))))) (m (l 5) (m (m (l 4) (l 5)) (l 37)))))
def p_len : Term := (m (m (l 5) (m (m (l 5) (l 6)) (l 7))) (m (l 1) (m (m (l 4) (l 8)) (l 38))))
def p_At : Term := (m (m (l 4) (m (l 4) (m (l 4) (m (l 4) (m (l 4) (l 1)))))) (m (m (l 4) (m (l 4) (m (l 4) (m (l 4) (m (l 4) (l 1)))))) (m (m (l 4) (m (l 4) (m (l 4) (m (l 4) (m (l 4) (l 1)))))) (m (m (l 4) (m (l 4) (m (l 4) (l 5)))) (m (m (l 4) (m (l 4) (l 5))) (m (m (l 4) (l 5)) (m (l 5) (l 6))))))))
def p_Cn : Term := (m (m (l 4) (l 1)) (m (m (l 4) (m (l 4) (l 1))) (m (m (l 4) (m (l 4) (l 1))) (m (l 5) (l 6)))))
def p_Bi : Term := (m (m (l 4) (m (l 4) (m (l 4) (l 1)))) (m (m (l 4) (m (l 4) (m (l 4) (l 1)))) (m (m (l 4) (m (l 4) (m (l 4) (m (l 4) (l 1))))) (m (m (l 4) (m (l 4) (l 5))) (m (m (l 4) (l 5)) (m (l 5) (l 6)))))))
def p_Qu : Term := (m (m (l 4) (m (l 4) (l 1))) (m (m (l 4) (m (l 4) (l 1))) (m (m (l 4) (m (l 4) (l 1))) (m (m (l 4) (l 5)) (m (l 5) (l 6))))))
def p_neg : Term := (m (m (l 5) (m (m (l 5) (m (m (l 5) (m (m (l 5) (l 6)) (m (m (l 4) (l 39)) (l 14)))) (m (m (l 4) (l 40)) (l 14)))) (m (m (l 5) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 4))) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 4) (l 41)) (l 14)))) (l 43))))) (l 43)))) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 4) (l 42)) (l 14)))) (l 43)))
def p_fal : Term := (m (l 42) (l 1))
def p_fex : Term := (m (l 42) (l 10))
def p_fand : Term := (m (l 41) (l 1))
def p_for : Term := (m (l 41) (l 10))
def p_top : Term := (m (l 40) (l 1))
def p_imp : Term := (m (m (l 4) (l 47)) (l 43))
def p_iff : Term := (m (m (l 0) (m (m (l 4) (l 0)) (m (m (l 4) (m (l 4) (l 46))) (l 49)))) (m (l 5) (l 49)))
def p_bv : Term := (m (l 13) (l 1))
def p_fvv : Term := (m (l 13) (l 10))
def p_teqt : Term := (m (m (l 5) (l 4)) (m (m (l 5) (m (m (l 4) (l 4)) (l 4))) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 4))) (m (m (l 4) (m (l 4) (l 30))) (m (m (l 5) (l 0)) (l 14))))))) (l 27))))
def p_beq : Term := (m (m (l 5) (l 0)) (l 14))
def p_feq : Term := (m (m (l 5) (m (m (l 4) (l 0)) (m (m (l 5) (m (m (l 4) (l 0)) (m (m (l 5) (m (m (l 4) (l 0)) (m (m (l 5) (l 4)) (m (m (l 5) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 5))) (m (m (l 4) (m (l 4) (m (l 4) (l 5)))) (m (m (l 4) (m (l 4) (m (l 4) (m (l 4) (l 5))))) (m (m (l 5) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 5))) (m (m (l 4) (m (l 4) (m (l 4) (l 5)))) (m (m (l 4) (m (l 4) (m (l 4) (m (l 4) (l 5))))) (m (m (l 5) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 5))) (m (m (l 4) (m (l 4) (m (l 4) (l 5)))) (m (m (l 4) (m (l 4) (m (l 4) (m (l 4) (l 5))))) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 4) (l 4)) (m (m (l 4) (l 4)) (l 4))))) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 4) (l 4)) (m (m (l 4) (l 4)) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 4))) (m (m (l 4) (m (l 4) (l 4))) (m (m (l 4) (m (l 4) (l 4))) (m (m (l 4) (m (l 4) (l 30))) (l 54)))))))))) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 4) (l 4)) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 4))) (m (m (l 4) (m (l 4) (l 4))) (m (m (l 4) (m (l 4) (l 30))) (l 54)))))))) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 4))) (m (m (l 4) (m (l 4) (l 30))) (l 53)))))) (l 53)))))))))) (m (l 1) (l 10)))))))) (m (l 1) (m (l 1) (m (l 1) (l 10)))))))))) (m (l 1) (m (l 1) (l 10))))))) (m (m (l 5) (m (m (l 4) (l 5)) (m (m (l 5) (m (m (l 4) (l 5)) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 5) (l 6)) (m (l 1) (m (l 1) (m (l 1) (m (l 1) (l 10)))))))) (l 54)))) (m (l 1) (m (l 1) (m (l 1) (l 10))))))) (m (l 1) (m (l 1) (l 10))))))) (m (m (l 5) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 5))) (m (m (l 4) (m (l 4) (m (l 4) (l 5)))) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 4) (l 4)) (m (m (l 4) (l 4)) (m (m (l 5) (m (m (l 5) (l 6)) (m (l 1) (m (l 1) (m (l 1) (m (l 1) (l 10))))))) (m (l 1) (l 10))))))) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 4) (l 4)) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 4))) (m (m (l 4) (m (l 4) (l 4))) (m (m (l 4) (m (l 4) (l 30))) (l 54)))))))) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 4))) (m (m (l 4) (m (l 4) (l 30))) (l 55)))))) (l 55)))))))) (m (l 1) (m (l 1) (l 10))))))) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 4) (l 4)) (m (m (l 5) (m (m (l 5) (m (m (l 5) (l 6)) (m (l 1) (m (l 1) (m (l 1) (m (l 1) (l 10))))))) (m (l 1) (l 10)))) (m (l 1) (m (l 1) (m (l 1) (l 10)))))))) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 4))) (m (m (l 4) (m (l 4) (l 30))) (l 54)))))) (l 55))))
def p_rw : Term := (m (m (l 0) (m (m (l 4) (l 0)) (m (m (l 4) (m (l 4) (l 5))) (m (m (l 0) (m (m (l 4) (l 0)) (m (m (l 4) (m (l 4) (l 5))) (m (m (l 5) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 5))) (m (m (l 4) (m (l 4) (m (l 5) (l 6)))) (m (m (l 0) (m (m (l 4) (l 0)) (m (m (l 4) (m (l 4) (l 5))) (m (m (l 4) (m (l 4) (m (l 4) (l 5)))) (m (m (l 4) (m (l 4) (m (l 4) (m (l 4) (l 5))))) (m (m (l 4) (m (l 4) (m (l 4) (m (l 4) (m (l 4) (l 4)))))) (m (l 4) (m (l 5) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 4))) (l 39))))))))))) (l 6)))))) (l 40))))) (m (m (l 0) (m (m (l 4) (l 0)) (m (m (l 4) (m (l 4) (l 5))) (m (m (l 4) (m (l 4) (m (l 4) (l 5)))) (m (m (l 4) (m (l 4) (m (l 4) (m (l 4) (l 4))))) (m (m (l 4) (m (l 4) (m (l 5) (m (m (l 4) (l 4)) (l 41))))) (l 56))))))) (l 56)))))) (m (m (l 4) (m (l 4) (m (l 5) (m (m (l 4) (l 4)) (l 42))))) (m (m (l 5) (m (m (l 4) (l 4)) (l 56))) (l 8))))
def p_shiftg : Term := (m (l 1) (m (m (l 0) (l 6)) (m (m (l 5) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 4))) (m (l 5) (l 6))))) (m (m (l 4) (l 52)) (l 8)))))
def p_shift : Term := (m (m (l 56) (l 57)) (l 7))
def p_free : Term := (m (m (l 56) (m (m (l 4) (m (l 0) (l 6))) (m (m (l 5) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 5))) (m (m (l 4) (m (l 4) (m (l 4) (l 0)))) (m (m (l 4) (m (l 4) (m (l 5) (l 4)))) (m (m (l 4) (l 5)) (m (m (l 5) (m (m (l 4) (l 5)) (m (l 5) (l 27)))) (m (l 52) (l 7))))))))) (m (m (l 4) (l 52)) (l 8))))) (l 7))
def p_sub : Term := (m (m (l 5) (m (m (l 4) (l 56)) (m (m (l 4) (m (l 4) (m (l 0) (l 6)))) (m (m (l 5) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 0))) (m (m (l 4) (m (l 4) (m (l 4) (l 5)))) (m (m (l 4) (m (l 4) (m (l 4) (m (l 4) (l 5))))) (m (m (l 4) (m (l 4) (m (l 4) (m (l 5) (l 4))))) (m (m (l 4) (m (l 4) (l 5))) (m (l 5) (m (m (l 4) (l 5)) (m (l 5) (l 27))))))))))) (l 6))))) (l 7))
def p_wfg : Term := (m (m (l 4) (m (l 5) (l 6))) (m (m (l 5) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 5))) (m (m (l 4) (m (l 5) (l 4))) (m (l 5) (l 28)))))) (l 1)))
def p_wf : Term := (m (m (l 0) (m (m (l 4) (l 5)) (m (m (l 0) (m (m (l 4) (l 5)) (m (m (l 5) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 5) (l 6))) (m (m (l 4) (l 1)) (m (m (l 4) (l 1)) (m (m (l 0) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 4))) (m (m (l 4) (m (l 4) (l 30))) (l 61))))) (l 61))))))) (m (l 1) (l 1))))) (m (m (l 4) (l 1)) (m (m (l 0) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 4))) (m (m (l 4) (m (l 4) (l 30))) (l 62))))) (l 62)))))) (m (m (l 4) (l 1)) (m (m (l 4) (l 62)) (l 8))))
def p_max : Term := (m (m (l 0) (m (m (l 4) (l 5)) (m (m (l 5) (m (m (l 4) (l 0)) (l 28))) (l 6)))) (l 6))
def p_sup : Term := (m (m (l 5) (m (m (l 5) (m (m (l 5) (m (m (l 5) (l 6)) (m (l 1) (m (l 1) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 4) (l 63)) (m (m (l 5) (l 6)) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 5) (l 6)) (l 7)))) (l 8)))))) (m (m (l 5) (l 6)) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 5) (l 6)) (l 7)))) (l 8)))))))) (m (l 1) (l 7)))) (m (l 1) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 4) (l 63)) (l 64)))) (l 64))))) (m (l 1) (l 64)))
def p_itr : Term := (m (m (l 5) (m (m (l 4) (l 4)) (l 0))) (m (m (l 0) (m (m (l 4) (l 4)) (l 4))) (m (m (l 4) (l 5)) (m (l 5) (l 65)))))
def p_ucl : Term := (m (m (l 0) (m (m (l 5) (m (m (l 4) (l 65)) (l 64))) (l 44))) (m (m (l 56) (m (m (l 4) (m (l 0) (l 6))) (m (m (l 4) (m (l 5) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 4))) (m (l 5) (l 6)))))) (m (m (l 4) (m (l 4) (l 51))) (l 23))))) (l 7)))
def p_at : Term := (m (m (l 5) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 4))) (m (m (l 5) (m (m (l 4) (l 4)) (m (l 39) (l 1)))) (l 51))))) (l 51))
def p_E : Term := (m (l 67) (l 1))
def p_M : Term := (m (l 67) (l 10))
def p_nM : Term := (m (m (l 4) (m (l 4) (l 43))) (l 69))
def p_ball : Term := (m (m (l 4) (m (l 4) (l 44))) (m (m (l 4) (l 49)) (m (m (l 4) (m (l 69) (l 7))) (l 8))))
def p_bex : Term := (m (m (l 4) (m (l 4) (l 45))) (m (m (l 4) (l 46)) (m (m (l 4) (m (l 69) (l 7))) (l 8))))
def p_ren : Term := (m (m (l 5) (m (m (l 4) (l 56)) (m (m (l 4) (m (l 4) (m (l 0) (l 6)))) (m (m (l 5) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 0))) (m (m (l 4) (m (l 4) (m (l 4) (l 5)))) (m (m (l 4) (m (l 4) (m (l 4) (m (l 4) (l 5))))) (m (m (l 4) (m (l 4) (m (l 4) (m (l 5) (l 4))))) (m (m (l 4) (m (l 0) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 0))) (m (m (l 4) (l 5)) (m (l 5) (l 28))))))) (m (m (l 4) (m (l 4) (m (l 4) (l 51)))) (m (m (l 4) (m (l 0) (m (m (l 4) (l 4)) (l 23)))) (m (m (l 5) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 5))) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 4) (l 4)) (l 37)))) (m (l 5) (l 74)))))) (l 7))))))))))) (l 6))))) (l 7))
def p_sbn : Term := (m (m (l 0) (m (m (l 4) (l 5)) (m (l 5) (l 6)))) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 5) (l 6)) (l 7)))) (m (l 5) (l 74))))
def p_l1 : Term := (m (m (l 5) (l 12)) (l 11))
def p_l2 : Term := (m (m (l 5) (m (m (l 4) (l 4)) (l 12))) (l 75))
def p_l3 : Term := (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 4) (l 4)) (l 12)))) (l 76))
def p_exu : Term := (m (m (l 4) (l 45)) (m (m (l 0) (l 46)) (m (m (l 4) (l 44)) (m (m (l 5) (m (m (l 4) (l 49)) (l 113))) (m (m (l 68) (l 7)) (l 16))))))
def p_emp : Term := (m (l 44) (m (m (l 70) (l 7)) (l 16)))
def p_ne : Term := (m (l 45) (m (m (l 69) (l 7)) (l 16)))
def p_subs : Term := (m (m (l 71) (l 7)) (m (m (l 69) (l 7)) (l 17)))
def p_suc : Term := (m (l 44) (m (m (l 50) (m (m (l 69) (l 7)) (l 16))) (m (m (l 47) (m (m (l 68) (l 7)) (l 17))) (m (m (l 69) (l 7)) (l 17)))))
def p_Aref : Term := (m (l 44) (m (m (l 68) (l 7)) (l 7)))
def p_Asym : Term := (m (l 44) (m (l 44) (m (m (l 49) (m (m (l 68) (l 16)) (l 7))) (m (m (l 68) (l 7)) (l 16)))))
def p_Atra : Term := (m (l 44) (m (l 44) (m (l 44) (m (m (l 49) (m (m (l 68) (l 17)) (l 16))) (m (m (l 49) (m (m (l 68) (l 16)) (l 7))) (m (m (l 68) (l 17)) (l 7)))))))
def p_Arel : Term := (m (m (l 4) (l 44)) (m (m (l 4) (l 44)) (m (m (l 4) (l 44)) (m (m (l 4) (l 44)) (m (m (l 4) (m (l 49) (m (m (l 46) (m (m (l 68) (l 7)) (l 17))) (m (m (l 46) (m (m (l 68) (l 16)) (l 18))) (l 48))))) (m (m (l 0) (m (m (l 4) (l 49)) (m (m (l 5) (m (m (l 5) (l 67)) (l 7))) (l 16)))) (m (m (l 5) (m (m (l 5) (l 67)) (l 17))) (l 18))))))))
def p_Aemp : Term := (m (l 45) (m (l 44) (m (m (l 70) (l 7)) (l 16))))
def p_Aext : Term := (m (l 44) (m (l 44) (m (m (l 50) (m (m (l 68) (l 16)) (l 7))) (m (l 44) (m (m (l 50) (m (m (l 69) (l 7)) (l 17))) (m (m (l 69) (l 7)) (l 16)))))))
def p_Apai : Term := (m (l 44) (m (l 44) (m (l 45) (m (l 44) (m (m (l 50) (m (m (l 69) (l 7)) (l 16))) (m (m (l 47) (m (m (l 68) (l 7)) (l 18))) (m (m (l 68) (l 7)) (l 17))))))))
def p_Auni : Term := (m (l 44) (m (l 45) (m (l 44) (m (m (l 50) (m (m (l 69) (l 7)) (l 16))) (m (m (l 72) (l 17)) (m (m (l 69) (l 16)) (l 7)))))))
def p_Apow : Term := (m (l 44) (m (l 45) (m (l 44) (m (m (l 50) (m (m (l 69) (l 7)) (l 16))) (m (m (l 73) (m (m (l 76) (l 7)) (l 17))) (l 81))))))
def p_Ainf : Term := (m (l 45) (m (m (l 46) (m (l 44) (m (m (l 49) (m (m (l 73) (m (l 75) (l 7))) (l 79))) (m (m (l 69) (l 7)) (l 16))))) (m (m (l 71) (l 7)) (m (l 44) (m (m (l 49) (m (m (l 73) (m (m (l 76) (l 7)) (l 16))) (l 82))) (m (m (l 69) (l 7)) (l 17)))))))
def p_Afou : Term := (m (l 44) (m (m (l 49) (m (m (l 73) (m (l 75) (l 7))) (l 80))) (m (m (l 72) (l 7)) (m (m (l 71) (l 16)) (m (m (l 70) (l 7)) (l 16))))))
def p_Asep : Term := (m (m (l 4) (l 66)) (m (m (l 4) (l 44)) (m (m (l 4) (l 45)) (m (m (l 4) (l 44)) (m (m (l 4) (m (l 50) (m (m (l 69) (l 7)) (l 16)))) (m (m (l 4) (m (l 46) (m (m (l 69) (l 7)) (l 17)))) (m (l 73) (m (l 75) (l 7)))))))))
def p_Arep : Term := (m (m (l 4) (l 66)) (m (m (l 0) (m (m (l 4) (l 49)) (m (m (l 4) (l 44)) (m (m (l 4) (l 78)) (m (l 73) (m (m (l 76) (l 16)) (l 7))))))) (m (m (l 4) (l 44)) (m (m (l 4) (l 45)) (m (m (l 4) (l 44)) (m (m (l 4) (m (l 50) (m (m (l 69) (l 7)) (l 16)))) (m (m (l 4) (m (l 72) (l 17))) (m (l 73) (m (m (l 76) (l 7)) (l 16))))))))))
def p_Acho : Term := (m (l 44) (m (m (l 49) (m (m (l 46) (m (m (l 71) (l 7)) (m (m (l 73) (m (l 75) (l 7))) (l 80)))) (m (m (l 71) (l 7)) (m (m (l 71) (l 16)) (m (m (l 49) (m (l 45) (m (m (l 46) (m (m (l 69) (l 7)) (l 17))) (m (m (l 69) (l 7)) (l 16))))) (m (m (l 68) (l 16)) (l 7))))))) (m (l 45) (m (m (l 71) (l 16)) (m (l 78) (m (m (l 46) (m (m (l 69) (l 7)) (l 17))) (m (m (l 69) (l 7)) (l 16))))))))
def p_axs : Term := (m (m (l 12) (l 83)) (m (m (l 12) (l 84)) (m (m (l 12) (l 85)) (m (m (l 12) (m (l 86) (l 1))) (m (m (l 12) (m (l 86) (l 10))) (m (m (l 12) (l 87)) (m (m (l 12) (l 88)) (m (m (l 12) (l 89)) (m (m (l 12) (l 90)) (m (m (l 12) (l 91)) (m (m (l 12) (l 92)) (m (m (l 12) (l 93)) (m (m (l 12) (l 96)) (l 11))))))))))))))
def p_tms : Term := (m (m (l 5) (m (m (l 4) (l 33)) (l 36))) (m (m (l 0) (m (m (l 4) (l 76)) (l 51))) (l 52)))
def p_bools : Term := (m (m (l 76) (l 1)) (l 10))
def p_fms : Term := (m (m (l 0) (m (m (l 5) (l 6)) (l 11))) (m (m (l 4) (m (l 4) (m (l 31) (m (m (l 32) (l 40)) (l 99))))) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 4) (l 31)) (m (m (l 4) (m (l 33) (l 99))) (m (m (l 4) (m (l 4) (m (l 33) (l 99)))) (m (m (l 0) (m (m (l 4) (l 4)) (m (m (l 4) (l 4)) (m (m (l 4) (l 33)) (l 98))))) (m (m (l 4) (m (l 5) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 5))) (m (m (l 4) (m (l 4) (m (l 4) (l 32)))) (l 39)))))) (l 98)))))))) (m (m (l 0) (m (m (l 4) (l 31)) (m (m (l 4) (m (l 33) (l 99))) (m (m (l 0) (m (m (l 4) (l 4)) (m (m (l 4) (l 33)) (l 100)))) (m (m (l 4) (m (l 5) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 32))) (l 41))))) (l 100)))))) (m (m (l 4) (m (l 33) (l 99))) (m (m (l 4) (m (l 5) (m (m (l 4) (l 32)) (l 42)))) (l 100)))))))
def p_pvForm : Term := (m (m (l 0) (m (m (l 4) (l 4)) (m (m (l 4) (l 0)) (m (m (l 4) (m (l 4) (l 5))) (m (m (l 4) (m (l 0) (m (m (l 4) (l 5)) (m (m (l 5) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 0) (l 6))) (m (m (l 4) (m (l 4) (l 1))) (m (m (l 4) (m (l 4) (l 1))) (m (m (l 4) (m (l 4) (l 1))) (m (m (l 4) (m (l 4) (l 1))) (m (l 5) (m (m (l 4) (l 34)) (m (m (l 4) (l 55)) (l 43))))))))))) (l 6))))) (m (m (l 0) (m (m (l 4) (l 0)) (m (m (l 4) (m (l 4) (l 5))) (m (m (l 4) (m (l 4) (m (l 4) (l 0)))) (m (m (l 4) (m (l 4) (m (l 4) (m (l 4) (l 0))))) (m (m (l 4) (m (l 4) (m (l 5) (m (m (l 4) (l 4)) (l 4))))) (m (m (l 0) (m (m (l 4) (l 0)) (m (m (l 4) (m (l 4) (l 5))) (m (m (l 4) (m (l 4) (m (l 4) (l 4)))) (m (m (l 4) (m (l 4) (m (l 4) (l 30)))) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 4) (l 4)) (l 103)))) (m (l 5) (l 12)))))))) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 4) (l 4)) (l 103)))) (m (l 5) (l 12)))))))))) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 4) (l 4)) (m (m (l 4) (l 4)) (l 103))))) (m (m (l 4) (m (l 5) (m (m (l 4) (l 4)) (l 12)))) (m (l 5) (l 12)))))))))) (m (m (l 0) (m (m (l 4) (l 4)) (m (m (l 4) (l 0)) (m (m (l 4) (m (l 4) (l 5))) (m (m (l 4) (m (l 4) (m (l 4) (l 0)))) (m (m (l 4) (m (l 4) (m (l 5) (l 4)))) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 4) (l 4)) (l 103)))) (m (m (l 4) (m (l 5) (m (m (l 4) (l 12)) (l 59)))) (m (l 32) (l 58)))))))))) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 5))) (m (m (l 4) (m (l 4) (m (l 4) (l 34)))) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 4) (l 4)) (m (m (l 4) (l 4)) (l 103))))) (m (l 5) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 12))) (m (l 5) (l 60))))))))))) (m (m (l 4) (m (l 32) (l 52))) (l 36)))))
def p_pvCandidate : Term := (m (m (l 0) (m (m (l 4) (l 0)) (m (m (l 4) (m (l 4) (l 0))) (m (m (l 4) (m (l 4) (m (l 4) (l 29)))) (m (m (l 4) (m (l 4) (m (l 0) (m (m (l 4) (l 30)) (m (l 62) (l 7)))))) (m (m (l 0) (m (m (l 4) (l 0)) (m (m (l 4) (m (l 4) (l 0))) (m (m (l 4) (m (l 4) (m (l 4) (l 30)))) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 4) (l 4)) (l 103)))) (m (l 5) (l 12))))))) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 4) (l 4)) (l 103)))) (m (l 5) (m (m (l 4) (l 12)) (l 43)))))))))) (m (m (l 0) (m (m (l 4) (l 0)) (m (m (l 4) (m (l 4) (l 0))) (m (m (l 4) (m (l 4) (m (l 4) (l 29)))) (m (m (l 4) (m (l 4) (m (l 0) (m (m (l 4) (l 30)) (m (l 62) (l 16)))))) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 4) (l 4)) (l 103)))) (m (l 5) (m (m (l 4) (l 12)) (m (m (l 4) (l 43)) (l 94)))))))))) (m (m (l 4) (m (l 4) (m (l 0) (m (m (l 4) (l 30)) (m (l 62) (l 17)))))) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 4) (l 4)) (l 103)))) (m (l 5) (m (m (l 4) (l 12)) (m (m (l 4) (l 43)) (l 95))))))))
def p_pv : Term := (m (m (l 0) (m (m (l 4) (l 4)) (m (m (l 5) (l 6)) (l 10)))) (m (m (l 0) (m (m (l 4) (l 0)) (m (m (l 4) (m (l 4) (l 0))) (m (m (l 4) (m (l 4) (m (l 4) (l 29)))) (m (m (l 5) (m (m (l 4) (l 0)) (m (m (l 4) (m (l 4) (l 5))) (m (m (l 4) (m (l 4) (m (l 4) (l 34)))) (m (m (l 4) (l 5)) (m (l 5) (l 101))))))) (l 6)))))) (m (m (l 4) (m (l 0) (m (m (l 4) (l 0)) (m (m (l 4) (m (l 4) (l 29))) (m (m (l 5) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 34))) (m (m (l 4) (m (l 5) (m (m (l 4) (l 4)) (l 103)))) (m (l 5) (m (m (l 4) (l 12)) (l 43))))))) (l 97)))))) (m (m (l 4) (m (l 5) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 34))) (m (l 5) (l 102)))))) (l 100)))))
def p_conj : Term := (m (m (l 5) (m (m (l 5) (l 6)) (l 48))) (m (m (l 5) (m (m (l 4) (l 4)) (l 46))) (l 104)))
def p_renf : Term := (m (m (l 5) (m (m (l 4) (l 56)) (m (m (l 4) (m (l 4) (m (l 0) (l 6)))) (m (m (l 5) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 0))) (m (m (l 4) (m (l 4) (m (l 4) (l 5)))) (m (m (l 4) (m (l 4) (m (l 4) (m (l 4) (l 5))))) (m (m (l 4) (m (l 4) (m (l 4) (m (l 5) (l 4))))) (m (m (l 4) (m (l 0) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 0))) (m (m (l 4) (l 5)) (m (l 5) (l 28))))))) (m (m (l 4) (m (l 4) (m (l 4) (l 51)))) (m (m (l 4) (m (l 0) (m (m (l 4) (l 4)) (l 23)))) (m (m (l 5) (m (m (l 4) (l 4)) (l 4))) (m (l 5) (l 74)))))))))))) (l 6))))) (l 7))
def p_psis : Term := (m (m (l 4) (m (l 4) (m (l 4) (m (l 5) (m (m (l 5) (l 6)) (l 11)))))) (m (m (l 0) (m (m (l 4) (l 4)) (m (m (l 4) (l 0)) (m (m (l 4) (m (l 4) (l 5))) (m (m (l 4) (m (l 4) (m (l 4) (l 4)))) (m (m (l 4) (m (l 4) (m (l 4) (l 12)))) (m (m (l 4) (m (l 4) (l 105))) (m (l 5) (m (m (l 4) (l 5)) (m (l 5) (l 6))))))))))) (m (m (l 5) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 4))) (l 106)))) (l 8))))
def p_NF : Term := (m (m (l 4) (m (l 0) (m (m (l 5) (m (m (l 4) (l 65)) (l 38))) (l 44)))) (m (l 5) (m (m (l 4) (l 49)) (m (m (l 4) (l 104)) (m (m (l 0) (m (m (l 5) (m (m (l 5) (m (m (l 4) (l 106)) (m (m (l 4) (m (l 5) (l 23))) (l 38)))) (l 7))) (l 7))) (l 6))))))
def p_NG : Term := (m (m (l 4) (m (l 0) (m (m (l 5) (m (m (l 4) (l 65)) (l 38))) (l 44)))) (m (m (l 4) (m (l 0) (m (m (l 4) (l 49)) (m (m (l 4) (l 104)) (m (m (l 0) (m (m (l 5) (m (m (l 5) (m (m (l 4) (l 106)) (m (m (l 4) (m (l 4) (l 8))) (m (m (l 4) (m (l 5) (l 23))) (l 38))))) (l 7))) (l 7))) (l 6)))))) (m (l 5) (m (m (l 4) (l 105)) (m (m (l 5) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 5) (l 6))) (l 38)))) (l 6))))))
def p_G0 : Term := (m (m (l 5) (l 108)) (l 11))
def p_G1 : Term := (m (m (l 5) (m (m (l 4) (l 4)) (l 108))) (l 75))
def p_G2 : Term := (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 4) (l 4)) (l 108)))) (l 76))
def p_V : Term := (m (l 68) (l 7))
def p_lift : Term := (m (m (l 56) (m (m (l 4) (m (l 0) (l 6))) (m (m (l 5) (m (m (l 4) (l 0)) (m (m (l 4) (m (l 4) (l 5))) (m (m (l 4) (m (l 4) (m (l 4) (l 5)))) (m (m (l 4) (m (l 4) (m (l 5) (l 4)))) (m (m (l 5) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 0))) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 5) (l 28))) (l 8)))))) (m (m (l 4) (l 51)) (l 8)))))))) (l 6)))) (l 7))
def p_fE : Term := (m (m (l 4) (m (l 4) (l 44))) (m (m (l 5) (m (m (l 4) (l 4)) (l 49))) (m (m (l 4) (l 44)) (m (m (l 5) (m (m (l 4) (l 49)) (l 113))) (m (m (l 68) (l 16)) (l 7))))))
def p_fM : Term := (m (m (l 4) (m (l 4) (l 44))) (m (m (l 5) (m (m (l 4) (l 4)) (l 49))) (m (m (l 4) (l 44)) (m (m (l 5) (m (m (l 4) (l 49)) (l 113))) (m (m (l 69) (l 16)) (l 7))))))
def p_fN : Term := (m (m (l 4) (m (l 4) (l 44))) (m (m (l 5) (m (m (l 4) (l 4)) (l 49))) (m (m (l 4) (l 44)) (m (m (l 5) (m (m (l 4) (l 49)) (l 113))) (m (l 43) (m (m (l 68) (l 16)) (l 7)))))))
def p_fnM : Term := (m (m (l 4) (m (l 4) (l 44))) (m (m (l 5) (m (m (l 4) (l 4)) (l 49))) (m (m (l 4) (l 44)) (m (m (l 5) (m (m (l 4) (l 49)) (l 113))) (m (m (l 70) (l 16)) (l 7))))))
def p_fB : Term := (m (m (l 4) (m (l 4) (l 44))) (m (m (l 5) (m (m (l 4) (l 4)) (l 49))) (m (l 71) (l 7))))
def p_fX : Term := (m (m (l 4) (m (l 4) (l 44))) (m (m (l 5) (m (m (l 4) (l 4)) (l 49))) (m (l 72) (l 7))))
def p_dbl : Term := (m (l 44) (m (m (l 50) (m (m (l 69) (l 7)) (l 16))) (m (m (l 47) (m (m (l 68) (l 7)) (l 17))) (m (m (l 68) (l 7)) (l 18)))))
def p_sng : Term := (m (m (l 73) (m (m (m (l 77) (l 7)) (l 16)) (l 16))) (l 120))
def p_sU : Term := (m (l 44) (m (m (l 50) (m (m (l 69) (l 7)) (l 16))) (m (m (l 72) (l 17)) (m (m (l 69) (l 16)) (l 7)))))
def p_un : Term := (m (l 44) (m (m (l 49) (m (m (l 73) (m (m (m (l 77) (l 7)) (l 17)) (l 18))) (l 120))) (m (m (l 73) (m (m (l 76) (l 16)) (l 7))) (l 122))))
def p_ins : Term := (m (l 44) (m (m (l 49) (m (m (l 73) (m (m (l 76) (l 7)) (l 17))) (l 121))) (m (m (l 73) (m (m (m (l 77) (l 16)) (l 7)) (l 18))) (l 123))))
def p_sI : Term := (m (l 44) (m (m (l 50) (m (m (l 69) (l 7)) (l 16))) (m (m (l 46) (m (m (l 73) (m (l 75) (l 17))) (l 80))) (m (m (l 71) (l 17)) (m (m (l 69) (l 16)) (l 7))))))
def p_kp : Term := (m (l 44) (m (m (l 49) (m (m (l 73) (m (m (l 76) (l 7)) (l 17))) (l 121))) (m (l 44) (m (m (l 49) (m (m (l 73) (m (m (m (l 77) (l 7)) (l 18)) (l 19))) (l 120))) (m (m (l 73) (m (m (m (l 77) (l 17)) (l 16)) (l 7))) (l 120))))))
def p_p1 : Term := (m (l 44) (m (m (l 49) (m (m (l 73) (m (m (l 76) (l 7)) (l 17))) (l 125))) (m (m (l 73) (m (m (l 76) (l 16)) (l 7))) (l 122))))
def p_p2 : Term := (m (l 44) (m (m (l 49) (m (m (l 73) (m (m (l 76) (l 7)) (l 17))) (l 122))) (m (l 44) (m (m (l 49) (m (m (l 73) (m (m (l 76) (l 7)) (l 18))) (l 125))) (m (l 44) (m (m (l 49) (m (l 44) (m (m (l 50) (m (m (l 69) (l 7)) (l 16))) (m (m (l 46) (m (m (l 69) (l 7)) (l 18))) (m (m (l 49) (m (m (l 69) (l 7)) (l 17))) (m (m (l 68) (l 18)) (l 17))))))) (m (m (l 73) (m (m (l 76) (l 18)) (l 7))) (l 122))))))))
def p_prod : Term := (m (l 44) (m (m (l 50) (m (m (l 69) (l 7)) (l 16))) (m (m (l 72) (l 17)) (m (m (l 72) (l 19)) (m (m (l 73) (m (m (m (l 77) (l 17)) (l 16)) (l 7))) (l 126))))))
def p_ind : Term := (m (m (l 46) (m (l 44) (m (m (l 49) (m (m (l 73) (m (l 75) (l 7))) (l 79))) (m (m (l 69) (l 7)) (l 16))))) (m (m (l 71) (l 7)) (m (l 44) (m (m (l 49) (m (m (l 73) (m (m (l 76) (l 7)) (l 16))) (l 82))) (m (m (l 69) (l 7)) (l 17))))))
def p_om : Term := (m (l 44) (m (m (l 50) (m (m (l 69) (l 7)) (l 16))) (m (l 44) (m (m (l 49) (m (m (l 73) (m (l 75) (l 7))) (l 130))) (m (m (l 69) (l 16)) (l 7))))))
def p_rng : Term := (m (l 44) (m (m (l 50) (m (m (l 115) (m (l 112) (l 16))) (m (l 112) (l 17)))) (m (l 45) (m (m (l 115) (m (m (m (l 111) (l 126)) (m (l 112) (l 16))) (m (l 112) (l 17)))) (m (l 112) (l 19))))))
def p_fun : Term := (m (l 44) (m (m (l 50) (m (m (l 115) (m (l 112) (l 16))) (m (l 112) (l 17)))) (m (m (l 46) (m (m (l 107) (l 81)) (m (m (l 76) (m (l 112) (l 16))) (m (m (m (l 111) (l 129)) (m (l 112) (l 19))) (m (l 112) (l 18)))))) (m (m (l 118) (m (l 112) (l 19))) (m (l 78) (m (m (l 115) (m (m (m (l 111) (l 126)) (m (l 112) (l 17))) (m (l 112) (l 16)))) (m (l 112) (l 19))))))))
def p_isf : Term := (m (l 45) (m (l 45) (m (m (l 115) (m (l 112) (l 18))) (m (m (m (l 111) (l 133)) (m (l 112) (l 16))) (m (l 112) (l 17))))))
def p_val : Term := (m (l 44) (m (m (l 50) (m (m (l 115) (m (l 112) (l 16))) (m (l 112) (l 17)))) (m (m (l 46) (m (m (l 115) (m (l 112) (l 16))) (m (m (l 110) (l 122)) (m (m (l 110) (l 132)) (m (l 112) (l 18)))))) (m (l 45) (m (m (l 46) (m (m (l 115) (m (l 112) (l 17))) (m (l 112) (l 16)))) (m (m (l 115) (m (m (m (l 111) (l 126)) (m (l 112) (l 20))) (m (l 112) (l 16)))) (m (l 112) (l 19))))))))
def p_orb : Term := (m (m (l 46) (m (m (l 107) (l 134)) (m (l 75) (m (l 112) (l 17))))) (m (l 44) (m (m (l 50) (m (m (l 115) (m (l 112) (l 16))) (m (l 112) (l 17)))) (m (l 44) (m (m (l 49) (m (m (l 46) (m (m (l 115) (m (l 112) (l 20))) (m (l 112) (l 16)))) (m (m (l 118) (m (l 112) (l 16))) (m (m (l 115) (m (m (m (l 111) (l 135)) (m (l 112) (l 21))) (m (l 112) (l 16)))) (m (l 112) (l 18)))))) (m (m (l 115) (m (l 112) (l 17))) (m (l 112) (l 16))))))))
def p_num : Term := (m (m (l 5) (m (m (l 5) (l 6)) (l 79))) (m (m (l 4) (m (l 110) (l 82))) (l 137)))
def p_n0 : Term := (m (l 109) (l 79))
def p_n1 : Term := (m (l 109) (m (l 137) (l 16)))
def p_n2 : Term := (m (l 109) (m (l 137) (l 17)))
def p_int : Term := (m (m (l 114) (m (l 112) (l 16))) (m (m (m (l 111) (l 129)) (l 140)) (m (l 109) (l 131))))
def p_int0 : Term := (m (m (l 114) (m (l 112) (l 16))) (m (m (m (l 111) (l 126)) (l 138)) (l 138)))
def p_Z : Term := (m (l 109) (l 141))
def p_cfg : Term := (m (m (l 4) (m (l 114) (m (l 112) (l 16)))) (m (m (l 5) (m (m (l 4) (m (l 111) (l 129))) (m (m (l 4) (l 109)) (l 137)))) (m (m (m (l 111) (l 129)) (l 143)) (m (m (m (l 111) (l 133)) (l 140)) (l 143)))))
def p_iS : Term := (m (m (l 47) (m (m (l 46) (m (m (l 115) (m (l 112) (l 17))) (l 143))) (m (m (l 47) (m (m (l 46) (m (m (l 114) (m (m (l 110) (l 127)) (m (l 112) (l 17)))) (l 138))) (m (m (l 114) (m (l 112) (l 16))) (m (m (m (l 111) (l 126)) (l 138)) (m (m (l 110) (l 82)) (m (m (l 110) (l 128)) (m (l 112) (l 17)))))))) (m (m (l 46) (m (m (l 114) (m (m (l 110) (l 127)) (m (l 112) (l 17)))) (l 139))) (m (m (l 47) (m (m (l 46) (m (m (l 114) (m (m (l 110) (l 128)) (m (l 112) (l 17)))) (l 138))) (m (m (l 114) (m (l 112) (l 16))) (m (l 109) (l 142))))) (m (m (l 119) (m (l 109) (l 131))) (m (m (l 46) (m (m (l 114) (m (m (l 110) (l 128)) (m (l 112) (l 19)))) (m (m (l 110) (l 82)) (m (l 112) (l 16))))) (m (m (l 114) (m (l 112) (l 18))) (m (m (m (l 111) (l 126)) (l 139)) (m (l 112) (l 16))))))))))) (m (m (l 46) (m (m (l 117) (m (l 112) (l 17))) (l 143))) (m (m (l 114) (m (l 112) (l 16))) (m (l 109) (l 142)))))
def p_iP : Term := (m (m (l 47) (m (m (l 46) (m (m (l 115) (m (l 112) (l 17))) (l 143))) (m (m (l 46) (m (m (l 115) (m (l 112) (l 16))) (l 143))) (m (m (l 107) (l 145)) (m (m (l 76) (m (l 112) (l 17))) (m (l 112) (l 16))))))) (m (m (l 46) (m (m (l 117) (m (l 112) (l 17))) (l 143))) (m (m (l 114) (m (l 112) (l 16))) (m (l 109) (l 142)))))
def p_sP : Term := (m (l 111) (l 126))
def p_sT : Term := (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 4) (l 4)) (l 147)))) (l 147))
def p_fin : Term := (m (m (l 5) (m (m (l 5) (l 6)) (l 79))) (m (m (l 5) (m (m (l 4) (l 4)) (m (l 111) (l 124)))) (l 149)))
def p_te : Term := (m (m (l 4) (m (l 4) (m (l 5) (l 6)))) (m (m (l 5) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 4))) (m (m (l 4) (m (l 4) (l 4))) (m (m (l 4) (m (l 4) (l 4))) (m (m (l 4) (m (l 4) (l 147))) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 4) (l 147)) (l 137)))) (l 137)))))))) (m (m (l 5) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 4))) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 4) (l 148)) (l 137)))) (l 137))))) (l 137))))
def p_enum : Term := (m (m (l 4) (m (l 5) (m (m (l 5) (l 6)) (l 11)))) (m (m (l 0) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 4))) (m (m (l 4) (m (l 4) (l 12))) (l 13))))) (m (m (l 4) (l 151)) (l 8))))
def p_tbl : Term := (m (m (l 4) (l 149)) (m (m (l 5) (m (m (l 4) (l 31)) (m (m (l 5) (m (m (l 4) (l 33)) (m (l 151) (l 7)))) (m (m (l 5) (l 6)) (m (m (l 4) (m (l 5) (l 6))) (m (m (l 0) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 4))) (m (m (l 4) (m (l 4) (l 76))) (m (m (l 5) (l 150)) (l 7)))))) (m (m (l 5) (l 150)) (l 16)))))))) (m (m (l 76) (m (m (m (l 150) (l 26)) (l 7)) (m (m (m (l 161) (l 26)) (l 7)) (l 16)))) (m (m (m (l 150) (l 26)) (l 16)) (m (m (m (l 161) (l 26)) (l 16)) (l 16))))))
def p_p12 : Term := (m (m (l 4) (m (l 110) (l 127))) (m (l 110) (l 128)))
def p_p22 : Term := (m (m (l 4) (m (l 110) (l 128))) (m (l 110) (l 128)))
def p_nxt : Term := (m (m (l 0) (m (m (l 4) (l 4)) (m (m (l 4) (l 46)) (m (m (l 4) (m (l 115) (m (l 112) (l 17)))) (m (m (l 4) (l 109)) (l 144)))))) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 4) (l 46)) (m (m (l 4) (m (l 115) (m (l 112) (l 16)))) (m (m (l 4) (l 109)) (l 144)))))) (m (m (l 4) (l 45)) (m (m (l 5) (m (m (l 4) (l 46)) (m (m (l 4) (m (l 114) (m (l 112) (l 16)))) (m (m (l 5) (m (m (l 4) (m (l 111) (l 135))) (l 109))) (m (m (m (l 111) (l 126)) (m (m (l 110) (l 127)) (m (l 112) (l 18)))) (m (m (m (l 111) (l 135)) (m (l 154) (m (l 112) (l 18)))) (m (l 153) (m (l 112) (l 18))))))))) (m (m (l 46) (m (m (l 114) (m (m (l 110) (l 127)) (m (l 112) (l 17)))) (m (m (l 110) (l 127)) (m (l 112) (l 16))))) (m (m (l 46) (m (m (l 47) (m (m (l 46) (m (m (l 114) (m (l 154) (m (l 112) (l 16)))) (l 138))) (m (m (l 107) (l 146)) (m (m (l 76) (m (l 153) (m (l 112) (l 17)))) (m (l 153) (m (l 112) (l 18))))))) (m (m (l 47) (m (m (l 46) (m (m (l 114) (m (l 154) (m (l 112) (l 16)))) (l 139))) (m (m (l 114) (m (l 153) (m (l 112) (l 17)))) (m (l 153) (m (l 112) (l 18)))))) (m (m (l 46) (m (m (l 114) (m (l 154) (m (l 112) (l 16)))) (l 140))) (m (m (l 107) (l 145)) (m (m (l 76) (m (l 153) (m (l 112) (l 17)))) (m (l 153) (m (l 112) (l 18))))))))) (m (m (l 46) (m (m (l 114) (m (m (m (l 111) (l 135)) (m (l 154) (m (l 112) (l 17)))) (m (l 153) (m (l 112) (l 18))))) (m (l 153) (m (l 112) (l 16))))) (m (m (l 118) (l 143)) (m (m (l 49) (m (m (l 116) (m (l 112) (l 16))) (m (l 153) (m (l 112) (l 20))))) (m (m (l 114) (m (m (m (l 111) (l 135)) (m (l 154) (m (l 112) (l 19)))) (m (l 112) (l 16)))) (m (m (m (l 111) (l 135)) (m (l 154) (m (l 112) (l 20)))) (m (l 112) (l 16)))))))))))))
def p_stp : Term := (m (m (l 4) (m (l 4) (l 44))) (m (m (l 4) (m (l 4) (m (l 50) (m (m (l 115) (m (l 112) (l 16))) (m (l 112) (l 17)))))) (m (m (l 0) (m (m (l 4) (l 4)) (m (m (l 4) (l 119)) (m (m (l 4) (l 109)) (l 144))))) (m (m (l 0) (m (m (l 4) (l 4)) (m (m (l 4) (l 119)) (m (m (l 4) (l 109)) (l 144))))) (m (m (l 4) (m (l 4) (m (l 46) (m (m (l 114) (m (l 112) (l 20))) (m (m (m (l 111) (l 126)) (m (l 112) (l 18))) (m (l 112) (l 16))))))) (m (m (l 5) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 107))) (l 155)))) (m (m (l 76) (m (l 112) (l 16))) (m (l 112) (l 18)))))))))
def p_etp : Term := (m (m (l 46) (m (m (l 115) (m (l 112) (l 16))) (m (m (m (l 111) (l 133)) (l 140)) (l 143)))) (m (m (l 118) (l 143)) (m (m (l 114) (m (m (m (l 111) (l 135)) (m (l 112) (l 18))) (m (l 112) (l 16)))) (l 138))))
def p_ini : Term := (m (m (l 114) (m (l 112) (l 16))) (m (m (m (l 111) (l 126)) (l 138)) (m (m (m (l 111) (l 126)) (m (l 109) (l 142))) (m (l 109) (l 157)))))
def p_halt : Term := (m (m (l 4) (m (l 119) (l 143))) (m (m (l 4) (m (l 119) (m (m (m (l 111) (l 133)) (l 140)) (l 143)))) (m (m (l 4) (m (l 115) (m (m (m (l 111) (l 126)) (m (l 109) (m (l 137) (l 26)))) (m (m (m (l 111) (l 126)) (m (l 112) (l 18))) (m (l 112) (l 16)))))) (m (m (l 5) (m (m (l 4) (m (l 111) (l 136))) (m (m (l 4) (l 109)) (m (m (l 4) (m (l 156) (m (l 8) (l 26)))) (l 152))))) (m (l 109) (l 158))))))
def p_outs : Term := (m (m (l 5) (m (m (l 4) (l 12)) (m (m (l 5) (m (l 161) (l 26))) (l 16)))) (m (m (l 33) (m (l 36) (m (l 8) (l 26)))) (m (m (l 4) (m (l 33) (m (m (l 76) (l 7)) (l 16)))) (m (m (l 0) (m (m (l 4) (l 0)) (m (m (l 4) (m (l 4) (l 76))) (m (m (l 5) (m (m (l 4) (l 5)) (l 161))) (l 7))))) (m (m (l 5) (m (m (l 4) (l 5)) (l 161))) (l 17))))))
def p_P3 : Term := (m (m (l 4) (m (l 4) (l 5))) (m (m (l 4) (l 5)) (m (l 5) (l 6))))
def p_rows : Term := (m (m (l 33) (m (l 160) (l 7))) (m (m (l 5) (m (m (l 4) (l 32)) (l 13))) (m (l 160) (l 16))))
def p_seqs : Term := (m (m (l 5) (m (m (l 5) (l 6)) (m (l 75) (l 11)))) (m (m (l 5) (m (m (l 4) (l 33)) (l 163))) (m (m (l 5) (m (m (l 4) (l 32)) (m (l 5) (l 12)))) (l 162))))
def p_hd : Term := (m (m (l 5) (m (m (l 5) (l 6)) (l 7))) (l 1))
def p_tl : Term := (m (m (l 5) (m (m (l 5) (l 6)) (l 11))) (m (l 1) (l 6)))
def p_sim : Term := (m (m (l 5) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 5))) (m (m (l 4) (m (l 4) (m (l 4) (l 5)))) (m (m (l 4) (m (l 4) (m (l 4) (m (l 4) (l 5))))) (m (m (l 4) (m (l 4) (m (l 4) (m (l 4) (m (l 4) (l 5)))))) (m (m (l 4) (m (l 4) (m (l 0) (m (m (l 4) (l 4)) (m (m (l 4) (l 4)) (m (m (l 4) (l 4)) (m (m (l 5) (l 28)) (l 26)))))))) (m (m (l 4) (m (l 0) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 4))) (m (m (l 4) (m (l 4) (l 5))) (m (m (l 4) (m (l 4) (m (l 4) (l 4)))) (m (m (l 5) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 4))) (m (m (l 5) (m (m (l 4) (l 5)) (l 37))) (l 7))))) (m (m (l 5) (m (m (l 4) (l 5)) (m (l 4) (l 4)))) (l 1))))))))) (m (m (l 4) (m (l 4) (m (l 4) (m (l 4) (m (l 4) (m (l 4) (m (l 0) (m (m (l 5) (m (m (l 5) (l 27)) (l 16))) (l 1))))))))) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 4) (l 4)) (m (m (l 4) (l 4)) (m (m (l 4) (l 4)) (m (m (l 4) (l 4)) (m (m (l 4) (l 4)) (m (m (l 5) (l 6)) (l 10))))))))) (m (m (l 0) (m (m (l 4) (l 0)) (m (m (l 4) (m (l 4) (l 0))) (m (m (l 4) (m (l 4) (m (l 4) (l 0)))) (m (m (l 4) (m (l 4) (m (l 4) (m (l 4) (l 0))))) (m (m (l 4) (m (l 4) (m (l 4) (m (l 4) (m (l 4) (l 5)))))) (m (m (l 4) (m (l 4) (m (l 4) (m (l 4) (m (l 4) (m (l 4) (l 0))))))) (m (m (l 4) (m (l 4) (m (l 4) (m (l 4) (m (l 4) (m (l 5) (l 4))))))) (m (m (l 5) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 4))) (m (m (l 4) (m (l 4) (l 5))) (m (m (l 4) (m (l 4) (m (l 4) (l 4)))) (m (m (l 4) (m (l 4) (m (l 4) (l 5)))) (m (m (l 5) (m (m (l 4) (l 0)) (m (m (l 4) (m (l 4) (l 5))) (m (m (l 4) (m (l 4) (m (l 4) (l 5)))) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 5))) (m (m (l 4) (l 5)) (m (l 5) (l 166))))))) (l 165)))))) (l 164)))))))) (m (l 5) (l 12))))))))))) (m (m (l 4) (m (l 4) (m (l 4) (m (l 4) (m (l 4) (m (l 4) (l 1))))))) (m (m (l 5) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 0))) (m (m (l 4) (m (l 4) (m (l 4) (l 5)))) (m (m (l 4) (m (l 4) (m (l 4) (m (l 4) (l 5))))) (m (m (l 4) (m (l 4) (m (l 4) (m (l 4) (m (l 4) (l 5)))))) (m (m (l 5) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 4))) (m (m (l 4) (m (l 4) (l 5))) (m (m (l 4) (m (l 4) (m (l 4) (l 5)))) (m (m (l 4) (m (l 4) (m (l 4) (m (l 4) (l 5))))) (m (m (l 5) (m (m (l 4) (l 4)) (m (m (l 4) (l 5)) (m (m (l 4) (m (l 4) (l 4))) (m (m (l 4) (m (l 4) (l 5))) (m (m (l 4) (l 5)) (m (l 5) (l 166)))))))) (m (l 5) (l 12))))))))) (l 164)))))))) (l 165)))))))))))))) (l 1))
def program : List Term := [p_main, p_loop, p_B, p_C, p_I, p_O, p_Sc, p_stage, p_F, p_Nil, p_Co, p_P, p_not, p_v0, p_v1, p_v2, p_v3, p_v4, p_v5, p_v6, p_v7, p_add, p_mul, p_ten, p_N, p_eqn, p_lt, p_or, p_and, p_app, p_map, p_bind, p_any, p_all, p_upto, p_nth, p_len, p_At, p_Cn, p_Bi, p_Qu, p_neg, p_fal, p_fex, p_fand, p_for, p_top, p_imp, p_iff, p_bv, p_fvv, p_teqt, p_beq, p_feq, p_rw, p_shiftg, p_shift, p_free, p_sub, p_wfg, p_wf, p_max, p_sup, p_itr, p_ucl, p_at, p_E, p_M, p_nM, p_ball, p_bex, p_ren, p_sbn, p_l1, p_l2, p_l3, p_exu, p_emp, p_ne, p_subs, p_suc, p_Aref, p_Asym, p_Atra, p_Arel, p_Aemp, p_Aext, p_Apai, p_Auni, p_Apow, p_Ainf, p_Afou, p_Asep, p_Arep, p_Acho, p_axs, p_tms, p_bools, p_fms, p_pvForm, p_pvCandidate, p_pv, p_conj, p_renf, p_psis, p_NF, p_NG, p_G0, p_G1, p_G2, p_V, p_lift, p_fE, p_fM, p_fN, p_fnM, p_fB, p_fX, p_dbl, p_sng, p_sU, p_un, p_ins, p_sI, p_kp, p_p1, p_p2, p_prod, p_ind, p_om, p_rng, p_fun, p_isf, p_val, p_orb, p_num, p_n0, p_n1, p_n2, p_int, p_int0, p_Z, p_cfg, p_iS, p_iP, p_sP, p_sT, p_fin, p_te, p_enum, p_tbl, p_p12, p_p22, p_nxt, p_stp, p_etp, p_ini, p_halt, p_outs, p_P3, p_rows, p_seqs, p_hd, p_tl, p_sim]

abbrev Q := Quot (Par program)
def mk (t : Term) : Q := Quot.mk _ t
def app : Q → Q → Q := Quot.map₂ m
  (fun a _ _ h => Par.app (Par.refl _ a) h) (fun _ _ b h => Par.app h (Par.refl _ b))
instance : CoeFun Q (fun _ => Q → Q) := ⟨app⟩

theorem snd_ref (i : ℕ) (t : Term) (h : program[i]? = some t) : mk (l (i+2)) = mk t :=
  Quot.sound (.ref h)

def q_S : Q := mk (l 0)
def q_K : Q := mk (l 1)
def q_main : Q := mk (l 2)
def q_loop : Q := mk (l 3)
def q_B : Q := mk (l 4)
def q_C : Q := mk (l 5)
def q_I : Q := mk (l 6)
def q_O : Q := mk (l 7)
def q_Sc : Q := mk (l 8)
def q_stage : Q := mk (l 9)
def q_F : Q := mk (l 10)
def q_Nil : Q := mk (l 11)
def q_Co : Q := mk (l 12)
def q_P : Q := mk (l 13)
def q_not : Q := mk (l 14)
def q_v0 : Q := mk (l 15)
def q_v1 : Q := mk (l 16)
def q_v2 : Q := mk (l 17)
def q_v3 : Q := mk (l 18)
def q_v4 : Q := mk (l 19)
def q_v5 : Q := mk (l 20)
def q_v6 : Q := mk (l 21)
def q_v7 : Q := mk (l 22)
def q_add : Q := mk (l 23)
def q_mul : Q := mk (l 24)
def q_ten : Q := mk (l 25)
def q_N : Q := mk (l 26)
def q_eqn : Q := mk (l 27)
def q_lt : Q := mk (l 28)
def q_or : Q := mk (l 29)
def q_and : Q := mk (l 30)
def q_app : Q := mk (l 31)
def q_map : Q := mk (l 32)
def q_bind : Q := mk (l 33)
def q_any : Q := mk (l 34)
def q_all : Q := mk (l 35)
def q_upto : Q := mk (l 36)
def q_nth : Q := mk (l 37)
def q_len : Q := mk (l 38)
def q_At : Q := mk (l 39)
def q_Cn : Q := mk (l 40)
def q_Bi : Q := mk (l 41)
def q_Qu : Q := mk (l 42)
def q_neg : Q := mk (l 43)
def q_fal : Q := mk (l 44)
def q_fex : Q := mk (l 45)
def q_fand : Q := mk (l 46)
def q_for : Q := mk (l 47)
def q_top : Q := mk (l 48)
def q_imp : Q := mk (l 49)
def q_iff : Q := mk (l 50)
def q_bv : Q := mk (l 51)
def q_fvv : Q := mk (l 52)
def q_teqt : Q := mk (l 53)
def q_beq : Q := mk (l 54)
def q_feq : Q := mk (l 55)
def q_rw : Q := mk (l 56)
def q_shiftg : Q := mk (l 57)
def q_shift : Q := mk (l 58)
def q_free : Q := mk (l 59)
def q_sub : Q := mk (l 60)
def q_wfg : Q := mk (l 61)
def q_wf : Q := mk (l 62)
def q_max : Q := mk (l 63)
def q_sup : Q := mk (l 64)
def q_itr : Q := mk (l 65)
def q_ucl : Q := mk (l 66)
def q_at : Q := mk (l 67)
def q_E : Q := mk (l 68)
def q_M : Q := mk (l 69)
def q_nM : Q := mk (l 70)
def q_ball : Q := mk (l 71)
def q_bex : Q := mk (l 72)
def q_ren : Q := mk (l 73)
def q_sbn : Q := mk (l 74)
def q_l1 : Q := mk (l 75)
def q_l2 : Q := mk (l 76)
def q_l3 : Q := mk (l 77)
def q_exu : Q := mk (l 78)
def q_emp : Q := mk (l 79)
def q_ne : Q := mk (l 80)
def q_subs : Q := mk (l 81)
def q_suc : Q := mk (l 82)
def q_Aref : Q := mk (l 83)
def q_Asym : Q := mk (l 84)
def q_Atra : Q := mk (l 85)
def q_Arel : Q := mk (l 86)
def q_Aemp : Q := mk (l 87)
def q_Aext : Q := mk (l 88)
def q_Apai : Q := mk (l 89)
def q_Auni : Q := mk (l 90)
def q_Apow : Q := mk (l 91)
def q_Ainf : Q := mk (l 92)
def q_Afou : Q := mk (l 93)
def q_Asep : Q := mk (l 94)
def q_Arep : Q := mk (l 95)
def q_Acho : Q := mk (l 96)
def q_axs : Q := mk (l 97)
def q_tms : Q := mk (l 98)
def q_bools : Q := mk (l 99)
def q_fms : Q := mk (l 100)
def q_pvForm : Q := mk (l 101)
def q_pvCandidate : Q := mk (l 102)
def q_pv : Q := mk (l 103)
def q_conj : Q := mk (l 104)
def q_renf : Q := mk (l 105)
def q_psis : Q := mk (l 106)
def q_NF : Q := mk (l 107)
def q_NG : Q := mk (l 108)
def q_G0 : Q := mk (l 109)
def q_G1 : Q := mk (l 110)
def q_G2 : Q := mk (l 111)
def q_V : Q := mk (l 112)
def q_lift : Q := mk (l 113)
def q_fE : Q := mk (l 114)
def q_fM : Q := mk (l 115)
def q_fN : Q := mk (l 116)
def q_fnM : Q := mk (l 117)
def q_fB : Q := mk (l 118)
def q_fX : Q := mk (l 119)
def q_dbl : Q := mk (l 120)
def q_sng : Q := mk (l 121)
def q_sU : Q := mk (l 122)
def q_un : Q := mk (l 123)
def q_ins : Q := mk (l 124)
def q_sI : Q := mk (l 125)
def q_kp : Q := mk (l 126)
def q_p1 : Q := mk (l 127)
def q_p2 : Q := mk (l 128)
def q_prod : Q := mk (l 129)
def q_ind : Q := mk (l 130)
def q_om : Q := mk (l 131)
def q_rng : Q := mk (l 132)
def q_fun : Q := mk (l 133)
def q_isf : Q := mk (l 134)
def q_val : Q := mk (l 135)
def q_orb : Q := mk (l 136)
def q_num : Q := mk (l 137)
def q_n0 : Q := mk (l 138)
def q_n1 : Q := mk (l 139)
def q_n2 : Q := mk (l 140)
def q_int : Q := mk (l 141)
def q_int0 : Q := mk (l 142)
def q_Z : Q := mk (l 143)
def q_cfg : Q := mk (l 144)
def q_iS : Q := mk (l 145)
def q_iP : Q := mk (l 146)
def q_sP : Q := mk (l 147)
def q_sT : Q := mk (l 148)
def q_fin : Q := mk (l 149)
def q_te : Q := mk (l 150)
def q_enum : Q := mk (l 151)
def q_tbl : Q := mk (l 152)
def q_p12 : Q := mk (l 153)
def q_p22 : Q := mk (l 154)
def q_nxt : Q := mk (l 155)
def q_stp : Q := mk (l 156)
def q_etp : Q := mk (l 157)
def q_ini : Q := mk (l 158)
def q_halt : Q := mk (l 159)
def q_outs : Q := mk (l 160)
def q_P3 : Q := mk (l 161)
def q_rows : Q := mk (l 162)
def q_seqs : Q := mk (l 163)
def q_hd : Q := mk (l 164)
def q_tl : Q := mk (l 165)
def q_sim : Q := mk (l 166)
theorem e_main : q_main = (app q_loop q_O) := snd_ref 0 p_main rfl
theorem e_loop : q_loop = (app (app q_S (app (app q_S q_stage) (app q_K q_K))) (app (app q_B q_loop) q_Sc)) := snd_ref 1 p_loop rfl
theorem e_B : q_B = (app (app q_S (app q_K q_S)) q_K) := snd_ref 2 p_B rfl
theorem e_C : q_C = (app (app q_S (app (app q_S (app q_K (app (app q_S (app q_K q_S)) q_K))) q_S)) (app q_K q_K)) := snd_ref 3 p_C rfl
theorem e_I : q_I = (app (app q_S q_K) q_K) := snd_ref 4 p_I rfl
theorem e_O : q_O = q_K := snd_ref 5 p_O rfl
theorem e_Sc : q_Sc = (app (app q_B q_K) (app q_C q_I)) := snd_ref 6 p_Sc rfl
theorem e_stage : q_stage = (app (app q_C (app (app q_B q_all) (app (app q_S (app (app q_B q_S) (app (app q_B (app q_B q_or)) (app (app q_C (app (app q_B q_C) (app (app q_C (app (app q_B q_C) (app (app q_C (app (app q_B q_C) (app (app q_C (app (app q_B q_C) q_sim)) q_O))) q_Nil))) q_O))) q_Nil)))) (app (app q_B (app q_C (app (app q_B q_any) (app (app q_B (app q_C q_pv)) (app (app q_B q_l1) (app (app q_B q_neg) q_halt)))))) (app (app q_B q_upto) q_Sc))))) (app q_seqs q_N)) := snd_ref 7 p_stage rfl
theorem e_F : q_F = (app q_K q_I) := snd_ref 8 p_F rfl
theorem e_Nil : q_Nil = q_K := snd_ref 9 p_Nil rfl
theorem e_Co : q_Co = (app (app q_B (app q_B q_K)) (app (app q_B q_C) (app q_C q_I))) := snd_ref 10 p_Co rfl
theorem e_P : q_P = (app (app q_B q_C) (app q_C q_I)) := snd_ref 11 p_P rfl
theorem e_not : q_not = (app (app q_C (app (app q_C q_I) q_F)) q_K) := snd_ref 12 p_not rfl
theorem e_v0 : q_v0 = q_O := snd_ref 13 p_v0 rfl
theorem e_v1 : q_v1 = (app q_Sc q_v0) := snd_ref 14 p_v1 rfl
theorem e_v2 : q_v2 = (app q_Sc q_v1) := snd_ref 15 p_v2 rfl
theorem e_v3 : q_v3 = (app q_Sc q_v2) := snd_ref 16 p_v3 rfl
theorem e_v4 : q_v4 = (app q_Sc q_v3) := snd_ref 17 p_v4 rfl
theorem e_v5 : q_v5 = (app q_Sc q_v4) := snd_ref 18 p_v5 rfl
theorem e_v6 : q_v6 = (app q_Sc q_v5) := snd_ref 19 p_v6 rfl
theorem e_v7 : q_v7 = (app q_Sc q_v6) := snd_ref 20 p_v7 rfl
theorem e_add : q_add = (app (app q_C q_S) (app (app q_B (app q_B q_Sc)) (app q_C q_add))) := snd_ref 21 p_add rfl
theorem e_mul : q_mul = (app (app q_C (app (app q_B q_B) (app (app q_C q_I) q_O))) (app (app q_S (app (app q_B q_B) q_add)) (app q_C q_mul))) := snd_ref 22 p_mul rfl
theorem e_ten : q_ten = (app (app q_add q_v5) q_v5) := snd_ref 23 p_ten rfl
theorem e_N : q_N = (app (app q_mul q_ten) (app (app q_mul q_v7) (app (app q_add (app (app q_mul q_ten) q_ten)) (app (app q_add q_ten) q_v3)))) := snd_ref 24 p_N rfl
theorem e_eqn : q_eqn = (app (app q_C (app (app q_B q_S) (app (app q_C q_B) (app (app q_C (app (app q_C q_I) q_K)) (app q_K q_F))))) (app (app q_C (app (app q_B q_B) (app (app q_C q_I) q_F))) q_eqn)) := snd_ref 25 p_eqn rfl
theorem e_lt : q_lt = (app (app q_B (app q_C (app (app q_C q_I) q_F))) (app (app q_C (app (app q_B q_B) (app (app q_C q_I) q_K))) (app q_C q_lt))) := snd_ref 26 p_lt rfl
theorem e_or : q_or = (app (app q_C q_I) q_K) := snd_ref 27 p_or rfl
theorem e_and : q_and = (app (app q_C q_C) q_F) := snd_ref 28 p_and rfl
theorem e_app : q_app = (app (app q_C q_S) (app (app q_B (app q_C (app (app q_B q_B) q_Co))) (app q_C q_app))) := snd_ref 29 p_app rfl
theorem e_map : q_map = (app (app q_B (app q_C (app (app q_C q_I) q_Nil))) (app (app q_S (app (app q_B q_C) (app (app q_B (app q_B q_B)) (app q_B q_Co)))) q_map)) := snd_ref 30 p_map rfl
theorem e_bind : q_bind = (app (app q_C (app (app q_B q_B) (app (app q_C q_I) q_Nil))) (app (app q_S (app (app q_B q_C) (app (app q_B (app q_B q_B)) (app q_B q_app)))) (app q_C q_bind))) := snd_ref 31 p_bind rfl
theorem e_any : q_any = (app (app q_B (app q_C (app (app q_C q_I) q_F))) (app (app q_S (app (app q_B q_C) (app (app q_B (app q_B q_B)) (app q_B q_or)))) q_any)) := snd_ref 32 p_any rfl
theorem e_all : q_all = (app (app q_B (app q_C (app (app q_C q_I) q_K))) (app (app q_S (app (app q_B q_C) (app (app q_B (app q_B q_B)) (app q_B q_and)))) q_all)) := snd_ref 33 p_all rfl
theorem e_upto : q_upto = (app (app q_C (app (app q_C q_I) q_Nil)) (app (app q_S q_Co) q_upto)) := snd_ref 34 p_upto rfl
theorem e_nth : q_nth = (app (app q_C (app (app q_B q_B) q_S)) (app (app q_C (app (app q_B q_B) (app (app q_B q_C) (app q_B q_B)))) (app q_C (app (app q_B q_C) q_nth)))) := snd_ref 35 p_nth rfl
theorem e_len : q_len = (app (app q_C (app (app q_C q_I) q_O)) (app q_K (app (app q_B q_Sc) q_len))) := snd_ref 36 p_len rfl
theorem e_At : q_At = (app (app q_B (app q_B (app q_B (app q_B (app q_B q_K))))) (app (app q_B (app q_B (app q_B (app q_B (app q_B q_K))))) (app (app q_B (app q_B (app q_B (app q_B (app q_B q_K))))) (app (app q_B (app q_B (app q_B q_C))) (app (app q_B (app q_B q_C)) (app (app q_B q_C) (app q_C q_I))))))) := snd_ref 37 p_At rfl
theorem e_Cn : q_Cn = (app (app q_B q_K) (app (app q_B (app q_B q_K)) (app (app q_B (app q_B q_K)) (app q_C q_I)))) := snd_ref 38 p_Cn rfl
theorem e_Bi : q_Bi = (app (app q_B (app q_B (app q_B q_K))) (app (app q_B (app q_B (app q_B q_K))) (app (app q_B (app q_B (app q_B (app q_B q_K)))) (app (app q_B (app q_B q_C)) (app (app q_B q_C) (app q_C q_I)))))) := snd_ref 39 p_Bi rfl
theorem e_Qu : q_Qu = (app (app q_B (app q_B q_K)) (app (app q_B (app q_B q_K)) (app (app q_B (app q_B q_K)) (app (app q_B q_C) (app q_C q_I))))) := snd_ref 40 p_Qu rfl
theorem e_neg : q_neg = (app (app q_C (app (app q_C (app (app q_C (app (app q_C q_I) (app (app q_B q_At) q_not))) (app (app q_B q_Cn) q_not))) (app (app q_C (app (app q_B q_C) (app (app q_B (app q_B q_B)) (app (app q_C (app (app q_B q_B) (app (app q_B q_Bi) q_not))) q_neg)))) q_neg))) (app (app q_C (app (app q_B q_B) (app (app q_B q_Qu) q_not))) q_neg)) := snd_ref 41 p_neg rfl
theorem e_fal : q_fal = (app q_Qu q_K) := snd_ref 42 p_fal rfl
theorem e_fex : q_fex = (app q_Qu q_F) := snd_ref 43 p_fex rfl
theorem e_fand : q_fand = (app q_Bi q_K) := snd_ref 44 p_fand rfl
theorem e_for : q_for = (app q_Bi q_F) := snd_ref 45 p_for rfl
theorem e_top : q_top = (app q_Cn q_K) := snd_ref 46 p_top rfl
theorem e_imp : q_imp = (app (app q_B q_for) q_neg) := snd_ref 47 p_imp rfl
theorem e_iff : q_iff = (app (app q_S (app (app q_B q_S) (app (app q_B (app q_B q_fand)) q_imp))) (app q_C q_imp)) := snd_ref 48 p_iff rfl
theorem e_bv : q_bv = (app q_P q_K) := snd_ref 49 p_bv rfl
theorem e_fvv : q_fvv = (app q_P q_F) := snd_ref 50 p_fvv rfl
theorem e_teqt : q_teqt = (app (app q_C q_B) (app (app q_C (app (app q_B q_B) q_B)) (app (app q_C (app (app q_B q_B) (app (app q_B q_C) (app (app q_B (app q_B q_B)) (app (app q_B (app q_B q_and)) (app (app q_C q_S) q_not)))))) q_eqn))) := snd_ref 51 p_teqt rfl
theorem e_beq : q_beq = (app (app q_C q_S) q_not) := snd_ref 52 p_beq rfl
theorem e_feq : q_feq = (app (app q_C (app (app q_B q_S) (app (app q_C (app (app q_B q_S) (app (app q_C (app (app q_B q_S) (app (app q_C q_B) (app (app q_C (app (app q_B q_C) (app (app q_B (app q_B q_C)) (app (app q_B (app q_B (app q_B q_C))) (app (app q_B (app q_B (app q_B (app q_B q_C)))) (app (app q_C (app (app q_B q_C) (app (app q_B (app q_B q_C)) (app (app q_B (app q_B (app q_B q_C))) (app (app q_B (app q_B (app q_B (app q_B q_C)))) (app (app q_C (app (app q_B q_C) (app (app q_B (app q_B q_C)) (app (app q_B (app q_B (app q_B q_C))) (app (app q_B (app q_B (app q_B (app q_B q_C)))) (app (app q_C (app (app q_B q_B) (app (app q_B q_B) (app (app q_B q_B) q_B)))) (app (app q_C (app (app q_B q_B) (app (app q_B q_B) (app (app q_B q_B) (app (app q_B q_C) (app (app q_B (app q_B q_B)) (app (app q_B (app q_B q_B)) (app (app q_B (app q_B q_B)) (app (app q_B (app q_B q_and)) q_beq))))))))) (app (app q_C (app (app q_B q_B) (app (app q_B q_B) (app (app q_B q_C) (app (app q_B (app q_B q_B)) (app (app q_B (app q_B q_B)) (app (app q_B (app q_B q_and)) q_beq))))))) (app (app q_C (app (app q_B q_B) (app (app q_B q_C) (app (app q_B (app q_B q_B)) (app (app q_B (app q_B q_and)) q_teqt))))) q_teqt))))))))) (app q_K q_F))))))) (app q_K (app q_K (app q_K q_F))))))))) (app q_K (app q_K q_F)))))) (app (app q_C (app (app q_B q_C) (app (app q_C (app (app q_B q_C) (app (app q_C (app (app q_B q_B) (app (app q_C q_I) (app q_K (app q_K (app q_K (app q_K q_F))))))) q_beq))) (app q_K (app q_K (app q_K q_F)))))) (app q_K (app q_K q_F)))))) (app (app q_C (app (app q_B q_C) (app (app q_B (app q_B q_C)) (app (app q_B (app q_B (app q_B q_C))) (app (app q_C (app (app q_B q_B) (app (app q_B q_B) (app (app q_B q_B) (app (app q_C (app (app q_C q_I) (app q_K (app q_K (app q_K (app q_K q_F)))))) (app q_K q_F)))))) (app (app q_C (app (app q_B q_B) (app (app q_B q_B) (app (app q_B q_C) (app (app q_B (app q_B q_B)) (app (app q_B (app q_B q_B)) (app (app q_B (app q_B q_and)) q_beq))))))) (app (app q_C (app (app q_B q_B) (app (app q_B q_C) (app (app q_B (app q_B q_B)) (app (app q_B (app q_B q_and)) q_feq))))) q_feq))))))) (app q_K (app q_K q_F)))))) (app (app q_C (app (app q_B q_B) (app (app q_B q_B) (app (app q_C (app (app q_C (app (app q_C q_I) (app q_K (app q_K (app q_K (app q_K q_F)))))) (app q_K q_F))) (app q_K (app q_K (app q_K q_F))))))) (app (app q_C (app (app q_B q_B) (app (app q_B q_C) (app (app q_B (app q_B q_B)) (app (app q_B (app q_B q_and)) q_beq))))) q_feq))) := snd_ref 53 p_feq rfl
theorem e_rw : q_rw = (app (app q_S (app (app q_B q_S) (app (app q_B (app q_B q_C)) (app (app q_S (app (app q_B q_S) (app (app q_B (app q_B q_C)) (app (app q_C (app (app q_B q_C) (app (app q_B (app q_B q_C)) (app (app q_B (app q_B (app q_C q_I))) (app (app q_S (app (app q_B q_S) (app (app q_B (app q_B q_C)) (app (app q_B (app q_B (app q_B q_C))) (app (app q_B (app q_B (app q_B (app q_B q_C)))) (app (app q_B (app q_B (app q_B (app q_B (app q_B q_B))))) (app q_B (app q_C (app (app q_B q_C) (app (app q_B (app q_B q_B)) q_At)))))))))) q_I))))) q_Cn)))) (app (app q_S (app (app q_B q_S) (app (app q_B (app q_B q_C)) (app (app q_B (app q_B (app q_B q_C))) (app (app q_B (app q_B (app q_B (app q_B q_B)))) (app (app q_B (app q_B (app q_C (app (app q_B q_B) q_Bi)))) q_rw)))))) q_rw))))) (app (app q_B (app q_B (app q_C (app (app q_B q_B) q_Qu)))) (app (app q_C (app (app q_B q_B) q_rw)) q_Sc))) := snd_ref 54 p_rw rfl
theorem e_shiftg : q_shiftg = (app q_K (app (app q_S q_I) (app (app q_C (app (app q_B q_C) (app (app q_B (app q_B q_B)) (app q_C q_I)))) (app (app q_B q_fvv) q_Sc)))) := snd_ref 55 p_shiftg rfl
theorem e_shift : q_shift = (app (app q_rw q_shiftg) q_O) := snd_ref 56 p_shift rfl
theorem e_free : q_free = (app (app q_rw (app (app q_B (app q_S q_I)) (app (app q_C (app (app q_B q_C) (app (app q_B (app q_B q_C)) (app (app q_B (app q_B (app q_B q_S))) (app (app q_B (app q_B (app q_C q_B))) (app (app q_B q_C) (app (app q_C (app (app q_B q_C) (app q_C q_eqn))) (app q_fvv q_O)))))))) (app (app q_B q_fvv) q_Sc)))) q_O) := snd_ref 57 p_free rfl
theorem e_sub : q_sub = (app (app q_C (app (app q_B q_rw) (app (app q_B (app q_B (app q_S q_I))) (app (app q_C (app (app q_B q_C) (app (app q_B (app q_B q_S)) (app (app q_B (app q_B (app q_B q_C))) (app (app q_B (app q_B (app q_B (app q_B q_C)))) (app (app q_B (app q_B (app q_B (app q_C q_B)))) (app (app q_B (app q_B q_C)) (app q_C (app (app q_B q_C) (app q_C q_eqn)))))))))) q_I)))) q_O) := snd_ref 58 p_sub rfl
theorem e_wfg : q_wfg = (app (app q_B (app q_C q_I)) (app (app q_C (app (app q_B q_C) (app (app q_B (app q_B q_C)) (app (app q_B (app q_C q_B)) (app q_C q_lt))))) q_K)) := snd_ref 59 p_wfg rfl
theorem e_wf : q_wf = (app (app q_S (app (app q_B q_C) (app (app q_S (app (app q_B q_C) (app (app q_C (app (app q_B q_C) (app (app q_B (app q_C q_I)) (app (app q_B q_K) (app (app q_B q_K) (app (app q_S (app (app q_B q_C) (app (app q_B (app q_B q_B)) (app (app q_B (app q_B q_and)) q_wfg)))) q_wfg)))))) (app q_K q_K)))) (app (app q_B q_K) (app (app q_S (app (app q_B q_C) (app (app q_B (app q_B q_B)) (app (app q_B (app q_B q_and)) q_wf)))) q_wf))))) (app (app q_B q_K) (app (app q_B q_wf) q_Sc))) := snd_ref 60 p_wf rfl
theorem e_max : q_max = (app (app q_S (app (app q_B q_C) (app (app q_C (app (app q_B q_S) q_lt)) q_I))) q_I) := snd_ref 61 p_max rfl
theorem e_sup : q_sup = (app (app q_C (app (app q_C (app (app q_C (app (app q_C q_I) (app q_K (app q_K (app (app q_C (app (app q_B q_B) (app (app q_B q_max) (app (app q_C q_I) (app (app q_C (app (app q_B q_B) (app (app q_C q_I) q_O))) q_Sc))))) (app (app q_C q_I) (app (app q_C (app (app q_B q_B) (app (app q_C q_I) q_O))) q_Sc))))))) (app q_K q_O))) (app q_K (app (app q_C (app (app q_B q_B) (app (app q_B q_max) q_sup))) q_sup)))) (app q_K q_sup)) := snd_ref 62 p_sup rfl
theorem e_itr : q_itr = (app (app q_C (app (app q_B q_B) q_S)) (app (app q_S (app (app q_B q_B) q_B)) (app (app q_B q_C) (app q_C q_itr)))) := snd_ref 63 p_itr rfl
theorem e_ucl : q_ucl = (app (app q_S (app (app q_C (app (app q_B q_itr) q_sup)) q_fal)) (app (app q_rw (app (app q_B (app q_S q_I)) (app (app q_B (app q_C (app (app q_B q_C) (app (app q_B (app q_B q_B)) (app q_C q_I))))) (app (app q_B (app q_B q_bv)) q_add)))) q_O)) := snd_ref 64 p_ucl rfl
theorem e_at : q_at = (app (app q_C (app (app q_B q_C) (app (app q_B (app q_B q_B)) (app (app q_C (app (app q_B q_B) (app q_At q_K))) q_bv)))) q_bv) := snd_ref 65 p_at rfl
theorem e_E : q_E = (app q_at q_K) := snd_ref 66 p_E rfl
theorem e_M : q_M = (app q_at q_F) := snd_ref 67 p_M rfl
theorem e_nM : q_nM = (app (app q_B (app q_B q_neg)) q_M) := snd_ref 68 p_nM rfl
theorem e_ball : q_ball = (app (app q_B (app q_B q_fal)) (app (app q_B q_imp) (app (app q_B (app q_M q_O)) q_Sc))) := snd_ref 69 p_ball rfl
theorem e_bex : q_bex = (app (app q_B (app q_B q_fex)) (app (app q_B q_fand) (app (app q_B (app q_M q_O)) q_Sc))) := snd_ref 70 p_bex rfl
theorem e_ren : q_ren = (app (app q_C (app (app q_B q_rw) (app (app q_B (app q_B (app q_S q_I))) (app (app q_C (app (app q_B q_C) (app (app q_B (app q_B q_S)) (app (app q_B (app q_B (app q_B q_C))) (app (app q_B (app q_B (app q_B (app q_B q_C)))) (app (app q_B (app q_B (app q_B (app q_C q_B)))) (app (app q_B (app q_S (app (app q_B q_C) (app (app q_B (app q_B q_S)) (app (app q_B q_C) (app q_C q_lt)))))) (app (app q_B (app q_B (app q_B q_bv))) (app (app q_B (app q_S (app (app q_B q_B) q_add))) (app (app q_C (app (app q_B q_C) (app (app q_B (app q_B q_C)) (app (app q_C (app (app q_B q_B) (app (app q_B q_B) q_nth))) (app q_C q_sbn))))) q_O)))))))))) q_I)))) q_O) := snd_ref 71 p_ren rfl
theorem e_sbn : q_sbn = (app (app q_S (app (app q_B q_C) (app q_C q_I))) (app (app q_C (app (app q_B q_B) (app (app q_C q_I) q_O))) (app q_C q_sbn))) := snd_ref 72 p_sbn rfl
theorem e_l1 : q_l1 = (app (app q_C q_Co) q_Nil) := snd_ref 73 p_l1 rfl
theorem e_l2 : q_l2 = (app (app q_C (app (app q_B q_B) q_Co)) q_l1) := snd_ref 74 p_l2 rfl
theorem e_l3 : q_l3 = (app (app q_C (app (app q_B q_B) (app (app q_B q_B) q_Co))) q_l2) := snd_ref 75 p_l3 rfl
theorem e_exu : q_exu = (app (app q_B q_fex) (app (app q_S q_fand) (app (app q_B q_fal) (app (app q_C (app (app q_B q_imp) q_lift)) (app (app q_E q_O) q_v1))))) := snd_ref 76 p_exu rfl
theorem e_emp : q_emp = (app q_fal (app (app q_nM q_O) q_v1)) := snd_ref 77 p_emp rfl
theorem e_ne : q_ne = (app q_fex (app (app q_M q_O) q_v1)) := snd_ref 78 p_ne rfl
theorem e_subs : q_subs = (app (app q_ball q_O) (app (app q_M q_O) q_v2)) := snd_ref 79 p_subs rfl
theorem e_suc : q_suc = (app q_fal (app (app q_iff (app (app q_M q_O) q_v1)) (app (app q_for (app (app q_E q_O) q_v2)) (app (app q_M q_O) q_v2)))) := snd_ref 80 p_suc rfl
theorem e_Aref : q_Aref = (app q_fal (app (app q_E q_O) q_O)) := snd_ref 81 p_Aref rfl
theorem e_Asym : q_Asym = (app q_fal (app q_fal (app (app q_imp (app (app q_E q_v1) q_O)) (app (app q_E q_O) q_v1)))) := snd_ref 82 p_Asym rfl
theorem e_Atra : q_Atra = (app q_fal (app q_fal (app q_fal (app (app q_imp (app (app q_E q_v2) q_v1)) (app (app q_imp (app (app q_E q_v1) q_O)) (app (app q_E q_v2) q_O)))))) := snd_ref 83 p_Atra rfl
theorem e_Arel : q_Arel = (app (app q_B q_fal) (app (app q_B q_fal) (app (app q_B q_fal) (app (app q_B q_fal) (app (app q_B (app q_imp (app (app q_fand (app (app q_E q_O) q_v2)) (app (app q_fand (app (app q_E q_v1) q_v3)) q_top)))) (app (app q_S (app (app q_B q_imp) (app (app q_C (app (app q_C q_at) q_O)) q_v1))) (app (app q_C (app (app q_C q_at) q_v2)) q_v3))))))) := snd_ref 84 p_Arel rfl
theorem e_Aemp : q_Aemp = (app q_fex (app q_fal (app (app q_nM q_O) q_v1))) := snd_ref 85 p_Aemp rfl
theorem e_Aext : q_Aext = (app q_fal (app q_fal (app (app q_iff (app (app q_E q_v1) q_O)) (app q_fal (app (app q_iff (app (app q_M q_O) q_v2)) (app (app q_M q_O) q_v1)))))) := snd_ref 86 p_Aext rfl
theorem e_Apai : q_Apai = (app q_fal (app q_fal (app q_fex (app q_fal (app (app q_iff (app (app q_M q_O) q_v1)) (app (app q_for (app (app q_E q_O) q_v3)) (app (app q_E q_O) q_v2))))))) := snd_ref 87 p_Apai rfl
theorem e_Auni : q_Auni = (app q_fal (app q_fex (app q_fal (app (app q_iff (app (app q_M q_O) q_v1)) (app (app q_bex q_v2) (app (app q_M q_v1) q_O)))))) := snd_ref 88 p_Auni rfl
theorem e_Apow : q_Apow = (app q_fal (app q_fex (app q_fal (app (app q_iff (app (app q_M q_O) q_v1)) (app (app q_ren (app (app q_l2 q_O) q_v2)) q_subs))))) := snd_ref 89 p_Apow rfl
theorem e_Ainf : q_Ainf = (app q_fex (app (app q_fand (app q_fal (app (app q_imp (app (app q_ren (app q_l1 q_O)) q_emp)) (app (app q_M q_O) q_v1)))) (app (app q_ball q_O) (app q_fal (app (app q_imp (app (app q_ren (app (app q_l2 q_O) q_v1)) q_suc)) (app (app q_M q_O) q_v2)))))) := snd_ref 90 p_Ainf rfl
theorem e_Afou : q_Afou = (app q_fal (app (app q_imp (app (app q_ren (app q_l1 q_O)) q_ne)) (app (app q_bex q_O) (app (app q_ball q_v1) (app (app q_nM q_O) q_v1))))) := snd_ref 91 p_Afou rfl
theorem e_Asep : q_Asep = (app (app q_B q_ucl) (app (app q_B q_fal) (app (app q_B q_fex) (app (app q_B q_fal) (app (app q_B (app q_iff (app (app q_M q_O) q_v1))) (app (app q_B (app q_fand (app (app q_M q_O) q_v2))) (app q_ren (app q_l1 q_O)))))))) := snd_ref 92 p_Asep rfl
theorem e_Arep : q_Arep = (app (app q_B q_ucl) (app (app q_S (app (app q_B q_imp) (app (app q_B q_fal) (app (app q_B q_exu) (app q_ren (app (app q_l2 q_v1) q_O)))))) (app (app q_B q_fal) (app (app q_B q_fex) (app (app q_B q_fal) (app (app q_B (app q_iff (app (app q_M q_O) q_v1))) (app (app q_B (app q_bex q_v2)) (app q_ren (app (app q_l2 q_O) q_v1))))))))) := snd_ref 93 p_Arep rfl
theorem e_Acho : q_Acho = (app q_fal (app (app q_imp (app (app q_fand (app (app q_ball q_O) (app (app q_ren (app q_l1 q_O)) q_ne))) (app (app q_ball q_O) (app (app q_ball q_v1) (app (app q_imp (app q_fex (app (app q_fand (app (app q_M q_O) q_v2)) (app (app q_M q_O) q_v1)))) (app (app q_E q_v1) q_O)))))) (app q_fex (app (app q_ball q_v1) (app q_exu (app (app q_fand (app (app q_M q_O) q_v2)) (app (app q_M q_O) q_v1))))))) := snd_ref 94 p_Acho rfl
theorem e_axs : q_axs = (app (app q_Co q_Aref) (app (app q_Co q_Asym) (app (app q_Co q_Atra) (app (app q_Co (app q_Arel q_K)) (app (app q_Co (app q_Arel q_F)) (app (app q_Co q_Aemp) (app (app q_Co q_Aext) (app (app q_Co q_Apai) (app (app q_Co q_Auni) (app (app q_Co q_Apow) (app (app q_Co q_Ainf) (app (app q_Co q_Afou) (app (app q_Co q_Acho) q_Nil))))))))))))) := snd_ref 95 p_axs rfl
theorem e_tms : q_tms = (app (app q_C (app (app q_B q_bind) q_upto)) (app (app q_S (app (app q_B q_l2) q_bv)) q_fvv)) := snd_ref 96 p_tms rfl
theorem e_bools : q_bools = (app (app q_l2 q_K) q_F) := snd_ref 97 p_bools rfl
theorem e_fms : q_fms = (app (app q_S (app (app q_C q_I) q_Nil)) (app (app q_B (app q_B (app q_app (app (app q_map q_Cn) q_bools)))) (app (app q_C (app (app q_B q_B) (app (app q_B q_app) (app (app q_B (app q_bind q_bools)) (app (app q_B (app q_B (app q_bind q_bools))) (app (app q_S (app (app q_B q_B) (app (app q_B q_B) (app (app q_B q_bind) q_tms)))) (app (app q_B (app q_C (app (app q_B q_C) (app (app q_B (app q_B q_C)) (app (app q_B (app q_B (app q_B q_map))) q_At))))) q_tms))))))) (app (app q_S (app (app q_B q_app) (app (app q_B (app q_bind q_bools)) (app (app q_S (app (app q_B q_B) (app (app q_B q_bind) q_fms))) (app (app q_B (app q_C (app (app q_B q_C) (app (app q_B (app q_B q_map)) q_Bi)))) q_fms))))) (app (app q_B (app q_bind q_bools)) (app (app q_B (app q_C (app (app q_B q_map) q_Qu))) q_fms)))))) := snd_ref 98 p_fms rfl
theorem e_pvForm : q_pvForm = (app (app q_S (app (app q_B q_B) (app (app q_B q_S) (app (app q_B (app q_B q_C)) (app (app q_B (app q_S (app (app q_B q_C) (app (app q_C (app (app q_B q_C) (app (app q_B (app q_S q_I)) (app (app q_B (app q_B q_K)) (app (app q_B (app q_B q_K)) (app (app q_B (app q_B q_K)) (app (app q_B (app q_B q_K)) (app q_C (app (app q_B q_any) (app (app q_B q_feq) q_neg)))))))))) q_I)))) (app (app q_S (app (app q_B q_S) (app (app q_B (app q_B q_C)) (app (app q_B (app q_B (app q_B q_S))) (app (app q_B (app q_B (app q_B (app q_B q_S)))) (app (app q_B (app q_B (app q_C (app (app q_B q_B) q_B)))) (app (app q_S (app (app q_B q_S) (app (app q_B (app q_B q_C)) (app (app q_B (app q_B (app q_B q_B))) (app (app q_B (app q_B (app q_B q_and))) (app (app q_C (app (app q_B q_B) (app (app q_B q_B) q_pv))) (app q_C q_Co))))))) (app (app q_C (app (app q_B q_B) (app (app q_B q_B) q_pv))) (app q_C q_Co))))))))) (app (app q_C (app (app q_B q_B) (app (app q_B q_B) (app (app q_B q_B) q_pv)))) (app (app q_B (app q_C (app (app q_B q_B) q_Co))) (app q_C q_Co))))))))) (app (app q_S (app (app q_B q_B) (app (app q_B q_S) (app (app q_B (app q_B q_C)) (app (app q_B (app q_B (app q_B q_S))) (app (app q_B (app q_B (app q_C q_B))) (app (app q_C (app (app q_B q_B) (app (app q_B q_B) q_pv))) (app (app q_B (app q_C (app (app q_B q_Co) q_free))) (app q_map q_shift))))))))) (app (app q_C (app (app q_B q_B) (app (app q_B q_C) (app (app q_B (app q_B q_C)) (app (app q_B (app q_B (app q_B q_any))) (app (app q_C (app (app q_B q_B) (app (app q_B q_B) (app (app q_B q_B) q_pv)))) (app q_C (app (app q_B q_C) (app (app q_B (app q_B q_Co)) (app q_C q_sub)))))))))) (app (app q_B (app q_map q_fvv)) q_upto)))) := snd_ref 99 p_pvForm rfl
theorem e_pvCandidate : q_pvCandidate = (app (app q_S (app (app q_B q_S) (app (app q_B (app q_B q_S)) (app (app q_B (app q_B (app q_B q_or))) (app (app q_B (app q_B (app q_S (app (app q_B q_and) (app q_wf q_O))))) (app (app q_S (app (app q_B q_S) (app (app q_B (app q_B q_S)) (app (app q_B (app q_B (app q_B q_and))) (app (app q_C (app (app q_B q_B) (app (app q_B q_B) q_pv))) (app q_C q_Co)))))) (app (app q_C (app (app q_B q_B) (app (app q_B q_B) q_pv))) (app q_C (app (app q_B q_Co) q_neg))))))))) (app (app q_S (app (app q_B q_S) (app (app q_B (app q_B q_S)) (app (app q_B (app q_B (app q_B q_or))) (app (app q_B (app q_B (app q_S (app (app q_B q_and) (app q_wf q_v1))))) (app (app q_C (app (app q_B q_B) (app (app q_B q_B) q_pv))) (app q_C (app (app q_B q_Co) (app (app q_B q_neg) q_Asep))))))))) (app (app q_B (app q_B (app q_S (app (app q_B q_and) (app q_wf q_v2))))) (app (app q_C (app (app q_B q_B) (app (app q_B q_B) q_pv))) (app q_C (app (app q_B q_Co) (app (app q_B q_neg) q_Arep))))))) := snd_ref 100 p_pvCandidate rfl
theorem e_pv : q_pv = (app (app q_S (app (app q_B q_B) (app (app q_C q_I) q_F))) (app (app q_S (app (app q_B q_S) (app (app q_B (app q_B q_S)) (app (app q_B (app q_B (app q_B q_or))) (app (app q_C (app (app q_B q_S) (app (app q_B (app q_B q_C)) (app (app q_B (app q_B (app q_B q_any))) (app (app q_B q_C) (app q_C q_pvForm)))))) q_I))))) (app (app q_B (app q_S (app (app q_B q_S) (app (app q_B (app q_B q_or)) (app (app q_C (app (app q_B q_C) (app (app q_B (app q_B q_any)) (app (app q_B (app q_C (app (app q_B q_B) q_pv))) (app q_C (app (app q_B q_Co) q_neg)))))) q_axs))))) (app (app q_B (app q_C (app (app q_B q_C) (app (app q_B (app q_B q_any)) (app q_C q_pvCandidate))))) q_fms)))) := snd_ref 101 p_pv rfl
theorem e_conj : q_conj = (app (app q_C (app (app q_C q_I) q_top)) (app (app q_C (app (app q_B q_B) q_fand)) q_conj)) := snd_ref 102 p_conj rfl
theorem e_renf : q_renf = (app (app q_C (app (app q_B q_rw) (app (app q_B (app q_B (app q_S q_I))) (app (app q_C (app (app q_B q_C) (app (app q_B (app q_B q_S)) (app (app q_B (app q_B (app q_B q_C))) (app (app q_B (app q_B (app q_B (app q_B q_C)))) (app (app q_B (app q_B (app q_B (app q_C q_B)))) (app (app q_B (app q_S (app (app q_B q_C) (app (app q_B (app q_B q_S)) (app (app q_B q_C) (app q_C q_lt)))))) (app (app q_B (app q_B (app q_B q_bv))) (app (app q_B (app q_S (app (app q_B q_B) q_add))) (app (app q_C (app (app q_B q_B) q_B)) (app q_C q_sbn))))))))))) q_I)))) q_O) := snd_ref 103 p_renf rfl
theorem e_psis : q_psis = (app (app q_B (app q_B (app q_B (app q_C (app (app q_C q_I) q_Nil))))) (app (app q_S (app (app q_B q_B) (app (app q_B q_S) (app (app q_B (app q_B q_C)) (app (app q_B (app q_B (app q_B q_B))) (app (app q_B (app q_B (app q_B q_Co))) (app (app q_B (app q_B q_renf)) (app q_C (app (app q_B q_C) (app q_C q_I)))))))))) (app (app q_C (app (app q_B q_C) (app (app q_B (app q_B q_B)) q_psis))) q_Sc))) := snd_ref 104 p_psis rfl
theorem e_NF : q_NF = (app (app q_B (app q_S (app (app q_C (app (app q_B q_itr) q_len)) q_fal))) (app q_C (app (app q_B q_imp) (app (app q_B q_conj) (app (app q_S (app (app q_C (app (app q_C (app (app q_B q_psis) (app (app q_B (app q_C q_add)) q_len))) q_O)) q_O)) q_I))))) := snd_ref 105 p_NF rfl
theorem e_NG : q_NG = (app (app q_B (app q_S (app (app q_C (app (app q_B q_itr) q_len)) q_fal))) (app (app q_B (app q_S (app (app q_B q_imp) (app (app q_B q_conj) (app (app q_S (app (app q_C (app (app q_C (app (app q_B q_psis) (app (app q_B (app q_B q_Sc)) (app (app q_B (app q_C q_add)) q_len)))) q_O)) q_O)) q_I))))) (app q_C (app (app q_B q_renf) (app (app q_C (app (app q_B q_C) (app (app q_B (app q_C q_I)) q_len))) q_I))))) := snd_ref 106 p_NG rfl
theorem e_G0 : q_G0 = (app (app q_C q_NG) q_Nil) := snd_ref 107 p_G0 rfl
theorem e_G1 : q_G1 = (app (app q_C (app (app q_B q_B) q_NG)) q_l1) := snd_ref 108 p_G1 rfl
theorem e_G2 : q_G2 = (app (app q_C (app (app q_B q_B) (app (app q_B q_B) q_NG))) q_l2) := snd_ref 109 p_G2 rfl
theorem e_V : q_V = (app q_E q_O) := snd_ref 110 p_V rfl
theorem e_lift : q_lift = (app (app q_rw (app (app q_B (app q_S q_I)) (app (app q_C (app (app q_B q_S) (app (app q_B (app q_B q_C)) (app (app q_B (app q_B (app q_B q_C))) (app (app q_B (app q_B (app q_C q_B))) (app (app q_C (app (app q_B q_C) (app (app q_B (app q_B q_S)) (app (app q_B q_C) (app (app q_B (app q_C q_lt)) q_Sc))))) (app (app q_B q_bv) q_Sc))))))) q_I))) q_O) := snd_ref 111 p_lift rfl
theorem e_fE : q_fE = (app (app q_B (app q_B q_fal)) (app (app q_C (app (app q_B q_B) q_imp)) (app (app q_B q_fal) (app (app q_C (app (app q_B q_imp) q_lift)) (app (app q_E q_v1) q_O))))) := snd_ref 112 p_fE rfl
theorem e_fM : q_fM = (app (app q_B (app q_B q_fal)) (app (app q_C (app (app q_B q_B) q_imp)) (app (app q_B q_fal) (app (app q_C (app (app q_B q_imp) q_lift)) (app (app q_M q_v1) q_O))))) := snd_ref 113 p_fM rfl
theorem e_fN : q_fN = (app (app q_B (app q_B q_fal)) (app (app q_C (app (app q_B q_B) q_imp)) (app (app q_B q_fal) (app (app q_C (app (app q_B q_imp) q_lift)) (app q_neg (app (app q_E q_v1) q_O)))))) := snd_ref 114 p_fN rfl
theorem e_fnM : q_fnM = (app (app q_B (app q_B q_fal)) (app (app q_C (app (app q_B q_B) q_imp)) (app (app q_B q_fal) (app (app q_C (app (app q_B q_imp) q_lift)) (app (app q_nM q_v1) q_O))))) := snd_ref 115 p_fnM rfl
theorem e_fB : q_fB = (app (app q_B (app q_B q_fal)) (app (app q_C (app (app q_B q_B) q_imp)) (app q_ball q_O))) := snd_ref 116 p_fB rfl
theorem e_fX : q_fX = (app (app q_B (app q_B q_fal)) (app (app q_C (app (app q_B q_B) q_imp)) (app q_bex q_O))) := snd_ref 117 p_fX rfl
theorem e_dbl : q_dbl = (app q_fal (app (app q_iff (app (app q_M q_O) q_v1)) (app (app q_for (app (app q_E q_O) q_v2)) (app (app q_E q_O) q_v3)))) := snd_ref 118 p_dbl rfl
theorem e_sng : q_sng = (app (app q_ren (app (app (app q_l3 q_O) q_v1) q_v1)) q_dbl) := snd_ref 119 p_sng rfl
theorem e_sU : q_sU = (app q_fal (app (app q_iff (app (app q_M q_O) q_v1)) (app (app q_bex q_v2) (app (app q_M q_v1) q_O)))) := snd_ref 120 p_sU rfl
theorem e_un : q_un = (app q_fal (app (app q_imp (app (app q_ren (app (app (app q_l3 q_O) q_v2) q_v3)) q_dbl)) (app (app q_ren (app (app q_l2 q_v1) q_O)) q_sU))) := snd_ref 121 p_un rfl
theorem e_ins : q_ins = (app q_fal (app (app q_imp (app (app q_ren (app (app q_l2 q_O) q_v2)) q_sng)) (app (app q_ren (app (app (app q_l3 q_v1) q_O) q_v3)) q_un))) := snd_ref 122 p_ins rfl
theorem e_sI : q_sI = (app q_fal (app (app q_iff (app (app q_M q_O) q_v1)) (app (app q_fand (app (app q_ren (app q_l1 q_v2)) q_ne)) (app (app q_ball q_v2) (app (app q_M q_v1) q_O))))) := snd_ref 123 p_sI rfl
theorem e_kp : q_kp = (app q_fal (app (app q_imp (app (app q_ren (app (app q_l2 q_O) q_v2)) q_sng)) (app q_fal (app (app q_imp (app (app q_ren (app (app (app q_l3 q_O) q_v3) q_v4)) q_dbl)) (app (app q_ren (app (app (app q_l3 q_v2) q_v1) q_O)) q_dbl))))) := snd_ref 124 p_kp rfl
theorem e_p1 : q_p1 = (app q_fal (app (app q_imp (app (app q_ren (app (app q_l2 q_O) q_v2)) q_sI)) (app (app q_ren (app (app q_l2 q_v1) q_O)) q_sU))) := snd_ref 125 p_p1 rfl
theorem e_p2 : q_p2 = (app q_fal (app (app q_imp (app (app q_ren (app (app q_l2 q_O) q_v2)) q_sU)) (app q_fal (app (app q_imp (app (app q_ren (app (app q_l2 q_O) q_v3)) q_sI)) (app q_fal (app (app q_imp (app q_fal (app (app q_iff (app (app q_M q_O) q_v1)) (app (app q_fand (app (app q_M q_O) q_v3)) (app (app q_imp (app (app q_M q_O) q_v2)) (app (app q_E q_v3) q_v2)))))) (app (app q_ren (app (app q_l2 q_v3) q_O)) q_sU))))))) := snd_ref 126 p_p2 rfl
theorem e_prod : q_prod = (app q_fal (app (app q_iff (app (app q_M q_O) q_v1)) (app (app q_bex q_v2) (app (app q_bex q_v4) (app (app q_ren (app (app (app q_l3 q_v2) q_v1) q_O)) q_kp))))) := snd_ref 127 p_prod rfl
theorem e_ind : q_ind = (app (app q_fand (app q_fal (app (app q_imp (app (app q_ren (app q_l1 q_O)) q_emp)) (app (app q_M q_O) q_v1)))) (app (app q_ball q_O) (app q_fal (app (app q_imp (app (app q_ren (app (app q_l2 q_O) q_v1)) q_suc)) (app (app q_M q_O) q_v2))))) := snd_ref 128 p_ind rfl
theorem e_om : q_om = (app q_fal (app (app q_iff (app (app q_M q_O) q_v1)) (app q_fal (app (app q_imp (app (app q_ren (app q_l1 q_O)) q_ind)) (app (app q_M q_v1) q_O))))) := snd_ref 129 p_om rfl
theorem e_rng : q_rng = (app q_fal (app (app q_iff (app (app q_fM (app q_V q_v1)) (app q_V q_v2))) (app q_fex (app (app q_fM (app (app (app q_G2 q_kp) (app q_V q_v1)) (app q_V q_v2))) (app q_V q_v4))))) := snd_ref 130 p_rng rfl
theorem e_fun : q_fun = (app q_fal (app (app q_iff (app (app q_fM (app q_V q_v1)) (app q_V q_v2))) (app (app q_fand (app (app q_NF q_subs) (app (app q_l2 (app q_V q_v1)) (app (app (app q_G2 q_prod) (app q_V q_v4)) (app q_V q_v3))))) (app (app q_fB (app q_V q_v4)) (app q_exu (app (app q_fM (app (app (app q_G2 q_kp) (app q_V q_v2)) (app q_V q_v1))) (app q_V q_v4))))))) := snd_ref 131 p_fun rfl
theorem e_isf : q_isf = (app q_fex (app q_fex (app (app q_fM (app q_V q_v3)) (app (app (app q_G2 q_fun) (app q_V q_v1)) (app q_V q_v2))))) := snd_ref 132 p_isf rfl
theorem e_val : q_val = (app q_fal (app (app q_iff (app (app q_fM (app q_V q_v1)) (app q_V q_v2))) (app (app q_fand (app (app q_fM (app q_V q_v1)) (app (app q_G1 q_sU) (app (app q_G1 q_rng) (app q_V q_v3))))) (app q_fex (app (app q_fand (app (app q_fM (app q_V q_v2)) (app q_V q_v1))) (app (app q_fM (app (app (app q_G2 q_kp) (app q_V q_v5)) (app q_V q_v1))) (app q_V q_v4))))))) := snd_ref 133 p_val rfl
theorem e_orb : q_orb = (app (app q_fand (app (app q_NF q_isf) (app q_l1 (app q_V q_v2)))) (app q_fal (app (app q_iff (app (app q_fM (app q_V q_v1)) (app q_V q_v2))) (app q_fal (app (app q_imp (app (app q_fand (app (app q_fM (app q_V q_v5)) (app q_V q_v1))) (app (app q_fB (app q_V q_v1)) (app (app q_fM (app (app (app q_G2 q_val) (app q_V q_v6)) (app q_V q_v1))) (app q_V q_v3))))) (app (app q_fM (app q_V q_v2)) (app q_V q_v1))))))) := snd_ref 134 p_orb rfl
theorem e_num : q_num = (app (app q_C (app (app q_C q_I) q_emp)) (app (app q_B (app q_G1 q_suc)) q_num)) := snd_ref 135 p_num rfl
theorem e_n0 : q_n0 = (app q_G0 q_emp) := snd_ref 136 p_n0 rfl
theorem e_n1 : q_n1 = (app q_G0 (app q_num q_v1)) := snd_ref 137 p_n1 rfl
theorem e_n2 : q_n2 = (app q_G0 (app q_num q_v2)) := snd_ref 138 p_n2 rfl
theorem e_int : q_int = (app (app q_fE (app q_V q_v1)) (app (app (app q_G2 q_prod) q_n2) (app q_G0 q_om))) := snd_ref 139 p_int rfl
theorem e_int0 : q_int0 = (app (app q_fE (app q_V q_v1)) (app (app (app q_G2 q_kp) q_n0) q_n0)) := snd_ref 140 p_int0 rfl
theorem e_Z : q_Z = (app q_G0 q_int) := snd_ref 141 p_Z rfl
theorem e_cfg : q_cfg = (app (app q_B (app q_fE (app q_V q_v1))) (app (app q_C (app (app q_B (app q_G2 q_prod)) (app (app q_B q_G0) q_num))) (app (app (app q_G2 q_prod) q_Z) (app (app (app q_G2 q_fun) q_n2) q_Z)))) := snd_ref 142 p_cfg rfl
theorem e_iS : q_iS = (app (app q_for (app (app q_fand (app (app q_fM (app q_V q_v2)) q_Z)) (app (app q_for (app (app q_fand (app (app q_fE (app (app q_G1 q_p1) (app q_V q_v2))) q_n0)) (app (app q_fE (app q_V q_v1)) (app (app (app q_G2 q_kp) q_n0) (app (app q_G1 q_suc) (app (app q_G1 q_p2) (app q_V q_v2))))))) (app (app q_fand (app (app q_fE (app (app q_G1 q_p1) (app q_V q_v2))) q_n1)) (app (app q_for (app (app q_fand (app (app q_fE (app (app q_G1 q_p2) (app q_V q_v2))) q_n0)) (app (app q_fE (app q_V q_v1)) (app q_G0 q_int0)))) (app (app q_fX (app q_G0 q_om)) (app (app q_fand (app (app q_fE (app (app q_G1 q_p2) (app q_V q_v4))) (app (app q_G1 q_suc) (app q_V q_v1)))) (app (app q_fE (app q_V q_v3)) (app (app (app q_G2 q_kp) q_n1) (app q_V q_v1)))))))))) (app (app q_fand (app (app q_fnM (app q_V q_v2)) q_Z)) (app (app q_fE (app q_V q_v1)) (app q_G0 q_int0)))) := snd_ref 143 p_iS rfl
theorem e_iP : q_iP = (app (app q_for (app (app q_fand (app (app q_fM (app q_V q_v2)) q_Z)) (app (app q_fand (app (app q_fM (app q_V q_v1)) q_Z)) (app (app q_NF q_iS) (app (app q_l2 (app q_V q_v2)) (app q_V q_v1)))))) (app (app q_fand (app (app q_fnM (app q_V q_v2)) q_Z)) (app (app q_fE (app q_V q_v1)) (app q_G0 q_int0)))) := snd_ref 144 p_iP rfl
theorem e_sP : q_sP = (app q_G2 q_kp) := snd_ref 145 p_sP rfl
theorem e_sT : q_sT = (app (app q_C (app (app q_B q_B) (app (app q_B q_B) q_sP))) q_sP) := snd_ref 146 p_sT rfl
theorem e_fin : q_fin = (app (app q_C (app (app q_C q_I) q_emp)) (app (app q_C (app (app q_B q_B) (app q_G2 q_ins))) q_fin)) := snd_ref 147 p_fin rfl
theorem e_te : q_te = (app (app q_B (app q_B (app q_C q_I))) (app (app q_C (app (app q_B q_C) (app (app q_B (app q_B q_B)) (app (app q_B (app q_B q_B)) (app (app q_B (app q_B q_B)) (app (app q_B (app q_B q_sP)) (app (app q_C (app (app q_B q_B) (app (app q_B q_sP) q_num))) q_num))))))) (app (app q_C (app (app q_B q_C) (app (app q_B (app q_B q_B)) (app (app q_C (app (app q_B q_B) (app (app q_B q_sT) q_num))) q_num)))) q_num))) := snd_ref 148 p_te rfl
theorem e_enum : q_enum = (app (app q_B (app q_C (app (app q_C q_I) q_Nil))) (app (app q_S (app (app q_B q_C) (app (app q_B (app q_B q_B)) (app (app q_B (app q_B q_Co)) q_P)))) (app (app q_B q_enum) q_Sc))) := snd_ref 149 p_enum rfl
theorem e_tbl : q_tbl = (app (app q_B q_fin) (app (app q_C (app (app q_B q_app) (app (app q_C (app (app q_B q_bind) (app q_enum q_O))) (app (app q_C q_I) (app (app q_B (app q_C q_I)) (app (app q_S (app (app q_B q_C) (app (app q_B (app q_B q_B)) (app (app q_B (app q_B q_l2)) (app (app q_C q_te) q_O))))) (app (app q_C q_te) q_v1))))))) (app (app q_l2 (app (app (app q_te q_N) q_O) (app (app (app q_P3 q_N) q_O) q_v1))) (app (app (app q_te q_N) q_v1) (app (app (app q_P3 q_N) q_v1) q_v1))))) := snd_ref 150 p_tbl rfl
theorem e_p12 : q_p12 = (app (app q_B (app q_G1 q_p1)) (app q_G1 q_p2)) := snd_ref 151 p_p12 rfl
theorem e_p22 : q_p22 = (app (app q_B (app q_G1 q_p2)) (app q_G1 q_p2)) := snd_ref 152 p_p22 rfl
theorem e_nxt : q_nxt = (app (app q_S (app (app q_B q_B) (app (app q_B q_fand) (app (app q_B (app q_fM (app q_V q_v2))) (app (app q_B q_G0) q_cfg))))) (app (app q_C (app (app q_B q_B) (app (app q_B q_fand) (app (app q_B (app q_fM (app q_V q_v1))) (app (app q_B q_G0) q_cfg))))) (app (app q_B q_fex) (app (app q_C (app (app q_B q_fand) (app (app q_B (app q_fE (app q_V q_v1))) (app (app q_C (app (app q_B (app q_G2 q_val)) q_G0)) (app (app (app q_G2 q_kp) (app (app q_G1 q_p1) (app q_V q_v3))) (app (app (app q_G2 q_val) (app q_p22 (app q_V q_v3))) (app q_p12 (app q_V q_v3)))))))) (app (app q_fand (app (app q_fE (app (app q_G1 q_p1) (app q_V q_v2))) (app (app q_G1 q_p1) (app q_V q_v1)))) (app (app q_fand (app (app q_for (app (app q_fand (app (app q_fE (app q_p22 (app q_V q_v1))) q_n0)) (app (app q_NF q_iP) (app (app q_l2 (app q_p12 (app q_V q_v2))) (app q_p12 (app q_V q_v3)))))) (app (app q_for (app (app q_fand (app (app q_fE (app q_p22 (app q_V q_v1))) q_n1)) (app (app q_fE (app q_p12 (app q_V q_v2))) (app q_p12 (app q_V q_v3))))) (app (app q_fand (app (app q_fE (app q_p22 (app q_V q_v1))) q_n2)) (app (app q_NF q_iS) (app (app q_l2 (app q_p12 (app q_V q_v2))) (app q_p12 (app q_V q_v3)))))))) (app (app q_fand (app (app q_fE (app (app (app q_G2 q_val) (app q_p22 (app q_V q_v2))) (app q_p12 (app q_V q_v3)))) (app q_p12 (app q_V q_v1)))) (app (app q_fB q_Z) (app (app q_imp (app (app q_fN (app q_V q_v1)) (app q_p12 (app q_V q_v5)))) (app (app q_fE (app (app (app q_G2 q_val) (app q_p22 (app q_V q_v4))) (app q_V q_v1))) (app (app (app q_G2 q_val) (app q_p22 (app q_V q_v5))) (app q_V q_v1)))))))))))) := snd_ref 153 p_nxt rfl
theorem e_stp : q_stp = (app (app q_B (app q_B q_fal)) (app (app q_B (app q_B (app q_iff (app (app q_fM (app q_V q_v1)) (app q_V q_v2))))) (app (app q_S (app (app q_B q_B) (app (app q_B q_fX) (app (app q_B q_G0) q_cfg)))) (app (app q_S (app (app q_B q_B) (app (app q_B q_fX) (app (app q_B q_G0) q_cfg)))) (app (app q_B (app q_B (app q_fand (app (app q_fE (app q_V q_v5)) (app (app (app q_G2 q_kp) (app q_V q_v3)) (app q_V q_v1)))))) (app (app q_C (app (app q_B q_C) (app (app q_B (app q_B q_NF)) q_nxt))) (app (app q_l2 (app q_V q_v1)) (app q_V q_v3)))))))) := snd_ref 154 p_stp rfl
theorem e_etp : q_etp = (app (app q_fand (app (app q_fM (app q_V q_v1)) (app (app (app q_G2 q_fun) q_n2) q_Z))) (app (app q_fB q_Z) (app (app q_fE (app (app (app q_G2 q_val) (app q_V q_v3)) (app q_V q_v1))) q_n0))) := snd_ref 155 p_etp rfl
theorem e_ini : q_ini = (app (app q_fE (app q_V q_v1)) (app (app (app q_G2 q_kp) q_n0) (app (app (app q_G2 q_kp) (app q_G0 q_int0)) (app q_G0 q_etp)))) := snd_ref 156 p_ini rfl
theorem e_halt : q_halt = (app (app q_B (app q_fX q_Z)) (app (app q_B (app q_fX (app (app (app q_G2 q_fun) q_n2) q_Z))) (app (app q_B (app q_fM (app (app (app q_G2 q_kp) (app q_G0 (app q_num q_N))) (app (app (app q_G2 q_kp) (app q_V q_v3)) (app q_V q_v1))))) (app (app q_C (app (app q_B (app q_G2 q_orb)) (app (app q_B q_G0) (app (app q_B (app q_stp (app q_Sc q_N))) q_tbl)))) (app q_G0 q_ini))))) := snd_ref 157 p_halt rfl
theorem e_outs : q_outs = (app (app q_C (app (app q_B q_Co) (app (app q_C (app q_P3 q_N)) q_v1))) (app (app q_bind (app q_upto (app q_Sc q_N))) (app (app q_B (app q_bind (app (app q_l2 q_O) q_v1))) (app (app q_S (app (app q_B q_S) (app (app q_B (app q_B q_l2)) (app (app q_C (app (app q_B q_C) q_P3)) q_O)))) (app (app q_C (app (app q_B q_C) q_P3)) q_v2))))) := snd_ref 158 p_outs rfl
theorem e_P3 : q_P3 = (app (app q_B (app q_B q_C)) (app (app q_B q_C) (app q_C q_I))) := snd_ref 159 p_P3 rfl
theorem e_rows : q_rows = (app (app q_bind (app q_outs q_O)) (app (app q_C (app (app q_B q_map) q_P)) (app q_outs q_v1))) := snd_ref 160 p_rows rfl
theorem e_seqs : q_seqs = (app (app q_C (app (app q_C q_I) (app q_l1 q_Nil))) (app (app q_C (app (app q_B q_bind) q_seqs)) (app (app q_C (app (app q_B q_map) (app q_C q_Co))) q_rows))) := snd_ref 161 p_seqs rfl
theorem e_hd : q_hd = (app (app q_C (app (app q_C q_I) q_O)) q_K) := snd_ref 162 p_hd rfl
theorem e_tl : q_tl = (app (app q_C (app (app q_C q_I) q_Nil)) (app q_K q_I)) := snd_ref 163 p_tl rfl
theorem e_sim : q_sim = (app (app q_C (app (app q_B q_C) (app (app q_B (app q_B q_C)) (app (app q_B (app q_B (app q_B q_C))) (app (app q_B (app q_B (app q_B (app q_B q_C)))) (app (app q_B (app q_B (app q_B (app q_B (app q_B q_C))))) (app (app q_B (app q_B (app q_S (app (app q_B q_B) (app (app q_B q_B) (app (app q_B q_B) (app (app q_C q_lt) q_N))))))) (app (app q_B (app q_S (app (app q_B q_C) (app (app q_B (app q_B q_B)) (app (app q_B (app q_B q_C)) (app (app q_B (app q_B (app q_B q_B))) (app (app q_C (app (app q_B q_C) (app (app q_B (app q_B q_B)) (app (app q_C (app (app q_B q_C) q_nth)) q_O)))) (app (app q_C (app (app q_B q_C) (app q_B q_B))) q_K)))))))) (app (app q_B (app q_B (app q_B (app q_B (app q_B (app q_B (app q_S (app (app q_C (app (app q_C q_eqn) q_v1)) q_K)))))))) (app (app q_C (app (app q_B q_B) (app (app q_B q_B) (app (app q_B q_B) (app (app q_B q_B) (app (app q_B q_B) (app (app q_B q_B) (app (app q_C q_I) q_F)))))))) (app (app q_S (app (app q_B q_S) (app (app q_B (app q_B q_S)) (app (app q_B (app q_B (app q_B q_S))) (app (app q_B (app q_B (app q_B (app q_B q_S)))) (app (app q_B (app q_B (app q_B (app q_B (app q_B q_C))))) (app (app q_B (app q_B (app q_B (app q_B (app q_B (app q_B q_S)))))) (app (app q_B (app q_B (app q_B (app q_B (app q_B (app q_C q_B)))))) (app (app q_C (app (app q_B q_C) (app (app q_B (app q_B q_B)) (app (app q_B (app q_B q_C)) (app (app q_B (app q_B (app q_B q_B))) (app (app q_B (app q_B (app q_B q_C))) (app (app q_C (app (app q_B q_S) (app (app q_B (app q_B q_C)) (app (app q_B (app q_B (app q_B q_C))) (app (app q_C (app (app q_B q_B) (app (app q_B q_C) (app (app q_B (app q_B q_C)) (app (app q_B q_C) (app q_C q_sim)))))) q_tl))))) q_hd))))))) (app q_C q_Co)))))))))) (app (app q_B (app q_B (app q_B (app q_B (app q_B (app q_B q_K)))))) (app (app q_C (app (app q_B q_C) (app (app q_B (app q_B q_S)) (app (app q_B (app q_B (app q_B q_C))) (app (app q_B (app q_B (app q_B (app q_B q_C)))) (app (app q_B (app q_B (app q_B (app q_B (app q_B q_C))))) (app (app q_C (app (app q_B q_C) (app (app q_B (app q_B q_B)) (app (app q_B (app q_B q_C)) (app (app q_B (app q_B (app q_B q_C))) (app (app q_B (app q_B (app q_B (app q_B q_C)))) (app (app q_C (app (app q_B q_B) (app (app q_B q_C) (app (app q_B (app q_B q_B)) (app (app q_B (app q_B q_C)) (app (app q_B q_C) (app q_C q_sim))))))) (app q_C q_Co)))))))) q_hd))))))) q_tl))))))))))))) q_K) := snd_ref 164 p_sim rfl

theorem r_K (x y : Q) : q_K x y = x := by
  induction x using Quot.ind; induction y using Quot.ind
  exact Quot.sound (.k _ (Par.refl _ _))
theorem r_S (x y z : Q) : q_S x y z = x z (y z) := by
  induction x using Quot.ind; induction y using Quot.ind; induction z using Quot.ind
  exact Quot.sound (.s (Par.refl _ _) (Par.refl _ _) (Par.refl _ _))
theorem r_B (x y z : Q) : q_B x y z = x (y z) := by simp only [e_B, r_S, r_K]
theorem r_C (x y z : Q) : q_C x y z = x z y := by simp only [e_C, r_S, r_K]
theorem r_I (x : Q) : q_I x = x := by simp only [e_I, r_S, r_K]
theorem r_F (x y : Q) : q_F x y = y := by simp only [e_F, r_I, r_K]

end PartA

section PartB

/-! Data encodings and the arithmetic, list and formula routines. -/

def bq : Bool → Q | true => q_K | false => q_F
def nq : ℕ → Q | 0 => q_O | n+1 => q_Sc (nq n)
def lq : List Q → Q | [] => q_Nil | h :: t => q_Co h (lq t)

theorem r_true (x y : Q) : bq true x y = x := r_K x y
theorem r_false (x y : Q) : bq false x y = y := r_F x y
theorem t_O : q_O = nq 0 := rfl
theorem t_Sc (n : ℕ) : q_Sc (nq n) = nq (n+1) := rfl
theorem t_nil : q_Nil = lq [] := rfl
theorem t_cons (h : Q) (t : List Q) : q_Co h (lq t) = lq (h :: t) := rfl
theorem r_0 (x y : Q) : nq 0 x y = x := by
  show q_O x y = x
  simp only [e_O, r_K]
theorem r_succ (n : ℕ) (x y : Q) : nq (n+1) x y = y (nq n) := by
  show q_Sc (nq n) x y = _
  simp only [e_Sc, r_K, r_S, r_B, r_C, r_I]
theorem r_nil (x y : Q) : lq [] x y = x := by
  show q_Nil x y = x
  simp only [e_Nil, r_K]
theorem r_cons (h : Q) (t : List Q) (x y : Q) : lq (h :: t) x y = y h (lq t) := by
  show q_Co h (lq t) x y = _
  simp only [e_Co, r_K, r_S, r_B, r_C, r_I]
theorem r_P (a b f : Q) : q_P a b f = f a b := by
  simp only [e_P, r_K, r_S, r_B, r_C, r_I]
theorem r_P3 (a b c f : Q) : q_P3 a b c f = f a b c := by
  simp only [e_P3, r_K, r_S, r_B, r_C, r_I]

theorem t_not (b : Bool) : q_not (bq b) = bq (!b) := by
  rw [e_not]; cases b <;> simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons] <;> rfl
theorem t_v0 : q_v0 = nq 0 := by rw [e_v0]; rfl
theorem t_v1 : q_v1 = nq 1 := by rw [e_v1, t_v0]; rfl
theorem t_v2 : q_v2 = nq 2 := by rw [e_v2, t_v1]; rfl
theorem t_v3 : q_v3 = nq 3 := by rw [e_v3, t_v2]; rfl
theorem t_v4 : q_v4 = nq 4 := by rw [e_v4, t_v3]; rfl
theorem t_v5 : q_v5 = nq 5 := by rw [e_v5, t_v4]; rfl
theorem t_v6 : q_v6 = nq 6 := by rw [e_v6, t_v5]; rfl
theorem t_v7 : q_v7 = nq 7 := by rw [e_v7, t_v6]; rfl
theorem t_add (a b : ℕ) : q_add (nq a) (nq b) = nq (a+b) := by
  induction a with
  | zero => rw [e_add]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.zero_add]
  | succ a ih => rw [e_add]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, ih]; rw [Nat.succ_add]
theorem t_mul (a b : ℕ) : q_mul (nq a) (nq b) = nq (a*b) := by
  induction a with
  | zero => rw [e_mul]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.zero_mul]
  | succ a ih => rw [e_mul]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, ih, t_add]; rw [Nat.succ_mul, Nat.add_comm]
theorem t_N : q_N = nq 7910 := by
  rw [e_N, e_ten]; simp only [t_v5, t_v7, t_v3, t_add, t_mul, Nat.reduceAdd, Nat.reduceMul]
theorem t_eqn (a b : ℕ) : q_eqn (nq a) (nq b) = bq (decide (a = b)) := by
  induction a generalizing b with
  | zero => rw [e_eqn]; cases b <;> simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons] <;> simp [bq]
  | succ a ih => rw [e_eqn]; cases b <;> simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, ih] <;> simp [bq]
theorem t_lt (a b : ℕ) : q_lt (nq a) (nq b) = bq (decide (a < b)) := by
  induction b generalizing a with
  | zero => rw [e_lt]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons]; simp [bq]
  | succ b ih => rw [e_lt]; cases a <;> simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, ih] <;> simp [bq]
theorem t_or (a b : Bool) : q_or (bq a) (bq b) = bq (a || b) := by
  rw [e_or]; cases a <;> simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons] <;> rfl
theorem t_and (a b : Bool) : q_and (bq a) (bq b) = bq (a && b) := by
  rw [e_and]; cases a <;> simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons] <;> rfl
theorem t_app (a b : List Q) : q_app (lq a) (lq b) = lq (a ++ b) := by
  induction a with
  | nil => rw [e_app]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, List.nil_append]
  | cons h a ih => rw [e_app]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, ih, List.cons_append]
theorem t_map {α : Type} (f : Q) (e : α → Q) (a : List α) :
    q_map f (lq (a.map e)) = lq (a.map fun x => f (e x)) := by
  induction a with
  | nil => rw [e_map]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, List.map_nil]
  | cons h a ih => rw [e_map]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, List.map_cons, ih]
theorem t_bind {α : Type} (f : Q) (e : α → Q) (g : α → List Q) (a : List α)
    (h : ∀ x ∈ a, f (e x) = lq (g x)) : q_bind (lq (a.map e)) f = lq (a.flatMap g) := by
  induction a with
  | nil => rw [e_bind]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, List.map_nil, List.flatMap_nil]
  | cons x a ih =>
    rw [e_bind]
    simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, List.map_cons, List.flatMap_cons, ih (fun y hy => h y (by simp [hy])),
      h x (by simp), t_app]
theorem t_any {α : Type} (f : Q) (e : α → Q) (g : α → Bool) (a : List α)
    (h : ∀ x ∈ a, f (e x) = bq (g x)) : q_any f (lq (a.map e)) = bq (a.any g) := by
  induction a with
  | nil => rw [e_any]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, List.map_nil, List.any_nil]; rfl
  | cons x a ih =>
    rw [e_any]
    simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, List.map_cons, List.any_cons, ih (fun y hy => h y (by simp [hy])),
      h x (by simp), t_or]
theorem t_all {α : Type} (f : Q) (e : α → Q) (g : α → Bool) (a : List α)
    (h : ∀ x ∈ a, f (e x) = bq (g x)) : q_all f (lq (a.map e)) = bq (a.all g) := by
  induction a with
  | nil => rw [e_all]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, List.map_nil, List.all_nil]; rfl
  | cons x a ih =>
    rw [e_all]
    simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, List.map_cons, List.all_cons, ih (fun y hy => h y (by simp [hy])),
      h x (by simp), t_and]
def down : ℕ → List ℕ | 0 => [] | n+1 => n :: down n
theorem mem_down {n i : ℕ} : i ∈ down n ↔ i < n := by
  induction n with
  | zero => simp [down]
  | succ n ih => simp [down, ih]; omega
theorem t_upto (n : ℕ) : q_upto (nq n) = lq ((down n).map nq) := by
  induction n with
  | zero => rw [e_upto]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, down, List.map_nil]
  | succ n ih => rw [e_upto]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, down, List.map_cons, ih]
theorem t_nth (a : List Q) (n : ℕ) (d : Q) : q_nth (lq a) (nq n) d = a.getD n d := by
  induction a generalizing n with
  | nil => rw [e_nth]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons]; simp
  | cons h a ih => rw [e_nth]; cases n <;> simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, ih] <;> simp
theorem t_len (a : List Q) : q_len (lq a) = nq a.length := by
  induction a with
  | nil => rw [e_len]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, List.length_nil]
  | cons h a ih => rw [e_len]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, ih, List.length_cons]
theorem t_l1 (a : Q) : q_l1 a = lq [a] := by rw [e_l1]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons]
theorem t_l2 (a b : Q) : q_l2 a b = lq [a, b] := by rw [e_l2]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_l1]
theorem t_l3 (a b c : Q) : q_l3 a b c = lq [a, b, c] := by rw [e_l3]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_l2]
theorem t_sbn (a b : ℕ) : q_sbn (nq a) (nq b) = nq (a - b) := by
  induction b generalizing a with
  | zero => rw [e_sbn]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.sub_zero]
  | succ b ih => rw [e_sbn]; cases a <;> simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, ih] <;> simp
theorem t_max (a b : ℕ) : q_max (nq a) (nq b) = nq (max a b) := by
  rw [e_max]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_lt]
  by_cases h : a < b
  · simp only [h, decide_true, r_true, max_eq_right h.le]
  · simp only [h, decide_false, r_false, max_eq_left (not_lt.mp h)]

/-! ### Formulas -/

inductive RT where
  | bound : ℕ → RT
  | free : ℕ → RT
  deriving DecidableEq

inductive RF where
  | atom : Bool → Bool → RT → RT → RF
  | const : Bool → RF
  | bin : Bool → RF → RF → RF
  | binder : Bool → RF → RF
  deriving DecidableEq

def tq : RT → Q
  | .bound n => q_P q_K (nq n)
  | .free n => q_P q_F (nq n)
def fq : RF → Q
  | .atom p r x y => q_At (bq p) (bq r) (tq x) (tq y)
  | .const p => q_Cn (bq p)
  | .bin p x y => q_Bi (bq p) (fq x) (fq y)
  | .binder p x => q_Qu (bq p) (fq x)

theorem r_bd (n : ℕ) (f : Q) : tq (.bound n) f = f q_K (nq n) := r_P _ _ _
theorem r_fr (n : ℕ) (f : Q) : tq (.free n) f = f q_F (nq n) := r_P _ _ _
theorem r_at (p r x y) (a b c d : Q) :
    fq (.atom p r x y) a b c d = a (bq p) (bq r) (tq x) (tq y) := by
  show q_At _ _ _ _ a b c d = _
  rw [e_At]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons]
theorem r_cn (p) (a b c d : Q) : fq (.const p) a b c d = b (bq p) := by
  show q_Cn _ a b c d = _
  rw [e_Cn]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons]
theorem r_bi (p x y) (a b c d : Q) : fq (.bin p x y) a b c d = c (bq p) (fq x) (fq y) := by
  show q_Bi _ _ _ a b c d = _
  rw [e_Bi]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons]
theorem r_qu (p x) (a b c d : Q) : fq (.binder p x) a b c d = d (bq p) (fq x) := by
  show q_Qu _ _ a b c d = _
  rw [e_Qu]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons]
theorem t_bd (n : ℕ) : q_bv (nq n) = tq (.bound n) := by rw [e_bv]; rfl
theorem t_fr (n : ℕ) : q_fvv (nq n) = tq (.free n) := by rw [e_fvv]; rfl

def RF.neg : RF → RF
  | .atom p r x y => .atom (!p) r x y
  | .const p => .const (!p)
  | .bin p x y => .bin (!p) x.neg y.neg
  | .binder p x => .binder (!p) x.neg
theorem t_neg (f : RF) : q_neg (fq f) = fq f.neg := by
  induction f with
  | atom p r x y => rw [e_neg]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, r_at, t_not]; rfl
  | const p => rw [e_neg]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, r_cn, t_not]; rfl
  | bin p x y hx hy => rw [e_neg]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, r_bi, t_not, hx, hy]; rfl
  | binder p x hx => rw [e_neg]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, r_qu, t_not, hx]; rfl

theorem t_beq (a b : Bool) : q_beq (bq a) (bq b) = bq (decide (a = b)) := by
  rw [e_beq]; cases a <;> cases b <;> simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_not] <;> rfl
theorem t_teqt (x y : RT) : q_teqt (tq x) (tq y) = bq (decide (x = y)) := by
  rw [e_teqt]
  cases x <;> cases y <;> simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, r_bd, r_fr, t_eqn, show q_K = bq true from rfl,
    show q_F = bq false from rfl, t_not, t_and] <;> simp
theorem t_feq (x y : RF) : q_feq (fq x) (fq y) = bq (decide (x = y)) := by
  induction x generalizing y with
  | atom p r a b =>
    rw [e_feq]; cases y <;> simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, r_at, r_cn, r_bi, r_qu, t_beq, t_teqt, t_and] <;>
      simp [bq, and_assoc]
  | const p =>
    rw [e_feq]; cases y <;> simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, r_at, r_cn, r_bi, r_qu, t_beq, t_teqt, t_and] <;>
      simp [bq]
  | bin p a b ha hb =>
    rw [e_feq]; cases y <;> simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, r_at, r_cn, r_bi, r_qu, t_beq, ha, hb, t_and] <;>
      simp [bq]
  | binder p a ha =>
    rw [e_feq]; cases y <;> simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, r_at, r_cn, r_bi, r_qu, t_beq, ha, t_and] <;>
      simp [bq]

def rwR (G : ℕ → RT → RT) (d : ℕ) : RF → RF
  | .atom p r x y => .atom p r (G d x) (G d y)
  | .const p => .const p
  | .bin p x y => .bin p (rwR G d x) (rwR G d y)
  | .binder p x => .binder p (rwR G (d+1) x)
theorem t_rw (g : Q) (G : ℕ → RT → RT) (h : ∀ d t, g (nq d) (tq t) = tq (G d t)) (d : ℕ) (f : RF) :
    q_rw g (nq d) (fq f) = fq (rwR G d f) := by
  induction f generalizing d with
  | atom p r x y => rw [e_rw]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, r_at, h]; rfl
  | const p => rw [e_rw]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, r_cn]; rfl
  | bin p x y hx hy => rw [e_rw]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, r_bi, hx, hy]; rfl
  | binder p x hx => rw [e_rw]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, r_qu, hx]; rfl

def shiftG (_ : ℕ) : RT → RT | .bound n => .bound n | .free n => .free (n+1)
theorem t_shift (f : RF) : q_shift (fq f) = fq (rwR shiftG 0 f) := by
  rw [e_shift]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons]
  refine t_rw _ _ (fun d t => ?_) 0 f
  rw [e_shiftg]
  cases t <;> simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, r_bd, r_fr, t_fr] <;> rfl
def freeG (d : ℕ) : RT → RT
  | .bound n => if n = d then .free 0 else .bound n
  | .free n => .free (n+1)
theorem ite_q {α : Type} (p : Prop) [Decidable p] (e : α → Q) (a b : α) :
    bq (decide p) (e a) (e b) = e (if p then a else b) := by
  by_cases h : p <;> simp only [h, decide_true, decide_false, r_true, r_false, if_true, if_false]
theorem t_free (f : RF) : q_free (fq f) = fq (rwR freeG 0 f) := by
  rw [e_free]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons]
  refine t_rw _ _ (fun d t => ?_) 0 f
  cases t <;> simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, r_bd, r_fr, t_fr, t_eqn, ite_q] <;> rfl
def subG (u : RT) (d : ℕ) : RT → RT
  | .bound n => if n = d then u else .bound n
  | .free n => .free n
theorem t_sub (u : RT) (f : RF) : q_sub (tq u) (fq f) = fq (rwR (subG u) 0 f) := by
  rw [e_sub]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons]
  refine t_rw _ _ (fun d t => ?_) 0 f
  cases t <;> simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, r_bd, r_fr, t_fr, t_eqn, ite_q] <;> rfl
def liftG (d : ℕ) : RT → RT
  | .bound n => if n < d + 1 then .bound n else .bound (n+1)
  | .free n => .free n
theorem t_lift (f : RF) : q_lift (fq f) = fq (rwR liftG 0 f) := by
  rw [e_lift]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons]
  refine t_rw _ _ (fun d t => ?_) 0 f
  cases t <;> simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, r_bd, r_fr, t_bd, t_lt, ite_q] <;> rfl
def renG (a : List ℕ) (d : ℕ) : RT → RT
  | .bound n => if n < d then .bound n else .bound (d + a.getD (n-d) 0)
  | .free n => .free n
theorem getD_nq (a : List ℕ) (n : ℕ) : (a.map nq).getD n (nq 0) = nq (a.getD n 0) := by
  simp [List.getD_eq_getElem?_getD]
theorem t_ren (a : List ℕ) (f : RF) :
    q_ren (lq (a.map nq)) (fq f) = fq (rwR (renG a) 0 f) := by
  rw [e_ren]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons]
  refine t_rw _ _ (fun d t => ?_) 0 f
  cases t <;> simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, r_bd, r_fr, t_bd, t_lt, t_sbn, t_nth, getD_nq, t_add, ite_q] <;> rfl
def scT (d : ℕ) : RT → Bool | .bound n => decide (n < d) | .free _ => true
def wfR (d : ℕ) : RF → Bool
  | .atom _ _ x y => scT d x && scT d y
  | .const _ => true
  | .bin _ x y => wfR d x && wfR d y
  | .binder _ x => wfR (d+1) x
theorem t_wfg (d : ℕ) (t : RT) : q_wfg (nq d) (tq t) = bq (scT d t) := by
  rw [e_wfg]; cases t <;> simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, r_bd, r_fr, t_lt] <;> rfl
theorem t_wf (d : ℕ) (f : RF) : q_wf (nq d) (fq f) = bq (wfR d f) := by
  induction f generalizing d with
  | atom p r x y => rw [e_wf]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, r_at, t_wfg, t_and]; rfl
  | const p => rw [e_wf]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, r_cn]; rfl
  | bin p x y hx hy => rw [e_wf]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, r_bi, hx, hy, t_and]; rfl
  | binder p x hx => rw [e_wf]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, r_qu, hx, wfR]
def supT : RT → ℕ | .bound _ => 0 | .free n => n+1
def supR : RF → ℕ
  | .atom _ _ x y => max (supT x) (supT y)
  | .const _ => 0
  | .bin _ x y => max (supR x) (supR y)
  | .binder _ x => supR x
theorem t_sup (f : RF) : q_sup (fq f) = nq (supR f) := by
  induction f with
  | atom p r x y =>
    rw [e_sup]; cases x <;> cases y <;> simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, r_at, r_bd, r_fr, t_max] <;> rfl
  | const p => rw [e_sup]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, r_cn]; rfl
  | bin p x y hx hy => rw [e_sup]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, r_bi, hx, hy, t_max]; rfl
  | binder p x hx => rw [e_sup]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, r_qu, hx]; rfl
def falN : ℕ → RF → RF | 0, f => f | n+1, f => .binder true (falN n f)
theorem t_fal (f : RF) : q_fal (fq f) = fq (.binder true f) := by rw [e_fal]; rfl
theorem t_fex (f : RF) : q_fex (fq f) = fq (.binder false f) := by rw [e_fex]; rfl
theorem t_fand (f g : RF) : q_fand (fq f) (fq g) = fq (.bin true f g) := by rw [e_fand]; rfl
theorem t_for (f g : RF) : q_for (fq f) (fq g) = fq (.bin false f g) := by rw [e_for]; rfl
theorem t_top : q_top = fq (.const true) := by rw [e_top]; rfl
theorem t_itr (n : ℕ) (f : RF) : q_itr (nq n) q_fal (fq f) = fq (falN n f) := by
  induction n with
  | zero => rw [e_itr]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons]; rfl
  | succ n ih => rw [e_itr]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, ih, t_fal]; rfl
def uclG (d : ℕ) : RT → RT | .bound n => .bound n | .free n => .bound (d+n)
def uclR (f : RF) : RF := falN (supR f) (rwR uclG 0 f)
theorem t_ucl (f : RF) : q_ucl (fq f) = fq (uclR f) := by
  rw [e_ucl]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_sup]
  rw [t_rw _ uclG ?_ 0 f, t_itr]
  · rfl
  · intro d t
    cases t <;> simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, r_bd, r_fr, t_bd, t_add] <;> rfl

end PartB

section PartC

/-! Formula builders, the axioms and the proof checker. -/
--PREV: t_v0 t_v1 t_v2 t_v3 t_v4 t_v5 t_v6 t_v7 t_add t_l1 t_l2 t_l3 t_neg t_fal t_fex t_fand t_for t_top t_ucl t_E t_M t_at t_ren1 t_ren2 t_ren3 t_lift t_exu0
def R.neg := RF.neg
def R.fal (f : RF) : RF := .binder true f
def R.fex (f : RF) : RF := .binder false f
def R.fand (f g : RF) : RF := .bin true f g
def R.for_ (f g : RF) : RF := .bin false f g
def R.top : RF := .const true
def R.ucl := uclR
def R.lift (f : RF) : RF := rwR liftG 0 f
def R.ren (a : List ℕ) (f : RF) : RF := rwR (renG a) 0 f
def R.l1 {α : Type} (a : α) := [a]
def R.l2 {α : Type} (a b : α) := [a, b]
def R.l3 {α : Type} (a b c : α) := [a, b, c]
def R.v1 := 1
def R.at_ (r : Bool) (i j : ℕ) : RF := .atom true r (.bound i) (.bound j)
def R.E (i j : ℕ) : RF := R.at_ true i j
def R.M (i j : ℕ) : RF := R.at_ false i j
theorem t_at (r : Bool) (i j : ℕ) : q_at (bq r) (nq i) (nq j) = fq (R.at_ r i j) := by
  rw [e_at]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_bd]; rfl
theorem t_E (i j : ℕ) : q_E (nq i) (nq j) = fq (R.E i j) := by
  rw [e_E]; exact t_at true i j
theorem t_M (i j : ℕ) : q_M (nq i) (nq j) = fq (R.M i j) := by
  rw [e_M]; exact t_at false i j
theorem t_ren1 (a : ℕ) (f : RF) : q_ren (lq [nq a]) (fq f) = fq (R.ren [a] f) := t_ren [a] f
theorem t_ren2 (a b : ℕ) (f : RF) : q_ren (lq [nq a, nq b]) (fq f) = fq (R.ren [a, b] f) :=
  t_ren [a, b] f
theorem t_ren3 (a b c : ℕ) (f : RF) :
    q_ren (lq [nq a, nq b, nq c]) (fq f) = fq (R.ren [a, b, c] f) := t_ren [a, b, c] f
theorem t_exu0 : True := trivial
def R.imp (x : RF) (y : RF) : RF := open R in for_ (neg x) y
theorem t_imp (x : RF) (y : RF) : q_imp (fq x) (fq y) = fq (R.imp x y) := by
  rw [e_imp]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_exu0]; rfl
def R.iff (x : RF) (y : RF) : RF := open R in fand (imp x y) (imp y x)
theorem t_iff (x : RF) (y : RF) : q_iff (fq x) (fq y) = fq (R.iff x y) := by
  rw [e_iff]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_exu0, t_imp]; rfl
def R.nM (i : ℕ) (j : ℕ) : RF := open R in neg (M i j)
theorem t_nM (i : ℕ) (j : ℕ) : q_nM (nq i) (nq j) = fq (R.nM i j) := by
  rw [e_nM]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_exu0, t_imp, t_iff]; rfl
def R.ball (t : ℕ) (f : RF) : RF := open R in fal (imp (M 0 (Nat.succ t)) f)
theorem t_ball (t : ℕ) (f : RF) : q_ball (nq t) (fq f) = fq (R.ball t f) := by
  rw [e_ball]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_exu0, t_imp, t_iff, t_nM]; rfl
def R.bex (t : ℕ) (f : RF) : RF := open R in fex (fand (M 0 (Nat.succ t)) f)
theorem t_bex (t : ℕ) (f : RF) : q_bex (nq t) (fq f) = fq (R.bex t f) := by
  rw [e_bex]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_exu0, t_imp, t_iff, t_nM, t_ball]; rfl
def R.exu (f : RF) : RF := open R in fex (fand f (fal (imp (lift f) (E 0 1))))
theorem t_exu (f : RF) : q_exu (fq f) = fq (R.exu f) := by
  rw [e_exu]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_exu0, t_imp, t_iff, t_nM, t_ball, t_bex]; rfl
def R.emp : RF := open R in fal (nM 0 1)
theorem t_emp : q_emp = fq (R.emp) := by
  rw [e_emp]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_exu0, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu]; rfl
def R.ne : RF := open R in fex (M 0 1)
theorem t_ne : q_ne = fq (R.ne) := by
  rw [e_ne]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_exu0, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp]; rfl
def R.subs : RF := open R in ball 0 (M 0 2)
theorem t_subs : q_subs = fq (R.subs) := by
  rw [e_subs]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_exu0, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne]; rfl
def R.suc : RF := open R in fal (iff (M 0 1) (for_ (E 0 2) (M 0 2)))
theorem t_suc : q_suc = fq (R.suc) := by
  rw [e_suc]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_exu0, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs]; rfl
def R.Aref : RF := open R in fal (E 0 0)
theorem t_Aref : q_Aref = fq (R.Aref) := by
  rw [e_Aref]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_exu0, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc]; rfl
def R.Asym : RF := open R in fal (fal (imp (E 1 0) (E 0 1)))
theorem t_Asym : q_Asym = fq (R.Asym) := by
  rw [e_Asym]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_exu0, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_Aref]; rfl
def R.Atra : RF := open R in fal (fal (fal (imp (E 2 1) (imp (E 1 0) (E 2 0)))))
theorem t_Atra : q_Atra = fq (R.Atra) := by
  rw [e_Atra]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_exu0, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_Aref, t_Asym]; rfl
def R.Arel (r : Bool) : RF := open R in fal (fal (fal (fal (imp (fand (E 0 2) (fand (E 1 3) top)) (imp (at_ r 0 1) (at_ r 2 3))))))
theorem t_Arel (r : Bool) : q_Arel (bq r) = fq (R.Arel r) := by
  rw [e_Arel]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_exu0, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_Aref, t_Asym, t_Atra]; rfl
def R.Aemp : RF := open R in fex (fal (nM 0 1))
theorem t_Aemp : q_Aemp = fq (R.Aemp) := by
  rw [e_Aemp]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_exu0, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_Aref, t_Asym, t_Atra, t_Arel]; rfl
def R.Aext : RF := open R in fal (fal (iff (E 1 0) (fal (iff (M 0 2) (M 0 1)))))
theorem t_Aext : q_Aext = fq (R.Aext) := by
  rw [e_Aext]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_exu0, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_Aref, t_Asym, t_Atra, t_Arel, t_Aemp]; rfl
def R.Apai : RF := open R in fal (fal (fex (fal (iff (M 0 1) (for_ (E 0 3) (E 0 2))))))
theorem t_Apai : q_Apai = fq (R.Apai) := by
  rw [e_Apai]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_exu0, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_Aref, t_Asym, t_Atra, t_Arel, t_Aemp, t_Aext]; rfl
def R.Auni : RF := open R in fal (fex (fal (iff (M 0 1) (bex 2 (M 1 0)))))
theorem t_Auni : q_Auni = fq (R.Auni) := by
  rw [e_Auni]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_exu0, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_Aref, t_Asym, t_Atra, t_Arel, t_Aemp, t_Aext, t_Apai]; rfl
def R.Apow : RF := open R in fal (fex (fal (iff (M 0 1) (ren (l2 0 2) subs))))
theorem t_Apow : q_Apow = fq (R.Apow) := by
  rw [e_Apow]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_exu0, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_Aref, t_Asym, t_Atra, t_Arel, t_Aemp, t_Aext, t_Apai, t_Auni]; rfl
def R.Ainf : RF := open R in fex (fand (fal (imp (ren (l1 0) emp) (M 0 1))) (ball 0 (fal (imp (ren (l2 0 1) suc) (M 0 2)))))
theorem t_Ainf : q_Ainf = fq (R.Ainf) := by
  rw [e_Ainf]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_exu0, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_Aref, t_Asym, t_Atra, t_Arel, t_Aemp, t_Aext, t_Apai, t_Auni, t_Apow]; rfl
def R.Afou : RF := open R in fal (imp (ren (l1 0) ne) (bex 0 (ball 1 (nM 0 1))))
theorem t_Afou : q_Afou = fq (R.Afou) := by
  rw [e_Afou]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_exu0, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_Aref, t_Asym, t_Atra, t_Arel, t_Aemp, t_Aext, t_Apai, t_Auni, t_Apow, t_Ainf]; rfl
def R.Asep (f : RF) : RF := open R in ucl (fal (fex (fal (iff (M 0 1) (fand (M 0 2) (ren (l1 0) f))))))
theorem t_Asep (f : RF) : q_Asep (fq f) = fq (R.Asep f) := by
  rw [e_Asep]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_exu0, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_Aref, t_Asym, t_Atra, t_Arel, t_Aemp, t_Aext, t_Apai, t_Auni, t_Apow, t_Ainf, t_Afou]; rfl
def R.Arep (f : RF) : RF := open R in ucl (imp (fal (exu (ren (l2 1 0) f))) (fal (fex (fal (iff (M 0 1) (bex 2 (ren (l2 0 1) f)))))))
theorem t_Arep (f : RF) : q_Arep (fq f) = fq (R.Arep f) := by
  rw [e_Arep]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_exu0, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_Aref, t_Asym, t_Atra, t_Arel, t_Aemp, t_Aext, t_Apai, t_Auni, t_Apow, t_Ainf, t_Afou, t_Asep]; rfl
def R.Acho : RF := open R in fal (imp (fand (ball 0 (ren (l1 0) ne)) (ball 0 (ball 1 (imp (fex (fand (M 0 2) (M 0 1))) (E 1 0))))) (fex (ball 1 (exu (fand (M 0 2) (M 0 1))))))
theorem t_Acho : q_Acho = fq (R.Acho) := by
  rw [e_Acho]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_exu0, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_Aref, t_Asym, t_Atra, t_Arel, t_Aemp, t_Aext, t_Apai, t_Auni, t_Apow, t_Ainf, t_Afou, t_Asep, t_Arep]; rfl
def axR : List RF := [R.Aref, R.Asym, R.Atra, R.Arel true, R.Arel false, R.Aemp, R.Aext, R.Apai,
  R.Auni, R.Apow, R.Ainf, R.Afou, R.Acho]
theorem t_axs : q_axs = lq (axR.map fq) := by
  rw [e_axs]
  have h1 := t_Arel true
  have h2 := t_Arel false
  simp only [bq] at h1 h2
  simp only [h1, h2, r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_exu0, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_Aref, t_Asym, t_Atra, t_Arel, t_Aemp, t_Aext, t_Apai, t_Auni, t_Apow, t_Ainf, t_Afou, t_Asep, t_Arep, t_Acho, axR, List.map_cons, List.map_nil]

def tmR (n : ℕ) : List RT := (down n).flatMap fun i => [.bound i, .free i]
theorem t_tms (n : ℕ) : q_tms (nq n) = lq ((tmR n).map tq) := by
  rw [e_tms]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_upto]
  rw [t_bind _ nq (fun i => [tq (.bound i), tq (.free i)])]
  · simp [tmR, List.map_flatMap]
  · intro x _; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_bd, t_fr, t_l2]
theorem t_bools : q_bools = lq ([true, false].map bq) := by
  rw [e_bools, t_l2]; rfl
def poolR : ℕ → List RF
  | 0 => []
  | p+1 => ([true, false].map RF.const) ++
      (([true, false].flatMap fun q => [true, false].flatMap fun r =>
        (tmR (p+1)).flatMap fun i => (tmR (p+1)).map fun j => .atom q r i j) ++
      (([true, false].flatMap fun q => (poolR p).flatMap fun x => (poolR p).map fun y => .bin q x y) ++
      ([true, false].flatMap fun q => (poolR p).map fun x => .binder q x)))
theorem t_fms (n : ℕ) : q_fms (nq n) = lq ((poolR n).map fq) := by
  induction n with
  | zero => rw [e_fms]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons]; rfl
  | succ n ih =>
    rw [e_fms]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_bools, t_map]
    rw [t_bind _ bq (fun q => ([true, false].flatMap fun r =>
        (tmR (n+1)).flatMap fun i => (tmR (n+1)).map fun j => fq (.atom q r i j)))]
    rw [t_bind _ bq (fun q => (poolR n).flatMap fun x => (poolR n).map fun y => fq (.bin q x y))]
    rw [t_bind _ bq (fun q => (poolR n).map fun x => fq (.binder q x))]
    · simp only [t_app]
      simp only [poolR, List.map_append, List.map_flatMap, List.map_map]
      rfl
    · intro q _; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, ih, t_map]; rfl
    · intro q _; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, ih]
      refine t_bind _ fq _ _ (fun x _ => ?_)
      simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_map]; rfl
    · intro q _; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons]
      refine t_bind _ bq _ _ (fun r _ => ?_)
      simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_tms]
      refine t_bind _ tq _ _ (fun x _ => ?_)
      simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_map]; rfl

/-- The checker: `P` decides the smaller fuel. -/
def formR (P : List RF → Bool) (n : ℕ) (G : List RF) (f : RF) : Bool :=
  match f with
  | .atom _ _ _ _ => G.any fun g => decide (f.neg = g)
  | .const b => b
  | .bin b x y => if b then P (x :: G) && P (y :: G) else P (x :: y :: G)
  | .binder b x => if b then P (rwR freeG 0 x :: G.map (rwR shiftG 0))
      else (down n).any fun i => P (rwR (subG (.free i)) 0 x :: G)
def candR (P : List RF → Bool) (G : List RF) (f : RF) : Bool :=
  (wfR 0 f && (P (f :: G) && P (f.neg :: G))) ||
    ((wfR 1 f && P ((R.Asep f).neg :: G)) || (wfR 2 f && P ((R.Arep f).neg :: G)))
def pvR : ℕ → List RF → Bool
  | 0, _ => false
  | p+1, G => G.any (formR (pvR p) (p+1) G) ||
      (axR.any (fun a => pvR p (a.neg :: G)) || (poolR (p+1)).any (candR (pvR p) G))

theorem t_form (p n : ℕ) (P : List RF → Bool)
    (hP : ∀ G, q_pv (nq p) (lq (G.map fq)) = bq (P G)) (G : List RF) (f : RF) :
    q_pvForm (nq p) (nq n) (lq (G.map fq)) (fq f) = bq (formR P n G f) := by
  have hP' : ∀ x G, q_pv (nq p) (lq (fq x :: G.map fq)) = bq (P (x :: G)) := fun x G => hP (x :: G)
  have hP2 : ∀ x y G, q_pv (nq p) (lq (fq x :: fq y :: G.map fq)) = bq (P (x :: y :: G)) :=
    fun x y G => hP (x :: y :: G)
  rw [e_pvForm]
  cases f with
  | atom q r i j =>
    simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, r_at, t_neg]
    exact t_any _ fq _ _ (fun x _ => t_feq _ _)
  | const b => simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, r_cn]; rfl
  | bin b x y =>
    simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, r_bi, hP', hP2, t_and]
    cases b <;> simp only [r_true, r_false] <;> rfl
  | binder b x =>
    simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, r_qu, t_free, t_map, t_shift, t_upto]
    cases b
    · simp only [r_false]
      refine (t_any _ (fun x => q_fvv (nq x)) (fun i => P (rwR (subG (.free i)) 0 x :: G)) _
        (fun i _ => ?_))
      simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_fr, t_sub, hP']
    · simp only [r_true]
      have := hP' (rwR freeG 0 x) (G.map (rwR shiftG 0))
      simp only [List.map_map] at this
      exact this
theorem t_cand (p : ℕ) (P : List RF → Bool)
    (hP : ∀ G, q_pv (nq p) (lq (G.map fq)) = bq (P G)) (G : List RF) (f : RF) :
    q_pvCandidate (nq p) (lq (G.map fq)) (fq f) = bq (candR P G f) := by
  have hP' : ∀ x G, q_pv (nq p) (lq (fq x :: G.map fq)) = bq (P (x :: G)) := fun x G => hP (x :: G)
  rw [e_pvCandidate]
  simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_v1, t_v2, t_wf, t_neg, t_Asep, t_Arep, hP', t_and, t_or]; rfl
theorem t_pv (n : ℕ) (G : List RF) : q_pv (nq n) (lq (G.map fq)) = bq (pvR n G) := by
  induction n generalizing G with
  | zero => rw [e_pv]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons]; rfl
  | succ n ih =>
    have hP' : ∀ x G, q_pv (nq n) (lq (fq x :: G.map fq)) = bq (pvR n (x :: G)) :=
      fun x G => ih (x :: G)
    rw [e_pv]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_axs, t_fms]
    rw [t_any _ fq (formR (pvR n) (n+1) G) _ (fun x _ => t_form n (n+1) _ ih G x),
      t_any _ fq (candR (pvR n) G) _ (fun x _ => t_cand n _ ih G x),
      t_any _ fq (fun a => pvR n (a.neg :: G)) _ (fun x _ => ?_)]
    · simp only [t_or]; rfl
    · simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_neg, hP']

end PartC

section PartS
open Turing BusyBeaver Constant14

/-! Tables of machines, the simulator and the stage routine. -/

abbrev Output := ℕ × ℕ × ℕ
abbrev Row := Output × Output

def outputs (N b : ℕ) : List Output :=
  (N, b, 1) :: (down (N+1)).flatMap fun q =>
    [0, 1].flatMap fun w => [(q,w,0), (q,w,2)]

def rows (N : ℕ) : List Row :=
  (outputs N 0).flatMap fun a => (outputs N 1).map fun b => (a,b)

def tables (N : ℕ) : ℕ → List (List Row)
  | 0 => [[]]
  | k + 1 => (tables N k).flatMap fun t => (rows N).map fun r => r :: t

theorem mem_outputs {N b : ℕ} {q w d : ℕ} :
    (q,w,d) ∈ outputs N b ↔
      (q = N ∧ w = b ∧ d = 1) ∨ (q ≤ N ∧ w < 2 ∧ (d = 0 ∨ d = 2)) := by
  simp only [outputs, List.mem_cons, List.mem_flatMap, mem_down, List.not_mem_nil,
    or_false, Prod.mk.injEq]
  constructor
  · rintro (h | ⟨q', hq, w', hw, h⟩)
    · exact Or.inl h
    · rcases h with h | h
      · obtain ⟨rfl, rfl, rfl⟩ := h
        exact Or.inr ⟨by omega, by omega, Or.inl rfl⟩
      · obtain ⟨rfl, rfl, rfl⟩ := h
        exact Or.inr ⟨by omega, by omega, Or.inr rfl⟩
  · rintro (h | ⟨hq, hw, hd⟩)
    · exact Or.inl h
    · refine Or.inr ⟨q, by omega, w, by omega, ?_⟩
      rcases hd with rfl | rfl
      · exact Or.inl ⟨rfl,rfl,rfl⟩
      · exact Or.inr ⟨rfl,rfl,rfl⟩

theorem mem_rows {N : ℕ} {a b : Output} :
    (a,b) ∈ rows N ↔ a ∈ outputs N 0 ∧ b ∈ outputs N 1 := by
  simp only [rows, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨x, hx, y, hy, e⟩
    cases e
    exact ⟨hx,hy⟩
  · rintro ⟨ha,hb⟩
    exact ⟨a,ha,b,hb,rfl⟩

theorem mem_tables {N k : ℕ} {l : List Row} :
    l ∈ tables N k ↔ l.length = k ∧ ∀ r ∈ l, r ∈ rows N := by
  induction k generalizing l with
  | zero => cases l <;> simp [tables]
  | succ k ih =>
    cases l with
    | nil => simp [tables]
    | cons r t =>
      simp [tables, ih, List.mem_flatMap, List.mem_map, and_left_comm, and_assoc]

def encode {N : ℕ} [NeZero N] (M : Machine (Fin 2) (Fin N)) : List Row :=
  List.ofFn fun q : Fin N => (transitionCode M q 0, transitionCode M q 1)

theorem stateCode_le {N : ℕ} (q : Option (Fin N)) : stateCode q ≤ N := by
  cases q with
  | none => exact le_rfl
  | some q => exact q.isLt.le

theorem encode_complete {N : ℕ} [NeZero N] (M : Machine (Fin 2) (Fin N)) :
    encode M ∈ tables N N := by
  rw [mem_tables]
  refine ⟨List.length_ofFn, ?_⟩
  intro r hr
  obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hr
  have h b : transitionCode M q b ∈ outputs N b.val := by
    rcases eq : M q b with _ | ⟨q', w, d⟩
    · rw [transitionCode, eq, mem_outputs]
      exact Or.inl ⟨rfl, rfl, rfl⟩
    · rw [transitionCode, eq, mem_outputs]
      refine Or.inr ⟨stateCode_le q', w.isLt, ?_⟩
      cases d
      · exact Or.inl rfl
      · exact Or.inr rfl
  exact mem_rows.mpr ⟨h 0, h 1⟩

def decodeOutput (N : ℕ) (o : Output) : Option (Option (Fin N) × Stmt (Fin 2)) :=
  if o.2.2 = 1 then none else
    some (if h : o.1 < N then some ⟨o.1,h⟩ else none,
      .write (Fin.ofNat 2 o.2.1) (if o.2.2 = 0 then .left else .right))

def decode {N : ℕ} [NeZero N] (l : List Row) (hlen : l.length = N) :
    Machine (Fin 2) (Fin N) :=
  fun q b =>
    let row := l[q.val]'(hlen ▸ q.isLt)
    decodeOutput N (if b.val = 0 then row.1 else row.2)

theorem decodeOutput_roundtrip {N : ℕ} [NeZero N] {b : Fin 2} {o : Output}
    (h : o ∈ outputs N b.val) :
    transitionCode (fun (_ : Fin N) (_ : Fin 2) => decodeOutput N o) 0 b = o := by
  rcases o with ⟨q,w,d⟩
  rw [mem_outputs] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨hq,hw,hd⟩
  · simp [transitionCode, decodeOutput, directionCode]
  · rcases hd with rfl | rfl
    · by_cases hh : q < N
      · simp [transitionCode, decodeOutput, hh, stateCode, directionCode, Nat.mod_eq_of_lt hw]
      · have e : q = N := by omega
        simp [transitionCode, decodeOutput, stateCode, directionCode, Nat.mod_eq_of_lt hw, e]
    · by_cases hh : q < N
      · simp [transitionCode, decodeOutput, hh, stateCode, directionCode, Nat.mod_eq_of_lt hw]
      · have e : q = N := by omega
        simp [transitionCode, decodeOutput, stateCode, directionCode, Nat.mod_eq_of_lt hw, e]

theorem decode_complete {N : ℕ} [NeZero N] {l : List Row} (h : l ∈ tables N N) :
    ∃ M : Machine (Fin 2) (Fin N), encode M = l := by
  obtain ⟨hlen, hrows⟩ := mem_tables.mp h
  refine ⟨decode l hlen, ?_⟩
  apply List.ext_getElem
  · simp [encode, hlen]
  · intro i hi hj
    have hr : l[i] ∈ rows N := hrows _ (List.getElem_mem hj)
    obtain ⟨h₀,h₁⟩ := mem_rows.mp hr
    simp only [encode, List.getElem_ofFn]
    apply Prod.ext
    · change transitionCode (fun _ _ => decodeOutput N l[i].1) 0 0 = l[i].1
      exact decodeOutput_roundtrip h₀
    · change transitionCode (fun _ _ => decodeOutput N l[i].2) 0 1 = l[i].2
      exact decodeOutput_roundtrip h₁

/-- Boolean fuel evaluator from an arbitrary decoded configuration. -/
def scanBuffer {N : ℕ} [NeZero N] (M : Machine (Fin 2) (Fin N)) :
    ℕ → Cfg (Fin 2) (Fin N) → Bool
  | 0, c => (M.step c).isNone
  | fuel + 1, c => match M.step c with
    | none => true
    | some c' => scanBuffer M fuel c'

theorem scanBuffer_spec {N : ℕ} [NeZero N] (M : Machine (Fin 2) (Fin N))
    (n : ℕ) (c : Cfg (Fin 2) (Fin N)) :
    scanBuffer M n c = true ↔ M.HaltsAfter c n := by
  induction n generalizing c with
  | zero =>
    rw [Machine.haltsAfter_zero_iff]
    exact Option.isNone_iff_eq_none
  | succ n ih =>
    unfold Machine.HaltsAfter
    rw [Machine.multiStep, Function.iterate_succ_apply]
    change _ ↔ (Option.bind · M.step)^[n+1] (M.step c) = none
    rcases h : M.step c with _ | c'
    · simp only [scanBuffer, h, true_iff]
      exact Function.iterate_fixed (show Option.bind none M.step = none from rfl) _
    · simp only [scanBuffer, h]
      exact ih c'

def moveLists (d : Dir) (b : Fin 2) (l r : List (Fin 2)) :
    List (Fin 2) × Fin 2 × List (Fin 2) :=
  match d with
  | .left => (l.tail, l.headD 0, b :: r)
  | .right => (b :: l, r.headD 0, r.tail)

def tapeFrom (l : List (Fin 2)) (b : Fin 2) (r : List (Fin 2)) : Tape (Fin 2) :=
  ⟨b, ListBlank.mk l, ListBlank.mk r⟩

theorem move_tapeFrom (d : Dir) (b c : Fin 2) (l r : List (Fin 2)) :
    let (l', c', r') := moveLists d b l r
    ((tapeFrom l c r).write b).move d = tapeFrom l' c' r' := by
  cases d <;> cases l <;> cases r <;> rfl


theorem encode_injective {N : ℕ} [NeZero N] {M M' : Machine (Fin 2) (Fin N)}
    (h : encode M = encode M') : M = M' := by
  have h' := List.ofFn_injective h
  have hs : ∀ a b : Option (Fin N), stateCode a = stateCode b → a = b := by
    intro a b hab
    rcases a with _ | a <;> rcases b with _ | b <;> simp only [stateCode] at hab
    · rfl
    · omega
    · omega
    · rw [Fin.ext hab]
  have hc : ∀ q b, transitionCode M q b = transitionCode M' q b := by
    intro q b
    have := congrFun h' q
    fin_cases b
    · exact congrArg Prod.fst this
    · exact congrArg Prod.snd this
  funext q b
  have := hc q b
  unfold transitionCode at this
  rcases h1 : M q b with _ | ⟨a, ⟨s, d⟩⟩ <;> rcases h2 : M' q b with _ | ⟨a', ⟨s', d'⟩⟩ <;>
    rw [h1, h2] at this
  · simp only [Prod.mk.injEq] at this; cases d' <;> simp [directionCode] at this
  · simp only [Prod.mk.injEq] at this; cases d <;> simp [directionCode] at this
  · simp only [Prod.mk.injEq] at this
    obtain ⟨e1, e2, e3⟩ := this
    have := hs _ _ e1
    have e2' := Fin.ext e2
    subst this
    subst e2'
    cases d <;> cases d' <;> simp [directionCode] at e3 <;> rfl

def oq (o : Output) : Q := q_P3 (nq o.1) (nq o.2.1) (nq o.2.2)
def rq (r : Row) : Q := q_P (oq r.1) (oq r.2)
def tabq (t : List Row) : Q := lq (t.map rq)

theorem r_oq (o : Output) (f : Q) : oq o f = f (nq o.1) (nq o.2.1) (nq o.2.2) := r_P3 _ _ _ _
theorem r_rq (r : Row) (f : Q) : rq r f = f (oq r.1) (oq r.2) := r_P _ _ _

theorem t_outs {N : ℕ} (hN : q_N = nq N) (s : ℕ) : q_outs (nq s) = lq ((outputs N s).map oq) := by
  rw [e_outs]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, hN, t_v1, t_v2, t_upto, t_l2]
  rw [t_bind _ nq (fun q => ([0, 1].flatMap fun w => [(q,w,0), (q,w,2)]).map oq)]
  · simp only [t_cons, outputs, List.map_cons, List.map_flatMap]; rfl
  · intro q _; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons]
    refine (t_bind _ nq (fun w => [(q,w,0), (q,w,2)].map oq) [0,1] (fun w _ => ?_)).trans ?_
    · simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_l2]; rfl
    · simp only [List.map_flatMap]
theorem t_rows {N : ℕ} (hN : q_N = nq N) : q_rows = lq ((rows N).map rq) := by
  rw [e_rows]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_v1, t_outs hN]
  rw [t_bind _ oq (fun a => ((outputs N 1).map fun b => (a,b)).map rq)]
  · simp only [rows, List.map_flatMap]
  · intro a _; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_map, List.map_map]; rfl
theorem t_seqs {N : ℕ} (hN : q_N = nq N) (n : ℕ) :
    q_seqs (nq n) = lq ((tables N n).map tabq) := by
  induction n with
  | zero => rw [e_seqs]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_l1]; rfl
  | succ n ih =>
    rw [e_seqs]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, ih, t_rows hN]
    rw [t_bind _ tabq (fun t => ((rows N).map fun r => r :: t).map tabq)]
    · simp only [tables, List.map_flatMap]
    · intro t _; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_map, List.map_map, tabq]
      congr 1

def bl (a : List (Fin 2)) : Q := lq (a.map fun b => nq b.val)
theorem t_hd (a : List (Fin 2)) : q_hd (bl a) = nq (a.headD 0).val := by
  rw [e_hd]; cases a <;> simp only [bl, List.map_cons, List.map_nil, r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons] <;> rfl
theorem t_tl (a : List (Fin 2)) : q_tl (bl a) = bl a.tail := by
  rw [e_tl]; cases a <;> simp only [bl, List.map_cons, List.map_nil, r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons] <;> rfl
theorem t_bl (b : Fin 2) (a : List (Fin 2)) : q_Co (nq b.val) (bl a) = bl (b :: a) := rfl

theorem t_sim {N : ℕ} [NeZero N] (hN : q_N = nq N) (M : Machine (Fin 2) (Fin N)) (n : ℕ)
    (q : Option (Fin N)) (a : List (Fin 2)) (c : Fin 2) (r : List (Fin 2)) :
    q_sim (nq n) (tabq (encode M)) (nq (stateCode q)) (bl a) (nq c.val) (bl r) =
      bq (scanBuffer M n ⟨q, tapeFrom a c r⟩) := by
  have hnth : ∀ (q : Fin N) (d : Q), q_nth (tabq (encode M)) (nq q.val) d =
      rq (transitionCode M q 0, transitionCode M q 1) := by
    intro q d
    rw [tabq, t_nth, List.getD_eq_getElem _ _ (by simp [encode])]
    simp [encode]
  have hsel : ∀ (c : Fin 2) (o : Fin 2 → Output), nq c.val (oq (o 0)) (q_K (oq (o 1))) = oq (o c) := by
    intro c o
    match c with
    | 0 => exact r_0 _ _
    | 1 => exact (r_succ 0 _ _).trans (r_K _ _)
  induction n generalizing q a c r with
  | zero =>
    rw [e_sim]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_lt, hN]
    rcases q with _ | q
    · simp only [stateCode, lt_irrefl, decide_false, r_false]
      simp [scanBuffer, Machine.step, bq]
    · simp only [stateCode, q.isLt, decide_true, r_true, hnth, r_rq, r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons,
        hsel c (transitionCode M q), r_oq, t_eqn, t_v1]
      rcases ht : M q c with _ | ⟨q', ⟨b, d⟩⟩
      · simp [transitionCode, ht, directionCode, scanBuffer, Machine.step, tapeFrom, r_true, bq, r_K]
      · cases d <;> simp [transitionCode, ht, directionCode, scanBuffer, Machine.step, tapeFrom, r_false, bq, r_F]
  | succ n ih =>
    rw [e_sim]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_lt, hN]
    rcases q with _ | q
    · simp only [stateCode, lt_irrefl, decide_false, r_false]
      simp [scanBuffer, Machine.step, bq]
    · simp only [stateCode, q.isLt, decide_true, r_true, hnth, r_rq, r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons,
        hsel c (transitionCode M q), r_oq, t_eqn, t_v1]
      rcases ht : M q c with _ | ⟨q', ⟨b, d⟩⟩
      · simp [transitionCode, ht, directionCode, scanBuffer, Machine.step, tapeFrom, r_true, bq, r_K]
      · have hc := move_tapeFrom d b c a r
        rcases hs : moveLists d b a r with ⟨l',c',r'⟩
        rw [hs] at hc
        have hh : Machine.step M ⟨some q, tapeFrom a c r⟩ = some ⟨q', tapeFrom l' c' r'⟩ := by
          change (M q c).map _ = _
          rw [ht]
          exact congrArg (fun t => some (Cfg.mk q' t)) hc
        rw [scanBuffer, hh, ← ih]
        cases d
        · cases hs
          simp only [transitionCode, ht, directionCode, r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_hd, t_tl, t_bl, Nat.zero_ne_one,
            decide_false]
        · cases hs
          simp only [transitionCode, ht, directionCode, r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_hd, t_tl, t_bl, Nat.reduceEqDiff,
            decide_false]

/-- Stage `s` accepts if each machine has stopped or its sentence has a derivation. -/
def Ready {N : ℕ} [NeZero N] (H : Machine (Fin 2) (Fin N) → RF) (s : ℕ) : Prop :=
  ∀ M : Machine (Fin 2) (Fin N), M.HaltsAfter (Machine.init []) s ∨ ∃ r ≤ s, pvR r [(H M).neg] = true

open Classical in
theorem t_stage {N : ℕ} [NeZero N] (hN : q_N = nq N) (H : Machine (Fin 2) (Fin N) → RF)
    (hH : ∀ M, q_halt (tabq (encode M)) = fq (H M)) (s : ℕ) :
    q_stage (nq s) = bq (decide (Ready H s)) := by
  let good : Machine (Fin 2) (Fin N) → Bool := fun M =>
    scanBuffer M s (Machine.init []) || (down (s+1)).any fun r => pvR r [(H M).neg]
  let g : List Row → Bool := fun t => if h : ∃ M : Machine (Fin 2) (Fin N), encode M = t
    then good h.choose else false
  have hg : ∀ M : Machine (Fin 2) (Fin N), g (encode M) = good M := by
    intro M
    have h : ∃ M' : Machine (Fin 2) (Fin N), encode M' = encode M := ⟨M, rfl⟩
    simp only [g, dif_pos h]
    rw [encode_injective h.choose_spec]
  rw [e_stage]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, hN, t_seqs hN]
  rw [t_all _ tabq g]
  · congr 1
    rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
    have hgood : ∀ M, good M = true ↔ (M.HaltsAfter (Machine.init []) s ∨
        ∃ r ≤ s, pvR r [(H M).neg] = true) := by
      intro M
      simp only [good, Bool.or_eq_true, List.any_eq_true, mem_down, scanBuffer_spec, Nat.lt_succ_iff]
    constructor
    · intro h M
      rw [← hgood, ← hg]
      exact h _ (encode_complete M)
    · intro h t ht
      obtain ⟨M, rfl⟩ := decode_complete ht
      rw [hg, hgood]
      exact h M
  · intro t ht
    obtain ⟨M, rfl⟩ := decode_complete ht
    rw [hg]
    have h1 := t_sim hN M s (some 0) [] 0 []
    have h1' : q_sim (nq s) (tabq (encode M)) (nq 0) (lq []) (nq 0) (lq []) =
      bq (scanBuffer M s (Machine.init [])) := by
      have e : stateCode (some (0 : Fin N)) = 0 := rfl
      rw [e] at h1
      exact h1
    simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, h1', hH, t_neg, t_l1, t_upto]
    rw [t_any _ nq (fun r => pvR r [(H M).neg])]
    · simp only [t_or]; rfl
    · intro r _
      have := t_pv r [(H M).neg]
      simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons]
      exact this

end PartS

section PartK1
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-! Backward search in the sequent calculus and its bounded form. -/

abbrev Context := Sequent ℒₛₑₜ

def negPremise (a : SetTheorySentence) : Proposition ℒₛₑₜ := Rewriting.emb (∼a)

/-- Provability by backward search with weakening built into the rules.
Cuts use the entire context on both branches. Theory premises are added one at a time. -/
inductive Search : Context → Prop
  | truth {Γ} : (⊤ : Proposition ℒₛₑₜ) ∈ Γ → Search Γ
  | identity {Γ k} (r : Language.Set.Rel k) (v : Fin k → Semiterm ℒₛₑₜ ℕ 0) :
      Semiformula.rel r v ∈ Γ → Semiformula.nrel r v ∈ Γ → Search Γ
  | disj {Γ φ ψ} : φ ⋎ ψ ∈ Γ → Search (Γ + ⦃φ, ψ⦄) → Search Γ
  | conj {Γ φ ψ} : φ ⋏ ψ ∈ Γ → Search (Γ + ⦃φ⦄) → Search (Γ + ⦃ψ⦄) → Search Γ
  | all {Γ} {φ : Semiproposition ℒₛₑₜ 1} :
      (∀¹ φ) ∈ Γ → Search (Γ⁺ + ⦃φ.free⦄) → Search Γ
  | exs {Γ} {φ : Semiproposition ℒₛₑₜ 1} (t : Semiterm ℒₛₑₜ ℕ 0) :
      (∃¹ φ) ∈ Γ → Search (Γ + ⦃φ/[t]⦄) → Search Γ
  | cut {Γ} (φ : Proposition ℒₛₑₜ) :
      Search (Γ + ⦃φ⦄) → Search (Γ + ⦃∼φ⦄) → Search Γ
  | premise {Γ} (a : SetTheorySentence) :
      a ∈ 𝗭𝗙𝗖 → Search (Γ + ⦃negPremise a⦄) → Search Γ

theorem subset_add {Γ Δ : Context} (h : Γ ⊆ Δ) (Λ : Context) :
    Γ + Λ ⊆ Δ + Λ := by
  intro x hx
  rcases Multiset.mem_add.mp hx with hΓ | hΛ
  · exact Multiset.mem_add.mpr (Or.inl (h hΓ))
  · exact Multiset.mem_add.mpr (Or.inr hΛ)

theorem shift_subset {Γ Δ : Context} (h : Γ ⊆ Δ) : Γ⁺ ⊆ Δ⁺ := by
  exact Multiset.map_subset_map h

theorem sub_left (Γ Δ : Context) : Γ ⊆ Γ + Δ :=
  fun _ h => Multiset.mem_add.mpr (Or.inl h)

theorem sub_right (Γ Δ : Context) : Δ ⊆ Γ + Δ :=
  fun _ h => Multiset.mem_add.mpr (Or.inr h)

theorem Search.weaken {Γ Δ : Context} (d : Search Γ) (h : Γ ⊆ Δ) : Search Δ := by
  induction d generalizing Δ with
  | truth hφ => exact .truth (h hφ)
  | identity r v h₁ h₂ => exact .identity r v (h h₁) (h h₂)
  | disj hφ _ ih => exact .disj (h hφ) (ih (subset_add h _))
  | conj hφ _ _ ih₁ ih₂ => exact .conj (h hφ) (ih₁ (subset_add h _)) (ih₂ (subset_add h _))
  | all hφ _ ih => exact .all (h hφ) (ih (subset_add (shift_subset h) _))
  | exs t hφ _ ih => exact .exs t (h hφ) (ih (subset_add h _))
  | cut φ _ _ ih₁ ih₂ => exact .cut φ (ih₁ (subset_add h _)) (ih₂ (subset_add h _))
  | premise a ha _ ih => exact .premise a ha (ih (subset_add h _))

theorem search_of_derivation {Γ : Context} (d : Derivation Γ) : Search Γ := by
  induction d with
  | identity r v => exact .identity r v (by simp [Multiset.atom]) (by simp [Multiset.atom])
  | verum => exact .truth (by simp [Multiset.atom])
  | contraction _ h ih => exact ih.weaken h
  | @cut Γ φ Δ _ _ ih₁ ih₂ =>
    exact .cut φ (ih₁.weaken (subset_add (sub_left Γ Δ) _))
      (ih₂.weaken (subset_add (sub_right Γ Δ) _))
  | @or Γ φ ψ _ ih =>
    exact .disj (by simp [Multiset.atom]) (ih.weaken (subset_add (sub_left Γ _) _))
  | @and Γ φ ψ _ _ ih₁ ih₂ =>
    exact .conj (by simp [Multiset.atom])
      (ih₁.weaken (subset_add (sub_left Γ _) _)) (ih₂.weaken (subset_add (sub_left Γ _) _))
  | @all Γ φ _ ih =>
    exact .all (by simp [Multiset.atom]) (ih.weaken (subset_add (shift_subset (sub_left Γ _)) _))
  | @exs Γ φ t _ ih =>
    exact .exs t (by simp [Multiset.atom]) (ih.weaken (subset_add (sub_left Γ _) _))

theorem discharge (A : Multiset SetTheorySentence) (hA : ∀ a ∈ A, a ∈ 𝗭𝗙𝗖)
    (Γ : Context) (d : Search (Γ + A.map negPremise)) : Search Γ := by
  induction A using Multiset.induction generalizing Γ with
  | empty => simpa using d
  | @cons a A ih =>
    apply Search.premise a (hA a (by simp))
    have hEq : (Γ + ⦃negPremise a⦄) + A.map negPremise = Γ + (a ::ₘ A).map negPremise := by
      simp [Multiset.atom, add_assoc, Multiset.singleton_add]
    exact ih (fun b hb => hA b (by simp [hb])) _ (hEq ▸ d)

theorem search_of_provable {σ : SetTheorySentence}
    (h : Entailment.Provable 𝗭𝗙𝗖 σ) : Search ⦃Rewriting.emb σ⦄ := by
  rcases h with ⟨⟨A, hA, d⟩⟩
  apply discharge A hA
  have heq : (⦃σ⦄ + ∼A).map
      (Rewriting.emb : SetTheorySentence → Proposition ℒₛₑₜ) =
      (⦃Rewriting.emb σ⦄ : Context) + A.map negPremise := by
    change (⦃σ⦄ + A.map (∼·)).map (Rewriting.emb : SetTheorySentence → Proposition ℒₛₑₜ) = _
    simp only [Multiset.map_add, Multiset.atom, Multiset.map_singleton, Multiset.map_map]
    rfl
  exact search_of_derivation (heq ▸ d)


theorem shift_q {n : ℕ} :
    (Rew.shift : SyntacticRew ℒₛₑₜ n n).q = Rew.shift := by
  apply DFunLike.ext
  intro t
  cases t with
  | bvar i => cases i using Fin.cases <;> rfl
  | fvar i => rfl
  | func f _ => exact Empty.elim f

theorem emb_q {n : ℕ} :
    (Rew.emb : Rew ℒₛₑₜ Empty n ℕ n).q = Rew.emb := by
  apply DFunLike.ext
  intro t
  cases t with
  | bvar i => cases i using Fin.cases <;> rfl
  | fvar i => exact Empty.elim i
  | func f _ => exact Empty.elim f

theorem shift_term {n : ℕ} (t : Semiterm ℒₛₑₜ Empty n) :
    (Rew.shift : SyntacticRew ℒₛₑₜ n n) ((Rew.emb : Rew ℒₛₑₜ Empty n ℕ n) t) =
    (Rew.emb : Rew ℒₛₑₜ Empty n ℕ n) t := by
  cases t with
  | bvar i => rfl
  | fvar i => exact Empty.elim i
  | func f _ => exact Empty.elim f

theorem shift_emb {n : ℕ} (φ : SetTheorySemisentence n) :
    Rewriting.shift (Rewriting.emb φ : Semiproposition ℒₛₑₜ n) = Rewriting.emb φ := by
  change Semiformula.rewAux Rew.shift (Semiformula.rewAux Rew.emb φ) =
    Semiformula.rewAux Rew.emb φ
  induction φ with
  | verum => rfl
  | falsum => rfl
  | rel r v =>
    exact congrArg (Semiformula.rel r) (funext fun i => shift_term (v i))
  | nrel r v =>
    exact congrArg (Semiformula.nrel r) (funext fun i => shift_term (v i))
  | and φ ψ ih₁ ih₂ => exact congrArg₂ Semiformula.and ih₁ ih₂
  | or φ ψ ih₁ ih₂ => exact congrArg₂ Semiformula.or ih₁ ih₂
  | all φ ih => simp only [Semiformula.rewAux, shift_q, emb_q, ih]
  | exs φ ih => simp only [Semiformula.rewAux, shift_q, emb_q, ih]

theorem shifts_premises (A : Multiset SetTheorySentence) :
    (A.map negPremise)⁺ = A.map negPremise := by
  rw [Rewriting.shifts, Multiset.map_map]
  congr 1
  funext a
  exact shift_emb (∼a)

theorem combine_mem {A B : Multiset SetTheorySentence}
    (hA : ∀ a ∈ A, a ∈ 𝗭𝗙𝗖) (hB : ∀ a ∈ B, a ∈ 𝗭𝗙𝗖) :
    ∀ a ∈ A + B, a ∈ 𝗭𝗙𝗖 := by
  intro a ha
  exact (Multiset.mem_add.mp ha).elim (hA a) (hB a)

theorem derivation_of_search {Γ : Context} (d : Search Γ) :
    ∃ A : Multiset SetTheorySentence, (∀ a ∈ A, a ∈ 𝗭𝗙𝗖) ∧
      Nonempty (Derivation (Γ + A.map negPremise)) := by
  induction d with
  | truth h =>
    refine ⟨0, by simp, ⟨Derivation.contraction Derivation.verum ?_⟩⟩
    simpa [Multiset.atom] using h
  | identity r v h₁ h₂ =>
    refine ⟨0, by simp, ⟨Derivation.contraction (Derivation.identity r v) ?_⟩⟩
    intro x hx
    simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Multiset.mem_add.mpr (Or.inl h₁)
    · exact Multiset.mem_add.mpr (Or.inl h₂)
  | @disj Γ φ ψ h _ ih =>
    obtain ⟨A, hA, ⟨d⟩⟩ := ih
    have d' : Derivation ((Γ + A.map negPremise) + ⦃φ, ψ⦄) := by
      simpa only [add_assoc, add_comm (⦃φ, ψ⦄ : Context)] using d
    refine ⟨A, hA, ⟨Derivation.contraction (Derivation.or d') ?_⟩⟩
    intro x hx
    rcases Multiset.mem_add.mp hx with hΓ | hφ
    · exact hΓ
    · have e : x = φ ⋎ ψ := by simpa [Multiset.atom] using hφ
      subst x
      exact Multiset.mem_add.mpr (Or.inl h)
  | @conj Γ φ ψ h _ _ ih₁ ih₂ =>
    obtain ⟨A, hA, ⟨d₁⟩⟩ := ih₁
    obtain ⟨B, hB, ⟨d₂⟩⟩ := ih₂
    let Δ := Γ + (A + B).map negPremise
    have h₁ : (Γ + ⦃φ⦄) + A.map negPremise ⊆ Δ + ⦃φ⦄ := by
      intro x hx
      simp only [Δ, Multiset.map_add, Multiset.mem_add] at hx ⊢
      tauto
    have h₂ : (Γ + ⦃ψ⦄) + B.map negPremise ⊆ Δ + ⦃ψ⦄ := by
      intro x hx
      simp only [Δ, Multiset.map_add, Multiset.mem_add] at hx ⊢
      tauto
    have dh := Derivation.and (Derivation.contraction d₁ h₁) (Derivation.contraction d₂ h₂)
    refine ⟨A + B, combine_mem hA hB, ⟨Derivation.contraction dh ?_⟩⟩
    intro x hx
    rcases Multiset.mem_add.mp hx with hΓ | hφ
    · exact hΓ
    · have e : x = φ ⋏ ψ := by simpa [Multiset.atom] using hφ
      subst x
      exact Multiset.mem_add.mpr (Or.inl h)
  | @all Γ φ h _ ih =>
    obtain ⟨A, hA, ⟨d⟩⟩ := ih
    have d' : Derivation ((Γ + A.map negPremise)⁺ + ⦃φ.free⦄) := by
      have hShift : (Γ + A.map negPremise)⁺ = Γ⁺ + A.map negPremise := by
        exact (Multiset.map_add _ _ _).trans (congrArg (Γ⁺ + ·) (shifts_premises A))
      rw [hShift]
      simpa only [add_assoc, add_comm (⦃φ.free⦄ : Context)] using d
    refine ⟨A, hA, ⟨Derivation.contraction (Derivation.all d') ?_⟩⟩
    intro x hx
    rcases Multiset.mem_add.mp hx with hΓ | hφ
    · exact hΓ
    · have e : x = ∀¹ φ := by simpa [Multiset.atom] using hφ
      subst x
      exact Multiset.mem_add.mpr (Or.inl h)
  | @exs Γ φ t h _ ih =>
    obtain ⟨A, hA, ⟨d⟩⟩ := ih
    have d' : Derivation ((Γ + A.map negPremise) + ⦃φ/[t]⦄) := by
      simpa only [add_assoc, add_comm (⦃φ/[t]⦄ : Context)] using d
    refine ⟨A, hA, ⟨Derivation.contraction (Derivation.exs d') ?_⟩⟩
    intro x hx
    rcases Multiset.mem_add.mp hx with hΓ | hφ
    · exact hΓ
    · have e : x = ∃¹ φ := by simpa [Multiset.atom] using hφ
      subst x
      exact Multiset.mem_add.mpr (Or.inl h)
  | @cut Γ φ _ _ ih₁ ih₂ =>
    obtain ⟨A, hA, ⟨d₁⟩⟩ := ih₁
    obtain ⟨B, hB, ⟨d₂⟩⟩ := ih₂
    have d₁' : Derivation ((Γ + A.map negPremise) + ⦃φ⦄) := by
      simpa only [add_assoc, add_comm (⦃φ⦄ : Context)] using d₁
    have d₂' : Derivation ((Γ + B.map negPremise) + ⦃∼φ⦄) := by
      simpa only [add_assoc, add_comm (⦃∼φ⦄ : Context)] using d₂
    refine ⟨A + B, combine_mem hA hB, ⟨Derivation.contraction (Derivation.cut d₁' d₂') ?_⟩⟩
    intro x hx
    simp only [Multiset.map_add, Multiset.mem_add] at hx ⊢
    tauto
  | @premise Γ a ha _ ih =>
    obtain ⟨A, hA, ⟨d⟩⟩ := ih
    refine ⟨⦃a⦄ + A, combine_mem (by simpa [Multiset.atom] using ha) hA, ⟨?_⟩⟩
    simpa [Multiset.atom, add_assoc] using d

theorem search_iff_provable (σ : SetTheorySentence) :
    Search ⦃Rewriting.emb σ⦄ ↔ Entailment.Provable 𝗭𝗙𝗖 σ := by
  refine ⟨?_, search_of_provable⟩
  intro d
  obtain ⟨A, hA, ⟨d⟩⟩ := derivation_of_search d
  refine ⟨⟨A, hA, ?_⟩⟩
  change Derivation ((⦃σ⦄ + A.map (∼·)).map
    (Rewriting.emb : SetTheorySentence → Proposition ℒₛₑₜ))
  rw [Multiset.map_add, Multiset.map_map]
  exact d


/-- Index bound of a term in the finite formula pool. -/
def termRank {n : ℕ} : Semiterm ℒₛₑₜ ℕ n → ℕ
  | .bvar i => i.val + 1
  | .fvar i => i + 1
  | .func f _ => nomatch f

/-- Minimal positive stage at which the structural generator includes a formula.
Each new logical layer uses children from the preceding pool. -/
def formulaRank {n : ℕ} : Semiproposition ℒₛₑₜ n → ℕ
  | .verum => 1
  | .falsum => 1
  | .rel .eq v | .rel .mem v | .nrel .eq v | .nrel .mem v =>
      max (termRank (v 0)) (termRank (v 1))
  | .and φ ψ | .or φ ψ => max (formulaRank φ) (formulaRank ψ) + 1
  | .all φ | .exs φ => formulaRank φ + 1

def fixedPremises : List SetTheorySentence :=
  [Theory.Eq.refl ℒₛₑₜ, Theory.Eq.symm ℒₛₑₜ, Theory.Eq.trans ℒₛₑₜ,
    Theory.Eq.relExt Language.Set.Rel.eq, Theory.Eq.relExt Language.Set.Rel.mem,
    Axiom.empty, Axiom.extentionality, Axiom.pairing, Axiom.union,
    Axiom.power, Axiom.infinity, Axiom.foundation, Axiom.choice]

def allowedPremise (fuel : ℕ) (a : SetTheorySentence) : Prop :=
  a ∈ fixedPremises ∨
    (∃ f, formulaRank f ≤ fuel ∧ a = Axiom.separationSchema f) ∨
    (∃ f, formulaRank f ≤ fuel ∧ a = Axiom.replacementSchema f)

theorem allowed_mono {a : SetTheorySentence} {n m : ℕ} (hnm : n ≤ m)
    (h : allowedPremise n a) : allowedPremise m a := by
  rcases h with h | ⟨f, h, rfl⟩ | ⟨f, h, rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨f, h.trans hnm, rfl⟩)
  · exact Or.inr (Or.inr ⟨f, h.trans hnm, rfl⟩)

theorem allowed_sound {a : SetTheorySentence} {n : ℕ}
    (h : allowedPremise n a) : a ∈ 𝗭𝗙𝗖 := by
  rcases h with h | ⟨f, _, rfl⟩ | ⟨f, _, rfl⟩
  · simp only [fixedPremises, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.refl)
    · exact Or.inl (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.symm)
    · exact Or.inl (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.trans)
    · exact Or.inl (ZermeloFraenkel.axiom_of_equality _ (Theory.eqAxiom.relExt (L := ℒₛₑₜ) Language.Set.Rel.eq))
    · exact Or.inl (ZermeloFraenkel.axiom_of_equality _ (Theory.eqAxiom.relExt (L := ℒₛₑₜ) Language.Set.Rel.mem))
    · exact Or.inl .axiom_of_empty_set
    · exact Or.inl .axiom_of_extentionality
    · exact Or.inl .axiom_of_pairing
    · exact Or.inl .axiom_of_union
    · exact Or.inl .axiom_of_power_set
    · exact Or.inl .axiom_of_infinity
    · exact Or.inl .axiom_of_foundation
    · exact Or.inr rfl
  · exact Or.inl (.axiom_of_separation f)
  · exact Or.inl (.axiom_of_replacement f)

theorem allowed_complete {a : SetTheorySentence} (h : a ∈ 𝗭𝗙𝗖) :
    ∃ n, allowedPremise n a := by
  rcases h with h | h
  · change ZermeloFraenkel a at h
    cases h with
    | axiom_of_equality a ha =>
      change Theory.eqAxiom ℒₛₑₜ a at ha
      cases ha with
      | refl => exact ⟨0, Or.inl (by simp [fixedPremises])⟩
      | symm => exact ⟨0, Or.inl (by simp [fixedPremises])⟩
      | trans => exact ⟨0, Or.inl (by simp [fixedPremises])⟩
      | funcExt f => exact Empty.elim f
      | relExt r => cases r <;> exact ⟨0, Or.inl (by simp [fixedPremises])⟩
    | axiom_of_separation f => exact ⟨formulaRank f, Or.inr (Or.inl ⟨f, le_rfl, rfl⟩)⟩
    | axiom_of_replacement f => exact ⟨formulaRank f, Or.inr (Or.inr ⟨f, le_rfl, rfl⟩)⟩
    | _ => exact ⟨0, Or.inl (by simp [fixedPremises])⟩
  · change a = Axiom.choice at h
    subst a
    exact ⟨0, Or.inl (by simp [fixedPremises])⟩

inductive Bounded : ℕ → Context → Prop
  | truth {n Γ} : (⊤ : Proposition ℒₛₑₜ) ∈ Γ → Bounded (n+1) Γ
  | identity {n Γ k} (r : Language.Set.Rel k) (v : Fin k → Semiterm ℒₛₑₜ ℕ 0) :
      Semiformula.rel r v ∈ Γ → Semiformula.nrel r v ∈ Γ → Bounded (n+1) Γ
  | disj {n Γ φ ψ} :
      φ ⋎ ψ ∈ Γ → Bounded n (Γ + ⦃φ, ψ⦄) → Bounded (n+1) Γ
  | conj {n Γ φ ψ} :
      φ ⋏ ψ ∈ Γ → Bounded n (Γ + ⦃φ⦄) → Bounded n (Γ + ⦃ψ⦄) → Bounded (n+1) Γ
  | all {n Γ} {φ : Semiproposition ℒₛₑₜ 1} :
      (∀¹ φ) ∈ Γ → Bounded n (Γ⁺ + ⦃φ.free⦄) → Bounded (n+1) Γ
  | exs {n Γ} {φ : Semiproposition ℒₛₑₜ 1} (i : ℕ) :
      i < n+1 → (∃¹ φ) ∈ Γ → Bounded n (Γ + ⦃φ/[.fvar i]⦄) → Bounded (n+1) Γ
  | cut {n Γ} (φ : Proposition ℒₛₑₜ) :
      formulaRank φ ≤ n+1 → Bounded n (Γ + ⦃φ⦄) → Bounded n (Γ + ⦃∼φ⦄) → Bounded (n+1) Γ
  | premise {n Γ} (a : SetTheorySentence) :
      allowedPremise (n+1) a → Bounded n (Γ + ⦃negPremise a⦄) → Bounded (n+1) Γ

theorem Bounded.succ {n Γ} (h : Bounded n Γ) : Bounded (n+1) Γ := by
  induction h with
  | truth h => exact .truth h
  | identity r v h₁ h₂ => exact .identity r v h₁ h₂
  | disj h _ ih => exact .disj h ih
  | conj h _ _ ih₁ ih₂ => exact .conj h ih₁ ih₂
  | all h _ ih => exact .all h ih
  | exs i hi h _ ih => exact .exs i (by omega) h ih
  | cut φ hφ _ _ ih₁ ih₂ => exact .cut φ (by omega) ih₁ ih₂
  | premise a ha _ ih => exact .premise a (allowed_mono (Nat.le_succ _) ha) ih

theorem Bounded.mono {n m Γ} (h : Bounded n Γ) (hnm : n ≤ m) : Bounded m Γ := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem search_of_bounded {n Γ} (d : Bounded n Γ) : Search Γ := by
  induction d with
  | truth h => exact .truth h
  | identity r v h₁ h₂ => exact .identity r v h₁ h₂
  | disj h _ ih => exact .disj h ih
  | conj h _ _ ih₁ ih₂ => exact .conj h ih₁ ih₂
  | all h _ ih => exact .all h ih
  | exs i _ h _ ih => exact .exs (.fvar i) h ih
  | cut φ _ _ _ ih₁ ih₂ => exact .cut φ ih₁ ih₂
  | premise a ha _ ih => exact .premise a (allowed_sound ha) ih

theorem bounded_of_search {Γ} (d : Search Γ) : ∃ n, Bounded n Γ := by
  induction d with
  | truth h => exact ⟨1, .truth h⟩
  | identity r v h₁ h₂ => exact ⟨1, .identity r v h₁ h₂⟩
  | disj h _ ih =>
    obtain ⟨n, hd⟩ := ih
    exact ⟨n+1, .disj h hd⟩
  | conj h _ _ ih₁ ih₂ =>
    obtain ⟨n, hd₁⟩ := ih₁
    obtain ⟨m, hd₂⟩ := ih₂
    exact ⟨max n m + 1, .conj h (hd₁.mono (le_max_left _ _)) (hd₂.mono (le_max_right _ _))⟩
  | all h _ ih =>
    obtain ⟨n, hd⟩ := ih
    exact ⟨n+1, .all h hd⟩
  | exs t h _ ih =>
    obtain ⟨n, hd⟩ := ih
    cases t with
    | bvar j => exact Fin.elim0 j
    | fvar i => exact ⟨max i n+1, .exs i (by omega) h (hd.mono (le_max_right _ _))⟩
    | func f _ => exact Empty.elim f
  | cut φ _ _ ih₁ ih₂ =>
    obtain ⟨n, hd₁⟩ := ih₁
    obtain ⟨m, hd₂⟩ := ih₂
    let k := max (formulaRank φ) (max n m)
    have hr : formulaRank φ ≤ k := le_max_left _ _
    have hn : n ≤ k := (le_max_left n m).trans (le_max_right _ _)
    have hm : m ≤ k := (le_max_right n m).trans (le_max_right _ _)
    exact ⟨k+1, .cut φ (by omega) (hd₁.mono hn) (hd₂.mono hm)⟩
  | premise a ha _ ih =>
    obtain ⟨m, hm⟩ := allowed_complete ha
    obtain ⟨n, hd⟩ := ih
    refine ⟨max m n + 1, .premise a (allowed_mono ?_ hm) (hd.mono (le_max_right _ _))⟩
    omega

theorem bounded_iff_provable (σ : SetTheorySentence) :
    (∃ n, Bounded n ⦃Rewriting.emb σ⦄) ↔ Entailment.Provable 𝗭𝗙𝗖 σ := by
  rw [← search_iff_provable]
  exact ⟨fun ⟨_, h⟩ => search_of_bounded h, bounded_of_search⟩



end PartK1

section PartK
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-! The raw code of a formula, rewriting, and correctness of the checker. -/

class EV (ξ : Type) where
  ev : ξ → ℕ
  inj : Function.Injective ev
instance : EV ℕ := ⟨id, Function.injective_id⟩
instance : EV Empty := ⟨Empty.elim, fun a => a.elim⟩

def rt {ξ : Type} [EV ξ] {n : ℕ} : Semiterm ℒₛₑₜ ξ n → RT
  | .bvar i => .bound i.val
  | .fvar i => .free (EV.ev i)
  | .func f _ => nomatch f
def rb : {k : ℕ} → Language.Set.Rel k → Bool | _, .eq => true | _, .mem => false
def rf {ξ : Type} [EV ξ] : {n : ℕ} → Semiformula ℒₛₑₜ ξ n → RF
  | _, .verum => .const true
  | _, .falsum => .const false
  | _, .rel .eq v => .atom true true (rt (v 0)) (rt (v 1))
  | _, .rel .mem v => .atom true false (rt (v 0)) (rt (v 1))
  | _, .nrel .eq v => .atom false true (rt (v 0)) (rt (v 1))
  | _, .nrel .mem v => .atom false false (rt (v 0)) (rt (v 1))
  | _, .and x y => .bin true (rf x) (rf y)
  | _, .or x y => .bin false (rf x) (rf y)
  | _, .all x => .binder true (rf x)
  | _, .exs x => .binder false (rf x)

theorem rt_inj {ξ : Type} [EV ξ] {n : ℕ} {s t : Semiterm ℒₛₑₜ ξ n} (h : rt s = rt t) : s = t := by
  rcases s with i | i | f <;> rcases t with j | j | g
  · simp only [rt, RT.bound.injEq] at h; rw [Fin.ext h]
  · simp [rt] at h
  · exact Empty.elim g
  · simp [rt] at h
  · simp only [rt, RT.free.injEq] at h; rw [EV.inj h]
  · exact Empty.elim g
  · exact Empty.elim f
  · exact Empty.elim f
  · exact Empty.elim f

theorem rf_rel {ξ : Type} [EV ξ] {n : ℕ} (r : Language.Set.Rel 2) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    rf (.rel r v) = .atom true (rb r) (rt (v 0)) (rt (v 1)) := by cases r <;> rfl
theorem rf_nrel {ξ : Type} [EV ξ] {n : ℕ} (r : Language.Set.Rel 2) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    rf (.nrel r v) = .atom false (rb r) (rt (v 0)) (rt (v 1)) := by cases r <;> rfl
theorem rel_two {k : ℕ} (r : Language.Set.Rel k) : k = 2 := by cases r <;> rfl
theorem rb_inj {r s : Language.Set.Rel 2} (h : rb r = rb s) : r = s := by
  cases r <;> cases s <;> first | rfl | (simp [rb] at h)

theorem rf_inj {ξ : Type} [EV ξ] {n : ℕ} {f g : Semiformula ℒₛₑₜ ξ n} (h : rf f = rf g) : f = g := by
  induction f with
  | verum => cases g with
    | verum => rfl
    | rel r v => cases r <;> simp [rf] at h
    | nrel r v => cases r <;> simp [rf] at h
    | _ => simp [rf] at h
  | falsum => cases g with
    | falsum => rfl
    | rel r v => cases r <;> simp [rf] at h
    | nrel r v => cases r <;> simp [rf] at h
    | _ => simp [rf] at h
  | rel r v =>
    obtain rfl := rel_two r
    rw [rf_rel] at h
    cases g with
    | rel s w =>
      obtain rfl := rel_two s
      rw [rf_rel] at h
      simp only [RF.atom.injEq, true_and] at h
      obtain ⟨h1, h2, h3⟩ := h
      have hv : v = w := by
        funext i
        match i with
        | 0 => exact rt_inj h2
        | 1 => exact rt_inj h3
      rw [rb_inj h1, hv]
    | nrel s w => obtain rfl := rel_two s; rw [rf_nrel] at h; simp at h
    | _ => simp [rf] at h
  | nrel r v =>
    obtain rfl := rel_two r
    rw [rf_nrel] at h
    cases g with
    | nrel s w =>
      obtain rfl := rel_two s
      rw [rf_nrel] at h
      simp only [RF.atom.injEq, true_and] at h
      obtain ⟨h1, h2, h3⟩ := h
      have hv : v = w := by
        funext i
        match i with
        | 0 => exact rt_inj h2
        | 1 => exact rt_inj h3
      rw [rb_inj h1, hv]
    | rel s w => obtain rfl := rel_two s; rw [rf_rel] at h; simp at h
    | _ => simp [rf] at h
  | and a b iha ihb => cases g with
    | and c d =>
      simp only [rf, RF.bin.injEq, true_and] at h
      rw [iha h.1, ihb h.2]
    | rel r v => cases r <;> simp [rf] at h
    | nrel r v => cases r <;> simp [rf] at h
    | _ => simp [rf] at h
  | or a b iha ihb => cases g with
    | or c d =>
      simp only [rf, RF.bin.injEq, true_and] at h
      rw [iha h.1, ihb h.2]
    | rel r v => cases r <;> simp [rf] at h
    | nrel r v => cases r <;> simp [rf] at h
    | _ => simp [rf] at h
  | all a iha => cases g with
    | all c =>
      simp only [rf, RF.binder.injEq, true_and] at h
      rw [iha h]
    | rel r v => cases r <;> simp [rf] at h
    | nrel r v => cases r <;> simp [rf] at h
    | _ => simp [rf] at h
  | exs a iha => cases g with
    | exs c =>
      simp only [rf, RF.binder.injEq, true_and] at h
      rw [iha h]
    | rel r v => cases r <;> simp [rf] at h
    | nrel r v => cases r <;> simp [rf] at h
    | _ => simp [rf] at h

theorem rf_neg {ξ : Type} [EV ξ] {n : ℕ} (f : Semiformula ℒₛₑₜ ξ n) : rf (∼f) = (rf f).neg := by
  change rf (Semiformula.neg f) = _
  induction f with
  | rel r v => cases r <;> rfl
  | nrel r v => cases r <;> rfl
  | verum => rfl
  | falsum => rfl
  | and a b iha ihb => simp only [Semiformula.neg, rf, RF.neg, iha, ihb]; rfl
  | or a b iha ihb => simp only [Semiformula.neg, rf, RF.neg, iha, ihb]; rfl
  | all a iha => simp only [Semiformula.neg, rf, RF.neg, iha]; rfl
  | exs a iha => simp only [Semiformula.neg, rf, RF.neg, iha]; rfl

/-! Rewriting -/
def bsh : RT → RT | .bound n => .bound (n+1) | .free n => .free n
structure QG (G : ℕ → RT → RT) : Prop where
  h0 : ∀ d, G (d+1) (.bound 0) = .bound 0
  hb : ∀ d i, G (d+1) (.bound (i+1)) = bsh (G d (.bound i))
  hf : ∀ d i, G (d+1) (.free i) = bsh (G d (.free i))
theorem rt_bShift {ξ : Type} [EV ξ] {n : ℕ} (t : Semiterm ℒₛₑₜ ξ n) :
    rt (Rew.bShift t) = bsh (rt t) := by
  rcases t with i | i | f
  · rfl
  · rfl
  · exact Empty.elim f
theorem rf_rew {ξ ζ : Type} [EV ξ] [EV ζ] {G : ℕ → RT → RT} (hG : QG G) {n m : ℕ}
    (f : Semiformula ℒₛₑₜ ξ n) (ω : Rew ℒₛₑₜ ξ n ζ m) (d : ℕ)
    (h1 : ∀ i, rt (ω (.bvar i)) = G d (.bound i.val))
    (h2 : ∀ i, rt (ω (.fvar i)) = G d (.free (EV.ev i))) :
    rf (Semiformula.rewAux ω f) = rwR G d (rf f) := by
  have ht : ∀ t : Semiterm ℒₛₑₜ ξ n, rt (ω t) = G d (rt t) := by
    intro t
    rcases t with i | i | f
    · exact h1 i
    · exact h2 i
    · exact Empty.elim f
  induction f generalizing m d with
  | rel r v => cases r <;> simp only [Semiformula.rewAux, rf, rwR, Function.comp, ht]
  | nrel r v => cases r <;> simp only [Semiformula.rewAux, rf, rwR, Function.comp, ht]
  | verum => rfl
  | falsum => rfl
  | and a b iha ihb =>
    change RF.bin true (rf (Semiformula.rewAux ω a)) (rf (Semiformula.rewAux ω b)) = _
    rw [iha ω d h1 h2 ht, ihb ω d h1 h2 ht]; rfl
  | or a b iha ihb =>
    change RF.bin false (rf (Semiformula.rewAux ω a)) (rf (Semiformula.rewAux ω b)) = _
    rw [iha ω d h1 h2 ht, ihb ω d h1 h2 ht]; rfl
  | all a iha | exs a iha =>
    have q1 : ∀ i, rt (ω.q (.bvar i)) = G (d+1) (.bound i.val) := by
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact (hG.h0 d).symm
      · change rt (Rew.bShift (ω (.bvar i))) = _
        rw [rt_bShift, h1]; exact (hG.hb d _).symm
    have q2 : ∀ i, rt (ω.q (.fvar i)) = G (d+1) (.free (EV.ev i)) := by
      intro i
      change rt (Rew.bShift (ω (.fvar i))) = _
      rw [rt_bShift, h2]; exact (hG.hf d _).symm
    have qt : ∀ t, rt (ω.q t) = G (d+1) (rt t) := by
      intro t
      rcases t with i | i | f
      · exact q1 i
      · exact q2 i
      · exact Empty.elim f
    first
    | (change RF.binder true (rf (Semiformula.rewAux ω.q a)) = _
       rw [iha ω.q (d+1) q1 q2 qt]; rfl)
    | (change RF.binder false (rf (Semiformula.rewAux ω.q a)) = _
       rw [iha ω.q (d+1) q1 q2 qt]; rfl)

theorem QG.shift : QG shiftG := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
theorem QG.free : QG freeG := by
  refine ⟨fun d => by simp [freeG], fun d i => ?_, fun _ _ => rfl⟩
  by_cases h : i = d <;> simp [freeG, h, bsh]
theorem QG.sub (u : ℕ) : QG (subG (.free u)) := by
  refine ⟨fun d => by simp [subG], fun d i => ?_, fun _ _ => rfl⟩
  by_cases h : i = d <;> simp [subG, h, bsh]
theorem QG.lift : QG liftG := by
  refine ⟨fun d => by simp [liftG], fun d i => ?_, fun _ _ => rfl⟩
  by_cases h : i < d + 1 <;> simp [liftG, h, bsh] <;> omega
theorem QG.ren (a : List ℕ) : QG (renG a) := by
  refine ⟨fun d => by simp [renG], fun d i => ?_, fun _ _ => rfl⟩
  by_cases h : i < d
  · simp [renG, h, bsh]
  · simp [renG, h, bsh]; omega
def idG (_ : ℕ) (t : RT) : RT := t
theorem QG.id : QG idG := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
theorem rwR_id (d : ℕ) (f : RF) : rwR idG d f = f := by
  induction f generalizing d <;> simp_all [rwR, idG]

theorem rf_emb {n : ℕ} (f : Semiformula ℒₛₑₜ Empty n) :
    rf (Rewriting.emb f : Semiproposition ℒₛₑₜ n) = rf f :=
  (rf_rew QG.id f _ 0 (fun _ => rfl) (fun i => i.elim)).trans (rwR_id 0 _)
theorem rf_shift {n : ℕ} (f : Semiproposition ℒₛₑₜ n) :
    rf (Rewriting.shift f) = rwR shiftG 0 (rf f) :=
  rf_rew QG.shift f _ 0 (fun _ => rfl) (fun _ => rfl)
theorem rf_free (f : Semiproposition ℒₛₑₜ 1) : rf f.free = rwR freeG 0 (rf f) := by
  refine rf_rew QG.free f _ 0 (fun i => ?_) (fun _ => rfl)
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl
theorem rf_sub (f : Semiproposition ℒₛₑₜ 1) (i : ℕ) :
    rf (f/[(.fvar i : Semiterm ℒₛₑₜ ℕ 0)]) = rwR (subG (.free i)) 0 (rf f) := by
  refine rf_rew (QG.sub i) f _ 0 (fun j => ?_) (fun _ => rfl)
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rfl
/-- Renaming of bound variables. -/
theorem rf_ren {ξ : Type} [EV ξ] {n m : ℕ} (f : Semiformula ℒₛₑₜ ξ n) (v : Fin n → Semiterm ℒₛₑₜ ξ m)
    (a : List ℕ) (h : ∀ i, rt (v i) = .bound (a.getD i.val 0)) :
    rf (f ⇜ v) = R.ren a (rf f) := by
  refine rf_rew (QG.ren a) f _ 0 (fun j => ?_) (fun _ => rfl)
  refine (h j).trans ?_
  simp [renG]
theorem rf_idv {ξ : Type} [EV ξ] {n m : ℕ} (f : Semiformula ℒₛₑₜ ξ n) (v : Fin n → Semiterm ℒₛₑₜ ξ m)
    (h : ∀ i, rt (v i) = .bound i.val) : rf (f ⇜ v) = rf f :=
  (rf_rew QG.id f _ 0 h (fun _ => rfl)).trans (rwR_id 0 _)
theorem rf_liftv {ξ : Type} [EV ξ] {n m : ℕ} (f : Semiformula ℒₛₑₜ ξ n) (v : Fin n → Semiterm ℒₛₑₜ ξ m)
    (h : ∀ i, rt (v i) = .bound (if i.val = 0 then 0 else i.val + 1)) :
    rf (f ⇜ v) = R.lift (rf f) := by
  refine rf_rew QG.lift f _ 0 (fun j => (h j).trans ?_) (fun _ => rfl)
  by_cases hj : j.val = 0 <;> simp [liftG, hj]

/-! Universal closure -/
def fixG (k d : ℕ) : RT → RT
  | .bound n => .bound n
  | .free n => if n < k then .bound (d+n) else .free (n-k)
theorem QG.fix (k : ℕ) : QG (fixG k) := by
  refine ⟨fun _ => rfl, fun _ _ => rfl, fun d i => ?_⟩
  by_cases h : i < k <;> simp [fixG, h, bsh]; omega
theorem rwR_fix (k d : ℕ) (f : RF) (h : supR f ≤ k) : rwR (fixG k) d f = rwR uclG d f := by
  have ht : ∀ d t, supT t ≤ k → fixG k d t = uclG d t := by
    intro d t h
    cases t with
    | bound => rfl
    | free n => simp only [supT] at h; simp [fixG, uclG, show n < k by omega]
  induction f generalizing d with
  | atom p r x y =>
    simp only [supR, max_le_iff] at h
    simp only [rwR, ht d x h.1, ht d y h.2]
  | const => rfl
  | bin b x y hx hy =>
    simp only [supR, max_le_iff] at h
    simp only [rwR, hx d h.1, hy d h.2]
  | binder b x hx => simp only [rwR, hx (d+1) h]
theorem fixitr_fvar (k x : ℕ) :
    rt (Rew.fixitr 0 k (.fvar x : Semiterm ℒₛₑₜ ℕ 0)) = fixG k 0 (.free x) := by
  suffices h : Rew.fixitr 0 k (.fvar x : Semiterm ℒₛₑₜ ℕ 0) =
      if h : x < k then .bvar (Fin.natAdd 0 ⟨x, h⟩) else .fvar (x - k) by
    rw [h]
    by_cases hx : x < k <;> simp [hx, fixG, rt, EV.ev]
  induction k with
  | zero => rfl
  | succ m ih =>
    change Rew.fix (Rew.fixitr 0 m (.fvar x)) = _
    rw [ih]
    by_cases hx : x < m
    · have hx' : x < m + 1 := by omega
      simp only [dif_pos hx, dif_pos hx']
      rfl
    · by_cases hx' : x < m + 1
      · have he : x = m := by omega
        subst x
        simp only [dif_neg (Nat.lt_irrefl m), dif_pos (Nat.lt_succ_self m), Nat.sub_self]
        rfl
      · have he : x - m = x - (m + 1) + 1 := by omega
        simp only [dif_neg hx, dif_neg hx', he]
        rfl
theorem falN_comm (n : ℕ) (f : RF) : falN n (.binder true f) = .binder true (falN n f) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [falN, ih]
theorem rf_allClosure {n : ℕ} (f : Semiproposition ℒₛₑₜ n) : rf (∀¹* f) = falN n (rf f) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (ih (∀¹ f)).trans (falN_comm n (rf f))
theorem rf_toEmpty {n : ℕ} (f : Semiproposition ℒₛₑₜ n) (h : f.freeVariables = ∅) :
    rf (Semiformula.toEmpty f h) = rf f := by
  have ht : ∀ {n} (t : Semiterm ℒₛₑₜ ℕ n) (h : t.freeVariables = ∅), rt (t.toEmpty h) = rt t := by
    intro n t h
    rcases t with i | i | f
    · rfl
    · simp [Semiterm.freeVariables] at h
    · exact Empty.elim f
  induction f with
  | rel r v => cases r <;> simp only [Semiformula.toEmpty, rf, ht]
  | nrel r v => cases r <;> simp only [Semiformula.toEmpty, rf, ht]
  | verum => rfl
  | falsum => rfl
  | and a b iha ihb =>
    exact congrArg₂ (RF.bin true) (iha (Finset.union_eq_empty.mp h).1) (ihb (Finset.union_eq_empty.mp h).2)
  | or a b iha ihb =>
    exact congrArg₂ (RF.bin false) (iha (Finset.union_eq_empty.mp h).1) (ihb (Finset.union_eq_empty.mp h).2)
  | all a iha => exact congrArg (RF.binder true) (iha h)
  | exs a iha => exact congrArg (RF.binder false) (iha h)
theorem sup_iff {n : ℕ} (f : Semiproposition ℒₛₑₜ n) (k : ℕ) :
    supR (rf f) ≤ k ↔ ∀ x ∈ f.freeVariables, x < k := by
  have ht : ∀ {n} (t : Semiterm ℒₛₑₜ ℕ n), supT (rt t) ≤ k ↔ ∀ x ∈ t.freeVariables, x < k := by
    intro n t
    rcases t with i | i | f
    · simp [rt, supT, Semiterm.freeVariables]
    · simp [rt, supT, Semiterm.freeVariables, EV.ev, Nat.succ_le_iff]
    · exact Empty.elim f
  induction f with
  | rel r v =>
    obtain rfl := rel_two r
    rw [rf_rel]
    simp only [supR, max_le_iff, ht, Semiformula.freeVariables, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Fin.exists_fin_two]
    constructor
    · rintro ⟨h1, h2⟩ x (h | h)
      · exact h1 x h
      · exact h2 x h
    · exact fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩
  | nrel r v =>
    obtain rfl := rel_two r
    rw [rf_nrel]
    simp only [supR, max_le_iff, ht, Semiformula.freeVariables, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Fin.exists_fin_two]
    constructor
    · rintro ⟨h1, h2⟩ x (h | h)
      · exact h1 x h
      · exact h2 x h
    · exact fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩
  | verum => simp [rf, supR]; intro x hx; exact absurd hx (Finset.notMem_empty x)
  | falsum => simp [rf, supR]; intro x hx; exact absurd hx (Finset.notMem_empty x)
  | and a b iha ihb | or a b iha ihb =>
    simp only [rf, supR, max_le_iff, iha, ihb]
    constructor
    · rintro ⟨h1, h2⟩ x h
      rcases Finset.mem_union.mp h with h | h
      · exact h1 x h
      · exact h2 x h
    · exact fun h => ⟨fun x hx => h x (Finset.mem_union_left _ hx),
        fun x hx => h x (Finset.mem_union_right _ hx)⟩
  | all a iha => exact iha
  | exs a iha => exact iha
theorem fvSup_eq (f : Proposition ℒₛₑₜ) : f.fvSup = supR (rf f) := by
  have key : ∀ k, f.fvSup ≤ k ↔ ∀ x ∈ f.freeVariables, x < k := by
    intro k
    unfold Semiformula.fvSup
    rcases hm : f.freeVariables.max with _ | m
    · have : f.freeVariables = ∅ := Finset.max_eq_bot.mp hm
      rw [this]
      exact ⟨fun _ x hx => absurd hx (Finset.notMem_empty x), fun _ => Nat.zero_le k⟩
    · change m + 1 ≤ k ↔ _
      constructor
      · intro h x hx
        have := Finset.le_max_of_eq hx hm
        omega
      · intro h
        exact h m (Finset.mem_of_max hm)
  exact le_antisymm ((key _).mpr ((sup_iff f _).mp le_rfl)) ((sup_iff f _).mpr ((key _).mp le_rfl))
theorem rf_univCl (f : Proposition ℒₛₑₜ) : rf (Semiformula.univCl f) = uclR (rf f) := by
  refine (rf_toEmpty (Semiformula.univCl' f) _).trans ?_
  refine (rf_allClosure _).trans ?_
  have h := rf_rew (QG.fix f.fvSup) f (Rew.fixitr 0 f.fvSup) 0 (fun i => i.elim0)
    (fun i => fixitr_fvar f.fvSup i)
  refine (congrArg (falN _) h).trans ?_
  rw [rwR_fix _ _ _ (fvSup_eq f).ge, uclR, ← fvSup_eq f, Nat.zero_add]

end PartK

section PartL
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-! The checker decides bounded search. -/

theorem fixed_raw : axR = fixedPremises.map rf := by
  have h1 : R.Arel true = rf (Theory.Eq.relExt (L := ℒₛₑₜ) Language.Set.Rel.eq) := rfl
  have h2 : R.Arel false = rf (Theory.Eq.relExt (L := ℒₛₑₜ) Language.Set.Rel.mem) := rfl
  have h3 : R.Aref = rf (Theory.Eq.refl ℒₛₑₜ) := rfl
  have h4 : R.Asym = rf (Theory.Eq.symm ℒₛₑₜ) := rfl
  have h5 : R.Atra = rf (Theory.Eq.trans ℒₛₑₜ) := rfl
  have h6 : R.Aemp = rf Axiom.empty := rfl
  have h7 : R.Aext = rf Axiom.extentionality := rfl
  have h8 : R.Apai = rf Axiom.pairing := rfl
  have h9 : R.Auni = rf Axiom.union := rfl
  have h10 : R.Apow = rf Axiom.power := rfl
  have h11 : R.Ainf = rf Axiom.infinity := rfl
  have h12 : R.Afou = rf Axiom.foundation := rfl
  have h13 : R.Acho = rf Axiom.choice := rfl
  simp only [axR, fixedPremises, List.map_cons, List.map_nil, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, h13]

theorem rf_exu {ξ : Type} [EV ξ] {n : ℕ} (f : Semiformula ℒₛₑₜ ξ (n+1)) :
    rf (Semiformula.existsUnique f) = R.exu (rf f) := by
  have h1 : rf (f ⇜ ((.bvar 0 : Semiterm ℒₛₑₜ ξ (n+1)) :> fun x => .bvar (BinderNotation.finSuccItr x 1))) =
      rf f := by
    refine rf_idv f _ (fun i => ?_)
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  have h2 : rf (f ⇜ ((.bvar 0 : Semiterm ℒₛₑₜ ξ (n+2)) :> fun x => .bvar (BinderNotation.finSuccItr x 2))) =
      R.lift (rf f) := by
    refine rf_liftv f _ (fun i => ?_)
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  change RF.binder false (RF.bin true (rf (f ⇜ _)) (RF.binder true (rf (Semiformula.or (Semiformula.neg (f ⇜ _)) _)))) = _
  change RF.binder false (RF.bin true (rf (f ⇜ _)) (RF.binder true (RF.bin false (rf (∼(f ⇜ _))) _))) = _
  rw [rf_neg]
  erw [h1, h2]
  rfl

theorem sep_raw (f : Semiproposition ℒₛₑₜ 1) : rf (Axiom.separationSchema f) = R.Asep (rf f) := by
  refine (rf_univCl _).trans (congrArg uclR ?_)
  have h : rf (f ⇜ ![(.bvar 0 : Semiterm ℒₛₑₜ ℕ 3)]) = R.ren [0] (rf f) := by
    refine rf_ren f _ [0] (fun i => ?_)
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  change RF.binder true (RF.binder false (RF.binder true (RF.bin true
    (RF.bin false _ (RF.bin true _ (rf (f ⇜ _))))
    (RF.bin false (rf (∼(_ ⋏ (f ⇜ _)))) _)))) = _
  rw [rf_neg]
  change RF.binder true (RF.binder false (RF.binder true (RF.bin true
    (RF.bin false _ (RF.bin true _ (rf (f ⇜ _))))
    (RF.bin false (RF.neg (RF.bin true _ (rf (f ⇜ _)))) _)))) = _
  erw [h]
  rfl

theorem rep_raw (f : Semiproposition ℒₛₑₜ 2) : rf (Axiom.replacementSchema f) = R.Arep (rf f) := by
  refine (rf_univCl _).trans (congrArg uclR ?_)
  have h1 : rf (f ⇜ ![(.bvar 1 : Semiterm ℒₛₑₜ ℕ 2), .bvar 0]) = R.ren [1, 0] (rf f) := by
    refine rf_ren f _ [1, 0] (fun i => ?_)
    match i with | 0 => rfl | 1 => rfl
  have h2 : rf (f ⇜ ![(.bvar 0 : Semiterm ℒₛₑₜ ℕ 4), .bvar 1]) = R.ren [0, 1] (rf f) := by
    refine rf_ren f _ [0, 1] (fun i => ?_)
    match i with | 0 => rfl | 1 => rfl
  let A : Semiproposition ℒₛₑₜ 0 :=
    ∀¹ Semiformula.existsUnique (f ⇜ ![(.bvar 1 : Semiterm ℒₛₑₜ ℕ 2), .bvar 0])
  let W : Semiproposition ℒₛₑₜ 3 :=
    Semiformula.bexsMem (.bvar 2) (f ⇜ ![(.bvar 0 : Semiterm ℒₛₑₜ ℕ 4), .bvar 1])
  have hA : rf A = R.fal (R.exu (R.ren [1, 0] (rf f))) := by
    change RF.binder true (rf (Semiformula.existsUnique _)) = _
    rw [rf_exu, h1]; rfl
  have hW : rf W = R.bex 2 (R.ren [0, 1] (rf f)) := by
    change RF.binder false (RF.bin true _ (rf (f ⇜ _))) = _
    erw [h2]; rfl
  change RF.bin false (rf (∼A)) (RF.binder true (RF.binder false (RF.binder true (RF.bin true
    (RF.bin false _ (rf W)) (RF.bin false (rf (∼W)) _))))) = _
  rw [rf_neg, rf_neg, hA, hW]
  rfl

def rk : RT → ℕ | .bound i => i+1 | .free i => i+1
def rank : RF → ℕ
  | .const _ => 1
  | .atom _ _ x y => max (rk x) (rk y)
  | .bin _ x y => max (rank x) (rank y) + 1
  | .binder _ x => rank x + 1
theorem rank_pos (f : RF) : 0 < rank f := by
  cases f with
  | atom p r t u => cases t <;> simp [rank, rk]
  | _ => simp [rank]
theorem mem_tmR {n : ℕ} {t : RT} : t ∈ tmR n ↔ rk t ≤ n := by
  cases t <;> simp [tmR, rk, mem_down, Nat.succ_le_iff]
theorem mem_bools (b : Bool) : b ∈ [true, false] := by cases b <;> simp
theorem mem_poolR {n : ℕ} {f : RF} : f ∈ poolR n ↔ rank f ≤ n := by
  induction n generalizing f with
  | zero => simpa [poolR, Nat.not_le_of_lt (rank_pos f)] using rank_pos f
  | succ n ih =>
    simp only [poolR, List.mem_append, List.mem_flatMap, List.mem_map, mem_bools, true_and, ih,
      mem_tmR]
    cases f <;> simp [rank, max_le_iff]
theorem rank_eq {n : ℕ} (f : Semiproposition ℒₛₑₜ n) : rank (rf f) = formulaRank f := by
  have ht : ∀ {n} (t : Semiterm ℒₛₑₜ ℕ n), rk (rt t) = termRank t := by
    intro n t
    rcases t with i | i | f
    · rfl
    · rfl
    · exact Empty.elim f
  induction f with
  | rel r v => cases r <;> simp [rf, rank, formulaRank, ht]
  | nrel r v => cases r <;> simp [rf, rank, formulaRank, ht]
  | _ => simp_all [rf, rank, formulaRank]
theorem scoped_term {n : ℕ} (t : RT) (h : scT n t = true) : ∃ u : Semiterm ℒₛₑₜ ℕ n, rt u = t := by
  cases t with
  | bound i => exact ⟨.bvar ⟨i, by simpa [scT] using h⟩, rfl⟩
  | free i => exact ⟨.fvar i, rfl⟩
theorem scoped_form {n : ℕ} (f : RF) (h : wfR n f = true) :
    ∃ u : Semiproposition ℒₛₑₜ n, rf u = f := by
  induction f generalizing n with
  | const b => cases b; exacts [⟨.falsum, rfl⟩, ⟨.verum, rfl⟩]
  | atom p r x y =>
    simp only [wfR, Bool.and_eq_true] at h
    obtain ⟨x, rfl⟩ := scoped_term x h.1
    obtain ⟨y, rfl⟩ := scoped_term y h.2
    cases p <;> cases r
    · exact ⟨.nrel .mem ![x, y], rfl⟩
    · exact ⟨.nrel .eq ![x, y], rfl⟩
    · exact ⟨.rel .mem ![x, y], rfl⟩
    · exact ⟨.rel .eq ![x, y], rfl⟩
  | bin b x y hx hy =>
    simp only [wfR, Bool.and_eq_true] at h
    obtain ⟨x, rfl⟩ := hx h.1
    obtain ⟨y, rfl⟩ := hy h.2
    cases b
    · exact ⟨.or x y, rfl⟩
    · exact ⟨.and x y, rfl⟩
  | binder b x hx =>
    obtain ⟨x, rfl⟩ := hx (n := n+1) h
    cases b
    · exact ⟨.exs x, rfl⟩
    · exact ⟨.all x, rfl⟩
theorem wf_rf {n : ℕ} (f : Semiproposition ℒₛₑₜ n) : wfR n (rf f) = true := by
  have ht : ∀ {n} (t : Semiterm ℒₛₑₜ ℕ n), scT n (rt t) = true := by
    intro n t
    rcases t with i | i | f
    · simp [rt, scT]
    · rfl
    · exact Empty.elim f
  induction f with
  | rel r v => cases r <;> simp [rf, wfR, ht]
  | nrel r v => cases r <;> simp [rf, wfR, ht]
  | _ => simp_all [rf, wfR]

theorem ctx1 (Γ : List (Proposition ℒₛₑₜ)) (f : Proposition ℒₛₑₜ) :
    ((f :: Γ : List _) : Context) = (Γ : Context) + ⦃f⦄ := by
  rw [Multiset.atom, add_comm, Multiset.singleton_add]; rfl
theorem ctx2 (Γ : List (Proposition ℒₛₑₜ)) (f g : Proposition ℒₛₑₜ) :
    ((f :: g :: Γ : List _) : Context) = (Γ : Context) + ⦃f, g⦄ := by
  rw [ctx1, ctx1, add_assoc, add_comm (⦃g⦄ : Context)]
theorem raw_prem (a : SetTheorySentence) : rf (negPremise a) = (rf a).neg := by
  rw [negPremise, rf_emb, rf_neg]
theorem map_shift (Γ : List (Proposition ℒₛₑₜ)) :
    (Γ.map rf).map (rwR shiftG 0) = (Γ.map fun f => Rewriting.shift f).map rf := by
  simp only [List.map_map]
  exact List.map_congr_left (fun f _ => (rf_shift f).symm)

theorem bounded_of_pv (n : ℕ) (Γ : List (Proposition ℒₛₑₜ)) (h : pvR n (Γ.map rf) = true) :
    Bounded n (Γ : Context) := by
  induction n generalizing Γ with
  | zero => simp [pvR] at h
  | succ n ih =>
    have ih1 : ∀ f, pvR n (rf f :: Γ.map rf) = true → Bounded n ((Γ : Context) + ⦃f⦄) :=
      fun f h => ctx1 Γ f ▸ ih (f :: Γ) h
    have prem : ∀ a, allowedPremise (n+1) a → pvR n ((rf a).neg :: Γ.map rf) = true →
        Bounded (n+1) (Γ : Context) :=
      fun a ha h => .premise a ha (ih1 _ (raw_prem a ▸ h))
    simp only [pvR, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with ⟨x, hx, h⟩ | ⟨a, ha, h⟩ | ⟨x, hx, h⟩
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
      have hf' : f ∈ (Γ : Context) := hf
      cases f with
      | verum => exact .truth hf'
      | falsum => simp [rf, formR] at h
      | rel r v =>
        obtain rfl := rel_two r
        rw [rf_rel] at h
        simp only [formR, List.any_eq_true, List.mem_map, decide_eq_true_iff] at h
        obtain ⟨_, ⟨g, hg, rfl⟩, h⟩ := h
        have : g = .nrel r v := rf_inj (by rw [rf_nrel, ← h]; rfl)
        subst this
        exact .identity r v hf' hg
      | nrel r v =>
        obtain rfl := rel_two r
        rw [rf_nrel] at h
        simp only [formR, List.any_eq_true, List.mem_map, decide_eq_true_iff] at h
        obtain ⟨_, ⟨g, hg, rfl⟩, h⟩ := h
        have : g = .rel r v := rf_inj (by rw [rf_rel, ← h]; rfl)
        subst this
        exact .identity r v hg hf'
      | and a b =>
        simp only [rf, formR, if_true, Bool.and_eq_true] at h
        exact .conj (φ := a) (ψ := b) hf' (ih1 _ h.1) (ih1 _ h.2)
      | or a b =>
        simp only [rf, formR, Bool.false_eq_true, if_false] at h
        exact .disj (φ := a) (ψ := b) hf' (ctx2 Γ a b ▸ ih (a :: b :: Γ) h)
      | all a =>
        simp only [rf, formR, if_true] at h
        rw [map_shift, ← rf_free] at h
        exact .all (φ := a) hf' (ctx1 _ _ ▸ ih (a.free :: Γ.map fun f => Rewriting.shift f) h)
      | exs a =>
        simp only [rf, formR, Bool.false_eq_true, if_false, List.any_eq_true, mem_down] at h
        obtain ⟨i, hi, h⟩ := h
        rw [← rf_sub] at h
        exact .exs (φ := a) i hi hf' (ih1 _ h)
    · rw [fixed_raw] at ha
      obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
      exact prem a' (.inl ha') h
    · have hr := mem_poolR.mp hx
      simp only [candR, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨hw, h1, h2⟩ | ⟨hw, h⟩ | ⟨hw, h⟩
      · obtain ⟨f, rfl⟩ := scoped_form x hw
        exact .cut f (rank_eq f ▸ hr) (ih1 _ h1) (ih1 _ (by rw [rf_neg]; exact h2))
      · obtain ⟨f, rfl⟩ := scoped_form x hw
        exact prem _ (.inr (.inl ⟨f, rank_eq f ▸ hr, rfl⟩)) (by rw [sep_raw]; exact h)
      · obtain ⟨f, rfl⟩ := scoped_form x hw
        exact prem _ (.inr (.inr ⟨f, rank_eq f ▸ hr, rfl⟩)) (by rw [rep_raw]; exact h)

theorem pv_of_bounded {n : ℕ} {C : Context} (h : Bounded n C) :
    ∀ Γ : List (Proposition ℒₛₑₜ), (Γ : Context) = C → pvR n (Γ.map rf) = true := by
  have inForm : ∀ (n : ℕ) (Γ : List (Proposition ℒₛₑₜ)) (f : Proposition ℒₛₑₜ), f ∈ (Γ : Context) →
      formR (pvR n) (n+1) (Γ.map rf) (rf f) = true → pvR (n+1) (Γ.map rf) = true := by
    intro n Γ f hf h
    simp only [pvR, Bool.or_eq_true, List.any_eq_true]
    exact .inl ⟨rf f, List.mem_map_of_mem hf, h⟩
  induction h with
  | truth h => rintro Γ rfl; exact inForm _ Γ _ h rfl
  | @identity n C k r v h1 h2 =>
    rintro Γ rfl
    obtain rfl := rel_two r
    refine inForm _ Γ _ h1 ?_
    rw [rf_rel]
    simp only [formR, List.any_eq_true, decide_eq_true_iff]
    exact ⟨_, List.mem_map_of_mem h2, (rf_nrel r v).symm⟩
  | @disj n C φ ψ h _ ih =>
    rintro Γ rfl
    refine inForm _ Γ _ h ?_
    exact ih (φ :: ψ :: Γ) (ctx2 _ _ _)
  | @conj n C φ ψ h _ _ ih1 ih2 =>
    rintro Γ rfl
    refine inForm _ Γ _ h ?_
    change (pvR n _ && pvR n _) = true
    rw [Bool.and_eq_true]
    exact ⟨ih1 (φ :: Γ) (ctx1 _ _), ih2 (ψ :: Γ) (ctx1 _ _)⟩
  | @all n C φ h _ ih =>
    rintro Γ rfl
    refine inForm _ Γ _ h ?_
    change pvR n (rwR freeG 0 (rf φ) :: (Γ.map rf).map (rwR shiftG 0)) = true
    rw [map_shift, ← rf_free]
    exact ih (φ.free :: Γ.map fun f => Rewriting.shift f) (ctx1 _ _)
  | @exs n C φ i hi h _ ih =>
    rintro Γ rfl
    refine inForm _ Γ _ h ?_
    change ((down (n+1)).any fun i => pvR n (rwR (subG (.free i)) 0 (rf φ) :: Γ.map rf)) = true
    simp only [List.any_eq_true, mem_down]
    exact ⟨i, hi, by rw [← rf_sub]; exact ih (_ :: Γ) (ctx1 _ _)⟩
  | @cut n C φ hr _ _ ih1 ih2 =>
    rintro Γ rfl
    simp only [pvR, Bool.or_eq_true, List.any_eq_true]
    refine .inr (.inr ⟨rf φ, mem_poolR.mpr (rank_eq φ ▸ hr), ?_⟩)
    simp only [candR, Bool.or_eq_true, Bool.and_eq_true]
    exact .inl ⟨wf_rf φ, ih1 (φ :: Γ) (ctx1 _ _), by rw [← rf_neg]; exact ih2 (_ :: Γ) (ctx1 _ _)⟩
  | @premise n C a ha _ ih =>
    rintro Γ rfl
    have h := ih (negPremise a :: Γ) (ctx1 _ _)
    rw [List.map_cons, raw_prem] at h
    simp only [pvR, Bool.or_eq_true, List.any_eq_true]
    rcases ha with ha | ⟨f, hr, rfl⟩ | ⟨f, hr, rfl⟩
    · exact .inr (.inl ⟨rf a, by rw [fixed_raw]; exact List.mem_map_of_mem ha, h⟩)
    · refine .inr (.inr ⟨rf f, mem_poolR.mpr (rank_eq f ▸ hr), ?_⟩)
      simp only [candR, Bool.or_eq_true, Bool.and_eq_true]
      exact .inr (.inl ⟨wf_rf f, by rw [← sep_raw]; exact h⟩)
    · refine .inr (.inr ⟨rf f, mem_poolR.mpr (rank_eq f ▸ hr), ?_⟩)
      simp only [candR, Bool.or_eq_true, Bool.and_eq_true]
      exact .inr (.inr ⟨wf_rf f, by rw [← rep_raw]; exact h⟩)

theorem pv_provable (σ : SetTheorySentence) :
    (∃ n, pvR n [rf σ] = true) ↔ Entailment.Provable 𝗭𝗙𝗖 σ := by
  rw [← bounded_iff_provable]
  have h : ([Rewriting.emb σ] : List (Proposition ℒₛₑₜ)).map rf = [rf σ] := by
    simp only [List.map_cons, List.map_nil, rf_emb]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, bounded_of_pv n [Rewriting.emb σ] (h ▸ hn)⟩
  · rintro ⟨n, hn⟩; exact ⟨n, h ▸ pv_of_bounded hn [Rewriting.emb σ] rfl⟩

end PartL

section PartD

/-! The routines that build the halting sentence. -/
--PREV: t_v0 t_v1 t_v2 t_v3 t_v4 t_v5 t_v6 t_v7 t_add t_l1 t_l2 t_l3 t_neg t_fal t_fex t_fand t_for t_top t_ucl t_E t_M t_at t_ren1 t_ren2 t_ren3 t_lift t_imp t_iff t_nM t_ball t_bex t_exu t_emp t_ne t_subs t_suc t_NF1 t_NF2 t_G0 t_G1 t_G2 t_G20 t_num
def conjR : List RF → RF | [] => .const true | h :: t => .bin true h (conjR t)
theorem t_conj (a : List RF) : q_conj (lq (a.map fq)) = fq (conjR a) := by
  induction a with
  | nil => rw [e_conj]; simp only [List.map_nil, r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_top]; rfl
  | cons h a ih => rw [e_conj]; simp only [List.map_cons, r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, ih, t_fand]; rfl
def fnG (g : ℕ → ℕ) (d : ℕ) : RT → RT
  | .bound n => if n < d then .bound n else .bound (d + g (n-d))
  | .free n => .free n
theorem t_renf (g : Q) (g' : ℕ → ℕ) (h : ∀ n, g (nq n) = nq (g' n)) (f : RF) :
    q_renf g (fq f) = fq (rwR (fnG g') 0 f) := by
  rw [e_renf]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons]
  refine t_rw _ _ (fun d t => ?_) 0 f
  cases t <;> simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, r_bd, r_fr, t_bd, t_lt, t_sbn, h, t_add, ite_q] <;> rfl
def cs (i : ℕ) (g : ℕ → ℕ) : ℕ → ℕ | 0 => i | q+1 => g q
def psisR (g : ℕ → ℕ) (i : ℕ) : List RF → List RF
  | [] => []
  | h :: t => rwR (fnG (cs i g)) 0 h :: psisR g (i+1) t
theorem t_psis (g : Q) (g' : ℕ → ℕ) (h : ∀ n, g (nq n) = nq (g' n)) (n : Q) (i : ℕ) (a : List RF) :
    q_psis g n (nq i) (lq (a.map fq)) = lq ((psisR g' i a).map fq) := by
  induction a generalizing i with
  | nil => rw [e_psis]; simp only [List.map_nil, r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons]; rfl
  | cons x a ih =>
    rw [e_psis]; simp only [List.map_cons, r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, ih]
    rw [t_renf _ (cs i g')]
    · rfl
    · intro n; cases n <;> simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, h] <;> rfl
def R.NF (f : RF) (a : List RF) : RF :=
  falN a.length (R.imp (conjR (psisR (fun q => q + a.length) 0 a)) f)
def R.NG (f : RF) (a : List RF) : RF :=
  falN a.length (R.imp (conjR (psisR (fun q => q + a.length + 1) 0 a))
    (rwR (fnG (cs a.length fun q => q)) 0 f))
theorem t_NF (f : RF) (a : List RF) : q_NF (fq f) (lq (a.map fq)) = fq (R.NF f a) := by
  rw [e_NF]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_len, List.length_map]
  rw [t_psis _ (fun q => q + a.length), t_conj, t_imp, t_itr]
  · rfl
  · intro n; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_add]
theorem t_NG (f : RF) (a : List RF) : q_NG (fq f) (lq (a.map fq)) = fq (R.NG f a) := by
  rw [e_NG]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_len, List.length_map]
  rw [t_psis _ (fun q => q + a.length + 1), t_conj, t_renf _ (cs a.length fun q => q), t_imp, t_itr]
  · rfl
  · intro n; cases n <;> simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons] <;> rfl
  · intro n; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_add]
theorem t_NF1 (f a : RF) : q_NF (fq f) (lq [fq a]) = fq (R.NF f [a]) := t_NF f [a]
theorem t_NF2 (f a b : RF) : q_NF (fq f) (lq [fq a, fq b]) = fq (R.NF f [a, b]) := t_NF f [a, b]
def R.G0 (f : RF) := R.NG f []
def R.G1 (f a : RF) := R.NG f [a]
def R.G2 (f a b : RF) := R.NG f [a, b]
theorem t_G0 (f : RF) : q_G0 (fq f) = fq (R.G0 f) := by
  rw [e_G0]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons]; exact t_NG f []
theorem t_G1 (f a : RF) : q_G1 (fq f) (fq a) = fq (R.G1 f a) := by
  rw [e_G1]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_l1]; exact t_NG f [a]
theorem t_G2 (f a b : RF) : q_G2 (fq f) (fq a) (fq b) = fq (R.G2 f a b) := by
  rw [e_G2]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_l2]; exact t_NG f [a, b]
theorem t_G20 : True := trivial
def R.num : ℕ → RF | 0 => R.emp | n+1 => R.G1 R.suc (R.num n)
theorem t_num (n : ℕ) : q_num (nq n) = fq (R.num n) := by
  induction n with
  | zero => rw [e_num]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_emp]; rfl
  | succ n ih => rw [e_num]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_suc, ih, t_G1]; rfl
def R.V (n : ℕ) : RF := open R in E 0 n
theorem t_V (n : ℕ) : q_V (nq n) = fq (R.V n) := by
  rw [e_V]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num]; rfl
def R.fE (a : RF) (b : RF) : RF := open R in fal (imp a (fal (imp (lift b) (E 1 0))))
theorem t_fE (a : RF) (b : RF) : q_fE (fq a) (fq b) = fq (R.fE a b) := by
  rw [e_fE]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V]; rfl
def R.fM (a : RF) (b : RF) : RF := open R in fal (imp a (fal (imp (lift b) (M 1 0))))
theorem t_fM (a : RF) (b : RF) : q_fM (fq a) (fq b) = fq (R.fM a b) := by
  rw [e_fM]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE]; rfl
def R.fN (a : RF) (b : RF) : RF := open R in fal (imp a (fal (imp (lift b) (neg (E 1 0)))))
theorem t_fN (a : RF) (b : RF) : q_fN (fq a) (fq b) = fq (R.fN a b) := by
  rw [e_fN]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM]; rfl
def R.fnM (a : RF) (b : RF) : RF := open R in fal (imp a (fal (imp (lift b) (nM 1 0))))
theorem t_fnM (a : RF) (b : RF) : q_fnM (fq a) (fq b) = fq (R.fnM a b) := by
  rw [e_fnM]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN]; rfl
def R.fB (a : RF) (f : RF) : RF := open R in fal (imp a (ball 0 f))
theorem t_fB (a : RF) (f : RF) : q_fB (fq a) (fq f) = fq (R.fB a f) := by
  rw [e_fB]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN, t_fnM]; rfl
def R.fX (a : RF) (f : RF) : RF := open R in fal (imp a (bex 0 f))
theorem t_fX (a : RF) (f : RF) : q_fX (fq a) (fq f) = fq (R.fX a f) := by
  rw [e_fX]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN, t_fnM, t_fB]; rfl
def R.dbl : RF := open R in fal (iff (M 0 1) (for_ (E 0 2) (E 0 3)))
theorem t_dbl : q_dbl = fq (R.dbl) := by
  rw [e_dbl]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN, t_fnM, t_fB, t_fX]; rfl
def R.sng : RF := open R in ren (l3 0 1 1) dbl
theorem t_sng : q_sng = fq (R.sng) := by
  rw [e_sng]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN, t_fnM, t_fB, t_fX, t_dbl]; rfl
def R.sU : RF := open R in fal (iff (M 0 1) (bex 2 (M 1 0)))
theorem t_sU : q_sU = fq (R.sU) := by
  rw [e_sU]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN, t_fnM, t_fB, t_fX, t_dbl, t_sng]; rfl
def R.un : RF := open R in fal (imp (ren (l3 0 2 3) dbl) (ren (l2 1 0) sU))
theorem t_un : q_un = fq (R.un) := by
  rw [e_un]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN, t_fnM, t_fB, t_fX, t_dbl, t_sng, t_sU]; rfl
def R.ins : RF := open R in fal (imp (ren (l2 0 2) sng) (ren (l3 1 0 3) un))
theorem t_ins : q_ins = fq (R.ins) := by
  rw [e_ins]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN, t_fnM, t_fB, t_fX, t_dbl, t_sng, t_sU, t_un]; rfl
def R.sI : RF := open R in fal (iff (M 0 1) (fand (ren (l1 2) ne) (ball 2 (M 1 0))))
theorem t_sI : q_sI = fq (R.sI) := by
  rw [e_sI]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN, t_fnM, t_fB, t_fX, t_dbl, t_sng, t_sU, t_un, t_ins]; rfl
def R.kp : RF := open R in fal (imp (ren (l2 0 2) sng) (fal (imp (ren (l3 0 3 4) dbl) (ren (l3 2 1 0) dbl))))
theorem t_kp : q_kp = fq (R.kp) := by
  rw [e_kp]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN, t_fnM, t_fB, t_fX, t_dbl, t_sng, t_sU, t_un, t_ins, t_sI]; rfl
def R.p1 : RF := open R in fal (imp (ren (l2 0 2) sI) (ren (l2 1 0) sU))
theorem t_p1 : q_p1 = fq (R.p1) := by
  rw [e_p1]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN, t_fnM, t_fB, t_fX, t_dbl, t_sng, t_sU, t_un, t_ins, t_sI, t_kp]; rfl
def R.p2 : RF := open R in fal (imp (ren (l2 0 2) sU) (fal (imp (ren (l2 0 3) sI) (fal (imp (fal (iff (M 0 1) (fand (M 0 3) (imp (M 0 2) (E 3 2))))) (ren (l2 3 0) sU))))))
theorem t_p2 : q_p2 = fq (R.p2) := by
  rw [e_p2]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN, t_fnM, t_fB, t_fX, t_dbl, t_sng, t_sU, t_un, t_ins, t_sI, t_kp, t_p1]; rfl
def R.prod : RF := open R in fal (iff (M 0 1) (bex 2 (bex 4 (ren (l3 2 1 0) kp))))
theorem t_prod : q_prod = fq (R.prod) := by
  rw [e_prod]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN, t_fnM, t_fB, t_fX, t_dbl, t_sng, t_sU, t_un, t_ins, t_sI, t_kp, t_p1, t_p2]; rfl
def R.ind : RF := open R in fand (fal (imp (ren (l1 0) emp) (M 0 1))) (ball 0 (fal (imp (ren (l2 0 1) suc) (M 0 2))))
theorem t_ind : q_ind = fq (R.ind) := by
  rw [e_ind]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN, t_fnM, t_fB, t_fX, t_dbl, t_sng, t_sU, t_un, t_ins, t_sI, t_kp, t_p1, t_p2, t_prod]; rfl
def R.om : RF := open R in fal (iff (M 0 1) (fal (imp (ren (l1 0) ind) (M 1 0))))
theorem t_om : q_om = fq (R.om) := by
  rw [e_om]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN, t_fnM, t_fB, t_fX, t_dbl, t_sng, t_sU, t_un, t_ins, t_sI, t_kp, t_p1, t_p2, t_prod, t_ind]; rfl
def R.rng : RF := open R in fal (iff (fM (V 1) (V 2)) (fex (fM (G2 kp (V 1) (V 2)) (V 4))))
theorem t_rng : q_rng = fq (R.rng) := by
  rw [e_rng]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN, t_fnM, t_fB, t_fX, t_dbl, t_sng, t_sU, t_un, t_ins, t_sI, t_kp, t_p1, t_p2, t_prod, t_ind, t_om]; rfl
def R.fun_ : RF := open R in fal (iff (fM (V 1) (V 2)) (fand (NF subs (l2 (V 1) (G2 prod (V 4) (V 3)))) (fB (V 4) (exu (fM (G2 kp (V 2) (V 1)) (V 4))))))
theorem t_fun : q_fun = fq (R.fun_) := by
  rw [e_fun]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN, t_fnM, t_fB, t_fX, t_dbl, t_sng, t_sU, t_un, t_ins, t_sI, t_kp, t_p1, t_p2, t_prod, t_ind, t_om, t_rng]; rfl
def R.isf : RF := open R in fex (fex (fM (V 3) (G2 fun_ (V 1) (V 2))))
theorem t_isf : q_isf = fq (R.isf) := by
  rw [e_isf]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN, t_fnM, t_fB, t_fX, t_dbl, t_sng, t_sU, t_un, t_ins, t_sI, t_kp, t_p1, t_p2, t_prod, t_ind, t_om, t_rng, t_fun]; rfl
def R.val : RF := open R in fal (iff (fM (V 1) (V 2)) (fand (fM (V 1) (G1 sU (G1 rng (V 3)))) (fex (fand (fM (V 2) (V 1)) (fM (G2 kp (V 5) (V 1)) (V 4))))))
theorem t_val : q_val = fq (R.val) := by
  rw [e_val]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN, t_fnM, t_fB, t_fX, t_dbl, t_sng, t_sU, t_un, t_ins, t_sI, t_kp, t_p1, t_p2, t_prod, t_ind, t_om, t_rng, t_fun, t_isf]; rfl
def R.orb : RF := open R in fand (NF isf (l1 (V 2))) (fal (iff (fM (V 1) (V 2)) (fal (imp (fand (fM (V 5) (V 1)) (fB (V 1) (fM (G2 val (V 6) (V 1)) (V 3)))) (fM (V 2) (V 1))))))
theorem t_orb : q_orb = fq (R.orb) := by
  rw [e_orb]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN, t_fnM, t_fB, t_fX, t_dbl, t_sng, t_sU, t_un, t_ins, t_sI, t_kp, t_p1, t_p2, t_prod, t_ind, t_om, t_rng, t_fun, t_isf, t_val]; rfl
def R.n0 : RF := open R in G0 emp
theorem t_n0 : q_n0 = fq (R.n0) := by
  rw [e_n0]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN, t_fnM, t_fB, t_fX, t_dbl, t_sng, t_sU, t_un, t_ins, t_sI, t_kp, t_p1, t_p2, t_prod, t_ind, t_om, t_rng, t_fun, t_isf, t_val, t_orb]; rfl
def R.n1 : RF := open R in G0 (num 1)
theorem t_n1 : q_n1 = fq (R.n1) := by
  rw [e_n1]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN, t_fnM, t_fB, t_fX, t_dbl, t_sng, t_sU, t_un, t_ins, t_sI, t_kp, t_p1, t_p2, t_prod, t_ind, t_om, t_rng, t_fun, t_isf, t_val, t_orb, t_n0]; rfl
def R.n2 : RF := open R in G0 (num 2)
theorem t_n2 : q_n2 = fq (R.n2) := by
  rw [e_n2]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN, t_fnM, t_fB, t_fX, t_dbl, t_sng, t_sU, t_un, t_ins, t_sI, t_kp, t_p1, t_p2, t_prod, t_ind, t_om, t_rng, t_fun, t_isf, t_val, t_orb, t_n0, t_n1]; rfl
def R.int : RF := open R in fE (V 1) (G2 prod n2 (G0 om))
theorem t_int : q_int = fq (R.int) := by
  rw [e_int]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN, t_fnM, t_fB, t_fX, t_dbl, t_sng, t_sU, t_un, t_ins, t_sI, t_kp, t_p1, t_p2, t_prod, t_ind, t_om, t_rng, t_fun, t_isf, t_val, t_orb, t_n0, t_n1, t_n2]; rfl
def R.int0 : RF := open R in fE (V 1) (G2 kp n0 n0)
theorem t_int0 : q_int0 = fq (R.int0) := by
  rw [e_int0]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN, t_fnM, t_fB, t_fX, t_dbl, t_sng, t_sU, t_un, t_ins, t_sI, t_kp, t_p1, t_p2, t_prod, t_ind, t_om, t_rng, t_fun, t_isf, t_val, t_orb, t_n0, t_n1, t_n2, t_int]; rfl
def R.Z : RF := open R in G0 int
theorem t_Z : q_Z = fq (R.Z) := by
  rw [e_Z]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN, t_fnM, t_fB, t_fX, t_dbl, t_sng, t_sU, t_un, t_ins, t_sI, t_kp, t_p1, t_p2, t_prod, t_ind, t_om, t_rng, t_fun, t_isf, t_val, t_orb, t_n0, t_n1, t_n2, t_int, t_int0]; rfl
def R.cfg (n : ℕ) : RF := open R in fE (V 1) (G2 prod (G0 (num n)) (G2 prod Z (G2 fun_ n2 Z)))
theorem t_cfg (n : ℕ) : q_cfg (nq n) = fq (R.cfg n) := by
  rw [e_cfg]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN, t_fnM, t_fB, t_fX, t_dbl, t_sng, t_sU, t_un, t_ins, t_sI, t_kp, t_p1, t_p2, t_prod, t_ind, t_om, t_rng, t_fun, t_isf, t_val, t_orb, t_n0, t_n1, t_n2, t_int, t_int0, t_Z]; rfl
def R.iS : RF := open R in for_ (fand (fM (V 2) Z) (for_ (fand (fE (G1 p1 (V 2)) n0) (fE (V 1) (G2 kp n0 (G1 suc (G1 p2 (V 2)))))) (fand (fE (G1 p1 (V 2)) n1) (for_ (fand (fE (G1 p2 (V 2)) n0) (fE (V 1) (G0 int0))) (fX (G0 om) (fand (fE (G1 p2 (V 4)) (G1 suc (V 1))) (fE (V 3) (G2 kp n1 (V 1))))))))) (fand (fnM (V 2) Z) (fE (V 1) (G0 int0)))
theorem t_iS : q_iS = fq (R.iS) := by
  rw [e_iS]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN, t_fnM, t_fB, t_fX, t_dbl, t_sng, t_sU, t_un, t_ins, t_sI, t_kp, t_p1, t_p2, t_prod, t_ind, t_om, t_rng, t_fun, t_isf, t_val, t_orb, t_n0, t_n1, t_n2, t_int, t_int0, t_Z, t_cfg]; rfl
def R.iP : RF := open R in for_ (fand (fM (V 2) Z) (fand (fM (V 1) Z) (NF iS (l2 (V 2) (V 1))))) (fand (fnM (V 2) Z) (fE (V 1) (G0 int0)))
theorem t_iP : q_iP = fq (R.iP) := by
  rw [e_iP]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN, t_fnM, t_fB, t_fX, t_dbl, t_sng, t_sU, t_un, t_ins, t_sI, t_kp, t_p1, t_p2, t_prod, t_ind, t_om, t_rng, t_fun, t_isf, t_val, t_orb, t_n0, t_n1, t_n2, t_int, t_int0, t_Z, t_cfg, t_iS]; rfl
def R.sP (x : RF) (y : RF) : RF := open R in G2 kp x y
theorem t_sP (x : RF) (y : RF) : q_sP (fq x) (fq y) = fq (R.sP x y) := by
  rw [e_sP]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN, t_fnM, t_fB, t_fX, t_dbl, t_sng, t_sU, t_un, t_ins, t_sI, t_kp, t_p1, t_p2, t_prod, t_ind, t_om, t_rng, t_fun, t_isf, t_val, t_orb, t_n0, t_n1, t_n2, t_int, t_int0, t_Z, t_cfg, t_iS, t_iP]; rfl
def R.sT (x : RF) (y : RF) (z : RF) : RF := open R in sP x (sP y z)
theorem t_sT (x : RF) (y : RF) (z : RF) : q_sT (fq x) (fq y) (fq z) = fq (R.sT x y z) := by
  rw [e_sT]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN, t_fnM, t_fB, t_fX, t_dbl, t_sng, t_sU, t_un, t_ins, t_sI, t_kp, t_p1, t_p2, t_prod, t_ind, t_om, t_rng, t_fun, t_isf, t_val, t_orb, t_n0, t_n1, t_n2, t_int, t_int0, t_Z, t_cfg, t_iS, t_iP, t_sP]; rfl
def R.p12 (x : RF) : RF := open R in G1 p1 (G1 p2 x)
theorem t_p12 (x : RF) : q_p12 (fq x) = fq (R.p12 x) := by
  rw [e_p12]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN, t_fnM, t_fB, t_fX, t_dbl, t_sng, t_sU, t_un, t_ins, t_sI, t_kp, t_p1, t_p2, t_prod, t_ind, t_om, t_rng, t_fun, t_isf, t_val, t_orb, t_n0, t_n1, t_n2, t_int, t_int0, t_Z, t_cfg, t_iS, t_iP, t_sP, t_sT]; rfl
def R.p22 (x : RF) : RF := open R in G1 p2 (G1 p2 x)
theorem t_p22 (x : RF) : q_p22 (fq x) = fq (R.p22 x) := by
  rw [e_p22]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN, t_fnM, t_fB, t_fX, t_dbl, t_sng, t_sU, t_un, t_ins, t_sI, t_kp, t_p1, t_p2, t_prod, t_ind, t_om, t_rng, t_fun, t_isf, t_val, t_orb, t_n0, t_n1, t_n2, t_int, t_int0, t_Z, t_cfg, t_iS, t_iP, t_sP, t_sT, t_p12]; rfl
def R.nxt (n : ℕ) (i : RF) : RF := open R in fand (fM (V 2) (G0 (cfg n))) (fand (fM (V 1) (G0 (cfg n))) (fex (fand (fE (V 1) (G2 val (G0 i) (G2 kp (G1 p1 (V 3)) (G2 val (p22 (V 3)) (p12 (V 3)))))) (fand (fE (G1 p1 (V 2)) (G1 p1 (V 1))) (fand (for_ (fand (fE (p22 (V 1)) n0) (NF iP (l2 (p12 (V 2)) (p12 (V 3))))) (for_ (fand (fE (p22 (V 1)) n1) (fE (p12 (V 2)) (p12 (V 3)))) (fand (fE (p22 (V 1)) n2) (NF iS (l2 (p12 (V 2)) (p12 (V 3))))))) (fand (fE (G2 val (p22 (V 2)) (p12 (V 3))) (p12 (V 1))) (fB Z (imp (fN (V 1) (p12 (V 5))) (fE (G2 val (p22 (V 4)) (V 1)) (G2 val (p22 (V 5)) (V 1)))))))))))
theorem t_nxt (n : ℕ) (i : RF) : q_nxt (nq n) (fq i) = fq (R.nxt n i) := by
  rw [e_nxt]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN, t_fnM, t_fB, t_fX, t_dbl, t_sng, t_sU, t_un, t_ins, t_sI, t_kp, t_p1, t_p2, t_prod, t_ind, t_om, t_rng, t_fun, t_isf, t_val, t_orb, t_n0, t_n1, t_n2, t_int, t_int0, t_Z, t_cfg, t_iS, t_iP, t_sP, t_sT, t_p12, t_p22]; rfl
def R.stp (n : ℕ) (i : RF) : RF := open R in fal (iff (fM (V 1) (V 2)) (fX (G0 (cfg n)) (fX (G0 (cfg n)) (fand (fE (V 5) (G2 kp (V 3) (V 1))) (NF (nxt n i) (l2 (V 1) (V 3)))))))
theorem t_stp (n : ℕ) (i : RF) : q_stp (nq n) (fq i) = fq (R.stp n i) := by
  rw [e_stp]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN, t_fnM, t_fB, t_fX, t_dbl, t_sng, t_sU, t_un, t_ins, t_sI, t_kp, t_p1, t_p2, t_prod, t_ind, t_om, t_rng, t_fun, t_isf, t_val, t_orb, t_n0, t_n1, t_n2, t_int, t_int0, t_Z, t_cfg, t_iS, t_iP, t_sP, t_sT, t_p12, t_p22, t_nxt]; rfl
def R.etp : RF := open R in fand (fM (V 1) (G2 fun_ n2 Z)) (fB Z (fE (G2 val (V 3) (V 1)) n0))
theorem t_etp : q_etp = fq (R.etp) := by
  rw [e_etp]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN, t_fnM, t_fB, t_fX, t_dbl, t_sng, t_sU, t_un, t_ins, t_sI, t_kp, t_p1, t_p2, t_prod, t_ind, t_om, t_rng, t_fun, t_isf, t_val, t_orb, t_n0, t_n1, t_n2, t_int, t_int0, t_Z, t_cfg, t_iS, t_iP, t_sP, t_sT, t_p12, t_p22, t_nxt, t_stp]; rfl
def R.ini : RF := open R in fE (V 1) (G2 kp n0 (G2 kp (G0 int0) (G0 etp)))
theorem t_ini : q_ini = fq (R.ini) := by
  rw [e_ini]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, Nat.reduceAdd, t_v0, t_v1, t_v2, t_v3, t_v4, t_v5, t_v6, t_v7, t_add, t_l1, t_l2, t_l3, t_neg, t_fal, t_fex, t_fand, t_for, t_top, t_ucl, t_E, t_M, t_at, t_ren1, t_ren2, t_ren3, t_lift, t_imp, t_iff, t_nM, t_ball, t_bex, t_exu, t_emp, t_ne, t_subs, t_suc, t_NF1, t_NF2, t_G0, t_G1, t_G2, t_G20, t_num, t_V, t_fE, t_fM, t_fN, t_fnM, t_fB, t_fX, t_dbl, t_sng, t_sU, t_un, t_ins, t_sI, t_kp, t_p1, t_p2, t_prod, t_ind, t_om, t_rng, t_fun, t_isf, t_val, t_orb, t_n0, t_n1, t_n2, t_int, t_int0, t_Z, t_cfg, t_iS, t_iP, t_sP, t_sT, t_p12, t_p22, t_nxt, t_stp, t_etp]; rfl
def R.fin : List RF → RF | [] => R.emp | h :: t => R.G2 R.ins h (R.fin t)
theorem t_fin (a : List RF) : q_fin (lq (a.map fq)) = fq (R.fin a) := by
  induction a with
  | nil => rw [e_fin]; simp only [List.map_nil, r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_emp]; rfl
  | cons h a ih => rw [e_fin]; simp only [List.map_cons, r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, ih, t_ins, t_G2]; rfl
def R.te (q s : ℕ) (o : Output) : RF :=
  R.sP (R.sP (R.num q) (R.num s)) (R.sT (R.num o.1) (R.num o.2.1) (R.num o.2.2))
theorem t_te (q s : ℕ) (o : Output) : q_te (nq q) (nq s) (oq o) = fq (R.te q s o) := by
  rw [e_te]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, r_oq, t_num, t_sP, t_sT]; rfl
def enumR (i : ℕ) : List Row → List (ℕ × Row) | [] => [] | h :: t => (i, h) :: enumR (i+1) t
theorem t_enum (i : ℕ) (a : List Row) :
    q_enum (nq i) (tabq a) = lq ((enumR i a).map fun x => q_P (nq x.1) (rq x.2)) := by
  induction a generalizing i with
  | nil => rw [e_enum]; simp only [tabq, List.map_nil, r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons]; rfl
  | cons h a ih =>
    rw [e_enum]; simp only [tabq, List.map_cons, r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons]
    erw [ih]; rfl
def R.tbl (N : ℕ) (a : List Row) : RF :=
  R.fin (((enumR 0 a).flatMap fun x => [R.te x.1 0 x.2.1, R.te x.1 1 x.2.2]) ++
    [R.te N 0 (N, 0, 1), R.te N 1 (N, 1, 1)])
theorem t_tbl {N : ℕ} (hN : q_N = nq N) (a : List Row) : q_tbl (tabq a) = fq (R.tbl N a) := by
  have h3 : ∀ a b c, q_P3 (nq a) (nq b) (nq c) = oq (a, b, c) := fun _ _ _ => rfl
  rw [e_tbl]; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, t_enum, hN, t_v1, h3, t_te, t_l2]
  rw [t_bind _ (fun x : ℕ × Row => q_P (nq x.1) (rq x.2))
    (fun x => [R.te x.1 0 x.2.1, R.te x.1 1 x.2.2].map fq)]
  · rw [t_app]
    refine Eq.trans ?_ (t_fin _)
    simp only [List.map_append, List.map_flatMap]; rfl
  · intro x _; simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, r_rq, t_te, t_l2]; rfl
def R.halt (N : ℕ) (i : RF) : RF := open R in
  fX Z (fX (G2 fun_ n2 Z) (fM (G2 kp (G0 (num N)) (G2 kp (V 3) (V 1))) (G2 orb (G0 (stp (N+1) i)) (G0 ini))))
theorem t_halt {N : ℕ} (hN : q_N = nq N) (a : List Row) :
    q_halt (tabq a) = fq (R.halt N (R.tbl N a)) := by
  rw [e_halt]
  simp only [r_K, r_S, r_B, r_C, r_I, r_F, r_0, r_succ, r_nil, r_cons, r_P, r_true, r_false, t_O, t_Sc, t_nil, t_cons, hN, t_tbl hN, t_v1, t_v3, t_num, t_G0, t_G1, t_G2, t_V, t_kp, t_n2, t_Z, t_fun, t_orb,
    t_ini, t_stp, t_fM, t_fX]
  rfl

end PartD

section PartH
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Constant14

/-! The routine for the halting sentence builds the code of `halts M`. -/

theorem rf_all {ξ : Type} [EV ξ] {n : ℕ} (f : Semiformula ℒₛₑₜ ξ (n+1)) : rf (∀¹ f) = R.fal (rf f) := rfl
theorem rf_ex {ξ : Type} [EV ξ] {n : ℕ} (f : Semiformula ℒₛₑₜ ξ (n+1)) : rf (∃¹ f) = R.fex (rf f) := rfl
theorem rf_and {ξ : Type} [EV ξ] {n : ℕ} (f g : Semiformula ℒₛₑₜ ξ n) : rf (f ⋏ g) = R.fand (rf f) (rf g) := rfl
theorem rf_or {ξ : Type} [EV ξ] {n : ℕ} (f g : Semiformula ℒₛₑₜ ξ n) : rf (f ⋎ g) = R.for_ (rf f) (rf g) := rfl
theorem rf_imp {ξ : Type} [EV ξ] {n : ℕ} (f g : Semiformula ℒₛₑₜ ξ n) : rf (f 🡒 g) = R.imp (rf f) (rf g) := by
  change RF.bin false (rf (∼f)) (rf g) = _
  rw [rf_neg]; rfl
theorem rf_iff {ξ : Type} [EV ξ] {n : ℕ} (f g : Semiformula ℒₛₑₜ ξ n) : rf (f 🡘 g) = R.iff (rf f) (rf g) := by
  change RF.bin true (rf (f 🡒 g)) (rf (g 🡒 f)) = _
  rw [rf_imp, rf_imp]; rfl
theorem rf_eqop {n : ℕ} (i j : Fin n) :
    rf (Semiformula.Operator.Eq.eq.operator ![(.bvar i : Semiterm ℒₛₑₜ Empty n), .bvar j]) = R.E i.val j.val := rfl
theorem rf_memop {n : ℕ} (i j : Fin n) :
    rf (Semiformula.Operator.Mem.mem.operator ![(.bvar i : Semiterm ℒₛₑₜ Empty n), .bvar j]) = R.M i.val j.val := rfl
theorem rf_ballMem {n : ℕ} (i : Fin n) (f : Semiformula ℒₛₑₜ Empty (n+1)) :
    rf (Semiformula.ballMem (.bvar i) f) = R.ball i.val (rf f) := by
  refine (rf_all _).trans (congrArg R.fal ((rf_imp _ _).trans ?_)); rfl
theorem rf_bexMem {n : ℕ} (i : Fin n) (f : Semiformula ℒₛₑₜ Empty (n+1)) :
    rf (Semiformula.bexsMem (.bvar i) f) = R.bex i.val (rf f) := rfl
theorem rf_itr {n : ℕ} (k : ℕ) (f : Semiformula ℒₛₑₜ Empty (n+k)) : rf (allItr k f) = falN k (rf f) := by
  induction k with
  | zero => rfl
  | succ k ih => exact (ih (∀¹ f)).trans (falN_comm k (rf f))
theorem rf_conj {n k : ℕ} (v : Fin k → Semiformula ℒₛₑₜ Empty n) :
    rf (Matrix.conj v) = conjR (List.ofFn fun i => rf (v i)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ]
    exact congrArg (RF.bin true _) (ih _)
theorem QG.fn (g : ℕ → ℕ) : QG (fnG g) := by
  refine ⟨fun d => by simp [fnG], fun d i => ?_, fun _ _ => rfl⟩
  by_cases h : i < d
  · simp [fnG, h, bsh]
  · simp [fnG, h, bsh]; omega
theorem rf_fn {n k : ℕ} (f : Semiformula ℒₛₑₜ Empty n) (v : Fin n → Semiterm ℒₛₑₜ Empty k)
    (g : ℕ → ℕ) (h : ∀ i, rt (v i) = .bound (g i.val)) : rf (f ⇜ v) = rwR (fnG g) 0 (rf f) := by
  refine rf_rew (QG.fn g) f _ 0 (fun j => (h j).trans ?_) (fun _ => rfl)
  simp [fnG]
theorem psis_ofFn {k : ℕ} (g : ℕ → ℕ) (i : ℕ) (F : Fin k → RF) :
    psisR g i (List.ofFn F) = List.ofFn fun j => rwR (fnG (cs (i + j.val) g)) 0 (F j) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ, psisR, ih]
    refine congrArg₂ List.cons rfl (congrArg List.ofFn (funext fun j => ?_))
    have : i + 1 + j.val = i + j.succ.val := by simp; omega
    rw [this]
theorem rf_NF {n k : ℕ} (f : Semiformula ℒₛₑₜ Empty k) (v : Fin k → Semiformula ℒₛₑₜ Empty (n+1)) :
    rf (f.nestFormulae v) = R.NF (rf f) (List.ofFn fun i => rf (v i)) := by
  unfold Semiformula.nestFormulae R.NF
  rw [rf_itr, rf_imp, rf_conj, List.length_ofFn, psis_ofFn]
  congr 2
  · congr 1
    refine congrArg List.ofFn (funext fun i => ?_)
    refine rf_fn _ _ _ (fun j => ?_)
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [rt, cs, Fin.addCast]
    · simp [rt, cs]
  · exact rf_idv f _ (fun i => rfl)
theorem rf_NG {n k : ℕ} (f : Semiformula ℒₛₑₜ Empty (k+1)) (v : Fin k → Semiformula ℒₛₑₜ Empty (n+1)) :
    rf (f.nestFormulaeFunc v) = R.NG (rf f) (List.ofFn fun i => rf (v i)) := by
  unfold Semiformula.nestFormulaeFunc R.NG
  rw [rf_itr, rf_imp, rf_conj, List.length_ofFn, psis_ofFn]
  congr 2
  · congr 1
    refine congrArg List.ofFn (funext fun i => ?_)
    refine rf_fn _ _ _ (fun j => ?_)
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [rt, cs, Fin.addCast]
    · simp [rt, cs]; omega
  · refine rf_fn _ _ _ (fun j => ?_)
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [rt, cs]
    · simp [rt, cs, Fin.addCast]
theorem rf_g0 {n : ℕ} (f : Semiformula ℒₛₑₜ Empty 1) :
    rf (f.nestFormulaeFunc (![] : Fin 0 → Semiformula ℒₛₑₜ Empty (n+1))) = R.G0 (rf f) := rf_NG f _
theorem rf_g1 {n : ℕ} (f : Semiformula ℒₛₑₜ Empty 2) (a : Semiformula ℒₛₑₜ Empty (n+1)) :
    rf (f.nestFormulaeFunc ![a]) = R.G1 (rf f) (rf a) := rf_NG f _
theorem rf_g2 {n : ℕ} (f : Semiformula ℒₛₑₜ Empty 3) (a b : Semiformula ℒₛₑₜ Empty (n+1)) :
    rf (f.nestFormulaeFunc ![a, b]) = R.G2 (rf f) (rf a) (rf b) := rf_NG f _
theorem rf_n1 {n : ℕ} (f : Semiformula ℒₛₑₜ Empty 1) (a : Semiformula ℒₛₑₜ Empty (n+1)) :
    rf (f.nestFormulae ![a]) = R.NF (rf f) [rf a] := rf_NF f _
theorem rf_n2 {n : ℕ} (f : Semiformula ℒₛₑₜ Empty 2) (a b : Semiformula ℒₛₑₜ Empty (n+1)) :
    rf (f.nestFormulae ![a, b]) = R.NF (rf f) [rf a, rf b] := rf_NF f _

/-! Lifting commutes with nesting. -/
theorem rwR_falN (G) (d k : ℕ) (x : RF) : rwR G d (falN k x) = falN k (rwR G (d+k) x) := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih => simp only [falN, rwR, ih, Nat.add_assoc, Nat.add_comm 1 k]
theorem rwR_neg (G) (d : ℕ) (x : RF) : rwR G d x.neg = (rwR G d x).neg := by
  induction x generalizing d <;> simp_all [rwR, RF.neg]
theorem rwR_conj (G) (d : ℕ) (a : List RF) : rwR G d (conjR a) = conjR (a.map (rwR G d)) := by
  induction a with
  | nil => rfl
  | cons h t ih => simp only [conjR, rwR, ih, List.map_cons]
theorem rwR_comp {G1 G2 G3 G4 : ℕ → RT → RT} (k : ℕ)
    (h : ∀ d t, G1 (d+k) (G2 d t) = G3 d (G4 d t)) (d : ℕ) (x : RF) :
    rwR G1 (d+k) (rwR G2 d x) = rwR G3 d (rwR G4 d x) := by
  induction x generalizing d with
  | atom p r x y => simp only [rwR, h]
  | const => rfl
  | bin b x y hx hy => simp only [rwR, hx, hy]
  | binder b x hx =>
    have := hx (d+1)
    simp only [rwR]
    rw [← this]; congr 2; omega
theorem lift_psis (k i : ℕ) (a : List RF) (h : i + a.length ≤ k) :
    (psisR (fun q => q + k + 1) i a).map (rwR liftG k) =
      psisR (fun q => q + k + 1) i (a.map R.lift) := by
  induction a generalizing i with
  | nil => rfl
  | cons x a ih =>
    simp only [List.length_cons] at h
    simp only [psisR, List.map_cons, ih (i+1) (by omega)]
    congr 1
    have := rwR_comp (G1 := liftG) (G2 := fnG (cs i fun q => q + k + 1))
      (G3 := fnG (cs i fun q => q + k + 1)) (G4 := liftG) k ?_ 0 x
    · show _ = rwR (fnG (cs i fun q => q + k + 1)) 0 (rwR liftG 0 x)
      simpa only [Nat.zero_add] using this
    · intro d t
      cases t with
      | free n => rfl
      | bound n =>
        rcases lt_trichotomy n d with hn | rfl | hn
        · simp [fnG, liftG, hn, show n < d + k + 1 by omega, show n < d + 1 by omega]
        · simp [fnG, liftG, cs]; omega
        · obtain ⟨q, rfl⟩ : ∃ q, n = d + 1 + q := ⟨n - (d+1), by omega⟩
          have e1 : d + 1 + q - d = q + 1 := by omega
          have e2 : d + 1 + q + 1 - d = q + 1 + 1 := by omega
          have hL : liftG (d+k) (fnG (cs i fun q => q + k + 1) d (.bound (d + 1 + q))) =
              .bound (d + (q + 1 + k + 1)) := by
            show liftG (d+k) (if d + 1 + q < d then _ else .bound (d + cs i _ (d + 1 + q - d))) = _
            rw [if_neg (by omega), e1]
            show (if d + (q + k + 1) < d + k + 1 then _ else RT.bound (d + (q + k + 1) + 1)) = _
            rw [if_neg (by omega)]
            congr 1; omega
          have hR : liftG d (.bound (d + 1 + q)) = .bound (d + 1 + q + 1) := by
            show (if d + 1 + q < d + 1 then _ else RT.bound (d + 1 + q + 1)) = _
            rw [if_neg (by omega)]
          rw [hL, hR]
          show _ = (if d + 1 + q + 1 < d then _ else RT.bound (d + cs i _ (d + 1 + q + 1 - d)))
          rw [if_neg (by omega), e2]
          rfl
theorem lift_core (k : ℕ) (x : RF) (d : ℕ) (h : wfR (d+k+1) x = true) :
    rwR liftG (d+k) (rwR (fnG (cs k fun q => q)) d x) = rwR (fnG (cs k fun q => q)) d x := by
  have ht : ∀ d t, scT (d+k+1) t = true →
      liftG (d+k) (fnG (cs k fun q => q) d t) = fnG (cs k fun q => q) d t := by
    intro d t h
    cases t with
    | free n => rfl
    | bound n =>
      simp only [scT, decide_eq_true_iff] at h
      rcases lt_trichotomy n d with hn | rfl | hn
      · simp [fnG, liftG, hn, show n < d + k + 1 by omega]
      · simp [fnG, liftG, cs]
      · obtain ⟨q, rfl⟩ : ∃ q, n = d + 1 + q := ⟨n - (d+1), by omega⟩
        have e1 : d + 1 + q - d = q + 1 := by omega
        simp [fnG, liftG, cs, e1, show ¬ d + 1 + q < d by omega]
        omega
  induction x generalizing d with
  | atom p r x y =>
    simp only [wfR, Bool.and_eq_true] at h
    simp only [rwR, ht d x h.1, ht d y h.2]
  | const => rfl
  | bin b x y hx hy =>
    simp only [wfR, Bool.and_eq_true] at h
    simp only [rwR, hx d h.1, hy d h.2]
  | binder b x hx =>
    have := hx (d+1) (by rw [← h, wfR]; congr 1; omega)
    simp only [rwR]
    rw [show d + k + 1 = d + 1 + k by omega, this]
theorem lift_NG (f : RF) (a : List RF) (h : wfR (a.length+1) f = true) :
    R.lift (R.NG f a) = R.NG f (a.map R.lift) := by
  have e := lift_core a.length f 0 (by simpa using h)
  simp only [Nat.zero_add] at e
  unfold R.NG
  rw [R.lift, rwR_falN, List.length_map]
  simp only [R.imp, R.for_, R.neg, rwR, Nat.zero_add]
  rw [rwR_neg, rwR_conj, lift_psis _ 0 a (by omega), e]
theorem lift_G0 (f : RF) (h : wfR 1 f = true) : R.lift (R.G0 f) = R.G0 f := lift_NG f [] h
theorem lift_G1 (f a : RF) (h : wfR 2 f = true) : R.lift (R.G1 f a) = R.G1 f (R.lift a) := lift_NG f [a] h
theorem lift_G2 (f a b : RF) (h : wfR 3 f = true) :
    R.lift (R.G2 f a b) = R.G2 f (R.lift a) (R.lift b) := lift_NG f [a, b] h
theorem lift_V (n : ℕ) : R.lift (R.V (n+1)) = R.V (n+2) := rfl
theorem wf_e {n : ℕ} (f : Semiformula ℒₛₑₜ Empty n) : wfR n (rf f) = true := by
  have ht : ∀ {n} (t : Semiterm ℒₛₑₜ Empty n), scT n (rt t) = true := by
    intro n t
    rcases t with i | i | f
    · simp [rt, scT]
    · rfl
    · exact Empty.elim f
  induction f with
  | rel r v => cases r <;> simp [rf, wfR, ht]
  | nrel r v => cases r <;> simp [rf, wfR, ht]
  | _ => simp_all [rf, wfR]

/-! Closed definitions -/
theorem c_kp : rf kpair.dfn = R.kp := by decide +kernel
theorem c_p1 : rf kpair.π₁.dfn = R.p1 := by decide +kernel
theorem c_p2 : rf kpair.π₂.dfn = R.p2 := by decide +kernel
theorem c_prod : rf prod.dfn = R.prod := by decide +kernel
theorem c_ins : rf insert.dfn = R.ins := by decide +kernel
theorem c_suc : rf succ.dfn = R.suc := by decide +kernel
theorem c_suc' : rf isSucc = R.suc := c_suc
theorem c_om : rf isω = R.om := by decide +kernel
theorem c_fun : rf function.dfn = R.fun_ := by decide +kernel
theorem c_val : rf value.dfn = R.val := by decide +kernel
theorem c_orb : rf orbit = R.orb := by decide +kernel
theorem c_int : rf integers = R.int := by decide +kernel
theorem c_int0 : rf integerZero = R.int0 := by decide +kernel
theorem c_iS : rf integerSucc.dfn = R.iS := by decide +kernel
theorem c_iP : rf integerPred.dfn = R.iP := by decide +kernel
theorem c_etp : rf emptyTape = R.etp := by decide +kernel
theorem c_ini : rf initialConfig = R.ini := by decide +kernel
theorem c_num (n : ℕ) : rf (numeral n) = R.num n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [numeral, rf_g1, ih, c_suc]; rfl
theorem w_num (n : ℕ) : wfR 1 (R.num n) = true := c_num n ▸ wf_e _
theorem w_kp : wfR 3 R.kp = true := c_kp ▸ wf_e _
theorem w_p1 : wfR 2 R.p1 = true := c_p1 ▸ wf_e _
theorem w_p2 : wfR 2 R.p2 = true := c_p2 ▸ wf_e _
theorem w_prod : wfR 3 R.prod = true := c_prod ▸ wf_e _
theorem w_fun : wfR 3 R.fun_ = true := c_fun ▸ wf_e _
theorem w_val : wfR 3 R.val = true := c_val ▸ wf_e _
theorem w_int : wfR 1 R.int = true := c_int ▸ wf_e _
theorem w_suc : wfR 2 R.suc = true := c_suc ▸ wf_e _
theorem rf_v (n i : ℕ) (h : i < n) : True := trivial

theorem c_cfg (n : ℕ) : rf (configSet n) = R.cfg n := by
  unfold configSet
  simp only [rf_all, rf_imp, rf_g2, rf_g0, c_num, c_prod, c_int, c_fun, rf_eqop]
  simp only [R.cfg, R.fE, R.Z, R.n2, lift_G2, lift_G0, w_num, w_prod, w_int, w_fun]
  rfl
theorem w_cfg (n : ℕ) : wfR 1 (R.cfg n) = true := c_cfg n ▸ wf_e _

theorem c_fin (a : List (SetTheorySemisentence 1)) : rf (finiteSet a) = R.fin (a.map rf) := by
  induction a with
  | nil => rfl
  | cons h a ih => rw [finiteSet, rf_g2, ih, c_ins]; rfl
theorem c_entry (q s a b d : ℕ) : rf (transitionEntry q s a b d) = R.te q s (a, b, d) := by
  unfold transitionEntry setTriple setPair
  simp only [rf_g2, c_num, c_kp]; rfl
theorem enum_ofFn {k : ℕ} (i : ℕ) (F : Fin k → Row) :
    enumR i (List.ofFn F) = List.ofFn fun j => (i + j.val, F j) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ, enumR, ih]
    refine congrArg₂ List.cons rfl (congrArg List.ofFn (funext fun j => ?_))
    have : i + 1 + j.val = i + j.succ.val := by simp; omega
    rw [this]
theorem c_tbl {N : ℕ} [NeZero N] (M : Machine (Fin 2) (Fin N)) :
    rf (instructionTable M) = R.tbl N (encode M) := by
  unfold instructionTable transitionEntries R.tbl
  rw [c_fin, List.map_append, encode, enum_ofFn]
  congr 2
  · rw [List.map_flatten, List.map_ofFn, List.flatMap_def, List.map_ofFn]
    refine congrArg List.flatten (congrArg List.ofFn (funext fun q => ?_))
    simp only [Function.comp, List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil, c_entry,
      Nat.zero_add]
    rfl
  · simp only [List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil, c_entry]; rfl

theorem c_nxt (n : ℕ) (I : SetTheorySemisentence 1) : rf (nextConfig n I) = R.nxt n (rf I) := by
  have hI := wf_e I
  unfold nextConfig
  simp only [rf_all, rf_ex, rf_and, rf_or, rf_neg, rf_imp, rf_ballMem, rf_g2, rf_g1, rf_g0, rf_n2, c_num,
    c_cfg, c_kp, c_p1, c_p2, c_val, c_int, c_iS, c_iP, rf_eqop, rf_memop]
  simp only [R.nxt, R.fE, R.fM, R.fN, R.fB, R.Z, R.n0, R.n1, R.n2, R.p12, R.p22, lift_G2, lift_G1, lift_G0,
    lift_V, w_num, w_cfg, w_kp, w_p1, w_p2, w_val, w_int, hI, Nat.reduceAdd]
  rfl
theorem c_stp (n : ℕ) (I : SetTheorySemisentence 1) : rf (nextStep n I) = R.stp n (rf I) := by
  unfold nextStep
  simp only [rf_all, rf_ex, rf_and, rf_or, rf_iff, rf_imp, rf_bexMem, rf_g2, rf_g1, rf_g0, rf_n2, c_num,
    c_cfg, c_nxt, c_kp, rf_eqop, rf_memop]
  simp only [R.stp, R.fE, R.fM, R.fX, lift_G2, lift_G1, lift_G0,
    lift_V, w_cfg, w_kp, Nat.reduceAdd]
  rfl
theorem c_halt {N : ℕ} [NeZero N] (M : Machine (Fin 2) (Fin N)) :
    rf (halts M) = R.halt N (R.tbl N (encode M)) := by
  have w1 : wfR 1 R.ini = true := c_ini ▸ wf_e _
  have w2 : wfR 3 R.orb = true := c_orb ▸ wf_e _
  have w3 : wfR 1 (R.stp (N+1) (R.tbl N (encode M))) = true := by
    rw [← c_tbl, ← c_stp]; exact wf_e _
  unfold halts
  simp only [rf_all, rf_ex, rf_and, rf_imp, rf_bexMem, rf_g2, rf_g1, rf_g0, c_num,
    c_stp, c_tbl, c_ini, c_orb, c_int, c_fun, c_kp, rf_eqop, rf_memop]
  simp only [R.halt, R.fM, R.fX, R.Z, R.n2, lift_G2, lift_G1, lift_G0, w1, w2, w3]
  rfl

end PartH

section PartF
open Turing BusyBeaver Constant14 FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-! From weak equality to runs of the stack machine, and the main loop. -/

theorem flat_append (h : Term) (a : List Term) (x : Term) : flat h (a ++ [x]) = .mul (flat h a) x := by
  induction a generalizing h with
  | nil => rfl
  | cons y a ih => exact ih _
theorem flat_run (D : List Term) (h : Term) (a r : List Term) : Stps D (flat h a :: r) (h :: (a ++ r)) := by
  induction a generalizing h with
  | nil => exact .refl
  | cons y a ih => exact (ih (.mul h y)).tail rfl
theorem hd_run {D : List Term} {t u : Term} (h : Hd D t u) :
    ∃ x a, u = flat x a ∧ ∀ r, Stps D (t :: r) (x :: (a ++ r)) := by
  induction h with
  | app b _ ih =>
    obtain ⟨x, a, e, hh⟩ := ih
    refine ⟨x, a ++ [b], by rw [e, flat_append], fun r => sh rfl ?_⟩
    simpa using hh (b :: r)
  | k x y => exact ⟨x, [], rfl, fun r => sh rfl (sh rfl (sh rfl .refl))⟩
  | s x y z =>
    exact ⟨x, [z, .mul y z], rfl, fun r => sh rfl (sh rfl (sh rfl (sh rfl .refl)))⟩
  | @ref i t h0 =>
    refine ⟨t, [], rfl, fun r => sh ?_ .refl⟩
    simp [step, h0]
theorem inert_run {D : List Term} {i : ℕ} (hi : D[i]? = none) {t : Term} (h : Hds D t (.of (i+2))) :
    Stps D [t] [.of (i+2)] := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head h _ ih =>
    obtain ⟨x, a, rfl, hh⟩ := hd_run h
    have h1 := hh []
    have h2 := flat_run D x a []
    rcases stps_total h2 ih with h3 | h3
    · exact h1.trans h3
    · rcases Relation.ReflTransGen.cases_head h3 with h4 | ⟨c, h4, _⟩
      · rw [h4]; exact h1
      · simp [Stp, step, hi] at h4
theorem step_sbt {D : List Term} (σ : ℕ → Term) (hσ : ∀ i < D.length + 2, σ i = .of i)
    (hD : ∀ t ∈ D, sbt σ t = t) {c c' : List Term} (h : step D c = some c') :
    step D (c.map (sbt σ)) = some (c'.map (sbt σ)) := by
  unfold step at h
  split at h
  · cases h; rfl
  · cases h
    simp only [List.map_cons, sbt, hσ 0 (by omega)]; rfl
  · cases h
    simp only [List.map_cons, sbt, hσ 1 (by omega)]; rfl
  · rename_i i r
    rcases hL : D[i]? with _ | f
    · simp [hL] at h
    · simp only [hL, Option.map_some, Option.some.injEq] at h
      subst h
      have hi : i < D.length := by
        by_contra hc
        rw [List.getElem?_eq_none (by omega)] at hL; cases hL
      simp only [List.map_cons, sbt, hσ (i+2) (by omega), step, hL, Option.map_some,
        hD f (List.mem_of_getElem? hL)]
  · contradiction
theorem stps_sbt {D : List Term} (σ : ℕ → Term) (hσ : ∀ i < D.length + 2, σ i = .of i)
    (hD : ∀ t ∈ D, sbt σ t = t) {c c' : List Term} (h : Stps D c c') :
    Stps D (c.map (sbt σ)) (c'.map (sbt σ)) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (step_sbt σ hσ hD h)

def small : Term → Bool | .of i => decide (i < 167) | .mul a b => small a && small b
theorem sbt_small (σ : ℕ → Term) (hσ : ∀ i < 167, σ i = .of i) (t : Term) (h : small t = true) :
    sbt σ t = t := by
  induction t with
  | of i => exact hσ i (by simpa [small] using h)
  | mul a b ha hb =>
    simp only [small, Bool.and_eq_true] at h
    simp only [sbt, ha h.1, hb h.2]
theorem prog_len : program.length = 165 := by decide +kernel
theorem prog_small : ∀ t ∈ program, small t = true := by decide +kernel

def natT : ℕ → Term | 0 => .of 7 | n+1 => .mul (.of 8) (natT n)
theorem mk_natT (n : ℕ) : mk (natT n) = nq n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [nq, ← ih]; rfl
theorem small_natT (n : ℕ) : small (natT n) = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [natT, small, ih]

theorem stage_run (s : ℕ) (b : Bool) (h : q_stage (nq s) = bq b) (x y : Term) :
    Stps program [.of 9, natT s, x, y] [if b then x else y] := by
  let t : Term := .mul (.mul (.mul (.of 9) (natT s)) (.of 167)) (.of 168)
  have ht : mk t = mk (.of (if b then 167 else 168)) := by
    change app (app (app q_stage (mk (natT s))) (mk (.of 167))) (mk (.of 168)) = _
    rw [mk_natT, h]
    cases b
    · exact r_false _ _
    · exact r_true _ _
  have ht' := Quot.eqvGen_exact ht
  have h1 : Stps program [t] [.of (if b then 167 else 168)] := by
    cases b
    · exact inert_run (i := 166) rfl (reach_inert (i := 166) rfl ht')
    · exact inert_run (i := 165) rfl (reach_inert (i := 165) rfl ht')
  have h1' : Stps program [t] [.of 9, natT s, .of 167, .of 168] := sh rfl (sh rfl (sh rfl .refl))
  have h1'' : Stps program [.of 9, natT s, .of 167, .of 168] [.of (if b then 167 else 168)] := by
    rcases stps_total h1' h1 with h4 | h4
    · exact h4
    · rcases Relation.ReflTransGen.cases_head h4 with h5 | ⟨c, h5, _⟩
      · cases b <;> simp at h5
      · cases b <;> cases h5
  let σ : ℕ → Term := fun i => if i = 167 then x else if i = 168 then y else .of i
  have hσ : ∀ i < 167, σ i = .of i := by
    intro i hi
    simp only [σ, if_neg (show i ≠ 167 by omega), if_neg (show i ≠ 168 by omega)]
  have h2 := stps_sbt σ (D := program) (by rw [prog_len]; exact hσ)
    (fun t ht => sbt_small σ hσ t (prog_small t ht)) h1''
  have e1 : ([.of 9, natT s, .of 167, .of 168] : List Term).map (sbt σ) = [.of 9, natT s, x, y] := by
    simp only [List.map_cons, List.map_nil, sbt, sbt_small σ hσ _ (small_natT s), hσ 9 (by omega)]
    rfl
  have e2 : ([.of (if b then 167 else 168)] : List Term).map (sbt σ) = [if b then x else y] := by
    cases b <;> rfl
  rw [e1, e2] at h2
  exact h2

def loopC (s : ℕ) : List Term := [.of 3, natT s]
def accT (s : ℕ) : Term := .mul (.mul (.of 1) (.of 1)) (natT s)
def repT (s : ℕ) : Term := .mul (.mul (.mul (.of 4) (.of 3)) (.of 8)) (natT s)


def it (n : ℕ) (c : Option (List Term)) : Option (List Term) := (Option.bind · (step program))^[n] c
theorem it_add (a b : ℕ) (c) : it (a+b) c = it b (it a c) := by
  unfold it; rw [Nat.add_comm, Function.iterate_add_apply]
theorem it_none (a : ℕ) : it a none = none := by
  induction a with
  | zero => rfl
  | succ a ih => rw [Nat.add_comm, it_add]; exact ih
theorem stps_it {c c' : List Term} (h : Stps program c c') : ∃ t, it t (some c) = some c' := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ h ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨t+1, by rw [it_add, ht]; exact h⟩
theorem loop_start (s : ℕ) : it 7 (some (loopC s)) = some [.of 9, natT s, accT s, repT s] := rfl
theorem loop_acc (s : ℕ) : it 4 (some [accT s]) = none := rfl
theorem loop_rep (s : ℕ) : it 12 (some [repT s]) = some (loopC (s+1)) := rfl
theorem loop_enter : it 2 (some [.of 2]) = some (loopC 0) := rfl

open Classical in
theorem reach_loop (Rd : ℕ → Prop) (hs : ∀ s, q_stage (nq s) = bq (decide (Rd s))) (s : ℕ)
    (bad : ∀ j < s, ¬ Rd j) : ∃ t ≥ s + 2, it t (some [.of 2]) = some (loopC s) := by
  induction s with
  | zero => exact ⟨2, le_rfl, loop_enter⟩
  | succ s ih =>
    obtain ⟨t, ht, h⟩ := ih (fun j hj => bad j (by omega))
    have hr := stage_run s _ (hs s) (accT s) (repT s)
    rw [decide_eq_false (bad s (by omega))] at hr
    obtain ⟨k, hk⟩ := stps_it hr
    refine ⟨t + 7 + k + 12, by omega, ?_⟩
    rw [it_add, it_add, it_add, h, loop_start, hk]
    exact loop_rep s
open Classical in
theorem loop_stops (Rd : ℕ → Prop) (hs : ∀ s, q_stage (nq s) = bq (decide (Rd s)))
    (h : ∃ s, Rd s) : ∃ n, it (n+1) (some [.of 2]) = none := by
  obtain ⟨t, _, ht⟩ := reach_loop Rd hs (Nat.find h) (fun j hj => Nat.find_min h hj)
  have hr := stage_run _ _ (hs (Nat.find h)) (accT (Nat.find h)) (repT (Nat.find h))
  rw [decide_eq_true (Nat.find_spec h)] at hr
  obtain ⟨k, hk⟩ := stps_it hr
  refine ⟨t + 7 + k + 3, ?_⟩
  rw [show t + 7 + k + 3 + 1 = t + 7 + k + 4 by omega, it_add, it_add, it_add, ht, loop_start, hk]
  exact loop_acc _
open Classical in
theorem loop_time (Rd : ℕ → Prop) (hs : ∀ s, q_stage (nq s) = bq (decide (Rd s))) (n : ℕ)
    (h : it (n+1) (some [.of 2]) = none) : ∃ s < n, Rd s := by
  by_contra! bad
  obtain ⟨t, ht, h'⟩ := reach_loop Rd hs n bad
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show n + 1 ≤ t by omega)
  rw [it_add, h, it_none] at h'
  cases h'

theorem tm_finite (N : ℕ) [NeZero N] : Finite (Machine (Fin 2) (Fin N)) :=
  Finite.of_injective (β := Fin N → Fin 2 → Option (Option (Fin N) × Fin 2 × Bool))
    (fun M q b => (M q b).map fun x => (x.1, x.2.symbol, match x.2.dir with | .left => false | .right => true))
    (by
      intro M M' h
      funext q b
      have := congrFun (congrFun h q) b
      rcases h1 : M q b with _ | ⟨a, ⟨s, d⟩⟩ <;> rcases h2 : M' q b with _ | ⟨a', ⟨s', d'⟩⟩ <;>
        simp only [h1, h2, Option.map_some, Option.map_none, Option.some.injEq, Prod.mk.injEq,
          reduceCtorEq] at this
      · rfl
      · obtain ⟨rfl, h3, h4⟩ := this
        cases h3
        cases d <;> cases d' <;> simp at h4 <;> rfl)

end PartF

section PartZ
open Turing BusyBeaver Constant14 FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

theorem final : OMA.R_Constant14_c14_le_7910_R1_H2_R2_H2_R1.H2 := by
  classical
  have hs := t_stage t_N (fun M : Machine (Fin 2) (Fin 7910) => rf (halts M))
    (fun M => by rw [t_halt t_N, c_halt])
  have hp : ∀ M : Machine (Fin 2) (Fin 7910), (∃ r, pvR r [(rf (halts M)).neg] = true) ↔
      Entailment.Provable 𝗭𝗙𝗖 (∼halts M) := by
    intro M
    rw [← rf_neg]
    exact pv_provable _
  refine ⟨program, by decide +kernel, by decide +kernel, fun h => ?_, fun n h M => ?_⟩
  · refine loop_stops _ hs ?_
    have hex : ∀ M : Machine (Fin 2) (Fin 7910), ∃ k, M.HaltsAfter (Machine.init []) k ∨
        pvR k [(rf (halts M)).neg] = true := by
      intro M
      rcases h M with hM | hM
      · obtain ⟨n, hn⟩ := (Machine.isHalting_iff_exists_haltsAt M).mp hM
        exact ⟨n, .inl hn⟩
      · obtain ⟨n, hn⟩ := (hp M).mpr hM
        exact ⟨n, .inr hn⟩
    choose bound hb using hex
    let _ := tm_finite 7910
    obtain ⟨s, hs⟩ := Finite.exists_le bound
    refine ⟨s, fun M => ?_⟩
    rcases hb M with hM | hM
    · exact .inl (Machine.multiStep_eq_none_mono hM (Nat.succ_le_succ (hs M)))
    · exact .inr ⟨bound M, hs M, hM⟩
  · obtain ⟨s, hsn, hr⟩ := loop_time _ hs n h
    rcases hr M with hM | ⟨r, _, hM⟩
    · exact .inl ⟨s, hsn, hM⟩
    · exact .inr ((hp M).mp ⟨r, hM⟩)

end PartZ

end OMA.P_Constant14_c14_le_7910_R1_H2_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Constant14_c14_le_7910_R1_H2_R2_H2_R1.H2 :=
  OMA.P_Constant14_c14_le_7910_R1_H2_R2_H2_R1_H2.final
