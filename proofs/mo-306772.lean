import OMAStatements.S_mo_306772
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_306772

theorem push_lift {D : Type} {Γ Δ : Tys} (r : Ren Γ Δ) (s : Ty) (ρ : Env D Δ) (d : Dom D s) :
    (fun t x => (ρ.push d) t (r.lift s t x)) = Env.push (fun t x => ρ t (r t x)) d := by
  funext t x
  cases x <;> rfl

theorem args_ren {D : Type} {Γ Δ : Tys} (r : Ren Γ Δ) (ρ : Env D Δ) :
    ∀ {ts : Tys} (a : Args Γ ts), (a.ren r).val ρ = a.val (fun t x => ρ t (r t x))
  | _, .nil => rfl
  | _, .cons x a => by
    show (_, _) = (_, _)
    rw [args_ren r ρ a]

theorem holds_ren {D : Type} : ∀ {Γ Δ : Tys} (r : Ren Γ Δ) (φ : Fml Γ) (ρ : Env D Δ),
    (φ.ren r).Holds ρ ↔ φ.Holds (fun t x => ρ t (r t x))
  | _, _, r, .app R a, ρ => by
    simp only [Fml.ren, Fml.Holds, args_ren]
  | _, _, _, .bot, _ => by simp only [Fml.ren, Fml.Holds]
  | _, _, r, .imp φ ψ, ρ => by
    simp only [Fml.ren, Fml.Holds, holds_ren r φ, holds_ren r ψ]
  | _, _, r, .all t φ, ρ => by
    simp only [Fml.ren, Fml.Holds, holds_ren (r.lift t) φ, push_lift]

theorem holds_neg {D : Type} {Γ : Tys} (φ : Fml Γ) (ρ : Env D Γ) :
    φ.neg.Holds ρ ↔ ¬ φ.Holds ρ := by
  simp only [Fml.neg, Fml.Holds]

theorem holds_and {D : Type} {Γ : Tys} (φ ψ : Fml Γ) (ρ : Env D Γ) :
    (φ.and ψ).Holds ρ ↔ (φ.Holds ρ ∧ ψ.Holds ρ) := by
  simp only [Fml.and, holds_neg, Fml.Holds]; tauto

theorem holds_iff {D : Type} {Γ : Tys} (φ ψ : Fml Γ) (ρ : Env D Γ) :
    (φ.iff ψ).Holds ρ ↔ (φ.Holds ρ ↔ ψ.Holds ρ) := by
  simp only [Fml.iff, holds_and, Fml.Holds]; tauto

theorem holds_ex {D : Type} {Γ : Tys} (t : Ty) (φ : Fml (.cons t Γ)) (ρ : Env D Γ) :
    (Fml.ex t φ).Holds ρ ↔ ∃ d, φ.Holds (ρ.push d) := by
  simp only [Fml.ex, holds_neg, Fml.Holds, not_forall, not_not]

def pushN {D : Type} {Γ : Tys} : (ts : Tys) → Env D Γ → Doms D ts → Env D (extend ts Γ)
  | .nil, ρ, _ => ρ
  | .cons _ ts, ρ, ds => (pushN ts ρ ds.2).push ds.1

theorem holds_alls {D : Type} {Γ : Tys} : ∀ (ts : Tys) (φ : Fml (extend ts Γ)) (ρ : Env D Γ),
    (alls ts φ).Holds ρ ↔ ∀ ds : Doms D ts, φ.Holds (pushN ts ρ ds)
  | .nil, _, _ => ⟨fun h _ => h, fun h => h ()⟩
  | .cons t ts, φ, ρ => by
    refine (holds_alls ts (.all t φ) ρ).trans ?_
    exact ⟨fun h ds => h ds.2 ds.1, fun h ds d => h (d, ds)⟩

theorem pushN_upN {D : Type} {Γ : Tys} : ∀ (ts : Tys) (ρ : Env D Γ) (ds : Doms D ts) (t : Ty)
    (x : Var Γ t), pushN ts ρ ds t (upN ts t x) = ρ t x
  | .nil, _, _, _, _ => rfl
  | .cons _ ts, ρ, ds, t, x => pushN_upN ts ρ ds.2 t x

theorem pushN_liftN {D : Type} {Γ Δ : Tys} (r : Ren Γ Δ) (ρ : Env D Δ) :
    ∀ (ts : Tys) (ds : Doms D ts),
    (fun t x => pushN ts ρ ds t (liftN r ts t x)) = pushN ts (fun t x => ρ t (r t x)) ds
  | .nil, _ => rfl
  | .cons s ts, ds => by
    refine (push_lift (liftN r ts) s (pushN ts ρ ds.2) ds.1).trans ?_
    rw [pushN_liftN r ρ ts ds.2]
    rfl

theorem vars_val {D : Type} {Γ : Tys} (ρ : Env D Γ) : ∀ (ts : Tys) (ds : Doms D ts),
    (vars ts).val (pushN ts ρ ds) = ds
  | .nil, _ => rfl
  | .cons s ts, ds =>
    Prod.ext rfl ((args_ren (up _ s) (pushN (.cons s ts) ρ ds) (vars ts)).trans
      (vars_val ρ ts ds.2))

theorem holds_comp {D : Type} {Γ : Tys} (ts : Tys) (φ : Fml (extend ts Γ)) (ρ : Env D Γ) :
    (comprehension ts φ).Holds ρ := by
  unfold comprehension
  rw [holds_ex]
  refine ⟨(fun ds => φ.Holds (pushN ts ρ ds) : Doms D ts → Prop), ?_⟩
  rw [holds_alls]
  intro ds
  rw [holds_iff, holds_ren, pushN_liftN]
  simp only [Fml.Holds]
  rw [pushN_upN, vars_val]
  exact Iff.rfl

theorem sound {Γ : Tys} {T : Set (Fml Γ)} {φ : Fml Γ} (h : Prf T φ) :
    ∀ (D : Type) [Nonempty D] (ρ : Env D Γ), (∀ ψ ∈ T, ψ.Holds ρ) → φ.Holds ρ := by
  induction h with
  | hyp h => exact fun D _ ρ hT => hT _ h
  | impI _ ih =>
    intro D _ ρ hT
    simp only [Fml.Holds]
    intro h
    refine ih D ρ ?_
    rintro ψ (rfl | hψ)
    · exact h
    · exact hT _ hψ
  | impE _ _ ih1 ih2 =>
    intro D _ ρ hT
    have := ih1 D ρ hT
    simp only [Fml.Holds] at this
    exact this (ih2 D ρ hT)
  | dne _ ih =>
    intro D _ ρ hT
    have := ih D ρ hT
    rw [holds_neg, holds_neg, not_not] at this
    exact this
  | allI _ ih =>
    intro D _ ρ hT
    simp only [Fml.Holds]
    intro d
    refine ih D _ ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    rw [holds_ren]
    exact hT ψ hψ
  | allE y _ ih =>
    intro D _ ρ hT
    have := ih D ρ hT
    simp only [Fml.Holds] at this
    rw [holds_ren]
    have e : (fun t x => ρ t (point y t x)) = ρ.push (ρ _ y) := by
      funext t x
      cases x <;> rfl
    rw [e]
    exact this _
  | nonempty _ ih =>
    intro D hD ρ hT
    have d : D := Classical.choice hD
    have := ih D (ρ.push (s := .i) d) (by
      rintro _ ⟨ψ, hψ, rfl⟩
      rw [holds_ren]
      exact hT ψ hψ)
    rw [holds_ren] at this
    exact this
  | comp ts φ => exact fun D _ ρ _ => holds_comp ts φ ρ

mutual
theorem finDom : ∀ t : Ty, Finite (Dom Unit t)
  | .i => (inferInstance : Finite Unit)
  | .rel ts => by
    have := finDoms ts
    exact (inferInstance : Finite (Doms Unit ts → Prop))
theorem finDoms : ∀ ts : Tys, Finite (Doms Unit ts)
  | .nil => (inferInstance : Finite Unit)
  | .cons t ts => by
    have := finDom t
    have := finDoms ts
    exact (inferInstance : Finite (Dom Unit t × Doms Unit ts))
end

def R {Γ : Tys} (r : Var Γ (.rel (.cons .i (.cons .i .nil)))) (x y : Var Γ .i) : Fml Γ :=
  .app r (.cons x (.cons y .nil))

def A : Fml binary :=
  .and (.all .i (.neg (R (.succ .zero) .zero .zero)))
    (.and (.all .i (.all .i (.all .i (.imp (R (.succ (.succ (.succ .zero))) (.succ (.succ .zero)) (.succ .zero))
      (.imp (R (.succ (.succ (.succ .zero))) (.succ .zero) .zero)
        (R (.succ (.succ (.succ .zero))) (.succ (.succ .zero)) .zero))))))
      (.all .i (.ex .i (R (.succ (.succ .zero)) (.succ .zero) .zero))))

def rl {D : Type} (ρ : Env D binary) (x y : D) : Prop :=
  (show Doms D (.cons .i (.cons .i .nil)) → Prop from ρ _ .zero) (x, y, ())

theorem holds_A {D : Type} (ρ : Env D binary) : A.Holds ρ ↔
    ((∀ x, ¬ rl ρ x x) ∧ (∀ x y z, rl ρ x y → rl ρ y z → rl ρ x z) ∧ ∀ x, ∃ y, rl ρ x y) := by
  unfold A
  simp only [holds_and, holds_neg, holds_ex, Fml.Holds]
  exact Iff.rfl

end OMA_Helpers

open OMA.S_mo_306772 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_306772.main := by
  refine ⟨fun T φ h => sound h, ⟨fun h => ?_, finDom⟩, A, ?_, ?_, fun h => ?_⟩
  · have := sound h Unit (fun _ x => nomatch x) (by simp)
    simp only [Fml.Holds] at this
  · simp [A, R, Fml.and, Fml.neg, Fml.ex, Fml.FirstOrder]
  · intro D _ ρ h
    obtain ⟨h1, h2, h3⟩ := (holds_A ρ).1 h
    by_contra hf
    have : Finite D := not_infinite_iff_finite.1 hf
    let s : D → D → Prop := fun x y => rl ρ y x
    haveI : IsTrans D s := ⟨fun a b c hab hbc => h2 _ _ _ hbc hab⟩
    haveI : Std.Irrefl s := ⟨h1⟩
    have wf : WellFounded s := Finite.wellFounded_of_trans_of_irrefl s
    obtain ⟨m, -, hm⟩ := wf.has_min Set.univ Set.univ_nonempty
    obtain ⟨y, hy⟩ := h3 m
    exact hm y trivial hy
  · let ρ : Env ℕ binary := Env.push (Γ := .nil) (s := .rel (.cons .i (.cons .i .nil)))
      (fun _ x => nomatch x)
      (fun p : ℕ × ℕ × Unit => p.1 < p.2.1)
    have := sound h ℕ ρ ?_
    · simp only [Fml.Holds] at this
    · rintro ψ rfl
      refine (holds_A ρ).2 ⟨fun x => lt_irrefl (α := ℕ) x, fun x y z => lt_trans (α := ℕ),
        fun x => ⟨Nat.succ x, Nat.lt_succ_self x⟩⟩
