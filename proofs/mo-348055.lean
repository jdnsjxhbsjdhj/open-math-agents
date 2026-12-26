import OMAStatements.S_mo_348055

namespace OMA_Helpers
open OMA.S_mo_348055

theorem flip_iff {X : Type} (B : Bikei X) (a b c d : X) :
    (c = B.und a b ∧ d = B.ovr b a) ↔ (c = B.und a d ∧ b = B.ovr d a) := by
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨(B.under_over a b).symm, (B.over_over b a).symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨(B.under_over a d).symm, (B.over_over d a).symm⟩

theorem map_iff (S X : Type) (B : Bikei X) (D : List (S × S × S × S))
    (flip : S × S × S × S → Bool) (col : S → X) :
    IsColouring B (D.map (fun x => if flip x = true then reflect x else x)) col ↔
      IsColouring B D col := by
  unfold IsColouring
  rw [List.forall_mem_map]
  refine forall₂_congr fun x _ => ?_
  by_cases h : flip x = true
  · simp only [h, if_true]
    exact (flip_iff B (col x.1) (col x.2.1) (col x.2.2.1) (col x.2.2.2)).symm
  · simp only [h]
    exact Iff.rfl

theorem square_eq : square =
    granny.map (fun x => if decide (6 ≤ x.1) = true then reflect x else x) := by
  decide

theorem col_iff {X : Type} (B : Bikei X) (col : Fin 12 → X) :
    IsColouring B square col ↔ IsColouring B granny col := by
  rw [square_eq]
  exact map_iff _ _ B granny (fun x => decide (6 ≤ x.1)) col

theorem fund_iff {X : Type} (B : Bikei X) (i : Fin 12 → X) :
    IsFundamental B square i ↔ IsFundamental B granny i := by
  unfold IsFundamental
  simp only [col_iff]

inductive T (S : Type) : Type
  | v : S → T S
  | u : T S → T S → T S
  | o : T S → T S → T S

def ev {S Y : Type} (B : Bikei Y) (col : S → Y) : T S → Y
  | .v s => col s
  | .u a b => B.und (ev B col a) (ev B col b)
  | .o a b => B.ovr (ev B col a) (ev B col b)

def st {S : Type} (D : List (S × S × S × S)) : Setoid (T S) where
  r s t := ∀ (Y : Type) (B : Bikei Y) (col : S → Y), IsColouring B D col →
    ev B col s = ev B col t
  iseqv := ⟨fun _ _ _ _ _ => rfl, fun h Y B col c => (h Y B col c).symm,
    fun h k Y B col c => (h Y B col c).trans (k Y B col c)⟩

def FB {S : Type} (D : List (S × S × S × S)) : Bikei (Quotient (st D)) where
  und := Quotient.map₂ T.u (fun _ _ h _ _ k Y B col c =>
    congrArg₂ B.und (h Y B col c) (k Y B col c))
  ovr := Quotient.map₂ T.o (fun _ _ h _ _ k Y B col c =>
    congrArg₂ B.ovr (h Y B col c) (k Y B col c))
  under_self := by rintro ⟨x⟩; exact Quotient.sound fun Y B col _ => B.under_self _
  under_over := by rintro ⟨x⟩ ⟨y⟩; exact Quotient.sound fun Y B col _ => B.under_over _ _
  over_under := by rintro ⟨x⟩ ⟨y⟩; exact Quotient.sound fun Y B col _ => B.over_under _ _
  under_under := by rintro ⟨x⟩ ⟨y⟩; exact Quotient.sound fun Y B col _ => B.under_under _ _
  over_over := by rintro ⟨x⟩ ⟨y⟩; exact Quotient.sound fun Y B col _ => B.over_over _ _
  exch_uu := by rintro ⟨x⟩ ⟨y⟩ ⟨z⟩; exact Quotient.sound fun Y B col _ => B.exch_uu _ _ _
  exch_uo := by rintro ⟨x⟩ ⟨y⟩ ⟨z⟩; exact Quotient.sound fun Y B col _ => B.exch_uo _ _ _
  exch_oo := by rintro ⟨x⟩ ⟨y⟩ ⟨z⟩; exact Quotient.sound fun Y B col _ => B.exch_oo _ _ _

theorem FB_fund {S : Type} (D : List (S × S × S × S)) :
    IsFundamental (FB D) D (fun s => Quotient.mk (st D) (T.v s)) := by
  refine ⟨fun x hx => ⟨Quotient.sound fun Y B col c => (c x hx).1,
    Quotient.sound fun Y B col c => (c x hx).2⟩, fun Y BY col c => ?_⟩
  refine ⟨Quotient.lift (ev BY col) (fun a b h => h Y BY col c), ⟨⟨?_, ?_⟩, fun s => rfl⟩, ?_⟩
  · rintro ⟨x⟩ ⟨y⟩; rfl
  · rintro ⟨x⟩ ⟨y⟩; rfl
  · rintro g ⟨⟨hu, ho⟩, hg⟩
    funext q
    obtain ⟨t⟩ := q
    change g (Quotient.mk (st D) t) = ev BY col t
    induction t with
    | v s => exact hg s
    | u a b ha hb =>
      exact (hu (Quotient.mk (st D) a) (Quotient.mk (st D) b)).trans (congrArg₂ BY.und ha hb)
    | o a b ha hb =>
      exact (ho (Quotient.mk (st D) a) (Quotient.mk (st D) b)).trans (congrArg₂ BY.ovr ha hb)

theorem comp_id {S X Y : Type} {BX : Bikei X} {BY : Bikei Y} {D : List (S × S × S × S)}
    {i : S → X} {k : S → Y} (h : IsFundamental BX D i) {f : X → Y} {g : Y → X}
    (hf : IsHom BX BY f ∧ ∀ s, f (i s) = k s) (hg : IsHom BY BX g ∧ ∀ s, g (k s) = i s)
    (x : X) : g (f x) = x := by
  have := (h.2 X BX i h.1).unique (y₁ := fun x => g (f x)) (y₂ := fun x => x)
    ⟨⟨fun a b => (congrArg g (hf.1.1 a b)).trans (hg.1.1 _ _),
      fun a b => (congrArg g (hf.1.2 a b)).trans (hg.1.2 _ _)⟩,
      fun s => (congrArg g (hf.2 s)).trans (hg.2 s)⟩
    ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ => rfl⟩
  exact congrFun this x

def K3 : Bikei (Fin 3) where
  und x y := 2 * y - x
  ovr x _ := x
  under_self := by decide
  under_over := by decide
  over_under := by decide
  under_under := by decide
  over_over := by decide
  exch_uu := by decide
  exch_uo := by decide
  exch_oo := by decide

def c3 : Fin 12 → Fin 3 := ![0, 1, 1, 2, 2, 0, 0, 1, 1, 2, 2, 0]

theorem c3_col : IsColouring K3 granny c3 := by
  unfold IsColouring granny
  simp only [List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun x hx => absurd hx List.not_mem_nil⟩ <;>
    exact ⟨rfl, rfl⟩

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_348055.main := by
  refine ⟨fun X B a b c d => flip_iff B a b c d, map_iff,
    ⟨_, FB _, _, FB_fund _, (fund_iff _ _).2 (FB_fund _)⟩, ?_, ?_⟩
  · intro X Y BX BY i k hi hk
    rw [fund_iff] at hk
    obtain ⟨f, hf, -⟩ := hi.2 Y BY k hk.1
    obtain ⟨g, hg, -⟩ := hk.2 X BX i hi.1
    exact ⟨⟨f, g, comp_id hi hf hg, comp_id hk hg hf⟩, hf.1, hf.2⟩
  · intro X B i hi
    obtain ⟨f, ⟨-, hf⟩, -⟩ := hi.2 _ K3 c3 c3_col
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    · have := congrArg f h
      rw [hf, hf] at this
      revert this
      decide
