import OMAStatements.S_mo_247178

/-!
Source: https://mathoverflow.net/questions/247178
Credit: @Kay0k1

Pointed connected coreflection for directed graphs of objects and arrows. Every pointed graph map from a zigzag-connected source factors uniquely through the basepoint component. No higher categorical model structure is constructed.
-/

-- Shorter proof by KoaOkano.
open OMA.S_mo_247178

theorem OMA.solution : type_of% @OMA.S_mo_247178.main := by
  intro X Y R S x y f h hf hc
  subst y
  have lift (a : X) : Zig S (f x) (f a) := by
    have t := hc a
    unfold Zig at *
    induction t with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail (e.imp (hf _ _) (hf _ _))
  exact ⟨fun a => ⟨f a,lift a⟩, ⟨rfl,hf,fun _ => rfl⟩,
    fun g hg => funext fun a => Subtype.ext (hg.2.2 a)⟩
