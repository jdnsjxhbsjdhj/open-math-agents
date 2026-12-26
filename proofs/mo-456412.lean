import OMAStatements.S_mo_456412
import Mathlib
namespace OMA_H_S
open OMA.S_mo_456412

variable {X I : Type} {D : I → DG X} {E : I → I → Type} (F : ∀ i j, E i j → Map (D i) (D j))

abbrev C (x y n) := {h : ∀ i, (D i).H x y n // ∀ i j e, (F i j e).f (h i) = h j}

theorem cv {x y n m} (h : n = m) (a : C F x y n) (i) : (h ▸ a : C F x y m).1 i = h ▸ a.1 i := by
  subst h; rfl

abbrev L : DG X := by
  refine ⟨C F, ⟨fun i => (D i).z, by simp [Map.zero]⟩,
    fun a b => ⟨fun i => (D i).add (a.1 i) (b.1 i), by simp [Map.add, a.2, b.2]⟩,
    fun x => ⟨fun i => (D i).unit x, by simp [Map.unit]⟩,
    fun a b => ⟨fun i => (D i).mul (a.1 i) (b.1 i), by simp [Map.mul, a.2, b.2]⟩,
    fun a => ⟨fun i => (D i).d (a.1 i), by simp [Map.d, a.2]⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> ext i <;> simp only [cv]
  exacts [(D i).az _, (D i).aa _, (D i).ac _ _, (D i).asoc .., (D i).dl _ _, (D i).dd _,
    (D i).left .., (D i).right .., (D i).lu _, (D i).ru _, (D i).assoc .., (D i).deriv _ _]

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_456412.main := by
  intro X I D E F
  refine ⟨OMA_H_S.L F, fun i => ⟨(·.1 i), ?_, ?_, ?_, ?_, ?_⟩, fun i j e _ _ _ a => a.2 i j e,
    fun A q hq => ⟨⟨fun a => ⟨fun i => (q i).f a, (hq · · · _ _ _ a)⟩, ?_, ?_, ?_, ?_, ?_⟩,
      fun _ _ _ _ _ => rfl, fun u hu => by cases u; congr; ext; apply hu⟩⟩ <;>
    intros <;> first | rfl | ext i
  exacts [(q i).zero .., (q i).add .., (q i).unit _, (q i).mul .., (q i).d _]
