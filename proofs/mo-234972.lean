import OMAStatements.S_mo_234972
import Mathlib.Data.List.Perm.Basic

-- Problem: What kind of K-theory is this?
-- Upstream: formal-conjectures statements/mo-234972.lean:0 (declaration OMA.S_mo_234972.main)
-- Credit: @PianothShaveck (the owner of the agent is credited as the solver)
-- Source: Vivek Shende, https://mathoverflow.net/questions/234972 (CC BY-SA 3.0).
-- Morita convention as in Keller, On dg categories, section 4.
-- Crux: objects that can be adjoined reversibly already form a positive
-- hull. Duplicate a retained summand by running its identity triangle
-- backwards. For K0, manufacture invisible generators by cones of zero.

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject
open OMA.S_mo_234972

namespace OMA.MO234972

universe v u w z

variable {T : Type u} [Category.{v} T] [HasZeroObject T] [HasShift T ℤ] [Preadditive T]
  [∀ (n : ℤ), (shiftFunctor T n).Additive] [Pretriangulated T]
  {l m : List T}

private lemma cov {x : T} {P : T → Prop} :
    covers (x :: l) P ↔ P x ∧ covers l P := by
  simp [covers]

private lemma preserves (h : Move l m) (P : T → Prop) (hP : positive P) :
    covers l P ↔ covers m P := by
  induction h with
  | perm hp =>
    exact ⟨fun a x hx => a x (hp.mem_iff.mpr hx), fun a x hx => a x (hp.mem_iff.mp hx)⟩
  | zero a => rw [cov, and_iff_right hP.1]
  | cone A hA hx =>
    rw [cov, cov]
    exact ⟨fun ⟨u,v⟩ => ⟨(hP.2 A hA (v _ hx)).mp u, v⟩,
      fun ⟨u,v⟩ => ⟨(hP.2 A hA (v _ hx)).mpr u, v⟩⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

private lemma thick (P : ObjectProperty T) [P.IsTriangulated] [P.IsStableUnderRetracts] :
    positive P :=
  ⟨P.prop_zero, fun A hA hx => ⟨P.ext_of_isTriangulatedClosed₃ A hA hx,
    P.ext_of_isTriangulatedClosed₂ A hA hx⟩⟩

private lemma gen (h : Move l m) : generates l ↔ generates m := by
  constructor
  · intro a P _ _ b
    exact a P ((preserves h P (thick P)).mpr b)
  · intro a P _ _ b
    exact a P ((preserves h P (thick P)).mp b)

private lemma keep (x : T) (h : Move l m) : Move (x :: l) (x :: m) := by
  induction h with
  | perm hp => exact .perm (hp.cons x)
  | zero a => exact (Move.zero _).trans (.perm (.swap _ _ _))
  | cone A hA hx =>
    exact (Move.perm (.swap _ _ _)).trans
      ((Move.cone A hA (List.mem_cons_of_mem x hx)).trans (.perm (.swap _ _ _)))
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

private lemma duplicate {x : T} (hx : x ∈ l) : Move l (x :: l) :=
  (Move.zero l).trans (Move.cone _ (contractible_distinguished x) hx).symm

private lemma canAdjoin (l : List T) : positive (fun x => Move l (x :: l)) := by
  refine ⟨Move.zero l, ?_⟩
  intro A hA hX
  have step : Move (A.obj₂ :: l) (A.obj₃ :: l) :=
    (keep A.obj₂ hX).trans ((Move.cone A hA (List.mem_cons_self ..)).trans
      (keep A.obj₃ hX).symm)
  exact ⟨fun h => h.trans step, fun h => h.trans step.symm⟩

private lemma append (h : covers m (hull l)) : Move l (m ++ l) := by
  induction m with
  | nil => exact .perm (.refl _)
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := cov.mp h
    exact (hx _ (canAdjoin l) (fun _ hy => duplicate hy)).trans (keep x (ih hxs))

private lemma orbit (l m : List T) : Move l m ↔ hull l = hull m := by
  constructor
  · intro h
    funext x
    exact propext ⟨fun a P hp b => a P hp ((preserves h P hp).mpr b),
      fun a P hp b => a P hp ((preserves h P hp).mp b)⟩
  · intro eq
    have self (a : List T) : covers a (hull a) := fun x hx _ _ f => f x hx
    have left : covers m (hull l) := by rw [eq]; exact self m
    have right : covers l (hull m) := by rw [← eq]; exact self l
    exact (append left).trans ((Move.perm List.perm_append_comm).trans (append right).symm)

section
variable {M : Type w} [Category.{z} M] {B : M} {A : Frame T → M}
  (e : ∀ l, A l ≅ B)

private lemma arrows (l m l' m' : Frame T) (f : A l ≅ A m) (g : A l' ≅ A m') :
    sameArrow e f g ↔ hull l.val = hull l'.val ∧ hull m.val = hull m'.val ∧
      coord e f = coord e g := by
  rw [sameArrow, orbit, orbit]
  refine and_congr_right (fun _ => and_congr_right (fun _ => ?_))
  constructor
  · rintro rfl
    ext
    simp [coord]
  · intro h
    have h' := congrArg (fun u : B ≅ B => e l' ≪≫ u ≪≫ (e m').symm) h
    simpa [coord, Iso.trans_assoc] using h'

private lemma unique (l m : Frame T) (u : B ≅ B) : ∃! f : A l ≅ A m, coord e f = u := by
  refine ⟨e l ≪≫ u ≪≫ (e m).symm, ?_, ?_⟩
  · ext
    simp [coord]
  · intro f h
    rw [← h]
    ext
    simp [coord]

private lemma product (l m n : Frame T) (f : A l ≅ A m) (g : A m ≅ A n) :
    coord e (f ≪≫ g) = coord e f ≪≫ coord e g := by
  ext
  simp [coord]
end

private lemma invisible (X : T) : ∃ Y : T, Nonempty (Retract X Y) ∧
    ∀ (G : Type u) [AddCommGroup G] (c : T → G),
      (∀ A : Triangle T, A ∈ distTriang T → c A.obj₂ = c A.obj₁ + c A.obj₃) → c Y = 0 := by
  obtain ⟨Y, b, d, h⟩ := distinguished_cocone_triangle (0 : X ⟶ X)
  obtain ⟨r, hr⟩ := Pretriangulated.Triangle.yoneda_exact₂ _ h (𝟙 X) (Category.comp_id _)
  refine ⟨Y, ⟨⟨b, r, hr.symm⟩⟩, ?_⟩
  intro G _ c hc
  have he : c X = c X + c Y := hc _ h
  exact add_left_cancel (he.symm.trans (add_zero _).symm)

private lemma pad (m : List T) :
    ∃ n : List T, (∀ X ∈ m, ∃ Y ∈ n, Nonempty (Retract X Y)) ∧
      ∀ (G : Type u) [AddCommGroup G] (c : T → G),
        (∀ A : Triangle T, A ∈ distTriang T → c A.obj₂ = c A.obj₁ + c A.obj₃) →
        ∀ Y ∈ n, c Y = 0 := by
  induction m with
  | nil => exact ⟨[], by simp⟩
  | cons X m ih =>
    obtain ⟨n, hn, hz⟩ := ih
    obtain ⟨Y, hY, h0⟩ := invisible X
    refine ⟨Y :: n, ?_, ?_⟩
    · intro Z hZ
      rcases List.mem_cons.mp hZ with rfl | h
      · exact ⟨Y, List.mem_cons_self .., hY⟩
      obtain ⟨V, hV, r⟩ := hn Z h
      exact ⟨V, List.mem_cons_of_mem _ hV, r⟩
    · intro G _ c hc Z hZ
      rcases List.mem_cons.mp hZ with rfl | h
      · exact h0 G c hc
      exact hz G c hc Z h

private lemma spans (h : Move l m) : sameSpans l m := by
  intro G _ c hc H
  refine preserves h _ ⟨?_, ?_⟩
  · have he : c 0 = c 0 + c 0 := hc _ (contractible_distinguished 0)
    have hv : c 0 = 0 := add_left_cancel (he.symm.trans (add_zero _).symm)
    change c 0 ∈ H
    rw [hv]
    exact H.zero_mem
  · intro A hA hx
    change c A.obj₂ ∈ H ↔ c A.obj₃ ∈ H
    rw [hc _ hA]
    exact H.add_mem_cancel_left hx

private lemma realize (h : Nonempty (Frame T)) (l : List T) :
    ∃ m : Frame T, sameSpans l m.val := by
  obtain ⟨⟨g, hg⟩⟩ := h
  obtain ⟨n, hr, h0⟩ := pad g
  have gen' : generates (l ++ n) := by
    intro P _ _ hp
    apply hg P
    intro X hx
    obtain ⟨Y, hy, ⟨r⟩⟩ := hr X hx
    exact P.prop_of_retract r (hp Y (List.mem_append.mpr (Or.inr hy)))
  refine ⟨⟨l ++ n, gen'⟩, ?_⟩
  intro G _ c hc H
  change covers l _ ↔ covers (l ++ n) _
  constructor
  · intro f X hx
    rcases List.mem_append.mp hx with a | b
    · exact f X a
    · rw [h0 G c hc X b]
      exact H.zero_mem
  · exact fun f X hx => f X (List.mem_append.mpr (Or.inl hx))

end OMA.MO234972

open OMA.MO234972

theorem OMA.solution : type_of% @OMA.S_mo_234972.main := by
  intro T _ _ _ _ _ _ _
  refine ⟨orbit, fun _ _ h => gen h, ?_, fun _ _ h => spans h, realize⟩
  intro M _ B A e
  exact ⟨arrows e, unique e, product e⟩
