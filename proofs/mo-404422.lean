import OMAStatements.S_mo_404422
import Mathlib

open Topology OMA.S_mo_404422

namespace Aux404422

variable {X Z Y T E : Type} [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace Y] [TopologicalSpace T] [TopologicalSpace E]
  (K : Collapse X Z Y T) (p : E → Y) (z : Z)

lemma eqvY : Equivalence (EqvY K p z) where
  refl a := ⟨Set.univ, isOpen_univ, trivial, fun _ _ _ _ => rfl⟩
  symm := fun ⟨W, h1, h2, h⟩ => ⟨W, h1, h2, fun y ha hb hy => (h y hb ha hy).symm⟩
  trans := by
    rintro a b c ⟨W, h1, h2, h⟩ ⟨W', h1', h2', h'⟩
    exact ⟨W ∩ W' ∩ b.V, (h1.inter h1').inter b.open_V, ⟨⟨h2, h2'⟩, b.mem⟩,
      fun y ha hc hy => (h y ha hy.2 hy.1.1).trans (h' y hy.2 hc hy.1.2)⟩

lemma eqvX : Equivalence (EqvX K p z) where
  refl a := ⟨Set.univ, isOpen_univ, trivial, fun _ _ _ _ => rfl⟩
  symm := fun ⟨W, h1, h2, h⟩ => ⟨W, h1, h2, fun y ha hb hy => (h y hb ha hy).symm⟩
  trans := by
    rintro a b c ⟨W, h1, h2, h⟩ ⟨W', h1', h2', h'⟩
    exact ⟨W ∩ W' ∩ b.U, (h1.inter h1').inter b.open_U, ⟨⟨h2, h2'⟩, b.mem⟩,
      fun y ha hc hy => (h y ha hy.2 hy.1.1).trans (h' y hy.2 hc hy.1.2)⟩

/-- tubes are cofinal among the neighbourhoods of a point of the special fibre -/
lemma tube (U : Set X) (hU : IsOpen U) (hz : K.i z ∈ U) :
    ∃ V : Set Z, IsOpen V ∧ z ∈ V ∧ ∃ d > 0, ∀ x, K.R x ∈ V → |K.rho x| < d → x ∈ U := by
  have hc : IsClosed ((fun x => (K.R x, K.rho x)) '' Uᶜ) := K.closed _ hU.isClosed_compl
  have hn : (z, (0 : ℝ)) ∈ ((fun x => (K.R x, K.rho x)) '' Uᶜ)ᶜ := by
    rintro ⟨x, hx, he⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
    obtain ⟨z', rfl⟩ := (K.rho_zero x).1 h2
    have : z' = z := (K.R_i z').symm.trans h1
    exact hx (this ▸ hz)
  obtain ⟨V, V', hV, hV', h1, h2, h3⟩ := isOpen_prod_iff.1 hc.isOpen_compl z 0 hn
  obtain ⟨d, hd, hd'⟩ := Metric.isOpen_iff.1 hV' 0 h2
  refine ⟨V, hV, h1, d, hd, fun x hx hx' => ?_⟩
  by_contra hxU
  exact h3 (Set.mk_mem_prod hx (hd' (by simpa using hx'))) ⟨x, hxU, rfl⟩

lemma tube_j {U : Set X} {V : Set Z} {d : ℝ} (h : ∀ x, K.R x ∈ V → |K.rho x| < d → x ∈ U) {y : Y} {t : T} (hy : K.r y ∈ V)
    (ht : K.h t < d) : K.j (y, t) ∈ U :=
  h _ (by rw [K.R_j]; exact hy) (by rw [K.rho_j, abs_of_pos (K.h_pos t)]; exact ht)

lemma const_on_fibre (hp : IsLocalHomeomorph p) {S : Set T} (hS : IsPreconnected S) (y : Y) (s : S → E) (hs : Continuous s)
    (hsec : ∀ t, p (s t) = y) (t t' : S) : s t = s t' := by
  have : DiscreteTopology (p '' (p ⁻¹' {y})) := by
    have : Subsingleton (p '' (p ⁻¹' {y})) :=
      Set.subsingleton_coe _ |>.2 (Set.subsingleton_singleton.anti (Set.image_preimage_subset _ _))
    infer_instance
  have : DiscreteTopology (p ⁻¹' {y}) := IsLocalHomeomorphOn.discreteTopology_of_image (f := p) fun x _ => hp x
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  let g : S → p ⁻¹' {y} := fun t => ⟨s t, hsec t⟩
  have hg : Continuous g := hs.subtype_mk _
  exact congrArg Subtype.val (PreconnectedSpace.constant ‹_› hg (x := t) (y := t'))

lemma bij (hp : IsLocalHomeomorph p) : Function.Bijective (comparison K p z) := by
  constructor
  · rintro ⟨a⟩ ⟨b⟩ hab
    have hab' : EqvX K p z (pull K p z a) (pull K p z b) := (eqvX K p z).quot_mk_eq_iff _ _ |>.1 hab
    obtain ⟨W, hW, hzW, h⟩ := hab'
    obtain ⟨V, hV, hzV, d, hd, hVd⟩ := tube K z W hW hzW
    obtain ⟨t0, ht0⟩ := (K.h_conn d hd).nonempty
    refine Quot.sound ⟨V, hV, hzV, fun y ha hb hy => ?_⟩
    exact h (y, t0) (show K.R (K.j (y, t0)) ∈ a.V by rw [K.R_j]; exact ha) (show K.R (K.j (y, t0)) ∈ b.V by rw [K.R_j]; exact hb)
      (tube_j K hVd hy ht0)
  · rintro ⟨a⟩
    obtain ⟨V, hV, hzV, d, hd, hVd⟩ := tube K z a.U a.open_U a.mem
    obtain ⟨t0, ht0⟩ := (K.h_conn d hd).nonempty
    let b : PreGermY K p z :=
      { V := V
        open_V := hV
        mem := hzV
        s := fun y => a.s ⟨(y.1, t0), tube_j K hVd y.2 ht0⟩
        cont := a.cont.comp (Continuous.subtype_mk (by fun_prop) _)
        sec := fun y => a.sec _ }
    refine ⟨Quot.mk _ b, Quot.sound ⟨K.R ⁻¹' V ∩ K.rho ⁻¹' Set.Iio d,
      (hV.preimage K.cont_R).inter (isOpen_Iio.preimage K.cont_rho), ⟨?_, ?_⟩, ?_⟩⟩
    · rw [Set.mem_preimage, K.R_i]; exact hzV
    · rw [Set.mem_preimage, (K.rho_zero _).2 ⟨z, rfl⟩]; exact hd
    · rintro ⟨y, t⟩ hq1 hq2 ⟨h1, h2⟩
      rw [Set.mem_preimage, K.R_j] at h1
      rw [Set.mem_preimage, K.rho_j] at h2
      exact const_on_fibre p hp (K.h_conn d hd).isPreconnected y (fun t : {t | K.h t < d} => a.s ⟨(y, t.1), tube_j K hVd h1 t.2⟩)
        (a.cont.comp (Continuous.subtype_mk (by fun_prop) _)) (fun t => a.sec _) ⟨t0, ht0⟩ ⟨t, h2⟩

end Aux404422

theorem OMA.solution : type_of% @OMA.S_mo_404422.main := by
  intro X Z Y T E _ _ _ _ _ K p hp z
  exact ⟨Aux404422.eqvY K p z, Aux404422.eqvX K p z, Aux404422.bij K p z hp⟩
