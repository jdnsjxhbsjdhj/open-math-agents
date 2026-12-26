import OMAStatements.S_mo_383070

open OMA.S_mo_383070

namespace OMA.MO383070

universe u

variable {S : Type u} {L : Signature S} {A B : Alg L}

private def evalShape {V : S → Type u} (v : ∀ s, V s → Option (A.car s)) :
    ∀ {s}, Term L V s → A.car s → Prop
  | _, .var i, z => v _ i = some z
  | _, .app o t, z => ∃ a, (∀ i, Eval A v (t i) (a i)) ∧ A.graph o a z
  | _, .guard a b t, z => ∃ w, Eval A v a w ∧ Eval A v b w ∧ Eval A v t z

private theorem eval_shape {V : S → Type u} {v : ∀ s, V s → Option (A.car s)}
    {s : S} {t : Term L V s} {z : A.car s} (h : Eval A v t z) :
    evalShape v t z := by
  cases h with
  | var h => exact h
  | app ha hg => exact ⟨_, ha, hg⟩
  | guard ha hb ht => exact ⟨_, ha, hb, ht⟩

private theorem recordEval {V : S → Type u} {v : ∀ s, V s → Option (A.car s)}
    {s : S} {t : Term L V s} {x : A.car s} (h : Eval A v t x) :
    ∃ D : List (Fact A), ∀ (B : Alg L) (p : ∀ r, A.car r → Option (B.car r)),
      (∀ d ∈ D, Respects p d) →
      ∃ z, p s x = some z ∧ Eval B (fun r i => (v r i).bind (p r)) t z := by
  classical
  induction h with
  | @var r i x hv =>
    refine ⟨[.point x], ?_⟩
    intro B p hp
    obtain ⟨z, hz⟩ := hp (.point x) (by simp)
    exact ⟨z, hz, .var (by simpa [hv] using hz)⟩
  | @app o t x y ha hg ih =>
    choose D hD using ih
    refine ⟨.row o x y hg :: (List.ofFn D).flatten, ?_⟩
    intro B p hp
    obtain ⟨a, b, hpa, hpb, hgraph⟩ := hp (.row o x y hg) (by simp)
    refine ⟨b, hpb, .app (x := a) ?_ hgraph⟩
    intro i
    obtain ⟨z, hz, heval⟩ := hD i B p (fun d hd =>
      hp d (List.mem_cons_of_mem _ (List.mem_flatten.mpr
        ⟨D i, List.mem_ofFn.mpr ⟨i, rfl⟩, hd⟩)))
    have heq := Option.some.inj (hz.symm.trans (hpa i))
    exact heq ▸ heval
  | guard ha hb ht iha ihb iht =>
    obtain ⟨D₁, h₁⟩ := iha
    obtain ⟨D₂, h₂⟩ := ihb
    obtain ⟨D₃, h₃⟩ := iht
    refine ⟨D₁ ++ D₂ ++ D₃, ?_⟩
    intro B p hp
    obtain ⟨a, hpa, ea⟩ := h₁ B p (fun d hd => hp d (by simp [hd]))
    obtain ⟨b, hpb, eb⟩ := h₂ B p (fun d hd => hp d (by simp [hd]))
    obtain ⟨c, hpc, ec⟩ := h₃ B p (fun d hd => hp d (by simp [hd]))
    have heq := Option.some.inj (hpa.symm.trans hpb)
    exact ⟨c, hpc, .guard ea (heq.symm ▸ eb) ec⟩

private def addGuard {s : S} (t : Term L A.car s) : Fact A → Term L A.car s
  | .point x => .guard (.var x) (.var x) t
  | .row o x y _ => .guard (.app o (fun i => .var (x i))) (.var y) t

private theorem eval_guard {s : S} {t : Term L A.car s}
    (p : ∀ r, A.car r → Option (B.car r)) (d : Fact A) (z : B.car s) :
    Eval B p (addGuard t d) z ↔ Respects p d ∧ Eval B p t z := by
  cases d with
  | point x =>
    constructor
    · intro h
      cases h with
      | guard hx _ ht =>
        cases hx with
        | var hp => exact ⟨⟨_, hp⟩, ht⟩
    · rintro ⟨⟨_, hp⟩, ht⟩
      exact .guard (.var hp) (.var hp) ht
  | row o x y h =>
    constructor
    · intro e
      obtain ⟨b, h₁, h₂, ht⟩ := eval_shape e
      obtain ⟨a, ha, hg⟩ := eval_shape h₁
      exact ⟨⟨a, b, fun i => eval_shape (ha i), eval_shape h₂, hg⟩, ht⟩
    · rintro ⟨⟨a, b, ha, hb, hg⟩, ht⟩
      exact .guard (.app (fun i => .var (ha i)) hg) (.var hb) ht

private theorem eval_diagram {s : S} (x : A.car s) (D : List (Fact A))
    (p : ∀ r, A.car r → Option (B.car r)) (z : B.car s) :
    Eval B p (D.foldr (fun d t => addGuard t d) (.var x)) z ↔
      (∀ d ∈ D, Respects p d) ∧ p s x = some z := by
  induction D with
  | nil =>
    simp only [List.foldr_nil, List.not_mem_nil, false_implies, implies_true, true_and]
    exact ⟨fun | .var h => h, Eval.var⟩
  | cons d D ih =>
    simp only [List.foldr_cons, eval_guard, ih, List.mem_cons, forall_eq_or_imp, and_assoc]

private theorem satisfies_of_separated (K : Alg L → Prop) (hA : Separated K A)
    (e : Law L) (he : ∀ B, K B → Satisfies B e) : Satisfies A e := by
  intro v x y hx hy
  by_contra hne
  obtain ⟨D₁, h₁⟩ := recordEval hx
  obtain ⟨D₂, h₂⟩ := recordEval hy
  obtain ⟨B, hB, p, a, b, hp, ha, hb, hab⟩ := hA (D₁ ++ D₂) e.s x y hne
  obtain ⟨a', ha', ea⟩ := h₁ B p (fun d hd => hp d (by simp [hd]))
  obtain ⟨b', hb', eb⟩ := h₂ B p (fun d hd => hp d (by simp [hd]))
  have heq := he B hB _ _ _ ea eb
  exact hab ((Option.some.inj (ha.symm.trans ha')).trans
    (heq.trans (Option.some.inj (hb'.symm.trans hb))))

private theorem separated_of_satisfies (K : Alg L → Prop)
    (hA : ∀ e : Law L, (∀ B, K B → Satisfies B e) → Satisfies A e) : Separated K A := by
  classical
  intro D s x y hne
  by_contra hn
  let e : Law L :=
    ⟨A.car, s, D.foldr (fun d t => addGuard t d) (.var x), .var y⟩
  have he : ∀ B, K B → Satisfies B e := by
    intro B hB p a b ha hb
    change Eval B p (D.foldr (fun d t => addGuard t d) (.var x)) a at ha
    have hpb : p s y = some b := by
      change Eval B p (.var y) b at hb
      cases hb with | var h => exact h
    obtain ⟨hp, hpa⟩ := (eval_diagram x D p a).mp ha
    by_contra hab
    exact hn ⟨B, hB, p, a, b, hp, hpa, hpb, hab⟩
  let p : ∀ r, A.car r → Option (A.car r) := fun _ a => some a
  have hp : ∀ d ∈ D, Respects p d := by
    intro d _
    cases d with
    | point a => exact ⟨a, rfl⟩
    | row o a b h => exact ⟨a, b, fun _ => rfl, rfl, h⟩
  exact hne (hA e he p x y ((eval_diagram x D p x).mpr ⟨hp, rfl⟩) (.var rfl))

end OMA.MO383070

theorem OMA.solution : type_of% @OMA.S_mo_383070.main := by
  open OMA.MO383070 in
  intro S C _ _ X
  constructor
  · rintro ⟨L, J, E, hE⟩
    exact ⟨L, J, fun A hA => (hE A).mpr fun e he =>
      satisfies_of_separated (Image J) hA e (fun B hB => (hE B).mp hB e he)⟩
  · rintro ⟨L, J, hJ⟩
    refine ⟨L, J, {e | ∀ B, Image J B → Satisfies B e}, fun A => ⟨?_, ?_⟩⟩
    · exact fun hA e he => he A hA
    · exact fun hA => hJ A (separated_of_satisfies (Image J) hA)

