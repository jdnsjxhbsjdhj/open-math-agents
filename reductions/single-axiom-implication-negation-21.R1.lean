import OMAStatements.S_single_axiom_implication_negation_21
import Mathlib.Order.Zorn

/-!
# Two finite tests for the 21-symbol candidate

Source: Fitelson and Walsh, section 1.3, https://fitelson.org/new_shortest_single_axioms.pdf
Credit: @djinyus

The two targets are composition (CCpqCCqrCpr) and contraction (CCpCpqCpq).
Both are tautologies, hence necessary. For sufficiency, derive weakening
and a conflict rule directly by ten detachments. Composition followed by
contraction gives closure under an extra assumption. This lets us extend
a failed proof to a maximal theory and read off a falsifying valuation.
-/
namespace OMA.R_single_axiom_implication_negation_21_R1
open OMA.S_single_axiom_implication_negation_21 F

def H1 : Prop := Thm A21 (C (C (v 0) (v 1)) (C (C (v 1) (v 2)) (C (v 0) (v 2))))
def H2 : Prop := Thm A21 (C (C (v 0) (C (v 0) (v 1))) (C (v 0) (v 1)))

/-- The five independent choices in the original axiom. -/
lemma axiom21 (p q r s t : F) :
    Thm A21 (C (C (C p (N q)) r) (C (C (C (C s (N s)) t) (C r q)) (C s q))) :=
  Thm.ax (fun i => match i with | 0 => p | 1 => q | 2 => r | 3 => s | _ => t)

-- A finite detachment certificate for weakening and the conflict rule.
lemma cd1 (x0 x1 x2 x3 x4 x5 : F) : Thm A21 (C (C (C (C x0 (N x0)) x1) (C (C (C (C (C x2 (N x2)) x3) (C (N x4) x5)) (C x2 x5)) x4)) (C x0 x4)) :=
  Thm.mp (axiom21 (C x0 (N x5)) x4 (C (C (C (C x2 (N x2)) x3) (C (N x4) x5)) (C x2 x5)) x0 x1)
    (axiom21 x0 x5 (N x4) x2 x3)

lemma cd2 (x0 x1 : F) : Thm A21 (C x0 (C (C x1 (N x1)) x0)) :=
  Thm.mp (cd1 x0 x1 x1 (N (C x1 (N x1))) (C (C x1 (N x1)) x0) x0)
    (axiom21 x0 x0 x1 (C x1 (N x1)) (C (N (C (C x1 (N x1)) x0)) x0))

lemma cd3 (x0 x1 x2 : F) : Thm A21 (C (C x0 (N x0)) (C x1 (C (C x2 (N x2)) x1))) :=
  Thm.mp (cd2 (C x1 (C (C x2 (N x2)) x1)) x0)
    (cd2 x1 x2)

lemma cd4 (x0 x1 x2 x3 : F) : Thm A21 (C (C x0 (N x0)) (C (C x1 (N x1)) (C x2 (C (C x3 (N x3)) x2)))) :=
  Thm.mp (cd2 (C (C x1 (N x1)) (C x2 (C (C x3 (N x3)) x2))) x0)
    (cd3 x1 x2 x3)

lemma cd5 (x0 x1 x2 x3 x4 x5 : F) : Thm A21 (C (C (C (C x0 (N x0)) x1) (C (C (C x2 (N x2)) (C x3 (C (C x4 (N x4)) x3))) x5)) (C x0 x5)) :=
  Thm.mp (axiom21 x5 x5 (C (C x2 (N x2)) (C x3 (C (C x4 (N x4)) x3))) x0 x1)
    (cd4 x5 x2 x3 x4)

lemma cd6 (x0 x1 x2 : F) : Thm A21 (C (C (C x0 (N x0)) x1) (C x2 (C (C x0 (N x0)) x1))) :=
  Thm.mp (cd5 (C (C x0 (N x0)) x1) x1 (C x2 (N x2)) x1 x0 (C x2 (C (C x0 (N x0)) x1)))
    (axiom21 (C (C x0 (N x0)) x1) (C (C x0 (N x0)) x1) x1 x2 (N (C x2 (N x2))))

lemma conflict (x0 x1 : F) : Thm A21 (C x0 (C (C x0 (N x0)) x1)) :=
  Thm.mp (cd1 x0 x1 x0 x0 (C (C x0 (N x0)) x1) x0)
    (cd6 x0 x1 (C (C (C (C x0 (N x0)) x0) (C (N (C (C x0 (N x0)) x1)) x0)) (C x0 x0)))

lemma cd8 (x0 x1 x2 : F) : Thm A21 (C (C x0 (N x0)) (C x1 (C (C x1 (N x1)) x2))) :=
  Thm.mp (cd2 (C x1 (C (C x1 (N x1)) x2)) x0)
    (conflict x1 x2)

lemma cd9 (x0 x1 x2 x3 x4 : F) : Thm A21 (C (C (C (C x0 (N x0)) x1) (C (C x2 (C (C x2 (N x2)) x3)) x4)) (C x0 x4)) :=
  Thm.mp (axiom21 x4 x4 (C x2 (C (C x2 (N x2)) x3)) x0 x1)
    (cd8 x4 x2 x3)

lemma weakening (x0 x1 : F) : Thm A21 (C x0 (C x1 x0)) :=
  Thm.mp (cd9 x0 (C (C (C x1 (N x1)) x0) (N (C (C x1 (N x1)) x0))) (C (C x1 (N x1)) x0) x0 (C x1 x0))
    (axiom21 x0 x0 (C (C (C x1 (N x1)) x0) (N (C (C x1 (N x1)) x0))) x1 x0)

lemma sub_sub (a : F) (s t : ℕ → F) :
    (a.sub s).sub t = a.sub (fun i => (s i).sub t) := by
  induction a <;> simp_all [F.sub]

lemma subst {a : F} (h : Thm A21 a) (s : ℕ → F) : Thm A21 (a.sub s) := by
  induction h with
  | ax t => rw [sub_sub]; exact Thm.ax _
  | mp _ _ ih ij => exact Thm.mp ih ij

variable (b : H1) (w : H2)
include b in
lemma compose (x y z : F) : Thm A21 (C (C x y) (C (C y z) (C x z))) :=
  subst b (fun i => match i with | 0 => x | 1 => y | _ => z)

include w in
lemma contract (x y : F) : Thm A21 (C (C x (C x y)) (C x y)) :=
  subst w (fun i => if i = 0 then x else y)

include w in
lemma identity21 (x : F) : Thm A21 (C x x) :=
  Thm.mp (contract w x x) (weakening x x)

include b w in
lemma under {P : Set F} (inc : ∀ {a}, Thm A21 a → a ∈ P)
    (mp : ∀ {x y}, C x y ∈ P → x ∈ P → y ∈ P)
    {x y z : F} (f : C x (C y z) ∈ P) (g : C x y ∈ P) : C x z ∈ P :=
  mp (inc (contract w x z))
    (mp (mp (inc (compose b x (C y z) (C x z))) f)
      (mp (inc (compose b x y z)) g))

lemma explode {P : Set F} (inc : ∀ {a}, Thm A21 a → a ∈ P)
    (mp : ∀ {x y}, C x y ∈ P → x ∈ P → y ∈ P)
    {x : F} (h : x ∈ P) (n : N x ∈ P) (y : F) : y ∈ P :=
  mp (mp (inc (conflict x y)) h) (mp (inc (weakening (N x) x)) n)

include b w in
lemma clavius {P : Set F} (inc : ∀ {a}, Thm A21 a → a ∈ P)
    (mp : ∀ {x y}, C x y ∈ P → x ∈ P → y ∈ P)
    {x : F} (h : C (N x) x ∈ P) : x ∈ P := by
  let p := C x x
  have hp : p ∈ P := inc (identity21 w x)
  have lift {t : F} (ht : t ∈ P) (u : F) : C u t ∈ P := mp (inc (weakening t u)) ht
  have step : C (C p (N x)) (N x) ∈ P :=
    under b w inc mp (inc (identity21 w _)) (lift hp _)
  have major : C (C p (N x)) x ∈ P := under b w inc mp (lift h _) step
  exact mp (mp (mp (inc (axiom21 p x x p p)) major) (lift hp _)) hp

-- A maximal theory omitting a contradiction is a Boolean valuation.
theorem main : H1 → H2 → type_of% @OMA.S_single_axiom_implication_negation_21.main := by
  classical
  intro hb hw a valid
  by_contra absent
  -- Every theory containing this formula proves every formula by explosion.
  let falsehood := N (C a a)
  let family : Set (Set F) := {P | (∀ {x}, Thm A21 x → x ∈ P) ∧
    (∀ {x y}, C x y ∈ P → x ∈ P → y ∈ P) ∧ falsehood ∉ P}
  -- If x is absent, adjoining its negation preserves consistency by Clavius.
  have extend {P : Set F} (inc : ∀ {x}, Thm A21 x → x ∈ P)
      (mp : ∀ {x y}, C x y ∈ P → x ∈ P → y ∈ P) (x : F) (miss : x ∉ P) :
      {y | C (N x) y ∈ P} ∈ family := by
    let Q : Set F := {y | C (N x) y ∈ P}
    have qi : ∀ {y}, Thm A21 y → y ∈ Q :=
      fun {y} h => mp (inc (weakening y _)) (inc h)
    have qm : ∀ {u v}, C u v ∈ Q → u ∈ Q → v ∈ Q :=
      fun f g => under hb hw inc mp f g
    refine ⟨qi, qm, fun bad => miss (clavius hb hw inc mp ?_)⟩
    exact explode (P := Q) qi qm (qi (identity21 hw a)) bad x
  let start : Set F := {y | Thm A21 (C (N a) y)}
  have init : start ∈ family :=
    extend (P := {x | Thm A21 x}) (fun h => h) (fun f g => Thm.mp f g) a absent
  have upper : ∀ c ⊆ family, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ family, ∀ P ∈ c, P ⊆ ub := by
    intro c sub chain nonempty
    obtain ⟨P,hP⟩ := nonempty
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun s hs _ h => Set.mem_sUnion.mpr ⟨s,hs,h⟩⟩
    · intro x hx
      exact Set.mem_sUnion.mpr ⟨P,hP,(sub hP).1 hx⟩
    · intro x y f g
      obtain ⟨s,hs,fs⟩ := Set.mem_sUnion.mp f
      obtain ⟨t,ht,gt⟩ := Set.mem_sUnion.mp g
      rcases chain.total hs ht with st | ts
      · exact Set.mem_sUnion.mpr ⟨t,ht,(sub ht).2.1 (st fs) gt⟩
      · exact Set.mem_sUnion.mpr ⟨s,hs,(sub hs).2.1 fs (ts gt)⟩
    · intro bad
      obtain ⟨s,hs,h⟩ := Set.mem_sUnion.mp bad
      exact (sub hs).2.2 h
  obtain ⟨P, startP, maxP⟩ := zorn_subset_nonempty family upper start init
  have inc : ∀ {x}, Thm A21 x → x ∈ P := maxP.1.1
  have mp : ∀ {x y}, C x y ∈ P → x ∈ P → y ∈ P := maxP.1.2.1
  -- At maximality, any such extension is already contained in P.
  have neg (x : F) : N x ∈ P ↔ x ∉ P := by
    refine ⟨fun n h => maxP.1.2.2 (explode inc mp h n falsehood), fun miss => ?_⟩
    have le : P ⊆ {y | C (N x) y ∈ P} := fun y hy => mp (inc (weakening y _)) hy
    exact maxP.2 (extend inc mp x miss) le (inc (identity21 hw (N x)))
  have imp (x y : F) : C x y ∈ P ↔ (x ∈ P → y ∈ P) := by
    refine ⟨fun f => mp f, fun h => ?_⟩
    by_cases hx : x ∈ P
    · exact mp (inc (weakening y x)) (h hx)
    · let Q : Set F := {z | C x z ∈ P}
      have lift {t : F} (ht : t ∈ P) : t ∈ Q := mp (inc (weakening t x)) ht
      exact explode (P := Q) (fun ht => lift (inc ht))
        (fun f g => under hb hw inc mp f g) (inc (identity21 hw x)) (lift ((neg x).2 hx)) y
  let e : ℕ → Bool := fun i => decide (v i ∈ P)
  have truth (x : F) : x.val e = true ↔ x ∈ P := by
    induction x with
    | v i => simp [F.val,e]
    | N x ih => rw [F.val, neg, ← ih]; cases x.val e <;> simp
    | C x y ix iy => rw [F.val, imp, ← ix, ← iy]; cases x.val e <;> cases y.val e <;> simp
  exact (neg a).1 (startP (identity21 hw (N a))) ((truth a).1 (valid e))

end OMA.R_single_axiom_implication_negation_21_R1
