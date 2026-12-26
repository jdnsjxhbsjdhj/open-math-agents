import OMAReductions.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of the machine leaf (`V` thinks that the K230 machine does not halt, so `V` has a set-sized
structure with a fixed sentence `γ`, and `γ` gives the schema K) to three independent parts.

* `H1` (machine): in each model `V` of `𝗭𝗙` that thinks that the machine does not halt, a definable set of
  register states over the natural numbers of `V` is closed under the register program of the machine.
* `H2` (register program): the plans of the program produce a class of formula codes that contains the
  logical laws and the instances of K, is closed under modus ponens and generalization, and does not contain
  the false code. No machine occurs.
* `H3` (completeness): such a class of codes gives a set-sized structure with one fixed sentence, and that
  sentence gives the schema K for all formulas. No machine and no program occurs.

`exN`, `exCal`, `exReg` fix the natural numbers of a model, the calculus, and the register program.
-/

namespace OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Constant14
open OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1 (exEv)
open scoped Classical

/-- Glazer's 230-state machine. -/
lemma exTab : ∃ M : Machine (Fin 2) (Fin 230), M = fun q b =>
    let w := 0xe4f31e3f4de2f7de1f81c1e1d9fe6ddef51ddf6ddce75c8f21daf59d9f5da7f61b2e759ee4dd5d6993ef9bde99d2f3dd1eb9d0e15c7ed9cef35c7ee986d8dcbdcdcae1197f2596e55a7e75a6ed171b1a82db57ad35c5f1189845c4f0dc2eb1b6e99bdc319ca55bea0cb7ee956e4db8d695aebd62e593dd31b0d8d99ee180f09bdef5bce99afef13dd3077e5db6e65b9ee195edd9dea594d8db5ec5b4eb1b3c4d13e9962d351ce491b01d204c563d8d76e99b0ec556d69b0eadafd55abe79ac959abe6da8d695ad69a6c319ae21a6d895ad894ee9530461a4e8da2c4510285304c5102818289d46c7975c3164efdb7ed9bbd31a3a4d92e4514a418fe398dc558ac39102318bcf98acf949c9d012243fc7d0a0b565e61ade6dadee9c0eb183d156be09610a081d7180da108dfd2acf9280557ec557dce93bd217cded341e979de1aae6574e653dcf572c4d619c670dbd6ec6d005096ddb16bda151d496ada551da167cb566c5563d6941c4d60d7d2a175214c539d702a16d3ed495ad6558d5d56d5554d2d40c0353d49518e150c554fca51fd38e6d35e5d3136b1b0cdc940d29374c549870194c53ccdd48cf947d19100f53342c37c59368a045d111b10d33c410292c4048c30c65100fd3ecf5374613bce939ce11003519461368102442c35c3534c4524ccd0188f028c821c8120cc12fc552ecb52ccad2aca52809d26c9519c910048c0288816c853c4611fc791dc711b06920461010060285c1642c1f96c14c4d12c680a4400283c0dc390cc2d0a419028240401b028140280c0280400d7b >>> (10 * (2 * q.val + b.val)) % 1024
    some (if h : w / 4 % 231 < 230 then some ⟨_, h⟩ else none,
      .write (Fin.ofNat 2 (w / 2)) (if w % 2 = 0 then .left else .right)) := ⟨_, rfl⟩

/-- The natural numbers of a structure: the elements of each inductive set. -/
lemma exN : ∃ N : ∀ {V : Type}, (V → V → Prop) → V → Prop, ∀ {V : Type} (m : V → V → Prop) (x : V),
    N m x ↔ ∀ I, (∀ e, (∀ z, ¬ m z e) → m e I) →
      (∀ x y, m x I → (∀ z, m z y ↔ m z x ∨ z = x) → m y I) → m x I :=
  ⟨fun m x => ∀ I, (∀ e, (∀ z, ¬ m z e) → m e I) →
      (∀ x y, m x I → (∀ z, m z y ↔ m z x ∨ z = x) → m y I) → m x I, fun _ _ => Iff.rfl⟩

/-- The calculus. `g 0`, `g 1`, `g 2`, `g 3` are the codes of implication, membership, quantification and
equality, and `D` is the class of the derivable codes. Variables are arbitrary numbers. -/
lemma exCal : ∃ C : ∀ {W : Type}, (W → W → Prop) → (Fin 4 → W → W → W) → (W → Prop) → Prop,
    ∀ {W : Type} (lt : W → W → Prop) (g : Fin 4 → W → W → W) (D : W → Prop), C lt g D ↔
      ∃ o, (∀ x, ¬ lt x o) ∧
        (∀ i a b, (lt a (g i a b) ∧ lt b (g i a b)) ∨ (i = 0 ∧ a = o ∧ b = o ∧ g i a b = o)) ∧
        (∀ x, ∃ i a b, g i a b = x) ∧
        let im := g 0; let el := g 1; let al := g 2; let eq := g 3
        let f := el o o; let n := fun x => im x f
        let an := fun x y => n (im x (n y)); let ex := fun v x => n (al v (n x))
        D o ∧ ¬ D f ∧ (∀ a b, D (im a b) → D a → D b) ∧ (∀ a b, D b → D (al a b)) ∧
        (∀ a b, D (n (al a (n (eq a b))))) ∧
        (∀ a b c, D (im (al a (im b c)) (im (al a b) (al a c)))) ∧
        (∀ a b c, D (im (eq a b) (im (el c a) (el c b)))) ∧
        (∀ a b c, D (im (al a (al b c)) (al b (al a c)))) ∧
        (∀ a b c, D (im (eq c a) (im (el c b) (el a b)))) ∧
        (∀ a c, D (im (n (al a (n (al a c)))) c)) ∧
        (∀ a b c, D (im (eq c a) (im (eq c b) (eq a b)))) ∧
        (∀ a b c u, D (im (im (im c u) a) (im (im a c) (im b c)))) ∧
        ∀ a b c, c ≠ a → c ≠ b → D (an (ex c (an (im c (el b c)) (al b (im (el b c) (ex a (an c (al a (im (al c (im (el c a) (el c b)))
          (al b (im c (ex b (an c (el b c)))))))))))))
          (an (im (el a b) (al c (el a b))) (im (eq a b) (al c (eq a b))))) :=
  ⟨_, fun _ _ _ => Iff.rfl⟩

/-- The register program. `Q n t w a b p` says that the machine reaches the top of the main loop with
the plan counter `n`, the current formula `t`, the stack `w`, the registers `a`, `b` and the plan `p`. -/
lemma exReg : ∃ C : ∀ {W : Type}, (W → W → Prop) → (Fin 4 → W → W → W) → (W → W → W) →
      (W → W → W → W → W → W → Prop) → Prop,
    ∀ {W : Type} (lt : W → W → Prop) (g : Fin 4 → W → W → W) (P : W → W → W)
      (Q : W → W → W → W → W → W → Prop), C lt g P Q ↔
      ∃ (o : W) (s : W → W), (∀ x, ¬ lt x o) ∧ (∀ x z, lt z (s x) ↔ lt z x ∨ z = x) ∧
        (∀ i a b, (lt a (g i a b) ∧ lt b (g i a b)) ∨ (i = 0 ∧ a = o ∧ b = o ∧ g i a b = o)) ∧
        (∀ x, ∃ i a b, g i a b = x) ∧ (∀ z, ∃ a b, P a b = z) ∧ (∀ a b, b = P a b ∨ lt b (P a b)) ∧
        let im := g 0; let el := g 1; let al := g 2; let eq := g 3
        let f := el o o; let n := fun x => im x f
        let an := fun x y => n (im x (n y)); let ex := fun v x => n (al v (n x))
        let St := fun k p k' c d r => (p = o ∧ k' = s k ∧ k = P c (P d r)) ∨ (p = s (P c (P d r)) ∧ k' = k)
        let Ad := fun x d x' => (x = o ∧ x' = d) ∨ (d = o ∧ x' = x)
        (∃ k t w a b p, Q k t w a b p) ∧
        ∀ k t w a b p, Q k t w a b p →
          (∃ k' c d r t' w' a' b' r', St k p k' c d r ∧ Q k' t' w' a' b' r' ∧ (r' = r ∨ lt r' r)) ∧
          ∀ k' d r a', Ad a d a' →
            (St k p k' o d r → b = im t a' → Q k' a' (P o w) a' o r) ∧
            (St k p k' (s o) d r → Q k' b (P t w) a' b r) ∧
            (St k p k' (s (s o)) d r → b ≠ f ∧ ∀ x w', w = P x w' → Q k' t w' a' x r) ∧
            ∀ c e u b', Ad b e b' → St k p k' (s (s (s c))) d (P e (P u r)) → ∃ t',
              Q k' t' (P (n (al a' (n (eq a' b')))) (P (im (al a' (im b' c)) (im (al a' b') (al a' c)))
                (P (im (eq a' b') (im (el c a') (el c b'))) (P (im (al a' (al b' c)) (al b' (al a' c)))
                (P (im (eq c a') (im (el c b') (el a' b'))) (P (im (n (al a' (n (al a' c)))) c)
                (P (im (eq c a') (im (eq c b') (eq a' b'))) (P (im (im (im c u) a') (im (im a' c) (im b' c)))
                (P (al a' b) (P t w)))))))))) o o r ∧
              (c ≠ a' → c ≠ b' → t' = an (ex c (an (im c (el b' c)) (al b' (im (el b' c) (ex a' (an c (al a' (im (al c (im (el c a') (el c b')))
          (al b' (im c (ex b' (an c (el b' c)))))))))))))
                (an (im (el a' b') (al c (el a' b'))) (im (eq a' b') (al c (eq a' b'))))) :=
  ⟨_, fun _ _ _ _ => Iff.rfl⟩

/-- The machine. The registers and the plan are natural numbers of `V`, possibly nonstandard. -/
def H1 : Prop :=
  let T {V : Type} {n} (m : V → V → Prop) (e : Fin n → V) (φ : SetTheorySemisentence n) : Prop :=
    exEv.choose m e Empty.elim φ
  ∃ (κ : Fin 4 → SetTheorySemisentence 3) (π : SetTheorySemisentence 3) (ρ : SetTheorySemisentence 6),
    ∀ (V : Type) (m : V → V → Prop), (∀ φ ∈ 𝗭𝗙, T m ![] φ) → T m ![] (∼halts exTab.choose) →
      ∃ (g : Fin 4 → {x // exN.choose m x} → {x // exN.choose m x} → {x // exN.choose m x})
        (P : {x // exN.choose m x} → {x // exN.choose m x} → {x // exN.choose m x}),
        (∀ i a b c, g i a b = c ↔ T m ![a.1, b.1, c.1] (κ i)) ∧
        (∀ a b c, P a b = c ↔ T m ![a.1, b.1, c.1] π) ∧
        exReg.choose (fun x y => m x.1 y.1) g P
          (fun k t w a b p => T m ![k.1, t.1, w.1, a.1, b.1, p.1] ρ)

/-- The register program gives the calculus. -/
def H2 : Prop :=
  let T {V : Type} {n} (m : V → V → Prop) (e : Fin n → V) (φ : SetTheorySemisentence n) : Prop :=
    exEv.choose m e Empty.elim φ
  ∀ (κ : Fin 4 → SetTheorySemisentence 3) (π : SetTheorySemisentence 3) (ρ : SetTheorySemisentence 6),
    ∃ θ : SetTheorySemisentence 1, ∀ (V : Type) (m : V → V → Prop), (∀ φ ∈ 𝗭𝗙, T m ![] φ) →
      ∀ (g : Fin 4 → {x // exN.choose m x} → {x // exN.choose m x} → {x // exN.choose m x})
        (P : {x // exN.choose m x} → {x // exN.choose m x} → {x // exN.choose m x}),
        (∀ i a b c, g i a b = c ↔ T m ![a.1, b.1, c.1] (κ i)) →
        (∀ a b c, P a b = c ↔ T m ![a.1, b.1, c.1] π) →
        exReg.choose (fun x y => m x.1 y.1) g P
          (fun k t w a b p => T m ![k.1, t.1, w.1, a.1, b.1, p.1] ρ) →
        exCal.choose (fun x y => m x.1 y.1) g (fun x => T m ![x.1] θ)

/-- Completeness of the calculus inside a model of `𝗭𝗙`, reflected to a set. -/
def H3 : Prop :=
  let T {V : Type} {n} (m : V → V → Prop) (e : Fin n → V) (φ : SetTheorySemisentence n) : Prop :=
    exEv.choose m e Empty.elim φ
  ∀ (κ : Fin 4 → SetTheorySemisentence 3) (θ : SetTheorySemisentence 1),
    ∃ γ δ ε, (∀ (B : Type) (E : B → B → Prop), T E ![] γ → let A := {x // T E ![x] δ}
      let R (x y : A) := T E ![x.1, y.1] ε
      Nonempty A ∧ (∀ x, ¬R x x) ∧ ∀ k φ (p : Fin k → A) a b, let F x y := T R (x :> y :> p) φ
        ∃ C, (F a b → R b C) ∧ ∀ u, R u C → (∃ x, F x u) ∧
          ∀ x, (∀ z, R z x → R z u) → ∀ y, F x y → ∃ z, F x z ∧ R z C) ∧
      ∀ (V : Type) (m : V → V → Prop), (∀ φ ∈ 𝗭𝗙, T m ![] φ) →
        ∀ g : Fin 4 → {x // exN.choose m x} → {x // exN.choose m x} → {x // exN.choose m x},
          (∀ i a b c, g i a b = c ↔ T m ![a.1, b.1, c.1] (κ i)) →
          exCal.choose (fun x y => m x.1 y.1) g (fun x => T m ![x.1] θ) →
          ∃ a e : V, T (fun x y : {x // m x a} => ∃ p, m p e ∧ T m ![p, x, y] kpair.dfn) ![] γ

theorem main : H1 → H2 → H3 → OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3
  obtain ⟨κ, π, ρ, h1⟩ := h1
  obtain ⟨θ, h2⟩ := h2 κ π ρ
  obtain ⟨γ, δ, ε, h3, h4⟩ := h3 κ θ
  refine ⟨γ, δ, ε, h3, fun V m hV hH => ?_⟩
  obtain ⟨g, P, hg, hP, hR⟩ := h1 V m hV (by rw [exTab.choose_spec]; exact hH)
  exact h4 V m hV g hg (h2 V m hV g P hg hP hR)

end OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1
