import OMAReductions.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Credit: @bigdegenenergy

/-!
The arithmetic coding, definable register closure, tape simulation, and finite bootstrap for K230.
The seed and command dispatch follow Enum230.v and Seed230.v in the public K230 verification.
-/

namespace OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Constant14
open OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1 (exEv)
open OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1 (exTab exN exReg)
open scoped Classical

lemma exArithmetic :
    ∃ C : ∀ {W : Type}, (W → W → Prop) → W → (W → W) → (W → W → W) →
      (W → W → W) → (W → W → W) → (Fin 4 → W → W → W) → Prop,
    ∀ {W : Type} (lt : W → W → Prop) (o : W) (s : W → W)
      (add mul P : W → W → W) (g : Fin 4 → W → W → W), C lt o s add mul P g ↔
      (∀ x, ¬ lt x o) ∧ (∀ x z, lt z (s x) ↔ lt z x ∨ z = x) ∧
      (∀ x y z, lt x y → lt y z → lt x z) ∧ (∀ x, x = o ∨ ∃ y, x = s y) ∧
      (∀ x, add o x = x) ∧ (∀ x, add x o = x) ∧
      (∀ x y, add x (s y) = s (add x y)) ∧
      (∀ x, mul x o = o) ∧ (∀ x y, mul x (s y) = add (mul x y) x) ∧
      (∀ a b, mul (s (s o)) (P a b) =
        add (mul (add a b) (s (add a b))) (mul (s (s o)) b)) ∧
      (∀ i a b, g i a b = add (mul (s (s (s (s o)))) (P a b))
        (Nat.rec o (fun _ x => s x) i.val)) ∧
      (∀ z, ∃ a b, P a b = z) ∧ (∀ a b, b = P a b ∨ lt b (P a b)) ∧
      (∀ z, ∃ i a b, g i a b = z) ∧
      (∀ i a b, (lt a (g i a b) ∧ lt b (g i a b)) ∨
        (i = 0 ∧ a = o ∧ b = o ∧ g i a b = o)) :=
  ⟨_, fun _ _ _ _ _ _ _ => Iff.rfl⟩

lemma exAx :
    ∃ A : ∀ {W : Type}, W → (W → W → W) → (Fin 4 → W → W → W) →
      W → W → W → W → W → W → W → W × W,
    ∀ {W : Type} (o : W) (P : W → W → W) (g : Fin 4 → W → W → W)
      (a h b c j t w : W), A o P g a h b c j t w =
      let im := g 0; let el := g 1; let al := g 2; let eq := g 3
      let f := el o o
      let n := fun x => im x f
      let an := fun x y => n (im x (n y))
      let ex := fun x y => n (al x (n y))
      let stack := fun a h b c j t w =>
        P (n (al a (n (eq a b)))) (P (im (al a (im b c)) (im (al a b) (al a c)))
          (P (im (eq a b) (im (el c a) (el c b))) (P (im (al a (al b c)) (al b (al a c)))
          (P (im (eq c a) (im (el c b) (el a b))) (P (im (n (al a (n (al a c)))) c)
          (P (im (eq c a) (im (eq c b) (eq a b))) (P (im (im (im c j) a) (im (im a c) (im b c)))
          (P (al a h) (P t w)))))))))
      let bundle := fun a b c =>
        an (ex c (an (im c (el b c)) (al b (im (el b c) (ex a (an c (al a (im (al c (im (el c a) (el c b)))
          (al b (im c (ex b (an c (el b c)))))))))))))
          (an (im (el a b) (al c (el a b))) (im (eq a b) (al c (eq a b))))
      ((if c = a ∨ c = b then o else bundle a b c), stack a h b c j t w) :=
  ⟨_, fun _ _ _ _ _ _ _ _ _ _ => rfl⟩

lemma exAdvance :
    ∃ S : ∀ {W : Type}, W → (W → W) → (W → W → W) → (W → W → W) →
      (Fin 4 → W → W → W) → (Fin 6 → W) → (Fin 6 → W) → Prop,
    ∀ {W : Type} (o : W) (s : W → W) (add P : W → W → W)
      (g : Fin 4 → W → W → W) (u v : Fin 6 → W), S o s add P g u v ↔
      let fetch := fun k c d r =>
        (u 5 = o ∧ k = s (u 0) ∧ u 0 = P c (P d r)) ∨
        (u 5 = s (P c (P d r)) ∧ k = u 0)
      let im := g 0
      let f := g 1 o o
      (∃ k c d r, fetch k c d r ∧
        let a := add (u 3) d
        (c = o ∧ v = (if u 4 = im (u 1) a then ![k, a, P o (u 2), a, o, r]
          else ![k, o, u 2, a, o, r])) ∨
        (c = s o ∧ v = ![k, u 4, P (u 1) (u 2), a, u 4, r]) ∨
        (c = s (s o) ∧ u 4 ≠ f ∧ ∃ x w, u 2 = P x w ∧ v = ![k, u 1, w, a, x, r])) ∨
      (∃ k c d e j r, fetch k (s (s (s c))) d (P e (P j r)) ∧
        let a := add (u 3) d
        let b := add (u 4) e
        let out := exAx.choose o P g a (u 4) b c j (u 1) (u 2)
        v = ![k, out.1, out.2, o, o, r]) :=
  ⟨_, fun _ _ _ _ _ _ _ => Iff.rfl⟩

lemma exClosed :
    ∃ C : ∀ {W : Type}, W → (W → W) → (W → W → W) → (W → W → W) →
      (Fin 4 → W → W → W) → ((Fin 6 → W) → Prop) → Prop,
    ∀ {W : Type} (o : W) (s : W → W) (add P : W → W → W)
      (g : Fin 4 → W → W → W) (Q : (Fin 6 → W) → Prop), C o s add P g Q ↔
      Q ![s (s (s o)), o, o, s (s (s o)), o, o] ∧
      ∀ u v, Q u → exAdvance.choose o s add P g u v → Q v :=
  ⟨_, fun _ _ _ _ _ _ => Iff.rfl⟩

lemma exStop :
    ∃ B : ∀ {W : Type}, W → (W → W) → (W → W → W) →
      (Fin 4 → W → W → W) → (Fin 6 → W) → Prop,
    ∀ {W : Type} (o : W) (s : W → W) (P : W → W → W)
      (g : Fin 4 → W → W → W) (u : Fin 6 → W), B o s P g u ↔
      u 4 = g 1 o o ∧
      ∃ d r, (u 5 = o ∧ u 0 = P (s (s o)) (P d r)) ∨
        u 5 = s (P (s (s o)) (P d r)) :=
  ⟨_, fun _ _ _ _ _ => Iff.rfl⟩

lemma exTape :
    ∃ run : Machine (Fin 2) (Fin 230) → ℕ → Option (ℕ × ℕ × ℕ) → Option (ℕ × ℕ × ℕ),
    ∀ M n u, run M n u =
      let step := fun (q, l, r) =>
        match M (Fin.ofNat 230 q) (Fin.ofNat 2 r) with
        | some (some t, stmt) =>
          match stmt.dir with
          | .left => some (t.val, l / 2, l % 2 + 2 * (2 * (r / 2) + stmt.symbol.val))
          | .right => some (t.val, 2 * l + stmt.symbol.val, r / 2)
        | _ => none
      Nat.rec (fun v => v) (fun _ prev v => prev (v.bind step)) n u :=
  ⟨_, fun _ _ _ => rfl⟩

lemma exBoot :
    ∃ expected : ℕ, expected =
      ((List.replicate 181 0 ++ 1 ::
        (([0, 0, 0, 3, 0, 0, 3, 0, 0] ++ List.replicate 167 1).flatMap
          fun v => 0 :: List.replicate (v + 1) 1)).foldr (fun b r => b + 2 * r) 0) :=
  ⟨_, rfl⟩

-- Uniform arithmetic on the model's von Neumann naturals.
def H1 : Prop :=
  let T {V : Type} {n : ℕ} (m : V → V → Prop) (e : Fin n → V)
    (φ : SetTheorySemisentence n) := exEv.choose m e Empty.elim φ
  let N {V : Type} (m : V → V → Prop) := {x // exN.choose m x}
  ∃ (κ : Fin 4 → SetTheorySemisentence 3) (π α μ : SetTheorySemisentence 3) (ι : SetTheorySemisentence 6) (σ : SetTheorySemisentence 12),
    ∀ (V : Type) (m : V → V → Prop), (∀ φ ∈ 𝗭𝗙, T m ![] φ) →
      ∃ (o : N m) (s : N m → N m) (add mul P : N m → N m → N m)
      (g : Fin 4 → N m → N m → N m),
      exArithmetic.choose (fun (x y : N m) => m x.1 y.1) o s add mul P g ∧
      (∀ i a b c, g i a b = c ↔ T m ![a.1, b.1, c.1] (κ i)) ∧
      (∀ a b c, P a b = c ↔ T m ![a.1, b.1, c.1] π) ∧
      (∀ a b c, add a b = c ↔ T m ![a.1, b.1, c.1] α) ∧
      (∀ a b c, mul a b = c ↔ T m ![a.1, b.1, c.1] μ) ∧
      (∀ u : Fin 6 → N m, (u = ![s (s (s o)), o, o, s (s (s o)), o, o]) ↔
        T m (fun i => (u i).1) ι) ∧
      (∀ u v : Fin 6 → N m, exAdvance.choose o s add P g u v ↔
        T m (fun i => (Fin.append u v i).1) σ)

-- Least definable closure of a first-order transition relation on six natural numbers.
def H2 : Prop :=
  let T {V : Type} {n : ℕ} (m : V → V → Prop) (e : Fin n → V)
    (φ : SetTheorySemisentence n) := exEv.choose m e Empty.elim φ
  let N {V : Type} (m : V → V → Prop) := {x // exN.choose m x}
  ∀ (ι : SetTheorySemisentence 6) (σ : SetTheorySemisentence 12),
    ∃ ρ : SetTheorySemisentence 6, ∀ (V : Type) (m : V → V → Prop),
      let R := fun φ (u : Fin 6 → N m) => T m (fun i => (u i).1) φ
      let E := fun u v : Fin 6 → N m => T m (fun i => (Fin.append u v i).1) σ
      let C := fun Q => (∀ u, R ι u → Q u) ∧ ∀ u v, Q u → E u v → Q v
      (∀ φ ∈ 𝗭𝗙, T m ![] φ) → C (R ρ) ∧
        ∀ τ : SetTheorySemisentence 6, C (R τ) → ∀ u, R ρ u → R τ u

-- Tape simulation invariant on arbitrary internal register values.
def H3 : Prop :=
  let T {V : Type} {n : ℕ} (m : V → V → Prop) (e : Fin n → V)
    (φ : SetTheorySemisentence n) := exEv.choose m e Empty.elim φ
  let N {V : Type} (m : V → V → Prop) := {x // exN.choose m x}
  (exTape.choose exTab.choose 408419 (some (0, 0, 0)) = some (84, 1, exBoot.choose)) →
  ∀ (κ : Fin 4 → SetTheorySemisentence 3) (π α μ : SetTheorySemisentence 3),
    ∃ τ : SetTheorySemisentence 6, ∀ (V : Type) (m : V → V → Prop),
      let R := fun (u : Fin 6 → N m) => T m (fun i => (u i).1) τ
      (∀ φ ∈ 𝗭𝗙, T m ![] φ) → T m ![] (∼halts exTab.choose) →
      ∀ (o : N m) (s : N m → N m) (add mul P : N m → N m → N m)
      (g : Fin 4 → N m → N m → N m),
      exArithmetic.choose (fun (x y : N m) => m x.1 y.1) o s add mul P g →
      (∀ i a b c, g i a b = c ↔ T m ![a.1, b.1, c.1] (κ i)) →
      (∀ a b c, P a b = c ↔ T m ![a.1, b.1, c.1] π) →
      (∀ a b c, add a b = c ↔ T m ![a.1, b.1, c.1] α) →
      (∀ a b c, mul a b = c ↔ T m ![a.1, b.1, c.1] μ) →
      exClosed.choose o s add P g R ∧ ∀ u, R u → ¬ exStop.choose o s P g u

-- The finite tape bootstrap.
def H4 : Prop := exTape.choose exTab.choose 408419 (some (0, 0, 0)) = some (84, 1, exBoot.choose)

section

private theorem selectCommand {W : Type} (o : W) (s : W → W)
    (hs : ∀ x, x = o ∨ ∃ y, x = s y) (c : W) :
    c = o ∨ c = s o ∨ c = s (s o) ∨ ∃ j, c = s (s (s j)) := by
  rcases hs c with rfl | ⟨b, rfl⟩
  · exact Or.inl rfl
  rcases hs b with rfl | ⟨a, rfl⟩
  · exact Or.inr (Or.inl rfl)
  rcases hs a with rfl | ⟨j, rfl⟩
  · exact Or.inr (Or.inr (Or.inl rfl))
  exact Or.inr (Or.inr (Or.inr ⟨j, rfl⟩))

private theorem nestedTail {W : Type} {lt : W → W → Prop} {P : W → W → W}
    (trans : ∀ x y z, lt x y → lt y z → lt x z)
    (tail : ∀ x y, y = P x y ∨ lt y (P x y)) (e j r : W) :
    r = P e (P j r) ∨ lt r (P e (P j r)) := by
  rcases tail j r with h | h
  · simpa only [← h] using tail e (P j r)
  · rcases tail e (P j r) with h' | h'
    · exact Or.inr (h' ▸ h)
    · exact Or.inr (trans _ _ _ h h')

private theorem fetchCommand {W : Type} (o : W) (s : W → W) (P : W → W → W)
    (hs : ∀ x, x = o ∨ ∃ y, x = s y) (hP : ∀ z, ∃ a b, P a b = z) (k p : W) :
    ∃ k' c d r, (p = o ∧ k' = s k ∧ k = P c (P d r)) ∨
      (p = s (P c (P d r)) ∧ k' = k) := by
  rcases hs p with hp | ⟨z, hp⟩
  · obtain ⟨c, e, he⟩ := hP k
    obtain ⟨d, r, hr⟩ := hP e
    exact ⟨s k, c, d, r, Or.inl ⟨hp, rfl, ((congrArg (P c) hr).trans he).symm⟩⟩
  · obtain ⟨c, e, he⟩ := hP z
    obtain ⟨d, r, hr⟩ := hP e
    exact ⟨k, c, d, r, Or.inr ⟨hp.trans (congrArg s ((congrArg (P c) hr).trans he).symm), rfl⟩⟩

private theorem addField {W : Type} (o : W) (add : W → W → W)
    (left : ∀ x, add o x = x) (right : ∀ x, add x o = x)
    {x d x' : W} (h : x = o ∧ x' = d ∨ d = o ∧ x' = x) : add x d = x' := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact left _
  · exact right _

private theorem registerContract {W : Type} (lt : W → W → Prop) (o : W) (s : W → W)
    (add mul P : W → W → W) (g : Fin 4 → W → W → W) (Q : (Fin 6 → W) → Prop)
    (har : exArithmetic.choose lt o s add mul P g) (hc : exClosed.choose o s add P g Q)
    (hSafe : ∀ u, Q u → ¬ exStop.choose o s P g u) :
    exReg.choose lt g P (fun k t w a b p => Q ![k, t, w, a, b, p]) := by
  obtain ⟨hzero, hsucc, htrans, hcases, hleft, hright, _, _, _, _, _,
    hpair, htail, hcode, hgrow⟩ := (exArithmetic.choose_spec lt o s add mul P g).1 har
  obtain ⟨hseed, hstep⟩ := (exClosed.choose_spec o s add P g Q).1 hc
  rw [exReg.choose_spec]
  refine ⟨o, s, hzero, hsucc, hgrow, hcode, hpair, htail, ?_⟩
  dsimp only
  refine ⟨⟨_, _, _, _, _, _, hseed⟩, ?_⟩
  intro k t w a b p hQ
  let u : Fin 6 → W := ![k, t, w, a, b, p]
  let fetch := fun (k' c d r : W) =>
    (p = o ∧ k' = s k ∧ k = P c (P d r)) ∨ (p = s (P c (P d r)) ∧ k' = k)
  have advance : ∀ v, exAdvance.choose o s add P g u v → Q v := fun v hv => hstep u v hQ hv
  have safe : ∀ k' d r, fetch k' (s (s o)) d r → b ≠ g 1 o o := by
    intro k' d r hf hb
    apply hSafe u hQ
    apply (exStop.choose_spec o s P g u).2
    refine ⟨hb, d, r, ?_⟩
    rcases hf with ⟨hp, _, hk⟩ | ⟨hp, _⟩
    · exact Or.inl ⟨hp, hk⟩
    · exact Or.inr hp
  refine ⟨?_, ?_⟩
  · obtain ⟨k', c, d, r, hf⟩ := fetchCommand o s P hcases hpair k p
    rcases selectCommand o s hcases c with hsel | hsel | hsel | ⟨j, hsel⟩
    · subst c
      by_cases hb : b = g 0 t (add a d)
      · refine ⟨k', o, d, r, add a d, P o w, add a d, o, r, hf, ?_, Or.inl rfl⟩
        apply advance
        apply (exAdvance.choose_spec o s add P g u _).2
        exact Or.inl ⟨k', o, d, r, hf, Or.inl ⟨rfl, (if_pos hb).symm⟩⟩
      · refine ⟨k', o, d, r, o, w, add a d, o, r, hf, ?_, Or.inl rfl⟩
        apply advance
        apply (exAdvance.choose_spec o s add P g u _).2
        exact Or.inl ⟨k', o, d, r, hf, Or.inl ⟨rfl, (if_neg hb).symm⟩⟩
    · subst c
      refine ⟨k', s o, d, r, b, P t w, add a d, b, r, hf, ?_, Or.inl rfl⟩
      apply advance
      apply (exAdvance.choose_spec o s add P g u _).2
      exact Or.inl ⟨k', s o, d, r, hf, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · subst c
      obtain ⟨x, w', hw⟩ := hpair w
      refine ⟨k', s (s o), d, r, t, w', add a d, x, r, hf, ?_, Or.inl rfl⟩
      apply advance
      apply (exAdvance.choose_spec o s add P g u _).2
      exact Or.inl ⟨k', s (s o), d, r, hf, Or.inr (Or.inr ⟨rfl, safe k' d r hf, x, w', hw.symm, rfl⟩)⟩
    · subst c
      obtain ⟨e, i, hi⟩ := hpair r
      obtain ⟨j', tail, ht⟩ := hpair i
      subst i
      subst r
      let out := exAx.choose o P g (add a d) b (add b e) j j' t w
      refine ⟨k', s (s (s j)), d, P e (P j' tail), out.1, out.2, o, o, tail, hf, ?_,
        nestedTail htrans htail e j' tail⟩
      apply advance
      apply (exAdvance.choose_spec o s add P g u _).2
      exact Or.inr ⟨k', j, d, e, j', tail, hf, rfl⟩
  · intro k' d r a' ha
    have hAdd : add a d = a' := addField o add hleft hright ha
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hf hb
      have he : b = g 0 t (add a d) := hAdd ▸ hb
      apply advance
      apply (exAdvance.choose_spec o s add P g u _).2
      refine Or.inl ⟨k', o, d, r, hf, Or.inl ⟨rfl, ?_⟩⟩
      change ![k', a', P o w, a', o, r] =
        (if b = g 0 t (add a d) then ![k', add a d, P o w, add a d, o, r]
          else ![k', o, w, add a d, o, r])
      rw [if_pos he, hAdd]
    · intro hf
      apply advance
      apply (exAdvance.choose_spec o s add P g u _).2
      exact Or.inl ⟨k', s o, d, r, hf, Or.inr (Or.inl ⟨rfl, by
        change ![k', b, P t w, a', b, r] = ![k', b, P t w, add a d, b, r]
        rw [hAdd]⟩)⟩
    · intro hf
      have hb := safe k' d r hf
      refine ⟨hb, fun x w' hw => ?_⟩
      apply advance
      apply (exAdvance.choose_spec o s add P g u _).2
      exact Or.inl ⟨k', s (s o), d, r, hf, Or.inr (Or.inr ⟨rfl, hb, x, w', hw, by
        change ![k', t, w', a', x, r] = ![k', t, w', add a d, x, r]
        rw [hAdd]⟩)⟩
    · intro c e j b' hbe hf
      have hB : add b e = b' := addField o add hleft hright hbe
      let out := exAx.choose o P g a' b b' c j t w
      have hout := exAx.choose_spec o P g a' b b' c j t w
      have hNext : Q ![k', out.1, out.2, o, o, r] := by
        apply advance
        apply (exAdvance.choose_spec o s add P g u _).2
        refine Or.inr ⟨k', c, d, e, j, r, hf, ?_⟩
        let raw := exAx.choose o P g (add a d) b (add b e) c j t w
        change ![k', out.1, out.2, o, o, r] = ![k', raw.1, raw.2, o, o, r]
        have heq : raw = out := by
          dsimp only [raw, out]
          rw [hAdd, hB]
        rw [heq]
      refine ⟨out.1, ?_, ?_⟩
      · simpa only [out, hout] using hNext
      · intro ha hb
        simp only [out, hout, if_neg (not_or.mpr ⟨ha, hb⟩)]

end

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  obtain ⟨κ, π, α, μ, ι, σ, har⟩ := h1
  obtain ⟨ρ, hρ⟩ := h2 ι σ
  obtain ⟨τ, hτ⟩ := h3 h4 κ π α μ
  refine ⟨κ, π, ρ, fun V m hm hhalt => ?_⟩
  obtain ⟨o, s, add, mul, P, g, hC, hg, hP, ha, hm', hi, he⟩ := har V m hm
  obtain ⟨hc, hmin⟩ := hρ V m hm
  obtain ⟨ht, hs⟩ := hτ V m hm hhalt o s add mul P g hC hg hP ha hm'
  refine ⟨g, P, hg, hP, ?_⟩
  obtain ⟨hSeed, hNext⟩ := (exClosed.choose_spec o s add P g _).1 ht
  have hc' := (exClosed.choose_spec o s add P g _).2
    ⟨hc.1 _ ((hi _).1 rfl), fun u v hu hv => hc.2 u v hu ((he u v).1 hv)⟩
  have hmin' := hmin τ
    ⟨fun u hu => ((hi u).2 hu).symm ▸ hSeed, fun u v hu hv => hNext u v hu ((he u v).2 hv)⟩
  have safe := fun u hu => hs u (hmin' u hu)
  have hclosed := registerContract _ o s add mul P g _ hC hc' safe
  have vec (k t w a b p : {x // exN.choose m x}) :
      (fun i : Fin 6 => (![k, t, w, a, b, p] i).1) = ![k.1, t.1, w.1, a.1, b.1, p.1] := by
    funext i
    fin_cases i <;> rfl
  simpa only [vec] using hclosed

end OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
