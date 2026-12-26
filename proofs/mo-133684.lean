import OMAStatements.S_mo_133684
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_133684

def bd : SetFm → ℕ
  | .atom p => p.1 + p.2 + 1
  | .eq i j => i + j + 1
  | .neg φ => bd φ
  | .and φ ψ => bd φ + bd ψ
  | .all i φ => i + bd φ + 1

theorem sat_congr {M : Type} (E : M → M → Prop) (φ : SetFm) : ∀ e e' : ℕ → M,
    (∀ n < bd φ, e n = e' n) → (Sat (mem E) φ e ↔ Sat (mem E) φ e') := by
  induction φ with
  | atom p =>
    intro e e' h
    simp only [bd] at h
    simp only [Sat, mem]
    rw [h p.1 (by omega), h p.2 (by omega)]
  | eq i j =>
    intro e e' h
    simp only [bd] at h
    simp only [Sat]
    rw [h i (by omega), h j (by omega)]
  | neg φ ih => intro e e' h; simp only [Sat]; rw [ih e e' h]
  | and φ ψ ih1 ih2 =>
    intro e e' h
    simp only [bd] at h
    simp only [Sat]
    rw [ih1 e e' (fun n hn => h n (by omega)), ih2 e e' (fun n hn => h n (by omega))]
  | all i φ ih =>
    intro e e' h
    simp only [bd] at h
    simp only [Sat]
    refine forall_congr' fun x => ih _ _ fun n hn => ?_
    simp only [Function.update_apply]
    split
    · rfl
    · exact h n (by omega)

theorem rename (φ : SetFm) : ∀ σ : ℕ → ℕ, ∃ ψ : SetFm, ∀ (M : Type) (E : M → M → Prop)
    (e : ℕ → M), Sat (mem E) ψ e ↔ Sat (mem E) φ (fun n => e (σ n)) := by
  induction φ with
  | atom p => exact fun σ => ⟨.atom (σ p.1, σ p.2), fun M E e => Iff.rfl⟩
  | eq i j => exact fun σ => ⟨.eq (σ i) (σ j), fun M E e => Iff.rfl⟩
  | neg φ ih =>
    intro σ
    obtain ⟨ψ, h⟩ := ih σ
    exact ⟨.neg ψ, fun M E e => not_congr (h M E e)⟩
  | and φ ψ ih1 ih2 =>
    intro σ
    obtain ⟨a, h⟩ := ih1 σ
    obtain ⟨b, h'⟩ := ih2 σ
    exact ⟨.and a b, fun M E e => and_congr (h M E e) (h' M E e)⟩
  | all i φ ih =>
    intro σ
    obtain ⟨k, hk⟩ : ∃ k, ∀ n < bd φ, σ n < k :=
      ⟨(Finset.range (bd φ)).sup σ + 1, fun n hn =>
        Nat.lt_succ_of_le (Finset.le_sup (f := σ) (Finset.mem_range.2 hn))⟩
    obtain ⟨ψ, h⟩ := ih (Function.update σ i k)
    refine ⟨.all k ψ, fun M E e => forall_congr' fun x => (h M E _).trans ?_⟩
    refine sat_congr E φ _ _ fun n hn => ?_
    have := hk n hn
    by_cases hi : n = i
    · subst hi; simp
    · simp [Function.update_apply, hi, this.ne]

def Dfn (P : ∀ M : Type, (M → M → Prop) → (ℕ → M) → Prop) : Prop :=
  ∃ φ : SetFm, ∀ M E e, Sat (mem E) φ e ↔ P M E e

def cons {M : Type} (x : M) (e : ℕ → M) : ℕ → M
  | 0 => x
  | n + 1 => e n

theorem Dfn.sub {P} (h : Dfn P) (σ : ℕ → ℕ) : Dfn (fun M E e => P M E (fun n => e (σ n))) := by
  obtain ⟨φ, h⟩ := h
  obtain ⟨ψ, h'⟩ := rename φ σ
  exact ⟨ψ, fun M E e => (h' M E e).trans (h M E _)⟩

theorem Dfn.all {Q : ∀ M : Type, (M → M → Prop) → M → (ℕ → M) → Prop}
    (h : Dfn (fun M E e => Q M E (e 0) (fun n => e (n + 1)))) :
    Dfn (fun M E e => ∀ x, Q M E x e) := by
  obtain ⟨φ, h⟩ := h
  obtain ⟨ψ, h'⟩ := rename φ (fun n => if n = 0 then bd φ else n - 1)
  refine ⟨.all (bd φ) ψ, fun M E e => forall_congr' fun x => ?_⟩
  refine (h' M E _).trans (Iff.trans ?_ (h M E (cons x e)))
  refine sat_congr E φ _ _ fun n hn => ?_
  cases n with
  | zero => simp [cons]
  | succ n =>
    have : n ≠ bd φ := by omega
    simp [cons, Function.update_apply, this]

theorem Dfn.neg {P} (h : Dfn P) : Dfn (fun M E e => ¬ P M E e) := by
  obtain ⟨φ, h⟩ := h
  exact ⟨.neg φ, fun M E e => not_congr (h M E e)⟩
theorem Dfn.and {P Q} (h : Dfn P) (h' : Dfn Q) : Dfn (fun M E e => P M E e ∧ Q M E e) := by
  obtain ⟨φ, h⟩ := h
  obtain ⟨ψ, h'⟩ := h'
  exact ⟨.and φ ψ, fun M E e => and_congr (h M E e) (h' M E e)⟩
theorem Dfn.congr {P Q} (h : Dfn P) (h' : ∀ M E e, P M E e ↔ Q M E e) : Dfn Q := by
  obtain ⟨φ, h⟩ := h
  exact ⟨φ, fun M E e => (h M E e).trans (h' M E e)⟩
theorem Dfn.or {P Q} (h : Dfn P) (h' : Dfn Q) : Dfn (fun M E e => P M E e ∨ Q M E e) :=
  (h.neg.and h'.neg).neg.congr fun M E e => by tauto
theorem Dfn.imp {P Q} (h : Dfn P) (h' : Dfn Q) : Dfn (fun M E e => P M E e → Q M E e) :=
  (h.and h'.neg).neg.congr fun M E e => by tauto
theorem Dfn.iff {P Q} (h : Dfn P) (h' : Dfn Q) : Dfn (fun M E e => P M E e ↔ Q M E e) :=
  ((h.imp h').and (h'.imp h)).congr fun M E e => by tauto
theorem Dfn.ex {Q : ∀ M : Type, (M → M → Prop) → M → (ℕ → M) → Prop}
    (h : Dfn (fun M E e => Q M E (e 0) (fun n => e (n + 1)))) :
    Dfn (fun M E e => ∃ x, Q M E x e) :=
  (Dfn.all (Q := fun M E x e => ¬ Q M E x e) h.neg).neg.congr fun M E e => by
    simp
theorem Dfn.el (i j : ℕ) : Dfn (fun M E e => E (e i) (e j)) :=
  ⟨.atom (i, j), fun M E e => Iff.rfl⟩
theorem Dfn.eq (i j : ℕ) : Dfn (fun M E e => e i = e j) :=
  ⟨.eq i j, fun M E e => Iff.rfl⟩
theorem Dfn.rep (G : SetFm) (i j : ℕ) : Dfn (fun M E e => Rep E G (e i) (e j)) := by
  obtain ⟨ψ, h⟩ := rename G (fun n => if n = 0 then i else j)
  refine ⟨ψ, fun M E e => (h M E e).trans ?_⟩
  unfold OMA.S_mo_133684.Rep
  have : (fun n => e (if n = 0 then i else j)) = (fun n => if n = 0 then e i else e j) := by
    funext n; split <;> rfl
  rw [this]

def Od {M : Type} (E : M → M → Prop) (a : M) : Prop := OMA.S_mo_133684.Ord E a

section defs
variable {M : Type} (G : SetFm) (E : M → M → Prop)
def Ls (x y : M) : Prop :=
  ∃ a b, (Od E a ∧ Rep E G a x) ∧ (Od E b ∧ Rep E G b y) ∧ E a b
def Zr (z : M) : Prop := ∀ x, ¬ Ls G E x z
def Sc (x y : M) : Prop := Ls G E x y ∧ ∀ u, Ls G E x u → u = y ∨ Ls G E y u
def Fn (x : M) : Prop := ∀ y, Ls G E y x ∨ y = x → Zr G E y ∨ ∃ u, Sc G E u y
def IsPair (p a b : M) : Prop := ∃ s t, (∀ q, E q s ↔ q = a) ∧ (∀ q, E q t ↔ q = a ∨ q = b) ∧
  ∀ q, E q p ↔ q = s ∨ q = t
def Rec (b : M) (H : M → M → Prop) (n z : M) : Prop :=
  ∃ f p, (∀ p, E p f → (∃ z, Zr G E z ∧ IsPair E p z b) ∨
    ∃ n u m v q, E q f ∧ IsPair E q n u ∧ H u v ∧ Sc G E n m ∧ IsPair E p m v) ∧
    E p f ∧ IsPair E p n z
def Ad (x y z : M) : Prop := Rec G E x (fun u v => Sc G E u v) y z
def Mu (x y z : M) : Prop := ∃ b, Zr G E b ∧ Rec G E b (fun u v => Ad G E u x v) y z
def ofE : OStr M := ⟨Ls G E, Ad G E, Mu G E, E⟩
end defs

section dfns
variable (G : SetFm)
theorem Dfn.od (i : ℕ) : Dfn (fun M E e => Od E (e i)) := by
  unfold Od OMA.S_mo_133684.Ord
  repeat' first
    | with_reducible apply Dfn.el | with_reducible apply Dfn.eq | with_reducible apply Dfn.and
    | with_reducible apply Dfn.or | with_reducible apply Dfn.iff | with_reducible apply Dfn.neg
    | with_reducible apply Dfn.imp | with_reducible apply Dfn.all | with_reducible apply Dfn.ex
theorem Dfn.ls (i j : ℕ) : Dfn (fun M E e => Ls G E (e i) (e j)) := by
  unfold Ls
  repeat' first
    | with_reducible apply Dfn.el | with_reducible apply Dfn.od | with_reducible apply Dfn.rep
    | with_reducible apply Dfn.and | with_reducible apply Dfn.ex
theorem Dfn.zr (i : ℕ) : Dfn (fun M E e => Zr G E (e i)) := by
  unfold Zr
  exact Dfn.all (Dfn.neg (Dfn.ls G _ _))
theorem Dfn.sc (i j : ℕ) : Dfn (fun M E e => Sc G E (e i) (e j)) := by
  unfold Sc
  exact (Dfn.ls G _ _).and (Dfn.all ((Dfn.ls G _ _).imp ((Dfn.eq _ _).or (Dfn.ls G _ _))))
theorem Dfn.fn (i : ℕ) : Dfn (fun M E e => Fn G E (e i)) := by
  unfold Fn
  exact Dfn.all (((Dfn.ls G _ _).or (Dfn.eq _ _)).imp ((Dfn.zr G _).or (Dfn.ex (Dfn.sc G _ _))))
theorem Dfn.pair (i j k : ℕ) : Dfn (fun M E e => IsPair E (e i) (e j) (e k)) := by
  unfold IsPair
  repeat' first
    | with_reducible apply Dfn.el | with_reducible apply Dfn.eq | with_reducible apply Dfn.and
    | with_reducible apply Dfn.or | with_reducible apply Dfn.iff | with_reducible apply Dfn.neg
    | with_reducible apply Dfn.imp | with_reducible apply Dfn.all | with_reducible apply Dfn.ex
theorem Dfn.ad (i j k : ℕ) : Dfn (fun M E e => Ad G E (e i) (e j) (e k)) := by
  unfold Ad Rec
  repeat' first
    | with_reducible apply Dfn.el | with_reducible apply Dfn.pair | with_reducible apply Dfn.zr
    | with_reducible apply Dfn.sc | with_reducible apply Dfn.and
    | with_reducible apply Dfn.or
    | with_reducible apply Dfn.imp | with_reducible apply Dfn.all | with_reducible apply Dfn.ex
theorem Dfn.mu (i j k : ℕ) : Dfn (fun M E e => Mu G E (e i) (e j) (e k)) := by
  unfold Mu Rec
  repeat' first
    | with_reducible apply Dfn.el | with_reducible apply Dfn.pair | with_reducible apply Dfn.zr
    | with_reducible apply Dfn.sc | with_reducible apply Dfn.ad | with_reducible apply Dfn.and
    | with_reducible apply Dfn.or
    | with_reducible apply Dfn.imp | with_reducible apply Dfn.all | with_reducible apply Dfn.ex
theorem Dfn.oat (φ : Fm OAt) : Dfn (fun M E e => Sat (ofE G E).I φ e) := by
  induction φ with
  | atom a =>
    cases a with
    | lt i j => exact Dfn.ls G i j
    | add i j k => exact Dfn.ad G i j k
    | mul i j k => exact Dfn.mu G i j k
    | el i j => exact Dfn.el i j
  | eq i j => exact Dfn.eq i j
  | neg φ ih => exact ih.neg
  | and φ ψ h h' => exact h.and h'
  | all i φ ih =>
    obtain ⟨ψ, h⟩ := ih
    exact ⟨.all i ψ, fun M E e => forall_congr' fun x => h M E _⟩
end dfns

section sets
variable {M : Type} {G : SetFm} {E : M → M → Prop}

theorem sep (Z : ZF E) {P} (hP : Dfn P) (e : ℕ → M) (a : M) :
    ∃ b, ∀ q, E q b ↔ E q a ∧ P M E (cons q e) := by
  obtain ⟨φ, h⟩ := hP
  obtain ⟨b, hb⟩ := Z.separation φ (cons a e) 0 a
  refine ⟨b, fun q => (hb q).trans (and_congr_right fun _ => ?_)⟩
  rw [← h]
  have : Function.update (cons a e) 0 q = cons q e := by
    funext n; cases n <;> simp [cons, Function.update_apply]
  rw [this]

theorem bun (Z : ZF E) (a b : M) : ∃ u, ∀ q, E q u ↔ E q a ∨ E q b := by
  obtain ⟨p, hp⟩ := Z.pairing a b
  obtain ⟨u, hu⟩ := Z.union p
  exact ⟨u, fun q => by rw [hu]; simp [hp]⟩
theorem ins (Z : ZF E) (a b : M) : ∃ u, ∀ q, E q u ↔ E q a ∨ q = b := by
  obtain ⟨p, hp⟩ := Z.pairing b b
  obtain ⟨u, hu⟩ := bun Z a p
  exact ⟨u, fun q => by rw [hu, hp]; simp⟩
theorem irr (Z : ZF E) (a : M) : ¬ E a a := by
  intro h
  obtain ⟨p, hp⟩ := Z.pairing a a
  obtain ⟨x, hx, h'⟩ := Z.foundation p ⟨a, by simp [hp]⟩
  have : x = a := by simpa [hp] using hx
  subst this
  exact h' x h hx
theorem cyc (Z : ZF E) (a b c : M) (h1 : E a b) (h2 : E b c) (h3 : E c a) : False := by
  obtain ⟨p, hp⟩ := Z.pairing a b
  obtain ⟨t, ht⟩ := ins Z p c
  obtain ⟨x, hx, h'⟩ := Z.foundation t ⟨a, by simp [ht, hp]⟩
  simp only [ht, hp] at hx h'
  rcases hx with (rfl | rfl) | rfl
  · exact h' c h3 (Or.inr rfl)
  · exact h' a h1 (by simp)
  · exact h' b h2 (by simp)
theorem cyc2 (Z : ZF E) (a b : M) (h1 : E a b) (h2 : E b a) : False := by
  obtain ⟨p, hp⟩ := Z.pairing a b
  obtain ⟨x, hx, h'⟩ := Z.foundation p ⟨a, by simp [hp]⟩
  simp only [hp] at hx h'
  rcases hx with rfl | rfl
  · exact h' b h2 (Or.inr rfl)
  · exact h' a h1 (by simp)
theorem od_mem (Z : ZF E) {a b : M} (ha : Od E a) (h : E b a) : Od E b := by
  refine ⟨fun c hc d hd => ?_, fun c d hc hd => ha.2 c d (ha.1 b h c hc) (ha.1 b h d hd)⟩
  have hca := ha.1 b h c hc
  rcases ha.2 d b (ha.1 c hca d hd) h with h1 | rfl | h1
  · exact h1
  · exact (cyc2 Z _ _ hc hd).elim
  · exact (cyc Z b d c h1 hd hc).elim
theorem od_sub (Z : ZF E) {a c : M} (ha : Od E a) (hc : Od E c) (h : ∀ q, E q c → E q a)
    (hn : c ≠ a) : E c a := by
  obtain ⟨d, hd⟩ := sep Z (P := fun M E e => ¬ E (e 0) (e 1)) (Dfn.neg (Dfn.el _ _))
    (cons c (fun _ => c)) a
  simp only [cons] at hd
  have hne : ∃ x, E x d := by
    by_contra h'
    push_neg at h'
    refine hn (Z.ext _ _ fun x => ⟨h x, fun hx => ?_⟩)
    by_contra h2
    exact h' x ((hd x).2 ⟨hx, h2⟩)
  obtain ⟨x, hx, hm⟩ := Z.foundation d hne
  obtain ⟨hxa, hxc⟩ := (hd x).1 hx
  have : x = c := by
    refine Z.ext _ _ fun y => ⟨fun hy => ?_, fun hy => ?_⟩
    · by_contra h2
      exact hm y hy ((hd y).2 ⟨ha.1 x hxa y hy, h2⟩)
    · rcases ha.2 y x (h y hy) hxa with h1 | rfl | h1
      · exact h1
      · exact (hxc hy).elim
      · exact (hxc (hc.1 y hy x h1)).elim
  exact this ▸ hxa
theorem od_tot (Z : ZF E) {a b : M} (ha : Od E a) (hb : Od E b) : E a b ∨ a = b ∨ E b a := by
  obtain ⟨c, hc⟩ := sep Z (P := fun M E e => E (e 0) (e 1)) (Dfn.el _ _)
    (cons b (fun _ => b)) a
  simp only [cons] at hc
  have oc : Od E c := by
    refine ⟨fun x hx y hy => ?_, fun x y hx hy => ha.2 x y ((hc x).1 hx).1 ((hc y).1 hy).1⟩
    obtain ⟨h1, h2⟩ := (hc x).1 hx
    exact (hc y).2 ⟨ha.1 x h1 y hy, hb.1 x h2 y hy⟩
  by_cases h1 : c = a
  · subst h1
    by_cases h2 : c = b
    · exact Or.inr (Or.inl h2)
    · exact Or.inl (od_sub Z hb oc (fun q hq => ((hc q).1 hq).2) h2)
  · have h3 := od_sub Z ha oc (fun q hq => ((hc q).1 hq).1) h1
    by_cases h2 : c = b
    · subst h2; exact Or.inr (Or.inr h3)
    · have h4 := od_sub Z hb oc (fun q hq => ((hc q).1 hq).2) h2
      exact (irr Z c ((hc c).2 ⟨h3, h4⟩)).elim
theorem od_succ (Z : ZF E) {a s : M} (ha : Od E a) (hs : ∀ q, E q s ↔ E q a ∨ q = a) :
    Od E s := by
  refine ⟨fun b hb c hc => ?_, fun b c hb hc => ?_⟩
  · rw [hs] at hb ⊢
    rcases hb with hb | rfl
    · exact Or.inl (ha.1 b hb c hc)
    · exact Or.inl hc
  · rw [hs] at hb hc
    rcases hb with hb | rfl <;> rcases hc with hc | rfl
    · exact ha.2 b c hb hc
    · exact Or.inl hb
    · exact Or.inr (Or.inr hc)
    · exact Or.inr (Or.inl rfl)

theorem mk_pair (Z : ZF E) (a b : M) : ∃ p, IsPair E p a b := by
  obtain ⟨s, hs⟩ := Z.pairing a a
  obtain ⟨t, ht⟩ := Z.pairing a b
  obtain ⟨p, hp⟩ := Z.pairing s t
  exact ⟨p, s, t, by simpa using hs, ht, hp⟩
theorem pair_inj {p a b c d : M} (h : IsPair E p a b) (h' : IsPair E p c d) :
    a = c ∧ b = d := by
  obtain ⟨s, t, h1, h2, h3⟩ := h
  obtain ⟨s', t', h1', h2', h3'⟩ := h'
  have hac : a = c := by
    rcases (h3' s).1 ((h3 s).2 (Or.inl rfl)) with rfl | rfl
    · exact (h1' a).1 ((h1 a).2 rfl)
    · exact ((h1 c).1 ((h2' c).2 (Or.inl rfl))).symm
  subst hac
  refine ⟨rfl, ?_⟩
  have e1 := (h3' t).1 ((h3 t).2 (Or.inr rfl))
  have e2 := (h3 t').1 ((h3' t').2 (Or.inr rfl))
  have b1 := (h2 b).2 (Or.inr rfl)
  have d1 := (h2' d).2 (Or.inr rfl)
  grind

/-- the bijection with ordinals -/
theorem ex_o (C : Correlates E G) : ∃ o : M → M, (∀ y, Od E (o y) ∧ Rep E G (o y) y) ∧
    (∀ a, Od E a → ∃ y, o y = a) ∧ (∀ x y, Ls G E x y ↔ E (o x) (o y)) ∧
    ∀ x y, o x = o y → x = y := by
  choose o ho hu using C.2
  have ho' : ∀ y, Od E (o y) ∧ Rep E G (o y) y := ho
  refine ⟨o, ho', fun a ha => ?_, fun x y => ⟨?_, fun h => ⟨_, _, ho x, ho y, h⟩⟩, fun x y h => ?_⟩
  · obtain ⟨x, hx, -⟩ := C.1 a ha
    exact ⟨x, (hu x a ⟨ha, hx⟩).symm⟩
  · rintro ⟨a, b, h1, h2, h3⟩
    rwa [← hu x a h1, ← hu y b h2]
  · exact (C.1 (o x) (ho' x).1).unique (ho x).2 (h ▸ (ho y).2)

theorem ls_irr (Z : ZF E) (C : Correlates E G) (x : M) : ¬ Ls G E x x := by
  obtain ⟨o, h1, h2, h3, h4⟩ := ex_o C
  rw [h3]; exact irr Z _
theorem ls_trans (C : Correlates E G) {x y z : M} (h : Ls G E x y) (h' : Ls G E y z) :
    Ls G E x z := by
  obtain ⟨o, h1, h2, h3, h4⟩ := ex_o C
  rw [h3] at *
  exact (h1 z).1.1 _ h' _ h
theorem ls_tot (Z : ZF E) (C : Correlates E G) (x y : M) :
    Ls G E x y ∨ x = y ∨ Ls G E y x := by
  obtain ⟨o, h1, h2, h3, h4⟩ := ex_o C
  rw [h3, h3]
  rcases od_tot Z (h1 x).1 (h1 y).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (h4 _ _ h))
  · exact Or.inr (Or.inr h)

theorem least (Z : ZF E) (C : Correlates E G) {P} (hP : Dfn P) (e : ℕ → M)
    (hx : ∃ x, P M E (cons x e)) :
    ∃ x, P M E (cons x e) ∧ ∀ y, Ls G E y x → ¬ P M E (cons y e) := by
  obtain ⟨o, h1, h2, h3, h4⟩ := ex_o C
  obtain ⟨x, hx⟩ := hx
  have hD : Dfn (fun M E e => ∃ x', (Od E (e 0) ∧ Rep E G (e 0) x') ∧
      P M E (cons x' (fun n => e (n + 1)))) := by
    refine Dfn.ex (((Dfn.od _).and (Dfn.rep G _ _)).and ?_)
    refine (hP.sub (fun n => if n = 0 then 0 else n + 1)).congr fun M E e => ?_
    have : (fun n => e (if n = 0 then 0 else n + 1)) = cons (e 0) (fun n => e (n + 1 + 1)) := by
      funext n; cases n <;> simp [cons]
    rw [this]
  obtain ⟨A, hA⟩ := sep Z hD e (o x)
  simp only [cons] at hA
  by_cases hne : ∃ q, E q A
  · obtain ⟨q, hq, hm⟩ := Z.foundation A hne
    obtain ⟨hqx, x', hr, hp⟩ := (hA q).1 hq
    refine ⟨x', hp, fun y hy hpy => ?_⟩
    have hq' : q = o x' := (C.2 x').unique hr (h1 x')
    rw [h3, ← hq'] at hy
    exact hm _ hy ((hA _).2 ⟨(h1 x).1.1 _ hqx _ hy, y, h1 y, hpy⟩)
  · refine ⟨x, hx, fun y hy hpy => hne ⟨o y, (hA _).2 ⟨(h3 _ _).1 hy, y, h1 y, hpy⟩⟩⟩

theorem fn_down (C : Correlates E G) {x y : M} (hx : Fn G E x) (h : Ls G E y x) : Fn G E y := by
  intro z hz
  refine hx z (Or.inl ?_)
  rcases hz with hz | rfl
  · exact ls_trans C hz h
  · exact h

theorem ind (Z : ZF E) (C : Correlates E G) {P} (hP : Dfn P) (e : ℕ → M)
    (h0 : ∀ z, Zr G E z → P M E (cons z e))
    (hs : ∀ x y, Fn G E x → P M E (cons x e) → Sc G E x y → P M E (cons y e)) :
    ∀ x, Fn G E x → P M E (cons x e) := by
  intro x hx
  by_contra hn
  obtain ⟨y, hy, hm⟩ := least Z C hP.neg e ⟨x, hn⟩
  have hyx : Ls G E y x ∨ y = x := by
    rcases ls_tot Z C y x with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hm x h hn).elim
  have hfy : Fn G E y := by
    rcases hyx with h | rfl
    · exact fn_down C hx h
    · exact hx
  rcases hx y hyx with h | ⟨u, hu⟩
  · exact hy (h0 y h)
  · exact hy (hs u y (fn_down C hfy hu.1) (not_not.1 (hm u hu.1)) hu)

theorem ex_sc (Z : ZF E) (C : Correlates E G) (x : M) : ∃ y, Sc G E x y := by
  obtain ⟨o, h1, h2, h3, h4⟩ := ex_o C
  obtain ⟨s, hs⟩ := ins Z (o x) (o x)
  obtain ⟨y, rfl⟩ := h2 s (od_succ Z (h1 x).1 hs)
  refine ⟨y, (h3 _ _).2 ((hs _).2 (Or.inr rfl)), fun u hu => ?_⟩
  rcases ls_tot Z C u y with h | h | h
  · rw [h3] at hu h
    rcases (hs _).1 h with h | h
    · exact (cyc2 Z _ _ hu h).elim
    · rw [h] at hu; exact (irr Z _ hu).elim
  · exact Or.inl h
  · exact Or.inr h
theorem sc_uniq (Z : ZF E) (C : Correlates E G) {x y y' : M} (h : Sc G E x y)
    (h' : Sc G E x y') : y = y' := by
  rcases h.2 y' h'.1 with h1 | h1
  · exact h1.symm
  · rcases h'.2 y h.1 with h2 | h2
    · exact h2
    · exact (ls_irr Z C _ (ls_trans C h1 h2)).elim
theorem sc_inj (Z : ZF E) (C : Correlates E G) {x x' y : M} (h : Sc G E x y)
    (h' : Sc G E x' y) : x = x' := by
  rcases ls_tot Z C x x' with h1 | h1 | h1
  · rcases h.2 _ h1 with h2 | h2
    · subst h2; exact (ls_irr Z C _ h'.1).elim
    · exact (ls_irr Z C _ (ls_trans C h2 h'.1)).elim
  · exact h1
  · rcases h'.2 _ h1 with h2 | h2
    · subst h2; exact (ls_irr Z C _ h.1).elim
    · exact (ls_irr Z C _ (ls_trans C h2 h.1)).elim
theorem sc_fn (Z : ZF E) (C : Correlates E G) {x y : M} (h : Sc G E x y) (hx : Fn G E x) :
    Fn G E y := by
  intro u hu
  rcases hu with hu | rfl
  · rcases ls_tot Z C u x with h1 | h1 | h1
    · exact hx u (Or.inl h1)
    · exact hx u (Or.inr h1)
    · rcases h.2 u h1 with rfl | h2
      · exact Or.inr ⟨x, h⟩
      · exact (ls_irr Z C _ (ls_trans C hu h2)).elim
  · exact Or.inr ⟨x, h⟩
theorem zr_uniq (Z : ZF E) (C : Correlates E G) {x y : M} (h : Zr G E x) (h' : Zr G E y) :
    x = y := by
  rcases ls_tot Z C x y with h1 | h1 | h1
  · exact (h' _ h1).elim
  · exact h1
  · exact (h _ h1).elim
theorem zr_fn {x : M} (h : Zr G E x) : Fn G E x := by
  rintro y (hy | rfl)
  · exact (h y hy).elim
  · exact Or.inl h
theorem ex_zr (Z : ZF E) (C : Correlates E G) : ∃ z, Zr G E z := by
  obtain ⟨o, h1, h2, h3, h4⟩ := ex_o C
  obtain ⟨w, ⟨z, -, hz⟩, -⟩ := Z.infinity
  obtain ⟨y, rfl⟩ := h2 z ⟨fun b hb => (hz b hb).elim, fun b c hb => (hz b hb).elim⟩
  exact ⟨y, fun x hx => hz _ ((h3 _ _).1 hx)⟩

theorem inf (Z : ZF E) (C : Correlates E G) : ∃ x, ¬ Fn G E x := by
  by_contra hall
  push_neg at hall
  obtain ⟨o, h1, h2, h3, h4⟩ := ex_o C
  obtain ⟨w, ⟨z, hzw, hz⟩, hw⟩ := Z.infinity
  have key : ∀ x, Fn G E x → ∃ a, (Od E a ∧ Rep E G a x) ∧ E a w := by
    refine ind Z C (P := fun M E e => ∃ a, (Od E a ∧ Rep E G a (e 0)) ∧ E a (e 1))
      (Dfn.ex (((Dfn.od _).and (Dfn.rep G _ _)).and (Dfn.el _ _))) (cons w fun _ => w) ?_ ?_
    · intro x hx
      refine ⟨o x, h1 x, ?_⟩
      have : o x = z := by
        refine Z.ext _ _ fun q => ⟨fun hq => ?_, fun hq => (hz q hq).elim⟩
        obtain ⟨y, rfl⟩ := h2 q (od_mem Z (h1 x).1 hq)
        exact (hx y ((h3 _ _).2 hq)).elim
      rw [this]; exact hzw
    · rintro x y - ⟨a, ha, haw⟩ hxy
      change Od E a ∧ Rep E G a x at ha
      change E a w at haw
      have : a = o x := (C.2 x).unique ha (h1 x)
      subst this
      obtain ⟨s, hsw, hs⟩ := hw _ haw
      refine ⟨o y, h1 y, ?_⟩
      have : o y = s := by
        refine Z.ext _ _ fun q => ⟨fun hq => ?_, fun hq => ?_⟩
        · obtain ⟨u, rfl⟩ := h2 q (od_mem Z (h1 y).1 hq)
          rw [hs]
          rcases ls_tot Z C u x with h | h | h
          · exact Or.inl ((h3 _ _).1 h)
          · exact Or.inr (by rw [h])
          · rcases hxy.2 u h with rfl | h'
            · exact (irr Z _ hq).elim
            · exact (cyc2 Z _ _ hq ((h3 _ _).1 h')).elim
        · have hxy' := (h3 _ _).1 hxy.1
          rcases (hs _).1 hq with h | rfl
          · exact (h1 y).1.1 _ hxy' _ h
          · exact hxy'
      change E (o y) w
      rw [this]; exact hsw
  obtain ⟨A, hA⟩ := sep Z (P := fun M E e => Od E (e 0)) (Dfn.od _) (fun _ => w) w
  have hA' : ∀ q, E q A ↔ Od E q := by
    refine fun q => (hA q).trans ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    obtain ⟨y, rfl⟩ := h2 q h
    obtain ⟨a, ha, haw⟩ := key y (hall y)
    have : a = o y := (C.2 y).unique ha (h1 y)
    exact this ▸ haw
  refine irr Z A ((hA' A).2 ⟨fun b hb c hc => ?_, fun b c hb hc => ?_⟩)
  · rw [hA'] at *
    exact od_mem Z hb hc
  · rw [hA'] at *
    exact od_tot Z hb hc

theorem rec_zero (Z : ZF E) {b n : M} {H : M → M → Prop} (hn : Zr G E n)
    (z : M) : Rec G E b H n z ↔ z = b := by
  constructor
  · rintro ⟨f, p, hf, hp, hpp⟩
    rcases hf p hp with ⟨z', hz', h⟩ | ⟨n', u, m, v, q, hq, hqp, hH, hs, h⟩
    · exact (pair_inj hpp h).2
    · obtain ⟨rfl, -⟩ := pair_inj hpp h
      exact (hn _ hs.1).elim
  · rintro rfl
    obtain ⟨p, hp⟩ := mk_pair Z n z
    obtain ⟨f, hf⟩ := Z.pairing p p
    refine ⟨f, p, fun q hq => Or.inl ⟨n, hn, ?_⟩, (hf p).2 (Or.inl rfl), hp⟩
    have : q = p := by simpa [hf] using hq
    exact this ▸ hp
theorem rec_succ (Z : ZF E) (C : Correlates E G) {b n m z v : M} {H : M → M → Prop}
    (hs : Sc G E n m) (hz : ∀ z', Rec G E b H n z' ↔ z' = z) (hv : ∀ v', H z v' ↔ v' = v)
    (z' : M) : Rec G E b H m z' ↔ z' = v := by
  constructor
  · rintro ⟨f, p, hf, hp, hpp⟩
    rcases hf p hp with ⟨z', hz', h⟩ | ⟨n', u, m', v', q, hq, hqp, hH, hs', h⟩
    · obtain ⟨rfl, -⟩ := pair_inj hpp h
      exact (hz' _ hs.1).elim
    · obtain ⟨rfl, rfl⟩ := pair_inj hpp h
      obtain rfl := sc_inj Z C hs hs'
      obtain rfl := (hz u).1 ⟨f, q, hf, hq, hqp⟩
      exact (hv _).1 hH
  · rintro rfl
    obtain ⟨f, q, hf, hq, hqp⟩ := (hz z).2 rfl
    obtain ⟨p, hp⟩ := mk_pair Z m z'
    obtain ⟨g, hg⟩ := ins Z f p
    refine ⟨g, p, fun r hr => ?_, (hg p).2 (Or.inr rfl), hp⟩
    rcases (hg r).1 hr with h | rfl
    · rcases hf r h with h | ⟨n', u, m', v', q', hq', h⟩
      · exact Or.inl h
      · exact Or.inr ⟨n', u, m', v', q', (hg _).2 (Or.inl hq'), h⟩
    · exact Or.inr ⟨n, z, m, z', q, (hg _).2 (Or.inl hq), hqp, (hv _).2 rfl, hs, hp⟩

theorem sc_fun (Z : ZF E) (C : Correlates E G) {u v : M} (h : Sc G E u v) (v' : M) :
    Sc G E u v' ↔ v' = v :=
  ⟨fun h' => sc_uniq Z C h' h, fun h' => h' ▸ h⟩

theorem ad_total (Z : ZF E) (C : Correlates E G) {x : M} (hx : Fn G E x) :
    ∀ y, Fn G E y → ∃ z, Fn G E z ∧ ∀ z', Ad G E x y z' ↔ z' = z := by
  refine ind Z C (P := fun M E e => ∃ z, Fn G E z ∧ ∀ z', Ad G E (e 1) (e 0) z' ↔ z' = z)
    (Dfn.ex ((Dfn.fn G _).and (Dfn.all ((Dfn.ad G _ _ _).iff (Dfn.eq _ _))))) (cons x fun _ => x)
    ?_ ?_
  · exact fun z hz => ⟨x, hx, fun z' => rec_zero Z hz z'⟩
  · rintro n m hn ⟨z, hz, h⟩ hs
    obtain ⟨v, hv⟩ := ex_sc Z C z
    exact ⟨v, sc_fn Z C hv hz, fun z' => rec_succ Z C hs h (sc_fun Z C hv) z'⟩
theorem mu_iff (Z : ZF E) (C : Correlates E G) {x y z b : M} (hb : Zr G E b) :
    Mu G E x y z ↔ Rec G E b (fun u v => Ad G E u x v) y z := by
  constructor
  · rintro ⟨b', hb', h⟩
    rwa [zr_uniq Z C hb hb']
  · exact fun h => ⟨b, hb, h⟩
theorem mu_total (Z : ZF E) (C : Correlates E G) {x : M} (hx : Fn G E x) :
    ∀ y, Fn G E y → ∃ z, Fn G E z ∧ ∀ z', Mu G E x y z' ↔ z' = z := by
  obtain ⟨b, hb⟩ := ex_zr Z C
  refine ind Z C (P := fun M E e => ∃ z, Fn G E z ∧ ∀ z', Mu G E (e 1) (e 0) z' ↔ z' = z)
    (Dfn.ex ((Dfn.fn G _).and (Dfn.all ((Dfn.mu G _ _ _).iff (Dfn.eq _ _))))) (cons x fun _ => x)
    ?_ ?_
  · exact fun z hz => ⟨b, zr_fn hb, fun z' => (mu_iff Z C hb).trans (rec_zero Z hz z')⟩
  · rintro n m hn ⟨z, hz, h⟩ hs
    obtain ⟨v, hv, hv'⟩ := ad_total Z C hz x hx
    exact ⟨v, hv, fun z' => (mu_iff Z C hb).trans
      (rec_succ Z C hs (fun z' => (mu_iff Z C hb).symm.trans (h z')) hv' z')⟩

theorem upd (e : ℕ → M) (i : ℕ) (x : M) :
    Function.update e i x = fun n => cons x e (if n = i then 0 else n + 1) := by
  funext n
  by_cases h : n = i <;> simp [h, cons]

theorem arith (Z : ZF E) (C : Correlates E G) : OrdinalArithmetic (ofE G E) where
  irrefl := ls_irr Z C
  trans x y z := ls_trans C
  total := ls_tot Z C
  least φ e i h := by
    simp only [upd] at h ⊢
    exact least Z C ((Dfn.oat G φ).sub (fun n => if n = i then 0 else n + 1)) e h
  zero := by
    obtain ⟨z, hz⟩ := ex_zr Z C
    exact ⟨z, hz, zr_fn hz⟩
  succ x := by
    obtain ⟨y, hy⟩ := ex_sc Z C x
    exact ⟨y, hy, sc_fn Z C hy⟩
  succ_ne_zero x y h h' := h' x h.1
  succ_inj x x' y h h' := sc_inj Z C h h'
  add_total x y hx hy := ad_total Z C hx y hy
  add_zero x z hx hz := (rec_zero Z hz x).2 rfl
  add_succ x y y' u v hx hy hs hu hv := by
    obtain ⟨z, hz, h⟩ := ad_total Z C hx y hy
    obtain rfl := (h u).1 hu
    exact (rec_succ Z C hs h (sc_fun Z C hv) v).2 rfl
  mul_total x y hx hy := mu_total Z C hx y hy
  mul_zero x z hx hz := (mu_iff Z C hz).2 ((rec_zero Z hz z).2 rfl)
  mul_succ x y y' u v hx hy hs hu hv := by
    obtain ⟨b, hb⟩ := ex_zr Z C
    obtain ⟨z, hz, h⟩ := mu_total Z C hx y hy
    obtain rfl := (h u).1 hu
    obtain ⟨w, hw, hw'⟩ := ad_total Z C hz x hx
    obtain rfl := (hw' v).1 hv
    exact (mu_iff Z C hb).2
      ((rec_succ Z C hs (fun z' => (mu_iff Z C hb).symm.trans (h z')) hw' v).2 rfl)
  induction φ e i h0 hs := by
    simp only [upd] at h0 hs ⊢
    exact ind Z C ((Dfn.oat G φ).sub (fun n => if n = i then 0 else n + 1)) e h0 hs
  infinite := inf Z C

theorem iso {K : Type} {E' : K → K → Prop} (g : K → M) (gi : Function.Injective g)
    (gs : Function.Surjective g) (h : ∀ a b, E' a b ↔ E (g a) (g b)) (φ : SetFm) :
    ∀ e : ℕ → K, Sat (mem E') φ e ↔ Sat (mem E) φ (fun n => g (e n)) := by
  induction φ with
  | atom p => exact fun e => h _ _
  | eq i j => exact fun e => gi.eq_iff.symm
  | neg φ ih => exact fun e => not_congr (ih e)
  | and φ ψ h1 h2 => exact fun e => and_congr (h1 e) (h2 e)
  | all i φ ih =>
    intro e
    have : ∀ x, (fun n => g (Function.update e i x n)) =
        Function.update (fun n => g (e n)) i (g x) := by
      intro x; funext n
      by_cases hn : n = i
      · subst hn; simp
      · simp [hn]
    simp only [Sat, ih, this]
    exact ⟨fun h y => by obtain ⟨x, rfl⟩ := gs y; exact h x, fun h x => h _⟩

theorem sat_tr {N : Type} (S : OStr N) (φ : SetFm) :
    ∀ e, Sat S.I (tr φ) e ↔ Sat (mem S.el) φ e := by
  induction φ with
  | atom p => exact fun e => Iff.rfl
  | eq i j => exact fun e => Iff.rfl
  | neg φ ih => exact fun e => not_congr (ih e)
  | and φ ψ h1 h2 => exact fun e => and_congr (h1 e) (h2 e)
  | all i φ ih => exact fun e => forall_congr' fun x => ih _

def iffF (φ ψ : Fm OAt) : Fm OAt := .and (.neg (.and φ (.neg ψ))) (.neg (.and ψ (.neg φ)))
theorem sat_iffF {N : Type} (S : OStr N) (φ ψ : Fm OAt) (e : ℕ → N) :
    Sat S.I (iffF φ ψ) e ↔ (Sat S.I φ e ↔ Sat S.I ψ e) := by
  simp only [iffF, Sat]; tauto

theorem ex_B (G : SetFm) : ∃ B : Set (Fm OAt), B.Finite ∧ ∀ (N : Type) (S : OStr N),
    Models S.I B ↔ S = ofE G S.el := by
  obtain ⟨l, hl⟩ := Dfn.ls G 0 1
  obtain ⟨a, ha⟩ := Dfn.ad G 0 1 2
  obtain ⟨m, hm⟩ := Dfn.mu G 0 1 2
  refine ⟨{iffF (.atom (.lt 0 1)) (tr l), iffF (.atom (.add 0 1 2)) (tr a),
    iffF (.atom (.mul 0 1 2)) (tr m)}, by simp, fun N S => ?_⟩
  simp only [Models, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    sat_iffF, sat_tr, hl, ha, hm]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨L, A, U, F⟩ := S
    simp only [ofE, OStr.mk.injEq, and_true]
    refine ⟨?_, ?_, ?_⟩
    · funext x y; exact propext (h1 (cons x (cons y fun _ => x)))
    · funext x y z; exact propext (h2 (cons x (cons y fun _ => z)))
    · funext x y z; exact propext (h3 (cons x (cons y fun _ => z)))
  · intro h
    rw [h]
    exact ⟨fun e => Iff.rfl, fun e => Iff.rfl, fun e => Iff.rfl⟩
end sets

theorem models_ORD {N : Type} (S : OStr N) (T : Set SetFm) (B : Set (Fm OAt)) :
    Models S.I (ORD T B) ↔ Models (mem S.el) T ∧ Models S.I B := by
  constructor
  · intro h
    exact ⟨fun φ hφ e => (sat_tr S φ e).1 (h _ (Or.inl ⟨φ, hφ, rfl⟩) e),
      fun φ hφ e => h φ (Or.inr hφ) e⟩
  · rintro ⟨h1, h2⟩ φ (⟨ψ, hψ, rfl⟩ | hφ) e
    · exact (sat_tr S ψ e).2 (h1 ψ hψ e)
    · exact h2 φ hφ e

/-- the structure on the ordinals -/
theorem ordS {M : Type} {G : SetFm} {E : M → M → Prop} (C : Correlates E G) :
    ∃ (S : OStr {a // OMA.S_mo_133684.Ord E a}) (g : {a // OMA.S_mo_133684.Ord E a} → M),
      Function.Injective g ∧ Function.Surjective g ∧ (∀ a b, S.el a b ↔ E (g a) (g b)) ∧
      S = ofE G S.el ∧ (∀ a b, S.lt a b ↔ E a.1 b.1) ∧
      ∀ a b, S.el a b ↔ ∃ x y, Rep E G a.1 x ∧ Rep E G b.1 y ∧ E x y := by
  choose g hg hu using fun a : {a // OMA.S_mo_133684.Ord E a} => C.1 a.1 a.2
  have gi : Function.Injective g := fun a b h =>
    Subtype.ext ((C.2 (g a)).unique ⟨a.2, hg a⟩ ⟨b.2, h ▸ hg b⟩)
  have gs : Function.Surjective g := by
    intro x
    obtain ⟨a, ⟨ha, hr⟩, -⟩ := C.2 x
    exact ⟨⟨a, ha⟩, (hu ⟨a, ha⟩ x hr).symm⟩
  refine ⟨ofE G (fun a b => E (g a) (g b)), g, gi, gs, fun a b => Iff.rfl, rfl, fun a b => ?_,
    fun a b => ⟨fun h => ⟨_, _, hg a, hg b, h⟩, ?_⟩⟩
  · obtain ⟨φ, hφ⟩ := Dfn.ls G 0 1
    have h1 := hφ _ (fun a b => E (g a) (g b)) (cons a fun _ => b)
    have h2 := hφ _ E (fun n => g (cons a (fun _ => b) n))
    have h3 := iso g gi gs (E := E) (fun a b => Iff.rfl) φ (cons a fun _ => b)
    refine (h1.symm.trans (h3.trans h2)).trans ?_
    constructor
    · rintro ⟨a', b', h, h', hE⟩
      have e1 : a' = a.1 := (C.2 (g a)).unique h ⟨a.2, hg a⟩
      have e2 : b' = b.1 := (C.2 (g b)).unique h' ⟨b.2, hg b⟩
      rwa [← e1, ← e2]
    · exact fun h => ⟨a.1, b.1, ⟨a.2, hg a⟩, ⟨b.2, hg b⟩, h⟩
  · rintro ⟨x, y, hx, hy, h⟩
    rw [hu a x hx, hu b y hy] at h
    exact h

end OMA_Helpers

open OMA.S_mo_133684 OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_133684.main := by
  intro G
  obtain ⟨B, hB, hS⟩ := ex_B G
  refine ⟨B, hB, fun T hT => ⟨fun N S hN hM => ?_, fun M E hM hE => ?_, fun φ => ⟨?_, ?_⟩⟩⟩
  · rw [models_ORD, hS] at hM
    obtain ⟨h1, h2⟩ := hM
    obtain ⟨Z, C⟩ := hT N S.el hN h1
    refine ⟨by rw [h2]; exact arith Z C, h1, ?_⟩
    obtain ⟨o, a1, a2, a3, a4⟩ := ex_o C
    refine ⟨o, a1, a2, fun x y => ?_⟩
    rw [← a3]
    exact iff_of_eq (congrFun (congrFun (congrArg OStr.lt h2) x) y)
  · obtain ⟨Z, C⟩ := hT M E hM hE
    obtain ⟨S, g, gi, gs, h1, h2, h3, h4⟩ := ordS C
    exact ⟨S, (models_ORD S T B).2 ⟨fun φ hφ e => (iso g gi gs h1 φ e).2 (hE φ hφ _),
      (hS _ S).2 h2⟩, h3, h4⟩
  · intro h N S hN hM e
    exact (sat_tr S φ e).2 (h N S.el hN ((models_ORD S T B).1 hM).1 e)
  · intro h M E hM hE e
    obtain ⟨Z, C⟩ := hT M E hM hE
    obtain ⟨S, g, gi, gs, h1, h2, h3, h4⟩ := ordS C
    have h5 := h _ S (hM.map fun x => (gs x).choose) ((models_ORD S T B).2
      ⟨fun φ hφ e => (iso g gi gs h1 φ e).2 (hE φ hφ _), (hS _ S).2 h2⟩)
      (fun n => (gs (e n)).choose)
    rw [sat_tr, iso g gi gs h1] at h5
    have : (fun n => g (gs (e n)).choose) = e := funext fun n => (gs (e n)).choose_spec
    rwa [this] at h5
