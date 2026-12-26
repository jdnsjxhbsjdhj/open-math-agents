import OMAStatements.S_mo_58007

-- Disproof of mo-58007
-- Credit: @mjkang-estrella

/-!
# No idempotent mean on the free LD system for the indicated order of integration

Source: https://mathoverflow.net/questions/58007 (statement formalized by @petepp2).

The new step is recovering both factors of a product almost surely, despite
the noninjectivity of the operation. Use the locally finite exhaustion by cuts
of derived terms. The product lands in a gap just above its left factor on
the first level containing that factor, for almost every pair in the given
order of integration. This also makes the coloring well-founded by level.

References and credit:
* J. T. Moore, Nonexistence of idempotent means on free binary systems,
  https://pi.math.cornell.edu/~justin/Ftp/no_idempotent.pdf, section 2,
  for the recursive sets behind the contradiction. The Left to Solve notes
  (including @SirMacke and @perturbedmuffin) explain why literal injectivity
  is not available on this quotient and why the order of integration matters.
* P. Dehornoy, A Normal Form for the Free Left Distributive Law,
  https://dehornoy.lmno.cnrs.fr/Papers/Dfd.pdf, sections 1 and 2,
  for the derivative and cut calculus and descents.
* R. Laver, A division algorithm for the free left distributive algebra,
  https://arxiv.org/abs/math/9204203, Theorem 1 and division forms,
  for the order properties and the initial idea for separating products.
* For the shifted braid construction and positivity via an Artin action see
  P. Dehornoy et al., Ordering Braids, chapter IX,
  https://dehornoy.lmno.cnrs.fr/Books/Ordering/Dhr.pdf. We use involutory
  letters and prove all needed braid properties below.
-/

open OMA.S_mo_58007

namespace LDProof

/-! ## Acyclicity via braid operations

This is the shifted-conjugacy argument for the Dehornoy order. We give the
small part of the braid facts needed here directly. The Artin action is taken
on words with involutory letters, so adjacent equal letters cancel.
-/
namespace Action

abbrev W := {l : List ℕ // l.IsChain (· ≠ ·)}
abbrev Perm := Equiv.Perm W

def nil : W := ⟨[], by simp⟩

def flipHead (i : ℕ) (l : List ℕ) : List ℕ :=
  if l.head? = some i then l.tail else i :: l

lemma chain_flip (i : ℕ) {l : List ℕ} (h : l.IsChain (· ≠ ·)) :
    (flipHead i l).IsChain (· ≠ ·) := by
  unfold flipHead
  split
  · exact h.tail
  · rename_i hi
    refine List.isChain_cons.mpr ⟨?_, h⟩
    rintro y hy rfl
    exact hi hy

def p (i : ℕ) : Perm :=
  Function.Involutive.toPerm (fun w : W => ⟨flipHead i w.1, chain_flip i w.2⟩) (by
    intro w
    apply Subtype.ext
    change flipHead i (flipHead i w.1) = w.1
    rcases w with ⟨_ | ⟨j, l⟩, h⟩
    · simp [flipHead]
    by_cases he : j = i
    · subst j
      have hn : l.head? ≠ some i := fun e => (List.isChain_cons.mp h).1 i e rfl
      simp [flipHead, hn]
    · simp [flipHead, he])

def head (w : W) : Option ℕ := w.1.head?

@[simp] lemma p_sq (i : ℕ) : p i * p i = 1 := by
  have h : (p i)⁻¹ = p i := rfl
  exact h ▸ inv_mul_cancel (p i)

@[simp] lemma p_twice (i : ℕ) (w : W) : p i (p i w) = w := by
  rw [← Equiv.Perm.mul_apply, p_sq]; rfl

lemma push (i : ℕ) {w : W} (h : head w ≠ some i) : (p i w).1 = i :: w.1 :=
  if_neg h

lemma first (i : ℕ) {w : W} (h : head w ≠ some i) : head (p i w) = some i := by
  rw [head, push i h]; rfl

lemma splitHead {i : ℕ} {w : W} (h : head w = some i) :
    ∃ v : W, head v ≠ some i ∧ w = p i v := by
  rcases w with ⟨_ | ⟨j, l⟩, hl⟩
  · cases h
  have he : j = i := Option.some.inj h
  subst j
  have h' := List.isChain_cons.mp hl
  have hn : l.head? ≠ some i := fun e => h'.1 i e rfl
  exact ⟨⟨l, h'.2⟩, hn, Subtype.ext (push i (w := ⟨l,h'.2⟩) hn).symm⟩

lemma word_ind {C : W → Prop} (hn : C nil)
    (hp : ∀ i w, head w ≠ some i → C w → C (p i w)) : ∀ w, C w := by
  rintro ⟨l, hl⟩
  induction l with
  | nil => exact hn
  | cons i l ih =>
    have h := List.isChain_cons.mp hl
    let w : W := ⟨l, h.2⟩
    have hw : head w ≠ some i := fun e => h.1 i e rfl
    have eq : (⟨i :: l, hl⟩ : W) = p i w := Subtype.ext (push i hw).symm
    rw [eq]
    exact hp i w hw (ih h.2)

def rule (a b i : ℕ) : Perm :=
  if i = a then p a * p b * p a else if i = b then p a else p i

lemma rule_twice (a b i : ℕ) (w : W) : rule a b i (rule a b i w) = w := by
  unfold rule
  split_ifs <;> simp

def act (a b : ℕ) (w : W) := w.1.foldr (fun i v => rule a b i v) nil

@[simp] lemma act_nil (a b : ℕ) : act a b nil = nil := rfl

lemma act_p (a b i : ℕ) (w : W) : act a b (p i w) = rule a b i (act a b w) := by
  have push_rule : ∀ v : W, head v ≠ some i →
      act a b (p i v) = rule a b i (act a b v) := by
    intro v h
    unfold act; rw [push i h]; rfl
  by_cases he : head w = some i
  · obtain ⟨v, hv, rfl⟩ := splitHead he
    rw [p_twice, push_rule v hv, rule_twice]
  exact push_rule w he

lemma act_inv (a b : ℕ) (h : a ≠ b) : ∀ w, act a b (act b a w) = w := by
  apply word_ind
  · rfl
  intro i w _ ih
  by_cases hi : i = a
  · subst i
    simp [act_p, rule, h, h.symm, ih]
  by_cases hj : i = b
  · subst i
    simp [act_p, rule, h.symm, ih]
  simp [act_p, rule, hi, hj, ih]

def s (n : ℕ) : Perm :=
  ⟨act n (n+1), act (n+1) n, act_inv _ _ (by omega), act_inv _ _ (by omega)⟩

@[simp] lemma s_nil (n : ℕ) : s n nil = nil := rfl

lemma s_p (n i : ℕ) (w : W) : s n (p i w) = rule n (n+1) i (s n w) :=
  act_p _ _ _ _

lemma far (m n : ℕ) (h : m+1 < n) : s m * s n = s n * s m := by
  apply Equiv.Perm.ext
  simp only [Equiv.Perm.mul_apply]
  apply word_ind
  · simp
  intro i w _ ih
  by_cases hi : i = m
  · subst i
    simp [s_p, rule, ih, show m ≠ n by omega, show m ≠ n+1 by omega,
      show m+1 ≠ n by omega]
  by_cases hj : i = m+1
  · subst i
    simp [s_p, rule, ih, show m ≠ n by omega, show m ≠ n+1 by omega,
      show m+1 ≠ n by omega]
  by_cases hk : i = n
  · subst i
    simp [s_p, rule, ih, hi, hj, show n+1 ≠ m by omega]
  by_cases hl : i = n+1
  · subst i
    simp [s_p, rule, ih, hi, show n ≠ m by omega, show n ≠ m+1 by omega]
  simp [s_p, rule, ih, hi, hj, hk, hl]

lemma braid (m : ℕ) : s m * s (m+1) * s m = s (m+1) * s m * s (m+1) := by
  apply Equiv.Perm.ext
  simp only [Equiv.Perm.mul_apply]
  apply word_ind
  · simp
  intro i w _ ih
  by_cases hi : i = m
  · subst i; simp [s_p, rule, ih, show m+2 ≠ m by omega, show m ≠ m+2 by omega]
  by_cases hj : i = m+1
  · subst i; simp [s_p, rule, ih, show m+2 ≠ m by omega, show m ≠ m+2 by omega]
  by_cases hk : i = m+2
  · subst i; simp [s_p, rule, ih, show m ≠ m+2 by omega]
  simp [s_p, rule, ih, hi, hj, hk]

lemma result (a b : ℕ) (h : a ≠ b) : ∀ w : W,
    (head w = some a → ∃ v : W, head v ≠ some b ∧ act a b w = p a (p b v)) ∧
    (head w = some b → head (p a (act a b w)) ≠ some b) ∧
    (head w ≠ some a → head w ≠ some b → head (act a b w) = head w) ∧
    (∀ k, k ≠ a → k ≠ b → (head (act a b w) = some k ↔ head w = some k)) ∧
    (head w ≠ some b → head (act a b w) ≠ some b) := by
  apply word_ind
  · simp [nil, head, act]
  intro i w hw ih
  rw [first i hw, act_p]
  have he : ∀ v : W, head v ≠ some b → head (p a (p b v)) = some a := by
    intro v hv
    apply first; rw [first b hv]; exact fun e => h (Option.some.inj e).symm
  by_cases ha : i = a
  · subst i
    have hf : head (p a (act a b w)) ≠ some b := by
      by_cases hb : head w = some b
      · exact ih.2.1 hb
      have hn : head (act a b w) ≠ some a := by rw [ih.2.2.1 hw hb]; exact hw
      rw [first a hn]; simp [h]
    simp only [rule, if_true, Equiv.Perm.mul_apply, he _ hf]
    exact ⟨fun _ => ⟨_, hf, rfl⟩, fun e => False.elim (h (Option.some.inj e)),
      fun _ _ => trivial, fun _ _ _ => trivial, fun _ e => h (Option.some.inj e)⟩
  by_cases hb : i = b
  · subst i
    have hn := ih.2.2.2.2 hw
    simp only [rule, if_neg ha, if_true, p_twice]
    refine ⟨fun e => False.elim (ha (Option.some.inj e)), fun _ => hn,
      fun _ e => False.elim (e rfl), ?_, fun e => False.elim (e rfl)⟩
    intro k hka hkb
    simp only [Option.some.injEq, Ne.symm hkb, iff_false]
    by_cases ht : head w = some a
    · obtain ⟨v, hv, eq⟩ := ih.1 ht
      rw [eq, p_twice, first b hv]
      exact fun e => hkb (Option.some.inj e).symm
    · have hf : head (act a b w) ≠ some a := by rw [ih.2.2.1 ht hw]; exact ht
      rw [first a hf]; exact fun e => hka (Option.some.inj e).symm
  have hf : head (act a b w) ≠ some i := fun e => hw ((ih.2.2.2.1 i ha hb).mp e)
  simp [rule, ha, hb, first i hf]

def zone (w : W) : Prop := head w = some 0
def start := p 0 nil

lemma zero_push {w : W} (h : zone w) : zone (s 0 w) ∧ s 0 w ≠ start := by
  obtain ⟨v,hv,e⟩ := (result 0 1 (by decide) w).1 h
  change s 0 w = _ at e
  rw [e]
  constructor
  · exact first 0 (by rw [first 1 hv]; decide)
  · intro he
    have he' : p 1 v = nil := (p 0).injective he
    have hf := first 1 hv
    rw [he'] at hf
    cases hf

lemma tail_s {n : ℕ} (h : 0 < n) :
    s n start = start ∧ ∀ w, zone (s n w) ↔ zone w := by
  constructor
  · simp [start, s_p, rule, h.ne]
  · intro w
    exact (result n (n+1) (by omega) w).2.2.2.1 0 (by omega) (by omega)


def Tail (f : Perm) : Prop := f start = start ∧ ∀ w, zone (f w) ↔ zone w

lemma Tail.mul {f g : Perm} (hf : Tail f) (hg : Tail g) : Tail (f*g) :=
  ⟨by simp [hf.1, hg.1], fun w => (hf.2 (g w)).trans (hg.2 w)⟩

lemma Tail.inv {f : Perm} (hf : Tail f) : Tail f⁻¹ := by
  constructor
  · apply f.injective; simp [hf.1]
  · intro w; simpa using (hf.2 (f⁻¹ w)).symm

def Pos (f : Perm) : Prop := ∀ w, zone w → zone (f w) ∧ f w ≠ start

lemma Pos.mul {f g : Perm} (hf : Pos f) (hg : Pos g) : Pos (f*g) :=
  fun w hw => hf _ (hg w hw).1

lemma not_one : ¬Pos 1 := fun h => (h start rfl).2 rfl

lemma middle {f g : Perm} (hf : Tail f) (hg : Tail g) : Pos (f * s 0 * g) := by
  intro w hw
  obtain ⟨h,hn⟩ := zero_push ((hg.2 _).mpr hw)
  exact ⟨(hf.2 _).mpr h, fun e => hn (f.injective (e.trans hf.1.symm))⟩

abbrev T := FreeMagma Unit

def br : T → ℕ → Perm
  | .of _, _ => 1
  | .mul a b, n => br a n * br b (n+1) * s n * (br a (n+1))⁻¹

lemma br_mul (a b : T) (n : ℕ) :
    br (a*b) n = br a n * br b (n+1) * s n * (br a (n+1))⁻¹ := rfl

lemma tail_br (a : T) {n : ℕ} (h : 0 < n) : Tail (br a n) := by
  induction a generalizing n with
  | of => exact ⟨rfl, fun _ => Iff.rfl⟩
  | mul a b ia ib =>
    exact (((ia h).mul (ib (by omega : 0 < n+1))).mul (tail_s h)).mul
      (ia (by omega : 0 < n+1)).inv

lemma commute_br (a : T) {m n : ℕ} (h : m+1 < n) : Commute (s m) (br a n) := by
  induction a generalizing n with
  | of => exact Commute.one_right _
  | mul a b ia ib =>
    have hs : Commute (s m) (s n) := far m n h
    exact (((ia h).mul_right (ib (by omega : m+1 < n+1))).mul_right hs).mul_right
      (ia (by omega : m+1 < n+1)).inv_right

lemma br_dist (a b c : T) (n : ℕ) : br (a*(b*c)) n = br ((a*b)*(a*c)) n := by
  simp only [br_mul, mul_inv_rev, inv_inv]
  have ha := commute_br a (by omega : n+1 < n+1+1)
  have hb := commute_br b (by omega : n+1 < n+1+1)
  have hc := commute_br c (by omega : n+1 < n+1+1)
  have step : s n * (br c (n+1+1) * (s (n+1) *
      ((br a (n+1+1))⁻¹ * (s n * (br a (n+1+1) *
      ((s (n+1))⁻¹ * ((br b (n+1+1))⁻¹ * (br a (n+1))⁻¹))))))) =
      br c (n+1+1) * (s (n+1) * ((br b (n+1+1))⁻¹ * (s n * (br a (n+1))⁻¹))) := by
    rw [← mul_assoc (s n) (br a _), ha.eq, mul_assoc (br a _) (s n), inv_mul_cancel_left,
      ← mul_assoc (s n) (br c _), hc.eq, mul_assoc]
    rw [← mul_assoc (s n) (s (n+1)), ← mul_assoc (s n * s (n+1)) (s n), braid,
      mul_assoc (s (n+1) * s n), mul_inv_cancel_left, mul_assoc,
      ← mul_assoc (s n) (br b _)⁻¹, hb.inv_right.eq, mul_assoc]
  simp only [mul_assoc, inv_mul_cancel_left, step]

lemma sound {a b : T} (h : (conGen ldRel) a b) : br a = br b := by
  let c : Con T :=
    { toSetoid := Setoid.ker br
      mul' := by
        intro x y u v h₁ h₂
        change br x = br y at h₁
        change br u = br v at h₂
        change br (x*u) = br (y*v)
        ext1 n
        rw [br_mul, br_mul, h₁, h₂] }
  have le : conGen ldRel ≤ c := by
    rw [Con.conGen_le]
    rintro _ _ ⟨a,b,d,rfl,rfl⟩
    exact funext (br_dist _ _ _)
  exact le h

def eval (x : FreeLD) : Perm := Con.liftOn x (fun a => br a 0)
  (fun _ _ h => congrFun (sound h) 0)

lemma app (x y : FreeLD) : Pos ((eval x)⁻¹ * eval (x*y)) := by
  refine Con.induction_on₂ x y ?_
  intro a b
  change Pos ((br a 0)⁻¹ * br (a*b) 0)
  rw [br_mul]
  have e : (br a 0)⁻¹ * (br a 0 * br b 1 * s 0 * (br a 1)⁻¹) =
      br b 1 * s 0 * (br a 1)⁻¹ := by group
  rw [e]
  exact middle (tail_br b (by omega)) (tail_br a (by omega)).inv

end Action

abbrev T := FreeMagma Unit
abbrev A := FreeLD
def val (t : T) : A := ↑t
def leaf : T := .of ()
def g : A := val leaf
@[simp] lemma val_mul (s t : T) : val (s*t) = val s * val t := rfl

lemma ld (a b c : A) : a * (b*c) = (a*b)*(a*c) := by
  refine Con.induction_on a ?_
  intro x
  refine Con.induction_on b ?_
  intro y
  refine Con.induction_on c ?_
  intro z
  exact (conGen ldRel).eq.mpr (Con.le_conGen _ _ ⟨x,y,z,rfl,rfl⟩)

lemma ind {P : A → Prop} (base : P g) (step : ∀ a b, P a → P b → P (a*b)) :
    ∀ a : A, P a := by
  intro x
  refine Con.induction_on x ?_
  intro t
  induction t using FreeMagma.rec with
  | of => exact base
  | mul a b ha hb => exact step (val a) (val b) ha hb

inductive Prec : A → A → Prop
  | edge (x y : A) : Prec x (x*y)
  | trans {x y z : A} : Prec x y → Prec y z → Prec x z

lemma irr (x : A) : ¬Prec x x := by
  have pos : ∀ x y, Prec x y → Action.Pos ((Action.eval x)⁻¹ * Action.eval y) := by
    intro a b hp
    induction hp with
    | edge x y => exact Action.app x y
    | trans h k i j =>
      have hp := i.mul j
      rwa [mul_assoc, ← mul_assoc (Action.eval _) (Action.eval _)⁻¹,
        mul_inv_cancel, one_mul] at hp
  intro h
  have p := pos _ _ h
  rw [inv_mul_cancel] at p
  exact Action.not_one p

lemma monoL (a : A) {x y : A} (h : Prec x y) : Prec (a*x) (a*y) := by
  induction h with
  | edge x y => rw [ld]; exact .edge _ _
  | trans h k i j => exact i.trans j

def rp : ℕ → T
  | 0 => leaf
  | n+1 => leaf * rp n

def r (n : ℕ) : A := val (rp n)
lemma r_succ (n : ℕ) : r (n+1) = g * r n := rfl

lemma absorbs (a : A) : ∃ N : ℕ, ∀ n ≥ N, a * r n = r (n+1) := by
  induction a using ind with
  | base => exact ⟨0,fun _ _ => rfl⟩
  | step a b ia ib =>
    obtain ⟨m,hm⟩ := ia
    obtain ⟨k,hk⟩ := ib
    refine ⟨max m k + 1, ?_⟩
    rintro (_ | n) hn
    · omega
    have e := ld a b (r n)
    rw [hk n (by omega), hm (n+1) (by omega), hm n (by omega)] at e
    exact e.symm

/-! ## Common expansions, and cuts as ordered elements
We follow the derived-term calculus from Dehornoy, A Normal Form for the
Free Left Distributive Law. Only the one- and two-entry descents are needed.
-/

inductive Exp : T → T → Prop
  | refl (t) : Exp t t
  | trans {t u v} : Exp t u → Exp u v → Exp t v
  | mul {a b c d} : Exp a b → Exp c d → Exp (a*c) (b*d)
  | step (a b c) : Exp (a*(b*c)) ((a*b)*(a*c))

lemma Exp.same {t u : T} (h : Exp t u) : val t = val u := by
  induction h with
  | refl => rfl
  | trans _ _ i j => exact i.trans j
  | mul _ _ i j => rw [val_mul, val_mul, i, j]
  | step a b c => exact ld (val a) (val b) (val c)

def sp (p : T) : T → T
  | .of _ => p * leaf
  | .mul a b => sp p a * sp p b

def dr : T → T
  | .of _ => leaf
  | .mul a b => sp (dr a) (dr b)

@[simp] lemma sp_mul (p a b : T) : sp p (a*b) = sp p a * sp p b := rfl
@[simp] lemma dr_mul (a b : T) : dr (a*b) = sp (dr a) (dr b) := rfl

lemma expand_sp (a b : T) : Exp (a*b) (sp a b) := by
  induction b using FreeMagma.rec with
  | of => exact .refl _
  | mul b c i j => exact (Exp.step a b c).trans (i.mul j)

lemma Exp.spL {a a' : T} (ha : Exp a a') (b : T) : Exp (sp a b) (sp a' b) := by
  induction b using FreeMagma.rec with
  | of => exact ha.mul (.refl _)
  | mul _ _ i j => exact i.mul j

lemma Exp.spR (a : T) {b b' : T} (hb : Exp b b') : Exp (sp a b) (sp a b') := by
  induction hb with
  | refl => exact .refl _
  | trans _ _ i j => exact i.trans j
  | mul _ _ i j => exact i.mul j
  | step b c d => exact .step (sp a b) (sp a c) (sp a d)

lemma expand_dr (t : T) : Exp t (dr t) := by
  induction t using FreeMagma.rec with
  | of => exact .refl _
  | mul _ _ i j => exact (i.mul j).trans (expand_sp _ _)

lemma sp_swap (a b c : T) : Exp (sp a (sp b c)) (sp (sp a b) (sp a c)) := by
  induction c using FreeMagma.rec with
  | of =>
    exact (Exp.step (sp a b) a leaf).trans ((expand_sp _ _).mul (.refl _))
  | mul _ _ i j => exact i.mul j

lemma Exp.der {t u : T} (h : Exp t u) : Exp (dr t) (dr u) := by
  induction h with
  | refl => exact .refl _
  | trans _ _ i j => exact i.trans j
  | mul _ _ i j => exact (i.spL _).trans (j.spR _)
  | step => exact sp_swap _ _ _

lemma Exp.it {t u : T} (h : Exp t u) (n : ℕ) : Exp (dr^[n] t) (dr^[n] u) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact ih.der

lemma Exp.inc (t : T) (n : ℕ) : Exp t (dr^[n] t) := by
  induction n with
  | zero => exact .refl _
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (expand_dr _)

def Ahead (a b : T) := ∃ n : ℕ, Exp b (dr^[n] a)

lemma Ahead.trans {a b c : T} (h : Ahead a b) (k : Ahead b c) : Ahead a c := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := k
  exact ⟨n+m, by rw [Function.iterate_add_apply]; exact hn.trans (hm.it _)⟩

lemma Ahead.of_exp {a b : T} (h : Exp b a) : Ahead a b := ⟨0,h⟩

lemma advance_mul (a b : T) (n : ℕ) : Exp ((dr^[n] a)*(dr^[n] b)) (dr^[n] (a*b)) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact (expand_sp _ _).trans ih.der

lemma Ahead.mul {a b c d : T} (h : Ahead a b) (k : Ahead c d) : Ahead (a*c) (b*d) := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := k
  have ha : Exp b (dr^[n+m] a) := by
    rw [Function.iterate_add_apply]; exact hm.trans (.inc _ _)
  have hc : Exp d (dr^[n+m] c) := by
    rw [add_comm, Function.iterate_add_apply]; exact hn.trans (.inc _ _)
  exact ⟨n+m, (ha.mul hc).trans (advance_mul _ _ _)⟩

lemma ahead {a b : T} (h : val a = val b) : Ahead a b := by
  let C : Con T :=
    { r := fun a b => Ahead a b ∧ Ahead b a
      iseqv := ⟨fun t => ⟨⟨0,.refl _⟩,⟨0,.refl _⟩⟩, fun h => h.symm,
        fun h k => ⟨h.1.trans k.1, k.2.trans h.2⟩⟩
      mul' := fun h k => ⟨h.1.mul k.1,h.2.mul k.2⟩ }
  have le : conGen ldRel ≤ C := by
    rw [Con.conGen_le]
    rintro _ _ ⟨a,b,c,rfl,rfl⟩
    refine ⟨⟨1, ?_⟩,.of_exp (.step _ _ _)⟩
    have one := (expand_dr a).mul (expand_dr b)
    have two := (expand_dr a).mul (expand_dr c)
    exact ((one.mul two).trans ((expand_sp _ _).mul (expand_sp _ _))).trans
      ((expand_sp (dr b) (dr c)).spR (dr a))
  exact (le ((conGen ldRel).eq.mp h)).1

def cuts : T → Set A
  | .of _ => {g}
  | .mul a b => cuts a ∪ (fun v => val a * v) '' cuts b

@[simp] lemma cuts_mul (a b : T) :
    cuts (a*b) = cuts a ∪ (fun v => val a * v) '' cuts b := rfl

lemma last (t : T) : val t ∈ cuts t := by
  induction t using FreeMagma.rec with
  | of => exact rfl
  | mul a b _ j => exact Or.inr ⟨_,j,rfl⟩

lemma Exp.mono {a b : T} (h : Exp a b) : cuts a ⊆ cuts b := by
  induction h with
  | refl => exact Set.Subset.rfl
  | trans _ _ i j => exact i.trans j
  | mul h k i j =>
    simp only [cuts_mul, h.same]
    exact Set.union_subset_union i (Set.image_mono j)
  | step a b c =>
    simp only [cuts_mul, val_mul]
    rintro x (h|⟨y,h|⟨z,hz,rfl⟩,rfl⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨_,h,rfl⟩)
    · exact Or.inr ⟨_,Or.inr ⟨_,hz,rfl⟩,(ld _ _ _).symm⟩

lemma cut_bound {a : A} {t : T} (h : a ∈ cuts t) : a = val t ∨ Prec a (val t) := by
  induction t using FreeMagma.rec generalizing a with
  | of => exact .inl h
  | mul b c i j =>
    change a ∈ cuts (b*c) at h
    change a = val b * val c ∨ Prec a (val b * val c)
    rcases h with hb|⟨y,hy,rfl⟩
    · rcases i hb with rfl|hp
      · exact .inr (.edge _ _)
      · exact .inr (hp.trans (.edge _ _))
    · rcases j hy with rfl|hp
      · exact .inl rfl
      · exact .inr (monoL _ hp)

lemma compare_cuts {t : T} {a b : A} (ha : a ∈ cuts t) (hb : b ∈ cuts t) :
    Prec a b ∨ a = b ∨ Prec b a := by
  induction t using FreeMagma.rec generalizing a b with
  | of => exact Or.inr (Or.inl (Eq.trans (show a = g from ha) (Eq.symm hb)))
  | mul u v i j =>
    change a ∈ cuts (u*v) at ha
    change b ∈ cuts (u*v) at hb
    have aux : ∀ {x}, x ∈ cuts u → ∀ y, Prec x (val u * y) := by
      intro x hx y
      rcases cut_bound hx with rfl|hp
      · exact .edge _ _
      · exact hp.trans (.edge _ _)
    rcases ha with h|⟨x,hx,rfl⟩ <;> rcases hb with k|⟨y,hy,rfl⟩
    · exact i h k
    · exact .inl (aux h y)
    · exact .inr (.inr (aux k x))
    · rcases j hx hy with p|rfl|p
      · exact .inl (monoL _ p)
      · exact .inr (.inl rfl)
      · exact .inr (.inr (monoL _ p))

lemma embeds (a : A) : ∃ N : ℕ, ∀ n ≥ N, ∃ k : ℕ, a ∈ cuts (dr^[k] (rp n)) := by
  refine Con.induction_on a ?_
  intro t
  obtain ⟨m,hm⟩ := absorbs (val t)
  refine ⟨m+1,?_⟩
  rintro (_|n) hn
  · omega
  have eq : val (rp (n+1)) = val (t * rp n) := (hm n (by omega)).symm
  obtain ⟨k,hk⟩ := ahead eq
  exact ⟨k,hk.mono (Or.inl (last t))⟩

lemma tri (x y : A) : Prec x y ∨ x = y ∨ Prec y x := by
  obtain ⟨i,hi⟩ := embeds x
  obtain ⟨j,hj⟩ := embeds y
  obtain ⟨k,hk⟩ := hi (i+j) (by omega)
  obtain ⟨l,hl⟩ := hj (i+j) (by omega)
  apply compare_cuts (t := dr^[l+k] (rp (i+j)))
  · rw [Function.iterate_add_apply]
    exact (Exp.inc _ _).mono hk
  · rw [add_comm l k, Function.iterate_add_apply]
    exact (Exp.inc _ _).mono hl

noncomputable local instance ord : LinearOrder A where
  lt := Prec
  le := fun a b => a = b ∨ Prec a b
  le_refl := fun _ => Or.inl rfl
  le_trans := by
    rintro a b c (rfl|h) (rfl|k)
    · exact Or.inl rfl
    · exact Or.inr k
    · exact Or.inr h
    · exact Or.inr (h.trans k)
  le_total := by
    intro a b
    rcases tri a b with h|h|h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inr h)
  le_antisymm := by
    rintro a b (e|h) (f|k)
    · exact e
    · exact e
    · exact f.symm
    · exact (irr _ (h.trans k)).elim
  lt_iff_le_not_ge := by
    intro a b
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl|k)
      · exact irr _ h
      exact irr _ (h.trans k)
    · rintro ⟨e|h,k⟩
      · exact (k (Or.inl e.symm)).elim
      exact h
  toDecidableLE := Classical.decRel _

lemma lt_app (x y : A) : x < x*y := Prec.edge x y

lemma app_mon (x : A) : StrictMono (fun y => x*y) := fun _ _ h => monoL x h
lemma app_inj (x : A) : Function.Injective (fun y => x*y) := (app_mon _).injective

lemma r_cofinal (a : A) : ∃ n, a < r n := by
  obtain ⟨n,h⟩ := absorbs a
  exact ⟨n+1, (h n le_rfl) ▸ lt_app a (r n)⟩

def tower (x : A) : ℕ → A
  | 0 => x
  | n+1 => x * tower x n

lemma tower_mul (a b : A) (n : ℕ) : tower (a*b) n = a * tower b n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tower, ih]; exact (ld _ _ _).symm

lemma tower_g (n : ℕ) : tower g n = r n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [r_succ, tower, ih]

lemma tower_cofinal (x a : A) : ∃ n, a < tower x n := by
  induction x using ind generalizing a with
  | base =>
    obtain ⟨n,hn⟩ := r_cofinal a
    exact ⟨n, by rwa [tower_g]⟩
  | step x y _ iy =>
    obtain ⟨k,hk⟩ := absorbs x
    obtain ⟨l,hl⟩ := absorbs a
    obtain ⟨n,hn⟩ := iy (r (k+l))
    have e : a * r (k+l) = x * r (k+l) := (hl _ (by omega)).trans (hk _ (by omega)).symm
    refine ⟨n, ?_⟩
    rw [tower_mul]
    exact lt_trans ((lt_app _ _).trans_eq e) (app_mon _ hn)

lemma app_gt (x y : A) : y < x*y := by
  by_contra! h
  have all : ∀ n, tower x n ≤ y := by
    intro n
    induction n with
    | zero => exact (lt_app _ _).le.trans h
    | succ n ih => exact ((app_mon _).monotone ih).trans h
  obtain ⟨n,hn⟩ := tower_cofinal x y
  exact (all n).not_gt hn

lemma tower_ge (x : A) (n : ℕ) : r n ≤ tower x n := by
  induction x using ind with
  | base => exact (tower_g n).symm.le
  | step a b _ ib => rw [tower_mul]; exact ib.trans (app_gt _ _).le

/-! ## New cuts immediately following old cuts

If y is a prefix cut of P, and x is a later nonprefix cut of P, the product
x*y is a cut of the derived term strictly between x and any later old cut.
This is the two-entry case we need. We prove it directly, so no existence
theorem for general normal or division forms is required.
-/

def pref : T → Set A
  | .of _ => {g}
  | .mul a b => pref a ∪ {val a * val b}

@[simp] lemma pref_mul (a b : T) : pref (a*b) = pref a ∪ {val a * val b} := rfl

lemma pref_val (t : T) : val t ∈ pref t := by
  cases t with
  | of => exact rfl
  | mul => exact Or.inr rfl

lemma pref_cut (t : T) : pref t ⊆ cuts t := by
  induction t using FreeMagma.rec with
  | of => exact Set.Subset.rfl
  | mul a b i _ =>
    rintro x (h|e)
    · exact Or.inl (i h)
    · change x = val a * val b at e
      subst x
      exact last (a*b)

lemma below_last {t : T} {x : A} (h : x ∈ cuts t) : x ≤ val t := cut_bound h

@[simp] lemma val_dr (t : T) : val (dr t) = val t := (expand_dr t).same.symm
@[simp] lemma val_sp (a b : T) : val (sp a b) = val a * val b := (expand_sp a b).same.symm

lemma pref_sp (a b : T) :
    pref (sp a b) = pref a ∪ (fun y => val a * y) '' pref b := by
  induction b using FreeMagma.rec with
  | of =>
    change pref (a*leaf) = pref a ∪ (fun y => val a * y) '' {g}
    rw [pref_mul,Set.image_singleton]; rfl
  | mul b c i _ =>
    change pref (sp a b * sp a c) = pref a ∪ (fun y => val a * y) '' pref (b*c)
    rw [pref_mul, pref_mul, i, Set.image_union, Set.image_singleton, Set.union_assoc,
      val_sp, val_sp, ld (val a) (val b) (val c)]

lemma pref_dr (t : T) : pref (dr t) = cuts t := by
  induction t using FreeMagma.rec with
  | of => rfl
  | mul a b i j =>
    change pref (dr (a*b)) = cuts (a*b)
    rw [dr_mul, pref_sp, i, j, cuts_mul, val_dr]

lemma sp_first (a b : T) : cuts a ⊆ cuts (sp a b) :=
  fun _ h => (expand_sp a b).mono (Or.inl h)

lemma sp_next (a b : T) {x : A} (hx : x ∈ pref b) (hn : x ≠ val b)
    {y : A} (hy : y ∈ cuts a) : (val a * x)*y ∈ cuts (sp a b) := by
  induction b using FreeMagma.rec with
  | of => exact (hn hx).elim
  | mul b c i _ =>
    change x ∈ pref (b*c) at hx
    change _ ∈ cuts (sp a b * sp a c)
    rcases hx with hb | e
    · by_cases he : x = val b
      · subst x; rw [← val_sp]
        exact Or.inr ⟨y,sp_first a c hy,rfl⟩
      · exact Or.inl (i hb he)
    · exact (hn e).elim

lemma above_succ {a b : A} (h : a < b) : a*g ≤ b := by
  change Prec a b at h
  induction h with
  | edge a b =>
    have least : ∀ t : A, g ≤ t := by
      apply ind
      · exact le_rfl
      intro x y hx _
      exact hx.trans (lt_app _ _).le
    exact (app_mon _).monotone (least _)
  | trans h k i _ => exact i.trans (show _ < _ from k).le

lemma inside {l : T} {a : A} (ha : a ∈ cuts l) {x v : A} (h : x < v) :
    (val l * x)*a < val l * v := by
  have h' : a < val l * g := lt_of_le_of_lt (below_last ha) (lt_app _ _)
  have e := (app_mon (val l)).monotone (above_succ h)
  change val l * (x*g) ≤ _ at e
  rw [ld] at e
  exact lt_of_lt_of_le (app_mon _ h') e

lemma new_cut {t : T} {x y : A} (hx : x ∈ cuts t) (hn : x ∉ pref t)
    {u : A} (hy : u ∈ pref t) (h : u < x) (hm : y ∈ cuts t) (hle : y ≤ u) :
    x*y ∈ cuts (dr t) ∧ ∀ z ∈ cuts t, x < z → x*y < z := by
  induction t using FreeMagma.rec generalizing x y with
  | of => exact (hn hx).elim
  | mul a b i _ =>
    change x ∈ cuts (a*b) at hx
    change x ∉ pref (a*b) at hn
    change u ∈ pref (a*b) at hy
    change _ ∈ cuts (sp (dr a) (dr b)) ∧ ∀ z ∈ cuts (a*b), _
    have hy' : u ∈ pref a := hy.resolve_right (fun e => h.not_ge
      ((below_last hx).trans_eq (show u = val (a*b) from e).symm))
    have hya : y ∈ cuts a := by
      rcases hm with e|⟨v,hv,rfl⟩
      · exact e
      exact ((hle.trans (below_last (pref_cut a hy'))).not_gt (lt_app _ _)).elim
    rcases hx with ha|⟨v',hu,rfl⟩
    · obtain ⟨hp,hl⟩ := i ha (fun h => hn (.inl h)) hy' h hya hle
      refine ⟨sp_first _ _ hp, ?_⟩
      rintro z (hz|⟨v,hv,rfl⟩) hlt
      · exact hl z hz hlt
      have hxa : x < val a := lt_of_le_of_ne (below_last ha)
        (fun e => hn (.inl (e.symm ▸ pref_val _)))
      exact lt_trans (hl _ (last a) hxa) (lt_app _ _)
    · constructor
      · have hp : v' ∈ pref (dr b) := by rwa [pref_dr]
        have hu' : v' ≠ val (dr b) := by
          rw [val_dr]
          rintro rfl
          exact hn (.inr rfl)
        have he := sp_next (dr a) (dr b) hp hu' ((expand_dr a).mono hya)
        rwa [val_dr] at he
      rintro z (hz|⟨v,hv,rfl⟩) hlt
      · exact ((below_last hz).not_gt (lt_trans (lt_app _ _) hlt)).elim
      · exact inside hya ((app_mon _).lt_iff_lt.mp hlt)

inductive Initial : T → T → Prop
  | refl (a) : Initial a a
  | step {a b c} : Initial a b → Initial a (b*c)

lemma Initial.trans {a b c : T} (h : Initial a b) (k : Initial b c) : Initial a c := by
  induction k with
  | refl => exact h
  | step _ i => exact .step i

lemma Initial.spR (a : T) {b c : T} (h : Initial b c) : Initial (sp a b) (sp a c) := by
  induction h with
  | refl => exact .refl _
  | step _ i => exact .step i

lemma Initial.spL (a b : T) : Initial a (sp a b) := by
  induction b using FreeMagma.rec with
  | of => exact .step (.refl _)
  | mul _ _ i _ => exact .step i

lemma Initial.der {a b : T} (h : Initial a b) : Initial (dr a) (dr b) := by
  induction h with
  | refl => exact .refl _
  | step _ i => exact i.trans (.spL _ _)

lemma Initial.inc {a b : T} (h : Initial a b) : cuts a ⊆ cuts b := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ i => exact fun _ h => .inl (i h)

lemma Initial.restrict {a b : T} (h : Initial a b) {x : A}
    (hx : x ∈ cuts b) (hl : x ≤ val a) : x ∈ cuts a := by
  induction h with
  | refl => exact hx
  | @step b c h i =>
    rcases hx with hb|⟨y,hy,rfl⟩
    · exact i hb
    exact ((hl.trans (below_last (h.inc (last a)))).not_gt (lt_app _ _)).elim

lemma initial_rp (n : ℕ) : Initial (dr (rp n)) (dr (rp (n+1))) := by
  induction n with
  | zero => exact .step (.refl _)
  | succ n ih => exact ih.spR leaf

/-! ## Exhaustion by locally finite sets of cuts -/

def grid (k n : ℕ) : T := dr^[k] (rp n)
def level (k : ℕ) : Set A := {x | ∃ n, x ∈ cuts (grid k n)}

lemma grid_succ (k n : ℕ) : grid (k+1) n = dr (grid k n) :=
  Function.iterate_succ_apply' _ _ _

@[simp] lemma val_grid (k n : ℕ) : val (grid k n) = r n := (Exp.inc _ _).same.symm

lemma grid_ini {i j : ℕ} (h : i ≤ j) (k : ℕ) : Initial (grid (k+1) i) (grid (k+1) j) := by
  induction h with
  | refl => exact .refl _
  | @step n _ ih =>
    apply ih.trans
    clear ih
    induction k with
    | zero => exact initial_rp n
    | succ k ik => rw [grid_succ (k+1), grid_succ (k+1)]; exact ik.der

lemma r_mono : StrictMono r := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [r_succ]
  exact app_gt _ _

lemma base_cut (n : ℕ) {x : A} : x ∈ cuts (rp n) ↔ ∃ i ≤ n, r i = x := by
  induction n generalizing x with
  | zero =>
    change x = g ↔ _
    simp [r, rp, g,eq_comm]
  | succ n ih =>
    change x ∈ cuts (leaf * rp n) ↔ _
    constructor
    · rintro (e|⟨y,hy,rfl⟩)
      · exact ⟨0, Nat.zero_le _, (show x = g from e).symm⟩
      obtain ⟨i,hi,rfl⟩ := ih.mp hy
      exact ⟨i+1, by omega,rfl⟩
    · rintro ⟨_|i,h,rfl⟩
      · exact .inl rfl
      exact .inr ⟨r i,ih.mpr ⟨i,by omega,rfl⟩,rfl⟩

lemma grid_mono {i j : ℕ} (h : i ≤ j) (k : ℕ) : cuts (grid k i) ⊆ cuts (grid k j) := by
  cases k with
  | zero =>
    intro x hx
    obtain ⟨n,hn,rfl⟩ := (base_cut i).mp hx
    exact (base_cut j).mpr ⟨n,hn.trans h,rfl⟩
  | succ k => exact (grid_ini h k).inc

lemma level_inc (k : ℕ) : level k ⊆ level (k+1) := by
  rintro x ⟨n,hn⟩
  exact ⟨n,by rw [grid_succ]; exact (expand_dr _).mono hn⟩

lemma level_mono : Monotone level :=
  monotone_nat_of_le_succ level_inc

lemma in_level {k n : ℕ} {x : A} (hx : x ∈ level k) (h : x ≤ r n) :
    x ∈ cuts (grid k n) := by
  obtain ⟨m,hm⟩ := hx
  rcases le_total m n with hl|hl
  · exact grid_mono hl k hm
  cases k with
  | zero =>
    obtain ⟨i,hi,rfl⟩ := (base_cut m).mp hm
    exact (base_cut n).mpr ⟨i,r_mono.le_iff_le.mp h,rfl⟩
  | succ k => exact (grid_ini hl k).restrict hm (by rwa [val_grid])

lemma cuts_fin (t : T) : (cuts t).Finite := by
  induction t using FreeMagma.rec with
  | of => exact Set.finite_singleton _
  | mul a b i j => exact i.union (j.image (fun y => val a * y))

lemma level_fin (k : ℕ) (a : A) : (level k ∩ Set.Iic a).Finite := by
  obtain ⟨n,hn⟩ := r_cofinal a
  apply (cuts_fin (grid k n)).subset
  exact fun x hx => in_level hx.1 (le_trans hx.2 hn.le)

lemma exhaust (x : A) : ∃ k, x ∈ level k := by
  obtain ⟨n,hn⟩ := embeds x
  obtain ⟨k,hk⟩ := hn n le_rfl
  exact ⟨k,n,hk⟩

open Classical in
noncomputable def deg (x : A) := Nat.find (exhaust x)

lemma deg_mem (x : A) : x ∈ level (deg x) := by
  classical
  exact Nat.find_spec (exhaust x)

lemma deg_le {x : A} {k : ℕ} : deg x ≤ k ↔ x ∈ level k := by
  classical
  exact ⟨fun h => level_mono h (deg_mem _), fun h => Nat.find_min' (exhaust x) h⟩

/-- An occupied gap in level k determines the left factor, hence also the right one. -/
structure Gap (k : ℕ) (x y : A) : Prop where
  mem : x ∈ level k
  next : x*y ∈ level (k+1)
  gap : ∀ z ∈ level k, x < z → x*y < z

lemma Gap.degree {k : ℕ} {x y : A} (h : Gap k x y) : deg (x*y) = k+1 := by
  have le := deg_le.mpr h.next
  have hn : ¬deg (x*y) ≤ k := by
    intro e
    exact lt_irrefl _ (h.gap _ (deg_le.mp e) (lt_app x y))
  omega

lemma Gap.unique {k l : ℕ} {x y u v : A} (h : Gap k x y) (i : Gap l u v)
    (e : x*y = u*v) : (x,y) = (u,v) := by
  have hk : k = l := Nat.succ.inj (h.degree.symm.trans ((congrArg deg e).trans i.degree))
  subst l
  rcases lt_trichotomy x u with hx|rfl|hx
  · exact (not_lt_of_ge (lt_app u v).le (e ▸ h.gap u i.mem hx)).elim
  · exact congrArg (fun t => (x,t)) (app_inj x e)
  · exact (not_lt_of_ge (lt_app x y).le (e.symm ▸ i.gap x h.mem hx)).elim

lemma gap_pos {x y : A} {k : ℕ} (hx : deg x = k+1) (hy : y ∈ level (k+1)) {u : A} (hu : u ∈ level k) (hle : y ≤ u) (lt : u < x) :
    Gap (k+1) x y := by
  have xm : x ∈ level (k+1) := deg_le.mp hx.le
  have aux : ∀ n, x ≤ r n → x*y ∈ cuts (grid (k+2) n) ∧
      ∀ z ∈ cuts (grid (k+1) n), x < z → x*y < z := by
    intro n hn
    have hxp : x ∉ pref (grid (k+1) n) := by
      rw [grid_succ,pref_dr]
      intro h
      have hle : deg x ≤ k := deg_le.mpr ⟨n,h⟩
      omega
    have hyp : u ∈ pref (grid (k+1) n) := by
      rw [grid_succ,pref_dr]; exact in_level hu (lt.le.trans hn)
    rw [grid_succ (k+1)]
    exact new_cut (in_level xm hn) hxp hyp lt (in_level hy (hle.trans (lt.le.trans hn))) hle
  obtain ⟨n,hn⟩ := r_cofinal x
  refine ⟨xm,⟨n,(aux n hn.le).1⟩,?_⟩
  intro z hz h
  obtain ⟨i,hi⟩ := r_cofinal z
  exact (aux i (h.trans hi).le).2 _ (in_level hz hi.le) h

lemma gap_up {x y : A} (h : deg y < deg x) (h' : y < x) : Gap (deg x) x y := by
  cases he : deg x with
  | zero => omega
  | succ k => exact gap_pos he (deg_le.mp (by omega)) (deg_le.mp (by omega : deg y ≤ k)) le_rfl h'

lemma low_next {i j : ℕ} (h : j < i) :
    r i * r j ∈ cuts (dr (rp (i+1))) ∧ r i * r j < r (i+1) := by
  induction j generalizing i with
  | zero =>
    cases i with
    | zero => omega
    | succ i =>
      have hp : r i ∈ pref (dr (rp (i+1))) := by
        rw [pref_dr]; exact (base_cut _).mpr ⟨i,by omega,rfl⟩
      have hn : r i ≠ val (dr (rp (i+1))) := by rw [val_dr]; exact (r_mono (Nat.lt_succ_self i)).ne
      refine ⟨sp_next leaf _ hp hn (last leaf), ?_⟩
      exact inside (last leaf) (r_mono (Nat.lt_succ_self i))
  | succ j ih =>
    cases i with
    | zero => omega
    | succ i =>
      obtain ⟨hm,hl⟩ := ih (by omega : j < i)
      rw [r_succ i,r_succ j,← ld,r_succ (i+1)]
      exact ⟨(expand_sp leaf (dr (rp (i+1)))).mono (Or.inr ⟨_,hm,rfl⟩),app_mon g hl⟩

lemma gap_base {x y : A} (hx : x ∈ level 0) (hy : y ∈ level 0) (hlt : y < x) :
    Gap 0 x y := by
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn⟩ := hy
  obtain ⟨i,hi,rfl⟩ := (base_cut m).mp hm
  obtain ⟨j,hj,rfl⟩ := (base_cut n).mp hn
  obtain ⟨hc,hb⟩ := low_next (r_mono.lt_iff_lt.mp hlt)
  refine ⟨⟨m,hm⟩,⟨i+1,hc⟩,?_⟩
  rintro z ⟨t,ht⟩ hz
  obtain ⟨u,hu,rfl⟩ := (base_cut t).mp ht
  exact lt_of_lt_of_le hb (r_mono.monotone (r_mono.lt_iff_lt.mp hz))

lemma gap_far {x y : A} {i k : ℕ} (hx : deg x = k) (hy : y ∈ level k)
    (hyi : y ≤ r i) (hix : r i < x) : Gap k x y := by
  cases k with
  | zero => exact gap_base (deg_le.mp hx.le) hy (hyi.trans_lt hix)
  | succ k =>
    have hr : r i ∈ level 0 := ⟨i, last (rp i)⟩
    exact gap_pos hx hy (level_mono (Nat.zero_le _) hr) hyi hix

lemma decoder_exists : ∃ D : A → Option (A × A), ∀ (x y : A) (k : ℕ),
    Gap k x y → D (x*y) = some (x,y) := by
  classical
  let R (t : A) (p : A × A) := p.1*p.2 = t ∧ ∃ k, Gap k p.1 p.2
  refine ⟨fun t => if h : ∃ p, R t p then some (Classical.choose h) else none, ?_⟩
  intro x y k hg
  have h : ∃ p, R (x*y) p := ⟨(x,y),rfl,k,hg⟩
  dsimp only
  rw [dif_pos h]
  obtain ⟨he,l,hl⟩ := Classical.choose_spec h
  exact congrArg some (hl.unique hg he)

/-! ## The recursive coloring
Moore's construction uses a tree decomposition everywhere. We will only need
its two recursion rules on the pairs decoded by a gap. Both factors there
have smaller degree if we impose the extra condition on the right factor.
-/

noncomputable section
open Classical

def label (D : A → Option (A × A)) (a : A) : Prop × ℕ :=
  match D a with
  | none => (False,0)
  | some (x,y) =>
    if h : deg x < deg a ∧ deg y < deg a then
      (deg y ≤ (label D x).2, if (label D y).1 then 0 else (label D x).2 + 1)
    else (False,0)
termination_by deg a
decreasing_by all_goals first | exact h.1 | exact h.2

lemma coloring : ∃ (Z : Set A) (H : ℕ → Set A), H 0 = Set.univ ∧
    ∀ x y, deg y < deg x → y < x →
      (x*y ∈ Z ↔ x ∈ H (deg y)) ∧
      (∀ n, x*y ∈ H (n+1) ↔ y ∉ Z ∧ x ∈ H n) := by
  obtain ⟨D,hd⟩ := decoder_exists
  refine ⟨{a | (label D a).1}, fun n => {a | n ≤ (label D a).2}, ?_, ?_⟩
  · ext x; simp
  intro x y h g
  have p := gap_up h g
  have q : deg x < deg (x*y) ∧ deg y < deg (x*y) := by rw [p.degree]; omega
  simp only [Set.mem_ofPred_eq]
  rw [label,hd x y _ p]
  simp only [dif_pos q, true_and]
  intro n
  by_cases e : (label D y).1 <;> simp [e]

/-! ## Elementary facts on finitely additive probability -/

def bit (P : Prop) : ℝ := if P then 1 else 0

lemma bit_nonneg (P : Prop) : 0 ≤ bit P := by unfold bit; split <;> simp
lemma bit_le (P : Prop) : bit P ≤ 1 := by unfold bit; split <;> simp

def UnitRange (f : A → ℝ) : Prop := ∀ x, 0 ≤ f x ∧ f x ≤ 1

lemma UnitRange.bdd {f : A → ℝ} (hf : UnitRange f) : Bdd f :=
  ⟨1,fun x => by rw [abs_of_nonneg (hf x).1]; exact (hf x).2⟩

def chi (s : Set A) (x : A) := bit (x ∈ s)

lemma chi_range (s : Set A) : UnitRange (chi s) := fun _ => ⟨bit_nonneg _,bit_le _⟩

lemma bdd_const (c : ℝ) : Bdd (fun _ : A => c) := ⟨|c|,fun _ => le_rfl⟩

lemma bdd_plus {f g : A → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd (f+g) := by
  obtain ⟨c,hc⟩ := hf
  obtain ⟨d,hd⟩ := hg
  exact ⟨c+d,fun x => (abs_add_le _ _).trans (add_le_add (hc x) (hd x))⟩

structure Prob where
  m : (A → ℝ) → ℝ
  mean : IsMean m
  idem : ∀ f, Bdd f → m f = m (fun y => m (fun x => f (x*y)))

namespace Prob
variable (P : Prob)

def mass (s : Set A) : ℝ := P.m (chi s)

lemma add {f g : A → ℝ} (hf : Bdd f) (hg : Bdd g) :
    P.m (f+g) = P.m f + P.m g := P.mean.1 f g hf hg

lemma cst (c : ℝ) : P.m (fun _ => c) = c := by
  simpa [P.mean.2.2.2, Pi.smul_def] using P.mean.2.1 c _ (bdd_const 1)

lemma neg {f : A → ℝ} (h : Bdd f) : P.m (-f) = -P.m f := by
  simpa using P.mean.2.1 (-1) f h

lemma mono {f g : A → ℝ} (hf : Bdd f) (hg : Bdd g) (h : ∀ x, f x ≤ g x) :
    P.m f ≤ P.m g := by
  have hn : Bdd (-f) := by
    obtain ⟨c,hc⟩ := hf
    exact ⟨c,fun x => by simpa using hc x⟩
  have z := P.mean.2.2.1 _ (bdd_plus hg hn) (by intro x; simp only [Pi.add_apply,Pi.neg_apply]; exact sub_nonneg.mpr (h x))
  rw [P.add hg hn,P.neg hf] at z
  exact sub_nonneg.mp z

lemma nonneg (s : Set A) : 0 ≤ P.mass s :=
  P.mean.2.2.1 _ (chi_range s).bdd (fun _ => bit_nonneg _)

lemma le_one (s : Set A) : P.mass s ≤ 1 :=
  (P.mono (chi_range s).bdd (bdd_const 1) (fun _ => bit_le _)).trans_eq (P.cst _)

lemma bound {s t : Set A} (h : s ⊆ t) : P.mass s ≤ P.mass t := by
  apply P.mono (chi_range s).bdd (chi_range t).bdd
  intro x
  by_cases e : x ∈ s
  · simp [chi,bit,e,h e]
  simpa [chi,bit,e] using bit_nonneg (x ∈ t)

lemma inv (s : Set A) : P.mass sᶜ = 1 - P.mass s := by
  have he : chi sᶜ + chi s = (fun _ => (1:ℝ)) := by
    ext x; by_cases h : x ∈ s <;> simp [chi,bit,h]
  exact eq_sub_iff_add_eq.mpr ((P.add (chi_range sᶜ).bdd (chi_range s).bdd).symm.trans
    ((congrArg _ he).trans (P.cst _)))

lemma univ : P.mass Set.univ = 1 := by simpa [mass,show chi Set.univ = (fun _ => (1:ℝ)) by ext; simp [chi,bit]] using P.cst 1
lemma empty : P.mass ∅ = 0 := by simpa [mass,show chi ∅ = (fun _ => (0:ℝ)) by ext; simp [chi,bit]] using P.cst 0

lemma union (s t : Set A) : P.mass (s ∪ t) ≤ P.mass s + P.mass t := by
  unfold mass
  rw [← P.add (chi_range s).bdd (chi_range t).bdd]
  apply P.mono (chi_range _).bdd (bdd_plus (chi_range _).bdd (chi_range _).bdd)
  intro x
  by_cases h : x ∈ s <;> by_cases e : x ∈ t <;> simp [chi,bit,h,e]

lemma inter {s t : Set A} (hs : P.mass s = 1) (ht : P.mass t = 1) :
    P.mass (s ∩ t) = 1 := by
  have h := P.union sᶜ tᶜ
  rw [← Set.compl_inter,P.inv,P.inv,P.inv,hs,ht] at h
  linarith [P.le_one (s ∩ t)]

lemma almost_le {s : Set A} (hs : P.mass s = 1) {f g : A → ℝ}
    (hf : UnitRange f) (hg : UnitRange g) (h : ∀ x ∈ s, f x ≤ g x) : P.m f ≤ P.m g := by
  have he := P.mono hf.bdd (bdd_plus hg.bdd (chi_range sᶜ).bdd) (by
    intro x
    by_cases hx : x ∈ s
    · simpa [chi,bit,hx] using h x hx
    simp [chi,bit,hx]
    linarith [(hf x).2,(hg x).1])
  rw [P.add hg.bdd (chi_range sᶜ).bdd,show P.m (chi sᶜ) = _ from P.inv s,hs] at he
  simpa using he

lemma almost_eq {s t u : Set A} (hu : P.mass u = 1)
    (h : ∀ x ∈ u, x ∈ s ↔ x ∈ t) : P.mass s = P.mass t := by
  have he : ∀ x ∈ u, chi s x = chi t x := fun x hx => congrArg bit (propext (h x hx))
  exact le_antisymm
    (P.almost_le hu (chi_range s) (chi_range t) (fun x hx => (he x hx).le))
    (P.almost_le hu (chi_range t) (chi_range s) (fun x hx => (he x hx).ge))

def pull (s : Set A) (y : A) := {x : A | x*y ∈ s}

lemma law (s : Set A) : P.mass s = P.m (fun y => P.mass (pull s y)) :=
  P.idem _ (chi_range s).bdd

lemma pull_range (s : Set A) : UnitRange (fun y => P.mass (pull s y)) :=
  fun _ => ⟨P.nonneg _,P.le_one _⟩

lemma scale (s : Set A) (c : ℝ) :
    P.m (fun y => c * chi s y) = c * P.mass s := P.mean.2.1 c _ (chi_range s).bdd

lemma scaled_bdd (s : Set A) (c : ℝ) : Bdd (fun y => c * chi s y) := by
  refine ⟨|c|,fun x => ?_⟩
  by_cases h : x ∈ s <;> simp [chi,bit,h]

lemma push_le {s t : Set A} (h : ∀ y, pull s y ⊆ t) : P.mass s ≤ P.mass t := by
  rw [P.law s]
  exact (P.mono (P.pull_range s).bdd (bdd_const _) (fun y => P.bound (h y))).trans_eq (P.cst _)

lemma dichotomy {s : Set A} (h : IsLowerSet s) : P.mass s = 0 ∨ P.mass s = 1 := by
  have hk : P.mass s ≤ P.mass s * P.mass s := by
    conv_lhs => rw [P.law s]
    rw [← P.scale]
    apply P.mono (P.pull_range s).bdd (scaled_bdd _ _)
    intro y
    by_cases hy : y ∈ s
    · simp [chi,bit,hy]
      exact P.bound (fun x hx => h (lt_app x y).le hx)
    have he : pull s y = ∅ := Set.eq_empty_of_forall_notMem fun x hx => hy (h (app_gt x y).le hx)
    simp [he,P.empty,chi,bit,hy]
  rcases (P.nonneg s).eq_or_lt with hz|hz
  · exact .inl hz.symm
  right
  exact (P.le_one _).antisymm (le_of_mul_le_mul_left (by simpa using hk) hz)

lemma nonatomic (a : A) : P.mass {a} = 0 := by
  rcases P.dichotomy (isLowerSet_Iio a) with he|he
  · apply le_antisymm _ (P.nonneg _)
    rw [← he]
    exact P.push_le fun y x hx => (lt_app x y).trans_eq (show x*y = a from hx)
  · apply le_antisymm _ (P.nonneg _)
    have h : ({a} : Set A) ⊆ (Set.Iio a)ᶜ := by simp
    exact (P.bound h).trans_eq (by rw [P.inv,he,sub_self])

lemma finite_null {s : Set A} (h : s.Finite) : P.mass s = 0 := by
  induction s, h using Set.Finite.induction_on with
  | empty => exact P.empty
  | @insert a s _ _ ih =>
    rw [← Set.singleton_union]
    exact le_antisymm ((P.union _ _).trans_eq (by rw [P.nonatomic,ih,add_zero])) (P.nonneg _)

def upper : Set A := {u | P.mass (Set.Iio u) = 1}

lemma upper_zero : P.mass P.upper = 0 := by
  have hv : IsLowerSet P.upperᶜ := by
    intro x y h hx hy
    apply hx
    exact (P.le_one _).antisymm (ge_trans (P.bound (Set.Iio_subset_Iio h)) (ge_of_eq hy))
  rcases P.dichotomy hv with hu|hu
  · rw [P.inv] at hu
    have he : P.mass P.upper = 1 := by linarith
    have tower_full : ∀ n u, u ∈ P.upper → P.mass {x | tower x n < u} = 1 := by
      intro n
      induction n with
      | zero => exact fun u h => h
      | succ n ih =>
        intro u h
        let t : Set A := {x | tower x (n+1) < u}
        have htu : UnitRange (fun _ => P.mass t) := fun _ => ⟨P.nonneg _,P.le_one _⟩
        have hf : P.mass (Set.Iio u) ≤ P.mass t := by
          rw [P.law]
          refine (P.almost_le he (P.pull_range _) htu ?_).trans_eq (P.cst _)
          intro y hy
          have hh := ih y hy
          let s := pull (Set.Iio u) y
          have hl : s ∩ {x | tower x n < y} ⊆ t :=
            fun x hx => lt_trans (app_mon x hx.2) hx.1
          have eq : P.mass s = P.mass (s ∩ {x | tower x n < y}) :=
            P.almost_eq hh (by intro x hx; simp only [Set.mem_inter_iff]; exact ⟨fun e => ⟨e,hx⟩,And.left⟩)
          exact eq.trans_le (P.bound hl)
        exact (P.le_one t).antisymm ((show P.mass (Set.Iio u) = 1 from h).symm.trans_le hf)
    have hn : P.upper.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
      intro eq; rw [eq,P.empty] at he; norm_num at he)
    obtain ⟨u,hu⟩ := hn
    obtain ⟨n,hn⟩ := r_cofinal u
    have h := tower_full n u hu
    have e : {x | tower x n < u} = ∅ :=
      Set.eq_empty_of_forall_notMem (fun x => (hn.trans_le (tower_ge x n)).not_gt)
    rw [e,P.empty] at h; norm_num at h
  · rw [P.inv] at hu; linarith

lemma tail (y : A) (hy : y ∈ P.upperᶜ) : P.mass (Set.Ioi y) = 1 := by
  have he := (P.dichotomy (isLowerSet_Iio y)).resolve_right hy
  have h : Set.Ioi y = (Set.Iio y ∪ {y})ᶜ := by ext; simp
  rw [h,P.inv]
  have hu := P.union (Set.Iio y) {y}
  rw [he,P.nonatomic] at hu
  linarith [P.nonneg (Set.Iio y ∪ {y})]

lemma upper_compl : P.mass P.upperᶜ = 1 := by rw [P.inv,P.upper_zero,sub_zero]

lemma raise {x y : A} {i : ℕ} (hy : y ≤ r i) (hx : r i < x) : deg x < deg (x*y) := by
  have hr : r i ∈ level 0 := ⟨i,last (rp i)⟩
  have hg := gap_far (k := deg x) rfl (level_mono (Nat.zero_le _) hr) le_rfl hx
  by_contra! h
  have hl := hg.gap _ (deg_le.mp h) (lt_app x y)
  exact ((app_mon x).monotone hy).not_gt hl

lemma level_null (k : ℕ) : P.mass (level k) = 0 := by
  by_cases hu : P.upper.Nonempty
  · obtain ⟨u,hu⟩ := hu
    have e : P.mass (level k) = P.mass (level k ∩ Set.Iic u) := by
      apply P.almost_eq (show P.mass (Set.Iio u) = 1 from hu)
      intro x hx
      exact ⟨fun h => ⟨h,(show x < u from hx).le⟩, And.left⟩
    exact e.trans (P.finite_null (level_fin _ _))
  have all : ∀ y, P.mass (Set.Ioi y) = 1 := fun y => P.tail y (fun h => hu ⟨y,h⟩)
  have aux : ∀ j t, (∀ x, deg x < j → x ∈ t) → P.mass (level j) ≤ P.mass t := by
    intro j t ht
    rw [P.law]
    refine (P.mono (P.pull_range _).bdd (bdd_const _) ?_).trans_eq (P.cst _)
    intro y
    obtain ⟨i,hi⟩ := r_cofinal y
    apply P.almost_le (all (r i)) (chi_range _) (chi_range _)
    intro x hx
    by_cases he : x*y ∈ level j
    · have hs := ht x ((raise hi.le hx).trans_le (deg_le.mpr he))
      simp [chi,bit,pull,he,hs]
    · simpa [chi,bit,pull,he] using bit_nonneg (x ∈ t)
  induction k with
  | zero => exact ((aux 0 ∅ (by intro x h; omega)).trans_eq P.empty).antisymm (P.nonneg _)
  | succ k ih =>
    exact ((aux (k+1) (level k) (fun _ h => deg_le.mp (Nat.le_of_lt_succ h))).trans_eq ih).antisymm (P.nonneg _)

lemma good (y : A) (hy : y ∈ P.upperᶜ) :
    P.mass {x | deg y < deg x ∧ y < x} = 1 := by
  have e : {x | deg y < deg x ∧ y < x} = (level (deg y))ᶜ ∩ Set.Ioi y := by
    ext x
    simp [← deg_le]
  rw [e]
  exact P.inter (by rw [P.inv,P.level_null,sub_zero]) (P.tail y hy)

lemma compute {s : Set A} {f : A → ℝ} (hf : UnitRange f)
    (h : ∀ y ∈ P.upperᶜ, P.mass (pull s y) = f y) : P.mass s = P.m f := by
  rw [P.law]
  exact le_antisymm
    (P.almost_le P.upper_compl (P.pull_range _) hf (fun _ e => (h _ e).le))
    (P.almost_le P.upper_compl hf (P.pull_range _) (fun _ e => (h _ e).ge))

/-! ## The contradiction -/

lemma impossible (P : Prob) : False := by
  obtain ⟨Z,H,hz,rule⟩ := coloring
  let c := 1 - P.mass Z
  have hc : 0 ≤ c := sub_nonneg.mpr (P.le_one Z)
  have hc' : c ≤ 1 := sub_le_self _ (P.nonneg _)
  have hp : ∀ n : ℕ, P.mass (H n) = c^n := by
    intro n
    induction n with
    | zero => rw [hz,P.univ,pow_zero]
    | succ n ih =>
      rw [pow_succ, ← ih]
      have ce : c = P.mass Zᶜ := (P.inv _).symm
      rw [ce,← P.scale]
      apply P.compute
      · intro y
        exact ⟨mul_nonneg (P.nonneg _) (bit_nonneg _),
          mul_le_one₀ (P.le_one _) (bit_nonneg _) (bit_le _)⟩
      intro y hy
      by_cases e : y ∈ Z
      · have he : P.mass (pull (H (n+1)) y) = P.mass ∅ := by
          apply P.almost_eq (P.good y hy)
          intro x hx
          change x*y ∈ H (n+1) ↔ _
          rw [(rule x y hx.1 hx.2).2]
          simp [e]
        simp [he,P.empty,chi,bit,e]
      · have he : P.mass (pull (H (n+1)) y) = P.mass (H n) := by
          apply P.almost_eq (P.good y hy)
          intro x hx
          change x*y ∈ H (n+1) ↔ _
          rw [(rule x y hx.1 hx.2).2]
          simp [e]
        simp [he,chi,bit,e]
  have range : UnitRange (fun y => c^(deg y)) :=
    fun _ => ⟨pow_nonneg hc _,pow_le_one₀ hc hc'⟩
  have eq : P.mass Z = P.m (fun y => c^(deg y)) := by
    apply P.compute range
    intro y hy
    rw [← hp]
    apply P.almost_eq (P.good y hy)
    exact fun x hx => (rule x y hx.1 hx.2).1
  by_cases he : P.mass Z = 0
  · have h1 : c = 1 := by simp [c,he]
    simp only [h1,one_pow,P.cst,he] at eq
    norm_num at eq
  have ht : c < 1 := sub_lt_self _ ((P.nonneg _).lt_of_ne (Ne.symm he))
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one ((P.nonneg _).lt_of_ne (Ne.symm he)) ht
  have hs : P.mass (level n)ᶜ = 1 := by rw [P.inv,P.level_null,sub_zero]
  have hcn : UnitRange (fun _ => c^n) := fun _ => ⟨pow_nonneg hc _,pow_le_one₀ hc hc'⟩
  apply hn.not_ge
  conv_lhs => rw [eq]
  refine (P.almost_le hs range hcn ?_).trans_eq (P.cst _)
  intro y hy
  have hy' : n < deg y := lt_of_not_ge (fun h => hy (deg_le.mp h))
  exact pow_le_pow_of_le_one hc hc' hy'.le

end Prob
end
end LDProof
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_58007.main) := by
  rintro ⟨μ,h,e⟩
  exact LDProof.Prob.impossible ⟨μ,h,e⟩
