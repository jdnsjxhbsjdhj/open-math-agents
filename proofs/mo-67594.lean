import OMAStatements.S_mo_67594

open OMA.S_mo_67594

namespace OMA.P_mo_67594

def W : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × W n

abbrev V (n : ℕ) := W n → ℂ

def q (a b : Bool) : ℂ := if !a && b then -1 else 1

def put {n} (f : V n) : V (n+2) := fun (a,b,w) => if a = b then f w else 0

def get {n} (f : V (n+2)) : V n := fun w => f (false,false,w) + f (true,true,w)

def cross {n} (neg : Bool) (f : V (n+2)) : V (n+2) :=
  fun (a,b,w) => (if neg then q a b else q b a) * f (b,a,w)

def lift {m n} (F : V m → V n) (f : V (m+1)) : V (n+1) :=
  fun (a,w) => F (fun v => f (a,v)) w

def act : {m n : ℕ} → D m n → V m → V n
  | _, _, .id _ => id
  | _, _, .cup _ => put
  | _, _, .cap _ => get
  | _, _, .pos _ => cross false
  | _, _, .neg _ => cross true
  | _, _, .sh a => lift (act a)
  | _, _, .seq a b => fun f => act b (act a f)

def Linear {m n} (F : V m → V n) : Prop :=
  ∀ (a b : ℂ) (f g : V m), F (fun w => a * f w + b * g w) =
    fun w => a * F f w + b * F g w

lemma actLinear {m n} (d : D m n) : Linear (act d) := by
  induction d with
  | @sh m n d ih =>
    intro a b f g; funext w; rcases w with ⟨c,w⟩
    exact congrFun (ih a b (fun w => f (c,w)) (fun w => g (c,w))) w
  | seq d e hd he => intro a b f g; exact (congrArg (act e) (hd a b f g)).trans (he a b _ _)
  | id => exact fun _ _ _ _ => rfl
  | cap => intro a b f g; funext w; change _ = _; simp [act, get]; ring
  | cup => intro a b f g; funext w; rcases w with ⟨c,d,w⟩; by_cases h : c = d <;> simp [act, put, h]
  | pos => intro a b f g; funext w; rcases w with ⟨c,d,w⟩; simp [act, cross]; ring
  | neg => intro a b f g; funext w; rcases w with ⟨c,d,w⟩; simp [act, cross]; ring

lemma respects {m n} {d e : D m n} (h : Move d e) : act d = act e := by
  induction h with
  | before _ _ ih => simp [act, ih]
  | after _ _ ih => simp [act, ih]
  | beside _ ih => simp [act, ih]
  | disCup d =>
    funext f w; rcases w with ⟨a,b,w⟩
    by_cases h : a = b
    · simp [act, put, lift, h]
    · have hz := actLinear d 0 0 f f
      simpa [act, put, lift, h] using congrFun hz w
  | disCap d =>
    funext f w
    change _ = act d (fun v => f (false,false,v) + f (true,true,v)) w
    simpa [act, get, lift] using (congrFun (actLinear d 1 1 (fun v => f (false,false,v)) (fun v => f (true,true,v))) w).symm
  | disPos d =>
    funext f w; rcases w with ⟨a,b,w⟩
    simpa [act, cross, lift] using congrFun (actLinear d (q b a) 0 (fun v => f (b,a,v)) (fun v => f (b,a,v))) w
  | disNeg d =>
    funext f w; rcases w with ⟨a,b,w⟩
    simpa [act, cross, lift] using congrFun (actLinear d (q a b) 0 (fun v => f (b,a,v)) (fun v => f (b,a,v))) w
  | snake n => funext f w; rcases w with ⟨a,w⟩; cases a <;> simp [act, put, get, lift]
  | snake' n => funext f w; rcases w with ⟨a,w⟩; cases a <;> simp [act, put, get, lift]
  | bend n => funext f w; rcases w with ⟨a,b,c,w⟩; cases a <;> cases b <;> cases c <;> simp [act, put, lift, cross, q]
  | bend' n => funext f w; rcases w with ⟨a,b,c,w⟩; cases a <;> cases b <;> cases c <;> simp [act, put, lift, cross, q]
  | bendCap n => funext f w; rcases w with ⟨a,w⟩; cases a <;> simp [act, get, lift, cross, q]
  | bendCap' n => funext f w; rcases w with ⟨a,w⟩; cases a <;> simp [act, get, lift, cross, q]
  | cancel n => funext f w; rcases w with ⟨a,b,w⟩; cases a <;> cases b <;> simp [act, cross, q]
  | cancel' n => funext f w; rcases w with ⟨a,b,w⟩; cases a <;> cases b <;> simp [act, cross, q]
  | braid n => funext f w; rcases w with ⟨a,b,c,w⟩; cases a <;> cases b <;> cases c <;> simp [act, lift, cross, q]
  | curl n => funext f w; rcases w with ⟨a,w⟩; cases a <;> simp [act, put, get, lift, cross, q]
  | curl' n => funext f w; rcases w with ⟨a,w⟩; cases a <;> simp [act, put, get, lift, cross, q]
  | _ => rfl

def dot : {n : ℕ} → V n → V n → ℂ
  | 0, f, g => f () * g ()
  | _+1, f, g => dot (fun w => f (false,w)) (fun w => g (false,w)) +
      dot (fun w => f (true,w)) (fun w => g (true,w))

lemma dotAdd {n} (f g h : V n) : dot f (fun w => g w + h w) = dot f g + dot f h := by
  induction n with
  | zero => simp [dot, mul_add]
  | succ n ih => simp only [dot, ih]; ring

lemma dotSymm {n} (f g : V n) : dot f g = dot g f := by
  induction n with
  | zero => simp [dot, mul_comm]
  | succ n ih => simp only [dot]; rw [ih (fun w => f (false,w)), ih (fun w => f (true,w))]

lemma dotZero {n} (g : V n) : dot (fun _ => 0) g = 0 := by
  induction n with
  | zero => simp [dot]
  | succ n ih => simp only [dot, ih, add_zero]

lemma putAdj {n} (f : V n) (g : V (n+2)) : dot (put f) g = dot f (get g) := by
  change _ = dot f (fun w => g (false,false,w) + g (true,true,w))
  simp [put, dot, dotAdd, dotZero]

lemma dotNegRight {n} (f g : V n) : dot f (fun w => -g w) = -dot f g := by
  induction n with
  | zero => simp [dot]
  | succ n ih => simp only [dot, ih]; ring

lemma dotNegLeft {n} (f g : V n) : dot (fun w => -f w) g = -dot f g := by
  rw [dotSymm, dotNegRight, dotSymm]

lemma crossAdj {n} (s : Bool) (f g : V (n+2)) :
    dot (cross s f) g = dot f (cross (!s) g) := by
  cases s <;> simp [cross, q, dot] <;>
    simp only [dotNegRight, dotNegLeft] <;> ring

lemma adj {m n} (d : D m n) (f : V m) (g : V n) :
    dot (act d f) g = dot f (act (mirror d) g) := by
  induction d with
  | id => rfl
  | cup => exact putAdj f g
  | cap => exact (dotSymm _ _).trans ((putAdj g f).symm.trans (dotSymm _ _))
  | pos => exact crossAdj false f g
  | neg => exact crossAdj true f g
  | sh d ih => simp only [act, mirror, dot, lift, ih]
  | seq d e hd he => simp only [act, mirror, he, hd]

def wt (c s a : Bool) : ℂ :=
  if a then (if c then (if s then Complex.I else -Complex.I) else -1) else 1

def twist (c s : Bool) : {n : ℕ} → V n → V n
  | 0, f => f
  | _+1, f => fun (a,w) => wt c s a * twist c (!s) (fun v => f (c != a,v)) w

lemma twistLinear (c : Bool) {n} (s : Bool) (a b : ℂ) (f g : V n) :
    twist c s (fun w => a * f w + b * g w) =
      fun w => a * twist c s f w + b * twist c s g w := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => funext w; rcases w with ⟨x,w⟩; simp only [twist, ih]; ring

lemma twistAdd {n} (c s : Bool) (f g : V n) :
    twist c s (fun w => f w + g w) = fun w => twist c s f w + twist c s g w := by
  simpa using twistLinear c s 1 1 f g

lemma twistScale {n} (c s : Bool) (a : ℂ) (f : V n) :
    twist c s (fun w => a * f w) = fun w => a * twist c s f w := by
  simpa using twistLinear c s a 0 f f

lemma twistZero {n} (c s : Bool) : twist c s (fun _ : W n => 0) = fun _ => 0 := by
  simpa using twistScale c s 0 (fun _ : W n => 0)

lemma twistNeg {n} (c s : Bool) (f : V n) :
    twist c s (fun v => -f v) = fun w => -twist c s f w := by
  simpa using twistScale c s (-1) f

lemma comm {m n} (d : D m n) (c s : Bool) (f : V m) :
    act d (twist c s f) = twist c s (act d f) := by
  induction d generalizing s with
  | id => rfl
  | seq d e hd he => simp only [act, hd, he]
  | sh d ih =>
    funext w; rcases w with ⟨a,w⟩
    simp only [act, lift, twist]
    let g := fun v => f (c != a,v)
    have h := congrFun (actLinear d (wt c s a) 0 (twist c (!s) g) (twist c (!s) g)) w
    simp only [zero_mul, add_zero] at h
    rw [← ih]
    exact h
  | cup =>
    funext w; rcases w with ⟨a,b,w⟩
    cases c <;> cases s <;> cases a <;> cases b <;>
      simp [act, put, twist, wt, twistScale, ← mul_assoc, Complex.I_mul_I, twistZero]
  | cap =>
    funext w
    change get (twist c s f) w = twist c s (fun v => f (false,false,v) + f (true,true,v)) w
    cases c <;> cases s <;>
      simp [act, get, twist, wt, twistAdd, ← mul_assoc, Complex.I_mul_I, add_comm]
  | pos =>
    funext w; rcases w with ⟨a,b,w⟩
    cases c <;> cases s <;> cases a <;> cases b <;>
      simp [act, cross, twist, wt, q, twistNeg, ← mul_assoc, Complex.I_mul_I]
  | neg =>
    funext w; rcases w with ⟨a,b,w⟩
    cases c <;> cases s <;> cases a <;> cases b <;>
      simp [act, cross, twist, wt, q, twistNeg, ← mul_assoc, Complex.I_mul_I]

def val (d : D 0 n) : V n := act d (fun _ => 1)

lemma fixed (d : D 0 n) (c s : Bool) : twist c s (val d) = val d :=
  (comm d c s (fun _ => 1)).symm


def form (a u v z : ℂ) : V 4
  | (false,false,false,false,()) | (true,true,true,true,()) => a
  | (false,false,true,true,()) | (true,true,false,false,()) => u
  | (false,true,true,false,()) | (true,false,false,true,()) => v
  | (false,true,false,true,()) => z
  | (true,false,true,false,()) => -z
  | _ => 0

def A (d : T) := val d (false,false,false,false,())
def U (d : T) := val d (false,false,true,true,())
def B (d : T) := val d (false,true,true,false,())
def Z (d : T) := val d (false,true,false,true,())

lemma valForm (d : T) : val d = form (A d) (U d) (B d) (Z d) := by
  funext w
  rcases w with ⟨a,b,c,e,⟨⟩⟩
  have hp := congrFun (fixed d false false) (a,b,c,e,())
  have hs := congrFun (fixed d true false) (a,b,c,e,())
  cases a <;> cases b <;> cases c <;> cases e <;>
    simp [form, A, U, B, Z, twist, wt, ← mul_assoc, Complex.I_mul_I] at hp hs ⊢ <;>
    first | rfl | exact hs.symm | linear_combination -hp / 2 | linear_combination -hs

def rot (f : V 4) : V 4 := lift (lift (cross false)) (lift (cross false) (cross false f))

lemma rotForm (a u v z : ℂ) : rot (form a u v z) = form a v u (-z) := by
  funext w
  rcases w with ⟨a',b',c',d',⟨⟩⟩
  cases a' <;> cases b' <;> cases c' <;> cases d' <;> simp [rot, lift, cross, q, form]

lemma valTurn (d : T) : val (turn d) = form (A d) (B d) (U d) (-Z d) := by
  change rot (val d) = _
  rw [valForm d, rotForm]

lemma valTurnTwice (d : T) : val (turn (turn d)) = val d := by
  change rot (val (turn d)) = val d
  rw [valTurn, rotForm, neg_neg, ← valForm]

def link (d : D 0 0) : ℂ := val d ()

lemma pair (a b : T) : link (.seq a (mirror b)) = dot (val a) (val b) := by
  simpa only [dot, one_mul, link, val, act] using ((adj b (fun _ => 1) (val a)).symm).trans (dotSymm _ _)

lemma dotForm (a u v z a' u' v' z' : ℂ) :
    dot (form a u v z) (form a' u' v' z') = 2 * (a*a' + u*u' + v*v' + z*z') := by
  simp [dot, form]
  ring

lemma plus (a b : T) : block link 1 a b =
    (4 * A a) * A b + (2 * (U a + B a)) * (U b + B b) := by
  conv_lhs => unfold block; rw [pair, pair, valTurn]; rw [valForm a, valForm b]
  simp only [dotForm]
  ring

lemma minus (a b : T) : block link (-1) a b =
    (2 * (U a - B a)) * (U b - B b) + (4 * Z a) * Z b := by
  conv_lhs => unfold block; rw [pair, pair, valTurn]; rw [valForm a, valForm b]
  simp only [dotForm]
  ring

def x : T := .seq (.cup 0) (.cup 2)
def y : T := .seq x (.sh (.pos 1))

end OMA.P_mo_67594

open OMA.P_mo_67594

theorem OMA.solution : type_of% @OMA.S_mo_67594.main := by
  refine ⟨link, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro a b h
    exact congrFun (congrFun (respects h) (fun _ => 1)) ()
  · intro a b
    rw [pair, pair, valTurn, valTurn, valForm a, valForm b, dotForm, dotForm]
    ring
  · intro a b
    rw [pair, pair, valTurnTwice]
  · exact ⟨fun a => 4 * A a, A, fun a => 2 * (U a + B a), fun b => U b + B b, plus⟩
  · refine ⟨x,y,x,y,?_⟩
    norm_num [plus, A, U, B, x, y, val, act, put, lift, cross, q]
  · exact ⟨fun a => 2 * (U a - B a), fun b => U b - B b, fun a => 4 * Z a, Z, minus⟩
  · refine ⟨x,y,x,y,?_⟩
    norm_num [minus, U, B, Z, x, y, val, act, put, lift, cross, q]
