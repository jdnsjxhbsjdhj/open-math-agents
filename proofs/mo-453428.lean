import OMAStatements.S_mo_453428

/-!
# A freely adjoined arrow between arbitrary objects in a lex category

Start in a product indexed by all test models. Take the closure under the
specified cones and their factorisations, including factorisations for the
existing limiting cones of the base category. A small collection of labels
bounds the size of the closure. The product coordinates are strict maps
out of this category and strict maps are determined by the generators.

To obtain the two-dimensional universal property for functors which only
preserve limits up to isomorphism, lift the chosen limits through a category
of comparison squares. Its projection is strict. Thus a strict extension
into the comparison category is automatically a section, and its components
are the required natural transformation. Uniqueness follows by strictness of
every section coming from a natural transformation.
-/

open OMA.S_mo_453428 Function
noncomputable section
namespace LexAdjunction
universe u
variable {A B E : Type u} {C : LexCat A} {D : LexCat B} {x y : A}

/-- A coordinate of the ambient product. -/
structure Test (C : LexCat A) (x y : A) where
  B : Type u
  D : LexCat B
  F : A → B
  ex : Exact C D F
  h : B
  arrow : D.Hom h (F x) (F y)

abbrev W (C : LexCat A) (x y : A) := (j : Test C x y) → j.B

def product (C : LexCat A) (x y : A) : Ops (W C x y) where
  s a j := j.D.s (a j)
  t a j := j.D.t (a j)
  one j := j.D.one
  c a b j := j.D.c (a j) (b j)
  p a b j := j.D.p (a j) (b j)
  q a b j := j.D.q (a j) (b j)
  bang a j := j.D.bang (a j)
  lift a b f g j := j.D.lift (a j) (b j) (f j) (g j)

def base (a : A) : W C x y := fun j => j.F a
def added : W C x y := fun j => j.h

/- In addition to the chosen cones, close under the unique maps
into the images of C's limit cones. These may be different cones. -/
def out (a : W C x y) : W C x y := fun j =>
  (j.ex.term.2 (a j)).exists.choose

def into (f g : A) (h : C.t f = C.t g) (a b : W C x y)
    (e : (product C x y).Square (base f) (base g) a b) : W C x y := fun j =>
  ((j.ex.pull h).2 (a j) (b j) ⟨congrFun e.1 j,congrFun e.2.1 j,
    congrFun e.2.2.1 j,congrFun e.2.2.2 j⟩).exists.choose

inductive Gen {C : LexCat A} {x y : A} : W C x y → Prop
  | old (a) : Gen (base a)
  | new : Gen added
  | s {a} : Gen a → Gen ((product C x y).s a)
  | t {a} : Gen a → Gen ((product C x y).t a)
  | c {a b} : Gen a → Gen b → (product C x y).t a = (product C x y).s b →
      Gen ((product C x y).c a b)
  | one : Gen (product C x y).one
  | bang {a} : Gen a → Gen ((product C x y).bang a)
  | p {a b} : Gen a → Gen b → (product C x y).t a = (product C x y).t b →
      Gen ((product C x y).p a b)
  | q {a b} : Gen a → Gen b → (product C x y).t a = (product C x y).t b →
      Gen ((product C x y).q a b)
  | lift {a b f g} : Gen a → Gen b → Gen f → Gen g →
      (product C x y).t a = (product C x y).t b → (product C x y).Square a b f g →
      Gen ((product C x y).lift a b f g)
  | out {a} : Gen a → Gen (LexAdjunction.out a)
  | into {a b} (f g : A) (h : C.t f = C.t g) :
      Gen a → Gen b → ∀ e, Gen (LexAdjunction.into f g h a b e)

/-- Finite labels bounding the size of the closure. They impose no relations. -/
inductive Label (A : Type u) : Type u
  | old (a : A) | new | one
  | s (a : Label A) | t (a : Label A) | bang (a : Label A) | out (a : Label A)
  | c (a b : Label A) | p (a b : Label A) | q (a b : Label A)
  | lift (a b f g : Label A)
  | into (f g : A) (a b : Label A)

open Classical in
def ev : Label A → W C x y
  | .old a => base a
  | .new => added
  | .one => (product C x y).one
  | .s a => (product C x y).s (ev a)
  | .t a => (product C x y).t (ev a)
  | .bang a => (product C x y).bang (ev a)
  | .out a => out (ev a)
  | .c a b => (product C x y).c (ev a) (ev b)
  | .p a b => (product C x y).p (ev a) (ev b)
  | .q a b => (product C x y).q (ev a) (ev b)
  | .lift a b f g => (product C x y).lift (ev a) (ev b) (ev f) (ev g)
  | .into f g a b =>
    if h : C.t f = C.t g then
      if e : (product C x y).Square (base f) (base g) (ev a) (ev b) then
        into f g h (ev a) (ev b) e
      else (product C x y).one
    else (product C x y).one

theorem hasLabel {a : W C x y} (h : Gen a) : ∃ i, ev i = a := by
  induction h with
  | old a => exact ⟨.old a,rfl⟩
  | new => exact ⟨.new,rfl⟩
  | one => exact ⟨.one,rfl⟩
  | s _ ih => obtain ⟨i,rfl⟩ := ih; exact ⟨.s i,rfl⟩
  | t _ ih => obtain ⟨i,rfl⟩ := ih; exact ⟨.t i,rfl⟩
  | bang _ ih => obtain ⟨i,rfl⟩ := ih; exact ⟨.bang i,rfl⟩
  | out _ ih => obtain ⟨i,rfl⟩ := ih; exact ⟨.out i,rfl⟩
  | c _ _ _ h k => obtain ⟨i,rfl⟩ := h; obtain ⟨j,rfl⟩ := k; exact ⟨.c i j,rfl⟩
  | p _ _ _ h k => obtain ⟨i,rfl⟩ := h; obtain ⟨j,rfl⟩ := k; exact ⟨.p i j,rfl⟩
  | q _ _ _ h k => obtain ⟨i,rfl⟩ := h; obtain ⟨j,rfl⟩ := k; exact ⟨.q i j,rfl⟩
  | lift _ _ _ _ _ _ h k u v =>
    obtain ⟨i,rfl⟩ := h; obtain ⟨j,rfl⟩ := k
    obtain ⟨m,rfl⟩ := u; obtain ⟨n,rfl⟩ := v
    exact ⟨.lift i j m n,rfl⟩
  | into f g h _ _ e u v =>
    obtain ⟨i,rfl⟩ := u; obtain ⟨j,rfl⟩ := v
    exact ⟨.into f g i j, by rw [ev, dif_pos h, dif_pos e]⟩

abbrev Large (C : LexCat A) (x y : A) := {a : W C x y // Gen a}

instance : Small.{u} (Large C x y) := by
  choose code hc using fun a : Large C x y => hasLabel a.property
  exact small_of_injective (f := code) fun a b h =>
    Subtype.ext ((hc a).symm.trans ((congrArg ev h).trans (hc b)))

abbrev Core (C : LexCat A) (x y : A) := Shrink.{u} (Large C x y)

def row (a : Core C x y) : W C x y := ((equivShrink _).symm a).val

open Classical in
def wrap (a : W C x y) : Core C x y :=
  equivShrink _ (if h : Gen a then ⟨a,h⟩ else ⟨(product C x y).one,.one⟩)

theorem row_wrap {a : W C x y} (h : Gen a) : row (wrap a) = a := by
  simp [row,wrap,h]

theorem row_gen (a : Core C x y) : Gen (row a) := ((equivShrink _).symm a).property

theorem rows {a b : Core C x y} (h : row a = row b) : a = b :=
  (equivShrink _).symm.injective (Subtype.ext h)

end LexAdjunction
end

open OMA.S_mo_453428 Function
noncomputable section
namespace LexAdjunction
universe u
variable {A : Type u} {C : LexCat A} {x y : A}

def catOps (C : LexCat A) (x y : A) : Ops (Core C x y) where
  s a := wrap ((product C x y).s (row a))
  t a := wrap ((product C x y).t (row a))
  one := wrap (product C x y).one
  c a b := wrap ((product C x y).c (row a) (row b))
  p a b := wrap ((product C x y).p (row a) (row b))
  q a b := wrap ((product C x y).q (row a) (row b))
  bang a := wrap ((product C x y).bang (row a))
  lift a b f g := wrap ((product C x y).lift (row a) (row b) (row f) (row g))

variable {a b f g : Core C x y}

theorem rs (a : Core C x y) : row ((catOps C x y).s a) = (product C x y).s (row a) :=
  row_wrap (.s (row_gen a))
theorem rt (a : Core C x y) : row ((catOps C x y).t a) = (product C x y).t (row a) :=
  row_wrap (.t (row_gen a))
theorem rc (h : (catOps C x y).t a = (catOps C x y).s b) :
    row ((catOps C x y).c a b) = (product C x y).c (row a) (row b) :=
  row_wrap (.c (row_gen a) (row_gen b) (by rw [← rt, ← rs,h]))
theorem rp (h : (catOps C x y).t a = (catOps C x y).t b) :
    row ((catOps C x y).p a b) = (product C x y).p (row a) (row b) :=
  row_wrap (.p (row_gen a) (row_gen b) (by rw [← rt, ← rt,h]))
theorem rq (h : (catOps C x y).t a = (catOps C x y).t b) :
    row ((catOps C x y).q a b) = (product C x y).q (row a) (row b) :=
  row_wrap (.q (row_gen a) (row_gen b) (by rw [← rt, ← rt,h]))

theorem sqRow (e : (catOps C x y).Square f g a b) :
    (product C x y).Square (row f) (row g) (row a) (row b) :=
  ⟨by rw [← rs, ← rs,e.1],by rw [← rt, ← rs,e.2.1],by rw [← rt, ← rs,e.2.2.1],
    by rw [← rc e.2.1, ← rc e.2.2.1,e.2.2.2]⟩

theorem squareAt (e : (catOps C x y).Square f g a b) (j : Test C x y) :
    j.D.Square (row f j) (row g j) (row a j) (row b j) :=
  ⟨congrFun (sqRow e).1 j,congrFun (sqRow e).2.1 j,
    congrFun (sqRow e).2.2.1 j,congrFun (sqRow e).2.2.2 j⟩

theorem squareOf (h : ∀ j : Test C x y, j.D.Square (row f j) (row g j) (row a j) (row b j)) :
    (catOps C x y).Square f g a b := by
  have h₁ : (catOps C x y).t a = (catOps C x y).s f := rows (by rw [rt, rs]; exact funext fun j => (h j).2.1)
  have h₂ : (catOps C x y).t b = (catOps C x y).s g := rows (by rw [rt, rs]; exact funext fun j => (h j).2.2.1)
  exact ⟨rows (by rw [rs,rs];exact funext fun j => (h j).1), h₁,h₂,
    rows (by rw [rc h₁, rc h₂]; exact funext fun j => (h j).2.2.2)⟩

theorem reflectTerminal {z : Core C x y} (h : ∀ j : Test C x y, j.D.Terminal (row z j))
    (b : ∀ a : Core C x y, ∃ w : Core C x y, ∀ j : Test C x y,
      j.D.Hom (row w j) (j.D.s (row a j)) (row z j)) : (catOps C x y).Terminal z := by
  refine ⟨rows (by rw [rs]; exact funext fun j => (h j).1), fun a => ?_⟩
  obtain ⟨w, hw⟩ := b a
  refine ⟨w, ⟨rows (by rw [rs,rs];exact funext fun j => (hw j).1),
    rows (by rw [rt];exact funext fun j => (hw j).2)⟩, fun u hu => rows (funext fun j =>
      ((h j).2 (row a j)).unique ?_ (hw j))⟩
  have e := congrArg row hu.1
  have d := congrArg row hu.2
  rw [rs,rs] at e
  rw [rt] at d
  exact ⟨congrFun e j,congrFun d j⟩

theorem reflectFactors {p q w : Core C x y} (h : (catOps C x y).s p = (catOps C x y).s q)
    (t : ∀ j : Test C x y, j.D.Factors (row p j) (row q j) (row a j) (row b j) (row w j)) :
    (catOps C x y).Factors p q a b w := by
  have ht : (catOps C x y).t w = (catOps C x y).s p := rows (by rw [rt,rs];exact funext fun j => (t j).1.2)
  exact ⟨⟨rows (by rw [rs,rs];exact funext fun j => (t j).1.1),ht⟩,
    rows (by rw [rc ht];exact funext fun j => (t j).2.1),
    rows (by rw [rc (ht.trans h)];exact funext fun j => (t j).2.2)⟩

theorem factorsAt {p q w : Core C x y} (e : (catOps C x y).s p = (catOps C x y).s q)
    (h : (catOps C x y).Factors p q a b w) (j : Test C x y) :
    j.D.Factors (row p j) (row q j) (row a j) (row b j) (row w j) := by
  have h₁ := congrArg row h.1.1
  have h₂ := congrArg row h.1.2
  have h₃ := congrArg row h.2.1
  have h₄ := congrArg row h.2.2
  rw [rs,rs] at h₁
  rw [rt,rs] at h₂
  rw [rc h.1.2] at h₃
  rw [rc (h.1.2.trans e)] at h₄
  exact ⟨⟨congrFun h₁ j,congrFun h₂ j⟩,congrFun h₃ j,congrFun h₄ j⟩

theorem reflectPull {p q : Core C x y}
    (h : ∀ j : Test C x y, j.D.Pullback (row f j) (row g j) (row p j) (row q j))
    (k : ∀ a b, (catOps C x y).Square f g a b → ∃ w, (catOps C x y).Factors p q a b w) : (catOps C x y).Pullback f g p q := by
  have hs := squareOf fun j => (h j).1
  refine ⟨hs, fun a b t => ?_⟩
  obtain ⟨w, hw⟩ := k a b t
  exact ⟨w,hw,fun v hv => rows (funext fun j =>
    ((h j).2 _ _ (squareAt t j)).unique (factorsAt hs.1 hv j) (factorsAt hs.1 hw j))⟩

theorem atComp (h : (catOps C x y).t a = (catOps C x y).s b) (j : Test C x y) :
    j.D.t (row a j) = j.D.s (row b j) := by
  have e := congrArg row h
  rw [rt,rs] at e
  exact congrFun e j

theorem atPull (h : (catOps C x y).t a = (catOps C x y).t b) (j : Test C x y) :
    j.D.t (row a j) = j.D.t (row b j) := by
  have e := congrArg row h
  rw [rt,rt] at e
  exact congrFun e j

theorem coordPull (h : (catOps C x y).t f = (catOps C x y).t g) (j : Test C x y) :
    j.D.Pullback (row f j) (row g j) (row ((catOps C x y).p f g) j) (row ((catOps C x y).q f g) j) := by
  rw [rp h,rq h]
  exact j.D.pull (atPull h j)

theorem coordMed (h : (catOps C x y).t f = (catOps C x y).t g) (t : (catOps C x y).Square f g a b) :
    (catOps C x y).Factors ((catOps C x y).p f g) ((catOps C x y).q f g) a b ((catOps C x y).lift f g a b) := by
  apply reflectFactors (squareOf (fun j => (coordPull h j).1)).1
  intro j
  have ew : row ((catOps C x y).lift f g a b) =
      (product C x y).lift (row f) (row g) (row a) (row b) :=
    row_wrap (.lift (row_gen f) (row_gen g) (row_gen a) (row_gen b)
      (by rw [← rt,← rt,h]) (sqRow t))
  rw [rp h,rq h,ew]
  exact j.D.med (atPull h j) (squareAt t j)

theorem coordEnd (a : Core C x y) (j : Test C x y) :
    j.D.Hom (row ((catOps C x y).bang a) j) (j.D.s (row a j)) (row (catOps C x y).one j) := by
  have ew : row ((catOps C x y).bang a) = (product C x y).bang (row a) := row_wrap (.bang (row_gen a))
  have et : row (catOps C x y).one = (product C x y).one := row_wrap .one
  rw [ew,et]
  exact j.D.endMap _

theorem scL (h : (catOps C x y).t a = (catOps C x y).s b) : (catOps C x y).s ((catOps C x y).c a b) = (catOps C x y).s a :=
  rows (by rw [rs,rs,rc h];exact funext fun j => j.D.sc (atComp h j))
theorem tcL (h : (catOps C x y).t a = (catOps C x y).s b) : (catOps C x y).t ((catOps C x y).c a b) = (catOps C x y).t b :=
  rows (by rw [rt,rt,rc h];exact funext fun j => j.D.tc (atComp h j))

def coreCat (C : LexCat A) (x y : A) : LexCat (Core C x y) where
  toOps := catOps C x y
  ss a := rows (by rw [rs,rs];exact funext fun j => j.D.ss _)
  st a := rows (by rw [rs,rt];exact funext fun j => j.D.st _)
  ts a := rows (by rw [rt,rs];exact funext fun j => j.D.ts _)
  tt a := rows (by rw [rt,rt];exact funext fun j => j.D.tt _)
  sc := scL
  tc := tcL
  left a := rows (by
    have h : (catOps C x y).t ((catOps C x y).s a) = (catOps C x y).s a := rows (by rw [rt,rs];exact funext fun j => j.D.ts _)
    rw [rc h,rs];exact funext fun j => j.D.left _)
  right a := rows (by
    have h : (catOps C x y).t a = (catOps C x y).s ((catOps C x y).t a) := rows (by rw [rs,rt];exact funext fun j => (j.D.st _).symm)
    rw [rc h,rt];exact funext fun j => j.D.right _)
  assoc := by
    intro a b d h k
    apply rows
    rw [rc ((tcL h).trans k),rc (h.trans (scL k).symm),rc h,rc k]
    exact funext fun j => j.D.assoc (atComp h j) (atComp k j)
  term := reflectTerminal (fun j => by
    have et : row (catOps C x y).one = (product C x y).one := row_wrap .one
    rw [et]; exact j.D.term) fun a => ⟨_,coordEnd a⟩
  endMap a := ⟨rows (by rw [rs,rs];exact funext fun j => (coordEnd a j).1),
    rows (by rw [rt];exact funext fun j => (coordEnd a j).2)⟩
  pull h := reflectPull (coordPull h) fun _ _ t => ⟨_,coordMed h t⟩
  med h t := coordMed h t

end LexAdjunction
end

open OMA.S_mo_453428 Function
noncomputable section
namespace LexAdjunction
universe u
variable {A B E : Type u} {C : LexCat A} {D : LexCat B} {x y : A}

def inc (C : LexCat A) (x y : A) (a : A) : Core C x y := wrap (base a)
def edge (C : LexCat A) (x y : A) : Core C x y := wrap added
def eval (j : Test C x y) (a : Core C x y) : j.B := row a j

theorem rI (a : A) : row ((inc C x y) a) = (base a : W C x y) := row_wrap (.old _)
theorem rE : row (edge C x y) = added := row_wrap .new

theorem edge_ok : (coreCat C x y).Hom (edge C x y) ((inc C x y) x) ((inc C x y) y) := by
  change (catOps C x y).Hom _ _ _
  exact ⟨rows (by rw [rs,rE,rI];exact funext fun j => j.arrow.1),
    rows (by rw [rt,rE,rI];exact funext fun j => j.arrow.2)⟩

theorem inc_ex : Exact C (coreCat C x y) (inc C x y) := by
  have h₁ : ∀ a, (catOps C x y).s ((inc C x y) a) = (inc C x y) (C.s a) :=
    fun a => rows (by rw [rs,rI,rI];exact funext fun j => j.ex.s _)
  have h₂ : ∀ a, (catOps C x y).t ((inc C x y) a) = (inc C x y) (C.t a) :=
    fun a => rows (by rw [rt,rI,rI];exact funext fun j => j.ex.t _)
  refine ⟨h₁,h₂,?_,?_,?_⟩
  · intro a b h
    have e := (h₂ a).trans ((congrArg (inc C x y) h).trans (h₁ b).symm)
    apply rows
    change row ((catOps C x y).c _ _) = _
    rw [rc e, rI, rI, rI]
    exact funext fun j => j.ex.c h
  · apply reflectTerminal
    · intro j
      rw [rI]
      exact j.ex.term
    intro a
    refine ⟨wrap (out (row a)), fun j => ?_⟩
    rw [rI,row_wrap (.out (row_gen a))]
    exact (j.ex.term.2 (row a j)).exists.choose_spec
  · intro f g h
    have hp : ∀ j : Test C x y,
        j.D.Pullback (row ((inc C x y) f) j) (row ((inc C x y) g) j)
          (row ((inc C x y) (C.p f g)) j) (row ((inc C x y) (C.q f g)) j) := by
      intro j
      rw [rI,rI,rI,rI]
      exact j.ex.pull h
    apply reflectPull hp
    intro a b t
    have e := sqRow t
    rw [rI,rI] at e
    refine ⟨wrap (into f g h (row a) (row b) e),
      reflectFactors (squareOf (fun j => (hp j).1)).1 (fun j => ?_)⟩
    rw [rI,rI,row_wrap (.into f g h (row_gen a) (row_gen b) e)]
    exact ((j.ex.pull h).2 (row a j) (row b j) ⟨congrFun e.1 j,congrFun e.2.1 j,
      congrFun e.2.2.1 j,congrFun e.2.2.2 j⟩).exists.choose_spec

/-- Strictness refers only to the chosen terminal object and pullback projections. -/
structure Strict (C : LexCat A) (D : LexCat B) (F : A → B) : Prop extends Exact C D F where
  one : F C.one = D.one
  p {a b} : C.t a = C.t b → F (C.p a b) = D.p (F a) (F b)
  q {a b} : C.t a = C.t b → F (C.q a b) = D.q (F a) (F b)

theorem eval_strict (j : Test C x y) : Strict (coreCat C x y) j.D (eval j) := by
  have et : row (catOps C x y).one = (product C x y).one := row_wrap .one
  refine ⟨⟨fun a => (congrFun (rs a) j).symm,fun a => (congrFun (rt a) j).symm,
    fun h => (congrFun (rc h) j).symm,?_,fun h => coordPull h j⟩,
    congrFun et j,fun h => congrFun (rp h) j,fun h => congrFun (rq h) j⟩
  change j.D.Terminal (row (catOps C x y).one j)
  rw [et]
  exact j.D.term

theorem extends_strict (hF : A → B) (r : B) (hf : Exact C D hF) (hr : D.Hom r (hF x) (hF y)) :
    ∃ F, Strict (coreCat C x y) D F ∧ F ∘ (inc C x y) = hF ∧ F (edge C x y) = r :=
  let j : Test C x y := ⟨B,D,hF,hf,r,hr⟩
  ⟨eval j,eval_strict j,funext fun a => congrFun (rI a) j,congrFun rE j⟩

end LexAdjunction
end

open OMA.S_mo_453428 Function
noncomputable section
namespace LexAdjunction
universe u
variable {A B E : Type u} {C : LexCat A} {D : LexCat B} {x y : A}
  {L : LexCat E} {H K : E → B}

theorem mapSq (m : Exact L D H) {f g a b : E} (t : L.Square f g a b) :
    D.Square (H f) (H g) (H a) (H b) :=
  ⟨by rw [m.s,m.s,t.1],by rw [m.t,m.s,t.2.1],by rw [m.t,m.s,t.2.2.1],
    by rw [m.c t.2.1, m.c t.2.2.1,t.2.2.2]⟩

theorem mapFac (m : Exact L D H) {p q a b z : E} (t : L.s p = L.s q)
    (e : L.Factors p q a b z) : D.Factors (H p) (H q) (H a) (H b) (H z) :=
  ⟨⟨by rw [m.s,m.s,e.1.1],by rw [m.t,m.s,e.1.2]⟩,by rw [m.c e.1.2,e.2.1],
    by rw [m.c (e.1.2.trans t),e.2.2]⟩

theorem agreeTerm (m : Exact L D H) (n : Exact L D K)
    {z a w : E} (t : D.Terminal (H z)) (hz : H z = K z)
    (ha : H a = K a) (hw : L.Hom w (L.s a) z) : H w = K w := by
  apply (t.2 (H a)).unique
  · exact ⟨by rw [m.s,m.s,hw.1],by rw [m.t,hw.2]⟩
  · exact ⟨by rw [ha,n.s,n.s,hw.1],by rw [hz,n.t,hw.2]⟩

theorem agreeMed (m : Exact L D H) (n : Exact L D K)
    {p q f g a b w : E} (t : D.Pullback (H f) (H g) (H p) (H q))
    (hs : L.s p = L.s q) (hp : H p = K p) (hq : H q = K q)
    (ha : H a = K a) (hb : H b = K b)
    (e : L.Square f g a b) (k : L.Factors p q a b w) : H w = K w := by
  apply (t.2 _ _ (mapSq m e)).unique (mapFac m hs k)
  rw [hp,hq,ha,hb]
  exact mapFac n hs k

theorem strict_unique {F G : Core C x y → B}
    (m : Strict (coreCat C x y) D F) (n : Strict (coreCat C x y) D G)
    (old : ∀ a, F ((inc C x y) a) = G ((inc C x y) a)) (new : F (edge C x y) = G (edge C x y))
    (tm : D.Terminal (F ((inc C x y) C.one)))
    (pb : ∀ {f g}, C.t f = C.t g →
      D.Pullback (F ((inc C x y) f)) (F ((inc C x y) g)) (F ((inc C x y) (C.p f g))) (F ((inc C x y) (C.q f g)))) :
    F = G := by
  have hs : ∀ a : W C x y, Gen a → (coreCat C x y).s (wrap a) = wrap ((product C x y).s a) := by
    intro a v
    change wrap ((product C x y).s (row (wrap a))) = _
    rw [row_wrap v]
  have ht : ∀ a : W C x y, Gen a → (coreCat C x y).t (wrap a) = wrap ((product C x y).t a) := by
    intro a v
    change wrap ((product C x y).t (row (wrap a))) = _
    rw [row_wrap v]
  suffices h : ∀ a : W C x y, Gen a → F (wrap a) = G (wrap a) by
    funext a
    have z : wrap (row a) = a := rows (row_wrap (row_gen a))
    simpa only [z] using h (row a) (row_gen a)
  intro a u
  induction u with
  | old a => exact old a
  | new => exact new
  | one => exact m.one.trans n.one.symm
  | s v ih => rw [← hs _ v, ← m.s, ← n.s, ih]
  | t v ih => rw [← ht _ v, ← m.t, ← n.t, ih]
  | @c a b u v h r s =>
    have d : (coreCat C x y).t (wrap a) = (coreCat C x y).s (wrap b) := by rw [ht _ u, hs _ v,h]
    have z : (coreCat C x y).c (wrap a) (wrap b) = wrap ((product C x y).c a b) := by
      apply rows
      change row ((catOps C x y).c _ _) = _
      rw [rc d,row_wrap u,row_wrap v,row_wrap (.c u v h)]
    rw [← z,← m.c d,← n.c d,r,s]
  | @p a b u v h r s =>
    have d : (coreCat C x y).t (wrap a) = (coreCat C x y).t (wrap b) := by rw [ht _ u, ht _ v,h]
    have z : (coreCat C x y).p (wrap a) (wrap b) = wrap ((product C x y).p a b) := by
      change wrap ((product C x y).p (row (wrap a)) (row (wrap b))) = _
      rw [row_wrap u,row_wrap v]
    rw [← z,m.p d,n.p d,r,s]
  | @q a b u v h r s =>
    have d : (coreCat C x y).t (wrap a) = (coreCat C x y).t (wrap b) := by rw [ht _ u, ht _ v,h]
    have z : (coreCat C x y).q (wrap a) (wrap b) = wrap ((product C x y).q a b) := by
      change wrap ((product C x y).q (row (wrap a)) (row (wrap b))) = _
      rw [row_wrap u,row_wrap v]
    rw [← z,m.q d,n.q d,r,s]
  | @bang a v ih =>
    apply agreeTerm m.toExact n.toExact m.term (m.one.trans n.one.symm) ih
    have z := (coreCat C x y).endMap (wrap a)
    change (catOps C x y).Hom (wrap ((product C x y).bang (row (wrap a)))) _ _ at z
    rw [row_wrap v] at z
    exact z
  | @lift a b f g u v i j h e r s l k =>
    have d : (coreCat C x y).t (wrap a) = (coreCat C x y).t (wrap b) := by rw [ht _ u, ht _ v,h]
    have t : (coreCat C x y).Square (wrap a) (wrap b) (wrap f) (wrap g) := by
      apply squareOf
      intro w
      rw [row_wrap u,row_wrap v,row_wrap i,row_wrap j]
      exact ⟨congrFun e.1 w,congrFun e.2.1 w,congrFun e.2.2.1 w,congrFun e.2.2.2 w⟩
    apply agreeMed m.toExact n.toExact (m.pull d) ((coreCat C x y).pull d).1.1
      (by rw [m.p d,n.p d,r,s]) (by rw [m.q d,n.q d,r,s]) l k t
    have z := (coreCat C x y).med d t
    change (catOps C x y).Factors _ _ _ _ (wrap ((product C x y).lift
      (row (wrap a)) (row (wrap b)) (row (wrap f)) (row (wrap g)))) at z
    rw [row_wrap u,row_wrap v,row_wrap i,row_wrap j] at z
    exact z
  | @out a v ih =>
    apply agreeTerm m.toExact n.toExact tm (old _) ih
    change (catOps C x y).Hom _ ((catOps C x y).s _) _
    constructor
    · apply rows
      rw [rs,rs,row_wrap (.out v),row_wrap v]
      exact funext fun j => ((j.ex.term.2 (a j)).exists.choose_spec).1
    · apply rows
      rw [rt,rI,row_wrap (.out v)]
      exact funext fun j => ((j.ex.term.2 (a j)).exists.choose_spec).2
  | @into a b f g h u v e r s =>
    have t : (coreCat C x y).Square ((inc C x y) f) ((inc C x y) g) (wrap a) (wrap b) := by
      apply squareOf
      intro j
      rw [rI,rI,row_wrap u,row_wrap v]
      exact ⟨congrFun e.1 j,congrFun e.2.1 j,congrFun e.2.2.1 j,congrFun e.2.2.2 j⟩
    have hi : Exact C (coreCat C x y) (inc C x y) := inc_ex
    apply agreeMed m.toExact n.toExact (pb h) (hi.pull h).1.1 (old _) (old _) r s t
    apply reflectFactors (hi.pull h).1.1
    intro j
    rw [rI,rI,row_wrap u,row_wrap v,row_wrap (.into f g h u v e)]
    exact ((j.ex.pull h).2 (a j) (b j) ⟨congrFun e.1 j,congrFun e.2.1 j,
      congrFun e.2.2.1 j,congrFun e.2.2.2 j⟩).exists.choose_spec

end LexAdjunction
end

open OMA.S_mo_453428 Function
noncomputable section
namespace LexAdjunction
universe u
variable {A B E : Type u} {C : LexCat A} {D : LexCat B} {L : LexCat E}

/-- The category over L whose objects are maps Hx ⟶ Kx. Its arrows are
the commuting squares built on a single arrow of L. -/
structure Pair (L : LexCat E) (D : LexCat B) where
  H : E → B
  K : E → B
  m : Exact L D H
  n : Exact L D K

namespace Pair
variable {P : Pair L D}

structure Cell (P : Pair L D) where
  e : E
  a : B
  b : B
  dom : D.Hom a (P.H (L.s e)) (P.K (L.s e))
  cod : D.Hom b (P.H (L.t e)) (P.K (L.t e))
  comm : D.c (P.H e) b = D.c a (P.K e)

theorem Cell.ext {l r : P.Cell} (e : l.e = r.e) (a : l.a = r.a) (b : l.b = r.b) :
    l = r := by
  cases l
  cases r
  dsimp only at e a b
  cases e
  cases a
  cases b
  rfl

theorem commuteId (e : E) (_h : L.s e = e) (z : B)
    (k : D.Hom z (P.H e) (P.K e)) : D.c (P.H e) z = D.c z (P.K e) := by
  rw [← k.1,← k.2,D.left,D.right]

def src (f : P.Cell) : P.Cell where
  e := L.s f.e
  a := f.a
  b := f.a
  dom := by rw [L.ss]; exact f.dom
  cod := by rw [L.ts]; exact f.dom
  comm := commuteId _ (L.ss _) _ f.dom

def dst (f : P.Cell) : P.Cell where
  e := L.t f.e
  a := f.b
  b := f.b
  dom := by rw [L.st]; exact f.cod
  cod := by rw [L.tt]; exact f.cod
  comm := commuteId _ (L.st _) _ f.cod

theorem ecomp {f g : P.Cell} (h : dst f = src g) : L.t f.e = L.s g.e :=
  congrArg Cell.e h

theorem bcomp {f g : P.Cell} (h : dst f = src g) : f.b = g.a :=
  congrArg Cell.a h

theorem mapComp {f g : E} (h : L.t f = L.s g) :
    D.t (P.H f) = D.s (P.H g) := by rw [P.m.t,h,P.m.s]

theorem kComp {f g : E} (h : L.t f = L.s g) :
    D.t (P.K f) = D.s (P.K g) := by rw [P.n.t,h,P.n.s]

theorem commComp {f g : P.Cell} (h : dst f = src g) :
    D.c (P.H (L.c f.e g.e)) g.b = D.c f.a (P.K (L.c f.e g.e)) := by
  have hm : D.t (P.H g.e) = D.s g.b := (P.m.t _).trans g.cod.1.symm
  have hn : D.t f.a = D.s (P.K f.e) := f.dom.2.trans (P.n.s _).symm
  have hr : D.t (P.H f.e) = D.s f.b := (P.m.t _).trans f.cod.1.symm
  have hl : D.t g.a = D.s (P.K g.e) := g.dom.2.trans (P.n.s _).symm
  rw [← P.m.c (ecomp h),← P.n.c (ecomp h),D.assoc (mapComp (P := P) (ecomp h)) hm,
    g.comm, ← D.assoc (hr.trans (congrArg D.s (bcomp h))) hl, ← bcomp h, f.comm,
    D.assoc hn (kComp (P := P) (ecomp h))]

def joinAux (f g : P.Cell) (h : dst f = src g) : P.Cell where
  e := L.c f.e g.e
  a := f.a
  b := g.b
  dom := by rw [L.sc (ecomp h)];exact f.dom
  cod := by rw [L.tc (ecomp h)];exact g.cod
  comm := commComp h

open Classical in
def joinC (f g : P.Cell) : P.Cell :=
  if h : dst f = src g then joinAux f g h else f

theorem je {f g : P.Cell} (h : dst f = src g) :
    (joinC f g).e = L.c f.e g.e := by rw [joinC,dif_pos h];rfl
theorem ja {f g : P.Cell} (h : dst f = src g) : (joinC f g).a = f.a := by
  rw [joinC,dif_pos h];rfl
theorem jb {f g : P.Cell} (h : dst f = src g) : (joinC f g).b = g.b := by
  rw [joinC,dif_pos h];rfl

theorem js {f g : P.Cell} (h : dst f = src g) : src (joinC f g) = src f :=
  Cell.ext ((congrArg L.s (je h)).trans (L.sc (ecomp h))) (ja h) (ja h)
theorem jt {f g : P.Cell} (h : dst f = src g) : dst (joinC f g) = dst g :=
  Cell.ext ((congrArg L.t (je h)).trans (L.tc (ecomp h))) (jb h) (jb h)

theorem source {f g : P.Cell} (h : L.s f.e = L.s g.e) (k : f.a = g.a) :
    src f = src g := Cell.ext h k k

theorem target {f g : P.Cell} (h : L.t f.e = L.t g.e) (k : f.b = g.b) :
    dst f = dst g := Cell.ext h k k

theorem link {f g : P.Cell} (h : L.t f.e = L.s g.e) (k : f.b = g.a) :
    dst f = src g := Cell.ext h k k

theorem ssC (f : P.Cell) : src (src f) = src f := Cell.ext (L.ss _) rfl rfl
theorem stC (f : P.Cell) : src (dst f) = dst f := Cell.ext (L.st _) rfl rfl
theorem tsC (f : P.Cell) : dst (src f) = src f := Cell.ext (L.ts _) rfl rfl
theorem ttC (f : P.Cell) : dst (dst f) = dst f := Cell.ext (L.tt _) rfl rfl

theorem leftC (f : P.Cell) : joinC (src f) f = f :=
  Cell.ext ((je (tsC f)).trans (L.left _)) (ja (tsC f)) (jb (tsC f))
theorem rightC (f : P.Cell) : joinC f (dst f) = f :=
  Cell.ext ((je (stC f).symm).trans (L.right _)) (ja (stC f).symm) (jb (stC f).symm)

theorem assocC {f g h : P.Cell} (a : dst f = src g) (b : dst g = src h) :
    joinC (joinC f g) h = joinC f (joinC g h) := by
  have u := (jt a).trans b
  have v := a.trans (js b).symm
  exact Cell.ext (by rw [je u,je v,je a,je b,L.assoc (ecomp a) (ecomp b)])
    (by rw [ja u,ja a,ja v]) (by rw [jb u,jb v,jb b])

/-- Limit creation in the comparison category. -/
theorem top_unique {t : E} (h : D.Terminal (P.K t)) {z : B}
    (hz : D.Hom z (P.H t) (P.K t)) {x : P.Cell} {f : E}
    (hf : L.Hom f (L.s x.e) t) :
    D.c (P.H f) z = D.c x.a (P.K f) := by
  have c : D.t (P.H f) = D.s z := by rw [P.m.t,hf.2,hz.1]
  have k : D.t x.a = D.s (P.K f) := by rw [x.dom.2,P.n.s,hf.1]
  apply (h.2 (P.H f)).unique
  · exact ⟨D.sc c,(D.tc c).trans hz.2⟩
  exact ⟨by rw [D.sc k,x.dom.1,P.m.s,hf.1],by rw [D.tc k,P.n.t,hf.2]⟩

theorem eqOfEnds {f g : P.Cell} (h : f.e = g.e) (u : src f = src g) (v : dst f = dst g) :
    f = g := Cell.ext h (by have k := congrArg Cell.a u; exact k) (by have k := congrArg Cell.b v; exact k)

end Pair
end LexAdjunction
end

open OMA.S_mo_453428 Function
noncomputable section
namespace LexAdjunction.Pair
universe u
variable {B E : Type u} {D : LexCat B} {L : LexCat E} {P : Pair L D}

def Sq (f g p q : P.Cell) : Prop :=
  src p = src q ∧ dst p = src f ∧ dst q = src g ∧ joinC p f = joinC q g

theorem downSq {f g p q : P.Cell} (h : Sq f g p q) : L.Square f.e g.e p.e q.e :=
  ⟨congrArg Cell.e h.1,ecomp h.2.1,ecomp h.2.2.1,
    (je h.2.1).symm.trans ((congrArg Cell.e h.2.2.2).trans (je h.2.2.1))⟩

theorem upSq {f g p q : P.Cell} (h : L.Square f.e g.e p.e q.e)
    (e : dst f = dst g) (s : p.a = q.a) (u : p.b = f.a) (v : q.b = g.a) :
    Sq f g p q := by
  have a := link h.2.1 u
  have b := link h.2.2.1 v
  have z : f.b = g.b := by have ee := congrArg Cell.b e; exact ee
  exact ⟨source h.1 s,a,b,Cell.ext (by rw [je a,je b,h.2.2.2])
    (by rw [ja a,ja b,s]) (by rw [jb a,jb b,z])⟩

theorem pull_ext {X : LexCat B} {f g p q a b : B}
    (h : X.Pullback f g p q) (s : X.s a = X.s b)
    (t : X.t a = X.s p) (t' : X.t b = X.s p)
    (u : X.c a p = X.c b p) (v : X.c a q = X.c b q) : a = b := by
  obtain ⟨r,i,j,k⟩ := h.1
  have w : X.Square f g (X.c a p) (X.c a q) :=
    ⟨(X.sc t).trans (X.sc (t.trans r)).symm,(X.tc t).trans i,
      (X.tc (t.trans r)).trans j,by rw [X.assoc t i,X.assoc (t.trans r) j,k]⟩
  exact (h.2 _ _ w).unique ⟨⟨(X.sc t).symm,t⟩,rfl,rfl⟩
    ⟨⟨s.symm.trans (X.sc t).symm,t'⟩,u.symm,v.symm⟩

/-- Extend a cone's two components along the image pullback. -/
theorem spanSq {f g : P.Cell} {p q : E} (e : dst f = dst g)
    (h : L.Square f.e g.e p q) :
    D.Square (P.K f.e) (P.K g.e) (D.c (P.H p) f.a) (D.c (P.H q) g.a) := by
  have a : D.t (P.H p) = D.s f.a := by rw [P.m.t,h.2.1,f.dom.1]
  have b : D.t (P.H q) = D.s g.a := by rw [P.m.t,h.2.2.1,g.dom.1]
  have i : D.t f.a = D.s (P.K f.e) := by rw [f.dom.2,P.n.s]
  have j : D.t g.a = D.s (P.K g.e) := by rw [g.dom.2,P.n.s]
  have k : D.t (P.H f.e) = D.s f.b := by rw [P.m.t,f.cod.1]
  have l : D.t (P.H g.e) = D.s g.b := by rw [P.m.t,g.cod.1]
  have z : f.b = g.b := by have ee := congrArg Cell.b e; exact ee
  exact ⟨by rw [D.sc a,D.sc b,P.m.s,P.m.s,h.1], (D.tc a).trans i,(D.tc b).trans j,
    by rw [D.assoc a i,D.assoc b j,← f.comm,← g.comm,← D.assoc (mapComp (P:=P) h.2.1) k,
      ← D.assoc (mapComp (P:=P) h.2.2.1) l,P.m.c h.2.1,P.m.c h.2.2.1,h.2.2.2,z]⟩

theorem span {f g : P.Cell} {p q : E} (e : dst f = dst g)
    (h : L.Square f.e g.e p q)
    (t : D.Pullback (P.K f.e) (P.K g.e) (P.K p) (P.K q)) :
    ∃ p' q' : P.Cell, p'.e = p ∧ q'.e = q ∧ Sq f g p' q' := by
  obtain ⟨w,hw⟩ := (t.2 _ _ (spanSq e h)).exists
  have a : D.t (P.H p) = D.s f.a := by rw [P.m.t,h.2.1,f.dom.1]
  have z : D.Hom w (P.H (L.s p)) (P.K (L.s p)) :=
    ⟨by rw [hw.1.1,D.sc a,P.m.s],hw.1.2.trans (P.n.s _)⟩
  let p' : P.Cell := ⟨p,w,f.a,z,by rw [h.2.1];exact f.dom,hw.2.1.symm⟩
  let q' : P.Cell := ⟨q,w,g.a,by rw [← h.1];exact z,by rw [h.2.2.1];exact g.dom,hw.2.2.symm⟩
  exact ⟨p',q',rfl,rfl,upSq h e rfl rfl rfl⟩

theorem sameSpan {f g p q a b : P.Cell} (h : Sq f g p q) (k : Sq f g a b)
    (u : p.e = a.e) (v : q.e = b.e)
    (t : D.Pullback (P.K f.e) (P.K g.e) (P.K p.e) (P.K q.e)) :
    p = a ∧ q = b := by
  have i : p.b = a.b := (bcomp h.2.1).trans (bcomp k.2.1).symm
  have j : q.b = b.b := (bcomp h.2.2.1).trans (bcomp k.2.2.1).symm
  have r : p.a = q.a := by have ee := congrArg Cell.a h.1; exact ee
  have s : a.a = b.a := by have ee := congrArg Cell.a k.1; exact ee
  have x : p.a = a.a := by
    apply pull_ext t
    · rw [p.dom.1,a.dom.1,u]
    · rw [p.dom.2,P.n.s]
    · rw [a.dom.2,P.n.s,u]
    · rw [← p.comm,u,i,a.comm]
    · rw [r,s,← q.comm,v,j,b.comm]
  exact ⟨Cell.ext u x i,Cell.ext v (r.symm.trans (x.trans s)) j⟩

theorem lift_leg {w : E} {a p : P.Cell} (h : L.t w = L.s p.e)
    (k : L.c w p.e = a.e) (s : a.b = p.b) :
    D.c (D.c (P.H w) p.a) (P.K p.e) = D.c a.a (P.K a.e) := by
  have j : D.t (P.H w) = D.s p.a := by rw [P.m.t,h,p.dom.1]
  have i : D.t p.a = D.s (P.K p.e) := by rw [p.dom.2,P.n.s]
  have r : D.t (P.H p.e) = D.s p.b := by rw [P.m.t,p.cod.1]
  rw [D.assoc j i,← p.comm,← D.assoc (mapComp (P:=P) h) r,P.m.c h,k,← s,a.comm]

theorem lift_comm {f g p q a b : P.Cell} {w : E} (h : Sq f g p q) (k : Sq f g a b)
    (t : D.Pullback (P.K f.e) (P.K g.e) (P.K p.e) (P.K q.e))
    (l : L.Factors p.e q.e a.e b.e w) :
    D.c (P.H w) p.a = D.c a.a (P.K w) := by
  have i : D.t (P.H w) = D.s p.a := by rw [P.m.t,l.1.2,p.dom.1]
  have j : D.t a.a = D.s (P.K w) := by rw [a.dom.2,P.n.s,l.1.1]
  have r : p.a = q.a := by have ee := congrArg Cell.a h.1; exact ee
  have s : a.a = b.a := by have ee := congrArg Cell.a k.1; exact ee
  have d := l.1.2.trans (downSq h).1
  apply pull_ext t
  · rw [D.sc i,D.sc j,P.m.s,l.1.1,a.dom.1]
  · rw [D.tc i,p.dom.2,P.n.s]
  · rw [D.tc j,P.n.t,l.1.2,P.n.s]
  · rw [lift_leg (P:=P) (a:=a) l.1.2 l.2.1 ((bcomp k.2.1).trans (bcomp h.2.1).symm),
      D.assoc j (kComp (P:=P) l.1.2),P.n.c l.1.2,l.2.1]
  · rw [r,lift_leg (P:=P) (a:=b) d l.2.2 ((bcomp k.2.2.1).trans (bcomp h.2.2.1).symm),
      D.assoc j (kComp (P:=P) d),P.n.c d,l.2.2,s]

end LexAdjunction.Pair
end

open OMA.S_mo_453428 Function
noncomputable section
namespace LexAdjunction.Pair
universe u
variable {B E : Type u} {D : LexCat B} {L : LexCat E} {P : Pair L D}

def Fac (p q a b w : P.Cell) : Prop :=
  (src w = src a ∧ dst w = src p) ∧ joinC w p = a ∧ joinC w q = b

theorem downFac {f g p q a b w : P.Cell} (h : Sq f g p q) (l : Fac p q a b w) :
    L.Factors p.e q.e a.e b.e w.e :=
  ⟨⟨congrArg Cell.e l.1.1,ecomp l.1.2⟩,
    (je l.1.2).symm.trans (congrArg Cell.e l.2.1),
    (je (l.1.2.trans h.1)).symm.trans (congrArg Cell.e l.2.2)⟩

theorem upFac {f g p q a b : P.Cell} {w : E} (h : Sq f g p q) (k : Sq f g a b)
    (t : D.Pullback (P.K f.e) (P.K g.e) (P.K p.e) (P.K q.e))
    (l : L.Factors p.e q.e a.e b.e w) :
    ∃ w' : P.Cell, w'.e = w ∧ Fac p q a b w' := by
  let r : P.Cell := ⟨w,a.a,p.a,by rw [l.1.1];exact a.dom,by rw [l.1.2];exact p.dom,
    lift_comm h k t l⟩
  have u : dst r = src p := link l.1.2 rfl
  have v := u.trans h.1
  have e : a.a = b.a := by have i := congrArg Cell.a k.1;exact i
  exact ⟨r,rfl,⟨source l.1.1 rfl,u⟩,Cell.ext ((je u).trans l.2.1) (ja u)
    ((jb u).trans ((bcomp h.2.1).trans (bcomp k.2.1).symm)),
    Cell.ext ((je v).trans l.2.2) ((ja v).trans e)
    ((jb v).trans ((bcomp h.2.2.1).trans (bcomp k.2.2.1).symm))⟩

theorem pb_create {f g p q : P.Cell} (h : Sq f g p q)
    (r : L.Pullback f.e g.e p.e q.e)
    (t : D.Pullback (P.K f.e) (P.K g.e) (P.K p.e) (P.K q.e))
    (a b : P.Cell) (k : Sq f g a b) : ∃! w, Fac p q a b w := by
  obtain ⟨w,l,j⟩ := r.2 _ _ (downSq k)
  obtain ⟨w',e,m⟩ := upFac h k t l
  refine ⟨w',m,fun v z => eqOfEnds ?_ (z.1.1.trans m.1.1.symm) (z.1.2.trans m.1.2.symm)⟩
  exact (j v.e (downFac h z)).trans e.symm

def Term (z : P.Cell) : Prop :=
  src z = z ∧ ∀ y : P.Cell, ∃! f : P.Cell, src f = src y ∧ dst f = z

theorem top_create {z : P.Cell} (e : src z = z) (h : L.Terminal z.e)
    (t : D.Terminal (P.K z.e)) : Term z := by
  have hz : D.Hom z.a (P.H z.e) (P.K z.e) := by
    have i := z.dom; rw [h.1] at i;exact i
  refine ⟨e,fun y => ?_⟩
  obtain ⟨w,l,j⟩ := h.2 y.e
  let r : P.Cell := ⟨w,y.a,z.a,by rw [l.1];exact y.dom,by rw [l.2];exact hz,
    top_unique t hz l⟩
  have u : src r = src y := source l.1 rfl
  have v : dst r = z := (link (l.2.trans h.1.symm) rfl).trans e
  refine ⟨r,⟨u,v⟩,fun f a => eqOfEnds ?_ (a.1.trans u.symm) (a.2.trans v.symm)⟩
  exact j f.e ⟨congrArg Cell.e a.1,congrArg Cell.e a.2⟩

theorem top_exists (P : Pair L D) : ∃ z : P.Cell, z.e = L.one ∧ src z = z := by
  obtain ⟨a,h⟩ := (P.n.term.2 (P.H L.one)).exists
  have k : D.Hom a (P.H L.one) (P.K L.one) :=
    ⟨h.1.trans ((P.m.s _).trans (congrArg P.H L.term.1)),h.2⟩
  have t : L.t L.one = L.one := by simpa only [L.term.1] using L.ts L.one
  let z : P.Cell := ⟨L.one,a,a,by rw [L.term.1];exact k,by rw [t];exact k,
    commuteId _ L.term.1 _ k⟩
  exact ⟨z,rfl,Cell.ext L.term.1 rfl rfl⟩

end LexAdjunction.Pair
end

open OMA.S_mo_453428 Function
noncomputable section
namespace LexAdjunction.Pair
universe u
variable {B E : Type u} {D : LexCat B} {L : LexCat E} {P : Pair L D}

/-- Choose the comparisons over the *chosen* limits of L. -/
def top (P : Pair L D) : P.Cell := (top_exists P).choose

theorem top_e (P : Pair L D) : (top P).e = L.one := (top_exists P).choose_spec.1

theorem terminal (P : Pair L D) : Term (top P) :=
  top_create (top_exists P).choose_spec.2 (by rw [top_e];exact L.term)
    (by rw [top_e];exact P.n.term)

theorem forks (f g : P.Cell) : ∃ r : P.Cell × P.Cell, dst f = dst g →
    r.1.e = L.p f.e g.e ∧ r.2.e = L.q f.e g.e ∧ Sq f g r.1 r.2 := by
  by_cases h : dst f = dst g
  · have e : L.t f.e = L.t g.e := congrArg Cell.e h
    obtain ⟨p,q,a,b,c⟩ := span h (L.pull e).1 (P.n.pull e)
    exact ⟨(p,q),fun _ => ⟨a,b,c⟩⟩
  exact ⟨(f,g),fun e => (h e).elim⟩

def fstC (f g : P.Cell) := (forks f g).choose.1
def sndC (f g : P.Cell) := (forks f g).choose.2

theorem fork {f g : P.Cell} (h : dst f = dst g) :
    (fstC f g).e = L.p f.e g.e ∧ (sndC f g).e = L.q f.e g.e ∧ Sq f g (fstC f g) (sndC f g) :=
  (forks f g).choose_spec h

theorem kernel {f g : P.Cell} (h : dst f = dst g) (a b : P.Cell) (k : Sq f g a b) :
    ∃! w, Fac (fstC f g) (sndC f g) a b w := by
  have e : L.t f.e = L.t g.e := congrArg Cell.e h
  obtain ⟨u,v,r⟩ := fork h
  exact pb_create r (by rw [u,v];exact L.pull e) (by rw [u,v];exact P.n.pull e) a b k

open Classical in
def liftC (f g a b : P.Cell) : P.Cell :=
  if h : dst f = dst g ∧ Sq f g a b then (kernel h.1 a b h.2).exists.choose else a

def cellCat (P : Pair L D) : LexCat P.Cell where
  s := src
  t := dst
  c := joinC
  one := top P
  bang f := ((terminal P).2 f).exists.choose
  p := fstC
  q := sndC
  lift := liftC
  ss := ssC
  st := stC
  ts := tsC
  tt := ttC
  sc := js
  tc := jt
  left := leftC
  right := rightC
  assoc := assocC
  term := terminal P
  endMap f := ((terminal P).2 f).exists.choose_spec
  pull h := ⟨(fork h).2.2,kernel h⟩
  med {f g a b} h k := by
    change Fac (fstC f g) (sndC f g) a b (liftC f g a b)
    have e : dst f = dst g ∧ Sq f g a b := ⟨h,k⟩
    rw [liftC,dif_pos e]
    exact (kernel e.1 a b e.2).exists.choose_spec

theorem strict_proj (P : Pair L D) : Strict (cellCat P) L Cell.e := by
  refine ⟨⟨fun _ => rfl,fun _ => rfl,fun h => (je h).symm,?_,?_⟩,top_e P,
    fun h => (fork h).1,fun h => (fork h).2.1⟩
  · change L.Terminal (top P).e
    rw [top_e];exact L.term
  intro f g h
  change L.Pullback f.e g.e (fstC f g).e (sndC f g).e
  rw [(fork h).1,(fork h).2.1]
  exact L.pull (congrArg Cell.e h)

end LexAdjunction.Pair
end

open OMA.S_mo_453428 Function
noncomputable section
namespace LexAdjunction
universe u
variable {A B E : Type u} {C : LexCat A} {D : LexCat B} {L : LexCat E}
  {H : E → B}

/-- An exact functor carries all terminal cones and pullback cones to
limits, including those different from the specified choices. -/
theorem terminal_map (m : Exact L D H) {t : E} (h : L.Terminal t) :
    D.Terminal (H t) := by
  obtain ⟨j,hj⟩ := (L.term.2 t).exists
  obtain ⟨k,hk⟩ := (h.2 L.one).exists
  have a := hj.2.trans (L.term.1.symm.trans hk.1.symm)
  have tt : L.t t = t := by simpa only [h.1] using L.ts t
  have e : L.c j k = t := (h.2 t).unique ⟨(L.sc a).trans hj.1,(L.tc a).trans hk.2⟩ ⟨rfl,tt⟩
  have r : D.s (H j) = H t := by rw [m.s,hj.1,h.1]
  have s : D.s (H k) = H L.one := by rw [m.s,hk.1,L.term.1]
  have v : D.t (H j) = H L.one := by rw [m.t,hj.2]
  refine ⟨by rw [m.s,h.1],fun y => ?_⟩
  obtain ⟨w,l,o⟩ := m.term.2 y
  have u := l.2.trans s.symm
  refine ⟨D.c w (H k),⟨(D.sc u).trans l.1,by rw [D.tc u,m.t,hk.2]⟩,fun z b => ?_⟩
  have p := b.2.trans r.symm
  have i := o (D.c z (H j)) ⟨(D.sc p).trans b.1,(D.tc p).trans v⟩
  rw [← i,D.assoc p (v.trans s.symm),m.c a,e,← b.2,D.right]

theorem chainFac {p q a b w l r j : E} (_s : L.s l = L.s r)
    (h : L.Factors l r a b w) (k : L.Factors p q l r j) (t : L.s p = L.s q) :
    L.Factors p q a b (L.c w j) := by
  have u := h.1.2.trans k.1.1.symm
  exact ⟨⟨(L.sc u).trans h.1.1,(L.tc u).trans k.1.2⟩,
    by rw [L.assoc u k.1.2,k.2.1,h.2.1],
    by rw [L.assoc u (k.1.2.trans t),k.2.2,h.2.2]⟩

theorem pull_map (m : Exact L D H) {f g p q : E} (e : L.t f = L.t g)
    (h : L.Pullback f g p q) : D.Pullback (H f) (H g) (H p) (H q) := by
  have r := L.pull e
  obtain ⟨j,hj⟩ := (r.2 _ _ h.1).exists
  obtain ⟨k,hk⟩ := (h.2 _ _ r.1).exists
  have a := hj.1.2.trans hk.1.1.symm
  have iden : L.Factors p q p q (L.s p) :=
    ⟨⟨L.ss _,L.ts _⟩,L.left _,by rw [h.1.1,L.left]⟩
  have inv := (h.2 _ _ h.1).unique (chainFac r.1.1 hj hk h.1.1) iden
  have i := mapFac m r.1.1 hj
  have o := mapFac m h.1.1 hk
  have z := m.pull e
  have t := mapSq m h.1
  refine ⟨t,fun b c sq => ?_⟩
  obtain ⟨w,l,y⟩ := z.2 b c sq
  refine ⟨D.c w (H k),chainFac z.1.1 l o t.1,fun d v => ?_⟩
  have x := y _ (chainFac t.1 v i z.1.1)
  rw [← x,D.assoc (v.1.2.trans i.1.1.symm) (i.1.2.trans o.1.1.symm),m.c a,inv,
    ← m.s,← v.1.2,D.right]

theorem compExact {F : A → E} (n : Exact L D H) (m : Exact C L F) :
    Exact C D (H ∘ F) where
  s a := (n.s _).trans (congrArg H (m.s a))
  t a := (n.t _).trans (congrArg H (m.t a))
  c h := (n.c ((m.t _).trans ((congrArg F h).trans (m.s _).symm))).trans
    (congrArg H (m.c h))
  term := terminal_map n m.term
  pull h := pull_map n ((m.t _).trans ((congrArg F h).trans (m.t _).symm)) (m.pull h)

theorem compStrict {F : A → E} (n : Strict L D H) (m : Strict C L F) :
    Strict C D (H ∘ F) where
  toExact := compExact n.toExact m.toExact
  one := (congrArg H m.one).trans n.one
  p h := (congrArg H (m.p h)).trans (n.p ((m.t _).trans ((congrArg F h).trans (m.t _).symm)))
  q h := (congrArg H (m.q h)).trans (n.q ((m.t _).trans ((congrArg F h).trans (m.t _).symm)))

theorem strict_id (L : LexCat E) : Strict L L id :=
  ⟨⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,L.term,fun h => L.pull h⟩,
    rfl,fun _ => rfl,fun _ => rfl⟩

end LexAdjunction
end

open OMA.S_mo_453428 Function
noncomputable section
namespace LexAdjunction.Pair
universe u
variable {A B E : Type u} {C : LexCat A} {D : LexCat B} {L : LexCat E}
  {P : Pair L D} {I : A → E} {α : A → B}

/-- A natural transformation on a diagram gives a lift of that diagram. -/
def sectionMap (m : Exact C L I) (a : NatMap C D (P.H ∘ I) (P.K ∘ I) α) (x : A) :
    P.Cell where
  e := I x
  a := α x
  b := α (C.t x)
  dom := by rw [m.s]; exact a.2.1 x
  cod := by
    rw [m.t]
    have e := a.2.1 (C.t x)
    rw [C.st] at e
    exact e
  comm := a.2.2 x

theorem secS (m : Exact C L I) (a : NatMap C D (P.H ∘ I) (P.K ∘ I) α) (x : A) :
    src (sectionMap m a x) = sectionMap m a (C.s x) :=
  Cell.ext (m.s x) (a.1 x).symm (by change α x = α (C.t (C.s x));rw [C.ts,a.1])

theorem secT (m : Exact C L I) (a : NatMap C D (P.H ∘ I) (P.K ∘ I) α) (x : A) :
    dst (sectionMap m a x) = sectionMap m a (C.t x) :=
  Cell.ext (m.t x) rfl (by change α (C.t x) = α (C.t (C.t x));rw [C.tt])

theorem secC (m : Exact C L I) (a : NatMap C D (P.H ∘ I) (P.K ∘ I) α)
    {x y : A} (h : C.t x = C.s y) :
    joinC (sectionMap m a x) (sectionMap m a y) = sectionMap m a (C.c x y) := by
  have j := (secT m a x).trans ((congrArg (sectionMap m a) h).trans (secS m a y).symm)
  exact Cell.ext ((je j).trans (m.c h)) ((ja j).trans ((a.1 x).symm.trans ((congrArg α (C.sc h).symm).trans (a.1 _)))) ((jb j).trans (congrArg α (C.tc h).symm))

theorem secSq (m : Exact C L I) (a : NatMap C D (P.H ∘ I) (P.K ∘ I) α)
    {f g p q : A} (s : C.Square f g p q) :
    Sq (sectionMap m a f) (sectionMap m a g) (sectionMap m a p) (sectionMap m a q) :=
  ⟨by rw [secS,secS,s.1],by rw [secT,secS,s.2.1],by rw [secT,secS,s.2.2.1],
    by rw [secC m a s.2.1,secC m a s.2.2.1,s.2.2.2]⟩

theorem sectionExact (m : Exact C L I) (a : NatMap C D (P.H ∘ I) (P.K ∘ I) α) :
    Exact C (cellCat P) (sectionMap m a) := by
  have k := compExact P.n m
  refine ⟨secS m a,secT m a,fun h => secC m a h,?_,?_⟩
  · exact top_create ((secS m a C.one).trans (congrArg (sectionMap m a) C.term.1))
      m.term k.term
  intro f g h
  have hs := secSq m a (C.pull h).1
  exact ⟨hs,pb_create hs (m.pull h) (k.pull h)⟩

theorem sameTop {z : P.Cell} (e : z.e = L.one) (h : src z = z) : z = top P := by
  have e' := e.trans (top_e P).symm
  have u : ∀ y : P.Cell, y.e = L.one → D.Hom y.a (D.s (P.H L.one)) (P.K L.one) := by
    intro y g
    have a := y.dom
    rw [g,L.term.1] at a
    rw [P.m.s,L.term.1];exact a
  have i := (P.n.term.2 _).unique (u z e) (u _ (top_e P))
  exact h.symm.trans ((Cell.ext (congrArg L.s e') i i : src z = src (top P)).trans (terminal P).1)

theorem sectionStrict (m : Strict C L I) (a : NatMap C D (P.H ∘ I) (P.K ∘ I) α) :
    Strict C (cellCat P) (sectionMap m.toExact a) := by
  let F := sectionMap m.toExact a
  have k := sectionExact m.toExact a
  have v : ∀ {f g}, C.t f = C.t g →
      F (C.p f g) = fstC (F f) (F g) ∧ F (C.q f g) = sndC (F f) (F g) := by
    intro f g h
    have e : dst (F f) = dst (F g) :=
      (k.t f).trans ((congrArg F h).trans (k.t g).symm)
    obtain ⟨u,w,t⟩ := fork e
    exact sameSpan (secSq m.toExact a (C.pull h).1) t ((m.p h).trans u.symm)
      ((m.q h).trans w.symm) ((compExact P.n m.toExact).pull h)
  exact ⟨k,sameTop m.one ((k.s _).trans (congrArg F C.term.1)),fun h => (v h).1,fun h => (v h).2⟩

end LexAdjunction.Pair
end

open OMA.S_mo_453428 Function
noncomputable section
namespace LexAdjunction
universe u
variable {A B E : Type u} {C : LexCat A} {D : LexCat B} {x y : A}

theorem unique_on_generators {F G : Core C x y → B}
    (m : Strict (coreCat C x y) D F) (n : Strict (coreCat C x y) D G)
    (old : ∀ a, F ((inc C x y) a) = G ((inc C x y) a)) (new : F (edge C x y) = G (edge C x y)) : F = G :=
  let k := compExact m.toExact inc_ex
  strict_unique m n old new k.term (fun h => k.pull h)

open Pair

theorem adjoin_nat (hx : C.s x = x) (hy : C.s y = y) (P : Pair (coreCat C x y) D) (a : A → B)
    (α : NatMap C D (P.H ∘ (inc C x y)) (P.K ∘ (inc C x y)) a)
    (e : D.c (P.H (edge C x y)) (a y) = D.c (a x) (P.K (edge C x y))) :
    ∃! b, NatMap (coreCat C x y) D P.H P.K b ∧ b ∘ (inc C x y) = a := by
  let F := sectionMap (P := P) inc_ex α
  have m : Exact C (cellCat P) F := sectionExact inc_ex α
  have u : (coreCat C x y).s (edge C x y) = (inc C x y) x := edge_ok.1
  have v : (coreCat C x y).t (edge C x y) = (inc C x y) y := edge_ok.2
  have d : ∀ z, C.s z = z → D.Hom (a z) (P.H ((inc C x y) z)) (P.K ((inc C x y) z)) := by
    intro z hz
    have l := α.2.1 z
    rw [hz] at l
    exact l
  have tx : C.t x = x := by simpa only [hx] using C.ts x
  have ty : C.t y = y := by simpa only [hy] using C.ts y
  let h : P.Cell := ⟨(edge C x y),a x,a y,by rw [u];exact d x hx,by rw [v];exact d y hy,e⟩
  have h0 : (cellCat P).Hom h (F x) (F y) := by
    refine ⟨Cell.ext u rfl ?_,Cell.ext v rfl ?_⟩
    · change a x = a (C.t x)
      rw [tx]
    change a y = a (C.t y)
    rw [ty]
  obtain ⟨J,mJ,res,gen⟩ := extends_strict F h m h0
  have old : ∀ z, J ((inc C x y) z) = F z := congrFun res
  have proj : Cell.e ∘ J = id := by
    refine unique_on_generators (compStrict (strict_proj P) mJ) (strict_id (coreCat C x y)) ?_ ?_
    · intro z;exact congrArg Cell.e (old z)
    exact congrArg Cell.e gen
  have pe : ∀ z, (J z).e = z := congrFun proj
  let b := fun z => (J z).a
  have bs : ∀ z, b ((coreCat C x y).s z) = b z := fun z => by have e₁ := congrArg Cell.a (mJ.s z).symm; exact e₁
  have bt : ∀ z, b ((coreCat C x y).t z) = (J z).b := fun z => congrArg Cell.a (mJ.t z).symm
  refine ⟨b,⟨⟨bs,?_,?_⟩,funext fun z => congrArg Cell.a (old z)⟩,?_⟩
  · intro z;have l := (J z).dom; rw [pe] at l;exact l
  · intro z;have l := (J z).comm; rw [pe,← bt] at l;exact l
  intro c hc
  let G := sectionMap (P := P) (strict_id (coreCat C x y)).toExact hc.1
  have n : Strict (coreCat C x y) (cellCat P) G := sectionStrict (strict_id (coreCat C x y)) hc.1
  have ca : ∀ z, c ((inc C x y) z) = a z := congrFun hc.2
  have l : G = J := by
    refine unique_on_generators n mJ ?_ ?_
    · intro z
      rw [old]
      refine Cell.ext rfl (ca z) ?_
      change c ((coreCat C x y).t ((inc C x y) z)) = a (C.t z)
      rw [inc_ex.t,ca]
    rw [gen]
    refine Cell.ext rfl ?_ ?_
    · change c (edge C x y) = a x
      rw [← hc.1.1 (edge C x y),u,ca]
    change c ((coreCat C x y).t (edge C x y)) = a y
    rw [v,ca]
  exact funext fun z => congrArg Cell.a (congrFun l z)

end LexAdjunction

open LexAdjunction

theorem OMA.solution : type_of% @OMA.S_mo_453428.main := by
  intro A C x y hx hy
  refine ⟨Core C x y,coreCat C x y,inc C x y,edge C x y,inc_ex,edge_ok,?_,?_⟩
  · intro B D F h m a
    obtain ⟨H,n,u,v⟩ := extends_strict F h m a
    exact ⟨H,n.toExact,u,v⟩
  intro B D H K m n a α e
  exact adjoin_nat hx hy ⟨H,K,m,n⟩ a α e
end
