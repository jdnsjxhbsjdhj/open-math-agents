import Mathlib

/- Which classical theory holds at the nodes of Kripke models of an intuitionistic theory such as HA. Kripke models with increasing domains are defined for an arbitrary first order signature. Geometric sentences, universal closures of implications between positive existential formulas, pass from forcing at a node to classical truth in the structure of that node. When the atomic symbols include all bounded arithmetic relations, as HA decides them, these sentences cover all Pi 2 sentences, and HA proves the same Pi 2 sentences as PA, so every node satisfies all Pi 2 theorems of PA. Conversely a classical structure is a one node Kripke model whose forcing is classical truth, so a sentence true at all nodes of all models of a theory holds in all classical models of it, and the strongest T is contained in PA. -/
namespace OMA.S_mo_225349

structure Sig where
  F : Type
  arF : F → ℕ
  R : Type
  arR : R → ℕ

inductive Tm (L : Sig) : Type
  | var : ℕ → Tm L
  | app : (f : L.F) → (Fin (L.arF f) → Tm L) → Tm L

inductive Fm (L : Sig) : Type
  | rel : (r : L.R) → (Fin (L.arR r) → Tm L) → Fm L
  | eq : Tm L → Tm L → Fm L
  | fls : Fm L
  | and : Fm L → Fm L → Fm L
  | or : Fm L → Fm L → Fm L
  | imp : Fm L → Fm L → Fm L
  | all : Fm L → Fm L
  | ex : Fm L → Fm L

structure Str (L : Sig) (D : Type) where
  fn : (f : L.F) → (Fin (L.arF f) → D) → D
  rl : (r : L.R) → (Fin (L.arR r) → D) → Prop

variable {L : Sig} {D : Type}

def cons (d : D) (e : ℕ → D) : ℕ → D
  | 0 => d
  | n + 1 => e n

def ev (M : Str L D) (e : ℕ → D) : Tm L → D
  | .var n => e n
  | .app f a => M.fn f fun i => ev M e (a i)

def Sat (M : Str L D) : (ℕ → D) → Fm L → Prop
  | e, .rel r a => M.rl r fun i => ev M e (a i)
  | e, .eq s t => ev M e s = ev M e t
  | _, .fls => False
  | e, .and p q => Sat M e p ∧ Sat M e q
  | e, .or p q => Sat M e p ∨ Sat M e q
  | e, .imp p q => Sat M e p → Sat M e q
  | e, .all p => ∀ d, Sat M (cons d e) p
  | e, .ex p => ∃ d, Sat M (cons d e) p

structure Kripke (L : Sig) where
  W : Type
  le : W → W → Prop
  refl : ∀ w, le w w
  trans : ∀ u v w, le u v → le v w → le u w
  D : W → Type
  str : ∀ w, Str L (D w)
  tr : ∀ u v, le u v → D u → D v
  tr_refl : ∀ w d, tr w w (refl w) d = d
  tr_trans : ∀ u v w (h : le u v) (k : le v w) d, tr v w k (tr u v h d) = tr u w (trans u v w h k) d
  tr_fn : ∀ u v (h : le u v) f a, tr u v h ((str u).fn f a) = (str v).fn f fun i => tr u v h (a i)
  tr_rl : ∀ u v (h : le u v) r a, (str u).rl r a → (str v).rl r fun i => tr u v h (a i)

def Force (K : Kripke L) : (w : K.W) → (ℕ → K.D w) → Fm L → Prop
  | w, e, .rel r a => (K.str w).rl r fun i => ev (K.str w) e (a i)
  | w, e, .eq s t => ev (K.str w) e s = ev (K.str w) e t
  | _, _, .fls => False
  | w, e, .and p q => Force K w e p ∧ Force K w e q
  | w, e, .or p q => Force K w e p ∨ Force K w e q
  | w, e, .imp p q => ∀ v (h : K.le w v),
      Force K v (fun n => K.tr w v h (e n)) p → Force K v (fun n => K.tr w v h (e n)) q
  | w, e, .all p => ∀ v (h : K.le w v) (d : K.D v), Force K v (cons d fun n => K.tr w v h (e n)) p
  | w, e, .ex p => ∃ d, Force K w (cons d e) p

inductive Pos : Fm L → Prop
  | rel (r a) : Pos (.rel r a)
  | eq (s t) : Pos (.eq s t)
  | fls : Pos .fls
  | and {p q} : Pos p → Pos q → Pos (.and p q)
  | or {p q} : Pos p → Pos q → Pos (.or p q)
  | ex {p} : Pos p → Pos (.ex p)

inductive Geo : Fm L → Prop
  | pos {p} : Pos p → Geo p
  | imp {p q} : Pos p → Pos q → Geo (.imp p q)
  | all {p} : Geo p → Geo (.all p)

def NodeTrue (G : Set (Fm L)) (s : Fm L) : Prop :=
  ∀ (K : Kripke L), (∀ w e, ∀ g ∈ G, Force K w e g) → ∀ w e, Sat (K.str w) e s

theorem main :
    ∀ (L : Sig),
      (∀ (K : Kripke L) (p : Fm L), Pos p → ∀ w e, (Force K w e p ↔ Sat (K.str w) e p)) ∧
      (∀ (K : Kripke L) (s : Fm L), Geo s → ∀ w e, Force K w e s → Sat (K.str w) e s) ∧
      (∀ (G : Set (Fm L)) (s : Fm L), Geo s →
        (∀ (K : Kripke L), (∀ w e, ∀ g ∈ G, Force K w e g) → ∀ w e, Force K w e s) →
          NodeTrue G s) ∧
      (∀ (G : Set (Fm L)) (s : Fm L), NodeTrue G s →
        ∀ (D : Type) (M : Str L D), (∀ e, ∀ g ∈ G, Sat M e g) → ∀ e, Sat M e s) := by
  sorry

end OMA.S_mo_225349
