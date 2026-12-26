import Mathlib

/-!
# A cap product for group-equivariant sheaf cohomology

Source: https://mathoverflow.net/questions/452597

The post asks for a natural homology H_r(X, G, F) for a G-equivariant sheaf F on X with a cap product H^n(X, G, F) x H_r(X, G, F) -> H_(r-n)(X, G, F), and for a kind of
G-equivariant sheaf Tor.

Construction. Let U_i, i in I, be a cover of X that is permuted by G. Cohomology is computed by G-invariant Cech cochains with values F(U_(i_0) ∩ ... ∩ U_(i_n)). The homology is computed by
Cech chains with values in sections with support in U_(i_0) ∩ ... ∩ U_(i_r) (compact supports, for X locally compact), which are covariant for inclusions, and we take G-coinvariants. This is a
Borel-Moore type homology with G-equivariance built in. If G permutes I freely (replace I by I x G), invariants and coinvariants compute the derived functors for a fine enough cover, and for X a point this is group
cohomology and group homology with the usual cap product.

Sheaves are given as sheaves of functions with values in a G-module A (such as the structure sheaf of a variety and its submodules), and the coefficients are paired by an equivariant biadditive map A x B -> C
that multiplies sections of F over W and sections of E with support in W to sections of E' with support in W. The case of the post is F = E = E' = a sheaf of rings, or E = E' a module over it.

Theorem. The formula (phi ∩ c)(i_n, ..., i_(n+s)) = sum over (i_0, ..., i_(n+s)) of phi(i_0, ..., i_n) c(i_0, ..., i_(n+s)) induces a well defined biadditive cap product H^n x H_(n+s) -> H_s, because
d(phi ∩ c) = (-1)^n (phi ∩ dc - (d phi) ∩ c). Tuples of indices are written as lists.
-/

open Pointwise

noncomputable section

namespace OMA.S_mo_452597

/-- The data: a cover permuted by G, a sheaf F of A-valued functions, cosheaves E and E' of functions with supports, and a pairing. -/
structure Setting (G X I A B C : Type) [Group G] [MulAction G X] [MulAction G I] [AddCommGroup A] [DistribMulAction G A]
    [AddCommGroup B] [DistribMulAction G B] [AddCommGroup C] [DistribMulAction G C] where
  /-- the cover -/
  U : I → Set X
  U_smul : ∀ (g : G) i, U (g • i) = g • U i
  /-- functions on X whose restriction to W is a section of F over W -/
  F : Set X → AddSubgroup (X → A)
  F_res : ∀ V W, V ⊆ W → F W ≤ F V
  /-- sections of E with support in W -/
  E : Set X → AddSubgroup (X → B)
  E_supp : ∀ W, ∀ e ∈ E W, ∀ x ∉ W, e x = 0
  E_ext : ∀ V W, V ⊆ W → E V ≤ E W
  /-- sections of E' with support in W -/
  E' : Set X → AddSubgroup (X → C)
  E'_ext : ∀ V W, V ⊆ W → E' V ≤ E' W
  /-- the pairing of the coefficients -/
  mu : A →+ B →+ C
  mu_smul : ∀ (g : G) a b, mu (g • a) (g • b) = g • mu a b
  mu_mem : ∀ W, ∀ f ∈ F W, ∀ e ∈ E W, (fun x => mu (f x) (e x)) ∈ E' W

variable {G X I : Type} [Group G] [MulAction G X] [MulAction G I]

/-- The action of G on functions. -/
def tw {M : Type} [AddCommGroup M] [DistribMulAction G M] (g : G) : (X → M) →+ (X → M) where
  toFun f x := g • f (g⁻¹ • x)
  map_zero' := by ext; simp
  map_add' f f' := by ext; simp

/-- The intersection of the members of the cover with indices in a list. -/
def inter (U : I → Set X) (l : List I) : Set X := {x | ∀ i ∈ l, x ∈ U i}

section chains
variable {M : Type} [AddCommGroup M]

/-- The Cech boundary on chains. A list of length r + 1 has degree r. -/
def bd : (List I →₀ (X → M)) →+ (List I →₀ (X → M)) :=
  Finsupp.liftAddHom fun l => if l.length ≤ 1 then 0 else ∑ i ∈ Finset.range l.length, (-1 : ℤ) ^ i • Finsupp.singleAddHom (l.eraseIdx i)

/-- The Cech differential on cochains. -/
def dc : (List I → X → M) →+ (List I → X → M) where
  toFun f l := if l.length ≤ 1 then 0 else ∑ i ∈ Finset.range l.length, (-1 : ℤ) ^ i • f (l.eraseIdx i)
  map_zero' := by ext l x; simp
  map_add' f f' := by
    ext l x
    simp only [Pi.add_apply]
    split_ifs <;> simp [Finset.sum_add_distrib]

/-- Chains of degree r with coefficients in sections of S with supports. -/
def Chain (U : I → Set X) (S : Set X → AddSubgroup (X → M)) (r : ℕ) : AddSubgroup (List I →₀ (X → M)) where
  carrier := {c | ∀ l, c l ∈ S (inter U l) ∧ (l.length ≠ r + 1 → c l = 0)}
  zero_mem' l := ⟨zero_mem _, fun _ => rfl⟩
  add_mem' {a b} ha hb l := ⟨add_mem (ha l).1 (hb l).1, fun h => by rw [Finsupp.add_apply, (ha l).2 h, (hb l).2 h, add_zero]⟩
  neg_mem' {a} ha l := ⟨neg_mem (ha l).1, fun h => by rw [Finsupp.neg_apply, (ha l).2 h, neg_zero]⟩

variable (G) [DistribMulAction G M]

/-- The action of G on chains. -/
def gc (g : G) : (List I →₀ (X → M)) →+ (List I →₀ (X → M)) := Finsupp.liftAddHom fun l => (Finsupp.singleAddHom (l.map (g • ·))).comp (tw g)

/-- The chains that vanish in the coinvariants. -/
def Coinv (U : I → Set X) (S : Set X → AddSubgroup (X → M)) (r : ℕ) : AddSubgroup (List I →₀ (X → M)) :=
  AddSubgroup.closure {b | ∃ (g : G) (c : List I →₀ (X → M)), c ∈ Chain U S r ∧ b = gc G g c - c}

/-- Cycles of degree r in the coinvariants. -/
def Zh (U : I → Set X) (S : Set X → AddSubgroup (X → M)) (r : ℕ) : AddSubgroup (List I →₀ (X → M)) := Chain U S r ⊓ (Coinv G U S (r - 1)).comap bd

/-- Boundaries of degree r in the coinvariants. -/
def Bh (U : I → Set X) (S : Set X → AddSubgroup (X → M)) (r : ℕ) : AddSubgroup (List I →₀ (X → M)) := (Chain U S (r + 1)).map bd ⊔ Coinv G U S r

/-- The equivariant homology in degree r. -/
abbrev Hh (U : I → Set X) (S : Set X → AddSubgroup (X → M)) (r : ℕ) : Type := Zh G U S r ⧸ (Bh G U S r).addSubgroupOf (Zh G U S r)

/-- G-invariant Cech cochains of degree n. Only the values on intersections matter. -/
def Coch (U : I → Set X) (S : Set X → AddSubgroup (X → M)) (n : ℕ) : AddSubgroup (List I → X → M) where
  carrier := {f | ∀ l, l.length = n + 1 → f l ∈ S (inter U l) ∧ ∀ (g : G), ∀ x ∈ inter U (l.map (g • ·)), f (l.map (g • ·)) x = tw g (f l) x}
  zero_mem' l _ := ⟨zero_mem _, fun g x _ => by simp⟩
  add_mem' {a b} ha hb l hl := ⟨add_mem (ha l hl).1 (hb l hl).1, fun g x hx => by
    rw [Pi.add_apply, Pi.add_apply, Pi.add_apply a b l, map_add, Pi.add_apply, (ha l hl).2 g x hx, (hb l hl).2 g x hx]⟩
  neg_mem' {a} ha l hl := ⟨neg_mem (ha l hl).1, fun g x hx => by
    rw [Pi.neg_apply, Pi.neg_apply, Pi.neg_apply a l, map_neg, Pi.neg_apply, (ha l hl).2 g x hx]⟩

/-- Cocycles of degree n. -/
def Zc (U : I → Set X) (S : Set X → AddSubgroup (X → M)) (n : ℕ) : AddSubgroup (List I → X → M) where
  carrier := {f | f ∈ Coch G U S n ∧ ∀ l, l.length = n + 2 → ∀ x ∈ inter U l, dc f l x = 0}
  zero_mem' := ⟨zero_mem _, fun l _ x _ => by rw [map_zero]; rfl⟩
  add_mem' {a b} ha hb := ⟨add_mem ha.1 hb.1, fun l hl x hx => by rw [map_add, Pi.add_apply, Pi.add_apply, ha.2 l hl x hx, hb.2 l hl x hx, add_zero]⟩
  neg_mem' {a} ha := ⟨neg_mem ha.1, fun l hl x hx => by rw [map_neg, Pi.neg_apply, Pi.neg_apply, ha.2 l hl x hx, neg_zero]⟩

/-- Coboundaries of degree n (in degree 0 the cochains that vanish on the cover). -/
def Bc (U : I → Set X) (S : Set X → AddSubgroup (X → M)) (n : ℕ) : AddSubgroup (List I → X → M) where
  carrier := {f | ∃ h, (∀ m, n = m + 1 → h ∈ Coch G U S m) ∧ ∀ l, l.length = n + 1 → ∀ x ∈ inter U l, f l x = dc h l x}
  zero_mem' := ⟨0, fun _ _ => zero_mem _, fun l _ x _ => by rw [map_zero]⟩
  add_mem' := by
    rintro a b ⟨h, h1, h2⟩ ⟨h', h1', h2'⟩
    exact ⟨h + h', fun m hm => add_mem (h1 m hm) (h1' m hm), fun l hl x hx => by
      rw [map_add, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, h2 l hl x hx, h2' l hl x hx]⟩
  neg_mem' := by
    rintro a ⟨h, h1, h2⟩
    exact ⟨-h, fun m hm => neg_mem (h1 m hm), fun l hl x hx => by
      rw [map_neg, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, h2 l hl x hx]⟩

/-- The equivariant Cech cohomology in degree n. -/
abbrev Hc (U : I → Set X) (S : Set X → AddSubgroup (X → M)) (n : ℕ) : Type := Zc G U S n ⧸ (Bc G U S n).addSubgroupOf (Zc G U S n)

end chains

variable {A B C : Type} [AddCommGroup A] [DistribMulAction G A] [AddCommGroup B] [DistribMulAction G B] [AddCommGroup C] [DistribMulAction G C]

/-- Multiplication by a function. -/
def mulBy (mu : A →+ B →+ C) (f : X → A) : (X → B) →+ (X → C) where
  toFun e x := mu (f x) (e x)
  map_zero' := by ext; simp
  map_add' e e' := by ext; simp

/-- The cap product of a cochain of degree n and a chain: evaluate on the front, keep the back. -/
def cap (mu : A →+ B →+ C) (n : ℕ) (f : List I → X → A) : (List I →₀ (X → B)) →+ (List I →₀ (X → C)) :=
  Finsupp.liftAddHom fun l => if n < l.length then (Finsupp.singleAddHom (l.drop n)).comp (mulBy mu (f (l.take (n + 1)))) else 0

theorem main : ∀ (G X I A B C : Type) [Group G] [MulAction G X] [MulAction G I] [AddCommGroup A] [DistribMulAction G A]
    [AddCommGroup B] [DistribMulAction G B] [AddCommGroup C] [DistribMulAction G C] (D : Setting G X I A B C) (n : ℕ),
    (∀ (f : List I → X → A) (c : List I →₀ (X → B)), bd (cap D.mu n f c) = (-1 : ℤ) ^ n • (cap D.mu n f (bd c) - cap D.mu (n + 1) (dc f) c)) ∧
    ∀ s : ℕ, ∃ P : Hc G D.U D.F n → Hh G D.U D.E (n + s) → Hh G D.U D.E' s,
      (∀ a a' c, P (a + a') c = P a c + P a' c) ∧ (∀ a c c', P a (c + c') = P a c + P a c') ∧
      ∀ (f : Zc G D.U D.F n) (c : Zh G D.U D.E (n + s)), ∃ h : cap D.mu n f.1 c.1 ∈ Zh G D.U D.E' s,
        P (QuotientAddGroup.mk f) (QuotientAddGroup.mk c) = QuotientAddGroup.mk ⟨_, h⟩ := by
  sorry

end OMA.S_mo_452597
