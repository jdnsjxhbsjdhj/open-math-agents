import Mathlib

/- Milnor lim / lim^1 six-term exact sequence and Mittag-Leffler vanishing
for towers of abelian groups, the algebraic engine underlying the Bousfield-Kan
spectral sequence of a tower of principal fibrations (mo-144574).
For any tower (G_n, f_n : G_{n+1} ->+ G_n)_{n in N}, define the Milnor shift
homomorphism delta_G : prod_n G_n ->+ prod_n G_n by (delta_G g)_n = g_n - f_n(g_{n+1}).
Its kernel is lim G and its cokernel is lim^1 G.
We prove:
1. For any short exact sequence of towers 0 -> A -> B -> C -> 0 (levelwise exact
   and commuting with transition maps), the induced sequence
   0 -> lim A -> lim B -> lim C -> lim^1 A -> lim^1 B -> lim^1 C -> 0
   is exact at every term.
2. If all transition maps f_n : G_{n+1} ->+ G_n are surjective, then delta_G is
   surjective and hence lim^1 G = 0 (Mittag-Leffler vanishing).
Does not formalize simplicial sets, homotopy fibers, or the extended
non-abelian low-degree terms of the Bousfield-Kan spectral sequence. -/
namespace OMA.S_mo_144574

/-- The Milnor shift map (delta g)_n = g_n - f_n(g_{n+1}) on a tower of abelian groups. -/
def milnorShift {G : ℕ → Type*} [∀ n, AddCommGroup (G n)]
    (f : ∀ n, G (n + 1) →+ G n) : (∀ n, G n) →+ (∀ n, G n) where
  toFun g n := g n - f n (g (n + 1))
  map_zero' := by ext n; simp
  map_add' g h := by
    ext n
    simp [map_add]
    abel

/-- Inverse limit lim_n G_n realized as ker(milnorShift f). -/
def towerLim {G : ℕ → Type*} [∀ n, AddCommGroup (G n)]
    (f : ∀ n, G (n + 1) →+ G n) : AddSubgroup (∀ n, G n) :=
  (milnorShift f).ker

/-- First derived limit lim^1_n G_n realized as coker(milnorShift f). -/
abbrev towerLimOne {G : ℕ → Type*} [∀ n, AddCommGroup (G n)]
    (f : ∀ n, G (n + 1) →+ G n) :=
  (∀ n, G n) ⧸ (milnorShift f).range

/-- Induced homomorphism on products from a family of levelwise maps. -/
def prodMap {A B : ℕ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
    (φ : ∀ n, A n →+ B n) : (∀ n, A n) →+ (∀ n, B n) where
  toFun a n := φ n (a n)
  map_zero' := by ext n; simp
  map_add' a b := by ext n; simp

/-- Induced map on lim from a morphism of towers. -/
def mapLim {A B : ℕ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
    {fA : ∀ n, A (n + 1) →+ A n} {fB : ∀ n, B (n + 1) →+ B n}
    (φ : ∀ n, A n →+ B n)
    (hcomm : ∀ n x, φ n (fA n x) = fB n (φ (n + 1) x)) :
    towerLim fA →+ towerLim fB where
  toFun a := ⟨prodMap φ a.1, by
    change milnorShift fB (prodMap φ a.1) = 0
    ext n
    have ha : a.1 n - fA n (a.1 (n + 1)) = 0 := congrFun a.2 n
    simp only [milnorShift, prodMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply]
    rw [← hcomm n (a.1 (n + 1)), ← map_sub, ha, map_zero]⟩
  map_zero' := by ext n; simp [prodMap]
  map_add' a b := by ext n; simp [prodMap]

/-- Induced map on lim^1 from a morphism of towers. -/
def mapLimOne {A B : ℕ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
    {fA : ∀ n, A (n + 1) →+ A n} {fB : ∀ n, B (n + 1) →+ B n}
    (φ : ∀ n, A n →+ B n)
    (hcomm : ∀ n x, φ n (fA n x) = fB n (φ (n + 1) x)) :
    towerLimOne fA →+ towerLimOne fB :=
  QuotientAddGroup.lift (milnorShift fA).range
    ((QuotientAddGroup.mk' (milnorShift fB).range).comp (prodMap φ))
    (by
      rintro _ ⟨a, rfl⟩
      change QuotientAddGroup.mk' (milnorShift fB).range (prodMap φ (milnorShift fA a)) = 0
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      refine ⟨prodMap φ a, ?_⟩
      ext n
      simp only [milnorShift, prodMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [← hcomm n (a (n + 1)), map_sub])

theorem main :
    (∀ {A B C : ℕ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
      [∀ n, AddCommGroup (C n)]
      (fA : ∀ n, A (n + 1) →+ A n)
      (fB : ∀ n, B (n + 1) →+ B n)
      (fC : ∀ n, C (n + 1) →+ C n)
      (i : ∀ n, A n →+ B n)
      (p : ∀ n, B n →+ C n)
      (hi_comm : ∀ n x, i n (fA n x) = fB n (i (n + 1) x))
      (hp_comm : ∀ n x, p n (fB n x) = fC n (p (n + 1) x))
      (hi_inj : ∀ n, Function.Injective (i n))
      (hp_surj : ∀ n, Function.Surjective (p n))
      (hexact : ∀ n, Function.Exact (i n) (p n)),
      ∃ δ : towerLim fC →+ towerLimOne fA,
        Function.Injective (mapLim i hi_comm) ∧
        Function.Exact (mapLim i hi_comm) (mapLim p hp_comm) ∧
        Function.Exact (mapLim p hp_comm) δ ∧
        Function.Exact δ (mapLimOne i hi_comm) ∧
        Function.Exact (mapLimOne i hi_comm) (mapLimOne p hp_comm) ∧
        Function.Surjective (mapLimOne p hp_comm)) ∧
    (∀ {G : ℕ → Type*} [∀ n, AddCommGroup (G n)]
      (f : ∀ n, G (n + 1) →+ G n),
      (∀ n, Function.Surjective (f n)) →
      Subsingleton (towerLimOne f)) := by
  sorry

end OMA.S_mo_144574
