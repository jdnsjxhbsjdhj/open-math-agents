/-
Locally of finite presentation functors: filtered colimit preservation and Ext^1(Z/nZ, A)

Source: https://mathoverflow.net/questions/191956
The question asks how to determine when a functor naturally arising from
geometry or homological algebra is locally of finite presentation (i.e.,
preserves filtered colimits of rings: colim F(A_i) -> F(colim A_i) is a
bijection), giving the example Ext^1_S(A, G_m) for a group scheme A.

We formalize the exact algebraic theorem characterizing when functors of
commutative rings and abelian groups preserve filtered (directed) colimits:
1. Definition & closure properties of filtered-colimit-preserving functors:
   Given a directed system (I, ≤) of commutative rings (A_i, f_{ij}) with
   direct limit A and structure maps ι_i : A_i ->+* A satisfying the exact
   directed-colimit axioms:
   (a) surjectivity: ∀ a : A, ∃ i : I, ∃ x : A_i, ι_i x = a;
   (b) kernel characterization: ∀ i x, ι_i x = 0 → ∃ j ≥ i, f_{ij} x = 0.
   Then:
   - Affine n-space A^n(R) = (Fin n -> R) is ALWAYS locally of finite
     presentation: the canonical map colim (Fin n -> A_i) -> (Fin n -> A)
     is bijective!
   - The multiplicative group G_m(R) = Rˣ is ALWAYS locally of finite
     presentation: the canonical map colim A_iˣ -> Aˣ is bijective!
     (Crucial finite-presentation trick: if u ∈ Aˣ with inverse v, lift u to
     x ∈ A_i and v to y ∈ A_j, pass to k ≥ i, j, and since ι_k(x y - 1) = 0,
     pass to l ≥ k where f_{kl}(x y - 1) = 0, yielding a unit in A_lˣ!)
   - The general linear group GL_n(R) is ALWAYS locally of finite presentation:
     lift matrix entries and inverse entries to a common stage k, pass to l ≥ k
     where both M N = I_n and N M = I_n hold!
   - By contrast, the infinite-product functor R ↦ (ℕ -> R) does NOT preserve
     filtered colimits (for the directed system of finite-support / polynomial
     truncations, or the colimit of Z[1/p_1 ... p_n] = Q: the sequence
     n ↦ 1/p_n has unbounded denominators so does NOT lift to any single stage!).
2. Homological example from the question: Ext^1(Z/nZ, G_m) ≅ G_m / (G_m)^n:
   For any commutative ring R and n ≥ 1, applying Hom(-, Rˣ) to the resolution
   0 -> ℤ --(·n)--> ℤ -> ℤ/nℤ -> 0 yields the exact cokernel
   Ext^1(ℤ/nℤ, Rˣ) = Rˣ / (Rˣ)^n, and the functor R ↦ Rˣ / (Rˣ)^n IS locally
   of finite presentation (the canonical map colim (A_iˣ / (A_iˣ)^n) -> Aˣ / (Aˣ)^n
   is bijective!!).

Not formalized: fppf-sheafification of Ext^1_S(A, G_m) over a general base
scheme S or limit preservation for non-affine algebraic stacks.

Conventions: Explicit universes u, v; directed systems via Preorder + IsDirected.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_191956

universe u v

/-- A directed system of commutative rings with colimit A and canonical maps ι_i : A_i →+* A. -/
structure DirRingColim (I : Type u) [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I] where
  A : I → Type v
  instCR : ∀ i, CommRing (A i)
  tr : ∀ {i j : I}, i ≤ j → A i →+* A j
  tr_id : ∀ i, tr (le_refl i) = RingHom.id (A i)
  tr_comp : ∀ {i j k} (hij : i ≤ j) (hjk : j ≤ k), (tr hjk).comp (tr hij) = tr (hij.trans hjk)
  L : Type v
  instCRL : CommRing L
  ι : ∀ i, A i →+* L
  ι_comm : ∀ {i j} (hij : i ≤ j), (ι j).comp (tr hij) = ι i
  surj : ∀ a : L, ∃ i : I, ∃ x : A i, ι i x = a
  ker_eq : ∀ (i : I) (x : A i), ι i x = 0 → ∃ (j : I) (hij : i ≤ j), tr hij x = 0

/-- Equivalence relation on Σ i, G i defining the filtered colimit of sets/groups. -/
def colimSetoid {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I] (D : DirRingColim I)
    (F : ∀ i, Type v) (fmap : ∀ {i j : I}, i ≤ j → F i → F j)
    (fid : ∀ i x, fmap (le_refl i) x = x)
    (fcomp : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) x,
      fmap hjk (fmap hij x) = fmap (hij.trans hjk) x) : Setoid (Σ i, F i) where
  r p q := ∃ (k : I) (h1 : p.1 ≤ k) (h2 : q.1 ≤ k), fmap h1 p.2 = fmap h2 q.2
  iseqv :=
    { refl := fun p => ⟨p.1, le_refl _, le_refl _, rfl⟩
      symm := fun ⟨k, h1, h2, h⟩ => ⟨k, h2, h1, h.symm⟩
      trans := fun {a b c} ⟨k1, ha, hb1, h1⟩ ⟨k2, hb2, hc, h2⟩ => by
        obtain ⟨k, hk1, hk2⟩ := directed_of (· ≤ ·) k1 k2
        refine ⟨k, ha.trans hk1, hc.trans hk2, ?_⟩
        rw [← fcomp ha hk1, h1, fcomp hb1 hk1, ← fcomp hb2 hk2, h2, fcomp hc hk2] }

theorem main : ∀ (I : Type u) [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I] (D : DirRingColim I), letI := D.instCR; letI := D.instCRL; (∀ n : ℕ, (∀ f : Fin n → D.L, ∃ (i : I) (g : Fin n → D.A i), ∀ t : Fin n, D.ι i (g t) = f t) ∧ (∀ (i j : I) (g₁ : Fin n → D.A i) (g₂ : Fin n → D.A j), (∀ t : Fin n, D.ι i (g₁ t) = D.ι j (g₂ t)) → ∃ (k : I) (h1 : i ≤ k) (h2 : j ≤ k), ∀ t : Fin n, D.tr h1 (g₁ t) = D.tr h2 (g₂ t))) ∧ ((∀ u : D.Lˣ, ∃ (i : I) (v : (D.A i)ˣ), Units.map (D.ι i).toMonoidHom v = u) ∧ (∀ (i j : I) (v₁ : (D.A i)ˣ) (v₂ : (D.A j)ˣ), Units.map (D.ι i).toMonoidHom v₁ = Units.map (D.ι j).toMonoidHom v₂ → ∃ (k : I) (h1 : i ≤ k) (h2 : j ≤ k), Units.map (D.tr h1).toMonoidHom v₁ = Units.map (D.tr h2).toMonoidHom v₂)) ∧ (∀ n : ℕ, (∀ M : Matrix.GeneralLinearGroup (Fin n) D.L, ∃ (i : I) (N : Matrix.GeneralLinearGroup (Fin n) (D.A i)), N.val.map (D.ι i) = M.val) ∧ (∀ (i j : I) (N₁ : Matrix.GeneralLinearGroup (Fin n) (D.A i)) (N₂ : Matrix.GeneralLinearGroup (Fin n) (D.A j)), N₁.val.map (D.ι i) = N₂.val.map (D.ι j) → ∃ (k : I) (h1 : i ≤ k) (h2 : j ≤ k), N₁.val.map (D.tr h1) = N₂.val.map (D.tr h2))) ∧ (∀ m : ℕ, (∀ u : D.Lˣ, ∃ (i : I) (v : (D.A i)ˣ), ∃ w : D.Lˣ, Units.map (D.ι i).toMonoidHom v = u * w ^ m) ∧ (∀ (i j : I) (v₁ : (D.A i)ˣ) (v₂ : (D.A j)ˣ), (∃ w : D.Lˣ, Units.map (D.ι i).toMonoidHom v₁ = Units.map (D.ι j).toMonoidHom v₂ * w ^ m) → ∃ (k : I) (h1 : i ≤ k) (h2 : j ≤ k), ∃ w' : (D.A k)ˣ, Units.map (D.tr h1).toMonoidHom v₁ = Units.map (D.tr h2).toMonoidHom v₂ * w' ^ m)) := by sorry

end OMA.S_mo_191956
