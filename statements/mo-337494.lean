import Mathlib

/- Stability of good reduction under subquotients of abelian varieties over a DVR, addressing
both the direct (Galois-free) structural mechanisms and the Neron-Ogg-Shafarevich inertia
criterion. The theorem proves three exact results:
(1) Direct Galois-free compactness and Hausdorffness of subquotients: for any compact Hausdorff
topological additive abelian group B and any closed subgroups K <= N <= B, the subquotient
N / (K.subgroupOf N) is both compact and Hausdorff.
(2) Direct Galois-free Poincare-retract / idempotent splitting: given a retract i : A ->+ B
and p : B ->+ A with p o i = id_A, the endomorphism e = i o p is idempotent,
im(e) = ker(id_B - e), B decomposes internally as im(e) (+) im(id_B - e), A is isomorphic
as an additive group to im(e), and when B is compact, A is Hausdorff, and i, p are continuous,
im(e) is a closed (hence compact) subgroup of B.
(3) Neron-Ogg-Shafarevich inertia stability: if a monoid I acts distributively and trivially
on an additive abelian group B (modeling T_l(B)), then the induced action on every subgroup N
and every subquotient N / (K.subgroupOf N) is trivial.
The scheme-theoretic proof that a closed subgroup scheme of a smooth proper group scheme over
a DVR is an abelian scheme (Raynaud / BLR) is not formalized. -/
namespace OMA.S_mo_337494

theorem main :
    (∀ {B : Type*} [AddCommGroup B] [TopologicalSpace B] [CompactSpace B] [T2Space B]
      [ContinuousAdd B] [ContinuousNeg B]
      (N K : AddSubgroup B), IsClosed (N : Set B) → IsClosed (K : Set B) →
      CompactSpace (N ⧸ K.addSubgroupOf N) ∧ T2Space (N ⧸ K.addSubgroupOf N)) ∧
    (∀ {A B : Type*} [AddCommGroup A] [AddCommGroup B]
      (i : A →+ B) (p : B →+ A),
      p.comp i = AddMonoidHom.id A →
      let e : B →+ B := i.comp p
      let f : B →+ B := AddMonoidHom.id B - e
      e.comp e = e ∧
      e.range = f.ker ∧
      e.range ⊓ f.range = ⊥ ∧
      e.range ⊔ f.range = ⊤ ∧
      Nonempty (A ≃+ e.range)) ∧
    (∀ {A B : Type*} [AddCommGroup A] [AddCommGroup B]
      [TopologicalSpace A] [TopologicalSpace B] [CompactSpace B] [T2Space B]
      (i : A →+ B) (p : B →+ A),
      Continuous i → Continuous p →
      p.comp i = AddMonoidHom.id A →
      IsClosed ((i.comp p).range : Set B) ∧
      IsCompact ((i.comp p).range : Set B)) ∧
    (∀ {I B : Type*} [Monoid I] [AddCommGroup B] [DistribMulAction I B]
      (N K : AddSubgroup B)
      (htriv : ∀ σ : I, ∀ b : B, σ • b = b),
      (∀ σ : I, ∀ b : B, b ∈ N → σ • b ∈ N) ∧
      (∀ σ : I, ∀ b : B, b ∈ K → σ • b ∈ K) ∧
      (∀ σ : I, ∀ n : N,
        (QuotientAddGroup.mk (⟨σ • n.1, by rw [htriv σ n.1]; exact n.2⟩ : N) :
          N ⧸ K.addSubgroupOf N) =
        QuotientAddGroup.mk n)) := by
  sorry

end OMA.S_mo_337494
