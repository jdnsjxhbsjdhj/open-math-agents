import Mathlib

/- Finite monodromy model for a level cover of the moduli of abelian varieties. Inside a finite torsion module fix a subgroup and take its orbit under a group of additive automorphisms. The orbit is finite, carries the equivariant incidence family and represents all equivariant families of that orbit type on G-sets. Scheme representability and properness are outside this model. -/
namespace OMA.S_mo_471584

def OrbitSub (G M : Type) [Group G] [AddCommGroup M] [DistribMulAction G M]
    (L : AddSubgroup M) :=
  {S : Set M // ∃ g : G, ∀ m : M, m ∈ S ↔ g⁻¹ • m ∈ L}

theorem main : ∀ (G M : Type) [Group G] [AddCommGroup M] [Finite M]
    [DistribMulAction G M] (L : AddSubgroup M),
    Finite (OrbitSub G M L) ∧
    (∀ S : OrbitSub G M L, ∀ m n : M, m ∈ S.val → n ∈ S.val → m - n ∈ S.val) ∧
    ∀ (T : Type) [MulAction G T] (F : T → Set M),
      (∀ t, ∃ g : G, ∀ m : M, m ∈ F t ↔ g⁻¹ • m ∈ L) →
      (∀ (g : G) t m, g • m ∈ F (g • t) ↔ m ∈ F t) →
      ∃! f : T → OrbitSub G M L, (∀ t, (f t).val = F t) ∧
        ∀ (g : G) t m, g • m ∈ (f (g • t)).val ↔ m ∈ (f t).val := by
  sorry

end OMA.S_mo_471584
