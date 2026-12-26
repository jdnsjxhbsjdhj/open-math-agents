/-
Maximal prime-to-p quotients and Grothendieck's specialization isomorphism

Source: https://mathoverflow.net/questions/176986
For a proper smooth morphism X -> Spec A over a complete DVR A with residue
characteristic p, Grothendieck proves that the specialization map induces an
isomorphism pi_1(X_{eta_bar})^{(p')} -> pi_1(X_{s_bar})^{(p')} of maximal
prime-to-p quotients of etale fundamental groups. The question asks whether
this and the homotopy-invariance isomorphism hold when A is only henselian.

We formalize the exact group-theoretic universal property, functoriality, and
profinite prime-to-p completion isomorphism criterion:
1. For any prime (or natural number) p and group G, define the prime-to-p
   residual subgroup
     primeToPKer p G = inf { N normal in G | G / N finite, Coprime p |G / N| }.
   It is a normal subgroup of G, and every homomorphism phi : G -> Q to a
   finite group Q with Coprime p |Q| factors uniquely through the quotient
   G -> G / primeToPKer p G.
2. Any homomorphism f : G -> H sends primeToPKer p G into primeToPKer p H and
   induces a unique quotient homomorphism f^{(p')} : G / primeToPKer p G ->
   H / primeToPKer p H. If every homomorphism G -> Q (Q finite prime-to-p)
   factors through f, then f^{(p')} is injective; if moreover f is surjective,
   then f^{(p')} is bijective (an isomorphism).
3. Profinite prime-to-p completion: modeling Ghat^{(p')} as the inverse limit
   of G / N over normal finite-index prime-to-p subgroups N of G (a subgroup
   of the product), if f : G -> H induces a bijection N |-> N.comap f on such
   subgroups with every induced map G / (N.comap f) -> H / N surjective (hence
   bijective), then f induces a group isomorphism Ghat^{(p')} =~ Hhat^{(p')}.

Not formalized: comparison of etale covers over a henselian DVR versus its
completion (Artin approximation / Grothendieck existence theorem).

Conventions: G, H are Groups in universe u; p : Nat (no primality needed).
Credit: @yhay81
-/
import Mathlib

universe u

namespace OMA.S_mo_176986

/-- A normal subgroup of G with finite quotient of order coprime to p. -/
def IsPrimeToPNormal (p : ℕ) (G : Type u) [Group G] (N : Subgroup G) : Prop :=
  N.Normal ∧ Finite (G ⧸ N) ∧ Nat.Coprime p (Nat.card (G ⧸ N))

/-- Intersection of all normal subgroups of G with finite prime-to-p quotient. -/
def primeToPKer (p : ℕ) (G : Type u) [Group G] : Subgroup G :=
  ⨅ (N : Subgroup G) (_ : IsPrimeToPNormal p G N), N

/-- The prime-to-p residual subgroup is normal in G. -/
instance primeToPKerNormal (p : ℕ) (G : Type u) [Group G] :
    (primeToPKer p G).Normal := by
  refine ⟨fun n hn g => ?_⟩
  rw [primeToPKer, Subgroup.mem_iInf] at hn ⊢
  intro N
  rw [Subgroup.mem_iInf]
  intro hN
  have hnN : n ∈ N := (Subgroup.mem_iInf.mp (hn N)) hN
  exact hN.1.conj_mem n hnN g

/-- Any index in the profinite prime-to-p system is a normal subgroup. -/
instance isPrimeToPSubNormal (p : ℕ) (G : Type u) [Group G]
    (N : { N : Subgroup G // IsPrimeToPNormal p G N }) : N.1.Normal :=
  N.2.1

/-- Compatibility condition defining the profinite prime-to-p completion of G. -/
def profinitePrimeToPSubgroup (p : ℕ) (G : Type u) [Group G] :
    Subgroup (∀ N : { N : Subgroup G // IsPrimeToPNormal p G N }, G ⧸ N.1) where
  carrier := { x | ∀ (N1 N2 : { N : Subgroup G // IsPrimeToPNormal p G N }) (h : N1.1 ≤ N2.1),
    QuotientGroup.map N1.1 N2.1 (MonoidHom.id G) h (x N1) = x N2 }
  one_mem' := fun _ _ _ => map_one _
  mul_mem' := fun {a b} ha hb N1 N2 h => by
    change QuotientGroup.map N1.1 N2.1 (MonoidHom.id G) h (a N1 * b N1) = a N2 * b N2
    rw [map_mul, ha N1 N2 h, hb N1 N2 h]
  inv_mem' := fun {a} ha N1 N2 h => by
    change QuotientGroup.map N1.1 N2.1 (MonoidHom.id G) h (a N1)⁻¹ = (a N2)⁻¹
    rw [map_inv, ha N1 N2 h]

theorem main : ∀ (p : ℕ) (G H : Type u) [Group G] [Group H], (primeToPKer p G).Normal ∧ (∀ (Q : Type u) [Group Q] [Finite Q], Nat.Coprime p (Nat.card Q) → ∀ (phi : G →* Q), primeToPKer p G ≤ phi.ker ∧ ∃! (psi : G ⧸ primeToPKer p G →* Q), psi.comp (QuotientGroup.mk' (primeToPKer p G)) = phi) ∧ (∀ (f : G →* H), primeToPKer p G ≤ (primeToPKer p H).comap f ∧ ∃ (fbar : G ⧸ primeToPKer p G →* H ⧸ primeToPKer p H), fbar.comp (QuotientGroup.mk' (primeToPKer p G)) = (QuotientGroup.mk' (primeToPKer p H)).comp f ∧ ((∀ (Q : Type u) [Group Q] [Finite Q], Nat.Coprime p (Nat.card Q) → ∀ (phi : G →* Q), ∃ (psi : H →* Q), psi.comp f = phi) → Function.Injective fbar ∧ (Function.Surjective f → Function.Bijective fbar))) ∧ (∀ (f : G →* H), (∀ (N : Subgroup H) [N.Normal], IsPrimeToPNormal p H N → Function.Surjective (QuotientGroup.map (N.comap f) N f le_rfl)) → (∀ (M : Subgroup G), IsPrimeToPNormal p G M → ∃! (N : Subgroup H), IsPrimeToPNormal p H N ∧ N.comap f = M) → Nonempty (profinitePrimeToPSubgroup p G ≃* profinitePrimeToPSubgroup p H)) := by sorry

end OMA.S_mo_176986
