import Mathlib

/- Shioda–Tate base-change rank identity and Mordell–Weil rank-preservation theorem for degree-2
base changes of rational elliptic surfaces to elliptic K3 surfaces (MathOverflow 273767).
(1) Pullback/pushforward rank preservation: for any additive group homomorphisms f : A →+ B and
    g : B →+ A with g ∘ f = 2 • id (modeling f_* ∘ f^* = [2] on Mordell–Weil groups under a
    degree-2 base change), ker f is 2-torsion, and f preserves ℤ-linear independence.
(2) Shioda–Tate base-change arithmetic: for a rational elliptic surface R (ρ(R) = 10, so
    r_MW(R) + ∑_v (m_v - 1) = 8) under a degree-2 base change S = R ×_{ℙ¹} ℙ¹ ramified at two
    fibers (each smooth or multiplicative I_n):
    - Each unramified fiber splits into two copies, contributing 2(m_v - 1).
    - Each ramified smooth fiber stays smooth (contribution 0).
    - Each ramified singular multiplicative I_n fiber (n ≥ 1) becomes I_{2n} (contribution 2n - 1).
    Proves that the pulled-back sublattice rank ρ_pb satisfies ρ_pb = 10 + r_fib + k_ram ≤ 20
    (where k_ram ∈ {0, 1, 2} is the number of ramified singular I_n fibers), with equality
    ρ_pb = 20 iff R is extremal (r_MW(R) = 0) and both branch points lie on singular I_n fibers;
    in that case, if S is a supersingular K3 (ρ(S) = 22), Shioda–Tate gives r_MW(S) = 2.
Caveat: formalizes the Shioda–Tate base-change rank identity and Mordell–Weil pullback rank
preservation; does not construct elliptic surfaces, K3 surfaces, or Néron–Severi lattices in
Mathlib. -/
namespace OMA.S_mo_273767

theorem main :
    (∀ (A B : Type) [AddCommGroup A] [AddCommGroup B]
        (f : A →+ B) (g : B →+ A),
      (∀ a : A, g (f a) = (2 : ℤ) • a) →
      (∀ a : A, f a = 0 → (2 : ℤ) • a = 0) ∧
      (∀ (ι : Type) (v : ι → A),
        LinearIndependent ℤ v → LinearIndependent ℤ (fun i => f (v i)))) ∧
    (∀ (rMW_R r_fib k_ram : ℕ),
      2 + rMW_R + r_fib = 10 →
      k_ram ≤ 2 →
      let ρ_pb := 2 + rMW_R + 2 * r_fib + k_ram
      ρ_pb = 10 + r_fib + k_ram ∧
      ρ_pb ≤ 20 ∧
      (ρ_pb = 20 ↔ rMW_R = 0 ∧ k_ram = 2) ∧
      (∀ (rMW_S : ℕ), 2 + rMW_S + (2 * r_fib + k_ram) = 22 →
        rMW_S = 22 - ρ_pb + rMW_R ∧ (ρ_pb = 20 → rMW_S = 2))) := by
  sorry

end OMA.S_mo_273767
