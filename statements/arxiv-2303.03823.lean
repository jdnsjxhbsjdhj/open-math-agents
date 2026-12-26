import Mathlib

/-!
# Desingulization of Quasi-smooth Derived Schemes and Virtual Fundamental Classes

Source: https://arxiv.org/abs/2303.03823
Author: Yu Zhao

We formalize the K-theoretic virtual fundamental class framework of Yu Zhao (arXiv:2303.03823),
establishing:
1. **K-theoretic exterior duality & Condition W Koszul virtual class identity**:
   For any commutative ring `R` and splitting roots `u : Fin r → Rˣ` of a rank-`r` locally free
   sheaf `V`, exterior duality `det(V)⁻¹ · ∧ʲ(V) = ∧ʳ⁻ʲ(V∨)` holds for all `j ≤ r`, and Zhao's
   approximation integrand `det(V)⁻¹ ∑_{j=0}^r (-1)^{r-j} ∧ʲ(V)` equals the Koszul virtual
   fundamental class `∑_{j=0}^r (-1)^j ∧ʲ(V∨) = ∏_{i=1}^r (1 - u_i⁻¹)`.
2. **Derived exterior powers of 2-term Tor-amplitude `[0, 1]` perfect complexes**:
   Defining `λ_t(ℱ) = (∏_{i=1}^a (1 + u_i X)) · (∏_{k=1}^b (1 + v_k X)⁻¹)` in `PowerSeries R`
   for `ℱ = [E₀ → E₁]`, we prove agreement with `∧ʲ(E₀)` when `b = 0`, exact cancellation
   `λ_t([Q ⊕ E₁ → E₁]) = λ_t(Q)` for split triangles (with vanishing of `∧ʲ(ℱ)` for `j > r`),
   and recovery of the exact Koszul virtual class `∏_{i=1}^r (1 - q_i⁻¹)`.
3. **Theorem 1.7 of arXiv:2303.03823 (Desingularization + Blow-up Formula ⟹ Approximation Formula)**:
   Given any finite derived blow-up desingularization chain `Y = Y₀ ← Y₁ ← ⋯ ← Yₙ = ∅` with
   smooth centers `p_i : Z_i → Y_i`, conormal ranks `r_i = dim(Z_i) - vdim(Y)`, Zhao's negative-rank
   invariance (`r_i < 0`), and Conjecture 1.3 (`eq:noref`) for `r_i ≥ 0`, the virtual fundamental
   class `[Y]_K^{vir}` satisfies Zhao's Approximation Formula (`eq:formula`) summed over the
   non-negative rank smooth strata `r_i ≥ 0` with `dim(Z_i) = r_i + vdim(Y)`.
-/

namespace OMA.S_arxiv_2303_03823

/-- Determinant of a rank-`r` vector bundle with K-theoretic splitting roots `u : Fin r → Rˣ`. -/
def detRoots {R : Type} [CommRing R] {r : ℕ} (u : Fin r → Rˣ) : Rˣ :=
  ∏ i : Fin r, u i

/-- The `j`-th exterior power `∧ʲ(V)` of a rank-`r` bundle with splitting roots `u : Fin r → Rˣ`. -/
def wedgePower {R : Type} [CommRing R] {r : ℕ} (u : Fin r → Rˣ) (j : ℕ) : R :=
  ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard j, ∏ i ∈ S, (u i : R)

/-- The Koszul virtual fundamental class `∑_{j=0}^r (-1)^j ∧ʲ(V∨)` of a derived zero locus
(Condition W) defined by a section of a rank-`r` vector bundle with splitting roots `u`. -/
def koszulClass {R : Type} [CommRing R] {r : ℕ} (u : Fin r → Rˣ) : R :=
  ∑ j ∈ Finset.range (r + 1), ((-1 : R) ^ j) * wedgePower (fun i => (u i)⁻¹) j

/-- Zhao's K-theoretic approximation integrand `det(V)⁻¹ ∑_{j=0}^r (-1)^{r-j} ∧ʲ(V)` from
Equation (1.2) of arXiv:2303.03823. -/
def zhaoApproximationTerm {R : Type} [CommRing R] {r : ℕ} (u : Fin r → Rˣ) : R :=
  (((detRoots u)⁻¹ : Rˣ) : R) *
    ∑ j ∈ Finset.range (r + 1), ((-1 : R) ^ (r - j)) * wedgePower u j

/-- The formal power series `λ_t(ℱ) = ∏ (1 + u_i X) / ∏ (1 + v_k X)` in `PowerSeries R`
encoding the derived exterior powers of a 2-term perfect complex `ℱ = [E₀ → E₁]` of
Tor-amplitude `[0, 1]` with splitting roots `u : Fin a → Rˣ` and `v : Fin b → Rˣ`. -/
noncomputable def lambdaSeries {R : Type} [CommRing R] {a b : ℕ}
    (u : Fin a → Rˣ) (v : Fin b → Rˣ) : PowerSeries R :=
  (∏ i : Fin a, (1 + PowerSeries.C (u i : R) * PowerSeries.X)) *
    (∏ k : Fin b, PowerSeries.mk (fun m => (-(v k : R)) ^ m))

/-- The `j`-th derived exterior power `∧ʲ(ℱ)` of a 2-term complex `ℱ = [E₀ → E₁]`. -/
noncomputable def derivedWedgePower {R : Type} [CommRing R] {a b : ℕ}
    (u : Fin a → Rˣ) (v : Fin b → Rˣ) (j : ℕ) : R :=
  PowerSeries.coeff j (lambdaSeries u v)

/-- The determinant `det(ℱ) = det(E₀) · det(E₁)⁻¹` of a 2-term complex `ℱ = [E₀ → E₁]`. -/
def derivedDet {R : Type} [CommRing R] {a b : ℕ}
    (u : Fin a → Rˣ) (v : Fin b → Rˣ) : Rˣ :=
  detRoots u * (detRoots v)⁻¹

/-- Zhao's integrand `det(ℱ)⁻¹ ∑_{j=0}^{a-b} (-1)^{(a-b)-j} ∧ʲ(ℱ)` for a 2-term complex `ℱ`
of non-negative rank `a - b`. -/
noncomputable def zhaoComplexTerm {R : Type} [CommRing R] {a b : ℕ}
    (u : Fin a → Rˣ) (v : Fin b → Rˣ) : R :=
  (((derivedDet u v)⁻¹ : Rˣ) : R) *
    ∑ j ∈ Finset.range (a - b + 1), ((-1 : R) ^ (a - b - j)) * derivedWedgePower u v j

/-- Sign `(-1)^l ∈ {1, -1}` for an integer `l : ℤ`, used in Equation (1.1) (`conj:1.4`). -/
def zhaoSign (l : ℤ) : ℤ :=
  if Even l then 1 else -1

/-- Auxiliary recursive construction of the composite proper pushforward `G_k →+ G_0` along a
derived blow-up desingularization chain `Y_0 ← Y_1 ← ⋯ ← Y_n`. -/
def chainPushforwardAux {n : ℕ} {G : Fin (n + 1) → Type} [∀ i, AddCommGroup (G i)]
    (pr : ∀ i : Fin n, G i.succ →+ G i.castSucc) :
    ∀ (k : ℕ) (hk : k ≤ n), G ⟨k, Nat.lt_succ_of_le hk⟩ →+ G 0
  | 0, _ => AddMonoidHom.id (G 0)
  | k + 1, hk =>
    (chainPushforwardAux pr k (Nat.le_of_succ_le hk)).comp (pr ⟨k, hk⟩)

/-- The canonical composite proper pushforward `G_i →+ G_0` from the `i`-th stage of a
derived blow-up desingularization chain to `G_0(π₀(Y))`. -/
def chainPushforward {n : ℕ} {G : Fin (n + 1) → Type} [∀ i, AddCommGroup (G i)]
    (pr : ∀ i : Fin n, G i.succ →+ G i.castSucc) (i : Fin (n + 1)) : G i →+ G 0 :=
  chainPushforwardAux pr i.val (Nat.le_of_lt_succ i.isLt)

theorem main :
    -- Part 1: Exterior duality and Condition W Koszul virtual fundamental class identity
    (∀ (R : Type) [CommRing R] (r : ℕ) (u : Fin r → Rˣ),
      (∀ j : ℕ, j ≤ r →
        (((detRoots u)⁻¹ : Rˣ) : R) * wedgePower u j =
          wedgePower (fun i => (u i)⁻¹) (r - j)) ∧
      zhaoApproximationTerm u = koszulClass u ∧
      koszulClass u = ∏ i : Fin r, (1 - (((u i)⁻¹ : Rˣ) : R))) ∧
    -- Part 2: Derived exterior powers for 2-term Tor-amplitude [0, 1] perfect complexes
    (∀ (R : Type) [CommRing R] (r b : ℕ) (q : Fin r → Rˣ) (v : Fin b → Rˣ),
      (∀ j : ℕ, derivedWedgePower q Fin.elim0 j = wedgePower q j) ∧
      lambdaSeries (Fin.append q v) v = lambdaSeries q Fin.elim0 ∧
      (∀ j : ℕ, r < j → derivedWedgePower (Fin.append q v) v j = 0) ∧
      derivedDet (Fin.append q v) v = detRoots q ∧
      zhaoComplexTerm (Fin.append q v) v = ∏ i : Fin r, (1 - (((q i)⁻¹ : Rˣ) : R))) ∧
    -- Part 3: Theorem 1.7 of arXiv:2303.03823 (Desingularization + Conjecture 1.3 ⟹ Conjecture 1.6)
    (∀ (n : ℕ) (vdim : ℤ)
      (G : Fin (n + 1) → Type) [∀ i, AddCommGroup (G i)]
      (H : Fin n → Type) [∀ i, AddCommGroup (H i)]
      (pr : ∀ i : Fin n, G i.succ →+ G i.castSucc)
      (p : ∀ i : Fin n, H i →+ G i.castSucc)
      (vir : ∀ i : Fin (n + 1), G i)
      (dimZ : Fin n → ℕ)
      (rk : Fin n → ℤ)
      (wedgeTerm : ∀ i : Fin n, ℕ → H i),
      vir (Fin.last n) = 0 →
      (∀ i : Fin n, rk i = (dimZ i : ℤ) - vdim) →
      (∀ i : Fin n, rk i < 0 → pr i (vir i.succ) = vir i.castSucc) →
      (∀ i : Fin n, 0 ≤ rk i →
        pr i (vir i.succ) = vir i.castSucc +
          p i (∑ l ∈ Finset.Icc (-(rk i)) 0,
            zhaoSign (l - 1) • wedgeTerm i (l + rk i).toNat)) →
      let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => 0 ≤ rk i)
      (∀ i ∈ S, (dimZ i : ℤ) = ((rk i).toNat : ℤ) + vdim) ∧
      vir 0 = ∑ i ∈ S,
        (chainPushforward pr i.castSucc) (p i
          (∑ j ∈ Finset.range ((rk i).toNat + 1),
            ((-1 : ℤ) ^ ((rk i).toNat - j)) • wedgeTerm i j))) := by
  sorry

end OMA.S_arxiv_2303_03823
