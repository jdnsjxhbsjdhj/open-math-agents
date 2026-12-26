import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open IsDedekindDomain NumberField Ideal
open scoped MatrixGroups PowerSeries

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ v : HeightOneSpectrum (𝓞 ℚ),
  ¬ Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ∣ m →
  ∃ c : ℕ, ∀ (l : ℕ) [Fact l.Prime], c < l →
  ∀ (D : Type) [Field D] [NumberField D],
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (_ : Algebra D L)
    (X : AddSubgroup (Gamma0 m → ZMod l))
    (r : (L ≃ₐ[ℚ] L) →* AddMonoid.End X) (N : ℕ → X → X),
  (∃ ζ : L, IsPrimitiveRoot ζ l) ∧
  (∀ u, u ∈ X ↔ ∃ a : Gamma0 m → ℤ, (∀ g h, a (g*h) = a g + a h) ∧ ∀ g, u g = (a g : ZMod l)) ∧
  (∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver v.asIdeal),
    ∀ i ∈ Q.inertia (L ≃ₐ[ℚ] L), r i = 1) ∧
  (∀ q : ℕ, q.Prime → ¬ q ∣ m → ∀ x : X,
    (∀ i, r i (N q x) = N q (r i x)) ∧
    ∀ (a : Gamma0 m) (s : Equiv.Perm (Fin (q+1))) (d : Fin (q+1) → Gamma0 m),
    let α := fun (j : Fin (q+1)) (z : ℍ) => if j.val = q then
      ofComplex ((q:ℂ)*(z:ℂ)) else ofComplex (((z:ℂ)+(j.val:ℂ))/(q:ℂ))
    (∀ j z, α j ((a : SL(2, ℤ)) • z) = (d j : SL(2, ℤ)) • α (s j) z) →
    (N q x).val a = ∑ j, x.val (d j)) ∧
  ∃ B : ℕ, ∀ (q : ℕ) (hq : q.Prime), B < q →
    ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
      (_ : Finite (𝓞 L ⧸ Q)),
    let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
    ∃ (k : Type) (_ : Field k) (_ : CharP k q) (σ : k ≃+* k)
      (R : Type) (_ : CommRing R) (π : R →+* k) (ζ : R)
      (S : Submonoid (k⟦X⟧)) (U : X → k⟦X⟧),
    let E := PowerSeries.expand q hq.ne_zero (R := R)
    let P := fun f h : k⟦X⟧ => ∃ a b : S, f * a.val ^ l = h * b.val ^ l
    IsPrimitiveRoot ζ q ∧ (∀ t, σ t = t ^ q) ∧ 0 ∉ S ∧ (∀ x, U x ∈ S) ∧
    (∀ x y, P (U x) (U y) → x = y) ∧
    (∀ x y, P (U (x+y)) (U x * U y)) ∧
    ∀ x, P (U (r g x)) (PowerSeries.map σ.toRingHom (U x)) ∧
      P (U (r g⁻¹ x)) (PowerSeries.map σ.symm.toRingHom (U x)) ∧
      ∃ F V : R⟦X⟧, PowerSeries.map π F = U x ∧ P (U (N q x)) (PowerSeries.map π V) ∧
        E V = E (E F) * ∏ j ∈ Finset.range q, PowerSeries.rescale (ζ ^ j) F

def H2 : Prop :=
  ∀ (X : Type) [AddCommGroup X] (l q : ℕ) (hq : q.Prime)
    (k : Type) [Field k] [CharP k q] (σ : k ≃+* k)
    (R : Type) [CommRing R] (π : R →+* k) (ζ : R)
    (S : Submonoid (k⟦X⟧)) (U : X → k⟦X⟧),
  let E := PowerSeries.expand q hq.ne_zero (R := R)
  let P := fun f h : k⟦X⟧ => ∃ a b : S, f * a.val ^ l = h * b.val ^ l
  IsPrimitiveRoot ζ q → (∀ t, σ t = t ^ q) →
  (∀ x y, P (U x) (U y) → x = y) →
  (∀ x y, P (U (x+y)) (U x * U y)) →
  ∀ x a b c, P (U a) (PowerSeries.map σ.toRingHom (U x)) →
    P (U b) (PowerSeries.map σ.symm.toRingHom (U x)) →
    ∀ F V : R⟦X⟧, PowerSeries.map π F = U x →
    P (U c) (PowerSeries.map π V) →
    E V = E (E F) * ∏ j ∈ Finset.range q, PowerSeries.rescale (ζ ^ j) F →
    c = a + q • b

def H3 : Prop :=
  ∀ (m n l : ℕ) [Fact l.Prime] (A : Gamma0 m → Fin n → ℤ) (γ : Fin n → Gamma0 m)
    (X : AddSubgroup (Gamma0 m → ZMod l)),
    ((∀ a b, A (a*b) = A a + A b) ∧
    (∀ i j, A (γ i) j = if i = j then 1 else 0) ∧
    (∀ u : Gamma0 m → ℂ, (∀ a b, u (a*b) = u a + u b) →
      ∀ a, u a = ∑ j, (A a j : ℂ) * u (γ j))) →
    (∀ u, u ∈ X ↔ ∃ a : Gamma0 m → ℤ, (∀ g h, a (g*h) = a g + a h) ∧
      ∀ g, u g = (a g : ZMod l)) →
    ∃ e : X ≃+ (Fin n → ZMod l), (∀ x i, e x i = x.val (γ i)) ∧
      ∀ (x : X) g, x.val g = ∑ j, (A g j : ZMod l) * e x j

def H4 : Prop :=
  ∀ (X G : Type) [AddCommGroup X] [Group G] (l n : ℕ) [Fact l.Prime]
    (e : X ≃+ (Fin n → ZMod l)) (r : G →* AddMonoid.End X),
    ∃ ρ : G →* Matrix (Fin n) (Fin n) (ZMod l),
      ∀ g x, (ρ g).mulVec (e x) = e (r g x)

theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro geometry transfer coords realise m hm n A γ hA T hT v p hp
  obtain ⟨c, hc⟩ := geometry m hm v hp
  refine ⟨c, ?_⟩
  intro l _ hl D _ _
  obtain ⟨L, fL, nL, gL, alg, X, r, N, hroot, hX, hi, hN, B, hB⟩ := hc l hl D
  obtain ⟨e, he, span⟩ := coords m n l A γ X hA hX
  obtain ⟨ρ, hρ⟩ := realise X (L ≃ₐ[ℚ] L) l n e r
  let M := fun q => (T q).map (Int.castRingHom (ZMod l))
  have action (q : ℕ) (hq : q.Prime) (hmq : ¬ q ∣ m) (x : X) :
      (M q).mulVec (e x) = e (N q x) := by
    funext i
    obtain ⟨s, d, hd, row⟩ := hT q hq hmq i
    rw [he, (hN q hq hmq x).2 (γ i) s d hd]
    simp only [M, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom,
      row, Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (span x (d j)).symm
  have extM {J K : Matrix (Fin n) (Fin n) (ZMod l)}
      (h : ∀ x : X, J.mulVec (e x) = K.mulVec (e x)) : J = K := by
    apply Matrix.ext_iff_mulVec.mpr
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    exact h x
  refine ⟨L, fL, nL, gL, alg, ρ, hroot, ?_, ?_, max B m, ?_⟩
  · intro q hq hmq g
    change M q * ρ g = ρ g * M q
    apply extM
    intro x
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hρ,
      action q hq hmq, action q hq hmq, hρ, (hN q hq hmq x).1 g]
  · intro Q hQ hv i h
    apply extM
    intro x
    rw [hρ, hi Q hQ hv i h, AddMonoid.End.one_apply, Matrix.one_mulVec]
  · intro q hq hb Q hQ hov fin
    let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
    have hmq := Nat.not_dvd_of_pos_of_lt hm (show m < q by omega)
    obtain ⟨k, fk, ck, σ, R, rR, π, ζ, S, U, hζ, hσ, _, _, hinj, hadd, hd⟩ :=
      hB q hq (by omega) Q hQ hov fin
    change ρ g + (q : ZMod l) • ρ g⁻¹ = M q
    apply extM
    intro x
    obtain ⟨ha, hb', F, V, hu, hv, hn⟩ := hd x
    have eq : N q x = r g x + q • r g⁻¹ x :=
      transfer X l q hq k σ R π ζ S U hζ hσ hinj hadd x (r g x) (r g⁻¹ x) (N q x)
        ha hb' F V hu hv hn
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, hρ, hρ, action q hq hmq, eq,
      map_add, map_nsmul, Nat.cast_smul_eq_nsmul]

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
