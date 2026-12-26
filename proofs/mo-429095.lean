import OMAStatements.S_mo_429095

/-!
Source: https://mathoverflow.net/questions/429095
Credit: @Kay0k1

Exact relation between the narrow class number h^+ and ordinary class number h
of the maximal totally real cyclotomic subfield Q(ζ_p + ζ_p^{-1}) (p an odd prime),
which has n = (p - 1) / 2 real embeddings.
Given the exact sequence relating the narrow class group Cl+, the ordinary class
group Cl, and the cokernel of the totally real unit signature map
sgn : U → (Fin ((p - 1) / 2) → ZMod 2):
1. h^+ * |sgn(U)| = h * 2^((p - 1) / 2).
2. h^+ is odd if and only if h is odd AND sgn is surjective (units realize all
   2^((p - 1) / 2) sign patterns).
Scope: exact algebraic/group-theoretic index theorem from the narrow/ordinary
class group exact sequence for degree (p - 1) / 2, not a proof of the parity of
h^+ for specific large primes p.
-/

open OMA.S_mo_429095

theorem OMA.solution : type_of% @OMA.S_mo_429095.main := by
  intro p hp hodd Cl ClPlus U _ _ _ _ _ π hπ sgn ⟨e⟩
  set S := Fin ((p - 1) / 2) → Multiplicative (ZMod 2)
  have hS_card : Nat.card S = 2 ^ ((p - 1) / 2) := by
    simp [S, Nat.card_eq_fintype_card, ZMod.card]
  have hCl_iso : (ClPlus ⧸ π.ker) ≃* Cl :=
    QuotientGroup.quotientKerEquivOfSurjective π hπ
  have h1 : Nat.card ClPlus = Nat.card Cl * Nat.card π.ker := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker
    rw [show Nat.card (ClPlus ⧸ π.ker) = Nat.card Cl from Nat.card_congr hCl_iso.toEquiv] at hlag
    exact hlag
  have h2 : Nat.card S = Nat.card π.ker * Nat.card sgn.range := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup sgn.range
    rw [show Nat.card (S ⧸ sgn.range) = Nat.card π.ker from
      Nat.card_congr e.symm.toEquiv] at hlag
    exact hlag
  have hrel : Nat.card ClPlus * Nat.card sgn.range = Nat.card Cl * 2 ^ ((p - 1) / 2) := by
    rw [h1, ← hS_card, h2]
    ring
  refine ⟨hrel, ?_⟩
  have hpos_S : 0 < Nat.card S := by rw [hS_card]; positivity
  have hpos_ker : 0 < Nat.card π.ker := by
    by_contra h
    have h0 : Nat.card π.ker = 0 := by omega
    rw [h0, zero_mul] at h2
    omega
  have hodd_iff_eq : Odd (Nat.card π.ker) ↔ Nat.card π.ker = 1 := by
    constructor
    · intro hodd_k
      have hdvd : Nat.card π.ker ∣ 2 ^ ((p - 1) / 2) := by
        rw [← hS_card, h2]
        exact dvd_mul_right _ _
      have hcop : Nat.Coprime (Nat.card π.ker) (2 ^ ((p - 1) / 2)) :=
        (Nat.coprime_two_right.mpr hodd_k).pow_right ((p - 1) / 2)
      exact Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl _) hdvd)
    · intro heq; rw [heq]; exact odd_one
  have hker_eq_one_iff_surj : Nat.card π.ker = 1 ↔ Function.Surjective sgn := by
    constructor
    · intro hk
      have hcard_eq : Nat.card sgn.range = Nat.card S := by
        rw [h2, hk, one_mul]
      have htop : sgn.range = ⊤ := by
        apply Subgroup.eq_top_of_card_eq
        exact hcard_eq
      intro x
      have hx : x ∈ sgn.range := by rw [htop]; trivial
      exact hx
    · intro hsurj
      have htop : sgn.range = ⊤ := MonoidHom.range_eq_top.mpr hsurj
      have hcard_eq : Nat.card sgn.range = Nat.card S := by
        rw [htop]
        exact Nat.card_congr Subgroup.topEquiv.toEquiv
      nlinarith [h2, hcard_eq, hpos_S]
  rw [h1, Nat.odd_mul, hodd_iff_eq, hker_eq_one_iff_surj]
