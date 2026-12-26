import OMAReductions.R_Erdos396_erdos_396_R11_H2_R3

/-!
Sieve out large squares after finding a family with a single carry per prime.
The elementary tail estimate H1 follows by covering with multiples of d²
for B < d ≤ X and summing floor(X/d²) ≤ floor(X/(d-1)) - floor(X/d).
The cutoff in H2 can be arbitrarily large compared with the fixed modulus.
-/
namespace OMA.R_Erdos396_erdos_396_R11_H2_R3_H2_R1
open Finset

private theorem single {p m r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    (ho : Odd ((2*m)/p^r)) :
    let L := Nat.log p (2*m)
    1 ≤ L ∧
    (1 = L → p ≤ 2*(m % p) ∧ ∀ d : ℕ, 1 ≤ d → d < 1 → p ≤ 2*((m/p^d)%p)+1) ∧
    (1 < L → 1 ≤ ((Icc 1 L).filter (fun j => Odd ((2*m)/p^j))).card) := by
  have hpow : p^r ≤ 2*m := by
    by_contra! h
    rw [Nat.div_eq_of_lt h] at ho
    exact (by decide : ¬ Odd (0 : ℕ)) ho
  have hu := Nat.le_log_of_pow_le hp.one_lt hpow
  refine ⟨hr.trans hu, ?_, fun _ => card_pos.mpr ⟨r, mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hr, hu⟩, ho⟩⟩⟩
  intro heq
  refine ⟨?_, fun d hd hd' => by omega⟩
  have h : r = 1 := by omega
  rw [h, pow_one] at ho
  by_contra! hlt
  have hm : 2*m = 2*(m%p) + p*(2*(m/p)) := by
    calc
      _ = 2*(m%p + p*(m/p)) := by rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [hm, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hlt, zero_add] at ho
  obtain ⟨w, hw⟩ := ho
  omega

/-- An elementary square divisor tail bound, independent of any progression. -/
def H1 : Prop :=
  ∀ B X : ℕ, 0 < B → ∃ T : Finset ℕ, T.card ≤ X / B ∧
    ∀ a : ℕ, 0 < a → a ≤ X → ∀ d : ℕ, B < d → d^2 ∣ a → a ∈ T

/-- Find sufficiently many points with one odd quotient per prime.
Only finitely many primes are subject to a square restriction. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B X : ℕ, 2*k+2 ≤ B ∧ ∃ S : Finset ℕ,
    (k+1)*(X/B) < S.card ∧ ∀ n ∈ S, k+1 < n ∧ n ≤ X ∧
    ((k+1).factorial)^((k+1)^2) ∣ n+1 ∧ (2*k+2).factorial ∣ n+1 ∧
    ∀ p : ℕ, p.Prime → 2*k+2 < p → ∀ i ≤ k, p ∣ n-i →
      (p ≤ B → ¬ p^2 ∣ n-i) ∧ ∃ r : ℕ, 1 ≤ r ∧ Odd ((2*((n-i)/p))/p^r)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R11_H2_R3.H2 := by
  intro tail many k
  obtain ⟨B, X, hb, S, hs, good⟩ := many k
  obtain ⟨T, ht, cover⟩ := tail B X (by omega)
  let U := ((range (k+1)) ×ˢ T).image (fun a => a.1 + a.2)
  have hu : U.card < S.card := by
    apply lt_of_le_of_lt card_image_le
    rw [card_product, card_range]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ ht) hs
  obtain ⟨n, hn, havoid⟩ := exists_mem_notMem_of_card_lt_card hu
  obtain ⟨hkn, hx, ha, hf, hg⟩ := good n hn
  refine ⟨n, hkn, ha, hf, ?_⟩
  intro p hp hpk i hi hd
  obtain ⟨small, r, hr, ho⟩ := hg p hp hpk i hi hd
  have hnz : n-i ≠ 0 := by omega
  have hsq : ¬ p^2 ∣ n-i := by
    intro h
    by_cases hpb : p ≤ B
    · exact small hpb h
    apply havoid
    exact mem_image.mpr ⟨(i,n-i), mem_product.mpr ⟨mem_range.mpr (by omega),
      cover (n-i) (by omega) (by omega) p (by omega) h⟩, by dsimp; omega⟩
  have hpos := hp.factorization_pos_of_dvd hnz hd
  rw [hp.pow_dvd_iff_le_factorization hnz] at hsq
  have he : (n-i).factorization p = 1 := by omega
  dsimp only
  rw [he, pow_one]
  exact single hp hr ho

end OMA.R_Erdos396_erdos_396_R11_H2_R3_H2_R1
