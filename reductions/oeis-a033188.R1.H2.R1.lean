import OMAReductions.R_oeis_a033188_R1

/-!
For prime length p and short step j*(p-1)#, use a prime q>p to locate
the unique index struck modulo q. If the strike misses the progression,
the complementary index s lies in the short range 1,...,q-p.
This refines the prime-start obstruction of the existing A033188 reduction, which already handles p ≤ 97.
-/
namespace OMA.R_oeis_a033188_R1_H2_R1

/-- A modular covering certificate beyond the parent's cutoff and through 199. -/
def H1 : Prop := ∀ p : Fin 200, 97 < p.val → p.val.Prime →
  ∀ j : Fin p.val, 0 < j.val →
    ∃ q : ℕ, q.Prime ∧ p.val < q ∧ q < p.val + primorial (p.val-1) ∧
      ∀ s, 0 < s → s ≤ q-p.val →
        ¬ s * (primorial (p.val-1) * j.val) ≡ p.val [MOD q]

/-- For each remaining multiplier a prime excludes every complementary index. -/
def H2 : Prop := ∀ p j : ℕ, 199 < p → p.Prime → 0 < j → j < p →
  ∃ q : ℕ, q.Prime ∧ p < q ∧ q < p + primorial (p-1) ∧
    ∀ s, 0 < s → s ≤ q-p → ¬ s * (primorial (p-1) * j) ≡ p [MOD q]

private theorem crosses {p d q : ℕ} (hq : q.Prime) (hlo : p < q)
    (hpos : 0 < p) (hub : q < p+d) (hunit : ¬ q ∣ d)
    (noMiss : ∀ s, 0 < s → s ≤ q-p → ¬ s*d ≡ p [MOD q]) :
    ∃ i < p, ¬ (p+i*d).Prime := by
  let : Fact q.Prime := ⟨hq⟩
  let z : ZMod q := -(p : ZMod q) / d
  have du : (d : ZMod q) ≠ 0 := fun e => hunit ((ZMod.natCast_eq_zero_iff ..).mp e)
  have hit : (p : ZMod q) + (z.val : ZMod q) * d = 0 := by
    simp [z, div_mul_cancel₀ _ du]
  have div : q ∣ p + z.val*d := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; exact hit)
  have nz : 0 < z.val := by
    by_contra! h
    have e : z.val = 0 := by omega
    simp [e] at div
    exact (Nat.not_dvd_of_pos_of_lt hpos hlo) div
  have lt := z.val_lt
  have inside : z.val < p := by
    by_contra! h
    apply noMiss (q-z.val) (by omega) (by omega)
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    push_cast [Nat.cast_sub lt.le]
    rw [ZMod.natCast_self, zero_sub, neg_mul]
    linear_combination -hit
  refine ⟨z.val,inside,fun prime => ?_⟩
  have e := (prime.eq_one_or_self_of_dvd q div).resolve_left hq.ne_one
  have le : d ≤ z.val*d := Nat.le_mul_of_pos_left _ nz
  omega

theorem main : H1 → H2 → OMA.R_oeis_a033188_R1.H2 := by
  intro small large p hp97 hp j hj0 hj
  obtain ⟨q,hq,lo,hi,miss⟩ : ∃ q : ℕ, q.Prime ∧ p < q ∧ q < p + primorial (p-1) ∧
      ∀ s, 0 < s → s ≤ q-p → ¬ s*(primorial (p-1)*j) ≡ p [MOD q] := by
    by_cases h : p < 200
    · exact small ⟨p,h⟩ hp97 hp ⟨j,hj⟩ hj0
    · exact large p j (by omega) hp hj0 hj
  have unit : ¬ q ∣ primorial (p-1)*j := by
    intro div
    rcases hq.dvd_mul.mp div with div | div
    · have mem := Nat.mem_primeFactors.mpr ⟨hq,div,(primorial_ne_zero _)⟩
      rw [primeFactors_primorial, Nat.mem_primesLE] at mem
      omega
    · exact (Nat.not_dvd_of_pos_of_lt hj0 (hj.trans lo)) div
  obtain ⟨i,hi',hc⟩ := crosses hq lo hp.pos
    (hi.trans_le (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hj0) _)) unit miss
  exact ⟨⟨i,hi'⟩,hc⟩

end OMA.R_oeis_a033188_R1_H2_R1
