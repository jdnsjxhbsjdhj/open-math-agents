import OMAReductions.R_oeis_a326381_R1_H1_R1

/-!
# Brazilian representations of primes through 300

Bernard Schott, https://oeis.org/A326381. Statement by Sudharsan
Rajendiran, reduction by RicoMinovo (PR 161859), finite split by
walterreade (receipt 137170). See also perturbedmuffin's note 538503.

A prime cannot have a repeated two-digit expansion in an allowed base,
since b+1 would divide it. Thus all relevant bases satisfy b² ≤ p.
For p ≤ 300 the resulting search needs only bases 2 through 17.
-/

namespace BrazilianBases300

open OMA.S_oeis_a326381

private theorem base_sq_le {p b : ℕ} (hp : p.Prime) (hb : 2 ≤ b)
    (hi : b ≤ p - 2) (h : (Nat.digits b p).toFinset.card = 1) : b^2 ≤ p := by
  by_contra! ht
  have hq : 0 < p / b := Nat.div_pos (by omega) (by omega)
  have hl : p / b < b := (Nat.div_lt_iff_lt_mul (by omega)).2 (by simpa [pow_two] using ht)
  rw [Nat.digits_of_two_le_of_pos hb hp.pos, Nat.digits_of_lt _ _ hq.ne' hl] at h
  have hd : p % b = p / b := by
    by_contra ne
    simp [ne] at h
  have dvd : b + 1 ∣ p := by
    refine ⟨p / b, ?_⟩
    rw [add_mul, one_mul, add_comm]
    simpa only [hd] using (Nat.mod_add_div p b).symm
  rcases (Nat.dvd_prime hp).mp dvd with h1 | h2 <;> omega

private def small (p : ℕ) : ℕ :=
  ((Finset.Icc 2 (min (p - 2) 17)).filter (fun b => (Nat.digits b p).toFinset.card = 1)).card

private theorem truncate {p : ℕ} (hp : p.Prime) (hle : p ≤ 300) :
    beta p = small p := by
  unfold beta small
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]
  constructor
  · rintro ⟨⟨hb,hi⟩,h⟩
    refine ⟨⟨hb,hi,?_⟩,h⟩
    have hsq := base_sq_le hp hb hi h
    by_contra! hlarge
    nlinarith
  · rintro ⟨⟨hb,hi,_⟩,h⟩
    exact ⟨⟨hb,hi⟩,h⟩

set_option maxRecDepth 4096 in
private theorem check : ∀ i : Fin 301, i.val.Prime → small i.val = 2 → i.val = 31 := by
  decide +kernel

end BrazilianBases300

open BrazilianBases300 in
theorem OMA.solution : OMA.R_oeis_a326381_R1_H1_R1.H1 := by
  rintro p hle ⟨hp, _, h⟩
  refine Or.inl (check ⟨p, Nat.lt_succ_of_le hle⟩ hp ?_)
  have hd : p.divisors.card = 2 := by simp [hp.divisors, Ne.symm hp.ne_one]
  rw [hd, truncate hp hle] at h
  norm_num at h
  exact_mod_cast h
