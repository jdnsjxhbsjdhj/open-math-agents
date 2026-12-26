import FormalConjectures.Wikipedia.PrimeTriplets

/-!
# Prime triplets from a lower sieve and a semiprime estimate

Both orientations are counted on `[X, 2X)`, with `X = t^7` and sifting limit `z = t^3`.
Every composite survivor is a product of two primes larger than `z`. Mark one of the three
positions and write its value as `q * r`, with `q ≤ r`. Only the two other shifted values
still need to be sifted. Marking every possible position gives an upper bound even if a
single candidate has several composite entries. The two estimates use the same explicit
normalization. Neither estimate is proved here.
-/

namespace OMA.R_PrimeTriplets_prime_triplets_R2

/-- Infinitely often, the three-form sifted counts exceed the specified threshold. -/
def H1 : Prop :=
  ∀ M : ℕ, ∃ t ≥ M,
    let X := t ^ 7
    let z := t ^ 3
    let shifts (d : ℕ) : Finset ℕ := {0, d, 6}
    let sifted (d : ℕ) := (Finset.Ico X (2 * X)).filter fun n =>
      ∀ b ∈ shifts d, z < (n + b).minFac
    30 * X < X.log2 ^ 3 * ∑ d ∈ ({2, 4} : Finset ℕ), (sifted d).card

/-- Eventually the marked semiprime count with two sifted companion forms is small. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ t ≥ M,
    let X := t ^ 7
    let z := t ^ 3
    let shifts (d : ℕ) : Finset ℕ := {0, d, 6}
    let factors := (Finset.Icc (z + 1) (2 * X + 6).sqrt).filter Nat.Prime
    let partners (d a q : ℕ) := (Finset.Icc q ((2 * X + 6) / q)).filter fun r =>
      r.Prime ∧ X + a ≤ q * r ∧ q * r < 2 * X + a ∧
      ∀ b ∈ shifts d, b ≠ a → z < (q * r - a + b).minFac
    X.log2 ^ 3 * (∑ d ∈ ({2, 4} : Finset ℕ), ∑ a ∈ shifts d,
      ∑ q ∈ factors, (partners d a q).card) ≤ 30 * X

/-- Below the cube threshold a rough composite has a sorted pair of prime factors. -/
theorem factor_rough_composite {m z : ℕ} (hm : 2 ≤ m) (hrough : z < m.minFac)
    (hcube : m ≤ z ^ 3) (hn : ¬ m.Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ z < q ∧ q ≤ r ∧ q * r = m := by
  let q := m.minFac
  let r := m / q
  have hq : q.Prime := Nat.minFac_prime (by omega : m ≠ 1)
  have hqr : q ≤ r := Nat.minFac_le_div (by omega) hn
  have hprod : q * r = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  refine ⟨q, r, hq, ?_, hrough, hqr, hprod⟩
  by_contra hr
  have hr2 : 2 ≤ r := hq.two_le.trans hqr
  have hs : r.minFac.Prime := Nat.minFac_prime (by omega : r ≠ 1)
  have hsdiv : r.minFac ∣ m := (Nat.minFac_dvd r).trans (hprod ▸ dvd_mul_left r q)
  have hqs : q ≤ r.minFac := Nat.minFac_le_of_dvd hs.two_le hsdiv
  have hsq : q ^ 2 ≤ r := (Nat.pow_le_pow_left hqs 2).trans (Nat.minFac_sq_le_self (by omega) hr)
  have : z ^ 3 < m := calc
    z ^ 3 < q ^ 3 := Nat.pow_lt_pow_left hrough (by decide)
    _ = q * q ^ 2 := by ring
    _ ≤ q * r := Nat.mul_le_mul_left q hsq
    _ = m := hprod
  omega

/-- A finite sieve inequality for an arbitrary set of shifts in `[0, 6]`. -/
theorem cover_by_semiprimes (X z : ℕ) (S : Finset ℕ) (hX : 2 ≤ X)
    (hS : ∀ a ∈ S, a ≤ 6) (hcube : 2 * X + 6 ≤ z ^ 3) :
    let I := Finset.Ico X (2 * X)
    let Q := (Finset.Icc (z + 1) (2 * X + 6).sqrt).filter Nat.Prime
    let A := I.filter fun n => ∀ b ∈ S, z < (n + b).minFac
    let G := I.filter fun n => ∀ b ∈ S, (n + b).Prime
    let R (a q : ℕ) := (Finset.Icc q ((2 * X + 6) / q)).filter fun r =>
      r.Prime ∧ X + a ≤ q * r ∧ q * r < 2 * X + a ∧
      ∀ b ∈ S, b ≠ a → z < (q * r - a + b).minFac
    A.card ≤ G.card + ∑ a ∈ S, ∑ q ∈ Q, (R a q).card := by
  intro I Q A G R
  classical
  let B (a q : ℕ) := (R a q).image (fun r => q * r - a)
  have hcover : A ⊆ G ∪ S.biUnion (fun a => Q.biUnion (B a)) := by
    intro n hn
    obtain ⟨hblock, hsift⟩ := Finset.mem_filter.mp hn
    by_cases hprime : ∀ b ∈ S, (n + b).Prime
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hblock, hprime⟩)
    push Not at hprime
    obtain ⟨a, ha, hcomp⟩ := hprime
    obtain ⟨hx, hx'⟩ := Finset.mem_Ico.mp hblock
    have ha6 := hS a ha
    obtain ⟨q, r, hq, hr, hqz, hqr, he⟩ :=
      factor_rough_composite (by omega : 2 ≤ n + a) (hsift a ha) (by omega) hcomp
    have hsq : q * q ≤ 2 * X + 6 := (Nat.mul_le_mul_left q hqr).trans (by omega)
    have hqQ : q ∈ Q := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.le_sqrt.mpr hsq⟩, hq⟩
    have hbound : r ≤ (2 * X + 6) / q := (Nat.le_div_iff_mul_le hq.pos).mpr (by
      rw [Nat.mul_comm r q]; omega)
    have hn' : q * r - a = n := by omega
    have hrR : r ∈ R a q := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨hqr, hbound⟩, hr, by omega, by omega, ?_⟩
      intro b hb _
      rw [hn']; exact hsift b hb
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, ha,
      Finset.mem_biUnion.mpr ⟨q, hqQ, Finset.mem_image.mpr ⟨r, hrR, hn'⟩⟩⟩)
  calc
    A.card ≤ (G ∪ S.biUnion (fun a => Q.biUnion (B a))).card := Finset.card_le_card hcover
    _ ≤ G.card + (S.biUnion (fun a => Q.biUnion (B a))).card := Finset.card_union_le _ _
    _ ≤ G.card + ∑ a ∈ S, ∑ q ∈ Q, (R a q).card := by
      apply Nat.add_le_add_left
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a _ => ?_)
      exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun q _ => Finset.card_image_le)

/-- Both orientations contribute to the same lower and upper estimates. -/
theorem main : H1 → H2 → type_of% @PrimeTriplets.prime_triplets := by
  intro hl hu
  obtain ⟨M, hu⟩ := hu
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨t, ht, hl⟩ := hl (max (max M (N + 1)) 2)
  have ht2 : 2 ≤ t := by omega
  have hupper := hu t (by omega)
  let X := t ^ 7
  let z := t ^ 3
  let D : Finset ℕ := {2, 4}
  let shifts (d : ℕ) : Finset ℕ := {0, d, 6}
  let Q := (Finset.Icc (z + 1) (2 * X + 6).sqrt).filter Nat.Prime
  let A (d : ℕ) := (Finset.Ico X (2 * X)).filter fun n => ∀ b ∈ shifts d, z < (n + b).minFac
  let G (d : ℕ) := (Finset.Ico X (2 * X)).filter fun n => ∀ b ∈ shifts d, (n + b).Prime
  let R (d a q : ℕ) := (Finset.Icc q ((2 * X + 6) / q)).filter fun r =>
    r.Prime ∧ X + a ≤ q * r ∧ q * r < 2 * X + a ∧
    ∀ b ∈ shifts d, b ≠ a → z < (q * r - a + b).minFac
  change 30 * X < X.log2 ^ 3 * ∑ d ∈ D, (A d).card at hl
  change X.log2 ^ 3 * (∑ d ∈ D, ∑ a ∈ shifts d, ∑ q ∈ Q, (R d a q).card) ≤ 30 * X at hupper
  have hlarge : 128 ≤ X := Nat.pow_le_pow_left ht2 7
  have hsq : 4 ≤ t ^ 2 := Nat.pow_le_pow_left ht2 2
  have hcube : 2 * X + 6 ≤ z ^ 3 := calc
    2 * X + 6 ≤ X * 4 := by omega
    _ ≤ X * t ^ 2 := Nat.mul_le_mul_left _ hsq
    _ = z ^ 3 := by dsimp [X, z]; ring
  have hex : ∃ d ∈ D, (G d).Nonempty := by
    by_contra hnone
    push Not at hnone
    have hbound : (∑ d ∈ D, (A d).card) ≤ ∑ d ∈ D, ∑ a ∈ shifts d, ∑ q ∈ Q, (R d a q).card := by
      apply Finset.sum_le_sum
      intro d hd
      have hshift : ∀ a ∈ shifts d, a ≤ 6 := by
        simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
        intro a ha
        simp only [shifts, Finset.mem_insert, Finset.mem_singleton] at ha
        omega
      have hc := cover_by_semiprimes X z (shifts d) (by omega) hshift hcube
      change (A d).card ≤ (G d).card + ∑ a ∈ shifts d, ∑ q ∈ Q, (R d a q).card at hc
      have hg : G d = ∅ := hnone d hd
      simpa [hg] using hc
    exact (not_le_of_gt hl) ((Nat.mul_le_mul_left _ hbound).trans hupper)
  obtain ⟨d, hd, n, hn⟩ := hex
  obtain ⟨hblock, hpr⟩ := Finset.mem_filter.mp hn
  have hfirst := hpr 0 (by simp [shifts])
  have hmid := hpr d (by simp [shifts])
  have hlast := hpr 6 (by simp [shifts])
  have hnX := (Finset.mem_Ico.mp hblock).1
  have htX : t ≤ X := Nat.le_self_pow (by decide) t
  refine ⟨n, ⟨Nat.prime_iff.mp (by simpa using hfirst), ?_, Nat.prime_iff.mp hlast⟩, by omega⟩
  simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl
  · exact Or.inl (Nat.prime_iff.mp hmid)
  · exact Or.inr (Nat.prime_iff.mp hmid)

end OMA.R_PrimeTriplets_prime_triplets_R2
