import OMAReductions.R_Erdos17_erdos_17_R2

/-!
# Sieving a shifted prime up to the cube root

Write X = a + k². Among prime offsets r ≤ k² keep those for which every
prime divisor of a + r exceeds the cube root of X. A composite survivor
is a product of two primes. We count the distinct-factor products by
switching from the offset r to the two factors, and bound the diagonal
separately by spacing of squares.

The common comparison scale uses a / φ(a) to allow for primes dividing
the shift and two binary logarithms for the two prime densities.
-/

namespace OMA.R_Erdos17_erdos_17_R2_H1_R1

/-- Lower sieve estimate. This counts rough values, allowing composite shifts. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, ∀ a : ℕ, 0 < a → Even a → a ≤ 2 * k ^ 4 →
    let X := a + k ^ 2
    let B := (2 * k ^ 2 * a) /
      (Nat.totient a * (Nat.log2 (k ^ 2) + 1) * (Nat.log2 X + 1))
    k + B < ((Finset.Icc 2 (k ^ 2)).filter
      (fun r : ℕ ↦ r.Prime ∧ X < (a + r).minFac ^ 3)).card

/-- Upper estimate for products of two distinct primes in the shifted
interval with prime offset. The smaller factor is above the sieve cutoff. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, ∀ a : ℕ, 0 < a → Even a → a ≤ 2 * k ^ 4 →
    let X := a + k ^ 2
    let B := (2 * k ^ 2 * a) /
      (Nat.totient a * (Nat.log2 (k ^ 2) + 1) * (Nat.log2 X + 1))
    ∀ T : Finset (ℕ × ℕ), (∀ z ∈ T, z.1.Prime ∧ z.2.Prime ∧ z.1 < z.2 ∧
      X < z.1 ^ 3 ∧ a < z.1 * z.2 ∧ z.1 * z.2 ≤ X ∧ (z.1 * z.2 - a).Prime) →
      T.card ≤ B

/-- A half-open interval of length k² contains at most k squares. -/
def H3 : Prop :=
  ∀ a k : ℕ, ∀ T : Finset ℕ, (∀ t ∈ T, a < t ^ 2 ∧ t ^ 2 ≤ a + k ^ 2) →
    T.card ≤ k

theorem square_bound : H3 := by
  intro a k T hT
  rcases T.eq_empty_or_nonempty with he | hn
  · simp [he]
  let m := T.min' hn
  have hm := (hT m (T.min'_mem hn)).1
  have hsub : T ⊆ Finset.Ico m (m + k) := by
    intro t ht
    refine Finset.mem_Ico.mpr ⟨T.min'_le t ht, ?_⟩
    by_contra! hle
    have hpow := Nat.pow_le_pow_left hle 2
    have ht' := (hT t ht).2
    nlinarith
  simpa using Finset.card_le_card hsub

/-- If the cofactor were composite, its own least prime factor would
give a third factor at least as large as the original least factor. -/
lemma prime_cofactor {n : ℕ} (hn : 2 ≤ n) (hc : ¬ n.Prime)
    (hrough : n < n.minFac ^ 3) : (n / n.minFac).Prime := by
  let q := n / n.minFac
  have he : n.minFac * q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hq : 2 ≤ q :=
    (Nat.minFac_prime (by omega : n ≠ 1)).two_le.trans (Nat.minFac_le_div (by omega) hc)
  by_contra hcomp
  have hd : q ∣ n := ⟨n.minFac, by rw [Nat.mul_comm, he]⟩
  have hmin : n.minFac ≤ q.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q ≠ 1)).two_le
      (dvd_trans (Nat.minFac_dvd q) hd)
  apply (not_le_of_gt hrough)
  calc
    n.minFac ^ 3 = n.minFac * n.minFac ^ 2 := by ring
    _ ≤ n.minFac * q := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hmin 2).trans
      (Nat.minFac_sq_le_self (by omega) hcomp))
    _ = n := he

theorem main : H1 → H2 → H3 → OMA.R_Erdos17_erdos_17_R2.H1 := by
  rintro ⟨K, hlower⟩ ⟨L, hupper⟩ hsquare
  refine ⟨max (max K L) 2, ?_⟩
  intro k hk i hi
  by_cases hz : i = 0
  · have hk2 : k ≤ k ^ 2 := Nat.le_self_pow (by decide) k
    exact ⟨2, Nat.prime_two, by simp [hz, Nat.prime_two], by omega⟩
  let a := 2 * i
  have ha : 0 < a := by dsimp [a]; omega
  have ha' : a ≤ 2 * k ^ 4 := Nat.mul_le_mul_left _ hi
  have hlo := hlower k (by omega) a ha (even_two_mul i) ha'
  have hup := hupper k (by omega) a ha (even_two_mul i) ha'
  let X := a + k ^ 2
  let B := (2 * k ^ 2 * a) /
    (Nat.totient a * (Nat.log2 (k ^ 2) + 1) * (Nat.log2 X + 1))
  let p (r : ℕ) := (a + r).minFac
  let q (r : ℕ) := (a + r) / p r
  let S := (Finset.Icc 2 (k ^ 2)).filter (fun r : ℕ ↦ r.Prime ∧ X < p r ^ 3)
  change k + B < S.card at hlo
  have prod (r : ℕ) : p r * q r = a + r := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have info (r : ℕ) (hr : r ∈ S) :
      2 ≤ r ∧ r ≤ k ^ 2 ∧ r.Prime ∧ X < p r ^ 3 := by
    obtain ⟨hi', hp'⟩ := Finset.mem_filter.mp hr
    exact ⟨(Finset.mem_Icc.mp hi').1, (Finset.mem_Icc.mp hi').2, hp'⟩
  by_contra hmiss
  have comp (r : ℕ) (hr : r ∈ S) : ¬ (a + r).Prime := by
    obtain ⟨_, hle, hp, _⟩ := info r hr
    exact fun h ↦ hmiss ⟨r, hp, h, hle⟩
  let D := S.filter (fun r ↦ p r = q r)
  let U := S.filter (fun r ↦ ¬ p r = q r)
  have diag (r : ℕ) (hr : r ∈ D) : p r ^ 2 = a + r := by
    rw [sq, ← prod r, (Finset.mem_filter.mp hr).2]
  have hd : D.card ≤ k := by
    have hinj : Set.InjOn p D := by
      intro r hr s hs he
      exact Nat.add_left_cancel ((diag r hr).symm.trans
        ((congrArg (fun t : ℕ ↦ t ^ 2) he).trans (diag s hs)))
    rw [← Finset.card_image_of_injOn hinj]
    apply hsquare a k
    intro t ht
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hr2, hrk, _⟩ := info r (Finset.mem_filter.mp hr).1
    rw [diag r hr]
    omega
  let f (r : ℕ) := (p r, q r)
  have hu : U.card ≤ B := by
    have hinj : Set.InjOn f U := by
      intro r _ s _ he
      exact Nat.add_left_cancel ((prod r).symm.trans
        ((congrArg (fun z : ℕ × ℕ ↦ z.1 * z.2) he).trans (prod s)))
    rw [← Finset.card_image_of_injOn hinj]
    apply hup
    intro z hz'
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz'
    obtain ⟨hrS, hne⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr2, hrk, hrp, hcube⟩ := info r hrS
    have hle : a + r ≤ X := Nat.add_le_add_left hrk a
    have hc := comp r hrS
    have hpq : p r ≤ q r := Nat.minFac_le_div (by omega) hc
    dsimp only [f]
    refine ⟨Nat.minFac_prime (by omega), prime_cofactor (by omega) hc (hle.trans_lt hcube),
      lt_of_le_of_ne hpq hne, hcube, ?_⟩
    rw [prod r, Nat.add_sub_cancel_left]
    exact ⟨by omega, hle, hrp⟩
  have hpart : D.card + U.card = S.card :=
    S.card_filter_add_card_filter_not (fun r ↦ p r = q r)
  omega

end OMA.R_Erdos17_erdos_17_R2_H1_R1
