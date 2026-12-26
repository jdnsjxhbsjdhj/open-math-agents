import OMAStatements.S_mo_314392

-- Reduction mo-314392.R3 of Integers with fixed number of prime factors in arithmetic progression
-- Credit: @tjark

/-!
Use homogeneous forms mᵢ u + cᵢ v. Cross-coprimality guarantees admissibility:
for each prime, one whole column avoids it, so either (1,0) or (0,1) works.
A lower bound for simultaneous prime powers in a square of side N = t⁴
suffices at scale N^(7/4). This is weaker than the expected order
N² / (log N)^(k+1) from Green and Tao, Linear equations in primes.
The second step is elementary in principle: there are O(√N log N) proper
powers up to a constant times N, each with at most N preimages.
-/

open Filter Finset
open scoped Classical

namespace OMA.R_mo_314392_R3

/-- A lower bound on the support of a product of von Mangoldt weights. -/
def H1 : Prop :=
  ∀ (k : ℕ) (c m : Fin (k + 1) → ℕ), (∀ j, 0 < m j) →
    (∀ i j, Nat.Coprime (c i) (m j)) →
    (∀ i j, i ≠ j → c i * m j ≠ c j * m i) →
    ∀ᶠ t : ℕ in atTop,
      t ^ 7 ≤ ((Icc 1 (t ^ 4) ×ˢ Icc 1 (t ^ 4)).filter
        (fun z => ∀ j, IsPrimePow (m j * z.1 + c j * z.2))).card

/-- Proper prime powers in one form contribute negligibly at this scale. -/
def H2 : Prop :=
  ∀ (m c K : ℕ), 0 < m → ∀ᶠ t : ℕ in atTop,
    K * ((Icc 1 (t ^ 4) ×ˢ Icc 1 (t ^ 4)).filter
      (fun z => IsPrimePow (m * z.1 + c * z.2) ∧ ¬ (m * z.1 + c * z.2).Prime)).card < t ^ 7

-- CRT proof adapted from proofs/mo-314392.R1.H1.lean and reductions/mo-314392.R1.lean
-- in lefttosolve2/open-math-agents.
open Nat in
lemma normalize :
  ∀ (k : ℕ) (a : Fin (k + 1) → ℕ), (∀ j, 0 < a j) →
    ∃ (s M : ℕ) (p c m : Fin (k + 1) → ℕ),
      (∀ j, (p j).Prime ∧ 0 < m j ∧
        p j ^ (a j - 1) * c j = s + j.val ∧
        p j ^ (a j - 1) * m j = M) ∧
      ∀ j, Nat.Coprime (c j) M := by
  classical
  intro k a ha
  let p (j : Fin (k+1)) := Nat.nth Nat.Prime (k+2+j.val)
  have hp (j) : (p j).Prime := Nat.prime_nth_prime _
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have large (j) : k+1 < p j := by
    have h := hmono.le_apply (x := k+2+j.val)
    exact lt_of_lt_of_le (by omega : k+1 < k+2+j.val) h
  have distinct : Function.Injective p := by
    intro i j h
    have h' := hmono.injective h
    exact Fin.ext (by omega)
  let w (j : Fin (k+1)) := (p j)^(a j - 1)
  let modl (j : Fin (k+1)) := w j * p j
  have hw (j) : 0 < w j := pow_pos (hp j).pos _
  have hm (j) : modl j = (p j)^(a j) := by
    change (p j)^(a j-1) * p j = (p j)^(a j)
    rw [← pow_succ, Nat.sub_add_cancel (ha j)]
  let residue (j : Fin (k+1)) := w j * (k+1) - j.val
  obtain ⟨s, hs⟩ := Nat.chineseRemainderOfFinset residue modl Finset.univ
    (fun j _ => (Nat.mul_pos (hw j) (hp j).pos).ne') (by
      intro i _ j _ hij
      change (modl i).Coprime (modl j)
      rw [hm, hm]
      exact (((Nat.coprime_primes (hp i) (hp j)).mpr (fun e => hij (distinct e))).pow_left _).pow_right _)
  have eqm (j : Fin (k+1)) : s+j.val ≡ w j * (k+1) [MOD modl j] := by
    have h := (hs j (Finset.mem_univ _)).add_right j.val
    have big : j.val ≤ w j * (k+1) := by
      have h' := Nat.mul_le_mul_right (k+1) (show 1 ≤ w j from hw j)
      simp only [one_mul] at h'
      exact j.isLt.le.trans h'
    simpa [residue,Nat.sub_add_cancel big] using h
  have divides (j : Fin (k+1)) : w j ∣ s+j.val :=
    ((eqm j).dvd_iff (dvd_mul_right _ _)).mpr (dvd_mul_right _ _)
  let c (j : Fin (k+1)) := (s+j.val) / w j
  have hprod (j) : w j * c j = s+j.val := Nat.mul_div_cancel' (divides j)
  let M := ∏ i, w i
  have dw (j : Fin (k+1)) : w j ∣ M := Finset.dvd_prod_of_mem w (Finset.mem_univ j)
  have Mpos : 0 < M := Finset.prod_pos (fun j _ => hw j)
  refine ⟨s,M,p,c,(fun j => M / w j),fun j => ⟨hp j,
    Nat.div_pos (Nat.le_of_dvd Mpos (dw j)) (hw j),hprod j,Nat.mul_div_cancel' (dw j)⟩,?_⟩
  intro j
  apply Nat.coprime_prod_right_iff.mpr
  intro i _
  by_cases hz : a i - 1 = 0
  · simp [w,hz]
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  apply (hp i).coprime_iff_not_dvd.mpr
  intro hbad
  by_cases he : j = i
  · subst j
    have bad : modl i ∣ s+i.val := hprod i ▸ (Nat.mul_dvd_mul_left (w i) hbad)
    have wrong := ((eqm i).dvd_iff (dvd_refl (modl i))).mp bad
    have hpk : p i ∣ k+1 := (Nat.mul_dvd_mul_iff_left (hw i)).mp wrong
    exact (not_le_of_gt (large i)) (Nat.le_of_dvd (by omega) hpk)
  · have hwi : p i ∣ w i := dvd_pow_self _ hz
    have hi : p i ∣ s+i.val := hwi.trans (divides i)
    have hj : p i ∣ s+j.val := hprod j ▸ (hbad.trans (dvd_mul_left _ _))
    have same : j.val ≡ i.val [MOD p i] := Nat.ModEq.add_left_cancel' s
      (hj.modEq_zero_nat.trans hi.modEq_zero_nat.symm)
    apply he
    exact Fin.ext (same.eq_of_lt_of_lt (j.isLt.trans (large i)) (i.isLt.trans (large i)))

theorem main : H1 → H2 → type_of% @OMA.S_mo_314392.main := by
  intro many few k a ha
  obtain ⟨s, M, p, c, m, h, hcop⟩ := normalize k a ha
  have cross (i j) : Nat.Coprime (c i) (m j) :=
    (hcop i).of_dvd_right ⟨p j ^ (a j - 1), by rw [mul_comm, (h j).2.2.2]⟩
  have slope (i) : c i * M = (s + i.val) * m i := by
    rw [← (h i).2.2.2, ← (h i).2.2.1]
    ring
  have distinct (i j) (hne : i ≠ j) (e : c i * m j = c j * m i) : False := by
    have eq : (s + i.val) * (m i * m j) = (s + j.val) * (m i * m j) := by
      calc
        _ = c i * m j * M := by rw [← mul_assoc, ← slope]; ring
        _ = c j * m i * M := by rw [e]
        _ = _ := by rw [mul_comm (m i), ← mul_assoc, ← slope]; ring
    exact hne (Fin.ext (Nat.add_left_cancel
      (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (h i).2.1 (h j).2.1) eq)))
  obtain ⟨t, big, small⟩ := ((many k c m (fun j => (h j).2.1) cross distinct).and
    (Filter.eventually_all.mpr fun j => few (m j) (c j) (k+1) (h j).2.1)).exists
  let box := Icc 1 (t ^ 4) ×ˢ Icc 1 (t ^ 4)
  let f (z : ℕ × ℕ) (j) := m j * z.1 + c j * z.2
  let good := box.filter fun z => ∀ j, IsPrimePow (f z j)
  let bad (j) := box.filter fun z => IsPrimePow (f z j) ∧ ¬ (f z j).Prime
  have hit : ∃ z ∈ good, ∀ j, (f z j).Prime := by
    by_contra! no
    have sub : good ⊆ univ.biUnion bad := by
      intro z hz
      obtain ⟨j, hj⟩ := no z hz
      obtain ⟨hz', hp⟩ := mem_filter.mp hz
      exact mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨hz', hp j, hj⟩⟩
    have bound : t ^ 7 ≤ ∑ j, (bad j).card :=
      big.trans ((card_le_card sub).trans card_biUnion_le)
    apply lt_irrefl ((k+1) * t ^ 7)
    calc
      _ ≤ (k+1) * ∑ j, (bad j).card := Nat.mul_le_mul_left _ bound
      _ = ∑ j, (k+1) * (bad j).card := Finset.mul_sum ..
      _ < ∑ _j : Fin (k+1), t ^ 7 := sum_lt_sum_of_nonempty univ_nonempty (fun j _ => small j)
      _ = _ := by simp
  obtain ⟨z, hz, primes⟩ := hit
  refine ⟨M * z.1 + s * z.2, z.2, (mem_Icc.mp (mem_product.mp (mem_filter.mp hz).1).2).1, ?_⟩
  intro j
  have hp := (h j).1
  have hq := primes j
  have heq : p j ^ (a j - 1) * f z j = M * z.1 + s * z.2 + j.val * z.2 := by
    dsimp [f]
    rw [mul_add, ← mul_assoc, (h j).2.2.2, ← mul_assoc, (h j).2.2.1]
    ring
  change (M * z.1 + s * z.2 + j.val * z.2).primeFactorsList.length = a j
  rw [← heq, (Nat.perm_primeFactorsList_mul (pow_ne_zero _ hp.ne_zero) hq.ne_zero).length_eq,
    List.length_append, hp.primeFactorsList_pow, Nat.primeFactorsList_prime hq]
  simp only [List.length_replicate, List.length_cons, List.length_nil]
  have hj := ha j
  omega

end OMA.R_mo_314392_R3
