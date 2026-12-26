import OMAStatements.S_mo_419943

-- Credit: @bigdegenenergy

/-! Uniform couplings and finite-sample bounds for minima at primorial levels. -/

namespace OMA.S_mo_419943
open Finset

private lemma next_spec (p : ℕ) : p < next p ∧ (next p).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes (p+1))

private lemma next_le {p a : ℕ} (h : p < a) (ha : a.Prime) : next p ≤ a :=
  Nat.find_min' (Nat.exists_infinite_primes (p+1)) ⟨h, ha⟩

private lemma mem_support {N a : ℕ} :
    a ∈ support N ↔ a ≤ N ∧ 1 < a ∧ Nat.Coprime a N := by
  simp [support]

private lemma next_mem {p : ℕ} (hp : 3 ≤ p) : next p ∈ support (primorial p) := by
  obtain ⟨hlt, hprime⟩ := next_spec p
  have hN : 3 < primorial p := lt_of_le_of_lt hp (lt_primorial_self (by omega))
  have hsub : primorial p - 1 + 1 = primorial p := by omega
  have hc : Nat.Coprime (primorial p - 1) (primorial p) := by
    nth_rw 2 [← hsub]
    rw [Nat.coprime_self_add_right]
    simp
  have hfac := Nat.minFac_prime (n := primorial p - 1) (by omega)
  have hd := Nat.minFac_dvd (primorial p - 1)
  have hnot : ¬ (primorial p - 1).minFac ∣ primorial p := by
    apply (hfac.coprime_iff_not_dvd).mp
    exact hc.of_dvd_left hd
  have hlt' : p < (primorial p - 1).minFac := by
    simpa [hfac.dvd_primorial_iff] using hnot
  exact mem_support.mpr
    ⟨(next_le hlt' hfac).trans ((Nat.le_of_dvd (by omega) hd).trans (Nat.sub_le ..)),
      by omega, hprime.coprime_iff_not_dvd.mpr (by simpa [hprime.dvd_primorial_iff] using hlt)⟩

private lemma next_min {p a : ℕ} (ha : a ∈ support (primorial p)) : next p ≤ a := by
  obtain ⟨_, ha1, hc⟩ := mem_support.mp ha
  have hprime := Nat.minFac_prime (n := a) (by omega)
  have hlt : p < a.minFac := by
    have h := hprime.coprime_iff_not_dvd.mp (hc.of_dvd_left (Nat.minFac_dvd a))
    simpa [hprime.dvd_primorial_iff] using h
  exact (next_le hlt hprime).trans (Nat.minFac_le (by omega))

private lemma mean_bounds {p : ℕ} (hp : 3 ≤ p) (m : ℕ) :
    (next p : ℚ) ≤ mean (primorial p) m ∧
    mean (primorial p) m ≤ (next p : ℚ) + tolerance (primorial p) m := by
  let N := primorial p
  let A := support N
  let q := next p
  let D := draws A m
  let B := draws (A.erase q) m
  have hq : q ∈ A := next_mem hp
  have hcard : 0 < (A.card : ℚ) := by exact_mod_cast Finset.card_pos.mpr ⟨q, hq⟩
  have hd : D.card = A.card ^ (m+1) := by simp [D, draws]
  have hb : B.card = (A.card-1)^ (m+1) := by
    simp [B, draws, Finset.card_erase_of_mem hq]
  have hBD : B ⊆ D := Fintype.piFinset_subset _ _ (fun _ => Finset.erase_subset _ _)
  have hmem {f} (hf : f ∈ D) (i : Fin (m+1)) : f i ∈ A := Fintype.mem_piFinset.mp hf i
  have hlow {f} (hf : f ∈ D) : q ≤ low f := by
    exact Finset.le_inf' _ _ (fun i _ => next_min (hmem hf i))
  have hupp {f} (hf : f ∈ D) : low f ≤ N :=
    (Finset.inf'_le f (Finset.mem_univ (0 : Fin (m+1)))).trans
      (mem_support.mp (hmem hf 0)).1
  have heq {f} (hf : f ∈ D) (hfB : f ∉ B) : low f = q := by
    have hh : ∃ i : Fin (m+1), f i = q := by
      by_contra! h
      exact hfB (Fintype.mem_piFinset.mpr (fun i => Finset.mem_erase.mpr ⟨h i, hmem hf i⟩))
    obtain ⟨i, hi⟩ := hh
    exact le_antisymm (hi ▸ Finset.inf'_le f (Finset.mem_univ i)) (hlow hf)
  have hs :
      (∑ f ∈ D, ((low f : ℚ) - q)) = ∑ f ∈ B, ((low f : ℚ) - q) := by
    symm
    apply Finset.sum_subset hBD
    intro f hf hfB
    rw [heq hf hfB, sub_self]
  have hl : (0 : ℚ) ≤ ∑ f ∈ D, ((low f : ℚ) - q) := by
    apply Finset.sum_nonneg
    intro f hf
    exact sub_nonneg.mpr (by exact_mod_cast hlow hf)
  have hh : (∑ f ∈ D, ((low f : ℚ) - q)) ≤ (B.card : ℚ) * N := by
    rw [hs, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun f hf => by
      have hi : (low f : ℚ) ≤ N := by exact_mod_cast hupp (hBD hf)
      have hq0 : 0 ≤ (q : ℚ) := by positivity
      linarith
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hd, Nat.cast_pow] at hl hh
  rw [hb, Nat.cast_pow] at hh
  change (q : ℚ) ≤ (∑ f ∈ D, (low f : ℚ)) / (A.card : ℚ) ^ (m+1) ∧
    (∑ f ∈ D, (low f : ℚ)) / (A.card : ℚ) ^ (m+1) ≤
      (q : ℚ) + N * (((A.card-1 : ℕ) : ℚ) / A.card) ^ (m+1)
  rw [div_pow]
  have H := pow_pos hcard (m+1)
  constructor
  · exact (le_div_iff₀ H).mpr (by linarith [mul_comm (q : ℚ) ((A.card : ℚ) ^ (m+1))])
  · apply (div_le_iff₀ H).mpr
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ H.ne']
    linarith [mul_comm (q : ℚ) ((A.card : ℚ) ^ (m+1)),
      mul_comm ((((A.card-1 : ℕ) : ℚ)) ^ (m+1)) (N : ℚ)]

private lemma above_subset (A : Finset ℕ) (x : ℕ) : above A x ⊆ A :=
  Finset.filter_subset _ _

private lemma above_small {A : Finset ℕ} (h : A.card < 2) (x : ℕ) :
    above A x = ∅ ∨ above A x = A := by
  rcases (above A x).eq_empty_or_nonempty with he | hn
  · exact Or.inl he
  · exact Or.inr (Finset.eq_of_subset_of_card_le (above_subset A x)
      (by have := Finset.card_pos.mpr hn; omega))

private lemma product_factors {A B : Finset ℕ} (hA : A.Nonempty) (hB : B.Nonempty)
    (m : ℕ) : ∃ w, tables A B w ∧ factors A B m w := by
  have ha : (A.card : ℚ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hA).ne'
  have hb : (B.card : ℚ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hB).ne'
  refine ⟨fun _ _ => 1 / ((A.card : ℚ) * B.card), ⟨?_, ?_, ?_⟩, ?_⟩
  · intros
    positivity
  · intro i hi
    simp only [Finset.sum_const, nsmul_eq_mul]
    field_simp
  · intro j hj
    simp only [Finset.sum_const, nsmul_eq_mul]
    field_simp
  · intro x y
    rw [← mul_pow]
    congr 1
    simp only [joint, tail, Finset.sum_const, nsmul_eq_mul]
    ring

private lemma small_factors {A B : Finset ℕ} (hA : A.Nonempty) (hB : B.Nonempty)
    {w : ℕ → ℕ → ℚ} (hw : tables A B w) {m : ℕ} (hm : m ≠ 0)
    (h : A.card < 2 ∨ B.card < 2) : factors A B m w := by
  have ha : (A.card : ℚ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hA).ne'
  have hb : (B.card : ℚ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hB).ne'
  intro x y
  rcases h with h | h
  · rcases above_small h x with e | e
    · simp [joint, tail, e, zero_pow hm]
    · simp only [joint, tail, e, div_self ha, one_pow, one_mul]
      congr 1
      rw [Finset.sum_comm]
      calc
        (∑ j ∈ above B y, ∑ i ∈ A, w i j) = ∑ _ ∈ above B y, 1 / (B.card : ℚ) :=
          Finset.sum_congr rfl fun j hj => hw.2.2 j (above_subset B y hj)
        _ = _ := by simp [div_eq_mul_inv]
  · rcases above_small h y with e | e
    · simp [joint, tail, e, zero_pow hm]
    · simp only [joint, tail, e, div_self hb, one_pow, mul_one]
      congr 1
      calc
        (∑ i ∈ above A x, ∑ j ∈ B, w i j) = ∑ _ ∈ above A x, 1 / (A.card : ℚ) :=
          Finset.sum_congr rfl fun i hi => hw.2.1 i (above_subset A x hi)
        _ = _ := by simp [div_eq_mul_inv]

private def signPair (a b i : ℕ) : ℚ :=
  (if i = b then 1 else 0) - (if i = a then 1 else 0)

private lemma sum_signPair (S : Finset ℕ) (a b : ℕ) :
    (∑ i ∈ S, signPair a b i) =
      (if b ∈ S then (1 : ℚ) else 0) - (if a ∈ S then 1 else 0) := by
  simp [signPair, Finset.sum_sub_distrib]

private lemma ordered_pair {S : Finset ℕ} (h : 2 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, a < b := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact ⟨a, ha, b, hb, hlt⟩
  · exact ⟨b, hb, a, ha, hlt⟩

private lemma varied_factors {A B : Finset ℕ} (hA : 2 ≤ A.card) (hB : 2 ≤ B.card)
    {m : ℕ} (hm : m ≠ 0) : ∃ w, tables A B w ∧ ¬ factors A B m w := by
  obtain ⟨a, ha, a', ha', hltA⟩ := ordered_pair hA
  obtain ⟨b, hb, b', hb', hltB⟩ := ordered_pair hB
  have hAc : 0 < (A.card : ℚ) := by exact_mod_cast (by omega : 0 < A.card)
  have hBc : 0 < (B.card : ℚ) := by exact_mod_cast (by omega : 0 < B.card)
  let c : ℚ := 1 / ((A.card : ℚ) * B.card)
  have hc : 0 < c := by dsimp [c]; positivity
  let w := fun i j => c * (1 + signPair a a' i * signPair b b' j)
  have row (i : ℕ) (V : Finset ℕ) :
      (∑ j ∈ V, w i j) =
        c * ((V.card : ℚ) + signPair a a' i * ∑ j ∈ V, signPair b b' j) := by
    simp only [w, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have col (j : ℕ) :
      (∑ i ∈ A, w i j) = c * A.card := by
    simp only [w, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, ← Finset.sum_mul, sum_signPair, ha, ha', if_true, sub_self, zero_mul, add_zero]
  refine ⟨w, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i hi j hj
    apply mul_nonneg hc.le
    unfold signPair
    split_ifs <;> norm_num
  · intro i hi
    rw [row]
    simp [sum_signPair, hb, hb']
    dsimp [c]
    field_simp
  · intro j hj
    rw [col]
    dsimp [c]
    field_simp
  · intro hf
    have haTail : (∑ i ∈ above A a, signPair a a' i) = 1 := by
      simp [sum_signPair, above, ha', hltA]
    have hbTail : (∑ j ∈ above B b, signPair b b' j) = 1 := by
      simp [sum_signPair, above, hb', hltB]
    have hj : joint A B w a b =
        c * ((above A a).card * ((above B b).card : ℚ) + 1) := by
      simp only [joint, row, hbTail, mul_one, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul, haTail]
    have hbase : tail A a * tail B b =
        c * ((above A a).card * ((above B b).card : ℚ)) := by
      simp only [tail, c]
      ring
    have hg : tail A a * tail B b < joint A B w a b := by rw [hj, hbase]; linarith
    have hnn : 0 ≤ tail A a * tail B b := by simp only [tail]; positivity
    have hpow := pow_lt_pow_left₀ hg hnn hm
    rw [mul_pow, hf a b] at hpow
    exact (lt_irrefl _) hpow

end OMA.S_mo_419943

open OMA.S_mo_419943

theorem OMA.solution : type_of% @OMA.S_mo_419943.main := by
  constructor
  · intro p q hp hq hp3 hq3 hpq m
    dsimp only
    have hA : (support (primorial p)).Nonempty := ⟨_, next_mem hp3⟩
    have hB : (support (primorial q)).Nonempty := ⟨_, next_mem hq3⟩
    refine ⟨product_factors hA hB _, ?_⟩
    constructor
    · rintro ⟨w, hw, hf⟩
      by_contra! h
      exact hf (small_factors hA hB hw (by omega) (by omega))
    · rintro ⟨ha, hb⟩
      exact varied_factors ha hb (by omega)
  · intro p hp hp3 m
    dsimp only
    have hq3 : 3 ≤ next p := hp3.trans (next_spec p).1.le
    obtain ⟨hl, hu⟩ := mean_bounds hp3 m
    obtain ⟨hl', hu'⟩ := mean_bounds hq3 m
    constructor <;> linarith

