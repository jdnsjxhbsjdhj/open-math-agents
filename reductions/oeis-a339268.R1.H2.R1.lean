import OMAReductions.R_oeis_a339268_R1

/-!
Write c = 2p+1. At bit length j+1 the only possible witness is 2^(j+1)-c,
and it has that bit length precisely when c ≤ 2^j. A periodic cover assigns
to every exponent residue modulo T a prime factor of 2^T-1 dividing the
candidate. In that case every prime witness itself divides 2^T-1, so only
a bounded search remains. Without a cover the candidates escape every
finite set of small prime divisors.
-/
namespace OMA.R_oeis_a339268_R1_H2_R1
open OMA.S_oeis_a339268

/-- For a covered index all possible witnesses can be tested below 2^T. -/
def H1 : Prop := ∀ n : ℕ, 1000 < n → ∀ T : ℕ, 0 < T →
  Nat.nth Nat.Prime (n-1) ∣ 2^T-1 →
  (∀ r < T, ∃ l : ℕ, l.Prime ∧ l ∣ 2^T-1 ∧
     2^r ≡ 2*Nat.nth Nat.Prime (n-1)+1 [MOD l]) →
  ∃ q < 2^T, Good n q

/-- The remaining prime-existence assertion concerns indices that escape every finite sieve. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → let c := 2*Nat.nth Nat.Prime (n-1)+1
  (∀ B : ℕ, ∃ j ≥ B, c ≤ 2^j ∧ ∀ l : ℕ, l.Prime → l ≤ B → ¬l ∣ 2^(j+1)-c) →
  ∃ j : ℕ, c ≤ 2^j ∧ (2^(j+1)-c).Prime

/-- Failure of every periodic cover supplies arbitrarily large exponents free of small factors. -/
def H3 : Prop := ∀ c : ℕ, Odd c →
  (∀ T : ℕ, 0 < T → ∃ r < T, ∀ l : ℕ, l.Prime → l ∣ 2^T-1 → ¬(2^r ≡ c [MOD l])) →
  ∀ B : ℕ, ∃ j ≥ B, c ≤ 2^j ∧ ∀ l : ℕ, l.Prime → l ≤ B → ¬l ∣ 2^(j+1)-c

lemma positive_iff (n : ℕ) : 0 < a n ↔ ∃ q, Good n q := by
  classical
  unfold a
  split <;> rename_i h
  · exact ⟨fun _ => h,fun _ => by exact_mod_cast (Nat.find_spec h).1.pos⟩
  · simp [h]

lemma witness_iff (n q : ℕ) : Good n q ↔ let c := 2*Nat.nth Nat.Prime (n-1)+1
    ∃ j : ℕ, c ≤ 2^j ∧ 2^(j+1)-c=q ∧ q.Prime := by
  dsimp only
  constructor
  · rintro ⟨hq,inv⟩
    let j := Nat.log 2 q
    have low := Nat.pow_log_le_self 2 hq.ne_zero
    have high := Nat.lt_pow_succ_log_self (by decide : 1<2) q
    change 2^j ≤ q at low
    change q < 2^(j+1) at high
    change 2^(j+1)-1-q=2*Nat.nth Nat.Prime (n-1) at inv
    refine ⟨j,?_,by omega,hq⟩
    rw [pow_succ] at high inv
    omega
  · rintro ⟨j,hc,hq,prime⟩
    have lo : 2^j ≤ q := by rw [pow_succ] at hq; omega
    have hi : q < 2^(j+1) := by have := pow_pos (by decide : 0<2) (j+1); omega
    refine ⟨prime,?_⟩
    unfold invBits
    rw [Nat.log_eq_of_pow_le_of_lt_pow lo hi]
    omega

lemma cycle {l T : ℕ} (h : 2^T ≡ 1 [MOD l]) (k : ℕ) : 2^k ≡ 2^(k%T) [MOD l] := by
  conv_lhs => rw [← Nat.mod_add_div k T,pow_add,pow_mul]
  simpa using (h.pow (k/T)).mul_left (2^(k%T))

lemma prime_divides_period {p T : ℕ} (hp : p.Prime) (ht : 0<T)
    (cover : ∀ r < T, ∃ l : ℕ, l.Prime ∧ l ∣ 2^T-1 ∧ 2^r ≡ 2*p+1 [MOD l]) :
    p ∣ 2^T-1 := by
  obtain ⟨l,hl,dl,res⟩ := cover 0 ht
  have d := res.dvd'
  simp at d
  rcases hl.dvd_mul.mp d with x | x
  · have sub := (Nat.dvd_prime Nat.prime_two).mp x
    have eq := sub.resolve_left hl.ne_one
    subst l
    have even : 2 ∣ 2^T := dvd_pow_self 2 (by omega)
    have pos : 0 < (2:ℕ)^T := pow_pos (by decide) _
    omega
  · rwa [((Nat.dvd_prime hp).mp x).resolve_left hl.ne_one] at dl

lemma covered_witness {n q T : ℕ} (ht : 0<T) (good : Good n q)
    (cover : ∀ r < T, ∃ l : ℕ, l.Prime ∧ l ∣ 2^T-1 ∧
      2^r ≡ 2*Nat.nth Nat.Prime (n-1)+1 [MOD l]) : q ∣ 2^T-1 := by
  obtain ⟨j,_,eq,hq⟩ := (witness_iff n q).mp good
  obtain ⟨l,hl,dl,res⟩ := cover _ (Nat.mod_lt (j+1) ht)
  have loop := ((Nat.modEq_iff_dvd' (show 1 ≤ 2^T from Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2:ℕ)) T))).mpr dl).symm
  have divides := ((cycle loop (j+1)).trans res).symm.dvd'
  rw [eq] at divides
  rwa [((Nat.dvd_prime hq).mp divides).resolve_left hl.ne_one] at dl

/-- The split preserves the necessary conditions on the covered and uncovered sides. -/
theorem necessary (h : OMA.R_oeis_a339268_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro n hn T ht _ cover
    obtain ⟨q,hq⟩ := (positive_iff n).mp (h n hn)
    have hpow : 2 ≤ 2^T := Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ T by omega)
    have b := Nat.le_of_dvd (show 0 < 2^T-1 by omega) (covered_witness ht hq cover)
    exact ⟨q,by omega,hq⟩
  · intro n hn
    dsimp only
    intro _
    obtain ⟨q,hq⟩ := (positive_iff n).mp (h n hn)
    obtain ⟨j,hc,eq,hp⟩ := (witness_iff n q).mp hq
    exact ⟨j,hc,eq ▸ hp⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a339268_R1.H2 := by
  intro finite rough escape n hn
  apply (positive_iff n).mpr
  let c := 2*Nat.nth Nat.Prime (n-1)+1
  by_cases h : ∃ T : ℕ, 0<T ∧ ∀ r<T, ∃ l : ℕ, l.Prime ∧ l ∣ 2^T-1 ∧ 2^r ≡ c [MOD l]
  · obtain ⟨T,ht,cover⟩ := h
    obtain ⟨q,_,good⟩ := finite n hn T ht (prime_divides_period (Nat.prime_nth_prime _) ht cover) cover
    exact ⟨q,good⟩
  · push Not at h
    have odd : Odd c := ⟨_,rfl⟩
    have free := escape c odd (by simpa only [not_and] using h)
    obtain ⟨j,hc,hp⟩ := rough n hn free
    exact ⟨_,(witness_iff n _).mpr ⟨j,hc,rfl,hp⟩⟩

end OMA.R_oeis_a339268_R1_H2_R1
