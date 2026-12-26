import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H1_R2_H2_R1
import Mathlib

private def stripOne (p : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | fuel + 1, m => if m % p == 0 then stripOne p fuel (m / p) else m

private lemma stripOne_spec (p : ℕ) (hp : 2 ≤ p) :
    ∀ fuel m, 0 < m → m ≤ fuel →
      stripOne p fuel m ∣ m ∧ 0 < stripOne p fuel m ∧ ¬ p ∣ stripOne p fuel m := by
  intro fuel
  induction fuel with
  | zero => intro m hm hle; omega
  | succ fuel ih =>
    intro m hm hle
    simp only [stripOne]
    by_cases hdiv : (m % p == 0) = true
    · rw [if_pos hdiv]
      have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdiv)
      have hpos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hdvd) (by omega)
      have hlt : m / p < m := Nat.div_lt_self hm (by omega)
      have hrec := ih (m / p) hpos (by omega)
      exact ⟨dvd_trans hrec.1 (Nat.div_dvd_of_dvd hdvd), hrec.2.1, hrec.2.2⟩
    · rw [if_neg hdiv]
      have hndvd : ¬ p ∣ m := fun hd => hdiv (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd))
      exact ⟨dvd_rfl, hm, hndvd⟩

private def stripPrimes : List ℕ → ℕ → ℕ
  | [], m => m
  | p :: ps, m => stripPrimes ps (stripOne p m m)

private lemma stripPrimes_spec :
    ∀ ps m, (∀ p ∈ ps, 2 ≤ p) → 0 < m →
      stripPrimes ps m ∣ m ∧ 0 < stripPrimes ps m ∧ ∀ p ∈ ps, ¬ p ∣ stripPrimes ps m
  | [], m, _, hm => ⟨dvd_rfl, hm, by simp⟩
  | p :: ps, m, hge, hm => by
    simp only [stripPrimes]
    have hp2 : 2 ≤ p := hge p (List.mem_cons_self ..)
    have h1 := stripOne_spec p hp2 m m hm le_rfl
    have hrec := stripPrimes_spec ps (stripOne p m m)
      (fun q hq => hge q (List.mem_cons_of_mem p hq)) h1.2.1
    refine ⟨dvd_trans hrec.1 h1.1, hrec.2.1, ?_⟩
    intro q hq
    rw [List.mem_cons] at hq
    rcases hq with rfl | hq'
    · exact fun hd => h1.2.2 (dvd_trans hd hrec.1)
    · exact hrec.2.2 q hq'

private def isSmooth14 (m b : ℕ) : Bool :=
  stripPrimes (([2, 3, 5, 7, 11, 13] : List ℕ).filter (· < b)) m == 1

private lemma prime_lt14_mem :
    ∀ q ∈ List.range 14, q.Prime → q ∈ ([2, 3, 5, 7, 11, 13] : List ℕ) := by
  decide +kernel

private lemma mem_smooth_imp_isSmooth14 (m b : ℕ) (hb : b ≤ 14)
    (hm : m ∈ Nat.smoothNumbers b) : isSmooth14 m b = true := by
  rw [Nat.mem_smoothNumbers] at hm
  set ps := ([2, 3, 5, 7, 11, 13] : List ℕ).filter (· < b)
  have hge : ∀ p ∈ ps, 2 ≤ p := by
    intro p hp
    have hmem : p ∈ ([2, 3, 5, 7, 11, 13] : List ℕ) := (List.mem_filter.mp hp).1
    have h2 : ∀ x ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), 2 ≤ x := by decide
    exact h2 p hmem
  have hsp := stripPrimes_spec ps m hge (Nat.pos_of_ne_zero hm.1)
  set r := stripPrimes ps m
  have hr1 : r = 1 := by
    by_contra hne
    set q := r.minFac
    have hq : q.Prime := Nat.minFac_prime hne
    have hqr : q ∣ r := Nat.minFac_dvd r
    have hqm : q ∣ m := dvd_trans hqr hsp.1
    have hqb : q < b := hm.2 q ((Nat.mem_primeFactorsList hm.1).mpr ⟨hq, hqm⟩)
    have hq_in : q ∈ ([2, 3, 5, 7, 11, 13] : List ℕ) :=
      prime_lt14_mem q (List.mem_range.mpr (by omega)) hq
    have hq_ps : q ∈ ps := List.mem_filter.mpr ⟨hq_in, decide_eq_true hqb⟩
    exact hsp.2.2 q hq_ps hqr
  unfold isSmooth14
  exact beq_iff_eq.mpr hr1

private def smoothCount (n k : ℕ) : ℕ :=
  ((List.range k).filter fun j => isSmooth14 (n + j) (k + 1)).length

private lemma card_smooth_le (n k : ℕ) (hk : k ≤ 13) :
    (Finset.univ.filter (fun j : Fin k => (n + j) ∈ Nat.smoothNumbers (k + 1))).card ≤
      smoothCount n k := by
  have hsub1 :
      Finset.univ.filter (fun j : Fin k => (n + j) ∈ Nat.smoothNumbers (k + 1)) ⊆
        Finset.univ.filter (fun j : Fin k => isSmooth14 (n + j) (k + 1) = true) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact mem_smooth_imp_isSmooth14 (n + j) (k + 1) (by omega) hj
  have h1 := Finset.card_le_card hsub1
  set F := Finset.univ.filter (fun j : Fin k => isSmooth14 (n + j) (k + 1) = true)
  set L := (List.range k).filter fun j => isSmooth14 (n + j) (k + 1)
  have hsub2 : F.map Fin.valEmbedding ⊆ L.toFinset := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨j, hj, rfl⟩
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [L, List.mem_toFinset, List.mem_filter, List.mem_range]
    exact ⟨j.isLt, hj⟩
  have h2 : F.card ≤ L.toFinset.card := by
    rw [← Finset.card_map Fin.valEmbedding]
    exact Finset.card_le_card hsub2
  exact le_trans (le_trans h1 h2) (List.toFinset_card_le L)

private def primes313 : List ℕ :=
  [127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
   211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313]

private lemma primes313_prime : ∀ p ∈ primes313, p.Prime := by decide +kernel

private lemma has_prime_in_14 :
    ∀ n ∈ List.range 301, 114 ≤ n →
      (primes313.any fun p => decide (n ≤ p) && decide (p < n + 14)) = true := by
  decide +kernel

private def piSmall (k : ℕ) : ℕ :=
  if k < 11 then 4 else if k < 13 then 5 else 6

private lemma piSmall_le_primeCounting (k : ℕ) (hk8 : 8 ≤ k) (hk13 : k ≤ 13) :
    piSmall k ≤ Nat.primeCounting k := by
  interval_cases k <;> decide +kernel

private lemma smooth_le_piSmall :
    ∀ n ∈ List.range 301, 114 ≤ n → ∀ k ∈ List.range 14, 8 ≤ k →
      ¬ (n = 120 ∧ k = 13) → smoothCount n k ≤ piSmall k := by
  decide +kernel

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R2_H2_R1.H1 := by
  intro n k hn_le hk8 _ _ hn114 _ _ _ _ hcomp
  have hk13 : k ≤ 13 := by
    by_contra hk14
    have hany := has_prime_in_14 n (List.mem_range.mpr (by omega)) hn114
    rw [List.any_eq_true] at hany
    rcases hany with ⟨p, hp_mem, hp_cond⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp_cond
    have hnotp := (hcomp ⟨p - n, by omega⟩).2
    have hadd : n + (p - n) = p := by omega
    rw [hadd] at hnotp
    exact hnotp (primes313_prime p hp_mem)
  have hnot120 : ¬ (n = 120 ∧ k = 13) := by
    rintro ⟨rfl, rfl⟩
    have hnotp := (hcomp ⟨7, by omega⟩).2
    exact hnotp (by norm_num)
  have h1 := card_smooth_le n k hk13
  have h2 := smooth_le_piSmall n (List.mem_range.mpr (by omega)) hn114
    k (List.mem_range.mpr (by omega)) hk8 hnot120
  have h3 := piSmall_le_primeCounting k hk8 hk13
  omega
