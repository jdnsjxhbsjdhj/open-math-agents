import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4_H2_R1

/-!
# Exact finite enumeration of residual prime supports

In a strictly increasing list of odd primes the successor of the least prime
is coprime to their product. It divides the current right coefficient, so
one cancellation leaves a smaller integral instance. Induction on the
support bound proves both directions, including the empty support.

The cancellation argument extends the swarm's five-factor Euler balance.
The original stripped equation is due to the contributors credited in R4.
-/

open OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4_H2_R1

/-- Enumerate candidate primes whose successors divide the current coefficient. -/
private def supportCatalogHeads (B lower : ℕ) : List ℕ :=
  (List.range' lower (B-lower)).filter fun p => decide (p.Prime ∧ p+1 ∣ B)

/-- Each entry records the terminal coefficient and the sorted support producing it.
The empty extension is available at every step. -/
private def supportCatalog : ℕ → ℕ → ℕ → List (ℕ × List ℕ)
  | 0, B, _ => [(B, [])]
  | k+1, B, lower => (B, []) :: (supportCatalogHeads B lower).flatMap fun p =>
    (supportCatalog k (B/(p+1)*p) (p+1)).map fun z => (z.1, p :: z.2)

private theorem head_mem_iff {B lower p : ℕ} : p ∈ supportCatalogHeads B lower ↔
    lower ≤ p ∧ p < B ∧ p.Prime ∧ p+1 ∣ B := by
  simp only [supportCatalogHeads, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨lo, hi⟩, rest⟩
    exact ⟨lo, by omega, rest⟩
  · rintro ⟨lo, hi, rest⟩
    exact ⟨⟨lo, by omega⟩, rest⟩

private theorem catalog_nil_iff {slots B lower C : ℕ} :
    (C, ([] : List ℕ)) ∈ supportCatalog slots B lower ↔ C = B := by
  cases slots <;> simp [supportCatalog, List.mem_flatMap, List.mem_map]

private theorem catalog_cons_iff {slots B lower C p : ℕ} {xs : List ℕ} :
    (C, p :: xs) ∈ supportCatalog (slots+1) B lower ↔
      (lower ≤ p ∧ p < B ∧ p.Prime ∧ p+1 ∣ B) ∧
      (C,xs) ∈ supportCatalog slots (B/(p+1)*p) (p+1) := by
  simp only [supportCatalog, List.mem_cons, Prod.mk.injEq, List.cons_ne_nil, and_false,
    false_or, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨q, hq, ⟨D,ys⟩, hy, hc, hcons⟩
    change D = C at hc
    change q :: ys = p :: xs at hcons
    cases hcons
    cases hc
    exact ⟨head_mem_iff.mp hq, hy⟩
  · rintro ⟨hh, ht⟩
    exact ⟨p, head_mem_iff.mpr hh, (C,xs), ht, rfl, rfl⟩

private theorem catalog_coprime_prod {d : ℕ} (xs : List ℕ) (h : ∀ q ∈ xs, d.Coprime q) :
    d.Coprime xs.prod := by
  induction xs with
  | nil => simp
  | cons p ps ih => exact (h p (by simp)).mul_right (ih fun q hq => h q (by simp [hq]))

private theorem head_successor_dvd {p C B lower : ℕ} {xs : List ℕ}
    (hlo : 3 ≤ lower) (primes : ∀ q ∈ p::xs, q.Prime ∧ lower ≤ q)
    (ordered : (p::xs).Pairwise (· < ·))
    (bal : C * ((p::xs).map (fun q => 1+q)).prod = B * (p::xs).prod) : p+1 ∣ B := by
  have cop : (p+1).Coprime (p::xs).prod := by
    apply catalog_coprime_prod
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (Nat.gcd_self_add_left _ 1).trans (Nat.gcd_one_left _)
    · obtain ⟨qprime, qlo⟩ := primes q (List.mem_cons_of_mem _ hq)
      obtain ⟨pprime, plo⟩ := primes p List.mem_cons_self
      have op := pprime.mod_two_eq_one_iff_ne_two.mpr (by omega)
      have oq := qprime.mod_two_eq_one_iff_ne_two.mpr (by omega)
      have lt := (List.pairwise_cons.mp ordered).1 q hq
      exact (qprime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  apply cop.dvd_of_dvd_mul_right
  rw [← bal]
  refine ⟨C * (xs.map (fun q => 1+q)).prod, ?_⟩
  simp only [List.map_cons, List.prod_cons, Nat.add_comm 1 p]
  ac_rfl

private theorem tail_balance_iff {C B p : ℕ} {xs : List ℕ} (divides : p+1 ∣ B) :
    C * ((p::xs).map (fun q => 1+q)).prod = B * (p::xs).prod ↔
    C * (xs.map (fun q => 1+q)).prod = B/(p+1)*p * xs.prod := by
  obtain ⟨b, rfl⟩ := divides
  rw [Nat.mul_div_cancel_left _ (Nat.zero_lt_succ p)]
  simp only [List.map_cons, List.prod_cons, Nat.add_comm 1 p]
  have l : C * ((p+1)*(xs.map (fun q => 1+q)).prod) =
      (p+1) * (C * (xs.map (fun q => 1+q)).prod) := by ac_rfl
  have r : (p+1)*b * (p*xs.prod) = (p+1) * ((b*p)*xs.prod) := by ac_rfl
  rw [l, r]
  exact ⟨Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ p), congrArg ((p+1) * ·)⟩

/-- A complete list characterization, including order, primality and distinctness. -/
private theorem supportCatalog_list_iff (slots B lower C : ℕ) (ps : List ℕ)
    (hB : 0 < B) (hlo : 3 ≤ lower) : (C,ps) ∈ supportCatalog slots B lower ↔
    ps.length ≤ slots ∧ (∀ p ∈ ps, p.Prime ∧ lower ≤ p) ∧ ps.Pairwise (· < ·) ∧
    C * (ps.map (fun p => 1+p)).prod = B * ps.prod := by
  induction slots generalizing B lower ps with
  | zero =>
    cases ps <;> simp [supportCatalog]
  | succ k ih =>
    cases ps with
    | nil => simp [catalog_nil_iff]
    | cons p xs =>
      rw [catalog_cons_iff]
      constructor
      · rintro ⟨⟨floor, _, hp, dvd⟩, mem⟩
        have next := Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hB dvd) (Nat.zero_lt_succ _)) hp.pos
        obtain ⟨length, primes, order, bal⟩ := (ih _ _ _ next (by omega)).mp mem
        refine ⟨by simpa using Nat.succ_le_succ length, ?_, ?_, (tail_balance_iff dvd).mpr bal⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨hp, floor⟩
          · exact ⟨(primes q hq).1, by have h := (primes q hq).2; omega⟩
        · exact List.pairwise_cons.mpr ⟨fun q hq => (primes q hq).2, order⟩
      · rintro ⟨length, primes, order, bal⟩
        obtain ⟨hp, floor⟩ := primes p List.mem_cons_self
        have dvd := head_successor_dvd hlo primes order bal
        have small := Nat.le_of_dvd hB dvd
        have next := Nat.mul_pos (Nat.div_pos small (Nat.zero_lt_succ _)) hp.pos
        obtain ⟨head,tail⟩ := List.pairwise_cons.mp order
        refine ⟨⟨floor, by omega, hp, dvd⟩, (ih _ _ _ next (by omega)).mpr ?_⟩
        exact ⟨Nat.le_of_succ_le_succ length,
          fun q hq => ⟨(primes q (List.mem_cons_of_mem _ hq)).1, head q hq⟩,
          tail, (tail_balance_iff dvd).mp bal⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4_H2_R1.H1 := by
  refine ⟨supportCatalog, ?_, ?_, supportCatalog_list_iff⟩
  · intro B lower
    rfl
  · intro n B lower
    rfl
