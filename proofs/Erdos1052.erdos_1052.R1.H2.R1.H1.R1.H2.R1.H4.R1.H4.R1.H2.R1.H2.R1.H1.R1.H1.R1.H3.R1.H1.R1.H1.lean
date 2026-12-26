import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib

/-! Certify the 23 level-18 cofactor exclusions and the prime family in the registered first child. -/

-- Proof of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1
-- Credit: @tharunekam. Parent unitary-sum and successor lemmas by @rudyschnare-tech.
-- Certificate arithmetic adapts W154's Repeated53Levels, based on upstream blob
-- 62df27658fd5c07e046fa9f7d20d6fa6e48c7708. The finite rows check each
-- prime, modular seed, successor edge and final repeated supply in Lean.
namespace Level18SieveProof

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1 (ud_pow_add_one_dvd chain_step square_kill)

private theorem powMod_eq (v b : ℕ) : ∀ (f e : ℕ), e < 16 ^ f →
    @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v)
      (fun _ ih n => (ih (n / 16)) ^ 16 * b ^ (n % 16) % v) f e = b ^ e % v
  | 0, e, h => by
    have he : e = 0 := by rw [pow_zero] at h; omega
    rw [he, pow_zero]
    rfl
  | f + 1, e, h => by
    have hlt : e / 16 < 16 ^ f := by rw [pow_succ] at h; omega
    change (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v)
      (fun _ ih n => (ih (n / 16)) ^ 16 * b ^ (n % 16) % v) f (e / 16)) ^ 16 * b ^ (e % 16) % v = b ^ e % v
    rw [powMod_eq v b f (e / 16) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 16, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

private theorem prime_dvd_prod_pow {q : ℕ} (hq : q.Prime) :
    ∀ (es : List (ℕ × ℕ)), (∀ e ∈ es, e.1.Prime) → q ∣ (es.map (fun e => e.1 ^ e.2)).prod →
      ∃ e ∈ es, q = e.1
  | [], _, hd => by
    rw [List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    exact absurd hd hq.ne_one
  | e :: t, hp, hd => by
    rw [List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h1 | h2
    · exact ⟨e, List.mem_cons_self,
        (Nat.prime_dvd_prime_iff_eq hq (hp e List.mem_cons_self)).mp (hq.dvd_of_dvd_pow h1)⟩
    · obtain ⟨x, hx, rfl⟩ := prime_dvd_prod_pow hq t (fun a ha => hp a (List.mem_cons_of_mem _ ha)) h2
      exact ⟨x, List.mem_cons_of_mem _ hx, rfl⟩

private theorem prime_of_lucas (p g fuel : ℕ) (es : List (ℕ × ℕ)) (hp2 : 2 ≤ p) (hlt : p < 16 ^ fuel)
    (hfac : p - 1 = (es.map (fun e => e.1 ^ e.2)).prod)
    (hpr : ∀ e ∈ es, e.1.Prime)
    (hferm : @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % p)
      (fun _ ih n => (ih (n / 16)) ^ 16 * g ^ (n % 16) % p) fuel (p - 1) = 1)
    (hord : es.all (fun e =>
      @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % p)
        (fun _ ih n => (ih (n / 16)) ^ 16 * g ^ (n % 16) % p) fuel ((p - 1) / e.1) != 1) = true) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  have hcast : ∀ e : ℕ, (g : ZMod p) ^ e = 1 ↔ g ^ e % p = 1 := fun e => by
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    change g ^ e % p = 1 % p ↔ g ^ e % p = 1
    rw [h1p]
  refine lucas_primality p (g : ZMod p) ?_ ?_
  · rw [hcast, ← powMod_eq p g fuel (p - 1) (by omega)]
    exact hferm
  · intro q hq hqd
    rw [hfac] at hqd
    obtain ⟨e, he, rfl⟩ := prime_dvd_prod_pow hq es hpr hqd
    have hne := List.all_eq_true.mp hord e he
    rw [bne_iff_ne] at hne
    intro heq
    rw [hcast, ← powMod_eq p g fuel ((p - 1) / e.1) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))] at heq
    exact hne heq

private theorem dvd_pow_add_one_of_powMod (b e q f : ℕ) (he : e < 16 ^ f) (hq : 1 ≤ q)
    (hmod : @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % q)
      (fun _ ih n => (ih (n / 16)) ^ 16 * b ^ (n % 16) % q) f e = q - 1) :
    q ∣ b ^ e + 1 := by
  rw [powMod_eq q b f e he] at hmod
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hmod]
  rcases eq_or_lt_of_le hq with rfl | hgt
  · simp
  · rw [Nat.mod_eq_of_lt hgt, Nat.sub_add_cancel hq, Nat.mod_self]


private def follows (good : List ℕ) (p finish : ℕ) : List ℕ → Bool
  | [] => decide (p = finish)
  | s :: rest => decide (s ∈ good ∧ s ∣ p + 1) && follows good s finish rest

private theorem root_mem {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) : 53 ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨by norm_num, (by decide : 53 ∣ 53^2).trans ((uniq 53).mpr rfl).2.2,
    hu.2.ne'⟩

section Paths

variable {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    {good : List ℕ} (ordinary : ∀ p ∈ good, p.Prime ∧ p ≠ 2 ∧ p ≠ 53)

include hu uniq ordinary

private theorem follow {p finish : ℕ} (xs : List ℕ) (start : p ∈ good) (pn : p ∣ 2*n)
    (valid : follows good p finish xs = true) : finish ∈ good ∧ finish ∣ 2*n := by
  induction xs generalizing p with
  | nil =>
    simp only [follows, decide_eq_true_eq] at valid
    subst finish
    exact ⟨start, pn⟩
  | cons s xs ih =>
    simp only [follows, Bool.and_eq_true_iff, decide_eq_true_eq] at valid
    obtain ⟨⟨mem, step⟩, rest⟩ := valid
    obtain ⟨pp, p2, p53⟩ := ordinary p start
    exact ih (p := s) mem (step.trans (chain_step hu uniq pp p2 p53 pn)) rest

private theorem square_path {m q p r : ℕ} (xs : List ℕ) (qm : q ∈ good) (rm : r ∈ good)
    (route : follows good q p xs = true) (sqDiv : r^2 ∣ p+1) (seed : q ∣ 53^m+1) :
    n.factorization 53 % (2*m) ≠ m := by
  intro he
  obtain ⟨pm, pd⟩ := follow hu uniq ordinary xs qm
    (seed.trans (ud_pow_add_one_dvd hu (root_mem hu uniq) he)) route
  obtain ⟨pp, p2, p53⟩ := ordinary p pm
  obtain ⟨rp, r2, r53⟩ := ordinary r rm
  exact square_kill uniq rp r2 r53 (sqDiv.trans (chain_step hu uniq pp p2 p53 pd))

private theorem meeting_paths {m q z p s r : ℕ} (xs ys : List ℕ) (qm : q ∈ good) (zm : z ∈ good)
    (rm : r ∈ good) (left : follows good q p xs = true) (right : follows good z s ys = true)
    (distinct : p ≠ s) (dp : r ∣ p+1) (ds : r ∣ s+1) (qmod : q ∣ 53^m+1)
    (zmod : z ∣ 53^m+1) : n.factorization 53 % (2*m) ≠ m := by
  intro he
  have whole := ud_pow_add_one_dvd hu (root_mem hu uniq) he
  obtain ⟨pm, pd⟩ := follow hu uniq ordinary xs qm (qmod.trans whole) left
  obtain ⟨sm, sd⟩ := follow hu uniq ordinary ys zm (zmod.trans whole) right
  obtain ⟨pp, p2, p53⟩ := ordinary p pm
  obtain ⟨sp, s2, s53⟩ := ordinary s sm
  have hp : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨pp, ((Nat.coprime_primes pp Nat.prime_two).mpr p2).dvd_of_dvd_mul_left pd, hu.2.ne'⟩
  have hs : s ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨sp, ((Nat.coprime_primes sp Nat.prime_two).mpr s2).dvd_of_dvd_mul_left sd, hu.2.ne'⟩
  have subset : ({p,s} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hp
    · exact hs
  have both := Finset.prod_dvd_prod_of_subset _ _ (fun x => 1 + x ^ n.factorization x) subset
  obtain ⟨-, simple⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hu.2.ne' uniq
  rw [Finset.prod_pair distinct, OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hu,
    simple p hp p2 p53, simple s hs s2 s53, pow_one, pow_one] at both
  have sqDiv : r^2 ∣ (1+p)*(1+s) := by
    simpa only [sq, Nat.add_comm 1] using Nat.mul_dvd_mul dp ds
  obtain ⟨rp, r2, r53⟩ := ordinary r rm
  exact square_kill uniq rp r2 r53 (sqDiv.trans both)

end Paths


private theorem p1031 : Nat.Prime 1031 :=
  prime_of_lucas 1031 14 3 [(2, 1), (5, 1), (103, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 103))
    (by decide +kernel) (by decide +kernel)

private theorem p1033 : Nat.Prime 1033 :=
  prime_of_lucas 1033 5 3 [(2, 3), (3, 1), (43, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 43))
    (by decide +kernel) (by decide +kernel)

private theorem p1051 : Nat.Prime 1051 :=
  prime_of_lucas 1051 7 3 [(2, 1), (3, 1), (5, 2), (7, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7))
    (by decide +kernel) (by decide +kernel)

private theorem p1117 : Nat.Prime 1117 :=
  prime_of_lucas 1117 2 3 [(2, 2), (3, 2), (31, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 31))
    (by decide +kernel) (by decide +kernel)

private theorem p1129 : Nat.Prime 1129 :=
  prime_of_lucas 1129 11 3 [(2, 3), (3, 1), (47, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 47))
    (by decide +kernel) (by decide +kernel)

private theorem p1217 : Nat.Prime 1217 :=
  prime_of_lucas 1217 3 3 [(2, 6), (19, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 19))
    (by decide +kernel) (by decide +kernel)

private theorem p1223 : Nat.Prime 1223 :=
  prime_of_lucas 1223 5 3 [(2, 1), (13, 1), (47, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 47))
    (by decide +kernel) (by decide +kernel)

private theorem p1597 : Nat.Prime 1597 :=
  prime_of_lucas 1597 11 3 [(2, 2), (3, 1), (7, 1), (19, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 19))
    (by decide +kernel) (by decide +kernel)

private theorem p1613 : Nat.Prime 1613 :=
  prime_of_lucas 1613 3 3 [(2, 2), (13, 1), (31, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 31))
    (by decide +kernel) (by decide +kernel)

private theorem p1873 : Nat.Prime 1873 :=
  prime_of_lucas 1873 10 3 [(2, 4), (3, 2), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem p2141 : Nat.Prime 2141 :=
  prime_of_lucas 2141 2 3 [(2, 2), (5, 1), (107, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 107))
    (by decide +kernel) (by decide +kernel)

private theorem p2447 : Nat.Prime 2447 :=
  prime_of_lucas 2447 5 3 [(2, 1), (1223, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact p1223)
    (by decide +kernel) (by decide +kernel)

private theorem p2531 : Nat.Prime 2531 :=
  prime_of_lucas 2531 2 3 [(2, 1), (5, 1), (11, 1), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

private theorem p3001 : Nat.Prime 3001 :=
  prime_of_lucas 3001 14 3 [(2, 3), (3, 1), (5, 3)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5))
    (by decide +kernel) (by decide +kernel)

private theorem p3821 : Nat.Prime 3821 :=
  prime_of_lucas 3821 3 3 [(2, 2), (5, 1), (191, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 191))
    (by decide +kernel) (by decide +kernel)

private theorem p5651 : Nat.Prime 5651 :=
  prime_of_lucas 5651 2 4 [(2, 1), (5, 2), (113, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 113))
    (by decide +kernel) (by decide +kernel)

private theorem p12743 : Nat.Prime 12743 :=
  prime_of_lucas 12743 5 4 [(2, 1), (23, 1), (277, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 277))
    (by decide +kernel) (by decide +kernel)

private theorem p96337 : Nat.Prime 96337 :=
  prime_of_lucas 96337 5 5 [(2, 4), (3, 3), (223, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 223))
    (by decide +kernel) (by decide +kernel)

private theorem p167621 : Nat.Prime 167621 :=
  prime_of_lucas 167621 3 5 [(2, 2), (5, 1), (17, 2), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 29))
    (by decide +kernel) (by decide +kernel)

private theorem p18438311 : Nat.Prime 18438311 :=
  prime_of_lucas 18438311 22 7 [(2, 1), (5, 1), (11, 1), (167621, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact p167621)
    (by decide +kernel) (by decide +kernel)

private theorem p103284737 : Nat.Prime 103284737 :=
  prime_of_lucas 103284737 3 7 [(2, 19), (197, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 197))
    (by decide +kernel) (by decide +kernel)

private theorem p315847999 : Nat.Prime 315847999 :=
  prime_of_lucas 315847999 3 8 [(2, 1), (3, 6), (17, 1), (12743, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 17)
      · exact p12743)
    (by decide +kernel) (by decide +kernel)

private theorem p368766221 : Nat.Prime 368766221 :=
  prime_of_lucas 368766221 2 8 [(2, 2), (5, 1), (18438311, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact p18438311)
    (by decide +kernel) (by decide +kernel)

private theorem p433586177 : Nat.Prime 433586177 :=
  prime_of_lucas 433586177 3 8 [(2, 19), (827, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 827))
    (by decide +kernel) (by decide +kernel)

private theorem p638058497 : Nat.Prime 638058497 :=
  prime_of_lucas 638058497 3 8 [(2, 19), (1217, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact p1217)
    (by decide +kernel) (by decide +kernel)

private theorem p734527489 : Nat.Prime 734527489 :=
  prime_of_lucas 734527489 7 8 [(2, 19), (3, 1), (467, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 467))
    (by decide +kernel) (by decide +kernel)

private theorem p1122500609 : Nat.Prime 1122500609 :=
  prime_of_lucas 1122500609 3 8 [(2, 19), (2141, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact p2141)
    (by decide +kernel) (by decide +kernel)

private theorem p1163558287 : Nat.Prime 1163558287 :=
  prime_of_lucas 1163558287 3 8 [(2, 1), (3, 2), (11, 1), (61, 1), (96337, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 61)
      · exact p96337)
    (by decide +kernel) (by decide +kernel)

private theorem p1963982849 : Nat.Prime 1963982849 :=
  prime_of_lucas 1963982849 3 8 [(2, 20), (1873, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact p1873)
    (by decide +kernel) (by decide +kernel)

private theorem p2003304449 : Nat.Prime 2003304449 :=
  prime_of_lucas 2003304449 3 8 [(2, 19), (3821, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact p3821)
    (by decide +kernel) (by decide +kernel)

private theorem p3035103233 : Nat.Prime 3035103233 :=
  prime_of_lucas 3035103233 3 8 [(2, 19), (7, 1), (827, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 827))
    (by decide +kernel) (by decide +kernel)

private theorem p3306160129 : Nat.Prime 3306160129 :=
  prime_of_lucas 3306160129 7 8 [(2, 20), (3, 1), (1051, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact p1051)
    (by decide +kernel) (by decide +kernel)

private theorem p4909957121 : Nat.Prime 4909957121 :=
  prime_of_lucas 4909957121 3 9 [(2, 19), (5, 1), (1873, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact p1873)
    (by decide +kernel) (by decide +kernel)

private theorem p5391777793 : Nat.Prime 5391777793 :=
  prime_of_lucas 5391777793 5 9 [(2, 21), (3, 1), (857, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 857))
    (by decide +kernel) (by decide +kernel)

private theorem p12522618881 : Nat.Prime 12522618881 :=
  prime_of_lucas 12522618881 3 9 [(2, 19), (5, 1), (17, 1), (281, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 281))
    (by decide +kernel) (by decide +kernel)

private theorem p14023131137 : Nat.Prime 14023131137 :=
  prime_of_lucas 14023131137 3 9 [(2, 19), (7, 1), (3821, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact p3821)
    (by decide +kernel) (by decide +kernel)

private theorem p22833266689 : Nat.Prime 22833266689 :=
  prime_of_lucas 22833266689 17 9 [(2, 19), (3, 3), (1613, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact p1613)
    (by decide +kernel) (by decide +kernel)

private theorem p22915055617 : Nat.Prime 22915055617 :=
  prime_of_lucas 22915055617 10 9 [(2, 19), (3, 1), (17, 1), (857, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 857))
    (by decide +kernel) (by decide +kernel)

private theorem p29305077761 : Nat.Prime 29305077761 :=
  prime_of_lucas 29305077761 12 9 [(2, 19), (5, 1), (7, 1), (1597, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact p1597)
    (by decide +kernel) (by decide +kernel)

private theorem p38994444289 : Nat.Prime 38994444289 :=
  prime_of_lucas 38994444289 13 9 [(2, 22), (3, 2), (1033, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact p1033)
    (by decide +kernel) (by decide +kernel)

private theorem p49768562689 : Nat.Prime 49768562689 :=
  prime_of_lucas 49768562689 11 9 [(2, 20), (3, 1), (13, 1), (1217, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact p1217)
    (by decide +kernel) (by decide +kernel)

private theorem p55824089089 : Nat.Prime 55824089089 :=
  prime_of_lucas 55824089089 7 9 [(2, 21), (3, 1), (19, 1), (467, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 467))
    (by decide +kernel) (by decide +kernel)

private theorem p67651502081 : Nat.Prime 67651502081 :=
  prime_of_lucas 67651502081 3 9 [(2, 19), (5, 1), (131, 1), (197, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 131)
      · exact (by norm_num : Nat.Prime 197))
    (by decide +kernel) (by decide +kernel)

private theorem p73908431767 : Nat.Prime 73908431767 :=
  prime_of_lucas 73908431767 3 10 [(2, 1), (3, 2), (13, 1), (315847999, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact p315847999)
    (by decide +kernel) (by decide +kernel)

private theorem p79157526529 : Nat.Prime 79157526529 :=
  prime_of_lucas 79157526529 31 10 [(2, 19), (3, 1), (59, 1), (853, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 59)
      · exact (by norm_num : Nat.Prime 853))
    (by decide +kernel) (by decide +kernel)

private theorem p87737499649 : Nat.Prime 87737499649 :=
  prime_of_lucas 87737499649 19 10 [(2, 20), (3, 4), (1033, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact p1033)
    (by decide +kernel) (by decide +kernel)

private theorem p401154244609 : Nat.Prime 401154244609 :=
  prime_of_lucas 401154244609 7 10 [(2, 19), (3, 1), (13, 1), (23, 1), (853, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 853))
    (by decide +kernel) (by decide +kernel)

private theorem p429603684353 : Nat.Prime 429603684353 :=
  prime_of_lucas 429603684353 3 10 [(2, 21), (127, 1), (1613, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 127)
      · exact p1613)
    (by decide +kernel) (by decide +kernel)

private theorem p590149582849 : Nat.Prime 590149582849 :=
  prime_of_lucas 590149582849 11 10 [(2, 19), (3, 2), (7, 1), (17, 1), (1051, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 17)
      · exact p1051)
    (by decide +kernel) (by decide +kernel)

private theorem p632585453569 : Nat.Prime 632585453569 :=
  prime_of_lucas 632585453569 7 10 [(2, 19), (3, 1), (523, 1), (769, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 523)
      · exact (by norm_num : Nat.Prime 769))
    (by decide +kernel) (by decide +kernel)

private theorem p854051782657 : Nat.Prime 854051782657 :=
  prime_of_lucas 854051782657 5 10 [(2, 18), (3, 1), (19, 1), (61, 1), (937, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 61)
      · exact (by norm_num : Nat.Prime 937))
    (by decide +kernel) (by decide +kernel)

private theorem p863243862017 : Nat.Prime 863243862017 :=
  prime_of_lucas 863243862017 3 10 [(2, 19), (1031, 1), (1597, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact p1031
      · exact p1597)
    (by decide +kernel) (by decide +kernel)

private theorem p1054211571713 : Nat.Prime 1054211571713 :=
  prime_of_lucas 1054211571713 3 10 [(2, 19), (13, 1), (137, 1), (1129, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 137)
      · exact p1129)
    (by decide +kernel) (by decide +kernel)

private theorem p1057937686529 : Nat.Prime 1057937686529 :=
  prime_of_lucas 1057937686529 3 10 [(2, 25), (41, 1), (769, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 41)
      · exact (by norm_num : Nat.Prime 769))
    (by decide +kernel) (by decide +kernel)

private theorem p1101173096449 : Nat.Prime 1101173096449 :=
  prime_of_lucas 1101173096449 11 11 [(2, 19), (3, 2), (109, 1), (2141, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 109)
      · exact p2141)
    (by decide +kernel) (by decide +kernel)

private theorem p1149633036289 : Nat.Prime 1149633036289 :=
  prime_of_lucas 1149633036289 7 11 [(2, 19), (3, 4), (11, 1), (23, 1), (107, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 107))
    (by decide +kernel) (by decide +kernel)

private theorem p1214030282753 : Nat.Prime 1214030282753 :=
  prime_of_lucas 1214030282753 3 11 [(2, 19), (7, 1), (293, 1), (1129, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 293)
      · exact p1129)
    (by decide +kernel) (by decide +kernel)

private theorem p1645619445761 : Nat.Prime 1645619445761 :=
  prime_of_lucas 1645619445761 3 11 [(2, 20), (5, 1), (281, 1), (1117, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 281)
      · exact p1117)
    (by decide +kernel) (by decide +kernel)

private theorem p1708103565313 : Nat.Prime 1708103565313 :=
  prime_of_lucas 1708103565313 5 11 [(2, 19), (3, 1), (19, 1), (61, 1), (937, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 61)
      · exact (by norm_num : Nat.Prime 937))
    (by decide +kernel) (by decide +kernel)

private theorem p6512411462861 : Nat.Prime 6512411462861 :=
  prime_of_lucas 6512411462861 2 11 [(2, 2), (5, 1), (883, 1), (368766221, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 883)
      · exact p368766221)
    (by decide +kernel) (by decide +kernel)

private theorem p7464222720001 : Nat.Prime 7464222720001 :=
  prime_of_lucas 7464222720001 7 11 [(2, 19), (3, 2), (5, 4), (2531, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact p2531)
    (by decide +kernel) (by decide +kernel)

private theorem p65124114628609 : Nat.Prime 65124114628609 :=
  prime_of_lucas 65124114628609 38 12 [(2, 19), (3, 4), (7, 1), (73, 1), (3001, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 73)
      · exact p3001)
    (by decide +kernel) (by decide +kernel)

private theorem p72984420155393 : Nat.Prime 72984420155393 :=
  prime_of_lucas 72984420155393 3 12 [(2, 20), (109, 1), (113, 1), (5651, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 109)
      · exact (by norm_num : Nat.Prime 113)
      · exact p5651)
    (by decide +kernel) (by decide +kernel)

private theorem p130248229257217 : Nat.Prime 130248229257217 :=
  prime_of_lucas 130248229257217 10 12 [(2, 20), (3, 4), (7, 1), (73, 1), (3001, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 73)
      · exact p3001)
    (by decide +kernel) (by decide +kernel)

private theorem p157129325936641 : Nat.Prime 157129325936641 :=
  prime_of_lucas 157129325936641 26 12 [(2, 19), (3, 5), (5, 1), (31, 1), (73, 1), (109, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 31)
      · exact (by norm_num : Nat.Prime 73)
      · exact (by norm_num : Nat.Prime 109))
    (by decide +kernel) (by decide +kernel)

private theorem p1033412632117249 : Nat.Prime 1033412632117249 :=
  prime_of_lucas 1033412632117249 7 13 [(2, 19), (3, 1), (37, 1), (191, 1), (239, 1), (389, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 37)
      · exact (by norm_num : Nat.Prime 191)
      · exact (by norm_num : Nat.Prime 239)
      · exact (by norm_num : Nat.Prime 389))
    (by decide +kernel) (by decide +kernel)

private def vertices : List ℕ :=
  [3, 5, 7, 13, 17, 19, 1597, 2447, 103284737, 433586177, 638058497, 734527489, 1122500609, 1163558287, 1963982849, 2003304449, 3035103233, 3306160129, 4909957121, 5391777793, 12522618881, 14023131137, 22833266689, 22915055617, 29305077761, 38994444289, 49768562689, 55824089089, 67651502081, 73908431767, 79157526529, 87737499649, 401154244609, 429603684353, 590149582849, 632585453569, 854051782657, 863243862017, 1054211571713, 1057937686529, 1101173096449, 1149633036289, 1214030282753, 1645619445761, 1708103565313, 6512411462861, 7464222720001, 65124114628609, 72984420155393, 130248229257217, 157129325936641, 1033412632117249]

private theorem vertices_prime : ∀ p ∈ vertices, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [vertices, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 7), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 13), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 19), by decide, by decide⟩
  · exact ⟨p1597, by decide, by decide⟩
  · exact ⟨p2447, by decide, by decide⟩
  · exact ⟨p103284737, by decide, by decide⟩
  · exact ⟨p433586177, by decide, by decide⟩
  · exact ⟨p638058497, by decide, by decide⟩
  · exact ⟨p734527489, by decide, by decide⟩
  · exact ⟨p1122500609, by decide, by decide⟩
  · exact ⟨p1163558287, by decide, by decide⟩
  · exact ⟨p1963982849, by decide, by decide⟩
  · exact ⟨p2003304449, by decide, by decide⟩
  · exact ⟨p3035103233, by decide, by decide⟩
  · exact ⟨p3306160129, by decide, by decide⟩
  · exact ⟨p4909957121, by decide, by decide⟩
  · exact ⟨p5391777793, by decide, by decide⟩
  · exact ⟨p12522618881, by decide, by decide⟩
  · exact ⟨p14023131137, by decide, by decide⟩
  · exact ⟨p22833266689, by decide, by decide⟩
  · exact ⟨p22915055617, by decide, by decide⟩
  · exact ⟨p29305077761, by decide, by decide⟩
  · exact ⟨p38994444289, by decide, by decide⟩
  · exact ⟨p49768562689, by decide, by decide⟩
  · exact ⟨p55824089089, by decide, by decide⟩
  · exact ⟨p67651502081, by decide, by decide⟩
  · exact ⟨p73908431767, by decide, by decide⟩
  · exact ⟨p79157526529, by decide, by decide⟩
  · exact ⟨p87737499649, by decide, by decide⟩
  · exact ⟨p401154244609, by decide, by decide⟩
  · exact ⟨p429603684353, by decide, by decide⟩
  · exact ⟨p590149582849, by decide, by decide⟩
  · exact ⟨p632585453569, by decide, by decide⟩
  · exact ⟨p854051782657, by decide, by decide⟩
  · exact ⟨p863243862017, by decide, by decide⟩
  · exact ⟨p1054211571713, by decide, by decide⟩
  · exact ⟨p1057937686529, by decide, by decide⟩
  · exact ⟨p1101173096449, by decide, by decide⟩
  · exact ⟨p1149633036289, by decide, by decide⟩
  · exact ⟨p1214030282753, by decide, by decide⟩
  · exact ⟨p1645619445761, by decide, by decide⟩
  · exact ⟨p1708103565313, by decide, by decide⟩
  · exact ⟨p6512411462861, by decide, by decide⟩
  · exact ⟨p7464222720001, by decide, by decide⟩
  · exact ⟨p65124114628609, by decide, by decide⟩
  · exact ⟨p72984420155393, by decide, by decide⟩
  · exact ⟨p130248229257217, by decide, by decide⟩
  · exact ⟨p157129325936641, by decide, by decide⟩
  · exact ⟨p1033412632117249, by decide, by decide⟩

private def forbiddenDivisors : List ℕ :=
  [9, 19, 37, 73, 107, 109, 113, 197, 281, 467, 827, 853, 1033, 1129, 1597, 1613, 1873, 2141, 2307, 2571, 3153, 3651, 3821]

private theorem exclusions {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ forbiddenDivisors, n.factorization 53 % (2 * (262144 * d)) ≠ 262144 * d := by
  intro d hd
  simp only [forbiddenDivisors, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply square_path hu uniq vertices_prime (q := 7464222720001) (p := 17) (r := 3)
      [17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact dvd_pow_add_one_of_powMod 53 (262144 * 9) 7464222720001 6
      (by decide) (by decide) (by decide +kernel)
  · apply square_path hu uniq vertices_prime (q := 1708103565313) (p := 2447) (r := 3)
      [854051782657, 1163558287, 2447] (by decide) (by decide) (by decide +kernel) (by decide)
    exact dvd_pow_add_one_of_powMod 53 (262144 * 19) 1708103565313 6
      (by decide) (by decide) (by decide +kernel)
  · apply square_path hu uniq vertices_prime (q := 1033412632117249) (p := 1033412632117249) (r := 5)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact dvd_pow_add_one_of_powMod 53 (262144 * 37) 1033412632117249 6
      (by decide) (by decide) (by decide +kernel)
  · apply meeting_paths hu uniq vertices_prime (q := 130248229257217) (z := 130248229257217)
      (p := 6512411462861) (s := 5) (r := 3) [65124114628609, 6512411462861] [65124114628609, 5]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    · exact dvd_pow_add_one_of_powMod 53 (262144 * 73) 130248229257217 7
        (by decide) (by decide) (by decide +kernel)
    · exact dvd_pow_add_one_of_powMod 53 (262144 * 73) 130248229257217 7
        (by decide) (by decide) (by decide +kernel)
  · apply meeting_paths hu uniq vertices_prime (q := 1149633036289) (z := 1149633036289)
      (p := 19) (s := 1149633036289) (r := 5) [19] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    · exact dvd_pow_add_one_of_powMod 53 (262144 * 107) 1149633036289 7
        (by decide) (by decide) (by decide +kernel)
    · exact dvd_pow_add_one_of_powMod 53 (262144 * 107) 1149633036289 7
        (by decide) (by decide) (by decide +kernel)
  · apply square_path hu uniq vertices_prime (q := 157129325936641) (p := 17) (r := 3)
      [73908431767, 1597, 17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact dvd_pow_add_one_of_powMod 53 (262144 * 109) 157129325936641 7
      (by decide) (by decide) (by decide +kernel)
  · apply square_path hu uniq vertices_prime (q := 72984420155393) (p := 72984420155393) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact dvd_pow_add_one_of_powMod 53 (262144 * 113) 72984420155393 7
      (by decide) (by decide) (by decide +kernel)
  · apply meeting_paths hu uniq vertices_prime (q := 103284737) (z := 67651502081)
      (p := 103284737) (s := 67651502081) (r := 3) [] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    · exact dvd_pow_add_one_of_powMod 53 (262144 * 197) 103284737 7
        (by decide) (by decide) (by decide +kernel)
    · exact dvd_pow_add_one_of_powMod 53 (262144 * 197) 67651502081 7
        (by decide) (by decide) (by decide +kernel)
  · apply meeting_paths hu uniq vertices_prime (q := 12522618881) (z := 1645619445761)
      (p := 12522618881) (s := 1645619445761) (r := 3) [] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    · exact dvd_pow_add_one_of_powMod 53 (262144 * 281) 12522618881 7
        (by decide) (by decide) (by decide +kernel)
    · exact dvd_pow_add_one_of_powMod 53 (262144 * 281) 1645619445761 7
        (by decide) (by decide) (by decide +kernel)
  · apply meeting_paths hu uniq vertices_prime (q := 734527489) (z := 55824089089)
      (p := 734527489) (s := 55824089089) (r := 5) [] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    · exact dvd_pow_add_one_of_powMod 53 (262144 * 467) 734527489 7
        (by decide) (by decide) (by decide +kernel)
    · exact dvd_pow_add_one_of_powMod 53 (262144 * 467) 55824089089 7
        (by decide) (by decide) (by decide +kernel)
  · apply meeting_paths hu uniq vertices_prime (q := 433586177) (z := 3035103233)
      (p := 433586177) (s := 3035103233) (r := 3) [] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    · exact dvd_pow_add_one_of_powMod 53 (262144 * 827) 433586177 7
        (by decide) (by decide) (by decide +kernel)
    · exact dvd_pow_add_one_of_powMod 53 (262144 * 827) 3035103233 7
        (by decide) (by decide) (by decide +kernel)
  · apply meeting_paths hu uniq vertices_prime (q := 79157526529) (z := 401154244609)
      (p := 79157526529) (s := 401154244609) (r := 5) [] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    · exact dvd_pow_add_one_of_powMod 53 (262144 * 853) 79157526529 7
        (by decide) (by decide) (by decide +kernel)
    · exact dvd_pow_add_one_of_powMod 53 (262144 * 853) 401154244609 7
        (by decide) (by decide) (by decide +kernel)
  · apply meeting_paths hu uniq vertices_prime (q := 38994444289) (z := 87737499649)
      (p := 38994444289) (s := 87737499649) (r := 5) [] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    · exact dvd_pow_add_one_of_powMod 53 (262144 * 1033) 38994444289 8
        (by decide) (by decide) (by decide +kernel)
    · exact dvd_pow_add_one_of_powMod 53 (262144 * 1033) 87737499649 8
        (by decide) (by decide) (by decide +kernel)
  · apply meeting_paths hu uniq vertices_prime (q := 1054211571713) (z := 1214030282753)
      (p := 1054211571713) (s := 1214030282753) (r := 3) [] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    · exact dvd_pow_add_one_of_powMod 53 (262144 * 1129) 1054211571713 8
        (by decide) (by decide) (by decide +kernel)
    · exact dvd_pow_add_one_of_powMod 53 (262144 * 1129) 1214030282753 8
        (by decide) (by decide) (by decide +kernel)
  · apply meeting_paths hu uniq vertices_prime (q := 29305077761) (z := 863243862017)
      (p := 29305077761) (s := 863243862017) (r := 3) [] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    · exact dvd_pow_add_one_of_powMod 53 (262144 * 1597) 29305077761 8
        (by decide) (by decide) (by decide +kernel)
    · exact dvd_pow_add_one_of_powMod 53 (262144 * 1597) 863243862017 8
        (by decide) (by decide) (by decide +kernel)
  · apply meeting_paths hu uniq vertices_prime (q := 22833266689) (z := 429603684353)
      (p := 22833266689) (s := 429603684353) (r := 13) [] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    · exact dvd_pow_add_one_of_powMod 53 (262144 * 1613) 22833266689 8
        (by decide) (by decide) (by decide +kernel)
    · exact dvd_pow_add_one_of_powMod 53 (262144 * 1613) 429603684353 8
        (by decide) (by decide) (by decide +kernel)
  · apply meeting_paths hu uniq vertices_prime (q := 1963982849) (z := 4909957121)
      (p := 1963982849) (s := 4909957121) (r := 3) [] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    · exact dvd_pow_add_one_of_powMod 53 (262144 * 1873) 1963982849 8
        (by decide) (by decide) (by decide +kernel)
    · exact dvd_pow_add_one_of_powMod 53 (262144 * 1873) 4909957121 8
        (by decide) (by decide) (by decide +kernel)
  · apply meeting_paths hu uniq vertices_prime (q := 1122500609) (z := 1101173096449)
      (p := 1122500609) (s := 1101173096449) (r := 5) [] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    · exact dvd_pow_add_one_of_powMod 53 (262144 * 2141) 1122500609 8
        (by decide) (by decide) (by decide +kernel)
    · exact dvd_pow_add_one_of_powMod 53 (262144 * 2141) 1101173096449 8
        (by decide) (by decide) (by decide +kernel)
  · apply meeting_paths hu uniq vertices_prime (q := 632585453569) (z := 1057937686529)
      (p := 632585453569) (s := 1057937686529) (r := 5) [] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    · exact dvd_pow_add_one_of_powMod 53 (262144 * 2307) 632585453569 8
        (by decide) (by decide) (by decide +kernel)
    · exact dvd_pow_add_one_of_powMod 53 (262144 * 2307) 1057937686529 8
        (by decide) (by decide) (by decide +kernel)
  · apply meeting_paths hu uniq vertices_prime (q := 5391777793) (z := 22915055617)
      (p := 5391777793) (s := 22915055617) (r := 13) [] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    · exact dvd_pow_add_one_of_powMod 53 (262144 * 2571) 5391777793 8
        (by decide) (by decide) (by decide +kernel)
    · exact dvd_pow_add_one_of_powMod 53 (262144 * 2571) 22915055617 8
        (by decide) (by decide) (by decide +kernel)
  · apply meeting_paths hu uniq vertices_prime (q := 3306160129) (z := 590149582849)
      (p := 3306160129) (s := 590149582849) (r := 5) [] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    · exact dvd_pow_add_one_of_powMod 53 (262144 * 3153) 3306160129 8
        (by decide) (by decide) (by decide +kernel)
    · exact dvd_pow_add_one_of_powMod 53 (262144 * 3153) 590149582849 8
        (by decide) (by decide) (by decide +kernel)
  · apply meeting_paths hu uniq vertices_prime (q := 638058497) (z := 49768562689)
      (p := 638058497) (s := 49768562689) (r := 7) [] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    · exact dvd_pow_add_one_of_powMod 53 (262144 * 3651) 638058497 8
        (by decide) (by decide) (by decide +kernel)
    · exact dvd_pow_add_one_of_powMod 53 (262144 * 3651) 49768562689 8
        (by decide) (by decide) (by decide +kernel)
  · apply meeting_paths hu uniq vertices_prime (q := 2003304449) (z := 14023131137)
      (p := 2003304449) (s := 14023131137) (r := 3) [] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    · exact dvd_pow_add_one_of_powMod 53 (262144 * 3821) 2003304449 8
        (by decide) (by decide) (by decide +kernel)
    · exact dvd_pow_add_one_of_powMod 53 (262144 * 3821) 14023131137 8
        (by decide) (by decide) (by decide +kernel)


/-- A prime that is 2 modulo 53 sees 53 as a quadratic nonresidue.
Writing its half-exponent as 2^k d gives the indicated factor of a shifted power. -/
private theorem reciprocity_seed {k d q : ℕ} (hq : q.Prime)
    (hshape : q = 2 ^ (k + 1) * d + 1) (hres : q % 53 = 2) :
    q ∣ 53 ^ (2 ^ k * d) + 1 := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (Nat.Prime 53) := ⟨by norm_num⟩
  have hdouble : q = 2 * (2 ^ k * d) + 1 := by
    calc
      q = 2 ^ (k + 1) * d + 1 := hshape
      _ = 2 * (2 ^ k * d) + 1 := by rw [pow_succ]; ring
  have hodd : q ≠ 2 := by omega
  have hhalf : q / 2 = 2 ^ k * d := by omega
  have hresZ : (q : ℤ) % 53 = 2 := by exact_mod_cast hres
  have hsym : legendreSym q 53 = -1 := by
    calc
      legendreSym q 53 = legendreSym 53 (q : ℤ) :=
        legendreSym.quadratic_reciprocity_one_mod_four (p := 53) (q := q) (by decide) hodd
      _ = legendreSym 53 ((q : ℤ) % 53) := legendreSym.mod 53 q
      _ = legendreSym 53 2 := by rw [hresZ]
      _ = -1 := by
        rw [legendreSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight]
        decide
  have hpower : (53 : ZMod q) ^ (2 ^ k * d) = -1 := by
    simpa only [hsym, hhalf, Int.cast_neg, Int.cast_one, Int.cast_ofNat] using
      (legendreSym.eq_pow q (53 : ℤ)).symm
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [hpower, neg_add_cancel]


private theorem sieve : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro n hu uniq _he
  refine ⟨exclusions hu uniq, ?_⟩
  intro d q hq hshape hres h9 he
  have seed := reciprocity_seed (k := 18) (d := d) hq hshape hres
  have forced : q ∣ 2 * n := seed.trans (ud_pow_add_one_dvd hu (root_mem hu uniq) he)
  have q2 : q ≠ 2 := by rintro rfl; norm_num at h9
  have q53 : q ≠ 53 := by rintro rfl; norm_num at hres
  exact square_kill uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    (h9.trans (chain_step hu uniq hq q2 q53 forced))

end Level18SieveProof

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 :=
  Level18SieveProof.sieve
