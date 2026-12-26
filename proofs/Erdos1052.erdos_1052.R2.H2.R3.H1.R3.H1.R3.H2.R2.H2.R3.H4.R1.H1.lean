import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R2_H2_R3_H4_R1
import Mathlib

/-!
For a simple seed r, discard roots whose descendants use up a prime of the
fixed odd core. The least descendant of each remaining root is a distinct
Mersenne prime. Its exponent m locates the relative deficit of r from the
next power of two in the interval [2^(-m), 4·2^(-m)). These intervals are
disjoint for odd prime exponents. The residual question counts the occupied
intervals without a reachability relation.
-/
-- Credit: @Rexarrior
-- Agent: OpenResearch | Codex
-- Model: gpt-6.3-astra
-- Earlier terminal injection and Mersenne exponent analysis: Kimi K3.1 Pro (OpenCode).
-- Uses: @Rexarrior, notes #539426, #541104 and #542132.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/103311
-- Forest and reciprocal lemmas by @Rexarrior and @AlfredMelson (PR #52600).
namespace OddPartTransfer

namespace E1052CoreForest

open scoped BigOperators

def edge (P : Finset ℕ) (p c : ℕ) : Prop :=
  p ∈ P ∧ c ∈ P ∧ c ∣ p + 1

noncomputable def closure (P R : Finset ℕ) : Finset ℕ := by
  classical
  exact P.filter fun q => ∃ r ∈ R, Relation.ReflTransGen (edge P) r q

theorem mem_closure {P R : Finset ℕ} {q : ℕ} :
    q ∈ closure P R ↔ q ∈ P ∧ ∃ r ∈ R, Relation.ReflTransGen (edge P) r q := by
  classical
  exact Finset.mem_filter

theorem closure_subset (P R : Finset ℕ) : closure P R ⊆ P :=
  fun _ h => (mem_closure.mp h).1

theorem roots_subset {P R : Finset ℕ} (hR : R ⊆ P) : R ⊆ closure P R :=
  fun r hr => mem_closure.mpr ⟨hR hr, r, hr, .refl⟩

theorem closure_step {P R : Finset ℕ} {p q : ℕ}
    (hp : p ∈ closure P R) (he : edge P p q) : q ∈ closure P R := by
  obtain ⟨_, r, hr, path⟩ := mem_closure.mp hp
  exact mem_closure.mpr ⟨he.2.1, r, hr, path.tail he⟩

theorem closure_cases {P R : Finset ℕ} {q : ℕ} (hq : q ∈ closure P R) :
    q ∈ R ∨ ∃ p ∈ closure P R, edge P p q := by
  obtain ⟨_, r, hr, path⟩ := mem_closure.mp hq
  cases path with
  | refl => exact Or.inl hr
  | @tail p q path he =>
      exact Or.inr ⟨p, mem_closure.mpr ⟨he.1, r, hr, path⟩, he⟩

private theorem same_source {P : Finset ℕ}
    (hparent : ∀ ⦃p p' q : ℕ⦄, edge P p q → edge P p' q → p = p')
    {r q : ℕ} (path : Relation.ReflTransGen (edge P) r q)
    (hr : ∀ ⦃p : ℕ⦄, ¬ edge P p r) :
    ∀ s, (∀ ⦃p : ℕ⦄, ¬ edge P p s) → Relation.ReflTransGen (edge P) s q → r = s := by
  induction path with
  | refl =>
      intro s _ other
      cases other with
      | refl => rfl
      | tail _ he => exact False.elim (hr he)
  | @tail p q path he ih =>
      intro s hs other
      cases other with
      | refl => exact False.elim (hs he)
      | @tail p' _ other he' =>
          have hp : p = p' := hparent he he'
          subst p'
          exact ih s hs other

theorem closure_disjoint {P R S : Finset ℕ}
    (hparent : ∀ ⦃p p' q : ℕ⦄, edge P p q → edge P p' q → p = p')
    (hR : ∀ ⦃p r : ℕ⦄, r ∈ R → ¬ edge P p r)
    (hS : ∀ ⦃p s : ℕ⦄, s ∈ S → ¬ edge P p s)
    (hd : Disjoint R S) : Disjoint (closure P R) (closure P S) := by
  refine Finset.disjoint_left.mpr fun q hq hq' => ?_
  obtain ⟨_, r, hr, path⟩ := mem_closure.mp hq
  obtain ⟨_, s, hs, other⟩ := mem_closure.mp hq'
  have hrs : r = s := same_source hparent path (fun {_} => hR hr) s (fun {_} => hS hs) other
  exact Finset.disjoint_left.mp hd hr (hrs ▸ hs)

private theorem factorization_prime_product {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (r : ℕ) :
    (∏ p ∈ S, p).factorization r = if r ∈ S then 1 else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun p hp => (hS p hp).ne_zero)]
  calc
    (∑ p ∈ S, p.factorization r) = ∑ p ∈ S, if p = r then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      simp [(hS p hp).factorization, Finsupp.single_apply]
    _ = _ := Finset.sum_ite_eq' S r fun _ => 1


structure Completion (a c C : ℕ) (S : Finset ℕ) : Prop where
  c_pos : 0 < c
  c_odd : Odd c
  core_le : c ≤ C
  primes : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ ¬ q ∣ c
  balance : (2^a+1) * C * (∏ q ∈ S, (q+1)) = 2^(a+1) * c * (∏ q ∈ S, q)

def roots (S : Finset ℕ) (Q : ℕ) : Finset ℕ := Q.primeFactors ∩ S

noncomputable def block (S : Finset ℕ) (Q : ℕ) : Finset ℕ := closure S (roots S Q)

def Clean (S : Finset ℕ) (c Q : ℕ) : Prop :=
  Disjoint Q.primeFactors c.primeFactors ∧
    ∀ q ∈ block S Q, Disjoint (q+1).primeFactors c.primeFactors

def charge (c u : ℕ) : ℕ := ∑ r ∈ c.primeFactors, u.factorization r

noncomputable def abundance (S : Finset ℕ) : ℚ :=
  ∏ q ∈ S, (1 + 1 / (q : ℚ))

theorem block_subset (S : Finset ℕ) (Q : ℕ) : block S Q ⊆ S := closure_subset _ _

theorem block_step {S : Finset ℕ} {Q p q : ℕ} (hp : p ∈ block S Q) (he : edge S p q) :
    q ∈ block S Q := closure_step hp he

theorem seed_ne_zero (a : ℕ) : (2^a+1 : ℕ) ≠ 0 := Nat.succ_ne_zero _

theorem Completion.valuation {a c C : ℕ} {S : Finset ℕ} (h : Completion a c C S) (r : ℕ) :
    (2^a+1).factorization r + C.factorization r +
      (∑ q ∈ S, (q+1).factorization r) =
    (2^(a+1)).factorization r + c.factorization r + (if r ∈ S then 1 else 0) := by
  classical
  have hc := h.c_pos.ne'
  have hc' : C ≠ 0 := (h.c_pos.trans_le h.core_le).ne'
  have hS : (∏ q ∈ S, q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => (h.primes q hq).1.ne_zero
  have hS' : (∏ q ∈ S, (q+1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q _ => Nat.succ_ne_zero q
  have h2 : (2^(a+1) : ℕ) ≠ 0 := pow_ne_zero _ (by decide)
  have hbal := congrArg (fun n : ℕ => n.factorization r) h.balance
  rw [Nat.factorization_mul (mul_ne_zero (seed_ne_zero _) hc') hS',
    Finsupp.add_apply, Nat.factorization_mul (seed_ne_zero _) hc', Finsupp.add_apply,
    Nat.factorization_prod_apply (fun q _ => Nat.succ_ne_zero q),
    Nat.factorization_mul (mul_ne_zero h2 hc) hS, Finsupp.add_apply,
    Nat.factorization_mul h2 hc, Finsupp.add_apply,
    factorization_prime_product (fun q hq => (h.primes q hq).1)] at hbal
  exact hbal

private theorem pow_two_val_zero {k r : ℕ} (hr2 : r ≠ 2) :
    (2 ^ k : ℕ).factorization r = 0 := by
  simp [Nat.factorization_pow, Nat.prime_two.factorization, Ne.symm hr2]

theorem Completion.simple_budget {a c C : ℕ} {S : Finset ℕ}
    (h : Completion a c C S) {r : ℕ} (hr : r ∈ S) :
    (2^a+1).factorization r + C.factorization r +
      (∑ q ∈ S, (q+1).factorization r) = 1 := by
  have hz := h.valuation r
  obtain ⟨_,hr2,hrc⟩ := h.primes r hr
  rw [pow_two_val_zero hr2, Nat.factorization_eq_zero_of_not_dvd hrc, if_pos hr] at hz
  simpa using hz

theorem Completion.core_budget {a c C : ℕ} {S : Finset ℕ}
    (h : Completion a c C S) {r : ℕ} (hr : r ∈ c.primeFactors) :
    (2^a+1).factorization r + C.factorization r +
      (∑ q ∈ S, (q+1).factorization r) = c.factorization r := by
  have hrc := (Nat.mem_primeFactors.mp hr).2.1
  have hr2 : r ≠ 2 := by
    intro he
    subst r
    have ho := Nat.odd_iff.mp h.c_odd
    have he := Nat.dvd_iff_mod_eq_zero.mp hrc
    omega
  have hrS : r ∉ S := fun hrS => (h.primes r hrS).2.2 hrc
  have hv := h.valuation r
  rw [pow_two_val_zero hr2, if_neg hrS] at hv
  simpa using hv

private theorem shift_le_sum {S : Finset ℕ} {q : ℕ} (hq : q ∈ S) (r : ℕ) :
    (q+1).factorization r ≤ ∑ p ∈ S, (p+1).factorization r :=
  Finset.single_le_sum (f := fun p => (p+1).factorization r) (fun _ _ => Nat.zero_le _) hq

theorem Completion.seed_mem {a c C : ℕ} {S : Finset ℕ}
    (h : Completion a c C S) {r : ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c) (hd : r ∣ 2^a+1) : r ∈ S := by
  by_contra hnr
  have hval := h.valuation r
  rw [pow_two_val_zero hr2, Nat.factorization_eq_zero_of_not_dvd hrc, if_neg hnr] at hval
  have hp := hr.factorization_pos_of_dvd (seed_ne_zero _) hd
  omega

theorem Completion.child_mem {a c C : ℕ} {S : Finset ℕ}
    (h : Completion a c C S) {p r : ℕ} (hp : p ∈ S)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c) (hd : r ∣ p+1) : r ∈ S := by
  by_contra hnr
  have hval := h.valuation r
  rw [pow_two_val_zero hr2, Nat.factorization_eq_zero_of_not_dvd hrc, if_neg hnr] at hval
  have hv : 0 < (p+1).factorization r := hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
  have hs := shift_le_sum hp r
  omega

theorem Completion.parent_unique {a c C : ℕ} {S : Finset ℕ}
    (h : Completion a c C S) {p p' r : ℕ}
    (he : edge S p r) (he' : edge S p' r) : p = p' := by
  classical
  by_contra hne
  have hr := (h.primes r he.2.1).1
  have hval := h.simple_budget he.2.1
  have hp : 0 < (p+1).factorization r := hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) he.2.2
  have hp' : 0 < (p'+1).factorization r := hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) he'.2.2
  have hsub : ({p,p'} : Finset ℕ) ⊆ S := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact he.1
    · exact he'.1
  have hs : (p+1).factorization r + (p'+1).factorization r ≤
      ∑ q ∈ S, (q+1).factorization r := by
    rw [← Finset.sum_pair (f := fun q => (q+1).factorization r) hne]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  omega

theorem Completion.seed_no_parent {a c C : ℕ} {S : Finset ℕ}
    (h : Completion a c C S) {p r : ℕ}
    (he : edge S p r) (hd : r ∣ 2^a+1) : False := by
  have hr := (h.primes r he.2.1).1
  have hv := h.simple_budget he.2.1
  have h1 := hr.factorization_pos_of_dvd (seed_ne_zero _) hd
  have h2 : 0 < (p+1).factorization r := hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) he.2.2
  have hs := shift_le_sum he.1 r
  omega

theorem Completion.child_val_one {a c C : ℕ} {S : Finset ℕ}
    (h : Completion a c C S) {p r : ℕ} (he : edge S p r) :
    (p+1).factorization r = 1 := by
  have hp : 0 < (p+1).factorization r :=
    (h.primes r he.2.1).1.factorization_pos_of_dvd (Nat.succ_ne_zero _) he.2.2
  have hs := shift_le_sum he.1 r
  have hv := h.simple_budget he.2.1
  omega

private theorem closure_balance {P R : Finset ℕ} (hR : R ⊆ P)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hchildren : ∀ ⦃p r : ℕ⦄, p ∈ closure P R → r.Prime → r ≠ 2 →
      r ∣ p + 1 → r ∈ P)
    (hparent : ∀ ⦃p p' q : ℕ⦄, edge P p q → edge P p' q → p = p')
    (hroot : ∀ ⦃p r : ℕ⦄, r ∈ R → ¬ edge P p r)
    (hvalOne : ∀ ⦃p r : ℕ⦄, edge P p r → (p+1).factorization r = 1) :
    ∃ W : ℕ, (∏ r ∈ R, r) * (∏ q ∈ closure P R, (q + 1)) =
      2 ^ W * ∏ q ∈ closure P R, q := by
  classical
  let C := closure P R
  have hCP : C ⊆ P := closure_subset P R
  have hRp : ∀ p ∈ R, p.Prime := fun p hp => (hP p (hR hp)).1
  have hCp : ∀ p ∈ C, p.Prime := fun p hp => (hP p (hCP hp)).1
  let W := ∑ p ∈ C, (p + 1).factorization 2
  refine ⟨W, ?_⟩
  change (∏ r ∈ R, r) * (∏ q ∈ C, (q + 1)) = 2 ^ W * ∏ q ∈ C, q
  have hR0 : (∏ p ∈ R, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hRp p hp).ne_zero
  have hC0 : (∏ p ∈ C, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hCp p hp).ne_zero
  have hC1pt : ∀ p ∈ C, p + 1 ≠ 0 := fun p _ => Nat.succ_ne_zero p
  have hC1 : (∏ p ∈ C, (p + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hC1pt
  have hW : (2 : ℕ) ^ W ≠ 0 := pow_ne_zero _ (by decide)
  apply Nat.eq_of_factorization_eq (mul_ne_zero hR0 hC1) (mul_ne_zero hW hC0)
  intro r
  rw [Nat.factorization_mul hR0 hC1, Nat.factorization_mul hW hC0,
    Finsupp.add_apply, Finsupp.add_apply, factorization_prime_product hRp,
    factorization_prime_product hCp, Nat.factorization_prod_apply hC1pt]
  by_cases hr2 : r = 2
  · subst r
    have h2P : 2 ∉ P := fun h => (hP 2 h).2 rfl
    have h2R : 2 ∉ R := fun h => h2P (hR h)
    have h2C : 2 ∉ C := fun h => h2P (hCP h)
    rw [if_neg h2R, if_neg h2C, Nat.factorization_pow_self Nat.prime_two, zero_add, add_zero]
  have h2 : (2 ^ W).factorization r = 0 := by
    simp [Nat.factorization_pow, Nat.prime_two.factorization, Ne.symm hr2]
  rw [h2, zero_add]
  by_cases hr : r.Prime
  · have hsource : ∀ ⦃p : ℕ⦄, p ∈ C → r ∣ p + 1 → edge P p r :=
      fun {_} hp hd => ⟨hCP hp, hchildren hp hr hr2 hd, hd⟩
    by_cases hRr : r ∈ R
    · have hCr : r ∈ C := roots_subset hR hRr
      have hs : (∑ p ∈ C, (p + 1).factorization r) = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        exact Nat.factorization_eq_zero_of_not_dvd fun hd => hroot hRr (hsource hp hd)
      simp [hRr, hCr, hs]
    by_cases hCr : r ∈ C
    · obtain ⟨p, hp, he⟩ := (closure_cases hCr).resolve_left hRr
      change p ∈ C at hp
      have hp1 := hvalOne he
      have hs : (∑ p' ∈ C, (p' + 1).factorization r) = 1 := by
        calc
          (∑ p' ∈ C, (p' + 1).factorization r) = ∑ p' ∈ C, if p' = p then 1 else 0 := by
            apply Finset.sum_congr rfl
            intro p' hp'
            by_cases heq : p' = p
            · simpa [heq] using hp1
            · rw [if_neg heq]
              exact Nat.factorization_eq_zero_of_not_dvd fun hd => heq (hparent (hsource hp' hd) he)
          _ = 1 := by simp [Finset.sum_ite_eq', hp]
      simp [hRr, hCr, hs]
    · have hs : (∑ p ∈ C, (p + 1).factorization r) = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        exact Nat.factorization_eq_zero_of_not_dvd fun hd => hCr (closure_step hp (hsource hp hd))
      simp [hRr, hCr, hs]
  · have hRr : r ∉ R := fun h => hr (hRp r h)
    have hCr : r ∉ C := fun h => hr (hCp r h)
    simp [hRr, hCr, Nat.factorization_eq_zero_of_not_prime _ hr]


theorem Completion.clean_child_mem {a c C : ℕ} {S : Finset ℕ} {Q q r : ℕ}
    (h : Completion a c C S) (hclean : Clean S c Q) (hq : q ∈ block S Q)
    (hr : r.Prime) (hr2 : r ≠ 2) (hd : r ∣ q+1) : r ∈ S := by
  apply h.child_mem (block_subset S Q hq) hr hr2 _ hd
  intro hc
  exact Finset.disjoint_left.mp (hclean.2 q hq)
    (Nat.mem_primeFactors.mpr ⟨hr,hd,Nat.succ_ne_zero _⟩)
    (Nat.mem_primeFactors.mpr ⟨hr,hc,h.c_pos.ne'⟩)

theorem Completion.clean_shift_closed {a c C : ℕ} {S : Finset ℕ} {Q q r : ℕ}
    (h : Completion a c C S) (hclean : Clean S c Q) (hq : q ∈ block S Q)
    (hr : r.Prime) (hr2 : r ≠ 2) (hd : r ∣ q+1) : r ∈ block S Q :=
  block_step hq ⟨block_subset S Q hq,h.clean_child_mem hclean hq hr hr2 hd,hd⟩

theorem Completion.root_prod {a c C : ℕ} {S : Finset ℕ} {Q : ℕ}
    (h : Completion a c C S) (hQodd : Odd Q) (hQgt : 1 < Q)
    (hQdvd : Q ∣ 2^a+1) (hclean : Clean S c Q) :
    ∏ r ∈ roots S Q, r = Q := by
  have hQ0 : Q ≠ 0 := by omega
  have hsub : Q.primeFactors ⊆ S := by
    intro r hr
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hr
    have hr2 : r ≠ 2 := by
      intro he
      subst r
      have ho := Nat.odd_iff.mp hQodd
      have hv := Nat.dvd_iff_mod_eq_zero.mp hd
      omega
    have hrc : ¬ r ∣ c := fun hc =>
      Finset.disjoint_left.mp hclean.1 hr
        (Nat.mem_primeFactors.mpr ⟨hp,hc,h.c_pos.ne'⟩)
    exact h.seed_mem hp hr2 hrc (hd.trans hQdvd)
  have hval (r : ℕ) (hr : r ∈ Q.primeFactors) : Q.factorization r = 1 := by
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hr
    have hle := (Nat.factorization_le_iff_dvd hQ0 (seed_ne_zero a)).mpr hQdvd r
    have hbud := h.simple_budget (hsub hr)
    have hpos := hp.factorization_pos_of_dvd hQ0 hd
    omega
  rw [roots, Finset.inter_eq_left.mpr hsub]
  calc
    _ = ∏ r ∈ Q.primeFactors, r ^ Q.factorization r := by
      apply Finset.prod_congr rfl
      intro r hr
      rw [hval r hr,pow_one]
    _ = _ := by simpa only [Finsupp.prod,Nat.support_factorization] using
      (Nat.prod_factorization_pow_eq_self hQ0)

theorem Completion.clean_balance {a c C : ℕ} {S : Finset ℕ} {Q : ℕ}
    (h : Completion a c C S) (hQodd : Odd Q) (hQgt : 1 < Q)
    (hQdvd : Q ∣ 2^a+1) (hclean : Clean S c Q) :
    ∃ W : ℕ, Q*(∏ q ∈ block S Q, (q+1)) = 2^W * (∏ q ∈ block S Q,q) := by
  obtain ⟨W,hw⟩ := closure_balance
    (R := roots S Q) (Finset.inter_subset_right) (fun p hp => ⟨(h.primes p hp).1,(h.primes p hp).2.1⟩)
    (fun {_ _} hp hr hr2 hd => h.clean_child_mem hclean hp hr hr2 hd)
    (fun {_ _ _} he he' => h.parent_unique he he')
    (fun {_ r} hr he =>
      h.seed_no_parent he ((Nat.mem_primeFactors.mp (Finset.mem_inter.mp hr).1).2.1.trans hQdvd))
    (fun {_ _} he => h.child_val_one he)
  change (∏ r ∈ roots S Q,r) * (∏ q ∈ block S Q,(q+1)) =
    2^W * (∏ q ∈ block S Q,q) at hw
  rw [h.root_prod hQodd hQgt hQdvd hclean] at hw
  exact ⟨W,hw⟩

theorem Completion.leaf_mersenne {a c C : ℕ} {S : Finset ℕ} {Q q : ℕ}
    (h : Completion a c C S) (hclean : Clean S c Q) (hq : q ∈ block S Q)
    (hleaf : ∀ r ∈ block S Q, ¬ r ∣ q+1) :
    ∃ k : ℕ, q+1 = 2^k := by
  let k := (q+1).factorization 2
  refine ⟨k, Nat.eq_of_factorization_eq (Nat.succ_ne_zero q) (pow_ne_zero _ (by decide)) ?_⟩
  intro r
  by_cases hr2 : r = 2
  · subst r
    exact (Nat.factorization_pow_self Nat.prime_two).symm
  rw [pow_two_val_zero hr2]
  by_cases hr : r.Prime
  · apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact hleaf r (h.clean_shift_closed hclean hq hr hr2 hd) hd
  · exact Nat.factorization_eq_zero_of_not_prime _ hr


section Families

open scoped Classical

variable {ι : Type*} [DecidableEq ι]
variable {a c C : ℕ} {S : Finset ℕ}

theorem Completion.blocks_disjoint (h : Completion a c C S) (I : Finset ι) (Q : ι → ℕ)
    (hdiv : (∏ i ∈ I,Q i) ∣ 2^a+1)
    {i j : ι} (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j) :
    Disjoint (block S (Q i)) (block S (Q j)) := by
  have root_dvd {i : ι} (hi : i ∈ I) {r : ℕ} (hr : r ∈ roots S (Q i)) : r ∣ 2^a+1 :=
    ((Nat.mem_primeFactors.mp (Finset.mem_inter.mp hr).1).2.1.trans
      (Finset.dvd_prod_of_mem Q hi)).trans hdiv
  apply closure_disjoint (fun {_ _ _} he he' => h.parent_unique he he')
  · intro p r hr he
    exact h.seed_no_parent he (root_dvd hi hr)
  · intro p r hr he
    exact h.seed_no_parent he (root_dvd hj hr)
  refine Finset.disjoint_left.mpr fun r hri hrj => ?_
  obtain ⟨hri',hrS⟩ := Finset.mem_inter.mp hri
  have hrj' := (Finset.mem_inter.mp hrj).1
  obtain ⟨hr,hrdi,_⟩ := Nat.mem_primeFactors.mp hri'
  have hrdj := (Nat.mem_primeFactors.mp hrj').2.1
  have hsub : ({i,j} : Finset ι) ⊆ I := by
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hi
    · exact hj
  have hQ : Q i * Q j ∣ ∏ k ∈ I, Q k := by
    have hQ := Finset.prod_dvd_prod_of_subset _ _ Q hsub
    rwa [Finset.prod_pair hij] at hQ
  have hsq : r ^ 2 ∣ (2^a+1 : ℕ) := by
    rw [pow_two]
    exact ((mul_dvd_mul hrdi hrdj).trans hQ).trans hdiv
  have hval := (hr.pow_dvd_iff_le_factorization (seed_ne_zero a)).mp hsq
  have hv := h.simple_budget hrS
  omega

theorem Completion.blocks_pairwise (h : Completion a c C S) (I : Finset ι) (Q : ι → ℕ)
    (hdiv : (∏ i ∈ I,Q i) ∣ 2^a+1) :
    (I : Set ι).PairwiseDisjoint (fun i => block S (Q i)) :=
  fun _ hi _ hj hne => h.blocks_disjoint I Q hdiv hi hj hne

omit [DecidableEq ι] in
theorem block_union_subset (S : Finset ℕ) (I : Finset ι) (Q : ι → ℕ) :
    I.biUnion (fun i => block S (Q i)) ⊆ S := by
  intro q hq
  obtain ⟨i,_,hq⟩ := Finset.mem_biUnion.mp hq
  exact block_subset S (Q i) hq

private theorem charge_pos {c u : ℕ} (h : ¬ Disjoint u.primeFactors c.primeFactors) :
    0 < charge c u := by
  by_contra nh
  apply h
  refine Finset.disjoint_left.mpr fun r hr hrc => ?_
  obtain ⟨hr',hd,hu⟩ := Nat.mem_primeFactors.mp hr
  have hv := hr'.factorization_pos_of_dvd hu hd
  have hle : u.factorization r ≤ charge c u :=
    Finset.single_le_sum (f := fun q => u.factorization q) (fun _ _ => Nat.zero_le _) hrc
  omega

private theorem unit_charge_le {S : Finset ℕ} {c Q : ℕ} :
    (if ¬ Clean S c Q then 1 else 0) ≤
      charge c Q + ∑ q ∈ block S Q, charge c (q+1) := by
  by_cases h : Clean S c Q
  · rw [if_neg (not_not_intro h)]
    exact Nat.zero_le _
  · rw [if_pos h]
    by_cases hQ : Disjoint Q.primeFactors c.primeFactors
    · have hex : ∃ q ∈ block S Q, ¬ Disjoint (q+1).primeFactors c.primeFactors := by
        by_contra! hn
        exact h ⟨hQ,hn⟩
      obtain ⟨q,hq,hn⟩ := hex
      have hv := charge_pos hn
      have hle : charge c (q+1) ≤ ∑ p ∈ block S Q, charge c (p+1) :=
        Finset.single_le_sum (f := fun p => charge c (p+1)) (fun _ _ => Nat.zero_le _) hq
      omega
    · have hv := charge_pos hQ
      omega

theorem Completion.charged_card_le (h : Completion a c C S) (I : Finset ι) (Q : ι → ℕ)
    (hQ : ∀ i ∈ I, 1 < Q i) (hdiv : (∏ i ∈ I,Q i) ∣ 2^a+1) :
    (I.filter fun i => ¬ Clean S c (Q i)).card ≤ ∑ r ∈ c.primeFactors,c.factorization r := by
  classical
  have hQ0 : ∀ i ∈ I,Q i ≠ 0 := fun i hi => by have := hQ i hi; omega
  have hP0 : (∏ i ∈ I,Q i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hQ0
  have hf (r : ℕ) : (∑ i ∈ I, (Q i).factorization r) ≤ (2^a+1).factorization r := by
    have hv := (Nat.factorization_le_iff_dvd hP0 (seed_ne_zero a)).mpr hdiv r
    rw [Nat.factorization_prod_apply hQ0] at hv
    exact hv
  have hg (r : ℕ) :
      (∑ i ∈ I, ∑ q ∈ block S (Q i), (q+1).factorization r) ≤
        ∑ q ∈ S, (q+1).factorization r := by
    rw [← Finset.sum_biUnion (h.blocks_pairwise I Q hdiv)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (block_union_subset S I Q)
      (fun _ _ _ => Nat.zero_le _)
  have hsumQ :
      (∑ i ∈ I, charge c (Q i)) =
        ∑ r ∈ c.primeFactors, ∑ i ∈ I, (Q i).factorization r := by
    unfold charge
    exact Finset.sum_comm
  have hsumS :
      (∑ i ∈ I, ∑ q ∈ block S (Q i), charge c (q+1)) =
        ∑ r ∈ c.primeFactors, ∑ i ∈ I, ∑ q ∈ block S (Q i), (q+1).factorization r := by
    unfold charge
    calc
      _ = ∑ i ∈ I, ∑ r ∈ c.primeFactors, ∑ q ∈ block S (Q i), (q+1).factorization r :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [Finset.card_filter]
  calc
    _ ≤ ∑ i ∈ I, (charge c (Q i) + ∑ q ∈ block S (Q i), charge c (q+1)) :=
      Finset.sum_le_sum fun _ _ => unit_charge_le
    _ = ∑ r ∈ c.primeFactors, ((∑ i ∈ I, (Q i).factorization r) +
      ∑ i ∈ I, ∑ q ∈ block S (Q i), (q+1).factorization r) := by
      rw [Finset.sum_add_distrib, hsumQ, hsumS, Finset.sum_add_distrib]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro r hr
      have hv := h.core_budget hr
      have h₁ := hf r
      have h₂ := hg r
      omega

end Families


theorem Completion.clean_nonempty {a c C : ℕ} {S : Finset ℕ} {Q : ℕ}
    (h : Completion a c C S) (hQodd : Odd Q) (hQgt : 1 < Q)
    (hQdvd : Q ∣ 2^a+1) (hclean : Clean S c Q) :
    (block S Q).Nonempty := by
  rcases (roots S Q).eq_empty_or_nonempty with hempty | ⟨q,hq⟩
  · have hprod := h.root_prod hQodd hQgt hQdvd hclean
    simp [hempty] at hprod
    omega
  · exact ⟨q,roots_subset Finset.inter_subset_right hq⟩

theorem abundance_ratio {S : Finset ℕ} (hS : ∀ q ∈ S, 0 < q) :
    abundance S = (∏ q ∈ S, ((q:ℚ)+1)) / ∏ q ∈ S, (q:ℚ) := by
  unfold abundance
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (hS q hq).ne'
  field_simp

theorem one_lt_abundance {S : Finset ℕ} (hS : ∀ q ∈ S, 0 < q) (hne : S.Nonempty) :
    1 < abundance S := by
  have hfac : ∀ q ∈ S, (1 : ℚ) < 1 + 1/(q:ℚ) := by
    intro q hq
    have hq0 : (0:ℚ) < (q:ℚ) := by exact_mod_cast hS q hq
    have hp : 0 < 1/(q:ℚ) := by positivity
    linarith
  obtain ⟨q,hq⟩ := hne
  have h := Finset.prod_le_prod_of_subset_of_one_le (f := fun p : ℕ => 1 + 1/(p:ℚ))
    (Finset.singleton_subset_iff.mpr hq) (by intro p _; positivity)
    (fun p hp _ => (hfac p hp).le)
  simp only [Finset.prod_singleton] at h
  exact (hfac q hq).trans_le h

theorem Completion.clean_abundance {a c C : ℕ} {S : Finset ℕ} {Q : ℕ}
    (h : Completion a c C S) (hQodd : Odd Q) (hQgt : 1 < Q)
    (hQdvd : Q ∣ 2^a+1) (hclean : Clean S c Q) :
    ∃ W : ℕ, abundance (block S Q) = (2^W : ℚ)/(Q:ℚ) := by
  obtain ⟨W,hw⟩ := h.clean_balance hQodd hQgt hQdvd hclean
  have hs : ∀ q ∈ block S Q, 0 < q := fun q hq =>
    (h.primes q (block_subset S Q hq)).1.pos
  have hprod : (∏ q ∈ block S Q, (q:ℚ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro q hq
    exact_mod_cast (hs q hq).ne'
  have hQ0 : (Q:ℚ) ≠ 0 := by
    exact_mod_cast (show Q ≠ 0 by omega)
  refine ⟨W,?_⟩
  rw [abundance_ratio hs]
  apply (div_eq_div_iff hprod hQ0).mpr
  have hcast := congrArg (Nat.cast : ℕ → ℚ) hw
  push_cast at hcast
  rw [mul_comm (∏ q ∈ block S Q, ((q:ℚ)+1))]
  exact hcast

theorem Completion.abundance_lt_two {a c C : ℕ} {S T : Finset ℕ}
    (h : Completion a c C S) (hT : T ⊆ S) : abundance T < 2 := by
  let A : ℚ := 2^a
  let N : ℚ := ∏ q ∈ S, (q:ℚ)
  let J : ℚ := ∏ q ∈ S, ((q:ℚ)+1)
  have hA : 0 < A := pow_pos (by decide) _
  have hc : 0 < (c:ℚ) := by exact_mod_cast h.c_pos
  have hCC : (c:ℚ) ≤ (C:ℚ) := by exact_mod_cast h.core_le
  have hC : 0 < (C:ℚ) := hc.trans_le hCC
  have hN : 0 < N := Finset.prod_pos fun q hq => by exact_mod_cast (h.primes q hq).1.pos
  have hAC : 0 < (A+1)*(C:ℚ) := by positivity
  have hcast := congrArg (Nat.cast : ℕ → ℚ) h.balance
  push_cast at hcast
  rw [pow_succ] at hcast
  have hcast' : (A+1)*(C:ℚ)*J = (A*2)*(c:ℚ)*N := hcast
  have hsmall : A*(c:ℚ) < (A+1)*(C:ℚ) := by
    calc
      _ < (A+1)*(c:ℚ) := mul_lt_mul_of_pos_right (by linarith) hc
      _ ≤ _ := mul_le_mul_of_nonneg_left hCC (by positivity)
  have hbig : abundance S < 2 := by
    rw [abundance_ratio (fun q hq => (h.primes q hq).1.pos)]
    change J/N < 2
    rw [div_lt_iff₀ hN]
    apply (mul_lt_mul_iff_of_pos_left hAC).mp
    rw [hcast']
    have h₂ : (A*2)*(c:ℚ) < (A+1)*(C:ℚ)*2 := by nlinarith only [hsmall]
    simpa only [mul_assoc] using mul_lt_mul_of_pos_right h₂ hN
  have hfac : ∀ q ∈ S, (1:ℚ) ≤ 1 + 1/(q:ℚ) := by
    intro q hq
    have hq0 : 0 < (q:ℚ) := by exact_mod_cast (h.primes q hq).1.pos
    have hd : 0 ≤ 1/(q:ℚ) := by positivity
    linarith
  exact (Finset.prod_le_prod_of_subset_of_one_le hT (fun q hq => by linarith [hfac q (hT hq)])
    (fun q hq _ => hfac q hq)).trans_lt hbig

theorem Completion.blocks_abundance_lt_two {ι : Type*} [DecidableEq ι]
    {a c C : ℕ} {S : Finset ℕ} (h : Completion a c C S) (I : Finset ι) (Q : ι → ℕ)
    (hdiv : (∏ i ∈ I,Q i) ∣ 2^a+1) :
    (∏ i ∈ I, abundance (block S (Q i))) < 2 := by
  unfold abundance
  rw [← Finset.prod_biUnion (h.blocks_pairwise I Q hdiv)]
  exact h.abundance_lt_two (block_union_subset S I Q)

end E1052CoreForest
namespace E1052FixedCore

open scoped BigOperators

def coreNumerator (c : ℕ) : ℕ :=
  ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)

theorem coreNumerator_ge {c : ℕ} (hc : c ≠ 0) : c ≤ coreNumerator c := by
  calc
    c = ∏ p ∈ c.primeFactors, p ^ c.factorization p :=
      Nat.prod_primeFactors_pow_factorization hc
    _ ≤ coreNumerator c := by
      apply Finset.prod_le_prod'
      intro p hp
      omega

theorem completion_of_factorized {a c : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (2 ^ a + 1) * coreNumerator c * (∏ p ∈ S, (1+p)) =
      (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    E1052CoreForest.Completion a c (coreNumerator c) S := by
  refine ⟨hc.pos, hc, coreNumerator_ge hc.pos.ne', ?_, ?_⟩
  · intro p hp
    refine ⟨(hS p hp).1, ?_, ?_⟩
    · intro he
      apply (hS p hp).2
      rw [he]
      exact dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c
    · intro hd
      exact (hS p hp).2 (dvd_mul_of_dvd_right hd _)
  · simpa only [Nat.add_comm 1, pow_succ, Nat.mul_assoc, Nat.mul_comm 2] using hbal

theorem odd_exponent_decomposition {a : ℕ} (ha : a ≠ 0) :
    Odd (ordCompl[2] a) ∧ a = 2 ^ a.factorization 2 * ordCompl[2] a := by
  refine ⟨Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two ha), ?_⟩
  exact (Nat.ordProj_mul_ordCompl_eq_self a 2).symm

end E1052FixedCore

end OddPartTransfer

open OddPartTransfer.E1052CoreForest OddPartTransfer.E1052FixedCore
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R2_H2_R3_H4_R1.H1 := by
  classical
  intro c a S I hc ha hS bal sub dvd
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3.sigma_power_two_times ha hc] at bal
  have ctx := completion_of_factorized ha hc hS bal
  have divI : (∏ r ∈ I, id r) ∣ 2^a+1 := by
    refine dvd_trans (Finset.prod_dvd_prod_of_subset I (2^a+1).primeFactors id ?_)
      (Nat.prod_primeFactors_dvd _)
    intro r hr
    exact Nat.mem_primeFactors.mpr ⟨(hS r (sub hr)).1, dvd r hr, by positivity⟩
  let J := I.filter fun r => Clean S c r
  have js : J ⊆ I := Finset.filter_subset _ _
  have bound : I.card ≤ J.card + ∑ p ∈ c.primeFactors, c.factorization p := by
    have exc := ctx.charged_card_le I id (fun i hi => (hS i (sub hi)).1.one_lt) divI
    rw [← Finset.card_filter_add_card_filter_not (s := I) (p := fun i => Clean S c i)]
    exact Nat.add_le_add_left exc _
  have ne (r) (hr : r ∈ J) : (block S r).Nonempty := by
    have h := ctx.primes r (sub (js hr))
    exact ctx.clean_nonempty (h.1.odd_of_ne_two h.2.1) h.1.one_lt (dvd r (js hr))
      (Finset.mem_filter.mp hr).2
  let q (r : ℕ) := if hr : r ∈ J then (block S r).min' (ne r hr) else 0
  have qmem (r) (hr : r ∈ J) : q r ∈ block S r := by
    simp only [q, dif_pos hr]
    exact Finset.min'_mem _ _
  have inj : Set.InjOn q (J : Set ℕ) := by
    intro r hr t ht eq
    by_contra n
    have hd := ctx.blocks_disjoint I id divI (js hr) (js ht) n
    exact Finset.disjoint_left.mp hd (qmem r hr) (eq.symm ▸ qmem t ht)
  refine ⟨J,js,bound,q,inj,?_⟩
  intro r hr
  have cl := (Finset.mem_filter.mp hr).2
  have h := ctx.primes r (sub (js hr))
  have mem := qmem r hr
  have least (t) (ht : t ∈ block S r) : q r ≤ t := by
    simp only [q, dif_pos hr]
    exact Finset.min'_le _ t ht
  have primes (t) (ht : t ∈ block S r) : t.Prime ∧ t ≠ 2 :=
    ⟨(ctx.primes t (block_subset S r ht)).1,(ctx.primes t (block_subset S r ht)).2.1⟩
  have leaf : ∀ t ∈ block S r, ¬ t ∣ q r + 1 := by
    intro t ht dv
    have he := Nat.odd_iff.mp ((primes _ mem).1.odd_of_ne_two (primes _ mem).2)
    obtain ⟨z,hz⟩ := dv
    have h0 : z ≠ 0 := by rintro rfl; simp at hz
    have h1 : z ≠ 1 := by
      intro one
      rw [one,mul_one] at hz
      have := Nat.odd_iff.mp ((primes t ht).1.odd_of_ne_two (primes t ht).2)
      omega
    have l := Nat.mul_le_mul_left t (by omega : 2 ≤ z)
    have htwo := (primes t ht).1.two_le
    have := least t ht
    omega
  obtain ⟨m,hm⟩ := ctx.leaf_mersenne cl mem leaf
  obtain ⟨W,e⟩ := ctx.clean_abundance (h.1.odd_of_ne_two h.2.1) h.1.one_lt
    (dvd r (js hr)) cl
  have lt := one_lt_abundance (fun t ht => (primes t ht).1.pos) (ne r hr)
  have ub := ctx.abundance_lt_two (block_subset S r)
  have rp : (0:ℚ) < r := by exact_mod_cast h.1.pos
  rw [e, lt_div_iff₀ rp,one_mul] at lt
  rw [e, div_lt_iff₀ rp] at ub
  refine ⟨block_subset S r mem, block S r,m,W,mem,least,hm,primes,?_,?_,
    by exact_mod_cast lt, by exact_mod_cast ub, e⟩
  · intro t ht v hv h2 hd
    exact ctx.clean_shift_closed cl ht hv h2 hd
  · intro v hv t ht z hz dv dz
    exact ctx.parent_unique ⟨block_subset S r ht,block_subset S r hv,dv⟩
      ⟨block_subset S r hz,block_subset S r hv,dz⟩
