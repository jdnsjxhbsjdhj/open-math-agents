import FormalConjectures.ErdosProblems.«1055»

/-! Erdős 1055. A collective lifting criterion using antichains of prime divisors. -/
-- Credit: @Ethant35

namespace OMA.R_Erdos1055_erdos_1055_R2

open Erdos1055

/-- A finite divisor-counting problem for the base class. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ k : ℕ, B < ((6 ^ k : ℕ).divisors.filter fun d => (d - 1).Prime).card

/-- Direct an edge from a prime to each factor above three of its successor.
Every infinite antichain should admit ONE prime whose successor is supported on
2, 3, the antichain, and its descendants, and uses at least one antichain member.
Several different members may occur together. No specified prime has to lift. -/
def H2 : Prop :=
  ∀ A : Set ℕ, A.Infinite → (∀ a ∈ A, Nat.Prime a ∧ 3 < a) →
    (∀ a ∈ A, ∀ b ∈ A,
      ¬ Relation.TransGen (fun p q : ℕ => q ∈ (p + 1).primeFactors ∧ 3 < q) a b) →
    ∃ p : ℕ, p.Prime ∧ (∃ q ∈ (p + 1).primeFactors, q ∈ A) ∧
      ∀ q ∈ (p + 1).primeFactors, 3 < q →
        q ∈ A ∨ ∃ a ∈ A,
          Relation.TransGen (fun x y : ℕ => y ∈ (x + 1).primeFactors ∧ 3 < y) a q

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/Erdos1055.erdos_1055.R1.H2.R1.H3.lean#L5-L25 (via LTS Wiki)
lemma class_rules :
    (∀ x : ℕ, IsOfClass 1 x ↔ (x + 1).primeFactors ⊆ {2, 3}) ∧
    (∀ (n : ℕ+) (x : ℕ), IsOfClass (n + 1) x ↔
      (∀ m : ℕ+, m ≤ n → ¬ IsOfClass m x) ∧
      (∀ t ∈ (x + 1).primeFactors, ∃ m : ℕ+, m ≤ n ∧ IsOfClass m t) ∧
      (∃ t ∈ (x + 1).primeFactors, ∀ m : ℕ+, m ≤ n → IsOfClass m t → m = n)) := by
  constructor
  · intro x
    unfold IsOfClass PNat.caseStrongInductionOn
    rw [PNat.strongInductionOn]
    rfl
  · rintro ⟨_ | k, hk⟩ x
    · exact (Nat.lt_irrefl 0 hk).elim
    unfold IsOfClass PNat.caseStrongInductionOn
    rw [PNat.strongInductionOn]
    constructor
    · rintro ⟨a, b, c⟩
      refine ⟨a, ?_, c⟩
      intro t ht
      obtain ⟨m, hm, h⟩ := b t ht
      exact ⟨m, hm, h⟩
    · rintro ⟨a, b, c⟩
      refine ⟨a, ?_, c⟩
      intro t ht
      obtain ⟨m, hm, h⟩ := b t ht
      exact ⟨m, hm, h⟩

lemma no_lower {p : ℕ} {n m : ℕ+} (h : IsOfClass n p) (hm : m < n) :
    ¬ IsOfClass m p := by
  induction n using PNat.recOn with
  | one => exact (not_lt_of_ge (one_le : (1 : ℕ+) ≤ m) hm).elim
  | succ n _ => exact ((class_rules.2 n p).mp h).1 m (PNat.lt_add_one_iff.mp hm)

lemma factor_lower {p q : ℕ} {n : ℕ+} (h : IsOfClass n p)
    (hq : q ∈ (p + 1).primeFactors) (hq3 : 3 < q) :
    ∃ m : ℕ+, m < n ∧ IsOfClass m q := by
  induction n using PNat.recOn with
  | one =>
    have hmem := (class_rules.1 p).mp h hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  | succ n _ =>
    obtain ⟨m, hm, hmq⟩ := ((class_rules.2 n p).mp h).2.1 q hq
    exact ⟨m, PNat.lt_add_one_iff.mpr hm, hmq⟩

lemma path_lower {p q : ℕ} {n : ℕ+} (hp : IsOfClass n p)
    (path : Relation.TransGen (fun x y : ℕ => y ∈ (x + 1).primeFactors ∧ 3 < y) p q) :
    ∃ m : ℕ+, m < n ∧ IsOfClass m q := by
  induction path with
  | single h => exact factor_lower hp h.1 h.2
  | tail _ h ih =>
    obtain ⟨m, hmn, hm⟩ := ih
    obtain ⟨k, hkm, hk⟩ := factor_lower hm h.1 h.2
    exact ⟨k, hkm.trans hmn, hk⟩

lemma exact_lift {p t : ℕ} {n : ℕ+} (ht : t ∈ (p + 1).primeFactors)
    (ht3 : 3 < t) (ct : IsOfClass n t)
    (hs : ∀ q ∈ (p + 1).primeFactors, 3 < q → ∃ m : ℕ+, m ≤ n ∧ IsOfClass m q) :
    IsOfClass (n + 1) p := by
  apply (class_rules.2 n p).mpr
  refine ⟨?_, ?_, t, ht, ?_⟩
  · intro m hmn hm
    obtain ⟨k, hkm, hk⟩ := factor_lower hm ht ht3
    exact no_lower ct (lt_of_lt_of_le hkm hmn) hk
  · intro q hq
    by_cases hq3 : 3 < q
    · exact hs q hq hq3
    have h2 := (Nat.prime_of_mem_primeFactors hq).two_le
    refine ⟨1, one_le, (class_rules.1 q).mpr ?_⟩
    intro r hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hr2 := hrp.two_le
    have hrle := Nat.le_of_dvd (Nat.succ_pos q) (Nat.dvd_of_mem_primeFactors hr)
    have hr4 : r ≠ 4 := by
      rintro rfl
      exact (by norm_num : ¬ Nat.Prime 4) hrp
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · intro m hmn hm
    exact hmn.eq_or_lt.resolve_right fun h => no_lower ct h hm

lemma base_infinite (h : H1) : {p : ℕ | p.Prime ∧ IsOfClass 1 p}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨k, hk⟩ := h (B + 2)
  by_contra! hsmall
  have hsub : ((6 ^ k : ℕ).divisors.filter fun d => (d - 1).Prime) ⊆
      Finset.range (B + 2) := by
    intro d hd
    obtain ⟨hd, hp⟩ := Finset.mem_filter.mp hd
    have hd2 := hp.two_le
    have hc : IsOfClass 1 (d - 1) := by
      apply (class_rules.1 _).mpr
      rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]
      intro t ht
      have htp := Nat.prime_of_mem_primeFactors ht
      have hd6 := dvd_trans (Nat.dvd_of_mem_primeFactors ht) (Nat.mem_divisors.mp hd).1
      have ht6 : t ∣ 2 * 3 := htp.dvd_of_dvd_pow hd6
      have ht2 := htp.two_le
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases htp.dvd_mul.mp ht6 with h2 | h3
      · have := Nat.le_of_dvd (by decide : 0 < 2) h2
        omega
      · have := Nat.le_of_dvd (by decide : 0 < 3) h3
        omega
    have hle : d - 1 ≤ B := hsmall (d - 1) ⟨hp, hc⟩
    exact Finset.mem_range.mpr (by omega)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_range] at hle
  exact hk.not_ge hle

theorem main : H1 → H2 → type_of% @Erdos1055.erdos_1055 := by
  intro hbase hlift n
  induction n using PNat.recOn with
  | one => exact base_infinite hbase
  | succ n ih =>
    apply Set.infinite_iff_exists_gt.mpr
    intro B
    let A := {a : ℕ | a.Prime ∧ IsOfClass n a ∧ B + 3 < a}
    have hA : A.Infinite := by
      apply Set.infinite_iff_exists_gt.mpr
      intro k
      obtain ⟨a, ⟨hp, hc⟩, ha⟩ := ih.exists_gt (max k (B + 3))
      exact ⟨a, ⟨hp, hc, (le_max_right _ _).trans_lt ha⟩, (le_max_left _ _).trans_lt ha⟩
    obtain ⟨p, hp, ⟨t, ht, hat⟩, hs⟩ := hlift A hA
      (by
        rintro a ⟨ha, _, h⟩
        exact ⟨ha, by omega⟩)
      (by
        rintro a ⟨_, ca, _⟩ b ⟨_, cb, _⟩ path
        obtain ⟨m, hmn, cm⟩ := path_lower ca path
        exact no_lower cb hmn cm)
    obtain ⟨_, ct, htB⟩ := hat
    have htp := Nat.le_of_dvd (Nat.succ_pos p) (Nat.dvd_of_mem_primeFactors ht)
    refine ⟨p, ⟨hp, exact_lift ht (by omega) ct ?_⟩, by omega⟩
    intro q hq hq3
    rcases hs q hq hq3 with h | ⟨a, ha, path⟩
    · exact ⟨n, le_rfl, h.2.1⟩
    · obtain ⟨m, hmn, cm⟩ := path_lower ha.2.1 path
      exact ⟨m, hmn.le, cm⟩

end OMA.R_Erdos1055_erdos_1055_R2
