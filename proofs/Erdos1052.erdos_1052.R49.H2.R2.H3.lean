import OMAReductions.R_Erdos1052_erdos_1052_R49_H2_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R49.H2.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R49.H2.R2
-- Credit: @mattdax
-- H3 := ∃ k : ℕ, ∀ n z : ℕ, Erdos1052.IsUnitaryPerfect n →     (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →     1269 ≤ z → n.primeFactors.card ≤ k

/-!
# No large repeated odd prime

Write a for the exponent of two in n and t for the exponent of two in a.
The sibling reduction's classification leaves two possibilities for (z,t).
The two checked exclusions rule out both. This gives the uniform bound zero.

The three statements below come from M. Hargrave's R49.H2.R1 reduction.
Their proofs are adapted from the corresponding accepted sibling files.
Links indicate the original declarations. The proof here combines those
results in the separate prime-count reduction.

-- Source: M. Hargrave, Unitary perfect numbers with nearly squarefree odd part (2026),
-- Zenodo concept DOI 10.5281/zenodo.24709184, Section 5 (Theorem 5.7 and its proof).
-/

namespace Erdos1052LargeRepeated
open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/reductions/Erdos1052.erdos_1052.R49.H2.R1.lean#L29-L33 (via LTS Wiki)
def H1 : Prop :=
  ∀ n z : ℕ, Erdos1052.IsUnitaryPerfect n → (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    1269 ≤ z →
    (z = 65537 ∧ padicValNat 2 (padicValNat 2 n) = 4) ∨
      (z = 167772161 ∧ padicValNat 2 (padicValNat 2 n) = 23)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/reductions/Erdos1052.erdos_1052.R49.H2.R1.lean#L37-L39 (via LTS Wiki)
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 65537) →
    padicValNat 2 (padicValNat 2 n) = 4 → False

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/reductions/Erdos1052.erdos_1052.R49.H2.R1.lean#L43-L45 (via LTS Wiki)
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 167772161) →
    padicValNat 2 (padicValNat 2 n) = 23 → False

-- Fermat-step classification, including the common unitary divisor formula and path bounds.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H1.lean#L4-L5308
section
namespace FermatStep.ThmA
open Finset
def Closed (Q: Finset ℕ): Prop :=
  (∀ p ∈ Q, p.Prime ∧ p ≠ 2) ∧ ∃ B:ℕ, (∏ p ∈ Q, (p+1)) ∣ 2 ^ B * ∏ p ∈ Q, p
def rho (Q: Finset ℕ): ℚ := ∏ p ∈ Q, (1+1/(p:ℚ))
def TheoremA: Prop :=
  ∀ Q: Finset ℕ, Closed Q →
    rho Q ≠ 2 ∧
    (rho Q < 2 → 2 - rho Q > 1/17645000000) ∧
    (rho Q > 2 → rho Q - 2 ≥
      3279440713572311808638054941250/10889035739830310474041831533497555295967)
end FermatStep.ThmA
end
section
namespace FermatStep.ThmA
inductive Cert where
  | U: Cert
  | T: Cert
  | A (L': Nat) (ws: List Nat) (t: Cert): Cert
  | K (S: List Nat) (b: Nat) (t1 t2: Cert): Cert
def lprod: List Nat → Nat
  | [] => 1
  | a :: l => a * lprod l
def subl: List Nat → List (List Nat)
  | [] => [[]]
  | a :: l => subl l ++ (subl l).map (fun s => a :: s)
def NN: Nat := 17645000000
def UN: Nat := 3279440713572311808638054941250
def UD: Nat := 10889035739830310474041831533497555295967
def TnOf (rts: List Nat) (L: Nat): Nat := lprod (rts.map (fun r => max L (2 * r - 1)+1))
def TdOf (rts: List Nat) (L: Nat): Nat := lprod (rts.map (fun r => max L (2 * r - 1) - 1))
def tailOk (rts: List Nat) (n d L: Nat): Bool :=
  decide (4 ≤ L) &&
  decide (n*(2^(Nat.log2 L+1) * TnOf rts L) * NN
      < (2 * NN - 1) * d*((2^(Nat.log2 L+1) - 4) * TdOf rts L))
def candTest (y L L': Nat) (ws: List Nat): Bool :=
  !(decide (L ≤ y) && decide (y < L')) ||
    ws.any fun f => decide (1 < f) && decide (f < y) && (y % f == 0)
def candLoop (D L L': Nat) (ws: List Nat): Nat → Bool
  | 0 => candTest (2^0 * D - 1) L L' ws
  | b+1 => decide (2^(b+1) * D ≤ L) ||
      (candTest (2^(b+1) * D - 1) L L' ws && candLoop D L L' ws b)
def candOk (rts: List Nat) (L L': Nat) (ws: List Nat): Bool :=
  (subl rts).all fun S => candLoop (lprod S) L L' ws (Nat.log2 (L' / lprod S)+1)
def check: Cert → List Nat → Nat → Nat → Nat → Bool
  | .U, _, n, d, _ => decide (2 * d < n) && decide (UN * d ≤ (n - 2 * d) * UD)
  | .T, rts, n, d, L => tailOk rts n d L
  | .A L' ws t, rts, n, d, L => decide (L ≤ L') && candOk rts L L' ws && check t rts n d L'
  | .K S b t1 t2, rts, n, d, L =>
      (2 ^ b * lprod S == L+1) && S.all (fun s => rts.contains s) &&
      check t1 (rts.filter (fun r => !S.contains r) ++ [L]) (n*(L+1)) (d * L) (L+1) &&
      check t2 rts n d (L+1)
end FermatStep.ThmA
end
section
namespace FermatStep.ThmA
open Finset
def Good (Q: Finset ℕ): Prop :=
  rho Q ≠ 2 ∧ (rho Q < 2 → 2 - rho Q > 1/17645000000) ∧
  (rho Q > 2 → rho Q - 2 ≥
    3279440713572311808638054941250/10889035739830310474041831533497555295967)
theorem not_sq_dvd_prod_primes {q:ℕ} (hq: q.Prime) (Q: Finset ℕ) (hQ: ∀ p ∈ Q, p.Prime) :
    ¬ q^2 ∣ ∏ p ∈ Q, p := by
  induction Q using Finset.induction_on with
  | empty =>
    intro h
    rw [prod_empty, Nat.dvd_one] at h
    have h4: 2^2 ≤ q^2 := Nat.pow_le_pow_left hq.two_le 2
    omega
  | insert a s ha ih =>
    rw [prod_insert ha]
    intro h
    have hs: ∀ p ∈ s, p.Prime := fun p hp => hQ p (mem_insert_of_mem hp)
    have hap: a.Prime := hQ a (mem_insert_self a s)
    by_cases hqa: q ∣ a
    · have hqa': q = a := (Nat.prime_dvd_prime_iff_eq hq hap).1 hqa
      subst hqa'
      rw [pow_two] at h
      have h2: q ∣ ∏ p ∈ s, p := Nat.dvd_of_mul_dvd_mul_left hq.pos h
      obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h2
      have h3: q = r := (Nat.prime_dvd_prime_iff_eq hq (hs r hr)).1 hqr
      exact ha (h3 ▸ hr)
    · have hc: Nat.Coprime (q^2) a :=
        Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hq).2 hqa)
      exact ih hs (hc.dvd_of_dvd_mul_left h)
variable {Q: Finset ℕ}
theorem Closed.prime (h: Closed Q) {p:ℕ} (hp: p ∈ Q): p.Prime := (h.1 p hp).1
theorem Closed.ne_two (h: Closed Q) {p:ℕ} (hp: p ∈ Q): p ≠ 2 := (h.1 p hp).2
theorem Closed.odd (h: Closed Q) {p:ℕ} (hp: p ∈ Q): Odd p :=
  (h.prime hp).odd_of_ne_two (h.ne_two hp)
theorem Closed.not_sq_dvd (h: Closed Q) {q:ℕ} (hq: q.Prime) (hq2: q ≠ 2) :
    ¬ q^2 ∣ ∏ p ∈ Q, (p+1) := by
  obtain ⟨hpr, B, hB⟩ := h
  intro hd
  have h2: q^2 ∣ 2 ^ B * ∏ p ∈ Q, p := hd.trans hB
  have hc: Nat.Coprime (q^2) (2 ^ B) :=
    Nat.Coprime.pow 2 B ((Nat.coprime_primes hq Nat.prime_two).2 hq2)
  exact not_sq_dvd_prod_primes hq Q (fun p hp => (hpr p hp).1) (hc.dvd_of_dvd_mul_left h2)
theorem Closed.mem (h: Closed Q) {p q:ℕ} (hp: p ∈ Q) (hq: q.Prime) (hq2: q ≠ 2)
    (hd: q ∣ p+1): q ∈ Q := by
  obtain ⟨hpr, B, hB⟩ := h
  have h1: q ∣ ∏ p ∈ Q, (p+1) := hd.trans (dvd_prod_of_mem _ hp)
  have h2: q ∣ 2 ^ B * ∏ p ∈ Q, p := h1.trans hB
  rcases (Nat.Prime.dvd_mul hq).1 h2 with h3 | h3
  · have h4 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h3)
    exact absurd h4 hq2
  · obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h3
    have h4: q = r := (Nat.prime_dvd_prime_iff_eq hq (hpr r hr).1).1 hqr
    exact h4 ▸ hr
theorem Closed.parent_unique (h: Closed Q) {q p p':ℕ} (hq: q.Prime) (hq2: q ≠ 2)
    (hp: p ∈ Q) (hp': p' ∈ Q) (hd: q ∣ p+1) (hd': q ∣ p'+1): p = p' := by
  by_contra hne
  apply h.not_sq_dvd hq hq2
  have hsub: ({p, p'}: Finset ℕ) ⊆ Q := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  have h1: ∏ y ∈ ({p, p'}: Finset ℕ), (y+1) ∣ ∏ y ∈ Q, (y+1) :=
    prod_dvd_prod_of_subset _ _ _ hsub
  rw [prod_pair hne] at h1
  have h2: q^2 ∣ (p+1)*(p'+1) := by rw [pow_two]; exact mul_dvd_mul hd hd'
  exact h2.trans h1
theorem Closed.not_sq_dvd_succ (h: Closed Q) {q p:ℕ} (hq: q.Prime) (hq2: q ≠ 2)
    (hp: p ∈ Q): ¬ q^2 ∣ p+1 :=
  fun hd => h.not_sq_dvd hq hq2 (hd.trans (dvd_prod_of_mem _ hp))
def below (Q: Finset ℕ) (L:ℕ): Finset ℕ := Q.filter (· < L)
def roots (Q: Finset ℕ) (L:ℕ): Finset ℕ :=
  (below Q L).filter (fun r => ∀ p ∈ below Q L, ¬ r ∣ p+1)
def kids (Q: Finset ℕ) (x:ℕ): Finset ℕ := Q.filter (· ∣ x+1)
theorem mem_below {L y:ℕ}: y ∈ below Q L ↔ y ∈ Q ∧ y < L := by
  simp [below]
theorem mem_roots {L r:ℕ} :
    r ∈ roots Q L ↔ (r ∈ Q ∧ r < L) ∧ ∀ p, p ∈ Q → p < L → ¬ r ∣ p+1 := by
  unfold roots
  rw [mem_filter, mem_below]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun p hp hpL => h2 p (mem_below.2 ⟨hp, hpL⟩)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun p hp => h2 p (mem_below.1 hp).1 (mem_below.1 hp).2⟩
theorem mem_kids {x q:ℕ}: q ∈ kids Q x ↔ q ∈ Q ∧ q ∣ x+1 := by
  simp [kids]
section step
variable {L x:ℕ} (h: Closed Q) (hx: x ∈ Q) (hLx: L ≤ x) (hmin: ∀ y ∈ Q, L ≤ y → x ≤ y)
include h hx hLx hmin
theorem kids_lt {q:ℕ} (hq: q ∈ kids Q x): q < L := by
  rw [mem_kids] at hq
  by_contra hcon
  have h1: x ≤ q := hmin q hq.1 (not_lt.1 hcon)
  have h2: q ≤ x+1 := Nat.le_of_dvd (Nat.succ_pos x) hq.2
  obtain ⟨a, ha⟩ := h.odd hx
  obtain ⟨b, hb⟩ := h.odd hq.1
  have hxq: q = x := by omega
  subst hxq
  have h3: q ∣ 1 := (Nat.dvd_add_right (dvd_refl q)).1 hq.2
  have h4 := (h.prime hx).two_le
  have h5 := Nat.le_of_dvd one_pos h3
  omega
theorem kids_sub_roots {q:ℕ} (hq: q ∈ kids Q x): q ∈ roots Q L := by
  have hlt := kids_lt h hx hLx hmin hq
  rw [mem_kids] at hq
  rw [mem_roots]
  refine ⟨⟨hq.1, hlt⟩, fun p hp hpL hd => ?_⟩
  have h1 := h.parent_unique (h.prime hq.1) (h.ne_two hq.1) hp hx hd hq.2
  omega
theorem below_succ: below Q (x+1) = insert x (below Q L) := by
  let _ := h
  ext y
  simp only [mem_below, mem_insert]
  constructor
  · rintro ⟨hy, hyx⟩
    by_cases hyL: y < L
    · exact Or.inr ⟨hy, hyL⟩
    · left
      have h1 := hmin y hy (not_lt.1 hyL)
      omega
  · rintro (hyx | ⟨hy, hyL⟩)
    · rw [hyx]; exact ⟨hx, Nat.lt_succ_self _⟩
    · exact ⟨hy, by omega⟩
theorem roots_succ: roots Q (x+1) = insert x (roots Q L \ kids Q x) := by
  ext r
  simp only [mem_roots, mem_insert, mem_sdiff, mem_kids]
  constructor
  · rintro ⟨⟨hr, hrx⟩, hroot⟩
    by_cases hrL: r < L
    · right
      refine ⟨⟨⟨hr, hrL⟩, fun p hp hpL => hroot p hp (by omega)⟩, ?_⟩
      rintro ⟨_, hd⟩
      exact hroot x hx (Nat.lt_succ_self x) hd
    · left
      have h1 := hmin r hr (not_lt.1 hrL)
      omega
  · rintro (hrx | ⟨⟨⟨hr, hrL⟩, hroot⟩, hnk⟩)
    · rw [hrx]
      refine ⟨⟨hx, Nat.lt_succ_self _⟩, fun p hp hpx hd => ?_⟩
      have h1: x ≤ p+1 := Nat.le_of_dvd (Nat.succ_pos p) hd
      obtain ⟨a, ha⟩ := h.odd hx
      obtain ⟨b, hb⟩ := h.odd hp
      have hpx': p = x := by omega
      rw [hpx'] at hd
      have h3: x ∣ 1 := (Nat.dvd_add_right (dvd_refl x)).1 hd
      have h4 := (h.prime hx).two_le
      have h5 := Nat.le_of_dvd one_pos h3
      omega
    · refine ⟨⟨hr, by omega⟩, fun p hp hpx hd => ?_⟩
      by_cases hpL: p < L
      · exact hroot p hp hpL hd
      · have h1 := hmin p hp (not_lt.1 hpL)
        have hpx': p = x := by omega
        rw [hpx'] at hd
        exact hnk ⟨hr, hd⟩
end step
theorem succ_eq (h: Closed Q) {x:ℕ} (hx: x ∈ Q) :
    ∃ b, x+1 = 2 ^ b * ∏ q ∈ kids Q x, q := by
  obtain ⟨b, m, hm, hxm0⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero x)
  have hxm: x+1 = 2 ^ b * m := hxm0
  refine ⟨b, ?_⟩
  have hm0: m ≠ 0 := by
    rintro rfl
    simp at hm
  have hodd: ¬ 2 ∣ m := by
    rw [← even_iff_two_dvd]
    exact Nat.not_even_iff_odd.2 hm
  have hsq: Squarefree m := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have hq2: q ≠ 2 := by
      rintro rfl
      exact hodd ((dvd_mul_right 2 2).trans hqq)
    apply h.not_sq_dvd_succ hq hq2 hx
    rw [pow_two, hxm]
    exact hqq.trans (dvd_mul_left _ _)
  have hk: m.primeFactors = kids Q x := by
    ext q
    rw [Nat.mem_primeFactors, mem_kids]
    constructor
    · rintro ⟨hq, hqm, _⟩
      have hq2: q ≠ 2 := by
        rintro rfl
        exact hodd hqm
      have hd: q ∣ x+1 := by
        rw [hxm]
        exact hqm.trans (dvd_mul_left _ _)
      exact ⟨h.mem hx hq hq2 hd, hd⟩
    · rintro ⟨hqQ, hd⟩
      have hq := h.prime hqQ
      refine ⟨hq, ?_, hm0⟩
      have hd': q ∣ 2 ^ b * m := by
        rw [← hxm]
        exact hd
      rcases (Nat.Prime.dvd_mul hq).1 hd' with h3 | h3
      · have h4 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h3)
        exact absurd h4 (h.ne_two hqQ)
      · exact h3
  rw [← hk, Nat.prod_primeFactors_of_squarefree hsq]
  exact hxm
def hh (a:ℚ): ℚ := (a+1)/(a - 1)
def aa (L r:ℕ): ℕ := max L (2 * r - 1)
def g (L r:ℕ): ℚ := hh (aa L r)
def PP (L:ℕ): ℕ := 2^(Nat.log2 L+1)
def mf (P:ℚ): ℚ := P/(P - 4)
def mm (L:ℕ): ℚ := mf (PP L)
theorem hh_anti {a a':ℚ} (ha: 1 < a) (h: a ≤ a'): hh a' ≤ hh a := by
  unfold hh
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith
theorem one_le_hh {a:ℚ} (ha: 1 < a): 1 ≤ hh a := by
  unfold hh
  rw [le_div_iff₀ (by linarith)]
  linarith
theorem hh_step {x:ℚ} (hx: 1 < x): (1+1 / x) * hh (2 * x - 1) = hh x := by
  unfold hh
  have h1: x ≠ 0 := by linarith
  have h2: x - 1 ≠ 0 := by linarith
  have h3: 2 * x - 1 - 1 ≠ 0 := by linarith
  have e1: (2 * x - 1+1)/(2 * x - 1 - 1) = x/(x - 1) := by
    rw [div_eq_div_iff h3 h2]
    ring
  rw [e1, ← mul_div_assoc, div_left_inj' h2, add_mul, one_mul, one_div, inv_mul_cancel₀ h1]
theorem mf_anti {P P':ℚ} (hP: 4 < P) (h: P ≤ P'): mf P' ≤ mf P := by
  unfold mf
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith
theorem one_le_mf {P:ℚ} (hP: 4 < P): 1 ≤ mf P := by
  unfold mf
  rw [le_div_iff₀ (by linarith)]
  linarith
theorem mers_ineq {y:ℚ} (hy: 4 < y): (y/(y - 2)) * mf (2 * y) ≤ mf y := by
  unfold mf
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
  nlinarith
theorem aa_cast_gt {L:ℕ} (hL: 4 ≤ L) (r:ℕ): (1:ℚ) < (aa L r:ℚ) := by
  have h1: 4 ≤ aa L r := le_trans hL (le_max_left _ _)
  have h2: (4:ℚ) ≤ (aa L r:ℚ) := by exact_mod_cast h1
  linarith
theorem one_le_g {L:ℕ} (hL: 4 ≤ L) (r:ℕ): 1 ≤ g L r := one_le_hh (aa_cast_gt hL r)
theorem g_anti {L L':ℕ} (hL: 4 ≤ L) (hLL: L ≤ L') (r:ℕ): g L' r ≤ g L r := by
  unfold g
  apply hh_anti (aa_cast_gt hL r)
  have h1: aa L r ≤ aa L' r := max_le_max hLL le_rfl
  exact_mod_cast h1
theorem g_step_eq {x:ℕ} (hx: 2 ≤ x): (1+1/(x:ℚ)) * g (x+1) x = hh x := by
  have h1: aa (x+1) x = 2 * x - 1 := by
    unfold aa
    exact max_eq_right (by omega)
  have h2: ((2 * x - 1:ℕ):ℚ) = 2*(x:ℚ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ 2 * x by omega)]
    norm_num
  unfold g
  rw [h1, h2]
  apply hh_step
  have h3: (2:ℚ) ≤ (x:ℚ) := by exact_mod_cast hx
  linarith
theorem g_step {L x s:ℕ} (hL: 4 ≤ L) (hLx: L ≤ x) (hs: 2 * s - 1 ≤ x) :
    (1+1/(x:ℚ)) * g (x+1) x ≤ g L s := by
  rw [g_step_eq (show 2 ≤ x by omega)]
  unfold g
  apply hh_anti (aa_cast_gt hL s)
  have h1: aa L s ≤ x := max_le hLx hs
  exact_mod_cast h1
theorem PP_gt (L:ℕ): L < PP L := Nat.lt_log2_self
theorem PP_cast_gt {L:ℕ} (hL: 4 ≤ L): (4:ℚ) < (PP L:ℚ) := by
  have h1 := PP_gt L
  have h2: 4 < PP L := by omega
  exact_mod_cast h2
theorem PP_mono {L L':ℕ} (hL: L ≠ 0) (hLL: L ≤ L'): PP L ≤ PP L' := by
  unfold PP
  apply Nat.pow_le_pow_right (by norm_num)
  have h1: 2 ^ L.log2 ≤ L := Nat.log2_self_le hL
  have h2: L' < 2^(L'.log2+1) := Nat.lt_log2_self
  have h3: 2 ^ L.log2 < 2^(L'.log2+1) := by omega
  have h4 := (Nat.pow_lt_pow_iff_right (by norm_num: 1 < 2)).1 h3
  omega
theorem one_le_mm {L:ℕ} (hL: 4 ≤ L): 1 ≤ mm L := one_le_mf (PP_cast_gt hL)
theorem mm_anti {L L':ℕ} (hL: 4 ≤ L) (hLL: L ≤ L'): mm L' ≤ mm L := by
  unfold mm
  apply mf_anti (PP_cast_gt hL)
  have h1 := PP_mono (by omega: L ≠ 0) hLL
  exact_mod_cast h1
theorem mm_step {L x b:ℕ} (hL: 4 ≤ L) (hLx: L ≤ x) (hb: x+1 = 2 ^ b) :
    hh x * mm (x+1) ≤ mm L := by
  have h1: PP (x+1) = 2*2 ^ b := by
    unfold PP
    rw [hb, Nat.log2_two_pow, pow_succ]
    ring
  have h2: PP L ≤ 2 ^ b := by
    unfold PP
    apply Nat.pow_le_pow_right (by norm_num)
    have h3: 2 ^ L.log2 ≤ L := Nat.log2_self_le (by omega)
    have h4: 2 ^ L.log2 < 2 ^ b := by omega
    have h5 := (Nat.pow_lt_pow_iff_right (by norm_num: 1 < 2)).1 h4
    omega
  have hy: ((2 ^ b:ℕ):ℚ) = (x:ℚ)+1 := by
    rw [← hb]
    norm_num
  have hx4: (4:ℚ) ≤ (x:ℚ) := by exact_mod_cast (le_trans hL hLx)
  have hy4: (4:ℚ) < ((2 ^ b:ℕ):ℚ) := by rw [hy]; linarith
  have e1: hh x = ((2 ^ b:ℕ):ℚ)/(((2 ^ b:ℕ):ℚ) - 2) := by
    unfold hh
    rw [hy]
    congr 1
    ring
  have e2: mm (x+1) = mf (2*((2 ^ b:ℕ):ℚ)) := by
    unfold mm
    rw [h1, Nat.cast_mul, Nat.cast_ofNat]
  rw [e1, e2]
  refine le_trans (mers_ineq hy4) ?_
  show mf _ ≤ mf (PP L)
  apply mf_anti (PP_cast_gt hL)
  exact_mod_cast h2
theorem one_le_prod {ι: Type*} (s: Finset ι) (f: ι → ℚ) (h: ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  calc (1:ℚ) = ∏ _i ∈ s, (1:ℚ) := by simp
    _ ≤ ∏ i ∈ s, f i := prod_le_prod (fun _ _ => zero_le_one) h
theorem rho_nonneg (s: Finset ℕ): 0 ≤ rho s :=
  prod_nonneg (fun p _ => by positivity)
theorem rho_mono {s t: Finset ℕ} (h: s ⊆ t): rho s ≤ rho t := by
  have h1: 1 ≤ ∏ p ∈ t \ s, (1+1/(p:ℚ)) :=
    one_le_prod _ _ (fun p _ => by
      have: (0:ℚ) ≤ 1/(p:ℚ) := by positivity
      linarith)
  have h0 := rho_nonneg s
  have h2: (∏ p ∈ t \ s, (1+1/(p:ℚ))) * rho s = rho t := prod_sdiff h
  nlinarith [mul_nonneg (sub_nonneg.2 h1) h0]
theorem tail_base (_h: Closed Q) {L:ℕ} (hL: 4 ≤ L) (he: Q.filter (L ≤ ·) = ∅) :
    rho Q ≤ rho (below Q L)*(∏ r ∈ roots Q L, g L r) * mm L := by
  have hb: below Q L = Q := by
    ext y
    rw [mem_below]
    constructor
    · exact fun hy => hy.1
    · intro hy
      refine ⟨hy, ?_⟩
      by_contra hc
      have: y ∈ Q.filter (L ≤ ·) := mem_filter.2 ⟨hy, not_lt.1 hc⟩
      rw [he] at this
      simp at this
  rw [hb]
  have h1 := one_le_prod (roots Q L) (g L) (fun r _ => one_le_g hL r)
  have h2 := one_le_mm hL
  have h0 := rho_nonneg Q
  have h3: rho Q*1 ≤ rho Q * ∏ r ∈ roots Q L, g L r := mul_le_mul_of_nonneg_left h1 h0
  have h4: rho Q*(∏ r ∈ roots Q L, g L r)*1 ≤ rho Q*(∏ r ∈ roots Q L, g L r) * mm L :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg h0 (le_trans zero_le_one h1))
  linarith
theorem tail_key (h: Closed Q) {L x:ℕ} (hL: 4 ≤ L) (hx: x ∈ Q) (hLx: L ≤ x)
    (_hmin: ∀ y ∈ Q, L ≤ y → x ≤ y) :
    (1+1/(x:ℚ)) * g (x+1) x * mm (x+1) ≤ (∏ r ∈ kids Q x, g L r) * mm L := by
  have hm0: 0 ≤ mm (x+1) := le_trans zero_le_one (one_le_mm (by omega))
  by_cases he: kids Q x = ∅
  · rw [he, prod_empty, one_mul, g_step_eq (show 2 ≤ x by omega)]
    obtain ⟨b, hb⟩ := succ_eq h hx
    rw [he, prod_empty, mul_one] at hb
    exact mm_step hL hLx hb
  · obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.2 he
    have hs' := mem_kids.1 hs
    have h2s: 2 * s - 1 ≤ x := by
      obtain ⟨t, ht⟩ := hs'.2
      obtain ⟨a, ha⟩ := h.odd hx
      obtain ⟨c, hc⟩ := h.odd hs'.1
      have ht2: 2 ≤ t := by
        by_contra hcon
        have ht': t = 0 ∨ t = 1 := by omega
        rcases ht' with rfl | rfl
        · omega
        · omega
      have h3: s*2 ≤ s * t := Nat.mul_le_mul_left s ht2
      omega
    have h1 := g_step hL hLx h2s
    have h2: g L s ≤ ∏ r ∈ kids Q x, g L r := by
      rw [← mul_prod_erase _ _ hs]
      have h3 := one_le_prod ((kids Q x).erase s) (g L) (fun r _ => one_le_g hL r)
      have h4: 0 ≤ g L s := le_trans zero_le_one (one_le_g hL s)
      nlinarith [mul_nonneg h4 (sub_nonneg.2 h3)]
    have h5 := mm_anti hL (by omega: L ≤ x+1)
    have h6: 0 ≤ g L s := le_trans zero_le_one (one_le_g hL s)
    calc (1+1/(x:ℚ)) * g (x+1) x * mm (x+1)
        ≤ g L s * mm (x+1) := mul_le_mul_of_nonneg_right h1 hm0
      _ ≤ g L s * mm L := mul_le_mul_of_nonneg_left h5 h6
      _ ≤ (∏ r ∈ kids Q x, g L r) * mm L :=
          mul_le_mul_of_nonneg_right h2 (le_trans zero_le_one (one_le_mm hL))
theorem tail_bound (h: Closed Q): ∀ (k L:ℕ), 4 ≤ L → (Q.filter (L ≤ ·)).card ≤ k →
    rho Q ≤ rho (below Q L)*(∏ r ∈ roots Q L, g L r) * mm L := by
  intro k
  induction k with
  | zero =>
    intro L hL hc
    exact tail_base h hL (card_eq_zero.1 (Nat.le_zero.1 hc))
  | succ k ih =>
    intro L hL hc
    by_cases he: Q.filter (L ≤ ·) = ∅
    · exact tail_base h hL he
    · have hne: (Q.filter (L ≤ ·)).Nonempty := Finset.nonempty_iff_ne_empty.2 he
      have hxF := Finset.min'_mem _ hne
      set x := (Q.filter (L ≤ ·)).min' hne with hxdef
      have hx: x ∈ Q := (mem_filter.1 hxF).1
      have hLx: L ≤ x := (mem_filter.1 hxF).2
      have hmin: ∀ y ∈ Q, L ≤ y → x ≤ y := fun y hy hLy =>
        Finset.min'_le _ y (mem_filter.2 ⟨hy, hLy⟩)
      have hcard: (Q.filter (x+1 ≤ ·)).card ≤ k := by
        have hss: Q.filter (x+1 ≤ ·) ⊂ Q.filter (L ≤ ·) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨x, hxF, ?_⟩
            intro hmem
            have := (mem_filter.1 hmem).2
            omega
          · intro y hy
            rw [mem_filter] at hy ⊢
            exact ⟨hy.1, by omega⟩
        have := card_lt_card hss
        omega
      have IH := ih (x+1) (by omega) hcard
      have hxnb: x ∉ below Q L := fun hm => by
        have := (mem_below.1 hm).2
        omega
      have hxnr: x ∉ roots Q L \ kids Q x := fun hm => by
        have := (mem_roots.1 (mem_sdiff.1 hm).1).1.2
        omega
      have hksub: kids Q x ⊆ roots Q L := fun q hq => kids_sub_roots h hx hLx hmin hq
      rw [below_succ h hx hLx hmin, roots_succ h hx hLx hmin, prod_insert hxnr] at IH
      have hrho: rho (insert x (below Q L)) = (1+1/(x:ℚ)) * rho (below Q L) := by
        unfold rho
        rw [prod_insert hxnb]
      rw [hrho] at IH
      have hsplit: (∏ r ∈ roots Q L \ kids Q x, g L r)*(∏ r ∈ kids Q x, g L r)
          = ∏ r ∈ roots Q L, g L r := prod_sdiff hksub
      have hC0: 0 ≤ ∏ r ∈ roots Q L \ kids Q x, g (x+1) r :=
        prod_nonneg (fun r _ => le_trans zero_le_one (one_le_g (by omega) r))
      have hCC: ∏ r ∈ roots Q L \ kids Q x, g (x+1) r ≤ ∏ r ∈ roots Q L \ kids Q x, g L r :=
        prod_le_prod (fun r _ => le_trans zero_le_one (one_le_g (by omega) r))
          (fun r _ => g_anti hL (by omega) r)
      have key := tail_key h hL hx hLx hmin
      have hA := rho_nonneg (below Q L)
      have hx0: (0:ℚ) ≤ 1+1/(x:ℚ) := by positivity
      have hg0: 0 ≤ g (x+1) x := le_trans zero_le_one (one_le_g (by omega) x)
      have hm0: 0 ≤ mm (x+1) := le_trans zero_le_one (one_le_mm (by omega))
      have hK0: 0 ≤ (1+1/(x:ℚ)) * g (x+1) x * mm (x+1) :=
        mul_nonneg (mul_nonneg hx0 hg0) hm0
      have hC0': 0 ≤ ∏ r ∈ roots Q L \ kids Q x, g L r := le_trans hC0 hCC
      calc rho Q ≤ (1+1/(x:ℚ)) * rho (below Q L) *
              (g (x+1) x * ∏ r ∈ roots Q L \ kids Q x, g (x+1) r) * mm (x+1) := IH
        _ = rho (below Q L)*(∏ r ∈ roots Q L \ kids Q x, g (x+1) r) *
              ((1+1/(x:ℚ)) * g (x+1) x * mm (x+1)) := by ring
        _ ≤ rho (below Q L)*(∏ r ∈ roots Q L \ kids Q x, g L r) *
              ((∏ r ∈ kids Q x, g L r) * mm L) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hCC hA) key hK0 (mul_nonneg hA hC0')
        _ = rho (below Q L)*((∏ r ∈ roots Q L \ kids Q x, g L r)*(∏ r ∈ kids Q x, g L r)) *
              mm L := by ring
        _ = rho (below Q L)*(∏ r ∈ roots Q L, g L r) * mm L := by rw [hsplit]
theorem lprod_eq (l: List ℕ): lprod l = l.prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [lprod, ih]
theorem mem_subl_filter (p: ℕ → Bool) (l: List ℕ): l.filter p ∈ subl l := by
  induction l with
  | nil => simp [subl]
  | cons a l ih =>
    rw [List.filter_cons]
    split
    · simp only [subl, List.mem_append, List.mem_map]
      exact Or.inr ⟨_, ih, rfl⟩
    · simp only [subl, List.mem_append]
      exact Or.inl ih
theorem candLoop_sound {D L L':ℕ} {ws: List ℕ} (hD: 0 < D): ∀ (B:ℕ),
    candLoop D L L' ws B = true → ∀ b, b ≤ B → L ≤ 2 ^ b * D - 1 →
    candTest (2 ^ b * D - 1) L L' ws = true := by
  intro B
  induction B with
  | zero =>
    intro hl b hb _
    have hb0: b = 0 := by omega
    rw [hb0]
    exact hl
  | succ B ih =>
    intro hl b hb hLb
    have hpos: 0 < 2 ^ b * D := Nat.mul_pos (by positivity) hD
    have hmono: 2 ^ b * D ≤ 2^(B+1) * D :=
      Nat.mul_le_mul_right D (Nat.pow_le_pow_right (by norm_num) hb)
    simp only [candLoop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hl
    rcases hl with hl | ⟨ht, hl⟩
    · omega
    · by_cases hbB: b = B+1
      · rw [hbB]
        exact ht
      · exact ih hl b (by omega) hLb
structure Inv (Q: Finset ℕ) (L:ℕ) (rts: List ℕ) (n d:ℕ): Prop where
  nodup: rts.Nodup
  mem: ∀ r, r ∈ rts ↔ r ∈ roots Q L
  hn: n = ∏ p ∈ below Q L, (p+1)
  hd: d = ∏ p ∈ below Q L, p
theorem Inv.rho_eq (h: Closed Q) {L n d:ℕ} {rts: List ℕ} (i: Inv Q L rts n d) :
    rho (below Q L) = (n:ℚ) / d ∧ 0 < d := by
  have hpos: ∀ p ∈ below Q L, 0 < p := fun p hp => (h.prime (mem_below.1 hp).1).pos
  refine ⟨?_, ?_⟩
  · rw [i.hn, i.hd]
    push_cast
    unfold rho
    rw [← prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    have h1: (p:ℚ) ≠ 0 := by exact_mod_cast (hpos p hp).ne'
    rw [eq_div_iff h1, add_mul, one_mul, one_div, inv_mul_cancel₀ h1]
  · rw [i.hd]
    exact prod_pos hpos
theorem Inv.advance {L L' n d:ℕ} {rts: List ℕ} (i: Inv Q L rts n d) (hLL: L ≤ L')
    (hno: ∀ y ∈ Q, L ≤ y → L' ≤ y): Inv Q L' rts n d := by
  have hb: below Q L' = below Q L := by
    ext y
    simp only [mem_below]
    constructor
    · rintro ⟨hy, hyL⟩
      refine ⟨hy, ?_⟩
      by_contra hc
      have := hno y hy (not_lt.1 hc)
      omega
    · rintro ⟨hy, hyL⟩
      exact ⟨hy, by omega⟩
  have hr: roots Q L' = roots Q L := by
    unfold roots
    rw [hb]
  exact ⟨i.nodup, by rw [hr]; exact i.mem, by rw [hb]; exact i.hn, by rw [hb]; exact i.hd⟩
theorem Inv.take (h: Closed Q) {L n d:ℕ} {rts: List ℕ} (i: Inv Q L rts n d) (hx: L ∈ Q)
    (S: List ℕ) (b:ℕ) (hS0: 2 ^ b * lprod S = L+1) (hsub: ∀ s ∈ S, s ∈ rts) :
    Inv Q (L+1) (rts.filter (fun r => !S.contains r) ++ [L]) (n*(L+1)) (d * L) := by
  have hS: 2 ^ b * S.prod = L+1 := by rw [← lprod_eq]; exact hS0
  have hmin: ∀ y ∈ Q, L ≤ y → L ≤ y := fun _ _ hy => hy
  have hbs := below_succ h hx le_rfl hmin
  have hrs := roots_succ h hx le_rfl hmin
  have hnb: L ∉ below Q L := fun hm => by
    have := (mem_below.1 hm).2
    omega
  have hQ_of_rts: ∀ r, r ∈ rts → r ∈ Q := fun r hr => (mem_roots.1 ((i.mem r).1 hr)).1.1
  have hkS: ∀ r, r ∈ kids Q L ↔ r ∈ S := by
    intro r
    rw [mem_kids]
    constructor
    · rintro ⟨hrQ, hd⟩
      have hr := h.prime hrQ
      rw [← hS] at hd
      rcases (Nat.Prime.dvd_mul hr).1 hd with h3 | h3
      · have h4 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h3)
        exact absurd h4 (h.ne_two hrQ)
      · obtain ⟨a, haS, hra⟩ := (Prime.dvd_prod_iff hr.prime).1 h3
        have ha := h.prime (hQ_of_rts a (hsub a haS))
        have hra': r = a := (Nat.prime_dvd_prime_iff_eq hr ha).1 hra
        exact hra' ▸ haS
    · intro hrS
      refine ⟨hQ_of_rts r (hsub r hrS), ?_⟩
      rw [← hS]
      exact (List.dvd_prod hrS).trans (dvd_mul_left _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← List.concat_eq_append]
    apply List.Nodup.concat
    · intro hmem
      have h1 := (List.mem_filter.1 hmem).1
      have h2 := (mem_roots.1 ((i.mem L).1 h1)).1.2
      omega
    · exact i.nodup.filter _
  · intro r
    rw [hrs, List.mem_append, List.mem_singleton, mem_insert, mem_sdiff,
      List.mem_filter, hkS r, ← i.mem r]
    simp; tauto
  · rw [hbs, prod_insert hnb, i.hn]
    ring
  · rw [hbs, prod_insert hnb, i.hd]
    ring
theorem list_g {L:ℕ} (hL: 4 ≤ L) (rts: List ℕ) :
    (rts.map (g L)).prod = (TnOf rts L:ℚ)/(TdOf rts L:ℚ) := by
  unfold TnOf TdOf
  induction rts with
  | nil => simp [lprod]
  | cons r t ih =>
    simp only [List.map_cons, List.prod_cons, lprod, Nat.cast_mul]
    rw [ih]
    have h1: 1 ≤ max L (2 * r - 1) := le_trans (by omega) (le_max_left _ _)
    have h2: g L r = ((max L (2 * r - 1)+1:ℕ):ℚ)/((max L (2 * r - 1) - 1:ℕ):ℚ) := by
      unfold g hh aa
      rw [Nat.cast_sub h1, Nat.cast_add, Nat.cast_one]
    rw [h2, div_mul_div_comm]
theorem TdOf_pos {L:ℕ} (hL: 4 ≤ L) (rts: List ℕ): 0 < TdOf rts L := by
  unfold TdOf
  rw [lprod_eq]
  apply List.prod_pos
  intro a ha
  rw [List.mem_map] at ha
  obtain ⟨r, _, rfl⟩ := ha
  have h1: 4 ≤ max L (2 * r - 1) := le_trans hL (le_max_left _ _)
  omega
theorem final_ineq {n d A B P4 P N:ℚ} (hd: 0 < d) (hB: 0 < B) (hP: 0 < P4) (hN: 0 < N)
    (h: n*(P * A) * N < (2 * N - 1) * d*(P4 * B)) :
    n / d*(A / B)*(P / P4) < 2 - 1 / N := by
  have e2: (2:ℚ) - 1 / N = (2 * N - 1) / N := by
    rw [eq_div_iff hN.ne', sub_mul, one_div, inv_mul_cancel₀ hN.ne']
  rw [div_mul_div_comm, div_mul_div_comm, e2, div_lt_div_iff₀ (by positivity) hN]
  have e3: n * A * P * N = n*(P * A) * N := by ring
  have e4: (2 * N - 1)*(d * B * P4) = (2 * N - 1) * d*(P4 * B) := by ring
  rw [e3, e4]
  exact h
theorem check_sound: ∀ (c: Cert) (rts: List ℕ) (n d L:ℕ), check c rts n d L = true →
    ∀ Q: Finset ℕ, Closed Q → Inv Q L rts n d → Good Q := by
  intro c
  induction c with
  | U =>
    intro rts n d L hc Q h i
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨h1, h2⟩ := hc
    obtain ⟨hre, hd⟩ := i.rho_eq h
    have hmono: rho (below Q L) ≤ rho Q := rho_mono (filter_subset _ _)
    have hdq: (0:ℚ) < (d:ℚ) := by exact_mod_cast hd
    have h1q: (2:ℚ) * d < n := by exact_mod_cast h1
    have h2q: (UN:ℚ) * d ≤ ((n:ℚ) - 2 * d) * UD := by
      have h3 := (Nat.cast_le (α := ℚ)).2 h2
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1.le] at h3
      push_cast at h3
      exact h3
    have hUD: (0:ℚ) < (UD:ℚ) := by norm_num [UD]
    have hgt: 2 < (n:ℚ) / d := by
      rw [lt_div_iff₀ hdq]
      linarith
    have hge: (UN:ℚ) / UD ≤ (n:ℚ) / d - 2 := by
      have e: (n:ℚ) / d - 2 = ((n:ℚ) - 2 * d) / d := by
        rw [sub_div, mul_div_assoc, div_self hdq.ne', mul_one]
      rw [e, div_le_div_iff₀ hUD hdq]
      exact h2q
    have hconst: (UN:ℚ) / UD =
        3279440713572311808638054941250/10889035739830310474041831533497555295967 := by
      norm_num [UN, UD]
    unfold Good
    refine ⟨?_, ?_, ?_⟩
    · rw [hre] at hmono
      intro heq
      linarith
    · intro hlt
      rw [hre] at hmono
      linarith
    · intro _
      rw [hre] at hmono
      rw [← hconst]
      linarith
  | T =>
    intro rts n d L hc Q h i
    simp only [check, tailOk, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hL, hlt⟩ := hc
    obtain ⟨hre, hd⟩ := i.rho_eq h
    have tb := tail_bound h _ L hL le_rfl
    have hroots: roots Q L = rts.toFinset := by
      ext r
      rw [List.mem_toFinset]
      exact (i.mem r).symm
    rw [hroots, List.prod_toFinset _ i.nodup, list_g hL, hre] at tb
    have hP4: 4 ≤ 2^(Nat.log2 L+1) := by
      have := PP_gt L
      unfold PP at this
      omega
    have hNN: 1 ≤ 2 * NN := by norm_num [NN]
    have hltq := (Nat.cast_lt (α := ℚ)).2 hlt
    push_cast [Nat.cast_sub hNN, Nat.cast_sub hP4] at hltq
    have hdq: (0:ℚ) < (d:ℚ) := by exact_mod_cast hd
    have hB: (0:ℚ) < (TdOf rts L:ℚ) := by exact_mod_cast TdOf_pos hL rts
    have hP: (0:ℚ) < (2:ℚ)^(Nat.log2 L+1) - 4 := by
      have h5: 4 < 2^(Nat.log2 L+1) := by
        have := PP_gt L
        unfold PP at this
        omega
      have h6: (4:ℚ) < ((2^(Nat.log2 L+1):ℕ):ℚ) := by exact_mod_cast h5
      push_cast at h6
      linarith
    have hN: (0:ℚ) < (NN:ℚ) := by norm_num [NN]
    have fin := final_ineq hdq hB hP hN hltq
    have hmm: mm L = (2:ℚ)^(Nat.log2 L+1)/((2:ℚ)^(Nat.log2 L+1) - 4) := by
      unfold mm mf PP
      rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [hmm] at tb
    have hlt2: rho Q < 2 - 1/(NN:ℚ) := lt_of_le_of_lt tb fin
    have hNc: (NN:ℚ) = 17645000000 := by norm_num [NN]
    rw [hNc] at hlt2
    have hpos: (0:ℚ) < 1/17645000000 := by norm_num
    unfold Good
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      linarith
    · intro _
      linarith
    · intro hgt
      linarith
  | A L' ws t ih =>
    intro rts n d L hc Q h i
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hLL, hcand⟩, hrec⟩ := hc
    apply ih rts n d L' hrec Q h
    apply i.advance hLL
    intro y hy hLy
    by_contra hcon
    have hyL': y < L' := not_le.1 hcon
    have hne: (Q.filter (L ≤ ·)).Nonempty := ⟨y, mem_filter.2 ⟨hy, hLy⟩⟩
    have hxF := Finset.min'_mem _ hne
    set x := (Q.filter (L ≤ ·)).min' hne with hxdef
    have hx: x ∈ Q := (mem_filter.1 hxF).1
    have hLx: L ≤ x := (mem_filter.1 hxF).2
    have hmin: ∀ z ∈ Q, L ≤ z → x ≤ z := fun z hz hLz =>
      Finset.min'_le _ z (mem_filter.2 ⟨hz, hLz⟩)
    have hxL': x < L' := lt_of_le_of_lt (hmin y hy hLy) hyL'
    obtain ⟨b, hb⟩ := succ_eq h hx
    have hk: ∀ q ∈ kids Q x, q ∈ rts := fun q hq =>
      (i.mem q).2 (kids_sub_roots h hx hLx hmin hq)
    have hslf: (rts.filter (fun r => decide (r ∈ kids Q x))).toFinset = kids Q x := by
      ext q
      rw [List.mem_toFinset, List.mem_filter]
      simp only [decide_eq_true_eq]
      exact ⟨fun hq => hq.2, fun hq => ⟨hk q hq, hq⟩⟩
    have hprod: lprod (rts.filter (fun r => decide (r ∈ kids Q x))) = ∏ q ∈ kids Q x, q := by
      rw [lprod_eq]
      have e: ∏ q ∈ kids Q x, q
          = ∏ q ∈ (rts.filter (fun r => decide (r ∈ kids Q x))).toFinset, q := by rw [hslf]
      rw [e, List.prod_toFinset _ (i.nodup.filter _)]
      simp
    have hsl: rts.filter (fun r => decide (r ∈ kids Q x)) ∈ subl rts := mem_subl_filter _ _
    have hppos: 0 < ∏ q ∈ kids Q x, q := by
      rcases Nat.eq_zero_or_pos (∏ q ∈ kids Q x, q) with h0 | h0
      · rw [h0] at hb
        omega
      · exact h0
    have hb2: 2 ^ b*(∏ q ∈ kids Q x, q) ≤ L' := by omega
    have hbr: b ≤ Nat.log2 (L' / ∏ q ∈ kids Q x, q)+1 := by
      have h1: 2 ^ b ≤ L' / ∏ q ∈ kids Q x, q := (Nat.le_div_iff_mul_le hppos).2 hb2
      have h3 := (Nat.le_log2 (by
        have: 0 < 2 ^ b := by positivity
        omega)).2 h1
      omega
    unfold candOk at hcand
    have h1 := List.all_eq_true.1 hcand _ hsl
    rw [hprod] at h1
    have hxe: 2 ^ b*(∏ q ∈ kids Q x, q) - 1 = x := by
      rw [← hb]
      rfl
    have h2 := candLoop_sound hppos _ h1 b hbr (by rw [hxe]; exact hLx)
    rw [hxe] at h2
    unfold candTest at h2
    have h3: (ws.any fun f => decide (1 < f) && decide (f < x) && (x % f == 0)) = true := by
      simp only [Bool.or_eq_true] at h2
      rcases h2 with h4 | h4
      · exfalso
        simp at h4
        omega
      · exact h4
    obtain ⟨f, _, hf⟩ := List.any_eq_true.1 h3
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
    obtain ⟨⟨hf1, hf2⟩, hf3⟩ := hf
    have hfd: f ∣ x := Nat.dvd_of_mod_eq_zero hf3
    rcases (Nat.dvd_prime (h.prime hx)).1 hfd with h5 | h5 <;> omega
  | K S b t1 t2 ih1 ih2 =>
    intro rts n d L hc Q h i
    simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
    obtain ⟨⟨⟨hS, hsub⟩, h1⟩, h2⟩ := hc
    have hsub': ∀ s ∈ S, s ∈ rts := fun s hs => by simpa using hsub s hs
    by_cases hx: L ∈ Q
    · exact ih1 _ _ _ _ h1 Q h (i.take h hx S b hS hsub')
    · apply ih2 _ _ _ _ h2 Q h
      apply i.advance (Nat.le_succ L)
      intro y hy hLy
      have hne: y ≠ L := fun he => hx (he ▸ hy)
      omega
theorem inv0 (h: Closed Q): Inv Q 3 [] 1 1 := by
  have hb: below Q 3 = ∅ := by
    ext y
    constructor
    · intro hm
      have h0 := mem_below.1 hm
      have h1 := (h.prime h0.1).two_le
      have h2 := h.ne_two h0.1
      omega
    · intro hm
      simp at hm
  have hr: roots Q 3 = ∅ := by
    unfold roots
    rw [hb]
    simp
  exact ⟨List.nodup_nil, by intro r; rw [hr]; simp, by rw [hb]; simp, by rw [hb]; simp⟩
end FermatStep.ThmA
end
section
namespace FermatStep.ThmA
private def cert0: Cert := (.K [79] 3 (.A 1264 [3,13] (.A 1663 [] (.K [13] 7 (.A 3328 [3,5,23] (.A 6656 [3,7] (.A 8191 [] (.K [] 13 (.A 16381 [3,53] (.K [8191] 1 .T (.A 16384 [3] .T))) (.A 13312 [3,53] .T))))) (.A 2528 [3,23] (.A 5056 [3,7] .T))))) (.A 640 [] (.A 1280 [2,3] (.A 1663 [] (.K [13] 7 (.A 3328 [5,7,23] .T) (.A 2053 [23] (.K [13,79] 1 .T (.A 2560 [7] .T))))))))
private def cert1: Cert := (.K [5] 8 (.A 2557 [5,23] (.K [1279] 1 .T (.A 2560 [] .T))) (.A 1648 [5] .T))
private def cert2: Cert := (.A 1279 [3] (.K [5] 8 .T (.A 1664 [3] .T)))
private def cert3: Cert := (.K [5,13] 4 .T (.A 1279 [3] (.K [5] 8 .T (.A 1663 [2] (.K [13] 7 .T (.A 2048 [3,23] .T))))))
private def cert4: Cert := (.A 56 [3] (.A 79 [2,3] (.K [5] 4 (.A 103 [] (.K [13] 3 .U (.A 127 [] (.K [] 7 .U (.A 157 [] (.K [79] 1 .U (.A 160 [] (.A 320 [3] (.A 631 [5,7] cert0))))))))) (.A 103 [] (.K [13] 3 (.A 127 [] (.K [] 7 .U (.A 208 [3,5] (.A 416 [3,11] (.A 823 [2,3,7] (.K [103] 3 (.A 1279 [3] cert1) (.A 832 [] cert2))))))) (.A 112 [] (.A 127 [] (.K [] 7 (.A 256 [3,11] (.A 512 [3,5,7,11] (.A 1024 [2,3,5] (.A 1039 [] cert3)))) (.A 224 [3] (.A 448 [3,5,7,11] (.A 896 [3,7] .T)))))))))))
private def cert5: Cert := (.A 8388592 [2,3,7,17] .T)
private def cert6: Cert := (.A 4194304 [3,5,11] .T)
private def cert7: Cert := (.A 131071 [] (.K [] 17 .U (.A 155383 [] (.K [19423] 3 .U (.A 253856 [3] (.A 507712 [3,7,13] (.A 524287 [] (.K [] 19 (.A 1048573 [3,5] (.K [524287] 1 (.A 2097148 [3,5] (.A 4194296 [3,7,11] cert5)) (.A 1048576 [3] (.A 2097152 [3,5,7] cert6)))) (.A 1015424 [3,5] (.A 2030848 [3,5] (.A 4061696 [3,7,11] .T)))))))))))
private def cert8: Cert := (.A 4194271 [3,7] (.K [131071] 5 (.A 8123383 [3,5,17] (.K [1015423] 3 .T (.A 8388544 [7] .T))) (.A 4194296 [3] (.A 8123383 [3,5,17] (.K [1015423] 3 .T (.A 8388592 [3,7] .T))))))
private def cert9: Cert := (.A 4061696 [3,7] (.A 4194271 [] (.K [131071] 5 (.A 8123383 [3,5,17] (.K [1015423] 3 .T (.A 8388544 [7] .T))) (.A 8123383 [3,5,17] (.K [1015423] 3 .T (.A 8123392 [] .T))))))
private def cert10: Cert := (.A 4194271 [3,5,7,11] (.K [131071] 5 (.A 8388544 [3,5,7,17] .T) (.A 4194296 [3] (.A 8388592 [3,5,7,17] .T))))
private def cert11: Cert := (.A 2097152 [2,3,5,7,89] (.A 4194271 [3,5,11] (.K [131071] 5 .T (.A 4194304 [3,5] .T))))
private def cert12: Cert := (.A 2097152 [2,3,5,7] .T)
private def cert13: Cert := (.A 131071 [3,5] (.K [] 17 (.A 155383 [] (.K [19423] 3 (.A 310768 [3,5,11] (.A 524287 [3,13] (.K [] 19 (.A 1015423 [3] (.K [7933] 7 (.A 1048573 [13] (.K [524287] 1 (.A 2097148 [3,5,89] cert8) (.A 2030848 [3,5,89] cert9))) (.A 1048573 [13] (.K [524287] 1 (.A 2097148 [2,3,5,89] cert10) (.A 1048576 [3] cert11))))) (.A 621536 [3] (.A 1015423 [3] (.K [7933] 7 (.A 2030848 [3,5,13,89] (.A 4061696 [3,7] .T)) (.A 1243072 [3,13,89] (.A 2486144 [2,3,5,7] .T)))))))) (.A 262144 [3,5,11] (.A 524287 [3,13] (.K [] 19 (.A 1015423 [3,5] (.K [7933] 7 (.A 1048573 [13] (.K [524287] 1 (.A 2097148 [3,5] .T) (.A 2030848 [3,5] .T))) (.A 1048573 [13] (.K [524287] 1 (.A 2097148 [2,3,5] .T) (.A 1048576 [3] cert12))))) (.A 524288 [] (.A 1015423 [3,5] (.K [7933] 7 .T (.A 1048576 [3,13] .T))))))))) (.A 155383 [] (.K [19423] 3 (.A 310768 [3,5] (.A 524287 [3,13] (.K [] 19 (.A 1015423 [3] (.K [7933] 7 .T (.A 1048573 [] (.K [524287] 1 .T (.A 1048576 [3] .T))))) (.A 621536 [3] .T)))) (.A 155392 [] (.A 310784 [3,5] (.A 524287 [3,13] (.K [] 19 .T (.A 621568 [5] .T)))))))))
private def cert14: Cert := (.A 131071 [] (.K [] 17 (.A 262144 [2,3,11] .T) (.A 253856 [2,3] .T)))
private def cert15: Cert := (.A 126944 [3,5] (.A 131071 [] (.K [] 17 (.A 262144 [2,3,5,11] .T) (.A 253888 [2,3,5] .T))))
private def cert16: Cert := (.A 4194304 [2,3,5] .T)
private def cert17: Cert := (.A 3538564 [3,5,7,13,233] (.A 4194271 [3] (.K [131071] 5 .T (.A 7077128 [3,29] .T))))
private def cert18: Cert := (.A 2031103 [5] (.K [3967] 9 (.A 4062208 [2,3,5,7,233] (.A 4194271 [3] (.K [131071] 5 (.A 8388544 [3,5,7,17,29] .T) (.A 8124416 [3,5,7,17,29] .T)))) (.A 2097148 [3,5,233] (.A 4194271 [2,3,7] (.K [131071] 5 .T (.A 4194296 [3] .T))))))
private def cert19: Cert := (.K [223,3967] 1 (.A 3538564 [3,7,13,233] .T) (.A 2031103 [5] (.K [3967] 9 (.A 4062208 [2,3,5,7,233] .T) (.A 2097152 [3,7,233] (.A 4194271 [2,3] (.K [131071] 5 .T (.A 4194304 [3,5] .T)))))))
private def cert20: Cert := (.A 2031103 [5] (.K [3967] 9 .T (.A 2097152 [3,7,233] .T)))
private def cert21: Cert := (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2097148 [5,233] .T))))
private def cert22: Cert := (.A 126943 [3,5] (.K [3967] 5 (.A 131071 [7] (.K [] 17 .U (.A 253888 [2,3,5] (.A 507776 [3,11,13] (.A 524287 [19] (.K [] 19 (.A 1048573 [3,211] (.K [524287] 1 (.A 2097148 [3,5,13,233] (.A 4194296 [2,3,5,7] .T)) (.A 1048576 [3] (.A 2097152 [3,5,7,13,233] cert16)))) (.A 1015552 [3,211] (.A 2031104 [3,5,13] .T)))))))) (.A 131056 [7] (.A 131071 [] (.K [] 17 (.A 262144 [2,3,11] (.A 524287 [3,5,11,13,19] (.K [] 19 (.A 1048573 [2,3,13] (.K [524287] 1 (.A 1769281 [3,5,13] (.K [223,3967] 1 cert17 cert18)) (.A 1048576 [3] (.A 1769281 [5,13] cert19)))) (.A 524288 [] (.A 1048576 [2,3,13] (.A 1769281 [5,13] (.K [223,3967] 1 .T cert20))))))) (.A 262112 [2,3] (.A 524224 [3,5,11,13,19] (.A 524287 [] (.K [] 19 (.A 1048573 [2,3] (.K [524287] 1 (.A 1769281 [3,5,13] cert21) (.A 1048576 [3] .T))) (.A 1048448 [2,3] .T))))))))))
private def cert23: Cert := (.A 34359467008 [3,5,7] (.A 68718934016 [3,31] (.A 137437868032 [2,3,5,7,20897] (.A 274875736064 [3,7,223] (.A 478830393343 [3,5] (.K [233803903] 11 (.A 957660786688 [3,5,7,11,3697] .T) (.A 549751472128 [5,3697] (.A 1099502944256 [3,7,11] .T))))))))
private def cert24: Cert := (.A 17037999988736 [3,5,7,11,431] (.A 34075999977472 [2,3,5,11,17,67] (.A 68151999954944 [3,7,13,61,67,103] (.A 136303999909888 [3,5,73523] (.A 166840907614207 [3,137,257,2351] (.K [155383,524287] 11 (.A 333681815228416 [3,5,19,23] (.A 667363630456832 [3,7,127] (.A 1334727260913664 [3,5,17,23] .T))) (.A 272607999819776 [3,5] (.A 281474439839743 [3,5] (.K [524287] 29 (.A 562948879679488 [2,3,5,7,19] (.A 1125897759358976 [3,7,17,19,23,127] .T)) (.A 545215999639552 [2,3,7,19] (.A 1090431999279104 [3,7,19,23,127,193] .T)))))))))))
private def cert25: Cert := (.A 15322572587008 [3,5,7,11,431] (.A 30645145174016 [2,3,5,11,17,67] (.A 61290290348032 [3,7,13,61,67,103] .T)))
private def cert26: Cert := (.K [233803903] 15 .T (.A 8518999994368 [5] .T))
private def cert27: Cert := (.A 7661286293503 [2,3,5] (.K [233803903] 15 .T (.A 8796093022208 [3,431] .T)))
private def cert28: Cert := (.A 34359738368 [3,5,7,31] (.A 68719476736 [3,5,17,20897] (.A 137438953472 [2,3,5,7,223] (.A 274877906944 [3,5,7,13,79] (.A 478830393343 [3,5] (.K [233803903] 11 (.A 957660786688 [3,5,7,11] (.A 1915321573376 [3,5,7,47] (.A 3830643146752 [3,7,13367,1871621] (.A 4259499997183 [] (.K [2079833983] 11 (.A 8518999994368 [2,3,5,17] cert24) (.A 7661286293504 [2,3,5,17] cert25)))))) (.A 549755813888 [3,7] (.A 1099511627776 [3,5,7,11] (.A 2199023255552 [3,5,47,13367] (.A 4259499997183 [3,1392851] (.K [2079833983] 11 (.A 7661286293503 [2,3,5,17] cert26) (.A 4398046511104 [3,5,17] cert27))))))))))))
private def cert29: Cert := (.A 40732721152 [3,7,31,281] (.A 81465442304 [3,5,20897] .T))
private def cert30: Cert := (.A 33277343744 [3,5,7,17] .T)
private def cert31: Cert := (.A 40732721152 [3,7,31,281] (.A 81465442304 [3,5,17,20897] .T))
private def cert32: Cert := (.A 34359738368 [3,5,7,31] .T)
private def cert33: Cert := (.A 1073733343 [3] (.K [33554167] 5 (.A 2079833983 [3,5,47] (.K [16248703] 7 .U (.A 2147466688 [5] (.A 2147483647 [3] (.K [] 31 .U (.A 4294933376 [3] (.A 5091590143 [3,59] (.K [155383] 15 .U (.A 8589866752 [5,17] (.A 17179733504 [3,7] cert23)))))))))) (.A 1870431232 [3,5,47] (.A 2079833983 [] (.K [16248703] 7 (.A 2147483647 [3] (.K [] 31 (.A 4294967296 [3,5,59,9241] (.A 5091590143 [] (.K [155383] 15 .U (.A 8589934592 [3,5,7] (.A 17179869184 [3,5,11,17] cert28))))) (.A 4159667968 [3,5] (.A 5091590143 [3,5,59] (.K [155383] 15 (.A 10183180288 [3,5,7] (.A 20366360576 [3,5,11,17] cert29)) (.A 8319335936 [3,5] (.A 16638671872 [3,7,11] cert30))))))) (.A 2147483647 [3] (.K [] 31 (.A 4294967296 [3,5,59,9241] (.A 5091590143 [] (.K [155383] 15 (.A 10183180288 [3,5,7] (.A 20366360576 [3,5,17] cert31)) (.A 8589934592 [3,5,7] (.A 17179869184 [3,5,17] cert32))))) (.A 3740862464 [3] (.A 5091590143 [3,5,59] (.K [155383] 15 (.A 10183180288 [3,5,7] (.A 20366360576 [3,5,17] .T)) (.A 7481724928 [5] (.A 14963449856 [3,5,7] .T))))))))))))
private def cert34: Cert := (.A 1073733343 [3,5,19,113,233] (.K [33554167] 5 (.A 1108813087 [3,5] (.K [223,155383] 5 (.A 2079833983 [] (.K [16248703] 7 (.A 2147483647 [3,5] (.K [] 31 (.A 4294967296 [2,3,5,7,59,9241,33601] (.A 8589934592 [3,7,17,1447] .T)) (.A 4159667968 [5,7] (.A 8319335936 [2,3,59,33601] .T)))) (.A 2147483647 [3,5] (.K [] 31 (.A 4294967296 [2,3,7,59,9241,33601] (.A 8589934592 [3,5,7,17,1447] .T)) (.A 2217626176 [7] (.A 4435252352 [2,3,59,33601] .T)))))) (.A 2079833983 [2,3,5,13] (.K [16248703] 7 (.A 2147483647 [3,5] (.K [] 31 (.A 4294967296 [2,3,5,13,59,107,9241,33601] (.A 5091590143 [3,19379] (.K [155383] 15 .T (.A 8589934592 [3,5,7,17,1447] .T)))) (.A 4159667968 [3,5,13,107] (.A 5091590143 [2,3,59,19379,33601] (.K [155383] 15 .T (.A 8319335936 [3,5] .T)))))) (.A 2147466688 [3,5] (.A 2147483647 [3] (.K [] 31 (.A 4294967296 [2,3,5,13,59,107,9241,33601] .T) (.A 4294933376 [2,3,5,13,107,33601] .T)))))))) (.A 1073733376 [] (.A 1108813087 [3,5] (.K [223,155383] 5 (.A 2079833983 [] (.K [16248703] 7 (.A 2147483647 [3] (.K [] 31 (.A 4294967296 [2,3,5,7,59,9241,33601] .T) (.A 4159667968 [5,7] .T))) (.A 2147483647 [3] (.K [] 31 (.A 4294967296 [2,3,5,7,59,9241,33601] .T) (.A 2217626176 [7] (.A 4435252352 [2,3,5,59,33601] .T)))))) (.A 2079833983 [2,3,5,13] (.K [16248703] 7 (.A 2147483647 [3] (.K [] 31 (.A 4294967296 [2,3,5,13,59,107,9241,33601] .T) (.A 4159667968 [3,5,13,107] .T))) (.A 2147466752 [3] (.A 2147483647 [3] (.K [] 31 (.A 4294967296 [2,3,5,13,59,107,9241,33601] .T) (.A 4294933504 [2,3,5,13,107,33601] .T)))))))))))
private def cert35: Cert := (.K [524287] 5 .U (.A 32497408 [3,5,7] (.A 33554167 [3] (.K [4194271] 3 (.A 67108336 [2,3,5,11,17,31] (.A 116916223 [2,3,5,23] (.K [223] 19 .U (.A 134216672 [3,2239] (.A 233803903 [3,7] (.K [223,8191] 7 (.A 467607808 [3,5,7,37] (.A 935215616 [3,5,233] cert33)) (.A 268433344 [3,5,7,13] (.A 536866688 [3,5,7,31,37] cert34)))))))) (.A 64994816 [2,3,5,31] (.A 116916223 [2,3,5,11,23] (.K [223] 19 (.A 233832448 [3,5,7,229,2239] (.A 467664896 [3,7,37] (.A 935329792 [3,5,7,17,233] .T))) (.A 129989632 [2239] (.A 233803903 [3,7,229] (.K [223,8191] 7 (.A 467607808 [3,5,7,37] .T) (.A 259979264 [3,13] (.A 519958528 [3,5,7,31,37] .T))))))))))))
private def cert36: Cert := (.A 20366360576 [3,5] .T)
private def cert37: Cert := (.A 16638672896 [3,5,7,17] .T)
private def cert38: Cert := (.A 10183180288 [3,5,7,17] (.A 20366360576 [3,5] .T))
private def cert39: Cert := (.A 8589934592 [3,5,7,17] (.A 17179869184 [3,5] .T))
private def cert40: Cert := (.A 10183180288 [3,5,7,17] .T)
private def cert41: Cert := (.A 8589866752 [3,5,17] .T)
private def cert42: Cert := (.A 10183180288 [3,5,7] .T)
private def cert43: Cert := (.A 8589934592 [3,5,7] .T)
private def cert44: Cert := (.A 8319336448 [5] .T)
private def cert45: Cert := (.A 7481724928 [5] .T)
private def cert46: Cert := (.A 467607808 [3,5,37] (.A 935215616 [3,5,233] (.A 1073733343 [5] (.K [33554167] 5 (.A 2147466688 [3,5,47] (.A 2147483647 [17] (.K [] 31 (.A 4159668223 [3] (.K [126943] 15 (.A 5091590143 [3,9241] (.K [155383] 15 (.A 10183180288 [3,5,7,17] cert36) (.A 8319336448 [5] cert37))) (.A 4294967296 [3,9241] (.A 5091590143 [] (.K [155383] 15 cert38 cert39))))) (.A 4159668223 [3] (.K [126943] 15 (.A 5091590143 [3] (.K [155383] 15 (.A 10183180288 [5,7,17] .T) (.A 8319336448 [5] .T))) (.A 4294933376 [3] (.A 5091590143 [3] (.K [155383] 15 cert40 cert41)))))))) (.A 1870431232 [3,5,47] (.A 2147483647 [3,17] (.K [] 31 (.A 4159668223 [3] (.K [126943] 15 (.A 5091590143 [3,5,9241] (.K [155383] 15 (.A 10183180288 [3,5,7] .T) (.A 8319336448 [5] .T))) (.A 4294967296 [3,5,9241] (.A 5091590143 [] (.K [155383] 15 cert42 cert43))))) (.A 3740862464 [3] (.A 4159668223 [] (.K [126943] 15 (.A 5091590143 [3,5] (.K [155383] 15 .T cert44)) (.A 5091590143 [3,5] (.K [155383] 15 .T cert45))))))))))))
private def cert47: Cert := (.A 10183180288 [3,5,7,17] .T)
private def cert48: Cert := (.A 8589934592 [3,5,7,17] .T)
private def cert49: Cert := (.A 10183180288 [3,5,7,17] .T)
private def cert50: Cert := (.A 8589866752 [3,5,7,17] .T)
private def cert51: Cert := (.A 10183180288 [2,3,5,7] .T)
private def cert52: Cert := (.A 8589934592 [2,3,5,7] .T)
private def cert53: Cert := (.A 8319336448 [2,3,5,7] .T)
private def cert54: Cert := (.A 519958528 [3,5,7,31,37] (.A 1039917056 [3,5,233] (.A 1073733343 [19] (.K [33554167] 5 (.A 1108813087 [3] (.K [223,155383] 5 (.A 2147483647 [3,5,17,4021] (.K [] 31 (.A 4294967296 [3,7,9241,33601] (.A 8589934592 [3,5,7,17] (.A 17179869184 [3,5,7] .T))) (.A 2217626176 [7] (.A 4435252352 [3,33601] (.A 8870504704 [3,5,7,17] .T))))) (.A 2147466688 [2,3,5,13,4021] (.A 2147483647 [17] (.K [] 31 (.A 4294967296 [2,3,5,13,9241,33601] (.A 5091590143 [3,19379] (.K [155383] 15 cert47 cert48))) (.A 4294933376 [2,3,5,13,33601] (.A 5091590143 [3,19379] (.K [155383] 15 cert49 cert50)))))))) (.A 1108813087 [3] (.K [223,155383] 5 (.A 2147483647 [3,17,4021] (.K [] 31 (.A 4294967296 [3,5,7,9241,33601] (.A 8589934592 [3,5,7] .T)) (.A 2217626176 [7] (.A 4435252352 [3,5,33601] (.A 8870504704 [3,5,7] .T))))) (.A 2079834112 [2,3,5,13,4021] (.A 2147483647 [3,17] (.K [] 31 (.A 4294967296 [2,3,5,13,9241,33601] (.A 5091590143 [3,19379] (.K [155383] 15 cert51 cert52))) (.A 4159668224 [2,3,5,13] (.A 5091590143 [3,5,19379,33601] (.K [155383] 15 .T cert53))))))))))))
private def cert55: Cert := (.A 4294967296 [3,5,9241,33601] .T)
private def cert56: Cert := (.A 4294933504 [5,33601] .T)
private def cert57: Cert := (.A 268433344 [5,7] (.A 536866688 [3,5,31,37] (.A 1073733343 [2,3,5,7,19,233] (.K [33554167] 5 (.A 1108813087 [3] (.K [223,155383] 5 (.A 2147483647 [3,5,17] (.K [] 31 (.A 4159668223 [3,7] (.K [126943] 15 .T (.A 4294967296 [3,9241,33601] .T))) (.A 2217626176 [7] (.A 4159668223 [3] (.K [126943] 15 .T (.A 4435252352 [3,33601] .T)))))) (.A 2147466688 [2,3,5,13] (.A 2147483647 [17] (.K [] 31 (.A 4159668223 [2,3,5,13,197] (.K [126943] 15 .T (.A 4294967296 [3,9241,33601] .T))) (.A 4159668223 [2,3,5,13,197] (.K [126943] 15 .T (.A 4294933376 [3,33601] .T)))))))) (.A 1073733376 [] (.A 1108813087 [3] (.K [223,155383] 5 (.A 2147483647 [3,5,17] (.K [] 31 (.A 4159668223 [3,7] (.K [126943] 15 .T (.A 4294967296 [3,5,9241,33601] .T))) (.A 2217626176 [7] .T))) (.A 2147466752 [2,3,5,13] (.A 2147483647 [17] (.K [] 31 (.A 4159668223 [2,3,5,13,197] (.K [126943] 15 .T cert55)) (.A 4159668223 [2,3,5,13,197] (.K [126943] 15 .T cert56))))))))))))
private def cert58: Cert := (.A 1039917056 [3,5,7,17,233] .T)
private def cert59: Cert := (.A 935329792 [3,5,7,17,233] .T)
private def cert60: Cert := (.K [126943] 11 (.A 519958528 [3,5,37] .T) (.A 467607808 [3,5,37] .T))
private def cert61: Cert := (.K [126943] 11 (.A 519958528 [3,5,7,31,37] .T) (.A 268434944 [3,7] (.A 536869888 [3,5,7,31,37] .T)))
private def cert62: Cert := (.A 268433344 [5,7] .T)
private def cert63: Cert := (.K [126943] 11 .T (.A 268433408 [3,7] .T))
private def cert64: Cert := (.A 16777183 [] (.K [524287] 5 (.A 33554167 [2,3,5,7] (.K [4194271] 3 (.A 67108336 [2,3,5,11,17,31,59] (.A 116916223 [3,5,23] (.K [223] 19 .U (.A 134216672 [3] (.A 233803903 [3,7,19,3041] (.K [223,8191] 7 (.A 259979263 [] (.K [126943] 11 .U cert46)) (.A 259979263 [3] (.K [126943] 11 cert54 cert57)))))))) (.A 33554368 [5] (.A 67108736 [2,3,5,11,31,59] (.A 116916223 [3,5,23] (.K [223] 19 (.A 233832448 [3,5,7,19,229] (.A 259979263 [] (.K [126943] 11 (.A 519958528 [3,5,7,37] cert58) (.A 467664896 [3,7,37] cert59)))) (.A 134217472 [3,19,229] (.A 233803903 [3,7,3041] (.K [223,8191] 7 (.A 259979263 [] cert60) (.A 259979263 [3] cert61)))))))))) (.A 33554167 [2,3,5,7] (.K [4194271] 3 (.A 67108336 [2,3,5,11,17,31,59] (.A 116916223 [2,3,5,23] (.K [223] 19 (.A 233832448 [3,5,7] (.A 259979263 [] (.K [126943] 11 (.A 519958528 [3,5,7,37] .T) (.A 467664896 [3,5,7,37] .T)))) (.A 134216672 [3] (.A 233803903 [3,7,3041] (.K [223,8191] 7 .T (.A 259979263 [3,13] (.K [126943] 11 .T cert62)))))))) (.A 33554176 [] (.A 67108352 [2,3,5,11,31,59] (.A 116916223 [2,3,5,23] (.K [223] 19 (.A 233832448 [3,5,7,229] .T) (.A 134216704 [3,229] (.A 233803903 [3,7,3041] (.K [223,8191] 7 .T (.A 259979263 [3,13] cert63))))))))))))
private def cert65: Cert := (.A 16777183 [71,1531] (.K [524287] 5 (.A 33554368 [2,3,5,7] (.A 67108351 [2,3,5,11,31] (.K [131071] 9 (.A 116916223 [3,5,23] (.K [223] 19 .T (.A 134216704 [3,31,2239] .T))) (.A 67108736 [3] (.A 116916223 [3,5,23] (.K [223] 19 .T (.A 134217472 [3,19,2239] .T))))))) (.A 32497408 [2,3,5,7] (.A 64994816 [2,3,5,31] .T))))
private def cert66: Cert := (.A 16777183 [71,1531] (.K [524287] 5 (.A 33554368 [2,3,5,7] (.A 67108351 [2,3,5,11,31,59] (.K [131071] 9 .T (.A 67108736 [3] .T)))) (.A 16777216 [3] (.A 33554432 [2,3,5,7,31] (.A 67108351 [2,3,5,11,59] (.K [131071] 9 .T (.A 67108864 [3,5] .T)))))))
private def cert67: Cert := (.A 1048447 [3,211] (.K [8191] 7 .U (.A 1048573 [13] (.K [524287] 1 .U (.A 1048576 [3] (.A 2097152 [2,3,5,7,89] (.A 4194271 [3,5,7] (.K [131071] 5 (.A 8388544 [3,5,7,17] (.A 16248703 [3,37,47] (.K [126943] 7 (.A 16777183 [3,1531] cert35) (.A 16777088 [3,1531] cert64)))) (.A 4194304 [3,5] (.A 8388608 [3,5,17,47] (.A 16248703 [3,37] (.K [126943] 7 cert65 cert66))))))))))))
private def cert68: Cert := (.A 33554167 [2,3,5,7] (.K [4194271] 3 .T (.A 33554176 [] .T)))
private def cert69: Cert := (.A 33550304 [2,3,5,7,71] .T)
private def cert70: Cert := (.A 16777088 [3] .T)
private def cert71: Cert := (.A 16775168 [3] .T)
private def cert72: Cert := (.A 621536 [3] (.A 1048447 [3,211] (.K [8191] 7 (.A 2096893 [3,5,13,89] (.K [1048447] 1 (.A 4193788 [3,5,7] (.A 4194271 [] (.K [131071] 5 (.A 8388544 [3,5,7,17] (.A 16248703 [3,47] (.K [126943] 7 (.A 32497408 [3,5,7] .T) (.A 16777088 [3,7] cert68)))) (.A 8387576 [3,5,17] (.A 16248703 [3,47] (.K [126943] 7 (.A 32497408 [2,3,5,7,71] .T) (.A 16775152 [7] cert69))))))) (.A 2096896 [] (.A 4193792 [3,5,7] (.A 4194271 [] (.K [131071] 5 (.A 8388544 [3,5,7,17] (.A 16248703 [3,47] (.K [126943] 7 .T cert70))) (.A 8387584 [3,5,17] (.A 16248703 [3,47] (.K [126943] 7 .T cert71))))))))) (.A 1243072 [3,13,89] (.A 2486144 [2,3,5,7] (.A 4194271 [3,5,7] (.K [131071] 5 (.A 8388544 [3,5,7,17] .T) (.A 4972288 [3,5] (.A 9944576 [3,17,47] .T)))))))))
private def cert73: Cert := (.A 1272905728 [3,5,17,29,43] (.A 2079833983 [3] (.K [16248703] 7 (.A 2147477503 [3] (.K [1048573] 11 (.A 2147483647 [] (.K [] 31 (.A 4294967296 [3,5,37,9241] .T) (.A 4294955008 [3,5,37] .T))) (.A 2147483647 [] (.K [] 31 (.A 4294967296 [3,5,37,9241] .T) (.A 4159667968 [3,5] .T))))) (.A 2147477503 [3] (.K [1048573] 11 (.A 2147483647 [] (.K [] 31 (.A 4294967296 [3,5,37,9241] .T) (.A 4294955008 [3,5,37] .T))) (.A 2147483647 [] (.K [] 31 (.A 4294967296 [3,5,37,9241] .T) (.A 2545811456 [3] .T))))))))
private def cert74: Cert := (.A 1073733616 [3,17,29,43] (.A 2079833983 [3] (.K [16248703] 7 (.A 2147477503 [3] (.K [1048573] 11 (.A 2147483647 [] (.K [] 31 (.A 4294967296 [3,5,37,9241] .T) (.A 4294955008 [5,37] .T))) (.A 2147483647 [] (.K [] 31 (.A 4294967296 [3,5,37,9241] .T) (.A 4159667968 [5] .T))))) (.A 2147467232 [3] (.A 2147477503 [] (.K [1048573] 11 (.A 2147483647 [] (.K [] 31 (.A 4294967296 [3,5,37,9241] .T) (.A 4294955008 [3,5,37] .T))) (.A 2147483647 [] (.K [] 31 (.A 4294967296 [3,5,37,9241] .T) (.A 4294934464 [3,5,37] .T)))))))))
private def cert75: Cert := (.A 1272905728 [3,5,17,43] (.A 2079833983 [3] (.K [16248703] 7 .T (.A 2147477503 [3,7] (.K [1048573] 11 .T (.A 2147483647 [] (.K [] 31 .T (.A 2545811456 [3] .T))))))))
private def cert76: Cert := (.A 935329792 [17] (.A 1870659584 [3,43] .T))
private def cert77: Cert := (.A 1108820224 [3,19,29,43] .T)
private def cert78: Cert := (.A 636452863 [] (.K [19423] 15 (.A 1272905728 [3,5,13,29,43] .T) (.A 1073733616 [3,13,29,43] .T)))
private def cert79: Cert := (.K [223,19423] 7 (.A 1108820224 [3,19,43] .T) (.A 636452863 [] (.K [19423] 15 (.A 1272905728 [3,5,13,43] .T) (.A 1073733632 [3,13,43] .T))))
private def cert80: Cert := (.A 32497408 [2,3,5,71,1447] (.A 64994816 [3,5,31,97,2693] (.A 67108351 [29] (.K [131071] 9 (.A 116916223 [2,3] (.K [223] 19 (.A 233832448 [3,5,7,13,31,2239] (.A 467664896 [3,17] (.A 536866807 [3,5] (.K [67108351] 3 (.A 636452863 [5,233] (.K [19423] 15 cert73 cert74)) (.A 636452863 [5,233] (.K [19423] 15 cert75 cert76)))))) (.A 134216704 [3,31,2239] (.A 268433408 [2,3,5,7,13,17] (.A 536866807 [3,5,17] (.K [67108351] 3 (.A 554410111 [5,233] (.K [223,19423] 7 cert77 cert78)) (.A 536866816 [] (.A 554410111 [5,233] cert79)))))))) (.A 116916223 [2,3] (.K [223] 19 (.A 233832448 [3,5,7,13,2239] (.A 467664896 [3,11,17] (.A 636452863 [3,5,233] (.K [19423] 15 .T (.A 935329792 [17] .T))))) (.A 129989632 [2239] (.A 259979264 [2,3,5,7,11,13] (.A 519958528 [3,5,11,17] .T)))))))))
private def cert81: Cert := (.A 16777184 [3,71,1447] (.A 33554368 [2,3,5] (.A 67108351 [3,5,29,31,59,97,2693] (.K [131071] 9 (.A 116916223 [2,3] (.K [223] 19 (.A 233832448 [3,5,7,13,31] .T) (.A 134216704 [3,31] (.A 259979263 [2,3,5,7,13,3041] (.K [126943] 11 .T (.A 268433408 [3,17] .T)))))) (.A 67108736 [3] (.A 116916223 [2,3] (.K [223] 19 (.A 233832448 [3,5,7,13] .T) (.A 134217472 [3,13] (.A 259979263 [2,3,5,7,11,3041] (.K [126943] 11 .T (.A 268434944 [3,11,17] .T)))))))))))
private def cert82: Cert := (.A 16777183 [3,1447] (.K [524287] 5 (.A 17325313 [3] (.K [8662657] 1 (.A 33554167 [3,5] (.K [4194271] 3 .T (.A 34650628 [5,31] .T))) (.A 33554167 [3,5] (.K [4194271] 3 .T (.A 33554368 [5] .T))))) (.A 17325313 [3] (.K [8662657] 1 (.A 33554167 [3,5] (.K [4194271] 3 .T (.A 34650628 [3,5,31] .T))) (.A 32497408 [5] .T)))))
private def cert83: Cert := (.A 16777183 [3,1447] (.K [524287] 5 (.A 17325313 [3] (.K [8662657] 1 (.A 33554167 [3] (.K [4194271] 3 .T (.A 34650628 [5,31] .T))) (.A 33554167 [3] (.K [4194271] 3 .T (.A 33554368 [5] .T))))) (.A 17325313 [3] (.K [8662657] 1 (.A 33554167 [3] (.K [4194271] 3 .T (.A 34650628 [3,5,31] .T))) (.A 17325316 [] (.A 33554167 [3] (.K [4194271] 3 .T (.A 34650632 [3,31] .T))))))))
private def cert84: Cert := (.A 16777183 [3,1447] (.K [524287] 5 (.A 33554167 [3,5] (.K [4194271] 3 .T (.A 33554368 [5] .T))) (.A 32497408 [3,5] .T)))
private def cert85: Cert := (.A 16777088 [3,1447] (.A 16777183 [] (.K [524287] 5 (.A 33554167 [2,3,5] (.K [4194271] 3 .T (.A 33554368 [5] .T))) (.A 33554167 [2,3,5] (.K [4194271] 3 .T (.A 33554176 [] .T))))))
private def cert86: Cert := (.K [126943] 7 .T (.A 16777183 [71,1447] (.K [524287] 5 .T (.A 17325313 [3] (.K [8662657] 1 .T (.A 17325316 [] .T))))))
private def cert87: Cert := (.K [126943] 7 .T (.A 16777183 [71,1447] (.K [524287] 5 .T (.A 16777216 [3] .T))))
private def cert88: Cert := (.K [] 19 (.A 1048573 [3,5,13,17,211] (.K [524287] 1 (.A 2097148 [3,5] (.A 4194271 [3,5,7,11,41] (.K [131071] 5 .U (.A 4194296 [3] (.A 8388592 [2,3,7,17] (.A 8662657 [47] (.K [223,19423] 1 .U (.A 16248703 [3,5] (.K [126943] 7 cert80 cert81))))))))) (.A 1048576 [3] (.A 2097152 [3,5,7] (.A 4194271 [3,5,11,41] (.K [131071] 5 (.A 8388544 [2,3,5,7,17] (.A 8662657 [3,47] (.K [223,19423] 1 (.A 16248703 [] (.K [126943] 7 cert82 cert83)) (.A 16248703 [3,5] (.K [126943] 7 cert84 cert85))))) (.A 4194304 [3,5] (.A 8388608 [2,3,17,47] (.A 8662657 [] (.K [223,19423] 1 (.A 16248703 [] cert86) (.A 16248703 [3,5] cert87))))))))))) (.A 1048444 [3,5,17,211] (.A 2096888 [3,5,13] (.A 4193776 [3,5,7,11,41] (.A 4194271 [] (.K [131071] 5 (.A 8388544 [2,3,7,17] .T) (.A 8387552 [2,3,17] .T)))))))
private def cert89: Cert := (.A 16777088 [3] .T)
private def cert90: Cert := (.A 524287 [3] (.K [] 19 (.A 1048573 [3,5,13,211] (.K [524287] 1 (.A 2097148 [3,5,13] (.A 4194271 [3,5,7,11] (.K [131071] 5 (.A 8388544 [2,3,7,17,137] (.A 8662657 [7,47] (.K [223,19423] 1 .T (.A 16248703 [3,5] (.K [126943] 7 .T cert89))))) (.A 4194296 [3] (.A 8388592 [2,3,7,17,137] .T))))) (.A 1048576 [3] (.A 2097152 [3,5,7,13] (.A 4194271 [3,5,11] (.K [131071] 5 (.A 8388544 [2,3,5,7,17,137] .T) (.A 4194304 [3,5] (.A 8388608 [2,3,17,47,137] .T)))))))) (.A 1048448 [3,5,211] (.A 2096896 [3,5,13] (.A 4193792 [3,5,7,11] .T)))))
private def cert91: Cert := (.A 1048447 [3,5,211] (.K [8191] 7 (.A 1048573 [13] (.K [524287] 1 (.A 2096893 [3,5] (.K [1048447] 1 (.A 4193788 [3,5,7,11] .T) (.A 2097148 [3,5] (.A 4194271 [3,5,7,11] (.K [131071] 5 .T (.A 4194296 [3] .T)))))) (.A 2096893 [3,5] (.K [1048447] 1 (.A 4193788 [3,5,7,11] .T) (.A 2096896 [] (.A 4193792 [3,5,7,11] .T)))))) (.A 1048573 [13] (.K [524287] 1 (.A 2097148 [2,3,5] (.A 4194271 [3,5,7,11] (.K [131071] 5 .T (.A 4194296 [3] .T)))) (.A 1048576 [3] (.A 2097152 [2,3,5,7] .T))))))
private def cert92: Cert := (.A 524288 [] (.A 1048447 [3,5,211] (.K [8191] 7 (.A 2096893 [3,5,13] (.K [1048447] 1 .T (.A 2096896 [] .T))) (.A 1048576 [3,13] (.A 2097152 [2,3,5,7] .T)))))
private def cert93: Cert := (.K [] 19 (.A 1048573 [3,17,211] (.K [524287] 1 (.A 2097148 [3,5,89] (.A 4194296 [3,5,7,41] (.A 8388592 [3,5,7,17] (.A 16248703 [3,47] (.K [126943] 7 .T (.A 16777184 [3,1447] .T)))))) (.A 1048576 [3] (.A 2097152 [3,5,7,89] (.A 4194304 [3,5,41] (.A 8388608 [3,5,17,47] .T)))))) (.A 1048444 [3,17,211] (.A 2096888 [3,5,89] (.A 4193776 [3,5,7,41] .T))))
private def cert94: Cert := (.A 524287 [] (.K [] 19 (.A 1048573 [3,211] (.K [524287] 1 (.A 2097148 [3,5,13,89] (.A 4194296 [3,5,7] (.A 8388592 [3,5,7,17,137] .T))) (.A 1048576 [3] (.A 2097152 [3,5,7,13,89] (.A 4194304 [3,5] .T))))) (.A 1048448 [3,211] (.A 2096896 [3,5,13,89] .T))))
private def cert95: Cert := (.A 1048447 [3,211] (.K [8191] 7 (.A 1048573 [] (.K [524287] 1 (.A 2096893 [3,5,89] (.K [1048447] 1 (.A 4193788 [3,5,7] .T) (.A 2097148 [5] (.A 4194296 [3,5,7] .T)))) (.A 2096893 [3,5,89] (.K [1048447] 1 .T (.A 2096896 [] .T))))) (.A 1048573 [] (.K [524287] 1 (.A 2097148 [2,3,5,89] .T) (.A 1048576 [3] (.A 2097152 [2,3,5,7,89] .T))))))
private def cert96: Cert := (.A 621536 [3] (.A 1048447 [3,211] (.K [8191] 7 (.A 2096893 [3,5,89] (.K [1048447] 1 .T (.A 2096896 [] .T))) (.A 1243072 [3,89] .T))))
private def cert97: Cert := (.A 524287 [] (.K [] 19 (.A 1048573 [3,5,17,211] (.K [524287] 1 (.A 2097148 [3,5] .T) (.A 1048576 [3] (.A 2097152 [3,5,7] .T)))) (.A 1048444 [3,5,17,211] (.A 2096888 [3,5] .T))))
private def cert98: Cert := (.A 524224 [] (.A 524287 [] (.K [] 19 (.A 1048573 [3,5,211] (.K [524287] 1 (.A 2097148 [3,5,13] .T) (.A 1048576 [3] (.A 2097152 [3,5,7,13] .T)))) (.A 1048448 [3,5,211] .T))))
private def cert99: Cert := (.K [] 19 (.A 1048447 [3,5,211] (.K [8191] 7 .T (.A 1048573 [] (.K [524287] 1 .T (.A 1048576 [3] .T))))) (.A 1015552 [3,5,211] .T))
private def cert100: Cert := (.K [14154247] 1 .T (.A 28308496 [] .T))
private def cert101: Cert := (.A 33554167 [3,7] (.K [4194271] 3 .T (.A 33554176 [] .T)))
private def cert102: Cert := (.K [2031103] 3 (.A 32497648 [3,5,7,1447] .T) (.A 16777088 [3,1447] (.A 33554167 [3,5,7] (.K [4194271] 3 .T (.A 33554176 [] .T)))))
private def cert103: Cert := (.K [2031103] 3 .T (.A 16248832 [] .T))
private def cert104: Cert := (.A 14154256 [3,7,47,197] .T)
private def cert105: Cert := (.A 8388544 [3,5,7,17] (.A 16777088 [3,7,47,1447] .T))
private def cert106: Cert := (.K [223,3967] 3 (.A 14154256 [3,7,47,197] .T) (.A 8388592 [3,5,7,17] (.A 16777184 [3,47,71,1447] .T)))
private def cert107: Cert := (.A 16248823 [3,47] (.K [2031103] 3 .T (.A 16777088 [3,1447] .T)))
private def cert108: Cert := (.K [223,3967] 3 .T (.A 8388544 [3,5,7,17] .T))
private def cert109: Cert := (.A 7077127 [5] (.K [223,3967] 3 .T (.A 8388608 [3,5,17,47] .T)))
private def cert110: Cert := (.K [] 19 (.A 1048573 [2,3,13,17] (.K [524287] 1 (.A 1769281 [3,89] (.K [223,3967] 1 (.A 3538564 [3,5,7,13] (.A 4194271 [41] (.K [131071] 5 (.A 8388544 [3,5,7] (.A 14154247 [3,7,47] (.K [1769281] 3 (.A 28308493 [3,7,1447] cert100) (.A 16777088 [3,1447] cert101)))) (.A 7077128 [3,5] (.A 14154247 [3,7,47] (.K [1769281] 3 .T (.A 14154256 [] .T))))))) (.A 2031103 [5] (.K [3967] 9 (.A 4062208 [3,5,7] (.A 4194271 [41] (.K [131071] 5 (.A 8388544 [3,5,7,17] (.A 16248823 [3,7,47] cert102)) (.A 8124416 [3,5,17] (.A 16248823 [3,7,47] cert103))))) (.A 2097148 [3,5] (.A 4194271 [3,7,41] (.K [131071] 5 (.A 7077127 [3,5] (.K [223,3967] 3 cert104 cert105)) (.A 4194296 [3] (.A 7077127 [3,5] cert106))))))))) (.A 1048576 [3] (.A 1769281 [89] (.K [223,3967] 1 (.A 3538564 [3,7,13] (.A 4194271 [41] (.K [131071] 5 (.A 8388544 [3,5,7] .T) (.A 7077128 [3,5] .T)))) (.A 2031103 [5] (.K [3967] 9 (.A 4062208 [3,5,7] (.A 4194271 [41] (.K [131071] 5 (.A 8388544 [3,5,7,17] cert107) (.A 8124416 [3,5,17] .T)))) (.A 2097152 [3,7] (.A 4194271 [3,41] (.K [131071] 5 (.A 7077127 [3,5] cert108) (.A 4194304 [3,5] cert109))))))))))) (.A 1048444 [2,3,17] (.A 1769281 [3,13,89] (.K [223,3967] 1 (.A 3538564 [3,7,13] .T) (.A 2031103 [5] (.K [3967] 9 (.A 4062208 [3,5,7] .T) (.A 2096888 [3] (.A 4193776 [3,7,41] .T))))))))
private def cert111: Cert := (.K [223,3967] 3 .T (.A 8388544 [5,7,17,137] .T))
private def cert112: Cert := (.A 7077127 [3,5] (.K [223,3967] 3 .T (.A 8388592 [3,5,7,17,137] .T)))
private def cert113: Cert := (.A 8124416 [3,5,17] .T)
private def cert114: Cert := (.A 4194304 [3,5] .T)
private def cert115: Cert := (.A 524287 [3] (.K [] 19 (.A 1048573 [2,3,13] (.K [524287] 1 (.A 1769281 [3,89] (.K [223,3967] 1 (.A 3538564 [3,5,7,13] (.A 4194271 [3] (.K [131071] 5 (.A 8388544 [3,5,7,137] .T) (.A 7077128 [3,5] .T)))) (.A 2031103 [5] (.K [3967] 9 (.A 4062208 [3,5,7,13] (.A 4194271 [3] (.K [131071] 5 (.A 8388544 [3,5,7,17,137] .T) (.A 8124416 [3,5,17] .T)))) (.A 2097148 [3,5,13] (.A 4194271 [3,7] (.K [131071] 5 (.A 7077127 [3,5] cert111) (.A 4194296 [3] cert112)))))))) (.A 1048576 [3] (.A 1769281 [89] (.K [223,3967] 1 (.A 3538564 [3,7,13] .T) (.A 2031103 [5] (.K [3967] 9 (.A 4062208 [3,5,7,13] (.A 4194271 [3] (.K [131071] 5 .T cert113))) (.A 2097152 [3,7,13] (.A 4194271 [3] (.K [131071] 5 .T cert114)))))))))) (.A 1048448 [2,3] (.A 1769281 [3,13,89] (.K [223,3967] 1 (.A 3538564 [3,7,13] .T) (.A 2031103 [5] (.K [3967] 9 (.A 4062208 [3,5,7,13] .T) (.A 2096896 [13] (.A 4193792 [3,7] .T)))))))))
private def cert116: Cert := (.K [131071] 5 .T (.A 4194296 [3] .T))
private def cert117: Cert := (.A 1048447 [2,3] (.K [8191] 7 (.A 1048573 [13] (.K [524287] 1 (.A 1769281 [3,89] (.K [223,3967] 1 (.A 2096893 [] (.K [1048447] 1 (.A 4193788 [3,5,7,13] .T) (.A 3538564 [3,5,7,13] .T))) (.A 2031103 [5] (.K [3967] 9 (.A 2096893 [] (.K [1048447] 1 (.A 4193788 [3,5,7] .T) (.A 4062208 [3,5,7] .T))) (.A 2096893 [] (.K [1048447] 1 (.A 4193788 [3,5,7] .T) (.A 2097148 [3,5] (.A 4194271 [3,7] cert116)))))))) (.A 1769281 [3,89] (.K [223,3967] 1 (.A 2096893 [] (.K [1048447] 1 .T (.A 3538564 [3,7,13] .T))) (.A 2031103 [5] (.K [3967] 9 (.A 2096893 [] (.K [1048447] 1 (.A 4193788 [3,5,7] .T) (.A 4062208 [3,5,7] .T))) (.A 2096893 [] (.K [1048447] 1 (.A 4193788 [3,5,7] .T) (.A 2096896 [] (.A 4193792 [3,7] .T)))))))))) (.A 1048573 [13] (.K [524287] 1 (.A 1769281 [3,89] (.K [223,3967] 1 (.A 3538564 [3,5,7,13] .T) (.A 2031103 [2,5] (.K [3967] 9 (.A 4062208 [3,5,7] .T) (.A 2097148 [3,5] (.A 4194271 [3,5,7] (.K [131071] 5 .T (.A 4194296 [3] .T)))))))) (.A 1048576 [3] (.A 1769281 [89] (.K [223,3967] 1 .T (.A 2031103 [2,5] (.K [3967] 9 .T (.A 2097152 [3,7] .T))))))))))
private def cert118: Cert := (.A 621536 [3] (.A 1048447 [2,3] (.K [8191] 7 (.A 1769281 [3,13,89] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2096893 [] (.K [1048447] 1 .T (.A 2096896 [] .T))))))) (.A 1243072 [3,13,89] .T))))
private def cert119: Cert := (.K [] 19 (.A 1048573 [2,3,5,13,17] (.K [524287] 1 (.A 1769281 [3] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2097148 [3,5] .T))))) (.A 1048576 [3] (.A 1769281 [3] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2097152 [3,7] .T)))))))) (.A 1048444 [2,3,5,17] (.A 1769281 [3,13] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2096888 [3] .T)))))))
private def cert120: Cert := (.A 524287 [3] (.K [] 19 (.A 1048573 [2,3,5,13] (.K [524287] 1 (.A 1769281 [3] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2097148 [3,5,13] .T))))) (.A 1048576 [3] (.A 1769281 [3] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2097152 [3,7,13] .T)))))))) (.A 1048448 [2,3,5] (.A 1769281 [3,13] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2096896 [13] .T))))))))
private def cert121: Cert := (.A 1048447 [2,3,5] (.K [8191] 7 (.A 1048573 [13] (.K [524287] 1 (.A 1769281 [3] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2096893 [] (.K [1048447] 1 .T (.A 2097148 [3,5] .T))))))) (.A 1769281 [3] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2096893 [] (.K [1048447] 1 .T (.A 2096896 [] .T))))))))) (.A 1048573 [13] (.K [524287] 1 (.A 1769281 [3] (.K [223,3967] 1 .T (.A 2031103 [2,5] (.K [3967] 9 .T (.A 2097148 [3,5] .T))))) (.A 1048576 [3] .T)))))
private def cert122: Cert := (.A 524288 [] (.A 1048447 [2,3,5] (.K [8191] 7 .T (.A 1048576 [3,13] .T))))
private def cert123: Cert := (.K [] 19 (.A 1048573 [2,3,17] (.K [524287] 1 (.A 1769281 [3,89] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2097148 [3,5] .T))))) (.A 1048576 [3] (.A 1769281 [89] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2097152 [3,7] .T)))))))) (.A 1048444 [2,3,17] .T))
private def cert124: Cert := (.A 524287 [] (.K [] 19 (.A 1048573 [2,3] (.K [524287] 1 (.A 1769281 [3,89] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2097148 [5,13] .T))))) (.A 1048576 [3] .T))) (.A 1048448 [2,3] .T)))
private def cert125: Cert := (.A 1048447 [2,3] (.K [8191] 7 .T (.A 1048573 [] (.K [524287] 1 .T (.A 1048576 [3] .T)))))
private def cert126: Cert := (.A 621536 [3] .T)
private def cert127: Cert := (.A 524287 [] (.K [] 19 (.A 1048573 [2,3,5,17] (.K [524287] 1 .T (.A 1048576 [3] .T))) (.A 1048444 [2,3,5,17] .T)))
private def cert128: Cert := (.A 524224 [] (.A 524287 [] (.K [] 19 (.A 1048573 [2,3,5] (.K [524287] 1 .T (.A 1048576 [3] .T))) (.A 1048448 [2,3,5] .T))))
private def cert129: Cert := (.K [] 19 .T (.A 621568 [5] .T))
private def cert130: Cert := (.A 77696 [3,7] (.A 126943 [5] (.K [3967] 5 (.A 131071 [3] (.K [] 17 (.A 155383 [] (.K [19423] 3 (.A 262111 [3,5] (.K [8191] 5 .U (.A 310768 [3,5,11] (.A 524287 [3,13] (.K [] 19 cert67 cert72))))) (.A 262111 [3,5] (.K [8191] 5 (.A 524221 [3,11,13] (.K [262111] 1 (.A 524287 [3] cert88) (.A 524224 [] cert90))) (.A 262144 [3,11] (.A 524287 [3,13] (.K [] 19 cert91 cert92))))))) (.A 155383 [] (.K [19423] 3 (.A 262111 [3,5] (.K [8191] 5 (.A 524221 [3,5,13] (.K [262111] 1 (.A 524287 [] cert93) (.A 524224 [] cert94))) (.A 310768 [3,5] (.A 524287 [3,13] (.K [] 19 cert95 cert96))))) (.A 253888 [3,5] (.A 262111 [] (.K [8191] 5 (.A 524221 [3,13] (.K [262111] 1 cert97 cert98)) (.A 507776 [3,13] (.A 524287 [3] cert99))))))))) (.A 131071 [3] (.K [] 17 (.A 155383 [] (.K [19423] 3 (.A 262111 [3] (.K [8191] 5 (.A 524221 [3,5,11,13] (.K [262111] 1 (.A 524287 [3] cert110) (.A 524224 [] cert115))) (.A 310768 [3,5,11] (.A 524287 [3,5,13] (.K [] 19 cert117 cert118))))) (.A 262111 [3] (.K [8191] 5 (.A 524221 [3,5,11,13] (.K [262111] 1 (.A 524287 [3] cert119) (.A 524224 [] cert120))) (.A 262144 [3,11] (.A 524287 [3,5,13] (.K [] 19 cert121 cert122))))))) (.A 155383 [] (.K [19423] 3 (.A 262111 [3] (.K [8191] 5 (.A 524221 [3,5,13] (.K [262111] 1 (.A 524287 [] cert123) (.A 524224 [] cert124))) (.A 310768 [3,5] (.A 524287 [3,5,13] (.K [] 19 cert125 cert126))))) (.A 155392 [] (.A 262111 [3] (.K [8191] 5 (.A 524221 [3,5,13] (.K [262111] 1 cert127 cert128)) (.A 310784 [3] (.A 524287 [3,5,13] cert129))))))))))))
private def cert131: Cert := (.A 65536 [3,7] (.A 126943 [5] (.K [3967] 5 (.A 131071 [3] (.K [] 17 (.A 262111 [2,3,5] (.K [8191] 5 .T (.A 262144 [3,11] .T))) (.A 253888 [2,3,5] .T))) (.A 131071 [3] (.K [] 17 (.A 262111 [2,3] (.K [8191] 5 .T (.A 262144 [3,11] .T))) (.A 131072 [] (.A 262111 [2,3] (.K [8191] 5 .T (.A 262144 [3] .T)))))))))
private def cert132: Cert := (.K [31] 11 .T (.A 65528 [3] .T))
private def cert133: Cert := (.K [31] 7 (.A 7933 [3,5] (.K [3967] 1 (.A 8191 [] (.K [] 13 .U (.A 15868 [3,5] (.A 19423 [3] (.K [607] 5 (.A 38848 [3,5,7,17] (.A 63463 [3] (.K [7933] 3 (.A 126928 [3,5] cert7) (.A 77696 [3] cert13)))) (.A 31736 [3,17] (.A 63463 [3,7] (.K [7933] 3 (.A 126928 [3,5] cert14) (.A 63472 [] cert15))))))))) (.A 7936 [] (.A 8191 [] (.K [] 13 (.A 16381 [3] (.K [8191] 1 (.A 19423 [3] (.K [607] 5 .U (.A 32764 [5,17,181] (.A 65528 [3,7] cert22)))) (.A 16384 [3] (.A 19423 [] (.K [607] 5 (.A 38848 [3,5,7,17] cert130) (.A 32768 [3,5,7,17] cert131)))))) (.A 15872 [3] (.A 19423 [3] (.K [607] 5 (.A 38848 [5,7,17] (.A 77696 [3] .T)) (.A 31744 [5,17] (.A 63488 [3,7] .T)))))))))) (.A 4864 [3,5] (.A 8191 [2,3,5] (.K [] 13 (.A 16381 [3,5,59] (.K [8191] 1 (.A 19423 [2,3] (.K [607] 5 (.A 38848 [3,5,7,17,181] (.A 63487 [3,29] (.K [31] 11 .T (.A 77696 [3] .T)))) (.A 32764 [3,17,181] (.A 37633 [7] (.K [31,607] 1 .T (.A 63487 [3,29] cert132)))))) (.A 16384 [3] (.A 19423 [2] (.K [607] 5 (.A 38848 [3,5,7,17] .T) (.A 32768 [3,7,17] .T)))))) (.A 9728 [3] (.A 19423 [2,3,5,59] (.K [607] 5 .T (.A 19456 [] .T))))))))
private def cert134: Cert := (.A 8191 [] (.K [] 13 (.A 16381 [17,71,83] (.K [8191] 1 (.A 32764 [3,181] (.A 65528 [2,3,5,7,167] .T)) (.A 16384 [3] (.A 32768 [3,7] (.A 65536 [2,3,5,7,167] .T))))) (.A 15856 [17,71,83] (.A 31712 [3] .T))))
private def cert135: Cert := (.A 8191 [] (.K [] 13 (.A 16381 [3,17,71] (.K [8191] 1 (.A 32764 [2,3,19,181] (.A 37657 [2,7] (.K [19,991] 1 .T (.A 65528 [3,5,167] .T)))) (.A 16384 [3] (.A 32768 [2,3,7,19] .T)))) (.A 14272 [17,71] (.A 28544 [2,3] .T))))
private def cert136: Cert := (.A 8191 [] (.K [] 13 (.A 16381 [3,37,71,83] (.K [8191] 1 .T (.A 16384 [3] .T))) (.A 15856 [3,37,71,83] .T)))
private def cert137: Cert := (.A 7936 [] (.A 8191 [] (.K [] 13 (.A 16381 [3,37,71] (.K [8191] 1 .T (.A 16384 [3] .T))) (.A 15872 [3,37,71] .T))))
private def cert138: Cert := (.K [3967] 1 .T (.A 7936 [] .T))
private def cert139: Cert := (.A 7933 [2,3,5] (.K [3967] 1 .T (.A 7936 [] .T)))
private def cert140: Cert := (.A 7168 [2,3,5,7] .T)
private def cert141: Cert := (.A 448 [3,5,13] (.A 607 [2,3,7] (.K [19] 5 (.A 991 [3] (.K [31] 5 .U (.A 1213 [3] (.K [607] 1 .U (.A 1216 [] (.A 1783 [] (.K [223] 3 .U (.A 2432 [3,23] (.A 3967 [3] cert133))))))))) (.A 896 [3] (.A 991 [] (.K [31] 5 (.A 1783 [3] (.K [223] 3 (.A 3568 [5,7,11,23] (.A 7136 [3] (.A 7927 [] (.K [991] 3 cert134 cert135)))) (.A 1984 [7] (.A 3968 [3,11,23] (.A 7927 [2,3,5] (.K [991] 3 cert136 cert137)))))) (.A 1783 [3,11] (.K [223] 3 (.A 3568 [3,5,11,23] (.A 3967 [] (.K [31] 7 (.A 7933 [3] cert138) (.A 7136 [3,7] .T)))) (.A 1792 [] (.A 3584 [3,11,23] (.A 3967 [] (.K [31] 7 cert139 cert140))))))))))))
private def cert142: Cert := (.K [7] 9 .T (.A 4856 [3] .T))
private def cert143: Cert := (.K [7] 9 .T (.A 3968 [3] .T))
private def cert144: Cert := (.A 256 [3,13] (.A 433 [3,5] (.K [7,31] 1 (.A 607 [7] (.K [19] 5 (.A 1213 [3,5] (.K [607] 1 (.A 2428 [3,5,23] (.A 3463 [] (.K [433] 3 (.A 6928 [3,5] .T) (.A 4856 [3] .T)))) (.A 1216 [] (.A 2432 [3,23] (.A 3463 [] (.K [433] 3 .T (.A 4864 [3,5] .T))))))) (.A 868 [5] (.A 1736 [3] .T)))) (.A 512 [3,7] (.A 607 [2,3] (.K [19] 5 (.A 991 [3,5] (.K [31] 5 (.A 1213 [3] (.K [607] 1 (.A 2428 [3,5,7,23] (.A 3583 [] cert142)) (.A 1984 [3,7] (.A 3583 [3,23] cert143)))) (.A 1213 [3] (.K [607] 1 (.A 2428 [3,5,23] .T) (.A 1216 [] (.A 2432 [3,5,23] .T)))))) (.A 991 [3,5] (.K [31] 5 (.A 1063 [3] (.K [7,19] 3 .T (.A 1984 [3,7] .T))) (.A 1024 [3] (.A 1063 [] (.K [7,19] 3 .T (.A 2048 [3,5,11,23] .T))))))))))))
private def cert145: Cert := (.A 37 [] (.K [19] 1 .U (.A 61 [5] (.K [31] 1 .U (.A 64 [3] (.A 127 [3] (.K [] 7 .U (.A 128 [] (.A 151 [2] (.K [19] 3 .U (.A 223 [2] (.K [7] 5 cert141 cert144))))))))))))
private def cert146: Cert := (.A 1777 [3,7] (.K [7,127] 1 (.A 3556 [3,11,23] .T) (.A 2048 [3,23] (.A 3583 [3,19] (.K [7] 9 .T (.A 4096 [3,17] .T))))))
private def cert147: Cert := (.A 1783 [3,7] (.K [223] 3 .T (.A 1792 [] .T)))
private def cert148: Cert := (.A 37 [] (.K [19] 1 (.A 73 [3,5] (.K [37] 1 .U (.A 76 [] (.A 127 [3] (.K [] 7 (.A 223 [3] (.K [7] 5 .U (.A 256 [3,11] (.A 512 [2,3,5,7] (.A 1024 [2,3,5,11] cert146))))) (.A 152 [3] (.A 223 [] (.K [7] 5 (.A 448 [3,5] (.A 896 [3,7] cert147)) (.A 304 [2,3,5] (.A 608 [3,7,11] .T)))))))))) (.A 40 [] (.A 80 [3,5] (.A 127 [3] (.K [] 7 (.A 151 [2] (.K [19] 3 (.A 223 [] (.K [7] 5 (.A 448 [3,5,7,11] (.A 896 [3,7] .T)) (.A 304 [3,7,11] (.A 608 [3,7] .T)))) (.A 223 [] (.K [7] 5 (.A 448 [3,5,11] .T) (.A 256 [3,11] (.A 512 [3,5,7] .T)))))) (.A 151 [2] (.K [19] 3 (.A 223 [] (.K [7] 5 .T (.A 304 [3,7] .T))) (.A 160 [] (.A 223 [] (.K [7] 5 .T (.A 320 [3,5] .T))))))))))))
private def cert149: Cert := (.A 487 [5] (.K [61] 3 (.A 976 [3,5,7] (.A 1783 [3,5] (.K [223] 3 (.A 2503 [3,23] (.K [313] 3 .T (.A 3568 [5] .T))) (.A 1952 [3] (.A 2503 [3,23] (.K [313] 3 .T (.A 3904 [3,5] .T))))))) (.A 628 [3,5,7] (.A 1256 [3,5] (.A 1783 [] (.K [223] 3 .T (.A 1951 [] (.K [61] 5 .T (.A 2503 [3,23] (.K [313] 3 .T (.A 2512 [] .T)))))))))))
private def cert150: Cert := (.A 448 [5] (.A 487 [] (.K [61] 3 (.A 976 [3,7] (.A 1783 [3,5] (.K [223] 3 .T (.A 1952 [3] .T)))) (.A 896 [3,7] (.A 1783 [3,5] (.K [223] 3 .T (.A 1792 [] .T)))))))
private def cert151: Cert := (.A 487 [2,3] (.K [61] 3 (.A 976 [2,3,5,7] (.A 1777 [3,5] (.K [7,127] 1 .T (.A 1952 [3] .T)))) (.A 628 [3,5,7] (.A 853 [] (.K [7,61] 1 .T (.A 1256 [2,3,5] .T))))))
private def cert152: Cert := (.A 316 [] (.A 487 [2,3] (.K [61] 3 (.A 976 [2,3,5,7] .T) (.A 632 [3,7] (.A 853 [] (.K [7,61] 1 .T (.A 1264 [2,3,5] .T)))))))
private def cert153: Cert := (.K [61] 3 (.A 631 [3,7] (.K [79] 3 (.A 1264 [3,5,7,13] .T) (.A 976 [3,7] .T))) (.A 631 [3,7] (.K [79] 3 .T (.A 896 [3] .T))))
private def cert154: Cert := (.K [61] 3 (.A 631 [2,3,7] (.K [79] 3 .T (.A 976 [2,5,7] .T))) (.A 512 [3,7] .T))
private def cert155: Cert := (.A 487 [5] (.K [61] 3 (.A 976 [3,5,7] .T) (.A 628 [5,7] .T)))
private def cert156: Cert := (.A 448 [5] (.A 487 [] (.K [61] 3 (.A 976 [3,7] .T) (.A 896 [3,7] .T))))
private def cert157: Cert := (.A 487 [2,3] (.K [61] 3 .T (.A 628 [5,7] .T)))
private def cert158: Cert := (.A 316 [] (.A 487 [2,3] (.K [61] 3 .T (.A 632 [3,7] .T))))
private def cert159: Cert := (.K [61] 3 .T (.A 556 [3,7] .T))
private def cert160: Cert := (.A 487 [] (.K [61] 3 .T (.A 560 [3,7] .T)))
private def cert161: Cert := (.A 487 [2,3,11] (.K [61] 3 .T (.A 512 [3,7] .T)))
private def cert162: Cert := (.K [157] 1 (.A 628 [3,5,7] .T) (.A 448 [5] .T))
private def cert163: Cert := (.K [157] 1 (.A 433 [] (.K [7,31] 1 .T (.A 628 [3,5,7] .T))) (.A 316 [] (.A 433 [] (.K [7,31] 1 .T (.A 632 [3,7] .T)))))
private def cert164: Cert := (.A 433 [3] (.K [7,31] 1 .T (.A 512 [3,7] .T)))
private def cert165: Cert := (.K [157] 1 .T (.A 448 [5] .T))
private def cert166: Cert := (.K [157] 1 .T (.A 316 [] .T))
private def cert167: Cert := (.A 320 [3,13] .T)
private def cert168: Cert := (.A 256 [3,13] .T)
private def cert169: Cert := (.A 61 [2,3,5] (.K [31] 1 (.A 79 [3] (.K [5] 4 (.A 127 [3,11] (.K [] 7 (.A 157 [] (.K [79] 1 (.A 223 [] (.K [7] 5 (.A 313 [3,11] (.K [157] 1 cert149 cert150)) (.A 313 [3,11] (.K [157] 1 cert151 cert152)))) (.A 223 [] (.K [7] 5 (.A 448 [3,5,11] (.A 487 [] cert153)) (.A 256 [3,11] (.A 487 [2,3] cert154)))))) (.A 157 [] (.K [79] 1 (.A 223 [] (.K [7] 5 (.A 313 [3] (.K [157] 1 cert155 cert156)) (.A 313 [3] (.K [157] 1 cert157 cert158)))) (.A 160 [] (.A 223 [] (.K [7] 5 (.A 448 [3,5] .T) (.A 320 [3] .T)))))))) (.A 124 [3,11] (.A 127 [] (.K [] 7 (.A 139 [] (.K [5,7] 2 (.A 277 [3,11] (.K [139] 1 (.A 487 [] cert159) (.A 280 [] cert160))) (.A 223 [3] (.K [7] 5 (.A 448 [2,3,5,11] .T) (.A 256 [3,11] cert161))))) (.A 139 [] (.K [5,7] 2 (.A 277 [3] (.K [139] 1 .T (.A 280 [] .T))) (.A 223 [3] (.K [7] 5 (.A 448 [2,3,5,11] .T) (.A 248 [3] .T)))))))))) (.A 64 [3] (.A 79 [3] (.K [5] 4 (.A 127 [3] (.K [] 7 (.A 157 [] (.K [79] 1 (.A 223 [2] (.K [7] 5 (.A 313 [3,11,13] cert162) (.A 313 [3,11,13] cert163))) (.A 223 [2] (.K [7] 5 (.A 448 [3,5,11,13] .T) (.A 256 [3,11,13] cert164))))) (.A 157 [] (.K [79] 1 (.A 223 [2] (.K [7] 5 (.A 313 [3,13] cert165) (.A 313 [3,13] cert166))) (.A 160 [] (.A 223 [2] (.K [7] 5 .T cert167))))))) (.A 127 [3] (.K [] 7 (.A 139 [] (.K [5,7] 2 (.A 277 [3,11,13] (.K [139] 1 .T (.A 280 [] .T))) (.A 223 [2,3] (.K [7] 5 (.A 448 [3,5,11,13] .T) (.A 256 [3,11,13] .T))))) (.A 128 [] (.A 139 [] (.K [5,7] 2 .T (.A 223 [2,3] (.K [7] 5 .T cert168))))))))))))
private def cert170: Cert := (.A 32 [] (.A 64 [2,3,5] (.A 79 [3] (.K [5] 4 .T (.A 127 [3] (.K [] 7 .T (.A 128 [] .T)))))))
private def cert171: Cert := (.A 61 [] (.K [31] 1 (.A 73 [3] (.K [37] 1 .T (.A 124 [11] .T))) (.A 73 [3] (.K [37] 1 .T (.A 76 [] .T)))))
private def cert172: Cert := (.A 61 [] (.K [31] 1 .T (.A 64 [3] .T)))
private def cert173: Cert := (.A 40 [] .T)
private def cert174: Cert := (.K [103] 3 .T (.A 976 [7] .T))
private def cert175: Cert := (.A 512 [3,7] .T)
private def cert176: Cert := (.A 496 [] .T)
private def cert177: Cert := (.A 43 [] (.K [11] 2 (.A 61 [3] (.K [31] 1 (.A 103 [3,5] (.K [13] 3 (.A 127 [11] (.K [] 7 (.A 256 [3,5,11] (.A 487 [3,7] (.K [61] 3 (.A 823 [3,7] cert174) (.A 512 [3,7] .T)))) (.A 208 [3,5] (.A 416 [3,7] .T)))) (.A 124 [11] (.A 127 [] (.K [] 7 (.A 256 [3,11] (.A 487 [5,7] (.K [61] 3 .T cert175))) (.A 248 [3] (.A 487 [3,5,7] (.K [61] 3 .T cert176)))))))) (.A 88 [3,5] (.A 103 [] (.K [13] 3 (.A 127 [3] (.K [] 7 (.A 256 [3,5,11,13] (.A 512 [3,7] .T)) (.A 208 [3,5] .T))) (.A 127 [3] (.K [] 7 (.A 256 [3,11,13] .T) (.A 176 [3] .T)))))))) (.A 61 [3] (.K [31] 1 (.A 103 [3] (.K [13] 3 (.A 127 [11] (.K [] 7 (.A 256 [3,5,11] .T) (.A 208 [5] .T))) (.A 124 [11] (.A 127 [] (.K [] 7 (.A 256 [2,3,5,11] .T) (.A 248 [2,3,5] .T)))))) (.A 64 [3] (.A 103 [3] (.K [13] 3 (.A 127 [3] (.K [] 7 (.A 256 [3,5,11,13] .T) (.A 208 [5] .T))) (.A 127 [3] (.K [] 7 .T (.A 128 [] .T))))))))))
private def cert178: Cert := (.A 43 [] (.K [11] 2 (.A 88 [3,5] .T) (.A 56 [3] (.A 103 [3] (.K [13] 3 .T (.A 112 [] .T))))))
private def cert179: Cert := (.A 43 [] (.K [11] 2 (.A 61 [5] (.K [31] 1 (.A 124 [3,5,11] .T) (.A 88 [3,5] .T))) (.A 61 [5] (.K [31] 1 (.A 124 [2,3,11] .T) (.A 64 [3] .T)))))
private def cert180: Cert := (.A 43 [] (.K [11] 2 .T (.A 48 [] .T)))
private def cert181: Cert := (.K [] 5 (.A 61 [3] (.K [31] 1 (.A 103 [3,7] (.K [13] 3 .T (.A 124 [11] .T))) (.A 64 [3] (.A 103 [7] (.K [13] 3 .T (.A 127 [3] (.K [] 7 .T (.A 128 [] .T)))))))) (.A 48 [3] .T))
private def cert182: Cert := (.A 31 [] (.K [] 5 (.A 47 [2] (.K [3] 4 (.A 61 [3] (.K [31] 1 (.A 103 [3] (.K [13] 3 .T (.A 124 [11] .T))) (.A 96 [3] .T))) (.A 61 [3] (.K [31] 1 .T (.A 64 [3] .T))))) (.A 47 [2] (.K [3] 4 .T (.A 56 [3] .T)))))
private def cert183: Cert := (.A 31 [3] (.K [] 5 (.A 61 [3,5] (.K [31] 1 .T (.A 64 [3] .T))) (.A 48 [3] .T)))
private def cert184: Cert := (.A 31 [3] (.K [] 5 .T (.A 32 [] .T)))
private def cert: Cert := (.K [] 2 (.A 5 [] (.K [3] 1 (.A 7 [] (.K [] 3 (.A 13 [3] (.K [7] 1 (.A 19 [3] (.K [5] 2 .U (.A 28 [5] (.A 31 [] (.K [] 5 .U cert4))))) (.A 16 [3] (.A 19 [] (.K [5] 2 (.A 31 [3] (.K [] 5 cert145 cert148)) (.A 31 [3] (.K [] 5 cert169 cert170))))))) (.A 12 [3] (.A 19 [3] (.K [5] 2 (.A 31 [] (.K [] 5 (.A 37 [] (.K [19] 1 cert171 cert172)) (.A 37 [] (.K [19] 1 .T cert173)))) (.A 24 [] .T)))))) (.A 7 [] (.K [] 3 (.A 11 [] (.K [3] 2 (.A 13 [] (.K [7] 1 (.A 28 [3,5] (.A 31 [] (.K [] 5 cert177 cert178))) (.A 24 [3] (.A 31 [3] (.K [] 5 cert179 cert180))))) (.A 13 [] (.K [7] 1 (.A 23 [3] (.K [3] 3 (.A 31 [5] cert181) (.A 28 [5] cert182))) (.A 16 [3] (.A 23 [2] (.K [3] 3 cert183 cert184))))))) (.A 8 [] (.A 11 [] (.K [3] 2 (.A 24 [3] .T) (.A 16 [3] .T)))))))) (.A 6 [] (.A 7 [] (.K [] 3 .T (.A 12 [] .T)))))
private theorem cert_ok: check cert [] 1 1 3 = true := by decide +kernel
theorem theoremA: TheoremA := fun Q h => check_sound cert [] 1 1 3 cert_ok Q h (inv0 h)
end FermatStep.ThmA
end
namespace FermatStep
private lemma prod_primeFactors_pow_self {m:ℕ} (hm: m ≠ 0) :
    ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  rw [Finsupp.prod, Nat.support_factorization]
private lemma coprime_two_of_prime {q:ℕ} (hq: q.Prime) (hq2: q ≠ 2): Nat.Coprime 2 q :=
  (Nat.prime_two.coprime_iff_not_dvd).mpr fun h =>
    hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm
private lemma mem_udiv {n d:ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔
      d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]
private lemma self_mem_udiv {n:ℕ} (hn: n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩
private lemma proper_eq_erase (n:ℕ) :
    Erdos1052.properUnitaryDivisors n =
      (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, mem_filter, mem_Ico, mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨_, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0: d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩
private lemma factorization_of_mem_udiv {n d:ℕ}
    (h: d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p:ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0: d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq: n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul: n = d*(n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd: ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')
private lemma ppart_ne_zero {n:ℕ} {S: Finset ℕ} (hS: S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero
private lemma factorization_ppart {n:ℕ} {S: Finset ℕ} (hS: S ⊆ n.primeFactors) (q:ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact sum_ite_eq' S q _
private lemma primeFactors_ppart {n:ℕ} {S: Finset ℕ} (hS: S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]
private lemma ppart_mem_udiv {n:ℕ} (hn: n ≠ 0) {S: Finset ℕ} (hS: S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd: (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq: n/(∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega
private lemma eq_ppart_of_mem_udiv {n d:ℕ}
    (h: d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0: d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]
private lemma prod_eq_two_mul {n:ℕ} (hn: Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hs, hpos⟩ := hn
  have hsum: ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
    rw [← sum_erase_add _ _ (self_mem_udiv hpos.ne'), ← proper_eq_erase, hs]
    ring
  rw [← hsum, prod_one_add]
  symm
  exact sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hpos.ne'))
    (fun S hS => ppart_mem_udiv hpos.ne' (mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)
private lemma two_mem_primeFactors {n:ℕ} (hn: Erdos1052.IsUnitaryPerfect n) :
    2 ∈ n.primeFactors := by
  have hpos: 0 < n := hn.2
  have hbal: ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul hn
  by_contra h2not
  have h2ndvd: ¬ 2 ∣ n := fun hd => h2not (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hpos.ne'⟩)
  have hne1: n ≠ 1 := by
    intro h1; rw [h1] at hbal; simp at hbal
  have hpf_ne: n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hev: ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hpp: p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2: p ≠ 2 := fun h => h2not (h ▸ hp)
    have hpo: Odd p := hpp.odd_of_ne_two hp2
    rw [add_comm, ← even_iff_two_dvd]
    exact hpo.pow.add_one
  have hdvd: 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hbal, ← prod_const]
    exact prod_dvd_prod_of_dvd _ _ hev
  have hcard_le1: n.primeFactors.card ≤ 1 := by
    by_contra hge2
    have h4: 2^2 ∣ 2 * n := (Nat.pow_dvd_pow 2 (by omega: 2 ≤ n.primeFactors.card)).trans hdvd
    have h2: 2 ∣ n := by rcases h4 with ⟨k, hk⟩; exact ⟨k, by omega⟩
    exact h2ndvd h2
  have hcard1: n.primeFactors.card = 1 := by
    have := card_pos.mpr hpf_ne; omega
  obtain ⟨p, hp_eq⟩ := card_eq_one.mp hcard1
  have hn_eq: n = p ^ n.factorization p := by
    have hself := prod_primeFactors_pow_self hpos.ne'
    rw [hp_eq, prod_singleton] at hself
    exact hself.symm
  rw [hp_eq, prod_singleton] at hbal
  have hpe: p ^ n.factorization p = 1 := by rw [← hn_eq] at hbal ⊢; omega
  exact hne1 (hn_eq.trans hpe)
private def B (p:ℕ): ℚ := ((p:ℚ)+1)/((p:ℚ) - 1)
private lemma B_pos {p:ℕ} (hp: 2 ≤ p): 0 < B p := by
  dsimp only [B]
  have: (2:ℚ) ≤ p := by exact_mod_cast hp
  exact div_pos (by linarith) (by linarith)
private lemma one_le_B {p:ℕ} (hp: 2 ≤ p): 1 ≤ B p := by
  dsimp only [B]
  have: (2:ℚ) ≤ p := by exact_mod_cast hp
  rw [one_le_div (by linarith)]
  linarith
private lemma one_add_le_B {p:ℕ} (hp: 2 ≤ p): ((p:ℚ)+1)/(p:ℚ) ≤ B p := by
  dsimp only [B]
  have: (2:ℚ) ≤ p := by exact_mod_cast hp
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith
private lemma B_anti {p q:ℕ} (hp: 2 ≤ p) (hpq: p ≤ q): B q ≤ B p := by
  dsimp only [B]
  have hp': (2:ℚ) ≤ p := by exact_mod_cast hp
  have hpq': (p:ℚ) ≤ q := by exact_mod_cast hpq
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith
private lemma B_step {c p:ℕ} (hc: 2 ≤ c) (hp: 2 * c ≤ p+1) :
    (((c:ℚ)+1)/(c:ℚ)) * B p ≤ B c := by
  dsimp only [B]
  have hc': (2:ℚ) ≤ c := by exact_mod_cast hc
  have hp': 2*(c:ℚ) ≤ (p:ℚ)+1 := by exact_mod_cast hp
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
  nlinarith [mul_nonneg (by linarith: (0:ℚ) ≤ (c:ℚ)+1) (by linarith: (0:ℚ) ≤ (p:ℚ)+1 - 2 * c)]
private lemma one_le_prod_rat {α: Type*} (s: Finset α) (f: α → ℚ)
    (hf: ∀ x ∈ s, (1:ℚ) ≤ f x): (1:ℚ) ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    have h1 := hf a (mem_insert_self a s)
    have h2 := ih (fun x hx => hf x (mem_insert_of_mem hx))
    nlinarith
private lemma path_bound (g: ℕ → ℕ) (S: Finset ℕ)
    (hge2: ∀ p ∈ S, 2 ≤ p)
    (hstep: ∀ p ∈ S, g p ∈ S → 2 * g p ≤ p+1)
    (hinj: ∀ p ∈ S, ∀ p' ∈ S, g p ∈ S → g p = g p' → p = p') :
    ∏ p ∈ S, (((p:ℚ)+1)/(p:ℚ)) ≤ ∏ q ∈ S.filter (fun q => g q ∉ S), B q := by
  classical
  let A := S.filter (fun p => g p ∈ S)
  let I := A.image g
  let W: ℕ → ℚ := fun p => ((p:ℚ)+1)/(p:ℚ)
  have hI_sub: I ⊆ S := by
    rintro _ h
    obtain ⟨p, hp, rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hp).2
  have hInjOn: Set.InjOn g (A: Set ℕ) := fun p hp q hq eq =>
    hinj p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 (mem_filter.mp hp).2 eq
  have hW_pos: ∀ p ∈ S, 0 ≤ W p := fun p hp => by
    dsimp only [W]
    have: (2:ℚ) ≤ p := by exact_mod_cast hge2 p hp
    positivity
  have hB_pos: ∀ p ∈ S, 0 < B p := fun p hp => B_pos (hge2 p hp)
  have hedges: (∏ q ∈ I, W q)*(∏ p ∈ A, B p) ≤ ∏ q ∈ I, B q := by
    rw [show I = A.image g from rfl, prod_image hInjOn, prod_image hInjOn,
      ← prod_mul_distrib]
    refine prod_le_prod (fun p hp => mul_nonneg (hW_pos _ (mem_filter.mp hp).2)
      (hB_pos p (mem_filter.mp hp).1).le) ?_
    intro p hp
    exact B_step (hge2 (g p) (mem_filter.mp hp).2)
      (hstep p (mem_filter.mp hp).1 (mem_filter.mp hp).2)
  have hends: ∏ p ∈ S \ I, W p ≤ ∏ p ∈ S \ I, B p :=
    prod_le_prod (fun p hp => hW_pos p (mem_sdiff.mp hp).1)
      (fun p hp => one_add_le_B (hge2 p (mem_sdiff.mp hp).1))
  have hE := mul_le_mul hends hedges
    (mul_nonneg (prod_nonneg fun p hp => hW_pos p (hI_sub hp))
      (prod_nonneg fun p hp => (hB_pos p (mem_filter.mp hp).1).le))
    (prod_nonneg fun p hp => (hB_pos p (mem_sdiff.mp hp).1).le)
  rw [← mul_assoc, prod_sdiff hI_sub, prod_sdiff hI_sub,
    ← prod_filter_mul_prod_filter_not S (fun p => g p ∈ S) B,
    mul_comm (∏ p ∈ A, B p)] at hE
  exact le_of_mul_le_mul_right hE (prod_pos fun p hp => hB_pos p (mem_filter.mp hp).1)
private lemma tail_bound: ∀ (n:ℕ) (Q: Finset ℕ) (a:ℕ), Q.card = n → 4 ≤ a →
    (∀ p ∈ Q, a ≤ p) →
    (∀ p ∈ Q, ∀ q ∈ Q, p < q → 2 * p+1 ≤ q) →
    ∏ p ∈ Q, B p ≤ ((a:ℚ)+1)/((a:ℚ) - 3) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    rw [card_eq_zero.mp hQ, prod_empty]
    have ha': (4:ℚ) ≤ a := by exact_mod_cast ha
    rw [le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hdbl
    have hne: Q.Nonempty := card_pos.mp (by omega)
    let q: ℕ := Q.min' hne
    have hqQ: q ∈ Q := Finset.min'_mem Q hne
    have hqmin: ∀ p ∈ Q, q ≤ p := fun p hp => Finset.min'_le Q p hp
    have haq: a ≤ q := hge q hqQ
    have ih' := ih (Q.erase q) (2 * q+1)
      (by rw [card_erase_of_mem hqQ, hcard]; rfl) (by omega)
      (fun x hx => hdbl q hqQ x (mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (mem_of_mem_erase hx) y (mem_of_mem_erase hy))
    rw [← mul_prod_erase Q B hqQ]
    have hq': (4:ℚ) ≤ q := by exact_mod_cast (ha.trans haq)
    have ha': (4:ℚ) ≤ a := by exact_mod_cast ha
    have haq': (a:ℚ) ≤ q := by exact_mod_cast haq
    have hstep: B q*((((2 * q+1:ℕ):ℚ)+1)/(((2 * q+1:ℕ):ℚ) - 3)) ≤
        ((a:ℚ)+1)/((a:ℚ) - 3) := by
      dsimp only [B]
      push_cast
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
      nlinarith
    exact (mul_le_mul_of_nonneg_left ih' (B_pos (by omega: 2 ≤ q)).le).trans hstep
private lemma tail_bound_4: ∀ (n:ℕ) (Q: Finset ℕ) (a:ℕ), Q.card = n → 5 ≤ a →
    (∀ p ∈ Q, a ≤ p) →
    (∀ p ∈ Q, ∀ q ∈ Q, p < q → 4*(p+1) ≤ q+1) →
    ∏ p ∈ Q, B p ≤ (3*(a:ℚ)+3)/(3*(a:ℚ) - 5) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    rw [card_eq_zero.mp hQ, prod_empty]
    have ha': (5:ℚ) ≤ a := by exact_mod_cast ha
    rw [le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hquad
    have hne: Q.Nonempty := card_pos.mp (by omega)
    let q: ℕ := Q.min' hne
    have hqQ: q ∈ Q := Finset.min'_mem Q hne
    have hqmin: ∀ p ∈ Q, q ≤ p := fun p hp => Finset.min'_le Q p hp
    have haq: a ≤ q := hge q hqQ
    have ih' := ih (Q.erase q) (4 * q+3)
      (by rw [card_erase_of_mem hqQ, hcard]; rfl) (by omega)
      (fun x hx => by
        have hlt := lt_of_le_of_ne (hqmin x (mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm
        have := hquad q hqQ x (mem_of_mem_erase hx) hlt
        omega)
      (fun x hx y hy => hquad x (mem_of_mem_erase hx) y (mem_of_mem_erase hy))
    rw [← mul_prod_erase Q B hqQ]
    have hq': (5:ℚ) ≤ q := by exact_mod_cast (ha.trans haq)
    have ha': (5:ℚ) ≤ a := by exact_mod_cast ha
    have haq': (a:ℚ) ≤ q := by exact_mod_cast haq
    have hstep: B q*((3*((4 * q+3:ℕ):ℚ)+3)/(3*((4 * q+3:ℕ):ℚ) - 5)) ≤
        (3*(a:ℚ)+3)/(3*(a:ℚ) - 5) := by
      dsimp only [B]
      push_cast
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
      nlinarith
    exact (mul_le_mul_of_nonneg_left ih' (B_pos (by omega: 2 ≤ q)).le).trans hstep
private lemma tail_bound_z2 (z:ℕ) (hz4: 4 ≤ z) :
    ∀ (n:ℕ) (J: Finset ℕ) (a:ℕ), J.card = n → 1 ≤ a →
    (∀ j ∈ J, a ≤ j) →
    ∏ j ∈ J, ((z ^ j:ℕ):ℚ)/(((z ^ j:ℕ):ℚ) - 2) ≤
      (((z ^ a:ℕ):ℚ)+2)/(((z ^ a:ℕ):ℚ) - 2) := by
  have hz1: 1 ≤ z := by omega
  intro n
  induction n with
  | zero =>
    intro J a hJ ha _
    rw [card_eq_zero.mp hJ, prod_empty]
    have hz: (4:ℚ) ≤ ((z ^ a:ℕ):ℚ) := by
      have: 4 ≤ z ^ a := hz4.trans (Nat.le_self_pow (by omega) z)
      exact_mod_cast this
    rw [le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro J a hcard ha hge
    have hne: J.Nonempty := card_pos.mp (by omega)
    let j: ℕ := J.min' hne
    have hjJ: j ∈ J := Finset.min'_mem J hne
    have haj: a ≤ j := hge j hjJ
    have ih' := ih (J.erase j) (j+1)
      (by rw [card_erase_of_mem hjJ, hcard]; rfl) (by omega)
      (fun x hx => by
        have hxJ := mem_of_mem_erase hx
        have hle := Finset.min'_le J x hxJ
        have hne' := (Finset.ne_of_mem_erase hx).symm
        omega)
    rw [← mul_prod_erase J (fun i => ((z ^ i:ℕ):ℚ)/(((z ^ i:ℕ):ℚ) - 2)) hjJ]
    have hzj_ge: (4:ℚ) ≤ ((z ^ j:ℕ):ℚ) := by
      have: 4 ≤ z ^ j := hz4.trans (Nat.le_self_pow (by omega) z)
      exact_mod_cast this
    have hza_ge: (4:ℚ) ≤ ((z ^ a:ℕ):ℚ) := by
      have: 4 ≤ z ^ a := hz4.trans (Nat.le_self_pow (by omega) z)
      exact_mod_cast this
    have hza_le: ((z ^ a:ℕ):ℚ) ≤ ((z ^ j:ℕ):ℚ) := by
      exact_mod_cast Nat.pow_le_pow_right hz1 haj
    have hzq: (4:ℚ) ≤ (z:ℚ) := by exact_mod_cast hz4
    have hstep1: (((z ^ j:ℕ):ℚ)/(((z ^ j:ℕ):ℚ) - 2)) *
        ((((z^(j+1):ℕ):ℚ)+2)/(((z^(j+1):ℕ):ℚ) - 2)) ≤
        (((z ^ j:ℕ):ℚ)+2)/(((z ^ j:ℕ):ℚ) - 2) := by
      have hpow: ((z^(j+1):ℕ):ℚ) = (z:ℚ)*((z ^ j:ℕ):ℚ) := by
        rw [pow_succ, Nat.cast_mul]; ring
      rw [hpow, div_mul_div_comm]
      rw [div_le_div_iff₀ (mul_pos (by linarith) (by nlinarith)) (by linarith)]
      have hcore: ((z ^ j:ℕ):ℚ)*((z:ℚ)*((z ^ j:ℕ):ℚ)+2) ≤
          (((z ^ j:ℕ):ℚ)+2)*((z:ℚ)*((z ^ j:ℕ):ℚ) - 2) := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right hcore (show (0:ℚ) ≤ ((z ^ j:ℕ):ℚ) - 2 by linarith)
      linarith
    have hstep2: (((z ^ j:ℕ):ℚ)+2)/(((z ^ j:ℕ):ℚ) - 2) ≤
        (((z ^ a:ℕ):ℚ)+2)/(((z ^ a:ℕ):ℚ) - 2) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hpos: (0:ℚ) ≤ ((z ^ j:ℕ):ℚ)/(((z ^ j:ℕ):ℚ) - 2) :=
      div_nonneg (by linarith) (by linarith)
    exact (mul_le_mul_of_nonneg_left ih' hpos).trans (hstep1.trans hstep2)
private lemma bernoulli_sub {x:ℚ} (_hx0: 0 ≤ x) (hx1: x ≤ 1) :
    ∀ k:ℕ, 1 - (k:ℚ) * x ≤ (1 - x) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1x: 0 ≤ 1 - x := by linarith
    have hmul := mul_le_mul_of_nonneg_right ih h1x
    have hkx: 0 ≤ (k:ℚ) * x^2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg x)
    linarith [show (1 - (k:ℚ) * x)*(1 - x) = 1 - ((k:ℚ)+1) * x+(k:ℚ) * x^2 by ring]
private lemma bernoulli_add {x:ℚ} (_hx0: 0 ≤ x) :
    ∀ k:ℕ, 1+(k:ℚ) * x ≤ (1 + x) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith: 0 ≤ 1 + x)
    have hkx: 0 ≤ (k:ℚ) * x^2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg x)
    linarith [show (1+(k:ℚ) * x)*(1 + x) = 1+((k:ℚ)+1) * x+(k:ℚ) * x^2 by ring]
private lemma binom2_add {x:ℚ} (hx0: 0 ≤ x) :
    ∀ k:ℕ, 1+(k:ℚ) * x+((k:ℚ)*((k:ℚ) - 1)/2) * x^2 ≤ (1 + x) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (1 + x) k, Nat.cast_add, Nat.cast_one]
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith: 0 ≤ 1 + x)
    have hnn: 0 ≤ ((k:ℚ)*((k:ℚ) - 1)/2) * x^3 := by
      have hk1: (0:ℚ) ≤ (k:ℚ)*((k:ℚ) - 1) := by
        cases k with
        | zero => simp
        | succ m =>
          have: (0:ℚ) ≤ (m:ℚ) := Nat.cast_nonneg m
          push_cast; nlinarith
      exact mul_nonneg (div_nonneg hk1 (by norm_num)) (pow_nonneg hx0 3)
    have hid: (1+(k:ℚ) * x+((k:ℚ)*((k:ℚ) - 1)/2) * x^2)*(1 + x) =
        1+((k:ℚ)+1) * x+(((k:ℚ)+1)*((k:ℚ)+1 - 1)/2) * x^2 +
          ((k:ℚ)*((k:ℚ) - 1)/2) * x^3 := by ring
    linarith
private lemma pow_le_of_pow_le_rat {a b:ℚ} {k:ℕ} (_ha: 0 ≤ a) (hb: 0 ≤ b) (hk: 1 ≤ k)
    (h: a ^ k ≤ b ^ k): a ≤ b := by
  by_contra hlt
  push Not at hlt
  have: b ^ k < a ^ k := pow_lt_pow_left₀ hlt hb (by omega)
  linarith
private lemma prod_mixed_pow_le {S Qsub: Finset ℕ} {f: ℕ → ℕ} {c z k:ℕ}
    (hc: 1 ≤ c) (hz: 4 ≤ z)
    (hQsub_ge2: ∀ q ∈ Qsub, 2 ≤ q)
    (hf_mem: ∀ r ∈ S, f r ∈ Qsub)
    (hf_inj: Set.InjOn f (S: Set ℕ))
    (hge: ∀ r ∈ S, 2 * c * z * f r - 1 ≤ r)
    (hk: ∀ q ∈ Qsub, k*(q+1) ≤ c * z * q) :
    (∏ r ∈ S, B r) ^ k ≤ ∏ q ∈ Qsub, (((q:ℚ)+1)/(q:ℚ)) := by
  classical
  rw [← prod_pow]
  have hterm: ∀ r ∈ S, (B r) ^ k ≤ (((f r:ℚ)+1)/(f r:ℚ)) := by
    intro r hr
    have hqQ := hf_mem r hr
    have hq2: 2 ≤ f r := hQsub_ge2 (f r) hqQ
    have hczq_ge: 8 ≤ c * z * f r := by
      have h1: 4 ≤ c * z := le_trans hz (Nat.le_mul_of_pos_left z (by omega))
      nlinarith
    have h2czq: 2 * c * z * f r = 2*(c * z * f r) := by ring
    have hB_le: B r ≤ ((c * z * f r:ℕ):ℚ)/(((c * z * f r:ℕ):ℚ) - 1) := by
      have h1: B r ≤ B (2 * c * z * f r - 1) := B_anti (by omega) (hge r hr)
      refine h1.trans_eq ?_
      dsimp only [B]
      have hge1: 1 ≤ 2 * c * z * f r := by omega
      rw [Nat.cast_sub hge1, Nat.cast_one]
      have hczq_q: (8:ℚ) ≤ ((c * z * f r:ℕ):ℚ) := by exact_mod_cast hczq_ge
      have heq2: ((2 * c * z * f r:ℕ):ℚ) = 2*((c * z * f r:ℕ):ℚ) := by push_cast; ring
      rw [heq2, div_eq_div_iff (by linarith) (by linarith)]
      ring
    set M: ℚ := ((c * z * f r:ℕ):ℚ)
    have hM8: (8:ℚ) ≤ M := by dsimp only [M]; exact_mod_cast hczq_ge
    have hq2': (2:ℚ) ≤ (f r:ℚ) := by exact_mod_cast hq2
    have hB_pos: 0 ≤ B r := (B_pos (by have := hge r hr; omega)).le
    have hpow_le: (B r) ^ k ≤ (M/(M - 1)) ^ k := pow_le_pow_left₀ hB_pos hB_le k
    refine hpow_le.trans ?_
    have hrecip: (M/(M - 1)) ^ k = ((1 - 1 / M) ^ k)⁻¹ := by
      rw [← inv_pow]
      congr 1
      field_simp [show M ≠ 0 by linarith, show M - 1 ≠ 0 by linarith]
    rw [hrecip]
    have hbern := bernoulli_sub (show (0:ℚ) ≤ 1 / M by positivity)
      (show 1 / M ≤ 1 by rw [div_le_one (by linarith)]; linarith) k
    have hk_q: (k:ℚ)*((f r:ℚ)+1) ≤ M := by
      have := hk (f r) hqQ
      dsimp only [M]
      exact_mod_cast this
    have hlow: (f r:ℚ)/((f r:ℚ)+1) ≤ 1 - (k:ℚ)*(1 / M) := by
      have h1: (k:ℚ)*(1 / M) ≤ 1/((f r:ℚ)+1) := by
        rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      have h2: (f r:ℚ)/((f r:ℚ)+1) = 1 - 1/((f r:ℚ)+1) := by
        field_simp [show (f r:ℚ)+1 ≠ 0 by linarith]
        ring
      linarith
    have hpos_low: 0 < (f r:ℚ)/((f r:ℚ)+1) := div_pos (by linarith) (by linarith)
    have hinv := inv_anti₀ hpos_low (hlow.trans hbern)
    refine hinv.trans_eq ?_
    rw [inv_div]
  have h1: ∏ r ∈ S, (B r) ^ k ≤ ∏ r ∈ S, (((f r:ℚ)+1)/(f r:ℚ)) :=
    prod_le_prod (fun r hr => pow_nonneg (B_pos (by
      have := hge r hr
      have hq2 := hQsub_ge2 (f r) (hf_mem r hr)
      have h1: 4 ≤ c * z := le_trans hz (Nat.le_mul_of_pos_left z (by omega))
      have h2: 8 ≤ c * z * f r := by nlinarith
      have h3: 2 * c * z * f r = 2*(c * z * f r) := by ring
      omega)).le k) hterm
  rw [← prod_image (f := fun q: ℕ => ((q:ℚ)+1)/(q:ℚ)) hf_inj] at h1
  have hsub: S.image f ⊆ Qsub := by
    intro q hq
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hq
    exact hf_mem r hr
  refine h1.trans ?_
  rw [← prod_sdiff hsub]
  have hge1: 1 ≤ ∏ q ∈ Qsub \ S.image f, (((q:ℚ)+1)/(q:ℚ)) :=
    one_le_prod_rat _ _ fun q hq => by
      have: (2:ℚ) ≤ (q:ℚ) := by exact_mod_cast hQsub_ge2 q (mem_sdiff.mp hq).1
      rw [one_le_div (by linarith)]; linarith
  have hnn: 0 ≤ ∏ q ∈ S.image f, (((q:ℚ)+1)/(q:ℚ)) :=
    prod_nonneg fun q hq => by
      have: (2:ℚ) ≤ (q:ℚ) := by exact_mod_cast hQsub_ge2 q (hsub hq)
      positivity
  exact le_mul_of_one_le_left hnn hge1
private def powMod (a m:ℕ): ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e == 0 then 1 % m
    else
      let h := powMod a m fuel (e/2)
      let sq := (h * h) % m
      if e % 2 == 1 then (sq * a) % m else sq
private lemma powMod_eq (a m:ℕ): ∀ (fuel e:ℕ), e < 2 ^ fuel → powMod a m fuel e = a ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have he0: e = 0 := by simp at he; omega
    subst he0; simp [powMod]
  | succ fuel ih =>
    intro e he
    unfold powMod
    split_ifs with he0 hodd
    · have: e = 0 := by simpa using he0
      subst this; simp
    · have hne0: e ≠ 0 := by simpa using he0
      have hmod: e % 2 = 1 := by simpa using hodd
      have hlt: e/2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      rw [ih (e/2) hlt]
      dsimp only
      have hdiv: e = 2*(e/2)+1 := by omega
      conv_rhs => rw [hdiv, pow_add, mul_comm 2 (e/2), pow_mul, pow_one, Nat.mul_mod, sq]
      rw [Nat.mul_mod (a^(e/2)) (a^(e/2))]
      conv_lhs => rw [Nat.mul_mod, Nat.mod_mod]
    · have hne0: e ≠ 0 := by simpa using he0
      have hmod: e % 2 = 0 := by simp at hodd; omega
      have hlt: e/2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      rw [ih (e/2) hlt]
      dsimp only
      have hdiv: e = 2*(e/2) := by omega
      conv_rhs => rw [hdiv, mul_comm 2 (e/2), pow_mul, sq]
      rw [Nat.mul_mod (a^(e/2)) (a^(e/2))]
private def checkSmallPrime (p:ℕ): Bool :=
  decide (2 ≤ p) && (List.range (p - 2)).all (fun i => p % (i+2) != 0)
private lemma checkSmallPrime_sound {p:ℕ} (h: checkSmallPrime p = true): p.Prime := by
  unfold checkSmallPrime at h
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rw [Nat.prime_def_lt]
  refine ⟨h.1, fun d hd_lt hd => ?_⟩
  by_contra hne1
  have hd_pos: 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have hlt: d - 2 < p - 2 := by omega
  have hchk := h.2 (d - 2) (List.mem_range.mpr hlt)
  have heq: d - 2+2 = d := by omega
  rw [heq] at hchk
  have hmod: p % d = 0 := Nat.mod_eq_zero_of_dvd hd
  simp [hmod] at hchk
private def prodFacs: List (ℕ × ℕ) → ℕ
  | [] => 1
  | (e, q) :: rest => q ^ e * prodFacs rest
private def checkPrattTableAux: List ℕ → List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | _, [] => true
  | ver, (p, g, facs) :: rest =>
    let ok :=
      if g == 0 then checkSmallPrime p
      else
        decide (3 ≤ p ∧ 0 < g ∧ g < p ∧ p < 2^60) &&
        (powMod g p 60 (p - 1) == 1) &&
        (prodFacs facs == p - 1) &&
        facs.all (fun (e, q) => decide (1 ≤ e) && ver.contains q && (powMod g p 60 ((p - 1) / q) != 1))
    ok && checkPrattTableAux (p :: ver) rest
private lemma pratt_facs_sound {ver: List ℕ} (hver: ∀ q ∈ ver, q.Prime) (p g:ℕ) :
    ∀ facs: List (ℕ × ℕ),
      (∀ x ∈ facs, 1 ≤ x.1 ∧ x.2 ∈ ver ∧ powMod g p 60 ((p - 1) / x.2) ≠ 1) →
      ∀ q:ℕ, q.Prime → q ∣ prodFacs facs → powMod g p 60 ((p - 1) / q) ≠ 1 := by
  intro facs
  induction facs with
  | nil => intro _ q hq hd; exact (hq.not_dvd_one hd).elim
  | cons hd_fac tl ihtl =>
    rcases hd_fac with ⟨e, r⟩
    intro hfacs q hq hd
    dsimp only [prodFacs] at hd
    rcases hq.dvd_mul.mp hd with hq1 | hq2
    · have hq_dvd_r: q ∣ r := hq.dvd_of_dvd_pow hq1
      have hspec := hfacs (e, r) List.mem_cons_self
      have hr_prime: r.Prime := hver r hspec.2.1
      have hq_eq: q = r := (Nat.prime_dvd_prime_iff_eq hq hr_prime).mp hq_dvd_r
      exact hq_eq ▸ hspec.2.2
    · exact ihtl (fun x hx => hfacs x (List.mem_cons_of_mem _ hx)) q hq hq2
private lemma pratt_step_sound {ver: List ℕ} (hver: ∀ q ∈ ver, q.Prime)
    {p g:ℕ} {facs: List (ℕ × ℕ)}
    (hp3: 3 ≤ p) (_hg0: 0 < g) (_hgp: g < p) (hp60: p < 2^60)
    (hpow1: powMod g p 60 (p - 1) = 1)
    (hprod: prodFacs facs = p - 1)
    (hfacs: ∀ x ∈ facs, 1 ≤ x.1 ∧ x.2 ∈ ver ∧ powMod g p 60 ((p - 1) / x.2) ≠ 1) :
    p.Prime := by
  have: NeZero p := ⟨by omega⟩
  have hgp_mod: g^(p - 1) % p = 1 := by
    rw [← powMod_eq g p 60 (p - 1) (by omega)]; exact hpow1
  have hgp_zmod: (g: ZMod p)^(p - 1) = 1 := by
    have h1: ((g^(p - 1):ℕ): ZMod p) = ((g^(p - 1) % p:ℕ): ZMod p) := by
      rw [ZMod.natCast_mod]
    rw [Nat.cast_pow] at h1
    rw [h1, hgp_mod, Nat.cast_one]
  let u: (ZMod p)ˣ := Units.mkOfMulEqOne (g: ZMod p) ((g: ZMod p)^(p - 2)) (by
    rw [← pow_succ', show p - 2+1 = p - 1 by omega, hgp_zmod])
  have hu_pow: u^(p - 1) = 1 := by
    ext; change (g: ZMod p)^(p - 1) = 1; exact hgp_zmod
  have hord_dvd: orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hord_pos: 0 < orderOf u := orderOf_pos u
  have hord_le: orderOf u ≤ p - 1 := Nat.le_of_dvd (by omega) hord_dvd
  have hfac_sound := pratt_facs_sound hver p g facs hfacs
  have hord_eq: orderOf u = p - 1 := by
    by_contra hne
    have hlt: orderOf u < p - 1 := lt_of_le_of_ne hord_le hne
    have hquot_ge2: 2 ≤ (p - 1) / orderOf u := by
      rcases hord_dvd with ⟨m, hm⟩
      have hm_eq: (p - 1) / orderOf u = m := by rw [hm, Nat.mul_div_cancel_left m hord_pos]
      rw [hm_eq]
      by_contra hm1
      have hm0: m = 0 ∨ m = 1 := by omega
      rcases hm0 with rfl | rfl <;> omega
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (by omega: (p - 1) / orderOf u ≠ 1)
    have hq_dvd_pm1: q ∣ p - 1 := hqd.trans (Nat.div_dvd_of_dvd hord_dvd)
    have hord_dvd_quot: orderOf u ∣ (p - 1) / q := by
      rcases hqd with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      have h1: p - 1 = orderOf u*(q * r) := by rw [← hr, Nat.mul_div_cancel' hord_dvd]
      have h2: p - 1 = q*(orderOf u * r) := by linarith
      rw [h2, Nat.mul_div_cancel_left _ hq.pos]
    have hu_q: u^((p - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_quot
    have hg_q: (g: ZMod p)^((p - 1) / q) = 1 := by
      have := congr_arg Units.val hu_q; simpa [u] using this
    have hmod1: g^((p - 1) / q) % p = 1 := by
      have: Fact (1 < p) := ⟨by omega⟩
      have h1: ((g^((p - 1) / q) % p:ℕ): ZMod p) = (1: ZMod p) := by
        rw [ZMod.natCast_mod, Nat.cast_pow, hg_q]
      have h2 := congr_arg ZMod.val h1
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_one] at h2
      exact h2
    have hdiv_lt: (p - 1) / q < 2^60 := lt_of_le_of_lt (Nat.div_le_self (p - 1) q) (by omega)
    exact hfac_sound q hq (hprod.symm ▸ hq_dvd_pm1) (by rw [powMod_eq g p 60 _ hdiv_lt]; exact hmod1)
  have hcard_dvd: orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
  rw [ZMod.card_units_eq_totient, hord_eq] at hcard_dvd
  have htot_ge: p - 1 ≤ p.totient := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hcard_dvd
  rw [Nat.prime_def_lt]
  refine ⟨by omega, fun d hd_lt hd => ?_⟩
  by_contra hne1
  have hd_pos: 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have hnot_cop: ¬ p.Coprime d := by
    intro hc
    have h1 := Nat.dvd_gcd hd dvd_rfl
    rw [hc.gcd_eq_one] at h1
    exact hne1 (Nat.dvd_one.mp h1)
  have hsub: (Finset.range p).filter p.Coprime ⊆ ((Finset.range p).erase 0).erase d := by
    intro x hx
    have hx1 := mem_filter.mp hx
    have hx0: x ≠ 0 := by rintro rfl; have hcop0 := hx1.2; rw [Nat.coprime_zero_right] at hcop0; omega
    have hxd: x ≠ d := fun h => hnot_cop (h ▸ hx1.2)
    exact mem_erase.mpr ⟨hxd, mem_erase.mpr ⟨hx0, hx1.1⟩⟩
  have hcard_le: p.totient ≤ (((Finset.range p).erase 0).erase d).card := by
    rw [Nat.totient_eq_card_coprime]; exact card_le_card hsub
  have h0mem: 0 ∈ Finset.range p := mem_range.mpr (by omega)
  have hdmem: d ∈ (Finset.range p).erase 0 := mem_erase.mpr ⟨by omega, mem_range.mpr hd_lt⟩
  rw [card_erase_of_mem hdmem, card_erase_of_mem h0mem, card_range] at hcard_le
  omega
private lemma checkPrattTableAux_sound :
    ∀ (tbl: List (ℕ × ℕ × List (ℕ × ℕ))) (ver: List ℕ),
      (∀ q ∈ ver, q.Prime) → checkPrattTableAux ver tbl = true →
      ∀ entry ∈ tbl, entry.1.Prime := by
  intro tbl
  induction tbl with
  | nil => intro _ _ _ _ h; simp at h
  | cons hd tl ih =>
    rcases hd with ⟨p, g, facs⟩
    intro ver hver hchk entry hentry
    dsimp only [checkPrattTableAux] at hchk
    rw [Bool.and_eq_true] at hchk
    have hp: p.Prime := by
      have hok := hchk.1
      split_ifs at hok with hg0
      · exact checkSmallPrime_sound hok
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
          List.contains_iff_mem, bne_iff_ne, ne_eq] at hok
        obtain ⟨⟨⟨⟨hp3, hgpos, hgp, hp60⟩, hpow1⟩, hprod⟩, hfacs⟩ := hok
        exact pratt_step_sound hver hp3 hgpos hgp hp60 hpow1 hprod
          (fun x hx => by
            have := hfacs x hx
            exact ⟨this.1.1, this.1.2, this.2⟩)
    rcases List.mem_cons.mp hentry with rfl | hmem
    · exact hp
    · exact ih (p :: ver) (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hp
        · exact hver q hq') hchk.2 entry hmem
private def fermat (t:ℕ): ℕ := 2^(2 ^ t)+1
private lemma pow_add_one_dvd_pow_mul_odd (x:ℕ): ∀ k:ℕ, x+1 ∣ x^(2 * k+1)+1 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Int.natCast_dvd_natCast] at ih ⊢
    push_cast at ih ⊢
    have hid: (x:ℤ)^(2*(k+1)+1)+1 =
        (x:ℤ)^2*((x:ℤ)^(2 * k+1)+1) - ((x:ℤ)+1)*((x:ℤ) - 1) := by ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right ih _) (dvd_mul_right _ _)
private lemma fermat_dvd_pow_add_one {a t m:ℕ} (ha: a = 2 ^ t * m) (hm: m % 2 = 1) :
    fermat t ∣ 2 ^ a+1 := by
  obtain ⟨k, hk⟩: ∃ k, m = 2 * k+1 := ⟨m/2, by omega⟩
  rw [ha, hk, pow_mul]
  exact pow_add_one_dvd_pow_mul_odd (2^(2 ^ t)) k
private lemma fermat_mod_three {t:ℕ} (ht: 1 ≤ t): fermat t % 3 = 2 := by
  unfold fermat
  have h1: 2 ^ t = 2*2^(t - 1) := by
    conv_lhs => rw [show t = (t - 1)+1 by omega, pow_succ]
    ring
  rw [h1, pow_mul, Nat.add_mod, Nat.pow_mod]
  norm_num
private lemma fermat_odd (t:ℕ): fermat t % 2 = 1 := by
  unfold fermat
  have h2: 2 ∣ 2^(2 ^ t) := dvd_pow_self 2 (pow_ne_zero t (by decide))
  omega
private lemma exists_prime_dvd_mod3_eq2 {M:ℕ} (hM2: M % 2 = 1) (hM3: M % 3 = 2) :
    ∃ q:ℕ, q.Prime ∧ q ∣ M ∧ q % 3 = 2 := by
  by_contra hall
  push Not at hall
  have hM0: M ≠ 0 := by omega
  have hmod1: ∀ q ∈ M.primeFactors, q % 3 = 1 := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hq_ne2: q % 3 ≠ 2 := hall q hqp hqd
    have hq_ne0: q % 3 ≠ 0 := by
      intro h0
      have h3d: 3 ∣ M := (Nat.dvd_of_mod_eq_zero h0).trans hqd
      omega
    omega
  have hprod_mod: (∏ q ∈ M.primeFactors, q ^ M.factorization q) % 3 = 1 := by
    have: ∀ (S: Finset ℕ), (∀ q ∈ S, q % 3 = 1) →
        (∏ q ∈ S, q ^ M.factorization q) % 3 = 1 := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        rw [prod_insert ha, Nat.mul_mod, Nat.pow_mod, hs a (mem_insert_self a s),
          ih (fun q hq => hs q (mem_insert_of_mem hq))]
        norm_num
    exact this M.primeFactors hmod1
  rw [prod_primeFactors_pow_self hM0] at hprod_mod
  omega
private lemma euler_lucas_weak {t p:ℕ} (_ht: 1 ≤ t) (hp: p.Prime) (hd: p ∣ fermat t) :
    2^(t+1) ∣ p - 1 := by
  have hp2: p ≠ 2 := by
    intro h2; subst h2
    have := fermat_odd t; omega
  have: Fact p.Prime := ⟨hp⟩
  have hcop: Nat.Coprime 2 p := coprime_two_of_prime hp hp2
  let u: (ZMod p)ˣ := ZMod.unitOfCoprime 2 hcop
  have hu_val: (u: ZMod p) = (2: ZMod p) := ZMod.coe_unitOfCoprime 2 hcop
  have h2pow_neg1: (2: ZMod p)^(2 ^ t) = -1 := by
    have hz: ((2^(2 ^ t)+1:ℕ): ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hu_t: u^(2 ^ t) ≠ 1 := by
    intro heq
    have h1: (2: ZMod p)^(2 ^ t) = 1 := by
      have := congr_arg Units.val heq
      simpa [hu_val] using this
    rw [h2pow_neg1] at h1
    have h20: (2: ZMod p) = 0 := by
      have: (1: ZMod p)+1 = 0 := by linear_combination -h1
      simpa [one_add_one_eq_two] using this
    have h2dvd: p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
    have := Nat.le_of_dvd (by decide) h2dvd
    have := hp.two_le
    omega
  have hu_t1: u^(2^(t+1)) = 1 := by
    ext
    push_cast
    rw [hu_val, pow_succ, pow_mul, h2pow_neg1]
    ring
  have hord_dvd: orderOf u ∣ 2^(t+1) := orderOf_dvd_of_pow_eq_one hu_t1
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
  have hk_eq': k = t+1 := by
    by_contra hne
    have hle: k ≤ t := by omega
    have hdvd_t: orderOf u ∣ 2 ^ t := hk_eq ▸ Nat.pow_dvd_pow 2 hle
    exact hu_t (orderOf_dvd_iff_pow_eq_one.mp hdvd_t)
  have hcard: orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hp, hk_eq, hk_eq'] at hcard
  exact hcard
private lemma euler_lucas {t p:ℕ} (ht: 2 ≤ t) (hp: p.Prime) (hd: p ∣ fermat t) :
    2^(t+2) ∣ p - 1 := by
  have hp2: p ≠ 2 := by
    intro h2; subst h2
    have := fermat_odd t; omega
  have hweak: 2^(t+1) ∣ p - 1 := euler_lucas_weak (by omega) hp hd
  have h8: 8 ∣ p - 1 := (Nat.pow_dvd_pow 2 (by omega: 3 ≤ t+1)).trans hweak
  have hp8: p % 8 = 1 := by
    have := hp.two_le; omega
  have: Fact p.Prime := ⟨hp⟩
  obtain ⟨y, hy⟩ := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inl hp8)
  have hy_ne0: y ≠ 0 := by
    intro h0; rw [h0] at hy
    have h20: (2: ZMod p) = 0 := by simpa using hy
    have h2d: p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
    have := Nat.le_of_dvd (by decide) h2d
    have := hp.two_le; omega
  let v: (ZMod p)ˣ := Units.mk0 y hy_ne0
  have hv_sq: (v: ZMod p)^2 = (2: ZMod p) := by
    change y^2 = 2
    rw [sq, ← hy]
  have h2pow_neg1: (2: ZMod p)^(2 ^ t) = -1 := by
    have hz: ((2^(2 ^ t)+1:ℕ): ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hv_t1_val: (v: ZMod p)^(2^(t+1)) = -1 := by
    rw [pow_succ', pow_mul, hv_sq, h2pow_neg1]
  have hv_t1: v^(2^(t+1)) ≠ 1 := by
    intro heq
    have h1: (v: ZMod p)^(2^(t+1)) = 1 := by
      have := congr_arg Units.val heq
      simpa using this
    rw [hv_t1_val] at h1
    have h20: (2: ZMod p) = 0 := by
      have: (1: ZMod p)+1 = 0 := by linear_combination -h1
      simpa [one_add_one_eq_two] using this
    have h2d: p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
    have := Nat.le_of_dvd (by decide) h2d
    have := hp.two_le; omega
  have hv_t2: v^(2^(t+2)) = 1 := by
    ext
    push_cast
    rw [show t+2 = (t+1)+1 by omega, pow_succ, pow_mul, hv_t1_val]
    ring
  have hord_dvd: orderOf v ∣ 2^(t+2) := orderOf_dvd_of_pow_eq_one hv_t2
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
  have hk_eq': k = t+2 := by
    by_contra hne
    have hle: k ≤ t+1 := by omega
    exact hv_t1 (orderOf_dvd_iff_pow_eq_one.mp (hk_eq ▸ Nat.pow_dvd_pow 2 hle))
  have hcard: orderOf v ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hp, hk_eq, hk_eq'] at hcard
  exact hcard
private def sqPow: ℕ → ℕ → ℕ → ℕ
  | 0, x, _ => x
  | k+1, x, p => sqPow k ((x * x) % p) p
private lemma sqPow_eq (p:ℕ): ∀ (k x:ℕ), sqPow k (x % p) p = x^(2 ^ k) % p := by
  intro k
  induction k with
  | zero => intro x; simp [sqPow]
  | succ k ih =>
    intro x
    dsimp only [sqPow]
    have h1: (x % p*(x % p)) % p = (x * x) % p := by rw [← Nat.mul_mod]
    rw [h1, ih (x * x)]
    congr 1
    rw [pow_succ', pow_mul, sq]
private lemma fermat_dvd_iff_sqPow {t p:ℕ} (ht: 6 ≤ t) (hp: 2 ≤ p) :
    p ∣ fermat t ↔ sqPow (t - 6) (18446744073709551616 % p) p = p - 1 := by
  have h64: 18446744073709551616 = 2^(2^6) := by decide
  rw [h64, sqPow_eq, ← pow_mul, ← pow_add, show 6+(t - 6) = t by omega]
  unfold fermat
  constructor
  · intro hd
    have h0: (2^(2 ^ t)+1) % p = 0 := Nat.mod_eq_zero_of_dvd hd
    have hadd: (2^(2 ^ t)+1) % p = (2^(2 ^ t) % p+1 % p) % p := Nat.add_mod _ _ p
    have h1: 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
    have hlt := Nat.mod_lt (2^(2 ^ t)) (by omega: 0 < p)
    rw [h1] at hadd
    have hle: 2^(2 ^ t) % p+1 ≤ p := by omega
    rcases lt_or_eq_of_le hle with hlt' | heq
    · rw [Nat.mod_eq_of_lt hlt'] at hadd; omega
    · omega
  · intro hmod
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hmod]
    have hlt: 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
    rw [hlt, show p - 1+1 = p by omega, Nat.mod_self]
private def sq8 (x p:ℕ): ℕ :=
  let x := (x * x) % p
  let x := (x * x) % p
  let x := (x * x) % p
  let x := (x * x) % p
  let x := (x * x) % p
  let x := (x * x) % p
  let x := (x * x) % p
  (x * x) % p
private lemma sq8_eq (x p:ℕ): sq8 x p = sqPow 8 x p := rfl
private def checkBin14: ℕ → ℕ → Bool
  | 0, p => p % 5 == 0 || p % 7 == 0 || sq8 (18446744073709551616 % p) p != p - 1
  | d+1, p => checkBin14 d p && checkBin14 d (p+196608*2 ^ d)
private lemma checkBin14_sound :
    ∀ (d lo:ℕ), checkBin14 d lo = true →
      ∀ j < 2 ^ d,
        let p := lo + j*196608
        p % 5 = 0 ∨ p % 7 = 0 ∨ sqPow 8 (18446744073709551616 % p) p ≠ p - 1 := by
  intro d
  induction d with
  | zero =>
    intro lo h j hj
    have hj0: j = 0 := by omega
    subst hj0
    dsimp only [checkBin14] at h
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, sq8_eq, or_assoc] at h
    simpa [Nat.zero_mul, Nat.add_zero] using h
  | succ d ih =>
    intro lo h j hj
    dsimp only [checkBin14] at h
    rw [Bool.and_eq_true] at h
    by_cases hlt: j < 2 ^ d
    · exact ih lo h.1 j hlt
    · have hj': j - 2 ^ d < 2 ^ d := by rw [pow_succ] at hj; omega
      have hres := ih (lo+196608*2 ^ d) h.2 (j - 2 ^ d) hj'
      have heq: lo+196608*2 ^ d+(j - 2 ^ d)*196608 = lo + j*196608 := by
        have hle: 2 ^ d ≤ j := by omega
        calc lo+196608*2 ^ d+(j - 2 ^ d)*196608
            = lo+(2 ^ d+(j - 2 ^ d))*196608 := by ring
          _ = lo + j*196608 := by rw [Nat.add_sub_of_le hle]
      simpa only [heq] using hres
private def checkArith (k step ex:ℕ): ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, p =>
    (p == ex || p % 5 == 0 || p % 7 == 0 || sqPow k (18446744073709551616 % p) p != p - 1) &&
    checkArith k step ex n (p + step)
private lemma checkArith_sound (k step ex:ℕ) :
    ∀ (n lo:ℕ), checkArith k step ex n lo = true →
      ∀ j < n,
        let p := lo + j * step
        p = ex ∨ p % 5 = 0 ∨ p % 7 = 0 ∨ sqPow k (18446744073709551616 % p) p ≠ p - 1 := by
  intro n
  induction n with
  | zero => intro _ _ j hj; omega
  | succ n ih =>
    intro lo h j hj
    dsimp only [checkArith] at h
    rw [Bool.and_eq_true] at h
    cases j with
    | zero =>
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, or_assoc] at h
      simpa [Nat.zero_mul, Nat.add_zero] using h.1
    | succ j' =>
      have hres := ih (lo + step) h.2 j' (by omega)
      have heq: lo + step + j' * step = lo+(j'+1) * step := by ring
      simpa only [heq] using hres
private structure H1Data (n z:ℕ) where
  P: Finset ℕ
  a: ℕ
  e: ℕ
  t: ℕ
  m: ℕ
  hz_prime: z.Prime
  hz2: z ≠ 2
  hz_ge: 1269 ≤ z
  ha_eq: a = padicValNat 2 n
  ha_pos: 0 < a
  ht_eq: t = padicValNat 2 a
  ha_tm: a = 2 ^ t * m
  hm_odd: m % 2 = 1
  he_ge2: 2 ≤ e
  prime: ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ z
  bal: (2 ^ a+1)*(z ^ e+1) * ∏ p ∈ P, (p+1) = 2^(a+1) * z ^ e * ∏ p ∈ P, p
  dvd_rhs_mem: ∀ q:ℕ, q.Prime → q ≠ 2 → q ≠ z → q ∣ (2 ^ a+1)*(z ^ e+1) * ∏ p ∈ P, (p+1) → q ∈ P
  not_sq_rhs: ∀ q:ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q^2 ∣ (2 ^ a+1)*(z ^ e+1) * ∏ p ∈ P, (p+1)
  closed: ∀ p ∈ P, ∀ q:ℕ, q.Prime → q ≠ 2 → q ≠ z → q ∣ p+1 → q ∈ P
  sqfree: ∀ p ∈ P, ∀ q:ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q^2 ∣ p+1
  uniq: ∀ q:ℕ, q.Prime → q ≠ 2 → q ≠ z → ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁+1 → q ∣ p₂+1 → p₁ = p₂
  mod3: ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ % 3 = 2 → p₂ % 3 = 2 → p₁ = p₂
  prod_eq: ∏ p ∈ P, (((p:ℚ)+1)/(p:ℚ)) =
    2*(((2 ^ a:ℕ):ℚ)/((2 ^ a+1:ℕ):ℚ))*(((z ^ e:ℕ):ℚ)/((z ^ e+1:ℕ):ℚ))
  v2_sum: (z ^ e+1).factorization 2 + ∑ p ∈ P, (p+1).factorization 2 = a+1
  v2_ze1: 1 ≤ (z ^ e+1).factorization 2
  vz_sum: (2 ^ a+1).factorization z + ∑ p ∈ P, (p+1).factorization z = e
private noncomputable def extract_H1Data {n z:ℕ} (hn: Erdos1052.IsUnitaryPerfect n)
    (hrep: ∀ p:ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z) (hz_ge: 1269 ≤ z) :
    H1Data n z := by
  have hpos: 0 < n := hn.2
  have hbal: ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul hn
  have h2mem: 2 ∈ n.primeFactors := two_mem_primeFactors hn
  have hz_all: z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n := (hrep z).mpr rfl
  have hz_prime: z.Prime := hz_all.1
  have hz2: z ≠ 2 := hz_all.2.1
  have hz_dvd: z ∣ n := (dvd_pow_self z (by decide: 2 ≠ 0)).trans hz_all.2.2
  have hzmem: z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz_prime, hz_dvd, hpos.ne'⟩
  have hzmem_e2: z ∈ n.primeFactors.erase 2 := mem_erase.mpr ⟨hz2, hzmem⟩
  let a := n.factorization 2
  let e := n.factorization z
  let P := (n.primeFactors.erase 2).erase z
  have ha_eq: a = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have ha_pos: 0 < a := (Nat.prime_two.dvd_iff_one_le_factorization hpos.ne').mp
    (Nat.dvd_of_mem_primeFactors h2mem)
  let t := padicValNat 2 a
  have ht_fac: t = a.factorization 2 := (Nat.factorization_def a Nat.prime_two).symm
  have ha_dvd_2t: 2 ^ t ∣ a := by
    rw [ht_fac]
    exact Nat.ordProj_dvd a 2
  let m := a/2 ^ t
  have hm_eq: a = 2 ^ t * m := (Nat.mul_div_cancel' ha_dvd_2t).symm
  have hm_odd: m % 2 = 1 := by
    by_contra hne
    have h2m: 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    rcases h2m with ⟨k, hk⟩
    have h2t1: 2^(t+1) ∣ a := ⟨k, by rw [hm_eq, hk, pow_succ]; ring⟩
    have hle: t+1 ≤ a.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization ha_pos.ne').mp h2t1
    omega
  have he_ge2: 2 ≤ e := (hz_prime.pow_dvd_iff_le_factorization hpos.ne').mp hz_all.2.2
  have hP_prime: ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ z := by
    intro p hp
    have hp1 := mem_erase.mp hp
    have hp2 := mem_erase.mp hp1.2
    exact ⟨Nat.prime_of_mem_primeFactors hp2.2, hp2.1, hp1.1⟩
  have hP_fac1: ∀ p ∈ P, n.factorization p = 1 := by
    intro p hp
    obtain ⟨hpp, hp2, hpz⟩ := hP_prime p hp
    have hpm: p ∈ n.primeFactors := (mem_erase.mp (mem_erase.mp hp).2).2
    have hge1: 1 ≤ n.factorization p := (hpp.dvd_iff_one_le_factorization hpos.ne').mp
      (Nat.dvd_of_mem_primeFactors hpm)
    have hlt2: ¬ 2 ≤ n.factorization p := fun h2 =>
      hpz ((hrep p).mp ⟨hpp, hp2, (hpp.pow_dvd_iff_le_factorization hpos.ne').mpr h2⟩)
    omega
  have hn_prod: n = 2 ^ a * z ^ e * ∏ p ∈ P, p := by
    have hself := (prod_primeFactors_pow_self hpos.ne').symm
    rw [← insert_erase h2mem, prod_insert (Finset.notMem_erase 2 _),
      ← insert_erase hzmem_e2, prod_insert (Finset.notMem_erase z _),
      ← mul_assoc] at hself
    have hPeq: ∏ p ∈ P, p ^ n.factorization p = ∏ p ∈ P, p :=
      prod_congr rfl fun p hp => by rw [hP_fac1 p hp, pow_one]
    rw [hPeq] at hself
    exact hself
  have hbal': (2 ^ a+1)*(z ^ e+1) * ∏ p ∈ P, (p+1) = 2^(a+1) * z ^ e * ∏ p ∈ P, p := by
    have hb := hbal
    rw [← insert_erase h2mem, prod_insert (Finset.notMem_erase 2 _),
      ← insert_erase hzmem_e2, prod_insert (Finset.notMem_erase z _),
      ← mul_assoc] at hb
    have hPeq: ∏ p ∈ P, (1 + p ^ n.factorization p) = ∏ p ∈ P, (p+1) :=
      prod_congr rfl fun p hp => by rw [hP_fac1 p hp, pow_one, add_comm]
    rw [hPeq, add_comm 1 (2 ^ a), add_comm 1 (z ^ e)] at hb
    rw [hb, hn_prod]; ring
  have hdvd_rhs_mem: ∀ q:ℕ, q.Prime → q ≠ 2 → q ≠ z →
      q ∣ (2 ^ a+1)*(z ^ e+1) * ∏ p ∈ P, (p+1) → q ∈ P := by
    intro q hq hq2 hqz hd
    rw [hbal'] at hd
    have h2n: q ∣ 2 * n := by rw [hn_prod]; convert hd using 1; ring
    have hqn: q ∣ n := by
      rcases hq.dvd_mul.mp h2n with hq_2 | hq_n
      · exact (hq2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) hq_2) hq.two_le)).elim
      · exact hq_n
    exact mem_erase.mpr ⟨hqz, mem_erase.mpr ⟨hq2,
      Nat.mem_primeFactors.mpr ⟨hq, hqn, hpos.ne'⟩⟩⟩
  have hnot_sq_rhs: ∀ q:ℕ, q.Prime → q ≠ 2 → q ≠ z →
      ¬ q^2 ∣ (2 ^ a+1)*(z ^ e+1) * ∏ p ∈ P, (p+1) := by
    intro q hq hq2 hqz hq2d
    rw [hbal'] at hq2d
    have h2n: q^2 ∣ 2 * n := by rw [hn_prod]; convert hq2d using 1; ring
    have hcop: Nat.Coprime (q^2) 2 := (hq.coprime_iff_not_dvd.mpr fun h =>
      hq2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) h) hq.two_le)).pow_left 2
    exact hqz ((hrep q).mp ⟨hq, hq2, hcop.dvd_of_dvd_mul_left h2n⟩)
  have hclosed: ∀ p ∈ P, ∀ q:ℕ, q.Prime → q ≠ 2 → q ≠ z → q ∣ p+1 → q ∈ P := by
    intro p hp q hq hq2 hqz hd
    exact hdvd_rhs_mem q hq hq2 hqz (hd.trans ((dvd_prod_of_mem (fun x => x+1) hp).trans (dvd_mul_left _ _)))
  have hsqfree: ∀ p ∈ P, ∀ q:ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q^2 ∣ p+1 := by
    intro p hp q hq hq2 hqz hd
    exact hnot_sq_rhs q hq hq2 hqz (hd.trans ((dvd_prod_of_mem (fun x => x+1) hp).trans (dvd_mul_left _ _)))
  have huniq: ∀ q:ℕ, q.Prime → q ≠ 2 → q ≠ z →
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁+1 → q ∣ p₂+1 → p₁ = p₂ := by
    intro q hq hq2 hqz p₁ hp₁ p₂ hp₂ hd1 hd2
    by_contra hne
    refine hnot_sq_rhs q hq hq2 hqz ?_
    have hp₂': p₂ ∈ P.erase p₁ := mem_erase.mpr ⟨Ne.symm hne, hp₂⟩
    have hprod_eq: ∏ p ∈ P, (p+1) = (p₁+1)*((p₂+1) * ∏ p ∈ (P.erase p₁).erase p₂, (p+1)) := by
      rw [← mul_prod_erase P (fun x => x+1) hp₁,
        ← mul_prod_erase (P.erase p₁) (fun x => x+1) hp₂']
    have hq2d: q^2 ∣ (p₁+1)*(p₂+1) := by rw [sq]; exact mul_dvd_mul hd1 hd2
    have hprod_dvd: (p₁+1)*(p₂+1) ∣ ∏ p ∈ P, (p+1) := by
      rw [hprod_eq, ← mul_assoc]; exact dvd_mul_right _ _
    exact (hq2d.trans hprod_dvd).trans (dvd_mul_left _ _)
  have hmod3: ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ % 3 = 2 → p₂ % 3 = 2 → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ h1 h2
    exact huniq 3 (by norm_num) (by decide) (by omega) p₁ hp₁ p₂ hp₂ (by omega) (by omega)
  have hP_ne0: ∏ p ∈ P, p ≠ 0 :=
    prod_ne_zero_iff.mpr fun p hp => (hP_prime p hp).1.ne_zero
  have hP1_ne0: ∏ p ∈ P, (p+1) ≠ 0 :=
    prod_ne_zero_iff.mpr fun p _ => Nat.add_one_ne_zero p
  have hv2_sum: (z ^ e+1).factorization 2 + ∑ p ∈ P, (p+1).factorization 2 = a+1 := by
    have hfac := congr_arg (fun x => x.factorization 2) hbal'
    rw [Nat.factorization_mul (mul_ne_zero (Nat.add_one_ne_zero _) (Nat.add_one_ne_zero _)) hP1_ne0,
      Nat.factorization_mul (Nat.add_one_ne_zero _) (Nat.add_one_ne_zero _),
      Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ hz_prime.ne_zero)) hP_ne0,
      Nat.factorization_mul (pow_ne_zero _ (by decide)) (pow_ne_zero _ hz_prime.ne_zero),
      Nat.factorization_prod (fun p _ => Nat.add_one_ne_zero p),
      Nat.factorization_prod (fun p hp => (hP_prime p hp).1.ne_zero)] at hfac
    simp only [Finsupp.add_apply, Finsupp.finsetSum_apply] at hfac
    have h2a1: (2 ^ a+1).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      have h2d: 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
      intro h; omega
    have hr1: (2^(a+1)).factorization 2 = a+1 := by
      rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
    have hr2: (z ^ e).factorization 2 = 0 := by
      rw [hz_prime.factorization_pow, Finsupp.single_eq_of_ne hz2.symm]
    have hr3: ∑ p ∈ P, p.factorization 2 = 0 := sum_eq_zero fun p hp => by
      rw [(hP_prime p hp).1.factorization, Finsupp.single_eq_of_ne (hP_prime p hp).2.1.symm]
    omega
  have hv2_ze1: 1 ≤ (z ^ e+1).factorization 2 := by
    have h2d: 2 ∣ z ^ e+1 := by
      have ho: Odd z := hz_prime.odd_of_ne_two hz2
      exact even_iff_two_dvd.mp ho.pow.add_one
    exact (Nat.prime_two.dvd_iff_one_le_factorization (Nat.add_one_ne_zero _)).mp h2d
  have hvz_sum: (2 ^ a+1).factorization z + ∑ p ∈ P, (p+1).factorization z = e := by
    have hfac := congr_arg (fun x => x.factorization z) hbal'
    rw [Nat.factorization_mul (mul_ne_zero (Nat.add_one_ne_zero _) (Nat.add_one_ne_zero _)) hP1_ne0,
      Nat.factorization_mul (Nat.add_one_ne_zero _) (Nat.add_one_ne_zero _),
      Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ hz_prime.ne_zero)) hP_ne0,
      Nat.factorization_mul (pow_ne_zero _ (by decide)) (pow_ne_zero _ hz_prime.ne_zero),
      Nat.factorization_prod (fun p _ => Nat.add_one_ne_zero p),
      Nat.factorization_prod (fun p hp => (hP_prime p hp).1.ne_zero)] at hfac
    simp only [Finsupp.add_apply, Finsupp.finsetSum_apply] at hfac
    have hze1: (z ^ e+1).factorization z = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      have hz_dvd_ze: z ∣ z ^ e := dvd_pow_self z (by omega)
      have h1: z ∣ 1 := (Nat.dvd_add_right hz_dvd_ze).mp hd
      exact hz_prime.not_dvd_one h1
    have hr1: (2^(a+1)).factorization z = 0 := by
      rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hz2]
    have hr2: (z ^ e).factorization z = e := by
      rw [hz_prime.factorization_pow, Finsupp.single_eq_same]
    have hr3: ∑ p ∈ P, p.factorization z = 0 := sum_eq_zero fun p hp => by
      rw [(hP_prime p hp).1.factorization, Finsupp.single_eq_of_ne (hP_prime p hp).2.2.symm]
    omega
  have hprod_pos: (0:ℚ) < ∏ p ∈ P, (p:ℚ) :=
    prod_pos fun p hp => Nat.cast_pos.mpr (hP_prime p hp).1.pos
  have hprod_eq_rat: ∏ p ∈ P, (((p:ℚ)+1)/(p:ℚ)) =
      2*(((2 ^ a:ℕ):ℚ)/((2 ^ a+1:ℕ):ℚ))*(((z ^ e:ℕ):ℚ)/((z ^ e+1:ℕ):ℚ)) := by
    have hbal_q: ((2 ^ a+1:ℕ):ℚ)*((z ^ e+1:ℕ):ℚ)*(∏ p ∈ P, ((p:ℚ)+1)) =
        2*((2 ^ a:ℕ):ℚ)*((z ^ e:ℕ):ℚ)*(∏ p ∈ P, (p:ℚ)) := by
      have hcast: (((2 ^ a+1)*(z ^ e+1) * ∏ p ∈ P, (p+1):ℕ):ℚ) =
          (((2^(a+1) * z ^ e * ∏ p ∈ P, p:ℕ):ℚ)) := by exact_mod_cast hbal'
      push_cast at hcast ⊢
      rw [pow_succ] at hcast
      linarith
    rw [prod_div_distrib]
    have h1: (0:ℚ) < ((2 ^ a+1:ℕ):ℚ) := Nat.cast_pos.mpr (Nat.add_one_pos _)
    have h2: (0:ℚ) < ((z ^ e+1:ℕ):ℚ) := Nat.cast_pos.mpr (Nat.add_one_pos _)
    field_simp [hprod_pos.ne', h1.ne', h2.ne']
    linarith
  exact ⟨P, a, e, t, m, hz_prime, hz2, hz_ge, ha_eq, ha_pos, rfl, hm_eq, hm_odd, he_ge2,
    hP_prime, hbal', hdvd_rhs_mem, hnot_sq_rhs, hclosed, hsqfree, huniq, hmod3,
    hprod_eq_rat, hv2_sum, hv2_ze1, hvz_sum⟩
private def rStep (P: Finset ℕ) (z:ℕ) (S: Finset ℕ): Finset ℕ :=
  P.filter (fun p => z ∣ p+1 ∨ ∃ r ∈ S, r ∣ p+1)
private lemma rStep_sub (P: Finset ℕ) (z:ℕ) (S: Finset ℕ): rStep P z S ⊆ P :=
  filter_subset _ P
private lemma rStep_mono (P: Finset ℕ) (z:ℕ) {S₁ S₂: Finset ℕ} (h: S₁ ⊆ S₂) :
    rStep P z S₁ ⊆ rStep P z S₂ := by
  classical
  intro p hp
  simp only [rStep, mem_filter] at hp ⊢
  refine ⟨hp.1, ?_⟩
  rcases hp.2 with hz | ⟨r, hr, hrd⟩
  · exact Or.inl hz
  · exact Or.inr ⟨r, h hr, hrd⟩
private lemma rStep_iter_mono (P: Finset ℕ) (z:ℕ) :
    ∀ k:ℕ, (rStep P z)^[k] ∅ ⊆ (rStep P z)^[k+1] ∅ := by
  intro k
  induction k with
  | zero => exact Finset.empty_subset _
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact rStep_mono P z ih
private lemma rStep_fixpoint (P: Finset ℕ) (z:ℕ) :
    rStep P z ((rStep P z)^[P.card] ∅) = (rStep P z)^[P.card] ∅ := by
  have hsub: ∀ k:ℕ, (rStep P z)^[k] ∅ ⊆ P := by
    intro k
    cases k with
    | zero => exact Finset.empty_subset P
    | succ k => rw [Function.iterate_succ_apply']; exact rStep_sub P z _
  have hfix: ∃ k ≤ P.card, (rStep P z)^[k+1] ∅ = (rStep P z)^[k] ∅ := by
    by_contra hno
    push Not at hno
    have hcard: ∀ k ≤ P.card+1, k ≤ ((rStep P z)^[k] ∅).card := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hlt: ((rStep P z)^[k] ∅).card < ((rStep P z)^[k+1] ∅).card :=
          card_lt_card (_root_.ssubset_iff_subset_ne.mpr ⟨rStep_iter_mono P z k, (hno k (by omega)).symm⟩)
        have := ih (by omega)
        omega
    have h1 := hcard (P.card+1) le_rfl
    have h2: ((rStep P z)^[P.card+1] ∅).card ≤ P.card := card_le_card (hsub (P.card+1))
    omega
  obtain ⟨k, hk_le, hk_eq⟩ := hfix
  have hconst: ∀ j:ℕ, (rStep P z)^[k + j] ∅ = (rStep P z)^[k] ∅ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show k+(j+1) = (k + j)+1 by omega, Function.iterate_succ_apply' (rStep P z), ih,
        ← Function.iterate_succ_apply' (rStep P z), hk_eq]
  have heq: (rStep P z)^[P.card] ∅ = (rStep P z)^[k] ∅ := by
    rw [show P.card = k+(P.card - k) by omega, hconst]
  rw [heq, ← Function.iterate_succ_apply' (rStep P z), hk_eq]
private noncomputable def RSet {n z:ℕ} (hD: H1Data n z): Finset ℕ :=
  (rStep hD.P z)^[hD.P.card] ∅
private noncomputable def QSet {n z:ℕ} (hD: H1Data n z): Finset ℕ :=
  hD.P \ RSet hD
private lemma RSet_sub {n z:ℕ} (hD: H1Data n z): RSet hD ⊆ hD.P := by
  unfold RSet
  cases h: hD.P.card with
  | zero => exact Finset.empty_subset _
  | succ k => rw [Function.iterate_succ_apply']; exact rStep_sub hD.P z _
private lemma RSet_fix {n z:ℕ} (hD: H1Data n z): rStep hD.P z (RSet hD) = RSet hD :=
  rStep_fixpoint hD.P z
private lemma RSet_ge {n z:ℕ} (hD: H1Data n z): ∀ p ∈ RSet hD, 2 * z - 1 ≤ p := by
  have hiter: ∀ k:ℕ, ∀ p ∈ (rStep hD.P z)^[k] ∅, 2 * z - 1 ≤ p := by
    intro k
    induction k with
    | zero => intro p hp; simp at hp
    | succ k ih =>
      intro p hp
      rw [Function.iterate_succ_apply'] at hp
      classical
      simp only [rStep, mem_filter] at hp
      obtain ⟨hpP, hcase⟩ := hp
      obtain ⟨hpp, hp2, _⟩ := hD.prime p hpP
      have h2d: 2 ∣ p+1 := by
        rcases hpp.eq_two_or_odd with h2 | hodd
        · exact (hp2 h2).elim
        · omega
      rcases hcase with hzd | ⟨r, hr, hrd⟩
      · have hcop: Nat.Coprime 2 z := coprime_two_of_prime hD.hz_prime hD.hz2
        have hle := Nat.le_of_dvd (Nat.add_one_pos p) (hcop.mul_dvd_of_dvd_of_dvd h2d hzd)
        omega
      · have hr_ge: 2 * z - 1 ≤ r := ih r hr
        have hrP: r ∈ hD.P := by
          have hsub: (rStep hD.P z)^[k] ∅ ⊆ hD.P := by
            cases k with
            | zero => exact Finset.empty_subset _
            | succ j => rw [Function.iterate_succ_apply']; exact rStep_sub hD.P z _
          exact hsub hr
        obtain ⟨hrp, hr2, _⟩ := hD.prime r hrP
        have hcop: Nat.Coprime 2 r := coprime_two_of_prime hrp hr2
        have hle := Nat.le_of_dvd (Nat.add_one_pos p) (hcop.mul_dvd_of_dvd_of_dvd h2d hrd)
        omega
  exact hiter hD.P.card
private lemma QSet_closed_elem {n z:ℕ} (hD: H1Data n z) :
    ∀ p ∈ QSet hD, ∀ q:ℕ, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ QSet hD := by
  intro p hp q hq hq2 hd
  have hpP: p ∈ hD.P := (mem_sdiff.mp hp).1
  have hpNotR: p ∉ RSet hD := (mem_sdiff.mp hp).2
  have hqz: q ≠ z := by
    intro heq
    apply hpNotR
    rw [← RSet_fix hD]
    classical
    simp only [rStep, mem_filter]
    exact ⟨hpP, Or.inl (heq ▸ hd)⟩
  have hqP: q ∈ hD.P := hD.closed p hpP q hq hq2 hqz hd
  refine mem_sdiff.mpr ⟨hqP, fun hqR => hpNotR ?_⟩
  rw [← RSet_fix hD]
  classical
  simp only [rStep, mem_filter]
  exact ⟨hpP, Or.inr ⟨q, hqR, hd⟩⟩
private lemma QSet_dvd_two_pow {n z:ℕ} (hD: H1Data n z) :
    (∏ p ∈ QSet hD, (p+1)) ∣ 2^(∑ p ∈ QSet hD, (p+1).factorization 2) * ∏ p ∈ QSet hD, p := by
  have hQsub: QSet hD ⊆ hD.P := sdiff_subset
  have hL0: ∏ p ∈ QSet hD, (p+1) ≠ 0 :=
    prod_ne_zero_iff.mpr fun p _ => Nat.add_one_ne_zero p
  have hQ0: ∏ p ∈ QSet hD, p ≠ 0 :=
    prod_ne_zero_iff.mpr fun p hp => (hD.prime p (hQsub hp)).1.ne_zero
  have hR0: 2^(∑ p ∈ QSet hD, (p+1).factorization 2) * ∏ p ∈ QSet hD, p ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by decide)) hQ0
  rw [← Nat.factorization_le_iff_dvd hL0 hR0]
  intro q
  rw [Nat.factorization_prod (fun p _ => Nat.add_one_ne_zero p),
    Nat.factorization_mul (pow_ne_zero _ (by decide)) hQ0,
    Nat.factorization_prod (fun p hp => (hD.prime p (hQsub hp)).1.ne_zero)]
  simp only [Finsupp.add_apply, Finsupp.finsetSum_apply]
  by_cases hq2: q = 2
  · subst hq2
    rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
    omega
  · by_cases hqp: q.Prime
    · by_cases hdiv: ∃ p ∈ QSet hD, q ∣ p+1
      · obtain ⟨p₀, hp₀, hd₀⟩ := hdiv
        have hqQ: q ∈ QSet hD := QSet_closed_elem hD p₀ hp₀ q hqp hq2 hd₀
        have hqz: q ≠ z := (hD.prime q (hQsub hqQ)).2.2
        have hsum_le1: ∑ p ∈ QSet hD, (p+1).factorization q ≤ 1 := by
          have hzero: ∀ p ∈ (QSet hD).erase p₀, (p+1).factorization q = 0 := by
            intro p hp
            apply Nat.factorization_eq_zero_of_not_dvd
            intro hdp
            have := hD.uniq q hqp hq2 hqz p (hQsub (mem_of_mem_erase hp)) p₀ (hQsub hp₀) hdp hd₀
            exact Finset.ne_of_mem_erase hp this
          rw [← Finset.add_sum_erase (QSet hD) _ hp₀, sum_eq_zero hzero, add_zero]
          by_contra hge2
          exact hD.sqfree p₀ (hQsub hp₀) q hqp hq2 hqz
            ((hqp.pow_dvd_iff_le_factorization (Nat.add_one_ne_zero p₀)).mpr (by omega))
        have hrhs_ge1: 1 ≤ ∑ p ∈ QSet hD, p.factorization q := by
          rw [← Finset.add_sum_erase (QSet hD) _ hqQ, hqp.factorization, Finsupp.single_eq_same]
          omega
        omega
      · push Not at hdiv
        have hzero: ∑ p ∈ QSet hD, (p+1).factorization q = 0 := sum_eq_zero fun p hp =>
          Nat.factorization_eq_zero_of_not_dvd (hdiv p hp)
        omega
    · have hzero: ∑ p ∈ QSet hD, (p+1).factorization q = 0 := sum_eq_zero fun p _ =>
        Nat.factorization_eq_zero_of_not_prime (p+1) hqp
      omega
private lemma QSet_closed_ThmA {n z:ℕ} (hD: H1Data n z): ThmA.Closed (QSet hD) := by
  refine ⟨fun p hp => ?_, ∑ p ∈ QSet hD, (p+1).factorization 2, QSet_dvd_two_pow hD⟩
  have h := hD.prime p (sdiff_subset hp)
  exact ⟨h.1, h.2.1⟩
private lemma rho_eq_prod {S: Finset ℕ} (hS: ∀ p ∈ S, 2 ≤ p) :
    ThmA.rho S = ∏ p ∈ S, (((p:ℚ)+1)/(p:ℚ)) := by
  unfold ThmA.rho
  refine prod_congr rfl fun p hp => ?_
  have hp2q: (2:ℚ) ≤ (p:ℚ) := by exact_mod_cast hS p hp
  have hp0: (p:ℚ) ≠ 0 := by linarith
  field_simp [hp0]
private lemma prod_P_eq_Q_mul_R {n z:ℕ} (hD: H1Data n z) :
    ∏ p ∈ hD.P, (((p:ℚ)+1)/(p:ℚ)) =
      (∏ p ∈ QSet hD, (((p:ℚ)+1)/(p:ℚ)))*(∏ p ∈ RSet hD, (((p:ℚ)+1)/(p:ℚ))) := by
  unfold QSet
  exact (prod_sdiff (RSet_sub hD)).symm
private lemma rho_Q_lt_two {n z:ℕ} (hD: H1Data n z): ThmA.rho (QSet hD) < 2 := by
  rw [rho_eq_prod (S := QSet hD) (fun p hp => (hD.prime p (sdiff_subset hp)).1.two_le)]
  have hR_ge1: 1 ≤ ∏ p ∈ RSet hD, (((p:ℚ)+1)/(p:ℚ)) :=
    one_le_prod_rat _ _ fun p hp => by
      have: (2:ℚ) ≤ p := by exact_mod_cast (hD.prime p (RSet_sub hD hp)).1.two_le
      rw [one_le_div (by linarith)]; linarith
  have hQ_nn: 0 ≤ ∏ p ∈ QSet hD, (((p:ℚ)+1)/(p:ℚ)) :=
    prod_nonneg fun p hp => by
      have: (2:ℚ) ≤ p := by exact_mod_cast (hD.prime p (sdiff_subset hp)).1.two_le
      positivity
  have hP_lt2: ∏ p ∈ hD.P, (((p:ℚ)+1)/(p:ℚ)) < 2 := by
    rw [hD.prod_eq]
    have h1: (((2 ^ hD.a:ℕ):ℚ)/((2 ^ hD.a+1:ℕ):ℚ)) < 1 := by
      rw [div_lt_one (Nat.cast_pos.mpr (Nat.add_one_pos _))]
      exact Nat.cast_lt.mpr (Nat.lt_succ_self _)
    have h2: (((z ^ hD.e:ℕ):ℚ)/((z ^ hD.e+1:ℕ):ℚ)) < 1 := by
      rw [div_lt_one (Nat.cast_pos.mpr (Nat.add_one_pos _))]
      exact Nat.cast_lt.mpr (Nat.lt_succ_self _)
    have h1pos: (0:ℚ) < (((2 ^ hD.a:ℕ):ℚ)/((2 ^ hD.a+1:ℕ):ℚ)) :=
      div_pos (Nat.cast_pos.mpr (Nat.pow_pos (by decide))) (Nat.cast_pos.mpr (Nat.add_one_pos _))
    nlinarith
  have hle: ∏ p ∈ QSet hD, (((p:ℚ)+1)/(p:ℚ)) ≤ ∏ p ∈ hD.P, (((p:ℚ)+1)/(p:ℚ)) := by
    rw [prod_P_eq_Q_mul_R hD]
    exact le_mul_of_one_le_right hQ_nn hR_ge1
  linarith
private lemma theorem_5_6 {n z:ℕ} (hD: H1Data n z): z ≤ 2 ^ hD.a+1 := by
  by_cases hzd: z ∣ 2 ^ hD.a+1
  · exact Nat.le_of_dvd (Nat.add_one_pos _) hzd
  · by_cases hexR: ∃ q ∈ RSet hD, q ∣ 2 ^ hD.a+1
    · obtain ⟨q, hqR, hqd⟩ := hexR
      have h1 := RSet_ge hD q hqR
      have h2 := Nat.le_of_dvd (Nat.add_one_pos _) hqd
      have := hD.hz_ge
      omega
    · push Not at hexR
      exfalso
      have hA_fac: ∀ q:ℕ, q.Prime → q ∣ 2 ^ hD.a+1 → q ∈ QSet hD := by
        intro q hq hqd
        have hq2: q ≠ 2 := by
          intro h2; subst h2
          have h2a: 2 ∣ 2 ^ hD.a := dvd_pow_self 2 hD.ha_pos.ne'
          omega
        have hqz: q ≠ z := fun heq => hzd (heq ▸ hqd)
        have hqP: q ∈ hD.P :=
          hD.dvd_rhs_mem q hq hq2 hqz (hqd.trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
        exact mem_sdiff.mpr ⟨hqP, fun hqR => hexR q hqR hqd⟩
      have hQsub: QSet hD ⊆ hD.P := sdiff_subset
      have hA_dvd_prodQ: (2 ^ hD.a+1)*(∏ p ∈ QSet hD, (p+1)) ∣
          2^(∑ p ∈ QSet hD, (p+1).factorization 2) * ∏ p ∈ QSet hD, p := by
        have hL0: (2 ^ hD.a+1)*(∏ p ∈ QSet hD, (p+1)) ≠ 0 :=
          mul_ne_zero (Nat.add_one_ne_zero _) (prod_ne_zero_iff.mpr fun p _ => Nat.add_one_ne_zero p)
        have hQ0: ∏ p ∈ QSet hD, p ≠ 0 :=
          prod_ne_zero_iff.mpr fun p hp => (hD.prime p (hQsub hp)).1.ne_zero
        have hR0: 2^(∑ p ∈ QSet hD, (p+1).factorization 2) * ∏ p ∈ QSet hD, p ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ (by decide)) hQ0
        have hdvdQ := QSet_dvd_two_pow hD
        rw [← Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr fun p _ => Nat.add_one_ne_zero p) hR0] at hdvdQ
        rw [← Nat.factorization_le_iff_dvd hL0 hR0]
        intro q
        rw [Nat.factorization_mul (Nat.add_one_ne_zero _)
          (prod_ne_zero_iff.mpr fun p _ => Nat.add_one_ne_zero p), Finsupp.add_apply]
        by_cases hqA: q ∣ 2 ^ hD.a+1
        · by_cases hqp: q.Prime
          · have hqQ: q ∈ QSet hD := hA_fac q hqp hqA
            have hq2: q ≠ 2 := (hD.prime q (hQsub hqQ)).2.1
            have hqz: q ≠ z := (hD.prime q (hQsub hqQ)).2.2
            have hA_fac1: (2 ^ hD.a+1).factorization q ≤ 1 := by
              by_contra hge2
              exact hD.not_sq_rhs q hqp hq2 hqz
                (((hqp.pow_dvd_iff_le_factorization (Nat.add_one_ne_zero _)).mpr (by omega)).trans
                  ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
            have hP_fac0: (∏ p ∈ QSet hD, (p+1)).factorization q = 0 := by
              apply Nat.factorization_eq_zero_of_not_dvd
              intro hqP1
              have hq2d: q^2 ∣ (2 ^ hD.a+1)*(∏ p ∈ QSet hD, (p+1)) := by
                rw [sq]; exact mul_dvd_mul hqA hqP1
              have hsub_dvd: ∏ p ∈ QSet hD, (p+1) ∣ ∏ p ∈ hD.P, (p+1) :=
                prod_dvd_prod_of_subset (QSet hD) hD.P (fun p => p+1) hQsub
              have hfull: (2 ^ hD.a+1)*(∏ p ∈ QSet hD, (p+1)) ∣
                  (2 ^ hD.a+1)*(z ^ hD.e+1) * ∏ p ∈ hD.P, (p+1) := by
                calc (2 ^ hD.a+1)*(∏ p ∈ QSet hD, (p+1))
                    ∣ (2 ^ hD.a+1)*(∏ p ∈ hD.P, (p+1)) := mul_dvd_mul_left _ hsub_dvd
                  _ ∣ (z ^ hD.e+1)*((2 ^ hD.a+1)*(∏ p ∈ hD.P, (p+1))) := dvd_mul_left _ _
                  _ = (2 ^ hD.a+1)*(z ^ hD.e+1) * ∏ p ∈ hD.P, (p+1) := by ring
              exact hD.not_sq_rhs q hqp hq2 hqz (hq2d.trans hfull)
            have hrhs_ge1: 1 ≤ (2^(∑ p ∈ QSet hD, (p+1).factorization 2) * ∏ p ∈ QSet hD, p).factorization q := by
              rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) hQ0,
                Nat.factorization_prod (fun p hp => (hD.prime p (hQsub hp)).1.ne_zero),
                Finsupp.add_apply, Finsupp.finsetSum_apply]
              have hq1: 1 ≤ ∑ p ∈ QSet hD, p.factorization q := by
                rw [← Finset.add_sum_erase (QSet hD) (fun p => p.factorization q) hqQ,
                  hqp.factorization, Finsupp.single_eq_same]
                omega
              omega
            omega
          · rw [Nat.factorization_eq_zero_of_not_prime _ hqp, zero_add]
            exact hdvdQ q
        · rw [Nat.factorization_eq_zero_of_not_dvd hqA, zero_add]
          exact hdvdQ q
      have hex_p0: ∃ p₀ ∈ RSet hD, True := by
        have hvz0: (2 ^ hD.a+1).factorization z = 0 := Nat.factorization_eq_zero_of_not_dvd hzd
        have hsum_pos: 0 < ∑ p ∈ hD.P, (p+1).factorization z := by
          have := hD.vz_sum; have := hD.he_ge2; omega
        obtain ⟨p₀, hp₀P, hp₀_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
        have hz_dvd_p0: z ∣ p₀+1 :=
          (hD.hz_prime.dvd_iff_one_le_factorization (Nat.add_one_ne_zero p₀)).mpr (by omega)
        refine ⟨p₀, ?_, trivial⟩
        rw [← RSet_fix hD]
        classical
        simp only [rStep, mem_filter]
        exact ⟨hp₀P, Or.inl hz_dvd_p0⟩
      obtain ⟨p₀, hp₀R, _⟩ := hex_p0
      have hp₀_v2: 1 ≤ (p₀+1).factorization 2 := by
        obtain ⟨hpp, hp2, _⟩ := hD.prime p₀ (RSet_sub hD hp₀R)
        have h2d: 2 ∣ p₀+1 := by
          rcases hpp.eq_two_or_odd with h2 | hodd
          · exact (hp2 h2).elim
          · omega
        exact (Nat.prime_two.dvd_iff_one_le_factorization (Nat.add_one_ne_zero p₀)).mp h2d
      have hC_le: ∑ p ∈ QSet hD, (p+1).factorization 2 ≤ hD.a - 1 := by
        have hsplit: ∑ p ∈ QSet hD, (p+1).factorization 2 + ∑ p ∈ RSet hD, (p+1).factorization 2 =
            ∑ p ∈ hD.P, (p+1).factorization 2 := sum_sdiff (RSet_sub hD)
        have hR_ge1: 1 ≤ ∑ p ∈ RSet hD, (p+1).factorization 2 := by
          rw [← Finset.add_sum_erase (RSet hD) _ hp₀R]
          omega
        have := hD.v2_sum; have := hD.v2_ze1
        omega
      have hle_prod: (2 ^ hD.a+1)*(∏ p ∈ QSet hD, (p+1)) ≤
          2^(∑ p ∈ QSet hD, (p+1).factorization 2) * ∏ p ∈ QSet hD, p :=
        Nat.le_of_dvd (mul_pos (Nat.pow_pos (by decide))
          (prod_pos fun p hp => (hD.prime p (hQsub hp)).1.pos)) hA_dvd_prodQ
      have hprod_le: ∏ p ∈ QSet hD, p ≤ ∏ p ∈ QSet hD, (p+1) :=
        prod_le_prod' fun p _ => Nat.le_succ p
      have hpow_le: 2^(∑ p ∈ QSet hD, (p+1).factorization 2) ≤ 2^(hD.a - 1) :=
        Nat.pow_le_pow_right (by decide) hC_le
      have hpow_lt: 2^(hD.a - 1) < 2 ^ hD.a+1 := by
        have: 2^(hD.a - 1) ≤ 2 ^ hD.a := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hQpos: 0 < ∏ p ∈ QSet hD, p :=
        prod_pos fun p hp => (hD.prime p (hQsub hp)).1.pos
      have h1: (2 ^ hD.a+1)*(∏ p ∈ QSet hD, p) ≤ (2 ^ hD.a+1)*(∏ p ∈ QSet hD, (p+1)) :=
        Nat.mul_le_mul_left _ hprod_le
      have h2: 2^(∑ p ∈ QSet hD, (p+1).factorization 2) * ∏ p ∈ QSet hD, p ≤
          2^(hD.a - 1) * ∏ p ∈ QSet hD, p :=
        Nat.mul_le_mul_right _ hpow_le
      have h3: 2^(hD.a - 1) * ∏ p ∈ QSet hD, p < (2 ^ hD.a+1) * ∏ p ∈ QSet hD, p :=
        Nat.mul_lt_mul_of_pos_right hpow_lt hQpos
      omega
private noncomputable def gRSet {n z:ℕ} (hD: H1Data n z) (p:ℕ): ℕ :=
  letI := Classical.decEq ℕ
  let s := (RSet hD).filter (fun r => r ∣ p+1)
  if h: s.Nonempty then s.min' h else 0
private lemma gRSet_spec {n z:ℕ} (hD: H1Data n z) (p:ℕ) :
    (gRSet hD p ∈ RSet hD ∧ gRSet hD p ∣ p+1) ∨
    (gRSet hD p = 0 ∧ ∀ r ∈ RSet hD, ¬ r ∣ p+1) := by
  classical
  unfold gRSet
  dsimp only
  split_ifs with h
  · left
    have hm := mem_filter.mp (Finset.min'_mem _ h)
    exact hm
  · right
    refine ⟨rfl, fun r hr hrd => h ⟨r, mem_filter.mpr ⟨hr, hrd⟩⟩⟩
private lemma rho_R_le_roots {n z:ℕ} (hD: H1Data n z) :
    ∏ p ∈ RSet hD, (((p:ℚ)+1)/(p:ℚ)) ≤
      ∏ r ∈ (RSet hD).filter (fun p => gRSet hD p ∉ RSet hD), B r := by
  refine path_bound (gRSet hD) (RSet hD) ?_ ?_ ?_
  · intro p hp; exact (hD.prime p (RSet_sub hD hp)).1.two_le
  · intro p hp hgp
    have hpP := RSet_sub hD hp
    have h2d: 2 ∣ p+1 := by
      rcases (hD.prime p hpP).1.eq_two_or_odd with h2 | hodd
      · exact ((hD.prime p hpP).2.1 h2).elim
      · omega
    rcases gRSet_spec hD p with ⟨hgrR, hgrd⟩ | ⟨hg0, _⟩
    · have hcop := coprime_two_of_prime (hD.prime _ (RSet_sub hD hgrR)).1 (hD.prime _ (RSet_sub hD hgrR)).2.1
      exact Nat.le_of_dvd (Nat.add_one_pos p) (hcop.mul_dvd_of_dvd_of_dvd h2d hgrd)
    · rw [hg0] at hgp
      exact ((hD.prime 0 (RSet_sub hD hgp)).1.ne_zero rfl).elim
  · intro p hp p' hp' hgp heq
    rcases gRSet_spec hD p with ⟨hgrR, hgrd⟩ | ⟨hg0, _⟩
    · rcases gRSet_spec hD p' with ⟨_, hgrd'⟩ | ⟨hg0', _⟩
      · obtain ⟨hqp, hq2, hqz⟩ := hD.prime (gRSet hD p) (RSet_sub hD hgrR)
        exact hD.uniq (gRSet hD p) hqp hq2 hqz p (RSet_sub hD hp) p' (RSet_sub hD hp') hgrd (heq ▸ hgrd')
      · rw [hg0'] at heq
        rw [heq] at hgp
        exact ((hD.prime 0 (RSet_sub hD hgp)).1.ne_zero rfl).elim
    · rw [hg0] at hgp
      exact ((hD.prime 0 (RSet_sub hD hgp)).1.ne_zero rfl).elim
private lemma R0_root_props {n z:ℕ} (hD: H1Data n z) {r:ℕ}
    (hr: r ∈ (RSet hD).filter (fun p => gRSet hD p ∉ RSet hD)) :
    r ∈ RSet hD ∧ z ∣ r+1 ∧ (∀ q ∈ RSet hD, ¬ q ∣ r+1) ∧
    (∀ q:ℕ, q.Prime → q ≠ 2 → q ≠ z → q ∣ r+1 → q ∈ QSet hD) := by
  have hrR: r ∈ RSet hD := (mem_filter.mp hr).1
  have hnot: gRSet hD r ∉ RSet hD := (mem_filter.mp hr).2
  have hnoR: ∀ q ∈ RSet hD, ¬ q ∣ r+1 := by
    rcases gRSet_spec hD r with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact (hnot h1).elim
    · exact h2
  have hzd: z ∣ r+1 := by
    have hr' := hrR
    rw [← RSet_fix hD] at hr'
    classical
    simp only [rStep, mem_filter] at hr'
    rcases hr'.2 with hz | ⟨q, hqR, hqd⟩
    · exact hz
    · exact (hnoR q hqR hqd).elim
  refine ⟨hrR, hzd, hnoR, fun q hq hq2 hqz hqd => ?_⟩
  have hqP := hD.closed r (RSet_sub hD hrR) q hq hq2 hqz hqd
  exact mem_sdiff.mpr ⟨hqP, fun hqR => hnoR q hqR hqd⟩
private lemma pure_R0_form {n z:ℕ} (hD: H1Data n z) {r:ℕ}
    (hr: r ∈ (RSet hD).filter (fun p => gRSet hD p ∉ RSet hD))
    (hpure: ∀ q ∈ QSet hD, ¬ q ∣ r+1) :
    r+1 = 2^(r+1).factorization 2 * z^(r+1).factorization z ∧
    1 ≤ (r+1).factorization 2 ∧ 1 ≤ (r+1).factorization z := by
  obtain ⟨hrR, hzd, _, hqQ⟩ := R0_root_props hD hr
  have hrP := RSet_sub hD hrR
  have h2d: 2 ∣ r+1 := by
    rcases (hD.prime r hrP).1.eq_two_or_odd with h2 | hodd
    · exact ((hD.prime r hrP).2.1 h2).elim
    · omega
  have h2ge1: 1 ≤ (r+1).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (Nat.add_one_ne_zero r)).mp h2d
  have hzge1: 1 ≤ (r+1).factorization z :=
    (hD.hz_prime.dvd_iff_one_le_factorization (Nat.add_one_ne_zero r)).mp hzd
  have hpf: (r+1).primeFactors = {2, z} := by
    ext q
    simp only [Nat.mem_primeFactors, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hq, hqd, _⟩
      by_cases hq2: q = 2; · exact Or.inl hq2
      by_cases hqz: q = z; · exact Or.inr hqz
      exact (hpure q (hqQ q hq hq2 hqz hqd) hqd).elim
    · rintro (rfl | rfl)
      · exact ⟨Nat.prime_two, h2d, Nat.add_one_ne_zero r⟩
      · exact ⟨hD.hz_prime, hzd, Nat.add_one_ne_zero r⟩
  have hself := (prod_primeFactors_pow_self (Nat.add_one_ne_zero r)).symm
  rw [hpf, prod_pair hD.hz2.symm] at hself
  exact ⟨hself, h2ge1, hzge1⟩
private lemma prod_pure_zpow_le {n z:ℕ} (hD: H1Data n z) {S: Finset ℕ} {a0:ℕ}
    (ha0: 1 ≤ a0)
    (hS: ∀ r ∈ S, r+1 = 2^(r+1).factorization 2 * z^(r+1).factorization z ∧
      1 ≤ (r+1).factorization 2 ∧ a0 ≤ (r+1).factorization z) :
    ∏ r ∈ S, B r ≤ (((z ^ a0:ℕ):ℚ)+2)/(((z ^ a0:ℕ):ℚ) - 2) := by
  classical
  set J: Finset ℕ := S.image (fun r => (r+1).factorization z)
  rw [← prod_fiberwise_of_maps_to (s := S) (t := J)
    (g := fun r => (r+1).factorization z) (f := B) (fun r hr => mem_image_of_mem _ hr)]
  have hz4: 4 ≤ z := by have := hD.hz_ge; omega
  have hfib: ∀ j ∈ J,
      ∏ r ∈ S.filter (fun r => (r+1).factorization z = j), B r ≤
        ((z ^ j:ℕ):ℚ)/(((z ^ j:ℕ):ℚ) - 2) := by
    intro j hj
    obtain ⟨r₀, hr₀, rfl⟩ := mem_image.mp hj
    have hj_ge: a0 ≤ (r₀+1).factorization z := (hS r₀ hr₀).2.2
    let Fj := S.filter (fun r => (r+1).factorization z = (r₀+1).factorization z)
    set Z := z^(r₀+1).factorization z
    have hZ4: 4 ≤ Z := hz4.trans (Nat.le_self_pow (by omega) z)
    have htb := tail_bound Fj.card Fj (2 * Z - 1) rfl (by omega)
      (fun r hr => by
        have hrS := (mem_filter.mp hr).1
        have hjeq := (mem_filter.mp hr).2
        have hform := hS r hrS
        have h2le: 2 ≤ 2^(r+1).factorization 2 := by
          calc 2 = 2^1 := by ring
            _ ≤ 2^(r+1).factorization 2 := Nat.pow_le_pow_right (by decide) hform.2.1
        have hmul := Nat.mul_le_mul_right Z h2le
        have hre: r+1 = 2^(r+1).factorization 2 * Z := by
          dsimp only [Z]; rw [← hjeq]; exact hform.1
        omega)
      (fun r hr s hs hlt => by
        have hrS := (mem_filter.mp hr).1
        have hsS := (mem_filter.mp hs).1
        have hjeq_r := (mem_filter.mp hr).2
        have hjeq_s := (mem_filter.mp hs).2
        have hfr: r+1 = 2^(r+1).factorization 2 * Z := by
          dsimp only [Z]; rw [← hjeq_r]; exact (hS r hrS).1
        have hfs: s+1 = 2^(s+1).factorization 2 * Z := by
          dsimp only [Z]; rw [← hjeq_s]; exact (hS s hsS).1
        have hklt: (r+1).factorization 2 < (s+1).factorization 2 := by
          by_contra hge
          have := Nat.mul_le_mul_right Z (Nat.pow_le_pow_right (by decide: 1 ≤ 2) (by omega: (s+1).factorization 2 ≤ (r+1).factorization 2))
          omega
        have hpow: 2*2^(r+1).factorization 2 ≤ 2^(s+1).factorization 2 := by
          calc 2*2^(r+1).factorization 2 = 2^((r+1).factorization 2+1) := by ring
            _ ≤ 2^(s+1).factorization 2 := Nat.pow_le_pow_right (by decide) hklt
        have hmul := Nat.mul_le_mul_right Z hpow
        have hre: 2*(2^(r+1).factorization 2 * Z) ≤ 2^(s+1).factorization 2 * Z := by
          simpa [mul_assoc] using hmul
        omega)
    refine htb.trans_eq ?_
    rw [Nat.cast_sub (by omega: 1 ≤ 2 * Z), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hZq: (4:ℚ) ≤ (Z:ℚ) := by exact_mod_cast hZ4
    rw [div_eq_div_iff (by linarith) (by linarith)]
    ring
  have htb2 := tail_bound_z2 z hz4 J.card J a0 rfl ha0 fun j hj => by
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hj
    exact (hS r hr).2.2
  refine (prod_le_prod (fun j _ => prod_nonneg fun r hr => ?_) hfib).trans htb2
  have hform := hS r (mem_filter.mp hr).1
  have h1: 2 ≤ 2^(r+1).factorization 2 := by
    calc 2 = 2^1 := by ring
      _ ≤ 2^(r+1).factorization 2 := Nat.pow_le_pow_right (by decide) hform.2.1
  have h2: 4 ≤ z^(r+1).factorization z := hz4.trans (Nat.le_self_pow (by omega) z)
  exact (B_pos (by nlinarith)).le
private lemma rho_R_general_le {n z:ℕ} (hD: H1Data n z) :
    ∏ p ∈ RSet hD, (((p:ℚ)+1)/(p:ℚ)) ≤
      (((z:ℚ)+2)/((z:ℚ) - 2))*(((z:ℚ)+2)/(z:ℚ)) := by
  classical
  refine (rho_R_le_roots hD).trans ?_
  let R0 := (RSet hD).filter (fun p => gRSet hD p ∉ RSet hD)
  let R0_pure := R0.filter (fun r => ∀ q ∈ QSet hD, ¬ q ∣ r+1)
  let R0_mix := R0.filter (fun r => ¬ ∀ q ∈ QSet hD, ¬ q ∣ r+1)
  have hsplit: ∏ r ∈ R0, B r = (∏ r ∈ R0_pure, B r)*(∏ r ∈ R0_mix, B r) :=
    (prod_filter_mul_prod_filter_not R0 (fun r => ∀ q ∈ QSet hD, ¬ q ∣ r+1) B).symm
  rw [hsplit]
  have hpure_le: ∏ r ∈ R0_pure, B r ≤ ((z:ℚ)+2)/((z:ℚ) - 2) := by
    have h := prod_pure_zpow_le hD (a0 := 1) le_rfl (fun r hr =>
      pure_R0_form hD (mem_filter.mp hr).1 (mem_filter.mp hr).2)
    simpa only [pow_one] using h
  have hmix_le: ∏ r ∈ R0_mix, B r ≤ ((z:ℚ)+2)/(z:ℚ) := by
    let f: ℕ → ℕ := fun r =>
      let s := (QSet hD).filter (fun q => q ∣ r+1)
      if h: s.Nonempty then s.min' h else 0
    have hf_spec: ∀ r ∈ R0_mix, f r ∈ QSet hD ∧ f r ∣ r+1 := by
      intro r hr
      have hne: ((QSet hD).filter (fun q => q ∣ r+1)).Nonempty := by
        have hnot := (mem_filter.mp hr).2
        push Not at hnot
        obtain ⟨q, hqQ, hqd⟩ := hnot
        exact ⟨q, mem_filter.mpr ⟨hqQ, hqd⟩⟩
      dsimp only [f]
      rw [dif_pos hne]
      exact mem_filter.mp (Finset.min'_mem _ hne)
    have hf_inj: Set.InjOn f (R0_mix: Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 := hf_spec r₁ hr₁
      have h2 := hf_spec r₂ hr₂
      obtain ⟨hqp, hq2, hqz⟩ := hD.prime (f r₁) (sdiff_subset h1.1)
      have hr₁P := RSet_sub hD (mem_filter.mp (mem_filter.mp hr₁).1).1
      have hr₂P := RSet_sub hD (mem_filter.mp (mem_filter.mp hr₂).1).1
      exact hD.uniq (f r₁) hqp hq2 hqz r₁ hr₁P r₂ hr₂P h1.2 (heq ▸ h2.2)
    have hge: ∀ r ∈ R0_mix, 2*1 * z * f r - 1 ≤ r := by
      intro r hr
      have hf := hf_spec r hr
      obtain ⟨hrR, hzd, _, _⟩ := R0_root_props hD (mem_filter.mp hr).1
      have hrP := RSet_sub hD hrR
      have h2d: 2 ∣ r+1 := by
        rcases (hD.prime r hrP).1.eq_two_or_odd with h2 | hodd
        · exact ((hD.prime r hrP).2.1 h2).elim
        · omega
      obtain ⟨hqp, hq2, hqz⟩ := hD.prime (f r) (sdiff_subset hf.1)
      have hcop1: Nat.Coprime 2 z := coprime_two_of_prime hD.hz_prime hD.hz2
      have hcop2: Nat.Coprime (2 * z) (f r) :=
        (coprime_two_of_prime hqp hq2).mul_left
          ((hD.hz_prime.coprime_iff_not_dvd).mpr fun hd =>
            hqz ((Nat.prime_dvd_prime_iff_eq hD.hz_prime hqp).mp hd).symm)
      have hd := hcop2.mul_dvd_of_dvd_of_dvd (hcop1.mul_dvd_of_dvd_of_dvd h2d hzd) hf.2
      have hle := Nat.le_of_dvd (Nat.add_one_pos r) hd
      have hre: 2*1 * z * f r = 2 * z * f r := by ring
      omega
    set k := (3 * z)/4
    have hk_pos: 1 ≤ k := by have := hD.hz_ge; omega
    have hpow := prod_mixed_pow_le (S := R0_mix) (Qsub := QSet hD) (f := f) (c := 1) (z := z) (k := k)
      le_rfl (by have := hD.hz_ge; omega)
      (fun q hq => (hD.prime q (sdiff_subset hq)).1.two_le)
      (fun r hr => (hf_spec r hr).1) hf_inj hge
      (fun q hq => by
        obtain ⟨hqp, hq2, _⟩ := hD.prime q (sdiff_subset hq)
        have hq3: 3 ≤ q := by have := hqp.two_le; omega
        have hk4: 4 * k ≤ 3 * z := Nat.mul_div_le (3 * z) 4
        nlinarith)
    have hQlt2: ∏ q ∈ QSet hD, (((q:ℚ)+1)/(q:ℚ)) < 2 := by
      have := rho_Q_lt_two hD
      rwa [rho_eq_prod (S := QSet hD) (fun q hq => (hD.prime q (sdiff_subset hq)).1.two_le)] at this
    have h2le: (2:ℚ) ≤ (((z:ℚ)+2)/(z:ℚ)) ^ k := by
      have hz_q: (1269:ℚ) ≤ (z:ℚ) := by exact_mod_cast hD.hz_ge
      have h1: ((z:ℚ)+2)/(z:ℚ) = 1+2/(z:ℚ) := by
        field_simp [show (z:ℚ) ≠ 0 by linarith]
      rw [h1]
      have hbern := bernoulli_add (show (0:ℚ) ≤ 2/(z:ℚ) by positivity) k
      have hk_ge: (3*(z:ℚ) - 3)/4 ≤ (k:ℚ) := by
        have: 3 * z - 3 ≤ 4 * k := by omega
        have hcast: ((3 * z - 3:ℕ):ℚ) ≤ (4 * k:ℕ) := by exact_mod_cast this
        rw [Nat.cast_sub (by have := hD.hz_ge; omega)] at hcast
        push_cast at hcast; linarith
      have hkx: 1 ≤ (k:ℚ)*(2/(z:ℚ)) := by
        rw [mul_div_assoc', le_div_iff₀ (by linarith)]
        linarith
      linarith
    have hprod_nn: 0 ≤ ∏ r ∈ R0_mix, B r :=
      prod_nonneg fun r hr =>
        (B_pos (hD.prime r (RSet_sub hD (mem_filter.mp (mem_filter.mp hr).1).1)).1.two_le).le
    have hz_q: (1269:ℚ) ≤ (z:ℚ) := by exact_mod_cast hD.hz_ge
    exact pow_le_of_pow_le_rat hprod_nn (by positivity) hk_pos (hpow.trans (hQlt2.le.trans h2le))
  have hmix_nn: 0 ≤ ∏ r ∈ R0_mix, B r :=
    prod_nonneg fun r hr =>
      (B_pos (hD.prime r (RSet_sub hD (mem_filter.mp (mem_filter.mp hr).1).1)).1.two_le).le
  have hz_q: (1269:ℚ) ≤ (z:ℚ) := by exact_mod_cast hD.hz_ge
  exact mul_le_mul hpure_le hmix_le hmix_nn (div_nonneg (by linarith) (by linarith))
private lemma k_mod2_of_mod3 {r k z:ℕ} (hr: r % 3 = 1) (heq: r+1 = 2 ^ k * z) :
    (z % 3 = 2 → k % 2 = 0) ∧ (z % 3 = 1 → k % 2 = 1) := by
  have h2e: ∀ m:ℕ, 2^(2 * m) % 3 = 1 := fun m => by rw [pow_mul, Nat.pow_mod]; norm_num
  have h2o: ∀ m:ℕ, 2^(2 * m+1) % 3 = 2 := fun m => by
    rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
  constructor
  · intro hz2
    by_contra hk
    obtain ⟨m, hm⟩: ∃ m, k = 2 * m+1 := ⟨k/2, by omega⟩
    have hmul: (2 ^ k * z) % 3 = 1 := by rw [hm, Nat.mul_mod, h2o, hz2]
    omega
  · intro hz1
    by_contra hk
    obtain ⟨m, hm⟩: ∃ m, k = 2 * m := ⟨k/2, by omega⟩
    have hmul: (2 ^ k * z) % 3 = 1 := by rw [hm, Nat.mul_mod, h2e, hz1]
    omega
private lemma pure_j1_mod3_bound {z:ℕ} (hz4: 4 ≤ z) {S: Finset ℕ}
    (hS: ∀ r ∈ S, r % 3 = 1 ∧ r+1 = 2^(r+1).factorization 2 * z ∧ 1 ≤ (r+1).factorization 2) :
    (z % 3 = 2 → ∏ r ∈ S, B r ≤ (3*(z:ℚ))/(3*(z:ℚ) - 2)) ∧
    (z % 3 = 1 → ∏ r ∈ S, B r ≤ (3*(z:ℚ))/(3*(z:ℚ) - 4)) := by
  have hquad: ∀ r ∈ S, ∀ s ∈ S, r < s → 4*(r+1) ≤ s+1 := by
    intro r hr s hs hlt
    have hfr := hS r hr
    have hfs := hS s hs
    have hpar: (r+1).factorization 2 % 2 = (s+1).factorization 2 % 2 := by
      have hz_ne0: z % 3 ≠ 0 := by
        intro h0
        have: (r+1) % 3 = 0 := by rw [hfr.2.1, Nat.mul_mod, h0]; norm_num
        omega
      rcases (show z % 3 = 1 ∨ z % 3 = 2 by omega) with hz1 | hz2
      · rw [(k_mod2_of_mod3 hfr.1 hfr.2.1).2 hz1, (k_mod2_of_mod3 hfs.1 hfs.2.1).2 hz1]
      · rw [(k_mod2_of_mod3 hfr.1 hfr.2.1).1 hz2, (k_mod2_of_mod3 hfs.1 hfs.2.1).1 hz2]
    have hklt: (r+1).factorization 2 < (s+1).factorization 2 := by
      by_contra hge
      have := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide: 1 ≤ 2)
        (by omega: (s+1).factorization 2 ≤ (r+1).factorization 2))
      omega
    have hk2: (r+1).factorization 2+2 ≤ (s+1).factorization 2 := by omega
    have hpow: 4*2^(r+1).factorization 2 ≤ 2^(s+1).factorization 2 := by
      calc 4*2^(r+1).factorization 2 = 2^((r+1).factorization 2+2) := by ring
        _ ≤ 2^(s+1).factorization 2 := Nat.pow_le_pow_right (by decide) hk2
    have hmul := Nat.mul_le_mul_right z hpow
    have hre: 4*(2^(r+1).factorization 2 * z) ≤ 2^(s+1).factorization 2 * z := by
      simpa [mul_assoc] using hmul
    omega
  constructor
  · intro hz2
    have htb := tail_bound_4 S.card S (4 * z - 1) rfl (by omega)
      (fun r hr => by
        have hfr := hS r hr
        have hke := (k_mod2_of_mod3 hfr.1 hfr.2.1).1 hz2
        have hk2: 2 ≤ (r+1).factorization 2 := by omega
        have h4: 4 ≤ 2^(r+1).factorization 2 := by
          calc 4 = 2^2 := by ring
            _ ≤ 2^(r+1).factorization 2 := Nat.pow_le_pow_right (by decide) hk2
        have := Nat.mul_le_mul_right z h4
        omega) hquad
    refine htb.trans_eq ?_
    rw [Nat.cast_sub (by omega: 1 ≤ 4 * z), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hzq: (4:ℚ) ≤ (z:ℚ) := by exact_mod_cast hz4
    rw [div_eq_div_iff (by linarith) (by linarith)]
    ring
  · intro hz1
    have htb := tail_bound_4 S.card S (2 * z - 1) rfl (by omega)
      (fun r hr => by
        have hfr := hS r hr
        have h2: 2 ≤ 2^(r+1).factorization 2 := by
          calc 2 = 2^1 := by ring
            _ ≤ 2^(r+1).factorization 2 := Nat.pow_le_pow_right (by decide) hfr.2.2
        have := Nat.mul_le_mul_right z h2
        omega) hquad
    refine htb.trans_eq ?_
    rw [Nat.cast_sub (by omega: 1 ≤ 2 * z), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hzq: (4:ℚ) ≤ (z:ℚ) := by exact_mod_cast hz4
    rw [div_eq_div_iff (by linarith) (by linarith)]
    ring
private lemma rho_R_t1_le {n z:ℕ} (hD: H1Data n z)
    (hno3: ∀ r ∈ RSet hD, ¬ 3 ∣ r+1)
    (hno5: ∀ r ∈ RSet hD, ¬ 5 ∣ r+1)
    (hQ1_lt: ∏ q ∈ (QSet hD \ {3,5}), (((q:ℚ)+1)/(q:ℚ)) < 5/4) :
    ∏ p ∈ RSet hD, (((p:ℚ)+1)/(p:ℚ)) ≤
      ((3*(z:ℚ))/(3*(z:ℚ) - 4)) *
      ((((z^2:ℕ):ℚ)+2)/(((z^2:ℕ):ℚ) - 2)) *
      ((24*(z:ℚ)+7)/(24*(z:ℚ))) := by
  classical
  refine (rho_R_le_roots hD).trans ?_
  let R0 := (RSet hD).filter (fun p => gRSet hD p ∉ RSet hD)
  let R0_pure := R0.filter (fun r => ∀ q ∈ QSet hD, ¬ q ∣ r+1)
  let R0_mix := R0.filter (fun r => ¬ ∀ q ∈ QSet hD, ¬ q ∣ r+1)
  let R0_j1 := R0_pure.filter (fun r => (r+1).factorization z = 1)
  let R0_j2 := R0_pure.filter (fun r => (r+1).factorization z ≠ 1)
  have hsplit1: ∏ r ∈ R0, B r = (∏ r ∈ R0_pure, B r)*(∏ r ∈ R0_mix, B r) :=
    (prod_filter_mul_prod_filter_not R0 _ B).symm
  have hsplit2: ∏ r ∈ R0_pure, B r = (∏ r ∈ R0_j1, B r)*(∏ r ∈ R0_j2, B r) :=
    (prod_filter_mul_prod_filter_not R0_pure _ B).symm
  rw [hsplit1, hsplit2]
  have hz4: 4 ≤ z := by have := hD.hz_ge; omega
  have hzq: (1269:ℚ) ≤ (z:ℚ) := by exact_mod_cast hD.hz_ge
  have hj1_le: ∏ r ∈ R0_j1, B r ≤ (3*(z:ℚ))/(3*(z:ℚ) - 4) := by
    have hS: ∀ r ∈ R0_j1, r % 3 = 1 ∧ r+1 = 2^(r+1).factorization 2 * z ∧ 1 ≤ (r+1).factorization 2 := by
      intro r hr
      have hrp := (mem_filter.mp hr).1
      have hj1 := (mem_filter.mp hr).2
      have hform := pure_R0_form hD (mem_filter.mp hrp).1 (mem_filter.mp hrp).2
      have hrR := (mem_filter.mp (mem_filter.mp hrp).1).1
      have hr_prime := (hD.prime r (RSet_sub hD hrR)).1
      have hr_gt3: 3 < r := by have := RSet_ge hD r hrR; omega
      have h3nd: ¬ 3 ∣ r := fun hd => by rcases hr_prime.eq_one_or_self_of_dvd 3 hd with h1 | h2 <;> omega
      have h3nd1: ¬ 3 ∣ r+1 := hno3 r hrR
      refine ⟨by omega, ?_, hform.2.1⟩
      rw [hj1, pow_one] at hform
      exact hform.1
    have hmod := pure_j1_mod3_bound hz4 hS
    have hz_ne0: z % 3 ≠ 0 := by
      intro h0
      have h3d: 3 ∣ z := Nat.dvd_of_mod_eq_zero h0
      rcases hD.hz_prime.eq_one_or_self_of_dvd 3 h3d with h1 | h2 <;> have := hD.hz_ge <;> omega
    rcases (show z % 3 = 1 ∨ z % 3 = 2 by omega) with hz1 | hz2
    · exact hmod.2 hz1
    · refine (hmod.1 hz2).trans ?_
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
  have hj2_le: ∏ r ∈ R0_j2, B r ≤ (((z^2:ℕ):ℚ)+2)/(((z^2:ℕ):ℚ) - 2) := by
    refine prod_pure_zpow_le hD (a0 := 2) (by decide) fun r hr => ?_
    have hrp := (mem_filter.mp hr).1
    have hne1 := (mem_filter.mp hr).2
    have hform := pure_R0_form hD (mem_filter.mp hrp).1 (mem_filter.mp hrp).2
    exact ⟨hform.1, hform.2.1, by omega⟩
  have hmix_le: ∏ r ∈ R0_mix, B r ≤ (24*(z:ℚ)+7)/(24*(z:ℚ)) := by
    let Q1 := QSet hD \ {3,5}
    let f: ℕ → ℕ := fun r =>
      let s := (QSet hD).filter (fun q => q ∣ r+1)
      if h: s.Nonempty then s.min' h else 0
    have hf_spec: ∀ r ∈ R0_mix, f r ∈ Q1 ∧ f r ∣ r+1 := by
      intro r hr
      have hne: ((QSet hD).filter (fun q => q ∣ r+1)).Nonempty := by
        have hnot := (mem_filter.mp hr).2
        push Not at hnot
        obtain ⟨q, hqQ, hqd⟩ := hnot
        exact ⟨q, mem_filter.mpr ⟨hqQ, hqd⟩⟩
      dsimp only [f]
      rw [dif_pos hne]
      have hm := mem_filter.mp (Finset.min'_mem _ hne)
      have hrR := (mem_filter.mp (mem_filter.mp hr).1).1
      refine ⟨mem_sdiff.mpr ⟨hm.1, ?_⟩, hm.2⟩
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h3 => hno3 r hrR (h3 ▸ hm.2), fun h5 => hno5 r hrR (h5 ▸ hm.2)⟩
    have hf_inj: Set.InjOn f (R0_mix: Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 := hf_spec r₁ hr₁
      have h2 := hf_spec r₂ hr₂
      obtain ⟨hqp, hq2, hqz⟩ := hD.prime (f r₁) (sdiff_subset (sdiff_subset h1.1))
      exact hD.uniq (f r₁) hqp hq2 hqz r₁ (RSet_sub hD (mem_filter.mp (mem_filter.mp hr₁).1).1)
        r₂ (RSet_sub hD (mem_filter.mp (mem_filter.mp hr₂).1).1) h1.2 (heq ▸ h2.2)
    have hge: ∀ r ∈ R0_mix, 2*1 * z * f r - 1 ≤ r := by
      intro r hr
      have hf := hf_spec r hr
      obtain ⟨hrR, hzd, _, _⟩ := R0_root_props hD (mem_filter.mp hr).1
      have hrP := RSet_sub hD hrR
      have h2d: 2 ∣ r+1 := by
        rcases (hD.prime r hrP).1.eq_two_or_odd with h2 | hodd
        · exact ((hD.prime r hrP).2.1 h2).elim
        · omega
      obtain ⟨hqp, hq2, hqz⟩ := hD.prime (f r) (sdiff_subset (sdiff_subset hf.1))
      have hcop1: Nat.Coprime 2 z := coprime_two_of_prime hD.hz_prime hD.hz2
      have hcop2: Nat.Coprime (2 * z) (f r) :=
        (coprime_two_of_prime hqp hq2).mul_left
          ((hD.hz_prime.coprime_iff_not_dvd).mpr fun hd =>
            hqz ((Nat.prime_dvd_prime_iff_eq hD.hz_prime hqp).mp hd).symm)
      have hle := Nat.le_of_dvd (Nat.add_one_pos r) (hcop2.mul_dvd_of_dvd_of_dvd (hcop1.mul_dvd_of_dvd_of_dvd h2d hzd) hf.2)
      have hre: 2*1 * z * f r = 2 * z * f r := by ring
      omega
    set k := (7 * z)/8
    have hk_pos: 1 ≤ k := by have := hD.hz_ge; omega
    have hpow := prod_mixed_pow_le (S := R0_mix) (Qsub := Q1) (f := f) (c := 1) (z := z) (k := k)
      le_rfl hz4
      (fun q hq => (hD.prime q (sdiff_subset (sdiff_subset hq))).1.two_le)
      (fun r hr => (hf_spec r hr).1) hf_inj hge
      (fun q hq => by
        obtain ⟨hqp, hq2, _⟩ := hD.prime q (sdiff_subset (sdiff_subset hq))
        have hnot35 := (mem_sdiff.mp hq).2
        simp only [mem_insert, mem_singleton, not_or] at hnot35
        have hq7: 7 ≤ q := by
          have := hqp.two_le
          have h4: q ≠ 4 := fun h => by subst h; norm_num at hqp
          have h6: q ≠ 6 := fun h => by subst h; norm_num at hqp
          omega
        have hk8: 8 * k ≤ 7 * z := Nat.mul_div_le (7 * z) 8
        nlinarith)
    have h54le: (5/4:ℚ) ≤ ((24*(z:ℚ)+7)/(24*(z:ℚ))) ^ k := by
      have h1: (24*(z:ℚ)+7)/(24*(z:ℚ)) = 1+7/(24*(z:ℚ)) := by
        field_simp [show (z:ℚ) ≠ 0 by linarith]
      rw [h1]
      have hbern := bernoulli_add (show (0:ℚ) ≤ 7/(24*(z:ℚ)) by positivity) k
      have hk_ge: (7*(z:ℚ) - 7)/8 ≤ (k:ℚ) := by
        have: 7 * z - 7 ≤ 8 * k := by omega
        have hcast: ((7 * z - 7:ℕ):ℚ) ≤ (8 * k:ℕ) := by exact_mod_cast this
        rw [Nat.cast_sub (by have := hD.hz_ge; omega)] at hcast
        push_cast at hcast; linarith
      have hkx: (1/4:ℚ) ≤ (k:ℚ)*(7/(24*(z:ℚ))) := by
        rw [mul_div_assoc', le_div_iff₀ (by linarith)]
        linarith
      linarith
    have hprod_nn: 0 ≤ ∏ r ∈ R0_mix, B r :=
      prod_nonneg fun r hr =>
        (B_pos (hD.prime r (RSet_sub hD (mem_filter.mp (mem_filter.mp hr).1).1)).1.two_le).le
    exact pow_le_of_pow_le_rat hprod_nn (by positivity) hk_pos (hpow.trans (hQ1_lt.le.trans h54le))
  have hj2_nn: 0 ≤ ∏ r ∈ R0_j2, B r :=
    prod_nonneg fun r hr =>
      (B_pos (hD.prime r (RSet_sub hD (mem_filter.mp (mem_filter.mp (mem_filter.mp hr).1).1).1)).1.two_le).le
  have hmix_nn: 0 ≤ ∏ r ∈ R0_mix, B r :=
    prod_nonneg fun r hr =>
      (B_pos (hD.prime r (RSet_sub hD (mem_filter.mp (mem_filter.mp hr).1).1)).1.two_le).le
  have hpure_le := mul_le_mul hj1_le hj2_le hj2_nn (div_nonneg (by linarith) (by linarith))
  have h12_nn: 0 ≤ ((3*(z:ℚ))/(3*(z:ℚ) - 4))*((((z^2:ℕ):ℚ)+2)/(((z^2:ℕ):ℚ) - 2)) := by
    have hz2: (4:ℚ) ≤ ((z^2:ℕ):ℚ) := by
      have: 4 ≤ z^2 := by nlinarith
      exact_mod_cast this
    exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith))
  exact mul_le_mul hpure_le hmix_le hmix_nn h12_nn
private lemma rho_R_sharp_le {n z:ℕ} (hD: H1Data n z)
    (hz3: z % 3 = 2)
    (h3Q: 3 ∈ QSet hD)
    (q₂:ℕ) (hq₂Q: q₂ ∈ QSet hD) (hq₂_mod: q₂ % 3 = 2) :
    ∏ p ∈ RSet hD, (((p:ℚ)+1)/(p:ℚ)) ≤
      ((3*(z:ℚ))/(3*(z:ℚ) - 2)) *
      ((((z^2:ℕ):ℚ)+2)/(((z^2:ℕ):ℚ) - 2)) *
      ((5*(z:ℚ))/(5*(z:ℚ) - 1)) *
      ((25*(z:ℚ)+6)/(25*(z:ℚ))) := by
  classical
  have hno3R: ∀ r ∈ RSet hD, ¬ 3 ∣ r+1 := by
    intro r hr h3d
    have hq2_P: q₂ ∈ hD.P := sdiff_subset hq₂Q
    have hr_P: r ∈ hD.P := RSet_sub hD hr
    have heq := hD.uniq 3 (by norm_num) (by decide) (by have := hD.hz_ge; omega) r hr_P q₂ hq2_P h3d (by omega)
    exact (mem_sdiff.mp hq₂Q).2 (heq ▸ hr)
  have hr_mod1: ∀ r ∈ RSet hD, r % 3 = 1 := by
    intro r hr
    have hr_prime := (hD.prime r (RSet_sub hD hr)).1
    have hr_gt3: 3 < r := by have := RSet_ge hD r hr; have := hD.hz_ge; omega
    have h3nd: ¬ 3 ∣ r := fun hd => by rcases hr_prime.eq_one_or_self_of_dvd 3 hd with h1 | h2 <;> omega
    have h3nd1 := hno3R r hr
    omega
  refine (rho_R_le_roots hD).trans ?_
  let R0 := (RSet hD).filter (fun p => gRSet hD p ∉ RSet hD)
  let R0_pure := R0.filter (fun r => ∀ q ∈ QSet hD, ¬ q ∣ r+1)
  let R0_mix := R0.filter (fun r => ¬ ∀ q ∈ QSet hD, ¬ q ∣ r+1)
  let R0_j1 := R0_pure.filter (fun r => (r+1).factorization z = 1)
  let R0_j2 := R0_pure.filter (fun r => (r+1).factorization z ≠ 1)
  let R0_q2 := R0_mix.filter (fun r => q₂ ∣ r+1)
  let R0_m1 := R0_mix.filter (fun r => ¬ q₂ ∣ r+1)
  have hsplit1: ∏ r ∈ R0, B r = (∏ r ∈ R0_pure, B r)*(∏ r ∈ R0_mix, B r) :=
    (prod_filter_mul_prod_filter_not R0 _ B).symm
  have hsplit2: ∏ r ∈ R0_pure, B r = (∏ r ∈ R0_j1, B r)*(∏ r ∈ R0_j2, B r) :=
    (prod_filter_mul_prod_filter_not R0_pure _ B).symm
  have hsplit3: ∏ r ∈ R0_mix, B r = (∏ r ∈ R0_q2, B r)*(∏ r ∈ R0_m1, B r) :=
    (prod_filter_mul_prod_filter_not R0_mix _ B).symm
  rw [hsplit1, hsplit2, hsplit3, ← mul_assoc]
  have hz4: 4 ≤ z := by have := hD.hz_ge; omega
  have hzq: (1269:ℚ) ≤ (z:ℚ) := by exact_mod_cast hD.hz_ge
  have hj1_le: ∏ r ∈ R0_j1, B r ≤ (3*(z:ℚ))/(3*(z:ℚ) - 2) := by
    have hS: ∀ r ∈ R0_j1, r % 3 = 1 ∧ r+1 = 2^(r+1).factorization 2 * z ∧ 1 ≤ (r+1).factorization 2 := by
      intro r hr
      have hrp := (mem_filter.mp hr).1
      have hj1 := (mem_filter.mp hr).2
      have hform := pure_R0_form hD (mem_filter.mp hrp).1 (mem_filter.mp hrp).2
      have hrR := (mem_filter.mp (mem_filter.mp hrp).1).1
      refine ⟨hr_mod1 r hrR, ?_, hform.2.1⟩
      rw [hj1, pow_one] at hform
      exact hform.1
    exact (pure_j1_mod3_bound hz4 hS).1 hz3
  have hj2_le: ∏ r ∈ R0_j2, B r ≤ (((z^2:ℕ):ℚ)+2)/(((z^2:ℕ):ℚ) - 2) := by
    refine prod_pure_zpow_le hD (a0 := 2) (by decide) fun r hr => ?_
    have hrp := (mem_filter.mp hr).1
    have hne1 := (mem_filter.mp hr).2
    have hform := pure_R0_form hD (mem_filter.mp hrp).1 (mem_filter.mp hrp).2
    exact ⟨hform.1, hform.2.1, by omega⟩
  have hq2_ge5: 5 ≤ q₂ := by
    obtain ⟨hq2p, hq2_ne2, _⟩ := hD.prime q₂ (sdiff_subset hq₂Q)
    have := hq2p.two_le; omega
  have hq2_le: ∏ r ∈ R0_q2, B r ≤ (5*(z:ℚ))/(5*(z:ℚ) - 1) := by
    by_cases hne: R0_q2.Nonempty
    · obtain ⟨r₀, hr₀⟩ := hne
      have hcard1: R0_q2 = {r₀} := by
        ext r
        simp only [mem_singleton]
        constructor
        · intro hr
          obtain ⟨hq2p, hq2_ne2, hq2_nez⟩ := hD.prime q₂ (sdiff_subset hq₂Q)
          exact hD.uniq q₂ hq2p hq2_ne2 hq2_nez r
            (RSet_sub hD (mem_filter.mp (mem_filter.mp (mem_filter.mp hr).1).1).1)
            r₀ (RSet_sub hD (mem_filter.mp (mem_filter.mp (mem_filter.mp hr₀).1).1).1)
            (mem_filter.mp hr).2 (mem_filter.mp hr₀).2
        · rintro rfl; exact hr₀
      rw [hcard1, prod_singleton]
      obtain ⟨hrR, hzd, _, _⟩ := R0_root_props hD (mem_filter.mp (mem_filter.mp hr₀).1).1
      have hrP := RSet_sub hD hrR
      have h2d: 2 ∣ r₀+1 := by
        rcases (hD.prime r₀ hrP).1.eq_two_or_odd with h2 | hodd
        · exact ((hD.prime r₀ hrP).2.1 h2).elim
        · omega
      obtain ⟨hq2p, hq2_ne2, hq2_nez⟩ := hD.prime q₂ (sdiff_subset hq₂Q)
      have hcop1: Nat.Coprime 2 z := coprime_two_of_prime hD.hz_prime hD.hz2
      have hcop2: Nat.Coprime (2 * z) q₂ :=
        (coprime_two_of_prime hq2p hq2_ne2).mul_left
          ((hD.hz_prime.coprime_iff_not_dvd).mpr fun hd =>
            hq2_nez ((Nat.prime_dvd_prime_iff_eq hD.hz_prime hq2p).mp hd).symm)
      have hle := Nat.le_of_dvd (Nat.add_one_pos r₀)
        (hcop2.mul_dvd_of_dvd_of_dvd (hcop1.mul_dvd_of_dvd_of_dvd h2d hzd) (mem_filter.mp hr₀).2)
      have h10: 10 * z ≤ 2 * z * q₂ := by nlinarith
      have hr_ge: 10 * z - 1 ≤ r₀ := by omega
      refine (B_anti (by omega) hr_ge).trans_eq ?_
      dsimp only [B]
      rw [Nat.cast_sub (by omega: 1 ≤ 10 * z), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [div_eq_div_iff (by linarith) (by linarith)]
      ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, prod_empty]
      rw [le_div_iff₀ (by linarith)]
      linarith
  have hm1_le: ∏ r ∈ R0_m1, B r ≤ (25*(z:ℚ)+6)/(25*(z:ℚ)) := by
    let Qsub := (QSet hD).erase 3
    let f: ℕ → ℕ := fun r =>
      let s := (QSet hD).filter (fun q => q ∣ r+1)
      if h: s.Nonempty then s.min' h else 0
    have hf_spec: ∀ r ∈ R0_m1, f r ∈ Qsub ∧ f r ∣ r+1 ∧ f r ≠ q₂ := by
      intro r hr
      have hrm := (mem_filter.mp hr).1
      have hnq2 := (mem_filter.mp hr).2
      have hne: ((QSet hD).filter (fun q => q ∣ r+1)).Nonempty := by
        have hnot := (mem_filter.mp hrm).2
        push Not at hnot
        obtain ⟨q, hqQ, hqd⟩ := hnot
        exact ⟨q, mem_filter.mpr ⟨hqQ, hqd⟩⟩
      dsimp only [f]
      rw [dif_pos hne]
      have hm := mem_filter.mp (Finset.min'_mem _ hne)
      have hrR := (mem_filter.mp (mem_filter.mp hrm).1).1
      have hne3: f r ≠ 3 := by
        dsimp only [f]; rw [dif_pos hne]
        intro h3; exact hno3R r hrR (h3 ▸ hm.2)
      have hneq2: f r ≠ q₂ := by
        dsimp only [f]; rw [dif_pos hne]
        intro hq; exact hnq2 (hq ▸ hm.2)
      exact ⟨mem_erase.mpr ⟨by dsimp only [f] at hne3; rw [dif_pos hne] at hne3; exact hne3, hm.1⟩,
        hm.2, by dsimp only [f] at hneq2; rw [dif_pos hne] at hneq2; exact hneq2⟩
    let Qsub' := Qsub.erase q₂
    have hf_mem': ∀ r ∈ R0_m1, f r ∈ Qsub' := fun r hr =>
      mem_erase.mpr ⟨(hf_spec r hr).2.2, (hf_spec r hr).1⟩
    have hf_inj: Set.InjOn f (R0_m1: Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 := hf_spec r₁ hr₁
      have h2 := hf_spec r₂ hr₂
      obtain ⟨hqp, hq2, hqz⟩ := hD.prime (f r₁) (sdiff_subset (mem_of_mem_erase h1.1))
      exact hD.uniq (f r₁) hqp hq2 hqz r₁
        (RSet_sub hD (mem_filter.mp (mem_filter.mp (mem_filter.mp hr₁).1).1).1)
        r₂ (RSet_sub hD (mem_filter.mp (mem_filter.mp (mem_filter.mp hr₂).1).1).1)
        h1.2.1 (heq ▸ h2.2.1)
    have hge: ∀ r ∈ R0_m1,2*2 * z * f r - 1 ≤ r := by
      intro r hr
      have hf := hf_spec r hr
      have hrm := (mem_filter.mp hr).1
      have hnq2 := (mem_filter.mp hr).2
      obtain ⟨hrR, hzd, _, hqQ⟩ := R0_root_props hD (mem_filter.mp hrm).1
      have hrP := RSet_sub hD hrR
      obtain ⟨hqp, hq2, hqz⟩ := hD.prime (f r) (sdiff_subset (mem_of_mem_erase hf.1))
      by_cases hj2: 2 ≤ (r+1).factorization z
      · have hz2d: z^2 ∣ r+1 := (hD.hz_prime.pow_dvd_iff_le_factorization (Nat.add_one_ne_zero r)).mpr hj2
        have h2d: 2 ∣ r+1 := by
          rcases (hD.prime r hrP).1.eq_two_or_odd with h2 | hodd
          · exact ((hD.prime r hrP).2.1 h2).elim
          · omega
        have hcop1: Nat.Coprime 2 (z^2) := (coprime_two_of_prime hD.hz_prime hD.hz2).pow_right 2
        have hcop2: Nat.Coprime (2 * z^2) (f r) :=
          (coprime_two_of_prime hqp hq2).mul_left
            (((hD.hz_prime.coprime_iff_not_dvd).mpr fun hd =>
              hqz ((Nat.prime_dvd_prime_iff_eq hD.hz_prime hqp).mp hd).symm).pow_left 2)
        have hle := Nat.le_of_dvd (Nat.add_one_pos r)
          (hcop2.mul_dvd_of_dvd_of_dvd (hcop1.mul_dvd_of_dvd_of_dvd h2d hz2d) hf.2.1)
        have h4le: 4 * z * f r ≤ 2 * z^2 * f r :=
          Nat.mul_le_mul_right (f r) (by nlinarith: 4 * z ≤ 2 * z^2)
        have hre: 2*2 * z * f r = 4 * z * f r := by ring
        omega
      · have hj1: (r+1).factorization z = 1 := by
          have hge1 := (hD.hz_prime.dvd_iff_one_le_factorization (Nat.add_one_ne_zero r)).mp hzd
          omega
        have hodd_mod1: ∀ q ∈ ((r+1).primeFactors.erase 2).erase z, q % 3 = 1 := by
          intro q hq
          have hq1 := mem_erase.mp hq
          have hq2' := mem_erase.mp hq1.2
          have hqp' := Nat.prime_of_mem_primeFactors hq2'.2
          have hqd' := Nat.dvd_of_mem_primeFactors hq2'.2
          have hqQ' := hqQ q hqp' hq2'.1 hq1.1 hqd'
          have hq_ne3: q ≠ 3 := fun h3 => hno3R r hrR (h3 ▸ hqd')
          have hq_neq2: q ≠ q₂ := fun h => hnq2 (h ▸ hqd')
          have hq_ne0: q % 3 ≠ 0 := by
            intro h0
            rcases hqp'.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | h3 <;> omega
          have hq_ne2: q % 3 ≠ 2 := fun h2 =>
            hq_neq2 (hD.mod3 q (sdiff_subset hqQ') q₂ (sdiff_subset hq₂Q) h2 hq₂_mod)
          omega
        set D := ∏ q ∈ ((r+1).primeFactors.erase 2).erase z, q^(r+1).factorization q
        have hD_mod1: D % 3 = 1 := by
          have: ∀ (T: Finset ℕ), (∀ q ∈ T, q % 3 = 1) →
              (∏ q ∈ T, q^(r+1).factorization q) % 3 = 1 := by
            intro T
            induction T using Finset.induction_on with
            | empty => intro _; simp
            | insert a s ha ih =>
              intro hs
              rw [prod_insert ha, Nat.mul_mod, Nat.pow_mod, hs a (mem_insert_self a s),
                ih (fun q hq => hs q (mem_insert_of_mem hq))]
              norm_num
          exact this _ hodd_mod1
        have h2d: 2 ∣ r+1 := by
          rcases (hD.prime r hrP).1.eq_two_or_odd with h2 | hodd
          · exact ((hD.prime r hrP).2.1 h2).elim
          · omega
        have h2m: 2 ∈ (r+1).primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, Nat.add_one_ne_zero r⟩
        have hzm: z ∈ (r+1).primeFactors.erase 2 :=
          mem_erase.mpr ⟨hD.hz2, Nat.mem_primeFactors.mpr ⟨hD.hz_prime, hzd, Nat.add_one_ne_zero r⟩⟩
        have hr1_eq: r+1 = 2^(r+1).factorization 2*(z * D) := by
          have hself := (prod_primeFactors_pow_self (Nat.add_one_ne_zero r)).symm
          rw [← insert_erase h2m, prod_insert (Finset.notMem_erase 2 _),
            ← insert_erase hzm, prod_insert (Finset.notMem_erase z _), hj1, pow_one] at hself
          exact hself
        have hzD_mod2: (z * D) % 3 = 2 := by rw [Nat.mul_mod, hz3, hD_mod1]
        have hke := (k_mod2_of_mod3 (hr_mod1 r hrR) hr1_eq).1 hzD_mod2
        have hkge1: 1 ≤ (r+1).factorization 2 :=
          (Nat.prime_two.dvd_iff_one_le_factorization (Nat.add_one_ne_zero r)).mp h2d
        have h4d: 4 ∣ r+1 :=
          (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.add_one_ne_zero r)).mpr (by omega: 2 ≤ (r+1).factorization 2)
        have hcop1: Nat.Coprime 4 z := (coprime_two_of_prime hD.hz_prime hD.hz2).pow_left 2
        have hcop2: Nat.Coprime (4 * z) (f r) :=
          ((coprime_two_of_prime hqp hq2).pow_left 2).mul_left
            ((hD.hz_prime.coprime_iff_not_dvd).mpr fun hd =>
              hqz ((Nat.prime_dvd_prime_iff_eq hD.hz_prime hqp).mp hd).symm)
        have hle := Nat.le_of_dvd (Nat.add_one_pos r)
          (hcop2.mul_dvd_of_dvd_of_dvd (hcop1.mul_dvd_of_dvd_of_dvd h4d hzd) hf.2.1)
        have hre: 2*2 * z * f r = 4 * z * f r := by ring
        omega
    set k := (7 * z)/4
    have hk_pos: 1 ≤ k := by have := hD.hz_ge; omega
    have hpow := prod_mixed_pow_le (S := R0_m1) (Qsub := Qsub') (f := f) (c := 2) (z := z) (k := k)
      (by decide) hz4
      (fun q hq => (hD.prime q (sdiff_subset (mem_of_mem_erase (mem_of_mem_erase hq)))).1.two_le)
      hf_mem' hf_inj hge
      (fun q hq => by
        have hqQ := mem_of_mem_erase (mem_of_mem_erase hq)
        obtain ⟨hqp, hq2, _⟩ := hD.prime q (sdiff_subset hqQ)
        have hq_ne3: q ≠ 3 := Finset.ne_of_mem_erase (mem_of_mem_erase hq)
        have hq_neq2: q ≠ q₂ := Finset.ne_of_mem_erase hq
        have hq_ne5: q ≠ 5 := by
          intro h5; subst h5
          exact hq_neq2 (hD.mod3 5 (sdiff_subset hqQ) q₂ (sdiff_subset hq₂Q) (by decide) hq₂_mod)
        have hq7: 7 ≤ q := by
          have := hqp.two_le
          have h4: q ≠ 4 := fun h => by subst h; norm_num at hqp
          have h6: q ≠ 6 := fun h => by subst h; norm_num at hqp
          omega
        have hk4: 4 * k ≤ 7 * z := Nat.mul_div_le (7 * z) 4
        nlinarith)
    have hQsub'_lt: ∏ q ∈ Qsub', (((q:ℚ)+1)/(q:ℚ)) < 3/2 := by
      have hQ_lt2: ∏ q ∈ QSet hD, (((q:ℚ)+1)/(q:ℚ)) < 2 := by
        have := rho_Q_lt_two hD
        rwa [rho_eq_prod (S := QSet hD) (fun q hq => (hD.prime q (sdiff_subset hq)).1.two_le)] at this
      have hsplit3: ∏ q ∈ QSet hD, (((q:ℚ)+1)/(q:ℚ)) =
          (4/3:ℚ) * ∏ q ∈ Qsub, (((q:ℚ)+1)/(q:ℚ)) := by
        dsimp only [Qsub]
        rw [← mul_prod_erase (QSet hD) (fun q => ((q:ℚ)+1)/(q:ℚ)) h3Q]
        norm_num
      have hsub_le: ∏ q ∈ Qsub', (((q:ℚ)+1)/(q:ℚ)) ≤ ∏ q ∈ Qsub, (((q:ℚ)+1)/(q:ℚ)) := by
        have hq2_in: q₂ ∈ Qsub := mem_erase.mpr ⟨by omega, hq₂Q⟩
        dsimp only [Qsub']
        rw [← mul_prod_erase Qsub (fun q => ((q:ℚ)+1)/(q:ℚ)) hq2_in]
        have hge1: (1:ℚ) ≤ ((q₂:ℚ)+1)/(q₂:ℚ) := by
          have: (5:ℚ) ≤ (q₂:ℚ) := by exact_mod_cast hq2_ge5
          rw [one_le_div (by linarith)]; linarith
        have hnn: 0 ≤ ∏ q ∈ Qsub.erase q₂, (((q:ℚ)+1)/(q:ℚ)) :=
          prod_nonneg fun q hq => by
            have: (2:ℚ) ≤ (q:ℚ) := by
              exact_mod_cast (hD.prime q (sdiff_subset (mem_of_mem_erase (mem_of_mem_erase hq)))).1.two_le
            positivity
        exact le_mul_of_one_le_left hnn hge1
      linarith
    have h32le: (3/2:ℚ) ≤ ((25*(z:ℚ)+6)/(25*(z:ℚ))) ^ k := by
      have h1: (25*(z:ℚ)+6)/(25*(z:ℚ)) = 1+6/(25*(z:ℚ)) := by
        field_simp [show (z:ℚ) ≠ 0 by linarith]
      rw [h1]
      have hbin := binom2_add (show (0:ℚ) ≤ 6/(25*(z:ℚ)) by positivity) k
      have hk_ge: (7*(z:ℚ) - 3)/4 ≤ (k:ℚ) := by
        have: 7 * z - 3 ≤ 4 * k := by omega
        have hcast: ((7 * z - 3:ℕ):ℚ) ≤ (4 * k:ℕ) := by exact_mod_cast this
        rw [Nat.cast_sub (by have := hD.hz_ge; omega)] at hcast
        push_cast at hcast; linarith
      set x: ℚ := 6/(25*(z:ℚ))
      have hkx: (419/1000:ℚ) ≤ (k:ℚ) * x := by
        dsimp only [x]
        rw [mul_div_assoc', le_div_iff₀ (by linarith)]
        linarith
      have hkm1x: (418/1000:ℚ) ≤ ((k:ℚ) - 1) * x := by
        dsimp only [x]
        rw [mul_div_assoc', le_div_iff₀ (by linarith)]
        linarith
      have hsq: (419/1000:ℚ)*(418/1000:ℚ) ≤ ((k:ℚ) * x)*(((k:ℚ) - 1) * x) :=
        mul_le_mul hkx hkm1x (by norm_num) (by linarith)
      have hsq': ((k:ℚ)*((k:ℚ) - 1)/2) * x^2 = ((k:ℚ) * x)*(((k:ℚ) - 1) * x)/2 := by ring
      linarith
    have hprod_nn: 0 ≤ ∏ r ∈ R0_m1, B r :=
      prod_nonneg fun r hr =>
        (B_pos (hD.prime r (RSet_sub hD (mem_filter.mp (mem_filter.mp (mem_filter.mp hr).1).1).1)).1.two_le).le
    exact pow_le_of_pow_le_rat hprod_nn (by positivity) hk_pos (hpow.trans (hQsub'_lt.le.trans h32le))
  have hj2_nn: 0 ≤ ∏ r ∈ R0_j2, B r :=
    prod_nonneg fun r hr =>
      (B_pos (hD.prime r (RSet_sub hD (mem_filter.mp (mem_filter.mp (mem_filter.mp hr).1).1).1)).1.two_le).le
  have hq2_nn: 0 ≤ ∏ r ∈ R0_q2, B r :=
    prod_nonneg fun r hr =>
      (B_pos (hD.prime r (RSet_sub hD (mem_filter.mp (mem_filter.mp (mem_filter.mp hr).1).1).1)).1.two_le).le
  have hm1_nn: 0 ≤ ∏ r ∈ R0_m1, B r :=
    prod_nonneg fun r hr =>
      (B_pos (hD.prime r (RSet_sub hD (mem_filter.mp (mem_filter.mp (mem_filter.mp hr).1).1).1)).1.two_le).le
  have hz2_ge4: (4:ℚ) ≤ ((z^2:ℕ):ℚ) := by
    have: 4 ≤ z^2 := by nlinarith
    exact_mod_cast this
  have h12 := mul_le_mul hj1_le hj2_le hj2_nn (div_nonneg (by linarith) (by linarith))
  have h123 := mul_le_mul h12 hq2_le hq2_nn (mul_nonneg (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith)))
  exact mul_le_mul h123 hm1_le hm1_nn
    (mul_nonneg (mul_nonneg (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith)))
      (div_nonneg (by linarith) (by linarith)))
private lemma z_lt_bound {n z:ℕ} (hD: H1Data n z)
    (ht6: 6 ≤ hD.t) (hz3: z % 3 = 2)
    (h3Q: 3 ∈ QSet hD) (q₂:ℕ) (hq₂Q: q₂ ∈ QSet hD) (hq₂_mod: q₂ % 3 = 2) :
    z < 39100000000 := by
  by_contra hge
  push Not at hge
  have hThmA := (ThmA.theoremA (QSet hD) (QSet_closed_ThmA hD)).2.1 (rho_Q_lt_two hD)
  rw [rho_eq_prod (S := QSet hD) (fun p hp => (hD.prime p (sdiff_subset hp)).1.two_le)] at hThmA
  have hQ_lt: ∏ p ∈ QSet hD, (((p:ℚ)+1)/(p:ℚ)) < 2 - 1/17645000000 := by linarith
  have hR_le := rho_R_sharp_le hD hz3 h3Q q₂ hq₂Q hq₂_mod
  have hR_nn: 0 ≤ ∏ p ∈ RSet hD, (((p:ℚ)+1)/(p:ℚ)) :=
    prod_nonneg fun p hp => by
      have: (2:ℚ) ≤ p := by exact_mod_cast (hD.prime p (RSet_sub hD hp)).1.two_le
      positivity
  have hP_lt: ∏ p ∈ hD.P, (((p:ℚ)+1)/(p:ℚ)) <
      (2 - 1/17645000000) *
      (((3*(z:ℚ))/(3*(z:ℚ) - 2)) *
       ((((z^2:ℕ):ℚ)+2)/(((z^2:ℕ):ℚ) - 2)) *
       ((5*(z:ℚ))/(5*(z:ℚ) - 1)) *
       ((25*(z:ℚ)+6)/(25*(z:ℚ)))) := by
    rw [prod_P_eq_Q_mul_R hD]
    have hpos: (0:ℚ) < 2 - 1/17645000000 := by norm_num
    have hR_pos: 0 < ∏ p ∈ RSet hD, (((p:ℚ)+1)/(p:ℚ)) :=
      prod_pos fun p hp => by
        have: (2:ℚ) ≤ p := by exact_mod_cast (hD.prime p (RSet_sub hD hp)).1.two_le
        positivity
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hQ_lt hR_pos) (mul_le_mul_of_nonneg_left hR_le hpos.le)
  have ha64: 64 ≤ hD.a := by
    have h2t: 64 ≤ 2 ^ hD.t := by
      calc 64 = 2^6 := by decide
        _ ≤ 2 ^ hD.t := Nat.pow_le_pow_right (by decide) ht6
    have hm1: 1 ≤ hD.m := by have := hD.hm_odd; omega
    have := hD.ha_tm
    nlinarith
  have h2a_ge: (((2^64:ℕ):ℚ)/((2^64+1:ℕ):ℚ)) ≤
      (((2 ^ hD.a:ℕ):ℚ)/((2 ^ hD.a+1:ℕ):ℚ)) := by
    have hpow: (2^64:ℕ) ≤ 2 ^ hD.a := Nat.pow_le_pow_right (by decide) ha64
    have hq: ((2^64:ℕ):ℚ) ≤ ((2 ^ hD.a:ℕ):ℚ) := by exact_mod_cast hpow
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hze_ge: (((z^2:ℕ):ℚ)/((z^2+1:ℕ):ℚ)) ≤
      (((z ^ hD.e:ℕ):ℚ)/((z ^ hD.e+1:ℕ):ℚ)) := by
    have hpow: z^2 ≤ z ^ hD.e := Nat.pow_le_pow_right hD.hz_prime.pos hD.he_ge2
    have hq: ((z^2:ℕ):ℚ) ≤ ((z ^ hD.e:ℕ):ℚ) := by exact_mod_cast hpow
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hP_ge: 2*(((2^64:ℕ):ℚ)/((2^64+1:ℕ):ℚ)) *
      (((z^2:ℕ):ℚ)/((z^2+1:ℕ):ℚ)) ≤
      ∏ p ∈ hD.P, (((p:ℚ)+1)/(p:ℚ)) := by
    rw [hD.prod_eq]
    have h1: (0:ℚ) ≤ 2*(((2^64:ℕ):ℚ)/((2^64+1:ℕ):ℚ)) := by positivity
    have h2: (0:ℚ) ≤ ((z ^ hD.e:ℕ):ℚ)/((z ^ hD.e+1:ℕ):ℚ) := by positivity
    exact (mul_le_mul_of_nonneg_left hze_ge h1).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2a_ge (by norm_num)) h2)
  set Z0: ℚ := 39100000000
  have hzq: Z0 ≤ (z:ℚ) := by dsimp only [Z0]; exact_mod_cast hge
  have hzsq_ge: Z0^2 ≤ ((z^2:ℕ):ℚ) := by
    rw [Nat.cast_pow]; exact pow_le_pow_left₀ (by dsimp only [Z0]; norm_num) hzq 2
  have h1: (3*(z:ℚ))/(3*(z:ℚ) - 2) ≤ (3 * Z0)/(3 * Z0 - 2) := by
    dsimp only [Z0] at hzq ⊢
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have h2: (((z^2:ℕ):ℚ)+2)/(((z^2:ℕ):ℚ) - 2) ≤ (Z0^2+2)/(Z0^2 - 2) := by
    dsimp only [Z0] at hzsq_ge ⊢
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have h3: (5*(z:ℚ))/(5*(z:ℚ) - 1) ≤ (5 * Z0)/(5 * Z0 - 1) := by
    dsimp only [Z0] at hzq ⊢
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have h4: (25*(z:ℚ)+6)/(25*(z:ℚ)) ≤ (25 * Z0+6)/(25 * Z0) := by
    dsimp only [Z0] at hzq ⊢
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have h5: Z0^2/(Z0^2+1) ≤ ((z^2:ℕ):ℚ)/((z^2+1:ℕ):ℚ) := by
    rw [Nat.cast_add, Nat.cast_one]
    dsimp only [Z0] at hzsq_ge ⊢
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
  have hRHS_le: ((3*(z:ℚ))/(3*(z:ℚ) - 2)) *
      ((((z^2:ℕ):ℚ)+2)/(((z^2:ℕ):ℚ) - 2)) *
      ((5*(z:ℚ))/(5*(z:ℚ) - 1)) *
      ((25*(z:ℚ)+6)/(25*(z:ℚ))) ≤
      ((3 * Z0)/(3 * Z0 - 2))*((Z0^2+2)/(Z0^2 - 2)) *
      ((5 * Z0)/(5 * Z0 - 1))*((25 * Z0+6)/(25 * Z0)) := by
    have ha: 0 ≤ (((z^2:ℕ):ℚ)+2)/(((z^2:ℕ):ℚ) - 2) := by
      dsimp only [Z0] at hzsq_ge; exact div_nonneg (by linarith) (by linarith)
    have hb: 0 ≤ (5*(z:ℚ))/(5*(z:ℚ) - 1) := by
      dsimp only [Z0] at hzq; exact div_nonneg (by linarith) (by linarith)
    have hc: 0 ≤ (25*(z:ℚ)+6)/(25*(z:ℚ)) := by
      dsimp only [Z0] at hzq; exact div_nonneg (by linarith) (by linarith)
    have hp1: 0 ≤ (3 * Z0)/(3 * Z0 - 2) := by dsimp only [Z0]; norm_num
    have hp2: 0 ≤ (Z0^2+2)/(Z0^2 - 2) := by dsimp only [Z0]; norm_num
    have hp3: 0 ≤ (5 * Z0)/(5 * Z0 - 1) := by dsimp only [Z0]; norm_num
    exact mul_le_mul (mul_le_mul (mul_le_mul h1 h2 ha hp1) h3 hb (mul_nonneg hp1 hp2)) h4 hc
      (mul_nonneg (mul_nonneg hp1 hp2) hp3)
  have hLHS_ge: 2*(((2^64:ℕ):ℚ)/((2^64+1:ℕ):ℚ))*(Z0^2/(Z0^2+1)) ≤
      2*(((2^64:ℕ):ℚ)/((2^64+1:ℕ):ℚ)) *
        (((z^2:ℕ):ℚ)/((z^2+1:ℕ):ℚ)) :=
    mul_le_mul_of_nonneg_left h5 (by positivity)
  have hnum: (2 - 1/17645000000:ℚ) *
      (((3 * Z0)/(3 * Z0 - 2))*((Z0^2+2)/(Z0^2 - 2)) *
       ((5 * Z0)/(5 * Z0 - 1))*((25 * Z0+6)/(25 * Z0))) <
      2*(((2^64:ℕ):ℚ)/((2^64+1:ℕ):ℚ))*(Z0^2/(Z0^2+1)) := by
    have h64: ((2^64:ℕ):ℚ) = 18446744073709551616 := by norm_num
    have h64p: ((2^64+1:ℕ):ℚ) = 18446744073709551617 := by norm_num
    rw [h64, h64p]
    dsimp only [Z0]
    have hrew1: (2 - 1/17645000000:ℚ) = (35289999999:ℚ)/17645000000 := by norm_num
    have hrew2: (3*(39100000000:ℚ))/(3*39100000000 - 2) = 117300000000/117299999998 := by norm_num
    have hrew3: ((39100000000:ℚ)^2+2)/((39100000000:ℚ)^2 - 2) = 1528810000000000000002/1528809999999999999998 := by norm_num
    have hrew4: (5*(39100000000:ℚ))/(5*39100000000 - 1) = 195500000000/195499999999 := by norm_num
    have hrew5: (25*(39100000000:ℚ)+6)/(25*39100000000) = 977500000006/977500000000 := by norm_num
    have hrew6: ((39100000000:ℚ)^2)/((39100000000:ℚ)^2+1) = 1528810000000000000000/1528810000000000000001 := by norm_num
    rw [hrew1, hrew2, hrew3, hrew4, hrew5, hrew6]
    have hnat: (35289999999*117300000000*1528810000000000000002*195500000000*977500000006 *
        (18446744073709551617*1528810000000000000001):ℕ) <
        (2*18446744073709551616*1528810000000000000000 *
        (17645000000*117299999998*1528809999999999999998*195499999999*977500000000):ℕ) := by decide
    have hq: ((35289999999*117300000000*1528810000000000000002*195500000000*977500000006 *
        (18446744073709551617*1528810000000000000001):ℕ):ℚ) <
        ((2*18446744073709551616*1528810000000000000000 *
        (17645000000*117299999998*1528809999999999999998*195499999999*977500000000):ℕ):ℚ) := by
      exact_mod_cast hnat
    push_cast at hq
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
      mul_div_assoc' (2:ℚ), div_mul_div_comm, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hfinal := lt_of_le_of_lt (hLHS_ge.trans hP_ge) (lt_of_lt_of_le hP_lt
    (mul_le_mul_of_nonneg_left hRHS_le (by norm_num)))
  linarith
private structure Closed1Mod3 (S: Finset ℕ): Prop where
  prime: ∀ p ∈ S, p.Prime ∧ p % 3 = 1
  closed: ∀ p ∈ S, ∀ q:ℕ, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ S
  sqfree: ∀ p ∈ S, ∀ q:ℕ, q.Prime → q ≠ 2 → ¬ q^2 ∣ p+1
  uniq: ∀ q:ℕ, q.Prime → q ≠ 2 → ∀ p₁ ∈ S, ∀ p₂ ∈ S, q ∣ p₁+1 → q ∣ p₂+1 → p₁ = p₂
private lemma mersenne_lt_8191 {r:ℕ} (hrp: r.Prime) (hr3: r % 3 = 1)
    (hpow: r+1 = 2^(r+1).factorization 2) (hlt: r < 8191) :
    r = 7 ∨ r = 31 ∨ r = 127 := by
  have hk_lt: (r+1).factorization 2 < 13 := by
    by_contra hge
    have: 2^13 ≤ 2^(r+1).factorization 2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  set k := (r+1).factorization 2
  have hr_eq: r = 2 ^ k - 1 := by omega
  have hr2: 2 ≤ r := hrp.two_le
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
      k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 by omega) with
    h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h] at hr_eq; norm_num at hr_eq; omega
  · rw [h] at hr_eq; norm_num at hr_eq; omega
  · rw [h] at hr_eq; norm_num at hr_eq; omega
  · left; rw [h] at hr_eq; norm_num at hr_eq; exact hr_eq
  · rw [h] at hr_eq; norm_num at hr_eq; omega
  · right; left; rw [h] at hr_eq; norm_num at hr_eq; exact hr_eq
  · rw [h] at hr_eq; norm_num at hr_eq; omega
  · right; right; rw [h] at hr_eq; norm_num at hr_eq; exact hr_eq
  · rw [h] at hr_eq; norm_num at hr_eq; omega
  · rw [h] at hr_eq; norm_num at hr_eq; rw [hr_eq] at hrp
    rcases hrp.eq_one_or_self_of_dvd 7 (by decide) with h1 | h2 <;> omega
  · rw [h] at hr_eq; norm_num at hr_eq; omega
  · rw [h] at hr_eq; norm_num at hr_eq; rw [hr_eq] at hrp
    rcases hrp.eq_one_or_self_of_dvd 23 (by decide) with h1 | h2 <;> omega
  · rw [h] at hr_eq; norm_num at hr_eq; omega
private lemma closed1Mod3_split {S U Msmall: Finset ℕ} (hS: Closed1Mod3 S)
    (hU: U ⊆ S) (uList: List ℕ) (lb: ℕ → ℕ)
    (huSub: ∀ u ∈ uList, u ∈ U)
    (hUsed: ∀ u ∈ U, (∃ v ∈ U, u ∣ v+1) ∨ u ∈ uList)
    (hM_ge2: ∀ m ∈ Msmall, 2 ≤ m)
    (hM_ok: ∀ r ∈ S \ U, r = 7 ∨ r = 31 ∨ r = 127 → r ∈ Msmall)
    (hLB_ge2: ∀ u ∈ uList, 2 ≤ lb u)
    (hLB_ok: ∀ u ∈ uList, ∀ r ∈ S \ U, (∀ q ∈ S \ U, ¬ q ∣ r+1) → u ∣ r+1 → lb u ≤ r) :
    ∏ p ∈ S, (((p:ℚ)+1)/(p:ℚ)) ≤
      (∏ u ∈ U, (((u:ℚ)+1)/(u:ℚ))) *
      (∏ u ∈ uList.toFinset, B (lb u)) *
      (∏ m ∈ Msmall, B m)*(8192/8188:ℚ) := by
  classical
  let S' := S \ U
  have hsplitU: ∏ p ∈ S, (((p:ℚ)+1)/(p:ℚ)) =
      (∏ u ∈ U, (((u:ℚ)+1)/(u:ℚ)))*(∏ p ∈ S', (((p:ℚ)+1)/(p:ℚ))) := by
    rw [mul_comm]; exact (prod_sdiff hU).symm
  rw [hsplitU, mul_assoc, mul_assoc]
  have hU_nn: 0 ≤ ∏ u ∈ U, (((u:ℚ)+1)/(u:ℚ)) :=
    prod_nonneg fun u hu => by
      have: (2:ℚ) ≤ u := by exact_mod_cast (hS.prime u (hU hu)).1.two_le
      positivity
  refine mul_le_mul_of_nonneg_left ?_ hU_nn
  let gS': ℕ → ℕ := fun p =>
    let s := S'.filter (fun q => q ∣ p+1)
    if h: s.Nonempty then s.min' h else 0
  have hgS'_spec: ∀ p:ℕ, (gS' p ∈ S' ∧ gS' p ∣ p+1) ∨ (gS' p = 0 ∧ ∀ q ∈ S', ¬ q ∣ p+1) := by
    intro p; dsimp only [gS']; split_ifs with h
    · exact Or.inl (mem_filter.mp (Finset.min'_mem _ h))
    · exact Or.inr ⟨rfl, fun q hq hqd => h ⟨q, mem_filter.mpr ⟨hq, hqd⟩⟩⟩
  have hpb: ∏ p ∈ S', (((p:ℚ)+1)/(p:ℚ)) ≤ ∏ r ∈ S'.filter (fun r => gS' r ∉ S'), B r := by
    refine path_bound gS' S' ?_ ?_ ?_
    · intro p hp; exact (hS.prime p (mem_sdiff.mp hp).1).1.two_le
    · intro p hp hgp
      have hpS := (mem_sdiff.mp hp).1
      have h2d: 2 ∣ p+1 := by
        rcases (hS.prime p hpS).1.eq_two_or_odd with h2 | hodd
        · have := (hS.prime p hpS).2; omega
        · omega
      rcases hgS'_spec p with ⟨h1, h2⟩ | ⟨h0, _⟩
      · have hqp := (hS.prime _ (mem_sdiff.mp h1).1).1
        have hq2: gS' p ≠ 2 := by have := (hS.prime _ (mem_sdiff.mp h1).1).2; omega
        exact Nat.le_of_dvd (Nat.add_one_pos p) ((coprime_two_of_prime hqp hq2).mul_dvd_of_dvd_of_dvd h2d h2)
      · rw [h0] at hgp; exact ((hS.prime 0 (mem_sdiff.mp hgp).1).1.ne_zero rfl).elim
    · intro p hp p' hp' hgp heq
      rcases hgS'_spec p with ⟨h1, h2⟩ | ⟨h0, _⟩
      · rcases hgS'_spec p' with ⟨_, h2'⟩ | ⟨h0', _⟩
        · have hqp := (hS.prime _ (mem_sdiff.mp h1).1).1
          have hq2: gS' p ≠ 2 := by have := (hS.prime _ (mem_sdiff.mp h1).1).2; omega
          exact hS.uniq (gS' p) hqp hq2 p (mem_sdiff.mp hp).1 p' (mem_sdiff.mp hp').1 h2 (heq ▸ h2')
        · rw [h0'] at heq; rw [heq] at hgp
          exact ((hS.prime 0 (mem_sdiff.mp hgp).1).1.ne_zero rfl).elim
      · rw [h0] at hgp; exact ((hS.prime 0 (mem_sdiff.mp hgp).1).1.ne_zero rfl).elim
  refine hpb.trans ?_
  let R' := S'.filter (fun r => gS' r ∉ S')
  have hR'_noS': ∀ r ∈ R', ∀ q ∈ S', ¬ q ∣ r+1 := by
    intro r hr
    rcases hgS'_spec r with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact ((mem_filter.mp hr).2 h1).elim
    · exact h2
  let R'u := R'.filter (fun r => ∃ u ∈ uList.toFinset, u ∣ r+1)
  let R'm := R'.filter (fun r => ¬ ∃ u ∈ uList.toFinset, u ∣ r+1)
  have hsp1: ∏ r ∈ R', B r = (∏ r ∈ R'u, B r)*(∏ r ∈ R'm, B r) :=
    (prod_filter_mul_prod_filter_not R' _ B).symm
  rw [hsp1]
  have hRu_le: ∏ r ∈ R'u, B r ≤ ∏ u ∈ uList.toFinset, B (lb u) := by
    let fu: ℕ → ℕ := fun r =>
      let s := uList.toFinset.filter (fun u => u ∣ r+1)
      if h: s.Nonempty then s.min' h else 0
    have hfu_spec: ∀ r ∈ R'u, fu r ∈ uList.toFinset ∧ fu r ∣ r+1 := by
      intro r hr
      have hne: (uList.toFinset.filter (fun u => u ∣ r+1)).Nonempty := by
        obtain ⟨u, hu, hd⟩ := (mem_filter.mp hr).2
        exact ⟨u, mem_filter.mpr ⟨hu, hd⟩⟩
      dsimp only [fu]; rw [dif_pos hne]
      exact mem_filter.mp (Finset.min'_mem _ hne)
    have hfu_inj: Set.InjOn fu (R'u: Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 := hfu_spec r₁ hr₁
      have h2 := hfu_spec r₂ hr₂
      have huS: fu r₁ ∈ S := hU (huSub _ (List.mem_toFinset.mp h1.1))
      have hup := (hS.prime _ huS).1
      have hu2: fu r₁ ≠ 2 := by have := (hS.prime _ huS).2; omega
      exact hS.uniq (fu r₁) hup hu2 r₁ (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hr₁).1).1).1
        r₂ (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hr₂).1).1).1 h1.2 (heq ▸ h2.2)
    have h1: ∏ r ∈ R'u, B r ≤ ∏ r ∈ R'u, B (lb (fu r)) := by
      refine prod_le_prod (fun r hr =>
        (B_pos (hS.prime r (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hr).1).1).1).1.two_le).le) ?_
      intro r hr
      have hfs := hfu_spec r hr
      have hrR' := (mem_filter.mp hr).1
      have hge := hLB_ok (fu r) (List.mem_toFinset.mp hfs.1) r (mem_filter.mp hrR').1 (hR'_noS' r hrR') hfs.2
      exact B_anti (hLB_ge2 _ (List.mem_toFinset.mp hfs.1)) hge
    rw [← prod_image (f := fun u => B (lb u)) hfu_inj] at h1
    have himg_sub: R'u.image fu ⊆ uList.toFinset := by
      intro u hu; obtain ⟨r, hr, rfl⟩ := mem_image.mp hu; exact (hfu_spec r hr).1
    refine h1.trans ?_
    rw [← prod_sdiff himg_sub]
    have hge1: 1 ≤ ∏ u ∈ uList.toFinset \ R'u.image fu, B (lb u) :=
      one_le_prod_rat _ _ fun u hu => one_le_B (hLB_ge2 u (List.mem_toFinset.mp (mem_sdiff.mp hu).1))
    have hnn: 0 ≤ ∏ u ∈ R'u.image fu, B (lb u) :=
      prod_nonneg fun u hu => (B_pos (hLB_ge2 u (List.mem_toFinset.mp (himg_sub hu)))).le
    exact le_mul_of_one_le_left hnn hge1
  have hRm_pow: ∀ r ∈ R'm, r+1 = 2^(r+1).factorization 2 := by
    intro r hr
    have hrR' := (mem_filter.mp hr).1
    have hrS' := (mem_filter.mp hrR').1
    have hrS := (mem_sdiff.mp hrS').1
    have hrNotU := (mem_sdiff.mp hrS').2
    have hno_u := (mem_filter.mp hr).2
    have h2d: 2 ∣ r+1 := by
      rcases (hS.prime r hrS).1.eq_two_or_odd with h2 | hodd
      · have := (hS.prime r hrS).2; omega
      · omega
    have hpf: (r+1).primeFactors = {2} := by
      ext q
      simp only [Nat.mem_primeFactors, mem_singleton]
      constructor
      · rintro ⟨hq, hqd, _⟩
        by_contra hq2
        have hqS := hS.closed r hrS q hq hq2 hqd
        by_cases hqU: q ∈ U
        · rcases hUsed q hqU with ⟨v, hvU, hqv⟩ | hqL
          · exact hrNotU ((hS.uniq q hq hq2 r hrS v (hU hvU) hqd hqv) ▸ hvU)
          · exact hno_u ⟨q, List.mem_toFinset.mpr hqL, hqd⟩
        · exact hR'_noS' r hrR' q (mem_sdiff.mpr ⟨hqS, hqU⟩) hqd
      · rintro rfl; exact ⟨Nat.prime_two, h2d, Nat.add_one_ne_zero r⟩
    have hself := (prod_primeFactors_pow_self (Nat.add_one_ne_zero r)).symm
    rw [hpf, prod_singleton] at hself
    exact hself
  let R'm_sm := R'm.filter (fun r => r < 8191)
  let R'm_lg := R'm.filter (fun r => ¬ r < 8191)
  have hsp2: ∏ r ∈ R'm, B r = (∏ r ∈ R'm_sm, B r)*(∏ r ∈ R'm_lg, B r) :=
    (prod_filter_mul_prod_filter_not R'm _ B).symm
  have hRm_sm_le: ∏ r ∈ R'm_sm, B r ≤ ∏ m ∈ Msmall, B m := by
    have hsub: R'm_sm ⊆ Msmall := by
      intro r hr
      have hrRm := (mem_filter.mp hr).1
      have hlt := (mem_filter.mp hr).2
      have hrS' := (mem_filter.mp (mem_filter.mp hrRm).1).1
      have hrS := (mem_sdiff.mp hrS').1
      have h3 := mersenne_lt_8191 (hS.prime r hrS).1 (hS.prime r hrS).2 (hRm_pow r hrRm) hlt
      exact hM_ok r hrS' h3
    rw [← prod_sdiff hsub]
    have hge1: 1 ≤ ∏ m ∈ Msmall \ R'm_sm, B m :=
      one_le_prod_rat _ _ fun m hm => one_le_B (hM_ge2 m (mem_sdiff.mp hm).1)
    have hnn: 0 ≤ ∏ r ∈ R'm_sm, B r :=
      prod_nonneg fun r hr => (B_pos (hM_ge2 r (hsub hr))).le
    exact le_mul_of_one_le_left hnn hge1
  have hRm_lg_le: ∏ r ∈ R'm_lg, B r ≤ (8192/8188:ℚ) := by
    have htb := tail_bound R'm_lg.card R'm_lg 8191 rfl (by decide)
      (fun r hr => by have := (mem_filter.mp hr).2; omega)
      (fun r hr s hs hlt => by
        have hfr := hRm_pow r (mem_filter.mp hr).1
        have hfs := hRm_pow s (mem_filter.mp hs).1
        have hklt: (r+1).factorization 2 < (s+1).factorization 2 := by
          by_contra hge
          have := Nat.pow_le_pow_right (by decide: 1 ≤ 2) (by omega: (s+1).factorization 2 ≤ (r+1).factorization 2)
          omega
        have hpow: 2*2^(r+1).factorization 2 ≤ 2^(s+1).factorization 2 := by
          calc 2*2^(r+1).factorization 2 = 2^((r+1).factorization 2+1) := by ring
            _ ≤ 2^(s+1).factorization 2 := Nat.pow_le_pow_right (by decide) hklt
        omega)
    refine htb.trans_eq (by norm_num)
  have hRm_le: ∏ r ∈ R'm, B r ≤ (∏ m ∈ Msmall, B m)*(8192/8188:ℚ) := by
    rw [hsp2]
    have hlg_nn: 0 ≤ ∏ r ∈ R'm_lg, B r :=
      prod_nonneg fun r hr => (B_pos (by have := (mem_filter.mp hr).2; omega)).le
    have hsm_nn: 0 ≤ ∏ m ∈ Msmall, B m :=
      prod_nonneg fun m hm => (B_pos (hM_ge2 m hm)).le
    exact mul_le_mul hRm_sm_le hRm_lg_le hlg_nn hsm_nn
  have hRm_nn: 0 ≤ ∏ r ∈ R'm, B r :=
    prod_nonneg fun r hr =>
      (B_pos (hS.prime r (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hr).1).1).1).1.two_le).le
  have hRu_nn: 0 ≤ ∏ u ∈ uList.toFinset, B (lb u) :=
    prod_nonneg fun u hu => (B_pos (hLB_ge2 u (List.mem_toFinset.mp hu))).le
  exact mul_le_mul hRu_le hRm_le hRm_nn hRu_nn
private lemma closed1Mod3_le_base {S: Finset ℕ} (hS: Closed1Mod3 S) :
    ∏ p ∈ S, (((p:ℚ)+1)/(p:ℚ)) ≤ (4/3)*(16/15)*(64/63)*(8192/8188) := by
  have h := closed1Mod3_split hS (U := ∅) (Msmall := {7,31,127}) (Finset.empty_subset S) [] (fun _ => 2)
    (by simp) (by simp) (by decide)
    (fun r _ hr => by rcases hr with rfl | rfl | rfl <;> decide)
    (by simp) (by simp)
  refine h.trans_eq ?_
  have hM: ∏ m ∈ ({7,31,127}: Finset ℕ), B m = (4/3)*(16/15)*(64/63) := by
    rw [prod_insert (by decide), prod_insert (by decide), prod_singleton]
    unfold B; norm_num
  simp only [prod_empty, List.toFinset_nil, one_mul, hM]
private lemma odd_part_div_subset {S U: Finset ℕ} (hS: Closed1Mod3 S) (hU: U ⊆ S)
    {r:ℕ} (hr: r ∈ S \ U) (hnoS': ∀ q ∈ S \ U, ¬ q ∣ r+1)
    (uList: List ℕ) (hUsed: ∀ u ∈ U, (∃ v ∈ U, u ∣ v+1) ∨ u ∈ uList) :
    ∃ D:ℕ, D ∣ uList.prod ∧ r+1 = 2^(r+1).factorization 2 * D := by
  classical
  have hrS := (mem_sdiff.mp hr).1
  have hrNotU := (mem_sdiff.mp hr).2
  set T := (r+1).primeFactors.erase 2
  have hT_sub: T ⊆ uList.toFinset := by
    intro q hq
    have hq1 := mem_erase.mp hq
    have hqp := Nat.prime_of_mem_primeFactors hq1.2
    have hqd := Nat.dvd_of_mem_primeFactors hq1.2
    have hqS := hS.closed r hrS q hqp hq1.1 hqd
    by_cases hqU: q ∈ U
    · rcases hUsed q hqU with ⟨v, hvU, hqv⟩ | hqL
      · exact (hrNotU ((hS.uniq q hqp hq1.1 r hrS v (hU hvU) hqd hqv) ▸ hvU)).elim
      · exact List.mem_toFinset.mpr hqL
    · exact (hnoS' q (mem_sdiff.mpr ⟨hqS, hqU⟩) hqd).elim
  have hT_fac1: ∀ q ∈ T, (r+1).factorization q = 1 := by
    intro q hq
    have hq1 := mem_erase.mp hq
    have hqp := Nat.prime_of_mem_primeFactors hq1.2
    have hqd := Nat.dvd_of_mem_primeFactors hq1.2
    have h1 := (hqp.dvd_iff_one_le_factorization (Nat.add_one_ne_zero r)).mp hqd
    have h2: ¬ 2 ≤ (r+1).factorization q := fun h =>
      hS.sqfree r hrS q hqp hq1.1 ((hqp.pow_dvd_iff_le_factorization (Nat.add_one_ne_zero r)).mpr h)
    omega
  have h2d: 2 ∣ r+1 := by
    rcases (hS.prime r hrS).1.eq_two_or_odd with h2 | hodd
    · have := (hS.prime r hrS).2; omega
    · omega
  have h2m: 2 ∈ (r+1).primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, Nat.add_one_ne_zero r⟩
  refine ⟨∏ q ∈ T, q, ?_, ?_⟩
  · have h1: ∏ q ∈ T, q ∣ ∏ q ∈ uList.toFinset, q := prod_dvd_prod_of_subset T uList.toFinset id hT_sub
    have h2: ∏ q ∈ uList.toFinset, q ∣ uList.prod := by
      clear h1 hT_sub hT_fac1 hUsed
      induction uList with
      | nil => simp
      | cons a l ih =>
        rw [List.toFinset_cons, List.prod_cons]
        by_cases ha: a ∈ l.toFinset
        · rw [insert_eq_of_mem ha]
          exact ih.trans (dvd_mul_left _ _)
        · rw [prod_insert ha]
          exact mul_dvd_mul_left a ih
    exact h1.trans h2
  · have hself := (prod_primeFactors_pow_self (Nat.add_one_ne_zero r)).symm
    rw [← insert_erase h2m, prod_insert (Finset.notMem_erase 2 _)] at hself
    have hTeq: ∏ q ∈ T, q^(r+1).factorization q = ∏ q ∈ T, q :=
      prod_congr rfl fun q hq => by rw [hT_fac1 q hq, pow_one]
    rw [hTeq] at hself
    exact hself
private def checkNoChild (u prodU bound:ℕ) (excl: List ℕ): Bool :=
  (List.range bound).all fun r =>
    if r < 7 || r % 3 != 1 || excl.contains r then true
    else if (r+1) % u != 0 then true
    else
      let rec oddPart (n:ℕ): ℕ → ℕ
        | 0 => n
        | fuel+1 => if n % 2 == 0 then oddPart (n/2) fuel else n
      let d := oddPart (r+1) 20
      if prodU % d != 0 then true
      else !(checkSmallPrime r)
private lemma oddPart_eq: ∀ (fuel n:ℕ), n < 2 ^ fuel →
    (checkNoChild.oddPart n fuel) ∣ n ∧
    (∀ k D:ℕ, D % 2 = 1 → n = 2 ^ k * D → checkNoChild.oddPart n fuel = D) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    have hn0: n = 0 := by simp at hn; omega
    subst hn0
    refine ⟨dvd_rfl, fun k D hD heq => ?_⟩
    have: 1 ≤ 2 ^ k * D := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    omega
  | succ fuel ih =>
    intro n hn
    unfold checkNoChild.oddPart
    split_ifs with hev
    · have h2: n % 2 = 0 := by simpa using hev
      have hlt: n/2 < 2 ^ fuel := by rw [pow_succ] at hn; omega
      obtain ⟨hd1, hd2⟩ := ih (n/2) hlt
      refine ⟨hd1.trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero h2)), fun k D hD heq => ?_⟩
      have hk_pos: 1 ≤ k := by
        by_contra hk0
        have: k = 0 := by omega
        subst this; simp at heq; omega
      have hdiv: n/2 = 2^(k - 1) * D := by
        have h1: 2 ^ k = 2*2^(k - 1) := by
          conv_lhs => rw [show k = (k - 1)+1 by omega, pow_succ]
          ring
        rw [h1, mul_assoc] at heq
        omega
      exact hd2 (k - 1) D hD hdiv
    · have hodd: n % 2 = 1 := by simp at hev; omega
      refine ⟨dvd_rfl, fun k D hD heq => ?_⟩
      have hk0: k = 0 := by
        by_contra hk
        have h2d: 2 ∣ 2 ^ k := dvd_pow_self 2 hk
        have: 2 ∣ n := h2d.trans ⟨D, heq⟩
        omega
      subst hk0; simpa using heq
private lemma checkNoChild_sound {u prodU bound:ℕ} {excl: List ℕ}
    (hb: bound < 2^20) (hchk: checkNoChild u prodU bound excl = true)
    {r:ℕ} (hrp: r.Prime) (hr3: r % 3 = 1) (hnotEx: r ∉ excl)
    (hu: u ∣ r+1) {D:ℕ} (hDodd: D % 2 = 1) (hDdvd: D ∣ prodU)
    (heq: r+1 = 2^(r+1).factorization 2 * D): bound ≤ r := by
  by_contra hlt
  push Not at hlt
  have hall := List.all_eq_true.mp hchk r (List.mem_range.mpr hlt)
  have hr7: 7 ≤ r := by
    have := hrp.two_le
    have h4: r ≠ 4 := fun h => by subst h; norm_num at hrp
    omega
  have h1: (r < 7 || r % 3 != 1 || excl.contains r) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]
    refine ⟨⟨by omega, hr3⟩, ?_⟩
    rw [← Bool.not_eq_true, List.contains_iff_mem]
    exact hnotEx
  have h2: ((r+1) % u != 0) = false := by
    simp [Nat.mod_eq_zero_of_dvd hu]
  have hodd_eq: checkNoChild.oddPart (r+1) 20 = D :=
    (oddPart_eq 20 (r+1) (by omega)).2 ((r+1).factorization 2) D hDodd heq
  have h3: (prodU % D != 0) = false := by
    simp [Nat.mod_eq_zero_of_dvd hDdvd]
  dsimp only at hall
  rw [h1, if_neg (by decide), h2, if_neg (by decide), hodd_eq, h3, if_neg (by decide)] at hall
  have hsp: checkSmallPrime r = true := by
    unfold checkSmallPrime
    rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨hrp.two_le, fun i hi => ?_⟩
    have hi' := List.mem_range.mp hi
    simp only [bne_iff_ne, ne_eq]
    intro h0
    rcases hrp.eq_one_or_self_of_dvd (i+2) (Nat.dvd_of_mod_eq_zero h0) with h1' | h2' <;> omega
  simp [hsp] at hall
private lemma odd_prod_of_mem_S {S: Finset ℕ} (hS: Closed1Mod3 S) {l: List ℕ}
    (hl: ∀ u ∈ l, u ∈ S): l.prod % 2 = 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons, Nat.mul_mod]
    have ha: a % 2 = 1 := by
      have haS := hl a List.mem_cons_self
      rcases (hS.prime a haS).1.eq_two_or_odd with h2 | hodd
      · have := (hS.prime a haS).2; omega
      · exact hodd
    rw [ha, ih (fun u hu => hl u (List.mem_cons_of_mem a hu))]
private lemma closed1Mod3_child_lb {S U: Finset ℕ} (hS: Closed1Mod3 S) (hU: U ⊆ S)
    {uList excl: List ℕ} {u bound:ℕ}
    (huSub: ∀ x ∈ uList, x ∈ U)
    (hUsed: ∀ x ∈ U, (∃ v ∈ U, x ∣ v+1) ∨ x ∈ uList)
    (hExcl: ∀ x ∈ excl, x ∉ S \ U)
    (hb: bound < 2^20)
    (hchk: checkNoChild u uList.prod bound excl = true) :
    ∀ r ∈ S \ U, (∀ q ∈ S \ U, ¬ q ∣ r+1) → u ∣ r+1 → bound ≤ r := by
  intro r hr hnoS' hur
  obtain ⟨D, hDdvd, heq⟩ := odd_part_div_subset hS hU hr hnoS' uList hUsed
  have hprod_odd: uList.prod % 2 = 1 := odd_prod_of_mem_S hS (fun x hx => hU (huSub x hx))
  have hDodd: D % 2 = 1 := by
    rcases hDdvd with ⟨k, hk⟩
    by_contra hDe
    have: 2 ∣ uList.prod := (Nat.dvd_of_mod_eq_zero (by omega)).trans ⟨k, hk⟩
    omega
  have hrS := (mem_sdiff.mp hr).1
  exact checkNoChild_sound hb hchk (hS.prime r hrS).1 (hS.prime r hrS).2
    (fun h => hExcl r h hr) hur hDodd hDdvd heq
private lemma closed1Mod3_le_14 {S: Finset ℕ} (hS: Closed1Mod3 S) :
    ∏ p ∈ S, (((p:ℚ)+1)/(p:ℚ)) < 14/10 := by
  classical
  by_cases h7: 7 ∈ S
  · by_cases h13: 13 ∈ S
    · have hU: ({7,13}: Finset ℕ) ⊆ S := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hchk13: checkNoChild 13 ([13]: List ℕ).prod 103 [] = true := by decide +kernel
      have h := closed1Mod3_split hS hU [13] (fun _ => 103)
        (by simp)
        (fun u hu => by
          simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl
          · left; exact ⟨13, by simp, by decide⟩
          · right; simp)
        (by decide: ∀ m ∈ ({31,127}: Finset ℕ), 2 ≤ m)
        (fun r hr h3 => by
          rcases h3 with rfl | rfl | rfl
          · exact ((mem_sdiff.mp hr).2 (by simp)).elim
          · decide
          · decide)
        (by simp)
        (fun u hu => by
          simp only [List.mem_singleton] at hu; subst hu
          exact closed1Mod3_child_lb hS hU (by simp)
            (fun x hx => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl
              · left; exact ⟨13, by simp, by decide⟩
              · right; simp)
            (by simp) (by decide) hchk13)
      refine lt_of_le_of_lt h ?_
      have h1: ∏ u ∈ ({7,13}: Finset ℕ), (((u:ℚ)+1)/(u:ℚ)) = (8/7)*(14/13) := by
        rw [prod_insert (by decide), prod_singleton]; norm_num
      have h2: ∏ m ∈ ({31,127}: Finset ℕ), B m = (32/30)*(128/126) := by
        rw [prod_insert (by decide), prod_singleton]; unfold B; norm_num
      rw [h1, h2]
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, prod_singleton]
      unfold B; norm_num
    · have hU: ({7}: Finset ℕ) ⊆ S := singleton_subset_iff.mpr h7
      have hchk7: checkNoChild 7 ([7]: List ℕ).prod 223 [13] = true := by decide +kernel
      have h := closed1Mod3_split hS hU [7] (fun _ => 223)
        (by simp) (fun u hu => Or.inr (by simpa using hu))
        (by decide: ∀ m ∈ ({31,127}: Finset ℕ), 2 ≤ m)
        (fun r hr h3 => by
          rcases h3 with rfl | rfl | rfl
          · exact ((mem_sdiff.mp hr).2 (by simp)).elim
          · decide
          · decide)
        (by simp)
        (fun u hu => by
          simp only [List.mem_singleton] at hu; subst hu
          exact closed1Mod3_child_lb hS hU (by simp) (fun x hx => Or.inr (by simpa using hx))
            (fun x hx hx' => by simp at hx; subst hx; exact h13 (mem_sdiff.mp hx').1)
            (by decide) hchk7)
      refine lt_of_le_of_lt h ?_
      have h2: ∏ m ∈ ({31,127}: Finset ℕ), B m = (32/30)*(128/126) := by
        rw [prod_insert (by decide), prod_singleton]; unfold B; norm_num
      rw [h2]
      simp only [prod_singleton, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
      unfold B; norm_num
  · have h := closed1Mod3_split hS (U := ∅) (Msmall := {31,127}) (Finset.empty_subset S) [] (fun _ => 2)
      (by simp) (by simp) (by decide)
      (fun r hr h3 => by
        rcases h3 with rfl | rfl | rfl
        · exact (h7 (mem_sdiff.mp hr).1).elim
        · decide
        · decide)
      (by simp) (by simp)
    refine lt_of_le_of_lt h ?_
    have h2: ∏ m ∈ ({31,127}: Finset ℕ), B m = (32/30)*(128/126) := by
      rw [prod_insert (by decide), prod_singleton]; unfold B; norm_num
    rw [h2]
    simp only [prod_empty, List.toFinset_nil, one_mul]
    norm_num
private lemma prod_subset_le {S T: Finset ℕ} (hS: Closed1Mod3 S) (hT: T ⊆ S) :
    ∏ p ∈ T, (((p:ℚ)+1)/(p:ℚ)) ≤ ∏ p ∈ S, (((p:ℚ)+1)/(p:ℚ)) := by
  rw [← prod_sdiff hT]
  have hge1: 1 ≤ ∏ p ∈ S \ T, (((p:ℚ)+1)/(p:ℚ)) :=
    one_le_prod_rat _ _ fun p hp => by
      have: (2:ℚ) ≤ p := by exact_mod_cast (hS.prime p (mem_sdiff.mp hp).1).1.two_le
      rw [one_le_div (by linarith)]; linarith
  have hnn: 0 ≤ ∏ p ∈ T, (((p:ℚ)+1)/(p:ℚ)) :=
    prod_nonneg fun p hp => by
      have: (2:ℚ) ≤ p := by exact_mod_cast (hS.prime p (hT hp)).1.two_le
      positivity
  exact le_mul_of_one_le_left hnn hge1
private lemma closed1Mod3_gap_t1 {S: Finset ℕ} (hS: Closed1Mod3 S)
    (hlt: ∏ p ∈ S, (((p:ℚ)+1)/(p:ℚ)) < 5/4) :
    ∏ p ∈ S, (((p:ℚ)+1)/(p:ℚ)) < 1247/1000 := by
  classical
  by_cases h7: 7 ∈ S
  · by_cases h13: 13 ∈ S
    · by_cases h31: 31 ∈ S
      · exfalso
        have hsub: ({7,13,31}: Finset ℕ) ⊆ S := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hge := prod_subset_le hS hsub
        have hval: ∏ p ∈ ({7,13,31}: Finset ℕ), (((p:ℚ)+1)/(p:ℚ)) = (8/7)*(14/13)*(32/31) := by
          rw [prod_insert (by decide), prod_insert (by decide), prod_singleton]; norm_num
        linarith
      · by_cases h103: 103 ∈ S
        · by_cases h127: 127 ∈ S
          · exfalso
            have hsub: ({7,13,103,127}: Finset ℕ) ⊆ S := by
              intro x hx; simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl <;> assumption
            have hge := prod_subset_le hS hsub
            have hval: ∏ p ∈ ({7,13,103,127}: Finset ℕ), (((p:ℚ)+1)/(p:ℚ)) =
                (8/7)*(14/13)*(104/103)*(128/127) := by
              rw [prod_insert (by decide), prod_insert (by decide),
                prod_insert (by decide), prod_singleton]; norm_num
            linarith
          · have hU: ({7,13,103}: Finset ℕ) ⊆ S := by
              intro x hx; simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            have hchk103: checkNoChild 103 ([103]: List ℕ).prod 823 [] = true := by decide +kernel
            have h := closed1Mod3_split hS hU [103] (fun _ => 823)
              (by simp)
              (fun u hu => by
                simp only [mem_insert, mem_singleton] at hu
                rcases hu with rfl | rfl | rfl
                · left; exact ⟨13, by simp, by decide⟩
                · left; exact ⟨103, by simp, by decide⟩
                · right; simp)
              (by simp: ∀ m ∈ (∅: Finset ℕ), 2 ≤ m)
              (fun r hr h3 => by
                rcases h3 with rfl | rfl | rfl
                · exact ((mem_sdiff.mp hr).2 (by simp)).elim
                · exact (h31 (mem_sdiff.mp hr).1).elim
                · exact (h127 (mem_sdiff.mp hr).1).elim)
              (by simp)
              (fun u hu => by
                simp only [List.mem_singleton] at hu; subst hu
                exact closed1Mod3_child_lb hS hU (by simp)
                  (fun x hx => by
                    simp only [mem_insert, mem_singleton] at hx
                    rcases hx with rfl | rfl | rfl
                    · left; exact ⟨13, by simp, by decide⟩
                    · left; exact ⟨103, by simp, by decide⟩
                    · right; simp)
                  (by simp) (by decide) hchk103)
            refine lt_of_le_of_lt h ?_
            have h1: ∏ u ∈ ({7,13,103}: Finset ℕ), (((u:ℚ)+1)/(u:ℚ)) =
                (8/7)*(14/13)*(104/103) := by
              rw [prod_insert (by decide), prod_insert (by decide), prod_singleton]; norm_num
            rw [h1]
            simp only [prod_empty, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
              prod_singleton, mul_one]
            unfold B; norm_num
        · by_cases h127: 127 ∈ S
          · have hU: ({7,13,127}: Finset ℕ) ⊆ S := by
              intro x hx; simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            have hchk13: checkNoChild 13 ([13,127]: List ℕ).prod 1663 [103] = true := by decide +kernel
            have hchk127: checkNoChild 127 ([13,127]: List ℕ).prod 3301 [103] = true := by decide +kernel
            have h := closed1Mod3_split hS hU [13,127] (fun u => if u = 13 then 1663 else 3301)
              (by simp)
              (fun u hu => by
                simp only [mem_insert, mem_singleton] at hu
                rcases hu with rfl | rfl | rfl
                · left; exact ⟨13, by simp, by decide⟩
                · right; simp
                · right; simp)
              (by simp: ∀ m ∈ (∅: Finset ℕ), 2 ≤ m)
              (fun r hr h3 => by
                rcases h3 with rfl | rfl | rfl
                · exact ((mem_sdiff.mp hr).2 (by simp)).elim
                · exact (h31 (mem_sdiff.mp hr).1).elim
                · exact ((mem_sdiff.mp hr).2 (by simp)).elim)
              (fun u hu => by simp at hu; rcases hu with rfl | rfl <;> decide)
              (fun u hu => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                have hUsed': ∀ x ∈ ({7,13,127}: Finset ℕ), (∃ v ∈ ({7,13,127}: Finset ℕ), x ∣ v+1) ∨ x ∈ [13,127] := by
                  intro x hx; simp only [mem_insert, mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl
                  · left; exact ⟨13, by simp, by decide⟩
                  · right; simp
                  · right; simp
                have hExcl': ∀ x ∈ ([103]: List ℕ), x ∉ S \ {7,13,127} := fun x hx hx' => by
                  simp at hx; subst hx; exact h103 (mem_sdiff.mp hx').1
                rcases hu with rfl | rfl
                · simpa using closed1Mod3_child_lb hS hU (by simp) hUsed' hExcl' (by decide) hchk13
                · simpa using closed1Mod3_child_lb hS hU (by simp) hUsed' hExcl' (by decide) hchk127)
            refine lt_of_le_of_lt h ?_
            have h1: ∏ u ∈ ({7,13,127}: Finset ℕ), (((u:ℚ)+1)/(u:ℚ)) =
                (8/7)*(14/13)*(128/127) := by
              rw [prod_insert (by decide), prod_insert (by decide), prod_singleton]; norm_num
            have h2: ∏ u ∈ ([13,127]: List ℕ).toFinset, B (if u = 13 then 1663 else 3301) =
                B 1663 * B 3301 := by
              simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
              rw [prod_insert (by decide), prod_singleton]; norm_num
            rw [h1, h2]
            simp only [prod_empty, mul_one]
            unfold B; norm_num
          · have hU: ({7,13}: Finset ℕ) ⊆ S := by
              intro x hx; simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have hchk13: checkNoChild 13 ([13]: List ℕ).prod 1663 [103] = true := by decide +kernel
            have h := closed1Mod3_split hS hU [13] (fun _ => 1663)
              (by simp)
              (fun u hu => by
                simp only [mem_insert, mem_singleton] at hu
                rcases hu with rfl | rfl
                · left; exact ⟨13, by simp, by decide⟩
                · right; simp)
              (by simp: ∀ m ∈ (∅: Finset ℕ), 2 ≤ m)
              (fun r hr h3 => by
                rcases h3 with rfl | rfl | rfl
                · exact ((mem_sdiff.mp hr).2 (by simp)).elim
                · exact (h31 (mem_sdiff.mp hr).1).elim
                · exact (h127 (mem_sdiff.mp hr).1).elim)
              (by simp)
              (fun u hu => by
                simp only [List.mem_singleton] at hu; subst hu
                exact closed1Mod3_child_lb hS hU (by simp)
                  (fun x hx => by
                    simp only [mem_insert, mem_singleton] at hx
                    rcases hx with rfl | rfl
                    · left; exact ⟨13, by simp, by decide⟩
                    · right; simp)
                  (fun x hx hx' => by simp at hx; subst hx; exact h103 (mem_sdiff.mp hx').1)
                  (by decide) hchk13)
            refine lt_of_le_of_lt h ?_
            have h1: ∏ u ∈ ({7,13}: Finset ℕ), (((u:ℚ)+1)/(u:ℚ)) = (8/7)*(14/13) := by
              rw [prod_insert (by decide), prod_singleton]; norm_num
            rw [h1]
            simp only [prod_empty, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
              prod_singleton, mul_one]
            unfold B; norm_num
    · by_cases h31: 31 ∈ S
      · by_cases h61: 61 ∈ S
        · have hU: ({7,31,61}: Finset ℕ) ⊆ S := by
            intro x hx; simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have hchk7: checkNoChild 7 ([7,61]: List ℕ).prod 223 [13] = true := by decide +kernel
          have hchk61: checkNoChild 61 ([7,61]: List ℕ).prod 487 [13] = true := by decide +kernel
          have h := closed1Mod3_split hS hU [7,61] (fun u => if u = 7 then 223 else 487)
            (by simp)
            (fun u hu => by
              simp only [mem_insert, mem_singleton] at hu
              rcases hu with rfl | rfl | rfl
              · right; simp
              · left; exact ⟨61, by simp, by decide⟩
              · right; simp)
            (by decide: ∀ m ∈ ({127}: Finset ℕ), 2 ≤ m)
            (fun r hr h3 => by
              rcases h3 with rfl | rfl | rfl
              · exact ((mem_sdiff.mp hr).2 (by simp)).elim
              · exact ((mem_sdiff.mp hr).2 (by simp)).elim
              · decide)
            (fun u hu => by simp at hu; rcases hu with rfl | rfl <;> decide)
            (fun u hu => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
              have hUsed': ∀ x ∈ ({7,31,61}: Finset ℕ), (∃ v ∈ ({7,31,61}: Finset ℕ), x ∣ v+1) ∨ x ∈ [7,61] := by
                intro x hx; simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl | rfl
                · right; simp
                · left; exact ⟨61, by simp, by decide⟩
                · right; simp
              have hExcl': ∀ x ∈ ([13]: List ℕ), x ∉ S \ {7,31,61} := fun x hx hx' => by
                simp at hx; subst hx; exact h13 (mem_sdiff.mp hx').1
              rcases hu with rfl | rfl
              · simpa using closed1Mod3_child_lb hS hU (by simp) hUsed' hExcl' (by decide) hchk7
              · simpa using closed1Mod3_child_lb hS hU (by simp) hUsed' hExcl' (by decide) hchk61)
          refine lt_of_le_of_lt h ?_
          have h1: ∏ u ∈ ({7,31,61}: Finset ℕ), (((u:ℚ)+1)/(u:ℚ)) =
              (8/7)*(32/31)*(62/61) := by
            rw [prod_insert (by decide), prod_insert (by decide), prod_singleton]; norm_num
          have h2: ∏ u ∈ ([7,61]: List ℕ).toFinset, B (if u = 7 then 223 else 487) =
              B 223 * B 487 := by
            simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
            rw [prod_insert (by decide), prod_singleton]; norm_num
          rw [h1, h2]
          simp only [prod_singleton]
          unfold B; norm_num
        · have hU: ({7,31}: Finset ℕ) ⊆ S := by
            intro x hx; simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hchk7: checkNoChild 7 ([7,31]: List ℕ).prod 223 [13,61] = true := by decide +kernel
          have hchk31: checkNoChild 31 ([7,31]: List ℕ).prod 433 [13,61] = true := by decide +kernel
          have h := closed1Mod3_split hS hU [7,31] (fun u => if u = 7 then 223 else 433)
            (by simp)
            (fun u hu => Or.inr (by simp at hu ⊢; exact hu))
            (by decide: ∀ m ∈ ({127}: Finset ℕ), 2 ≤ m)
            (fun r hr h3 => by
              rcases h3 with rfl | rfl | rfl
              · exact ((mem_sdiff.mp hr).2 (by simp)).elim
              · exact ((mem_sdiff.mp hr).2 (by simp)).elim
              · decide)
            (fun u hu => by simp at hu; rcases hu with rfl | rfl <;> decide)
            (fun u hu => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
              have hUsed': ∀ x ∈ ({7,31}: Finset ℕ), (∃ v ∈ ({7,31}: Finset ℕ), x ∣ v+1) ∨ x ∈ [7,31] :=
                fun x hx => Or.inr (by simp at hx ⊢; exact hx)
              have hExcl': ∀ x ∈ ([13,61]: List ℕ), x ∉ S \ {7,31} := fun x hx hx' => by
                simp at hx; rcases hx with rfl | rfl
                · exact h13 (mem_sdiff.mp hx').1
                · exact h61 (mem_sdiff.mp hx').1
              rcases hu with rfl | rfl
              · simpa using closed1Mod3_child_lb hS hU (by simp) hUsed' hExcl' (by decide) hchk7
              · simpa using closed1Mod3_child_lb hS hU (by simp) hUsed' hExcl' (by decide) hchk31)
          refine lt_of_le_of_lt h ?_
          have h1: ∏ u ∈ ({7,31}: Finset ℕ), (((u:ℚ)+1)/(u:ℚ)) = (8/7)*(32/31) := by
            rw [prod_insert (by decide), prod_singleton]; norm_num
          have h2: ∏ u ∈ ([7,31]: List ℕ).toFinset, B (if u = 7 then 223 else 433) =
              B 223 * B 433 := by
            simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
            rw [prod_insert (by decide), prod_singleton]; norm_num
          rw [h1, h2]
          simp only [prod_singleton]
          unfold B; norm_num
      · have hU: ({7}: Finset ℕ) ⊆ S := singleton_subset_iff.mpr h7
        have hchk7: checkNoChild 7 ([7]: List ℕ).prod 223 [13] = true := by decide +kernel
        have h := closed1Mod3_split hS hU [7] (fun _ => 223)
          (by simp) (fun u hu => Or.inr (by simpa using hu))
          (by decide: ∀ m ∈ ({127}: Finset ℕ), 2 ≤ m)
          (fun r hr h3 => by
            rcases h3 with rfl | rfl | rfl
            · exact ((mem_sdiff.mp hr).2 (by simp)).elim
            · exact (h31 (mem_sdiff.mp hr).1).elim
            · decide)
          (by simp)
          (fun u hu => by
            simp only [List.mem_singleton] at hu; subst hu
            exact closed1Mod3_child_lb hS hU (by simp) (fun x hx => Or.inr (by simpa using hx))
              (fun x hx hx' => by simp at hx; subst hx; exact h13 (mem_sdiff.mp hx').1)
              (by decide) hchk7)
        refine lt_of_le_of_lt h ?_
        simp only [prod_singleton, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
        unfold B; norm_num
  · have h := closed1Mod3_split hS (U := ∅) (Msmall := {31,127}) (Finset.empty_subset S) [] (fun _ => 2)
      (by simp) (by simp) (by decide)
      (fun r hr h3 => by
        rcases h3 with rfl | rfl | rfl
        · exact (h7 (mem_sdiff.mp hr).1).elim
        · decide
        · decide)
      (by simp) (by simp)
    refine lt_of_le_of_lt h ?_
    have h2: ∏ m ∈ ({31,127}: Finset ℕ), B m = (32/30)*(128/126) := by
      rw [prod_insert (by decide), prod_singleton]; unfold B; norm_num
    rw [h2]
    simp only [prod_empty, List.toFinset_nil, one_mul]
    norm_num
private lemma prod_P_ge_at_1269 {n z:ℕ} (hD: H1Data n z) :
    2*(1268/1269:ℚ)*((1269^2:ℚ)/(1269^2+1)) ≤
      ∏ p ∈ hD.P, (((p:ℚ)+1)/(p:ℚ)) := by
  rw [hD.prod_eq]
  have h56: z ≤ 2 ^ hD.a+1 := theorem_5_6 hD
  have h2a_ge: (1268:ℚ) ≤ ((2 ^ hD.a:ℕ):ℚ) := by
    have: 1268 ≤ 2 ^ hD.a := by have := hD.hz_ge; omega
    exact_mod_cast this
  have h1: (1268/1269:ℚ) ≤ ((2 ^ hD.a:ℕ):ℚ)/((2 ^ hD.a+1:ℕ):ℚ) := by
    rw [Nat.cast_add, Nat.cast_one, div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hze_ge: (1269^2:ℚ) ≤ ((z ^ hD.e:ℕ):ℚ) := by
    have h1': 1269^2 ≤ z^2 := Nat.pow_le_pow_left hD.hz_ge 2
    have h2': z^2 ≤ z ^ hD.e := Nat.pow_le_pow_right hD.hz_prime.pos hD.he_ge2
    have h3': 1269^2 ≤ z ^ hD.e := h1'.trans h2'
    exact_mod_cast h3'
  have h2: ((1269^2:ℚ)/(1269^2+1)) ≤ ((z ^ hD.e:ℕ):ℚ)/((z ^ hD.e+1:ℕ):ℚ) := by
    rw [Nat.cast_add, Nat.cast_one, div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hpos1: (0:ℚ) ≤ 2*(1268/1269:ℚ) := by norm_num
  have hpos2: (0:ℚ) ≤ ((z ^ hD.e:ℕ):ℚ)/((z ^ hD.e+1:ℕ):ℚ) := by positivity
  exact (mul_le_mul_of_nonneg_left h2 hpos1).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hpos2)
private lemma rho_R_general_num {n z:ℕ} (hD: H1Data n z) :
    ∏ p ∈ RSet hD, (((p:ℚ)+1)/(p:ℚ)) ≤ (1271/1267:ℚ)*(1271/1269:ℚ) := by
  refine (rho_R_general_le hD).trans ?_
  have hzq: (1269:ℚ) ≤ (z:ℚ) := by exact_mod_cast hD.hz_ge
  have h1: ((z:ℚ)+2)/((z:ℚ) - 2) ≤ (1271/1267:ℚ) := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have h2: ((z:ℚ)+2)/(z:ℚ) ≤ (1271/1269:ℚ) := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  exact mul_le_mul h1 h2 (div_nonneg (by linarith) (by linarith)) (by norm_num)
private lemma Q_erase3_closed1Mod3 {n z:ℕ} (hD: H1Data n z)
    (hno2: ∀ p ∈ QSet hD, p % 3 ≠ 2) :
    Closed1Mod3 ((QSet hD).erase 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    have hpQ := mem_of_mem_erase hp
    have hp3 := Finset.ne_of_mem_erase hp
    obtain ⟨hpp, _, _⟩ := hD.prime p (sdiff_subset hpQ)
    have hne0: p % 3 ≠ 0 := fun h0 => by
      rcases hpp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | h3 <;> omega
    have hne2 := hno2 p hpQ
    exact ⟨hpp, by omega⟩
  · intro p hp q hq hq2 hqd
    have hpQ := mem_of_mem_erase hp
    have hqQ := QSet_closed_elem hD p hpQ q hq hq2 hqd
    refine mem_erase.mpr ⟨?_, hqQ⟩
    intro hq3; subst hq3
    have hne2 := hno2 p hpQ
    omega
  · intro p hp q hq hq2 hq2d
    have hpQ := mem_of_mem_erase hp
    have hqQ := QSet_closed_elem hD p hpQ q hq hq2 ((dvd_pow_self q (by decide: 2 ≠ 0)).trans hq2d)
    exact hD.sqfree p (sdiff_subset hpQ) q hq hq2 (hD.prime q (sdiff_subset hqQ)).2.2 hq2d
  · intro q hq hq2 p₁ hp₁ p₂ hp₂ hd1 hd2
    have hqQ := QSet_closed_elem hD p₁ (mem_of_mem_erase hp₁) q hq hq2 hd1
    exact hD.uniq q hq hq2 (hD.prime q (sdiff_subset hqQ)).2.2
      p₁ (sdiff_subset (mem_of_mem_erase hp₁))
      p₂ (sdiff_subset (mem_of_mem_erase hp₂)) hd1 hd2
private lemma exists_mod3_eq2_in_Q {n z:ℕ} (hD: H1Data n z) :
    ∃ q₂ ∈ QSet hD, q₂ % 3 = 2 := by
  by_contra hno
  push Not at hno
  have hC := Q_erase3_closed1Mod3 hD hno
  have hbase := closed1Mod3_le_base hC
  have hQ_le: ∏ p ∈ QSet hD, (((p:ℚ)+1)/(p:ℚ)) ≤
      (4/3:ℚ) * ∏ p ∈ (QSet hD).erase 3, (((p:ℚ)+1)/(p:ℚ)) := by
    by_cases h3: 3 ∈ QSet hD
    · rw [← mul_prod_erase (QSet hD) (fun p => ((p:ℚ)+1)/(p:ℚ)) h3]
      have: (((3:ℕ):ℚ)+1)/(3:ℕ) = 4/3 := by norm_num
      rw [this]
    · rw [erase_eq_of_notMem h3]
      have hnn: 0 ≤ ∏ p ∈ QSet hD, (((p:ℚ)+1)/(p:ℚ)) :=
        prod_nonneg fun p hp => by
          have: (2:ℚ) ≤ p := by exact_mod_cast (hD.prime p (sdiff_subset hp)).1.two_le
          positivity
      linarith
  have hR_le := rho_R_general_num hD
  have hP_ge := prod_P_ge_at_1269 hD
  have hR_nn: 0 ≤ ∏ p ∈ RSet hD, (((p:ℚ)+1)/(p:ℚ)) :=
    prod_nonneg fun p hp => by
      have: (2:ℚ) ≤ p := by exact_mod_cast (hD.prime p (RSet_sub hD hp)).1.two_le
      positivity
  have hQ_ub: ∏ p ∈ QSet hD, (((p:ℚ)+1)/(p:ℚ)) ≤
      (4/3)*((4/3)*(16/15)*(64/63)*(8192/8188)) :=
    hQ_le.trans (mul_le_mul_of_nonneg_left hbase (by norm_num))
  have hP_ub: ∏ p ∈ hD.P, (((p:ℚ)+1)/(p:ℚ)) ≤
      ((4/3)*((4/3)*(16/15)*(64/63)*(8192/8188)))*((1271/1267)*(1271/1269)) := by
    rw [prod_P_eq_Q_mul_R hD]
    exact mul_le_mul hQ_ub hR_le hR_nn (by norm_num)
  linarith
private lemma leaf_mod3_Q_sub {n z q₀:ℕ} (hD: H1Data n z)
    (hq₀P: q₀ ∈ hD.P) (hq₀_mod: q₀ % 3 = 2) (hq₀_leaf: q₀ ∣ 2 ^ hD.a+1) :
    Closed1Mod3 (((QSet hD).erase 3).erase q₀) := by
  have hq₀_ndvd: ∀ p ∈ hD.P, ¬ q₀ ∣ p+1 := by
    intro p hp hd
    obtain ⟨hq0p, hq02, hq0z⟩ := hD.prime q₀ hq₀P
    refine hD.not_sq_rhs q₀ hq0p hq02 hq0z ?_
    have h1: q₀^2 ∣ (2 ^ hD.a+1)*(p+1) := by rw [sq]; exact mul_dvd_mul hq₀_leaf hd
    have h2: (2 ^ hD.a+1)*(p+1) ∣ (2 ^ hD.a+1)*(z ^ hD.e+1) * ∏ x ∈ hD.P, (x+1) := by
      have hpd: p+1 ∣ ∏ x ∈ hD.P, (x+1) := dvd_prod_of_mem (fun x => x+1) hp
      calc (2 ^ hD.a+1)*(p+1) ∣ (2 ^ hD.a+1) * ∏ x ∈ hD.P, (x+1) := mul_dvd_mul_left _ hpd
        _ ∣ (z ^ hD.e+1)*((2 ^ hD.a+1) * ∏ x ∈ hD.P, (x+1)) := dvd_mul_left _ _
        _ = (2 ^ hD.a+1)*(z ^ hD.e+1) * ∏ x ∈ hD.P, (x+1) := by ring
    exact h1.trans h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    have hp_neq0 := Finset.ne_of_mem_erase hp
    have hp1 := mem_of_mem_erase hp
    have hp_ne3 := Finset.ne_of_mem_erase hp1
    have hpQ := mem_of_mem_erase hp1
    have hpP: p ∈ hD.P := sdiff_subset hpQ
    obtain ⟨hpp, _, _⟩ := hD.prime p hpP
    have hne0: p % 3 ≠ 0 := fun h0 => by
      rcases hpp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | h3 <;> omega
    have hne2: p % 3 ≠ 2 := fun h2 => hp_neq0 (hD.mod3 p hpP q₀ hq₀P h2 hq₀_mod)
    exact ⟨hpp, by omega⟩
  · intro p hp q hq hq2 hqd
    have hp_neq0 := Finset.ne_of_mem_erase hp
    have hpQ := mem_of_mem_erase (mem_of_mem_erase hp)
    have hpP: p ∈ hD.P := sdiff_subset hpQ
    have hqQ := QSet_closed_elem hD p hpQ q hq hq2 hqd
    have hq_neq0: q ≠ q₀ := fun heq => hq₀_ndvd p hpP (heq ▸ hqd)
    have hq_ne3: q ≠ 3 := fun heq => by
      subst heq
      exact hp_neq0 (hD.mod3 p hpP q₀ hq₀P (by omega) hq₀_mod)
    exact mem_erase.mpr ⟨hq_neq0, mem_erase.mpr ⟨hq_ne3, hqQ⟩⟩
  · intro p hp q hq hq2 hq2d
    have hpQ := mem_of_mem_erase (mem_of_mem_erase hp)
    have hqQ := QSet_closed_elem hD p hpQ q hq hq2 ((dvd_pow_self q (by decide: 2 ≠ 0)).trans hq2d)
    exact hD.sqfree p (sdiff_subset hpQ) q hq hq2 (hD.prime q (sdiff_subset hqQ)).2.2 hq2d
  · intro q hq hq2 p₁ hp₁ p₂ hp₂ hd1 hd2
    have hp₁Q := mem_of_mem_erase (mem_of_mem_erase hp₁)
    have hp₂Q := mem_of_mem_erase (mem_of_mem_erase hp₂)
    have hqQ := QSet_closed_elem hD p₁ hp₁Q q hq hq2 hd1
    exact hD.uniq q hq hq2 (hD.prime q (sdiff_subset hqQ)).2.2
      p₁ (sdiff_subset hp₁Q) p₂ (sdiff_subset hp₂Q) hd1 hd2
private lemma Q_le_split_3_q0 {n z q₀:ℕ} (hD: H1Data n z) (hq₀_ge2: 2 ≤ q₀) :
    ∏ p ∈ QSet hD, (((p:ℚ)+1)/(p:ℚ)) ≤
      (4/3:ℚ)*(((q₀:ℚ)+1)/(q₀:ℚ)) *
        ∏ p ∈ ((QSet hD).erase 3).erase q₀, (((p:ℚ)+1)/(p:ℚ)) := by
  have h1: ∏ p ∈ QSet hD, (((p:ℚ)+1)/(p:ℚ)) ≤
      (4/3:ℚ) * ∏ p ∈ (QSet hD).erase 3, (((p:ℚ)+1)/(p:ℚ)) := by
    by_cases h3: 3 ∈ QSet hD
    · rw [← mul_prod_erase (QSet hD) (fun p => ((p:ℚ)+1)/(p:ℚ)) h3]
      have: (((3:ℕ):ℚ)+1)/(3:ℕ) = 4/3 := by norm_num
      rw [this]
    · rw [erase_eq_of_notMem h3]
      have hnn: 0 ≤ ∏ p ∈ QSet hD, (((p:ℚ)+1)/(p:ℚ)) :=
        prod_nonneg fun p hp => by
          have: (2:ℚ) ≤ p := by exact_mod_cast (hD.prime p (sdiff_subset hp)).1.two_le
          positivity
      linarith
  have h2: ∏ p ∈ (QSet hD).erase 3, (((p:ℚ)+1)/(p:ℚ)) ≤
      (((q₀:ℚ)+1)/(q₀:ℚ)) * ∏ p ∈ ((QSet hD).erase 3).erase q₀, (((p:ℚ)+1)/(p:ℚ)) := by
    by_cases hq: q₀ ∈ (QSet hD).erase 3
    · rw [← mul_prod_erase ((QSet hD).erase 3) (fun p => ((p:ℚ)+1)/(p:ℚ)) hq]
    · rw [erase_eq_of_notMem hq]
      have hge1: (1:ℚ) ≤ ((q₀:ℚ)+1)/(q₀:ℚ) := by
        have: (2:ℚ) ≤ q₀ := by exact_mod_cast hq₀_ge2
        rw [one_le_div (by linarith)]; linarith
      have hnn: 0 ≤ ∏ p ∈ (QSet hD).erase 3, (((p:ℚ)+1)/(p:ℚ)) :=
        prod_nonneg fun p hp => by
          have: (2:ℚ) ≤ p := by exact_mod_cast (hD.prime p (sdiff_subset (mem_of_mem_erase hp))).1.two_le
          positivity
      exact le_mul_of_one_le_left hnn hge1
  rw [mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
private lemma t_ne_zero {n z:ℕ} (hD: H1Data n z): hD.t ≠ 0 := by
  intro ht0
  have h3d: 3 ∣ 2 ^ hD.a+1 := by
    have := fermat_dvd_pow_add_one hD.ha_tm hD.hm_odd
    rw [ht0] at this; exact this
  obtain ⟨q₂, hq₂Q, hq₂_mod⟩ := exists_mod3_eq2_in_Q hD
  refine hD.not_sq_rhs 3 (by norm_num) (by decide) (by have := hD.hz_ge; omega) ?_
  have h1: 3^2 ∣ (2 ^ hD.a+1)*(q₂+1) := by rw [sq]; exact mul_dvd_mul h3d (by omega)
  have hq₂P: q₂ ∈ hD.P := sdiff_subset hq₂Q
  have h2: (2 ^ hD.a+1)*(q₂+1) ∣ (2 ^ hD.a+1)*(z ^ hD.e+1) * ∏ p ∈ hD.P, (p+1) := by
    have hpd: q₂+1 ∣ ∏ p ∈ hD.P, (p+1) := dvd_prod_of_mem (fun x => x+1) hq₂P
    calc (2 ^ hD.a+1)*(q₂+1) ∣ (2 ^ hD.a+1) * ∏ p ∈ hD.P, (p+1) := mul_dvd_mul_left _ hpd
      _ ∣ (z ^ hD.e+1)*((2 ^ hD.a+1) * ∏ p ∈ hD.P, (p+1)) := dvd_mul_left _ _
      _ = (2 ^ hD.a+1)*(z ^ hD.e+1) * ∏ p ∈ hD.P, (p+1) := by ring
  exact h1.trans h2
private lemma t_ne_one {n z:ℕ} (hD: H1Data n z): hD.t ≠ 1 := by
  intro ht1
  have h5d: 5 ∣ 2 ^ hD.a+1 := by
    have := fermat_dvd_pow_add_one hD.ha_tm hD.hm_odd
    rw [ht1] at this; exact this
  have h5P: 5 ∈ hD.P :=
    hD.dvd_rhs_mem 5 (by norm_num) (by decide) (by have := hD.hz_ge; omega)
      (h5d.trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
  have h5NotR: 5 ∉ RSet hD := fun h5R => by
    have := RSet_ge hD 5 h5R; have := hD.hz_ge; omega
  have h5Q: 5 ∈ QSet hD := mem_sdiff.mpr ⟨h5P, h5NotR⟩
  have h3Q: 3 ∈ QSet hD := QSet_closed_elem hD 5 h5Q 3 (by norm_num) (by decide) (by decide)
  have hC := leaf_mod3_Q_sub hD h5P (by decide) h5d
  have hQ1_eq: ((QSet hD).erase 3).erase 5 = QSet hD \ {3,5} := by
    ext x; simp only [mem_erase, mem_sdiff, mem_insert, mem_singleton, not_or]; tauto
  have hQ_split: ∏ p ∈ QSet hD, (((p:ℚ)+1)/(p:ℚ)) =
      (8/5:ℚ) * ∏ p ∈ ((QSet hD).erase 3).erase 5, (((p:ℚ)+1)/(p:ℚ)) := by
    rw [← mul_prod_erase (QSet hD) (fun p => ((p:ℚ)+1)/(p:ℚ)) h3Q,
      ← mul_prod_erase ((QSet hD).erase 3) (fun p => ((p:ℚ)+1)/(p:ℚ))
        (mem_erase.mpr ⟨by decide, h5Q⟩)]
    have h85: ((((3:ℕ):ℚ)+1)/(3:ℕ))*((((5:ℕ):ℚ)+1)/(5:ℕ)) = 8/5 := by norm_num
    rw [← mul_assoc, h85]
  have hQ_lt2: ∏ p ∈ QSet hD, (((p:ℚ)+1)/(p:ℚ)) < 2 := by
    have := rho_Q_lt_two hD
    rwa [rho_eq_prod (S := QSet hD) (fun p hp => (hD.prime p (sdiff_subset hp)).1.two_le)] at this
  have hQ1_lt54: ∏ p ∈ ((QSet hD).erase 3).erase 5, (((p:ℚ)+1)/(p:ℚ)) < 5/4 := by linarith
  have hQ1_gap := closed1Mod3_gap_t1 hC hQ1_lt54
  have hno3: ∀ r ∈ RSet hD, ¬ 3 ∣ r+1 := fun r hr h3d => by
    have heq := hD.uniq 3 (by norm_num) (by decide) (by have := hD.hz_ge; omega)
      r (RSet_sub hD hr) 5 h5P h3d (by decide)
    exact h5NotR (heq ▸ hr)
  have hno5: ∀ r ∈ RSet hD, ¬ 5 ∣ r+1 := fun r hr h5r => by
    refine hD.not_sq_rhs 5 (by norm_num) (by decide) (by have := hD.hz_ge; omega) ?_
    have h1: 5^2 ∣ (2 ^ hD.a+1)*(r+1) := by rw [sq]; exact mul_dvd_mul h5d h5r
    have hpd: r+1 ∣ ∏ x ∈ hD.P, (x+1) := dvd_prod_of_mem (fun x => x+1) (RSet_sub hD hr)
    have h2: (2 ^ hD.a+1)*(r+1) ∣ (2 ^ hD.a+1)*(z ^ hD.e+1) * ∏ x ∈ hD.P, (x+1) := by
      calc (2 ^ hD.a+1)*(r+1) ∣ (2 ^ hD.a+1) * ∏ x ∈ hD.P, (x+1) := mul_dvd_mul_left _ hpd
        _ ∣ (z ^ hD.e+1)*((2 ^ hD.a+1) * ∏ x ∈ hD.P, (x+1)) := dvd_mul_left _ _
        _ = (2 ^ hD.a+1)*(z ^ hD.e+1) * ∏ x ∈ hD.P, (x+1) := by ring
    exact h1.trans h2
  have hR_le := rho_R_t1_le hD hno3 hno5 (hQ1_eq ▸ hQ1_lt54)
  have hzq: (1269:ℚ) ≤ (z:ℚ) := by exact_mod_cast hD.hz_ge
  have hzsq: (1269^2:ℚ) ≤ ((z^2:ℕ):ℚ) := by
    have: 1269^2 ≤ z^2 := Nat.pow_le_pow_left hD.hz_ge 2
    exact_mod_cast this
  have hr1: (3*(z:ℚ))/(3*(z:ℚ) - 4) ≤ (3*1269)/(3*1269 - 4) := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have hr2: (((z^2:ℕ):ℚ)+2)/(((z^2:ℕ):ℚ) - 2) ≤ (1269^2+2)/(1269^2 - 2) := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have hr3: (24*(z:ℚ)+7)/(24*(z:ℚ)) ≤ (24*1269+7)/(24*1269) := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have hR_num: ∏ p ∈ RSet hD, (((p:ℚ)+1)/(p:ℚ)) ≤
      ((3*1269)/(3*1269 - 4))*((1269^2+2)/(1269^2 - 2))*((24*1269+7)/(24*1269)) := by
    refine hR_le.trans ?_
    have ha: 0 ≤ (((z^2:ℕ):ℚ)+2)/(((z^2:ℕ):ℚ) - 2) := div_nonneg (by linarith) (by linarith)
    have hb: 0 ≤ (24*(z:ℚ)+7)/(24*(z:ℚ)) := div_nonneg (by linarith) (by linarith)
    exact mul_le_mul (mul_le_mul hr1 hr2 ha (by norm_num)) hr3 hb (by norm_num)
  have hR_nn: 0 ≤ ∏ p ∈ RSet hD, (((p:ℚ)+1)/(p:ℚ)) :=
    prod_nonneg fun p hp => by
      have: (2:ℚ) ≤ p := by exact_mod_cast (hD.prime p (RSet_sub hD hp)).1.two_le
      positivity
  have hP_ub: ∏ p ∈ hD.P, (((p:ℚ)+1)/(p:ℚ)) ≤
      ((8/5)*(1247/1000)) *
      (((3*1269)/(3*1269 - 4))*((1269^2+2)/(1269^2 - 2))*((24*1269+7)/(24*1269))) := by
    rw [prod_P_eq_Q_mul_R hD]
    exact mul_le_mul (by linarith) hR_num hR_nn (by norm_num)
  have hP_ge := prod_P_ge_at_1269 hD
  linarith
private lemma t_ne_two {n z:ℕ} (hD: H1Data n z): hD.t ≠ 2 := by
  intro ht2
  have h17d: 17 ∣ 2 ^ hD.a+1 := by
    have := fermat_dvd_pow_add_one hD.ha_tm hD.hm_odd
    rw [ht2] at this; exact this
  have h17P: 17 ∈ hD.P :=
    hD.dvd_rhs_mem 17 (by norm_num) (by decide) (by have := hD.hz_ge; omega)
      (h17d.trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
  have hC := leaf_mod3_Q_sub hD h17P (by decide) h17d
  have h14 := closed1Mod3_le_14 hC
  have hQ_le := Q_le_split_3_q0 hD (q₀ := 17) (by decide)
  have hR_le := rho_R_general_num hD
  have hR_nn: 0 ≤ ∏ p ∈ RSet hD, (((p:ℚ)+1)/(p:ℚ)) :=
    prod_nonneg fun p hp => by
      have: (2:ℚ) ≤ p := by exact_mod_cast (hD.prime p (RSet_sub hD hp)).1.two_le
      positivity
  have hQ_ub: ∏ p ∈ QSet hD, (((p:ℚ)+1)/(p:ℚ)) ≤ (4/3)*(18/17)*(14/10) := by
    have: (((17:ℕ):ℚ)+1)/(17:ℕ) = 18/17 := by norm_num
    rw [this] at hQ_le
    nlinarith
  have hP_ub: ∏ p ∈ hD.P, (((p:ℚ)+1)/(p:ℚ)) ≤
      ((4/3)*(18/17)*(14/10))*((1271/1267)*(1271/1269)) := by
    rw [prod_P_eq_Q_mul_R hD]
    exact mul_le_mul hQ_ub hR_le hR_nn (by norm_num)
  have hP_ge := prod_P_ge_at_1269 hD
  linarith
private lemma fermat_mod3_eq2_eq_z {n z q₀:ℕ} (hD: H1Data n z) (ht3: 3 ≤ hD.t)
    (hq₀p: q₀.Prime) (hq₀_dvd: q₀ ∣ fermat hD.t) (hq₀_mod: q₀ % 3 = 2) :
    q₀ = z := by
  by_contra hne
  have hq₀2: q₀ ≠ 2 := by
    intro h2; subst h2; have := fermat_odd hD.t; omega
  have hq₀_dvd_A: q₀ ∣ 2 ^ hD.a+1 := hq₀_dvd.trans (fermat_dvd_pow_add_one hD.ha_tm hD.hm_odd)
  have hq₀P: q₀ ∈ hD.P :=
    hD.dvd_rhs_mem q₀ hq₀p hq₀2 hne (hq₀_dvd_A.trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
  have hEL: 2^(hD.t+2) ∣ q₀ - 1 := euler_lucas (by omega) hq₀p hq₀_dvd
  have h32: 32 ∣ q₀ - 1 := (Nat.pow_dvd_pow 2 (by omega: 5 ≤ hD.t+2)).trans hEL
  have hq₀_ge33: 33 ≤ q₀ := by
    have := Nat.le_of_dvd (by have := hq₀p.two_le; omega) h32
    omega
  have hC := leaf_mod3_Q_sub hD hq₀P hq₀_mod hq₀_dvd_A
  have hbase := closed1Mod3_le_base hC
  have hQ_le := Q_le_split_3_q0 hD (q₀ := q₀) hq₀p.two_le
  have hfrac: ((q₀:ℚ)+1)/(q₀:ℚ) ≤ 34/33 := by
    have: (33:ℚ) ≤ (q₀:ℚ) := by exact_mod_cast hq₀_ge33
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hQ_ub: ∏ p ∈ QSet hD, (((p:ℚ)+1)/(p:ℚ)) ≤
      (4/3)*(34/33)*((4/3)*(16/15)*(64/63)*(8192/8188)) := by
    have hnn: 0 ≤ ∏ p ∈ ((QSet hD).erase 3).erase q₀, (((p:ℚ)+1)/(p:ℚ)) :=
      prod_nonneg fun p hp => by
        have: (2:ℚ) ≤ p := by exact_mod_cast (hC.prime p hp).1.two_le
        positivity
    refine hQ_le.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hfrac (by norm_num)) hbase hnn (by norm_num)
  have hR_le := rho_R_general_num hD
  have hR_nn: 0 ≤ ∏ p ∈ RSet hD, (((p:ℚ)+1)/(p:ℚ)) :=
    prod_nonneg fun p hp => by
      have: (2:ℚ) ≤ p := by exact_mod_cast (hD.prime p (RSet_sub hD hp)).1.two_le
      positivity
  have hP_ub: ∏ p ∈ hD.P, (((p:ℚ)+1)/(p:ℚ)) ≤
      ((4/3)*(34/33)*((4/3)*(16/15)*(64/63)*(8192/8188))) *
      ((1271/1267)*(1271/1269)) := by
    rw [prod_P_eq_Q_mul_R hD]
    exact mul_le_mul hQ_ub hR_le hR_nn (by norm_num)
  have hP_ge := prod_P_ge_at_1269 hD
  linarith
private lemma z_dvd_fermat_and_mod3 {n z:ℕ} (hD: H1Data n z) (ht3: 3 ≤ hD.t) :
    z ∣ fermat hD.t ∧ z % 3 = 2 := by
  obtain ⟨q₀, hq₀p, hq₀d, hq₀3⟩ := exists_prime_dvd_mod3_eq2 (fermat_odd hD.t) (fermat_mod_three (by omega))
  have heq := fermat_mod3_eq2_eq_z hD ht3 hq₀p hq₀d hq₀3
  subst heq
  exact ⟨hq₀d, hq₀3⟩
private lemma z_lt_bound_of_t6 {n z:ℕ} (hD: H1Data n z) (ht6: 6 ≤ hD.t) :
    z < 39100000000 := by
  obtain ⟨_, hz3⟩ := z_dvd_fermat_and_mod3 hD (by omega)
  obtain ⟨q₂, hq₂Q, hq₂_mod⟩ := exists_mod3_eq2_in_Q hD
  have h3Q: 3 ∈ QSet hD := QSet_closed_elem hD q₂ hq₂Q 3 (by norm_num) (by decide) (by omega)
  exact z_lt_bound hD ht6 hz3 h3Q q₂ hq₂Q hq₂_mod
private lemma kill_by_large_prime {n z:ℕ} (hD: H1Data n z) (ht6: 6 ≤ hD.t)
    (p:ℕ) (hp: p.Prime) (hmod: p % 3 = 2)
    (hgt: 39100000000 ≤ p)
    (hdvd: sqPow (hD.t - 6) (18446744073709551616 % p) p = p - 1): False := by
  have hd: p ∣ fermat hD.t := (fermat_dvd_iff_sqPow ht6 hp.two_le).mpr hdvd
  have heq := fermat_mod3_eq2_eq_z hD (by omega) hp hd hmod
  have hlt := z_lt_bound_of_t6 hD ht6
  omega
private lemma kill_by_coprime_mod3 {n z M₁ M₂:ℕ} (hD: H1Data n z) (ht6: 6 ≤ hD.t)
    (hM1_ge2: 2 ≤ M₁) (hM2_ge2: 2 ≤ M₂)
    (hM1_odd: M₁ % 2 = 1) (hM2_odd: M₂ % 2 = 1)
    (hM1_3: M₁ % 3 = 2) (hM2_3: M₂ % 3 = 2)
    (hcop: Nat.Coprime M₁ M₂)
    (hd1: sqPow (hD.t - 6) (18446744073709551616 % M₁) M₁ = M₁ - 1)
    (hd2: sqPow (hD.t - 6) (18446744073709551616 % M₂) M₂ = M₂ - 1): False := by
  obtain ⟨q₁, hq1p, hq1d, hq13⟩ := exists_prime_dvd_mod3_eq2 hM1_odd hM1_3
  obtain ⟨q₂, hq2p, hq2d, hq23⟩ := exists_prime_dvd_mod3_eq2 hM2_odd hM2_3
  have hF1: M₁ ∣ fermat hD.t := (fermat_dvd_iff_sqPow ht6 hM1_ge2).mpr hd1
  have hF2: M₂ ∣ fermat hD.t := (fermat_dvd_iff_sqPow ht6 hM2_ge2).mpr hd2
  have heq1 := fermat_mod3_eq2_eq_z hD (by omega) hq1p (hq1d.trans hF1) hq13
  have heq2 := fermat_mod3_eq2_eq_z hD (by omega) hq2p (hq2d.trans hF2) hq23
  have hzd: z ∣ Nat.gcd M₁ M₂ := Nat.dvd_gcd (heq1 ▸ hq1d) (heq2 ▸ hq2d)
  rw [hcop.gcd_eq_one] at hzd
  exact hD.hz_prime.not_dvd_one hzd
private lemma kill_by_arith {n z:ℕ} (hD: H1Data n z) (ht6: 6 ≤ hD.t)
    (lo step cnt ex:ℕ)
    (hlo_ge8: 8 ≤ lo)
    (hstep_eq: step = 3*2^(hD.t+2))
    (hlo_form: 2^(hD.t+2) ∣ lo - 1 ∧ lo % 3 = 2 ∧ lo < step+1)
    (hcov: 39100000000 ≤ lo + cnt * step)
    (hchk: checkArith (hD.t - 6) step ex cnt lo = true) :
    z = ex := by
  obtain ⟨hzF, hz3⟩ := z_dvd_fermat_and_mod3 hD (by omega)
  have hlt := z_lt_bound_of_t6 hD ht6
  have hEL: 2^(hD.t+2) ∣ z - 1 := euler_lucas (by omega) hD.hz_prime hzF
  obtain ⟨k, hk⟩ := hEL
  obtain ⟨k0, hk0⟩ := hlo_form.1
  have hz_eq: z = 2^(hD.t+2) * k+1 := by have := hD.hz_ge; omega
  have hlo_eq: lo = 2^(hD.t+2) * k0+1 := by omega
  have hmod_step: z % step = lo % step := by
    have h2mod: (2^(hD.t+2)) % 3 = 1 ∨ (2^(hD.t+2)) % 3 = 2 := by
      have hnd: ¬ 3 ∣ 2^(hD.t+2) := fun hd => by
        have := (Nat.prime_three.dvd_of_dvd_pow hd)
        omega
      omega
    have hk_mod: k % 3 = k0 % 3 := by
      have h1: (2^(hD.t+2) * k+1) % 3 = 2 := by rw [← hz_eq]; exact hz3
      have h2: (2^(hD.t+2) * k0+1) % 3 = 2 := by rw [← hlo_eq]; exact hlo_form.2.1
      rw [Nat.add_mod, Nat.mul_mod] at h1 h2
      rcases h2mod with hm | hm <;> rw [hm] at h1 h2 <;> omega
    have h1: k = 3*(k/3) + k % 3 := (Nat.div_add_mod k 3).symm
    have h2: k0 = 3*(k0/3) + k0 % 3 := (Nat.div_add_mod k0 3).symm
    have hz_rew: z = (2^(hD.t+2)*(k % 3)+1) + step*(k/3) := by
      conv_lhs => rw [hz_eq, h1]
      rw [hstep_eq]; ring
    have hlo_rew: lo = (2^(hD.t+2)*(k0 % 3)+1) + step*(k0/3) := by
      conv_lhs => rw [hlo_eq, h2]
      rw [hstep_eq]; ring
    rw [hz_rew, hlo_rew, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, hk_mod]
  have hlo_lt_step: lo < step := by
    by_contra hge
    have hlo_eq_step: lo = step := by omega
    have: lo % 3 = 0 := by rw [hlo_eq_step, hstep_eq]; omega
    omega
  have hz_ge_lo: lo ≤ z := by
    have: lo % step = lo := Nat.mod_eq_of_lt hlo_lt_step
    have hle := Nat.mod_le z step
    omega
  have hstep_pos: 0 < step := by rw [hstep_eq]; positivity
  have hdiv: step ∣ z - lo := by
    apply Nat.dvd_of_mod_eq_zero
    have: z % step = lo := by rw [hmod_step, Nat.mod_eq_of_lt hlo_lt_step]
    have hz1 := (Nat.div_add_mod z step).symm
    rw [this] at hz1
    have hsub: z - lo = step*(z / step) := by omega
    rw [hsub, Nat.mul_mod_right]
  obtain ⟨j, hj_eq⟩ := hdiv
  have hz_j: z = lo + j * step := by rw [mul_comm j step]; omega
  have hj_lt: j < cnt := by
    by_contra hge
    have h1: cnt * step ≤ j * step := Nat.mul_le_mul_right step (by omega)
    have h2: lo + cnt * step ≤ lo + j * step := Nat.add_le_add_left h1 lo
    rw [← hz_j] at h2
    omega
  have hres := checkArith_sound (hD.t - 6) step ex cnt lo hchk j hj_lt
  dsimp only at hres
  rw [← hz_j] at hres
  have hsq := (fermat_dvd_iff_sqPow ht6 hD.hz_prime.two_le).mp hzF
  have hnd5: z % 5 ≠ 0 := fun h0 => by
    rcases hD.hz_prime.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0) with h1 | h5 <;>
      have := hD.hz_ge <;> omega
  have hnd7: z % 7 ≠ 0 := fun h0 => by
    rcases hD.hz_prime.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h0) with h1 | h7 <;>
      have := hD.hz_ge <;> omega
  rcases hres with heq | h5 | h7 | hneq
  · exact heq
  · exact (hnd5 h5).elim
  · exact (hnd7 h7).elim
  · exact (hneq hsq).elim
private def prattTable: List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (2,0, []),
  (65537,3, [(16,2)]),
  (5,0, []),
  (47,0, []),
  (373,0, []),
  (3,0, []),
  (347,0, []),
  (16657,5, [(1,3), (1,347), (4,2)]),
  (166571,2, [(1,2), (1,5), (1,16657)]),
  (2998279,3, [(1,2), (1,166571), (2,3)]),
  (67280421310721,3, [(1,5), (1,47), (1,373), (1,2998279), (8,2)]),
  (7,0, []),
  (449,0, []),
  (181,0, []),
  (823,0, []),
  (52673,3, [(1,823), (6,2)]),
  (1896229,2, [(1,52673), (2,2), (2,3)]),
  (18533742247,6, [(1,2), (1,181), (1,1896229), (3,3)]),
  (116503103764643,2, [(1,2), (1,7), (1,449), (1,18533742247)]),
  (59649589127497217,3, [(1,116503103764643), (9,2)]),
  (157,0, []),
  (719,0, []),
  (31,0, []),
  (2791,6, [(1,2), (1,5), (1,31), (2,3)]),
  (16747,2, [(1,2), (1,3), (1,2791)]),
  (3853149761,6, [(1,5), (1,719), (1,16747), (6,2)]),
  (1238926361552897,3, [(1,157), (1,3853149761), (11,2)]),
  (29,0, []),
  (37,0, []),
  (41,0, []),
  (6487031809,7, [(1,29), (1,37), (1,41), (2,3), (14,2)]),
  (43,0, []),
  (179,0, []),
  (46335941,2, [(1,5), (1,7), (1,179), (2,2), (2,43)]),
  (92671883,2, [(1,2), (1,46335941)]),
  (11,0, []),
  (103,0, []),
  (19,0, []),
  (1217,3, [(1,19), (6,2)]),
  (752107,2, [(1,2), (1,3), (1,103), (1,1217)]),
  (2710954639361,3, [(1,5), (1,11), (1,752107), (16,2)]),
  (193,0, []),
  (1214251009,7, [(1,3), (1,193), (21,2)]),
  (825753601,23, [(1,7), (2,3), (2,5), (19,2)]),
  (17,0, []),
  (101,0, []),
  (3653777,3, [(1,7), (1,17), (1,19), (1,101), (4,2)]),
  (1571,2, [(1,2), (1,5), (1,157)]),
  (2821517,2, [(1,449), (1,1571), (2,2)]),
  (31065037602817,5, [(1,3), (1,7), (1,2821517), (19,2)]),
  (139,0, []),
  (71,0, []),
  (2273,3, [(1,71), (5,2)]),
  (4217,3, [(1,17), (1,31), (3,2)]),
  (231828638827,3, [(1,2), (1,3), (1,29), (1,139), (1,2273), (1,4217)]),
  (1201,11, [(1,3), (2,5), (4,2)]),
  (33629,2, [(1,7), (1,1201), (2,2)]),
  (70525124609,3, [(1,33629), (21,2)])
]
private theorem prattTable_ok: checkPrattTableAux [] prattTable = true := by decide +kernel
private lemma prime_of_mem_prattTable {p:ℕ} (h: (prattTable.any (fun e => e.1 == p)) = true): p.Prime := by
  rw [List.any_eq_true] at h
  obtain ⟨entry, hmem, heq⟩ := h
  have hp: entry.1 = p := by simpa using heq
  exact hp ▸ checkPrattTableAux_sound prattTable [] (by simp) prattTable_ok entry hmem
private theorem f14_c0: checkBin14 14 65537 = true := by decide +kernel
private theorem f14_c1: checkBin14 14 3221291009 = true := by decide +kernel
private theorem f14_c2: checkBin14 14 6442516481 = true := by decide +kernel
private theorem f14_c3: checkBin14 14 9663741953 = true := by decide +kernel
private theorem f14_c4: checkBin14 14 12884967425 = true := by decide +kernel
private theorem f14_c5: checkBin14 14 16106192897 = true := by decide +kernel
private theorem f14_c6: checkBin14 14 19327418369 = true := by decide +kernel
private theorem f14_c7: checkBin14 14 22548643841 = true := by decide +kernel
private theorem f14_c8: checkBin14 14 25769869313 = true := by decide +kernel
private theorem f14_c9: checkBin14 14 28991094785 = true := by decide +kernel
private theorem f14_c10: checkBin14 14 32212320257 = true := by decide +kernel
private theorem f14_c11: checkBin14 14 35433545729 = true := by decide +kernel
private theorem f14_c12: checkBin14 14 38654771201 = true := by decide +kernel
private theorem f20_ok: checkArith 14 12582912 0 3108 4194305 = true := by decide +kernel
private theorem f21_ok: checkArith 15 25165824 0 1554 16777217 = true := by decide +kernel
private theorem f22_ok: checkArith 16 50331648 0 777 16777217 = true := by decide +kernel
private theorem f23_ok: checkArith 17 100663296 167772161 389 67108865 = true := by decide +kernel
private theorem f24_ok: checkArith 18 201326592 0 194 67108865 = true := by decide +kernel
private theorem f25_ok: checkArith 19 402653184 0 97 268435457 = true := by decide +kernel
private theorem f26_ok: checkArith 20 805306368 0 49 268435457 = true := by decide +kernel
private theorem f27_ok: checkArith 21 1610612736 0 24 1073741825 = true := by decide +kernel
private theorem f28_ok: checkArith 22 3221225472 0 12 1073741825 = true := by decide +kernel
private theorem f29_ok: checkArith 23 6442450944 0 6 4294967297 = true := by decide +kernel
private theorem f30_ok: checkArith 24 12884901888 0 3 4294967297 = true := by decide +kernel
private theorem f31_ok: checkArith 25 25769803776 0 1 17179869185 = true := by decide +kernel
private theorem f32_ok: checkArith 26 51539607552 0 1 17179869185 = true := by decide +kernel
private lemma kill_t14 {n z:ℕ} (hD: H1Data n z) (ht: hD.t = 14): False := by
  obtain ⟨hzF, hz3⟩ := z_dvd_fermat_and_mod3 hD (by omega)
  have hlt := z_lt_bound_of_t6 hD (by omega)
  have hEL: 65536 ∣ z - 1 := by
    have h1 := euler_lucas (by omega) hD.hz_prime hzF
    rw [ht] at h1
    have h2: 2^(14+2) = 65536 := by norm_num
    rwa [h2] at h1
  have hsq: sqPow 8 (18446744073709551616 % z) z = z - 1 := by
    have := (fermat_dvd_iff_sqPow (by omega: 6 ≤ hD.t) hD.hz_prime.two_le).mp hzF
    rwa [ht] at this
  have hnd5: z % 5 ≠ 0 := fun h0 => by
    rcases hD.hz_prime.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0) with h1 | h5 <;>
      have := hD.hz_ge <;> omega
  have hnd7: z % 7 ≠ 0 := fun h0 => by
    rcases hD.hz_prime.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h0) with h1 | h7 <;>
      have := hD.hz_ge <;> omega
  have hz_ge := hD.hz_ge
  clear hzF ht
  obtain ⟨k, hk⟩ := hEL
  have hz_eq: z = 65536 * k+1 := by clear hsq hnd5 hnd7 hz3 hlt; omega
  have hk_mod: k % 3 = 1 := by
    have h1: (65536 * k+1) % 3 = 2 := by rw [← hz_eq]; exact hz3
    rw [Nat.add_mod, Nat.mul_mod] at h1
    have h2: 65536 % 3 = 1 := by decide
    rw [h2] at h1
    clear hz_eq hk hsq hnd5 hnd7 hlt hz_ge hz3
    omega
  set m := k/3
  have hk_m: k = 3 * m+1 := by
    have := (Nat.div_add_mod k 3).symm
    rw [hk_mod] at this
    exact this
  have hz_m: z = 65537 + m*196608 := by
    rw [hz_eq, hk_m]; ring
  have hm_lt: m < 13*16384 := by
    by_contra hge
    have h1: 13*16384*196608 ≤ m*196608 := Nat.mul_le_mul_right 196608 (by omega)
    have h2: 65537+13*16384*196608 = 41875996673 := by norm_num
    clear hz_eq hk_m hk hk_mod hsq hnd5 hnd7 hz_ge hz3
    omega
  have huse: ∀ (c lo:ℕ), lo = 65537 + c*16384*196608 → checkBin14 14 lo = true →
      m/16384 = c → False := by
    intro c lo hlo_eq hc hdiv
    have hlo: c*16384 ≤ m := by
      have := Nat.div_mul_le_self m 16384
      rw [hdiv] at this; exact this
    have hrem: m - c*16384 < 2^14 := by
      have h1 := (Nat.div_add_mod m 16384).symm
      rw [hdiv] at h1
      have h2 := Nat.mod_lt m (by decide: 0 < 16384)
      have h3: 2^14 = 16384 := by norm_num
      have h4: m - c*16384 = m % 16384 := by
        clear hlo_eq hc hdiv hz_m hz_eq hk hk_m hk_mod hm_lt hsq hnd5 hnd7 hz_ge hz3 hlt hlo h2 h3
        omega
      rw [h4, h3]; exact h2
    have hres := checkBin14_sound 14 lo hc (m - c*16384) hrem
    have heq: lo+(m - c*16384)*196608 = z := by
      rw [hlo_eq, hz_m]
      have: c*16384+(m - c*16384) = m := Nat.add_sub_of_le hlo
      calc 65537 + c*16384*196608+(m - c*16384)*196608
          = 65537+(c*16384+(m - c*16384))*196608 := by ring
        _ = 65537 + m*196608 := by rw [this]
    dsimp only at hres
    rw [heq] at hres
    rcases hres with h5 | h7 | hne
    · exact hnd5 h5
    · exact hnd7 h7
    · exact hne hsq
  have hcases: m/16384 = 0 ∨ m/16384 = 1 ∨ m/16384 = 2 ∨ m/16384 = 3 ∨
      m/16384 = 4 ∨ m/16384 = 5 ∨ m/16384 = 6 ∨ m/16384 = 7 ∨
      m/16384 = 8 ∨ m/16384 = 9 ∨ m/16384 = 10 ∨ m/16384 = 11 ∨
      m/16384 = 12 := by
    have hc_lt: m/16384 < 13 := by
      clear hz_m hz_eq hk_m hk hk_mod hsq hnd5 hnd7 hz_ge hz3 hlt huse
      omega
    clear hz_m hz_eq hk_m hk hk_mod hsq hnd5 hnd7 hz_ge hz3 hlt huse hm_lt
    omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact huse 0 65537 (by norm_num) f14_c0 h
  · exact huse 1 3221291009 (by norm_num) f14_c1 h
  · exact huse 2 6442516481 (by norm_num) f14_c2 h
  · exact huse 3 9663741953 (by norm_num) f14_c3 h
  · exact huse 4 12884967425 (by norm_num) f14_c4 h
  · exact huse 5 16106192897 (by norm_num) f14_c5 h
  · exact huse 6 19327418369 (by norm_num) f14_c6 h
  · exact huse 7 22548643841 (by norm_num) f14_c7 h
  · exact huse 8 25769869313 (by norm_num) f14_c8 h
  · exact huse 9 28991094785 (by norm_num) f14_c9 h
  · exact huse 10 32212320257 (by norm_num) f14_c10 h
  · exact huse 11 35433545729 (by norm_num) f14_c11 h
  · exact huse 12 38654771201 (by norm_num) f14_c12 h
private lemma kill_t10 {n z:ℕ} (hD: H1Data n z) (ht: hD.t = 10): False := by
  have hp2: Nat.Prime 6487031809 := prime_of_mem_prattTable (by decide)
  have hr: Nat.Prime 92671883 := prime_of_mem_prattTable (by decide)
  have hd2: 6487031809 ∣ fermat hD.t := by
    rw [fermat_dvd_iff_sqPow (by omega) (by decide), ht]; decide +kernel
  have h2_nez: 6487031809 ≠ z := by
    obtain ⟨_, hz3⟩ := z_dvd_fermat_and_mod3 hD (by omega)
    intro h; subst h; omega
  have hp2P: 6487031809 ∈ hD.P :=
    hD.dvd_rhs_mem 6487031809 hp2 (by decide) h2_nez
      ((hd2.trans (fermat_dvd_pow_add_one hD.ha_tm hD.hm_odd)).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
  have h5P: 5 ∈ hD.P := hD.closed 6487031809 hp2P 5 (by norm_num) (by decide) (by have := hD.hz_ge; omega) (by decide)
  have hr_nez: 92671883 ≠ z := by
    intro h; subst h
    obtain ⟨hzF, _⟩ := z_dvd_fermat_and_mod3 hD (by omega)
    have hEL := euler_lucas (by omega) hD.hz_prime hzF
    rw [ht] at hEL
    have h1: 92671882 % 4096 = 0 := Nat.mod_eq_zero_of_dvd hEL
    norm_num at h1
  have hrP: 92671883 ∈ hD.P := hD.closed 6487031809 hp2P 92671883 hr (by decide) hr_nez (by decide)
  have heq := hD.mod3 5 h5P 92671883 hrP (by decide) (by decide)
  omega
private lemma kill_t15 {n z:ℕ} (hD: H1Data n z) (ht: hD.t = 15): False := by
  have hp: Nat.Prime 1214251009 := prime_of_mem_prattTable (by decide)
  have hd: 1214251009 ∣ fermat hD.t := by
    rw [fermat_dvd_iff_sqPow (by omega) (by decide), ht]; decide +kernel
  have hnez: 1214251009 ≠ z := by
    obtain ⟨_, hz3⟩ := z_dvd_fermat_and_mod3 hD (by omega)
    intro h; subst h; omega
  have hpP: 1214251009 ∈ hD.P :=
    hD.dvd_rhs_mem 1214251009 hp (by decide) hnez
      ((hd.trans (fermat_dvd_pow_add_one hD.ha_tm hD.hm_odd)).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
  have h5P: 5 ∈ hD.P := hD.closed 1214251009 hpP 5 (by norm_num) (by decide) (by have := hD.hz_ge; omega) (by decide)
  have h17P: 17 ∈ hD.P := hD.closed 1214251009 hpP 17 (by norm_num) (by decide) (by have := hD.hz_ge; omega) (by decide)
  have heq := hD.mod3 5 h5P 17 h17P (by decide) (by decide)
  omega
private lemma kill_t16 {n z:ℕ} (hD: H1Data n z) (ht: hD.t = 16): False := by
  have hp: Nat.Prime 825753601 := prime_of_mem_prattTable (by decide)
  have hr: Nat.Prime 3653777 := prime_of_mem_prattTable (by decide)
  have hd: 825753601 ∣ fermat hD.t := by
    rw [fermat_dvd_iff_sqPow (by omega) (by decide), ht]; decide +kernel
  have hnez: 825753601 ≠ z := by
    obtain ⟨_, hz3⟩ := z_dvd_fermat_and_mod3 hD (by omega)
    intro h; subst h; omega
  have hpP: 825753601 ∈ hD.P :=
    hD.dvd_rhs_mem 825753601 hp (by decide) hnez
      ((hd.trans (fermat_dvd_pow_add_one hD.ha_tm hD.hm_odd)).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
  have h113P: 113 ∈ hD.P := hD.closed 825753601 hpP 113 (by norm_num) (by decide) (by have := hD.hz_ge; omega) (by decide)
  have hr_nez: 3653777 ≠ z := by
    intro h; subst h
    obtain ⟨hzF, _⟩ := z_dvd_fermat_and_mod3 hD (by omega)
    have hEL := euler_lucas (by omega) hD.hz_prime hzF
    rw [ht] at hEL
    have h1: 3653776 % 262144 = 0 := Nat.mod_eq_zero_of_dvd hEL
    norm_num at h1
  have hrP: 3653777 ∈ hD.P := hD.closed 825753601 hpP 3653777 hr (by decide) hr_nez (by decide)
  have heq := hD.mod3 113 h113P 3653777 hrP (by decide) (by decide)
  omega
private lemma kill_t17 {n z:ℕ} (hD: H1Data n z) (ht: hD.t = 17): False := by
  have hp: Nat.Prime 31065037602817 := prime_of_mem_prattTable (by decide)
  have hr: Nat.Prime 231828638827 := prime_of_mem_prattTable (by decide)
  have hd: 31065037602817 ∣ fermat hD.t := by
    rw [fermat_dvd_iff_sqPow (by omega) (by decide), ht]; decide +kernel
  have hlt := z_lt_bound_of_t6 hD (by omega)
  have hpP: 31065037602817 ∈ hD.P :=
    hD.dvd_rhs_mem 31065037602817 hp (by decide) (by omega)
      ((hd.trans (fermat_dvd_pow_add_one hD.ha_tm hD.hm_odd)).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
  have h67P: 67 ∈ hD.P := hD.closed 31065037602817 hpP 67 (by norm_num) (by decide) (by have := hD.hz_ge; omega) (by decide)
  have h17P: 17 ∈ hD.P := hD.closed 67 h67P 17 (by norm_num) (by decide) (by have := hD.hz_ge; omega) (by decide)
  have hrP: 231828638827 ∈ hD.P := hD.closed 31065037602817 hpP 231828638827 hr (by decide) (by omega) (by decide)
  have h23P: 23 ∈ hD.P := hD.closed 231828638827 hrP 23 (by norm_num) (by decide) (by have := hD.hz_ge; omega) (by decide)
  have heq := hD.mod3 17 h17P 23 h23P (by decide) (by decide)
  omega
private lemma kill_t_ge33 {n z:ℕ} (hD: H1Data n z) (ht33: 33 ≤ hD.t): False := by
  obtain ⟨hzF, hz3⟩ := z_dvd_fermat_and_mod3 hD (by omega)
  have hlt := z_lt_bound_of_t6 hD (by omega)
  have hEL: 2^(hD.t+2) ∣ z - 1 := euler_lucas (by omega) hD.hz_prime hzF
  by_cases h33: hD.t = 33
  · rw [h33] at hEL
    have h235: 2^(33+2) = 34359738368 := by norm_num
    rw [h235] at hEL
    obtain ⟨k, hk⟩ := hEL
    have hz_eq: z = 34359738368 * k+1 := by
      have := hD.hz_ge
      clear hzF hlt h33 ht33 hz3 h235
      omega
    have hk_ne0: k ≠ 0 := by
      intro h0; subst h0; have := hD.hz_ge
      clear hzF hlt h33 ht33 hz3 h235 hk
      omega
    have hk_ne1: k ≠ 1 := by
      intro h1; rw [h1, mul_one] at hz_eq
      clear hzF hlt h33 ht33 h235 hk
      omega
    have hk2: 2 ≤ k := by clear hz_eq hz3 hlt hk hzF h33 ht33 h235; omega
    have hge2: 68719476737 ≤ z := by
      have: 34359738368*2 ≤ 34359738368 * k := Nat.mul_le_mul_left 34359738368 hk2
      clear hz3 hlt hk hzF h33 ht33 h235 hk_ne0 hk_ne1 hk2
      omega
    clear hz_eq hz3 hk hzF h33 ht33 h235 hk_ne0 hk_ne1 hk2
    omega
  · have ht34: 34 ≤ hD.t := by clear hzF hz3 hlt hEL; omega
    have hpow: 68719476736 ≤ 2^(hD.t+2) := by
      calc 68719476736 = 2^36 := by norm_num
        _ ≤ 2^(hD.t+2) := Nat.pow_le_pow_right (by decide) (by clear hzF hz3 hlt hEL; omega)
    have hle := Nat.le_of_dvd (by have := hD.hz_ge; clear hzF hz3 hlt hEL hpow; omega) hEL
    clear hzF hz3 hEL h33 ht33 ht34
    omega
private lemma main_cases_ge20 {n z:ℕ} (hD: H1Data n z) (ht20: 20 ≤ hD.t) :
    z = 167772161 ∧ hD.t = 23 := by
  have ht6: 6 ≤ hD.t := by omega
  by_cases h20: hD.t = 20
  · exfalso
    have hz0 := kill_by_arith hD ht6 4194305 12582912 3108 0 (by decide) (by rw [h20]; decide)
      ⟨by rw [h20]; decide, by decide, by decide⟩ (by decide) (by rw [h20]; exact f20_ok)
    have := hD.hz_ge; omega
  by_cases h21: hD.t = 21
  · exfalso
    have hz0 := kill_by_arith hD ht6 16777217 25165824 1554 0 (by decide) (by rw [h21]; decide)
      ⟨by rw [h21]; decide, by decide, by decide⟩ (by decide) (by rw [h21]; exact f21_ok)
    have := hD.hz_ge; omega
  by_cases h22: hD.t = 22
  · exfalso
    have hz0 := kill_by_arith hD ht6 16777217 50331648 777 0 (by decide) (by rw [h22]; decide)
      ⟨by rw [h22]; decide, by decide, by decide⟩ (by decide) (by rw [h22]; exact f22_ok)
    have := hD.hz_ge; omega
  by_cases h23: hD.t = 23
  · have hz_eq := kill_by_arith hD ht6 67108865 100663296 389 167772161 (by decide) (by rw [h23]; decide)
      ⟨by rw [h23]; decide, by decide, by decide⟩ (by decide) (by rw [h23]; exact f23_ok)
    exact ⟨hz_eq, h23⟩
  by_cases h24: hD.t = 24
  · exfalso
    have hz0 := kill_by_arith hD ht6 67108865 201326592 194 0 (by decide) (by rw [h24]; decide)
      ⟨by rw [h24]; decide, by decide, by decide⟩ (by decide) (by rw [h24]; exact f24_ok)
    have := hD.hz_ge; omega
  by_cases h25: hD.t = 25
  · exfalso
    have hz0 := kill_by_arith hD ht6 268435457 402653184 97 0 (by decide) (by rw [h25]; decide)
      ⟨by rw [h25]; decide, by decide, by decide⟩ (by decide) (by rw [h25]; exact f25_ok)
    have := hD.hz_ge; omega
  by_cases h26: hD.t = 26
  · exfalso
    have hz0 := kill_by_arith hD ht6 268435457 805306368 49 0 (by decide) (by rw [h26]; decide)
      ⟨by rw [h26]; decide, by decide, by decide⟩ (by decide) (by rw [h26]; exact f26_ok)
    have := hD.hz_ge; omega
  by_cases h27: hD.t = 27
  · exfalso
    have hz0 := kill_by_arith hD ht6 1073741825 1610612736 24 0 (by decide) (by rw [h27]; decide)
      ⟨by rw [h27]; decide, by decide, by decide⟩ (by decide) (by rw [h27]; exact f27_ok)
    have := hD.hz_ge; omega
  by_cases h28: hD.t = 28
  · exfalso
    have hz0 := kill_by_arith hD ht6 1073741825 3221225472 12 0 (by decide) (by rw [h28]; decide)
      ⟨by rw [h28]; decide, by decide, by decide⟩ (by decide) (by rw [h28]; exact f28_ok)
    have := hD.hz_ge; omega
  by_cases h29: hD.t = 29
  · exfalso
    have hz0 := kill_by_arith hD ht6 4294967297 6442450944 6 0 (by decide) (by rw [h29]; decide)
      ⟨by rw [h29]; decide, by decide, by decide⟩ (by decide) (by rw [h29]; exact f29_ok)
    have := hD.hz_ge; omega
  by_cases h30: hD.t = 30
  · exfalso
    have hz0 := kill_by_arith hD ht6 4294967297 12884901888 3 0 (by decide) (by rw [h30]; decide)
      ⟨by rw [h30]; decide, by decide, by decide⟩ (by decide) (by rw [h30]; exact f30_ok)
    have := hD.hz_ge; omega
  by_cases h31: hD.t = 31
  · exfalso
    have hz0 := kill_by_arith hD ht6 17179869185 25769803776 1 0 (by decide) (by rw [h31]; decide)
      ⟨by rw [h31]; decide, by decide, by decide⟩ (by decide) (by rw [h31]; exact f31_ok)
    have := hD.hz_ge; omega
  by_cases h32: hD.t = 32
  · exfalso
    have hz0 := kill_by_arith hD ht6 17179869185 51539607552 1 0 (by decide) (by rw [h32]; decide)
      ⟨by rw [h32]; decide, by decide, by decide⟩ (by decide) (by rw [h32]; exact f32_ok)
    have := hD.hz_ge; omega
  exact (kill_t_ge33 hD (by omega)).elim
private lemma main_cases {n z:ℕ} (hD: H1Data n z) :
    (z = 65537 ∧ hD.t = 4) ∨ (z = 167772161 ∧ hD.t = 23) := by
  have ht0 := t_ne_zero hD
  have ht1 := t_ne_one hD
  have ht2 := t_ne_two hD
  have ht3: 3 ≤ hD.t := by omega
  by_cases h3: hD.t = 3
  · exfalso
    have h257 := fermat_mod3_eq2_eq_z hD ht3 (by norm_num: Nat.Prime 257) (by rw [h3]; decide) (by decide)
    have := hD.hz_ge; omega
  by_cases h4: hD.t = 4
  · left
    have h65537: Nat.Prime 65537 := prime_of_mem_prattTable (by decide)
    have hz_eq := fermat_mod3_eq2_eq_z hD ht3 h65537 (by rw [h4]; decide) (by decide)
    exact ⟨hz_eq.symm, h4⟩
  by_cases h5: hD.t = 5
  · exfalso
    have h641 := fermat_mod3_eq2_eq_z hD ht3 (by norm_num: Nat.Prime 641) (by rw [h5]; decide) (by decide)
    have := hD.hz_ge; omega
  have ht6: 6 ≤ hD.t := by omega
  by_cases h6: hD.t = 6
  · exfalso; exact kill_by_large_prime hD ht6 67280421310721 (prime_of_mem_prattTable (by decide)) (by decide) (by decide) (by rw [h6]; decide +kernel)
  by_cases h7: hD.t = 7
  · exfalso; exact kill_by_large_prime hD ht6 59649589127497217 (prime_of_mem_prattTable (by decide)) (by decide) (by decide) (by rw [h7]; decide +kernel)
  by_cases h8: hD.t = 8
  · exfalso; exact kill_by_large_prime hD ht6 1238926361552897 (prime_of_mem_prattTable (by decide)) (by decide) (by decide) (by rw [h8]; decide +kernel)
  by_cases h9: hD.t = 9
  · exfalso
    exact kill_by_coprime_mod3 hD ht6 (M₁ := 2424833)
      (M₂ := 7455602825647884208337395736200454918783366342657)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [h9]; decide +kernel) (by rw [h9]; decide +kernel)
  by_cases h10: hD.t = 10; · exfalso; exact kill_t10 hD h10
  by_cases h11: hD.t = 11
  · exfalso
    exact kill_by_coprime_mod3 hD ht6 (M₁ := 974849) (M₂ := 3560841906445833920513)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [h11]; decide +kernel) (by rw [h11]; decide +kernel)
  by_cases h12: hD.t = 12
  · exfalso
    exact kill_by_coprime_mod3 hD ht6 (M₁ := 114689) (M₂ := 26017793)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [h12]; decide +kernel) (by rw [h12]; decide +kernel)
  by_cases h13: hD.t = 13
  · exfalso; exact kill_by_large_prime hD ht6 2710954639361 (prime_of_mem_prattTable (by decide)) (by decide) (by decide) (by rw [h13]; decide +kernel)
  by_cases h14: hD.t = 14; · exfalso; exact kill_t14 hD h14
  by_cases h15: hD.t = 15; · exfalso; exact kill_t15 hD h15
  by_cases h16: hD.t = 16; · exfalso; exact kill_t16 hD h16
  by_cases h17: hD.t = 17; · exfalso; exact kill_t17 hD h17
  by_cases h18: hD.t = 18
  · exfalso
    exact kill_by_coprime_mod3 hD ht6 (M₁ := 13631489) (M₂ := 81274690703860512587777)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [h18]; decide +kernel) (by rw [h18]; decide +kernel)
  by_cases h19: hD.t = 19
  · exfalso; exact kill_by_large_prime hD ht6 70525124609 (prime_of_mem_prattTable (by decide)) (by decide) (by decide) (by rw [h19]; decide +kernel)
  exact Or.inr (main_cases_ge20 hD (by omega))
end FermatStep
open FermatStep in
private theorem classifyLarge: H1 := by
  intro n z hn hrep hz_ge
  let hD := extract_H1Data hn hrep hz_ge
  have h := main_cases hD
  rw [hD.ht_eq, hD.ha_eq] at h
  exact h

-- The 65537 exclusion, using the divisor formula above and a shared certificate rule.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L21-L4090

-- Product formula and simple-prime closure lemmas adapted from @adammcarter,
-- in canonical reductions Erdos1052.erdos_1052.R1.H2.R1.H1.R1 and
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1 (Apache-2.0).
namespace OMA.W115
open FermatStep (prod_eq_two_mul prod_primeFactors_pow_self)
theorem two_mul_le {c p:ℕ} (hc: c.Prime) (hc2: c ≠ 2) (hp: p.Prime) (hp2: p ≠ 2)
    (hd: c ∣ p+1): 2 * c ≤ p+1 := by
  have h2: 2 ∣ p+1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop: Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)
theorem S_mem {m K K':ℕ} {N P: Finset ℕ} (hP: ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK: ∀ c:ℕ, c.Prime → c ∣ K → c ∈ N)
    (E: (2 ^ m+1) * K' * ∏ p ∈ P, (p+1) = 2^(m+1) * K * ∏ p ∈ P, p)
    {c:ℕ} (hc: c.Prime) (hc2: c ≠ 2) (hcz: c ∉ N)
    (hd: c ∣ (2 ^ m+1) * K' * ∏ p ∈ P, (p+1)): c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]
theorem S_sq {m K K':ℕ} {N P: Finset ℕ} (hP: ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK: ∀ c:ℕ, c.Prime → c ∣ K → c ∈ N)
    (E: (2 ^ m+1) * K' * ∏ p ∈ P, (p+1) = 2^(m+1) * K * ∏ p ∈ P, p)
    {c:ℕ} (hc: c.Prime) (hc2: c ≠ 2) (hcz: c ∉ N) :
    ¬ c * c ∣ (2 ^ m+1) * K' * ∏ p ∈ P, (p+1) := by
  intro hd
  have hcP: c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1: c ∣ 2^(m+1) * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm
theorem facts {m K K':ℕ} {N P: Finset ℕ} (hP: ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK: ∀ c:ℕ, c.Prime → c ∣ K → c ∈ N)
    (E: (2 ^ m+1) * K' * ∏ p ∈ P, (p+1) = 2^(m+1) * K * ∏ p ∈ P, p) :
    (∀ c:ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p+1 → c ∈ P) ∧
    (∀ c:ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m+1 → c ∈ P) ∧
    (∀ c:ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p+1 → c ∣ p'+1 → p = p') ∧
    (∀ c:ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m+1 → ∀ p ∈ P, ¬ c ∣ p+1) ∧
    (∀ c:ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ 2 ^ m+1) ∧
    (∀ c:ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p+1) ∧
    (∀ c:ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c:ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p+1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (dvd_prod_of_mem (fun p => p+1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub: ({p, p'}: Finset ℕ) ⊆ P := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [mem_singleton.mp hx]; exact hp'
    have h1: (p+1)*(p'+1) ∣ ∏ x ∈ P, (x+1) := by
      have := prod_dvd_prod_of_subset _ _ (fun x => x+1) hsub
      rwa [prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (dvd_prod_of_mem (fun p => p+1) hp))).mul_left K'
    have e: K'*((2 ^ m+1) * ∏ p ∈ P, (p+1)) = (2 ^ m+1) * K' * ∏ p ∈ P, (p+1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (dvd_prod_of_mem (fun p => p+1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (dvd_prod_of_mem (fun p => p+1) hp))).mul_left
      (2 ^ m+1)
    rwa [← mul_assoc] at h
theorem kernel_balance {n:ℕ} {N: Finset ℕ} (h: Erdos1052.IsUnitaryPerfect n) (h2: 2 ∣ n)
    (hs: ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ N → n.factorization r = 1) :
    (2 ^ n.factorization 2+1) *
        (∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), (1 + z ^ n.factorization z)) *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), (p+1) =
      2^(n.factorization 2+1) *
        (∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z) *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), p := by
  have hn0: n ≠ 0 := h.2.ne'
  have hprod := prod_eq_two_mul h
  have hself := prod_primeFactors_pow_self hn0
  have h2mem: 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩
  rw [← mul_prod_erase _ _ h2mem,
    ← prod_filter_mul_prod_filter_not (n.primeFactors.erase 2) (fun r => r ∈ N)] at hprod hself
  have hPs: ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), n.factorization p = 1 :=
    fun p hp => by
      obtain ⟨h1, hpN⟩ := mem_filter.mp hp
      exact hs p (mem_of_mem_erase h1) (Finset.ne_of_mem_erase h1) hpN
  have e1: ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), (1 + p ^ n.factorization p) =
      ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), (p+1) :=
    prod_congr rfl fun p hp => by rw [hPs p hp, pow_one, add_comm]
  have e2: ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), p ^ n.factorization p =
      ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), p :=
    prod_congr rfl fun p hp => by rw [hPs p hp, pow_one]
  rw [e1] at hprod
  rw [e2] at hself
  rw [pow_succ]
  linarith
theorem two_dvd_of_isUnitaryPerfect {n:ℕ} (h: Erdos1052.IsUnitaryPerfect n): 2 ∣ n := by
  have hn0: n ≠ 0 := h.2.ne'
  have hprod := prod_eq_two_mul h
  by_contra h2
  have hev: ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2: p ≠ 2 := fun e => h2 (e ▸ Nat.dvd_of_mem_primeFactors hp)
    have hpo: Odd p := hpp.odd_of_ne_two hp2
    have := (hpo.pow (n := n.factorization p)).add_one
    rw [add_comm]
    exact even_iff_two_dvd.mp this
  have h2k: 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hprod, ← prod_const]
    exact prod_dvd_prod_of_dvd _ _ hev
  have hcard: n.primeFactors.card ≤ 1 := by
    by_contra hc
    have h4: 2^2 ∣ 2 * n := (pow_dvd_pow 2 (by omega)).trans h2k
    norm_num at h4
    omega
  rcases Nat.lt_or_ge n.primeFactors.card 1 with hc | hc
  · have h0: n.primeFactors = ∅ := card_eq_zero.mp (by omega)
    have hself := prod_primeFactors_pow_self hn0
    rw [h0, prod_empty] at hprod hself
    omega
  · obtain ⟨p, hp⟩ := card_eq_one.mp (by omega: n.primeFactors.card = 1)
    have hself := prod_primeFactors_pow_self hn0
    rw [hp, prod_singleton] at hprod hself
    have h1: n = 1 := by omega
    rw [h1] at hp
    simp at hp
theorem filter_mem_singleton {n z:ℕ} (hz: z ∈ n.primeFactors) (hz2: z ≠ 2) :
    (n.primeFactors.erase 2).filter (fun r => r ∈ ({z}: Finset ℕ)) = {z} := by
  ext x
  simp only [mem_filter, mem_erase, mem_singleton]
  constructor
  · rintro ⟨-, rfl⟩
    rfl
  · rintro rfl
    exact ⟨⟨hz2, hz⟩, rfl⟩
theorem kernel_balance_one {n z:ℕ} (h: Erdos1052.IsUnitaryPerfect n) (hz: z ∈ n.primeFactors)
    (hz2: z ≠ 2) (hs: ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1) :
    (∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z}: Finset ℕ)), p.Prime ∧ p ≠ 2) ∧
    (2 ^ n.factorization 2+1)*(1 + z ^ n.factorization z) *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z}: Finset ℕ)), (p+1) =
      2^(n.factorization 2+1) * z ^ n.factorization z *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z}: Finset ℕ)), p := by
  have h2 := two_dvd_of_isUnitaryPerfect h
  have hs': ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ ({z}: Finset ℕ) → n.factorization r = 1 :=
    fun r hr hr2 hrN => hs r hr hr2 (fun e => hrN (mem_singleton.mpr e))
  have E := kernel_balance (N := {z}) h h2 hs'
  rw [filter_mem_singleton hz hz2, prod_singleton, prod_singleton] at E
  refine ⟨fun p hp => ?_, E⟩
  have h1 := (mem_filter.mp hp).1
  exact ⟨Nat.prime_of_mem_primeFactors (mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩
theorem simple_of_unique_repeated {n z:ℕ} (hn: n ≠ 0)
    (hS: ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z) :
    z ∣ n ∧ ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1 := by
  refine ⟨(dvd_pow_self z two_ne_zero).trans ((hS z).mpr rfl).2.2, fun r hr hr2 hrz => ?_⟩
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrd := Nat.dvd_of_mem_primeFactors hr
  have hpos: 0 < n.factorization r := hrp.factorization_pos_of_dvd hn hrd
  by_contra hne
  have h2: 2 ≤ n.factorization r := by omega
  have: r^2 ∣ n := (hrp.pow_dvd_iff_le_factorization hn).mpr h2
  exact hrz ((hS r).mp ⟨hrp, hr2, this⟩)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L341-L353 (via LTS Wiki)
structure SimplePart (z:ℕ) where
  a: ℕ
  e: ℕ
  primes: Finset ℕ
  exceptional_prime: z.Prime
  exponent_ge: 2 ≤ e
  valuation: padicValNat 2 a = 4
  a_ge: 2^4 ≤ a
  elementary: ∀ p ∈ primes, p.Prime ∧ p ≠ 2
  disjoint: z ∉ primes
  balance :
    (2 ^ a+1)*(1 + z ^ e) * ∏ p ∈ primes, (p+1) =
      2^(a+1) * z ^ e * ∏ p ∈ primes, p
theorem exists_simplePart {n z:ℕ} (h: Erdos1052.IsUnitaryPerfect n)
    (unique: ∀ p:ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z)
    (ht: padicValNat 2 (padicValNat 2 n) = 4) :
    ∃ C: SimplePart z, C.a = padicValNat 2 n ∧ C.e = n.factorization z := by
  obtain ⟨hz, hz2, hsq⟩ := (unique z).mpr rfl
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' unique
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, hE⟩ := kernel_balance_one h hzpf hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at hE
  have ha0: padicValNat 2 n ≠ 0 := by
    intro heq
    rw [heq, padicValNat_zero_right] at ht
    contradiction
  have ha: 2^4 ∣ padicValNat 2 n := by
    rw [← ht]
    exact pow_padicValNat_dvd
  exact ⟨{ a := padicValNat 2 n
           e := n.factorization z
           primes := (n.primeFactors.erase 2).filter (fun p => p ∉ ({z}: Finset ℕ))
           exceptional_prime := hz
           exponent_ge := (hz.pow_dvd_iff_le_factorization h.2.ne').mp hsq
           valuation := ht
           a_ge := Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) ha
           elementary := hP
           disjoint := by simp
           balance := hE }, rfl, rfl⟩
namespace SimplePart
private theorem prime_in_kernel {z:ℕ} (C: SimplePart z) (q:ℕ)
    (hq: q.Prime) (h: q ∣ z ^ C.e): q ∈ ({z}: Finset ℕ) :=
  mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq C.exceptional_prime).mp (hq.dvd_of_dvd_pow h))
theorem close_next {z q p:ℕ} (C: SimplePart z) (hq: q.Prime)
    (hq2: q ≠ 2) (hqz: q ≠ z) (hp: p ∈ C.primes) (hd: q ∣ p+1): q ∈ C.primes := by
  apply S_mem C.elementary C.prime_in_kernel C.balance hq hq2 (by simpa using hqz)
  exact (hd.trans (dvd_prod_of_mem (fun p => p+1) hp)).mul_left _
theorem close_kernel {z q:ℕ} (C: SimplePart z) (hq: q.Prime)
    (hq2: q ≠ 2) (hqz: q ≠ z) (hd: q ∣ z ^ C.e+1): q ∈ C.primes := by
  apply S_mem C.elementary C.prime_in_kernel C.balance hq hq2 (by simpa using hqz)
  rw [Nat.add_comm 1 (z ^ C.e)]
  exact (hd.mul_left _).mul_right _
theorem no_square {z q:ℕ} (C: SimplePart z) (hq: q.Prime)
    (hq2: q ≠ 2) (hqz: q ≠ z) :
    ¬ q^2 ∣ (z ^ C.e+1) * ∏ p ∈ C.primes, (p+1) := by
  intro hd
  apply S_sq C.elementary C.prime_in_kernel C.balance hq hq2 (by simpa using hqz)
  simpa only [pow_two, Nat.add_comm (z ^ C.e) 1, mul_assoc] using hd.mul_left (2 ^ C.a+1)
theorem unique_parent {z q p s:ℕ} (C: SimplePart z) (hq: q.Prime)
    (hq2: q ≠ 2) (hqz: q ≠ z) (hp: p ∈ C.primes) (hs: s ∈ C.primes)
    (hqp: q ∣ p+1) (hqs: q ∣ s+1): p = s := by
  have rules := facts C.elementary C.prime_in_kernel C.balance
  exact rules.2.2.1 q hq hq2 (by simpa using hqz) p hp s hs hqp hqs
end SimplePart
end OMA.W115
namespace OMA.W115.SimplePart
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L418-L418 (via LTS Wiki)
def roots (P: Finset ℕ): Finset ℕ := P.filter fun q => ∀ s ∈ P, ¬ q ∣ s+1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L421-L421 (via LTS Wiki)
def children (z p:ℕ): Finset ℕ := ((p+1).primeFactors.erase 2).erase z
theorem child_spec {z p q:ℕ} (C: OMA.W115.SimplePart z) (hp: p ∈ C.primes)
    (hq: q ∈ children z p) :
    q ∈ C.primes ∧ q < p ∧ q ∣ p+1 ∧ (p+1).factorization q = 1 ∧
      ∀ s ∈ C.primes, s < p → ¬q ∣ s+1 := by
  obtain ⟨hqz, hq0⟩ := mem_erase.mp hq
  obtain ⟨hq2,hq'⟩ := mem_erase.mp hq0
  have prime := Nat.prime_of_mem_primeFactors hq'
  have dvd := Nat.dvd_of_mem_primeFactors hq'
  have hs := C.close_next prime hq2 hqz hp dvd
  have hpp := C.elementary p hp
  have h1 := OMA.W115.two_mul_le prime hq2 hpp.1 hpp.2 dvd
  have h2 := prime.two_le
  refine ⟨hs, by omega, dvd, ?_, ?_⟩
  · have hpos := prime.factorization_pos_of_dvd (by omega: p+1 ≠ 0) dvd
    have hn: ¬ 2 ≤ (p+1).factorization q := by
      intro h
      have sq := (prime.pow_dvd_iff_le_factorization (by omega: p+1 ≠ 0)).mpr h
      have rules := OMA.W115.facts C.elementary C.prime_in_kernel C.balance
      exact rules.2.2.2.2.2.1 q prime hq2 (by simpa using hqz) p hp (by simpa [pow_two] using sq)
    omega
  · intro s hs' hsp hd
    exact (ne_of_lt hsp) (C.unique_parent prime hq2 hqz hs' hp hd dvd)
theorem children_eq_roots {z p:ℕ} (C: OMA.W115.SimplePart z) (hp: p ∈ C.primes)
    (P: Finset ℕ) (hP: ∀ q, q ∈ P ↔ q ∈ C.primes ∧ q < p) :
    children z p = (roots P).filter (fun q => q ∣ p+1) := by
  ext q
  constructor
  · intro hq
    obtain ⟨hs, hlt, hd, _, unused⟩ := C.child_spec hp hq
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨(hP q).mpr ⟨hs,hlt⟩, ?_⟩, hd⟩
    intro s hs'
    obtain ⟨hs1, hs2⟩ := (hP s).mp hs'
    exact unused s hs1 hs2
  · intro hq
    obtain ⟨hr, hd⟩ := mem_filter.mp hq
    have hs := ((hP q).mp (mem_filter.mp hr).1).1
    obtain ⟨prime, hne⟩ := C.elementary q hs
    have hqz: q ≠ z := fun h => C.disjoint (h ▸ hs)
    exact mem_erase.mpr ⟨hqz, mem_erase.mpr ⟨hne, Nat.mem_primeFactors.mpr
      ⟨prime, hd, by omega⟩⟩⟩
theorem factor_children {z p:ℕ} (C: OMA.W115.SimplePart z) (hz2: z ≠ 2) (hp: p ∈ C.primes) :
    1 ≤ (p+1).factorization 2 ∧
    p+1 = 2^(p+1).factorization 2 * z^(p+1).factorization z * ∏ q ∈ children z p, q := by
  let n := p+1
  have hn: n ≠ 0 := by dsimp [n]; omega
  have hpp := C.elementary p hp
  have heven: 2 ∣ n := by
    rcases hpp.1.eq_two_or_odd with heq | hodd
    · exact (hpp.2 heq).elim
    · dsimp [n]; omega
  have h2mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, heven, hn⟩
  refine ⟨(Nat.prime_two.dvd_iff_one_le_factorization hn).mp heven, ?_⟩
  let f: ℕ → ℕ := fun q => q ^ n.factorization q
  have root: n = 2 ^ n.factorization 2 * ∏ q ∈ n.primeFactors.erase 2, f q := by
    calc
      n = ∏ q ∈ n.primeFactors, f q := (FermatStep.prod_primeFactors_pow_self hn).symm
      _ = _ := (mul_prod_erase n.primeFactors f h2mem).symm
  have next: (∏ q ∈ n.primeFactors.erase 2, f q) = f z * ∏ q ∈ children z p, f q := by
    by_cases hz: z ∈ n.primeFactors.erase 2
    · exact (mul_prod_erase (n.primeFactors.erase 2) f hz).symm
    · have hzn: ¬ z ∣ n := fun h => hz <| mem_erase.mpr
        ⟨hz2,Nat.mem_primeFactors.mpr ⟨C.exceptional_prime, h, hn⟩⟩
      have hfz: f z = 1 := by simp [f,Nat.factorization_eq_zero_of_not_dvd hzn]
      change _ = f z * ∏ q ∈ (n.primeFactors.erase 2).erase z, f q
      simp [hfz, erase_eq_of_notMem hz]
  have hprod: (∏ q ∈ children z p, f q) = ∏ q ∈ children z p, q := by
    apply prod_congr rfl
    intro q hq
    have hq1 := (C.child_spec hp hq).2.2.2.1
    dsimp [f, n]
    rw [hq1,pow_one]
  change n = 2 ^ n.factorization 2 * f z * ∏ q ∈ children z p, q
  calc
    n = _ := root
    _ = _ := by rw [next, hprod, mul_assoc]
end OMA.W115.SimplePart
namespace OMA.W115.SimplePart
theorem roots_insert {z p:ℕ} (C: OMA.W115.SimplePart z) (hp: p ∈ C.primes)
    (P: Finset ℕ) (hP: ∀ q, q ∈ P ↔ q ∈ C.primes ∧ q < p) :
    roots (insert p P) = insert p (roots P \ children z p) := by
  have hp_prime := C.elementary p hp
  have hpnew: p ∈ roots (insert p P) := by
    apply mem_filter.mpr
    refine ⟨mem_insert_self p P, ?_⟩
    intro s hs hd
    rcases mem_insert.mp hs with rfl | hs
    · have := OMA.W115.two_mul_le hp_prime.1 hp_prime.2 hp_prime.1 hp_prime.2 hd
      have := hp_prime.1.two_le
      omega
    · obtain ⟨hs', hsp⟩ := (hP s).mp hs
      have hps := C.elementary s hs'
      have := OMA.W115.two_mul_le hp_prime.1 hp_prime.2 hps.1 hps.2 hd
      omega
  ext q
  by_cases hqp: q = p
  · subst q
    exact iff_of_true hpnew (mem_insert_self _ _)
  rw [mem_insert, or_iff_right hqp, mem_sdiff]
  rw [C.children_eq_roots hp P hP]
  constructor
  · intro h
    obtain ⟨hmember, hfree⟩ := mem_filter.mp h
    have hqP: q ∈ P := (mem_insert.mp hmember).resolve_left hqp
    refine ⟨mem_filter.mpr ⟨hqP, fun s hs => hfree s (mem_insert_of_mem hs)⟩, ?_⟩
    exact fun hbad => hfree p (mem_insert_self _ _) (mem_filter.mp hbad).2
  · rintro ⟨hr, hnc⟩
    obtain ⟨hqP, hfree⟩ := mem_filter.mp hr
    apply mem_filter.mpr
    refine ⟨mem_insert_of_mem hqP, ?_⟩
    intro s hs
    rcases mem_insert.mp hs with rfl | hs
    · exact fun hd => hnc (mem_filter.mpr ⟨hr,hd⟩)
    · exact hfree _ hs
end OMA.W115.SimplePart
open Finset
namespace Phantom65537
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L549-L555 (via LTS Wiki)
theorem geom_prefix (r:ℚ) (n:ℕ) :
    (1-r) * ∑ j ∈ range n, r^j = 1-r^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    ring
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L559-L572 (via LTS Wiki)
theorem geom_subset (s: Finset ℕ) {r:ℚ} (hr: 0 ≤ r) (hr1: r < 1) :
    (1-r) * ∑ j ∈ s, r^j ≤ 1 := by
  let n := s.sup id+1
  have hsub: s ⊆ range n := by
    intro j hj
    have h: j ≤ s.sup id := Finset.le_sup (f := id) hj
    exact mem_range.mpr (Nat.lt_succ_of_le h)
  have hsum: ∑ j ∈ s, r^j ≤ ∑ j ∈ range n, r^j :=
    sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => pow_nonneg hr j)
  calc
    _ ≤ (1-r) * ∑ j ∈ range n, r^j :=
      mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hr1.le)
    _ = 1 - r^n := geom_prefix r n
    _ ≤ 1 := sub_le_self _ (pow_nonneg hr n)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L575-L589 (via LTS Wiki)
theorem geometric_charge {ι: Type*} (s: Finset ι) (index: ι → ℕ)
    (inj: Set.InjOn index (↑s: Set ι)) (loss: ι → ℚ) {c r:ℚ}
    (hc: 0 ≤ c) (hr: 0 ≤ r) (hr1: r < 1)
    (bound: ∀ x ∈ s, loss x ≤ c * r^(index x)) :
    (1-r) * ∑ x ∈ s, loss x ≤ c := by
  classical
  have hs: ∑ x ∈ s, loss x ≤ c * ∑ j ∈ s.image index, r^j := by
    rw [sum_image inj, mul_sum]
    exact sum_le_sum bound
  calc
    _ ≤ (1-r)*(c * ∑ j ∈ s.image index, r^j) :=
      mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hr1.le)
    _ = c*((1-r) * ∑ j ∈ s.image index, r^j) := by ring
    _ ≤ c*1 := mul_le_mul_of_nonneg_left (geom_subset _ hr hr1) hc
    _ = c := mul_one _
end Phantom65537
open Finset
namespace Phantom65537
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L599-L639 (via LTS Wiki)
theorem dyadic_row (s: Finset ℕ) (exp: ℕ → ℕ) {M c:ℚ} (hM: 0 < M)
    (hc: 0 < c) (above: ∀ x ∈ s, M ≤ (x:ℚ)+1)
    (shape: ∀ x ∈ s, (x:ℚ)+1 = c*2^(exp x)) :
    ∑ x ∈ s, 2/((x:ℚ)+1) ≤ 4/M := by
  classical
  by_cases ne: s.Nonempty
  · let exps := s.image exp
    have he: exps.Nonempty := ne.image exp
    let b := exps.min' he
    have ble (x:ℕ) (hx: x ∈ s): b ≤ exp x :=
      exps.min'_le _ (mem_image_of_mem _ hx)
    have hmem: b ∈ exps := exps.min'_mem he
    obtain ⟨x₀,hx₀,hb⟩ := mem_image.mp hmem
    have hbase: M ≤ c*2^b := by
      simpa [shape _ hx₀, hb] using above x₀ hx₀
    have hexp: Set.InjOn (fun x => exp x-b) (↑s: Set ℕ) := by
      intro x hx y hy hxy
      have hb₁ := ble x hx
      have hb₂ := ble y hy
      have ee: exp x = exp y := by
        change exp x - b = exp y - b at hxy
        omega
      have h: (x:ℚ)+1 = (y:ℚ)+1 := by rw [shape x hx,shape y hy,ee]
      exact_mod_cast (add_right_cancel h: (x:ℚ) = y)
    have major (x:ℕ) (hx: x ∈ s) :
        2/((x:ℚ)+1) ≤ (2/(c*2^b))*(1/2:ℚ)^(exp x-b) := by
      apply le_of_eq
      have eqp: (2:ℚ)^(exp x) = 2^b*2^(exp x-b) := by
        rw [← pow_add, Nat.add_sub_of_le (ble x hx)]
      rw [shape x hx, eqp, div_pow, one_pow]
      ring
    have hc2: 0 < c*2^b := mul_pos hc (pow_pos (by decide) _)
    have bound := geometric_charge s (fun x => exp x-b) hexp
      (fun x => 2/((x:ℚ)+1)) (le_of_lt (div_pos (by decide) hc2))
      (r := (1/2:ℚ)) (by norm_num) (by norm_num) major
    have hdiv: 2/(c*2^b) ≤ 2/M := (div_le_div_iff₀ hc2 hM).2 (by linarith)
    have h4: (4:ℚ)/M = 2*(2/M) := by ring
    rw [h4]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne, sum_empty]
    exact div_nonneg (by decide) hM.le
end Phantom65537
open Finset
namespace Phantom65537
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L649-L664 (via LTS Wiki)
theorem geom_rectangle {ι: Type*} (s: Finset ι) (i j: ι → ℕ)
    (inj: Set.InjOn (fun x => (i x,j x)) (s: Set ι))
    {r t:ℚ} (hr: 0 ≤ r) (ht: 0 ≤ t) :
    ∑ x ∈ s, r^(i x)*t^(j x) ≤
    (∑ b ∈ s.image i, r^b)*(∑ c ∈ s.image j, t^c) := by
  classical
  let ij := fun x => (i x,j x)
  have hs: s.image ij ⊆ (s.image i) ×ˢ (s.image j) := by
    intro p hp
    rcases mem_image.mp hp with ⟨x,hx,rfl⟩
    exact mem_product.mpr ⟨mem_image_of_mem i hx, mem_image_of_mem j hx⟩
  calc
    _ = ∑ p ∈ s.image ij, r^p.1*t^p.2 := (sum_image (f := fun p => r^p.1*t^p.2) inj).symm
    _ ≤ ∑ p ∈ (s.image i) ×ˢ (s.image j), r^p.1*t^p.2 :=
      sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => mul_nonneg (pow_nonneg hr _) (pow_nonneg ht _))
    _ = _ := by rw [sum_product (s.image i) (s.image j) (fun p => r^p.1*t^p.2), sum_mul_sum]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L668-L722 (via LTS Wiki)
theorem phantom_high_weights {ι: Type*} (s: Finset ι) (b j: ι → ℕ)
    (inj: Set.InjOn (fun x => (b x,j x)) (s: Set ι))
    (hb: ∀ x ∈ s, 1 ≤ b x) (hj: ∀ x ∈ s, 2 ≤ j x)
    (z:ℚ) (hz: 2 ≤ z) :
    (∑ x ∈ s, 2/((2:ℚ)^(b x)*z^(j x))) ≤ 2/(z*(z-1)) := by
  classical
  let B := fun x => b x - 1
  let J := fun x => j x - 2
  let R := (1/2:ℚ)
  let T := 1/z
  have hzpos: 0 < z := by linarith
  have ht: 0 ≤ T := one_div_nonneg.mpr hzpos.le
  have ht1: T < 1 := (div_lt_iff₀ hzpos).2 (by linarith)
  have hbi: Set.InjOn (fun x => (B x,J x)) (s: Set ι) := by
    intro x hx y hy eq
    apply inj hx hy
    have e1 := congrArg Prod.fst eq
    have e2 := congrArg Prod.snd eq
    dsimp [B,J] at e1 e2
    have h1 := hb x hx; have h2 := hb y hy
    have h3 := hj x hx; have h4 := hj y hy
    exact Prod.ext (by change b x = b y; omega) (by change j x = j y; omega)
  let X := ∑ h ∈ s.image B, R^h
  let Y := ∑ h ∈ s.image J, T^h
  have hx: X ≤ 2 := by
    have h := geom_subset (s.image B) (r:=R) (by norm_num [R]) (by norm_num [R])
    dsimp [X,R] at *
    linarith
  have hy0: 0 ≤ Y := sum_nonneg (fun _ _ => pow_nonneg ht _)
  have hy: Y ≤ z/(z-1) := by
    have h := geom_subset (s.image J) ht ht1
    change (1-1/z)*Y ≤ 1 at h
    apply (le_div_iff₀ (by linarith: 0 < z-1)).mpr
    have h' := mul_le_mul_of_nonneg_left h hzpos.le
    have e: z*(1-1/z) = z-1 := by field_simp [hzpos.ne']
    calc
      Y*(z-1) = z*((1-1/z)*Y) := by rw [←mul_assoc,e]; ring
      _ ≤ _ := by simpa using h'
  have hrect := geom_rectangle s B J hbi (r:=R) (t:=T) (by norm_num [R]) ht
  change _ ≤ X*Y at hrect
  have hbound: (∑ x ∈ s, R^(B x) * T^(J x)) ≤ 2*(z/(z-1)) :=
    hrect.trans ((mul_le_mul_of_nonneg_right hx hy0).trans (mul_le_mul_of_nonneg_left hy (by norm_num)))
  have heq: ∀ x ∈ s, 2/((2:ℚ)^(b x)*z^(j x)) =
      (1/z^2)*(R^(B x)*T^(J x)) := by
    intro x hx
    have e1: B x+1 = b x := Nat.sub_add_cancel (hb _ hx)
    have e2: J x+2 = j x := Nat.sub_add_cancel (hj _ hx)
    conv_lhs => rw [←e1,←e2,pow_add,pow_add]
    dsimp only [R,T]
    rw [one_div_pow,one_div_pow]
    field_simp [hzpos.ne']
  calc
    _ = (1/z^2)*(∑ x ∈ s, R^(B x)*T^(J x)) := by rw [mul_sum]; exact sum_congr rfl heq
    _ ≤ (1/z^2)*(2*(z/(z-1))) := mul_le_mul_of_nonneg_left hbound (one_div_nonneg.mpr (sq_nonneg _))
    _ = _ := by field_simp [hzpos.ne', (show 0 < z-1 by linarith).ne']
end Phantom65537
namespace Phantom65537
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L736-L769 (via LTS Wiki)
theorem low_rows (b j: ℕ → ℕ) {M z:ℚ} (hM: 0 < M) (hz: 0 < z)
    (J:ℕ) (F: Finset ℕ)
    (above: ∀ x ∈ F, M ≤ (x:ℚ)+1)
    (shape: ∀ x ∈ F, (x:ℚ)+1 = (2:ℚ)^(b x) * z^(j x))
    (low: ∀ x ∈ F, j x < J) :
    ∑ x ∈ F, 2/((x:ℚ)+1) ≤ (J:ℚ)*(4 / M) := by
  classical
  induction J generalizing F with
  | zero =>
    have ee: F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => by
      have := low x hx
      omega)
    simp [ee]
  | succ J ih =>
    let A := F.filter (fun x => j x = J)
    let B := F.filter (fun x => j x ≠ J)
    have fa (x:ℕ) (hx: x ∈ A) := (mem_filter.mp hx).1
    have fb (x:ℕ) (hx: x ∈ B) := (mem_filter.mp hx).1
    have hA: ∑ x ∈ A, 2/((x:ℚ)+1) ≤ 4 / M := by
      apply dyadic_row A b hM (c := z ^ J) (pow_pos hz J)
      · exact fun x hx => above x (fa x hx)
      · intro x hx
        rw [shape x (fa x hx), (show j x = J from (mem_filter.mp hx).2), mul_comm]
    have hB: ∑ x ∈ B, 2/((x:ℚ)+1) ≤ (J:ℚ)*(4 / M) := by
      apply ih B (fun x hx => above x (fb x hx)) (fun x hx => shape x (fb x hx))
      intro x hx
      have hs := low x (fb x hx)
      have hd: j x ≠ J := (mem_filter.mp hx).2
      omega
    have part: (∑ x ∈ A, 2/((x:ℚ)+1)) +
        ∑ x ∈ B, 2/((x:ℚ)+1) = ∑ x ∈ F, 2/((x:ℚ)+1) :=
      sum_filter_add_sum_filter_not ..
    rw [←part, Nat.cast_succ]
    linarith only [hA,hB]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L772-L820 (via LTS Wiki)
theorem high_rows (b j: ℕ → ℕ) {M z:ℚ} (hm: 0 < M) (hz: 2 ≤ z)
    (t:ℕ) (F: Finset ℕ) (hmz: 2 * M ≤ z^(t+2))
    (shape: ∀ x ∈ F, (x:ℚ)+1 = (2:ℚ)^(b x) * z^(j x))
    (hb: ∀ x ∈ F, 1 ≤ b x) (hj: ∀ x ∈ F, t+2 ≤ j x) :
    ∑ x ∈ F, 2/((x:ℚ)+1) ≤ 4 / M := by
  classical
  have hz0: 0 < z := by linarith
  have hp: 0 < z ^ t := pow_pos hz0 _
  have hpos: 0 < z*(z - 1) := mul_pos hz0 (by linarith)
  let k := fun x => j x - t
  have hk: ∀ x ∈ F, 2 ≤ k x := by
    intro x hx
    dsimp only [k]
    have := hj x hx
    omega
  have addk (x:ℕ) (hx: x ∈ F): k x + t = j x := by
    dsimp only [k]
    have := hj x hx
    omega
  have inj: Set.InjOn (fun x => (b x, k x)) (F: Set ℕ) := by
    intro x hx y hy hxy
    have eb: b x = b y := congrArg Prod.fst hxy
    have ek: k x = k y := congrArg Prod.snd hxy
    have ej: j x = j y := by rw [←addk x hx, ←addk y hy, ek]
    have heq: (x:ℚ)+1 = (y:ℚ)+1 := by
      rw [shape x hx, shape y hy, eb, ej]
    exact_mod_cast (add_right_cancel heq: (x:ℚ) = y)
  have scale (x:ℕ) (hx: x ∈ F) :
      (2/((x:ℚ)+1)) * z ^ t = 2/((2:ℚ)^(b x) * z^(k x)) := by
    rw [shape x hx, ←addk x hx, pow_add]
    have h2: (2:ℚ)^(b x) ≠ 0 := by positivity
    have hk0: z^(k x) ≠ 0 := (pow_pos hz0 _).ne'
    field_simp [h2,hk0,hp.ne']
  have hsum: (∑ x ∈ F, 2/((x:ℚ)+1)) * z ^ t ≤ 2/(z*(z - 1)) := by
    rw [sum_mul]
    calc
      _ = ∑ x ∈ F, 2/((2:ℚ)^(b x) * z^(k x)) := sum_congr rfl scale
      _ ≤ _ := phantom_high_weights F b k inj hb hk z hz
  calc
    _ ≤ (2/(z*(z - 1))) / z ^ t := (le_div_iff₀ hp).2 hsum
    _ ≤ 4 / M := by
      rw [div_div]
      apply (div_le_div_iff₀ (mul_pos hpos hp) hm).mpr
      have base: z^2 ≤ 4*(z*(z - 1)) := by nlinarith [sq_nonneg (z - 2)]
      calc
        2 * M ≤ z^(t+2) := hmz
        _ = z^2 * z ^ t := by rw [pow_add]; ring
        _ ≤ (4*(z*(z - 1))) * z ^ t := mul_le_mul_of_nonneg_right base hp.le
        _ = _ := by ring
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L823-L845 (via LTS Wiki)
theorem phantom_rows (F: Finset ℕ) (b j: ℕ → ℕ) {M z:ℚ}
    (hm: 0 < M) (hz: 2 ≤ z) (t:ℕ) (hmz: 2 * M ≤ z^(t+2))
    (above: ∀ x ∈ F, M ≤ (x:ℚ)+1)
    (shape: ∀ x ∈ F, (x:ℚ)+1 = (2:ℚ)^(b x) * z^(j x))
    (hb: ∀ x ∈ F, 1 ≤ b x) :
    ∑ x ∈ F, 2/((x:ℚ)+1) ≤ (4*(t:ℚ)+12) / M := by
  classical
  let A := F.filter (fun x => j x < t+2)
  let B := F.filter (fun x => ¬j x < t+2)
  have fa (x:ℕ) (hx: x ∈ A) := (mem_filter.mp hx).1
  have fb (x:ℕ) (hx: x ∈ B) := (mem_filter.mp hx).1
  have a := low_rows b j hm (by linarith: 0 < z) (t+2) A
    (fun x hx => above x (fa x hx)) (fun x hx => shape x (fa x hx))
    (fun _ hx => (mem_filter.mp hx).2)
  have bnd := high_rows b j hm hz t B hmz (fun x hx => shape x (fb x hx))
    (fun x hx => hb x (fb x hx)) (fun _ hx => le_of_not_gt (mem_filter.mp hx).2)
  have part: (∑ x ∈ A, 2/((x:ℚ)+1)) +
        ∑ x ∈ B, 2/((x:ℚ)+1) = ∑ x ∈ F, 2/((x:ℚ)+1) :=
    sum_filter_add_sum_filter_not ..
  rw [←part]
  calc
    _ ≤ ((t+2:ℕ):ℚ)*(4 / M)+4 / M := add_le_add a bnd
    _ = _ := by push_cast; ring
end Phantom65537
namespace W115Phantom
def z: Nat := 65537
structure Window where
  loN: Nat
  loD: Nat
  hiN: Nat
  hiD: Nat
  capTwo: Nat := 0
def badPrefix (w: Window) (n d: Nat): Bool :=
  decide (2*d ≤ n ∨ w.hiN*d < w.hiD*n ∨ (0 < w.capTwo ∧ 2^(w.capTwo+1) ∣ n))
def rowCount (h: Nat): Nat := if h ≤ z^2 then 2 else if h ≤ z^3 then 3 else 8
def subproducts: List Nat → List Nat
  | [] => [1]
  | r :: rs => let ds := subproducts rs; ds ++ ds.map (r * ·)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L885-L889 (via LTS Wiki)
def boundedProducts (h: Nat): List Nat → List Nat
  | [] => [1]
  | r :: rs =>
    let ds := boundedProducts h rs
    ds ++ (ds.filter (fun d => decide (2*r*d ≤ h))).map (r * ·)
def tailOK (w: Window) (roots: List Nat) (num den l: Nat): Bool :=
  let M := l-1
  (List.range 7).any fun t =>
    let k := 2 * roots.length+(4*t+12)
    decide (k < M ∧ 2*M ≤ z^(t+2) ∧ num*M*w.loD < den*(M-k)*w.loN)
def takeRoots (roots: List Nat) (x: Nat): List Nat :=
  roots.filter (fun r => decide ((x+1) % r ≠ 0)) ++ [x]
end W115Phantom
namespace W115Phantom
theorem boundedProducts_complete {h d: Nat} (rs: List Nat)
    (hd: d ∈ subproducts rs) (bound: 2*d ≤ h) (dp: 0 < d): d ∈ boundedProducts h rs := by
  induction rs generalizing d with
  | nil => simpa only [subproducts, boundedProducts] using hd
  | cons r rs ih =>
    simp only [subproducts, List.mem_append, List.mem_map] at hd
    simp only [boundedProducts, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
    rcases hd with a | ⟨s,hs,rfl⟩
    · exact Or.inl (ih a bound dp)
    · have rp: 0 < r := Nat.pos_of_mul_pos_right dp
      have sp: 0 < s := Nat.pos_of_mul_pos_left dp
      have sb: 2*s ≤ h := le_trans (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left s rp)) bound
      exact Or.inr ⟨s,⟨ih hs sb sp, by simpa only [Nat.mul_assoc] using bound⟩,rfl⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L999-L1010 (via LTS Wiki)
structure Model (w: Window) (Inv: List Nat → Nat → Nat → Nat → Prop): Prop where
  abundantPrefix: ∀ {rs n d l}, Inv rs n d l → badPrefix w n d = true → False
  tail: ∀ {rs n d l}, Inv rs n d l → tailOK w rs n d l = true → False
  step: ∀ {rs n d l}, Inv rs n d l →
    Inv (takeRoots rs l) (n*(l+1)) (d*l) (l+1) ∨ Inv rs n d (l+1)
  next: ∀ {rs n d l h}, Inv rs n d l → l ≤ h →
    Inv rs n d h ∨ ∃ y b j d0, y.Prime ∧ y ≠ z ∧ l ≤ y ∧ y < h ∧
      d0 ∈ subproducts rs ∧ 0 < d0 ∧ 0 < b ∧ y+1 = 2^b*z^j*d0 ∧
        Inv (takeRoots rs y) (n*(y+1)) (d*y) (y+1)
  advance: ∀ {rs n d l h}, Inv rs n d l → l ≤ h →
    Inv rs n d h ∨ ∃ y b j d0, y.Prime ∧ y ≠ z ∧ l ≤ y ∧ y < h ∧
      d0 ∈ subproducts rs ∧ 0 < d0 ∧ 0 < b ∧ y+1 = 2^b*z^j*d0
end W115Phantom
open Finset
namespace OMA.W115.SimplePart
def primesBelow (C: OMA.W115.SimplePart 65537) (l:ℕ): Finset ℕ :=
  C.primes.filter (· < l)
structure State (C: OMA.W115.SimplePart 65537) (rs: List ℕ) (n d l:ℕ): Prop where
  nodup: rs.Nodup
  rootset: rs.toFinset = roots (primesBelow C l)
  num: n = ∏ p ∈ primesBelow C l, (p+1)
  den: d = ∏ p ∈ primesBelow C l, p
end OMA.W115.SimplePart
namespace OMA.W115.SimplePart
theorem state_start (C: OMA.W115.SimplePart 65537): State C [] 1 1 3 := by
  have he: primesBelow C 3 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hs, hl⟩ := mem_filter.mp hp
    obtain ⟨hpp,hne⟩ := C.elementary p hs
    have := hpp.two_le
    omega
  constructor <;> simp [he,roots]
structure Fits (C: OMA.W115.SimplePart 65537) (w: W115Phantom.Window): Prop where
  lower: w.loN*(∏ p ∈ C.primes, p) ≤ w.loD*(∏ p ∈ C.primes, (p+1))
  upper: w.hiD*(∏ p ∈ C.primes, (p+1)) ≤ w.hiN*(∏ p ∈ C.primes, p)
  belowTwo: (∏ p ∈ C.primes, (p+1)) < 2*(∏ p ∈ C.primes, p)
  cap: ∀ P: Finset ℕ, P ⊆ C.primes → 0 < w.capTwo →
    ¬ 2^(w.capTwo+1) ∣ ∏ p ∈ P, (p+1)
theorem state_over {C: OMA.W115.SimplePart 65537} {rs: List ℕ} {n d l:ℕ}
    {w: W115Phantom.Window} (fit: Fits C w)
    (s: State C rs n d l) (bad: W115Phantom.badPrefix w n d = true): False := by
  have hw := fit.belowTwo
  let P := primesBelow C l
  let T := C.primes \ P
  have hP: P ⊆ C.primes := filter_subset _ _
  have hd: (∏ q ∈ T, q) * d = ∏ q ∈ C.primes, q := by
    rw [s.den]
    exact prod_sdiff hP
  have hn: (∏ q ∈ T, (q+1)) * n = ∏ q ∈ C.primes, (q+1) := by
    rw [s.num]
    exact prod_sdiff hP
  have hT: (∏ q ∈ T, q) ≤ ∏ q ∈ T, (q+1) :=
    prod_le_prod' fun q _ => Nat.le_succ q
  have casesBad: 2*d ≤ n ∨ w.hiN*d < w.hiD*n ∨
      (0 < w.capTwo ∧ 2^(w.capTwo+1) ∣ n) := of_decide_eq_true bad
  rcases casesBad with h | h | ⟨cap,hdvd⟩
  · apply (Nat.not_le_of_lt hw)
    rw [← hd, ← hn]
    calc
      2*((∏ q ∈ T, q) * d) = (∏ q ∈ T, q)*(2*d) := by ring
      _ ≤ _ := Nat.mul_le_mul hT h
  · apply (Nat.not_lt_of_ge fit.upper)
    have pos: 0 < ∏ q ∈ T, q :=
      prod_pos (fun q hq => (C.elementary q (mem_sdiff.mp hq).1).1.pos)
    rw [← hd, ← hn]
    calc
      w.hiN*((∏ q ∈ T, q) * d) = (∏ q ∈ T, q)*(w.hiN*d) := by ring
      _ < (∏ q ∈ T, q)*(w.hiD*n) := Nat.mul_lt_mul_of_pos_left h pos
      _ ≤ (∏ q ∈ T, (q+1))*(w.hiD*n) := Nat.mul_le_mul_right _ hT
      _ = _ := by ring
  · exact fit.cap P hP cap (s.num ▸ hdvd)
theorem prefix_stable {C: OMA.W115.SimplePart 65537} {l h:ℕ}
    (hlh: l ≤ h) (hgap: ∀ q ∈ C.primes, l ≤ q → q < h → False) :
    primesBelow C l = primesBelow C h := by
  ext q
  simp only [primesBelow, mem_filter]
  constructor
  · rintro ⟨hq, hlt⟩
    exact ⟨hq, by omega⟩
  · rintro ⟨hq, hlt⟩
    refine ⟨hq, ?_⟩
    by_contra! hge
    exact hgap q hq hge hlt
theorem state_stable {C: OMA.W115.SimplePart 65537} {rs n d l h}
    (s: State C rs n d l) (heq: primesBelow C l = primesBelow C h): State C rs n d h :=
  ⟨s.nodup, heq ▸ s.rootset, heq ▸ s.num, heq ▸ s.den⟩
theorem state_take {C: OMA.W115.SimplePart 65537} {rs n d l}
    (s: State C rs n d l) (hl: l ∈ C.primes) :
    State C (W115Phantom.takeRoots rs l) (n*(l+1)) (d*l) (l+1) := by
  have fresh: l ∉ primesBelow C l := by simp [primesBelow]
  have next: primesBelow C (l+1) = insert l (primesBelow C l) := by
    ext q
    simp only [primesBelow, mem_filter, mem_insert]
    constructor
    · rintro ⟨hq, hn⟩
      by_cases he: q = l
      · exact Or.inl he
      · exact Or.inr ⟨hq, by omega⟩
    · rintro (rfl | ⟨hq,hle⟩)
      · exact ⟨hl,by omega⟩
      · exact ⟨hq,by omega⟩
  have spec: ∀ q, q ∈ primesBelow C l ↔ q ∈ C.primes ∧ q < l :=
    fun _ => mem_filter
  have noRoot: l ∉ rs := by
    intro hr
    have hm: l ∈ rs.toFinset := List.mem_toFinset.mpr hr
    rw [s.rootset] at hm
    exact fresh (mem_filter.mp hm).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply List.nodup_append_comm.mpr
    simp [List.nodup_cons,noRoot,s.nodup.filter]
  · rw [next, C.roots_insert hl (primesBelow C l) spec, C.children_eq_roots hl (primesBelow C l) spec]
    ext q
    simp only [W115Phantom.takeRoots, List.mem_toFinset, List.mem_append, List.mem_filter,
      decide_eq_true_eq, List.mem_singleton, mem_insert, mem_sdiff, mem_filter]
    have hm: q ∈ rs ↔ q ∈ roots (primesBelow C l) := by
      rw [← s.rootset, List.mem_toFinset]
    rw [hm]
    have hdv: (l+1) % q ≠ 0 ↔ ¬q ∣ l+1 := not_congr Nat.dvd_iff_mod_eq_zero.symm
    rw [hdv]
    tauto
  · rw [next, prod_insert fresh, s.num, Nat.mul_comm]
  · rw [next, prod_insert fresh, s.den, Nat.mul_comm]
theorem state_step {C: OMA.W115.SimplePart 65537} {rs n d l}
    (s: State C rs n d l) :
    State C (W115Phantom.takeRoots rs l) (n*(l+1)) (d*l) (l+1) ∨ State C rs n d (l+1) := by
  by_cases hl: l ∈ C.primes
  · exact Or.inl (state_take s hl)
  · right
    apply state_stable s
    apply prefix_stable (by omega)
    intro q hq hlo hhi
    exact hl ((show q = l by omega) ▸ hq)
theorem prod_mem_subproducts (rs: List ℕ) (D: Finset ℕ) (hD: D ⊆ rs.toFinset) :
    (∏ q ∈ D, q) ∈ W115Phantom.subproducts rs := by
  induction rs generalizing D with
  | nil =>
    have: D = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun q h => by simpa using hD h)
    simp [this,W115Phantom.subproducts]
  | cons r rest ih =>
    by_cases hr: r ∈ D
    · have hsub: D.erase r ⊆ rest.toFinset := by
        intro q hq
        have hrst := hD (mem_of_mem_erase hq)
        simp only [List.toFinset_cons, mem_insert] at hrst
        exact hrst.resolve_left (Finset.ne_of_mem_erase hq)
      rw [← mul_prod_erase D (fun q => q) hr]
      exact List.mem_append_right _ (List.mem_map_of_mem (ih _ hsub))
    · have hsub: D ⊆ rest.toFinset := by
        intro q hq
        have hrst := hD hq
        simp only [List.toFinset_cons, mem_insert] at hrst
        exact hrst.resolve_left (fun he => hr (he ▸ hq))
      exact List.mem_append_left _ (ih _ hsub)
theorem state_next {C: OMA.W115.SimplePart 65537} {rs n d l h}
    (s: State C rs n d l) (hlh: l ≤ h) :
    State C rs n d h ∨ ∃ y b j d0, y.Prime ∧ y ≠ W115Phantom.z ∧ l ≤ y ∧ y < h ∧
      d0 ∈ W115Phantom.subproducts rs ∧ 0 < d0 ∧ 0 < b ∧ y+1 = 2^b*W115Phantom.z^j*d0 ∧
      State C (W115Phantom.takeRoots rs y) (n*(y+1)) (d*y) (y+1) := by
  classical
  by_cases hp: ∃ y, y ∈ C.primes ∧ l ≤ y ∧ y < h
  · right
    let y := Nat.find hp
    obtain ⟨hy, hlo, hhi⟩ := Nat.find_spec hp
    have same: primesBelow C l = primesBelow C y := by
      apply prefix_stable hlo
      intro q hq lo hi
      exact (Nat.find_min hp hi) ⟨hq,lo,hi.trans hhi⟩
    have children_sub: children 65537 y ⊆ rs.toFinset := by
      rw [s.rootset, same, C.children_eq_roots hy (primesBelow C y) (fun _ => mem_filter)]
      exact filter_subset _ _
    obtain ⟨bpos, eqn⟩ := C.factor_children (by decide) hy
    refine ⟨y,_,_,_,(C.elementary y hy).1,fun eq => C.disjoint (Eq.mp (congrArg (fun t: ℕ => t ∈ C.primes) eq) hy),hlo,hhi,
      prod_mem_subproducts rs _ children_sub,?_,bpos,eqn,state_take (state_stable s same) hy⟩
    exact Nat.pos_of_ne_zero <| prod_ne_zero_iff.mpr fun q hq =>
      (C.elementary q (C.child_spec hy hq).1).1.ne_zero
  · left
    exact state_stable s (prefix_stable hlh (fun q hq lo hi => hp ⟨q,hq,lo,hi⟩))
theorem state_advance {C: OMA.W115.SimplePart 65537} {rs n d l h}
    (s: State C rs n d l) (hlh: l ≤ h) :
    State C rs n d h ∨ ∃ y b j d0, y.Prime ∧ y ≠ W115Phantom.z ∧ l ≤ y ∧ y < h ∧
      d0 ∈ W115Phantom.subproducts rs ∧ 0 < d0 ∧ 0 < b ∧ y+1 = 2^b*W115Phantom.z^j*d0 := by
  rcases state_next s hlh with stop | ⟨y,b,j,d0,hp,hz,lo,hi,mem,pos,bp,shape,_⟩
  · exact Or.inl stop
  · exact Or.inr ⟨y,b,j,d0,hp,hz,lo,hi,mem,pos,bp,shape⟩
end OMA.W115.SimplePart
namespace Phantom65537
private def h (p:ℕ): ℚ := (p+1:ℚ)/(p-1:ℚ)
private def g (p:ℕ): ℚ := (p:ℚ)/(p-1:ℚ)
private theorem h_pos {x:ℕ} (hx: 1 < x): 0 < h x := by
  have hx': (1:ℚ) < x := by exact_mod_cast hx
  exact div_pos (by linarith) (by linarith)
private theorem g_one {x:ℕ} (hx: 1 < x): 1 ≤ g x := by
  have hx': (1:ℚ) < x := by exact_mod_cast hx
  apply (le_div_iff₀ (by linarith: 0 < (x:ℚ)-1)).2
  linarith
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L1219-L1261 (via LTS Wiki)
theorem forest_ratio_bound (vertices internal: Finset ℕ)
    (sub: internal ⊆ vertices) (child: ℕ → ℕ)
    (mem: ∀ x ∈ internal, child x ∈ vertices)
    (unique: Set.InjOn child (↑internal: Set ℕ))
    (large: ∀ x ∈ vertices, 1 < x)
    (grow: ∀ x ∈ internal, 2 * child x ≤ x+1) :
    ∏ x ∈ vertices, (1+1/(x:ℚ)) ≤
      ∏ x ∈ vertices \ internal, ((x+1:ℚ)/(x-1:ℚ)) := by
  classical
  change _ ≤ ∏ x ∈ vertices \ internal, h x
  have split: ∀ x ∈ vertices, (1+1/(x:ℚ)) = h x / g x := by
    intro x hx
    have hx': (1:ℚ) < x := by exact_mod_cast large x hx
    have ha: (x:ℚ) ≠ 0 := by linarith
    have hb: (x:ℚ)-1 ≠ 0 := by linarith
    dsimp [h, g]
    field_simp
  have step (x:ℕ) (hx: x ∈ internal): h x ≤ g (child x) := by
    have hx': (1:ℚ) < x := by exact_mod_cast large x (sub hx)
    have hy': (1:ℚ) < child x := by exact_mod_cast large _ (mem _ hx)
    have rel: (2:ℚ)*child x ≤ (x:ℚ)+1 := by exact_mod_cast grow _ hx
    apply (div_le_div_iff₀ (by linarith: 0 < (x:ℚ)-1)
      (by linarith: 0 < (child x:ℚ)-1)).2
    nlinarith
  have img: internal.image child ⊆ vertices := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem _ hx
  have charge: ∏ x ∈ internal, h x ≤ ∏ x ∈ vertices, g x := by
    calc
      _ ≤ ∏ x ∈ internal, g (child x) :=
        prod_le_prod (fun x hx => (h_pos (large x (sub hx))).le) step
      _ = ∏ y ∈ internal.image child, g y := (prod_image unique).symm
      _ ≤ _ := prod_le_prod_of_subset_of_one_le img
        (fun x hx => le_trans (by decide) (g_one (large x (img hx))))
        (fun x hx _ => g_one (large x hx))
  rw [prod_congr rfl split, prod_div_distrib,
    div_le_iff₀ (prod_pos fun x hx => lt_of_lt_of_le (by decide) (g_one (large x hx)))]
  calc
    _ = (∏ x ∈ vertices \ internal, h x) * ∏ x ∈ internal, h x :=
      (prod_sdiff sub).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left charge
      (prod_nonneg fun x hx => (h_pos (large x (mem_sdiff.mp hx).1)).le)
end Phantom65537
open scoped BigOperators
namespace Phantom65537
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L1271-L1285 (via LTS Wiki)
theorem product_losses {ι: Type*} (s: Finset ι) (u: ι → ℚ)
    (hu: ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1) :
    1 - ∑ i ∈ s, u i ≤ ∏ i ∈ s, (1 - u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h₁ := hu a (mem_insert_self a s)
    have h₂ := fun i (hi: i ∈ s) => hu i (mem_insert_of_mem hi)
    have hs: 0 ≤ ∑ i ∈ s, u i := sum_nonneg fun i hi => (h₂ i hi).1
    rw [sum_insert ha, prod_insert ha]
    calc
      _ ≤ (1 - u a)*(1 - ∑ i ∈ s, u i) := by
        nlinarith [mul_nonneg h₁.1 hs]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih h₂) (sub_nonneg.mpr h₁.2)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L1288-L1291 (via LTS Wiki)
theorem ordinary_loss {M q:ℚ} (hM: 0 < M) (hq: M < q) :
    2/(q+1) ≤ 2/M := by
  apply (div_le_div_iff₀ (by linarith) hM).2
  linarith
end Phantom65537
namespace OMA.W115.SimplePart
def internals (z:ℕ) (X: Finset ℕ): Finset ℕ :=
  X.filter fun x => ((children z x) ∩ X).Nonempty
def bottoms (z:ℕ) (X: Finset ℕ): Finset ℕ := X \ internals z X
def charged (z:ℕ) (X: Finset ℕ): Finset ℕ :=
  (bottoms z X).filter fun x => (children z x).Nonempty
private def pick (s: Finset ℕ): ℕ := if h: s.Nonempty then s.min' h else 0
private theorem pick_mem {s: Finset ℕ} (hs: s.Nonempty): pick s ∈ s := by
  simpa only [pick, dif_pos hs] using s.min'_mem hs
private theorem child_inj {z:ℕ} (C: OMA.W115.SimplePart z) {S: Finset ℕ}
    (sub: S ⊆ C.primes) (f: ℕ → ℕ) (choice: ∀ x ∈ S, f x ∈ children z x) :
    Set.InjOn f (↑S: Set ℕ) := by
  intro x hx y hy he
  have a := C.child_spec (sub hx) (choice x hx)
  have b := C.child_spec (sub hy) (choice y hy)
  have hq := C.elementary (f x) a.1
  have hqz: f x ≠ z := by
    intro eq
    exact C.disjoint (eq ▸ a.1)
  exact C.unique_parent hq.1 hq.2 hqz (sub hx) (sub hy) a.2.2.1 (he ▸ b.2.2.1)
theorem remainder_product {z:ℕ} (C: OMA.W115.SimplePart z) (X: Finset ℕ)
    (sub: X ⊆ C.primes) :
    ∏ x ∈ X, (1+1/(x:ℚ)) ≤ ∏ x ∈ bottoms z X, ((x+1:ℚ)/(x-1:ℚ)) := by
  let f := fun x => pick ((children z x) ∩ X)
  have hi: internals z X ⊆ X := filter_subset _ _
  have choice (x:ℕ) (hx: x ∈ internals z X): f x ∈ children z x ∩ X :=
    pick_mem (mem_filter.mp hx).2
  apply Phantom65537.forest_ratio_bound X (internals z X) hi f
  · exact fun x hx => (mem_inter.mp (choice x hx)).2
  · exact C.child_inj (hi.trans sub) f (fun x hx => (mem_inter.mp (choice x hx)).1)
  · exact fun x hx => (C.elementary _ (sub hx)).1.one_lt
  · intro x hx
    have a := C.child_spec (sub (hi hx)) (mem_inter.mp (choice x hx)).1
    have q := C.elementary (f x) a.1
    have p := C.elementary x (sub (hi hx))
    exact OMA.W115.two_mul_le q.1 q.2 p.1 p.2 a.2.2.1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L1339-L1365 (via LTS Wiki)
theorem charged_card {z:ℕ} (C: OMA.W115.SimplePart z) (P: Finset ℕ)
    (hp: P ⊆ C.primes): (charged z (C.primes \ P)).card ≤ (roots P).card := by
  let X := C.primes \ P
  let S := charged z X
  have parts (x:ℕ) (hx: x ∈ S): x ∈ X ∧ x ∉ internals z X ∧ (children z x).Nonempty := by
    obtain ⟨hb, hn⟩ := mem_filter.mp hx
    exact ⟨(mem_sdiff.mp hb).1,(mem_sdiff.mp hb).2,hn⟩
  have ss: S ⊆ C.primes := fun x hx => (mem_sdiff.mp (parts _ hx).1).1
  let f := fun x => pick (children z x)
  have choice (x:ℕ) (hx: x ∈ S): f x ∈ children z x := pick_mem (parts _ hx).2.2
  apply card_le_card_of_injOn f _ (C.child_inj ss f choice)
  intro x hx
  have hx' := parts x hx
  have a := C.child_spec (ss hx) (choice x hx)
  have hfP: f x ∈ P := by
    by_contra h
    exact hx'.2.1 (mem_filter.mpr ⟨hx'.1, ⟨f x, mem_inter.mpr ⟨choice x hx,
      mem_sdiff.mpr ⟨a.1,h⟩⟩⟩⟩)
  apply mem_filter.mpr
  refine ⟨hfP, ?_⟩
  intro t ht hd
  have q := C.elementary (f x) a.1
  have qz: f x ≠ z := by
    intro e
    exact C.disjoint (by simpa only [← e] using a.1)
  have xt := C.unique_parent q.1 q.2 qz (ss hx) (hp ht) a.2.2.1 hd
  exact (mem_sdiff.mp hx'.1).2 (xt ▸ ht)
theorem phantom_shape {z:ℕ} (C: OMA.W115.SimplePart z) (hz: z ≠ 2)
    {X: Finset ℕ} (sub: X ⊆ C.primes) {x:ℕ}
    (hx: x ∈ bottoms z X \ charged z X) :
    1 ≤ (x+1).factorization 2 ∧
    x+1 = 2^(x+1).factorization 2 * z^(x+1).factorization z := by
  obtain ⟨hb,hu⟩ := mem_sdiff.mp hx
  have hempty: children z x = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    intro hy
    exact hu (mem_filter.mpr ⟨hb, hy⟩)
  simpa [hempty] using C.factor_children hz (sub (mem_sdiff.mp hb).1)
end OMA.W115.SimplePart
open Finset
namespace OMA.W115.SimplePart
theorem remainder_of_phantom_bound (C: OMA.W115.SimplePart 65537) (t:ℕ) (P: Finset ℕ)
    (hp: P ⊆ C.primes) (M:ℚ) (hm: 0 < M)
    (above: ∀x ∈ C.primes \ P, M < (x:ℚ))
    (hk: 2*((roots P).card:ℚ)+(4*(t:ℚ)+12) < M)
    (hphantom: ∑ x ∈ bottoms 65537 (C.primes \ P) \ charged 65537 (C.primes \ P),
      2/((x:ℚ)+1) ≤ (4*(t:ℚ)+12)/M) :
    ∏ x ∈ C.primes \ P, (1+1/(x:ℚ)) ≤ M/(M-(2*((roots P).card:ℚ)+(4*(t:ℚ)+12))) := by
  let X := C.primes \ P
  let B := bottoms 65537 X
  let A := charged 65537 X
  let K: ℚ := 2*((roots P).card:ℚ)+(4*(t:ℚ)+12)
  let loss := fun (x:ℕ) => 2/((x:ℚ)+1)
  have ab: A ⊆ B := filter_subset _ _
  have bx: B ⊆ X := sdiff_subset
  have xs: X ⊆ C.primes := sdiff_subset
  have xgt (x:ℕ) (hx: x ∈ B): (1:ℚ) < x := by
    exact_mod_cast (C.elementary x (xs (bx hx))).1.one_lt
  have hcard: (A.card:ℚ) ≤ (roots P).card := by exact_mod_cast C.charged_card P hp
  have a_sum: ∑ x ∈ A, loss x ≤ 2*((roots P).card:ℚ)/M := by
    calc
      _ ≤ ∑ _x ∈ A, 2/M := sum_le_sum fun x hx =>
        Phantom65537.ordinary_loss hm (above x (bx (ab hx)))
      _ = (A.card:ℚ)*(2/M) := by simp
      _ ≤ (roots P).card*(2/M) := mul_le_mul_of_nonneg_right hcard (div_nonneg (by decide) hm.le)
      _ = _ := by ring
  have bound: ∑ x ∈ B, loss x ≤ K/M := by
    have hsplit := sum_sdiff (f := loss) ab
    change ∑ x ∈ B \ A, loss x ≤ (4*(t:ℚ)+12)/M at hphantom
    rw [←hsplit]
    calc
      _ ≤ (4*(t:ℚ)+12)/M+2*((roots P).card:ℚ)/M := add_le_add hphantom a_sum
      _ = _ := by dsimp [K]; ring
  have hu (x:ℕ) (hx: x ∈ B): 0 ≤ loss x ∧ loss x ≤ 1 := by
    have hx' := xgt x hx
    have hpos: 0 < (x:ℚ)+1 := by linarith
    exact ⟨div_nonneg (by decide) hpos.le, (div_le_iff₀ hpos).mpr (by linarith)⟩
  have lower: 1-K/M ≤ ∏ x ∈ B, (1-loss x) :=
    (sub_le_sub_left bound 1).trans (Phantom65537.product_losses B loss hu)
  have hsafe: 0 < 1-K/M := sub_pos.mpr ((div_lt_iff₀ hm).mpr (by simpa using hk))
  have convert (x:ℕ) (hx: x ∈ B): ((x+1:ℚ)/(x-1:ℚ)) = (1-loss x)⁻¹ := by
    have hx' := xgt x hx
    have h1: (x:ℚ)-1 ≠ 0 := by linarith
    have h2: (x:ℚ)+1 ≠ 0 := by linarith
    dsimp only [loss]
    have eqn: 1-(2:ℚ)/((x:ℚ)+1) = ((x:ℚ)-1)/((x:ℚ)+1) := by
      field_simp
      ring
    rw [eqn, inv_div]
  calc
    _ ≤ ∏ x ∈ B, ((x+1:ℚ)/(x-1:ℚ)) := C.remainder_product X xs
    _ = (∏ x ∈ B, (1-loss x))⁻¹ := by rw [prod_congr rfl convert, prod_inv_distrib]
    _ ≤ (1-K/M)⁻¹ := inv_anti₀ hsafe lower
    _ = M/(M-K) := by
      have eqn: 1-K/M = (M-K)/M := by rw [sub_div,div_self hm.ne']
      rw [eqn,inv_div]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L1442-L1460 (via LTS Wiki)
theorem remainder_bound (C: OMA.W115.SimplePart 65537) (t:ℕ) (P: Finset ℕ)
    (hp: P ⊆ C.primes) (M:ℚ) (hm: 0 < M) (hz: 2*M ≤ (65537:ℚ)^(t+2))
    (above: ∀x ∈ C.primes \ P, M < (x:ℚ)) (hk: 2*((roots P).card:ℚ)+(4*(t:ℚ)+12) < M) :
    ∏ x ∈ C.primes \ P, (1+1/(x:ℚ)) ≤ M/(M-(2*((roots P).card:ℚ)+(4*(t:ℚ)+12))) := by
  apply C.remainder_of_phantom_bound t P hp M hm above hk
  let X := C.primes \ P
  let F := bottoms 65537 X \ charged 65537 X
  have fx: F ⊆ X := fun x h => (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have shape (x:ℕ) (hx: x ∈ F) := C.phantom_shape (by decide) (X := X)
    (show X ⊆ C.primes from sdiff_subset) hx
  apply Phantom65537.phantom_rows F
    (fun x => (x+1).factorization 2) (fun x => (x+1).factorization 65537)
    hm (by norm_num: (2:ℚ) ≤ 65537) t hz
  · intro x hx
    have := above x (fx hx)
    linarith
  · intro x hx
    exact_mod_cast (shape x hx).2
  · exact fun x hx => (shape x hx).1
end OMA.W115.SimplePart
namespace OMA.W115.SimplePart
private theorem ratio_mul_den (S: Finset ℕ) (hS: ∀ p ∈ S, 0 < p) :
    (∏ p ∈ S, (1+1/(p:ℚ)))*((∏ p ∈ S, p:ℕ):ℚ) =
    ((∏ p ∈ S, (p+1):ℕ):ℚ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h := ih (fun p hp => hS p (mem_insert_of_mem hp))
    have hA := hS a (mem_insert_self a s)
    have h0: (a:ℚ) ≠ 0 := by exact_mod_cast hA.ne'
    have h1: (1+1/(a:ℚ)) * a = a+1 := by field_simp
    simp only [prod_insert ha, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc
      _ = ((1+1/(a:ℚ)) * a)*((∏ p ∈ s, (1+1/(p:ℚ)))*((∏ p ∈ s, p:ℕ):ℚ)) := by ring
      _ = _ := by rw [h1, h]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L1482-L1535 (via LTS Wiki)
theorem state_tail {C: OMA.W115.SimplePart 65537}
    {w: W115Phantom.Window} (fit: Fits C w)
    {rs: List ℕ} {n d l:ℕ} (s: State C rs n d l)
    (ok: W115Phantom.tailOK w rs n d l = true): False := by
  let P := primesBelow C l
  let X := C.primes \ P
  let M := l - 1
  obtain ⟨t, _, ht⟩ := List.any_eq_true.mp ok
  let k := 2 * rs.length+(4*t+12)
  have ok': k < M ∧ 2*M ≤ 65537^(t+2) ∧ n*M*w.loD < d*(M-k)*w.loN :=
    of_decide_eq_true ht
  have hroots: (roots P).card = rs.length := by
    rw [← s.rootset]
    exact List.toFinset_card_of_nodup s.nodup
  have kq: 2*((roots P).card:ℚ)+(4*(t:ℚ)+12) = (k:ℚ) := by rw [hroots]; norm_cast
  have hm: 0 < M := by omega
  have hx: ∀ x ∈ X, (M:ℚ) < (x:ℚ) := by
    intro x hx
    obtain ⟨hs, hh⟩ := mem_sdiff.mp hx
    have hxl: l ≤ x := by
      by_contra! h
      exact hh (mem_filter.mpr ⟨hs,h⟩)
    have: M < x := by dsimp [M] at *; omega
    exact_mod_cast this
  have hP: P ⊆ C.primes := filter_subset _ _
  have hR := C.remainder_bound t P hP (M:ℚ) (by exact_mod_cast hm)
    (by exact_mod_cast ok'.2.1) hx (by rw [kq]; exact_mod_cast ok'.1)
  rw [kq] at hR
  have hdiff: 0 < (M:ℚ) - (k:ℚ) := sub_pos.mpr (by exact_mod_cast ok'.1)
  have hR' := (le_div_iff₀ hdiff).mp hR
  let N := ∏ p ∈ X, (p+1)
  let D := ∏ p ∈ X, p
  have hXp: ∀ p ∈ X, 0 < p := by
    intro p hp
    exact (C.elementary p (mem_sdiff.mp hp).1).1.pos
  have hD: 0 < D := prod_pos hXp
  have hDq: 0 < (D:ℚ) := by exact_mod_cast hD
  have htrans: (N:ℚ)*((M:ℚ)-(k:ℚ)) ≤ (D:ℚ)*M := by
    have he: (∏ p ∈ X, (1+1/(p:ℚ)))*(D:ℚ) = (N:ℚ) := ratio_mul_den X hXp
    change (∏ p ∈ X, (1+1/(p:ℚ)))*((M:ℚ) - (k:ℚ)) ≤ (M:ℚ) at hR'
    rw [← he]
    calc
      _ = ((∏ p ∈ X, (1+1/(p:ℚ)))*((M:ℚ) - (k:ℚ))) * D := by ring
      _ ≤ _ := by simpa [mul_comm] using mul_le_mul_of_nonneg_right hR' hDq.le
  have hdiffNat: (N*(M-k):ℕ) ≤ D*M := by
    exact_mod_cast (show (N:ℚ)*((M-k:ℕ):ℚ) ≤ (D:ℚ)*M from by rwa [Nat.cast_sub ok'.1.le])
  have hden: D*d = ∏ p ∈ C.primes, p := by rw [s.den]; exact prod_sdiff hP
  have hnum: N*n = ∏ p ∈ C.primes, (p+1) := by rw [s.num]; exact prod_sdiff hP
  have hw := fit.lower
  rw [← hden, ← hnum] at hw
  have a := Nat.mul_le_mul_right (M-k) hw
  have b := Nat.mul_le_mul_right (w.loD*n) hdiffNat
  have c := Nat.mul_lt_mul_of_pos_right ok'.2.2 hD
  nlinarith only [a,b,c]
end OMA.W115.SimplePart
namespace OMA.W115.SimplePart
theorem complete_model (C: OMA.W115.SimplePart 65537) {w: W115Phantom.Window}
    (fit: Fits C w): W115Phantom.Model w (State C) where
  abundantPrefix := state_over fit
  tail := state_tail fit
  step := state_step
  advance := state_advance
  next := state_next
end OMA.W115.SimplePart
namespace OMA.W115.Windows
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L1554-L1565 (via LTS Wiki)
theorem lower_cut {A Z N D l s:ℕ}
    (balance: (A+1)*(Z+1)*N = 2*A*Z*D)
    (h: l*((A+1)*(Z+1)) ≤ s*(2*A*Z)) :
    l*D ≤ s*N := by
  by_contra! bad
  have hp: 0 < (A+1)*(Z+1) := by positivity
  have hmul: l*D*((A+1)*(Z+1)) ≤ s*N*((A+1)*(Z+1)) := calc
    _ = (l*((A+1)*(Z+1)))*D := by ring
    _ ≤ (s*(2*A*Z))*D := Nat.mul_le_mul_right D h
    _ = s*((A+1)*(Z+1)*N) := by rw [balance]; ring
    _ = _ := by ring
  exact (not_lt_of_ge hmul) (Nat.mul_lt_mul_of_pos_right bad hp)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L1568-L1579 (via LTS Wiki)
theorem upper_cut {A Z N D u s:ℕ}
    (balance: (A+1)*(Z+1)*N = 2*A*Z*D)
    (h: s*(2*A*Z) ≤ u*((A+1)*(Z+1))) :
    s*N ≤ u*D := by
  by_contra! bad
  have hp: 0 < (A+1)*(Z+1) := by positivity
  have hmul: s*N*((A+1)*(Z+1)) ≤ u*D*((A+1)*(Z+1)) := calc
    _ = s*((A+1)*(Z+1)*N) := by ring
    _ = (s*(2*A*Z))*D := by rw [balance]; ring
    _ ≤ (u*((A+1)*(Z+1)))*D := Nat.mul_le_mul_right D h
    _ = _ := by ring
  exact (not_lt_of_ge hmul) (Nat.mul_lt_mul_of_pos_right bad hp)
theorem strict_upper_cut {A Z N D u s:ℕ} (hD: 0 < D)
    (balance: (A+1)*(Z+1)*N = 2*A*Z*D)
    (h: s*(2*A*Z) < u*((A+1)*(Z+1))) :
    s*N < u*D := by
  apply Nat.lt_of_mul_lt_mul_right (a := (A+1)*(Z+1))
  calc
    s*N*((A+1)*(Z+1)) = s*((A+1)*(Z+1)*N) := by ring
    _ = (s*(2*A*Z))*D := by rw [balance]; ring
    _ < (u*((A+1)*(Z+1)))*D := Nat.mul_lt_mul_of_pos_right h hD
    _ = _ := by ring
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L1593-L1595 (via LTS Wiki)
def below (x:ℕ): Option ℕ → Prop
  | none => True
  | some b => x ≤ b
def capNum: Option ℕ → ℕ
  | none => 1
  | some b => b
def capDen: Option ℕ → ℕ
  | none => 1
  | some b => b+1
private theorem axis_upper {x:ℕ} {b: Option ℕ} (hb: below x b) :
    x * capDen b ≤ capNum b*(x+1) := by
  cases b with
  | none => simp [capDen, capNum]
  | some b =>
    change x ≤ b at hb
    change x*(b+1) ≤ b*(x+1)
    nlinarith only [hb]
private theorem capDen_pos (b: Option ℕ): 0 < capDen b := by
  cases b <;> simp [capDen]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L1619-L1637 (via LTS Wiki)
theorem window {A Z N D a z:ℕ} {aCap zCap: Option ℕ}
    (balance: (A+1)*(Z+1)*N = 2*A*Z*D)
    (ha: a ≤ A) (hz: z ≤ Z) (hA: below A aCap) (hZ: below Z zCap) :
    (2*a*z)*D ≤ ((a+1)*(z+1))*N ∧
    (capDen aCap * capDen zCap)*N ≤ (2*capNum aCap*capNum zCap)*D := by
  constructor
  · apply lower_cut balance
    have h1: a*(A+1) ≤ (a+1)*A := by nlinarith only [ha]
    have h2: z*(Z+1) ≤ (z+1)*Z := by nlinarith only [hz]
    calc
      _ = 2*((a*(A+1))*(z*(Z+1))) := by ring
      _ ≤ 2*(((a+1)*A)*((z+1)*Z)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul h1 h2)
      _ = _ := by ring
  · apply upper_cut balance
    calc
      _ = 2*((A*capDen aCap)*(Z*capDen zCap)) := by ring
      _ ≤ 2*((capNum aCap*(A+1))*(capNum zCap*(Z+1))) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul (axis_upper hA) (axis_upper hZ))
      _ = _ := by ring
theorem strict_top {A Z N D:ℕ} {aCap zCap: Option ℕ}
    (balance: (A+1)*(Z+1)*N = 2*A*Z*D) (hD: 0 < D) (ha: 0 < A) (hz: 0 < Z)
    (hA: below A aCap) (hZ: below Z zCap) (openCap: aCap = none ∨ zCap = none) :
    (capDen aCap * capDen zCap)*N < (2*capNum aCap*capNum zCap)*D := by
  apply strict_upper_cut hD balance
  have h: (A*capDen aCap)*(Z*capDen zCap) <
      (capNum aCap*(A+1))*(capNum zCap*(Z+1)) := by
    rcases openCap with rfl | rfl
    · have hs: A * capDen none < capNum none*(A+1) := by simp [capDen, capNum]
      exact lt_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_right hs (Nat.mul_pos hz (capDen_pos zCap)))
        (Nat.mul_le_mul_left _ (axis_upper hZ))
    · have hs: Z * capDen none < capNum none*(Z+1) := by simp [capDen, capNum]
      exact lt_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_left hs (Nat.mul_pos ha (capDen_pos aCap)))
        (Nat.mul_le_mul_right _ (axis_upper hA))
  calc
    _ = 2*((A*capDen aCap)*(Z*capDen zCap)) := by ring
    _ < 2*((capNum aCap*(A+1))*(capNum zCap*(Z+1))) :=
      Nat.mul_lt_mul_of_pos_left h (by decide)
    _ = _ := by ring
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L1666-L1681 (via LTS Wiki)
theorem residue_of_valuation {a:ℕ} (ht: padicValNat 2 a = 4): a % 32 = 16 := by
  have ha0: a ≠ 0 := by
    intro he
    rw [he, padicValNat_zero_right] at ht
    contradiction
  have hd: (2:ℕ)^4 ∣ a := by
    rw [← ht]
    exact pow_padicValNat_dvd
  have hnd: ¬ (2:ℕ)^5 ∣ a := by
    intro hh
    have hh' := (Nat.prime_two.pow_dvd_iff_le_factorization ha0).mp hh
    rw [Nat.factorization_def a Nat.prime_two, ht] at hh'
    omega
  change 16 ∣ a at hd
  change ¬ 32 ∣ a at hnd
  omega
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L1722-L1725 (via LTS Wiki)
theorem odd_power_factor (base b j:ℕ) :
    base^b+1 ∣ base^(b*(2*j+1))+1 := by
  have hodd: Odd (2*j+1) := ⟨j, rfl⟩
  simpa only [pow_mul, one_pow] using hodd.nat_add_dvd_pow_add_pow (base^b) 1
theorem exceptional_fermat_dvd {a:ℕ} (h: a % 32 = 16): 65537 ∣ 2^a+1 := by
  have e: a = 16*(2*(a/32)+1) := by omega
  rw [e]
  exact odd_power_factor 2 16 (a/32)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L1734-L1766 (via LTS Wiki)
theorem exponent_multiple_sixteen (P: Finset ℕ) (e:ℕ)
    (force: ∀ p:ℕ, p.Prime → p ≠ 2 → p ≠ 65537 → p ∣ 65537^e+1 → p ∈ P)
    (no9: ¬ 9 ∣ (65537^e+1) * ∏ p ∈ P, (p+1))
    (unique3: ∀ p ∈ P, ∀ q ∈ P, 3 ∣ p+1 → 3 ∣ q+1 → p=q) :
    16 ∣ e := by
  have propagate (b j p:ℕ) (he: e = b*(2*j+1)) (hd: p ∣ 65537^b+1) :
      p ∣ 65537^e+1 := by
    rw [he]
    exact hd.trans (odd_power_factor 65537 b j)
  have cases: e%2=1 ∨ e%4=2 ∨ e%8=4 ∨ e%16=8 ∨ 16 ∣ e := by omega
  rcases cases with h | h | h | h | h
  · have d := propagate 1 (e/2) 9 (by omega) (by decide)
    exact (no9 (d.mul_right _)).elim
  · have he: e = 2*(2*(e/4)+1) := by omega
    have h5 := force 5 (by decide) (by decide) (by decide)
      (propagate 2 (e/4) 5 he (by decide))
    have h8681 := force 8681 (by norm_num) (by decide) (by decide)
      (propagate 2 (e/4) 8681 he (by decide))
    have hn := unique3 5 h5 8681 h8681 (by decide) (by decide)
    omega
  · have h17 := force 17 (by decide) (by decide) (by decide)
      (propagate 4 (e/8) 17 (by omega) (by decide))
    have hd: 9 ∣ 17+1 := by decide
    have dp: 17+1 ∣ ∏ p ∈ P, (p+1) := dvd_prod_of_mem _ h17
    exact (no9 ((hd.trans dp).mul_left _)).elim
  · have he: e = 8*(2*(e/16)+1) := by omega
    have h257 := force 257 (by norm_num) (by decide) (by decide)
      (propagate 8 (e/16) 257 he (by decide))
    have h311537 := force 311537 (by norm_num) (by decide) (by decide)
      (propagate 8 (e/16) 311537 he (by decide))
    have hn := unique3 257 h257 311537 h311537 (by decide) (by decide)
    omega
  · exact h
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L1769-L1780 (via LTS Wiki)
theorem prime_budget {p n m D:ℕ} (hp: p.Prime) (hn: n ≠ 0)
    (hD: D ≠ 0) (hnD: ¬ p ∣ D) (hd: p*n ∣ p^m*D) :
    padicValNat p n+1 ≤ m := by
  have h := (Nat.factorization_le_iff_dvd
    (mul_ne_zero hp.ne_zero hn) (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hD)).mpr hd
  have hp' := h p
  rw [Nat.factorization_mul hp.ne_zero hn,
    Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hD] at hp'
  simp only [Finsupp.add_apply, hp.factorization_self, Nat.factorization_pow_self hp,
    Nat.factorization_eq_zero_of_not_dvd hnD, add_zero,
    Nat.factorization_def n hp] at hp'
  omega
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L1784-L1814 (via LTS Wiki)
theorem prefix_exponents {a e n F D:ℕ} (ht: a % 32 = 16)
    (balance: (2^a+1)*(1+65537^e)*F = 2^(a+1)*65537^e*D)
    (hn: n ≠ 0) (hD: D ≠ 0) (h2: ¬ 2 ∣ D) (hz: ¬ 65537 ∣ D)
    (hprefix: n ∣ F) :
    padicValNat 2 n ≤ a ∧ padicValNat 65537 n+1 ≤ e := by
  have prime: Nat.Prime 65537 := by norm_num
  have hz2: ¬ 2 ∣ 65537^e := by
    intro dvd
    exact (by decide: ¬ 2 ∣ 65537) (Nat.prime_two.dvd_of_dvd_pow dvd)
  have h2z: ¬ 65537 ∣ 2^(a+1) := by
    intro dvd
    exact (by decide: ¬ 65537 ∣ 2) (prime.dvd_of_dvd_pow dvd)
  have heven: 2 ∣ 1+65537^e := by
    have ho: Odd ((65537:ℕ)^e) := (show Odd (65537:ℕ) from ⟨32768, rfl⟩).pow
    obtain ⟨k,hk⟩ := ho
    exact ⟨k+1, by omega⟩
  have d2: 2*n ∣ 2^(a+1)*(65537^e*D) := by
    rw [← mul_assoc, ← balance, mul_assoc]
    exact (mul_dvd_mul heven hprefix).mul_left _
  have dz: 65537*n ∣ 65537^e*(2^(a+1)*D) := by
    have hm := (mul_dvd_mul (exceptional_fermat_dvd ht) hprefix).mul_left (1+65537^e)
    calc
      _ ∣ (1+65537^e)*((2^a+1)*F) := hm
      _ = (2^a+1)*(1+65537^e)*F := by ring
      _ = 2^(a+1)*65537^e*D := balance
      _ = _ := by ring
  have nd2: ¬ 2 ∣ 65537^e*D := fun hd => (Nat.prime_two.dvd_mul.mp hd).elim hz2 h2
  have ndz: ¬ 65537 ∣ 2^(a+1)*D := fun hd => (prime.dvd_mul.mp hd).elim h2z hz
  have ia := prime_budget Nat.prime_two hn (mul_ne_zero (by positivity) hD) nd2 d2
  have ie := prime_budget prime hn (mul_ne_zero (by positivity) hD) ndz dz
  exact ⟨by omega, ie⟩
end OMA.W115.Windows
namespace OMA.W115.Windows
abbrev ordinaryNum (C: OMA.W115.SimplePart 65537): ℕ := ∏ p ∈ C.primes, (p+1)
abbrev ordinaryDen (C: OMA.W115.SimplePart 65537): ℕ := ∏ p ∈ C.primes, p
theorem balance65537 (C: OMA.W115.SimplePart 65537) :
    (2^C.a+1)*(65537^C.e+1)*ordinaryNum C = 2*2^C.a*65537^C.e*ordinaryDen C := by
  simpa only [ordinaryNum, ordinaryDen, pow_succ, Nat.add_comm 1 (65537^C.e),
    mul_comm (2^C.a) 2] using C.balance
theorem ordinaryDen_pos (C: OMA.W115.SimplePart 65537): 0 < ordinaryDen C :=
  Nat.pos_of_ne_zero <| prod_ne_zero_iff.mpr fun p hp => (C.elementary p hp).1.ne_zero
theorem exceptional_constraint (C: OMA.W115.SimplePart 65537): 16 ∣ C.e := by
  apply exponent_multiple_sixteen C.primes C.e
  · exact fun p hp hp2 hpz hd => C.close_kernel hp hp2 hpz hd
  · exact C.no_square (q := 3) (by decide) (by decide) (by decide)
  · exact fun p hp q hq hd hd' =>
      C.unique_parent (q := 3) (by decide) (by decide) (by decide) hp hq hd hd'
theorem exceptional_lower (C: OMA.W115.SimplePart 65537): 16 ≤ C.e := by
  have x := exceptional_constraint C
  have y := C.exponent_ge
  omega
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L1855-L1868 (via LTS Wiki)
theorem not_48 (C: OMA.W115.SimplePart 65537): C.a ≠ 48 := by
  intro ha
  have h193: 193 ∈ C.primes := by
    apply OMA.W115.S_mem (N := {65537}) C.elementary _ C.balance
      (by norm_num: Nat.Prime 193) (by decide) (by decide)
    · have h: 193 ∣ 2^C.a+1 := by rw [ha]; decide
      exact (h.mul_right _).mul_right _
    · intro q hq hd
      exact mem_singleton.mpr <|
        (Nat.prime_dvd_prime_iff_eq hq C.exceptional_prime).mp (hq.dvd_of_dvd_pow hd)
  have h97 := C.close_next (q := 97) (by decide) (by decide) (by decide) h193 (by decide)
  apply C.no_square (q := 7) (by decide) (by decide) (by decide)
  have hd: 7^2 ∣ 97+1 := by decide
  exact ((hd.trans (dvd_prod_of_mem (fun p => p+1) h97)).mul_left _)
theorem two_cases (C: OMA.W115.SimplePart 65537): C.a = 16 ∨ 80 ≤ C.a := by
  have h := residue_of_valuation C.valuation
  have h' := not_48 C
  omega
theorem window_small (C: OMA.W115.SimplePart 65537) (ha: C.a=16) :
    (2*2^16*65537^16)*ordinaryDen C ≤ ((2^16+1)*(65537^16+1))*ordinaryNum C ∧
    (2^16+1)*ordinaryNum C < (2*2^16)*ordinaryDen C := by
  have hZ: 65537^16 ≤ (65537:ℕ)^C.e :=
    Nat.pow_le_pow_right (by decide) (exceptional_lower C)
  have hA: (2:ℕ)^16 ≤ 2^C.a := by rw [ha]
  have cap: below (2^C.a) (some (2^16)) := by change (2:ℕ)^C.a ≤ 2^16; rw [ha]
  have low := (window (balance65537 C) hA hZ cap (show below (65537^C.e) none from trivial)).1
  have hi := strict_top (balance65537 C) (ordinaryDen_pos C) (by positivity) (by positivity)
    cap (show below (65537^C.e) none from trivial) (Or.inr rfl)
  exact ⟨low, by simpa only [capNum, capDen, mul_one] using hi⟩
theorem window_large (C: OMA.W115.SimplePart 65537) (ha: 80 ≤ C.a) :
    (2*2^80*65537^16)*ordinaryDen C ≤ ((2^80+1)*(65537^16+1))*ordinaryNum C ∧
    ordinaryNum C < 2*ordinaryDen C := by
  have hA: (2:ℕ)^80 ≤ 2^C.a := Nat.pow_le_pow_right (by decide) ha
  have hZ: 65537^16 ≤ (65537:ℕ)^C.e :=
    Nat.pow_le_pow_right (by decide) (exceptional_lower C)
  have capA: below (2^C.a) none := trivial
  have capZ: below (65537^C.e) none := trivial
  have low := (window (balance65537 C) hA hZ capA capZ).1
  have hi := strict_top (balance65537 C) (ordinaryDen_pos C) (by positivity) (by positivity)
    capA capZ (Or.inl rfl)
  exact ⟨low, by simpa only [capNum, capDen, mul_one, one_mul] using hi⟩
end OMA.W115.Windows
namespace W115Phantom
def smallWindow: Window where
  loN := 2*2^16*65537^16
  loD := (2^16+1)*(65537^16+1)
  hiN := 131072
  hiD := 65537
  capTwo := 16
def largeWindow: Window where
  loN := 2*2^80*65537^16
  loD := (2^80+1)*(65537^16+1)
  hiN := 2
  hiD := 1
  capTwo := 0
end W115Phantom
namespace OMA.W115.Windows
private theorem below_two (C: OMA.W115.SimplePart 65537): ordinaryNum C < 2*ordinaryDen C := by
  have hi := strict_top (balance65537 C) (ordinaryDen_pos C) (by positivity) (by positivity)
    (show below (2^C.a) none from trivial) (show below (65537^C.e) none from trivial) (Or.inl rfl)
  simpa only [capNum, capDen, mul_one, one_mul] using hi
private theorem prime_not_dvd_den (C: OMA.W115.SimplePart 65537) {q:ℕ}
    (hp: q.Prime) (h: q ∉ C.primes): ¬ q ∣ ordinaryDen C := by
  intro hd
  obtain ⟨p, hP, hdp⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (C.elementary p hP).1).mp hdp
  exact h hP
theorem prefix_limits (C: OMA.W115.SimplePart 65537) (P: Finset ℕ) (hP: P ⊆ C.primes) :
    padicValNat 2 (∏ p ∈ P, (p+1)) ≤ C.a ∧
    padicValNat 65537 (∏ p ∈ P, (p+1))+1 ≤ C.e := by
  have hn: (∏ p ∈ P, (p+1)) ≠ 0 := prod_ne_zero_iff.mpr fun p _ => by omega
  have ht: 2 ∉ C.primes := fun h => (C.elementary 2 h).2 rfl
  apply prefix_exponents (residue_of_valuation C.valuation) C.balance hn (ordinaryDen_pos C).ne'
    (prime_not_dvd_den C Nat.prime_two ht) (prime_not_dvd_den C C.exceptional_prime C.disjoint)
  exact prod_dvd_prod_of_subset _ _ (fun p => p+1) hP
theorem smallFits (C: OMA.W115.SimplePart 65537) (ha: C.a = 16) :
    OMA.W115.SimplePart.Fits C W115Phantom.smallWindow := by
  obtain ⟨lo,hi⟩ := window_small C ha
  refine ⟨lo, hi.le, below_two C, ?_⟩
  intro P hP _ hd
  have hn: (∏ p ∈ P, (p+1)) ≠ 0 := prod_ne_zero_iff.mpr fun p _ => by omega
  change (2:ℕ)^17 ∣ ∏ p ∈ P, (p+1) at hd
  have hb := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp hd
  rw [Nat.factorization_def _ Nat.prime_two] at hb
  have hbound := (prefix_limits C P hP).1
  rw [ha] at hbound
  omega
theorem largeFits (C: OMA.W115.SimplePart 65537) (ha: 80 ≤ C.a) :
    OMA.W115.SimplePart.Fits C W115Phantom.largeWindow := by
  obtain ⟨lo,hi⟩ := window_large C ha
  refine ⟨lo, ?_, hi, ?_⟩
  · change 1*ordinaryNum C ≤ 2*ordinaryDen C
    simpa only [one_mul] using hi.le
  · intro _ _ h
    exact (Nat.lt_irrefl 0 h).elim
end OMA.W115.Windows
namespace W115Phantom
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L1970-L1971 (via LTS Wiki)
def possiblePrime (t: Nat → List Nat) (q: Nat): Bool :=
  decide (q ≠ z) && (t q).all fun f => decide (¬(1 < f ∧ f < q ∧ q % f = 0))
theorem possiblePrime_of_prime {q: Nat} (p: q.Prime) (hz: q ≠ z) (t: Nat → List Nat) :
    possiblePrime t q = true := by
  simp only [possiblePrime, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨hz, ?_⟩
  intro f _ h
  obtain ⟨hlo, hhi, hmod⟩ := h
  rcases (Nat.dvd_prime p).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L1982-L1986 (via LTS Wiki)
def rowValues (v l: Nat): Nat → List Nat
  | 0 => []
  | b+1 =>
    let u := 2^(b+1)*v
    if u ≤ l then [] else (u-1) :: rowValues v l b
theorem mem_rowValues {v l b B: Nat} (hb: 0 < b) (hB: b ≤ B) (lo: l < 2^b*v) :
    2^b*v-1 ∈ rowValues v l B := by
  induction B with
  | zero => omega
  | succ B ih =>
    have mono: 2^b*v ≤ 2^(B+1)*v :=
      Nat.mul_le_mul_right v (Nat.pow_le_pow_right (by decide) hB)
    have hgt: ¬2^(B+1)*v ≤ l := by omega
    rw [rowValues, if_neg hgt]
    by_cases e: b = B+1
    · exact List.mem_cons.mpr (Or.inl (by rw [e]))
    · exact List.mem_cons.mpr (Or.inr (ih (by omega)))
def possibleValues (t: Nat → List Nat) (rs: List Nat) (l h: Nat): List Nat :=
  ((boundedProducts h rs).flatMap fun d =>
    (List.range (rowCount h)).flatMap fun j =>
      let v := z^j*d
      if 2*v ≤ h then rowValues v l ((h/v).log2) else []).filter (possiblePrime t)
theorem mem_possibleValues (t: Nat → List Nat) {rs: List Nat} {l h y b j d: Nat}
    (cut: h ≤ z^(rowCount h)) (p: y.Prime) (hz: y ≠ z)
    (hl: l ≤ y) (hh: y < h) (hd: d ∈ subproducts rs) (hp: 0 < d)
    (hb: 0 < b) (eqn: y+1 = 2^b*z^j*d) :
    y ∈ possibleValues t rs l h := by
  have htwo: 2 ≤ 2^b := by
    simpa using Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ b by omega)
  have e: 2^b*(z^j*d) = y+1 := by simpa [Nat.mul_assoc] using eqn.symm
  have vz: 0 < z^j := Nat.pow_pos (by decide: 0 < z)
  have vp := Nat.mul_pos vz hp
  have limv: 2*(z^j*d) ≤ h :=
    (Nat.mul_le_mul_right _ htwo).trans (by omega)
  have limd: 2*d ≤ h :=
    (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left d vz)).trans limv
  have jbd: j < rowCount h := by
    by_contra! bad
    have e1 := (Nat.pow_le_pow_right (n:=z) (by decide) bad)
    have e2 := Nat.le_mul_of_pos_right (z^j) hp
    omega
  have hbd: 2^b ≤ h/(z^j*d) := (Nat.le_div_iff_mul_le vp).mpr (by omega)
  have logb: b ≤ (h/(z^j*d)).log2 :=
    (Nat.le_log2 (lt_of_lt_of_le (Nat.two_pow_pos _) hbd).ne').mpr hbd
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨d,boundedProducts_complete rs hd limd hp,
    List.mem_flatMap.mpr ⟨j,List.mem_range.mpr jbd,?_⟩⟩,possiblePrime_of_prime p hz t⟩
  simp only [if_pos limv]
  simpa [e] using mem_rowValues hb logb (show l < 2^b*(z^j*d) by omega)
structure SearchState where
  roots: List Nat
  num: Nat
  den: Nat
  low: Nat
  deriving DecidableEq
def rootState: SearchState := ⟨[],1,1,3⟩
def childState (s: SearchState) (y: Nat): SearchState :=
  ⟨takeRoots s.roots y, s.num*(y+1), s.den*y, y+1⟩
def StateHolds (I: List Nat → Nat → Nat → Nat → Prop) (s: SearchState): Prop :=
  I s.roots s.num s.den s.low
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L2050-L2055 (via LTS Wiki)
def horizon (w: Window) (s: SearchState): Nat :=
  let numerator := s.den*w.loN
  let margin := numerator - s.num*w.loD
  let bound := fun k => max (s.low-1) (numerator*(2*s.roots.length+4*k+4) / margin+1)
  let k := ((List.range 7).find? (fun t => decide (2 * bound (t+2) ≤ z^(t+2)))).getD 6
  bound (k+2)+1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L2058-L2065 (via LTS Wiki)
def traverse (w: Window) (f: Nat → List Nat) (boundary: List SearchState) :
    Nat → SearchState → Bool
  | 0, s => decide (s ∈ boundary) || badPrefix w s.num s.den
  | fuel+1, s =>
    decide (s ∈ boundary) || badPrefix w s.num s.den ||
    (let h := horizon w s
     decide (s.low ≤ h ∧ h ≤ z^(rowCount h)) && tailOK w s.roots s.num s.den h &&
     (possibleValues f s.roots s.low h).all fun y => traverse w f boundary fuel (childState s y))
def Frontier (I: List Nat → Nat → Nat → Nat → Prop) (bs: List SearchState): Prop :=
  ∀ s ∈ bs, ¬ StateHolds I s
theorem frontier_nil {I}: Frontier I [] := by intro _ h; cases h
theorem frontier_cons {I s bs} (here: ¬ StateHolds I s) (rest: Frontier I bs) :
    Frontier I (s :: bs) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | h
  · exact here
  · exact rest _ h
theorem traverse_sound {w I} (m: Model w I) (f: Nat → List Nat) {bs}
    (sealed: Frontier I bs): ∀ fuel s,
    traverse w f bs fuel s = true → ¬ StateHolds I s := by
  intro fuel
  induction fuel with
  | zero =>
    intro s ok inv
    simp only [traverse, Bool.or_eq_true, decide_eq_true_eq] at ok
    rcases ok with hb | hw
    · exact sealed s hb inv
    · exact m.abundantPrefix inv hw
  | succ fuel ih =>
    intro s ok inv
    simp only [traverse, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at ok
    rcases ok with (hb | hw) | ⟨⟨⟨lo,cut⟩,tailOk⟩,childOk⟩
    · exact sealed s hb inv
    · exact m.abundantPrefix inv hw
    rcases m.next inv lo with shift | ⟨y,b,j,d,hp,hz,hl,hh,hd,hpos,hb,shape,hchild⟩
    · exact m.tail shift tailOk
    · have hy := mem_possibleValues f cut hp hz hl hh hd hpos hb shape
      exact ih (childState s y) (childOk y hy) hchild
end W115Phantom
namespace Phantom65537
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L2107-L2139 (via LTS Wiki)
private def divisorBlock0: Array (List Nat) := #[
  [3,5,509],
  [3,37,43,5],
  [3,5,7,61,11,271],
  [3,5],
  [3,5,73,19],
  [3,5,11,1045393],
  [3,5,11,971,17],
  [3,148139,93179],
  [3,5,11,7],
  [3,5,73,7],
  [3,2053],
  [3,23,17,11,109],
  [3,7,13,89,5],
  [3,14249],
  [3,5,1307],
  [3,17,37353083],
  [3,5,203821],
  [3,5,15131,11,7],
  [3,7,31,5],
  [3,13,73,11],
  [3,5,7,13],
  [7,3,7302187,5,8363],
  [3,5,13099,17],
  [3,13,5,29,7],
  [3,5,29],
  [3,13,7,5,89,113,17],
  [3,7,31,5],
  [3,5,13,11,20539751],
  [3,7,5],
  [3,11,5,13,47,17],
  [3,5,7,19,593],
  [5,3,13,23]]
private def divisorBlock1: Array (List Nat) := #[
  [5,3,31,12497,1291,13,11],
  [3,5,17,11,13,30697423,193,31],
  [3,11,1423,227,947],
  [3,19,47,5,7,17],
  [3,17,2297,5],
  [3,5,7],
  [3,5,7,13],
  [3,17,43,5],
  [3,5,7,11],
  [3,31,47,11,4021,673,7,132523],
  [3,67,5],
  [3,1762517],
  [3,7,5],
  [3,5,7331],
  [3,5,7,13367,31,29],
  [3,5,7,11,103],
  [3,13,17,663599,23,7,5],
  [3,11,5,1483,17,19,23279],
  [3,13,7,17],
  [3,19,5,79,223,11,7],
  [3,5,37,11],
  [3,5,17],
  [3,1531,71,5],
  [3,5,7],
  [3,5,7,71,47,83,17],
  [3,447263,1039,5],
  [3,11,61,17],
  [3,17,11],
  [3,829,5,7],
  [3,5,347,23,41],
  [55381,743,3,31,125597221,7],
  [3,5]]
private def divisorBlock2: Array (List Nat) := #[
  [17,83,127,13,269,19],
  [3,5,7],
  [3,5,13,7,9811],
  [3,5,13,7,19],
  [3,37,73,7,11],
  [3,5,53],
  [5,1447,3,7,19],
  [3,7,563,39799],
  [3,7,80909,1117,5,577,67],
  [3,7,53,5,113,29059],
  [3,83,353,17,5,1789],
  [3,5,7,39089],
  [3,5,28627,1009,5764721],
  [3,7,29,37,19913,53,19],
  [3,7,29],
  [3,5,7],
  [3,5,19,11,7,13,17],
  [3,5,1193,7,144361937],
  [3,5,7],
  [3,5,463,7],
  [3,37,13,23],
  [3,5,89,7,11],
  [5,3,7],
  [5,3,7,17,30097,347],
  [3,5,211,17],
  [3,5,13,193,11],
  [5,3,7,557,311],
  [3,7,5,13],
  [3,5,59,7,11],
  [3,5,6551,7],
  [3,113,7,84787,31],
  [3,5,7]]
private def divisorBlock3: Array (List Nat) := #[
  [3,5,3049],
  [3,5,47,13],
  [3,5,11,2521],
  [3,7027,5,11],
  [3,5,7],
  [3,47,5,193],
  [3,7129,857581,17],
  [3,5,601,1327,11],
  [3,97,5,23,17,13,2221],
  [3,5,7,29],
  [3,5,107,13],
  [3,233,11,83],
  [3,7,43,5,181],
  [3,5,6361],
  [3,7,13,53,81371,5441],
  [3,5,13,311],
  [3,7,5],
  [3,5,127,79],
  [3,53,31,5],
  [3,17,683,5],
  [3,5,41,4159,11],
  [3,7817,5,24697],
  [3,5,3119,7],
  [3,73,7,691],
  [3,7,887,5,47],
  [3,11,17],
  [5,3,29,7,1361,47],
  [3,13,5,19,761],
  [3,11,5,83,7],
  [3,71],
  [3,5,37,61,83,13],
  [3,37,5,31,7]]
private def divisorBlock4: Array (List Nat) := #[
  [3,37,21647,97,19,5,7],
  [3],
  [3,7,13,5],
  [3,5,13,59,281],
  [3,5,17,1283,1187,157559],
  [3,31,5897,233,4485001],
  [3,5,61,17,7,263,68713],
  [3,5,11,80257967,97],
  [3,5,23,19],
  [5,3,13,11,29],
  [3,7,895861,479,67,11],
  [3,5,41,16921,19],
  [3,7,13,11],
  [3,5,13,4275797],
  [3,5,13,7,269],
  [3,5,839,4597],
  [3,5,167633,13,7],
  [3,5,251,47,11],
  [3,11,5,3919,110597],
  [3,5,7],
  [3,5,19,4051,119894771,7,61861],
  [3,29,211,3659,5,142343273,13],
  [3,7],
  [3,13,199,7,83],
  [3,7,13,11],
  [3,19,6133,5,37,1409,68146733],
  [5,3,7],
  [3,5,73,2857],
  [3,5],
  [5,3,7,41,19,1423,153589,31,11],
  [3,5,7,11],
  [3,11,5,265241]]
private def divisorBlock5: Array (List Nat) := #[
  [5,3,163,13],
  [3,5,223,229153,7,23],
  [3,11,71,39464983,31],
  [3,7,7247,23,5],
  [3],
  [3,43,7,4729,11],
  [3,5,59,11,7,277,25307],
  [3,5,8941,140663],
  [3,5,1511,1329533,13,2633],
  [3,107,14771],
  [3,73,5],
  [3,7,5,47],
  [5,3],
  [3,5,17,19],
  [3,41],
  [3,7,5],
  [3,19,5],
  [3,5,11,13807,13,7,2113393,4157],
  [3,5,41,7],
  [3,11,331],
  [3,5,11],
  [3,19,29,5],
  [3,19,17,7],
  [3,5,281],
  [3,5,29],
  [3,181,2239,2089,3811751191,11],
  [3,5,59,19,11],
  [3,11,431,13,7],
  [3,5,211],
  [3,5,23,17,7],
  [3,31,13,5],
  [3,5,7,17,23,29]]
private def divisorBlock6: Array (List Nat) := #[
  [3,37,11,103,17,13,151],
  [3,397,307,173,109,11,5],
  [3,5,419,2343989],
  [3,5,101,7,13],
  [3,5,233,7,109],
  [3,5,761,97,23],
  [3,881],
  [3,5,195887,313],
  [3,7],
  [3,787,13,1753,5,7,165559],
  [3,5,5821,241,4240207,7],
  [3,5,719],
  [3,5,283],
  [3,5,7,421,31,107],
  [3,5,14347],
  [3,7,53,67,421,5],
  [3,5,43],
  [3,5,37],
  [3,683,5],
  [3,13,401,3623,137],
  [7,3,13,23,149],
  [3,5,61,631],
  [3,11,5,7],
  [3,5,281,7],
  [3,1601,11,317,5,7],
  [3,5,11,7],
  [5,3,5195929957,7],
  [3,11,13],
  [5,3,5197,2551,7],
  [3,5,7,131],
  [3,5,641],
  [3,5,59,17,7]]
private def divisorBlock7: Array (List Nat) := #[
  [3,7,5],
  [3,5,1229],
  [3,29],
  [3,7,167,137],
  [3,5,17,7,491],
  [3,7,37,101,269],
  [3,7,19,23,5],
  [3,5,197,137,19],
  [3,7],
  [3,5,97,4613074307],
  [3,5,7],
  [3,991,142873,5],
  [3,5,31,7,52257721,19,227],
  [3,5,2803,17],
  [3,7,5,11],
  [3,5],
  [3,5,11],
  [3,5,19,11,67,83,13],
  [3,5,7,13,61],
  [3,13,5,14563,23],
  [13,5,3,109],
  [3,13,18719],
  [3,5,17],
  [3,7,13,1637],
  [7,3,5,1392851,95549,43],
  [3,7,137,5,53],
  [3,83,19,7,17],
  [3,5,71,11],
  [3,53,5,7],
  [3,11,7,5],
  [3,11,17,13],
  [3,5,7,257,79]]
private def divisorBlock8: Array (List Nat) := #[
  [3,5],
  [3,23,283369,5,13],
  [3,13,29,149],
  [5,7,13,17,19],
  [3,9029,643,5,1787],
  [3,199,11,5],
  [3,73,5,9014141,113],
  [3,7,17],
  [3,5,137],
  [3,5,143333,23,11],
  [5,3,11,13,7,2417],
  [3,5,7,263,443],
  [3,5,4597,530543131],
  [3,13,137,17417,11],
  [3,47,10103],
  [3,5,19,7,23],
  [3,5,7,11,9381391,4967],
  [3,5,13,11,46309,743,1117],
  [3,5,150889,11,7,21529],
  [3,5],
  [3,5,13],
  [3,47,23,5,257],
  [3,7,197,313],
  [3,17,79,5,7],
  [3,5,17,13,11],
  [3,23,7,54982309],
  [3,11,7,71],
  [5,3],
  [3,5],
  [3,5,17],
  [3],
  [3,47,5,4373]]
private def divisorBlock9: Array (List Nat) := #[
  [3,7,5],
  [3,67],
  [3,7,23,5,37,193],
  [3,5,64231,11,13],
  [3,5,37,61],
  [3,5,7,11,88379,31,29],
  [3,31,19,7,5783],
  [5,3,7,6701],
  [3,113,5,7],
  [3,5],
  [3,5,13,204331,313,19],
  [3,5,31,13],
  [3,5,7,239,29,13],
  [3,7,11,73,5,19],
  [3,5,61,11],
  [3,7,751,4447,19031,227],
  [3,11,37,29,13,8338021,5,719],
  [3,5,1601,233],
  [3,59,19,13],
  [3,1237,13,11,13751,6827,7],
  [5,7,3,23],
  [3,5,11,7],
  [3,293,1051,5],
  [5,3,13,11],
  [3,31,306253,5,197,17],
  [3,3541,277,12041,5],
  [5,3,7,103],
  [3,19],
  [3,13,11,41,17,5],
  [3,7,4721,1327],
  [3,13,5],
  [3,11,26881,3264073,89]]
private def divisorBlock10: Array (List Nat) := #[
  [3,17,5,7,47,71],
  [3,313,23663],
  [3,3079,4789,23,19,13],
  [3,5,89,107485517],
  [3,5,127,41],
  [3,17,5689,2099359],
  [3,5],
  [3,5,11,17,7,37],
  [3,79,7,17],
  [37,7,5,3],
  [3,7,20897,5,571],
  [3,5,29,23,41],
  [3,5,13,7],
  [3,5,41,127],
  [3,239,7],
  [3,5],
  [33601,6917,36587,3],
  [3,11,7,636469],
  [3,41,5,59],
  [3,7,5],
  [3,61,5],
  [3,11,19],
  [5,3,17,7],
  [5,3,7],
  [5,3,29,31,2957,53,7],
  [3,5],
  [3,5,23,314339,211,11,127,4787],
  [3,7,13,5,8017,127],
  [3,47,83,51991],
  [3,5,43],
  [3,5,991,98849],
  [3,5,17,149,11,379]]
private def divisorBlock11: Array (List Nat) := #[
  [3,9241,19,5,29],
  [839,28201,2167447,2237,3,13,5400079],
  [3,5,11,7],
  [3,5,21521,11],
  [5,3,19,7],
  [3,7,11,5,197],
  [3,7,5,23,3631],
  [3,5,53,157],
  [3,5,13],
  [3,17,11,8849,16693,43],
  [3,13,7,5,349],
  [3,59,5,227,30161],
  [3,5,13],
  [3,5,13],
  [5,3,13,11,523,241],
  [3,5,59],
  [3,7,5,59,877,11],
  [3,19,11,644383,5],
  [7,3,5],
  [3,37,11,5,239,13],
  [3,11,19,5],
  [3,5,17911,13,23],
  [3,19,71,1201,17,949973,83,1489],
  [3,5,7,3389],
  [3,7],
  [3,13,5,7],
  [3,19,5],
  [3,5,193707721],
  [3,5,461,13,29,23,17],
  [3,7,37],
  [3,2339,47,3833],
  [3,2017,5,1759,31,41,146423]]
private def divisorBlock12: Array (List Nat) := #[
  [3,5,41,7,42509,17],
  [3,5,11,19],
  [3,5,47],
  [3,5,4206611,7],
  [3,5,359],
  [5,3,19,97,17,11],
  [3,5,19],
  [3,1381,3697,7,2153],
  [3,19,13],
  [3,5,3943,19],
  [3,7,29,88873,5],
  [3,11,7],
  [3,5,11,439],
  [5,7],
  [5,3,7,13],
  [3,5,17,358703,19,7],
  [3,131,22039,31,181,233,7],
  [3,5,137,1901,53],
  [3,7,5,13],
  [3,5,11,17],
  [3,3623821,43,23],
  [3,5,11,257],
  [3,5,7,23],
  [3,33773,7,5],
  [3,37,19,7],
  [3,17,5],
  [3,5,17,59,1907,7],
  [3,7,1279661,3456227],
  [3,5,11,31,7],
  [5,3,41,139],
  [5,3,15649,37],
  [3,5,2237,19]]
private def divisorBlock13: Array (List Nat) := #[
  [3,5],
  [3,61,13,29,5,367],
  [3,13,5,29],
  [3,11,17,41,137,5,7],
  [3,5,67,181,277,79,59],
  [3,11,439,13,211],
  [3,179951],
  [3,5,7,257,29,31,13],
  [3,227,5],
  [3,216911,5],
  [3,2503,5,109],
  [3,953,5,11],
  [3,5],
  [3,5,43,19379,241,41,7],
  [3,19,13,97],
  [3,53,1021,5],
  [3,491,5],
  [3,7,5,11],
  [3,43,5,19],
  [3,37,571,163],
  [3,7,5,41,173617,2255867,137],
  [3,5,29],
  [3,5,431,19,7],
  [3,23],
  [3,5,23,53,13,89,419,37],
  [3,5,701],
  [5,11,17,3],
  [5,3,11,19,79159,307577],
  [3,5,197,29,11],
  [3,5,11],
  [3,5,7,13,32531],
  [3,5,71,7,19,13,631,346147]]
private def divisorBlock14: Array (List Nat) := #[
  [3,3347,103,23,5],
  [5,13,3,19],
  [3,5,421],
  [3,5,23,31],
  [3,23,53,11],
  [3,83,5],
  [3,7,5,131,11],
  [3,7,13,11,15881],
  [3,19,97,181,22901],
  [3,5,19,23,5416303,47,29],
  [3,5,41,191842828699],
  [3,5,37,21163],
  [3,5,43,17,11],
  [3,5,13,9397],
  [3,7,2693,2351],
  [3,5],
  [3,7],
  [19,17,5,3],
  [7,3],
  [3,13,1447,23,2157523,7,229],
  [3,69193,5,11,43],
  [3,5,7,11,29,590983],
  [7,3,5],
  [3,11,5],
  [3,5,379,149],
  [3,29,5,23,559201,19,151],
  [3,7,13],
  [3,5,11],
  [3,7,5,197],
  [3,5,84463,1107269,2087],
  [3,5,227],
  [5,3,13]]
private def divisorBlock15: Array (List Nat) := #[
  [3,5,17,228479],
  [3,5,13,11,503],
  [3,5,151],
  [3,5,137,894713899,157],
  [3,13,587,193,23933983,5,2417],
  [3,7,5],
  [5,3,43,7,23,3313],
  [3,5],
  [3,53,5,12889,7],
  [3,5],
  [3,197,5,761,29,71],
  [7,5,3,11,1039],
  [3,7,5,577,316321,1381],
  [3,5,37,19],
  [3,5,41],
  [3,13,641,11,570166963,5],
  [3,7,107,5],
  [3,229,5],
  [3,751,5,7,2287],
  [3,5,11,2089,7],
  [3,17,79,11,31489,5],
  [3,5,11,680516063,7],
  [3,5,13,7,19],
  [3,5],
  [3,5,7,3041,180797],
  [3,31,5,7,5209],
  [3,5,433,13,83],
  [3,5,59],
  []]
private def divisorBlocks: Array (Array (List Nat)) := #[
  divisorBlock0, divisorBlock1, divisorBlock2, divisorBlock3, divisorBlock4, divisorBlock5, divisorBlock6, divisorBlock7, divisorBlock8, divisorBlock9, divisorBlock10, divisorBlock11, divisorBlock12, divisorBlock13, divisorBlock14, divisorBlock15]
def h2DivisorCandidates (candidate: Nat): List Nat :=
  let slot := candidate % 509
  (divisorBlocks[slot/32]!)[slot % 32]!
end Phantom65537
namespace W115Phantom
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H2.lean#L2659-L4068

def nextPrefix (s: SearchState) (ys: List Nat) := ys.foldl childState s

theorem passNode {w I} (m: Model w I) (depth: Nat) (s: SearchState)
    {bs} (done: Frontier I bs)
    (test: traverse w Phantom65537.h2DivisorCandidates bs depth s = true) :
    ¬ StateHolds I s :=
  traverse_sound m Phantom65537.h2DivisorCandidates done depth s test

def s0 := rootState
def s1 := nextPrefix s0 [3,5]
def s2 := nextPrefix s1 [7]
def s3 := nextPrefix s2 [13]
def s4 := nextPrefix s2 [19,31]
def s5 := nextPrefix s2 [31]
def s6 := nextPrefix s0 [3,7]
def s7 := nextPrefix s6 [11,13]
def s8 := nextPrefix s6 [13]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem smallImpossible0 {I} (m: Model smallWindow I): ¬ StateHolds I s0 := by
  have hs4 := passNode m 2 s4 frontier_nil (by decide +kernel)
  have hs5 := passNode m 4 s5 frontier_nil (by decide +kernel)
  have hs3 := passNode m 3 s3 frontier_nil (by decide +kernel)
  have hs2 := passNode m 4 s2 (frontier_cons hs3 (frontier_cons hs4 (frontier_cons hs5 frontier_nil))) (by decide +kernel)
  have hs7 := passNode m 4 s7 frontier_nil (by decide +kernel)
  have hs8 := passNode m 4 s8 frontier_nil (by decide +kernel)
  have hs6 := passNode m 5 s6 (frontier_cons hs7 (frontier_cons hs8 frontier_nil)) (by decide +kernel)
  have hs1 := passNode m 6 s1 (frontier_cons hs2 frontier_nil) (by decide +kernel)
  exact passNode m 6 s0 (frontier_cons hs1 (frontier_cons hs6 frontier_nil)) (by decide +kernel)
def l0 := rootState
def l1 := nextPrefix l0 [3,5,7,19]
def l2 := nextPrefix l1 [31,223,607]
def l3 := nextPrefix l2 [3967,7933]
def l4 := nextPrefix l2 [3967,8191,16381,126943,262147,524287,1048573]
def l5 := nextPrefix l4 [16248703]
def l6 := nextPrefix l5 [116916223,1073758207]
def l7 := nextPrefix l6 [4295032831]
def l8 := nextPrefix l5 [116916223,1272971263]
def l9 := nextPrefix l5 [116916223,2079833983]
def l10 := nextPrefix l9 [2147477503]
def l11 := nextPrefix l10 [5091943327]
def l12 := nextPrefix l9 [2147483647]
def l13 := nextPrefix l12 [4295032831,17180131327]
def l14 := nextPrefix l13 [34360131583,274881314803,4259499997183]
def l15 := nextPrefix l14 [4398113619967,70369549481983]
def l16 := nextPrefix l15 [70369817919487]
def l17 := nextPrefix l16 [72059793061183231]
def l18 := nextPrefix l17 [144088799796789247]
def l19 := nextPrefix l17 [144119586155921407]
def l20 := nextPrefix l19 [1366863343268115487,2305843009213693951]
def l21 := nextPrefix l19 [2305420796748627967]
def l22 := nextPrefix l19 [2305843009213693951]
def l23 := nextPrefix l16 [85428633071127361]
def l24 := nextPrefix l23 [144119586155921407]
def l25 := nextPrefix l23 [170857266142254721]
def l26 := nextPrefix l25 [288234774198222847,2305420796748627967]
def l27 := nextPrefix l25 [288234774198222847,2305455974677741663]
def l28 := nextPrefix l16 [85428958954239007]
def l29 := nextPrefix l16 [144088799796789247]
def l30 := nextPrefix l16 [144119586155921407]
def l31 := nextPrefix l30 [288234774198222847]
def l32 := nextPrefix l15 [83426717723911,562956395855863]
def l33 := nextPrefix l32 [4503668346847231]
def l34 := nextPrefix l33 [4503737066323951]
def l35 := nextPrefix l34 [144088799796789247]
def l36 := nextPrefix l34 [144119586122366431,144119586155921407]
def l37 := nextPrefix l33 [4503805788946447,72059793061183231]
def l38 := nextPrefix l37 [144119586155921407]
def l39 := nextPrefix l33 [4503805788946447,144088799796789247]
def l40 := nextPrefix l33 [4503805788946447,144119586155921407]
def l41 := nextPrefix l40 [288234774198222847]
def l42 := nextPrefix l33 [9007310923464703,9007336691597311]
def l43 := nextPrefix l33 [9007310923464703,9007474134745087]
def l44 := nextPrefix l43 [72059793061183231]
def l45 := nextPrefix l44 [144119586155921407]
def l46 := nextPrefix l43 [144088799796789247]
def l47 := nextPrefix l43 [144119586155921407,288234774198222847]
def l48 := nextPrefix l33 [9007336691597311]
def l49 := nextPrefix l33 [9007474134745087]
def l50 := nextPrefix l32 [4503737066323951]
def l51 := nextPrefix l50 [4503805788946447]
def l52 := nextPrefix l51 [144119586122366431]
def l53 := nextPrefix l50 [9007310923464703]
def l54 := nextPrefix l53 [9007474134745087,144119586122366431]
def l55 := nextPrefix l32 [4503805788946447]
def l56 := nextPrefix l55 [9007310923464703]
def l57 := nextPrefix l56 [9007474134745087]
def l58 := nextPrefix l57 [72059793061183231]
def l59 := nextPrefix l57 [144119586155921407]
def l60 := nextPrefix l55 [9007474134745087]
def l61 := nextPrefix l14 [4398113619967,70369817919487,83426717723911]
def l62 := nextPrefix l61 [4503668346847231]
def l63 := nextPrefix l13 [34360786951,274881314803]
def l64 := nextPrefix l63 [4259499997183]
def l65 := nextPrefix l64 [4398113619967]
def l66 := nextPrefix l65 [70369817919487,83426717723911,4503668346847231]
def l67 := nextPrefix l64 [4398180729727,70369817919487,83426717723911,4503668346847231]
def l68 := nextPrefix l12 [5091943327]
def l69 := nextPrefix l68 [10183886653,34360786951,4259499997183]
def l70 := nextPrefix l69 [4398113619967]
def l71 := nextPrefix l5 [116916223,2147477503]
def l72 := nextPrefix l71 [2147483647]
def l73 := nextPrefix l5 [116916223,2147483647]
def l74 := nextPrefix l5 [116917561]
def l75 := nextPrefix l74 [1073758207]
def l76 := nextPrefix l75 [4295032831]
def l77 := nextPrefix l76 [17180131327]
def l78 := nextPrefix l74 [1272971263]
def l79 := nextPrefix l74 [2079833983]
def l80 := nextPrefix l79 [2147477503,4295032831]
def l81 := nextPrefix l79 [2147483647]
def l82 := nextPrefix l81 [4295032831,17180131327]
def l83 := nextPrefix l82 [34360786951,274881314803]
def l84 := nextPrefix l79 [3741361951]
def l85 := nextPrefix l74 [2147477503]
def l86 := nextPrefix l85 [2147483647]
def l87 := nextPrefix l86 [4295032831]
def l88 := nextPrefix l74 [2147483647]
def l89 := nextPrefix l5 [318184543]
def l90 := nextPrefix l5 [318246457]
def l91 := nextPrefix l5 [467579263]
def l92 := nextPrefix l2 [3967,8191,16381,131071,262147]
def l93 := nextPrefix l92 [524287,1048573]
def l94 := nextPrefix l93 [4194271,19886533]
def l95 := nextPrefix l94 [33554167,2079874297]
def l96 := nextPrefix l94 [33554167,2147477503]
def l97 := nextPrefix l96 [4159764463]
def l98 := nextPrefix l94 [33554167,2147483647]
def l99 := nextPrefix l98 [2545476223]
def l100 := nextPrefix l98 [4295032831]
def l101 := nextPrefix l94 [33554167,2545476223]
def l102 := nextPrefix l101 [4159764463]
def l103 := nextPrefix l94 [33554167,4159764463]
def l104 := nextPrefix l93 [4194271,33548287]
def l105 := nextPrefix l104 [33554167,69304831]
def l106 := nextPrefix l105 [519962623,1073733343]
def l107 := nextPrefix l105 [1073733343]
def l108 := nextPrefix l104 [33554167,116916223]
def l109 := nextPrefix l108 [318246457]
def l110 := nextPrefix l104 [33554167,116917561]
def l111 := nextPrefix l92 [524287,1769281]
def l112 := nextPrefix l2 [3967,8191,19423]
def l113 := nextPrefix l112 [126943]
def l114 := nextPrefix l113 [131071]
def l115 := nextPrefix l114 [155383,524287]
def l116 := nextPrefix l115 [4194271,16248703,33554167,233803903]
def l117 := nextPrefix l115 [4194271,16248703,33554167,1073733343]
def l118 := nextPrefix l115 [4194271,16777183]
def l119 := nextPrefix l118 [33554167,233803903]
def l120 := nextPrefix l119 [1073733343,1073758207]
def l121 := nextPrefix l118 [33554167,259979263]
def l122 := nextPrefix l121 [1073733343,1073758207]
def l123 := nextPrefix l122 [2147483647]
def l124 := nextPrefix l121 [1073758207]
def l125 := nextPrefix l114 [262111,524221,524287,1048573]
def l126 := nextPrefix l125 [16248703,67108351,116916223,536866807]
def l127 := nextPrefix l114 [262147]
def l128 := nextPrefix l112 [131071]
def l129 := nextPrefix l128 [155383]
def l130 := nextPrefix l129 [262111,262147]
def l131 := nextPrefix l130 [524221]
def l132 := nextPrefix l131 [1769281]
def l133 := nextPrefix l132 [67108351,536866807,2147483647]
def l134 := nextPrefix l132 [67108351,536866807,4295032831]
def l135 := nextPrefix l131 [2031103,16248823,67108351,116917561]
def l136 := nextPrefix l130 [524287,1769281,67108351,536866807]
def l137 := nextPrefix l136 [2147483647,4295032831]
def l138 := nextPrefix l137 [34360131583,34360786951]
def l139 := nextPrefix l137 [34360786951]
def l140 := nextPrefix l136 [2147483647,5091590143]
def l141 := nextPrefix l130 [524287,2031103]
def l142 := nextPrefix l141 [16248823,67108351,116917561]
def l143 := nextPrefix l141 [16777183]
def l144 := nextPrefix l129 [262147]
def l145 := nextPrefix l0 [3,5,7,31]
def l146 := nextPrefix l0 [3,7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largeImpossible0 {I} (m: Model largeWindow I): ¬ StateHolds I l0 := by
  have hl7 := passNode m 8 l7 frontier_nil (by decide +kernel)
  have hl11 := passNode m 8 l11 frontier_nil (by decide +kernel)
  have hl20 := passNode m 10 l20 frontier_nil (by decide +kernel)
  have hl22 := passNode m 7 l22 frontier_nil (by decide +kernel)
  have hl21 := passNode m 6 l21 frontier_nil (by decide +kernel)
  have hl19 := passNode m 7 l19 (frontier_cons hl20 (frontier_cons hl21 (frontier_cons hl22 frontier_nil))) (by decide +kernel)
  have hl18 := passNode m 6 l18 frontier_nil (by decide +kernel)
  have hl26 := passNode m 9 l26 frontier_nil (by decide +kernel)
  have hl27 := passNode m 9 l27 frontier_nil (by decide +kernel)
  have hl25 := passNode m 8 l25 (frontier_cons hl26 (frontier_cons hl27 frontier_nil)) (by decide +kernel)
  have hl24 := passNode m 7 l24 frontier_nil (by decide +kernel)
  have hl31 := passNode m 5 l31 frontier_nil (by decide +kernel)
  have hl28 := passNode m 7 l28 frontier_nil (by decide +kernel)
  have hl29 := passNode m 7 l29 frontier_nil (by decide +kernel)
  have hl23 := passNode m 6 l23 (frontier_cons hl24 (frontier_cons hl25 frontier_nil)) (by decide +kernel)
  have hl17 := passNode m 5 l17 (frontier_cons hl18 (frontier_cons hl19 frontier_nil)) (by decide +kernel)
  have hl30 := passNode m 5 l30 (frontier_cons hl31 frontier_nil) (by decide +kernel)
  have hl36 := passNode m 6 l36 frontier_nil (by decide +kernel)
  have hl35 := passNode m 8 l35 frontier_nil (by decide +kernel)
  have hl38 := passNode m 8 l38 frontier_nil (by decide +kernel)
  have hl41 := passNode m 6 l41 frontier_nil (by decide +kernel)
  have hl37 := passNode m 7 l37 (frontier_cons hl38 frontier_nil) (by decide +kernel)
  have hl39 := passNode m 7 l39 frontier_nil (by decide +kernel)
  have hl40 := passNode m 6 l40 (frontier_cons hl41 frontier_nil) (by decide +kernel)
  have hl45 := passNode m 7 l45 frontier_nil (by decide +kernel)
  have hl47 := passNode m 6 l47 frontier_nil (by decide +kernel)
  have hl44 := passNode m 6 l44 (frontier_cons hl45 frontier_nil) (by decide +kernel)
  have hl46 := passNode m 7 l46 frontier_nil (by decide +kernel)
  have hl43 := passNode m 7 l43 (frontier_cons hl44 (frontier_cons hl46 (frontier_cons hl47 frontier_nil))) (by decide +kernel)
  have hl42 := passNode m 7 l42 frontier_nil (by decide +kernel)
  have hl34 := passNode m 7 l34 (frontier_cons hl35 (frontier_cons hl36 frontier_nil)) (by decide +kernel)
  have hl48 := passNode m 8 l48 frontier_nil (by decide +kernel)
  have hl49 := passNode m 7 l49 frontier_nil (by decide +kernel)
  have hl52 := passNode m 6 l52 frontier_nil (by decide +kernel)
  have hl54 := passNode m 6 l54 frontier_nil (by decide +kernel)
  have hl53 := passNode m 9 l53 (frontier_cons hl54 frontier_nil) (by decide +kernel)
  have hl51 := passNode m 9 l51 (frontier_cons hl52 frontier_nil) (by decide +kernel)
  have hl58 := passNode m 8 l58 frontier_nil (by decide +kernel)
  have hl59 := passNode m 6 l59 frontier_nil (by decide +kernel)
  have hl57 := passNode m 7 l57 (frontier_cons hl58 (frontier_cons hl59 frontier_nil)) (by decide +kernel)
  have hl56 := passNode m 7 l56 (frontier_cons hl57 frontier_nil) (by decide +kernel)
  have hl60 := passNode m 6 l60 frontier_nil (by decide +kernel)
  have hl33 := passNode m 8 l33 (frontier_cons hl34 (frontier_cons hl37 (frontier_cons hl39 (frontier_cons hl40 (frontier_cons hl42 (frontier_cons hl43 (frontier_cons hl48 (frontier_cons hl49 frontier_nil)))))))) (by decide +kernel)
  have hl55 := passNode m 8 l55 (frontier_cons hl56 (frontier_cons hl60 frontier_nil)) (by decide +kernel)
  have hl50 := passNode m 7 l50 (frontier_cons hl51 (frontier_cons hl53 frontier_nil)) (by decide +kernel)
  have hl32 := passNode m 8 l32 (frontier_cons hl33 (frontier_cons hl50 (frontier_cons hl55 frontier_nil))) (by decide +kernel)
  have hl16 := passNode m 6 l16 (frontier_cons hl17 (frontier_cons hl23 (frontier_cons hl28 (frontier_cons hl29 (frontier_cons hl30 frontier_nil))))) (by decide +kernel)
  have hl62 := passNode m 7 l62 frontier_nil (by decide +kernel)
  have hl61 := passNode m 7 l61 (frontier_cons hl62 frontier_nil) (by decide +kernel)
  have hl15 := passNode m 8 l15 (frontier_cons hl16 (frontier_cons hl32 frontier_nil)) (by decide +kernel)
  have hl14 := passNode m 10 l14 (frontier_cons hl15 (frontier_cons hl61 frontier_nil)) (by decide +kernel)
  have hl66 := passNode m 7 l66 frontier_nil (by decide +kernel)
  have hl67 := passNode m 7 l67 frontier_nil (by decide +kernel)
  have hl65 := passNode m 9 l65 (frontier_cons hl66 frontier_nil) (by decide +kernel)
  have hl64 := passNode m 10 l64 (frontier_cons hl65 (frontier_cons hl67 frontier_nil)) (by decide +kernel)
  have hl63 := passNode m 10 l63 (frontier_cons hl64 frontier_nil) (by decide +kernel)
  have hl13 := passNode m 8 l13 (frontier_cons hl14 (frontier_cons hl63 frontier_nil)) (by decide +kernel)
  have hl70 := passNode m 9 l70 frontier_nil (by decide +kernel)
  have hl69 := passNode m 9 l69 (frontier_cons hl70 frontier_nil) (by decide +kernel)
  have hl68 := passNode m 9 l68 (frontier_cons hl69 frontier_nil) (by decide +kernel)
  have hl10 := passNode m 8 l10 (frontier_cons hl11 frontier_nil) (by decide +kernel)
  have hl12 := passNode m 7 l12 (frontier_cons hl13 (frontier_cons hl68 frontier_nil)) (by decide +kernel)
  have hl72 := passNode m 8 l72 frontier_nil (by decide +kernel)
  have hl9 := passNode m 6 l9 (frontier_cons hl10 (frontier_cons hl12 frontier_nil)) (by decide +kernel)
  have hl71 := passNode m 6 l71 (frontier_cons hl72 frontier_nil) (by decide +kernel)
  have hl73 := passNode m 6 l73 frontier_nil (by decide +kernel)
  have hl8 := passNode m 7 l8 frontier_nil (by decide +kernel)
  have hl6 := passNode m 6 l6 (frontier_cons hl7 frontier_nil) (by decide +kernel)
  have hl77 := passNode m 9 l77 frontier_nil (by decide +kernel)
  have hl76 := passNode m 8 l76 (frontier_cons hl77 frontier_nil) (by decide +kernel)
  have hl80 := passNode m 11 l80 frontier_nil (by decide +kernel)
  have hl83 := passNode m 7 l83 frontier_nil (by decide +kernel)
  have hl82 := passNode m 9 l82 (frontier_cons hl83 frontier_nil) (by decide +kernel)
  have hl81 := passNode m 9 l81 (frontier_cons hl82 frontier_nil) (by decide +kernel)
  have hl84 := passNode m 9 l84 frontier_nil (by decide +kernel)
  have hl87 := passNode m 9 l87 frontier_nil (by decide +kernel)
  have hl86 := passNode m 7 l86 (frontier_cons hl87 frontier_nil) (by decide +kernel)
  have hl78 := passNode m 7 l78 frontier_nil (by decide +kernel)
  have hl88 := passNode m 7 l88 frontier_nil (by decide +kernel)
  have hl85 := passNode m 6 l85 (frontier_cons hl86 frontier_nil) (by decide +kernel)
  have hl75 := passNode m 7 l75 (frontier_cons hl76 frontier_nil) (by decide +kernel)
  have hl79 := passNode m 6 l79 (frontier_cons hl80 (frontier_cons hl81 (frontier_cons hl84 frontier_nil))) (by decide +kernel)
  have hl89 := passNode m 8 l89 frontier_nil (by decide +kernel)
  have hl90 := passNode m 7 l90 frontier_nil (by decide +kernel)
  have hl91 := passNode m 7 l91 frontier_nil (by decide +kernel)
  have hl74 := passNode m 6 l74 (frontier_cons hl75 (frontier_cons hl78 (frontier_cons hl79 (frontier_cons hl85 (frontier_cons hl88 frontier_nil))))) (by decide +kernel)
  have hl5 := passNode m 7 l5 (frontier_cons hl6 (frontier_cons hl8 (frontier_cons hl9 (frontier_cons hl71 (frontier_cons hl73 (frontier_cons hl74 (frontier_cons hl89 (frontier_cons hl90 (frontier_cons hl91 frontier_nil))))))))) (by decide +kernel)
  have hl4 := passNode m 10 l4 (frontier_cons hl5 frontier_nil) (by decide +kernel)
  have hl97 := passNode m 5 l97 frontier_nil (by decide +kernel)
  have hl100 := passNode m 8 l100 frontier_nil (by decide +kernel)
  have hl99 := passNode m 7 l99 frontier_nil (by decide +kernel)
  have hl102 := passNode m 8 l102 frontier_nil (by decide +kernel)
  have hl98 := passNode m 7 l98 (frontier_cons hl99 (frontier_cons hl100 frontier_nil)) (by decide +kernel)
  have hl96 := passNode m 7 l96 (frontier_cons hl97 frontier_nil) (by decide +kernel)
  have hl103 := passNode m 6 l103 frontier_nil (by decide +kernel)
  have hl95 := passNode m 5 l95 frontier_nil (by decide +kernel)
  have hl101 := passNode m 6 l101 (frontier_cons hl102 frontier_nil) (by decide +kernel)
  have hl106 := passNode m 8 l106 frontier_nil (by decide +kernel)
  have hl107 := passNode m 7 l107 frontier_nil (by decide +kernel)
  have hl109 := passNode m 8 l109 frontier_nil (by decide +kernel)
  have hl108 := passNode m 9 l108 (frontier_cons hl109 frontier_nil) (by decide +kernel)
  have hl105 := passNode m 8 l105 (frontier_cons hl106 (frontier_cons hl107 frontier_nil)) (by decide +kernel)
  have hl110 := passNode m 10 l110 frontier_nil (by decide +kernel)
  have hl94 := passNode m 7 l94 (frontier_cons hl95 (frontier_cons hl96 (frontier_cons hl98 (frontier_cons hl101 (frontier_cons hl103 frontier_nil))))) (by decide +kernel)
  have hl104 := passNode m 8 l104 (frontier_cons hl105 (frontier_cons hl108 (frontier_cons hl110 frontier_nil))) (by decide +kernel)
  have hl93 := passNode m 6 l93 (frontier_cons hl94 (frontier_cons hl104 frontier_nil)) (by decide +kernel)
  have hl111 := passNode m 7 l111 frontier_nil (by decide +kernel)
  have hl92 := passNode m 9 l92 (frontier_cons hl93 (frontier_cons hl111 frontier_nil)) (by decide +kernel)
  have hl117 := passNode m 8 l117 frontier_nil (by decide +kernel)
  have hl116 := passNode m 8 l116 frontier_nil (by decide +kernel)
  have hl120 := passNode m 7 l120 frontier_nil (by decide +kernel)
  have hl123 := passNode m 7 l123 frontier_nil (by decide +kernel)
  have hl122 := passNode m 7 l122 (frontier_cons hl123 frontier_nil) (by decide +kernel)
  have hl124 := passNode m 8 l124 frontier_nil (by decide +kernel)
  have hl119 := passNode m 8 l119 (frontier_cons hl120 frontier_nil) (by decide +kernel)
  have hl121 := passNode m 9 l121 (frontier_cons hl122 (frontier_cons hl124 frontier_nil)) (by decide +kernel)
  have hl118 := passNode m 9 l118 (frontier_cons hl119 (frontier_cons hl121 frontier_nil)) (by decide +kernel)
  have hl115 := passNode m 10 l115 (frontier_cons hl116 (frontier_cons hl117 (frontier_cons hl118 frontier_nil))) (by decide +kernel)
  have hl126 := passNode m 7 l126 frontier_nil (by decide +kernel)
  have hl125 := passNode m 10 l125 (frontier_cons hl126 frontier_nil) (by decide +kernel)
  have hl127 := passNode m 10 l127 frontier_nil (by decide +kernel)
  have hl114 := passNode m 10 l114 (frontier_cons hl115 (frontier_cons hl125 (frontier_cons hl127 frontier_nil))) (by decide +kernel)
  have hl134 := passNode m 9 l134 frontier_nil (by decide +kernel)
  have hl133 := passNode m 11 l133 frontier_nil (by decide +kernel)
  have hl135 := passNode m 8 l135 frontier_nil (by decide +kernel)
  have hl132 := passNode m 10 l132 (frontier_cons hl133 (frontier_cons hl134 frontier_nil)) (by decide +kernel)
  have hl138 := passNode m 9 l138 frontier_nil (by decide +kernel)
  have hl139 := passNode m 10 l139 frontier_nil (by decide +kernel)
  have hl140 := passNode m 7 l140 frontier_nil (by decide +kernel)
  have hl137 := passNode m 7 l137 (frontier_cons hl138 (frontier_cons hl139 frontier_nil)) (by decide +kernel)
  have hl136 := passNode m 8 l136 (frontier_cons hl137 (frontier_cons hl140 frontier_nil)) (by decide +kernel)
  have hl142 := passNode m 8 l142 frontier_nil (by decide +kernel)
  have hl143 := passNode m 9 l143 frontier_nil (by decide +kernel)
  have hl141 := passNode m 10 l141 (frontier_cons hl142 (frontier_cons hl143 frontier_nil)) (by decide +kernel)
  have hl131 := passNode m 11 l131 (frontier_cons hl132 (frontier_cons hl135 frontier_nil)) (by decide +kernel)
  have hl130 := passNode m 11 l130 (frontier_cons hl131 (frontier_cons hl136 (frontier_cons hl141 frontier_nil))) (by decide +kernel)
  have hl144 := passNode m 8 l144 frontier_nil (by decide +kernel)
  have hl129 := passNode m 10 l129 (frontier_cons hl130 (frontier_cons hl144 frontier_nil)) (by decide +kernel)
  have hl128 := passNode m 8 l128 (frontier_cons hl129 frontier_nil) (by decide +kernel)
  have hl113 := passNode m 7 l113 (frontier_cons hl114 frontier_nil) (by decide +kernel)
  have hl112 := passNode m 8 l112 (frontier_cons hl113 (frontier_cons hl128 frontier_nil)) (by decide +kernel)
  have hl3 := passNode m 10 l3 frontier_nil (by decide +kernel)
  have hl2 := passNode m 10 l2 (frontier_cons hl3 (frontier_cons hl4 (frontier_cons hl92 (frontier_cons hl112 frontier_nil)))) (by decide +kernel)
  have hl145 := passNode m 10 l145 frontier_nil (by decide +kernel)
  have hl1 := passNode m 8 l1 (frontier_cons hl2 frontier_nil) (by decide +kernel)
  have hl146 := passNode m 10 l146 frontier_nil (by decide +kernel)
  exact passNode m 10 l0 (frontier_cons hl1 (frontier_cons hl145 (frontier_cons hl146 frontier_nil))) (by decide +kernel)
end W115Phantom
namespace OMA.W115
theorem h2_of_root_exclusions
    (small: ∀ (I: List ℕ → ℕ → ℕ → ℕ → Prop),
      W115Phantom.Model W115Phantom.smallWindow I → ¬ I [] 1 1 3)
    (large: ∀ (I: List ℕ → ℕ → ℕ → ℕ → Prop),
      W115Phantom.Model W115Phantom.largeWindow I → ¬ I [] 1 1 3) :
    H2 := by
  intro n hn huniq hv
  obtain ⟨C, _, _⟩ := exists_simplePart hn huniq hv
  rcases Windows.two_cases C with ha | ha
  · exact small (SimplePart.State C) (C.complete_model (Windows.smallFits C ha)) C.state_start
  · exact large (SimplePart.State C) (C.complete_model (Windows.largeFits C ha)) C.state_start
end OMA.W115
private theorem exclude65537: H2 :=
  OMA.W115.h2_of_root_exclusions
    (fun _ m => W115Phantom.smallImpossible0 m)
    (fun _ m => W115Phantom.largeImpossible0 m)

-- The 167772161 exclusion reuses the product and path estimates of the classification.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos1052.erdos_1052.R49.H2.R1.H3.lean#L4-L2299
namespace LastCase
open FermatStep (prod_eq_two_mul prod_primeFactors_pow_self one_le_prod_rat coprime_two_of_prime two_mem_primeFactors B B_pos one_le_B one_add_le_B B_anti B_step path_bound tail_bound tail_bound_z2)
open Finset
open scoped BigOperators
private def zVal: ℕ := 167772161
private lemma zVal_prime: Nat.Prime zVal := by unfold zVal; norm_num
private lemma zVal_ne_two: zVal ≠ 2 := by decide
private lemma zVal_ge_four: 4 ≤ zVal := by decide
private lemma zVal_sq_ge_four: 4 ≤ zVal^2 := by unfold zVal; norm_num
private lemma contains_eq_false_iff {α: Type*} [BEq α] [LawfulBEq α] {l: List α} {a: α} :
    (l.contains a = false) ↔ a ∉ l := by
  rw [← Bool.not_eq_true, List.contains_iff_mem]
private lemma frac_mono_rat {x y:ℚ} (hx: 0 ≤ x) (hxy: x ≤ y) :
    x/(x+1) ≤ y/(y+1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith
private lemma mul_lt_two_rat {x y:ℚ} (hx0: 0 < x) (hx1: x < 1) (hy1: y < 1) :
    2 * x * y < 2 := by
  nlinarith
structure H3Data (P: Finset ℕ): Prop where
  prime: ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ zVal
  closed: ∀ p ∈ P, ∀ q:ℕ, q.Prime → q ≠ 2 → q ≠ zVal → q ∣ p+1 → q ∈ P
  sqfree: ∀ p ∈ P, ∀ q:ℕ, q.Prime → q ≠ 2 → q ≠ zVal → ¬ q^2 ∣ p+1
  uniq: ∀ q:ℕ, q.Prime → q ≠ 2 → q ≠ zVal →
    ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁+1 → q ∣ p₂+1 → p₁ = p₂
  mod3: ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ % 3 = 2 → p₂ % 3 = 2 → p₁ = p₂
  prod_lt: ∏ p ∈ P, (((p:ℚ)+1)/(p:ℚ)) < 2
  prod_gt: (((2 * zVal^2 - 1:ℕ):ℚ)/((zVal^2+1:ℕ):ℚ)) <
    ∏ p ∈ P, (((p:ℚ)+1)/(p:ℚ))
private lemma extract_H3Data {n:ℕ} (hn: Erdos1052.IsUnitaryPerfect n)
    (hrep: ∀ p:ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = zVal)
    (ht: padicValNat 2 (padicValNat 2 n) = 23) :
    ∃ P: Finset ℕ, H3Data P := by
  have hpos: 0 < n := hn.2
  have hbal: ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul hn
  have h2mem: 2 ∈ n.primeFactors := two_mem_primeFactors hn
  have hz_all: zVal.Prime ∧ zVal ≠ 2 ∧ zVal^2 ∣ n := (hrep zVal).mpr rfl
  have hz_dvd: zVal ∣ n := (dvd_pow_self zVal (by decide: 2 ≠ 0)).trans hz_all.2.2
  have hzmem: zVal ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz_all.1, hz_dvd, hpos.ne'⟩
  have hzmem_e2: zVal ∈ n.primeFactors.erase 2 := mem_erase.mpr ⟨hz_all.2.1, hzmem⟩
  let a: ℕ := n.factorization 2
  let e: ℕ := n.factorization zVal
  let P: Finset ℕ := (n.primeFactors.erase 2).erase zVal
  have ha_eq: a = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have ha_ge: 60 ≤ a := by
    have h23: 2^23 ∣ padicValNat 2 n := by
      rw [← ht]
      exact pow_padicValNat_dvd
    have ha_pos: 0 < padicValNat 2 n := by
      by_contra h0
      have h0': padicValNat 2 n = 0 := by omega
      rw [h0', padicValNat_zero_right] at ht
      omega
    have hle := Nat.le_of_dvd ha_pos h23
    omega
  have he_ge2: 2 ≤ e := by
    have := (zVal_prime.pow_dvd_iff_le_factorization hpos.ne').mp hz_all.2.2
    exact this
  have hP_prime: ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ zVal := by
    intro p hp
    have hp1 := mem_erase.mp hp
    have hp2 := mem_erase.mp hp1.2
    exact ⟨Nat.prime_of_mem_primeFactors hp2.2, hp2.1, hp1.1⟩
  have hP_fac1: ∀ p ∈ P, n.factorization p = 1 := by
    intro p hp
    obtain ⟨hpp, hp2, hpz⟩ := hP_prime p hp
    have hpm: p ∈ n.primeFactors := (mem_erase.mp (mem_erase.mp hp).2).2
    have hge1: 1 ≤ n.factorization p := (hpp.dvd_iff_one_le_factorization hpos.ne').mp
      (Nat.dvd_of_mem_primeFactors hpm)
    have hlt2: ¬ 2 ≤ n.factorization p := by
      intro h2
      have hd2: p^2 ∣ n := (hpp.pow_dvd_iff_le_factorization hpos.ne').mpr h2
      exact hpz ((hrep p).mp ⟨hpp, hp2, hd2⟩)
    omega
  have hn_prod: n = 2 ^ a * zVal ^ e * ∏ p ∈ P, p := by
    have hself := (prod_primeFactors_pow_self hpos.ne').symm
    rw [← insert_erase h2mem, prod_insert (Finset.notMem_erase 2 _),
      ← insert_erase hzmem_e2, prod_insert (Finset.notMem_erase zVal _)] at hself
    rw [← mul_assoc] at hself
    have hPeq: ∏ p ∈ P, p ^ n.factorization p = ∏ p ∈ P, p :=
      prod_congr rfl fun p hp => by rw [hP_fac1 p hp, pow_one]
    rw [hPeq] at hself
    exact hself
  have hbal': (2 ^ a+1)*(zVal ^ e+1) * ∏ p ∈ P, (p+1) = 2^(a+1) * zVal ^ e * ∏ p ∈ P, p := by
    have hb := hbal
    rw [← insert_erase h2mem, prod_insert (Finset.notMem_erase 2 _),
      ← insert_erase hzmem_e2, prod_insert (Finset.notMem_erase zVal _)] at hb
    rw [← mul_assoc] at hb
    have hPeq: ∏ p ∈ P, (1 + p ^ n.factorization p) = ∏ p ∈ P, (p+1) :=
      prod_congr rfl fun p hp => by rw [hP_fac1 p hp, pow_one, add_comm]
    rw [hPeq, add_comm 1 (2 ^ a), add_comm 1 (zVal ^ e)] at hb
    rw [hb, hn_prod]
    ring
  have hdvd_rhs_mem: ∀ q:ℕ, q.Prime → q ≠ 2 → q ≠ zVal →
      q ∣ 2^(a+1) * zVal ^ e * ∏ p ∈ P, p → q ∈ P := by
    intro q hq hq2 hqz hd
    have hqn: q ∣ n := by
      have h2n: q ∣ 2 * n := by
        rw [hn_prod]
        convert hd using 1
        ring
      rcases hq.dvd_mul.mp h2n with hq_2 | hq_n
      · exact (hq2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) hq_2) hq.two_le)).elim
      · exact hq_n
    exact mem_erase.mpr ⟨hqz, mem_erase.mpr ⟨hq2,
      Nat.mem_primeFactors.mpr ⟨hq, hqn, hpos.ne'⟩⟩⟩
  have hnot_sq_rhs: ∀ q:ℕ, q.Prime → q ≠ 2 → q ≠ zVal →
      ¬ q^2 ∣ 2^(a+1) * zVal ^ e * ∏ p ∈ P, p := by
    intro q hq hq2 hqz hq2d
    have h2n: q^2 ∣ 2 * n := by
      rw [hn_prod]
      convert hq2d using 1
      ring
    have hcop: Nat.Coprime (q^2) 2 := (hq.coprime_iff_not_dvd.mpr fun h =>
      hq2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) h) hq.two_le)).pow_left 2
    have hqn: q^2 ∣ n := hcop.dvd_of_dvd_mul_left h2n
    exact hqz ((hrep q).mp ⟨hq, hq2, hqn⟩)
  have hclosed: ∀ p ∈ P, ∀ q:ℕ, q.Prime → q ≠ 2 → q ≠ zVal → q ∣ p+1 → q ∈ P := by
    intro p hp q hq hq2 hqz hd
    refine hdvd_rhs_mem q hq hq2 hqz ?_
    rw [← hbal']
    exact hd.trans ((dvd_prod_of_mem (fun x => x+1) hp).trans (dvd_mul_left _ _))
  have hsqfree: ∀ p ∈ P, ∀ q:ℕ, q.Prime → q ≠ 2 → q ≠ zVal → ¬ q^2 ∣ p+1 := by
    intro p hp q hq hq2 hqz hd
    refine hnot_sq_rhs q hq hq2 hqz ?_
    rw [← hbal']
    exact hd.trans ((dvd_prod_of_mem (fun x => x+1) hp).trans (dvd_mul_left _ _))
  have huniq: ∀ q:ℕ, q.Prime → q ≠ 2 → q ≠ zVal →
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁+1 → q ∣ p₂+1 → p₁ = p₂ := by
    intro q hq hq2 hqz p₁ hp₁ p₂ hp₂ hd1 hd2
    by_contra hne
    refine hnot_sq_rhs q hq hq2 hqz ?_
    rw [← hbal']
    have hp₂': p₂ ∈ P.erase p₁ := mem_erase.mpr ⟨Ne.symm hne, hp₂⟩
    have hprod_eq: ∏ p ∈ P, (p+1) = (p₁+1)*((p₂+1) * ∏ p ∈ (P.erase p₁).erase p₂, (p+1)) := by
      rw [← mul_prod_erase P (fun x => x+1) hp₁,
        ← mul_prod_erase (P.erase p₁) (fun x => x+1) hp₂']
    have hq2d: q^2 ∣ (p₁+1)*(p₂+1) := by
      rw [sq]
      exact mul_dvd_mul hd1 hd2
    have hprod_dvd: (p₁+1)*(p₂+1) ∣ ∏ p ∈ P, (p+1) := by
      rw [hprod_eq, ← mul_assoc]
      exact dvd_mul_right _ _
    exact (hq2d.trans hprod_dvd).trans (dvd_mul_left _ _)
  have hmod3: ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ % 3 = 2 → p₂ % 3 = 2 → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ h1 h2
    exact huniq 3 (by norm_num) (by decide) (by decide) p₁ hp₁ p₂ hp₂ (by omega) (by omega)
  have hprod_pos: (0:ℚ) < ∏ p ∈ P, (p:ℚ) :=
    prod_pos fun p hp => Nat.cast_pos.mpr (hP_prime p hp).1.pos
  have hprod_eq_rat: ∏ p ∈ P, (((p:ℚ)+1)/(p:ℚ)) =
      2*(((2 ^ a:ℕ):ℚ)/((2 ^ a+1:ℕ):ℚ))*(((zVal ^ e:ℕ):ℚ)/((zVal ^ e+1:ℕ):ℚ)) := by
    have hbal_q: ((2 ^ a+1:ℕ):ℚ)*((zVal ^ e+1:ℕ):ℚ)*(∏ p ∈ P, ((p:ℚ)+1)) =
        2*((2 ^ a:ℕ):ℚ)*((zVal ^ e:ℕ):ℚ)*(∏ p ∈ P, (p:ℚ)) := by
      have hcast: (((2 ^ a+1)*(zVal ^ e+1) * ∏ p ∈ P, (p+1):ℕ):ℚ) =
          (((2^(a+1) * zVal ^ e * ∏ p ∈ P, p:ℕ):ℚ)) := by exact_mod_cast hbal'
      push_cast at hcast ⊢
      rw [pow_succ] at hcast
      linarith
    rw [prod_div_distrib]
    have h1: (0:ℚ) < ((2 ^ a+1:ℕ):ℚ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have h2: (0:ℚ) < ((zVal ^ e+1:ℕ):ℚ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    field_simp [hprod_pos.ne', h1.ne', h2.ne']
    linarith
  have hprod_lt: ∏ p ∈ P, (((p:ℚ)+1)/(p:ℚ)) < 2 := by
    rw [hprod_eq_rat]
    have h1: (((2 ^ a:ℕ):ℚ)/((2 ^ a+1:ℕ):ℚ)) < 1 := by
      rw [div_lt_one (Nat.cast_pos.mpr (Nat.succ_pos _))]
      exact Nat.cast_lt.mpr (Nat.lt_succ_self _)
    have h2: (((zVal ^ e:ℕ):ℚ)/((zVal ^ e+1:ℕ):ℚ)) < 1 := by
      rw [div_lt_one (Nat.cast_pos.mpr (Nat.succ_pos _))]
      exact Nat.cast_lt.mpr (Nat.lt_succ_self _)
    have h1p: 0 < (((2 ^ a:ℕ):ℚ)/((2 ^ a+1:ℕ):ℚ)) :=
      div_pos (Nat.cast_pos.mpr (Nat.pow_pos (by decide))) (Nat.cast_pos.mpr (Nat.succ_pos _))
    exact mul_lt_two_rat h1p h1 h2
  have hprod_gt: (((2 * zVal^2 - 1:ℕ):ℚ)/((zVal^2+1:ℕ):ℚ)) <
      ∏ p ∈ P, (((p:ℚ)+1)/(p:ℚ)) := by
    rw [hprod_eq_rat]
    have h2a_ge: (2:ℕ)^60 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha_ge
    have hze_ge: zVal^2 ≤ zVal ^ e := Nat.pow_le_pow_right (by have := zVal_ge_four; omega) he_ge2
    have h2a_q: ((2^60:ℕ):ℚ)/((2^60+1:ℕ):ℚ) ≤
        ((2 ^ a:ℕ):ℚ)/((2 ^ a+1:ℕ):ℚ) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
      exact frac_mono_rat (Nat.cast_nonneg _) (by exact_mod_cast h2a_ge)
    have hze_q: ((zVal^2:ℕ):ℚ)/((zVal^2+1:ℕ):ℚ) ≤
        ((zVal ^ e:ℕ):ℚ)/((zVal ^ e+1:ℕ):ℚ) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
      exact frac_mono_rat (Nat.cast_nonneg _) (by exact_mod_cast hze_ge)
    have hnum_lt: (((2 * zVal^2 - 1:ℕ):ℚ)/((zVal^2+1:ℕ):ℚ)) <
        2*(((2^60:ℕ):ℚ)/((2^60+1:ℕ):ℚ)) *
          (((zVal^2:ℕ):ℚ)/((zVal^2+1:ℕ):ℚ)) := by
      norm_num [zVal]
    have hmul_le: 2*(((2^60:ℕ):ℚ)/((2^60+1:ℕ):ℚ)) *
          (((zVal^2:ℕ):ℚ)/((zVal^2+1:ℕ):ℚ)) ≤
        2*(((2 ^ a:ℕ):ℚ)/((2 ^ a+1:ℕ):ℚ)) *
          (((zVal ^ e:ℕ):ℚ)/((zVal ^ e+1:ℕ):ℚ)) := by
      have hpos1: (0:ℚ) ≤ 2*(((2^60:ℕ):ℚ)/((2^60+1:ℕ):ℚ)) :=
        mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hpos2: (0:ℚ) ≤ ((zVal ^ e:ℕ):ℚ)/((zVal ^ e+1:ℕ):ℚ) :=
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      calc
        2*(((2^60:ℕ):ℚ)/((2^60+1:ℕ):ℚ)) *
            (((zVal^2:ℕ):ℚ)/((zVal^2+1:ℕ):ℚ))
          ≤ 2*(((2^60:ℕ):ℚ)/((2^60+1:ℕ):ℚ)) *
            (((zVal ^ e:ℕ):ℚ)/((zVal ^ e+1:ℕ):ℚ)) :=
            mul_le_mul_of_nonneg_left hze_q hpos1
        _ ≤ 2*(((2 ^ a:ℕ):ℚ)/((2 ^ a+1:ℕ):ℚ)) *
            (((zVal ^ e:ℕ):ℚ)/((zVal ^ e+1:ℕ):ℚ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2a_q (by norm_num)) hpos2
    exact lt_of_lt_of_le hnum_lt hmul_le
  exact ⟨P, ⟨hP_prime, hclosed, hsqfree, huniq, hmod3, hprod_lt, hprod_gt⟩⟩
private noncomputable def gFunc (p:ℕ): ℕ :=
  let s := ((p+1).primeFactors.erase 2).erase zVal
  if h: s.Nonempty then s.min' h else 0
private lemma gFunc_ne_zero {p:ℕ} (hg: gFunc p ≠ 0) :
    (gFunc p).Prime ∧ gFunc p ≠ 2 ∧ gFunc p ≠ zVal ∧ gFunc p ∣ p+1 ∧
      ∀ q:ℕ, q.Prime → q ≠ 2 → q ≠ zVal → q ∣ p+1 → gFunc p ≤ q := by
  unfold gFunc at hg ⊢
  dsimp only at hg ⊢
  split_ifs at hg ⊢ with h
  · have hmem := Finset.min'_mem _ h
    have h1 := mem_erase.mp hmem
    have h2 := mem_erase.mp h1.2
    refine ⟨Nat.prime_of_mem_primeFactors h2.2, h2.1, h1.1, Nat.dvd_of_mem_primeFactors h2.2, ?_⟩
    intro q hq hq2 hqz hqd
    refine Finset.min'_le _ q ?_
    exact mem_erase.mpr ⟨hqz, mem_erase.mpr ⟨hq2,
      Nat.mem_primeFactors.mpr ⟨hq, hqd, by omega⟩⟩⟩
  · exact (hg rfl).elim
private lemma gFunc_eq_zero_form {p:ℕ} (hg: gFunc p = 0) :
    p+1 = 2^((p+1).factorization 2) * zVal^((p+1).factorization zVal) := by
  have hempty: ((p+1).primeFactors.erase 2).erase zVal = ∅ := by
    by_contra hne
    have hnon: (((p+1).primeFactors.erase 2).erase zVal).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr hne
    have hg_eq: gFunc p = (((p+1).primeFactors.erase 2).erase zVal).min' hnon := by
      unfold gFunc; exact dif_pos hnon
    have hmem := Finset.min'_mem _ hnon
    have hp := Nat.prime_of_mem_primeFactors (mem_erase.mp (mem_erase.mp hmem).2).2
    have hpos := hp.pos
    omega
  have hsub: (p+1).primeFactors ⊆ {2, zVal} := by
    intro q hq
    simp only [mem_insert, mem_singleton]
    by_contra hnot
    push Not at hnot
    have hmem: q ∈ ((p+1).primeFactors.erase 2).erase zVal :=
      mem_erase.mpr ⟨hnot.2, mem_erase.mpr ⟨hnot.1, hq⟩⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty q hmem
  have hself := (prod_primeFactors_pow_self (by omega: p+1 ≠ 0)).symm
  conv_lhs => rw [hself]
  have hdisj: (2:ℕ) ∉ ({zVal}: Finset ℕ) := by simp [zVal]
  have hprod_big: ∏ q ∈ ({2, zVal}: Finset ℕ), q^(p+1).factorization q =
      2^(p+1).factorization 2 * zVal^(p+1).factorization zVal := by
    rw [prod_insert hdisj, prod_singleton]
  rw [← hprod_big]
  refine prod_subset hsub ?_
  intro q _ hq_not
  have hz: (p+1).factorization q = 0 := by
    by_contra hne0
    exact hq_not (Nat.support_factorization (p+1) ▸ Finsupp.mem_support_iff.mpr hne0)
  rw [hz, pow_zero]
private def R0List: List ℕ :=
  [3,7,31,127,8191,131071,524287,2147483647,2748779085823]
private def tailNum: ℕ := 2^59*(2^42 * zVal)*(zVal^2+2)
private def tailDen: ℕ := (2^59 - 1)*(2^42 * zVal - 1)*(zVal^2 - 2)
private def lowNum: ℕ := 2 * zVal^2 - 1
private def lowDen: ℕ := zVal^2+1
private def verifiedPrimes: List ℕ :=
  [3,5,7,11,13,17,19,23,29,31,37,43,61,67,71,73,89,101,103,127,
   173,223,241,257,269,349,461,467,631,701,3967,8191,155383]
private lemma verifiedPrimes_prime: ∀ r ∈ verifiedPrimes, r.Prime ∧ r ≠ 2 ∧ r ≠ zVal := by
  intro r hr
  simp only [verifiedPrimes, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;>
    refine ⟨by norm_num, by decide, by decide⟩
private def checkMersenneWits (wits: List (ℕ × ℕ)): Bool :=
  (List.range 61).all fun k =>
    if k < 2 || [2,3,5,7,13,17,19,31].contains k then true
    else
      match wits.find? (fun x => x.1 == k) with
      | some (_, d) =>
        let v := 2 ^ k - 1
        decide (1 < d ∧ d < v ∧ v % d = 0)
      | none => false
private lemma checkMersenneWits_sound (wits: List (ℕ × ℕ))
    (hok: checkMersenneWits wits = true) {k:ℕ} (hk2: 2 ≤ k) (hk60: k ≤ 60)
    (hp: (2 ^ k - 1).Prime): 2 ^ k - 1 ∈ R0List := by
  have hall := List.all_eq_true.mp hok k (List.mem_range.mpr (by omega))
  by_cases hmem: k ∈ ([2,3,5,7,13,17,19,31]: List ℕ)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · exfalso
    have hcond: (k < 2 || [2,3,5,7,13,17,19,31].contains k) = false := by
      simp [show ¬ k < 2 by omega, hmem]
    rw [hcond, if_neg (by decide)] at hall
    cases hfind: wits.find? (fun x => x.1 == k) with
    | none => rw [hfind] at hall; simp at hall
    | some xd =>
      rw [hfind] at hall
      rcases xd with ⟨_, d⟩
      simp only [decide_eq_true_eq] at hall
      have hdvd: d ∣ 2 ^ k - 1 := Nat.dvd_of_mod_eq_zero hall.2.2
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega
private def checkZ1Wits (wits: List (ℕ × ℕ)): Bool :=
  (List.range 22).all fun m =>
    if m == 0 || m == 7 then true
    else
      match wits.find? (fun x => x.1 == m) with
      | some (_, d) =>
        let v := 2^(2 * m) * zVal - 1
        decide (1 < d ∧ d < v ∧ v % d = 0)
      | none => false
private lemma checkZ1Wits_sound (wits: List (ℕ × ℕ))
    (hok: checkZ1Wits wits = true) {m:ℕ} (hm1: 1 ≤ m) (hm21: m ≤ 21)
    (hp: (2^(2 * m) * zVal - 1).Prime): 2^(2 * m) * zVal - 1 ∈ R0List := by
  have hall := List.all_eq_true.mp hok m (List.mem_range.mpr (by omega))
  by_cases h7: m = 7
  · subst h7; decide
  · exfalso
    have hcond: (m == 0 || m == 7) = false := by
      simp [show m ≠ 0 by omega, h7]
    rw [hcond, if_neg (by decide)] at hall
    cases hfind: wits.find? (fun x => x.1 == m) with
    | none => rw [hfind] at hall; simp at hall
    | some xd =>
      rw [hfind] at hall
      rcases xd with ⟨_, d⟩
      simp only [decide_eq_true_eq] at hall
      have hdvd: d ∣ 2^(2 * m) * zVal - 1 := Nat.dvd_of_mod_eq_zero hall.2.2
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega
private lemma tail_prod_le {S: Finset ℕ}
    (hPrime: ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ zVal)
    (hg0: ∀ p ∈ S, gFunc p = 0)
    (hnotR0: ∀ p ∈ S, p ∉ R0List)
    (mwits zwits: List (ℕ × ℕ))
    (hmok: checkMersenneWits mwits = true)
    (hzok: checkZ1Wits zwits = true) :
    ∏ p ∈ S, B p ≤ (tailNum:ℚ)/(tailDen:ℚ) := by
  let TM: Finset ℕ := S.filter (fun p => (p+1).factorization zVal = 0)
  let TZ1: Finset ℕ := S.filter (fun p => (p+1).factorization zVal = 1)
  let TZ2: Finset ℕ := S.filter (fun p => 2 ≤ (p+1).factorization zVal)
  have hpart: S = TM ∪ (TZ1 ∪ TZ2) := by
    ext p
    simp only [TM, TZ1, TZ2, mem_union, mem_filter]
    constructor
    · intro hp
      rcases Nat.eq_zero_or_pos ((p+1).factorization zVal) with h0 | hpos
      · exact Or.inl ⟨hp, h0⟩
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hge2
        · exact Or.inr (Or.inl ⟨hp, h1.symm⟩)
        · exact Or.inr (Or.inr ⟨hp, hge2⟩)
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hd1: Disjoint TM (TZ1 ∪ TZ2) := by
    rw [disjoint_left]
    intro p hp1 hp2
    have h0 := (mem_filter.mp hp1).2
    rcases mem_union.mp hp2 with h | h <;> have := (mem_filter.mp h).2 <;> omega
  have hd2: Disjoint TZ1 TZ2 := by
    rw [disjoint_left]
    intro p hp1 hp2
    have h1 := (mem_filter.mp hp1).2
    have h2 := (mem_filter.mp hp2).2
    omega
  rw [hpart, prod_union hd1, prod_union hd2]
  have hTM_le: ∏ p ∈ TM, B p ≤ ((2^59:ℕ):ℚ)/((2^59 - 1:ℕ):ℚ) := by
    have hform: ∀ p ∈ TM, ∃ k:ℕ, 61 ≤ k ∧ p = 2 ^ k - 1 := by
      intro p hp
      have hpS := (mem_filter.mp hp).1
      have hj0 := (mem_filter.mp hp).2
      have hfeq := gFunc_eq_zero_form (hg0 p hpS)
      rw [hj0, pow_zero, mul_one] at hfeq
      set k := (p+1).factorization 2
      have hpeq: p = 2 ^ k - 1 := by omega
      have hpp := (hPrime p hpS).1
      have hp3: 3 ≤ p := by
        have := hpp.two_le
        have := (hPrime p hpS).2.1
        omega
      have hk2: 2 ≤ k := by
        by_contra hlt
        have: k = 0 ∨ k = 1 := by omega
        rcases this with hk | hk <;> rw [hk] at hpeq <;> omega
      have hk61: 61 ≤ k := by
        by_contra hlt
        exact hnotR0 p hpS (hpeq ▸ checkMersenneWits_sound mwits hmok hk2 (by omega) (hpeq ▸ hpp))
      exact ⟨k, hk61, hpeq⟩
    have htb := tail_bound TM.card TM (2^61 - 1) rfl (by decide)
      (fun p hp => by
        obtain ⟨k, hk, rfl⟩ := hform p hp
        have hle := Nat.pow_le_pow_right (by decide: 1 ≤ 2) hk
        omega)
      (fun p hp q hq hlt => by
        obtain ⟨kp, hkp, rfl⟩ := hform p hp
        obtain ⟨kq, hkq, rfl⟩ := hform q hq
        have hklt: kp < kq := by
          by_contra hge
          have := Nat.pow_le_pow_right (by decide: 1 ≤ 2) (by omega: kq ≤ kp)
          omega
        have hpow: 2*2 ^ kp ≤ 2 ^ kq := by
          calc 2*2 ^ kp = 2^(kp+1) := by ring
            _ ≤ 2 ^ kq := Nat.pow_le_pow_right (by decide) hklt
        omega)
    refine htb.trans_eq ?_
    norm_num
  have hTZ1_le: ∏ p ∈ TZ1, B p ≤ ((2^42 * zVal:ℕ):ℚ)/((2^42 * zVal - 1:ℕ):ℚ) := by
    have hform: ∀ p ∈ TZ1, ∃ m:ℕ, 22 ≤ m ∧ p = 2^(2 * m) * zVal - 1 := by
      intro p hp
      have hpS := (mem_filter.mp hp).1
      have hj1 := (mem_filter.mp hp).2
      have hfeq := gFunc_eq_zero_form (hg0 p hpS)
      rw [hj1, pow_one] at hfeq
      set k := (p+1).factorization 2
      have hpeq: p = 2 ^ k * zVal - 1 := by omega
      have hpp := (hPrime p hpS).1
      have hk1: 1 ≤ k := by
        have h2d: 2 ∣ p+1 := by
          rcases hpp.eq_two_or_odd with h2 | hodd
          · exact ((hPrime p hpS).2.1 h2).elim
          · omega
        exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2d
      have hkeven: k % 2 = 0 := by
        by_contra hodd
        have h2mod: 2 ^ k % 3 = 2 := by
          obtain ⟨t, ht⟩: ∃ t, k = 2 * t+1 := ⟨k/2, by omega⟩
          rw [ht, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
          norm_num
        have hzmod: zVal % 3 = 2 := by decide
        have hp_gt3: 3 < p := by
          have h1: 2 * zVal ≤ 2 ^ k * zVal :=
            Nat.mul_le_mul_right zVal (Nat.le_self_pow (by omega) 2)
          have hz4 := zVal_ge_four
          omega
        have h3d: 3 ∣ p := by
          apply Nat.dvd_of_mod_eq_zero
          have hmul: (2 ^ k * zVal) % 3 = 1 := by rw [Nat.mul_mod, h2mod, hzmod]
          have hpos: 1 ≤ 2 ^ k * zVal :=
            Nat.mul_pos (Nat.pow_pos (by decide)) (by have := zVal_ge_four; omega)
          omega
        rcases hpp.eq_one_or_self_of_dvd 3 h3d with h1 | h2 <;> omega
      obtain ⟨m, hm⟩: ∃ m, k = 2 * m := ⟨k/2, by omega⟩
      have hm1: 1 ≤ m := by omega
      have hpeq': p = 2^(2 * m) * zVal - 1 := by rw [← hm]; exact hpeq
      have hm22: 22 ≤ m := by
        by_contra hlt
        exact hnotR0 p hpS (hpeq' ▸ checkZ1Wits_sound zwits hzok hm1 (by omega) (hpeq' ▸ hpp))
      exact ⟨m, hm22, hpeq'⟩
    have hz1_ge4: 4 ≤ 2^44 * zVal - 1 := by unfold zVal; norm_num
    have htb := tail_bound TZ1.card TZ1 (2^44 * zVal - 1) rfl hz1_ge4
      (fun p hp => by
        obtain ⟨m, hm, rfl⟩ := hform p hp
        have hle := Nat.pow_le_pow_right (by decide: 1 ≤ 2) (by omega: 44 ≤ 2 * m)
        have hmul := Nat.mul_le_mul_right zVal hle
        omega)
      (fun p hp q hq hlt => by
        obtain ⟨mp, hmp, rfl⟩ := hform p hp
        obtain ⟨mq, hmq, rfl⟩ := hform q hq
        have hmlt: mp < mq := by
          by_contra hge
          have := Nat.mul_le_mul_right zVal (Nat.pow_le_pow_right (by decide: 1 ≤ 2) (by omega: 2 * mq ≤ 2 * mp))
          omega
        have hpow: 2*2^(2 * mp) ≤ 2^(2 * mq) := by
          calc 2*2^(2 * mp) = 2^(2 * mp+1) := by ring
            _ ≤ 2^(2 * mq) := Nat.pow_le_pow_right (by decide) (by omega)
        have hmul := Nat.mul_le_mul_right zVal hpow
        have hre: 2*(2^(2 * mp) * zVal) ≤ 2^(2 * mq) * zVal := by
          simpa [mul_assoc] using hmul
        have hpos: 1 ≤ 2^(2 * mp) * zVal :=
          Nat.mul_pos (Nat.pow_pos (by decide)) (by have := zVal_ge_four; omega)
        omega)
    refine htb.trans_eq ?_
    have h44: 1 ≤ 2^44 * zVal := by unfold zVal; norm_num
    have h42: 1 ≤ 2^42 * zVal := by unfold zVal; norm_num
    rw [Nat.cast_sub h44, Nat.cast_sub h42]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hz1: (4:ℚ) ≤ (zVal:ℚ) := by exact_mod_cast zVal_ge_four
    have hd1: (2:ℚ)^44*(zVal:ℚ) - 1 - 3 ≠ 0 := by linarith
    have hd2: (2:ℚ)^42*(zVal:ℚ) - 1 ≠ 0 := by linarith
    field_simp [hd1, hd2]
    ring
  have hTZ2_le: ∏ p ∈ TZ2, B p ≤ ((zVal^2+2:ℕ):ℚ)/((zVal^2 - 2:ℕ):ℚ) := by
    set J: Finset ℕ := TZ2.image (fun p => (p+1).factorization zVal)
    rw [← prod_fiberwise_of_maps_to (s := TZ2) (t := J)
      (g := fun p => (p+1).factorization zVal) (f := B)
      (fun p hp => mem_image_of_mem _ hp)]
    have hfib: ∀ j ∈ J,
        ∏ p ∈ TZ2.filter (fun p => (p+1).factorization zVal = j), B p ≤
          ((zVal ^ j:ℕ):ℚ)/(((zVal ^ j:ℕ):ℚ) - 2) := by
      intro j hj
      obtain ⟨p₀, hp₀, rfl⟩ := mem_image.mp hj
      have hj2: 2 ≤ (p₀+1).factorization zVal := (mem_filter.mp hp₀).2
      let Fj := TZ2.filter (fun p => (p+1).factorization zVal = (p₀+1).factorization zVal)
      have hform: ∀ p ∈ Fj, ∃ k:ℕ, 1 ≤ k ∧ p = 2 ^ k * zVal^((p₀+1).factorization zVal) - 1 := by
        intro p hp
        have hpTZ2 := (mem_filter.mp hp).1
        have hpS := (mem_filter.mp hpTZ2).1
        have hj_eq := (mem_filter.mp hp).2
        have hfeq := gFunc_eq_zero_form (hg0 p hpS)
        rw [hj_eq] at hfeq
        have hpp := (hPrime p hpS).1
        have hk1: 1 ≤ (p+1).factorization 2 := by
          have h2d: 2 ∣ p+1 := by
            rcases hpp.eq_two_or_odd with h2 | hodd
            · exact ((hPrime p hpS).2.1 h2).elim
            · omega
          exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2d
        exact ⟨(p+1).factorization 2, hk1, by omega⟩
      set Z := zVal^((p₀+1).factorization zVal)
      have hZ_ge4: 4 ≤ Z := zVal_sq_ge_four.trans (Nat.pow_le_pow_right (by have := zVal_ge_four; omega) hj2)
      have hzj_ge4: 4 ≤ 2 * Z - 1 := by omega
      have htb := tail_bound Fj.card Fj (2 * Z - 1) rfl hzj_ge4
        (fun p hp => by
          obtain ⟨k, hk, hp_eq⟩ := hform p hp
          have h2le: 2 ≤ 2 ^ k := by
            calc 2 = 2^1 := by ring
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
          have := Nat.mul_le_mul_right Z h2le
          omega)
        (fun p hp q hq hlt => by
          obtain ⟨kp, hkp, hp_eq⟩ := hform p hp
          obtain ⟨kq, hkq, hq_eq⟩ := hform q hq
          have hklt: kp < kq := by
            by_contra hge
            have := Nat.mul_le_mul_right Z
              (Nat.pow_le_pow_right (by decide: 1 ≤ 2) (by omega: kq ≤ kp))
            omega
          have hpow: 2*2 ^ kp ≤ 2 ^ kq := by
            calc 2*2 ^ kp = 2^(kp+1) := by ring
              _ ≤ 2 ^ kq := Nat.pow_le_pow_right (by decide) hklt
          have hmul := Nat.mul_le_mul_right Z hpow
          have hre: 2*(2 ^ kp * Z) ≤ 2 ^ kq * Z := by
            simpa [mul_assoc] using hmul
          have hpos: 1 ≤ 2 ^ kp * Z :=
            Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
          omega)
      refine htb.trans_eq ?_
      have hposz: 1 ≤ 2 * Z := by omega
      rw [Nat.cast_sub hposz, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have hz4: (4:ℚ) ≤ (Z:ℚ) := by exact_mod_cast hZ_ge4
      have hdiv: (2*(Z:ℚ) - 1+1)/(2*(Z:ℚ) - 1 - 3) = (Z:ℚ)/((Z:ℚ) - 2) := by
        rw [div_eq_div_iff (by linarith) (by linarith)]
        ring
      exact hdiv
    have htb2 := tail_bound_z2 zVal zVal_ge_four J.card J 2 rfl (by decide) (fun j hj => by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
      exact (mem_filter.mp hp).2)
    have heq2: (((zVal^2:ℕ):ℚ)+2)/(((zVal^2:ℕ):ℚ) - 2) =
        ((zVal^2+2:ℕ):ℚ)/((zVal^2 - 2:ℕ):ℚ) := by
      have h2: 2 ≤ zVal^2 := by have := zVal_sq_ge_four; omega
      rw [Nat.cast_add, Nat.cast_sub h2, Nat.cast_ofNat]
    refine (prod_le_prod (fun j _ => prod_nonneg fun p hp =>
      (B_pos (hPrime p (mem_filter.mp (mem_filter.mp hp).1).1).1.two_le).le) hfib).trans
      (htb2.trans_eq heq2)
  have h1p: 0 ≤ ∏ p ∈ TM, B p :=
    prod_nonneg fun p hp => (B_pos (hPrime p (mem_filter.mp hp).1).1.two_le).le
  have h2p: 0 ≤ ∏ p ∈ TZ1, B p :=
    prod_nonneg fun p hp => (B_pos (hPrime p (mem_filter.mp hp).1).1.two_le).le
  have h3p: 0 ≤ ∏ p ∈ TZ2, B p :=
    prod_nonneg fun p hp => (B_pos (hPrime p (mem_filter.mp hp).1).1.two_le).le
  have hTM_nn: (0:ℚ) ≤ ((2^59:ℕ):ℚ)/((2^59 - 1:ℕ):ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hTZ1_nn: (0:ℚ) ≤ ((2^42 * zVal:ℕ):ℚ)/((2^42 * zVal - 1:ℕ):ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hmul := mul_le_mul hTM_le (mul_le_mul hTZ1_le hTZ2_le h3p hTZ1_nn)
    (mul_nonneg h2p h3p) hTM_nn
  refine hmul.trans_eq ?_
  rw [div_mul_div_comm, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul,
    ← Nat.cast_mul, ← Nat.cast_mul, ← mul_assoc, ← mul_assoc]
  rfl
private inductive LinearWit where
  | ez
  | ip
  | m3
  | cp (d:ℕ)
  | so (r:ℕ)
  | uo (r:ℕ)
  | sq (r:ℕ)
  | sn (r:ℕ)
  deriving Repr
private inductive Cert where
  | ovf
  | udf
  | dr (m:ℕ) (cOut: Cert)
  | br (m:ℕ) (cIn cOut: Cert)
  | rf (q pf:ℕ) (nxt: Cert)
  | rd (q newLB pf:ℕ) (wits: List (ℕ × ℕ)) (nxt: Cert)
  | rl (q newLB pf k0:ℕ) (lwits: List LinearWit) (nxt: Cert)
  | bp (q pm:ℕ) (extra: List ℕ) (cIn cOut: Cert)
private structure State where
  pIn: List ℕ
  used: List ℕ
  hasMod2: Bool
  roots: List ℕ
  lbs: List (ℕ × ℕ)
private def prodNum: List ℕ → ℕ
  | [] => 1
  | x :: xs => (x+1) * prodNum xs
private def prodDen: List ℕ → ℕ
  | [] => 1
  | x :: xs => x * prodDen xs
private def prodBNum: List ℕ → ℕ
  | [] => 1
  | x :: xs => (x+1) * prodBNum xs
private def prodBDen: List ℕ → ℕ
  | [] => 1
  | x :: xs => (x - 1) * prodBDen xs
private def lookupLB: List (ℕ × ℕ) → ℕ → ℕ
  | [], q => 2 * q - 1
  | (k, v) :: rest, q => if k == q then v else lookupLB rest q
private def addUnique (xs acc: List ℕ): List ℕ :=
  xs.foldl (fun a x => if a.contains x then a else x :: a) acc
private def genDs (limit q:ℕ): List ℕ → List ℕ
  | [] => [1]
  | r :: rs =>
    let rest := genDs limit q rs
    rest ++ (rest.map (· * r)).filter (fun d => decide (2 * d * q - 1 < limit))
private def checkKilled (st: State) (wits: List (ℕ × ℕ)) (p:ℕ): Bool :=
  if p == zVal || st.pIn.contains p || (st.hasMod2 && p % 3 == 2) then true
  else
    match wits.find? (fun x => x.1 == p) with
    | some (_, d) => decide (1 < d ∧ d < p ∧ p % d = 0)
    | none => false
private def checkPow2 (st: State) (oldLB newLB:ℕ) (wits: List (ℕ × ℕ)): ℕ → ℕ → Bool
  | _, 0 => false
  | cur, fuel+1 =>
    if newLB ≤ cur - 1 then true
    else
      let ok := if cur - 1 < oldLB then true else checkKilled st wits (cur - 1)
      ok && checkPow2 st oldLB newLB wits (2 * cur) fuel
private def checkLinearWit (st: State) (q pf k:ℕ): LinearWit → Bool
  | .ez => k * q - 1 == zVal
  | .ip => st.pIn.contains (k * q - 1)
  | .m3 => st.hasMod2 && (k * q - 1) % 3 == 2
  | .cp d =>
    let p := k * q - 1
    decide (1 < d ∧ d < p ∧ p % d = 0)
  | .so r => verifiedPrimes.contains r && decide (r < q ∧ k % r = 0)
  | .uo r => st.used.contains r && decide (k % r = 0)
  | .sq r => verifiedPrimes.contains r && decide (r ≠ zVal ∧ (k * q) % (r * r) = 0)
  | .sn r => verifiedPrimes.contains r && decide (r ≠ zVal ∧ k % r = 0 ∧ r < pf) && !(st.pIn.contains r)
private def checkLinear (st: State) (q newLB pf:ℕ): ℕ → List LinearWit → Bool
  | k, [] => decide (newLB ≤ k * q - 1)
  | k, w :: ws => checkLinearWit st q pf k w && checkLinear st q newLB pf (k+2) ws
private def checkCert: Cert → State → Bool
  | .ovf, st => decide (2 * prodDen st.pIn ≤ prodNum st.pIn)
  | .udf, st =>
    let openQs := st.pIn.filter (fun q => !(st.used.contains q))
    let openLBs := openQs.map (lookupLB st.lbs)
    if !(openLBs.all (fun x => decide (2 ≤ x))) || !(st.roots.all (fun m => decide (2 ≤ m))) then false
    else
      let num := prodNum st.pIn * prodBNum st.roots * prodBNum openLBs * tailNum
      let den := prodDen st.pIn * prodBDen st.roots * prodBDen openLBs * tailDen
      decide (num * lowDen ≤ den * lowNum)
  | .dr m cOut, st =>
    if !(st.roots.contains m) || st.pIn.contains m || m == 0 then false
    else if !(decide (2 * prodDen st.pIn * m ≤ prodNum st.pIn*(m+1))) then false
    else checkCert cOut { st with roots := st.roots.filter (fun x => x != m) }
  | .br m cIn cOut, st =>
    if !(st.roots.contains m) || st.pIn.contains m then false
    else
      let stIn := { st with
        pIn := m :: st.pIn
        hasMod2 := st.hasMod2 || (m % 3 == 2)
        roots := st.roots.filter (fun x => x != m) }
      let stOut := { st with roots := st.roots.filter (fun x => x != m) }
      checkCert cIn stIn && checkCert cOut stOut
  | .rf q pf nxt, st =>
    if pf < 2 then false
    else if !(decide (2 * prodDen st.pIn*(pf - 1) ≤ prodNum st.pIn * pf)) then false
    else checkCert nxt { st with lbs := (q, pf) :: st.lbs }
  | .rd q newLB pf wits nxt, st =>
    if !(st.pIn.contains q) || q < 2 || pf < 2 then false
    else
      let oldLB := lookupLB st.lbs q
      if newLB < oldLB then false
      else if !(decide (2 * prodDen st.pIn*(pf - 1) ≤ prodNum st.pIn * pf)) then false
      else if !(decide (newLB ≤ 2 * q * min pf zVal - 1)) then false
      else
        let openAbove := st.pIn.filter (fun r => !(st.used.contains r) && decide (q < r))
        let Ds := genDs newLB q openAbove
        let fuel := Nat.log2 newLB+3
        if !(Ds.all (fun d => checkPow2 st oldLB newLB wits (2 * d * q) fuel)) then false
        else checkCert nxt { st with lbs := (q, newLB) :: st.lbs }
  | .rl q newLB pf k0 lwits nxt, st =>
    if !(st.pIn.contains q) || q < 2 || pf < 2 then false
    else
      let oldLB := lookupLB st.lbs q
      if newLB < oldLB then false
      else if !(decide (2 * prodDen st.pIn*(pf - 1) ≤ prodNum st.pIn * pf)) then false
      else if k0 < 2 || k0 % 2 != 0 then false
      else if !(k0 == 2 || decide ((k0 - 2) * q - 1 < oldLB)) then false
      else if !(checkLinear st q newLB pf k0 lwits) then false
      else checkCert nxt { st with lbs := (q, newLB) :: st.lbs }
  | .bp q pm extra cIn cOut, st =>
    if !(st.pIn.contains q) || st.used.contains q || st.pIn.contains pm || pm == zVal || pm < 2 then false
    else if (pm+1) % q != 0 then false
    else if lookupLB st.lbs q != pm then false
    else if !(extra.all (fun r => verifiedPrimes.contains r && decide (r ≠ zVal ∧ (pm+1) % r = 0))) then false
    else
      let stIn := { st with
        pIn := addUnique (pm :: extra) st.pIn
        used := q :: (extra ++ st.used)
        hasMod2 := st.hasMod2 || (pm % 3 == 2) || extra.any (fun r => r % 3 == 2) }
      let stOut := { st with lbs := (q, pm+1) :: st.lbs }
      checkCert cIn stIn && checkCert cOut stOut
private def StateValid (P: Finset ℕ) (st: State): Prop :=
  st.pIn.Nodup ∧
  (∀ p ∈ st.pIn, p ∈ P) ∧
  (∀ q ∈ st.used, ∀ p ∈ P, p ∉ st.pIn → ¬ q ∣ p+1) ∧
  (st.hasMod2 = true → ∀ p ∈ P, p ∉ st.pIn → p % 3 ≠ 2) ∧
  (∀ r ∈ R0List, r ∈ P → r ∈ st.pIn ∨ r ∈ st.roots) ∧
  (∀ x ∈ st.lbs, ∀ p ∈ P, p ∉ st.pIn → gFunc p = x.1 → x.2 ≤ p)
private lemma prodNum_div_prodDen: ∀ (xs: List ℕ), xs.Nodup → (∀ x ∈ xs, 0 < x) →
    ∏ x ∈ xs.toFinset, (((x:ℚ)+1)/(x:ℚ)) = (prodNum xs:ℚ)/(prodDen xs:ℚ) := by
  intro xs
  induction xs with
  | nil => intro _ _; simp [prodNum, prodDen]
  | cons a rest ih =>
    intro hnd hpos
    rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd_r⟩
    have hmem: a ∉ rest.toFinset := by simpa using ha_not
    have hrest_pos: ∀ x ∈ rest, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem a hx)
    have ha_pos: (0:ℚ) < (a:ℚ) := Nat.cast_pos.mpr (hpos a List.mem_cons_self)
    have hden_pos: 0 < prodDen rest := by
      clear ih hnd hnd_r ha_not hmem hpos ha_pos
      induction rest with
      | nil => decide
      | cons b bs ihb =>
        exact Nat.mul_pos (hrest_pos b List.mem_cons_self)
          (ihb (fun x hx => hrest_pos x (List.mem_cons_of_mem b hx)))
    rw [List.toFinset_cons, prod_insert hmem, ih hnd_r hrest_pos]
    simp only [prodNum, prodDen, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [div_mul_div_comm]
private lemma prodDen_pos: ∀ (xs: List ℕ), (∀ x ∈ xs, 0 < x) → 0 < prodDen xs := by
  intro xs
  induction xs with
  | nil => intro _; decide
  | cons a rest ih =>
    intro h
    exact Nat.mul_pos (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))
private lemma prodBDen_pos: ∀ (xs: List ℕ), (∀ x ∈ xs, 2 ≤ x) → 0 < prodBDen xs := by
  intro xs
  induction xs with
  | nil => intro _; decide
  | cons a rest ih =>
    intro h
    have ha := h a List.mem_cons_self
    exact Nat.mul_pos (by omega) (ih fun x hx => h x (List.mem_cons_of_mem a hx))
private lemma prodB_list_ge: ∀ (xs: List ℕ), (∀ x ∈ xs, 2 ≤ x) →
    ∏ x ∈ xs.toFinset, B x ≤ (prodBNum xs:ℚ)/(prodBDen xs:ℚ) := by
  intro xs
  induction xs with
  | nil => intro _; simp [prodBNum, prodBDen]
  | cons a rest ih =>
    intro hge
    have ha: 2 ≤ a := hge a List.mem_cons_self
    have hrest: ∀ x ∈ rest, 2 ≤ x := fun x hx => hge x (List.mem_cons_of_mem a hx)
    have hih := ih hrest
    have hden: 0 < prodBDen rest := prodBDen_pos rest hrest
    have hBa: B a = ((a+1:ℕ):ℚ)/((a - 1:ℕ):ℚ) := by
      dsimp only [B]
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega: 1 ≤ a), Nat.cast_one]
    have hsplit: (prodBNum (a :: rest):ℚ)/(prodBDen (a :: rest):ℚ) =
        B a*((prodBNum rest:ℚ)/(prodBDen rest:ℚ)) := by
      simp only [prodBNum, prodBDen, Nat.cast_mul, hBa]
      rw [div_mul_div_comm]
    rw [hsplit, List.toFinset_cons]
    by_cases hmem: a ∈ rest.toFinset
    · rw [insert_eq_of_mem hmem]
      calc ∏ x ∈ rest.toFinset, B x
          ≤ 1*((prodBNum rest:ℚ)/(prodBDen rest:ℚ)) := by rw [one_mul]; exact hih
        _ ≤ B a*((prodBNum rest:ℚ)/(prodBDen rest:ℚ)) :=
            mul_le_mul_of_nonneg_right (one_le_B ha) (by positivity)
    · rw [prod_insert hmem]
      exact mul_le_mul_of_nonneg_left hih (B_pos ha).le
private lemma prodB_map_ge: ∀ (xs: List ℕ) (f: ℕ → ℕ), xs.Nodup → (∀ x ∈ xs, 2 ≤ f x) →
    ∏ x ∈ xs.toFinset, B (f x) = (prodBNum (xs.map f):ℚ)/(prodBDen (xs.map f):ℚ) := by
  intro xs f
  induction xs with
  | nil => intro _ _; simp [prodBNum, prodBDen]
  | cons a rest ih =>
    intro hnd hge
    rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd_r⟩
    have hmem: a ∉ rest.toFinset := by simpa using ha_not
    have ha: 2 ≤ f a := hge a List.mem_cons_self
    have hrest: ∀ x ∈ rest, 2 ≤ f x := fun x hx => hge x (List.mem_cons_of_mem a hx)
    have hBa: B (f a) = ((f a+1:ℕ):ℚ)/((f a - 1:ℕ):ℚ) := by
      dsimp only [B]
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega: 1 ≤ f a), Nat.cast_one]
    rw [List.toFinset_cons, prod_insert hmem, ih hnd_r hrest]
    simp only [List.map_cons, prodBNum, prodBDen, Nat.cast_mul, hBa]
    rw [div_mul_div_comm]
private lemma prod_subset_le {P S: Finset ℕ} (hSP: S ⊆ P) (hP: ∀ p ∈ P, 0 < p) :
    ∏ p ∈ S, (((p:ℚ)+1)/(p:ℚ)) ≤ ∏ p ∈ P, (((p:ℚ)+1)/(p:ℚ)) := by
  rw [← prod_sdiff hSP]
  have h1: 1 ≤ ∏ p ∈ P \ S, (((p:ℚ)+1)/(p:ℚ)) :=
    one_le_prod_rat _ _ fun p hp => by
      have hp': (0:ℚ) < (p:ℚ) := Nat.cast_pos.mpr (hP p (mem_sdiff.mp hp).1)
      rw [one_le_div hp']
      linarith
  have h2: 0 ≤ ∏ p ∈ S, (((p:ℚ)+1)/(p:ℚ)) :=
    prod_nonneg fun p hp => by
      have: (0:ℚ) < (p:ℚ) := Nat.cast_pos.mpr (hP p (hSP hp))
      positivity
  calc ∏ p ∈ S, (((p:ℚ)+1)/(p:ℚ))
      = 1 * ∏ p ∈ S, (((p:ℚ)+1)/(p:ℚ)) := (one_mul _).symm
    _ ≤ (∏ p ∈ P \ S, (((p:ℚ)+1)/(p:ℚ))) * ∏ p ∈ S, (((p:ℚ)+1)/(p:ℚ)) :=
        mul_le_mul_of_nonneg_right h1 h2
private lemma floor_valid {P: Finset ℕ} (hD: H3Data P) {st: State} (hV: StateValid P st)
    {pf:ℕ} (hpf2: 2 ≤ pf) (hchk: 2 * prodDen st.pIn*(pf - 1) ≤ prodNum st.pIn * pf) :
    ∀ p ∈ P, p ∉ st.pIn → pf ≤ p := by
  intro p hpP hpNot
  by_contra hlt
  have hp_le: p ≤ pf - 1 := by omega
  have hp_pos: 0 < p := (hD.prime p hpP).1.pos
  have hsub: insert p st.pIn.toFinset ⊆ P := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx'
    · exact hpP
    · exact hV.2.1 x (List.mem_toFinset.mp hx')
  have hp_nmem: p ∉ st.pIn.toFinset := by simpa using hpNot
  have hprod_le := prod_subset_le hsub (fun x hx => (hD.prime x hx).1.pos)
  rw [prod_insert hp_nmem,
    prodNum_div_prodDen st.pIn hV.1 (fun x hx => (hD.prime x (hV.2.1 x hx)).1.pos)] at hprod_le
  have hstep: ((pf:ℚ)/((pf - 1:ℕ):ℚ)) ≤ ((p:ℚ)+1)/(p:ℚ) := by
    have h1: (0:ℚ) < ((pf - 1:ℕ):ℚ) := Nat.cast_pos.mpr (by omega)
    have h2: (0:ℚ) < (p:ℚ) := Nat.cast_pos.mpr hp_pos
    rw [div_le_div_iff₀ h1 h2]
    have hple: (p:ℚ) ≤ ((pf - 1:ℕ):ℚ) := by exact_mod_cast hp_le
    have hpf_eq: (pf:ℚ) = ((pf - 1:ℕ):ℚ)+1 := by
      rw [Nat.cast_sub (by omega: 1 ≤ pf)]; push_cast; ring
    nlinarith
  have h2le: (2:ℚ) ≤ ((pf:ℚ)/((pf - 1:ℕ):ℚ))*((prodNum st.pIn:ℚ)/(prodDen st.pIn:ℚ)) := by
    have hden_pos: (0:ℚ) < (prodDen st.pIn:ℚ) :=
      Nat.cast_pos.mpr (prodDen_pos st.pIn fun x hx => (hD.prime x (hV.2.1 x hx)).1.pos)
    have hpfm: (0:ℚ) < ((pf - 1:ℕ):ℚ) := Nat.cast_pos.mpr (by omega)
    rw [div_mul_div_comm, le_div_iff₀ (mul_pos hpfm hden_pos)]
    have hcast: ((2 * prodDen st.pIn*(pf - 1):ℕ):ℚ) ≤ ((prodNum st.pIn * pf:ℕ):ℚ) := by
      exact_mod_cast hchk
    push_cast at hcast
    linarith
  have hnum_nn: (0:ℚ) ≤ (prodNum st.pIn:ℚ)/(prodDen st.pIn:ℚ) := by positivity
  have h2le': (2:ℚ) ≤ (((p:ℚ)+1)/(p:ℚ))*((prodNum st.pIn:ℚ)/(prodDen st.pIn:ℚ)) :=
    h2le.trans (mul_le_mul_of_nonneg_right hstep hnum_nn)
  linarith [hD.prod_lt]
private lemma lookupLB_valid {P: Finset ℕ} (hD: H3Data P) {st: State} (hV: StateValid P st)
    (q:ℕ): ∀ p ∈ P, p ∉ st.pIn → gFunc p = q → lookupLB st.lbs q ≤ p := by
  have aux: ∀ (l: List (ℕ × ℕ)),
      (∀ x ∈ l, ∀ p ∈ P, p ∉ st.pIn → gFunc p = x.1 → x.2 ≤ p) →
      ∀ p ∈ P, p ∉ st.pIn → gFunc p = q → lookupLB l q ≤ p := by
    intro l
    induction l with
    | nil =>
      intro _ p hpP _ hgp
      dsimp only [lookupLB]
      by_cases hq0: q = 0
      · subst hq0; omega
      · have hg := gFunc_ne_zero (hgp.symm ▸ hq0)
        rw [hgp] at hg
        have h2d: 2 ∣ p+1 := by
          rcases (hD.prime p hpP).1.eq_two_or_odd with h2 | hodd
          · exact ((hD.prime p hpP).2.1 h2).elim
          · omega
        have hcop: Nat.Coprime 2 q := coprime_two_of_prime hg.1 hg.2.1
        have h2q: 2 * q ∣ p+1 := hcop.mul_dvd_of_dvd_of_dvd h2d hg.2.2.2.1
        have hle := Nat.le_of_dvd (by omega) h2q
        omega
    | cons kv rest ih =>
      intro hl p hpP hpNot hgp
      rcases kv with ⟨k, v⟩
      dsimp only [lookupLB]
      split_ifs with hk
      · have hkeq: k = q := by simpa using hk
        exact hl (k, v) List.mem_cons_self p hpP hpNot (hgp.trans hkeq.symm)
      · exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) p hpP hpNot hgp
  exact aux st.lbs hV.2.2.2.2.2
private lemma addUnique_nodup: ∀ (xs acc: List ℕ), acc.Nodup → (addUnique xs acc).Nodup := by
  intro xs
  induction xs with
  | nil => intro acc h; exact h
  | cons x rest ih =>
    intro acc h
    dsimp only [addUnique, List.foldl_cons]
    refine ih _ ?_
    split_ifs with hc
    · exact h
    · refine List.nodup_cons.mpr ⟨?_, h⟩
      intro hm
      exact hc (List.contains_iff_mem.mpr hm)
private lemma mem_addUnique: ∀ (xs acc: List ℕ) (y:ℕ),
    y ∈ addUnique xs acc ↔ y ∈ xs ∨ y ∈ acc := by
  intro xs
  induction xs with
  | nil => intro acc y; simp [addUnique]
  | cons x rest ih =>
    intro acc y
    rw [addUnique, List.foldl_cons]
    change y ∈ addUnique rest (if acc.contains x then acc else x :: acc) ↔ y ∈ x :: rest ∨ y ∈ acc
    rw [ih]
    split_ifs with hc
    · have hx: x ∈ acc := List.contains_iff_mem.mp hc
      simp only [List.mem_cons]
      constructor
      · rintro (hr | ha)
        · exact Or.inl (Or.inr hr)
        · exact Or.inr ha
      · rintro ((rfl | hr) | ha)
        · exact Or.inr hx
        · exact Or.inl hr
        · exact Or.inr ha
    · simp only [List.mem_cons]
      tauto
private lemma genDs_complete (limit q:ℕ): ∀ (rs: List ℕ) (T: Finset ℕ),
    T ⊆ rs.toFinset → (∀ r ∈ rs, 1 ≤ r) → 2*(∏ r ∈ T, r) * q - 1 < limit →
    (∏ r ∈ T, r) ∈ genDs limit q rs := by
  intro rs
  induction rs with
  | nil =>
    intro T hT _ _
    have hTe: T = ∅ := subset_empty.mp (by simpa using hT)
    subst hTe
    simp [genDs]
  | cons r rest ih =>
    intro T hT hpos hlt
    dsimp only [genDs]
    rw [List.mem_append]
    by_cases hrT: r ∈ T
    · right
      rw [List.mem_filter, List.mem_map]
      have hsub: T.erase r ⊆ rest.toFinset := by
        intro x hx
        have hxm := mem_erase.mp hx
        have hxin := hT hxm.2
        rw [List.toFinset_cons, mem_insert] at hxin
        exact hxin.resolve_left hxm.1
      have hmul_eq: (∏ x ∈ T.erase r, x) * r = ∏ x ∈ T, x := by
        rw [mul_comm, mul_prod_erase T (fun x => x) hrT]
      have hle: ∏ x ∈ T.erase r, x ≤ ∏ x ∈ T, x := by
        rw [← hmul_eq]
        exact Nat.le_mul_of_pos_right _ (hpos r List.mem_cons_self)
      have hlt': 2*(∏ x ∈ T.erase r, x) * q - 1 < limit := by
        have := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 2 hle)
        omega
      refine ⟨⟨∏ x ∈ T.erase r, x,
        ih (T.erase r) hsub (fun x hx => hpos x (List.mem_cons_of_mem r hx)) hlt',
        hmul_eq⟩, ?_⟩
      simp [hlt]
    · left
      have hsub: T ⊆ rest.toFinset := by
        intro x hx
        have hxin := hT hx
        rw [List.toFinset_cons, mem_insert] at hxin
        exact hxin.resolve_left (fun heq => hrT (heq ▸ hx))
      exact ih T hsub (fun x hx => hpos x (List.mem_cons_of_mem r hx)) hlt
private lemma checkPow2_sound (st: State) (oldLB newLB:ℕ) (wits: List (ℕ × ℕ)) :
    ∀ (fuel cur:ℕ), checkPow2 st oldLB newLB wits cur fuel = true →
      ∀ m:ℕ, oldLB ≤ 2 ^ m * cur - 1 → 2 ^ m * cur - 1 < newLB →
        checkKilled st wits (2 ^ m * cur - 1) = true := by
  intro fuel
  induction fuel with
  | zero => intro cur h; simp [checkPow2] at h
  | succ fuel ih =>
    intro cur h m hlo hhi
    unfold checkPow2 at h
    by_cases hge: newLB ≤ cur - 1
    · have h1: cur ≤ 2 ^ m * cur := Nat.le_mul_of_pos_left cur (Nat.pow_pos (by decide))
      omega
    · rw [if_neg hge, Bool.and_eq_true] at h
      cases m with
      | zero =>
        simp only [pow_zero, one_mul] at hlo hhi ⊢
        have hok := h.1
        rw [if_neg (by omega)] at hok
        exact hok
      | succ m' =>
        have heq: 2^(m'+1) * cur = 2 ^ m'*(2 * cur) := by ring
        rw [heq] at hlo hhi ⊢
        exact ih (2 * cur) h.2 m' hlo hhi
private lemma checkKilled_contradiction {P: Finset ℕ} (hD: H3Data P) {st: State}
    (hV: StateValid P st) {wits: List (ℕ × ℕ)} {p:ℕ}
    (hpP: p ∈ P) (hpNot: p ∉ st.pIn) (hk: checkKilled st wits p = true): False := by
  unfold checkKilled at hk
  by_cases h1: (p == zVal || st.pIn.contains p || (st.hasMod2 && p % 3 == 2)) = true
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h1
    rcases h1 with (rfl | hin) | ⟨hm2, hmod⟩
    · exact (hD.prime zVal hpP).2.2 rfl
    · exact hpNot hin
    · exact hV.2.2.2.1 hm2 p hpP hpNot hmod
  · rw [if_neg h1] at hk
    cases hfind: wits.find? (fun x => x.1 == p) with
    | none => rw [hfind] at hk; simp at hk
    | some xd =>
      rw [hfind] at hk
      rcases xd with ⟨_, d⟩
      simp only [decide_eq_true_eq] at hk
      have hdvd: d ∣ p := Nat.dvd_of_mod_eq_zero hk.2.2
      rcases (hD.prime p hpP).1.eq_one_or_self_of_dvd d hdvd with h1' | h2' <;> omega
private lemma checkLinear_sound (st: State) (q newLB pf:ℕ) :
    ∀ (ws: List LinearWit) (k0:ℕ), k0 % 2 = 0 →
      checkLinear st q newLB pf k0 ws = true →
      ∀ k:ℕ, k % 2 = 0 → k0 ≤ k → k * q - 1 < newLB →
        ∃ w, checkLinearWit st q pf k w = true := by
  intro ws
  induction ws with
  | nil =>
    intro k0 _ h k _ hk hlt
    simp only [checkLinear, decide_eq_true_eq] at h
    have := Nat.mul_le_mul_right q hk
    omega
  | cons w ws ih =>
    intro k0 hk0 h k hk hle hlt
    simp only [checkLinear, Bool.and_eq_true] at h
    by_cases heq: k = k0
    · subst heq; exact ⟨w, h.1⟩
    · exact ih (k0+2) (by omega) h.2 k hk (by omega) hlt
private lemma checkLinearWit_contradiction {P: Finset ℕ} (hD: H3Data P) {st: State}
    (hV: StateValid P st) {q pf k:ℕ} (hqP: q ∈ P) (hpf2: 2 ≤ pf)
    (hpf_chk: 2 * prodDen st.pIn*(pf - 1) ≤ prodNum st.pIn * pf)
    {p:ℕ} (hpP: p ∈ P) (hpNot: p ∉ st.pIn) (hgp: gFunc p = q) (hpk: p+1 = k * q)
    {w: LinearWit} (hw: checkLinearWit st q pf k w = true): False := by
  have hp_eq: k * q - 1 = p := by omega
  cases w with
  | ez =>
    simp only [checkLinearWit, hp_eq, beq_iff_eq] at hw
    exact (hD.prime p hpP).2.2 hw
  | ip =>
    simp only [checkLinearWit, hp_eq, List.contains_iff_mem] at hw
    exact hpNot hw
  | m3 =>
    simp only [checkLinearWit, hp_eq, Bool.and_eq_true, beq_iff_eq] at hw
    exact hV.2.2.2.1 hw.1 p hpP hpNot hw.2
  | cp d =>
    simp only [checkLinearWit, hp_eq, decide_eq_true_eq] at hw
    have hdvd: d ∣ p := Nat.dvd_of_mod_eq_zero hw.2.2
    rcases (hD.prime p hpP).1.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega
  | so r =>
    simp only [checkLinearWit, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hw
    obtain ⟨hrp, hr2, hrz⟩ := verifiedPrimes_prime r hw.1
    have hrd: r ∣ p+1 := by rw [hpk]; exact (Nat.dvd_of_mod_eq_zero hw.2.2).trans (dvd_mul_right k q)
    have hq_ne0: gFunc p ≠ 0 := by rw [hgp]; exact (hD.prime q hqP).1.ne_zero
    have hle := (gFunc_ne_zero hq_ne0).2.2.2.2 r hrp hr2 hrz hrd
    omega
  | uo r =>
    simp only [checkLinearWit, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hw
    have hrd: r ∣ p+1 := by rw [hpk]; exact (Nat.dvd_of_mod_eq_zero hw.2).trans (dvd_mul_right k q)
    exact hV.2.2.1 r hw.1 p hpP hpNot hrd
  | sq r =>
    simp only [checkLinearWit, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hw
    obtain ⟨hrp, hr2, hrz⟩ := verifiedPrimes_prime r hw.1
    have hrd: r^2 ∣ p+1 := by rw [hpk, sq]; exact Nat.dvd_of_mod_eq_zero hw.2.2
    exact hD.sqfree p hpP r hrp hr2 hrz hrd
  | sn r =>
    simp only [checkLinearWit, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem,
      decide_eq_true_eq, contains_eq_false_iff] at hw
    obtain ⟨hrp, hr2, hrz⟩ := verifiedPrimes_prime r hw.1.1
    have hrd: r ∣ p+1 := by rw [hpk]; exact (Nat.dvd_of_mod_eq_zero hw.1.2.2.1).trans (dvd_mul_right k q)
    have hrP: r ∈ P := hD.closed p hpP r hrp hr2 hrz hrd
    have hge := floor_valid hD hV hpf2 hpf_chk r hrP hw.2
    omega
private lemma ite_false_eq_true {P: Prop} [Decidable P] {b: Bool}
    (h: (if P then false else b) = true): ¬ P ∧ b = true := by
  by_cases hp: P
  · rw [if_pos hp] at h; exact (Bool.false_ne_true h).elim
  · rw [if_neg hp] at h; exact ⟨hp, h⟩
private lemma checkCert_sound {P: Finset ℕ} (hD: H3Data P)
    (mwits zwits: List (ℕ × ℕ))
    (hmok: checkMersenneWits mwits = true) (hzok: checkZ1Wits zwits = true) :
    ∀ (c: Cert) (st: State), checkCert c st = true → StateValid P st → False := by
  intro c
  induction c with
  | ovf =>
    intro st hchk hV
    simp only [checkCert, decide_eq_true_eq] at hchk
    have hsub: st.pIn.toFinset ⊆ P := fun x hx => hV.2.1 x (List.mem_toFinset.mp hx)
    have hle := prod_subset_le hsub (fun x hx => (hD.prime x hx).1.pos)
    rw [prodNum_div_prodDen st.pIn hV.1 (fun x hx => (hD.prime x (hV.2.1 x hx)).1.pos)] at hle
    have hden_pos: (0:ℚ) < (prodDen st.pIn:ℚ) :=
      Nat.cast_pos.mpr (prodDen_pos st.pIn fun x hx => (hD.prime x (hV.2.1 x hx)).1.pos)
    have h2le: (2:ℚ) ≤ (prodNum st.pIn:ℚ)/(prodDen st.pIn:ℚ) := by
      rw [le_div_iff₀ hden_pos]
      have hcast: ((2 * prodDen st.pIn:ℕ):ℚ) ≤ (prodNum st.pIn:ℚ) := by exact_mod_cast hchk
      push_cast at hcast
      linarith
    linarith [hD.prod_lt]
  | udf =>
    intro st hchk hV
    dsimp only [checkCert] at hchk
    let openQs := st.pIn.filter (fun q => !(st.used.contains q))
    let openLBs := openQs.map (lookupLB st.lbs)
    have hcond: (!(openLBs.all (fun x => decide (2 ≤ x))) || !(st.roots.all (fun m => decide (2 ≤ m)))) = false := by
      by_contra hne
      have ht: (!(openLBs.all (fun x => decide (2 ≤ x))) || !(st.roots.all (fun m => decide (2 ≤ m)))) = true :=
        Bool.eq_true_of_not_eq_false hne
      rw [if_pos ht] at hchk
      exact Bool.false_ne_true hchk
    rw [if_neg (by rw [hcond]; decide)] at hchk
    simp only [decide_eq_true_eq] at hchk
    have hopen_ge2: ∀ q ∈ openQs, 2 ≤ lookupLB st.lbs q := by
      intro q hq
      have hall: openLBs.all (fun x => decide (2 ≤ x)) = true := by
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hcond
        exact hcond.1
      have hm: lookupLB st.lbs q ∈ openLBs := List.mem_map_of_mem hq
      exact decide_eq_true_eq.mp (List.all_eq_true.mp hall _ hm)
    have hroots_ge2: ∀ m ∈ st.roots, 2 ≤ m := by
      intro m hm
      have hall: st.roots.all (fun m => decide (2 ≤ m)) = true := by
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hcond
        exact hcond.2
      exact decide_eq_true_eq.mp (List.all_eq_true.mp hall m hm)
    classical
    let S_in: Finset ℕ := st.pIn.toFinset
    have hSin_sub: S_in ⊆ P := fun x hx => hV.2.1 x (List.mem_toFinset.mp hx)
    let P': Finset ℕ := P \ S_in
    have hP_split: ∏ p ∈ P, (((p:ℚ)+1)/(p:ℚ)) =
        (∏ p ∈ S_in, (((p:ℚ)+1)/(p:ℚ)))*(∏ p ∈ P', (((p:ℚ)+1)/(p:ℚ))) := by
      rw [mul_comm, prod_sdiff hSin_sub]
    have hP'_bound: ∏ p ∈ P', (((p:ℚ)+1)/(p:ℚ)) ≤
        ∏ r ∈ P'.filter (fun r => gFunc r ∉ P'), B r := by
      refine path_bound gFunc P' ?_ ?_ ?_
      · intro p hp; exact (hD.prime p (mem_sdiff.mp hp).1).1.two_le
      · intro p hp hgp
        have hpP := (mem_sdiff.mp hp).1
        have hgpP := (mem_sdiff.mp hgp).1
        have hg_ne0: gFunc p ≠ 0 := (hD.prime (gFunc p) hgpP).1.ne_zero
        have hg := gFunc_ne_zero hg_ne0
        have h2d: 2 ∣ p+1 := by
          rcases (hD.prime p hpP).1.eq_two_or_odd with h2 | hodd
          · exact ((hD.prime p hpP).2.1 h2).elim
          · omega
        have hcop: Nat.Coprime 2 (gFunc p) := coprime_two_of_prime hg.1 hg.2.1
        exact Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2d hg.2.2.2.1)
      · intro p hp p' hp' hgp heq
        have hpP := (mem_sdiff.mp hp).1
        have hp'P := (mem_sdiff.mp hp').1
        have hgpP := (mem_sdiff.mp hgp).1
        have hg_ne0: gFunc p ≠ 0 := (hD.prime (gFunc p) hgpP).1.ne_zero
        have hg := gFunc_ne_zero hg_ne0
        have hg' := gFunc_ne_zero (heq ▸ hg_ne0)
        exact hD.uniq (gFunc p) hg.1 hg.2.1 hg.2.2.1 p hpP p' hp'P hg.2.2.2.1 (heq ▸ hg'.2.2.2.1)
    let R_all := P'.filter (fun r => gFunc r ∉ P')
    let R_true := R_all.filter (fun r => gFunc r = 0)
    let R_att := R_all.filter (fun r => gFunc r ≠ 0)
    have hR_split: ∏ r ∈ R_all, B r = (∏ r ∈ R_true, B r)*(∏ r ∈ R_att, B r) :=
      (prod_filter_mul_prod_filter_not R_all (fun r => gFunc r = 0) B).symm
    let R_exp := R_true.filter (fun r => r ∈ R0List)
    let R_tail := R_true.filter (fun r => r ∉ R0List)
    have hRt_split: ∏ r ∈ R_true, B r = (∏ r ∈ R_exp, B r)*(∏ r ∈ R_tail, B r) :=
      (prod_filter_mul_prod_filter_not R_true (fun r => r ∈ R0List) B).symm
    have hRexp_le: ∏ r ∈ R_exp, B r ≤ (prodBNum st.roots:ℚ)/(prodBDen st.roots:ℚ) := by
      have hsub: R_exp ⊆ st.roots.toFinset := by
        intro r hr
        have hrRt := (mem_filter.mp hr).1
        have hrR0 := (mem_filter.mp hr).2
        have hrP' := (mem_filter.mp (mem_filter.mp hrRt).1).1
        have hrP := (mem_sdiff.mp hrP').1
        have hrNot: r ∉ st.pIn := fun h => (mem_sdiff.mp hrP').2 (List.mem_toFinset.mpr h)
        exact List.mem_toFinset.mpr ((hV.2.2.2.2.1 r hrR0 hrP).resolve_left hrNot)
      have hle1: ∏ r ∈ R_exp, B r ≤ ∏ r ∈ st.roots.toFinset, B r := by
        rw [← prod_sdiff hsub]
        have h1: 1 ≤ ∏ r ∈ st.roots.toFinset \ R_exp, B r :=
          one_le_prod_rat _ _ fun r hr => one_le_B (hroots_ge2 r (List.mem_toFinset.mp (mem_sdiff.mp hr).1))
        have h2: 0 ≤ ∏ r ∈ R_exp, B r :=
          prod_nonneg fun r hr => (B_pos (hroots_ge2 r (List.mem_toFinset.mp (hsub hr)))).le
        nlinarith
      exact hle1.trans (prodB_list_ge st.roots hroots_ge2)
    have hRtail_le: ∏ r ∈ R_tail, B r ≤ (tailNum:ℚ)/(tailDen:ℚ) :=
      tail_prod_le
        (fun r hr => hD.prime r (mem_sdiff.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hr).1).1).1).1)
        (fun r hr => (mem_filter.mp (mem_filter.mp hr).1).2)
        (fun r hr => (mem_filter.mp hr).2)
        mwits zwits hmok hzok
    have hRatt_le: ∏ r ∈ R_att, B r ≤ (prodBNum openLBs:ℚ)/(prodBDen openLBs:ℚ) := by
      have hmaps: ∀ r ∈ R_att, gFunc r ∈ openQs.toFinset := by
        intro r hr
        have hrRall := (mem_filter.mp hr).1
        have hne0 := (mem_filter.mp hr).2
        have hrP' := (mem_filter.mp hrRall).1
        have hnotP' := (mem_filter.mp hrRall).2
        have hrP := (mem_sdiff.mp hrP').1
        have hrNot: r ∉ st.pIn := fun h => (mem_sdiff.mp hrP').2 (List.mem_toFinset.mpr h)
        have hg := gFunc_ne_zero hne0
        have hgrP: gFunc r ∈ P := hD.closed r hrP (gFunc r) hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1
        have hgr_in: gFunc r ∈ st.pIn := by
          by_contra hnot
          exact hnotP' (mem_sdiff.mpr ⟨hgrP, fun hm => hnot (List.mem_toFinset.mp hm)⟩)
        have hgr_nused: gFunc r ∉ st.used := fun hu => hV.2.2.1 (gFunc r) hu r hrP hrNot hg.2.2.2.1
        rw [List.mem_toFinset]
        exact List.mem_filter.mpr ⟨hgr_in, by simp [hgr_nused]⟩
      have hinj: Set.InjOn gFunc (R_att: Set ℕ) := by
        intro r₁ hr₁ r₂ hr₂ heq
        have hne0 := (mem_filter.mp hr₁).2
        have hr₁P := (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hr₁).1).1).1
        have hr₂P := (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hr₂).1).1).1
        have hg1 := gFunc_ne_zero hne0
        have hg2 := gFunc_ne_zero (heq ▸ hne0)
        exact hD.uniq (gFunc r₁) hg1.1 hg1.2.1 hg1.2.2.1 r₁ hr₁P r₂ hr₂P hg1.2.2.2.1 (heq ▸ hg2.2.2.2.1)
      have hle1: ∏ r ∈ R_att, B r ≤ ∏ r ∈ R_att, B (lookupLB st.lbs (gFunc r)) := by
        refine prod_le_prod (fun r hr =>
          (B_pos (hD.prime r (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hr).1).1).1).1.two_le).le) ?_
        intro r hr
        have hq := hmaps r hr
        have hlb_ge2 := hopen_ge2 (gFunc r) (List.mem_toFinset.mp hq)
        have hrP' := (mem_filter.mp (mem_filter.mp hr).1).1
        have hrP := (mem_sdiff.mp hrP').1
        have hrNot: r ∉ st.pIn := fun h => (mem_sdiff.mp hrP').2 (List.mem_toFinset.mpr h)
        exact B_anti hlb_ge2 (lookupLB_valid hD hV (gFunc r) r hrP hrNot rfl)
      have hle2: ∏ r ∈ R_att, B (lookupLB st.lbs (gFunc r)) ≤
          ∏ q ∈ openQs.toFinset, B (lookupLB st.lbs q) := by
        have himg := prod_image (f := fun q => B (lookupLB st.lbs q)) hinj
        rw [← himg]
        have hsub: R_att.image gFunc ⊆ openQs.toFinset := by
          intro q hq
          obtain ⟨r, hr, rfl⟩ := mem_image.mp hq
          exact hmaps r hr
        rw [← prod_sdiff hsub]
        have h1: 1 ≤ ∏ q ∈ openQs.toFinset \ R_att.image gFunc, B (lookupLB st.lbs q) :=
          one_le_prod_rat _ _ fun q hq =>
            one_le_B (hopen_ge2 q (List.mem_toFinset.mp (mem_sdiff.mp hq).1))
        have h2: 0 ≤ ∏ q ∈ R_att.image gFunc, B (lookupLB st.lbs q) :=
          prod_nonneg fun q hq => (B_pos (hopen_ge2 q (List.mem_toFinset.mp (hsub hq)))).le
        nlinarith
      have hopen_nd: openQs.Nodup := hV.1.filter _
      have heq3 := prodB_map_ge openQs (lookupLB st.lbs) hopen_nd hopen_ge2
      exact (hle1.trans hle2).trans_eq heq3
    have hSin_eq := prodNum_div_prodDen st.pIn hV.1 (fun x hx => (hD.prime x (hV.2.1 x hx)).1.pos)
    have hP_le: ∏ p ∈ P, (((p:ℚ)+1)/(p:ℚ)) ≤
        ((prodNum st.pIn * prodBNum st.roots * prodBNum openLBs * tailNum:ℕ):ℚ) /
        ((prodDen st.pIn * prodBDen st.roots * prodBDen openLBs * tailDen:ℕ):ℚ) := by
      have hSin_nn: 0 ≤ ∏ p ∈ S_in, (((p:ℚ)+1)/(p:ℚ)) :=
        prod_nonneg fun p hp => by
          have: (0:ℚ) < (p:ℚ) := Nat.cast_pos.mpr (hD.prime p (hSin_sub hp)).1.pos
          positivity
      have hRexp_nn: 0 ≤ ∏ r ∈ R_exp, B r :=
        prod_nonneg fun r hr =>
          (B_pos (hD.prime r (mem_sdiff.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hr).1).1).1).1).1.two_le).le
      have hRtail_nn: 0 ≤ ∏ r ∈ R_tail, B r :=
        prod_nonneg fun r hr =>
          (B_pos (hD.prime r (mem_sdiff.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hr).1).1).1).1).1.two_le).le
      have hRatt_nn: 0 ≤ ∏ r ∈ R_att, B r :=
        prod_nonneg fun r hr =>
          (B_pos (hD.prime r (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hr).1).1).1).1.two_le).le
      have hRt_nn: (0:ℚ) ≤ ((prodBNum st.roots:ℚ)/(prodBDen st.roots:ℚ))*((tailNum:ℚ)/(tailDen:ℚ)) :=
        mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hRt_le := mul_le_mul hRexp_le hRtail_le hRtail_nn (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hRall_le := mul_le_mul hRt_le hRatt_le hRatt_nn hRt_nn
      have hcomb: ∏ p ∈ P, (((p:ℚ)+1)/(p:ℚ)) ≤
          ((prodNum st.pIn:ℚ)/(prodDen st.pIn:ℚ)) *
          ((((prodBNum st.roots:ℚ)/(prodBDen st.roots:ℚ))*((tailNum:ℚ)/(tailDen:ℚ))) *
            ((prodBNum openLBs:ℚ)/(prodBDen openLBs:ℚ))) := by
        rw [hP_split, hSin_eq]
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        exact hP'_bound.trans (by rw [hR_split, hRt_split]; exact hRall_le)
      refine hcomb.trans_eq ?_
      simp only [Nat.cast_mul]
      ring
    have hden_pos: (0:ℚ) < ((prodDen st.pIn * prodBDen st.roots * prodBDen openLBs * tailDen:ℕ):ℚ) := by
      have h1 := prodDen_pos st.pIn fun x hx => (hD.prime x (hV.2.1 x hx)).1.pos
      have h2 := prodBDen_pos st.roots hroots_ge2
      have h3 := prodBDen_pos openLBs (fun x hx => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        exact hopen_ge2 q hq)
      have h4: 0 < tailDen := by
        dsimp only [tailDen]
        refine Nat.mul_pos (Nat.mul_pos (by decide) ?_) ?_
        · unfold zVal; norm_num
        · unfold zVal; norm_num
      exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h2) h3) h4)
    have hlow_pos: (0:ℚ) < (lowDen:ℚ) := by norm_num [lowDen, zVal]
    have hrat_le: ((prodNum st.pIn * prodBNum st.roots * prodBNum openLBs * tailNum:ℕ):ℚ) /
        ((prodDen st.pIn * prodBDen st.roots * prodBDen openLBs * tailDen:ℕ):ℚ) ≤
        (lowNum:ℚ)/(lowDen:ℚ) := by
      rw [div_le_div_iff₀ hden_pos hlow_pos]
      have hcast: (((prodNum st.pIn * prodBNum st.roots * prodBNum openLBs * tailNum) * lowDen:ℕ):ℚ) ≤
          (((prodDen st.pIn * prodBDen st.roots * prodBDen openLBs * tailDen) * lowNum:ℕ):ℚ) := by
        exact_mod_cast hchk
      simp only [Nat.cast_mul] at hcast ⊢
      linarith
    have hgt := hD.prod_gt
    change (lowNum:ℚ)/(lowDen:ℚ) < ∏ p ∈ P, (((p:ℚ)+1)/(p:ℚ)) at hgt
    linarith
  | dr m cOut ih =>
    intro st hchk hV
    dsimp only [checkCert] at hchk
    obtain ⟨h1, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h2, hchk⟩ := ite_false_eq_true hchk
    simp only [Bool.or_eq_true, Bool.not_eq_true', contains_eq_false_iff,
      List.contains_iff_mem, beq_iff_eq, not_or, not_not] at h1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at h2
    have hmNotP: m ∉ P := by
      intro hmP
      have hsub: insert m st.pIn.toFinset ⊆ P := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx'
        · exact hmP
        · exact hV.2.1 x (List.mem_toFinset.mp hx')
      have hm_nmem: m ∉ st.pIn.toFinset := by simpa using h1.1.2
      have hle := prod_subset_le hsub (fun x hx => (hD.prime x hx).1.pos)
      rw [prod_insert hm_nmem,
        prodNum_div_prodDen st.pIn hV.1 (fun x hx => (hD.prime x (hV.2.1 x hx)).1.pos)] at hle
      have hden_pos: (0:ℚ) < (prodDen st.pIn:ℚ) :=
        Nat.cast_pos.mpr (prodDen_pos st.pIn fun x hx => (hD.prime x (hV.2.1 x hx)).1.pos)
      have hm_pos: (0:ℚ) < (m:ℚ) := Nat.cast_pos.mpr (by omega)
      have h2le: (2:ℚ) ≤ (((m:ℚ)+1)/(m:ℚ))*((prodNum st.pIn:ℚ)/(prodDen st.pIn:ℚ)) := by
        rw [div_mul_div_comm, le_div_iff₀ (mul_pos hm_pos hden_pos)]
        have hcast: ((2 * prodDen st.pIn * m:ℕ):ℚ) ≤ ((prodNum st.pIn*(m+1):ℕ):ℚ) := by
          exact_mod_cast h2
        push_cast at hcast
        linarith
      linarith [hD.prod_lt]
    refine ih { st with roots := st.roots.filter (fun x => x != m) } hchk
      ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, ?_, hV.2.2.2.2.2⟩
    intro r hrR0 hrP
    rcases hV.2.2.2.2.1 r hrR0 hrP with hin | hrt
    · exact Or.inl hin
    · right
      exact List.mem_filter.mpr ⟨hrt, by simp [show r ≠ m from fun heq => hmNotP (heq ▸ hrP)]⟩
  | br m cIn cOut ihIn ihOut =>
    intro st hchk hV
    dsimp only [checkCert] at hchk
    obtain ⟨h1, hchk⟩ := ite_false_eq_true hchk
    rw [Bool.and_eq_true] at hchk
    simp only [Bool.or_eq_true, Bool.not_eq_true', contains_eq_false_iff,
      List.contains_iff_mem, not_or, not_not] at h1
    by_cases hmP: m ∈ P
    · refine ihIn _ hchk.1 ⟨List.nodup_cons.mpr ⟨h1.2, hV.1⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hmP
        · exact hV.2.1 p hp'
      · intro q hq p hpP hpNot
        exact hV.2.2.1 q hq p hpP (fun hm => hpNot (List.mem_cons_of_mem m hm))
      · intro hm2 p hpP hpNot
        simp only [Bool.or_eq_true, beq_iff_eq] at hm2
        rcases hm2 with hm2' | hm_mod
        · exact hV.2.2.2.1 hm2' p hpP (fun hm => hpNot (List.mem_cons_of_mem m hm))
        · intro hp_mod
          exact hpNot ((hD.mod3 p hpP m hmP hp_mod hm_mod).symm ▸ List.mem_cons_self)
      · intro r hrR0 hrP
        by_cases hrm: r = m
        · subst hrm; exact Or.inl List.mem_cons_self
        · rcases hV.2.2.2.2.1 r hrR0 hrP with hin | hrt
          · exact Or.inl (List.mem_cons_of_mem m hin)
          · exact Or.inr (List.mem_filter.mpr ⟨hrt, by simp [hrm]⟩)
      · intro x hx p hpP hpNot hgp
        exact hV.2.2.2.2.2 x hx p hpP (fun hm => hpNot (List.mem_cons_of_mem m hm)) hgp
    · refine ihOut _ hchk.2 ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, ?_, hV.2.2.2.2.2⟩
      intro r hrR0 hrP
      rcases hV.2.2.2.2.1 r hrR0 hrP with hin | hrt
      · exact Or.inl hin
      · exact Or.inr (List.mem_filter.mpr ⟨hrt, by simp [show r ≠ m from fun heq => hmP (heq ▸ hrP)]⟩)
  | rf q pf nxt ih =>
    intro st hchk hV
    dsimp only [checkCert] at hchk
    obtain ⟨h1, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h2, hchk⟩ := ite_false_eq_true hchk
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at h2
    refine ih _ hchk ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1, ?_⟩
    intro x hx p hpP hpNot hgp
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact floor_valid hD hV (by omega) h2 p hpP hpNot
    · exact hV.2.2.2.2.2 x hx' p hpP hpNot hgp
  | rd q newLB pf wits nxt ih =>
    intro st hchk hV
    dsimp only [checkCert] at hchk
    obtain ⟨h1, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h2, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h3, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h4, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h5, hchk⟩ := ite_false_eq_true hchk
    simp only [Bool.or_eq_true, Bool.not_eq_true', contains_eq_false_iff,
      decide_eq_true_eq, not_or, not_not] at h1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at h3 h4
    have hall: (genDs newLB q (st.pIn.filter (fun r => !(st.used.contains r) && decide (q < r)))).all
        (fun d => checkPow2 st (lookupLB st.lbs q) newLB wits (2 * d * q) (Nat.log2 newLB+3)) = true := by
      simpa only [Bool.not_eq_true', Bool.eq_false_iff, not_not] using h5
    refine ih _ hchk ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1, ?_⟩
    intro x hx p hpP hpNot hgp
    rcases List.mem_cons.mp hx with rfl | hx'
    · by_contra hlt
      have hp_lt: p < newLB := by omega
      have hp_ge_old: lookupLB st.lbs q ≤ p := lookupLB_valid hD hV q p hpP hpNot hgp
      have hqP: q ∈ P := hV.2.1 q h1.1.1
      have hqp: q.Prime := (hD.prime q hqP).1
      have hq2: q ≠ 2 := (hD.prime q hqP).2.1
      have hqz: q ≠ zVal := (hD.prime q hqP).2.2
      have hg_ne0: gFunc p ≠ 0 := by rw [hgp]; exact hqp.ne_zero
      have hg := gFunc_ne_zero hg_ne0
      rw [hgp] at hg
      let openAbove := st.pIn.filter (fun r => !(st.used.contains r) && decide (q < r))
      let T: Finset ℕ := ((p+1).primeFactors.erase 2).erase q
      have hT_sub: T ⊆ openAbove.toFinset := by
        intro r hr
        have hr1 := mem_erase.mp hr
        have hr2 := mem_erase.mp hr1.2
        have hrp := Nat.prime_of_mem_primeFactors hr2.2
        have hrd := Nat.dvd_of_mem_primeFactors hr2.2
        have hrz: r ≠ zVal := by
          intro hrz_eq
          subst hrz_eq
          have h2d: 2 ∣ p+1 := by
            rcases (hD.prime p hpP).1.eq_two_or_odd with h2p | hodd
            · exact ((hD.prime p hpP).2.1 h2p).elim
            · omega
          have hcop1: Nat.Coprime 2 q := coprime_two_of_prime hqp hq2
          have h2q: 2 * q ∣ p+1 := hcop1.mul_dvd_of_dvd_of_dvd h2d hg.2.2.2.1
          have hcop2: Nat.Coprime (2 * q) zVal :=
            ((coprime_two_of_prime zVal_prime zVal_ne_two).mul_left
              ((hqp.coprime_iff_not_dvd).mpr fun h => hqz ((Nat.prime_dvd_prime_iff_eq hqp zVal_prime).mp h)))
          have hle := Nat.le_of_dvd (by omega) (hcop2.mul_dvd_of_dvd_of_dvd h2q hrd)
          have hmin: min pf zVal ≤ zVal := min_le_right pf zVal
          have hmul := Nat.mul_le_mul_left (2 * q) hmin
          omega
        have hrP: r ∈ P := hD.closed p hpP r hrp hr2.1 hrz hrd
        have hqr: q < r := lt_of_le_of_ne (hg.2.2.2.2 r hrp hr2.1 hrz hrd) hr1.1.symm
        have hr_nused: r ∉ st.used := fun hu => hV.2.2.1 r hu p hpP hpNot hrd
        have hr_in: r ∈ st.pIn := by
          by_contra hr_not
          have hpf_le := floor_valid hD hV (by omega) h3 r hrP hr_not
          have h2d: 2 ∣ p+1 := by
            rcases (hD.prime p hpP).1.eq_two_or_odd with h2p | hodd
            · exact ((hD.prime p hpP).2.1 h2p).elim
            · omega
          have hcop1: Nat.Coprime 2 q := coprime_two_of_prime hqp hq2
          have h2q: 2 * q ∣ p+1 := hcop1.mul_dvd_of_dvd_of_dvd h2d hg.2.2.2.1
          have hcop2: Nat.Coprime (2 * q) r :=
            ((coprime_two_of_prime hrp hr2.1).mul_left
              ((hqp.coprime_iff_not_dvd).mpr fun h => (ne_of_lt hqr) ((Nat.prime_dvd_prime_iff_eq hqp hrp).mp h)))
          have hle := Nat.le_of_dvd (by omega) (hcop2.mul_dvd_of_dvd_of_dvd h2q hrd)
          have hmin: min pf zVal ≤ pf := min_le_left pf zVal
          have hmul := Nat.mul_le_mul_left (2 * q) (hmin.trans hpf_le)
          omega
        rw [List.mem_toFinset]
        exact List.mem_filter.mpr ⟨hr_in, by simp [hr_nused, hqr]⟩
      have h2mem: 2 ∈ (p+1).primeFactors := by
        have h2d: 2 ∣ p+1 := by
          rcases (hD.prime p hpP).1.eq_two_or_odd with h2p | hodd
          · exact ((hD.prime p hpP).2.1 h2p).elim
          · omega
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, by omega⟩
      have hqmem: q ∈ (p+1).primeFactors.erase 2 :=
        mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hqp, hg.2.2.2.1, by omega⟩⟩
      have hfac_eq1: ∀ r ∈ T, (p+1).factorization r = 1 := by
        intro r hr
        have hr_in := hT_sub hr
        rw [List.mem_toFinset] at hr_in
        have hrP := hV.2.1 r (List.mem_filter.mp hr_in).1
        obtain ⟨hrp, hr2, hrz⟩ := hD.prime r hrP
        have hrd: r ∣ p+1 := Nat.dvd_of_mem_primeFactors (mem_erase.mp (mem_erase.mp hr).2).2
        have hge1 := (hrp.dvd_iff_one_le_factorization (by omega: p+1 ≠ 0)).mp hrd
        have hlt2: ¬ 2 ≤ (p+1).factorization r := fun h2 =>
          hD.sqfree p hpP r hrp hr2 hrz ((hrp.pow_dvd_iff_le_factorization (by omega)).mpr h2)
        omega
      have hq_fac1: (p+1).factorization q = 1 := by
        have hge1 := (hqp.dvd_iff_one_le_factorization (by omega: p+1 ≠ 0)).mp hg.2.2.2.1
        have hlt2: ¬ 2 ≤ (p+1).factorization q := fun h2 =>
          hD.sqfree p hpP q hqp hq2 hqz ((hqp.pow_dvd_iff_le_factorization (by omega)).mpr h2)
        omega
      have h2_ge1: 1 ≤ (p+1).factorization 2 :=
        (Nat.prime_two.dvd_iff_one_le_factorization (by omega: p+1 ≠ 0)).mp (Nat.dvd_of_mem_primeFactors h2mem)
      set D := ∏ r ∈ T, r
      have hp1_eq: p+1 = 2^((p+1).factorization 2) * D * q := by
        have hself := (prod_primeFactors_pow_self (by omega: p+1 ≠ 0)).symm
        rw [← insert_erase h2mem, prod_insert (Finset.notMem_erase 2 _),
          ← insert_erase hqmem, prod_insert (Finset.notMem_erase q _)] at hself
        rw [hq_fac1, pow_one] at hself
        have hTprod: ∏ r ∈ T, r^(p+1).factorization r = D :=
          prod_congr rfl fun r hr => by rw [hfac_eq1 r hr, pow_one]
        rw [hTprod] at hself
        exact hself.trans (by ring)
      have hD_le: 2 * D * q - 1 < newLB := by
        have h2le: 2 ≤ 2^((p+1).factorization 2) := by
          calc 2 = 2^1 := by ring
            _ ≤ 2^((p+1).factorization 2) := Nat.pow_le_pow_right (by decide) h2_ge1
        have hmul := Nat.mul_le_mul_right q (Nat.mul_le_mul_right D h2le)
        omega
      have hD_mem: D ∈ genDs newLB q openAbove :=
        genDs_complete newLB q openAbove T hT_sub
          (fun r hr => (hD.prime r (hV.2.1 r (List.mem_filter.mp hr).1)).1.pos) hD_le
      have hpow_ok := List.all_eq_true.mp hall D hD_mem
      set m := (p+1).factorization 2 - 1
      have hm_eq: 2 ^ m*(2 * D * q) - 1 = p := by
        have h1: 2 ^ m*(2 * D * q) = 2^(m+1) * D * q := by rw [pow_succ]; ring
        have h2: m+1 = (p+1).factorization 2 := Nat.sub_add_cancel h2_ge1
        rw [h1, h2]
        omega
      have hkilled := checkPow2_sound st (lookupLB st.lbs q) newLB wits (Nat.log2 newLB+3)
        (2 * D * q) hpow_ok m (hm_eq.symm ▸ hp_ge_old) (hm_eq.symm ▸ hp_lt)
      rw [hm_eq] at hkilled
      exact checkKilled_contradiction hD hV hpP hpNot hkilled
    · exact hV.2.2.2.2.2 x hx' p hpP hpNot hgp
  | rl q newLB pf k0 lwits nxt ih =>
    intro st hchk hV
    dsimp only [checkCert] at hchk
    obtain ⟨h1, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h2, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h3, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h4, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h5, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h6, hchk⟩ := ite_false_eq_true hchk
    simp only [Bool.or_eq_true, Bool.not_eq_true', contains_eq_false_iff,
      decide_eq_true_eq, not_or, not_not] at h1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at h3
    simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, not_lt, not_ne_iff] at h4
    have hk0_cond: k0 = 2 ∨ (k0 - 2) * q - 1 < lookupLB st.lbs q := by
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne,
        decide_eq_false_iff_not, not_and, not_not] at h5
      by_cases hk2: k0 = 2
      · exact Or.inl hk2
      · exact Or.inr (h5 hk2)
    have hlin_ok: checkLinear st q newLB pf k0 lwits = true := by
      simpa only [Bool.not_eq_true', Bool.eq_false_iff, not_not] using h6
    refine ih _ hchk ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1, ?_⟩
    intro x hx p hpP hpNot hgp
    rcases List.mem_cons.mp hx with rfl | hx'
    · by_contra hlt
      have hp_lt: p < newLB := by omega
      have hp_ge_old: lookupLB st.lbs q ≤ p := lookupLB_valid hD hV q p hpP hpNot hgp
      have hqP: q ∈ P := hV.2.1 q h1.1.1
      have hqp: q.Prime := (hD.prime q hqP).1
      have hq2: q ≠ 2 := (hD.prime q hqP).2.1
      have hg := gFunc_ne_zero (by rw [hgp]; exact hqp.ne_zero)
      rw [hgp] at hg
      obtain ⟨k, hk⟩ := hg.2.2.2.1
      have hpk: p+1 = k * q := by rw [hk, mul_comm]
      have hk_even: k % 2 = 0 := by
        have h2d: 2 ∣ p+1 := by
          rcases (hD.prime p hpP).1.eq_two_or_odd with h2p | hodd
          · exact ((hD.prime p hpP).2.1 h2p).elim
          · omega
        rw [hpk] at h2d
        rcases Nat.prime_two.dvd_mul.mp h2d with h2k | h2q
        · exact Nat.mod_eq_zero_of_dvd h2k
        · exact (hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hqp).mp h2q).symm).elim
      have hk_pos: 2 ≤ k := by
        have h0: 0 < k := by
          by_contra h
          have: k = 0 := by omega
          rw [this, zero_mul] at hpk
          omega
        omega
      have hk_ge_k0: k0 ≤ k := by
        rcases hk0_cond with rfl | hkm2
        · exact hk_pos
        · by_contra hlt_k
          have hk_le: k ≤ k0 - 2 := by omega
          have := Nat.mul_le_mul_right q hk_le
          omega
      obtain ⟨w, hw⟩ := checkLinear_sound st q newLB pf lwits k0 h4.2 hlin_ok k hk_even hk_ge_k0 (by omega)
      exact checkLinearWit_contradiction hD hV hqP (by omega) h3 hpP hpNot hgp hpk hw
    · exact hV.2.2.2.2.2 x hx' p hpP hpNot hgp
  | bp q pm extra cIn cOut ihIn ihOut =>
    intro st hchk hV
    dsimp only [checkCert] at hchk
    obtain ⟨h1, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h2, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h3, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h4, hchk⟩ := ite_false_eq_true hchk
    rw [Bool.and_eq_true] at hchk
    simp only [Bool.or_eq_true, Bool.not_eq_true', contains_eq_false_iff,
      List.contains_iff_mem, beq_iff_eq, decide_eq_true_eq, not_or, not_not, not_lt] at h1
    have hq_dvd: q ∣ pm+1 := Nat.dvd_of_mod_eq_zero (by simpa [bne_iff_ne] using h2)
    have hlb_eq: lookupLB st.lbs q = pm := by simpa [bne_iff_ne] using h3
    have hextra_ok: ∀ r ∈ extra, r ∈ verifiedPrimes ∧ r ≠ zVal ∧ r ∣ pm+1 := by
      intro r hr
      have ha: extra.all (fun r => verifiedPrimes.contains r && decide (r ≠ zVal ∧ (pm+1) % r = 0)) = true := by
        simpa only [Bool.not_eq_true', Bool.eq_false_iff, not_not] using h4
      have hmr := List.all_eq_true.mp ha r hr
      simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hmr
      exact ⟨hmr.1, hmr.2.1, Nat.dvd_of_mod_eq_zero hmr.2.2⟩
    by_cases hpmP: pm ∈ P
    · refine ihIn _ hchk.1 ⟨addUnique_nodup (pm :: extra) st.pIn hV.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases (mem_addUnique (pm :: extra) st.pIn p).mp hp with h1' | h2'
        · rcases List.mem_cons.mp h1' with rfl | hre
          · exact hpmP
          · obtain ⟨hrv, hrz, hrd⟩ := hextra_ok p hre
            obtain ⟨hrp, hr2, _⟩ := verifiedPrimes_prime p hrv
            exact hD.closed pm hpmP p hrp hr2 hrz hrd
        · exact hV.2.1 p h2'
      · intro r hr p hpP hpNot hrd
        have hp_not_old: p ∉ st.pIn := fun hm =>
          hpNot ((mem_addUnique (pm :: extra) st.pIn p).mpr (Or.inr hm))
        have hp_ne_pm: p ≠ pm := fun heq =>
          hpNot ((mem_addUnique (pm :: extra) st.pIn p).mpr (Or.inl (heq ▸ List.mem_cons_self)))
        rcases List.mem_cons.mp hr with rfl | hr'
        · have hqP := hV.2.1 r h1.1.1.1.1
          obtain ⟨hqp, hq2, hqz⟩ := hD.prime r hqP
          exact hp_ne_pm (hD.uniq r hqp hq2 hqz p hpP pm hpmP hrd hq_dvd)
        · rcases List.mem_append.mp hr' with hre | hru
          · obtain ⟨hrv, hrz, hrd_pm⟩ := hextra_ok r hre
            obtain ⟨hrp, hr2, _⟩ := verifiedPrimes_prime r hrv
            exact hp_ne_pm (hD.uniq r hrp hr2 hrz p hpP pm hpmP hrd hrd_pm)
          · exact hV.2.2.1 r hru p hpP hp_not_old hrd
      · intro hm2 p hpP hpNot hp_mod
        have hp_not_old: p ∉ st.pIn := fun hm =>
          hpNot ((mem_addUnique (pm :: extra) st.pIn p).mpr (Or.inr hm))
        simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hm2
        rcases hm2 with (hm2' | hpm_mod) | ⟨r, hre, hr_mod⟩
        · exact hV.2.2.2.1 hm2' p hpP hp_not_old hp_mod
        · exact hpNot ((mem_addUnique (pm :: extra) st.pIn p).mpr
            (Or.inl ((hD.mod3 p hpP pm hpmP hp_mod hpm_mod).symm ▸ List.mem_cons_self)))
        · obtain ⟨hrv, hrz, hrd_pm⟩ := hextra_ok r hre
          obtain ⟨hrp, hr2, _⟩ := verifiedPrimes_prime r hrv
          have hrP: r ∈ P := hD.closed pm hpmP r hrp hr2 hrz hrd_pm
          exact hpNot ((mem_addUnique (pm :: extra) st.pIn p).mpr
            (Or.inl ((hD.mod3 p hpP r hrP hp_mod hr_mod).symm ▸ List.mem_cons_of_mem pm hre)))
      · intro r hrR0 hrP
        rcases hV.2.2.2.2.1 r hrR0 hrP with hin | hrt
        · exact Or.inl ((mem_addUnique (pm :: extra) st.pIn r).mpr (Or.inr hin))
        · exact Or.inr hrt
      · intro x hx p hpP hpNot hgp
        exact hV.2.2.2.2.2 x hx p hpP
          (fun hm => hpNot ((mem_addUnique (pm :: extra) st.pIn p).mpr (Or.inr hm))) hgp
    · refine ihOut _ hchk.2 ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1, ?_⟩
      intro x hx p hpP hpNot hgp
      rcases List.mem_cons.mp hx with rfl | hx'
      · have hle := lookupLB_valid hD hV q p hpP hpNot hgp
        rw [hlb_eq] at hle
        have hne: p ≠ pm := fun heq => hpmP (heq ▸ hpP)
        omega
      · exact hV.2.2.2.2.2 x hx' p hpP hpNot hgp
private def mersenneCompWits: List (ℕ × ℕ) :=
  [(4,3), (6,3), (8,3), (9,7), (10,3), (11,23), (12,3), (14,3), (15,7), (16,3), (18,3), (20,3), (21,7), (22,3), (23,47), (24,3), (25,31), (26,3), (27,7), (28,3), (29,233), (30,3), (32,3), (33,7), (34,3), (35,31), (36,3), (37,223), (38,3), (39,7), (40,3), (41,13367), (42,3), (43,431), (44,3), (45,7), (46,3), (47,2351), (48,3), (49,127), (50,3), (51,7), (52,3), (53,6361), (54,3), (55,23), (56,3), (57,7), (58,3), (59,179951), (60,3)]
private def z1CompWits: List (ℕ × ℕ) :=
  [(1,1483), (2,5), (3,85121), (4,5), (5,7), (6,5), (8,5), (9,5903), (10,5), (11,7), (12,5), (13,62119), (14,5), (15,37), (16,5), (17,7), (18,5), (19,23), (20,5), (21,1193)]
private def wits0: List (ℕ × ℕ) := [(310767,3),(621535,5),(1243071,3),(2486143,11),(4972287,3),(9944575,5),(19889151,3),(39778303,2693),(79556607,3),(159113215,5),(318226431,3)]
private def wits1: List (ℕ × ℕ) := [(262141,11),(524283,3),(1048567,13),(2097135,3)]
private def wits2: List (ℕ × ℕ) := [(310765,5),(621531,3),(1243063,89),(2486127,3),(4972255,5),(9944511,3),(19889023,7),(39778047,3),(79556095,5),(159112191,3),(318224383,37),(636448767,3),(1272897535,5),(2545795071,3)]
private def wits3: List (ℕ × ℕ) := [(253885,5),(507771,3),(1015543,211),(2031087,3),(4062175,5),(8124351,3)]
private def wits4: List (ℕ × ℕ) := [(33554367,3),(67108735,5),(134217471,3),(268434943,7),(536869887,3),(1073739775,5),(2147479551,3),(4294959103,59),(8589918207,3),(17179836415,5),(34359672831,3),(68719345663,20897),(137438691327,3),(274877382655,5),(549754765311,3),(1099509530623,7),(2199019061247,3),(4398038122495,5),(8796076244991,3),(4398003519553,7),(8796007039107,3)]
private def wits5: List (ℕ × ℕ) := [(32497405,5),(64994811,3),(129989623,2239),(259979247,3),(519958495,5),(1039916991,3)]
private def wits6: List (ℕ × ℕ) := [(2147466687,3),(4294933375,5),(8589866751,3),(17179733503,17),(34359467007,3),(68718934015,5),(137437868031,3),(274875736063,79),(549751472127,3),(1099502944255,5),(2199005888511,3),(4398011777023,17),(8796023554047,3),(17592047108095,5),(35184094216191,3),(70368188432383,73523),(140736376864767,3),(281472753729535,5),(562945507459071,3),(1125891014918143,17),(2251782029836287,3),(4503564059672575,5),(9007128119345151,3)]
private def wits7: List (ℕ × ℕ) := [(2147466685,5),(4294933371,3),(8589866743,17),(17179733487,3),(34359466975,5),(68718933951,3),(137437867903,7),(274875735807,3),(549751471615,5),(1099502943231,3),(2199005886463,17),(4398011772927,3),(8796023545855,5),(17592047091711,3)]
private def wits8: List (ℕ × ℕ) := [(67108335,3),(134216671,367),(268433343,3),(536866687,7),(1073733375,3),(2147466751,31),(4294933503,3),(8589867007,43),(17179734015,3),(34359468031,7),(68718936063,3)]
private def wits9: List (ℕ × ℕ) := [(1048441,17),(2096883,3),(4193767,41),(8387535,3),(16775071,1447),(33550143,3),(67100287,29),(134200575,3),(268401151,17),(536802303,3),(1073604607,43),(2147209215,3),(4294418431,37),(8588836863,3),(17177673727,73),(34355347455,3),(68710694911,17),(137421389823,3)]
private def wits10: List (ℕ × ℕ) := [(2097147,3),(4194295,5),(8388591,3)]
private def wits11: List (ℕ × ℕ) := [(1048443,3),(2096887,13),(4193775,3),(8387551,137),(16775103,3),(33550207,761),(67100415,3),(134200831,41),(268401663,3),(536803327,5197),(1073606655,3),(2147213311,71),(4294426623,3),(8588853247,13),(17177706495,3),(34355412991,131),(68710825983,3)]
private def wits12: List (ℕ × ℕ) := [(2097145,5),(4194291,3),(8388583,7),(16777167,3),(33554335,5),(67108671,3),(134217343,13),(268434687,3),(536869375,5),(1073738751,3)]
private def myCert: Cert :=
    (.br 3
    (.bp 3 5 []
    (.rd 5 19 5 [(9,3)] (.br 7
    (.bp 7 13 []
    (.dr 31 (.rf 5 65 (.rd 5 79 65 [] (.rf 13 65 (.rd 13 103 65 [] (.bp 5 79 []
    (.dr 127 (.rf 13 342 (.rd 13 1663 342 [(415,5),(831,3)] (.rf 79 342 (.rd 79 631 342 [] (.bp 79 631 []
    (.rd 631 940189 745 [(1261,13),(2523,3),(5047,7),(10095,3),(20191,61),(40383,3),(80767,17),(161535,3),(323071,7),(646143,3)] (.rl 631 955333 745 1490 [.so 5,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 23,.cp 3,.m3,.cp 43,.cp 3,.m3] (.bp 13 1663 []
    (.rd 631 1703699 1350 [(1292287,653)] (.rl 631 1826113 1350 2700 [.m3,.so 7,.cp 3,.m3,.cp 673,.cp 3,.m3,.cp 31,.cp 3,.m3,.cp 11,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 13,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 23,.cp 3,.m3,.cp 59,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 127,.cp 3,.m3,.so 173,.cp 3,.m3,.cp 157,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 5,.cp 3,.m3,.so 349,.cp 3,.m3,.cp 19,.cp 3,.m3,.sn 701,.cp 3,.m3,.cp 13,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 409,.cp 3,.m3,.so 13,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 11,.cp 3,.m3,.cp 607,.cp 3,.m3,.cp 7,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 17,.cp 3,.m3,.cp 13,.cp 3,.m3] (.rd 1663 3405823 1350 [(3325,5),(6651,3),(13303,53),(26607,3),(53215,5),(106431,3),(212863,7),(425727,3),(851455,5),(1702911,3)] .udf)))
    (.rd 13 19369 745 [(3327,3),(6655,5),(13311,3),(16405,5)] (.rl 13 19681 745 1490 [.cp 7,.cp 3,.m3,.so 11,.cp 3,.m3,.cp 5,.cp 3,.m3,.sq 13,.cp 3,.m3] .udf)))))
    (.rd 79 10111 342 [(1263,3),(2527,7),(5055,3)] .udf)))))))
    (.rd 5 649 65 [(159,3),(319,11),(639,3),(129,3),(259,7),(519,3)] (.rl 5 709 65 130 [.cp 11,.m3,.cp 3,.cp 7,.m3,.cp 3] (.bp 13 103 []
    (.dr 127 (.rd 5 1279 171 [(1029,3)] (.rd 103 823 171 [(205,5),(411,3)] .udf)))
    (.rd 13 1663 65 [(207,3),(415,5),(831,3)] (.br 127
    (.rd 5 1039 131 [] (.rd 127 33273 131 [(253,11),(507,3),(1015,5),(2031,3),(4063,17),(8127,3),(16255,5),(32511,3)] (.rl 127 39877 131 262 [.cp 3,.m3,.cp 11,.cp 3,.m3,.so 17,.cp 3,.m3,.cp 5,.cp 3,.m3,.so 71,.cp 3,.m3,.cp 13,.cp 3,.m3,.so 37,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 5,.cp 3,.m3] .udf)))
    .udf)))))))))))
    (.rd 7 153 11 [(27,3),(55,5),(111,3)] (.rl 7 181 11 22 [.cp 3,.m3] (.bp 5 19 []
    (.rd 7 223 26 [] (.br 31
    (.dr 127 (.rf 19 152 (.rd 19 607 152 [(303,3)] (.rf 31 152 (.rd 31 991 152 [(247,13),(495,3)] (.bp 7 223 []
    (.rf 223 477 (.rd 223 1783 477 [(891,3)] (.bp 19 607 []
    (.rf 31 2223 (.rd 31 3967 2223 [] (.rf 223 2223 (.rd 223 991457 2223 [(3567,3),(7135,5),(14271,3),(28543,17),(57087,3),(114175,5),(228351,3),(456703,13),(913407,3),(270721,11),(541443,3)] (.rl 223 1011973 2223 4446 [.m3,.cp 11,.cp 3,.m3,.so 17,.cp 3,.m3,.sq 223,.cp 3,.m3,.cp 13,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 37,.cp 3,.m3,.so 19,.cp 3,.m3,.cp 31,.cp 3,.m3,.cp 139,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 47,.cp 3,.m3,.cp 7,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 41,.cp 3,.m3,.cp 5,.cp 3,.m3] (.rf 607 2223 (.rd 607 19423 2223 [(2427,3),(4855,5),(9711,3)] (.bp 31 3967 []
    (.rd 223 1769281 5057 [(1082887,13)] (.bp 3967 7933 []
    (.dr 8191 (.rd 223 6220361 13947 [(1826815,5),(3653631,3),(2165775,3),(4331551,7),(3538117,11)] (.rd 7933 63463 13947 [(15865,5),(31731,3)] (.bp 607 19423 []
    (.rd 223 8662657 49468 [(7307263,17),(7076235,3)] (.rf 19423 49468 (.rd 19423 155383 49468 [(77691,3)] (.bp 7933 63463 []
    (.dr 131071 (.rf 19423 224320 (.rd 19423 636452863 224320 wits0 (.rf 63463 224320 (.rd 63463 28472040319 224320 [(253851,3),(507703,7),(1015407,3),(2030815,5),(4061631,3),(8123263,17),(16246527,3),(32493055,5),(64986111,3),(129972223,373),(259944447,3),(519888895,5),(1039777791,3),(2079555583,7),(4159111167,3),(8318222335,5),(16636444671,3)] .udf)))))
    (.rd 7933 1015423 49468 [(126927,3),(253855,5),(507711,3)] (.br 131071
    (.rd 131071 4194271 79456 wits1 (.bp 19423 155383 []
    (.rd 223 72521829 162605 [(14614527,3),(29229055,5),(58458111,3),(14152471,991),(28304943,3),(56609887,43),(58457665,5),(69300817,23)] (.rd 155383 5091590143 162605 wits2 (.br 524287
    (.rd 223 105125767 235708 [] (.bp 7933 1015423 []
    (.rd 223 116916223 306963 [(116915331,3)] (.rd 1015423 8123383 306963 [(2030845,5),(4061691,3)] .udf))
    (.rd 7933 3739743127 235708 [(2030847,3),(4061695,5),(8123391,3),(16246783,7),(32493567,3),(64987135,5),(129974271,3),(259948543,67),(519897087,3),(1039794175,5),(2079588351,3),(2079572485,5),(2465306677,19)] .udf)))
    .udf)))
    (.rd 19423 636452863 79456 wits0 .udf)))
    .udf))))))
    (.rd 607 9630661 13947 [(38847,3),(77695,5),(155391,3),(310783,11),(621567,3),(1243135,5),(2486271,3),(4972543,29)] .udf)))))
    (.rd 3967 126943 5057 [(15867,3),(31735,5),(63471,3)] (.br 8191
    (.bp 8191 16381 []
    (.rf 607 68378 (.rd 607 19886533 68378 [(77695,5),(155391,3),(310783,11),(621567,3),(1243135,5),(2486271,3),(4972543,29),(9945087,3),(4815937,7),(9631875,3),(19263751,13)] (.rf 16381 68378 (.rd 16381 33548287 68378 [(131047,7),(262095,3),(524191,19),(1048383,3),(2096767,233),(4193535,3),(8387071,7),(16774143,3)] (.bp 3967 126943 []
    (.dr 131071 (.rd 223 17326207 148213 [(1826815,5),(3653631,3),(7307263,17),(14614527,3),(2165775,3),(4331551,7),(8663103,3),(7305925,5),(14611851,3)] (.rd 126943 16248703 148213 wits3 .udf)))
    (.rd 3967 2031103 68378 [(253887,3),(507775,5),(1015551,3)] (.br 131071
    (.rd 131071 4194271 142956 wits1 .udf)
    .udf)))))))
    (.rd 8191 262111 13215 [(32763,3),(65527,7),(131055,3)] (.bp 607 19423 []
    (.rf 19423 41348 (.rd 19423 155383 41348 [(77691,3)] (.bp 3967 126943 []
    (.rd 223 8662657 61322 [(1826815,5),(3653631,3),(7307263,17),(3653185,5),(7306371,3)] (.rd 126943 16248703 61322 wits3 (.br 131071
    (.rd 131071 4194271 115233 wits1 (.bp 19423 155383 []
    (.rd 223 116916223 445957 [(14614527,3),(29229055,5),(58458111,3),(14612743,37),(29225487,3),(58450975,5),(116901951,3),(56616577,59),(113233155,3),(58457665,5),(116915331,3),(69300817,23)] (.rf 8191 445957 (.rd 8191 1048447 445957 [(524223,3)] (.rf 155383 445957 (.rd 155383 5091590143 445957 [(621531,3),(1243063,89),(2486127,3),(4972255,5),(9944511,3),(19889023,7),(39778047,3),(79556095,5),(159112191,3),(318224383,37),(636448767,3),(1272897535,5),(2545795071,3)] (.br 524287
    (.rf 8191 2984891 (.rd 8191 2147205121 2984891 [(4193791,7),(8387583,3),(16775167,1531),(33550335,3),(67100671,11),(134201343,3),(268402687,7),(536805375,3),(1073610751,19),(2079580225,5)] (.rf 524287 2984891 (.rd 524287 16777183 2984891 [(4194295,5),(8388591,3)] (.bp 131071 4194271 []
    (.rd 8191 169585628517 10351949 [(2147221503,3),(4294443007,33601),(8588886015,3),(17177772031,7),(34355544063,3),(68711088127,11),(137422176255,3),(4159160451,3),(8318320903,53),(16636641807,3),(33273283615,5),(66546567231,3),(133093134463,1879),(2545484305,5),(5090968611,3),(10181937223,227),(20363874447,3),(40727748895,5),(81455497791,3),(162910995583,7),(8588869633,1447),(17177739267,3),(34355478535,5),(68710957071,3),(137421914143,7817),(68710547521,7),(137421095043,3)] (.rf 4194271 10351949 (.rd 4194271 33554167 10351949 [(16777083,3)] (.bp 126943 16248703 []
    (.rd 8191 467298876243 28525142 [(274844352511,23),(325821991167,3),(274843828287,3),(274842190087,347),(266186252545,5)] (.rf 524287 28525142 (.rd 524287 17037967499521 28525142 wits4 (.rd 16248703 2079833983 28525142 wits5 (.bp 4194271 33554167 []
    (.rf 223 190322618 (.rd 223 233803903 190322618 [] (.rd 8191 1064745010183 190322618 [(549688705023,3),(651643982335,5),(549687656575,5),(532372505091,3),(549684363793,5669)] (.rf 33554167 190322618 (.rd 33554167 1073733343 190322618 [(268433335,5),(536866671,3)] (.bp 223 233803903 [8191]
    (.rf 233803903 1023386746 (.rd 233803903 478830393343 1023386746 [(1870431223,47),(3740862447,3),(7481724895,5),(14963449791,3),(29926899583,7),(59853799167,3),(119707598335,5),(239415196671,3)] (.bp 33554167 1073733343 []
    (.dr 2147483647 (.rf 155383 21825595593 (.rd 155383 52137883385325 21825595593 [(40732721151,3),(81465442303,7),(162930884607,3),(325861769215,5),(651723538431,3),(1303447076863,47),(2606894153727,3),(5213788307455,5),(10427576614911,3),(20855153229823,11),(41710306459647,3),(162930573841,7),(325861147683,3),(651722295367,11),(1303444590735,3),(2606889181471,1392851),(5213778362943,3),(10427556725887,7),(20855113451775,3),(41710226903551,67),(5049544436497,11),(10099088872995,3),(20198177745991,7),(40396355491983,3)] (.rf 16248703 21825595593 (.rd 16248703 2180863999606783 21825595593 [(33277343743,7),(66554687487,3),(133109374975,5),(266218749951,3),(532437499903,3697),(1064874999807,3),(2129749999615,5),(4259499999231,3),(8518999998463,23),(17037999996927,3),(34075999993855,5),(68151999987711,3),(136303999975423,7),(272607999950847,3),(545215999901695,5),(1090431999803391,3)] (.rf 1073733343 21825595593 (.rd 1073733343 35184094183423 21825595593 [(34359466975,5),(68718933951,3),(137437867903,7),(274875735807,3),(549751471615,5),(1099502943231,3),(2199005886463,17),(4398011772927,3),(8796023545855,5),(17592047091711,3)] .udf)))))))
    (.rd 33554167 11258910216289773 1023386746 wits6 (.bp 16248703 2079833983 []
    (.rd 524287 175921525948413 2014747597 [(17592152489983,67),(35184304979967,3),(70368609959935,5),(140737219919871,3),(35184027107857,61),(70368054215715,3),(140736108431431,137)] (.rd 2079833983 4259499997183 2014747597 [(4159667965,5),(8319335931,3),(16638671863,11),(33277343727,3),(66554687455,5),(133109374911,3),(266218749823,13),(532437499647,3),(1064874999295,5),(2129749998591,3)] (.br 2147483647
    (.rf 155383 32595798269 (.rd 155383 52137883385325 32595798269 [(40732721151,3),(81465442303,7),(162930884607,3),(325861769215,5),(651723538431,3),(1303447076863,47),(2606894153727,3),(5213788307455,5),(10427576614911,3),(20855153229823,11),(41710306459647,3),(162930573841,7),(325861147683,3),(651722295367,11),(1303444590735,3),(2606889181471,1392851),(5213778362943,3),(10427556725887,7),(20855113451775,3),(41710226903551,67),(10427494261921,11),(20854988523843,3),(41709977047687,13)] (.rf 2147483647 32595798269 (.rd 2147483647 720575944338702333 32595798269 [(34359738351,3),(68719476703,17),(137438953407,3),(274877906815,5),(549755813631,3),(1099511627263,7),(2199023254527,3),(4398046509055,5),(8796093018111,3),(17592186036223,17),(35184372072447,3),(70368744144895,5),(140737488289791,3),(281474976579583,19),(562949953159167,3),(1125899906318335,5),(2251799812636671,3),(4503599625273343,7),(9007199250546687,3),(18014398501093375,5),(36028797002186751,3),(72057594004373503,31),(144115188008747007,3),(288230376017494015,5),(576460752034988031,3)] .udf))))
    .udf)))
    (.rd 16248703 2180863999606783 1023386746 [(4159667967,3),(8319335935,5),(16638671871,3),(33277343743,7),(66554687487,3),(133109374975,5),(266218749951,3),(532437499903,3697),(1064874999807,3),(2129749999615,5),(4259499999231,3),(8518999998463,23),(17037999996927,3),(34075999993855,5),(68151999987711,3),(136303999975423,7),(272607999950847,3),(545215999901695,5),(1090431999803391,3),(1090423387990801,17),(2180846775981603,3)] (.br 2147483647
    (.rd 2147483647 720575944338702333 1955086167 [(4294967293,9241),(8589934587,3),(17179869175,5),(34359738351,3),(68719476703,17),(137438953407,3),(274877906815,5),(549755813631,3),(1099511627263,7),(2199023254527,3),(4398046509055,5),(8796093018111,3),(17592186036223,17),(35184372072447,3),(70368744144895,5),(140737488289791,3),(281474976579583,19),(562949953159167,3),(1125899906318335,5),(2251799812636671,3),(4503599625273343,7),(9007199250546687,3),(18014398501093375,5),(36028797002186751,3),(72057594004373503,31),(144115188008747007,3),(288230376017494015,5),(576460752034988031,3)] .udf)
    .udf)))))))
    (.rd 223 1108813087 190322618 [(233832447,3),(467664895,5),(935329791,3),(467607807,3),(935215615,5),(277203271,31),(554406543,3),(233832001,13),(467664003,3),(935328007,113)] (.bp 33554167 1073733343 []
    (.rd 1073733343 35184094183423 231325855 wits7 .udf)
    (.rd 33554167 11258910216289773 190322618 wits6 .udf)))))))))
    (.rd 4194271 137437872127 28525142 wits8 .udf))))))
    (.rd 126943 259979263 10351949 [(32497407,3),(64994815,5),(129989631,3)] (.bp 524287 16777183 []
    (.rd 8191 442811750687 27030384 [(274844352511,23),(266186268927,3),(325821991167,3),(274842190087,347),(274843811905,5)] (.rd 16777183 906987397856543 27030384 [(33554365,5),(67108731,3),(134217463,19),(268434927,3),(536869855,5),(1073739711,3),(2147479423,17),(4294958847,3),(8589917695,5),(17179835391,3),(34359670783,33773),(68719341567,3),(137438683135,5),(274877366271,3),(549754732543,17),(1099509465087,3),(2199018930175,5),(4398037860351,3),(8796075720703,47),(17592151441407,3),(35184302882815,5),(70368605765631,3),(140737211531263,17),(281474423062527,3),(562948846125055,5)] (.bp 4194271 33554167 []
    (.rf 223 139026994 (.rd 223 233803903 139026994 [(226466311,3041)] (.rd 8191 2277540215707 139026994 [(549688705023,3),(1099377410047,7),(2198754820095,3),(532372537855,5),(1064745075711,3),(2129490151423,79),(651643982335,5),(1303287964671,3),(549687623811,3),(1099375247623,61),(2198750495247,3),(549684363793,5669),(1099368727587,3),(2198737455175,5)] (.rd 16777183 4664962640555803 139026994 [(1125897692250111,3),(2251795384500223,43),(4503590769000447,3),(1125888800343121,251),(2251777600686243,3),(4503555201372487,13)] (.rf 33554167 139026994 (.rd 33554167 1073733343 139026994 [(268433335,5),(536866671,3)] (.bp 223 233803903 [8191]
    (.rf 126943 342963849 (.rd 126943 4159668223 342963849 [(519958527,3),(1039917055,5),(2079834111,3)] (.rd 16777183 5629488494804925 342963849 [] (.rd 233803903 478830393343 342963849 [(467607805,5),(935215611,3),(1870431223,47),(3740862447,3),(7481724895,5),(14963449791,3),(29926899583,7),(59853799167,3),(119707598335,5),(239415196671,3)] (.bp 33554167 1073733343 []
    (.rd 1073733343 35184094183423 503923224 wits7 .udf)
    (.rd 33554167 11258910216289773 342963849 wits6 .udf))))))
    (.rd 223 1108813087 139026994 [(233832447,3),(467664895,5),(935329791,3),(467607807,3),(935215615,5),(452932623,3),(905865247,7),(277203271,31),(554406543,3)] (.bp 126943 259979263 []
    (.rd 8191 2748443541501 298829740 [(2606575929343,71)] (.rd 16777183 5629488494804925 298829740 [] (.rd 259979263 33277345663 298829740 [(519958525,5),(1039917051,3),(2079834103,4021),(4159668207,3),(8319336415,5),(16638672831,3)] (.bp 33554167 1073733343 []
    (.rd 1073733343 35184094183423 414068866 wits7 (.bp 223 1108813087 [155383]
    (.rd 1108813087 567712300543 660854690 [(2217626173,7),(4435252347,3),(8870504695,5),(17741009391,3),(35482018783,28201),(70964037567,3),(141928075135,5),(283856150271,3)] .udf)
    (.rd 223 74826383805 414068866 [(1870659583,13),(3741319167,3),(7482638335,5),(14965276671,3),(29930553343,439),(59861106687,3),(1870431231,3),(3740862463,13),(7481724927,3),(14963449855,5),(29926899711,3),(59853799423,11),(2217626175,3),(4435252351,19379),(8870504703,3),(17741009407,11),(35482018815,3),(70964037631,19),(7482623617,7),(14965247235,3),(29930494471,37),(59860988943,3)] .udf)))
    (.rd 33554167 11258910216289773 298829740 wits6 .udf)))))
    (.rd 126943 4159668223 139026994 [(519958527,3),(1039917055,5),(2079834111,3)] .udf))))))))))
    (.rd 4194271 137437872127 27030384 wits8 .udf))))
    (.rd 524287 10854784570725 10351949 wits4 .udf)))))))
    (.rd 131071 67108351 2984891 [(8388543,3),(16777087,71),(33554175,3)] .udf))))))
    (.bp 8191 1048447 []
    (.bp 1048447 2096893 []
    (.rd 2096893 5166773708501 1232007 [(4193785,5),(8387571,3),(16775143,7),(33550287,3),(67100575,5),(134201151,3),(268402303,13),(536804607,3),(1073609215,5),(2147218431,3),(4294436863,21407),(8588873727,3),(17177747455,5),(34355494911,3),(68710989823,7),(137421979647,3),(274843959295,5),(549687918591,3),(1099375837183,13),(2198751674367,3),(4397503348735,5)] .udf)
    (.rd 1048447 8588877823 776048 [(4193787,3),(8387575,5),(16775151,3),(33550303,29),(67100607,3),(134201215,5),(268402431,3),(536804863,7),(1073609727,3),(2147219455,5),(4294438911,3)] .udf))
    (.rd 8191 2147205121 445957 [(2096895,3),(4193791,7),(8387583,3),(16775167,1531),(33550335,3),(67100671,11),(134201343,3),(268402687,7),(536805375,3),(1073610751,19),(2079580225,5)] .udf))))))))
    (.rd 19423 636452863 115233 wits0 (.bp 8191 262111 []
    (.bp 262111 524221 []
    (.rd 524221 274842779647 338375 wits9 (.br 524287
    (.bp 524287 1048573 []
    (.rf 223 10607501 (.rd 223 116916223 10607501 [(14614527,3),(29229055,5),(58458111,3),(17325315,3),(34650631,97),(69301263,3),(56616577,59),(113233155,3),(58457665,5),(116915331,3)] (.rf 131071 10607501 (.rd 131071 67108351 10607501 [(16777087,71),(33554175,3)] (.rf 1048573 10607501 (.rd 1048573 2147477503 10607501 [(16777167,3),(33554335,5),(67108671,3),(134217343,13),(268434687,3),(536869375,5),(1073738751,3)] (.bp 126943 16248703 []
    (.rd 16248703 2079833983 30553438 wits5 (.bp 131071 67108351 []
    (.rd 67108351 536866807 56090706 [(134216701,31),(268433403,3)] (.bp 223 116916223 []
    (.rd 116916223 25210684917005819 107815170 [(233832445,5),(467664891,3),(935329783,17),(1870659567,3),(3741319135,5),(7482638271,3),(14965276543,7),(29930553087,3),(59861106175,5),(119722212351,3),(239444424703,11),(478888849407,3),(957777698815,5),(1915555397631,3),(3831110795263,19),(7662221590527,3),(15324443181055,5),(30648886362111,3),(61297772724223,7),(122595545448447,3),(245191090896895,5),(490382181793791,3),(980764363587583,12041),(1961528727175167,3),(3923057454350335,5),(7846114908700671,3),(15692229817401343,17)] (.bp 67108351 536866807 []
    (.rd 116916223 31545806594699593 134907739 [(31384459634802687,3)] (.rd 536866807 70368206127103 134907739 [(1073733613,29),(2147467227,3),(4294934455,5),(8589868911,3),(17179737823,59),(34359475647,3),(68718951295,5),(137437902591,3),(274875805183,7),(549751610367,3),(1099503220735,5),(2199006441471,3),(4398012882943,3299),(8796025765887,3),(17592051531775,5),(35184103063551,3)] .udf))
    (.rd 67108351 2199006445567 107815170 [(1073733615,3),(2147467231,7),(4294934463,3),(8589868927,761),(17179737855,3),(34359475711,11),(68718951423,3),(137437902847,7),(274875805695,3),(549751611391,18583),(1099503222783,3)] .udf)))
    (.rd 223 554410111 56090706 [(233832447,3),(467664895,5),(138602527,7),(277205055,3),(233802565,5),(467605131,3),(467663557,17)] .udf)))
    (.rd 131071 68718952447 30553438 [(134216703,3),(268433407,11),(536866815,3),(1073733631,8941),(2147467263,3),(4294934527,13),(8589869055,3),(17179738111,61),(34359476223,3)] .udf)))
    (.rd 126943 259979263 10607501 [(32497407,3),(64994815,5),(129989631,3)] .udf))))))))
    (.rd 524287 16777183 954244 wits10 .udf))
    .udf))
    (.rd 262111 107800487857 205639 wits11 .udf))
    (.rd 8191 1048447 115233 [(524223,3)] .udf)))))
    (.bp 19423 155383 []
    (.rd 223 45179353 101299 [(14614527,3),(29229055,5),(14612743,37),(29225487,3)] (.rd 155383 5091590143 101299 wits2 (.bp 8191 262111 []
    (.rd 223 73638167 165108 [(58458111,3),(56616577,59),(69300817,23)] (.bp 262111 524221 []
    (.rd 223 107494919 241020 [] (.rd 524221 252695490839 241020 wits9 .udf))
    (.rd 262111 86553245975 165108 wits11 .udf)))
    (.rd 8191 1048447 101299 [(524223,3)] .udf))))
    (.rd 19423 636452863 61322 wits0 .udf)))))
    (.rd 3967 2031103 41348 [(253887,3),(507775,5),(1015551,3)] (.br 131071
    (.rd 131071 4194271 60403 wits1 (.bp 19423 155383 []
    (.rd 155383 5091590143 98815 wits2 (.bp 8191 262111 []
    (.bp 262111 524221 []
    (.rd 524221 238437728081 227421 wits9 (.br 524287
    (.rd 524221 274842779647 401642 [] (.bp 524287 1048573 []
    (.rd 1048573 2147477503 650998 wits12 (.bp 223 1769281 [3967]
    (.rd 1769281 14154247 1029970 [(3538561,13),(7077123,3)] .udf)
    (.rd 223 7077127 650998 [(1826815,5),(3653631,3),(3538563,3)] (.bp 3967 2031103 []
    (.rd 223 116916223 958074 [(7307263,17),(14614527,3),(29229055,5),(58458111,3),(58457665,5),(116915331,3),(69300817,23)] (.rd 2031103 16248823 958074 [(4062205,5),(8124411,3)] .udf))
    (.rd 3967 519962623 650998 [(4062207,3),(8124415,5),(16248831,3),(32497663,11),(64995327,3),(129990655,5),(259981311,3)] .udf)))))
    (.rd 524287 16777183 401642 wits10 (.bp 223 1769281 [3967]
    (.rd 1769281 14154247 519594 [(3538561,13),(7077123,3)] .udf)
    (.rd 223 7077127 401642 [(1826815,5),(3653631,3),(3538563,3)] .udf)))))
    .udf))
    (.rd 262111 83147375641 158611 wits11 (.br 524287
    (.rd 262111 119212800797 227409 [] (.bp 524287 1048573 []
    (.rd 262111 152226729691 290386 [(137421651967,28627)] (.rd 1048573 2147477503 290386 wits12 .udf))
    (.rd 524287 16777183 227409 wits10 .udf)))
    .udf)))
    (.rd 8191 1048447 98815 [(524223,3)] .udf)))
    (.rd 19423 636452863 60403 wits0 .udf)))
    (.bp 19423 155383 []
    (.rd 155383 5091590143 56340 wits2 .udf)
    (.rd 19423 636452863 41348 wits0 .udf)))))))
    (.rd 607 9943873 13215 [(38847,3),(77695,5),(155391,3),(310783,11),(621567,3),(1243135,5),(2486271,3),(4972543,29),(4815937,7),(9631875,3)] .udf))))
    .udf))))
    (.rd 31 37633 2223 [(7935,3),(15871,59),(31743,3),(13825,5),(27651,3)] .udf)))))))))
    (.rd 19 18125 477 [(1215,3),(2431,11),(4863,3),(9727,71),(1177,11),(2355,3),(4711,7),(9423,3),(8473,37),(16947,3)] (.rl 19 23293 477 954 [.m3,.cp 41,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 53,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 43,.cp 3,.m3,.cp 11,.cp 3,.m3,.cp 47,.cp 3,.m3,.cp 67,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 31,.cp 3,.m3,.cp 97,.cp 3,.m3,.so 7,.cp 3,.m3,.sn 257,.cp 3,.m3,.cp 5,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 11,.cp 3,.m3,.sq 23,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 29,.cp 3,.m3,.sn 269,.cp 3,.m3,.cp 61,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 5,.cp 3,.m3,.so 5,.cp 3,.m3,.so 7,.cp 3,.m3,.cp 37,.cp 3,.m3,.cp 11,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 113,.cp 3,.m3,.cp 13,.cp 3,.m3,.cp 17,.cp 3,.m3,.cp 5,.cp 3,.m3,.so 5,.cp 3,.m3,.so 11,.cp 3,.m3,.cp 7,.cp 3,.m3,.sq 19,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 23,.cp 3,.m3,.cp 31,.cp 3,.m3,.cp 41,.cp 3,.m3,.cp 59,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 13,.cp 3,.m3] (.bp 31 991 []
    (.rd 19 34959 920 [(33895,5)] (.rl 19 37657 920 1840 [.cp 3,.m3,.cp 5,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 197,.cp 3,.m3,.cp 17,.cp 3,.m3,.sn 467,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 23,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 103,.cp 3,.m3,.so 13,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 11,.cp 3,.m3,.cp 59,.cp 3,.m3,.cp 13,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 29,.cp 3,.m3,.so 7,.cp 3,.m3,.sn 61,.cp 3,.m3,.so 11,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 11,.cp 3,.m3] (.rd 991 7927 920 [(1981,7),(3963,3)] (.bp 223 1783 []
    (.rd 1783 228223 1899 [(3565,5),(7131,3),(14263,17),(28527,3),(57055,5),(114111,3)] (.bp 991 7927 []
    (.rd 19 94885 2497 [(38911,167),(77823,3),(67753,7)] (.rl 19 98533 2497 4994 [.cp 5,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 419,.cp 3,.m3,.cp 11,.cp 3,.m3,.cp 67,.cp 3,.m3,.cp 5,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 13,.cp 3,.m3,.sn 631,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 127,.cp 3,.m3,.cp 101,.cp 3,.m3,.cp 29,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 97,.cp 3,.m3,.so 7,.cp 3,.m3,.cp 31,.cp 3,.m3,.cp 37,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 17,.cp 3,.m3,.cp 281,.cp 3,.m3,.cp 41,.cp 3,.m3,.cp 5,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 163,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 149,.cp 3,.m3,.cp 5,.cp 3,.m3,.so 5,.cp 3,.m3] (.rd 7927 39587437 2497 [(15853,83),(31707,3),(63415,5),(126831,3),(253663,29),(507327,3),(1014655,5),(2029311,3),(4058623,2969),(8117247,3),(16234495,5),(32468991,3)] .udf)))
    (.rd 991 2029567 1899 [(15855,3),(31711,19),(63423,3),(126847,7),(253695,3),(507391,67),(1014783,3)] .udf)))
    (.rd 223 410319 920 [(3567,3),(7135,5),(14271,3),(28543,17),(57087,3),(114175,5),(228351,3)] (.rl 223 487477 920 1840 [.cp 3,.m3,.sn 461,.cp 3,.m3,.cp 673,.cp 3,.m3,.so 29,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 11,.cp 3,.m3,.cp 73,.cp 3,.m3,.cp 31,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 151,.cp 3,.m3,.cp 281,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 191,.cp 3,.m3,.cp 5,.cp 3,.m3,.sn 241,.cp 3,.m3,.cp 19,.cp 3,.m3,.cp 11,.cp 3,.m3,.cp 677,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 79,.cp 3,.m3,.cp 17,.cp 3,.m3,.cp 13,.cp 3,.m3,.cp 83,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 29,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 653,.cp 3,.m3,.cp 11,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 727,.cp 3,.m3,.cp 601,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 13,.cp 3,.m3,.cp 103,.cp 3,.m3,.cp 23,.cp 3,.m3,.cp 17,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 149,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 53,.cp 3,.m3,.cp 5,.cp 3,.m3,.so 17,.cp 3,.m3,.cp 197,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 13,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 11,.cp 3,.m3,.so 67,.cp 3,.m3,.cp 263,.cp 3,.m3,.so 7,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 17,.cp 3,.m3,.cp 167,.cp 3,.m3,.so 5,.cp 3,.m3] .udf))))))
    (.rd 31 3967 477 [(1983,3)] .udf)))))))
    (.rd 7 433 152 [(265,5)] (.bp 7 433 [31]
    (.rd 433 3463 235 [(865,5),(1731,3)] .udf)
    (.rd 7 1063 152 [(447,3),(895,5),(531,3),(867,3)] (.bp 19 607 []
    (.rd 7 2841 203 [(1791,3),(1735,5)] (.rl 7 2953 203 406 [.cp 3,.m3,.cp 19,.cp 3,.m3,.cp 41,.cp 3,.m3] .udf))
    (.rd 19 5775 152 [(1215,3),(2431,11),(4863,3),(1177,11),(2355,3),(4711,7)] (.rl 19 7333 152 304 [.cp 3,.m3,.so 7,.cp 3,.m3,.cp 5,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 11,.cp 3,.m3,.cp 7,.cp 3,.m3,.so 13,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 61,.cp 3,.m3,.sn 89,.cp 3,.m3,.cp 13,.cp 3,.m3,.sn 23,.cp 3,.m3,.cp 5,.cp 3,.m3,.sq 19,.cp 3,.m3] .udf))))))))))))
    (.bp 19 37 []
    (.rf 37 86 (.rd 37 6363 86 [(147,3),(295,5),(591,3),(1183,7),(2367,3),(4735,5)] (.rl 37 7177 86 172 [.cp 3,.m3,.cp 17,.cp 3,.m3,.so 7,.cp 3,.m3,.cp 5,.cp 3,.m3] (.br 127
    (.rf 7 263 (.rd 7 1777 263 [(447,3),(895,5),(517,11),(1035,3)] (.rd 37 9397 263 [] (.rf 127 263 (.rd 127 66801 263 [(507,3),(1015,5),(2031,3),(4063,17),(8127,3),(16255,5),(32511,3),(65023,7)] (.rl 127 71881 263 526 [.cp 3,.m3,.cp 11,.cp 3,.m3,.so 67,.cp 3,.m3,.cp 17,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 7,.cp 3,.m3,.so 5,.cp 3,.m3] .udf))))))
    .udf))))
    (.rd 19 151 26 [(75,3)] .udf))))
    (.rd 5 79 11 [(39,3),(69,3)] (.br 31
    (.rd 7 223 17 [] (.bp 31 61 []
    (.rd 61 487 24 [(121,11),(243,3)] (.bp 5 79 []
    (.br 127
    (.rd 127 11937 47 [(253,11),(507,3),(1015,5),(2031,3),(4063,17),(8127,3)] (.rl 127 39877 47 94 [.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 47,.cp 3,.m3,.cp 61,.cp 3,.m3,.so 29,.cp 3,.m3,.so 61,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 23,.cp 3,.m3,.so 73,.cp 3,.m3,.cp 97,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 59,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 29,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 71,.cp 3,.m3,.cp 11,.cp 3,.m3,.so 103,.cp 3,.m3,.cp 13,.cp 3,.m3,.cp 5,.cp 3,.m3,.so 7,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 17,.cp 3,.m3,.cp 73,.cp 3,.m3,.cp 5,.cp 3,.m3,.sq 127,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 11,.cp 3,.m3,.so 17,.cp 3,.m3,.cp 5,.cp 3,.m3,.so 71,.cp 3,.m3,.cp 13,.cp 3,.m3,.so 37,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 5,.cp 3,.m3] (.bp 79 157 []
    (.bp 7 223 []
    (.rd 223 1783 97 [(445,5),(891,3)] (.bp 157 313 []
    (.rl 127 53593 140 314 [.uo 157,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 19,.cp 3,.m3,.cp 11,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 7,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 29,.cp 3,.m3,.cp 31,.cp 3,.m3,.cp 5,.cp 3,.m3,.so 11,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 7,.cp 3,.m3,.so 7,.cp 3,.m3,.cp 5,.cp 3,.m3,.so 101,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 23,.cp 3,.m3] (.rd 313 2503 140 [(625,5),(1251,3)] .udf))
    (.rd 157 5023 97 [(627,3),(1255,5),(2511,3)] .udf)))
    (.rd 7 853 67 [(447,3)] .udf))
    (.rd 79 631 47 [(315,3)] .udf))))
    .udf)
    (.rd 5 139 24 [] (.br 127
    (.rd 127 7619 30 [(253,11),(507,3),(1015,5),(2031,3),(4063,17)] (.rl 127 39877 30 60 [.m3,.so 31,.cp 3,.m3,.cp 5,.cp 3,.m3,.so 37,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 67,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 47,.cp 3,.m3,.cp 61,.cp 3,.m3,.so 29,.cp 3,.m3,.so 61,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 23,.cp 3,.m3,.so 73,.cp 3,.m3,.cp 97,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 59,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 29,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 71,.cp 3,.m3,.cp 11,.cp 3,.m3,.so 103,.cp 3,.m3,.cp 13,.cp 3,.m3,.cp 5,.cp 3,.m3,.so 7,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 17,.cp 3,.m3,.cp 73,.cp 3,.m3,.cp 5,.cp 3,.m3,.sq 127,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 11,.cp 3,.m3,.so 17,.cp 3,.m3,.cp 5,.cp 3,.m3,.so 71,.cp 3,.m3,.cp 13,.cp 3,.m3,.so 37,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 5,.cp 3,.m3] .udf))
    .udf))))
    (.rd 31 991 17 [(123,3),(247,13),(495,3)] .udf)))
    .udf))))))
    .udf))
    (.rd 3 11 3 [] (.br 7
    (.bp 3 11 []
    (.rd 11 43 5 [(21,3)] (.bp 7 13 []
    (.rd 13 103 9 [(25,5),(51,3)] (.br 31
    (.bp 11 43 []
    (.rd 43 1547 18 [(85,5),(171,3),(343,7),(687,3),(1375,5)] (.rl 43 5503 18 36 [.m3,.cp 23,.cp 3,.m3,.cp 31,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 29,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 37,.cp 3,.m3,.so 37,.cp 3,.m3,.cp 19,.cp 3,.m3,.sq 43,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 11,.cp 3,.m3,.cp 17,.cp 3,.m3,.so 5,.cp 3,.m3,.so 29,.cp 3,.m3,.cp 5,.cp 3,.m3] (.bp 31 61 []
    (.rd 61 487 25 [(121,11),(243,3)] (.bp 13 103 []
    (.rd 103 823 33 [(205,5),(411,3)] .udf)
    (.rd 13 649 25 [(207,3),(415,5)] (.rl 13 1117 25 50 [.cp 11,.cp 3,.m3,.so 7,.cp 3,.m3,.cp 5,.cp 3,.m3,.sn 17,.cp 3,.m3,.cp 31,.cp 3,.m3,.so 5,.cp 3,.m3] .udf))))
    (.rd 31 991 18 [(123,3),(247,13),(495,3)] .udf))))
    (.rd 11 285 13 [(87,3),(175,5)] (.rl 11 373 13 26 [.cp 3,.so 7,.m3,.cp 3] .udf)))
    .udf))
    (.rd 7 69 5 [(27,3),(55,5)] (.rl 7 181 5 10 [.cp 3,.m3,.sq 7,.cp 3,.m3,.so 5,.cp 3,.m3] .udf))))
    (.rd 3 23 4 [] (.bp 7 13 []
    (.rd 13 103 5 [(25,5),(51,3)] .udf)
    (.rd 7 55 4 [(27,3)] (.rl 7 181 4 8 [.cp 5,.cp 3,.so 3,.sq 7,.cp 3,.cp 5,.so 5,.cp 3,.so 3] .udf)))))
    .udf)))
    .udf)
private def initState: State :=
    { pIn := [], used := [], hasMod2 := false, roots := R0List, lbs := [] }
private theorem mersenneWits_ok: checkMersenneWits mersenneCompWits = true := by
  decide +kernel
private theorem z1Wits_ok: checkZ1Wits z1CompWits = true := by
  decide +kernel
private theorem cert_ok: checkCert myCert initState = true := by
  decide +kernel
end LastCase
open LastCase in
private theorem exclude167772161: H3 := by
  intro n hn hrep ht
  obtain ⟨P, hD⟩ := extract_H3Data hn hrep ht
  have hInit: StateValid P initState :=
    ⟨List.nodup_nil, by simp [initState], by simp [initState], by simp [initState],
      fun r hr _ => Or.inr hr, by simp [initState]⟩
  exact checkCert_sound hD mersenneCompWits z1CompWits mersenneWits_ok z1Wits_ok
    myCert initState cert_ok hInit

private theorem empty_large (n z : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (hz: ∀ p:ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z) (hl: 1269 ≤ z): False := by
  rcases classifyLarge n z hn hz hl with ⟨rfl, ht⟩ | ⟨rfl, ht⟩
  · exact exclude65537 n hn hz ht
  · exact exclude167772161 n hn hz ht

end Erdos1052LargeRepeated

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R49_H2_R2.H3 := by
  refine ⟨0, ?_⟩
  intro n z hn hz hl
  exact (Erdos1052LargeRepeated.empty_large n z hn hz hl).elim
