import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2_H1_R1
import Mathlib.Tactic.Eval
/-!
# Four squarefree residuals for the 43-present branch without 47, 61, or 103

The price argument and its proof checker below are adapted from @kunyoungparkk's accepted
H4 proof with original attribution and method notes preserved. The upstream engine has Git blob
bdf744946c13d14286c669c21d63d893bddc930e. @jaredsaintaubin introduced the ten-prime
cancellation using earlier work of @sobrien032. The immediate parent and the four-way split at
43 are @mkahugu's. The present price vector, rational fee certificate, forced alternatives,
four squarefree residuals and numerical traversals are by @tharunekam.
A successor with repeated reserves closes by Feasible.distinct. Identical
closed states across these four traversals reuse their earlier proofs.
-/
/-!
For the 43-present case of epowell40's #67803, a finite multiplicative price bound
forces 47 or 71. Each consumes at least one of the two remaining factors of three.
In both cases the odd reserves are then distinct primes. The least-prime search
uses hkvst's dyadic exhaustion for the 17-present sibling in #87843, with separate
row certificates, normalized initial states and the full 256-bit interval.
Manolosake introduced factor-price cancellation for this exact case in #83986;
sobrien032 addressed the different 37-present branch in #82324. The path estimates
are due to adammcarter, the six-unit ledger to nocluetoday, the cutoff estimate to
alanaut24, and internal-factor priority to ruben-deev (note 348709).
Perturbedmuffin observed the dyadic balance and drdedge previously reported a
numerical exhaustion of this H4. The modular Fermat test follows agentcarlosian
and the frontier work of aroth01. The packed rows certify the excluded cells.
-/
-- Credit: @kunyoungparkk
-- uses note #348709
namespace W99H4Price
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti mersenne_bound)
def shifts (D : Finset ℕ) : ℕ := ∏ q ∈ D, (1 + q)

def supportProd (D : Finset ℕ) : ℕ := ∏ q ∈ D, q

theorem odd_factor_of_shift {q : ℕ} (hnot : ¬∃ k : ℕ, 1+q = 2^k) :
    ∃ p : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ p ∣ 1+q := by
  let b := ordCompl[2] (1+q)
  have hb : b ≠ 1 := by
    intro hx
    apply hnot
    refine ⟨(1+q).factorization 2, ?_⟩
    have h := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
    change 2^((1+q).factorization 2) * b = 1+q at h
    simpa [hx] using h.symm
  obtain ⟨p, hp, hpb⟩ := Nat.exists_prime_and_dvd hb
  refine ⟨p, hp, ?_, hpb.trans (Nat.ordCompl_dvd _ _)⟩
  rintro rfl
  exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+q ≠ 0) hpb

theorem child_size {q p : ℕ} (pr : q.Prime) (hodd : q ≠ 2) (pp : p.Prime)
    (hp : p ≠ 2) (hdiv : p ∣ 1+q) : 2*p ≤ 1+q := by
  obtain ⟨x,hx⟩ := pr.odd_of_ne_two hodd
  have heven : 2 ∣ 1+q := ⟨x+1, by omega⟩
  obtain ⟨k,hk⟩ := hdiv
  have h0 : k ≠ 0 := by rintro rfl; simp at hk
  have h1 : k ≠ 1 := by
    rintro rfl
    simp only [mul_one] at hk
    have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp (hk ▸ heven)
    exact hp h.symm
  rw [hk]
  exact (Nat.mul_le_mul_right p (show 2 ≤ k by omega)).trans_eq (Nat.mul_comm k p)

def primeWeightProduct (w : ℕ → ℚ) (n : ℕ) : ℚ := (n.primeFactorsList.map w).prod

theorem primeWeightProduct_ge_one (w : ℕ → ℚ) (hw : ∀ n, 1 ≤ w n) (n : ℕ) : 1 ≤ primeWeightProduct w n := by
  unfold primeWeightProduct
  induction n.primeFactorsList with
  | nil => simp
  | cons p xs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (hw p) ih

theorem primeWeightProduct_mul (w : ℕ → ℚ) {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    primeWeightProduct w (x*y) = primeWeightProduct w x * primeWeightProduct w y := by
  have h := ((Nat.perm_primeFactorsList_mul hx hy).map w).prod_eq
  simpa [primeWeightProduct] using h

theorem primeWeightProduct_mono_dvd (w : ℕ → ℚ) (hw : ∀ n, 1 ≤ w n) {x y : ℕ} (hy : y ≠ 0) (hd : x ∣ y) :
    primeWeightProduct w x ≤ primeWeightProduct w y := by
  obtain ⟨k,rfl⟩ := hd
  rw [primeWeightProduct_mul w (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  exact le_mul_of_one_le_right (zero_le_one.trans (primeWeightProduct_ge_one w hw x)) (primeWeightProduct_ge_one w hw k)

theorem primeWeightProduct_prime (w : ℕ → ℚ) {p : ℕ} (hp : Nat.Prime p) : primeWeightProduct w p = w p := by
  simp [primeWeightProduct, Nat.primeFactorsList_prime hp]

theorem primeWeightProduct_two_pow (w : ℕ → ℚ) (h2 : w 2 = 1) (a : ℕ) : primeWeightProduct w (2^a) = 1 := by
  simp [primeWeightProduct, Nat.prime_two.primeFactorsList_pow, h2]

theorem primeWeightProduct_prod (w : ℕ → ℚ) (T : Finset ℕ) (f : ℕ → ℕ)
    (hp : ∀ q ∈ T, 0 < f q) :
    primeWeightProduct w (∏ q ∈ T, f q) = ∏ q ∈ T, primeWeightProduct w (f q) := by
  induction T using Finset.induction_on with
  | empty => simp [primeWeightProduct]
  | @insert q T hq ih =>
    have hpos (p : ℕ) (h : p ∈ T) := hp p (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert hq, Finset.prod_insert hq,
      primeWeightProduct_mul w (hp q (Finset.mem_insert_self ..)).ne' (Finset.prod_pos hpos).ne', ih hpos]

def potential (p : ℕ) : ℚ := if 2 < p then (p:ℚ)/((p:ℚ)-1) else 1

def abundance (q : ℕ) : ℚ := ((q:ℚ)+1)/q

def terminalFactor (q : ℕ) : ℚ := ((q:ℚ)+1)/((q:ℚ)-1)

theorem potential_ge_one (p : ℕ) : 1 ≤ potential p := by
  unfold potential
  split
  · have hx : 2 < (p:ℚ) := by exact_mod_cast (show 2 < p by assumption)
    apply (le_div_iff₀ (by linarith)).mpr
    linarith
  · rfl

theorem charge_eq {q : ℕ} (h : 2 < q) :
    abundance q * potential q = terminalFactor q := by
  have hq : (2:ℚ) < q := by exact_mod_cast h
  simp only [abundance, potential, if_pos h, terminalFactor]
  field_simp

noncomputable def terminalSet (T : Finset ℕ) : Finset ℕ := by
  classical
  exact T.filter fun q => ∃ k : ℕ, 1+q=2^k

theorem mem_terminalSet {T : Finset ℕ} {q : ℕ} :
    q ∈ terminalSet T ↔ q ∈ T ∧ ∃ k : ℕ, 1+q=2^k := by
  classical
  simp [terminalSet]

theorem charge_le_at_floor {q r : ℕ} (hq : 2 < q) (hr : 2 < r)
    (hqr : 2*r ≤ 1+q) : abundance q*potential q ≤ potential r := by
  have hq' : (2:ℚ)<q := by exact_mod_cast hq
  have hr' : (2:ℚ)<r := by exact_mod_cast hr
  have hqr' : 2*(r:ℚ)≤1+q := by exact_mod_cast hqr
  simp only [abundance, potential, if_pos hq, if_pos hr]
  have hz : (q:ℚ)≠0 := by linarith
  field_simp
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

theorem abundance_times_support {T : Finset ℕ} (pos : ∀ q ∈ T, 0 < q) :
    (∏ q ∈ T, abundance q)*(supportProd T : ℚ) = (shifts T : ℚ) := by
  unfold supportProd shifts
  push_cast
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have hn : (q:ℚ) ≠ 0 := by exact_mod_cast (pos q hq).ne'
  unfold abundance
  field_simp
  ring

end W99H4Price

namespace W99H4Price
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti mersenne_bound)
open scoped BigOperators

def ticket (H : ℕ) (tab : ℕ → ℚ) (p : ℕ) : ℚ :=
  if p ≤ H then tab p else potential p

def terminalPrice (w : ℕ → ℚ) (ban : Finset ℕ) (p : ℕ) : ℚ :=
  if p ∈ ban then 1 else abundance p * w p

def rootPrice (w : ℕ → ℚ) (ban : Finset ℕ) : ℚ :=
  let β := terminalPrice w ban
  (β 3 * β 7 * β 31 * β 127) * (2048 / 2047)

end W99H4Price

namespace W99H4Price
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti mersenne_bound)
open scoped BigOperators
theorem weighted_gain_majorant (gain : ℕ → ℚ) (positive : ∀ q, 0 ≤ gain q) (w : ℕ → ℚ) (hw : ∀ n, 1 ≤ w n) (hw2 : w 2 = 1)
    {a C : ℕ} {T : Finset ℕ} (hc : C ≠ 0) (hp : ∀ q ∈ T, Nat.Prime q ∧ q ≠ 2)
    (hd : shifts T ∣ 2^a*C*supportProd T)
    (hnon : ∀ q ∈ T, (¬∃ k : ℕ, 1+q = 2^k) →
      gain q*w q ≤ primeWeightProduct w (1+q)) :
    (∏ q ∈ T, gain q) ≤ primeWeightProduct w C *
      ∏ q ∈ terminalSet T, (gain q*w q) := by
  classical
  let W := ∏ q ∈ T, w q
  have hW : 0 < W := Finset.prod_pos fun q _ => zero_lt_one.trans_le (hw q)
  let L := T.filter fun q => ∃ k : ℕ, 1+q=2^k
  let Z := ∏ q ∈ L, (gain q*w q)
  have pos (q : ℕ) : 0 ≤ gain q*w q :=
    mul_nonneg (positive q) (zero_le_one.trans (hw q))
  have hz : 0 ≤ Z := Finset.prod_nonneg fun q _ => pos q
  have point (q : ℕ) (hq : q ∈ T) :
      gain q*w q ≤ primeWeightProduct w (1+q) *
        (if (∃ k : ℕ, 1+q=2^k) then gain q*w q else 1) := by
    by_cases hf : ∃ k : ℕ, 1+q=2^k
    · rw [if_pos hf]
      exact le_mul_of_one_le_left (pos q) (primeWeightProduct_ge_one w hw _)
    · simpa [hf] using hnon q hq hf
  have hpoint := Finset.prod_le_prod (s := T) (fun q _ => pos q) point
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Finset.prod_filter] at hpoint
  have hsh := primeWeightProduct_prod w T (fun q => 1+q) (by intros; omega)
  have hsup := primeWeightProduct_prod w T (fun q => q) (fun q hq => (hp q hq).1.pos)
  have hpr : primeWeightProduct w (supportProd T) = W := by
    refine hsup.trans (Finset.prod_congr rfl ?_)
    exact fun q hq => primeWeightProduct_prime w (hp q hq).1
  have hn : supportProd T ≠ 0 := (Finset.prod_pos fun q hq => (hp q hq).1.pos).ne'
  have upper := primeWeightProduct_mono_dvd w hw (mul_ne_zero (mul_ne_zero (by positivity) hc) hn) hd
  rw [primeWeightProduct_mul w (mul_ne_zero (by positivity) hc) hn, primeWeightProduct_mul w (by positivity) hc,
    primeWeightProduct_two_pow w hw2, one_mul, hpr] at upper
  change (∏ q ∈ T, gain q)*W ≤ (∏ q ∈ T, primeWeightProduct w (1+q))*Z at hpoint
  rw [← hsh] at hpoint
  have final := hpoint.trans (mul_le_mul_of_nonneg_right upper hz)
  have hcancel : (∏ q ∈ T, gain q)*W ≤ (primeWeightProduct w C*Z)*W := by
    simpa only [mul_right_comm (primeWeightProduct w C) W Z] using final
  exact le_of_mul_le_mul_right hcancel hW

theorem finite_fees {H : ℕ} (hH : 5 ≤ H) (tab : ℕ → ℚ) (ban : Finset ℕ)
    (allows : ℕ → Prop) (S : Finset ℕ) (fee : ℕ → ℚ) (paid : ∀ q, 1 ≤ fee q) (off : ∀ q ∉ S, fee q = 1)
    (cap : ∀ n : Fin (H+1), 1 ≤ tab n ∧ tab n ≤ potential n ∧
      (2 < n.val → min (potential n) (terminalFactor (H+1)) ≤ tab n))
    (small : ∀ q : Fin (H+1), q.val.Prime → 3 < q.val → q.val ∉ ban → allows q →
      1+q.val ≠ 2^(1+q.val).log2 →
      abundance q * tab q ≤ primeWeightProduct (ticket H tab) (1+q.val) * fee q)
    {a D : ℕ} {T : Finset ℕ} (pos : D ≠ 0) (prime : ∀ q∈T, q.Prime ∧ 3<q ∧ q∉ban)
    (ledger : shifts T ∣ 2^a*D*supportProd T) (active : ∀ q∈T, allows q) :
    (∏ q∈T, abundance q) ≤ primeWeightProduct (ticket H tab) D * rootPrice (ticket H tab) ban * (∏ q∈S, fee q) := by
  let w := ticket H tab
  have one (n : ℕ) : 1 ≤ w n := by
    by_cases hn : n ≤ H
    · simpa [w,ticket,hn] using (cap ⟨n,by omega⟩).1
    · simpa [w,ticket,hn] using potential_ge_one n
  have ub (n : ℕ) : w n ≤ potential n := by
    by_cases hn : n ≤ H
    · simpa [w,ticket,hn] using (cap ⟨n,by omega⟩).2.1
    · simp [w,ticket,hn]
  have w2 : w 2=1 := le_antisymm (by simpa [potential] using ub 2) (one 2)
  let gain (q : ℕ) := abundance q / fee q
  have positive (q : ℕ) : 0 ≤ gain q := div_nonneg (by unfold abundance; positivity) (zero_le_one.trans (paid q))
  have smaller (q : ℕ) : gain q ≤ abundance q :=
    div_le_self (by unfold abundance; positivity) (paid q)
  have non (q : ℕ) (hq : q∈T) (hn : ¬∃ k : ℕ, 1+q=2^k) :
      gain q*w q ≤ primeWeightProduct w (1+q) := by
    obtain ⟨qp,q3,qban⟩ := prime q hq
    by_cases low : q ≤ H
    · change abundance q / fee q * w q ≤ _
      rw [div_mul_eq_mul_div,div_le_iff₀ (zero_lt_one.trans_le (paid q))]
      simpa [w,ticket,low] using small ⟨q,by omega⟩ qp q3 qban (active q hq) (fun e => hn ⟨_,e⟩)
    obtain ⟨r,rp,r2,div⟩ := odd_factor_of_shift hn
    have r3 : 2<r := lt_of_le_of_ne rp.two_le (Ne.symm r2)
    have pay := charge_le_at_floor (by omega : 2<q) r3
      (child_size qp (by omega) rp r2 div)
    have localPay : abundance q*w q ≤ w r := by
      by_cases rl : r≤H
      · have hge := (cap ⟨r,by omega⟩).2.2 r3
        have hqH := B_anti (a:=H+1) (b:=q) (by omega) (by omega)
        have left : abundance q*potential q ≤ min (potential r) (terminalFactor (H+1)) :=
          le_min pay ((charge_eq (by omega : 2<q)).le.trans hqH)
        simpa [w,ticket,low,rl] using left.trans hge
      · simpa [w,ticket,low,rl] using pay
    apply (mul_le_mul_of_nonneg_right (smaller q) (zero_le_one.trans (one q))).trans
    exact localPay.trans ((primeWeightProduct_prime w rp).symm.le.trans
      (primeWeightProduct_mono_dvd w one (by omega) div))
  have body := weighted_gain_majorant gain positive w one w2 pos
    (fun q hq => ⟨(prime q hq).1,by have := (prime q hq).2.1; omega⟩) ledger non
  let β := terminalPrice w ban
  have betaOne (p : ℕ) (hp : 0<p) : 1 ≤ β p := by
    dsimp [β,terminalPrice]
    split
    · rfl
    · apply one_le_mul_of_one_le_of_one_le _ (one p)
      unfold abundance
      exact (one_le_div (by exact_mod_cast hp)).mpr (by linarith)
  have tail := mersenne_bound β (terminalSet T)
    (fun q hq => (prime q (mem_terminalSet.mp hq).1).1)
    (fun q hq => by simpa only [Nat.add_comm] using (mem_terminalSet.mp hq).2)
    (fun q hq => by
      obtain ⟨_,q3,qban⟩ := prime q (mem_terminalSet.mp hq).1
      refine ⟨zero_lt_one.trans_le (betaOne _ (by omega)), ?_⟩
      change terminalPrice w ban q ≤ terminalFactor q
      rw [terminalPrice,if_neg qban,←charge_eq (by omega : 2<q)]
      exact mul_le_mul_of_nonneg_left (ub _) (by unfold abundance; positivity))
    ⟨betaOne 3 (by decide),betaOne 7 (by decide),betaOne 31 (by decide),betaOne 127 (by decide)⟩
  have term : (∏ q∈terminalSet T, gain q*w q) ≤ ∏ q∈terminalSet T, β q := by
    apply Finset.prod_le_prod (fun q _ => mul_nonneg (positive q) (zero_le_one.trans (one q)))
    intro q hq
    simpa [β,terminalPrice,(prime q (mem_terminalSet.mp hq).1).2.2] using
      mul_le_mul_of_nonneg_right (smaller q) (zero_le_one.trans (one q))
  have main := body.trans (mul_le_mul_of_nonneg_left (term.trans tail)
    (zero_le_one.trans (primeWeightProduct_ge_one w one _)))
  have fees : (∏ q∈T, fee q) ≤ ∏ q∈S, fee q := by
    have eq : (∏ q∈T∩S, fee q) = ∏ q∈T, fee q := Finset.prod_subset Finset.inter_subset_left
      (fun q hq hn => off q (fun hs => hn (Finset.mem_inter.mpr ⟨hq,hs⟩)))
    rw [←eq]
    exact Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right (fun q _ => zero_le_one.trans (paid q))
      (fun q _ _ => paid q)
  have mainpos : 0 ≤ primeWeightProduct w D * rootPrice w ban :=
    (Finset.prod_nonneg fun q _ => positive q).trans main
  have total := mul_le_mul main fees (Finset.prod_nonneg fun q _ => zero_le_one.trans (paid q)) mainpos
  rw [←Finset.prod_mul_distrib] at total
  have eq : (∏ q∈T, gain q * fee q) = ∏ q∈T, abundance q := by
    apply Finset.prod_congr rfl
    intro q hq
    exact div_mul_cancel₀ _ (ne_of_gt (zero_lt_one.trans_le (paid q)))
  rw [eq] at total
  exact total

end W99H4Price

namespace W99H4Price
/-- A checked interval covers a natural-valued predicate without iterating over Fin coercions. -/
def allFrom (test : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, k+1 => test lo && allFrom test (lo+1) k

theorem allFrom_sound (test : ℕ → Bool) : ∀ {lo k}, allFrom test lo k = true →
    ∀ n, lo ≤ n → n < lo+k → test n = true := by
  intro lo k
  induction k generalizing lo with
  | zero => intro h n h₁ h₂; omega
  | succ k ih =>
    simp only [allFrom,Bool.and_eq_true]
    rintro ⟨first,rest⟩ n h₁ h₂
    by_cases e : n=lo
    · simpa [e] using first
    · exact ih rest n (by omega) (by omega)

def trialFactors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71]
def primeScreen (p : ℕ) : Bool :=
  trialFactors.all fun r => decide (r=p ∨ ¬r ∣ p)

theorem screen_prime {p : ℕ} (hp : p.Prime) : primeScreen p = true := by
  apply List.all_eq_true.mpr
  intro r hr
  have r1 : r ≠ 1 := fun e => (by decide : 1 ∉ trialFactors) (e ▸ hr)
  apply decide_eq_true
  by_cases d : r ∣ p
  · exact Or.inl ((Nat.dvd_prime hp).mp d |>.resolve_left r1)
  · exact Or.inr d

end W99H4Price

namespace W99H4Price.Special
open scoped BigOperators
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def ban : Finset ℕ := Finset.Icc 0 43 ∪ {47,61,71,103,137,191,257,383,547}
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def tab (p : ℕ) : ℚ := (if p < 1481 then (if p < 887 then (if p < 557 then (if p < 353 then (if p < 179 then (if p < 37 then (if p < 13 then (if p = 3 then 1001200407/1000000000 else potential p) else (if p < 31 then (if p = 13 then 250605711/250000000 else potential p) else (if p = 31 then 500700817/500000000 else potential p))) else (if p < 73 then (if p < 43 then (if p = 37 then 1001448233/1000000000 else potential p) else (if p = 43 then 1000392157/1000000000 else potential p)) else (if p < 127 then (if p = 73 then 1000392157/1000000000 else potential p) else (if p = 127 then 1000392157/1000000000 else potential p)))) else (if p < 251 then (if p < 233 then (if p < 191 then (if p = 179 then 1000392157/1000000000 else potential p) else (if p = 191 then 1000392157/1000000000 else potential p)) else (if p < 241 then (if p = 233 then 1000536769/1000000000 else potential p) else (if p = 241 then 1000392157/1000000000 else potential p))) else (if p < 311 then (if p < 277 then (if p = 251 then 1000392157/1000000000 else potential p) else (if p = 277 then 1000392157/1000000000 else potential p)) else (if p < 337 then (if p = 311 then 1000392157/1000000000 else potential p) else (if p = 337 then 31308707/31250000 else potential p))))) else (if p < 461 then (if p < 421 then (if p < 401 then (if p = 353 then 1000392157/1000000000 else potential p) else (if p < 419 then (if p = 401 then 1000392157/1000000000 else potential p) else (if p = 419 then 1000392157/1000000000 else potential p))) else (if p < 449 then (if p < 443 then (if p = 421 then 1000392157/1000000000 else potential p) else (if p = 443 then 1000392157/1000000000 else potential p)) else (if p < 457 then (if p = 449 then 1000392157/1000000000 else potential p) else (if p = 457 then 1000392157/1000000000 else potential p)))) else (if p < 487 then (if p < 467 then (if p < 463 then (if p = 461 then 1000392157/1000000000 else potential p) else (if p = 463 then 1000392157/1000000000 else potential p)) else (if p < 479 then (if p = 467 then 1001071811/1000000000 else potential p) else (if p = 479 then 1000392157/1000000000 else potential p))) else (if p < 509 then (if p < 491 then (if p = 487 then 1000392157/1000000000 else potential p) else (if p = 491 then 1000392157/1000000000 else potential p)) else (if p < 523 then (if p = 509 then 1000392157/1000000000 else potential p) else (if p = 523 then 1000392157/1000000000 else potential p)))))) else (if p < 751 then (if p < 653 then (if p < 631 then (if p < 569 then (if p = 557 then 1000392157/1000000000 else potential p) else (if p < 599 then (if p = 569 then 1000392157/1000000000 else potential p) else (if p = 599 then 1000392157/1000000000 else potential p))) else (if p < 643 then (if p < 641 then (if p = 631 then 1000392157/1000000000 else potential p) else (if p = 641 then 1000392157/1000000000 else potential p)) else (if p < 647 then (if p = 643 then 1000392157/1000000000 else potential p) else (if p = 647 then 1000392157/1000000000 else potential p)))) else (if p < 719 then (if p < 673 then (if p < 659 then (if p = 653 then 1000392157/1000000000 else potential p) else (if p = 659 then 1000392157/1000000000 else potential p)) else (if p < 709 then (if p = 673 then 1000392157/1000000000 else potential p) else (if p = 709 then 1000392157/1000000000 else potential p))) else (if p < 739 then (if p < 733 then (if p = 719 then 1000392157/1000000000 else potential p) else (if p = 733 then 1000392157/1000000000 else potential p)) else (if p < 743 then (if p = 739 then 1000392157/1000000000 else potential p) else (if p = 743 then 1000673401/1000000000 else potential p))))) else (if p < 823 then (if p < 773 then (if p < 761 then (if p < 757 then (if p = 751 then 1000392157/1000000000 else potential p) else (if p = 757 then 1000392157/1000000000 else potential p)) else (if p < 769 then (if p = 761 then 1000392157/1000000000 else potential p) else (if p = 769 then 1000392157/1000000000 else potential p))) else (if p < 809 then (if p < 787 then (if p = 773 then 1000392157/1000000000 else potential p) else (if p = 787 then 1000392157/1000000000 else potential p)) else (if p < 821 then (if p = 809 then 1000392157/1000000000 else potential p) else (if p = 821 then 1000392157/1000000000 else potential p)))) else (if p < 859 then (if p < 853 then (if p < 839 then (if p = 823 then 1000392157/1000000000 else potential p) else (if p = 839 then 1000392157/1000000000 else potential p)) else (if p < 857 then (if p = 853 then 1000392157/1000000000 else potential p) else (if p = 857 then 1000392157/1000000000 else potential p))) else (if p < 881 then (if p < 863 then (if p = 859 then 1000392157/1000000000 else potential p) else (if p = 863 then 1000392157/1000000000 else potential p)) else (if p < 883 then (if p = 881 then 1000392157/1000000000 else potential p) else (if p = 883 then 1000392157/1000000000 else potential p))))))) else (if p < 1201 then (if p < 1049 then (if p < 971 then (if p < 929 then (if p < 907 then (if p = 887 then 62535251/62500000 else potential p) else (if p < 919 then (if p = 907 then 1000392157/1000000000 else potential p) else (if p = 919 then 1000392157/1000000000 else potential p))) else (if p < 947 then (if p < 941 then (if p = 929 then 1000392157/1000000000 else potential p) else (if p = 941 then 1000392157/1000000000 else potential p)) else (if p < 953 then (if p = 947 then 1000392157/1000000000 else potential p) else (if p = 953 then 1000392157/1000000000 else potential p)))) else (if p < 1021 then (if p < 1013 then (if p < 991 then (if p = 971 then 1000392157/1000000000 else potential p) else (if p = 991 then 1000392157/1000000000 else potential p)) else (if p < 1019 then (if p = 1013 then 1000493827/1000000000 else potential p) else (if p = 1019 then 1000392157/1000000000 else potential p))) else (if p < 1033 then (if p < 1031 then (if p = 1021 then 1000392157/1000000000 else potential p) else (if p = 1031 then 1000392157/1000000000 else potential p)) else (if p < 1039 then (if p = 1033 then 1000392157/1000000000 else potential p) else (if p = 1039 then 1000392157/1000000000 else potential p))))) else (if p < 1109 then (if p < 1087 then (if p < 1051 then (if p = 1049 then 1000392157/1000000000 else potential p) else (if p < 1063 then (if p = 1051 then 1000392157/1000000000 else potential p) else (if p = 1063 then 1000392157/1000000000 else potential p))) else (if p < 1097 then (if p < 1093 then (if p = 1087 then 1000392157/1000000000 else potential p) else (if p = 1093 then 1000392157/1000000000 else potential p)) else (if p < 1103 then (if p = 1097 then 1000392157/1000000000 else potential p) else (if p = 1103 then 1000392157/1000000000 else potential p)))) else (if p < 1151 then (if p < 1123 then (if p < 1117 then (if p = 1109 then 1000392157/1000000000 else potential p) else (if p = 1117 then 1000392157/1000000000 else potential p)) else (if p < 1129 then (if p = 1123 then 1000392157/1000000000 else potential p) else (if p = 1129 then 1000392157/1000000000 else potential p))) else (if p < 1187 then (if p < 1153 then (if p = 1151 then 500217297/500000000 else potential p) else (if p = 1153 then 1000392157/1000000000 else potential p)) else (if p < 1193 then (if p = 1187 then 1000392157/1000000000 else potential p) else (if p = 1193 then 1000392157/1000000000 else potential p)))))) else (if p < 1319 then (if p < 1259 then (if p < 1223 then (if p < 1213 then (if p = 1201 then 1000392157/1000000000 else potential p) else (if p < 1217 then (if p = 1213 then 1000392157/1000000000 else potential p) else (if p = 1217 then 1000392157/1000000000 else potential p))) else (if p < 1231 then (if p < 1229 then (if p = 1223 then 1000392157/1000000000 else potential p) else (if p = 1229 then 1000392157/1000000000 else potential p)) else (if p < 1249 then (if p = 1231 then 1000392157/1000000000 else potential p) else (if p = 1249 then 1000392157/1000000000 else potential p)))) else (if p < 1291 then (if p < 1283 then (if p < 1277 then (if p = 1259 then 1000392157/1000000000 else potential p) else (if p = 1277 then 1000392157/1000000000 else potential p)) else (if p < 1289 then (if p = 1283 then 1000392157/1000000000 else potential p) else (if p = 1289 then 1000392157/1000000000 else potential p))) else (if p < 1303 then (if p < 1301 then (if p = 1291 then 1000392157/1000000000 else potential p) else (if p = 1301 then 1000392157/1000000000 else potential p)) else (if p < 1307 then (if p = 1303 then 1000392157/1000000000 else potential p) else (if p = 1307 then 1000392157/1000000000 else potential p))))) else (if p < 1423 then (if p < 1367 then (if p < 1327 then (if p < 1321 then (if p = 1319 then 1000392157/1000000000 else potential p) else (if p = 1321 then 1000392157/1000000000 else potential p)) else (if p < 1361 then (if p = 1327 then 1000392157/1000000000 else potential p) else (if p = 1361 then 1000392157/1000000000 else potential p))) else (if p < 1381 then (if p < 1373 then (if p = 1367 then 1000392157/1000000000 else potential p) else (if p = 1373 then 1000392157/1000000000 else potential p)) else (if p < 1409 then (if p = 1381 then 1000392157/1000000000 else potential p) else (if p = 1409 then 1000392157/1000000000 else potential p)))) else (if p < 1447 then (if p < 1433 then (if p < 1427 then (if p = 1423 then 1000392157/1000000000 else potential p) else (if p = 1427 then 1000392157/1000000000 else potential p)) else (if p < 1439 then (if p = 1433 then 1000392157/1000000000 else potential p) else (if p = 1439 then 1000392157/1000000000 else potential p))) else (if p < 1453 then (if p < 1451 then (if p = 1447 then 1000392157/1000000000 else potential p) else (if p = 1451 then 1000392157/1000000000 else potential p)) else (if p < 1471 then (if p = 1453 then 1000392157/1000000000 else potential p) else (if p = 1471 then 1000392157/1000000000 else potential p)))))))) else (if p < 1993 then (if p < 1721 then (if p < 1583 then (if p < 1523 then (if p < 1489 then (if p < 1483 then (if p = 1481 then 1000392157/1000000000 else potential p) else (if p < 1487 then (if p = 1483 then 1000392157/1000000000 else potential p) else (if p = 1487 then 1000392157/1000000000 else potential p))) else (if p < 1499 then (if p < 1493 then (if p = 1489 then 1000392157/1000000000 else potential p) else (if p = 1493 then 1000392157/1000000000 else potential p)) else (if p < 1511 then (if p = 1499 then 1000392157/1000000000 else potential p) else (if p = 1511 then 1000392157/1000000000 else potential p)))) else (if p < 1559 then (if p < 1549 then (if p < 1543 then (if p = 1523 then 1000392157/1000000000 else potential p) else (if p = 1543 then 1000392157/1000000000 else potential p)) else (if p < 1553 then (if p = 1549 then 1000392157/1000000000 else potential p) else (if p = 1553 then 1000392157/1000000000 else potential p))) else (if p < 1571 then (if p < 1567 then (if p = 1559 then 1000392157/1000000000 else potential p) else (if p = 1567 then 1000392157/1000000000 else potential p)) else (if p < 1579 then (if p = 1571 then 1000392157/1000000000 else potential p) else (if p = 1579 then 1000392157/1000000000 else potential p))))) else (if p < 1637 then (if p < 1607 then (if p < 1597 then (if p = 1583 then 1000392157/1000000000 else potential p) else (if p < 1601 then (if p = 1597 then 1000392157/1000000000 else potential p) else (if p = 1601 then 1000392157/1000000000 else potential p))) else (if p < 1619 then (if p < 1613 then (if p = 1607 then 1000392157/1000000000 else potential p) else (if p = 1613 then 1000392157/1000000000 else potential p)) else (if p < 1621 then (if p = 1619 then 1000392157/1000000000 else potential p) else (if p = 1621 then 1000392157/1000000000 else potential p)))) else (if p < 1693 then (if p < 1667 then (if p < 1663 then (if p = 1637 then 1000392157/1000000000 else potential p) else (if p = 1663 then 1000392157/1000000000 else potential p)) else (if p < 1669 then (if p = 1667 then 1000392157/1000000000 else potential p) else (if p = 1669 then 1000392157/1000000000 else potential p))) else (if p < 1699 then (if p < 1697 then (if p = 1693 then 1000392157/1000000000 else potential p) else (if p = 1697 then 1000392157/1000000000 else potential p)) else (if p < 1709 then (if p = 1699 then 1000392157/1000000000 else potential p) else (if p = 1709 then 1000392157/1000000000 else potential p)))))) else (if p < 1861 then (if p < 1783 then (if p < 1741 then (if p < 1723 then (if p = 1721 then 1000392157/1000000000 else potential p) else (if p < 1733 then (if p = 1723 then 1000392157/1000000000 else potential p) else (if p = 1733 then 1000392157/1000000000 else potential p))) else (if p < 1753 then (if p < 1747 then (if p = 1741 then 1000392157/1000000000 else potential p) else (if p = 1747 then 1000392157/1000000000 else potential p)) else (if p < 1777 then (if p = 1753 then 1000392157/1000000000 else potential p) else (if p = 1777 then 1000392157/1000000000 else potential p)))) else (if p < 1811 then (if p < 1789 then (if p < 1787 then (if p = 1783 then 1000392157/1000000000 else potential p) else (if p = 1787 then 1000392157/1000000000 else potential p)) else (if p < 1801 then (if p = 1789 then 1000392157/1000000000 else potential p) else (if p = 1801 then 1000392157/1000000000 else potential p))) else (if p < 1831 then (if p < 1823 then (if p = 1811 then 1000392157/1000000000 else potential p) else (if p = 1823 then 1000392157/1000000000 else potential p)) else (if p < 1847 then (if p = 1831 then 1000392157/1000000000 else potential p) else (if p = 1847 then 1000392157/1000000000 else potential p))))) else (if p < 1913 then (if p < 1879 then (if p < 1873 then (if p < 1871 then (if p = 1861 then 1000392157/1000000000 else potential p) else (if p = 1871 then 1000392157/1000000000 else potential p)) else (if p < 1877 then (if p = 1873 then 1000392157/1000000000 else potential p) else (if p = 1877 then 1000392157/1000000000 else potential p))) else (if p < 1901 then (if p < 1889 then (if p = 1879 then 1000392157/1000000000 else potential p) else (if p = 1889 then 1000392157/1000000000 else potential p)) else (if p < 1907 then (if p = 1901 then 1000392157/1000000000 else potential p) else (if p = 1907 then 1000392157/1000000000 else potential p)))) else (if p < 1951 then (if p < 1933 then (if p < 1931 then (if p = 1913 then 1000392157/1000000000 else potential p) else (if p = 1931 then 1000392157/1000000000 else potential p)) else (if p < 1949 then (if p = 1933 then 1000392157/1000000000 else potential p) else (if p = 1949 then 1000392157/1000000000 else potential p))) else (if p < 1979 then (if p < 1973 then (if p = 1951 then 1000392157/1000000000 else potential p) else (if p = 1973 then 1000392157/1000000000 else potential p)) else (if p < 1987 then (if p = 1979 then 1000392157/1000000000 else potential p) else (if p = 1987 then 1000392157/1000000000 else potential p))))))) else (if p < 2287 then (if p < 2113 then (if p < 2053 then (if p < 2003 then (if p < 1997 then (if p = 1993 then 1000392157/1000000000 else potential p) else (if p < 1999 then (if p = 1997 then 1000392157/1000000000 else potential p) else (if p = 1999 then 1000392157/1000000000 else potential p))) else (if p < 2027 then (if p < 2017 then (if p = 2003 then 1000392157/1000000000 else potential p) else (if p = 2017 then 1000392157/1000000000 else potential p)) else (if p < 2039 then (if p = 2027 then 1000392157/1000000000 else potential p) else (if p = 2039 then 1000392157/1000000000 else potential p)))) else (if p < 2083 then (if p < 2069 then (if p < 2063 then (if p = 2053 then 1000392157/1000000000 else potential p) else (if p = 2063 then 1000392157/1000000000 else potential p)) else (if p < 2081 then (if p = 2069 then 1000392157/1000000000 else potential p) else (if p = 2081 then 1000392157/1000000000 else potential p))) else (if p < 2099 then (if p < 2087 then (if p = 2083 then 1000392157/1000000000 else potential p) else (if p = 2087 then 1000392157/1000000000 else potential p)) else (if p < 2111 then (if p = 2099 then 1000392157/1000000000 else potential p) else (if p = 2111 then 1000392157/1000000000 else potential p))))) else (if p < 2213 then (if p < 2153 then (if p < 2141 then (if p < 2129 then (if p = 2113 then 1000392157/1000000000 else potential p) else (if p = 2129 then 1000392157/1000000000 else potential p)) else (if p < 2143 then (if p = 2141 then 1000392157/1000000000 else potential p) else (if p = 2143 then 1000392157/1000000000 else potential p))) else (if p < 2203 then (if p < 2161 then (if p = 2153 then 1000392157/1000000000 else potential p) else (if p = 2161 then 1000392157/1000000000 else potential p)) else (if p < 2207 then (if p = 2203 then 1000392157/1000000000 else potential p) else (if p = 2207 then 1000392157/1000000000 else potential p)))) else (if p < 2251 then (if p < 2239 then (if p < 2237 then (if p = 2213 then 1000392157/1000000000 else potential p) else (if p = 2237 then 1000392157/1000000000 else potential p)) else (if p < 2243 then (if p = 2239 then 1000392157/1000000000 else potential p) else (if p = 2243 then 1000392157/1000000000 else potential p))) else (if p < 2269 then (if p < 2267 then (if p = 2251 then 1000392157/1000000000 else potential p) else (if p = 2267 then 1000392157/1000000000 else potential p)) else (if p < 2273 then (if p = 2269 then 1000392157/1000000000 else potential p) else (if p = 2273 then 1000392157/1000000000 else potential p)))))) else (if p < 2393 then (if p < 2347 then (if p < 2309 then (if p < 2293 then (if p = 2287 then 1000392157/1000000000 else potential p) else (if p < 2297 then (if p = 2293 then 1000392157/1000000000 else potential p) else (if p = 2297 then 1000392157/1000000000 else potential p))) else (if p < 2339 then (if p < 2333 then (if p = 2309 then 1000392157/1000000000 else potential p) else (if p = 2333 then 1000392157/1000000000 else potential p)) else (if p < 2341 then (if p = 2339 then 1000392157/1000000000 else potential p) else (if p = 2341 then 1000392157/1000000000 else potential p)))) else (if p < 2377 then (if p < 2357 then (if p < 2351 then (if p = 2347 then 1000392157/1000000000 else potential p) else (if p = 2351 then 1000392157/1000000000 else potential p)) else (if p < 2371 then (if p = 2357 then 1000392157/1000000000 else potential p) else (if p = 2371 then 1000392157/1000000000 else potential p))) else (if p < 2383 then (if p < 2381 then (if p = 2377 then 1000392157/1000000000 else potential p) else (if p = 2381 then 1000392157/1000000000 else potential p)) else (if p < 2389 then (if p = 2383 then 1000392157/1000000000 else potential p) else (if p = 2389 then 1000392157/1000000000 else potential p))))) else (if p < 2459 then (if p < 2423 then (if p < 2411 then (if p < 2399 then (if p = 2393 then 1000392157/1000000000 else potential p) else (if p = 2399 then 1000392157/1000000000 else potential p)) else (if p < 2417 then (if p = 2411 then 1000392157/1000000000 else potential p) else (if p = 2417 then 1000392157/1000000000 else potential p))) else (if p < 2441 then (if p < 2437 then (if p = 2423 then 1000392157/1000000000 else potential p) else (if p = 2437 then 1000392157/1000000000 else potential p)) else (if p < 2447 then (if p = 2441 then 1000392157/1000000000 else potential p) else (if p = 2447 then 1000392157/1000000000 else potential p)))) else (if p < 2521 then (if p < 2477 then (if p < 2473 then (if p = 2459 then 1000392157/1000000000 else potential p) else (if p = 2473 then 1000392157/1000000000 else potential p)) else (if p < 2503 then (if p = 2477 then 1000392157/1000000000 else potential p) else (if p = 2503 then 1000392157/1000000000 else potential p))) else (if p < 2543 then (if p < 2531 then (if p = 2521 then 1000392157/1000000000 else potential p) else (if p = 2531 then 1000392157/1000000000 else potential p)) else (if p < 2549 then (if p = 2543 then 1000392157/1000000000 else potential p) else (if p = 2549 then 1000392157/1000000000 else potential p)))))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def rawFee (p : ℕ) : ℚ := (if p < 991 then (if p < 443 then (if p = 73 then 74029019618/73105721009 else 1) else (if p < 761 then (if p = 443 then 148058039236000000000/148058039220593552711 else 1) else (if p = 761 then 254000000000/253971169909 else 1))) else (if p < 1867 then (if p = 991 then 496194509872/496194509647 else 1) else (if p < 4051 then (if p = 1867 then 934000000000/933999999663 else 1) else (if p = 4051 then 81040000000/81039999987 else 1))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def charges : Finset ℕ := {73,443,761,991,1867,4051}
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def fee (p : ℕ) : ℚ := if p∈charges then max 1 (rawFee p) else 1
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def capTest (p : ℕ) : Bool := decide ((1 ≤ tab p ∧ tab p ≤ potential p ∧ (2 < p → min (potential p) (terminalFactor 5101) ≤ tab p)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem cap : ∀ n : Fin 5101, (1 ≤ tab n.val ∧ tab n.val ≤ potential n.val ∧ (2 < n.val → min (potential n.val) (terminalFactor 5101) ≤ tab n.val)) := by
  have h : allFrom capTest 0 5101 = true := by decide +kernel
  intro n
  have v := allFrom_sound _ h n.val (Nat.zero_le _) n.isLt
  exact of_decide_eq_true v
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def smallTest (p : ℕ) : Bool := decide ((primeScreen p = true → 3 < p → p ∉ ban → ¬27 ∣ 1+p → 1+p ≠ 2^(1+p).log2 → abundance p * tab p ≤ primeWeightProduct (ticket 5100 tab) (1+p) * fee p))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem small : ∀ n : Fin 5101, (n.val.Prime → 3 < n.val → n.val ∉ ban → ¬27 ∣ 1+n.val → 1+n.val ≠ 2^(1+n.val).log2 → abundance n.val * tab n.val ≤ primeWeightProduct (ticket 5100 tab) (1+n.val) * fee n.val) := by
  have h : allFrom smallTest 0 5101 = true := by decide +kernel
  intro n
  have v := allFrom_sound _ h n.val (Nat.zero_le _) n.isLt
  intro hp
  exact (of_decide_eq_true v) (screen_prime hp)


private theorem no27_here {P : Finset ℕ} (pr : ∀ q∈P,q.Prime ∧ 3<q) {a : ℕ}
    (ledger : shifts P ∣ 2^a*5770557*supportProd P) : ¬27 ∣ shifts P := by
  intro hd
  have cp (q : ℕ) (hq : q∈P) : Nat.Coprime 3 q := Nat.prime_three.coprime_iff_not_dvd.mpr (by
    intro dv
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr q hq).1).mp dv
    have := (pr q hq).2
    omega)
  have prodCop : Nat.Coprime 27 (supportProd P) := (Nat.Coprime.prod_right cp).pow_left 3
  have twoCop : Nat.Coprime 27 (2^a) := (by decide : Nat.Coprime 27 2).pow_right a
  exact (by decide : ¬27 ∣ 5770557) (twoCop.dvd_of_dvd_mul_left
    (prodCop.dvd_of_dvd_mul_right (hd.trans ledger)))

theorem forced {Q : Finset ℕ}
    (pr : ∀q∈Q,q.Prime ∧ 43<q ∧ q≠47 ∧ q≠61 ∧ q≠103 ∧ q≠137 ∧ q≠547)
    (ledger : ∃a : ℕ,(∏q∈Q,(q+1))∣2^a*5770557*(∏q∈Q,q))
    (near : 2^256*(3*5770557)*(∏q∈Q,q) ≤ (2^256+1)*(2^24)*(∏q∈Q,(q+1))) :
    71∈Q ∨ 191∈Q ∨ 257∈Q ∨ 383∈Q := by
  classical
  by_contra! absent
  obtain ⟨ha,hb,hc,hd⟩ := absent
  obtain ⟨a,ld⟩ := ledger
  have hdv : shifts Q ∣ 2^a*5770557*supportProd Q := by
    simpa only [shifts,supportProd,Nat.add_comm] using ld
  have qual (q : ℕ) (hq : q∈Q) : q.Prime ∧ 3<q ∧ q∉ban := by
    obtain ⟨qp,fl,h47,h61,h103,h137,h547⟩ := pr q hq
    refine ⟨qp,by omega,?_⟩
    have excludes (p : ℕ) (miss : p ∉ Q) : q ≠ p := by
      rintro rfl
      exact miss hq
    simp only [ban,Finset.mem_union,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨fun z => (not_le_of_gt fl) z.2, h47, h61, excludes 71 ha, h103, h137,
      excludes 191 hb, excludes 257 hc, excludes 383 hd, h547⟩
  have prim (q : ℕ) (hq : q∈Q) := (pr q hq).1
  have pos (q : ℕ) (hq : q∈Q) := (prim q hq).pos
  have not27 := no27_here (fun q h => ⟨prim q h,(qual q h).2.1⟩) hdv
  have active (q : ℕ) (hq : q∈Q) : ¬27 ∣ 1+q :=
    fun dv => not27 (dv.trans (Finset.dvd_prod_of_mem (fun r=>1+r) hq))
  have upper := finite_fees (H:=5100) (by decide) tab ban (fun q => ¬27 ∣ 1+q)
    charges fee (fun q => by simp only [fee]; split <;> simp) (fun q h => by simp [fee,h])
    cap small (by decide : 5770557 ≠ 0) qual hdv active
  have nlow : 2^256*(3*5770557)*(supportProd Q) ≤ (2^256+1)*2^24*shifts Q := by
    simpa only [supportProd,shifts,Nat.add_comm] using near
  have qlow : (2:ℚ)^256*(3*5770557)*(supportProd Q:ℚ) ≤ ((2:ℚ)^256+1)*2^24*(shifts Q:ℚ) := by exact_mod_cast nlow
  rw [←abundance_times_support pos] at qlow
  have nz : (0:ℚ)<supportProd Q := by exact_mod_cast (Finset.prod_pos pos : 0<supportProd Q)
  have lo : ((2:ℚ)^256*(3*5770557))/(((2:ℚ)^256+1)*2^24) ≤ ∏q∈Q,abundance q := by
    apply (div_le_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_right _ nz
    simpa only [mul_assoc, mul_left_comm, mul_comm] using qlow
  have expand (w : ℕ → ℚ) : primeWeightProduct w 5770557 = w 3*w 3*w 13*w 31*w 37*w 43 := by
    rw [show (5770557:ℕ)=3*3*13*31*37*43 by decide]
    repeat' rw [primeWeightProduct_mul w (by decide) (by decide)]
    rw [primeWeightProduct_prime w (by decide : Nat.Prime 3),primeWeightProduct_prime w (by decide : Nat.Prime 13),
        primeWeightProduct_prime w (by decide : Nat.Prime 31),primeWeightProduct_prime w (by decide : Nat.Prime 37),
        primeWeightProduct_prime w (by decide : Nat.Prime 43)]
  have sep : primeWeightProduct (ticket 5100 tab) 5770557 * rootPrice (ticket 5100 tab) ban *
      (∏ q∈charges,fee q) < ((2:ℚ)^256*(3*5770557))/(((2:ℚ)^256+1)*2^24) := by
    rw [expand]
    decide +kernel
  exact (not_lt_of_ge lo) (upper.trans_lt sep)
end W99H4Price.Special

namespace BudgetWalk
open Finset
open scoped BigOperators

def fixed : Finset ℕ := {5,7,11,13,17,19,23,31,37,43,47,61,103,137,547}

theorem factorProduct (S : Finset ℕ) (pr : ∀ x ∈ S, x.Prime) (r : ℕ) :
    (∏ x ∈ S, x).factorization r = if r ∈ S then 1 else 0 := by
  classical
  rw [Nat.factorization_prod (fun x hx => (pr x hx).ne_zero), Finsupp.finsetSum_apply]
  have eq : ∀ x ∈ S, x.factorization r = if r = x then 1 else 0 := by
    intro x hx
    rw [(pr x hx).factorization, Finsupp.single_apply]
    simp [eq_comm]
  rw [Finset.sum_congr rfl eq]
  simp

theorem factorBudget {R F : Finset ℕ} (prime : ∀ q ∈ R ∪ F, q.Prime)
    (separate : Disjoint R F) {a : ℕ}
    (ledger : (∏ q ∈ R,(q+1)) ∣ 2^a * (∏ q ∈ F,q) * ∏ q ∈ R,q)
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) :
    ∑ q ∈ R, (q+1).factorization r ≤ if r ∈ R ∪ F then 1 else 0 := by
  have target : (∏ q ∈ R,(q+1)) ∣ 2^a * ∏ q ∈ R ∪ F,q := by
    rw [Finset.prod_union separate]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using ledger
  have npos := Finset.prod_ne_zero_iff.mpr (fun q hq => (prime q hq).ne_zero)
  have zero : (2^a).factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)))
  have sp : (∏ q ∈ R, (q+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q)
  have tp : 2^a * (∏ q ∈ R ∪ F,q) ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ (by decide)) npos
  have val := (Nat.factorization_le_iff_dvd sp tp).mpr target r
  simpa only [Nat.factorization_prod (fun q _ => Nat.succ_ne_zero q), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by positivity : 2^a ≠ 0) npos, Finsupp.add_apply, zero, zero_add,
    factorProduct (R ∪ F) prime r] using val

def weight (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (path_bound tail_bound exists_child two_mul_le B_step B_anti B_nonneg one_add_le_B
   two_pow_of_no_odd_prime)

/-- Each nonbinary path has a different unused prime at its lower end. The
remaining roots are Mersenne numbers and are separated by at least a factor of two. -/
theorem tailEstimate {R F : Finset ℕ} {N : ℕ} (hN : 5 ≤ N)
    (large : ∀ q ∈ R, N ≤ q) (prime : ∀ q ∈ R ∪ F, q.Prime)
    (budget : ∀ r : ℕ, r.Prime → r ≠ 2 →
      ∑ q ∈ R, (q+1).factorization r ≤ if r ∈ R ∪ F then 1 else 0) :
    ∏ q ∈ R, (1 + 1/(q:ℚ)) ≤ weight N ^ F.card * (((N:ℚ)+1)/((N:ℚ)-3)) := by
  classical
  obtain ⟨g,hg⟩ := exists_child ∅
  have pr (p : ℕ) (hp : p ∈ R) := prime p (Finset.mem_union_left _ hp)
  have demand {q r : ℕ} (hd : r ∣ q+1) (hr : r.Prime) : 1 ≤ (q+1).factorization r :=
    hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
  have info (p : ℕ) (hp : p ∈ R) (hne : g p ≠ 1) :
      (g p).Prime ∧ g p ≠ 2 ∧ g p ∈ R ∪ F ∧ 2 * g p ≤ p+1 := by
    obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 hne
    have d := demand (hg p).1 hr
    have le := Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization (g p)) (fun q _ => Nat.zero_le _) hp
    have b := budget (g p) hr h2
    have mem : g p ∈ R ∪ F := by by_contra h; rw [if_neg h] at b; omega
    exact ⟨hr,h2,mem,two_mul_le hr h2 (pr p hp) (by have := large p hp; omega) (hg p).1⟩
  have unique {p q : ℕ} (hp : p ∈ R) (hq : q ∈ R) (hne : g p ≠ 1) (eq : g p = g q) : p = q := by
    by_contra ne
    obtain ⟨hr,h2,hm,_⟩ := info p hp hne
    have dp := demand (hg p).1 hr
    have dq := demand (show g p ∣ q+1 by rw [eq]; exact (hg q).1) hr
    have pair : ({p,q} : Finset ℕ) ⊆ R := Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
    have le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ => (z+1).factorization (g p)) pair (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair ne] at le
    have b := budget (g p) hr h2
    rw [if_pos hm] at b
    omega
  have internal {p : ℕ} (h : g p ∈ R) : g p ≠ 1 := fun eq => (pr _ h).ne_one eq
  have paths := path_bound g weight R.card R rfl (fun q hq => (pr q hq).pos)
    (fun p hp h => by have k := (info p hp (internal h)).2.2.2; have := (pr _ h).two_le; omega)
    (fun p hp q hq h eq => unique hp hq (internal h) eq)
    (fun p hp => one_add_le_B (pr p hp).two_le)
    (fun p hp h => B_step (pr _ h).two_le (info p hp (internal h)).2.2.2)
  let B := R.filter (fun p => g p ∉ R)
  let V := B.filter (fun p => g p ≠ 1)
  let M := B.filter (fun p => ¬ g p ≠ 1)
  have inR {p : ℕ} (h : p ∈ B) : p ∈ R := (Finset.mem_filter.mp h).1
  have cardV : V.card ≤ F.card := Finset.card_le_card_of_injOn g (by
    intro p hp
    obtain ⟨hb,hne⟩ := Finset.mem_filter.mp hp
    exact (Finset.mem_union.mp (info p (inR hb) hne).2.2.1).resolve_left (Finset.mem_filter.mp hb).2)
    (by
      intro p hp q hq eq
      exact unique (inR (Finset.mem_filter.mp hp).1) (inR (Finset.mem_filter.mp hq).1)
        (Finset.mem_filter.mp hp).2 eq)
  have hV : ∏ p ∈ V, weight p ≤ weight N ^ V.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p hp; exact B_nonneg (pr _ (inR (Finset.mem_filter.mp hp).1)).pos
    · intro p hp; exact B_anti (by omega) (large p (inR (Finset.mem_filter.mp hp).1))
  have form (q : ℕ) (hq : q ∈ M) : ∃ k, q+1=2^k := by
    apply two_pow_of_no_odd_prime
    intro c hc h2 hd
    exact Finset.notMem_empty c ((hg q).2.1 (not_not.mp (Finset.mem_filter.mp hq).2) c hc h2 hd)
  have hM : ∏ p ∈ M, weight p ≤ ((N:ℚ)+1)/((N:ℚ)-3) := by
    apply tail_bound _ _ N rfl (by omega) (fun q h => large q (inR (Finset.mem_filter.mp h).1))
    intro p hp q hq lt
    obtain ⟨i,hi⟩ := form p hp
    obtain ⟨j,hj⟩ := form q hq
    have hij : i < j := by by_contra! h; have := Nat.pow_le_pow_right (by decide : 0 < 2) h; omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hij)
    rw [pow_succ] at this
    omega
  have one : 1 ≤ weight N := by
    have nn : (5:ℚ) ≤ N := by exact_mod_cast hN
    unfold weight
    rw [le_div_iff₀ (by linarith)]
    linarith
  have nonneg : 0 ≤ ∏ p ∈ M, weight p := Finset.prod_nonneg (fun p hp => B_nonneg (pr _ (inR (Finset.mem_filter.mp hp).1)).pos)
  calc
    _ ≤ ∏ p ∈ B, weight p := paths
    _ = (∏ p ∈ V, weight p) * ∏ p ∈ M, weight p := (Finset.prod_filter_mul_prod_filter_not B (fun p => g p ≠ 1) weight).symm
    _ ≤ _ := mul_le_mul (hV.trans (pow_le_pow_right₀ one cardV)) hM nonneg (pow_nonneg (zero_le_one.trans one) _)

/-- A partition records its selected product and the reserves that were left unused. -/
def splits : List ℕ → List (ℕ × List ℕ)
  | [] => [(1, [])]
  | c :: cs => (splits cs).map (fun u => (u.1, c :: u.2)) ++
               (splits cs).map (fun u => (c*u.1, u.2))

theorem split_of_dvd : ∀ (O : List ℕ), (∀ c ∈ O, c.Prime) →
    ∀ w : ℕ, w ∣ O.prod → ∃ F, (w,F) ∈ splits O
  | [], _, w, hw => by
    have h : w = 1 := Nat.dvd_one.mp hw
    exact ⟨[], by simp [splits,h]⟩
  | c :: cs, prime, w, hw => by
    have pc := prime c List.mem_cons_self
    have rest : ∀ x ∈ cs, x.Prime := fun x hx => prime x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hw
    by_cases hc : c ∣ w
    · obtain ⟨d,rfl⟩ := hc
      obtain ⟨F,hF⟩ := split_of_dvd cs rest d (Nat.dvd_of_mul_dvd_mul_left pc.pos hw)
      exact ⟨F, List.mem_append_right _ (List.mem_map.mpr ⟨(d,F),hF,rfl⟩)⟩
    · have cop : w.Coprime c := (pc.coprime_iff_not_dvd.mpr hc).symm
      obtain ⟨F,hF⟩ := split_of_dvd cs rest w (cop.dvd_of_dvd_mul_left hw)
      exact ⟨c::F, List.mem_append_left _ (List.mem_map.mpr ⟨(w,F),hF,rfl⟩)⟩

theorem split_resources : ∀ {O : List ℕ} {d : ℕ} {F : List ℕ},
    (d,F) ∈ splits O → F.Sublist O ∧ O.prod = d*F.prod
  | [], _, _, h => by
    simp only [splits,List.mem_singleton,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    simp
  | c::cs, _, _, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨v,W⟩,hw,hp⟩ := List.mem_map.mp h
      cases hp
      obtain ⟨hs,he⟩ := split_resources hw
      exact ⟨hs.cons_cons _, by simp only [List.prod_cons,he]; ring⟩
    · obtain ⟨⟨v,W⟩,hw,hp⟩ := List.mem_map.mp h
      cases hp
      obtain ⟨hs,he⟩ := split_resources hw
      exact ⟨hs.cons _, by simp only [List.prod_cons,he]; ring⟩

structure Feasible (R : Finset ℕ) (O : List ℕ) (N A B : ℕ) : Prop where
  primes : ∀ q ∈ R, q.Prime ∧ 3 < q
  reserves : ∀ q ∈ O, q.Prime
  distinct : O.Nodup
  free : ∀ q ∈ O, q ∉ R
  absent : ∀ q ∈ fixed, q ∉ R
  floor : ∀ q ∈ R, N ≤ q
  ledger : ∃ a : ℕ, (∏ q ∈ R, (q+1)) ∣ 2^a * O.prod * ∏ q ∈ R,q
  below : B * (∏ q ∈ R,(q+1)) < A * ∏ q ∈ R,q
  near : 2^256 * A * (∏ q ∈ R,q) ≤ (2^256+1) * B * ∏ q ∈ R,(q+1)

theorem least_shape {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ}
    (s : Feasible R O N A B) (hp : p ∈ R) (least : ∀ q ∈ R, p ≤ q) :
    ∃ i d F, 1 ≤ i ∧ (d,F) ∈ splits O ∧ p+1 = 2^i*d := by
  obtain ⟨i,d,hd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=p+1) (Nat.succ_ne_zero _) 2 (by decide)
  have pr := (s.primes p hp).1
  have pgt := (s.primes p hp).2
  have evenSucc : 2 ∣ p+1 := by rcases pr.eq_two_or_odd with h|h <;> omega
  have ipos : 1 ≤ i := by
    by_contra! hz
    have : i=0 := by omega
    rw [this,pow_zero,one_mul] at eq
    exact hd (eq ▸ evenSucc)
  have cop : d.Coprime (∏ q ∈ R,q) := Nat.coprime_prod_right_iff.mpr (fun q hq => by
    refine ((s.primes q hq).1.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have hdvd : q ∣ p+1 := eq ▸ h.trans (dvd_mul_left _ _)
    have bound := two_mul_le (s.primes q hq).1 (by have := (s.primes q hq).2; omega)
      pr (by omega) hdvd
    have := least q hq
    omega)
  obtain ⟨a,ledger⟩ := s.ledger
  have dd : d ∣ 2^a*O.prod*(∏ q ∈ R,q) :=
    (show d ∣ p+1 by rw [eq]; exact dvd_mul_left _ _).trans
      ((Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hp).trans ledger)
  have copTwo : d.Coprime (2^a) := (Nat.prime_two.coprime_iff_not_dvd.mpr hd).symm.pow_right a
  obtain ⟨F,hF⟩ := split_of_dvd O s.reserves d (copTwo.dvd_of_dvd_mul_left (cop.dvd_of_dvd_mul_right dd))
  exact ⟨i,d,F,ipos,hF,eq⟩

theorem next_state {R : Finset ℕ} {O F : List ℕ} {N A B p i d : ℕ}
    (s : Feasible R O N A B) (hp : p ∈ R) (least : ∀ q ∈ R, p ≤ q)
    (hf : (d,F) ∈ splits O) (eq : p+1=2^i*d) :
    Feasible (R.erase p) (p::F) (p+1) (A*p) (B*(p+1)) := by
  obtain ⟨sub,prodF⟩ := split_resources hf
  have hsucc := Finset.mul_prod_erase R (fun q : ℕ => q+1) hp
  have hprod := Finset.mul_prod_erase R (fun q : ℕ => q) hp
  have pnot : p ∉ F := fun h => s.free p (sub.subset h) hp
  refine ⟨fun q hq => s.primes q (Finset.mem_of_mem_erase hq), ?_,
    List.nodup_cons.mpr ⟨pnot,s.distinct.sublist sub⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl|h
    · exact (s.primes _ hp).1
    · exact s.reserves q (sub.subset h)
  · intro q hq hR
    rcases List.mem_cons.mp hq with rfl|h
    · exact (Finset.mem_erase.mp hR).1 rfl
    · exact s.free q (sub.subset h) (Finset.mem_of_mem_erase hR)
  · exact fun q hq h => s.absent q hq (Finset.mem_of_mem_erase h)
  · intro q hq
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
    have := least q mem
    omega
  · obtain ⟨a,k,hk⟩ := s.ledger
    have dp : 0 < d := by
      by_contra! h
      have hz : d = 0 := by omega
      simp [hz] at eq
    refine ⟨a,2^i*k,?_⟩
    apply Nat.eq_of_mul_eq_mul_left dp
    calc
      _ = 2^a * O.prod * (∏ q ∈ R,q) := by rw [←hprod,prodF]; simp only [List.prod_cons]; ring
      _ = _ := hk.trans (by rw [←hsucc,eq]; ring)
  · have h := s.below
    rw [←hsucc,←hprod] at h
    simpa only [mul_assoc] using h
  · have h := s.near
    rw [←hsucc,←hprod] at h
    simpa only [mul_assoc] using h
def cutoff (A B e : ℕ) := 4 + (2*e+4)*2^256*A / (A*2^256-B*(2^256+1))
def tailCheck (A B E U : ℕ) : Bool :=
  decide (5 ≤ U) && decide ((2^256+1)*B*(U+1)^(E+1) < 2^256*A*(U-1)^E*(U-3))
/-- A common-denominator Bernoulli bound for the open paths and the Mersenne tail. -/
theorem tail_loss (x : ℕ) : ∀ e : ℕ,
    (x+4)^(e+1) ≤ (x+2)^e*x + (2*e+4)*(x+4)^e
  | 0 => by simp
  | e+1 => by
    have h := Nat.mul_le_mul_right (x+4) (tail_loss x e)
    have hsmall : (x+2)^e*x ≤ (x+4)^(e+1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) e) (by omega)
    calc
      (x+4)^(e+1+1) ≤ ((x+2)^e*x + (2*e+4)*(x+4)^e)*(x+4) := by simpa only [pow_succ (x+4) (e+1)] using h
      _ = (x+2)^(e+1)*x + (2*e+4)*(x+4)^(e+1) + 2*((x+2)^e*x) := by ring
      _ ≤ (x+2)^(e+1)*x + (2*e+4)*(x+4)^(e+1) + 2*(x+4)^(e+1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 2 hsmall) _
      _ = (x+2)^(e+1)*x + (2*(e+1)+4)*(x+4)^(e+1) := by ring

theorem cutoff_valid (A B e : ℕ) (hdelta : B*(2^256+1) < A*2^256) :
    tailCheck A B e (cutoff A B e) = true := by
  let c := A*2^256
  let b := B*(2^256+1)
  let d := c-b
  let g := 2*e+4
  let x := 1+g*c/d
  have hd : 0 < d := by dsimp [d,c,b]; omega
  have hdc : d+b=c := Nat.sub_add_cancel (by exact Nat.le_of_lt hdelta)
  have hg : g*c < (x+4)*d := (Nat.div_lt_iff_lt_mul hd).1 (by dsimp [x]; omega)
  have hs : b*(x+4) + g*c < c*(x+4) := by
    calc
      b*(x+4) + g*c < b*(x+4) + (x+4)*d := Nat.add_lt_add_left hg _
      _ = c*(x+4) := by rw [← hdc]; ring
  have hxpos : 0 < (x+4)^e := by positivity
  have hmul := Nat.mul_lt_mul_of_pos_right hs hxpos
  have hloss := Nat.mul_le_mul_left c (tail_loss x e)
  have hstrict : b*(x+4)^(e+1) + c*(g*(x+4)^e) < c*(x+4)^(e+1) := by
    convert hmul using 1 <;> ring
  have hbound : c*(x+4)^(e+1) ≤ c*((x+2)^e*x) + c*(g*(x+4)^e) := by
    simpa only [Nat.mul_add, g] using hloss
  have hh : b*(x+4)^(e+1) < c*((x+2)^e*x) :=
    Nat.lt_of_add_lt_add_right (hstrict.trans_le hbound)
  have heq : cutoff A B e = x+3 := by
    dsimp only [cutoff,x,g,c,d,b]
    rw [show (2*e+4)*2^256*A = (2*e+4)*(A*2^256) by ring]
    omega
  have hc : 0 < c := by omega
  have hdiv : 0 < g*c/d := by
    apply Nat.div_pos
    · have hg1 : 1 ≤ g := by dsimp [g]; omega
      exact (by omega : d ≤ c).trans (Nat.le_mul_of_pos_left c (by omega))
    · exact hd
  have hx2 : 2 ≤ x := by dsimp only [x]; omega
  simp only [tailCheck, heq, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by omega, ?_⟩
  rw [show x+3-1=x+2 by omega, show x+3-3=x by omega, show x+3+1=x+4 by omega]
  simpa only [b,c,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh

theorem ratio_bound {R : Finset ℕ} {O : List ℕ} {N A B U : ℕ}
    (s : Feasible R O N A B) (hU : tailCheck A B O.length U = true) :
    ∃ p ∈ R, p < U := by
  classical
  by_contra! no
  simp only [tailCheck, Bool.and_eq_true, decide_eq_true_eq] at hU
  obtain ⟨h5,hn⟩ := hU
  obtain ⟨a,hled⟩ := s.ledger
  have ids : (∏ q ∈ O.toFinset,q) = O.prod := by rw [List.prod_toFinset _ s.distinct,List.map_id']
  rw [←ids] at hled
  have primes : ∀ q ∈ R ∪ O.toFinset, q.Prime := by
    intro q hq
    exact (Finset.mem_union.mp hq).elim (fun h => (s.primes q h).1) (fun h => s.reserves q (List.mem_toFinset.mp h))
  have sep : Disjoint R O.toFinset := Finset.disjoint_left.mpr (fun q hR hF => s.free q (List.mem_toFinset.mp hF) hR)
  have tail := tailEstimate h5 no primes (fun r hr h2 => factorBudget primes sep hled hr h2)
  rw [List.toFinset_card_of_nodup s.distinct] at tail
  have product (q : ℕ) (hq : q ∈ R) : (1 + 1/(q:ℚ)) * q = (q:ℚ)+1 := by
    have pos : (0:ℚ)<q := by exact_mod_cast (s.primes q hq).1.pos
    field_simp
  have ident : (∏ q ∈ R, (1+1/(q:ℚ))) * ∏ q ∈ R,(q:ℚ) = ∏ q ∈ R,((q:ℚ)+1) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl product
  have ppos : (0:ℚ) < ∏ q ∈ R, (q:ℚ) := Finset.prod_pos (fun q hq => by exact_mod_cast (s.primes q hq).1.pos)
  have near := (Nat.cast_le (α:=ℚ)).mpr s.near
  push_cast at near
  rw [←ident] at near
  have near' : 2^256*(A:ℚ) ≤ (2^256+1)*(B:ℚ)*∏ q ∈ R,(1+1/(q:ℚ)) := by
    apply le_of_mul_le_mul_right _ ppos
    norm_num [mul_assoc] at near ⊢
    exact near
  have contradicts : (2^256+1)*(B:ℚ)*(weight U^O.length*(((U:ℚ)+1)/((U:ℚ)-3))) < 2^256*(A:ℚ) := by
    have hu : (5:ℚ) ≤ U := by exact_mod_cast h5
    have ht := (Nat.cast_lt (α:=ℚ)).mpr hn
    push_cast [Nat.cast_sub (by omega : 1 ≤ U), Nat.cast_sub (by omega : 3 ≤ U)] at ht
    unfold weight
    rw [div_pow]
    field_simp [show (0:ℚ) < U-1 by linarith, show (0:ℚ) < U-3 by linarith]
    rw [pow_succ] at ht
    nlinarith only [ht]
  exact (not_lt_of_ge (near'.trans (mul_le_mul_of_nonneg_left tail (by positivity)))) contradicts

theorem within {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ} (s : Feasible R O N A B)
    (hp : p ∈ R) : B / (A-B) < p := by
  have prpos : 0 < ∏ q ∈ R.erase p,q := Finset.prod_pos (fun q h => (s.primes q (Finset.mem_of_mem_erase h)).1.pos)
  have cheap : (∏ q ∈ R.erase p,q) ≤ ∏ q ∈ R.erase p,(q+1) :=
    Finset.prod_le_prod (fun q _ => Nat.zero_le _) (fun q _ => Nat.le_succ q)
  have large := s.below
  rw [← Finset.mul_prod_erase R (fun q : ℕ => q+1) hp, ← Finset.mul_prod_erase R (fun q : ℕ => q) hp] at large
  have step : B*(p+1) < A*p := by
    have st : B*(p+1)*(∏ q ∈ R.erase p,q) < A*p*(∏ q ∈ R.erase p,q) :=
      (Nat.mul_le_mul_left (B*(p+1)) cheap).trans_lt (by simpa only [mul_assoc] using large)
    exact Nat.lt_of_mul_lt_mul_right st
  have pos : 0 < A-B := by
    by_contra! h
    have e : A ≤ B := by omega
    nlinarith only [step,Nat.mul_le_mul_right p e]
  apply (Nat.div_lt_iff_lt_mul pos).mpr
  rw [Nat.mul_sub,Nat.lt_sub_iff_add_lt]
  nlinarith only [step]

def properFactor (p f : ℕ) : Bool := decide (1 < f ∧ f < p) && (p%f == 0)
theorem noFactor {p : ℕ} (hp : p.Prime) (f : ℕ) : properFactor p f = false := by
  cases h : properFactor p f with
  | false => rfl
  | true =>
    simp only [properFactor,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.2) with eq|eq <;> obtain ⟨low,high⟩ := h.1 <;> omega

/-- Each excluded dyadic cell carries one explicit proper factor. -/
def verifyCell (p s : ℕ) (hits : List ℕ) : Bool × ℕ :=
  (properFactor p (s%1099511627776) || decide (p ∈ hits), s/1099511627776)
theorem verifyCell_sound {p s : ℕ} {hits : List ℕ} (hp : p.Prime)
    (ok : (verifyCell p s hits).1 = true) : p ∈ hits := by
  simpa [verifyCell,noFactor hp] using ok
def verifyRow (hits : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, b, cert =>
    let cell := verifyCell (b-1) cert hits
    cell.1 && verifyRow hits k (2*b) cell.2

theorem verifyRow_sound {hits : List ℕ} : ∀ k b cert j : ℕ,
    j < k → verifyRow hits k b cert = true → (2^j*b-1).Prime → 2^j*b-1 ∈ hits
  | 0, _, _, _, h, _, _ => by omega
  | k+1, b, cert, 0, _, h, hp => by
    simp only [verifyRow,Bool.and_eq_true] at h
    simp only [pow_zero,one_mul] at hp ⊢
    exact verifyCell_sound hp h.1
  | k+1, b, cert, j+1, small, h, hp => by
    simp only [verifyRow,Bool.and_eq_true] at h
    have eq : 2^(j+1)*b = 2^j*(2*b) := by rw [pow_succ]; ring
    rw [eq] at hp ⊢
    exact verifyRow_sound k (2*b) _ j (by omega) h.2 hp

structure RowData where
  w : ℕ
  k : ℕ
  hits : List ℕ
  cert : ℕ
  deriving Inhabited

def knownComposite (n : ℕ) : Bool := properFactor n (Nat.gcd n 2305567963945518424753102147331756070)
namespace JumpBook
def good (n f : Nat) := decide (1<f ∧ f<n) && n%f==0
theorem excludes {n f : Nat} (h : good n f=true) : ¬n.Prime := by
  intro prime
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  rcases (Nat.dvd_prime prime).mp (Nat.dvd_of_mod_eq_zero h.2) with v | v <;> omega
def tests (p : Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | n+1,j,z => good (2*j*p-1) (z%2^48) && tests p n (j+1) (z >>> 48)
theorem certified (p : Nat) : ∀ n j z k,tests p n j z=true → j≤k → k<j+n → ¬(2*k*p-1).Prime
  | 0,j,z,k,_,lo,hi => by omega
  | n+1,j,z,k,ok,lo,hi => by
    simp only [tests,Bool.and_eq_true] at ok
    by_cases eq : k=j
    · exact eq ▸ excludes ok.1
    · exact certified p n (j+1) (z >>> 48) k ok.2 (by omega) (by omega)

inductive Tree where
  | nil
  | node (p j : Nat) (factors : Nat) (l r : Tree)
  deriving Lean.ToExpr
def Tree.ok : Tree → Bool
  | .nil => true
  | .node p j fs l r => (1≤j) && tests p (j-1) 1 fs && l.ok && r.ok
def Tree.get (p : Nat) : Tree → Nat
  | .nil => 1
  | .node q j _ l r => if p<q then l.get p else if q<p then r.get p else j
def Safe (p j : Nat) := 1≤j ∧ ∀ k, 1≤k → k<j → ¬(2*k*p-1).Prime
theorem Tree.safe (p : Nat) : ∀ t : Tree,t.ok=true → Safe p (t.get p)
  | .nil,_ => by simp [Safe,Tree.get]; omega
  | .node q j fs l r,h => by
    simp only [Tree.ok,Bool.and_eq_true,beq_iff_eq] at h
    simp only [Tree.get]
    split
    · exact l.safe p h.1.2
    split
    · exact r.safe p h.2
    have same : p=q := by omega
    subst q
    have pos : 1≤j := of_decide_eq_true h.1.1.1
    exact ⟨pos,fun k low high => certified p (j-1) 1 fs k h.1.1.2 low (by omega)⟩

structure Page where
  tree : Tree
  ok : tree.ok=true
inductive Index where
  | leaf (page : Page)
  | fork (pivot : Nat) (left right : Index)
def Index.get (p : Nat) : Index → Nat
  | .leaf pg => pg.tree.get p
  | .fork q l r => if p<q then l.get p else r.get p
theorem Index.safe (p : Nat) : ∀ t : Index,Safe p (t.get p)
  | .leaf pg => pg.tree.safe _ pg.ok
  | .fork q l r => by simp only [Index.get]; split <;> first | exact l.safe p | exact r.safe p
end JumpBook
namespace Seed
def word : ℕ → ℕ → ℕ × ℕ
  | 0, s => (0,s)
  | fuel+1, s =>
    let b := s%256
    if b<128 then (b,s/256) else
      let tail := word fuel (s/256)
      (b%128+128*tail.1,tail.2)
def small : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
def modLoop (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,a => a
  | k+1,e,b,a => if e==0 then a else modLoop p k (e/2) (b*b%p) (if e%2==1 then a*b%p else a)
def probable (p : ℕ) : Bool := p==1 || p==2 || p==3 || p==5 ||
  [2,3,5].all (fun a => modLoop p (p.log2+2) (p-1) a 1 == 1)
def rho (p : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0,_,_ => none
  | k+1,a,b =>
    let x := (a*a+1)%p
    let z := (b*b+1)%p
    let y := (z*z+1)%p
    let f := Nat.gcd (max x y-min x y) p
    if f≤1 then rho p k x y else if f<p ∧ f<1099511627776 then some f else none
def baseHint (p : ℕ) : Option ℕ :=
  match small.find? (fun f => decide (f<p) && p%f==0) with
  | some f => some f
  | none => if probable p then some 0 else rho p 512 2 2

set_option maxRecDepth 8192 in
def extraJump (p : Nat) : Option Nat := (if p < 103261878384619 then (if p < 9282869946859 then (if p < 2263917120211 then (if p < 815428326967 then (if p < 254993212939 then (if p < 139031699221 then (if p < 89370980887 then (if p < 55381154281 then (if p < 4228330417 then (if p == 1782598403 then some 20287 else none) else (if p < 33187495921 then (if p == 4228330417 then some 20347 else none) else (if p == 33187495921 then some 119057 else none))) else (if p < 65391328507 then (if p == 55381154281 then some 99721 else none) else (if p < 69348935933 then (if p == 65391328507 then some 190717 else none) else (if p == 69348935933 then some 103349 else none)))) else (if p < 118035239411 then (if p < 102897010393 then (if p == 89370980887 then some 208207 else none) else (if p < 106956961549 then (if p == 102897010393 then some 134587 else none) else (if p == 106956961549 then some 237343 else none))) else (if p < 121037539577 then (if p < 118486204091 then (if p == 118035239411 then some 290897 else none) else (if p == 118486204091 then some 293791 else none)) else (if p < 127826658209 then (if p == 121037539577 then some 142039 else none) else (if p == 127826658209 then some 109943 else none))))) else (if p < 201130920929 then (if p < 175442755577 then (if p < 144216936421 then (if p == 139031699221 then some 292181 else none) else (if p < 145696986553 then (if p == 144216936421 then some 322537 else none) else (if p == 145696986553 then some 301127 else none))) else (if p < 192534282209 then (if p < 191893012007 then (if p == 175442755577 then some 123833 else none) else (if p == 191893012007 then some 166099 else none)) else (if p < 198600491743 then (if p == 192534282209 then some 58061 else none) else (if p == 198600491743 then some 338423 else none)))) else (if p < 225952195577 then (if p < 203383823341 then (if p == 201130920929 then some 375091 else none) else (if p < 206850160157 then (if p == 203383823341 then some 226903 else none) else (if p == 206850160157 then some 172589 else none))) else (if p < 241339918861 then (if p < 229563405107 then (if p == 225952195577 then some 254623 else none) else (if p == 229563405107 then some 141853 else none)) else (if p < 247969226171 then (if p == 241339918861 then some 124433 else none) else (if p == 247969226171 then some 213901 else none)))))) else (if p < 402046909811 then (if p < 332610224071 then (if p < 301799962313 then (if p < 275394094177 then (if p == 254993212939 then some 412031 else none) else (if p < 279104910179 then (if p == 275394094177 then some 170231 else none) else (if p == 279104910179 then some 448159 else none))) else (if p < 304716638593 then (if p == 301799962313 then some 119657 else none) else (if p < 321783803897 then (if p == 304716638593 then some 160709 else none) else (if p == 321783803897 then some 198827 else none)))) else (if p < 353590103213 then (if p < 333221933047 then (if p == 332610224071 then some 545117 else none) else (if p < 335812771013 then (if p == 333221933047 then some 146437 else none) else (if p == 335812771013 then some 245561 else none))) else (if p < 387717550177 then (if p < 379600989811 then (if p == 353590103213 then some 251417 else none) else (if p == 379600989811 then some 163019 else none)) else (if p < 393422602219 then (if p == 387717550177 then some 262877 else none) else (if p == 393422602219 then some 594241 else none))))) else (if p < 578445154993 then (if p < 508467890881 then (if p < 413282043619 then (if p == 402046909811 then some 363271 else none) else (if p < 486392536493 then (if p == 413282043619 then some 222967 else none) else (if p == 486392536493 then some 315851 else none))) else (if p < 513011417063 then (if p < 508611703219 then (if p == 508467890881 then some 285707 else none) else (if p == 508611703219 then some 156601 else none)) else (if p < 527815929853 then (if p == 513011417063 then some 149489 else none) else (if p == 527815929853 then some 271177 else none)))) else (if p < 644240244691 then (if p < 598905868273 then (if p == 578445154993 then some 324131 else none) else (if p < 616449416423 then (if p == 598905868273 then some 289111 else none) else (if p == 616449416423 then some 395111 else none))) else (if p < 781118177713 then (if p < 679576019657 then (if p == 644240244691 then some 572573 else none) else (if p == 679576019657 then some 242399 else none)) else (if p < 797957947343 then (if p == 781118177713 then some 340451 else none) else (if p == 797957947343 then some 340577 else none))))))) else (if p < 1532079882209 then (if p < 1109291847731 then (if p < 998200505009 then (if p < 873929937259 then (if p < 818631899077 then (if p == 815428326967 then some 420367 else none) else (if p < 834954441331 then (if p == 818631899077 then some 734897 else none) else (if p == 834954441331 then some 267433 else none))) else (if p < 895427915113 then (if p == 873929937259 then some 280507 else none) else (if p < 904079325647 then (if p == 895427915113 then some 152519 else none) else (if p == 904079325647 then some 174673 else none)))) else (if p < 1062957740641 then (if p < 1018610208743 then (if p == 998200505009 then some 455827 else none) else (if p < 1048361672461 then (if p == 1018610208743 then some 193009 else none) else (if p == 1048361672461 then some 613607 else none))) else (if p < 1064880407287 then (if p < 1063807965943 then (if p == 1062957740641 then some 673811 else none) else (if p == 1063807965943 then some 684109 else none)) else (if p < 1103799242761 then (if p == 1064880407287 then some 895861 else none) else (if p == 1103799242761 then some 1049599 else none))))) else (if p < 1272952263019 then (if p < 1184368015301 then (if p < 1129760977889 then (if p == 1109291847731 then some 166351 else none) else (if p < 1149177239129 then (if p == 1129760977889 then some 179693 else none) else (if p == 1149177239129 then some 129589 else none))) else (if p < 1201321087451 then (if p < 1191055772581 then (if p == 1184368015301 then some 947383 else none) else (if p == 1191055772581 then some 236429 else none)) else (if p < 1257336968221 then (if p == 1201321087451 then some 764293 else none) else (if p == 1257336968221 then some 441523 else none)))) else (if p < 1416596446637 then (if p < 1330753108459 then (if p == 1272952263019 then some 338183 else none) else (if p < 1392656415541 then (if p == 1330753108459 then some 397763 else none) else (if p == 1392656415541 then some 483503 else none))) else (if p < 1437937514887 then (if p < 1427702898481 then (if p == 1416596446637 then some 660799 else none) else (if p == 1427702898481 then some 726893 else none)) else (if p < 1474583068657 then (if p == 1437937514887 then some 843613 else none) else (if p == 1474583068657 then some 28723 else none)))))) else (if p < 1848074035193 then (if p < 1658815740739 then (if p < 1576579251703 then (if p < 1570159719841 then (if p == 1532079882209 then some 324113 else none) else (if p < 1570280414893 then (if p == 1570159719841 then some 1029827 else none) else (if p == 1570280414893 then some 663787 else none))) else (if p < 1579285343533 then (if p == 1576579251703 then some 962569 else none) else (if p < 1590912625153 then (if p == 1579285343533 then some 732761 else none) else (if p == 1590912625153 then some 89017 else none)))) else (if p < 1790881756297 then (if p < 1672308867283 then (if p == 1658815740739 then some 712219 else none) else (if p < 1710472929259 then (if p == 1672308867283 then some 322537 else none) else (if p == 1710472929259 then some 531133 else none))) else (if p < 1807912399847 then (if p < 1798824520697 then (if p == 1790881756297 then some 664199 else none) else (if p == 1798824520697 then some 752639 else none)) else (if p < 1818219427771 then (if p == 1807912399847 then some 746101 else none) else (if p == 1818219427771 then some 316783 else none))))) else (if p < 2105065506707 then (if p < 1987132369577 then (if p < 1889937900313 then (if p == 1848074035193 then some 612637 else none) else (if p < 1924013227541 then (if p == 1889937900313 then some 193861 else none) else (if p == 1924013227541 then some 207331 else none))) else (if p < 2089866158059 then (if p < 2037964091353 then (if p == 1987132369577 then some 1235503 else none) else (if p == 2037964091353 then some 157229 else none)) else (if p < 2105053454771 then (if p == 2089866158059 then some 346849 else none) else (if p == 2105053454771 then some 578563 else none)))) else (if p < 2189557831693 then (if p < 2113652457463 then (if p == 2105065506707 then some 879133 else none) else (if p < 2130303778807 then (if p == 2113652457463 then some 312353 else none) else (if p == 2130303778807 then some 330887 else none))) else (if p < 2222737987787 then (if p < 2206672125703 then (if p == 2189557831693 then some 941753 else none) else (if p == 2206672125703 then some 158591 else none)) else (if p < 2241962815067 then (if p == 2222737987787 then some 615431 else none) else (if p == 2241962815067 then some 371213 else none)))))))) else (if p < 4415196971047 then (if p < 3194959822253 then (if p < 2526934566137 then (if p < 2441342429363 then (if p < 2323092242221 then (if p < 2280653371481 then (if p == 2263917120211 then some 768857 else none) else (if p < 2291031520793 then (if p == 2280653371481 then some 1281667 else none) else (if p == 2291031520793 then some 638669 else none))) else (if p < 2338568596219 then (if p == 2323092242221 then some 435637 else none) else (if p < 2346223431553 then (if p == 2338568596219 then some 1276133 else none) else (if p == 2346223431553 then some 379633 else none)))) else (if p < 2488223611109 then (if p < 2446703995441 then (if p == 2441342429363 then some 1316507 else none) else (if p < 2486760395149 then (if p == 2446703995441 then some 1326887 else none) else (if p == 2486760395149 then some 120607 else none))) else (if p < 2507952324313 then (if p < 2488398766141 then (if p == 2488223611109 then some 189887 else none) else (if p == 2488398766141 then some 191497 else none)) else (if p < 2516870258743 then (if p == 2507952324313 then some 149531 else none) else (if p == 2516870258743 then some 424261 else none))))) else (if p < 2791622227057 then (if p < 2673386414059 then (if p < 2561598192991 then (if p == 2526934566137 then some 117959 else none) else (if p < 2665182628847 then (if p == 2561598192991 then some 1596649 else none) else (if p == 2665182628847 then some 327203 else none))) else (if p < 2712237977051 then (if p < 2678982769097 then (if p == 2673386414059 then some 586471 else none) else (if p == 2678982769097 then some 711701 else none)) else (if p < 2782407835633 then (if p == 2712237977051 then some 910939 else none) else (if p == 2782407835633 then some 343913 else none)))) else (if p < 3056242695161 then (if p < 3003201768433 then (if p == 2791622227057 then some 632669 else none) else (if p < 3056056022021 then (if p == 3003201768433 then some 1399381 else none) else (if p == 3056056022021 then some 267203 else none))) else (if p < 3067987272527 then (if p < 3056615817197 then (if p == 3056242695161 then some 1282343 else none) else (if p == 3056615817197 then some 613289 else none)) else (if p < 3139462797461 then (if p == 3067987272527 then some 110909 else none) else (if p == 3139462797461 then some 73037 else none)))))) else (if p < 3779358992533 then (if p < 3508988280793 then (if p < 3281345624581 then (if p < 3255739197367 then (if p == 3194959822253 then some 1076671 else none) else (if p < 3281142021881 then (if p == 3255739197367 then some 536377 else none) else (if p == 3281142021881 then some 389273 else none))) else (if p < 3285783937021 then (if p == 3281345624581 then some 62141 else none) else (if p < 3487497712327 then (if p == 3285783937021 then some 215899 else none) else (if p == 3487497712327 then some 1214971 else none)))) else (if p < 3704563312979 then (if p < 3640750940327 then (if p == 3508988280793 then some 967721 else none) else (if p < 3664146595819 then (if p == 3640750940327 then some 1247549 else none) else (if p == 3664146595819 then some 1707941 else none))) else (if p < 3742353162673 then (if p < 3726108703687 then (if p == 3704563312979 then some 701257 else none) else (if p == 3726108703687 then some 669971 else none)) else (if p < 3771434532857 then (if p == 3742353162673 then some 101027 else none) else (if p == 3771434532857 then some 470039 else none))))) else (if p < 4083230897419 then (if p < 3948520486117 then (if p < 3872320439411 then (if p == 3779358992533 then some 335719 else none) else (if p < 3915035435743 then (if p == 3872320439411 then some 207061 else none) else (if p == 3915035435743 then some 283511 else none))) else (if p < 3986051989477 then (if p < 3970219396057 then (if p == 3948520486117 then some 861659 else none) else (if p == 3970219396057 then some 612113 else none)) else (if p < 4010079621089 then (if p == 3986051989477 then some 140521 else none) else (if p == 4010079621089 then some 647099 else none)))) else (if p < 4277477497549 then (if p < 4250677215217 then (if p == 4083230897419 then some 319049 else none) else (if p < 4260329948201 then (if p == 4250677215217 then some 646889 else none) else (if p == 4260329948201 then some 1955831 else none))) else (if p < 4397492864521 then (if p < 4354920759601 then (if p == 4277477497549 then some 562621 else none) else (if p == 4354920759601 then some 1548929 else none)) else (if p < 4404522952801 then (if p == 4397492864521 then some 168943 else none) else (if p == 4404522952801 then some 160397 else none))))))) else (if p < 6663394099819 then (if p < 5349370656713 then (if p < 4902636662723 then (if p < 4515056379389 then (if p < 4429205994859 then (if p == 4415196971047 then some 1544789 else none) else (if p < 4446597542581 then (if p == 4429205994859 then some 253573 else none) else (if p == 4446597542581 then some 473497 else none))) else (if p < 4721520428371 then (if p == 4515056379389 then some 513169 else none) else (if p < 4819964275207 then (if p == 4721520428371 then some 755617 else none) else (if p == 4819964275207 then some 415141 else none)))) else (if p < 5054850979819 then (if p < 4927975120883 then (if p == 4902636662723 then some 1443803 else none) else (if p < 4931089480697 then (if p == 4927975120883 then some 373861 else none) else (if p == 4931089480697 then some 191657 else none))) else (if p < 5160363360223 then (if p < 5130095147911 then (if p == 5054850979819 then some 1364911 else none) else (if p == 5130095147911 then some 1142039 else none)) else (if p < 5334510689447 then (if p == 5160363360223 then some 247711 else none) else (if p == 5334510689447 then some 1281703 else none))))) else (if p < 6268792197089 then (if p < 5570332457477 then (if p < 5357965488713 then (if p == 5349370656713 then some 192697 else none) else (if p < 5510978191339 then (if p == 5357965488713 then some 708527 else none) else (if p == 5510978191339 then some 1631369 else none))) else (if p < 5805408780251 then (if p < 5724587425783 then (if p == 5570332457477 then some 1301033 else none) else (if p == 5724587425783 then some 2390431 else none)) else (if p < 6135523470311 then (if p == 5805408780251 then some 740693 else none) else (if p == 6135523470311 then some 1746203 else none)))) else (if p < 6549191262193 then (if p < 6269598474179 then (if p == 6268792197089 then some 826363 else none) else (if p < 6532046782421 then (if p == 6269598474179 then some 2182387 else none) else (if p == 6532046782421 then some 237361 else none))) else (if p < 6622839177203 then (if p < 6621281139349 then (if p == 6549191262193 then some 431029 else none) else (if p == 6621281139349 then some 87103 else none)) else (if p < 6647753348309 then (if p == 6622839177203 then some 667361 else none) else (if p == 6647753348309 then some 1777931 else none)))))) else (if p < 8150355226597 then (if p < 7150469677037 then (if p < 6949234662577 then (if p < 6683379156049 then (if p == 6663394099819 then some 401411 else none) else (if p < 6919313334007 then (if p == 6683379156049 then some 2582201 else none) else (if p == 6919313334007 then some 234893 else none))) else (if p < 7027496816609 then (if p == 6949234662577 then some 1623403 else none) else (if p < 7107869250967 then (if p == 7027496816609 then some 1524253 else none) else (if p == 7107869250967 then some 67453 else none)))) else (if p < 7463829404531 then (if p < 7362195898877 then (if p == 7150469677037 then some 994811 else none) else (if p < 7383034699757 then (if p == 7362195898877 then some 1506721 else none) else (if p == 7383034699757 then some 1937087 else none))) else (if p < 7715325295537 then (if p < 7578092407889 then (if p == 7463829404531 then some 361237 else none) else (if p == 7578092407889 then some 1417979 else none)) else (if p < 7743007827097 then (if p == 7715325295537 then some 731183 else none) else (if p == 7743007827097 then some 463213 else none))))) else (if p < 8693447392837 then (if p < 8276140441549 then (if p < 8213291868139 then (if p == 8150355226597 then some 1116337 else none) else (if p < 8214225616697 then (if p == 8213291868139 then some 926689 else none) else (if p == 8214225616697 then some 990463 else none))) else (if p < 8503628206093 then (if p < 8325532260349 then (if p == 8276140441549 then some 1137659 else none) else (if p == 8325532260349 then some 760649 else none)) else (if p < 8610386549507 then (if p == 8503628206093 then some 2829703 else none) else (if p == 8610386549507 then some 1315073 else none)))) else (if p < 8795543172071 then (if p < 8729065925473 then (if p == 8693447392837 then some 911749 else none) else (if p < 8760279429361 then (if p == 8729065925473 then some 303781 else none) else (if p == 8760279429361 then some 1568993 else none))) else (if p < 9122143612403 then (if p < 8964149544433 then (if p == 8795543172071 then some 951437 else none) else (if p == 8964149544433 then some 2270393 else none)) else (if p < 9165279854573 then (if p == 9122143612403 then some 1126253 else none) else (if p == 9165279854573 then some 2012429 else none))))))))) else (if p < 35313221103613 then (if p < 19067919138767 then (if p < 13098135404017 then (if p < 10952300822263 then (if p < 10257731877553 then (if p < 9680321310689 then (if p < 9442792396109 then (if p == 9282869946859 then some 1141453 else none) else (if p < 9461910206963 then (if p == 9442792396109 then some 448667 else none) else (if p == 9461910206963 then some 2482463 else none))) else (if p < 9805273325447 then (if p == 9680321310689 then some 543407 else none) else (if p < 10064922173353 then (if p == 9805273325447 then some 1428281 else none) else (if p == 10064922173353 then some 1736621 else none)))) else (if p < 10704101284837 then (if p < 10269253116349 then (if p == 10257731877553 then some 987079 else none) else (if p < 10651475599339 then (if p == 10269253116349 then some 2881951 else none) else (if p == 10651475599339 then some 445699 else none))) else (if p < 10947789168619 then (if p < 10861345092343 then (if p == 10704101284837 then some 46817 else none) else (if p == 10861345092343 then some 267517 else none)) else (if p < 10952214626761 then (if p == 10947789168619 then some 267649 else none) else (if p == 10952214626761 then some 129499 else none))))) else (if p < 12224929050617 then (if p < 11206738436563 then (if p < 11090793365657 then (if p == 10952300822263 then some 486767 else none) else (if p < 11162463213911 then (if p == 11090793365657 then some 2069681 else none) else (if p == 11162463213911 then some 2896247 else none))) else (if p < 11314178192579 then (if p < 11243702846777 then (if p == 11206738436563 then some 444109 else none) else (if p == 11243702846777 then some 119513 else none)) else (if p < 11793752833813 then (if p == 11314178192579 then some 157907 else none) else (if p == 11793752833813 then some 3121493 else none)))) else (if p < 12348641771489 then (if p < 12226075968137 then (if p == 12224929050617 then some 52631 else none) else (if p < 12278376576013 then (if p == 12226075968137 then some 1494061 else none) else (if p == 12278376576013 then some 387197 else none))) else (if p < 12805927920619 then (if p < 12401776559857 then (if p == 12348641771489 then some 1880159 else none) else (if p == 12401776559857 then some 1076129 else none)) else (if p < 12915579824261 then (if p == 12805927920619 then some 978599 else none) else (if p == 12915579824261 then some 781973 else none)))))) else (if p < 15977213206979 then (if p < 14772771232459 then (if p < 13832631942823 then (if p < 13253929171961 then (if p == 13098135404017 then some 1930969 else none) else (if p < 13480433789623 then (if p == 13253929171961 then some 1105441 else none) else (if p == 13480433789623 then some 2368039 else none))) else (if p < 13879332054293 then (if p == 13832631942823 then some 300961 else none) else (if p < 14564256512563 then (if p == 13879332054293 then some 381637 else none) else (if p == 14564256512563 then some 371387 else none)))) else (if p < 15737987326849 then (if p < 14912065659847 then (if p == 14772771232459 then some 503389 else none) else (if p < 14927658584843 then (if p == 14912065659847 then some 3645767 else none) else (if p == 14927658584843 then some 792647 else none))) else (if p < 15909207431659 then (if p < 15902788562537 then (if p == 15737987326849 then some 1362103 else none) else (if p == 15902788562537 then some 312023 else none)) else (if p < 15977153495189 then (if p == 15909207431659 then some 212243 else none) else (if p == 15977153495189 then some 1251671 else none))))) else (if p < 17860546925489 then (if p < 17448219344861 then (if p < 16417270228763 then (if p == 15977213206979 then some 282409 else none) else (if p < 17170948350961 then (if p == 16417270228763 then some 3478009 else none) else (if p == 17170948350961 then some 1172993 else none))) else (if p < 17491107919841 then (if p < 17489420593963 then (if p == 17448219344861 then some 1138777 else none) else (if p == 17489420593963 then some 1065527 else none)) else (if p < 17663254325713 then (if p == 17491107919841 then some 362983 else none) else (if p == 17663254325713 then some 753007 else none)))) else (if p < 18505776169201 then (if p < 17884191326201 then (if p == 17860546925489 then some 1560037 else none) else (if p < 18461432608657 then (if p == 17884191326201 then some 3231541 else none) else (if p == 18461432608657 then some 461861 else none))) else (if p < 18750624235339 then (if p < 18651469053937 then (if p == 18505776169201 then some 676469 else none) else (if p == 18651469053937 then some 189797 else none)) else (if p < 19028111668147 then (if p == 18750624235339 then some 2893159 else none) else (if p == 19028111668147 then some 1700591 else none))))))) else (if p < 25465702441183 then (if p < 21464288910773 then (if p < 19881562989553 then (if p < 19688073747491 then (if p < 19355388454537 then (if p == 19067919138767 then some 997589 else none) else (if p < 19686852131291 then (if p == 19355388454537 then some 124493 else none) else (if p == 19686852131291 then some 394571 else none))) else (if p < 19711699193831 then (if p == 19688073747491 then some 399887 else none) else (if p < 19725149915693 then (if p == 19711699193831 then some 362213 else none) else (if p == 19725149915693 then some 690841 else none)))) else (if p < 20143116984061 then (if p < 19903545078751 then (if p == 19881562989553 then some 1234133 else none) else (if p < 19981209056429 then (if p == 19903545078751 then some 1095487 else none) else (if p == 19981209056429 then some 450787 else none))) else (if p < 20888091099097 then (if p < 20757938764763 then (if p == 20143116984061 then some 1699073 else none) else (if p == 20757938764763 then some 286513 else none)) else (if p < 21352263393259 then (if p == 20888091099097 then some 1864039 else none) else (if p == 21352263393259 then some 434921 else none))))) else (if p < 22415011645267 then (if p < 21895578316939 then (if p < 21467202846689 then (if p == 21464288910773 then some 1586719 else none) else (if p < 21493257732083 then (if p == 21467202846689 then some 363359 else none) else (if p == 21493257732083 then some 522409 else none))) else (if p < 22228940259283 then (if p < 22177072266893 then (if p == 21895578316939 then some 4593601 else none) else (if p == 22177072266893 then some 2451401 else none)) else (if p < 22316581220477 then (if p == 22228940259283 then some 1181633 else none) else (if p == 22316581220477 then some 454039 else none)))) else (if p < 23833276609517 then (if p < 22500749082407 then (if p == 22415011645267 then some 1644901 else none) else (if p < 23636614316023 then (if p == 22500749082407 then some 720373 else none) else (if p == 23636614316023 then some 3052421 else none))) else (if p < 25115542231301 then (if p < 24440649330323 then (if p == 23833276609517 then some 291089 else none) else (if p == 24440649330323 then some 2745277 else none)) else (if p < 25363529859047 then (if p == 25115542231301 then some 353473 else none) else (if p == 25363529859047 then some 4744409 else none)))))) else (if p < 30093619298297 then (if p < 28657699520503 then (if p < 27661413300883 then (if p < 26191968277873 then (if p == 25465702441183 then some 500977 else none) else (if p < 26386079682643 then (if p == 26191968277873 then some 933397 else none) else (if p == 26386079682643 then some 209917 else none))) else (if p < 28066765290457 then (if p == 27661413300883 then some 546349 else none) else (if p < 28620713697259 then (if p == 28066765290457 then some 377459 else none) else (if p == 28620713697259 then some 269183 else none)))) else (if p < 29436052291571 then (if p < 28793106859001 then (if p == 28657699520503 then some 702413 else none) else (if p < 28928712941591 then (if p == 28793106859001 then some 259451 else none) else (if p == 28928712941591 then some 1707523 else none))) else (if p < 30000998776543 then (if p < 29586964872877 then (if p == 29436052291571 then some 3187753 else none) else (if p == 29586964872877 then some 316051 else none)) else (if p < 30092192715251 then (if p == 30000998776543 then some 756373 else none) else (if p == 30092192715251 then some 541817 else none))))) else (if p < 33587232320393 then (if p < 30972269095177 then (if p < 30734227009487 then (if p == 30093619298297 then some 3585293 else none) else (if p < 30929097665677 then (if p == 30734227009487 then some 320759 else none) else (if p == 30929097665677 then some 5296043 else none))) else (if p < 32160469745177 then (if p < 30978693253957 then (if p == 30972269095177 then some 204623 else none) else (if p == 30978693253957 then some 216947 else none)) else (if p < 33065679838019 then (if p == 32160469745177 then some 384437 else none) else (if p == 33065679838019 then some 936737 else none)))) else (if p < 34033197219937 then (if p < 33680897132507 then (if p == 33587232320393 then some 2112541 else none) else (if p < 33780219707383 then (if p == 33680897132507 then some 195709 else none) else (if p == 33780219707383 then some 1520759 else none))) else (if p < 35171494526183 then (if p < 34084466197471 then (if p == 34033197219937 then some 1782947 else none) else (if p == 34084466197471 then some 1392271 else none)) else (if p < 35182219886543 then (if p == 35171494526183 then some 137993 else none) else (if p == 35182219886543 then some 2175559 else none)))))))) else (if p < 59298152242157 then (if p < 43964368157729 then (if p < 39729760169453 then (if p < 38856231030751 then (if p < 37011409555441 then (if p < 36153685123027 then (if p == 35313221103613 then some 562493 else none) else (if p < 36654406566893 then (if p == 36153685123027 then some 689803 else none) else (if p == 36654406566893 then some 3498893 else none))) else (if p < 38326293430253 then (if p == 37011409555441 then some 1132567 else none) else (if p < 38434074107867 then (if p == 38326293430253 then some 3219311 else none) else (if p == 38434074107867 then some 1365467 else none)))) else (if p < 39376182718451 then (if p < 39061479450611 then (if p == 38856231030751 then some 281189 else none) else (if p < 39294406212053 then (if p == 39061479450611 then some 1272109 else none) else (if p == 39294406212053 then some 1339853 else none))) else (if p < 39515503455761 then (if p < 39447797761523 then (if p == 39376182718451 then some 202493 else none) else (if p == 39447797761523 then some 1599137 else none)) else (if p < 39532101494771 then (if p == 39515503455761 then some 500317 else none) else (if p == 39532101494771 then some 1003879 else none))))) else (if p < 42215999142253 then (if p < 40434030870521 then (if p < 40127563727863 then (if p == 39729760169453 then some 1136623 else none) else (if p < 40415959710739 then (if p == 40127563727863 then some 2459161 else none) else (if p == 40415959710739 then some 3321419 else none))) else (if p < 41033253731413 then (if p < 40438358605811 then (if p == 40434030870521 then some 2377273 else none) else (if p == 40438358605811 then some 1318727 else none)) else (if p < 41439668337941 then (if p == 41033253731413 then some 1286267 else none) else (if p == 41439668337941 then some 1373081 else none)))) else (if p < 42761723182819 then (if p < 42557421089419 then (if p == 42215999142253 then some 276917 else none) else (if p < 42631945944031 then (if p == 42557421089419 then some 204601 else none) else (if p == 42631945944031 then some 336761 else none))) else (if p < 43787234992183 then (if p < 43721251356077 then (if p == 42761723182819 then some 2063797 else none) else (if p == 43721251356077 then some 363361 else none)) else (if p < 43811409816277 then (if p == 43787234992183 then some 1513937 else none) else (if p == 43811409816277 then some 350587 else none)))))) else (if p < 51127290691571 then (if p < 47692034214893 then (if p < 44785710263753 then (if p < 43977774858179 then (if p == 43964368157729 then some 88427 else none) else (if p < 44424182818549 then (if p == 43977774858179 then some 363947 else none) else (if p == 44424182818549 then some 2371969 else none))) else (if p < 45801349464061 then (if p == 44785710263753 then some 2191001 else none) else (if p < 47357295771623 then (if p == 45801349464061 then some 5832049 else none) else (if p == 47357295771623 then some 1737821 else none)))) else (if p < 50153654525419 then (if p < 48025714710653 then (if p == 47692034214893 then some 2123783 else none) else (if p < 48903436959737 then (if p == 48025714710653 then some 342179 else none) else (if p == 48903436959737 then some 466483 else none))) else (if p < 50931304604407 then (if p < 50406267464701 then (if p == 50153654525419 then some 2889457 else none) else (if p == 50406267464701 then some 525781 else none)) else (if p < 51100870626023 then (if p == 50931304604407 then some 104579 else none) else (if p == 51100870626023 then some 1016423 else none))))) else (if p < 52956722651087 then (if p < 51906705779729 then (if p < 51299625173843 then (if p == 51127290691571 then some 447211 else none) else (if p < 51872369785589 then (if p == 51299625173843 then some 3497891 else none) else (if p == 51872369785589 then some 4010893 else none))) else (if p < 52501580087287 then (if p < 52392541616071 then (if p == 51906705779729 then some 156601 else none) else (if p == 52392541616071 then some 1607839 else none)) else (if p < 52561762470803 then (if p == 52501580087287 then some 182561 else none) else (if p == 52561762470803 then some 92959 else none)))) else (if p < 53368440424939 then (if p < 53156591370209 then (if p == 52956722651087 then some 7212791 else none) else (if p < 53247528198349 then (if p == 53156591370209 then some 2307127 else none) else (if p == 53247528198349 then some 2980217 else none))) else (if p < 56125646309729 then (if p < 55354503372733 then (if p == 53368440424939 then some 1732447 else none) else (if p == 55354503372733 then some 1180723 else none)) else (if p < 58295001808103 then (if p == 56125646309729 then some 6008477 else none) else (if p == 58295001808103 then some 3157613 else none))))))) else (if p < 79473923260253 then (if p < 69669397417381 then (if p < 64488980081107 then (if p < 62969981257171 then (if p < 59632534477921 then (if p == 59298152242157 then some 2421073 else none) else (if p < 59995863123961 then (if p == 59632534477921 then some 435923 else none) else (if p == 59995863123961 then some 3016691 else none))) else (if p < 63844656414689 then (if p == 62969981257171 then some 280207 else none) else (if p < 64460794526951 then (if p == 63844656414689 then some 3077579 else none) else (if p == 64460794526951 then some 1631407 else none)))) else (if p < 66611189561443 then (if p < 65962392967829 then (if p == 64488980081107 then some 7132259 else none) else (if p < 66225164084129 then (if p == 65962392967829 then some 1553707 else none) else (if p == 66225164084129 then some 3258323 else none))) else (if p < 68155301011001 then (if p < 68108382273847 then (if p == 66611189561443 then some 630467 else none) else (if p == 68108382273847 then some 4036997 else none)) else (if p < 68895835728341 then (if p == 68155301011001 then some 584659 else none) else (if p == 68895835728341 then some 337903 else none))))) else (if p < 74718906954481 then (if p < 70640175023071 then (if p < 70012656479083 then (if p == 69669397417381 then some 331967 else none) else (if p < 70395124243177 then (if p == 70012656479083 then some 1479817 else none) else (if p == 70395124243177 then some 2159063 else none))) else (if p < 71644191784939 then (if p < 71066119147819 then (if p == 70640175023071 then some 1532303 else none) else (if p == 71066119147819 then some 1605257 else none)) else (if p < 72012965905109 then (if p == 71644191784939 then some 2376667 else none) else (if p == 72012965905109 then some 332851 else none)))) else (if p < 78158526298291 then (if p < 75368051060693 then (if p == 74718906954481 then some 1445771 else none) else (if p < 76272277364537 then (if p == 75368051060693 then some 3444169 else none) else (if p == 76272277364537 then some 985639 else none))) else (if p < 78567611959891 then (if p < 78400585267237 then (if p == 78158526298291 then some 614063 else none) else (if p == 78400585267237 then some 3909709 else none)) else (if p < 78751898382323 then (if p == 78567611959891 then some 4737497 else none) else (if p == 78751898382323 then some 618407 else none)))))) else (if p < 90784210763767 then (if p < 86453949642649 then (if p < 85314556501381 then (if p < 80244867661817 then (if p == 79473923260253 then some 613849 else none) else (if p < 80920509982057 then (if p == 80244867661817 then some 1287997 else none) else (if p == 80920509982057 then some 656407 else none))) else (if p < 85904698441703 then (if p == 85314556501381 then some 383281 else none) else (if p < 85973030141927 then (if p == 85904698441703 then some 3142793 else none) else (if p == 85973030141927 then some 6283649 else none)))) else (if p < 89461473455381 then (if p < 86511176299549 then (if p == 86453949642649 then some 292319 else none) else (if p < 89436002767823 then (if p == 86511176299549 then some 21911 else none) else (if p == 89436002767823 then some 5258579 else none))) else (if p < 89657441533483 then (if p < 89570698888877 then (if p == 89461473455381 then some 2417203 else none) else (if p == 89570698888877 then some 249749 else none)) else (if p < 89984119177171 then (if p == 89657441533483 then some 3212233 else none) else (if p == 89984119177171 then some 1179989 else none))))) else (if p < 96051429421307 then (if p < 91988868923377 then (if p < 91159908417493 then (if p == 90784210763767 then some 145531 else none) else (if p < 91877214779377 then (if p == 91159908417493 then some 2193137 else none) else (if p == 91877214779377 then some 225109 else none))) else (if p < 93790344568567 then (if p < 93063423192037 then (if p == 91988868923377 then some 2378917 else none) else (if p == 93063423192037 then some 547709 else none)) else (if p < 94075791002203 then (if p == 93790344568567 then some 3547553 else none) else (if p == 94075791002203 then some 8726569 else none)))) else (if p < 102187938696773 then (if p < 97251976972093 then (if p == 96051429421307 then some 214759 else none) else (if p < 97811705253971 then (if p == 97251976972093 then some 1435183 else none) else (if p == 97811705253971 then some 2570801 else none))) else (if p < 102653406990311 then (if p < 102235565510951 then (if p == 102187938696773 then some 1130351 else none) else (if p == 102235565510951 then some 7863347 else none)) else (if p < 103256760647659 then (if p == 102653406990311 then some 633383 else none) else (if p == 103256760647659 then some 2754407 else none)))))))))) else (if p < 1908744669568981 then (if p < 401134899429361 then (if p < 187580331310303 then (if p < 129431257297219 then (if p < 114586283386117 then (if p < 106620199905259 then (if p < 104714896244303 then (if p < 103272767553259 then (if p == 103261878384619 then some 6179717 else none) else (if p < 104365208832223 then (if p == 103272767553259 then some 2757193 else none) else (if p == 104365208832223 then some 5928229 else none))) else (if p < 105111608312531 then (if p == 104714896244303 then some 356113 else none) else (if p < 106363952923373 then (if p == 105111608312531 then some 2424887 else none) else (if p == 106363952923373 then some 111913 else none)))) else (if p < 110747878195453 then (if p < 107381060325059 then (if p == 106620199905259 then some 5836421 else none) else (if p < 107932191735763 then (if p == 107381060325059 then some 602947 else none) else (if p == 107932191735763 then some 5682023 else none))) else (if p < 114349209235453 then (if p < 111489928546933 then (if p == 110747878195453 then some 163151 else none) else (if p == 111489928546933 then some 227561 else none)) else (if p < 114408415931867 then (if p == 114349209235453 then some 8652781 else none) else (if p == 114408415931867 then some 4948093 else none))))) else (if p < 121547132928349 then (if p < 116589114106643 then (if p < 114920381546441 then (if p == 114586283386117 then some 791191 else none) else (if p < 115021894442633 then (if p == 114920381546441 then some 4252777 else none) else (if p == 115021894442633 then some 1556773 else none))) else (if p < 120677355845447 then (if p < 116590038320243 then (if p == 116589114106643 then some 3163493 else none) else (if p == 116590038320243 then some 165463 else none)) else (if p < 120824496390137 then (if p == 120677355845447 then some 595043 else none) else (if p == 120824496390137 then some 7690537 else none)))) else (if p < 124547636180717 then (if p < 121567003279339 then (if p == 121547132928349 then some 2212241 else none) else (if p < 123647881735153 then (if p == 121567003279339 then some 8285857 else none) else (if p == 123647881735153 then some 602621 else none))) else (if p < 127895787792371 then (if p < 126896424812537 then (if p == 124547636180717 then some 150439 else none) else (if p == 126896424812537 then some 8667653 else none)) else (if p < 127943583181943 then (if p == 127895787792371 then some 11121163 else none) else (if p == 127943583181943 then some 3041371 else none)))))) else (if p < 165219005415391 then (if p < 136722213210533 then (if p < 132677913529171 then (if p < 130513970109293 then (if p == 129431257297219 then some 6276233 else none) else (if p < 130893620305379 then (if p == 130513970109293 then some 1487797 else none) else (if p == 130893620305379 then some 11416037 else none))) else (if p < 136015772357593 then (if p == 132677913529171 then some 354149 else none) else (if p < 136021711373617 then (if p == 136015772357593 then some 901133 else none) else (if p == 136021711373617 then some 4408267 else none)))) else (if p < 152409019189621 then (if p < 138606259876837 then (if p == 136722213210533 then some 853819 else none) else (if p < 150846694806809 then (if p == 138606259876837 then some 189619 else none) else (if p == 150846694806809 then some 614279 else none))) else (if p < 161765192892683 then (if p < 153313927079057 then (if p == 152409019189621 then some 509449 else none) else (if p == 153313927079057 then some 312413 else none)) else (if p < 162764539536349 then (if p == 161765192892683 then some 3598013 else none) else (if p == 162764539536349 then some 1051663 else none))))) else (if p < 177702349133149 then (if p < 170629158928357 then (if p < 165426081329137 then (if p == 165219005415391 then some 692663 else none) else (if p < 170527783877623 then (if p == 165426081329137 then some 1282903 else none) else (if p == 170527783877623 then some 1890167 else none))) else (if p < 172670993301497 then (if p < 171454909903811 then (if p == 170629158928357 then some 418349 else none) else (if p == 171454909903811 then some 928469 else none)) else (if p < 177273254872289 then (if p == 172670993301497 then some 1846399 else none) else (if p == 177273254872289 then some 4477381 else none)))) else (if p < 182286904131121 then (if p < 178503841809877 then (if p == 177702349133149 then some 903251 else none) else (if p < 179902196219891 then (if p == 178503841809877 then some 3014299 else none) else (if p == 179902196219891 then some 4981337 else none))) else (if p < 185862169165787 then (if p < 182296778809921 then (if p == 182286904131121 then some 7650257 else none) else (if p == 182296778809921 then some 157907 else none)) else (if p < 187431870103411 then (if p == 185862169165787 then some 912367 else none) else (if p == 187431870103411 then some 399131 else none))))))) else (if p < 279273747840991 then (if p < 233514006406643 then (if p < 205032584537447 then (if p < 202808461733593 then (if p < 199171941145549 then (if p == 187580331310303 then some 301057 else none) else (if p < 202601565906073 then (if p == 199171941145549 then some 138923 else none) else (if p == 202601565906073 then some 12966433 else none))) else (if p < 204427017630743 then (if p == 202808461733593 then some 818249 else none) else (if p < 205032583822361 then (if p == 204427017630743 then some 586213 else none) else (if p == 205032583822361 then some 1005409 else none)))) else (if p < 211028275279277 then (if p < 208653688766461 then (if p == 205032584537447 then some 8134691 else none) else (if p < 208998297407381 then (if p == 208653688766461 then some 1282703 else none) else (if p == 208998297407381 then some 11965769 else none))) else (if p < 222279752621053 then (if p < 211088637455827 then (if p == 211028275279277 then some 759179 else none) else (if p == 211088637455827 then some 13774529 else none)) else (if p < 229179838021613 then (if p == 222279752621053 then some 1165399 else none) else (if p == 229179838021613 then some 544549 else none))))) else (if p < 256179109558223 then (if p < 245288562896341 then (if p < 235353305771537 then (if p == 233514006406643 then some 388823 else none) else (if p < 239143656199709 then (if p == 235353305771537 then some 890063 else none) else (if p == 239143656199709 then some 8826703 else none))) else (if p < 247854642127823 then (if p < 247330876616501 then (if p == 245288562896341 then some 443431 else none) else (if p == 247330876616501 then some 1674437 else none)) else (if p < 255635950571489 then (if p == 247854642127823 then some 9131791 else none) else (if p == 255635950571489 then some 1370027 else none)))) else (if p < 260658193593911 then (if p < 256867064640041 then (if p == 256179109558223 then some 687041 else none) else (if p < 258805129470757 then (if p == 256867064640041 then some 413159 else none) else (if p == 258805129470757 then some 750769 else none))) else (if p < 272433007474417 then (if p < 270446038614007 then (if p == 260658193593911 then some 3246743 else none) else (if p == 270446038614007 then some 1701767 else none)) else (if p < 279241462644733 then (if p == 272433007474417 then some 1426949 else none) else (if p == 279241462644733 then some 15040651 else none)))))) else (if p < 348623724217403 then (if p < 315581780103143 then (if p < 298601023674673 then (if p < 286905832929259 then (if p == 279273747840991 then some 5149013 else none) else (if p < 298566428532721 then (if p == 286905832929259 then some 92791 else none) else (if p == 298566428532721 then some 667801 else none))) else (if p < 310912537870327 then (if p == 298601023674673 then some 15553547 else none) else (if p < 315007678021583 then (if p == 310912537870327 then some 3927059 else none) else (if p == 315007678021583 then some 14168983 else none)))) else (if p < 325822741992389 then (if p < 322289871744991 then (if p == 315581780103143 then some 12834313 else none) else (if p < 323491840653259 then (if p == 322289871744991 then some 3477587 else none) else (if p == 323491840653259 then some 4132229 else none))) else (if p < 341484967626493 then (if p < 334210413884713 then (if p == 325822741992389 then some 3085561 else none) else (if p == 334210413884713 then some 1887409 else none)) else (if p < 341529273139447 then (if p == 341484967626493 then some 2435039 else none) else (if p == 341529273139447 then some 369751 else none))))) else (if p < 383809580002907 then (if p < 359269235416697 then (if p < 353244647784433 then (if p == 348623724217403 then some 8270027 else none) else (if p < 355079615863733 then (if p == 353244647784433 then some 13850027 else none) else (if p == 355079615863733 then some 3568529 else none))) else (if p < 370788821630933 then (if p < 366546794041301 then (if p == 359269235416697 then some 3020359 else none) else (if p == 366546794041301 then some 278437 else none)) else (if p < 382719222697177 then (if p == 370788821630933 then some 505523 else none) else (if p == 382719222697177 then some 1809917 else none)))) else (if p < 385409230479283 then (if p < 384221168417627 then (if p == 383809580002907 then some 12069919 else none) else (if p < 384409420276237 then (if p == 384221168417627 then some 5933549 else none) else (if p == 384409420276237 then some 6295811 else none))) else (if p < 393713032888289 then (if p < 388190208785657 then (if p == 385409230479283 then some 1486363 else none) else (if p == 388190208785657 then some 1258097 else none)) else (if p < 400888147539991 then (if p == 393713032888289 then some 396581 else none) else (if p == 400888147539991 then some 3293959 else none)))))))) else (if p < 841504824236191 then (if p < 545143018758241 then (if p < 466469560276007 then (if p < 423802125878771 then (if p < 405669057921011 then (if p < 402898984370161 then (if p == 401134899429361 then some 4742887 else none) else (if p < 405132334447513 then (if p == 402898984370161 then some 1721567 else none) else (if p == 405132334447513 then some 3518243 else none))) else (if p < 416655780806623 then (if p == 405669057921011 then some 4077319 else none) else (if p < 419094675792631 then (if p == 416655780806623 then some 11652523 else none) else (if p == 419094675792631 then some 812681 else none)))) else (if p < 441581358142849 then (if p < 431225001127897 then (if p == 423802125878771 then some 583249 else none) else (if p < 431713454673433 then (if p == 431225001127897 then some 2478631 else none) else (if p == 431713454673433 then some 1486987 else none))) else (if p < 449030009777819 then (if p < 445560544666777 then (if p == 441581358142849 then some 813991 else none) else (if p == 445560544666777 then some 796571 else none)) else (if p < 456959824232441 then (if p == 449030009777819 then some 1520653 else none) else (if p == 456959824232441 then some 14045039 else none))))) else (if p < 507587007085061 then (if p < 485237760979889 then (if p < 476907866794277 then (if p == 466469560276007 then some 662617 else none) else (if p < 479025647222263 then (if p == 476907866794277 then some 266027 else none) else (if p == 479025647222263 then some 356929 else none))) else (if p < 492461654631701 then (if p < 488731520042737 then (if p == 485237760979889 then some 14383301 else none) else (if p == 488731520042737 then some 3422987 else none)) else (if p < 504850797058807 then (if p == 492461654631701 then some 2936821 else none) else (if p == 504850797058807 then some 20867183 else none)))) else (if p < 517569214249957 then (if p < 507705691132883 then (if p == 507587007085061 then some 949889 else none) else (if p < 511139024985629 then (if p == 507705691132883 then some 1804799 else none) else (if p == 511139024985629 then some 516319 else none))) else (if p < 525789896131459 then (if p < 525710439469031 then (if p == 517569214249957 then some 8723551 else none) else (if p == 525710439469031 then some 105167 else none)) else (if p < 544086845494471 then (if p == 525789896131459 then some 1263299 else none) else (if p == 544086845494471 then some 3546929 else none)))))) else (if p < 699548043902957 then (if p < 630894725431283 then (if p < 610322419285223 then (if p < 553545033727339 then (if p == 545143018758241 then some 1969241 else none) else (if p < 561721734332401 then (if p == 553545033727339 then some 1195189 else none) else (if p == 561721734332401 then some 2531549 else none))) else (if p < 630892115122937 then (if p == 610322419285223 then some 4420547 else none) else (if p < 630893920124903 then (if p == 630892115122937 then some 7106003 else none) else (if p == 630893920124903 then some 12590329 else none)))) else (if p < 646975056937721 then (if p < 632511097827431 then (if p == 630894725431283 then some 484259 else none) else (if p < 635703188818157 then (if p == 632511097827431 then some 475697 else none) else (if p == 635703188818157 then some 3699139 else none))) else (if p < 681257531584457 then (if p < 655630635739207 then (if p == 646975056937721 then some 383171 else none) else (if p == 655630635739207 then some 7836967 else none)) else (if p < 691324472688371 then (if p == 681257531584457 then some 20071757 else none) else (if p == 691324472688371 then some 16927753 else none))))) else (if p < 795747753214021 then (if p < 736105854926833 then (if p < 706489292013553 then (if p == 699548043902957 then some 1034591 else none) else (if p < 735910481711047 then (if p == 706489292013553 then some 2534317 else none) else (if p == 735910481711047 then some 1616099 else none))) else (if p < 778492036375897 then (if p < 736451569487857 then (if p == 736105854926833 then some 10292567 else none) else (if p == 736451569487857 then some 22043443 else none)) else (if p < 782902772367329 then (if p == 778492036375897 then some 27374569 else none) else (if p == 782902772367329 then some 2071393 else none)))) else (if p < 814405532720567 then (if p < 799961139970033 then (if p == 795747753214021 then some 5209027 else none) else (if p < 802641936384019 then (if p == 799961139970033 then some 340477 else none) else (if p == 802641936384019 then some 1893173 else none))) else (if p < 817883542799591 then (if p < 817108938125903 then (if p == 814405532720567 then some 958039 else none) else (if p == 817108938125903 then some 23779477 else none)) else (if p < 841192967224573 then (if p == 817883542799591 then some 3486647 else none) else (if p == 841192967224573 then some 1551919 else none))))))) else (if p < 1151523786428129 then (if p < 1001058945335257 then (if p < 886206371986597 then (if p < 854302261349059 then (if p < 844263869841383 then (if p == 841504824236191 then some 16578007 else none) else (if p < 847411601572391 then (if p == 844263869841383 then some 899179 else none) else (if p == 847411601572391 then some 165533 else none))) else (if p < 878949520693477 then (if p == 854302261349059 then some 14271833 else none) else (if p < 882272660447281 then (if p == 878949520693477 then some 362599 else none) else (if p == 882272660447281 then some 1502929 else none)))) else (if p < 959777269043149 then (if p < 888474529896901 then (if p == 886206371986597 then some 8339819 else none) else (if p < 905777153829127 then (if p == 888474529896901 then some 2186113 else none) else (if p == 905777153829127 then some 111641 else none))) else (if p < 989621971910641 then (if p < 963802472359891 then (if p == 959777269043149 then some 422203 else none) else (if p == 963802472359891 then some 1102523 else none)) else (if p < 996381060709211 then (if p == 989621971910641 then some 1353881 else none) else (if p == 996381060709211 then some 25180973 else none))))) else (if p < 1061710110681043 then (if p < 1042802494406653 then (if p < 1014172523877089 then (if p == 1001058945335257 then some 1751891 else none) else (if p < 1025162713618871 then (if p == 1014172523877089 then some 15139301 else none) else (if p == 1025162713618871 then some 6433253 else none))) else (if p < 1045871172652211 then (if p < 1043324856042493 then (if p == 1042802494406653 then some 4842251 else none) else (if p == 1043324856042493 then some 21599533 else none)) else (if p < 1059505314696929 then (if p == 1045871172652211 then some 6908249 else none) else (if p == 1059505314696929 then some 3547013 else none)))) else (if p < 1077809762009033 then (if p < 1065669377689549 then (if p == 1061710110681043 then some 1007807 else none) else (if p < 1074947752474693 then (if p == 1065669377689549 then some 304709 else none) else (if p == 1074947752474693 then some 221087 else none))) else (if p < 1087370947511281 then (if p < 1079539804514737 then (if p == 1077809762009033 then some 18806747 else none) else (if p == 1079539804514737 then some 616277 else none)) else (if p < 1090711101374431 then (if p == 1087370947511281 then some 1539679 else none) else (if p == 1090711101374431 then some 29647679 else none)))))) else (if p < 1509261812415527 then (if p < 1373275611709409 then (if p < 1261732880262137 then (if p < 1211122709096051 then (if p == 1151523786428129 then some 16337369 else none) else (if p < 1213155977381053 then (if p == 1211122709096051 then some 1519423 else none) else (if p == 1213155977381053 then some 95789 else none))) else (if p < 1271414308295771 then (if p == 1261732880262137 then some 13967087 else none) else (if p < 1363037399961739 then (if p == 1271414308295771 then some 834607 else none) else (if p == 1363037399961739 then some 16199459 else none)))) else (if p < 1433306374188713 then (if p < 1396207310602219 then (if p == 1373275611709409 then some 4037881 else none) else (if p < 1412687305277419 then (if p == 1396207310602219 then some 1689049 else none) else (if p == 1412687305277419 then some 3443159 else none))) else (if p < 1497884001460657 then (if p < 1433450570784227 then (if p == 1433306374188713 then some 12725369 else none) else (if p == 1433450570784227 then some 31512059 else none)) else (if p < 1503594139988207 then (if p == 1497884001460657 then some 1848013 else none) else (if p == 1503594139988207 then some 8323741 else none))))) else (if p < 1564987298390003 then (if p < 1544521938616333 then (if p < 1512913481259181 then (if p == 1509261812415527 then some 8391811 else none) else (if p < 1529644185944807 then (if p == 1512913481259181 then some 2529101 else none) else (if p == 1529644185944807 then some 24645601 else none))) else (if p < 1553587936216051 then (if p < 1552760835142631 then (if p == 1544521938616333 then some 280463 else none) else (if p == 1552760835142631 then some 37077577 else none)) else (if p < 1559816087347423 then (if p == 1553587936216051 then some 571099 else none) else (if p == 1559816087347423 then some 2619209 else none)))) else (if p < 1682390228402167 then (if p < 1576053423997937 then (if p == 1564987298390003 then some 675109 else none) else (if p < 1676454172513777 then (if p == 1576053423997937 then some 77747 else none) else (if p == 1676454172513777 then some 18240689 else none))) else (if p < 1875053478464657 then (if p < 1771029817148531 then (if p == 1682390228402167 then some 6832003 else none) else (if p == 1771029817148531 then some 16711789 else none)) else (if p < 1883907346661363 then (if p == 1875053478464657 then some 16416989 else none) else (if p == 1883907346661363 then some 22406291 else none))))))))) else (if p < 15676696007569393 then (if p < 4395942270124007 then (if p < 2873927779221497 then (if p < 2353533057715379 then (if p < 2070457486409701 then (if p < 1970069286900721 then (if p < 1922585856393173 then (if p == 1908744669568981 then some 211811 else none) else (if p < 1961277548096149 then (if p == 1922585856393173 then some 17121443 else none) else (if p == 1961277548096149 then some 9546917 else none))) else (if p < 2047256291180531 then (if p == 1970069286900721 then some 941557 else none) else (if p < 2050261439262689 then (if p == 2047256291180531 then some 14186567 else none) else (if p == 2050261439262689 then some 610559 else none)))) else (if p < 2180859839938783 then (if p < 2118529003930979 then (if p == 2070457486409701 then some 3585389 else none) else (if p < 2156583523125739 then (if p == 2118529003930979 then some 2420767 else none) else (if p == 2156583523125739 then some 3095327 else none))) else (if p < 2251517285914783 then (if p < 2229706070207041 then (if p == 2180859839938783 then some 1235659 else none) else (if p == 2229706070207041 then some 31332307 else none)) else (if p < 2331800766405059 then (if p == 2251517285914783 then some 565937 else none) else (if p == 2331800766405059 then some 10364941 else none))))) else (if p < 2542242679750637 then (if p < 2453641871708717 then (if p < 2399885565579221 then (if p == 2353533057715379 then some 98251 else none) else (if p < 2422249001189363 then (if p == 2399885565579221 then some 432121 else none) else (if p == 2422249001189363 then some 1859813 else none))) else (if p < 2520073439680487 then (if p < 2457023434227871 then (if p == 2453641871708717 then some 26962171 else none) else (if p == 2457023434227871 then some 16002221 else none)) else (if p < 2524719391804391 then (if p == 2520073439680487 then some 6697841 else none) else (if p == 2524719391804391 then some 580549 else none)))) else (if p < 2730066502148221 then (if p < 2628728022630349 then (if p == 2542242679750637 then some 6763793 else none) else (if p < 2729788787384887 then (if p == 2628728022630349 then some 23975353 else none) else (if p == 2729788787384887 then some 12980573 else none))) else (if p < 2802168076879277 then (if p < 2798152043478137 then (if p == 2730066502148221 then some 7308401 else none) else (if p == 2798152043478137 then some 115303 else none)) else (if p < 2851991142530297 then (if p == 2802168076879277 then some 2781991 else none) else (if p == 2851991142530297 then some 1600727 else none)))))) else (if p < 3358147907950177 then (if p < 3109057826086819 then (if p < 2944175385345991 then (if p < 2917116260255161 then (if p == 2873927779221497 then some 2275219 else none) else (if p < 2932374349599701 then (if p == 2917116260255161 then some 2312881 else none) else (if p == 2932374349599701 then some 978217 else none))) else (if p < 2944423419707377 then (if p == 2944175385345991 then some 11038877 else none) else (if p < 2998682279915827 then (if p == 2944423419707377 then some 593321 else none) else (if p == 2998682279915827 then some 40914449 else none)))) else (if p < 3258361966759903 then (if p < 3128030653550567 then (if p == 3109057826086819 then some 852799 else none) else (if p < 3185294483906539 then (if p == 3128030653550567 then some 3334549 else none) else (if p == 3185294483906539 then some 278459 else none))) else (if p < 3351284970971087 then (if p < 3271310799279161 then (if p == 3258361966759903 then some 267803 else none) else (if p == 3271310799279161 then some 13019683 else none)) else (if p < 3351285073944761 then (if p == 3351284970971087 then some 300191 else none) else (if p == 3351285073944761 then some 33871457 else none))))) else (if p < 3780110159520731 then (if p < 3428404885585859 then (if p < 3364633389432841 then (if p == 3358147907950177 then some 2651639 else none) else (if p < 3412609183354219 then (if p == 3364633389432841 then some 3894923 else none) else (if p == 3412609183354219 then some 220471 else none))) else (if p < 3656947712167933 then (if p < 3543904203833317 then (if p == 3428404885585859 then some 2041469 else none) else (if p == 3543904203833317 then some 886429 else none)) else (if p < 3656975606874103 then (if p == 3656947712167933 then some 21730463 else none) else (if p == 3656975606874103 then some 193013 else none)))) else (if p < 4056690093527009 then (if p < 3831895251460063 then (if p == 3780110159520731 then some 9635449 else none) else (if p < 3964420086552973 then (if p == 3831895251460063 then some 5845097 else none) else (if p == 3964420086552973 then some 17801809 else none))) else (if p < 4116539136540653 then (if p < 4068864195297259 then (if p == 4056690093527009 then some 51968603 else none) else (if p == 4068864195297259 then some 36138547 else none)) else (if p < 4174965798189859 then (if p == 4116539136540653 then some 3194777 else none) else (if p == 4174965798189859 then some 146647 else none))))))) else (if p < 7879796002935793 then (if p < 6654682995294193 then (if p < 5850488362071541 then (if p < 5295247996902961 then (if p < 5046811097026427 then (if p == 4395942270124007 then some 4351547 else none) else (if p < 5096498026829983 then (if p == 5046811097026427 then some 2879003 else none) else (if p == 5096498026829983 then some 815569 else none))) else (if p < 5452187682816619 then (if p == 5295247996902961 then some 16406963 else none) else (if p < 5733530071031771 then (if p == 5452187682816619 then some 9081887 else none) else (if p == 5733530071031771 then some 13789201 else none)))) else (if p < 6440774387725477 then (if p < 5949812137172947 then (if p == 5850488362071541 then some 3209641 else none) else (if p < 6213551327802859 then (if p == 5949812137172947 then some 3293299 else none) else (if p == 6213551327802859 then some 551909 else none))) else (if p < 6517559158067149 then (if p < 6479240056708057 then (if p == 6440774387725477 then some 1339669 else none) else (if p == 6479240056708057 then some 47582279 else none)) else (if p < 6544247507463503 then (if p == 6517559158067149 then some 37763567 else none) else (if p == 6544247507463503 then some 2711747 else none))))) else (if p < 7297952330530273 then (if p < 6808175996018093 then (if p < 6754568364827897 then (if p == 6654682995294193 then some 2636831 else none) else (if p < 6786712772671549 then (if p == 6754568364827897 then some 30868183 else none) else (if p == 6786712772671549 then some 503609 else none))) else (if p < 6815202007475149 then (if p < 6815200391987149 then (if p == 6808175996018093 then some 111779 else none) else (if p == 6815200391987149 then some 26211901 else none)) else (if p < 7196031231321809 then (if p == 6815202007475149 then some 37360171 else none) else (if p == 7196031231321809 then some 34737049 else none)))) else (if p < 7501143871033433 then (if p < 7335710379238981 then (if p == 7297952330530273 then some 24735703 else none) else (if p < 7472448205011407 then (if p == 7335710379238981 then some 622493 else none) else (if p == 7472448205011407 then some 1415467 else none))) else (if p < 7633579505263501 then (if p < 7563254646691819 then (if p == 7501143871033433 then some 38737 else none) else (if p == 7563254646691819 then some 5551831 else none)) else (if p < 7824488142442709 then (if p == 7633579505263501 then some 2859391 else none) else (if p == 7824488142442709 then some 21090439 else none)))))) else (if p < 11344881970037729 then (if p < 10019983281106937 then (if p < 8722100448716233 then (if p < 8357840517245059 then (if p == 7879796002935793 then some 7201153 else none) else (if p < 8621783337664493 then (if p == 8357840517245059 then some 4216297 else none) else (if p == 8621783337664493 then some 394039 else none))) else (if p < 9007128387715063 then (if p == 8722100448716233 then some 6546229 else none) else (if p < 9147866949744619 then (if p == 9007128387715063 then some 24700649 else none) else (if p == 9147866949744619 then some 2153873 else none)))) else (if p < 10151711034455909 then (if p < 10077868797161453 then (if p == 10019983281106937 then some 436871 else none) else (if p < 10094224041357737 then (if p == 10077868797161453 then some 56097089 else none) else (if p == 10094224041357737 then some 10823279 else none))) else (if p < 10977440339693543 then (if p < 10579045605965797 then (if p == 10151711034455909 then some 15869531 else none) else (if p == 10579045605965797 then some 738917 else none)) else (if p < 10992322691350619 then (if p == 10977440339693543 then some 43963861 else none) else (if p == 10992322691350619 then some 102602807 else none))))) else (if p < 13402685741379023 then (if p < 11883697338464821 then (if p < 11407964570121191 then (if p == 11344881970037729 then some 1819603 else none) else (if p < 11476006586023891 then (if p == 11407964570121191 then some 8249431 else none) else (if p == 11476006586023891 then some 89666597 else none))) else (if p < 12206591083806689 then (if p < 12182053241347091 then (if p == 11883697338464821 then some 46702433 else none) else (if p == 12182053241347091 then some 2383291 else none)) else (if p < 12952856216379257 then (if p == 12206591083806689 then some 4489279 else none) else (if p == 12952856216379257 then some 79825117 else none)))) else (if p < 15129134812591819 then (if p < 14812202263893491 then (if p == 13402685741379023 then some 580001 else none) else (if p < 15118623722839157 then (if p == 14812202263893491 then some 40782697 else none) else (if p == 15118623722839157 then some 283097 else none))) else (if p < 15286768280101607 then (if p < 15210703989243871 then (if p == 15129134812591819 then some 3727847 else none) else (if p == 15210703989243871 then some 112690477 else none)) else (if p < 15289489923244457 then (if p == 15286768280101607 then some 4823677 else none) else (if p == 15289489923244457 then some 13805219 else none)))))))) else (if p < 142988158894587871 then (if p < 40376953189957583 then (if p < 21870954574802917 then (if p < 18151811152060367 then (if p < 16509190713376723 then (if p < 15762444614081521 then (if p == 15676696007569393 then some 31204549 else none) else (if p < 16456390230933467 then (if p == 15762444614081521 then some 10256089 else none) else (if p == 16456390230933467 then some 17379827 else none))) else (if p < 16822703716756361 then (if p == 16509190713376723 then some 3333433 else none) else (if p < 17251853165445739 then (if p == 16822703716756361 then some 8133947 else none) else (if p == 17251853165445739 then some 176419 else none)))) else (if p < 20125307289438163 then (if p < 19559076056039543 then (if p == 18151811152060367 then some 457661 else none) else (if p < 19905344533184503 then (if p == 19559076056039543 then some 7215209 else none) else (if p == 19905344533184503 then some 1631051 else none))) else (if p < 20545433797525633 then (if p < 20156953081675763 then (if p == 20125307289438163 then some 532373 else none) else (if p == 20156953081675763 then some 838633 else none)) else (if p < 21640794006240139 then (if p == 20545433797525633 then some 184007 else none) else (if p == 21640794006240139 then some 435889 else none))))) else (if p < 30939827687325671 then (if p < 24687003773155819 then (if p < 21941812189986791 then (if p == 21870954574802917 then some 8063053 else none) else (if p < 23553189429834721 then (if p == 21941812189986791 then some 508919 else none) else (if p == 23553189429834721 then some 115807 else none))) else (if p < 27117047983521767 then (if p < 25877779748168609 then (if p == 24687003773155819 then some 73035647 else none) else (if p == 25877779748168609 then some 50618363 else none)) else (if p < 30462028616409853 then (if p == 27117047983521767 then some 28991021 else none) else (if p == 30462028616409853 then some 950671 else none)))) else (if p < 36024261533433847 then (if p < 33596877529354219 then (if p == 30939827687325671 then some 56329727 else none) else (if p < 35166642011937803 then (if p == 33596877529354219 then some 12030913 else none) else (if p == 35166642011937803 then some 10668277 else none))) else (if p < 37954076963980627 then (if p < 37211002960481321 then (if p == 36024261533433847 then some 164888509 else none) else (if p == 37211002960481321 then some 26462939 else none)) else (if p < 38397352399336939 then (if p == 37954076963980627 then some 7569343 else none) else (if p == 38397352399336939 then some 2469497 else none)))))) else (if p < 65368948593131489 then (if p < 48305188863248071 then (if p < 43681272954462181 then (if p < 40377262426816487 then (if p == 40376953189957583 then some 31191467 else none) else (if p < 43612239460925419 then (if p == 40377262426816487 then some 30067987 else none) else (if p == 43612239460925419 then some 3853097 else none))) else (if p < 43960788902707409 then (if p == 43681272954462181 then some 37218149 else none) else (if p < 47106648435947953 then (if p == 43960788902707409 then some 125292107 else none) else (if p == 47106648435947953 then some 12870103 else none)))) else (if p < 50965112726487019 then (if p < 49372252271933419 then (if p == 48305188863248071 then some 180294161 else none) else (if p < 49763361332961259 then (if p == 49372252271933419 then some 137243801 else none) else (if p == 49763361332961259 then some 137638027 else none))) else (if p < 54042664027079417 then (if p < 53761309581222007 then (if p == 50965112726487019 then some 4358539 else none) else (if p == 53761309581222007 then some 1647469 else none)) else (if p < 57596028599005409 then (if p == 54042664027079417 then some 511633 else none) else (if p == 57596028599005409 then some 1070491 else none))))) else (if p < 91736939539466747 then (if p < 77511862917267431 then (if p < 68251662553705549 then (if p == 65368948593131489 then some 187897 else none) else (if p < 70660209246928853 then (if p == 68251662553705549 then some 84569993 else none) else (if p == 70660209246928853 then some 8150011 else none))) else (if p < 80012353902452723 then (if p < 79691927141310943 then (if p == 77511862917267431 then some 10843919 else none) else (if p == 79691927141310943 then some 11823443 else none)) else (if p < 90722643828498377 then (if p == 80012353902452723 then some 89852071 else none) else (if p == 90722643828498377 then some 4190033 else none)))) else (if p < 95878117369839601 then (if p < 91755565837483987 then (if p == 91736939539466747 then some 2587129 else none) else (if p < 91766855361888211 then (if p == 91755565837483987 then some 684337 else none) else (if p == 91766855361888211 then some 154830983 else none))) else (if p < 107672339282166751 then (if p < 96053404521988063 then (if p == 95878117369839601 then some 151492853 else none) else (if p == 96053404521988063 then some 271433047 else none)) else (if p < 121141992068688347 then (if p == 107672339282166751 then some 248715521 else none) else (if p == 121141992068688347 then some 4854827 else none))))))) else (if p < 900382017647017957 then (if p < 365544343396918247 then (if p < 180142092628794859 then (if p < 151302867847423541 then (if p < 142989015405035581 then (if p == 142988158894587871 then some 4228993 else none) else (if p < 143817188400664561 then (if p == 142989015405035581 then some 18564163 else none) else (if p == 143817188400664561 then some 76972487 else none))) else (if p < 173360100121980901 then (if p == 151302867847423541 then some 5055473 else none) else (if p < 174620537161508887 then (if p == 173360100121980901 then some 274948841 else none) else (if p == 174620537161508887 then some 1490081 else none)))) else (if p < 279222042895581703 then (if p < 223418998272793549 then (if p == 180142092628794859 then some 1062073 else none) else (if p < 278906517546975223 then (if p == 223418998272793549 then some 20703439 else none) else (if p == 278906517546975223 then some 106397597 else none))) else (if p < 298732703912558543 then (if p < 290479319145551891 then (if p == 279222042895581703 then some 1303411 else none) else (if p == 290479319145551891 then some 11696423 else none)) else (if p < 328724973839450063 then (if p == 298732703912558543 then some 29888107 else none) else (if p == 328724973839450063 then some 37889459 else none))))) else (if p < 722999818054158317 then (if p < 571956061620142327 then (if p < 383512469479358407 then (if p == 365544343396918247 then some 12402151 else none) else (if p < 554726712533192117 then (if p == 383512469479358407 then some 1376729 else none) else (if p == 554726712533192117 then some 361684097 else none))) else (if p < 650180807922548717 then (if p < 646036198841647091 then (if p == 571956061620142327 then some 50457427 else none) else (if p == 646036198841647091 then some 18009133 else none)) else (if p < 690232168126873549 then (if p == 650180807922548717 then some 920753 else none) else (if p == 690232168126873549 then some 435859 else none)))) else (if p < 865750288754430349 then (if p < 828278601752248259 then (if p == 722999818054158317 then some 37108541 else none) else (if p < 836719552640925671 then (if p == 828278601752248259 then some 476403401 else none) else (if p == 836719552640925671 then some 2301757 else none))) else (if p < 868111141789217531 then (if p < 868103065452786923 then (if p == 865750288754430349 then some 178439 else none) else (if p == 868103065452786923 then some 882029 else none)) else (if p < 872568884455014349 then (if p == 868111141789217531 then some 86028343 else none) else (if p == 872568884455014349 then some 778991977 else none)))))) else (if p < 4467552670424498167 then (if p < 1566862924622672857 then (if p < 1125613843599065063 then (if p < 955123257556549607 then (if p == 900382017647017957 then some 687347033 else none) else (if p < 1125355854346945931 then (if p == 955123257556549607 then some 359203049 else none) else (if p == 1125355854346945931 then some 200573 else none))) else (if p < 1315942948868718553 then (if p < 1285333009874059231 then (if p == 1125613843599065063 then some 3085739 else none) else (if p == 1285333009874059231 then some 296793559 else none)) else (if p < 1523723414479568851 then (if p == 1315942948868718553 then some 824956861 else none) else (if p == 1523723414479568851 then some 73707587 else none)))) else (if p < 2323852975291760663 then (if p < 1736222283578435063 then (if p == 1566862924622672857 then some 4577383 else none) else (if p < 2168999454162474953 then (if p == 1736222283578435063 then some 24524021 else none) else (if p == 2168999454162474953 then some 72907 else none))) else (if p < 3459498924102909907 then (if p < 2340459784815331819 then (if p == 2323852975291760663 then some 1179863 else none) else (if p == 2340459784815331819 then some 4366811 else none)) else (if p < 4340515327263934619 then (if p == 3459498924102909907 then some 681564967 else none) else (if p == 4340515327263934619 then some 449147827 else none))))) else (if p < 8893764839126597593 then (if p < 5617114635237851111 then (if p < 4501423417387783727 then (if p == 4467552670424498167 then some 4725659 else none) else (if p < 4688982726445608049 then (if p == 4501423417387783727 then some 227743687 else none) else (if p == 4688982726445608049 then some 308183437 else none))) else (if p < 5931482326926999533 then (if p < 5917678688124663533 then (if p == 5617114635237851111 then some 4952071 else none) else (if p == 5917678688124663533 then some 81842549 else none)) else (if p < 6085143594596744521 then (if p == 5931482326926999533 then some 442531 else none) else (if p == 6085143594596744521 then some 276449 else none)))) else (if p < 22288834873217089487 then (if p < 10051993508455120877 then (if p == 8893764839126597593 then some 879493 else none) else (if p < 13106600815554985927 then (if p == 10051993508455120877 then some 1091988893 else none) else (if p == 13106600815554985927 then some 1694912959 else none))) else (if p < 146420751809115848671 then (if p < 25074939232369225673 then (if p == 22288834873217089487 then some 111901499 else none) else (if p == 25074939232369225673 then some 215480141 else none)) else (if p < 187637235997313335253 then (if p == 146420751809115848671 then some 5392027 else none) else (if p == 187637235997313335253 then some 5792299 else none)))))))))))

def findHint (p : Nat) := baseHint p

def frequencies : ℕ → ℕ
  | 0 => 0x10007af3d31e68f1277b3b99d84e9e71d38bdc2ee0e70037c1bbcdc66bbb58dab0d4a69b3469a04ce864a31d98c4c5b622b0f184cc0a5d62e7970cb705af2d11668b12565ab1156cab154aa9dd49aa3b4e9a72137a9a74c4a5e52ca94f48123dd1d28e046722f114c890416207900c7f03ec1ef0f387843a59d08e6471e37b1b80da46c032818f8c5461d2ff97bcbaa5bb2bd15a8ab45512a5151ca665152511284916480233112885c4141ce8e346f63781b00d5468232f1560a484dc26112188543ea1cb0a204882240f80730338158088043821810a084041820810208003f81f80fa07c03d81e80f207803b81d80ea07403981c80e207003781b80da06c03581a80d206803381980ca06403181880c206002f81780ba05c02d81680b205802b81580aa05402981480a2050027813809a04c0258128092048023811808a044021810808204001f80f807a03c01d80e807203801b80d806a03401980c806203001680b005602a01480a004e026011808804202000f807803a01c00d806803201800b805802a014007803801a00c0058028012008003801800a0040018008002000
  | 1 => 0x10007cdbe35efaf707afbd39e72f2076f3b49d8aeb9754ba69d10e7871db8c9c4ae1a704b7edbcedd36c63611aead696ab3515a60d196683311970cad64eb23d8f8c65610b061816c005f8af8979ebbb5be2dcd6cab5a5a4ace964ab13568ab19572aac550aa454f6a66514288942aa0d4fe27b93b49c64c425f92e09644aa251d26a92146b23211728ad44e22410f0865413a07101a8013f89f8cfa27bc3bd9dc8ec875a3a59ce8e5271536b1b30d7c6ad34f1a3ccf466630397e0bcc5d52de96a0b1c57328593f09d24d826092a891846a234119c8cc465232118c8c4461230117c8bc45d22e116c8b445922c115c8ac45522a114c8a4451228113c89c44d226112c894449224111c88c445222110c88444122010fc87c43d21e10ec87443921b90d886a43421990c886243021790b885a42c21590a8852428213909884a424211908884242020f107483841b20d106483041720b1054828413209104482040f207103481840b2051024810407202100c8023ff1fe8fec7f23f71f88fb47d23e41ee0f5879a3c11d70e7c71a37a1af0cf86282e615909e44701eb0c4844c124000
  | 2 => 0x10007d2be69f14f7e7b4bd5de84f2c772bb71d9eec475a3aa5d30e86725b90dc74e31710b83dbf4de86d7b695b32d8e6bd35a5aa0d3967cb3b99c2cd8665b2ed950c9562db14988cc3b616b079810bf45df2ed9750b9e5c82e0d6deb5b5942c81628b0b57eabb95b4ac7547aa154f8a7052fa94947ca284f8a7a13b69d34e2a6dd34498b4a6a51126e92a48d24311f08e54532279122884439a1850988343fc9fc4fd07dd3e71f08f5e79e3b31d74ea474639c1ca4e286fe35b9aacd3a69133e199cc9c6362ee1734b745a92c915e0ab253a29b94d8a6a53429994c8a6253029794b8a5a52c29594a8a525282939498a4a5242919488a4252028f9478a3a51c28d9468a3251828b9458a2a5142899448a225102879438a1a50c2859428a125082831414a085032811404a004ff27f13f49f84fb27d13e49f04f727b13d49e84f327913c49e04ef27613ac9d44e9274139c9cc4e527113849c04df26f13749b84db26c135c9ac4d526a134c9a44d126713349984ca26493189844be25b92c89584a524f125891247b235115487e4272040f947783881a60c105662530ed0540166000
  | _ => 0x10007ed3f05f54f917bd3d99ea2f3c7933c4de00eec76bbb11d64e9e74539d5cc4e4e71d389dc28e006f63761b86db06cf3629aeed626a6b4e9a4cd1167eb3ad9b0cc4657b271910c7462fb131870c24607afed7cebd35dfaeb1732b875ba2d8169cb395932c495faae35662ae1544a8c53b298949ca3b513a84d3fe9ea4eba71136499e4c5a5dd2c695149e24992228fc473a34517c8ab44c22110de858421a0bd0388083f89f78f947b43cf9e28eee7643a79cf0e5071437f9bacdac6c13561a5cd0666f32d191cc6461b30217c0bb05ba2db16ccb605ae2d616a8b4e5a42d0967cb3859a2cc1654b2458f2c69628b0e5852c19600afc57c2bc95d8ae65712b715acad05642b01574ab45572aa1544a9a54a2a3150ca7e53c29c14d4a6452d2951498a4451e28c9454a2250e2851418a044fe27d13d49e24ec27213809b24d226693209844bb25b12c495a4a724f126092448c24291f88f0471235118c8ba456227912087e438217109883c4152040ff47e63e81ef0f5078e3ba1d58e7471e3811b80d8069833b1930c485f82e51658ac452427212588843dc1ae0a98378002000

def freq (tab i : ℕ) := (tab >>> (13*i))%8192
def locate (tab k : ℕ) : ℕ → ℕ → ℕ
  | 0,b => b
  | n+1,b => let v := b+2^n; locate tab k n (if freq tab v ≤ k then v else b)
def bytes : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_,out => out
  | n+1,x,a,i,out =>
    let k := x%4096
    let t := frequencies a
    let b := locate t k 8 0
    let c := freq t b
    let f := freq t (b+1)-c
    bytes n (x/4096*f+k-c) (if b==0 then 0 else if b<8 then 1 else if b<128 then 2 else 3) (i+8) (out+(b <<< i))

def seedCells (w : Nat) : Nat → Nat → Nat → List Nat → Nat × List Nat
  | 0,_,src,acc => (src,acc)
  | k+1,i,src,acc =>
    let p := (w <<< i)-1
    match findHint p with
    | some f => seedCells w k (i+1) src (if f==0 then p::acc else acc)
    | none => let (f,z) := word 12 src; seedCells w k (i+1) z (if f==0 then p::acc else acc)
def seedRows : Nat → Nat → Nat → List Nat → List Nat
  | 0,_,_,acc => acc
  | k+1,last,src,acc =>
    let (v,src) := word 32 src
    let d := v/8
    let w := if last==0 then d else last+2*d
    let (n,src) := if v%8==7 then let (u,r) := word 3 src; (u+8,r) else (v%8+1,src)
    let (z,more) := seedCells w n 1 src acc
    seedRows k w z more
def divisors (p : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,j =>
    let v := 2*j*p-1
    let g := Nat.gcd v 2305567963945518424753102147331756070
    let f := if JumpBook.good v g && g<2^48 then g else (extraJump v).getD ((findHint v).getD 0)
    if JumpBook.good v f then f::divisors p n (j+1) else []
def tree (ps : Array Nat) : Nat → Nat → Nat → JumpBook.Tree
  | 0,_,_ => .nil
  | d+1,l,h => if h≤l then .nil else
    let m := (l+h)/2
    let p := ps[m]?.getD 0
    let fs := divisors p 30 1
    .node p (fs.length+1) (fs.foldr (fun f z => f+(z <<< 48)) 0) (tree ps d l m) (tree ps d (m+1) h)

def v0 : Nat := 0x28d10079f0301989f0736b71a07e71747870b1dd7012dd730c61928c71813df1b04c70702c72230cf3ff60717d71001af1c01ff20b8650d06f71f25f70a1af75d1a02870803fcf4e502cacaef2290e1224c9f1410f7780fad140aaf2309e701b3d4b51b98872302a70f09a701fa23f01406870e8002f01a019f07a948078202a964dd8d2202a7160fcf1211a701c8ffc31f27225f17dabbb52907870d018f1c1f1b01df1608ef1404bf14d110811c04f704b1c4b71f06a7190d8f1f01af1b08df068a2a6c07f912b11903c701821f7f13b6ef19088f26e4cf1507bf02e82a0001a71b058f1402bf1e2702c203fa06f204c104adf51d06f70f01ff10b23b29371d01f701f261caeb2327019301b303b91203f701f30b7b2302df01a402ef81e111e29f2401af126f04e42c4d05ac3d1302bf02bc1757170f029d0a77196f1c84ed1f019f7631c5ab2901ff000f2a474d0057240f01772c17010f011f254f01cb8581292f050f5caefdc93b0f
def q0 : List Nat := eval% seedRows 128 0 v0 []
def v1 : Nat := 0x901d8ff59a2e31f50a70c0cb70e13f7229fbb1b028bbf0401d70c7f1245e706068e8f1102dadf1406e70c01af1247a71201af0e02fa87037f0401ff870f13b70287bac31b27970220c714ae951401df970ad201f2ba0801f08f1757970d01af0c44bf04ccce0301a7d70f01971303870f1e871c01e2f70507e70a14b70396bf89177f0e02b9b71ed81883a52103cf1a37971401f70e01b0d701e1e101019197080bbf1b02a1f70ec20f0caf1036e71be4df190199e70602c2af172b9704da130192bf18f3000edf1201fadf0a02cdaf0a370380c1b71728af0601bedf047bff0a02ef061da709028fdf2301eca71002d71565a70601dad71411a72371bf000fcf1621ff140189bf161f1801df121bb70835ef0021cf69f6a71172ff0f47bf100198ef1803a70608ff175b870db80b370a02bf0a15ff4c0b3af7124b870603e71b13af4bcd0702abd72673df1101f7123dc751a357da171fdf0a19af1418e735167f1710970619af0a0187ff0b49af1d67190f871b46af191f1529bf0301ba9f1213df1326ef164f150bd71e821a23bf1703871809ff0601870a24f70197c11438bf13f6bd
def q1 : List Nat := eval% seedRows 128 0 v1 []
def v2 : Nat := 0xe0be6df780508bf0f07f6b73af01413f718029ec70b03ff0f0ee5ff0c35f70c60df1202a19715048fbf0d11f70d02d4bf0e1bb707ce811201f1f704c50301979712029d871313df73c28913e6f51406aab7053ea7000d9fe7120cb71025ff11a0bb174e971f03ff12eccd180184ff1403ff0d1fe70857af1b0582870a068f025f21fe055db71470ff0186fc0e17ef0d0ab1ff0703cf0205c4e71cda06ed91053704cb8e0f26ef0e7dbf07f7f00418870620bf0b13f70c2fd722dfaf0e6dcf0405cf9f113709e51001c38701058f03d8c61801c2ef1602d70b02f6af0e35cf18028f15019bd701ae0520a70e23ef13049a970101f70f7f0025ff0193b1bb1765cf4dc50906cbf70d0583971d01a8871303ff150488970d01a1a70205f4b70384f16db10601bf01819a46c81003cec703e6980612a70d329f10039fb7115fd73ee3150eef0f0ddf0f78ff7d1201af084bcf050ce7137be70103a3a70211bf048e9102d0ce1440f724f8a521028f019fddeb1942b70902fec7103d971802ef117d8f1104b9a7150796e70302a4c70d03c8a707018a9f0108e70904b7130b9f0f559f02eef0081f0102d1f7167f1301c493bf
def q2 : List Nat := eval% seedRows 128 0 v2 []
def v3 : Nat := 0x30c9f091abf0d078597001485ff0302d70513f70b0bbfb70b01848700348f08a8cacf1b01d1f71903d28f0191900c03ff0d0183a71010d8e7080edf0401a70307c70d670c28c7111eff0003e6ff0407c71cd7ec0301f70319c39f1210808f1001af0e20a70d34df060ac70f04ba870007df0b02ef0a01af0f0fd6a70a07f99f088d083cff070df6d70192b106370a05af2a90046c9f0d2fef10039faf02e90301a2e714cfcb1103ff0d0df6ef01919420e9f70d0de7cf0a58bf1303bf0cc50e61e70bd8831b03d48702a5e41608bad71111f71904f0af0c04cdf70202b6af0d1e8715049c9f1101af0d0d9d970710ddbf09f4f420b0092fdf0510a71301efef1901fdf70e13f70c01f28f140a949f43960601acef1830871803f7bf110efbff028d850603eed70a06c887049986091cf70117abef0651a71601f7a70001b6c70a0ebe8728e8013aaf050187cf1103bfb70e09cdd70926d7041eff1102d2bf219c050795bf120388a70b05eed7142d97003c871649ff1b01def7030ed7007f15429f0b03ff0e0884bf73c40403e70b14d7073f8f1223ef0f01a1b77d0101a0870e98830e0cb4a75ef80c77150cdbf71a0ad1a70505959dcf
def q3 : List Nat := eval% seedRows 128 0 v3 []
def v4 : Nat := 0x83098ff045d870501ffff0501f7e7038bb241d9db207f0b1e870f40af18eed11401bedf170da587145fa7123f80e70106f9df0ed8a60a17ef02298ecf02a4930701c0cf35bc050de7870329e0df24ddfe120aa8cf01a2ec2da58d001396b711d101058bff0f1aef0c06def714de06f0a01323a98f02d9960724cf018a9a100bcfd747be091cf9871201af090caaff0d01970a17ccaf0711ff0d01d8a70301ccf737dbe71908919f0e6e8f096ac70b01a4bf0a2a9f0102cfbf14238fdf080cb7f70f34baef032886b7180afed71220acb75fedb71016f70a0187e7140a94df012e8cbf09b403088f0c48cf0a1ed78f46a30438a70f01b4b71205bcaf6aad6dab002fef0286940b03cf0631e70b228bbf0217ffef66e60c01c5c71111ff0d07bbff0404c3c712119eff1209c9a70a1aa726bd1201af1134c70e02a70e08c7870a04c0870a11bf0208d70708f4b70a02d70c1b8497020898f72dccc1151dc71017ff1403d1871a04a6df091987e70c02d1c70f27c29f0485f50f06efff27b4040d8de705f60808ecd705118f06298f1be4ac0b7f001094af0101db870805e99702dd83171dc7df030aaf0a18cf0b51e70a029bdf0f32d71e0383b7010cf8f99f
def q4 : List Nat := eval% seedRows 128 0 v4 []
def v5 : Nat := 0x333dacf012fbf0424ee8f036f8ea747baa40b2dcf0901e1ff051992ef0306eb970f51d5a7002583bf0a0280c70801ecdf0e01b38f0b06c4cf0e028f1031970a01ffcf07fdc39d1c0bc0d70c318702029f4cf302cff308ef8e105cbf11429cff0bbc8e0233b70b01f7c70702b7ef0d14b7bf2fd548b40712ff0733ff0901a6af0338c2df15189bff032cccaf00089ccf0a01909f1030871413c5d70238bf0003839f66fb11478faf2bc204671e9d0c01df0901d2ff0c02bfb71159cf0c35df0e11949704e798077f0d34e70868e49f0211c70923ef06018f06508bcf0d1593df0f40c1af0b28af0114c1b70a22df0807af0467023ebaa700209baf0709871506e7090192bf0032d7044ee711e395012ec70601bfd7032493ff0a05d3970201a48f0c02c4e7120fdedf03a5c608709f0a39f59f0f6bbf057db7051eff100895af0ba32ff38a012fef0c019dc7051f0b02ff8f0601af0b10cf0a05eef70912ade7122190ff0c10a98f05e1a40822af1101d5b7100fbd970901f8d70607bbdf01abce0a42ff160f99970337339b0f2d9f0d49f7083389b702e0dd0d419acf0b06cf28ebc50b2ec70871bf0763e70e0e84a7031ff2b5bf
def q5 : List Nat := eval% seedRows 128 0 v5 []
def v6 : Nat := 0x38bf035aecd70bffe0057cdf02e9013d970602bf095fd7031caf02059ae70a03c6ff0b19dcd70a90e40a08f1cf0b05f3970501cd8acf0e23ef0802c2af0816a89712c4c300748d870e58df112aa68f107f090180ffa70a03e70b78ff0401868f0c24ff0427ad87013eef0116af071f0c54b74db3fe012eedc705418caf0a01f08763fb0033ff1624afef0133cf0190c8070298970322f70348d2cf0f0ad6d70912b70302ebe70b04c38f101cc69702e59b018bd80805e1bf096fe6ff0005ec9f0347d70003c1ff2cb291090fd7010faf00108d8715ca1197d2024fddcf020196e70752970501a2870239870104cbdf060cc2af0a11ef8701189711f1cd113fba8705cca10e18b2ff1085930544bf0227c9df060ed8d70c03ffdf041ef6f7025a87080adf0b46f7050a889f26add60007f73998b4086fe701849bce0053d7970722df05979d871a19df131081871a0ef49f0406d6d7090ab8970f50be870c068f09178703019cff020cef33d903adcb0711ef0223f70909e1a71101971201f70d3cff0d1c970823a71303e71903d8f7111ae397143f870a03ff090182ed8f0202e6970606ad970555df0401ff870d1b93f70b1be70e13f70403ff063aebc19f
def q6 : List Nat := eval% seedRows 128 0 v6 []
def v7 : Nat := 0xe01d9d8af0cc88602b1eb097f030493b70321ae9771d301c4b2f00907af0445d70d17cf030384f70b09a2f70317f8df1002a70f0196cf0e248c8701e1b501a6ebe60d11ff0b3394ef1485bb0c0aeadf0803fe8707029d9f057bff1116af0844a0e70001a6df00248fb70004a2ff0f428fcf0106a9bf0401c9d787367c0a09e8ef0286ecee0201a6deb70358df0b3a87072ba70d02cd870e1f0107ffcf0e1588a71701b7e71b1ee3ff0102fd870407f88f0a14eeff117b870f01a2868f6bfb01fffd0d04c70205a1af0061c70190e947d10d12adaf0c7f2ed5d50f01971678ff0601ff870d26ecb71497de0503ff0e01fa970801fcb8ef0302bfb70006b0df4eb5b9094ecf0402889f0601bca70330870e6786af020189cf00038fd73fb48803049ccf0005e4bf0102ec988f0a5fd70c7dd70209dcdf11299b8f050d9ce70601df0d01a3aecf7d034a8cdf0301c6b70733ff0904c28f11f19d0d32ef0603fff71419b4cf0306b9a70603f5b7020be8970b33cf0001ccb70a018eba9f0bc4b1016aaf09371404f0876fb4e30f309d8f0526d70402cd870171918702018bc5970709d8ef04049087197fc70701d0970a09a6af151bba8f0c01af0003aaff0901d2870219f7060397ef0d019af75ef5eaab
def q7 : List Nat := eval% seedRows 128 0 v7 []
def v8 : Nat := 0x70887a703888e03b2e2840282dbc90003abdf1ec68b0d0196cf050bbf071b87061384e70f5785bf0501c28f14b6ab04118f0702c6cf8f0d01b78f0301fadf00018fe49f087cc70706e7af1007c5d70802b5870c04a1d70a1a99bf0907f2d7173084af0131df03f9fe0b09e3c701a9aa26f8dd0a02b1d797050af39f0802818f5afff617ea049fe1077f01e7d6eb0e0296a700019df70b0bef0f5ebeaf0801a8b70b778f0501aaa7970405f9d70680d301d6f40659cf0a03e3bf060b9d970d0dbfa7085fd708718f01a7f29d2afeaf132fa7061285df102ecaef030dc4c70e01cfe7057f0001d8ff007f0201adbf00489f06b9f868d30d01f6b70b02c7cf0a4ea49f7c01aad301b5e5b318c1f90278ff0a02fdcf0543af01f492060b8c871001b38f014addbf1282ba0c03a38f970001c4ff19b8d10d05a8bf022ee7f723b9800802e6970601e4e7d74297891501a8870c01af0d01fed71153fedf0854b70b028485870501af0501f6cf0c0690970801f7df0846a3f704a2f10a02a2bf0507b79f01a6dc0194f1855aa9b60206cf01818398248511698705609f03abc6060283f70f49df084c85af048ef20001918ab70fefca0905d8bf0606b09f0608b7a70185d3df1568c7090494a7068781bb152db99f0cef9a02cafc010adfaf0603c2870f0199f5dcdf
def q8 : List Nat := eval% seedRows 128 0 v8 []
def v9 : Nat := 0x114db887357e0ae7cb0fa3950e99b100048baf0867970614d7f703d6b3850023ef02ca9001bab20602b097010c95ff0803bff5ff040aaff701acf6076adf04f1038dde0d01db870202a70401fed70a129fe70b01b38f012cc7970a029fbf0f01fddf0f4ae8ff01a1a0128de031e5ec090291f5a70f5c9bbf01ad03bace2ac48b0211f1c70aa4a50702a4df0d01c70a01f5d70c0be0970301f7df0a77f9a70079970c02a3ff0229bf7bfd0b01a5e70ba8d6011eff0282e4013698cf0811bf0aced11105a3ff087efbcf019607b5f508059db70121bb8f02b6b101b38d019590b00289ab0401e1a3ef0505acff0704ebdf0801da8f0c048bc39f02c4fef80902f4870b06b6cf0802f3df09c30b03f6c70c78b7087fc7020dff9f0c0280cf097db70e2792871c3fc4ef0040af97170285ff1173971a02beb3870558870104f5ff0071ef017f0105fa870109bdaf030681ff010c83ff16dab51501f1df087f0504f987060184870b0889970d03f6df0b2bc1af09149dd701fada0626bacf0b13f71002d1af000184ff0103f8fa8f0584c6040dbbbf10c30101c3e70609d6d7001b94d701fdd83cc0b0378bd10708a9cf0701d7e8d7087cb8a70202d5a709afa11da20201e5dfb59f
def q9 : List Nat := eval% seedRows 128 0 v9 []
def v10 : Nat := 0x55d90283de018292e10d01a9af006edf03fdfd070798d70607ecdf072caa8f1103a3a70f0ffcc70e4584f717809363fe0003ff1eeea301a9aa13dc92052fa0b705dfcc0b3fe70f04919f8755a5820209b7010c9f09c9dd06370705ddaf0433870809dfa70003bfb70fcb9a0301a6ec8f06058bb71bc80503d3bf0103cbbbef0808ccbf023bef01bb94ae01a8e60501abff0b01ecbf0b01a9df0c02d3a2af02ee0813f0b70401af080680d70830e29f1102fde7070b81a70b02bdef0740df0b1f87bf140389ff0f5d97d70405ee870ae6e40cd4fd02029bc70291800105e3970507cf9f1408eaef06038d97080285ff0821d297100c870c7aeabf0302d3ff0387ab0802e1a5af35f58a0f049fff0806f5870282cb0a0f97d702dfce080697970a04999f02019482ef03820602facf001dd8ef0508bf05edae050698a7c7042bf7c70101dda7060190870601a48f08f6ee020fd70c598aff4a97f8029fba0403d0e8ff0f06e70e05a1970c01a7fb97028b999d0397990f7f070484cda707649708108edf0401af04019491df0714fe970702a2fbc70a98f603b5cccd0408cbaf09019886f704628f058d040b989720d601d6ba86053e88ff0d87a00201e99f4ad6048fe90a26889f74ed061cd1d70e35ef0a01ffff0702b6a793af
def q10 : List Nat := eval% seedRows 128 0 v10 []
def v11 : Nat := 0xbc18944d1e80503ff11de960319ae970410c09f0603ece704dcc4001bade70502a7071cdf1301f88bff0bd3b20301f3ff16d18d0502cdff01dd0501f3e7056ab9bf0604aeff11bc1180f303fbdef73dc483120abedf128fcf0922f70101f79dc706c58505c6d50706b99f000da2e70a47e8ef02e6910502aa91ef0111ef03b1e6bc0310c703c2c90349c710cebc0103d1e70608a6d2df01f4058eade20601af091391df0801ada71407e70a03fa870301cf870430ff040c80e7061ff9b70e05f7159b9a8d01a0968d1401cda98f0301a9af030ca3d7011fe2871bbead0c06970305e9ff0b4dc1f71403f48f0e04fed8bf0101b7b702fd98cd0c08af0505d2ef05e68b058ee4178fac0002e1a7050c89d70145c68f0d11c7e7070eb7a70907d0c70601f7df08558ef703fe8624b1a90483aa4cef990609caa7080291ff1295810e03ff0817e48f0707bfc2970016b6d710d909f3de188e061fdbc772980443dee701a2b40e10f0870d01dcc0b710bfd50131df04039bd8af0bfe9509c2840401f785f7021890df06c7a20f8ed00406e9fabf048fc3953bfa95070190870601eca70323e9c7100c870803a3df077d84cf0223bcaf0d9ce500029fbf0026c19f042bf70b04f3b9e719e0be0a9b950301caa4bf0a01fadf0037bb8f04ecd20213cdf7070285cf0691d50503a1b081ff
def q11 : List Nat := eval% seedRows 128 0 v11 []
def v12 : Nat := 0x508e8e70dada00eb3a8039e9a0501f6cf1995d10909d9a701f5b80bfdce0a03fbff0c43c88f0f05e6871401ecc9cf0303a1ff5fea0405cdb2df0985fc60a5da050b88cf0313d6f7066cff061eff0922e2af041c8cdf0b01c39787035bd0f70603ff14bbb52ce6f60412b70905ead7080be58f0223c49f060c89e3df029f8c1ad6e6379ac606e9e60304ecd7050fcbff05118f0302c79adf01e8ee00028faf0b01b0af6f9114d204079a8fef1502dfd3d7090880a9df010496b70a06cb87065cd704a8b10308a7071aeabf0102a7cdaf060c874a8e0304fdbfef0a98f20506e2b0d704b1cd0183a10ee095057f0c9dd60102a7ec8f006f8705c7fe03bdb6be72bead23c7aa20d8478bab0013c2bf0416d7ef0f23eac70603fa870501ffff0536b70c0ccd8f0a0190c18f0aafdb0315d8df3bd0fc01049aaf0601bfa72ccca10503ffdf040a96cf0e09c1d70d03ff0806e6fad70004cf870029c49f0505b9ff09059a970812b88f0603efe70506e4977bdcbd0107c720e90184d29804fbae800e90d5040b94cf0703a6ef01bab00188c3970e06d7b70baef5110fff0028b2e71060afcf22b7a509029d9f0903fff708018ac7ef040baaf701fed412ef9f8570cf9711249ba769a5950f03f5b759b1fd10ae8b1001e0a71004c3b70821e700049ec4ef040389ff0a04bae7989f
def q12 : List Nat := eval% seedRows 128 0 v12 []
def v13 : Nat := 0x77bd2e98eb0101fdc706eda109019ea6cf0d218714109f870d37bdff0a028cbaef028dfc0a10cf0101a99cdf1785ed1007fc870a27d4870e0fb3e7f70bec13ab020180bf06b4c33b88050bf7b735bbe62e97ad076eafcf0b8d0a1b80870602a70531df32d3fd0f01dcc4df01d987b133cc18a5de0602a3ff0a86a60306e4e79f489d0603f2a4ff08eb24bdac0681e50504c3b701a4b903f28fc90a8bf3c803e4088acdb803abd868fcce052dcf3bf2c70e27e99f0a4fc2970001f6dea70158fdc70ceadc0802a702fca1044a8e9f0302a70105e1c70b09e1dfbf47faee000398bea7019efcb10101beaf0a03b88f0439948f0a04ba8f019a8e017dc7ff0720a6cf0c01be95d7001382af278e8e11f4bb021db0af0b58b4f7071885d70609a5d4f721fec0030ed718b10206989f06b7f00530b70037080bd70686ce0518ecb70707d0af0609b4c702e2bbd202ccd50467970eb9f3047f0144bf0404acc7030190e7060eecaf1ed9880006eb82870301d58742a5f70903b0870e60e701fffd0903f3af0d0994ef0202f5f39f0502d6cf0c03db970502eaa70605acae972fe8a659cd0311e28f082d928720a3f54aa0910d15cdbf0b069be704bf8d1401e7871005fd870c7ecf0a3b96af03bcfd1305f08f0a01babd8f188d030bd9ff0605f08f0509df9f0505f8c7ffbf
def q13 : List Nat := eval% seedRows 128 0 v13 []
def v14 : Nat := 0x68da9080fc0970510df97062598ef0504c49cff0203870201a6df0509b6b70410db9f0405ee9f34a3ad0ab5c6098c969432d7fc0dcbbcd4020887ef0304fb9baf03038f9f010cebd71ffd960008d39fb73c94e11292ee6ab3b4080ec6d70221d68f6cadd50807b2bf0e03d9bf0680800303fff70804ecd70602cafabf072bbfa74180ae2fd12f88cd13cf9b0102e2cf0297b60b52e2df2fb2a40605ff050eaae4bf010b83ef2ec7da0305f707d9d10103f1d7028997c402c3f6d809c1b1e51be39e060198bf019cce029cbe05baa1090992ef03b3f603b1a80306eea70306ff1ff66ed64ae6ad020efbff0501aea1af2cdcd90c07b4e71202a2e7bf03fd0fe88e60fea50301acaeaf0604808f4fabbb180dca970182d8f11108beffe70502f0fce705e9618d8e56f3e412dff3060bee8f05f08d012cef8f16be8f0508daaf0417d1f71ae9a905049ea0ff0048b5d700059fa701d8ebd540b4b50608ba8f0503e681af0cf5e40508c98f010fcabf0401abff00049fff0702d70b14e78f02018fe7c705cca01ee3b40b99dda43adaa4030394a70488cbb90cb7b2f20aaa85e60518c9af0a01af14038f870617c70507f3ff07f9f509fde80003c0cfff2482bb02d2d618e3850c3fb5ef0f82f50b0bd8c71201a2e9f7110a809ca7040587d70b98dc06ffc607e3c18089
def q14 : List Nat := eval% seedRows 128 0 v14 []
def v15 : Nat := 0x27afbe1090f90703a7d72ce2860c04ef0a1fb8970801b1cf970744a70c370412d4e70739f2cf0902f2dbff0ddca914f0ea2be0729b840301fadf0338d48f22f601b0d39d0cbf8613c0cb06128ba70239b70503fff7040898af0810a1e0df0bcb90090188e8cf34c1be0195ffea0c9a033f87067f020bf2f70da7bc07688f040be3c70917e8b7060c978f1db5810605d7e79f0cf5e40512ef9f0ffb9e0401f7f74daeba000de1f4bf059dfb3e84e704d3fb170ca1b7010490e70206cdd70805f4dfa70204b2af0705a3ff04059ae702029de70c0fff05019c87070ad0958f0632baf75fb48a0a01a68d970501d0970512e4df090b9b970b0fffc70311fcef0d7e92ef49dcdf1235e70c02f4bed70605f5e71dd49429a1bc1fccb0080ceaaf040dc8a7060ea70410f19724dc880d3bd70b11c08f07a18a0333ff15fbb308018f908f100fff0c11b28f0d03dba1ff0cf2e4f4070a96b70a07d5b70417bbcf04dded020ca7ff0801b9ef060a83a70901f7df0364aba70e47d0870d0bf28f0303edc0a708d7a45fa50104e6a70623adaf0003ff1ed98b0199f090000bd38f1897cdde46b2d95eaad802b0be0694a50402eb9f2af28303e1bdfd01abf5e415fb01ee9306e9e10909abc70c9ac30213e2e58f0b1080b0af0c28af000ab4fed6df
def q15 : List Nat := eval% seedRows 128 0 v15 []
def v16 : Nat := 0x83bff8f0218e5d71102d75db3c90adf911011ffef0707e5cba703fe01c316bdfb060adf0d24f8e70602b1bc9f15f5ab0d87a405018fa7003cb7c708fbdd81060e84b9c72f9df818c5c807ee900207f7af07e8caaa0111b9af0337efbf18a5d6f113fcc6aa4ce5a930b88d1090840411cee70302a097030ec0a70f8fcd0803f7bf060883df0103c4f5971003fcabff0501a59f081da2c70917e08f060196e68f0702b6c8ff0b0f84f70a13faa5b7000292af03c1ba0296e18f0b218087011f8ec726c0fb03018c8f69aabd01fade0506f2af021798f7051284cf005ea4ef01b5aae1070fb7af0201e8df080ec08f0a7bff0a20c3a7063edfe7070ffbff020481f1d70afaaa34b40bbca804999d01fad902b1efd204b89d0620b59f6dbfee071ee1aa8f0107e6d71ce8c5070182d39f2dda0182dc0ea659b8bb003ff70201c9f5cf021da70fa5ae05a6fe0205b58706caec00079a91af011fac97010684f70cf2b405109af701de0cf6c78347d511fc000dd1ef023980ef06d8d9f3018ceafb50e1be14d1aa0bc4e3000adf15b1f21186dc32c1e42aaca6b50183fbcc17e48c000a9dbf01aff1de060e9ab7061780df0a1b89b704059cc9ef02018ec1f735c6ec0912888f018fdfe40205d6d7071afdf9af0c98910202c0ff8f0106b99f040b81bf0ecef6031ce9ef070d858584bf
def q16 : List Nat := eval% seedRows 128 0 v16 []
def v17 : Nat := 0x30a9b858713eb9222deca09b4851cc2cadb1415e9ff040b95df0d05b6d697000589a8cf00209eff8730b30550d714bcaa09b9b30307c9b70604a18f0701af0301a1a7071efdd70016ebc7064aa9cf1edafd0608e9e7ff021d8f15a08b0001af15958201a9ac7f9bed001e95cf021291d5df1bedbdab133c87040d90870506e687040199cf080887ef0334d3f70307dbb7030c978f2696be08e6d2b607fff81deec929ddae33ce38a195000dad8aa70504e895af0224d3bf034def01d4dee40761b9bf0759c4ff060190fbd7060d8bef3eb9cc0f0a8f06e3cd0dacd70e04c1facf7ffd8837da73d5b50697c53e98a303a9ee43e4e504acb9fb0d15a5af0148e701b2b2f50428e68f0626babf0c1bb3f2870401b3d8c70611efd71ce98fc60fa79a0b9baa0bd4dd3583ac7d02e8c90207edff0784bb04088f0a03ff0a08c2f713e1ce03c7ea0a0ea38701a1d1f30413caf70802dbeee72ca5db0721e9870c04b2b4a70186e327cff50301ae90df010bee8f0402dad6d70e068087110c87060c81df10b9b8a40e06e2a5e70294a6d20152cacf0105f08f53d78b0611c5df07f08d042ee1cf0244bf10d4a20a13d8870511b6af0902a70d11cedf0a5b91c70307c8e6af0501a6df0212a2af030fb09f12b98001f3fd29e9036ca8c70303b080ff11888208118f11bbdce58a
def q17 : List Nat := eval% seedRows 128 0 v17 []
def v18 : Nat := 0xdb989040b839f02019db99f04e126e0b911c10198b7fd0702e3849f0d019cb7087ee3cf111ae5ff27aacf0805cfabd71d81d01891a3359de224d1b568dbe848a8990103f5b700728aef02dfb4a90133cf08019bd7031897ef0c0199e7050bd8d70333f2e702188b8f0520d0f2cf12f5990cca8a02f1abf302059ff70592b80199f091018894a918c5f91adbbd0401c3870619c7970acbd523b9950624c59f050e9aff2091b63386fa05b2aa9c05d5a8d01896dd57ce9d1cc5b4a1070bffef01e9f6b30e0da58701019df707819c0202fedf0301a9970706f8b703fff5050bf0de8f01dc01a6d953b913cc9d0411a99f0915a8adef01cb9693032c82c70923dc8f1082f10602b4d9f70403d19f0c1584c7040eebb7063084df055f8f0308ead7050f80e71507c0870f11f49f0e01f7d0e70f0680b7d70147df189534c5f501a3e6e50614a4df02089acf022080f7020886ff1eb6d9010388a70039f8ff0429cae746a0c40a028dccef0c07d6bfa736e301b48bb914a9b21892f4e9031ed08f0f90a80602fec7071ee9e727ecb5020186d765a7db58f68d012ea787071887f716bce910f0970c068cd98f28db02dd92f2022ad5a70194c9fe029583a2071eff30b3ceb40278cb9f0191ae43aee3019de8f604c7f3030dea870808bbe70244a70dd1bf0b51cadf03168ebc868f
def q18 : List Nat := eval% seedRows 128 0 v18 []
def v19 : Nat := 0x701ffffe70de3a0a90f05a088b7121ff6ff088793e90b06c3d3f7032f8caf70c2d40203ff12c9ab0350af870003ff02acd78a0404b8ce8728c793e4040ca2c7057adf0befe905d99d0401a9df489d8d73aa409cfe010184ff0301b5e38f0992853982dd2291930301cac8a70602de91df062cc0a70a03feff0f0fb88f031e8387020184870678ff082cc5f70603fff7056e9fa70d1ebe8f0502dce70605c6e3af32c799028995eb16cffb0585fb801373977e010387011de28705029a87309ad10d0db38f0a01bd99af019384023bfdc5b701b2a88202169f871da339b7b501cdd3c40c83f86091036bc3af0247e1870394d3fc469bef0658970196c81c829103fbc915e6b4096a97040995e70101ffff4eacd6061dd1df06e3e6d206e2bbdb02469ea7033eee871a95d5b5005fd4ff19dd83013a9ae7030ce3f3df02b4c98072fe018d810184caa10320eb8715fecb0bcfba0601a6a6970bceaa0868c0ef030bddf8ef2fc5b50851bdaf1186da28fdabe11bec85209cbce4049199c40401bd870419f3871185fe04edc0eb0b029d888f0e06f99d9703b2c7835f92db0811b0f7045cef02b3e9a101098bf70427ade7bf0001b497df01fada338a8c79dd1aa7e205d6970203ade7020ce1f98703df89ec03372fb979f1aa1ecef90714b5cf080c9cf708f7f81a8bb7ebcd
def q19 : List Nat := eval% seedRows 128 0 v19 []
def v20 : Nat := 0x6cbbbb06b0e33465f6ed003c9eb7001e82bf25c4920292c7da01019bd736001ee3b7000fd0a70203ff043be48f0605fc8f074c8d9f0505df0b0195ff0536ddc8cf0a9bb9030395aef70004ecd70411c7cf4da68b2fe6a4021efbe7011eff0608b389a708b6c39a5de7c87ccdd51ebe8e25c2f98c1fa4be50ed8916b5dd13e4990ed39b07f0e30106f2cf03caba0429828716decc0302bfb5b70801fadf022ddfb7040887bf0fe8d40205b7b8ff7caffd0a02a70b21d8df0b049c871010a0af0407b8ec8f1fb2f3019ab0f201f1d317ea03e69d02f8a2e201a6db020ee0cf05d0bb0401d6f70235a6af0205b3daef3887bb1fd7a0fb0298d5fb0519859f0ddbc70a0bb393e702d1ab058fcaa205d8c904e6c459ca9401f9baf40601e3ef7ea2f652930188f50046f2ef028fc302a51efcdd090594ff0501d3c4970c07bbdf000fa0cbdf10bef40123f78724a5940113f6e701bfe3f100078ccb9710b19933fdb80077fd9f0120b8e70322ae9f0fccdcc604329cd70412c3df32b4a133948b2085820822b08f0405aeaac711d796ca35a1c41afae2a00184bb8a6992fa032ad4ff03108dcf0316b8c70fd0b4a601a2d894041dbbe09f138897c328d9aeb10e2abadf042fef7c930a44f9a7012ff7ef065df7870c018fbf034f07208ebddfff
def q20 : List Nat := eval% seedRows 128 0 v20 []
def v21 : Nat := 0x44ef3df0631a9af012df78f1495bb0901c8a70f01b6a7050ea9e71f8d85083ab4b7060de5b48f01f2eda00192d428a301ddc3bd01bed4b90111bcc73b809129d1ac0907bfbf3f9a0285def35df0f3023196ff2fd0860a13b28ab707e2c00dd92cdb8ac2018ae382068fc3a11ddfe30103d1ff0711cc8f074b8fff0282cb42a6a10432cdff0402b981a70b01b38f00018cdddf06029cc5af0fdaaf820001d6af023183a70611c19f018ee0d00202b6faf70605f5e70958eac703fe0278870134aaaf0362d1899f15e3e201cda59b11f7984adac43984c201bfa41c92b804029eb3d702019c8707c09a051de5e70401b3abd701019c87010baa9ddf098abcd231aa11aec10223c49f0186fa04e8de39cdb8981de9b30b3ddbff0d01af19a9b3132be9d70c0ac3dbc7020a92cef701ae0029a9870013c0b70a08ccb0cf37b4e48b28aa30b10b219ff701b3890505d4df0128df15aeaa0316d48f0402ad90870911e6f1af01a9ab041ec5b722df9b080b908f012aadff0202bdd38725c196e11d929d369d868c37a2fe027feeaf4ac4cd0c19a6970023a8d704128580f719cfb215e3e2020ca8af12fcaa0028c70386cc003df49711bad40228ed85c710c1ba0a26e2e72fb901d09102b2e8a3021ae5ff0501fa8fdf2683c10821e8e7080698bf040196d1af1909d6e8e70126c6ef02eedae126c9a9ab9d
def q21 : List Nat := eval% seedRows 128 0 v21 []
def v22 : Nat := 0x391a1e145b1c0029df8b506bdc2cb0331b3d70909b8a70377fe970188b9d40033bca0bf1ac7b2020286c70301df90bf0cc5d904903e96ea0601aa87af0018fa95ef2fb82f8ca9048196d801e682845fdda8011bb738fcd31981f832d8a20f02da92a708199b8da701aac3a15290e8ea61ae3cdff28002a4cdf201eb82c323eb0189ebf105bfe0d20506eea70328fddf061fddef01b0d0e60531b1ff0a04bbc3a73587e4070fcf8fef0304b3a2bf022d9abf01eabc8004ccc0960216d1df06c3cd064edc9ccf0002e58ebf078fc970a9e43399d80401e6870402bcccd711c7e48e05bfbfba04f7b30107bf9d9702d885810401b6ef052aa9d7228ef512a18000048baf02019cd8af01c9e2e90501af0101d5f4a70b4d99df30c5c30405c68be70302b8e708319c870401ccdbf72ce2cd140283f70731909f030bc3aeef0194a8a167bc8333948a00019f8a974be1980743b6ef08ccbf0507fe870266a09706be83bc0285f930def60282834ae5ce041798f70b1dffbf087bc8cf064194fe8704909cd906aa82890002baef01f4e1b203f6dec70b019ca78702018b958f15f6f8ba0277d6cf0a03e70036c6df0101a3d5ff01c2bae90033a98f0eabff0136a1f18f0460e7000f9e9f0623ac871a9cd60013ffcf2bc9af0701bfef0fc0f617d0bdda44ba2a8dde09238e870a2c8ac187003fae9f01a9a2ce0194eca10204e8aacf022f8caf062feb9fc8af
def q22 : List Nat := eval% seedRows 128 0 v22 []
def v23 : Nat := 0x33e7820504e182b74ff202a606e9e6023793ff0906fee73db8aa0056be870302ece7870249818703eebd0ea2fb011eeba0cf053ee4ef0123bbcf03aea2cb0df3edc402d3bfcc0701af1201eecfb728fff1041f99caa76495890247cb971fb8960189b8e509eadc8202c2aa0102bae18f02598395cf3abfb90292e2c406018bd3df0001bafbb70336a38f041f99b8bf01b4f78bcc0801e9cae7208ff60025fddf0739d0d7091cfebf0504fccf063b83c700429eff3efdce027f0603fff7e70009fdeab71c01c0871742bfff101fffff0f0dc5f0a7024c8bc70180ca8019beae017fbc8f0504bb85ff076086c70508d1b1e71f92a265f2c00a41ba8f0e4fffcc870501f0ff169db800109fcf023bf5f73d949118bff8178812e4dc0185a0a90302d5e5ff0001fde7000a9688b70d01e7ff043c8f870340fc870503888f0a3cedf703208b871ef8860402bee087063fa2970a01f7df070ad1cbaf0681f916e9800585f5810011f19f0023b197000af4df04eb00018abf06eee209c4cc8a04018aff0403ff0801ea9f0003ff3cbb8c061bf0f70122ffe713ac0003c8ff073c87c70703998fd77af09cd30201cf9f19d8c80657b8ef1dcfba0395f39c0296e00002a3f09f43cdbc0206a7d4e701dc0d58fadf0301f72495fc0212e7030fd3ef019aa581033a83d7011bd1e70dc6c6db073b86f988af
def q23 : List Nat := eval% seedRows 128 0 v23 []
def v24 : Nat := 0x2c87a70215f0af019383e4002cac870302db88b701a8efcc22fb87eb0001dcaf0201ffff06d6d6064ba9bf011f0252d39704fdcddb0048bbdedf000a9dbf39e18502b8ecf20518a59f25c3899b0691f2d10040b5e4b71aefdb00079fff0134b4b7000bd70201ebf2a77ac8c50821dd9f0225a5a9ef006ba70de4c3042ca9cf0295d9922483ce48f5beaa07eebcb6038192ba034dd9870001e3d6cf0033c8870403f6f0ef050389ff033b9daf0a0e89cf0116d38f072b94df0201edffdf698b950a4dc5871ae59d0c1195b7b7498f860181f7a00199cc05b892b30301adcdcf02f8f3fb0079c28f34b19e0767971bf8816ae1fc33948c0203f396ff0268bf074ac5cf000189f7cf070bf28f016e84b2ff02f3d30005e4ceb74cd4d218cb92708ca10201e8d1971286d8011e9f10e5d28412cb91f0001ca18f4dc08e0001e8d5af1b810fa5b14be28a9875a6a2002189ff33aca61bdedd003b8f04f0a218d5a007a0c401208f080fff0303d1ff0919ed9f14e90198d0ca0142acbf0485c0b3027f4098de011fb58f040ba28cc70a46c7c704229ea70303fdd7038a9b0c19e38f090fc297d754b0ca01b0ccf40182e7dd07ffe20105d2829f0b95a48b1bbaad0e670a04c2d70e2695af41eea5ad0244b49701d793e90147d0870c16f0cfa702c2f0f902c8c103dee9db059de1d146e7e2ac8c
def q24 : List Nat := eval% seedRows 128 0 v24 []
def v25 : Nat := 0x1ed68a0536c6c74dcd99042ecbef000db3a73187cb012f8bf9c7032aa79f093c87af0134c70155938c9f04fccd892bc18508018eb3af33e1ae0126aaaf060beffa8f0860e7c702f0be052febff6edb8a075e94df001fccb70e01bfa70544bdef031e92e70201ed9f043bd3ff027ecf0207def5bf0f59cf0b169ed6a703a7bdd001f7ddd60392d1b67fa0f200038687022c9fbf012f91cf0ded831e810101af40c639fd8918c4e93a8d9b0202b09eef027ec0c7019ddb8630e4f600218adf0208f981a70602f5e7065aeabf011decd7a701a8fa47c5c303909d0318a19f37c79258aca9ce0985f922a9860191c0c8000cbb9adf3dfbd10139c29f027f0202fdcf0208a6e7065ab6b7001cc4af3ff5fe0622889708d2a10233fad7062af48f0410f70205d3c99f01c5860b11f70702e6975af78d29fbf60134978f0435df0505cca70105c1cf9714a7bbd20bbed8a80102c6d5d704edc6ad0302f487025cd187075e818702edfa038295015ae2b70003da81af5cc9e90401f7df0401c1c7a0c7039088de029296cc0105bbf6af0502a7032998970902c1fad7004cfae701168b88a712968cd319dca807e2f90229b4a7021dd49705f08a69abbd0267970d9cff2887e4728ea8ba057acedf0e01abff0a58d5ff0a29a782971026d70557ffaf26d6b107018082dab706088f0501af2e94b90b53a7fab7ef
def q25 : List Nat := eval% seedRows 128 0 v25 []
def v26 : Nat := 0x1298e24780c45a9802a193cb03ce8301cbba8c0304a6dad701b09d800102b796d7019aaffa4dc0880c39d4f7010db7a9ef0419ecef017aa8bf0002cbecd77cc4c639a3bd0319fcd2f7099ff0e802a4d3f103d685860cc6fabb01b0c3d36ab4b10102a8baef0233ff016780a7f7019480eb03a7f09144fac906378bc701b9b6c6032bdf0101e7f2bf70eef1042586daaf0cffb2d201bf87d00103ccfdb702f6ebc301079bba8f3bbe8104f1dcc3358c889601a4a0cbb07ed293d002dbbf91338a8b0103ffdf01a0b1816faaa20ec39c8040bdc90a21aae737b7fe0508f78b8f0870aadf013787df0d1a9dc9af0de0cbd90102cca0ff7cd2b409d2fba90a2ab1d70230dcef05019af9b4af07d9849902b6e1668fca01e191c9071cc2fbf716cec9b813dec8e34fbab14aee020795b1bf44fec20001c4ff02e4ccb035e0d90501fad6df01019ca1a709f1aee00304f087081aa70404e2b9d70a1786ab870122d2b741878901c4e9d333c48905dd960301fcbf8703d5f0a50186a6820135e7020fc3cf0169e19702ddf3ad0be6ecd332b59a67cdc2032483e70141c1ff0102aedcff07018ea396ff0208c691b74a0003acbf036298af70fadc015f98af038acba604efbb820115870029cec0872fd564ceed01b8adea42c2fa001e97d7001cb1b701d187b801e699c50704d2e0ff6cc5d1e223eabc0309efcf05328e87628abbe3b8
def q26 : List Nat := eval% seedRows 128 0 v26 []
def v27 : Nat := 0xab7e70fbdda1cb3a104c2ba61ecd40179f8a703b7da01918de421a9a605f1adf91bdebcb9018cebe404a3bdfa07018babcf4499bd0101898ff7040184d08f013eb1fcbf01b3bfdb0633ff031581af08029292d70001cfb88f13da8ed6014482f5870206bb82c76cbdf0e40101aabf04fce4c01ce291051186df0205d8eda7033de988b70001af67b7f835cbf202e9a5b6fa0601809fa703d9b5e5060482df0331fc870702898706319b870501abff0213af15ddcd0242e58f0833ba970603e0ff041eff053ea1c7022582af0157fcaf0c0280f7050182baff030280f7043e9a9f06bda9e4030184abaf0238d48f15edbf0c14c2ffff0d45fff70a19cd91c701becf802fee039aa5e939c6802af4e502cab3840007f7ddd702d6000dff0301b38f0202c0b70401bdbfcf0013a9bb9713089bdf0790850b77e3af063ec4ff0b019f97ca8729fae407f3a03a86810112ec8765f78e0192b5c00201bcf1cf0115eed755f5a10004c4c7002e85c70105abfbe70205cca7031ded87060196ce8f01c885fb01378f8f10f4ade10505ffa7007a80f7063c8087024280b70a02f3d709058c970974f7ff0904ffff067fe9ef33da990404869ca70479f9e7047fddbf0015e9f88709fceafa5f8a920297c11f8e9823ea01e8ea139785c50285fa060bf08f51a3bf0e728687017c96870407f3ff77818e037e870601f5b6fcef0680cd80778794eea8
def q27 : List Nat := eval% seedRows 128 0 v27 []
def v28 : Nat := 0x50290b7bf01dfe7e0000381b0a7308248dea90191ee90d102a881d24dc08b0df9e8f804ddc2f100049701f798a10bf4cda258dcf10218e1df0601e8e70505bae70046aebf39cf8b3dc8d601039cfed70d01e7d1ef0d21dd8e870396a1a60182889b0cc5ea890687910103aacbff0313d1a70204a581970101cdaf66acee03438fa710d8e302a4abe133948907b2e6a501cf9c037ab3af001adf8f02fdf48901df90960202d0e72cdfcd0201d9dac5c70237019599ea0331e89709dfa509f5b79b0047d707288af703858ab802b7919a01bee9c2067ba2bf021eff20cffdb625ceb0c000038702778f60c5d339d1b203f0f3840195a9f29101b99d80001af78703cde4d426bdeb119cd022ec89012cc2df068bba083da29f16a6a847e6c56c94bc026acfcf44d3b508c6a09801a6c603048487018cfece47c0b245afa20115dd84c70606eea707c0d30526ef0278eaf70a11b78f0147a9cf149fab023de5af0c1f82bb97038c8cc9458ab017b3a10503999bcf5692f3010a849d8f5d9cad15c2e09803029de70ddece082fffef0d57d38f013ddda70203f6f7037d96dedf0693f0820701bea0c70002b6c7f700328681df0c9e97d926ce9204ddfce602c7ba0611e68f04a5a4e3015da19f0905c9edef018d9c950202f59ccf7e8fb3050bdbef02e9c5b94ba48568d50404ccb1c70527dae6ef018cd6a99bea
def q28 : List Nat := eval% seedRows 128 0 v28 []
def v29 : Nat := 0x234e98f0240df0ad6960279a7ef0202fbdf045ad5af020ee9baef0d01b4f0ef0f5da7bf0d20b3d19f0e9cadac0003fe8703dbe3a302b4d6ca06e30205d4ffff7ece8001ceac80089bf305e1f1b10832f38f41c2c00283b9b82c8a0007ec8f6bb6a8010998f4d70060a1e701cf87a80710eafe8f0501b7c58709f658e0d501a58fcf0a03fff7033afacf8710c58e0224f7ef000b8bfdbf04a4b86c9de851f1a401adaadaf10016bac787050686ff0002f4cf0802b48f011c84cf01eec39b69c8ce01c48de30321cbe70032c6a70ba798ae01b38b01d6f10901b4bb8f01c4a2c10701b89ec70607c1a714d3f7082a96ccd706cefce818b7b7b601b6c1b002b580c80afafffe00048703ea8a027f0902858f0202f59df701c396ee0107b2a9df01bedbe102eea4c6fa1b97b8f20f8cf9940402a748e6fe00058ca8872db19adb18c6a7d50be1dfb04e95d074ef8e2eb102ad99d9015d82970298f3e547d0820301e2ed95af0a01a7f8970b01abff07239dedaf0695f0e4029089e82792f0910201a6d8870001a6df0455af52ec8a0a01a990870101fee28ed777eec80001abe8bf01d6f6b30001a79bf750d88a0507b5999f539acd45aaadc877bee004f6b88e0689fff401f3e0034af5af0401a8f7a7019489fa8a034cceff016eebbf3984ea024bc7d3bf0cebff810181c190b90888e00140be970502d7abcf02b8c9900248f6af019fa19bb3bc
def q29 : List Nat := eval% seedRows 128 0 v29 []
def v30 : Nat := 0x7fdb7850006e9e70326b8870102a3ff668e83040185dad710eba80611ebf88f0603ade70001d8baa7089b9a3595eead1ae8bae80360e5a704c384910101c3ca8f01bbc386379ddd0012babbf701db0106eaaf01bdbed402b088a5fe07c2b3c10a9cfcd80003c3989703a9c6ee01b8f88c0a21a5df0001c29f05e7ed073985f98f0290e85590d38a0066adb70706cf000195ef023590a7019bfec0007b82a702ffa2c50402b7808f0505a7bc8f0303b897ff04049efc8f0101ff0501a68f0902b6988f0001c0eadf0801cfadcf14d2d7a80501c4ccb70706b1cfe70b0a939f0c3096cd970058d9970004abbf9f02a5a4ac32c7cc07be8ab4018bd80186efa901abfe3cea01a8e7a0030182ff9f04039985f70dbdbb0101a9af0203f1d4ff03d2a2011689f7b701c3bfb1039c8cb963eb8e034482e701e39fed0203ff5781c706028499c59719e9ddac13d099cd0401d4c0bf030ccb9f03a6eaa00199959d040596c7cf015ee9bdbf0067975c95f4020cf2b70002fea4ef03cccc9806898fc90201dbb5c08f0d0ca1b7025a9cf703ece43aa1ba0221d8f74beffa0a10f3870e42cff70cc7eb77fd9d05038ddf005dcec99701468db70256f6d70076c1af0801a8f2e70801a8fdffa741d20409f7cb97010380fe87010681ff0256c68740c4e603f0f3850ba5d5a608899ff61fd09603019cb1af0576db87000382bfdf043eb9970c0fff0a04adef077bc29f0902fec70601bfa1fa82ff
def q30 : List Nat := eval% seedRows 128 0 v30 []
def v31 : Nat := 0x20e838d8f0101fad8870001fadf02fbf9b5062783b2870e03fff7127e80870a36a285af0402caff06adc6c079e9a8578dbc13ad27f79501a990e60103ea96870208b3c777b7d40eefd9aa05a5bd0001f9a2877cb2d10401c1870023c5f9df0103a3afb70503ff1fb4cf0e43c70502c1a299e75399d9029a9001078703fa830477a9ff0104d5ff01eef49502a6b9cc03e7a5cc6deaca005eb0a700019be8ff088be3cc07b1c1c101fad802eff5b8099287f516daa78908279eff0802c4d08f010befdf0402faec9f0a0afbef0629d7c70401caacdf04088f030a89fbc745d2ef0601f7df0701f3eccf054195b6df06f6a63bd7dc02eee3d423c7dfe40701fdc6b70129ce970601c8c9ef13f68601018595a7046b98c70801f3deaf01088186f70203f2e1af0003dde5d88f0ba4afa80324b0ff01e4c69403edc88b000aea87000be0a9df70d7c00801c5d29f08e8a1a1066dfaaf0101cf9cd717d4e1f86ee7d4050180a5d73fda99018eb3b80102a3cf2fc8c11dce8300078e86ef7ec4bd03fff60033f5a89705e28af80cddfc8801c29ca123c0e0dc04019c8704a7f89624ade4010cf09703debcd64f94f601ce8089dd01bf92a008c58d9c075d9ad70382ea8802b5b8bd0070d7e7c704d282e008888fca0402ebd98f040ee9f706a9c30002e8c2ff5cfbac6ca5f41186d810b8acaa64a1b5f802c9abecd901fab7948a05d7e298020af4df67f2b3042394bf04e0b8c201dad0d7ea98
def q31 : List Nat := eval% seedRows 128 0 v31 []
def v32 : Nat := 0x202a2a5e70901df0607d7bf0403cac0fd87017bcf04af9ffb023ebf0107979bf702b88a8d03ba8ede0801bc94e70140fefd870146db88a702aaf4e602b6c69002bdec85f115beae0cc53f83e149cffe77938b01b794be14d7910005a3b19710b4de81039becf50101eef78711d09e062cc6c1f7082d93f701018289bf077096e709b7fb0746b5b0a703f9a2e43981c67fdecd1ee6db07029fb48f0010f3de970199e29001b1d4fa0191b3c9002b8995af012ba8cf0052b5df0579bcd70601b1a49f70b3ed06028dd1ead7018ed8b20001a8daff1ecc97075b88e8f705caf4c919bf9cdc01b3880a8691f105f5d3f14ef7de03e8e4b85ee7c30ac2db8c0007fff69721e2a00101c481870004f4808f0185deb70902a3870aa5a90331db9f0801c698e70022caaf018bb19d010ca7c8cf0101b08eb776c898c40dc7aa0001cea68701ebd3db7cec880108c8f7019c9db860fa0101bec7020ca2b9a70801a5cfaf01d939c9fbd30307af9ac705a1cb810910e4cf02038ea5bf0005a78fef7ebf90930501808f1eed9d0102949caf0002ba8fc701039de0af000280f3e7029388e423a29cd40004a9fe9705c281f3018b8f87ed0289ab028defdd01e0e7fdfc04e8acf064aef906bf9aa17bead9ad01ebc9e000088cc09f01b7d4e00620d99f0505c9acddff02eed78104b2aaee03028ba9a701cb81dd5394cf0e4dcd8726cefc0673b1df03018fee870501d2cf6bfdc83ed3990707ff060bbbf70772fc9705028682df0b01fdaf0440fadf01b9f9a6020280effa988f
def q32 : List Nat := eval% seedRows 128 0 v32 []
def v33 : Nat := 0x8eed0b901eebbd9010ff6e5970686f6f501f6037f03ee8d0691911dd4950503f7aadf01c6af8811cfe1069ad5a2a4000d9ad29f04a6e8c50194e9d50105e49baf6aeca006138c8e870204c70203f3a59f1f81b00797f9cb02b8b5a60b01a0fa98bf019ceca1000186fcff0ffbfa02a3fd7cd09004d7ff8c0cf09205bba6a803c6dfd7ce0702d7f1970706dbf70544c590ef01f0f8a954ddb9369db60cdcdaa902e4a08150f0d9f80103f88706d9a102019dfeef0301c087073c870403fff702cfa49301a8d08d0103fc8491a70b8b800f01fcdbaf2d828d0a18be8f0282c1be75d89603dbdad5108ea48b0201abff08018ff794ef02d0ccc60106c59aef09bcf6f60102d8f8c70703e9858f4be0029f9ad6d034e7ce01ddb69007fedb9201d9b8e9079cd439adcd0196b5ed9907efacd20293b0ace90302e0a48f06a8dbfa32d005fe8eaa010190b0a5df0303d686af02959a9004999fa8010ecef704e2af900292e785029f8993e002b5fd9504dca7bd1acce6a3000482df0c9392b806a39fa50203a2a0970501d6e3bf060fcbdcef15c5a30b1480cf01eccbbd0904a0df0202b6af05328b870246dabf04e4994cdbb566e3fe0336b7018c8dd60306b3968737bcdd0801fa8f08670a02b497b701fffe01459ea5cf06bd8cb1078cad030a94abb70a88daa100069797ff1286fad103bea2e91192fea60006bd9701f88b8219d5970037ae9f01fbfc8902a9cad50102b3ec98ffbf
def q33 : List Nat := eval% seedRows 128 0 v33 []
def v34 : Nat := 0x4018ab70101a899df005bb6bf06b481d60101ffaf07e4ebae04b8b82bf9a5c608039ffce701a9b4bb08f69b0804facbbf6bed8d0403a9c0bf39c5e106a384ed01fc850104b2a78af7079cd8ae0002c5b1ff20f1e4d510cfb40fa5febd090dab9f080c978f000385e28703a18ff803a2b7e50976c08701bf8ad4a909d5c0e412f7bdb803b2c7bce04dcde40139f0af05019880af0903b197c7010183dbd71bcbb501e1e4950188ac08a3c101bb8cd7dd01ac80881001ada087050397bbff010397bf080688d701a0fc86069ea50202eaa699af01c7d7a80a9c91b5050abeff10d685051af78f870bda89e5003fa0a70502f2e4870304cd9b8f075fd71893dd0105f0a6ff052ef8d7034b91d70302f79f0201bbeef7013ed88f7ec804018ef6cf39acd2061dce90a766d28f0e458df7d713dde9c401a6d808e4899004b5c1a80adde4d008f285ad2bceeb020ca0bf0182a0f114e7b90b06bbe7d704db9d05e4f7b6000190b70107cd8edf0902fae2a701c4aee601a3f09d088dffea7fc5be01bbe4e2004097af1ee2beca0805f287018aecd50d028a870c0481871cf68b0f0bd7970402f58bff0301abe4f71e9ad50d07f9f723e0fd0303fff70274c9d6ff01e1b8d2318acb0bb8aea90cc0d09403eab6880302c9c5ecd708d5e8a02edbe5800002c49def05f485ee04cfdd9e0001f7f7000186d70101a8e3e70302f986f71be8d0032eb9a7089287fe01a0ac0b86aebe0a868f0702e8d2af0eb5a90302fa89e70617ef0404a9a39f01c4fc820c85cef27ca3daf802efdfd5c09c
def q34 : List Nat := eval% seedRows 128 0 v34 []
def v35 : Nat := 0x1fc8001f3e4ad07b9d5fbdd16c8af9b0d80bd04a6a8e007ba88d40015a08f0206bdefbf15e9dc8902bbb5a051fe09e094ad39e5a4e803b69e990301bfffef2bd3c51ebce602e1bd8d09f6dfab011880870b05d1df0196d6e081018e83b40bedc003cecbdb40e1d5db11bfad0503dba2b708cdabaa04a58384248a92019ca5f60101cec0a703acecc6eb01c3bfac04489f01cae9be020aebd8b701bfa602b4d8e901d8eccc99068cf0d80199f0f60889a6a31cc3cdeb02d7d59e06eacfcd07da99b811d4bcd001bc9bb9a10b84ded203abb0c38e01e5d49c891bec8503faafeed00af5a1a80001c4c6a701ade305f6c58002c6e5812c978ad20feefedb2e90fe0355ce8f01eee5dc229bed0701ebbacf21dfdcee03acf4cd01daba9d01a08c9406019d938ecf128bbe022fe9df7de6910988d791038497ae02a1d7b859efdc70daea0501aed9a723c5d6c0090592af06e1d903a0b4ad04eef0e2f801c8c38c11d2b8011a94dae70b06a1cebf03b4dfa8029ec40c8be526fc8e0fbf9d02abfbb26fadde8a5a80879402eec4dc01f6e2d10137c1e5ef01abcc108fd015b4c8ec0403a0bf0ba8a60007af0bbbb4030684f8a70809848706c0b8bd1285cbc10487b4d9078fe7b909ee17e3bf0404f0a2a70380aded2cc485b2026e8f030389fad703158fcf040fe5e4bf065d9ed38f0609cd8f0898a7eb01e2ab99039e8afad1dd
def q35 : List Nat := eval% seedRows 128 0 v35 []
def v36 : Nat := 0x1bdd6800014fea2e70fdcc9bd12e98009a1d7861efcd803aed5800457b4af0804b79ee709029bbfef001485bd97085587e706d4e9850193d2d5e609b98c08c394e2004f93e8e70031acdf01a7f3a60989dafc0302cd91ef01f5a69e02cbc514d4e4c81ed98970f9e88d0ceea7940cdea8e00fbadd0280dcab060487948f087ff70404ac85f70188f5890501f9c4bad70604c993af0189acb50104acb8df67a1ec048b99b50076df000ab499af0044aba1ff06abd48d000294be839719f3d09d07f603b1abaec349ccfb0f96b4b4014bff01c6e9e00291dae8eb66d8a801f6cc0027acd70babd8cd80020581a5a703e28eb301f7eccf0605fdf8bf01ebedf603cafb932efcfc02029b91c766f4a4000491f5bf02ebeeee0282e50a0bfd8701f2f49c1e80ce8b030a89a70207fe870107e4b8f74e8e95d60b66c8c4a72bf37aec12fec6ab0185f88e25fadd0307d8a70301c884e702d3e0e401d9a3cd0bf3d4a019ee8ae605adac0105e5fecf02f2930101c4ff0607c8e751abebac0301f885870404fcf1b89f01a5988804acf6c30be9abc80203add9d70184fe07188af0870306f48fe70149bbf1bf1df2cced120ec6d70af8890303e0f78f2fffa5000fbfff0403e0bc871f84850503b0f18f0501ffff0203e7f70703fff7f70749d6c701acb5dd010e9ca28f0403e9c2870a0ec08f0903f59f970353e9c88f01aced8518b4950293a7f67eaaefc800028fcaaf17ee95fd001edd8703dfa38203ebc8c3fffe
def q36 : List Nat := eval% seedRows 128 0 v36 []
def v37 : Nat := 0x5ba80db07a494b304addcfe0401f087060384ea87021ef3af0202aaf0ec8764f10accdb0006cff4af000f90eacf0298bca304a7989de22095c0f209b3df9502ba928b5e96e1f100018baf0580ae0022c586b7070189d3c702f6a6c90671d2df04ecceb506019897df04dbc90802e29287016ce70402b6af0501fdc5d70731c3b70603fff7000cc8fc970308a70997cff90b05f7e70704e6b69f0305f9ff02b498940197d2c58427c1f0b801fc9efc091784ace714a9f9c001bebae15997e609b9b4f10030c9c70122d6838f0303a2d5ff01c482c301fc8302b1f5d9029fd4e55f90a60709c1ce8f0807f706e6d4dfa43e89c706c19ef60115f6af27e5e3d804eea3f603c2ba05e78eae0302df90b702b7fb0149d58f098bcebc09eea1f60186ec8b95018a9796dd03a0f1dc04e0b0de0204e5c7af0ad3dc9508d5ee9b04d5a68cdc11caabdc11c0ab5feb01bebfe825879c0db3c12785c801f19bd602018187001d8ee70604ac8fd717fb930409e706d1808624bee1dd04879f8d0608e2e8c753c2b2b90606a7c48f0301e2dff7080181c0d587010ba4a78f04dcb6e9048cd2d304c0b2d60104c3b701fad2e521eba98432e1c525eea401dad9ee0204de81f758b4c3d40a02bcd2ff004ba7cf0201afefa70182aab30502c3bf001da0cf03fbf090010488d0bcf70604b9d2a702a1c2ca09d89fc90204bd8cd70203da9e9f60c3a90001b292b9bf0b8b81f327e1e0b80b9ec98d13fe89d86ad5c60b8fc6810705ede0cf04b6b2bedbf8
def q37 : List Nat := eval% seedRows 128 0 v37 []
def v38 : Nat := 0x30b58f0dc3b7070bd9ff1aff9f04f3c586020195f487060bfaff0108f0c8f709089fb0c70005e0ceef0103f48cc74ef7d50101a888ef0405fd87007ccaf7064185ae970a01b7fca0ff02bded8a188c8211cfee8409e58ba80118a7f5cf0224e1af0283ffe3025fe6df03d0ff8c029ad98c0006d0f08f05f5b7ca02f08ae81283b0e40515e5a0e7040680d5af0014eeff01e5998102f8d8b50103fff77eaed802f9c5c63ac9b7dd0b0ff8870e01e2870c05ea97ff030c89df0201f0b9a9d702e88c9d05c5d8bc8b0291d0d10cb3dc6bb8dae302039ec1ef10c59b0108a8aac746b3a501199ce705bfabfc02b5a0bb03aecdf307e2ddec01e385fe0583a8e202c9b0b50302d7e7e724ecbac80bc8a780023f870102aaede8a7020ebaefdf1ed98e2cc896e20fb8be00670108979f090bf2874ad6ac0ddb8fbd0398e28d05f08c0bc19623c496ae0c89eff6901bbe93d410f9cd8d04abf3f325aba1ed02a9bcae1192cd2781dc07c0f6900f85dbf60bf28d0004cfb49702c49cefa504b8c2ed1ad99c06d0c8f40301e0a6ff0bda909910f6fc029ebc8a04c3b50783cb8ea801c1fbdb05059ab3ff0402e6eaff0701adf7e0bf01a287f4a0040586d1d702cdb1c305a8bda50202cfa09f03fff60107fcc4a3ff0301b0bad700028fe0d701a280b54d818870dfae0501af0782fb0029d1af0aa0cd9604039bafa71d86909d029c8fe4e306c4b5840cddcf9612f894ee04ddab90bc0205e1aab701d6f08102e0c3e202e481f7d90480c7fee304fdb7f8fc9a
def q38 : List Nat := eval% seedRows 128 0 v38 []
def v39 : Nat := 0x62c1c79b0005a9948f0702a3ff080184d3d776d9921ec2f6a90101dafd870245c6fc87070fe0870426dbbf0690fcce13a7cb030a9b971ed3e5038af38c05fbe8920001e2d28adf54a0bcbe080298c7158aedf90012e3dbaf44f3fbf5098bbc1483f802cecfe606038cc1e70003d482f70009bcf49fcf05e6e1b109f4c3a411c8b4fb348ab9a21efa8602dddf88ad01c6e5a3cc1ebef8da08d0b4c00122f70a0bd88f05bfbbc304e4f9f31cf8a40c9c0203a5d0f702cddead0613c08cff0fdd9722fa9b8b1181e4de0a03b0df000fd094d70bf28d0158d488b70a0d80d70706bfb70406b2ffd7022dbfcf021999b3b70a06b48d870001b88880bf0102b6acaf1284da03c7d6d21086ea9c09d2bfa52997989e2295f30502d2e9df31c6d00180a5b60cf5d0eb0fc0a1f25edbc7b60102f693d708bcfed60079c6e705b2e2ed0301a09c8706b3d6ec09a5f8d3088cfeabac02cf8cd541e5d1b01cf0feca48af84bc0cfffed00027e8ef11d896d3020ecef70106b0899f02edb3f103c9fce230dca0068d87fe05afc80707e8e8af2284b7ae019195c7e001b591fda80f86c3f206daf7030491f0b70002afb5d71ad8e70006b0feff33948807c8d7da0789c392f2069cb30001fffecf79efa20705a6a7e7038e8dbe0302cff9bf02048990ef03838b8802f591988d59fdb60704848702ceced60503e38aaf01908602d3fdd50315948f0102c09c8f0105a3ecd3a734a983dd0282c2e3070bc8a70208a7f78749838b568388a4050caacf05fdbfe7aaac
def q39 : List Nat := eval% seedRows 128 0 v39 []
def v40 : Nat := 0x203f5cdcdb716cdaccfe4000c86cad71091c9c8039be0ca0585a0a2070c8adf0602b6b5af0101b89ed704c9e5be03c1d5ec0003a4a2df06888da42daae506aa92e5021dff8f01abc2e10105f9f0a70038bcc5df0501afffe9af021e80870301d0cbd7df10fcdf09d49c01aaa491002ac1f1e705a980e402d2a1c307eac718c8cfc033d88ef2040bf08a8f010ba0b0b5bf51e7a105f181f6091cfee2870306dbb3a72b8ca62e89f09501e2edc00504bac49709a9dbb44099d207c2bb810ca7e0018aebe2ae4da3f3130190870f1f87ff1de88331c08508078ebf8f70bef30403c1bf970003f087870307cfbba702b19b85052f9edf0196fd024fcaaf0602c490df0005babbe7061fb1e497011eff0007ffe08704038ef0a703e0fc0401abf0ebc706a0e5c853988f8901fbc2c102b4cbdb0b019987e70199bace8320df8301089ed48f004ff99f0807a093e707c0b4ac07288de0e707b8a581020fa9a799e716f5a0a410b5e68240ecdfd00492b40ec896cb03aeeaca689ed8e105919694061d949f1e92e10133c2e701d2ce810106b188df0613adc3d7005b9fb70ab0ff0905e6c0cf32da95050190a4e702a8b5e9e021e2bc9064d0dbe602c2b5d80122c0b70a3aebf705dbd7de1085a30b8e858d3380e6020fa3fa9f029de031a6ad0606b7e58bff0989e2b43fd8e18344cabb020389e9908f27d180b402f8c6fc0490f88e17a197d307f4b59102f391fe2bdfad8a0784d4e60187b5880303d18388a7378584c909e8e6ecba0006f4ef06f48c9107c591d68d003bab8cf706cbfe8a06eae4f4bc8e
def q40 : List Nat := eval% seedRows 128 0 v40 []
def v41 : Nat := 0xebbbdf40305f9c19f010890ade70dd8b6fd9d09d78daa5387c5954e999d10eceeaa09bada890513f7a58f0bb0ebd807dca4820b02d68702f2ad03eccdd605e6fb8a01fba5eaba08dbf0ea00028db5c38716e29f8402e401b0ac24a88941e7c60896b2e109aacd168de5cb1597a0f909bfa3a5eb049df8d10998b2ec01c8adf10494d1bd0205cd9ecf039beeec03b69aa20aa0b9a507fce1d941a5989201158ef702bdeb830584d08405048ea3af0205e988df010dd6879f01a0c98bb20108828ebf0501a99c870107d290af0502959d98c70203c2a0a745affc0009b7f49709e306b08a930aecfae30222dbff4893e3a955fda20103a9989f09e1c2d201acf386d847b58502cd9902edfeab0a03f7f7ff0602b385c703128ddf0102cfd0e70007caaf0904b9e9df0103f3f4af040891e5a1ff209ec6cb04bef3ac0004e4c0ff0c3aaaff05029eae8f0108f5c3870502e1b39aa70d8ce58654f4a4aa19fdd1f328b797eb01b1fbdc18cfa89c000999bff716b0b606d0a6b34cc0afa307c49b8d09f9a7a110efcde206018db99f0104c4f70124ded0f70404bbaf03ee8dcef614cfeaa50009888caf32b3d2cb03f59cf001e1ecf1a311bb9e030980dd9f0014ffa1f70409809faf21a6ff0303fea4ff088280fd0736a2af030487fbdef70c04f3c9df02bba6eb09e3aab2000c978f0ce5fa8007f7db8305459e9f0184bef89b10dde6ed1ee3a9f50ba1bea5c21ea4b5b80302efc9e730dca4068ddda20695c1e80dcde1f80ec0ff880408b9e38b9fff
def q41 : List Nat := eval% seedRows 128 0 v41 []
def v42 : Nat := 0x2a85a30ea7da8d01b5fed35ffde305f6b111f3adad01bdaa850fd6f4b064abb7044ead81ff319f850c189ea1870004b8bdc597059994cc0304f3858f07cddad104bdb4f12593e08109f998eb03fd4f9ca7fa2ea88515f28593030bf2848718f49d3afdb7ed030c8af4d70118cbf0abe7001bcc81ff0e80e49c549889b904d58e8323cff28103ade105dec944b3e40402e4abfadf02adc1e2da0497eea9059ceb9810df88f00301b396d70ea1dba7f8070adcfaaf05b4c881b6050ad580870105a8c08f040ff8dab4973ef5c50906bad7a71cea8000018f918702f7ef9d0101d284f7014df6d70a8b81841298b30042e3ff0ef887e60bc6ff0526b3efa719d29a8a04aafacad246d58447bfae0fa0fc8b04d0abfe06a090a30013f1bbf703019d88df24f3cf9a0ab6f1b204dbeed005c8a90009c380e4df0204eefea8cf4bdbae9c07fddfe0a0049fdc8b010987859701c7cce219b7afb913bebede000388a70604b8dad71291d201bfd004d08caa9005c6bff004cdfce50fa1b7c108e0f6d0ec3a8ee3f207acd1d012bfefb40104f89e8f61b08dee048fccb831bca3cc082288c0b703a583d60206c1d6cf018ff7870393f2a70e3ee8c28f03fbeb098bfd3602319ed70201cee0f706b2f4f8030393949702e78ab803919088048cbe851a80958d0a45c3870e83cab8028dded7fc19b0b2905b80cd9a11beb98030b58a01099ef69712ebc2a8189ca1be0ebdeee004f3beec18b9fa01c7868d50f9a2e90126c3d725fae609cfe5a6839c
def q42 : List Nat := eval% seedRows 128 0 v42 []
def v43 : Nat := 0x284fcac03a38db05e96840280d6db119e8fc30280c88b06a9dfc001f4cb0003f5b703028cd70002d2d703fe031f8181e717d69201aff6e4a80413acd9df0019c70cedd8c90003e5b3f70302a6d79f0adf8cbe01f9c2e319b4daca0531c88f10a096e6c801cff1e5800190abea9b0ce684f106bcb301bff9e3071fa2e7023ff5ff02a7de0bf0979a0ed2d6b004ca9cfa04a48b9d0033ff1ae5fe30a9a329a1e6ee063df1deff059fbde0c230adb21985f3cb60dae204a8ccf50dd6c6b50bdb8fc20ea2f2879c7f9df3058ca1a21cf6e1059da6bd0190cff505dfd1c84fddd305e387ca0505fdf4f2df0dbfd88b0604859fff05a3e8a2010ff7ef020af796d3ef389280bc003095bf01fadc0404d3b1872388c323c7849202019a958287036386cf3cd1b404018498ff09e38a940163efff019c8c8423f1820303ce87f743b3a503d08c0e9c94e30117e7bbb7091ff0870942cfc73defe1051d81bf0a18a3a7080b949b87010195dbbf0102ca94bf038c8eb69372fde0c21ddfa8ca0313a0dcbf010bdaf5a72b95c5ab0bc7f0ac7e04e8ba9c07a0defa03018cd8a7028c95010c84908705d282b425ffa9d30aa0c19401cebff312d1f3ac03959cdc0129d583f77295cbcb040aff89d701a790b709149daf218cfb0105d2f6ef03d7c2baf66785a5e301acc9b00fc6900ab09e82c846a2f79b0197a9f9fa0108fcb9af019dbbdb04259cff05ec80891ef8930147dbef14809675ca58e19e0bcaa4d598dc
def q43 : List Nat := eval% seedRows 128 0 v43 []
def v44 : Nat := 0x47f8487000ffdbbff019282e6030da2e28f0101edfcaf050fbf9f023fadb3e70fb2aaae010498f4c9f703e9a1eb0fe4fb9a09938dd1029a9baea30fed87830101a1d9870eb1c7fa7afc8b0f86ef83054fbcee871e8ddaa2e9077bcba1e70788cab00206d08d876681ecbd3cf5feb41cb0bf941b81de0001cabdb1df068ee7b825bc810006d3c2af061dd3cf058ee9ce7196a101db8ac606f18bb458f7c603a2a59e0193bfe50101ca8ec726bdb3f6032bf701d692eb020e8dc9d706bd94c003b187b6b501818c840193a7cdda04d3d4eb42f0a7a101c8eb82c875e3b105c9eaa102028f010f95f28739a58e950606b0a1cf060cf5cf89d74a9cbc0301f4dbff07a2fd923488bc810bc78405fba7bb023799e702b6ac07eaa4a18457eb86a908c289a0038daeca6d91a8092c88a0aaff2282c9e101afecac911af4e4018db3b17bf3ad10f89b000bffc8c732cffd9c0501f8aeef09b6d3be0902b090e7018cbcec8b02609adf0b87dba008b9c5870603f5ebae87018cb491e201da37f68aaa0011fbf7af018faebcfb24bcab1afde10043e0bf0504f8f1bf069ba1c574f6ef030e86acb70912f393efc71faacfa263919d9a28a3f2a22783a88301e9a7a5059381c0d40194a8ab9b09d2c59802c5cdd29d000dba89cf118096e601a9a1a320bd91e33b92acdb0402efaabf0aac910da1d192011cd1b887040ab08f032cd78a8f01a4f191fc030ca5808f020cffc7338cfdba0544cedf070ca0b3af3682c50006b2f4ff0703cbff0902eec0988f29a3e147abe8990cf7ecd0b898
def q44 : List Nat := eval% seedRows 128 0 v44 []
def v45 : Nat := 0x10aaa5dc9e0712ade3a71ebae79d0010ddbcf711fbfcda0220dcc38705c2a3a29457dcaffe0197f0d0c515a1e23880a34fc696cc0158fcb701549ae3a758d1aaa840bbfff90ea1e38b0944b78f0aeee38a001ba7c2ff000187b1970292c8d30a0cb3e9ff019ebfd3050288aedf0789d10708de82874193e0920011b1b2cf01c6f2e007c6ddb5a230abaa0010d794870324e999df029de607cd98ba09eff0f20162e1eeff0003c4f0c18710aec3db0108e9e5af228efea057a6d50210afb1b71186db19bfe4a1091fdd8f10a8c78b22cfdf0507f7bbf9b705a19bd202d6d5ae178e9ad502f4b0e02290e8a51084cee211f0b5c900028f88bdbf0bb8b2d24dc9c9d102f1cca808919df9b244d5d0990dc895b79a01b098c0860110f3afa70007ccbcd68f0b87fb0cf8af8e19e59d039db5b602959cb54ca193e8002cf1d4da9f03a19d8810c8f0ba0fb6ffd92188bf43a2e5028ad6cd21d585063d9ce7079fff910004f5ac870002ced58708d2f5c6010180d9e728deed03edabe527c4c30709dbd3c713feb3dc24ffe50513eface778b6dd8502c0bab3960e1fffff0810bffdff0507a3ff870903b48da89710aeafd637c3b7900114f5df0195daaa0491e79a0019a0b1870bef94f573c1b7990017a9c9ff02b6c599e3148bd58a8603abdaa942a1841497ae27dfd106b4cf9a01a9cdf22693839512acb3d952ec8b06b788ac0162dcadbf0be1dbfc0ced9cbd1790d7f218fdf8f301fca0a29d062ec08713c7ab060199f7d70352c087090dd3bf8f013a808f01ff817a0191bd850206ccc1970fbfcfc885eb
def q45 : List Nat := eval% seedRows 128 0 v45 []
def v46 : Nat := 0x6ec896e211d2b90588989efb0196bbcb03019ed4af0213e1ec870153cde70b8ac2aa1ef0b08b1fe0dbd6fa0402ac870501af0711e5b8ef0d9bc4e607a4c3eb0704ab8cff0183dadb0114b8f4d701a0a5fb09a5e08b0acffb830180fdf5fa08dedde7e501a9ab20ecb68d04fd92a405be8cb2001dd4af088399852d92b9c90fbba06884df9a12a3aadb8a22aa83aa28b2fed20ac48a0a8a90c9bd0182ecdeb1108ff48beb4385bc8928c6abab01a3e0b974b3c1000996ccacbf07ffe09d0e8ff587b803daeaf0e601bc8cdfdc02def188eb011d8aafe70bbcf6fb0204f5998f0276e9daf7073a878f138cabfb09c2850205cff4e703ed8bfe0ea7c2b101dbbffe32c0b0950713eec78706a29688fb0ea9b5ba0035d5cbc70003a283a75a97eaa226b3f8d201acf7ffe91afee4e255ced205fbe8920c9ca3d90009fdff069bf187ee1297d9aaba02e7adf69219aaaada01a092fefd09d3fb0191d08511c9bcc402109cf8f706a9ee07cbdeee0b88b88d208a014d868701f8928d023c90adf70fc2c6bb041b8efbaf03eeefe9d604b7e5abd833fcddd503ec90bb0efca013baa5d3f434d2929d0008c4b6e717f2f40812d6e88701b4f8c6fa0a0a81f79f18a6d98c02d594bd8b0dacdd1012e8fdff0407a38bf70203d4cc9eef64cfafc00182da980aa6b90881d20303f48f1fccb3e415d297dd0190eabda307f0d08b17d6920cf699bb06c18bdd013a99b702d8d8d7f20001fffbff0005d5daf7010189acb7060b8ab9af0ddddac3128d9c84f7ca
def q46 : List Nat := eval% seedRows 128 0 v46 []
def v47 : Nat := 0xed1a28701aacde309ddab9516f197f5c41aa4c1a103adf7f12c9a8c990102b4988a97007f0501afeaff010ff3f70302c0a09f041685c1f70294a7850325ac9c871eb9fc930531a7a701adfbdc0290fbd9020eaf82a70128bae70505aee3af0bc08e0416aee701acefa50fced1fa0778a0a74b86cf0477c5970204f2bad704dc9ddc0201eced888f0817bfeaaf0605e9bd988f1ffff80bd7f5b3179dccda0023b8abff019987ba10badf0187acdba109fc81fd1ab4ff8917d1b4c801fef68906c1b189288fc5903d8d91d303cdc6e9011fd0bbf71db189c21fdf9cb30ef1dfa10107b8c08711e2a3ed0001f5d98fa7005a89f715de99a4017b95af000b99a6e707af80f6ee49abf903a2cdf10388aac0000db8fcff07d2f2803fbbb901b5b6c4b014ccacc2b203c1acd19d2ddfebb162b0c52cea89010e97b71bd4fc01d4de8a001da8b5cf01b3a9e2268defc201f4f5be7e9b84088d9ae004acf503ef909313988da617f5b19b50c5ede50cb8a0c842d7b2aa15d1cbfe01b8f88e0030c4ace75dd0f0a507f793eeb60fa0fc8a468fb9f00992afd00a1bd5aecf0198e2c2f92e93c3c217efe89102e3a5f973bdecfd002e96c7eaaf02b19786c368c0f0bd01deffcdb413b2b2b9061dff8f1b93f4f13ea4b2f40aa3f4a49109ada58801d802b6a88306c0d88252d4d41bebf0c41c9ff8e11acba5c311d9e21c94a2d19e0f01af0d40c0870cf8810b16abbdaf09c0acac067fd18f041fffff5fe2c90a14c9c2af0a15bf93d583bf
def q47 : List Nat := eval% seedRows 128 0 v47 []
def v48 : Nat := 0x629cb1d076cdddd26997bfdc36d9aa940cc78deb9e34d7faca56f8f2e828d49e97c6209fb6b6a21898ffcb2fc8b3eb0102f5a6d2af1ba4c9de2cca95fd25fec4b324bffe10bc9eae729aa367f8a152cd911ed9d28e030295ebaba764dca604c9ab43b2c43193c8a40dced29c010ae795bce7050d92ded7029aeafff901abdd9b09cd858b0011f4870accb127aef4d5c31685d5fa019deb8d8018a4e3d40237b3dbbf1aa4b5ab000cc393ecdf3dbc9bc903a9a3b4d10198c99ca1279bfe06d5b3e9000db8d3df0119dd8f68ddf40bc2c69e0d92cba90db0b6f30ae9d9b00a01b385b1af0cab8ef21ab4ffe90604c8b6b7003fbcb5ff6fcc26e29a8a0118a2dfe702e383ebab04019cb3870518c9ccb70801b7fcaf65fea7a27888830e06c4b798870e8ee4b90201b4cca5cf19d5a19806a8b3d021f8cd0301b9bdaf0ff9aa03efafb333a0e7f23e87c1de2f99a002e0a193ed019ae0b9339a4086e4e90207ff97ef0302f8cea71599c1c504a4cfa24ce7fc18dba0f1031acb928f0bd7dcf103cbfd25dc8fbd8d0033e1f1c717f1c9ad26ad9b8e08c896b503399fc724f5c0ab2e9f92fe7bfd948306eec9f5831a84c2d903ab8d8ca90ad9ebf13598ad3ebec7a10189bdec0c9784d508c9c3890438cbbdcf1cb0a48aca01ca97dd0dd9edc9098eb3f504b2d8fa02aa9273dd01099c958f02608adf0effe18d0be3dbe38201cef0a00990edb11efd029ae0c70701af0193eaae2ec6c915d08d050987edcf0002a3ff0018aa92a6b88f
def q48 : List Nat := eval% seedRows 128 0 v48 []
def v49 : Nat := 0x6779ec70110f9dd9f1eb8a1d8004ea297002fdcff60d7820df6ccc30001efe9ffcf0140d5d70a1e8b9f20aafef210d5aea80204f0a7b2870d57fff7091dc080970b21feff037e8087085ffd87070fdfff8f03dbeed101dbf2bb0506b4fec4ff2e85f4f20186af9b04a3e18060a1f9c10fb6bcb85d998986018ef08201fda0ec8c51ac8e059be5eef3071dd9858f0401fdfc870227f4a5919f0b81b4e9060cf98bdf02c6f3a478bb8a1e8ee28404c7cffd6992ade609acbc028deaeb01b6c9b9802dcaf5db0ba6bed2069da18b7ad41189fa04cbdd8a9202cce9850539efff031dffff8f47fef119eeaf0477fe973c81f00301ff870001f2bb871894cb0c95c5860573fea710a581f636d6f50401a3d6df065ca99f1cb482ed01aef59d0141878f1cff8579f983000ca7c8870214edb9df020bb4e9c70471de90d7031ffffeff0005c89db78702938bfa109e88b037bea86bd7dfda1ec0fe8c01b4b0d5830585f0d5f00101fedaaf2c93dfe203faf989118194cb041cb198b73884fb010f870203ec87015aa187318d99a8018eaacdfc3dc4c3f2830ced9af01ec4b0ab0210b585af09a9f50cc8d9ba33d8a2e001a3c8acb213dad38d000c83d49f0187e5a0a903afabe3f40196c5f905cbe6a602059dd3a70fa4a303a7abc517ffcfbb01f192a14fca9c8411c4ed0718c2dcd7021dd1a88706b580aecc12e1e0ea02b7f1a7fd04a0de8be80bf594f300018a80873aeca50cab94901db5f882011bd89acdcf1a97e8ca769df6042ff6b4a73ac9b4b60280c6a90de1f6b7d65ddaf2f60197dcf127b5db1cdefca3facb
def q49 : List Nat := eval% seedRows 128 0 v49 []
def v50 : Nat := 0x6b98ede0798fd9b31efbbdaa25e6cce3900182e59c980581d0038dcceb10d1a6f002d688b8062fe1d702fcfaf1d034b211f3dc990dfee72090c7fc06999dd21e96ca05c683f4a1056dc08701fffdd4061ddde38f0a0699998700129fbd9f07dced82a201d4ddc08102cd8dadeb29e8fda90d8295b305b281bf88029de003b5a7ad090c8080870502aae0ef000db59f9f0702a1d8870003f38fa724d4e102b8a5951ddb8ee30420d59ac2a705b4cdf201c4fe7d9af7bb018decf80d978db316b28fa00a35edff040ae2d28f1adcafec010b8eebbbaf02a6a1e10ebea79b039091fff82aeeb3e1258fd2ca010ad1d4cf3dffa29056aff8f00bc29d018e84f1fa18ec92ed022aaadf0702d0dab9cf528ef0020188ee9722dffb882491f0d0060291dca731cbbd0303a2e08f080294b3ff0021aa858f0011c7fe9f01a0bfe8c90907eca79721fbcbca0b83a4d009a2f99efd05bda2ddd90fbffcda03bdc3c90df4a7e101e0c2dd0655a5e58f03c2c89a0fbf9db901b4dfe0aa0f9ee98005158087c70106d5e79ad7558ba0d80dcc9c54d1ca8a05239ef6ff57d9a130c6ce8e0013e2e0ef1094eef30feea8ac9909fadcf9022aff1aa3fd0522d6c3b705abf5a855ddf9a321f1d3e104d78d9ee55ac2a969bac1f410b6d8a1d20001acf1cc9f1bb1a6ae800189a18feb02019edbabbf11bb9a0123a5cb970fc493b4be21ecc803d781910006baf6e704b0e5fa1edefde1e23c8286f4d901d5eebd0521c397df09a6a8e9168b9f990aee85dd13b6f3409fe61780e1f80adffdaa5f80d90e82b99f0501c09eff41a8a9208ffbfcefbb
def q50 : List Nat := eval% seedRows 128 0 v50 []
def v51 : Nat := 0x17c186e323978ac00dd1bcca60ddd6ca38d69984b0178e858c0533f5cf003da7f2df0008e48a95c701e3c6ae01ef9eb1c209a788d0e043abb6800301af02e1a6cd1fb2b927f9d88424d6b917a8d201a8d4800013a0ad8f0510c087060f83ff01a6d902d5a102938c941ed4812989b18508a0e4dde90156f6f737b4b7e0b15dd8a3051fa3ee971eeafd04a786930106d981d713d7ac85033cd487169690907cebf401db89b327a4a5a824fdbf01d6fdad29c0d9810da4d701d7fc878a17c7ff014397f711e7d8e2e40103fed2df1eb1d2b407f6afd417c8acda129385ac6de8fbbc01bcebe6b23a87c924b0f2eba101a39ec5c240b292ac13eed6a99422ab8882a90e8bdde265adc7ae5fea13bdddf90ca1b60fbce6b40321dca743d4cc9f1164e2e0bf11d6cef6c441a391d64fbacb9b16f5e5c911cba5b23c9291a62292ed1aebbed4940007a2c5b39f2bae8af801ee99c7ca0ed6c914a2f4a00139d0c4cf10aec3a40b9dce03a9d4f1f201c3cda9c963db86a34df9d4ab03a0948401f7bde7f5064da2970401e9abd7001e9983e7020286aad701048fd58f000bda82af37dbeccd04558499970c2dbd87070288d28f0125f5bc8709d584f2f2038bacdfd1036baafccf01ac80948108dfd7b138e495c41ce4eeb909c3c9c801ebeba9fc2eb84cca82014f8f870197ecd30001a0e7248bff9901e4fba20182e9fdcc12b1a19b061fb7ff2eb4db0c7cbc8f36dbd0c58c4b94ff0df3f5b602bebdd1e904e602a2fd831ac3e3a3029acff236bac8e9041687d6ef0004fbe7bf25c7ebc29fdb
def q51 : List Nat := eval% seedRows 128 0 v51 []
def v52 : Nat := 0x1f293a99837cff7c19a001ab2c18f10cdbca41d9df7d601a9db4999cb17c49a14a7b4cb228bda02b9c7aa0302c392df26a0e09b17ba82a2960014f4dde700159be7f744b78e2090bd8a2ac6f7d9c40285ade0b90189c801ffbec30683968978a3fdcc4cbfe3308dc7aa018c94c9850401d684cf6bbb01a8b79304e5f192fd0602ff83f707fb968b0227918e8738bb9f05d28885074b91bfdf408cd1f6011dd6ce87037d81bf00019ef68f001ffcff0361bc8f110da8a487003ffeff0215f6dcaf02c0d20b869f841fd28601a8e3e623b09ba603cbab8d8b072fd2bd8f030bd19a86870fd484c50a90bca309039fa880ff16aa0402fbf4af11ba89d804248adf778e96c41aa6eac6058182850d9984f30aadadf0019883b0a027f1ca9d4ff3a49e41de94b11ce2fba201c6d7e202b6a3a94793f8ae0480f303d1e788da0e46e0bf0430cefdbf1ee1c30efbadd0ce29be89e202dfbcbbe929c080a4d812a7bdc001ec9198b104f098b4ea16d9b9188afaa801d4c8d90124d7dc8f1d82dd845cd1c66bcb9501aaaf9a06d5940021d1870fa4e1ad518297e01ec28116f8a079d483c20301b0d5b7a70001c6b0da8f0005fab58f1784d3fb2ce6bd8001c4fc8101b4bb8812e1abac35d6def901d687d1fb0fd8eab8e10299bff10fa0fc8b0281c9018ea9a7a130a5f5d202b8bdd3980401b489f720e0c142cfea9b48ddfadb62d592e9ca01f6d4efc80185bbf08202b9d7d1e124c7f193042ebccc97010186e8a7cf45ab33e4d8019bf48014c6b9ee810185b39a13d9f8ea2bf3bed18489
def q52 : List Nat := eval% seedRows 128 0 v52 []
def v53 : Nat := 0x14bb94fa1f9fdbb276b6e1a00797aac6e1439cf70619fea9870401b0c1cf0039f6cbbf199384c25eeb89d057d3a1f10303ff3080248c810390cdc113ace6a30533c0a9ccd70232be97b70006ff938702ff848cd84df6ccd0289aabeb03cbbae91bdeb7bf8401a099dafa03f1c0f29201ead39cd6001ac9f1e3ff36a8e7cbc95cfed9aee20ebae1936ee28eb805e8a9a0f10038ed93bf10fea00018effff7018991eeba01bd816bcca202dabcb900249bbc8711a7f21198d8e323d2a99904b58dcf9a03ade1338a8b01fffdd528c4b9072ff0a3d70205c1d6ff1ccac147c2c918a09bda0fb5ad8ea104b4c1ad90068d80d21897c79910bd939501a88fcda126cecc983180c68b04ebdab581004bfd9fcbdf0690f5afe531d29b8a02c3acf2f8020be5b5f1f705e2b0869b06aaa8bcd468caf806d7c2f28301f4d58fcc4aa5f3e845e9f0ac08cffc8b1ed2f5d217c0a011b3b2c464d8a0748ee48e00759a99a77c9a96e03ce0e64ceeeafb0188a880b1054d9c93ef2b8f8d219b8d30b4d7a005c884d3e10031938bef1e000dc3cdb6df0abfd3f801a7c5e8c402c599aef222dcf7c932f39af31885c0c04cfc94b319d1a1ab7190a37bc2e9885acdf905c2ceed8b32e0ebae004d9bebf732eeed14e388f50503a8ffb763f198dc0281ec961ffc8430bf8be94180b7d48201a5fbe20304a38be7ff07919b8ca90132c89fcf31c6b35deae2c6006705eaa6e60161a9808f007bff3aca83a23880c0b3020cef84df02b7e0d8c832a3d1d9c6aa
def q53 : List Nat := eval% seedRows 128 0 v53 []
def v54 : Nat := 0x35ece1820003ff01b4a995958a2afffdac0180bfc30119ffc1a721f7ef9d0e03c0ddef53b1911cf0affe0380f48d22d797f803a5cf820016b1e3ff0323cef0cf4090ffd93c9b8fc81ffec199039fd4bf90000491adf73c81d29601fffd5ea0f31faaa59401fadb020aa2debdaf03028f01dd978d103ffcf7053fff970501f70311f9ef014e809f011ca4858705dde49f0a02fbf99f020dd0e98eff01c5ddf5d4003996ffb705f5c2cbfc022fda8f0309d6afe3ff0b01bebc8f0803ff093ec0fc8f04dbace31abc8f0503bcbc87218af70001fc87041fddfc8f4fc6b98d9101c9b38216eacff6011df3b8ff0190c6f43e9db69969bf81479bf8bc0195a281b80003a38ac2e74acdd0a32085f25c9ff29008b996828b1499870a028880870a0180a77be1c10e03e70c76fc870339fff701428087000883bf8f32bec2843ffd8a01bffdfc3ec8c503b5fde4198c86ab11fcfb057bfd8f018ffcd30124e4f2a7031f84873acb8d8c03daf5ed0603fff7f701a6aaa507fe878c0011a1d8ff03dff4e11fb3ff8e33b4e31cc8c4fe01e792888e03dccdff033bf0c08f0a0480edbf58f3caa60a9efcf9d315d5c9d429ccde8505b997b8f83f9ac688098eb8a8891388a10108faff0101e596877a8810acc044bd9b3bc2c4c50cbbbb9b033784c8e719a5bff922e1f89b0029ca8702fcee803bc78f8402c1d6c9b839adc4b801f5e0ab7ae5a2ecd0069be0daea005aa1cdcf17f3da06c5bdb0fb1896d992050fb1f4f70d08b7abef2496f2880de29099000a9dbfa704fda5e0019ab4e2a044dccb0139e890d7061b96f0cf33fab0910cd886e2993ac592923b86f988a79d
def q54 : List Nat := eval% seedRows 128 0 v54 []
def v55 : Nat := 0x12acb101898f80eb32e48c04a4a89d983fcf8ae304f7f7ac4aa9bfb031a8cc9822ce8f900201989afd873ed4f3060190cc974ba89a856bf6f5e6b51dd1d18905f5e1e9c80186ced8984e89e0f901e6abb9fc4fb0ccf94ddc96c4218f85af8c01b2c4c7b912e105bba44dcdb58001ab8ad4a148f6c8c9a103b8bfcfb501c7b6c6a142c3ba9802b9da018fba8b05228d849701d4b4afc90487d0bcfd17eeb58a28a6eea451b3edcb0aebb4f38a0241daf8bf0402ff9ae70402a3ff0904a5c4a7018ffde203dbba99249abcdb043bb8efb7020efea1959776a9ac900193a0aea0218ff0c11fe7f80103de8e9706b49ea784029cffe032968ca80afcf595992087fde343b1f704018db0b70503ce83cf001fa2a08f2cc8e0890319c9a4ff41f3e1ed900bb2b5fe6ce2e2a003cc9b85018ac58cd402aae7e5001ebcebb1d70dd2e2ce0102c0fc848f0ad4a2ba01aff2b7a30191ebc3e370c31481d2910102cfd3d9ff0202bcbbf746cbfba801f590a8ea33c0a30356a1e2af44b9f5d3031688970575b19702f086ceeb32ebe339b194ac031eff0b89d8e549f7d0db0cb5f3d4d906e7c98e8b0abed0c8e818a8b0a10027d2d1ef47f2f8a148c8fcd92fcea827ebacb102e0dbf7a108c1af10c8d6f9da0303c2feb7419dfb85029692c4001ff6c9c74196d2ee017bd19f20e883e39816ecf6a12ba289e02189ce9c02d101a6d7fc8800468a8ba708e9eabde002efdbae17b0e4d50001d685d7a720f488a2fc0299ebc5b92295f7aa138bc236dff6f3a002c3adb5ac14b5e121f4eefcaa438ec6c1b3fa
def q55 : List Nat := eval% seedRows 128 0 v55 []
def v56 : Nat := 0x18ba7c3b803cdd0b15fa7af920bc3db04e9dae0ba01f78484018385820bee8e04a5ced90184a3d5b97bfc9030f5e7dc5fca96c901ec81f903d9ffdac201c1f8c5a4d123d3dca31da3c964fcc10202fbc19fe707a29395900048ffee8f0103b8eaf0d714d2e8ff9913f2bca7b949dc84b277d5b0019393ab0c808f885ebdedba72ccab9b64a3bdb403c99bd170d5c0f4dd0755a4d1af2ed0eb0401abfad727fe888b0a02abf7ff0385a08416ebc60512c7938e8f038de8f50398d5cd080484c19de713aee3cce900018483ff0301a6cfff0381a6db16d6c354e7a8e324d68a8a02a28cb505018afbe71fd0ab0258acf70487c3910152b2e1870fb381026ad18f0226d5bcf77f83e5ddb502d7b3d379a9c3e6029bf09c7fa2ac880103d7cbff51fdb48b03b282b3e403c08bc520e19feb32ee8d0401abff2dd2e4fb22fce8f1b307fff801a6d90158d3f2ef0abffed81fe592ec026b93ef5697a388019edf97eb0b81c5f2039fe3e29e0148c5fd80e703bde2c5e91f888f27ddadffd3449ae1c1f007818c864ac6d9b20296c2f3cc2ce1d701f0831ee9c90256bbbc87748a9de42498a699ba07a5df8901bedfccc94195b2d833c4a3e649bac9e8e10290e59807e7bdccc24df9bbfb02bcfa88db0291b3ba901aa2bcf134aebce202919efc0187c3ef03049299a713a6ffe64dd383860ceca9b80380feffaa0404ec80af0681fd3b9da28a04f2bd8e0109a984f714ecbb12dfcfa4019ae2e5032cbcfe8f0802e4aba723f1cbb601c9cd89dc44f0ed0401e8d28f0383e4965ff9fa48bbd2ec09d89d040bc78f02a8d1880115b9beafcf04888082fc01d897c5ab0da8f4e84d8e9589f0cb
def q56 : List Nat := eval% seedRows 128 0 v56 []
def v57 : Nat := 0x104aa858773f8b8e6e20036dbf8a71df5ad0511c9dadf29879cbc019190e223e6dae95fe6de04eab39c0002e9ae9f0005ebd2c74ce5f5e90012bf9ad724b58d8a01098a98a72eddefb7e0032aaa81af3cb1c0fd0305aabde704c7f083011b84d9af0e97ee8a21f6edc954d6abeee005f3fbf6d030d4f4980881d29046c39cd469c4e2e101f1c1cd8601b38808f4f2eff45ec9fbfc02029dd7e88f0103bfabaf3d81b0e603019ef2f70920af870001d8d8f7258d9d07d7f3a50213b0a2ef03cacbf3053da0e38f5ef68402bffaf20001bfa1f74490a60227e9cecf0307b0c3c7bf0a01befa8f045fc5ff09639db48f042fdff48f0716f2da87ff01be9acff90580afda802ab09ff358a3ebf30bf780cb69998088018dd2b2f440bec5029fc8e6a003fcbc8a0101a2d0a7df12b5e1bc649ede885caccbb003b291b501bde0e345fa9baa39a7d90546f584a707ea96b2e0033cd987031c95bf0001fffbff219fc301bbc192029d81dd59a998e201d9ecc002fff3e627f7e3ac031ea7a2bbdf3184f2f804c7d8958038de93ec29e1c1e07bb28c52dcc49ac224bbf7990dece7b5e547d98ee902adeab13a82b7ca01c59f8c32f9c9023b81bf03f5a1e013adeb05ffffa101b8bcba020181a9fae72efbb2821fb3e9a842f3dfd800058a82ff02079bf4cf21eeefc102efe1fcab01e7abddd27a9eb78b035cb4bd8f5fc08a830001b8fa8704c382845aedfc8e5e85bd8003dbd1a08103a092a45e85aff913f3a8d2f10aabbcf6f03cec99dd25e6eaa236aa9d895bf49aedf3f9
def q57 : List Nat := eval% seedRows 128 0 v57 []
def v58 : Nat := 0x75fb9ff2058783f005f9fdfa8a02afb794d801fed9def38302ee9fe2a83291b4921be7ff8868dd8bee0db9fdd9880237d2c0af3efbefd20205c7d6d702eacdf9ae21cfcce10d01ffd4b75f94dfd10401f08715c386ed31a0a71bb9ead4ec08eb9bea936184efa00499dd9cbc0cf6da94b1023397f6a70243f18cef03ccac8f8a01b0b685f06acef4d18409c0f3ca01e8eae8d4019b8ba8a808ccbf50daade935daecbbeb0283befce0308f918607b0b3cda877d3dd9a38c5c8e39102a8e5debbe2028ac999b80bdeb4deb012c8f0d802d5b7bbb637aaa2d301d796a026cca8a140bcd6f80208f09eec8f0102d7edff03a292892bdb8103018a89bf58b9f6c9050db8ffff01a1b4ee0290ad9a3983cc900326bae8ff1a9f9bef9e11cfef04a1d5cf8908e0bddac90dcaa7d49008bebfe227a1c2a003018fa706dfb5b2062ac3f1bf4586c5ce019ba4b2c7da3098ff9107a2aad9d201dca5d5f146a5afad9435eadbb90192a98bd12e8391e2499accc928bff18302b1a8c002b5b0fd8107fe9b04afc5c2c5028ff8c2c90290c89d01fade015480df20a46899eabd329da7fa6189fc8c0190fcae66e28cf804d4e1e00aa0b0e580006897fcdf0489f5f1038680820394ffcdb5018abc9306619ac08720d0ed1fa19bc6831ea2fcfb0182ae899901dcc8ee83788cb70302caf8b701f8a9d6a6010afedbfacf0501ceace703fe04eb9082029b9b9ca102c597e782018284db8fd027dae5ba089aa4cee939e2a7bd0196cfc8f501fdaea8a06ace8dac09ea8bcb8076c8b9f620c5da8c47a887d041c99cb803acdf8661dffd01d3a1ac8300619bb8ff01afc6c6f003c089b8fa2b84acddc30483eb8163f3c0aaffc9
def q58 : List Nat := eval% seedRows 128 0 v58 []
def v59 : Nat := 0x5a8b78905e3bfea0185c1bca0018499b505debb9b02fa9fc7f001d4c1826eacbffe070ffbe702f7b1d4a54cb581e245eacbbb0488fab389799392e418dfa3fc1fb28cbff01dc7a0f0d50039bccf0d9bdc81028fbdec845492828c7be4cb38928aca53d6c1d122b4abe1e004018ce8bce702d39697a800018bdb9ff704e8d48b0340fffbff01879bcaa60185fc91ea3fe6b9d0bd079fd59603a9bad7f0449ceeca0186eabc9012cfe1f3b20193a8faf202979be0e042f28d9df17681d5aed863babdc901afd9c5ba03d2d5d9a003a9eaf2bf8801f2fe8f0401809ca2a7029d88f5a80197fdc231e6c8850007f8870901f980870180c88645a6c1d90399a39001d6c7cdf660f7f9a30584dcfb031dff8f7cd8a78103ffe7e637ffa0b806c789d1c078abafa23ed0868b0101c2f9ff3dce960184a89e8e13bdd78ff6050180848f070481efff0f7e89e7023fa3edbf041b8ade94ef06b8d88903bd95ca8309afe5fa0286f78031fadbae19d5e257b2a38008c7bce42b8a989d03dd978801ba83c8fb01feef9001bd99b6e906b8e983ba01c3d4d00192ffb601acab8601b9bcd7d10301a887020483f48714eff1cc9803fbf8019fbdd8a8f9048ae3e5f8118ae8e359a1ada449d1d68105959bd0a101fadd1ffef08439f18b0183ed97e116ccc3b04296aef002b8dee4fa0ff695c2960303e7bfef017bfff7779df88602e9fc9a3980869a77fd9d018ffcd451faea8970ad918201cc858b017fffff12ecc104e9d3fa0ebeb175a8b5f60005d7dc970484ffbcec0274d0e8a70baee8e134fe9998ab0181e086867b81f0cbf3f9
def q59 : List Nat := eval% seedRows 128 0 v59 []
def v60 : Nat := 0x1a1fdc88203e38095b24dfab2d13de1d7fb66e2f08e45ac8ca840f58bf90a9df2b84accf2eae002c9cdc28102fc99efc60188bfabb9d802e888d008e497c4da02ac9cdf910db1838ec805faac94b303a2cbb8b202ae909a9807eaf581c10102b6b5ff07a3908002b0ba0079dab5cf0006c3848716cbaf8229c09afa0251b785c707fd82c10045cbfda70396b198f90197d7eff601e6d29004c3db8976cf987fc9fe0446a7bad741f38121e5d8e69a0ebba1a6f805c78c989c05d69ab8fc02d286868b08d7b788bc18c8f6a8079c9cc0029696a8a861e1b2880193b3e8984abed8dc0202a1d89f01cf888a01e1f9b5f8002fcfe6cd8f01a9bce3adb90abad2d999028ddcd8d0519aa9814bb5a0f901f8989001d994fba00390bcbde8019aeae1a945908b92e90203e58dc8ff0197d6f5b1ce048ef3c3d9018d949a9803b4920692a0d24e94cb9243a79eda01e590e401ba8ae002d7dbf38d08c3a5dea80eddbcba38e0b69c0192a787ba47bfb2d3159fe8e3a50011b4b5e75abead0677ddd58709ffeeae02a3f6f145ce86e0029ff9a323d093a692040cb0d7e0e704c3b5000bc7ef3f90bce901a0d2fcba15c49f9bc006e7b1e026c19a36d1ed910509ae86d70017a1af011fffff37baf0900211a5d0ff43a98a8003b994ba3da7c2d9319af10102d6f9af013efca3cf018293dbdf84000195bdabe758ccc2c80193a2a6e2018cc0efaa2f92fbd068b5cefe2cfdfda102e1f6e95982a08901bcedba2cc38fd29141dbc0d10bdce8d3fe0282cef0ca019db0c48204ea93b80580c0bad9139fc69b02e6a3a9d2029cffb4e8018dcb8dd6b789
def q60 : List Nat := eval% seedRows 128 0 v60 []
def v61 : Nat := 0x55dbb39a000ff9d2ff03fff53080ed9505cbf70eadb0a38101b5d69a8668b9e89420a9dea4fb09f2b6888803d3cc94cd06e5efdcaa068ff48bce025fa689b77491ce8301b2e7c9d849c1ae8101cdc49daa05b2d7888b0701b5facfff0701d698f2af01a9da02a5dceb88094096b4f7047efff88f01c6d5aab85681dd92090ed2a8fabf13c081090ab8bce701e8ebc90204aad99701acf6f8cb01bbc7855edec203e5cec104b486e354aac5b51c9ab30005f5ff0240b8f8f8ef06f8bcc2b00297bcb7f201a59ca7cef81c9ec387f833b3816df3cbfe0bddafaa76a4bc3fb8b0a801c0efe1926dd8b1f3040bf993a701ada381d81194be880144ea99a701229daee70240fdfebf5fedf2ac05e198b0a10181abd8e0039abc88aa0001aa8dee8f59c4808462bec7d20496ecc70204aac4b7029de7df0107cd8bf701aebefc8d07baf48901bedef29807bba0ea803fb8ee9df805f3b68fd201c7f009dfd8bb98028689890005ee8f04a889d80db492a20001a7b3e28f0001bc8881ff10a6fabb5ee4c0f64ea5c2d507a3a58207b08fc288039a88b3cfa803e7cf830585d0a865a2b10191c3bbb916cfdeaa088893f0049cb19bbc05e3c2b8019498b0c50245bbe0afaf0ce7e9edb905c9f3b3d901e2ea81b3d3015da7e70103a19c9704dbecb20224c0f292af06f5ccb29326b9b48fe00285c5cbc90ae7f5860001f38092ff0301fdf9b701d79ed92ad08b08b58ffb019e9b87fe01c1f9800007bde19701fed3f6b7fb018ab9e6820191f39f052c8fd6af02e884e6b9018bcfd2f00102c5f5fcd70496a5f58901a8b1bab0479eefeaa27edba8cc29a283c003a4848a80019cd9bdf3a201f985f5e033878ac401a2dfb6a4e0fe
def q61 : List Nat := eval% seedRows 128 0 v61 []
def v62 : Nat := 0x11f68fbe840ad8b6f807f991c901acaeabcd0019bca5ff44ef8205bb858064f98ffa5c9d849933dae7b9fc1bc49af1ec07c5c2849835dbd0f90cef8eb812be8cb4864e9ecac5025e83928f06ebf48502b0918edb8207c1d881f00a8ea6a902b6d0e2f40cd0aa848903cca4e9ec0101d29ed0af64d6e599e1278ee6f39030d3c5c1061ffaf1af7c85818354d497a57fd8f8c965929e8807f3d79852cafaa90406ffdfdf01cbdb81890b989fc9a8039c8cded101e7c8f8b002e2e007b0ad003db6f701c1e6b402b49a92cc0392be969114c7f5dea10101cff7ef089080ae05039ff703eaa1e10001c2fedfdf06edf69c06b692ddc80501c9eceba70360fcc0ff0331a28efa9f038ccbf6820c8d92d0cc0399859cdc0201a9aad703f38bdda6168be2eb930681c2afb01fefc0a101ccf484a47ffc8108f5c0e213c88a01cbd085d40284d5d1a1e918cebfc78916a1d4b6b902ccc4be8b03de93fc0398e2f4830cca9c8a02a1b8b0d63ea6d7c58920a588e1b849ae99c307cfc58101aec5b1c07fe98d01e693bb88ed56d38ebd4fb7f1b90273ddd39f3ffebdd80c92f7a217c9ff01019df1af02cee7fb0de082e46a9be48e6086e1f101a7eaa69c5cf0b2e7a901c8a68af06dc08108d6e9f901fe93e840f2ced908b89da556adf98101b5f5aedbdd068081a84ac88481038bb78449b7a58604b7f422cfc7a863d4e6fa4ce3ddf0029db0e0840201c5d5a09f11e8a9b9d20509ac8b9f0edfef820288a4b5019ce7a5860405fbc0870103e1b8f70502c2abc89f0301fac3abf77dc0d88c06bfa1e10101bfa8ef069d80d80001ad89f0e7069ceafd01a0ab8601bf9ef2bdd49d
def q62 : List Nat := eval% seedRows 128 0 v62 []
def v63 : Nat := 0x18aeca183004dcb99870197bcd8880193fdc4b6748593c401b9b7e7eb43baaca104c2df810e8795e8d901f387c7dd7db183a90603fd8f01fdc48aa42591b1f6890c05ffffa70301ec8081870803fff7df037fffff067ffc870184f9d70010bfea8f77c3f1fb1dc1b3c92df5ab0536a0d3fcaf02cdc7e904a0d4ecf00296b4b3ab66919fc472bea6ac018ede92820894b28b64ce8de807f08c018daadb0185b6a99411e685f6fc05adcf800202fb82f0ff23c28db8bb0593bdafca0103fbf097077d82808702c083ac95d2029cf3e28460f6c7d903ffe68d8812939bbc70cee48a0ab2898902dfc89efb3291ab988b08a08085070fbffeff1e80850c81c0820301e2f4a8e70308abf8af6d8087a103fff6030183dcd8f70404efafff020282f7ebff0009f7c3ef0112a086c701d7ecc9e5088983d084050b94b68701f4aac7fc70a5bf852ce7dbc79a15b9d3dd9103aabebcf123c7d784f2029be2d4a65984a58c13efc4b40202eef2d3d729ade8c101c8e2aba907fff90a80f1c0c20f83ab01f2eebfe503f29cb0c3b80c9ab4ef8605d2faa08510ac9001feb9e59073abce9c1a82b9ece026a79b6c98fd890247a2e28701a7e79ae605d6bbbcc10692be8b0201e9a7fadf0dba8406e1ccb60001c189d7f701f08445e7d981ed01a2f0cad44be1faf0019ddce5f543f5d4d903ede1e9b023e18c94c00102909ddd870ce7f3814dfe8fbd020197e4cf01ce808bdaeb000a849d81a7006be5b8d71983cf021387cf0105abfae7f700019ea1ef8f62d08ff49509f196c7d901dbf3d68012a8d398e101ede2aaac01028aded76fc783feb904d0eed49ee01caa86b7910124c79e970004a2e69ecf01fbe5ded80d91c1d9016acf9f37f7d90101da94bdeae1cf
def q63 : List Nat := eval% seedRows 128 0 v63 []
def v64 : Nat := 0x2a281838fb801d4eacef1014dd1ff01e9abd402b88581a105f3bceba023aa80c8f3000b81c6c187019786a50761b8c08701e8d4c3e921df89020d8b8fe89f0dcbdab101f5eac9cd2fc3b28e02f88c000c8cf2b74ebcafd1011fffff01acf2df820191c8cfa006a7f2e2e914c6f90602ebd59f0304b6928f000adcbee704d187a70502a6cf9d8f0d8ef6b50189cafdb9035ee1e699af01e58bf9e306e3b981f10ef3be83987394b49e02d4ecf9d011e8eda6910283e7e7a801b3f5d803ba8fab8a03ffe2adb902aef8cac05fa204c190e15eacc603b6bdc1d3c31483f8d9d204b2d1d2b002baa6f0c3058ac50795bdabd348c2a3ab0285e9ffa103cdfa87c0e106e28efb02a2d115d0a103f2c3e2c601b7f0fce105dbbbb8e90cf2abc888049dcddfb5199bcd850772e7c29f2acfcf90930703acebebbf4df1e495b80a9a97c015c6a394c16bdcad882ab9ebeae35badbcae0105c0b2ff0ccedfbb1eb2a5016beeebd70bd8890606e4898f2ce8d8967ad384db000483b58702aef8f1006d84f1a70202a1d8870285f7d2e38207db9cb4825d979ef00badfb0017e48f01bee8908004bae1c301c198c9006baf97f701b582b49971c3a3afc810c8b3a4e808f0a8aeea01c1fbbdd513a3ccb28b04029aa6e18f048cdddbf9013e8ee3e72eb2db71f095ab01988d98a8018be1f3f56285e20aa6e6848908a2c4c9028587e30206899ee70603a1e38adf3bc2e1e1f20d9682e29d2df8ded6f20114a5fcb18f38ce8fd4dc028e95a18505a0af92d90156889f03e50403ea83d76ec5a90202a087e7ff7dd5a2ec028efd88980181d4f798900004aab8e701959cb90290f1fb9802b8c3e5c505a2c9e4a30006a5fec798ff018ed6f2bff002cfeacfac800280ffceefc289
def q64 : List Nat := eval% seedRows 128 0 v64 []
def v65 : Nat := 0x3fbe6e007fca8c40267c689e73fa5fffb1dcb90988203e5bd0402f883ee8f0201befa8f0304bcee8f0fc5eceb0601b69289ff0905eff68f025bf1f4f9af01a8949ac81cd3b4d2c3618286a008d4b0bda10dc1b3dfe10298bd97a305e999fbfa02b8b2fd981fadcbfbd108e292a305f0880764dcc707f48cf802e2cd80c20daa84ba05b684e301a2e386e274e1fc93e90dc0bdfcb102d9eefeb0f039d2ac87a801ebd8a8dd3f9ef90107dc9087058592c908bbcc9102e7afca0cdd83c906dcd7f003f1e1d4aa01ecf3b2f813c7a48c1fddb702e2e4a2800798f4f80498dbe78b08e1b7d0800b82bac18308e5fddd920207d8fdff5dbe8d0008d5e2a73e99c8c50eb0cfd5a01ad9e1070382a4aac702f1ccad02ebeeffba7bf4f6bec04881cd0107c890fde702f8c6fd01a7bafca116d4bf95bb049ba3b102e7f481b302f2bf8af908c8919315a19cf014c3fcfef605dccd80ead03ec786acfb04c1acf4c011bfd98ec301a5d78dd801becb85e6108cab910182afaf880107b7c892b70198dac709ccd1bd01a4c0d5f9f101f4bc9ee907af83b18c03979b9ba00186bea2d9010198d3d0bf029fb48803c3a5c0f3e201a7a9ecb1014a9dad96970fb483f4e4529db9f59001d5a08b0402cfa098870a9588f904eac188019ad4c0e944cbadcbd803b7c0beb2e030aedd0501af01d9f1a709258a8daf01f594e2890a9fa683060fbabbaf0001c6a2aeff0023e2f5b74eaebfd103b09ee38002bbe5c4e10dc4f7f7c00fa0b9db02c882d2e10191a3eab3018ad4a0c9d42082a0a102dd91d9c37beddd02b884a5ca02eae1fedb03c3cba6b10da7c9fafb01aab18802afffc5d08d019cc2a2c2a302959098f5a867dfb9e80191dc9ac106cabdaff8007c97aee72cedb10002e1d9bd970195c3d8dfb105f5c2c38a29ffd702bc8dd6fdabcc
def q65 : List Nat := eval% seedRows 128 0 v65 []
def v66 : Nat := 0x3988b4be0dbfffc8a812abf7a90405b6b6a702039dfcf1e730c493a303018edbb696e703dda6b1830b9fb4dfa43cd6d99e911db5f8860eebb28bc901a0f1e90303a28baab8870deba3a28001c3b3928309e199b501dda5c68905dee4cefa07b0cca8b801cfa8bdc18309cd8fd9f126fa96bdfa11d5f889ba04acdcf4900587a892e5c605e2d7f8b2a03bb7bbdfd06c95c30fc381edf00101c4af0193c5f8cc02b29dcbdb020183dd998703b49f838222a7b7db9134cebfe801d4e4b280020bffdc870197bc8a91718fa598f82dd29ec98008f4aba3d805e1e3889202e3e8f8b924dcbe9dea06ddccce01beb3c9b404e0a6e7d4a410d0a592e202f2b4d68b17a9f6a98309e0f1bd9801d0f39292e8538ae58d893ebed3f1078cccd8e20fa3b0b68801f9efd3a0031a87e9b70affb8c5c234b3dfc4fb0367ffcf08f7feb104cca481920b97bbc088398acea11cb0f6cf0b13b3eb8710dde30399ab92fc6790eef9a458d7d2c9a119e5cc8304e3a6d481018098cfca06e1d0d0dc039e9cdfa804dcf3c3b0bb06b2cbaff20809b7d997039decffcc05ed94e6f90004c7e3cb97058ff3c28304cf838999018accc3f5d001f6e5f930b68cfd9d000683ccd3af03c9a4f785d0729fdee101bfd6ffa9011984dfd701978ba0a9449bfffb0193e0d0880008cab7f722a1e48901b6f5c00193a9cac90101eaacd0870386a48101bcb6d7e5b00412bcfdd70196e8a7d906b8a0bc9d02d392fbbf9801b3eed4b013f19caaf901cde1e8a90601adb5d88f048198d5ab1584b5259e96f10bec8804c3d3c9ab02f9fed826c185ba830211e4c2f702e9a4b3023fffc7f702b8f6f39901ecc1fd8d0399e1a1f8048098e38b01e7efc18a0007fc80870502fbcaf70215d8a48f05c18ba5025a8b84ef0d96db0206e5e3f7118eac8837a9dd01ebaeb08502febdf8fb8089
def q66 : List Nat := eval% seedRows 128 0 v66 []
def v67 : Nat := 0x4a9a39c8006daf4cc8114a6e4fa049ddcd4b30680c1a3d40fdabef801b4f8ccf7db5287f6b7b93badd888832194c180020fbfff03a6f2e48412e8df816cb6fc9229ffa889088b90bced3cb9a7cb7ffddc0e879f3fa4b6821eeef9e80019efc287870602a3bc870201f4c8e7d3ff08f49dac8504c9eeac8002b5fef58009fe91011494ca828701f691f98c0055c7dfdf738092e19904a69596880ad7ea91b001fffeca001586b98706a1edbc891186d9019ac1a9079f81b90403f8d4e6ff0283cbffdebc5fd4edcd03aab7c003cde3f6b00998d98cf40693bacab904bb97d7ec06cbb98ae08c79d6b901fea683b8e803ecab8e93a02480d2ede0028be2b9c5fc059cd6ce85d00adad0800216b0dac709dfbded0207b09feeb70013f79707dfe8e40295949cab03dfe8bbeb14c69b0509838fff1581e79a03ede59ce126ecb521f6a1b7aa048191e6f301fad899d448a291f4a9060897feff056080870403e6ffe8f70aa7ef0101fffff70326ffd39f026ea8b189c70cf3c498a005e0abc1b9019ad6bdfd0009a3f3c2df20edb7ca8901f3c5fb92478499c5ad0ac2ee978b0304feb1b9a9970ce2acca01c5fd89800a9af9ebe905ebf0a2c803b0cebed11c9fd4fa16ece6f4e2788c910625dfa9d8b72bd0d6f4a502d09781040eb7fedf07dffe8c08fffef3089bff8500288fbaef03a0b6a7a525dde0960281eec0f101dff0df8a0005d0f0f70011b88bef08f782a417809e88011fffff03b6c0f0806aaa8580000399c5e2ff0a97c2e802a482e8c60dd8969fe0020287e18f09c6defe0201ffe0ff03f2b1c0b30901a78eefc2a706c9e7dd2cfaf89fda2f96b6930203dfb8bfff0bc4f5d08c13e9d8ac843182c5010eb1c7ff0dc2d5d30880d7ea88e014dcd298a3328285cdb0007b8adfaf0603dab7c9e1b1bf
def q67 : List Nat := eval% seedRows 128 0 v67 []
def v68 : Nat := 0x1a81e2cd001fe892ccd721e08fa4b90695a0c5db1790b48805fba0c0820588f6cf8123e7b8b08015d1cbfe01fbd38ea1ee1195fcc9d82fdbabff891dc1a5dd0108a9fd9acf038cd29399068bd8c0a123bdc7c2fa07db80ca0ce2f3bd96d816a8c8a7c902c8f7ccece257efaf0aacfbd3f40794a4efbae426d5c491080adffdaf05c5bfa7a9028cf69a8c0522f5cbdf02d080a9f49b07d2cb9092007ff0870124fed18705a5c0b18848fef9018bcb86938606ef81d3cf8302d0b1914fb6d7f404df9a97d805a5f4d4802ccd99068af0b3ce4ef5bd1fc9fec3f0029fb2fff30ab3968b02e7c5c69902b0808edd811a81de87ea05a3fcdbf904bf8b80bf801beea3d7a506dff986aa99001491e7a5870101fee4b3f702bcb0d1bd980102929ba39f01bfcdb11bc6a107c4bfc2dd1ce9b704a494c0d4d223979bb3a026f6fcd33eacbef69924fd84a3fd09d5c5cfd01fabe5c98e0426eafdd703e3e8b5a869a9e6841fc29cb903f79edbc201dbc89f0ee5a496920205f7e08704e6b69dfe0b9cbea902aafdcfc90103fff701edfd84b7ba0184a0dba0289c8cb3d003fbfa8dfe70e185a803fbf28e8602af8de8d80cc0b79be005f1e8a4458ab50f81fcfc04d5c5e8f006e8a6f5fb902abff6902cc8fcf8fa08d7bab3882abd830109c8d2a4ff09e9aae38102969eb9dcb102dee6dfd82ff896f804eff683ddb80edcf8d1c90289e3af840201fdd393e704d299e0a21cbbbab231caf10395ab91d80007b7e280f702f1eee9a9031dd1dcc79702998c93d401e2e8bbd80284e8e6d80381c9a1e95789d8b5e803089ec5c18706e9f48b00018cebcdfcbf1999e3e10d9094d3e327ecf92697a4ba807d8208d0c3c001fcc991dc0002dfc7e2bf40bdbb0156e494a5bf21c2f7bb019ac1ccc9090fca9bf70204baad948f1baef5d1021fd0fb8f01bab8e7bb06faa5ad25e1f7ee048accad80930104bb919d81ffff
def q68 : List Nat := eval% seedRows 128 0 v68 []
def v69 : Nat := 0xcd481fba0e006b2b0f4f101c8ba9ae505a6b9dace4dfdafe28106bb8ca9cd011ed3aaa702bff789e3de0015fabfa7a70597c1d4dc01e790d4ba0306f7f5f2ef4387b4a8e00fd09c8a03fe02e2f1bbea02f688ec90098ba88c09f5b595fe09bcb1a3a1980aa8d6d06287e4e4ac07d0edf8fb01219b9ab78f049ea6a482fd3ed5aba101d3a8fc962daaf1bfdb001adacdc1af09d8cc9ad3068af2dbbc58ccc3c8d00706edb7d7e706bff4d118b301d1aff8198aaf9fa20a13bec0870101ffcbff06b2c0fc8c01fbd0a7d1d405b1e4fce31ac4be9dcd5df1b68bd806ed8b98ed198099fcd006d3b0f7f4088dc29198bc01e7cbd1d469f5abd14288aadebb05ddf9d6f81d9bfb9fa04b81e8f08106b49bace025eeb3d00393b48205f9d0a9e80bebd4d1c917c5b08a0d80f7d4f907d99a9f8328fef0d006beaab2f216a0e302f794de90ba06fff5adab01079784da8fe765c192e002beaf9ed802b9b7ccf102c6c9a7916895ff983ffe9eb20280b0f1800ea2fb0309c397ffff02f69da7adc80684d6e0ed4e81a9d808f9f9000281fa808705a688d0d7e145b8f0a048a48ac0b04cff82fbc1010dfad09703fdeff60001ffd08f0718b2ab8f0183cd808014858104d5b1cc8620fea3a9006ef89ce700099c8e80d70007feb4bcf709b1e9b803d6d7df920114fa8d970124adcfdf2897ef880001a484f18703f4bf84fc2ff2b7e10203a184970002d7b8b59701e4b5810601e6facb873990dde0910301c0beca9e8743a9b083aa0ee59fefb90c86beb2f87fa0bfa31bd3efe0e9078bedbf9d3bc18a898820e3bf000ffdf487030ee687b704f683e205db92fee90201c187079394f807fbf08d02f383fffa0102a08bd18cd70598e0c2b6b81cbbc6ca9059e79fa1be2890f1be05e5938fd8a089
def q69 : List Nat := eval% seedRows 128 0 v69 []
def v70 : Nat := 0x7ffdcea002cac4d2a40e86e7e104a1c3a1a801a7f2e48307a1e2879028dc8cd20003ff0895aaf7e1831ae2e1d20abe95aed90db1e998991bd28290cc01fae59398039199d794a374c3f498b429c5f480b80435a2f9acff17dac0e1900aa1fef510fac7e08b08a2b687fa01c4f3eeb908dfc4fbad08e8aaaf880489f4f8f6d802f3f29cfc3dd9c1011fe7fbedc72c90f5c190028591f3c18625d9f745f58ffe08a8aba6f80490cabd890892ffb88a08dcb9f18e0303f395f0b3af08f7dcbaeb029ccfb7e846e6a6b51acfc2a1ec0ca2efa0f80035ec85df0195daaec3fb0be899c4b3f90521c39289df05e7f1e3e303ebded19af20afabcd1f337e99316d9a7c9e78e12f8d881b501a6baf3aa04f7d0f0c807f3fda99a03c5cbf1e80f88aad4ea011a8aeff70009f59097021caf8897028df7cb07f197efba388cd296e001a899d8f7800007d6bfe18f0fd1a1e509edfba603f5ffe68d031fdeff0a0280dfcef897015889dbb3f707edeeda82019ba285b7891de280800a83b6b5dcd8020cda8ac2a716bfc1e0820184fe26eed6ec01d0b1efa8ad0321808087020efdfeff428081092ddffd875fefb4830306d0b0b08f11ffdaf30f8080800203a0c4c58720ff9d85061cfbc98f04b2978d85079fcc8d820bcdd08c0003fff7f700298fd7ef25cf97be09e6bbea7697bca00287b2e502cfbeddfe1aff8901d0bebf0487a08e9c12abdf28a6fae8ae0288a3b8b4da019fbe9f99e805018ef0870f82816dc1c8880107f6fefa8f07dea2defa67a1d7031089abb3af02c6e6e7e610a29286a9d019f296e7aa7ac5b095d507d298bcf81388d391a90baaafff9a02ceee84fe01b9aaaf02a9a6d3de920188b9ba8db81b9280f99002b7d6a6a43ae7acd306bdcdec8bb13ae3b6a3ae05ba8ccffd03c19eb0a0b20e9b9fc2d35895bf0797e0c9f2fbc9
def q70 : List Nat := eval% seedRows 128 0 v70 []
def v71 : Nat := 0x3ade087020b9592a08700018f9ebb8703b799f683fa29d5f4ffa918e3b8a0b3018a8fd8c10e87fce96db586d08576fca3e8018681afd8aa0218aaefb7118da6e50bd4afa59a10d396bbeaea02d1cef53584cedd31f4f7099fa5cb8209f1b90797acbd9c00368ed0ff77aafff80107f4e5df09fd8cae0bca9581c20b90b597a10bf3b4df9905b4bcc88a005acdf386870501d6f08701a4d9c4890bf6bdf6890abbc1b0b147b6a1c00ae8ac9e804dadcb11a9e8b935f3aead01befff48a4bb1fe83aa01ac90a303dfe581e1930193dfd8f1e01191adcd1587eb0187d791b92ebff4820ca6f3b39016eee4d89245e9dcf8c11897e4fddfa10701adb8fce9bf06d3bfab0402c7ccc6a758bf8d8b339d93c0f90588a1aff28333be87d131e59cb0b4099fe0c9cb0e82a1bab9e9031dc7fad709f4c085b5038ab9b70bb5d2ab05e2eccfa8010adcdab18f02a5f89abb9d7ae88135e6fbc7da02b981b7e98b4280e7db0aa989d5a4059cca839a0abfd683fc059def87f10ff0b0eda5b815e9eadece4fc6fe8f9d0004c5c9d5a1f71ed4d0efaa35a8d0aed8098fff85b7883383d6ebfc05bad9d8fe810896c28cf0b823828d8fd1014fd197b70df4cff9f404e3fcfbdb810998f5f780de17ccc9d98c01c1a0c2edfa07a7cfc0a33defb0d9b20badbd0013a785b701c4cb09d8c8d20881ff82ac38f59b8d01cf8a87b801eda79dc80a808d9dfe19d7c09a990107fefeff0341e6fbff02969896099ba99db0038382d488c031e494dcb001f6b02be1d8ada25ccdddb3d312f0d4f9e10ed0ffea81c506cedda8910193b9b083011bf6e7bfff04bbece8c39307cdcf800a82a9cfe4c30704b4a2c4c746c2b104029fc3f4bcff09c8fe810838dfb9e70207bdcb8c87028fb8ae01968c990705cd8083ff0307bfc8ffff02918ba69de80491d382c513e0cce3c106e587fd9e098af58b8bfe9a
def q71 : List Nat := eval% seedRows 128 0 v71 []
def v72 : Nat := 0x18938d84065c9bf3870ec4a2f0980002bfe9e4ef000ce0b7b7e741a780c3a60ec5dee08101b2df87e30fb9aee1ca16adcf039b93f6abc003a7abe1acb9218f8f8df3e33ce7e9f28201de8ff6d9e80476d9e3ef3bf1b0bcb00216abdfef02dc8dbeccb00181d198a3f10190969ae7910289ffc68ce80edbc7b9860e91cdc8fcb013b2c5a4c209d19cc9d300448a82f7010694f194d5f7018cb8f8bcc00186f1eebbb403c9ef83e08829fb9184f3920ab3830e9fc6d7de31f9afceac0bf5daf2d8006dbc9c8f01e4e79ffe019987b3f78b0db0878fd805bfd1bfe28a018dde8feb9b05ec92868209d593ccf113b9e0cdb6b00197cc99de8109ebecd0f508faa9b901cc9a97ee058dca8ddae122a7c2868975d2daa7c00001efb9f2e2b756fc98ed9a0cd881eee907ae87f28a04b1adb7a81af2f78113adaca9824ee4e8a2b9108aa6d5ca1cc8b4b8b003c2f89f07689787df12c9aad7f013b1bce618f682afc001a5a8a7acc80c9781cfa433ce96b4850caea6b7fb03f79a8efbdd0af0d1a0bc01b6f0f307fc9ef0f919d386db8101cff6d3e48123b3ccec811ba59bc4810428d5ceff428a8db10012c0d4f7e70003c8ac8f119ecaa9bbf907f183ed81399ee2f8fa01b68781e9a104a1a6c0dc2bb2a9f0984ddecf8ff305b9caccfb991ddaa2ace80cffcecd8002f7cccf8005decca70e9388aafbfe01bbc7b08d0996f8efd81df5ac0201b69ee7870b9c9180f93c95c390002a89fff73092cad0020aecd8bf0492cedd8b016288b0870190b892c405f79ddfbee826bfb9ea3def899004c0f1bd880cfbe9cad00bb4fcb6ee8007fe864ed9a4dd01ce94d6dba001eac5c7882fe9f08211d4d8f0da23efc0860ff584a0aa4a8db0a903e9a3f50007d5d1ffdf279882ed7ffcf1b900088be70202b983a0872a89adf907f58beda9048adb82d877d58bd2900b92a1040bf8dfc7010bf7ffb8aec0ff
def q72 : List Nat := eval% seedRows 128 0 v72 []
def v73 : Nat := 0x19b808efe1084ddf9bb5cd9f9079bc596c9138beadc8b348ffdc48d050183abf7ff0599f6ad12a180e1d353e08b4e80828808fba8a48905aea88b01049c8a9ca6cf01e8c2b8fbb013d6e96ec1ffc501b2c681a2b101a4eecadbd8178ec40194dcef4bf8c9efed12f88df8881390ddf58a1cc1ae8c8cfc36b1e2d5940039c8bbf9d704b7e1b1a40fb8f38d8312edcfe28e08e2f39a9af013c09091f49132d6ccb7c808e8c288bd51cac901d4a0d367da81090abef3a9bf07fcad9ae802d9de8b1cdfd10427ff899ef702a2a1bceb019e97899e8002e4989cc0a80f89f9da036cd2b4870f84eceb82019b8ee7ad0a8fdd938206efdec6e105f9cfdc95b313e0f8b8cd02e0c0eb928d06dce4c4850538a8eff758e8abb30004c3b706deeaa1b2029de082a60a8691c0d810b1ac8ec38215b1f18c881bc9a892aa22fcc6e1d063b4d0c44fc1dfad08a0fdf7aaa803a5bef0b54ff8d3efc90102fec701cfd9dabec33ac4ba9e0fccd1a5e901e694e9b008a68f86d9e90028deb1dbe703c7b9018ca0c59a1af393dfb004a7d183fbdc3c80d8bca40029b7caaf8f0890c495f2b23c99abb2d519fecce7dc8523bbb1ccfc08f2dbf7e7880fabb5adc0e91ded9180bcca05d58ffed611b6b2c3e405a590a0801987ad9ca90785b2cb010180fe85f7039ac58e91000c83e7d3f70180a2ca978802bfea8b8189070fe08082a70c70ffb8d70103c0bc8f17bdfdfe28bff9ed3abed10007bbe390bf03c4bfb4b4c537e38188b0019d94b19a019cc39d9494638fe50217b9fa84d702b6c1fdfe8104bbbc8d02baa2d5041ba4bc8710afbdfa890798ff8cf003dbf49113f99792c8d40015aac0bdb72cbcbaeee80186e9bbea8802a5edbdaa88000280808f7e031e80808701fffcf60ebfff82040fbc80873ea3faed0ed39f83a12d80808021bff8e106c0bf8ca808dfc2fbfe06a7e70027fe83e706c0bca00cb8ad0fbfbfa381888d
def q73 : List Nat := eval% seedRows 128 0 v73 []
def v74 : Nat := 0x1ecdfeec8806ecfcc126fc92f5abba53d6f3bfd20c8eeb83a4b11ced86d8ec8c010990fab0a70b47c8808f0181c087cd08f4f9bca40e9d968ce80bfe82eddf89003291f1bf19a4fda0ed158eaea1db178acc91da8a02dbf5fbc0fe788fdd8401f18c94800118d5cfddff0aebbcaf85388e89c2b50047ddc0870009c9a3df10bfffbbfb34d9f8d1013ffcf99f0107b9d894cf1194d689dd05b9d79d8304a0aeb3f91ac8b95bd1880607bf8deeff0101e5d0e4868f2fdff48d16e0e08681010cddb7b18f61e2950107b69ff5adcf019fbb8ba1b001a6c490865d8582879113a1d6e09c05b4e98cd011f88687ec01f58ee9d2942cf3a28a4dd5fae416bc9c83c01ecde5e60addf7dc8905c79bab084081fff75ae0cd07c1a0f393c516969e8a818203e7d49cbb8302f0ac830ea9c3dd1ff6aab2e80df5d3ece017b1eb84c001cdfff9ae01becdb8b0dd19c38090ac15ea8e81802eeac5eba102e38cbfd87592d5adf907cbb58cadcd02a6b982fac80120d190870802dab0dfff2eb0efb5b29b01c2fb8eabf402858bedb8c801c3fe89ace901019fe5b492cf1ea2eef9ac01f49ee9f60184cd8f3bed85e6890aa2adae99c901d2cbb10389fa4a9bf1c59921f493d2d809c2828abe1c83c9b597850340c080874c9fa3031680bed5af2affa4d2569df7a108bde48ee30040bec0870beb8f86055fd185af0015bfbed3e704bbcb94e7946095fbed05ece99acd8501a6db2dd3d5a312abeae001fed5a214fdeb81b90aa096bdd90115aa81c0ff3bfcc8941feb938482dc0601af01a1a3071efffdf5d70ccdf1ffd913e1d3ddd8018289fcd10180b5ae84b01ec284a5e608d5d6a5d9f01599ffd4e50be2e6eaa83da1f1ccc013eac4b7caa11afc96a8cc9c0113ce9fbcdf41cb9ed4a91bea828ae105f2998501dbc68d86031ccfc7e3e6a701dec5fdc0d001a792b6c1b413b4faddff988d
def q74 : List Nat := eval% seedRows 128 0 v74 []
def v75 : Nat := 0x11c4b7e894229fe7b8c101b4f0afafd8079ddcf4a29b779ee4e9c901db9feedb0122a5ddafa70fe9a09bab11da96af9bc034a494f7eef810afd2b1ff8201c4a5d4b3019dcdf9e9b259ffbdeef7e946f7c184e0028ac5c70cebffb2fe01a0efffed0ae5e1aca26efa9113ae3d98bde29a15fec2dfbc46f3d360a9bf94000280f720e2a6948315c398a001dea7e998ea639bc701fadd4192ffa82fe0ff8f8901b8afd901beb9fafe2fdff4895eaa81011eda99c2ff04d1deb8b6e11db78288a5095ffec0870a01febb87029ebcf48548bfe69909f4ed000cf882eaef08b79fab0101c7ffa4ff07cb99ea9cbe3ac5ffc29276a7a1c602ad96f6ccb101d8adf4dc059ab7c4ddfa4aabb938c7f48c29ffd71dc1a08bfd01fdfbfc8c019fdfea88288d98dbca9071eadadcf01afc8eeaf001b8e7eac78001fad9058affa2c3b0023aeffaff23fffde50195bdf6a51d8c8287842dfdfdf96abe8b911e81f1f01fb3ff8da101effff4e41da18584815cfbc08101a4eeb502f7bb891ef188a49901a0af82eb930701f5bf5cf2c08305c886c98aa27ebc99b98e06d9e3b4f8fb1ee2ec829278a9c9ea3aa2b69b0dfbf5818046acdb8a88f477e0f68080019cf4d0850deef8d2b881001db5f8acbf2ccfc984f5c107f2f8fa86ec06efdec4ab9928c5a4bc8949bbcc97d78403bab19881880104bef48aff44edc299b020d8b9edf816c2baf9b8029faf80bea904d2c1fb6096afc20106f9e9a3c1a703a1a0cda3a402018a99aa93a702a8b0a69ce003998ea29808ffffbbb902a7aed532c4b98e8225dae8aaa8a903bde8d0968d0ab6b6869eba02908be4e5c805b893fa99da0be8d4ca0bda8ea7c625b9a3e8a0029dbc87bf8002fcc2d1d5bb1fffcb1a81dedc84189e80e201dffc8165f2b2e6a118b9cef58433fab091071abf9af70ccac2e591069ecec59ff601d88bdac08543d5edfdab03e6eea68ed619e4eee1a2e09b
def q75 : List Nat := eval% seedRows 128 0 v75 []
def v76 : Nat := 0x1cb481c2ee018fb9c08402efe782b947c0a682010599b29f06c0dd8b030e92f9e7000e9e9190872db59aa7f907a8e7d8830181b8a2890246e3859f03d9e4f8deed0183a7e8952c82c097f332dcb58e01bc828082018f9bc38017c09eccf80eeb9a89e0e001b1d9b5ca3be49ed80196db81fb8001a7dfedc98101e28bd0c085040498e4affcaf00028881bee772f0b0f823cc84ba3c8586f0cfc80badd706f6afd5a08244a5adb1f802bad5c5ab05c9d3f35ab7f4de01cfbc91dff802baf2ffe88d0745b7b7999f19d4a797f401f49eadab2be5f4a79d0285ecfef833d5a5abfb18c7c2bb8cc866c386d3d1b10daeacece005c3e1e5f101c996acaa8c4e96878add8a022ba8a6d2d72b81aed916f883d2b027dafeaca0158099fdb7f814a781f4891ffed88e0002f7f4fd8741bcf8ad838901c3afddfed00013a4e8d8aaa73befc9ddebf02397db83a1e913e3cfbeeaaa11b4eabb800322dda796e9b71ff2affa02e4c6d48cd80203abb0efe68701c1fdafc58b01b2bcf89ffb0004edd7a6ef01f5fc85bf800101c2c99b9f1dc984e4b574b0c08201d3d2b8d104c4e19ed135c1de8fb262d1c4a78914c4dfef73aef7084ebcfeff01b698950001c6e9baff25c7e8b0fa0f9cb88e94da02afc9d3a0c001be8dc981eb1bdea2c0011ecbe6ff3a95c4abc1c17bb6e4f7c011e6dab2d2f22888e5e2ecb846dbf8a127d0fdc1e00387af9e87d105deffbffed41fb682a4816dbec08605adbf9eac118e82a2d040ada501daf887fb0ddfbfaf9908e6addf81f568d8c9a38102a3fcb786d31e9be3ddf505cc9dfefae80e81fe9fe409fc98ba0dfee1c0d425a9cd8df820d7b28da78d03f5cdf7f90189a481bf821bd981dcb40891fae4d019c9d6848811929e86ac108edebe8bc201bdc0d0931e97fb01a5e9b0d08b0302b5afb9e4871bfbb5fafb03b0f6a58044cbbc9c880301fec6b3e38f0f909ed9cb80249887dfc22389c9deceace8
def q76 : List Nat := eval% seedRows 128 0 v76 []
def v77 : Nat := 0x13b0dfc4f8f20101d0bfeff744defadc8a22af91afb48209eec59ca69061ef88fef2f11facc38faae301b4eb8dc3bca80602bda1a8808700048e88888715bffbfbf001a6adfbfcb200059fd3c2ffdf0381f383fe09a1bcd1fc900e6ef7efff0050fff79f3c91fe8de602edf9deeb02c0dce550fbd702aefffa9c04f8fba318ff8cb2830bb4e89f0101bff7c0970303fff701fc808403118dccd4f79704bac1cfcefa09dbec9fe2943a83c297f002fcfe84867efdf29411e7ee9b1cd2979ed90185d4b702fbf49450c88ec1a8cb01d3c39481d10d8693d1dee00e91c6bf007cdff7df36fffc9a03e0cd9934a08c8a0287ffdf80010f9fff8705e9cae1e134cef1b8a002bbffdfa97ffdf61c8c828fe228e791db893cd797d6e007a9cba2a30e85d688cef905d99cb595a04e9fb4f0ae09898392f6c106ed8bdcaa007fffff56acefa8d91f80aeaf800381ea8f84910181fbb4dbd29932a8d3e20232c9b8af09aeb693bcc43783c5dda2000192eec5bcfcc701e685f887f10191b8f1e3abc008c98788c38e03a781fc820d8c89909b1f9accc18904e7efb08bee70a997853389aebc169ee080c19a04d3f8ccffac11f480808203bde6bb991482b9c4e84d85c39498e004dc89e6c9b003aab586ce910be4e29ab5c207d18ad2848a039f86b106f6ff8582a506cf81c5bdea2aa1e6918a4dbb98d1821f92a6c90203d0e084dbc77f8898d1804de188a6e007f5caf0f4a80158f7ffff35cbeffdfd0bd2fd9bfaed05ba9089879b4e99f884a59101ed84ad91b105a0d5a5f1f8018ec2e6b1c80fa4e58a019ad88ba0e15fd6bd028489e2eeab3394a2e5f8179b94fbd8b938c797cec3c831f7b8b8a903a8c0f3db10d6bea88162868c8d32c8a8e28b179ca1f5949b14f59a9b8c0392bc9cf512cda8c1e00302f9dcfdbf01a495a91fcbd5d98410d7fef7d801be8f892dd3f5e8c88a12c9dfeabd349bbcce8403c4c7a1ecfa0288aee3d081042f8c989c8f0187e2a792d0022fe8fffffa82ef
def q77 : List Nat := eval% seedRows 128 0 v77 []
def v78 : Nat := 0x1acead9ccb9a805a3a49d32aca991ec8574bdc9a785a85e81a5a9dc2f90dac1912ff18691c6a16995d8b1fc7a86c10328c3bfdbdf5ba2fcc0abf90cd4b78cab860cb4948d841ed8e0b88101f0bbfc80900042808080870e04d7fadbdf01d2cdf303c8f7f49c15df93ad93029ef1c08303fe80d1fb3fc385b78002d2c3a68608bbcabc908e0389fa5fbbab912c88bc808201269fd388d2ff005ef39d888707d0d4e8ea800301bdbb8dff5ee0c284059df08b05f08e0205dabca9f757c8bce68e03dae2b7fa41faf18a02bdfeeaf877acb1c0b48003d5b2ddb9900ba08fe3af980024ec99c9e73cffc4eca601bae89bfce02abd878aa907f5aad5e005cbf5cdfcf904d596a10001bfafe705cca001b1c384820189b5eacaaa018ed6f5f8d803e5c9aff18b2097f9c192e201d09bf7c7eb81019feec9000aebc7e6ce9f25d0e9bd9902c18accd4fb05a2bdb79028e6e4d28cc026e3bf978048b6c2b0ab02c5f3a0d2d970dbf4988bd00281ffdfe34fa480ab8201abfd9acd7ed28285a9158e99d6f2bd149cc2a8b5c854cfacd6d92980d8d5a9033ffc889701cbcff8f603f6efa7ab010180c4a9a8eee710ceabc0d624e8f0b3a905879cfbfac10226cac8bddaef03a9a6a6a4d801bae4c4b0f48206bd9c8057dba1b1a525f4ffa684b979faa187ea019be4dab6a20cc8c094e3d249cdfe8db7d034e2c5db8916c8d70304b9aec484df1abdc3e8fa01e8dfc083039fa2a2aa0299b7f9b18b021280870101eac088f7010397c5e7ff48c3fd8ef6039293969d23d392c29b24d5fda4edf2019899a0be8461cf9090b6a315a080cbb89923849efeb9b851b181e9c394068cecbc9189051deac3a3ff0ad1d2bcdbf842eb98808a0692e5d9e32495a586e9d85bbcd30401d8c883b702eaebfcc02ad6bd071afbeea48f04d7dcfcac249ee6dfd128dec0b5f00041a583c9909f02d483b0c0830219e2ee90eb8703c6ffb8efe003db819786eb010985bb99bcbf1cdb8021fae5df99b9259cec9bc8469496eebb988a
def q78 : List Nat := eval% seedRows 128 0 v78 []
def v79 : Nat := 0x885a8b6a8d201abffffed9201f2eccd87fb04c3e084d901e9f8d4cdcda801d7d98997b38807e5f5b686d34ed9da8ec249a9dee481e01edfaad0a7a178d8e1aba9d815ecaca9af8d05bd95a4f48102b58286ab08ecb8efd3fa0198b9d6b89003e3a28be1c806b59ca29401dec9cbc685012fe690888bcf0ac887aae1b20ea09093c280039bf994fcc801e7ee8a9fc4993db1efb29ca201aedba4a9f2c80588e5b7c8c20207e597d6dba701eed6e5cbe001cbdaeae7fe149ed385e9e00181ffb8d4e84cffe3b10181d4f39c9a24af9f88cfd80bdbd9e3ccd817a2de81b4b805fca79b8901d09cc3ffe20186e190eea1f80192c8c5e4a801ed8db5910194aac7cefa2cb6d886b58143fc8e94b10195a89b9cf91889f5f8e7920cfcd395e29875a7b6eeb86d8ac383ccd351bcf701c8a6a58a994aaaa719aa96880188db82cae358b5fe82c3e211ee96f7aa0380d9ef8bb1910aefa88b01eea092ccb8b10a918586892ba0facdac06a28fffa201b8b3f480fc5fa08483e801e1bab3fd9a43e0b8a6ea06bcede2aea001bcf7afac831befb5d50201c2fba7b708d8e10413c2bd86d6df0605829880870502a5dfddff0259fff1ff0521fffebf01d5838b007adc80b1df020381efebff61ffb39a03b38c851f8cecb4e1f448efe080f974dedcee8a0c82a5d3b4f912b1d7b7cb882fc6e77ede829c861bef8b0137c695f3f702fef38986019fc2d390ff90148bea9bbef80af483dcf988030385ffa79710fcfdcfea698afa9ce002f2bfeaa1018be1beb8e024e884a001aab790b58142b88dc7f827f58fcea4b00291ce80a4cdd10cb7a5fbbe8a12d6c2a3a88053d6afe90263a3a8e4bf7a9fb3a0c21c91e5b983ca1ac785e8cbd804afbdeb8ca8825ce592888c01a384ff010785fd8aa70cbfcae3d45ad3abd3cc42d2af2c86babda2cc08eda2d39bf829f5f4828101d2fb97d276c68cc0ab019ba9a3fb85eb06ddc6a709a7fef792b247c3988e8aa801c99fa8dfa506e8909c80a806daf702f8e8c9a48432f299c7a00becc6d8b4e503feaf80808b0501f6afbeff43b8c0fe04a5d7fc940262e9ace49f67f6aceea6bfca
def q79 : List Nat := eval% seedRows 128 0 v79 []
def v80 : Nat := 0x1e1d6c5c98402ad8beffdf93cfbdbdaecf208abb5c79eda07dcd08ddef240dab9e89bd476f78dfbfa02e6eb9d0db7ff8fa206a581c901b6c3e0efe802879dd0a2f7a3028df7fbc4ec0ec1d8af900895beba95f40184ade8e985fe0dcbc0f294c613a49bc2e4ce07eba0f499f80182adca99a4891fea8b1695d9ebf68907da879f01c5abccea8cc134aaa6e897b802fdd3de92d5c206d882ea89f3c10486bedbba8020e0aebed14c84d0e6c20297e1d6e3eb0003f290e99d870ff489eda1b10389f3c3b4b02984feeef2990580bfaeec6c83d58988000cbfdabf9f5895a9a0fa8d24e9ff90caf801f08e809fe202bfb4a88995d93ecfcaf6c6ca048f818090000490fedef70ebfff8409c6bfc295029fffdaf007fa90c58105e7fec0830facaf8101e688e0dafb77ceeae5890382dfcdd6e219e0e8a8c309effbe8dfe16bf89be7e5860297e8afaca20dd4eac18beb03f2ef90e1e3b20bcdaebdc933cfe3f2cbbb02d8e0e6e3d0c104e894ebc3e006fad490c2bba158e08fedfb800312caebd98d8f01ad8efaa08202b09ada8faf9004bff1a501b1dbc893f1e606fbccb78d9a05cca0e3bfa9229199faf0d20992a1b6867abb83e302a5a494a902b4fbf49b8831eae1acbcd5029e9c9f0e97eeba88fa1dc588c686fa07eed6b1ecb002b7eb90f7abe229d5f0a20002ccf8fc8ce5bf0ca287dec2288791028699b3fdb813e69c82c85fdbde9c81bb0b8ba4930301b4899ae48ddf05b4f193f6f802f3c7828b17e8fbc1a7e875e987f2138fa2c3a605f2cb0cb2dbf480019d9c8ffd8a0205bfd0cbfaff04d5cd0afa8fa501b5cbfb0106cff1c9e70cb5dbf3a20695da990182c680ccc42fc8b2f39b038693d58210f3b7adbe8b05fee6848e23efe5013c928df1e9ff06f9a7e5d180038cc3a3bfa401b3beabf8ed09d39bf79002f39eeffbf513b196aa8ff102c1bef08b08f0a5d08301b9cb908f8101f680e1c5d6e116c682fec6e0016cfec685e3bf03a5f4b5fec28001b0fef9c48856c28d94f6a2019793ddc79942b5948cc904c38d98eaa201e1bac8c6c9bd26bdd394addd31b7aa80ffd80797e0af8101a1e4fbccf801feda8bc7e59201959bd7f6d204fbc50062e298e99f01a6cc84f3ecfc9c
def q80 : List Nat := eval% seedRows 128 0 v80 []
def v81 : Nat := 0x2a93eb8688e339ad8198b4a01ed885d0968017eed890a4c907a2c9e0bfb6b81886e4ba87ad08a7b0dda3d6dd0403edd9c3bfff04bee88ffc8a018cc8e7e6d7e0129494fedcd21ff6eeb2f18b5d88ddfa9bd001e4c591c2d816cba480a305ffffa004a5fbcdf8d8048d8add94a7a014d8fddfa5e8029db3e097b6d526d09a99bbb027fdce8dcd88000198d3ec84b7cf0181f3e4bb88b002a198c4853a83c30187888ff8d5a108ed9dedaa8ee00eb8e8d0c594890118809fffff0888deffe503f79fc0a404858fdd968501aea7e9d4dbf853c1eccdb08b04fcce9e91b6d851d6f8adaba215e9c32bdc95a2d98013b69eda8801839ff7e303cfb4a491a456d8ebb10601f8cfacbf8706abfaea96c001ec9af696eac20c93e9d7cb8c07d6bf8ce1d0d022ccdaf992a301e6bccdb89df104bbd4e8a3faa00dbef7aaccfcfb33affe95838106e7c5a5e9f58e0599f7d892c902a2e8f2d7fe9c01a9b9d081a804fec6a3a5f404e98bf9c0f90988e6ffc923da94acb5c232d0cae5cef90cf5f1f8bc8807ffcb830001ccc6cdfbb8ff07faa9f98b890de9969305a3cd04048699b3e9af8769a6ffcdf6da0daaeffeba05d88fdbd8f106d4ebf3f0c48003a4949780abf10b9ea1b7c4b104b6a6c3c369ab89a503dbf8f3a50fe08abae34dd98ba08403c3fcdcc0a21dcdbeabb6e002e98e80afe207baf3c0b178b5aaffe89d13f992cedde30389948faca90b87e494b8bc59b0f9e39820e6e09ffc890aaed92483a3019d868f0c05f983dff734e0d502f1c1bfa48c03fff3f904b4b1a6800afbc3a18e01a9e0b4cd800bf4f3f0fc74d5f3cb84cc039ee3a3df8ea10ebae485afa316d3e8d0c7830199d8f9afaaa61fb3f0e48b9802e5eff6ecb806d6d9bca1fc9301a29489f89fb80be88ae90dc2b4e2f8cb0197b8c6d48303c4d394f1aed801abf7e08181ab03ee85e4fff803fc8bdafac1b852b38d0294f594e8b20701defbf5f1a7011c8384e58703e689f0b1b3019ed9fc9fe2d00be3c0a4bfe102bbf9ddfaa7e10787f9d8c1faa43299b5ecb1d01bc0858e8efa02aebab1b8db6ce79bfbf3fb22ada39cb38c078b90e09fc02af8b102b1e480f28903dfbe88c1cbc803c7959bf8d9a902c6e3e7e38047f1bad7c7c848dffde002a3ffd19e8196c8
def q81 : List Nat := eval% seedRows 128 0 v81 []
def v82 : Nat := 0x23eeaec0870001a0aeff50df8f87940007fffeff049cafa982038afcab90f80dd3b7ebd08206f288d7fcb098042080dee0b71287e4c91285bdd389b0d311ebc8a0a4f504f2b7a6b0db8862a9f14ebeedece58423a2a0e2a9dd1a97bfe6c6e0a11481b79eaaac80169087aa87b69013e58cd4a683c308b9939ee0ceaa10a2d49eebf38e02f7938e99823bb4e6f6c6803cabeb2fdff4d5c08e13b0f3edf90882ffabf90109d7e0b08730bc81efe909c5afcf9a8222909ef1c58fa004dba2f8a6a7810283deb4ecaff802ffffee808108ccce96c480940db0b5c3f98e02a2af87059e94b3d4ceb52cc2bfa8bcc006c78eaaf7ac8011a3f7f9dd912cb9f7a7fe9df305d1c9b3aed80102d2bfdfcdf748b6cf98ba4c89e5a6c08901a8c1dbc8f6fe3efff7e207cda0c290a617ffcec08107fef3c18303d0e0ccbf82028dfafcb1c58101e68493fffc8a062fd09fffff0a8592c8beb2d901facf87e28db00040c6bb95970ec0fa8fe00b80f7aaeb8104d3c5d5e5c837b9a789e9c103a8a2e2ffe5810fb0bef9897ee2c900018cc1e1cf871396f3cda3a910b19dc3e0bcd10192aef7ecfb8002169ecec0870005bed3f8998716eb8db9a3b802c2ed94b6a4920898d48bd0ceb81be49cc4e7e58909fdadfa84f00e80d3ddfbc68803b2f6c4850494addbe9f9d90cd0809b96a302bba0a5eb519cbeb2fead7ed19691c2830be3f50a06e6ad80b3ff038695d3b39102f693b5a49cf3001fdff8bbc48f13aaceabf909cdbf8ffad48411e8aafbec802ff0d73aa0da8880830d81ccbfffcdb105d0a4eb91e6e627c795cdddf04e98ca88a9811b8fb0a7d1800225c5a4a88705ddc6e5c4f93e90e4ded9890c9be6b58b01f483e8cff5fb08e8d1f4d7a827b4f7dfe7cb16a6869584b142fcbfe88bea060c9bb8a3ff34eaddc3c005caf9cdecb9048edfa108aef3d2caec833de0f08a03a7e493cec960e5e912a48cf4919d02e2fec19780f90ded9a80d3f5a909e79bbda8fb8800108fd580af012affdf0105a59fd5e18f02f5cf80c9f41ed48102d7ff87b0a080088ab5f9b0dc8002f0ada2c880258ed2fbd78207aceff1ca948d09ab8aaa9df3f90597a8b9f69d822ee6fcb4cfa002fbb1f91fbe93cf91fe0682d58717d4b1df98f10797b8f3ad9004eca1daded8b1d8
def q82 : List Nat := eval% seedRows 128 0 v82 []
def v83 : Nat := 0x18ee6aee7f18213fb94a4e4b8d802e58eebdef2b2e1789edfa59eab04e0d4a99c8ca00affdbd8d7f1f81fc0debe80888102cfb3f884883193c150bdf9b987d7e40fc180e0f7e2a25bffe9f4c1fb21988a83f08802ffffffffd0801fbcaac3edc380019f9aabfad097885aa8f3dc93b5da0ceabb9501c5f592aa8999890196cb88a589d6c808c39bdaa4f4d001bb95c1c4a7cc814ceaba948bb78101df8ecf928f8404cdb593c0b48a018f9de1c08205a6c8df17c1dc8280830c82f2f7bac5f10bd789fa97de8a0297ded394a4a3b002bab59cc7a967c3ca8db3ac1594e180d3a48a7ffc81c0810298a8cfaf93c4b868d8caa4efb7c20980d1d19e94890834e1ec98c9debf149ed79ebbafb8011ca9c486fd95e701cfa8c4c1d901b2c4f3f5c1ac84039dbbf48dbdda04f08e8df2c0f301d8bad3001fbffffffc8f11e7f7ec83f80fceb7c794808a001fa0c0fdfc8f1fde86c7bb3fbebefcc601fbfc8a2fe1a2a1baa8f30fc2d880f6ab882ad8b78fef8101d380b93dea81bac5dfd30e91fa9db20584faa5c982ac04b5b483f7b5d83b92e8c09cfed158acdbfd97bb901497d3d2cb98a34296efd7b7f1e325a6d0bec8a15daee1d9cdd5a90c96c09edbec880acc9de0a2b31a8ad2f2808c950481afabb09212bdc0c5e0810fd691eed048a1f3fcd1b20fd09680808a0108d493bffcf711a088c2838804028e93d481b3e70be1bca5e192a039abb3ba8323e6e1fee8868219d1d2eac08068a5f9ed95ba800ad6a0bfbaf1fa208bb3f39a81e129abc6cad8ab3aa4c6bdf9f480011be3eba79c87041efdecc5b3b48702d399c6e0b38009bbc591f983880ff5acba82013cadaa9ed19bbf0c8ca2ebd6e4c11bd6bcd29880810dcdeacec39cfa58dae490decf8849daf1e7dfd901d29a8f03f7a38fe216eff8d8d9a503eec8adc0cbac4ea2d8f10263ff82808f0be3cde90130c1f7e4f70edbbe88bf95015080fdd9f723fcfa82880c80a4808307f4fed4b7e007f6faf38fea806f90bba1a617efd2ffc2bd8a011e80fbfff7029b81eee818ec9cead1ca07d89dc5cbceda20e1a8e8a98b418ad8e6bb87f82bf7f6eedda7c106c9ffc49bc308f294c888bcaa01a1fbfcb4fc9914c18fe9e3821af3ddc3a7df9002e88ad4b0b6b0208fcc80018efedafcadb10290fba2f3d1d40dcc8ab5dd8e0119f0d2b281c2ff06a693b5919d8214dfcce4c0f0800be1cea3feda810bfdb4affffff488
def q83 : List Nat := eval% seedRows 128 0 v83 []
def v84 : Nat := 0x16f0bac5e1b1cae9e00bc1c4b991fff3f6981f8c9dc2fcce9f90891fadc2918babe08f803cd2abab84c5c0818111978f94a3bf9c808802eedeb3b9a5e3fff10e86cbabd8b8808101f1df89a7c58494816aa9f5cffce8ac89019efbbad5018bfe8e90d2dbbdfa0480e090bcfff28a2ffff9fec08101c0bfdeedff90e49442b888e5a3f0ebf11ee6e4938ca1b08276dcafb1e2fde4921dadeeb0ab8be7f04aa1e6b788d3c48317ffb7fec08130b3ceec88d8e88129efa7e59ef09a8112f08df08bc7fbf802bdc4ed8f14e0ef96d4f2888b1ee5b691d9a3a180079ac8d6a7dcd9830ae9eef5c9a9d3c0042884a6bac8e3eabf0ce4d780ecb6c28c178dead70182d1f9ffe3d3d816a8e9d5a0e8c6812796b9c6d4da0381ae81a6a995d2068093d8819ffbf847fffcd08313affefaafe802bbeaad0ae3ff828c9ca7a41daef1968dcaa58a0d9efeddf299b6fc02ed8cf481bcfeb43ef4c2928bcfd06c8aabe6e201e0f090e1c4c88016f0fa9fba85c1d104f1da9fbfa8b2000bbf90c7a3eb8da70682c494e0afed8006a7b3a5fbbab685038cdb98cb95e7b10cd5b0aa97fffdd302fff7f0c7c080810103cff1a0818704fee3d8dffdb08401efefebd6dbe50ed2d3db8ab782d808ecd8e7d6f4f7c904bccfd8989247c887c8c5a1f001c7c5e2f6d8811ad4e1f117e9aac2afe282028cc4d88ffec78110b7f485bd858306c284e3ffc0ba8208b9f19fffe086850a88c0ba848102b69483cfded2f90202c3a08fb4b0d0ef17df8dfee6929a02ca9fd9b3f893e605ead1ff88a8a0b226f2c7b50021d4a89895a6df0af396ee96dfa908fdd6c193da13afb8a19396b001bffb91c59f99e903f2fc8302bfb1dbedccb38e01c8c4adb785d68005fc848e9efdf9830483eaccbcf5c1b60c95b3c2c8bed0029f87fec08263b6abc2c0880ba0a1c0b9c5fa01b6e0ebd3c7b98108a1ebe9ef9c8903b7dc86bfcbcea0019bc7a68bf596d902ead1fced90c68002a3c2fef5f7f98111f495cdf4ce8112af97e0b3a78444e6c1bad6df8823d5cc958fa38046e5bedcb7f493fa
def q84 : List Nat := eval% seedRows 94 0 v84 []
def ps : Array Nat := ([q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15,q16,q17,q18,q19,q20,q21,q22,q23,q24,q25,q26,q27,q28,q29,q30,q31,q32,q33,q34,q35,q36,q37,q38,q39,q40,q41,q42,q43,q44,q45,q46,q47,q48,q49,q50,q51,q52,q53,q54,q55,q56,q57,q58,q59,q60,q61,q62,q63,q64,q65,q66,q67,q68,q69,q70,q71,q72,q73,q74,q75,q76,q77,q78,q79,q80,q81,q82,q83,q84].flatten.mergeSort (· ≤ ·)).toArray
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j0 : JumpBook.Page := ⟨eval% tree ps 10 0 128, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j1 : JumpBook.Page := ⟨eval% tree ps 10 128 256, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j2 : JumpBook.Page := ⟨eval% tree ps 10 256 384, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j3 : JumpBook.Page := ⟨eval% tree ps 10 384 512, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j4 : JumpBook.Page := ⟨eval% tree ps 10 512 640, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j5 : JumpBook.Page := ⟨eval% tree ps 10 640 768, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j6 : JumpBook.Page := ⟨eval% tree ps 10 768 896, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j7 : JumpBook.Page := ⟨eval% tree ps 10 896 1024, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j8 : JumpBook.Page := ⟨eval% tree ps 10 1024 1152, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j9 : JumpBook.Page := ⟨eval% tree ps 10 1152 1280, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j10 : JumpBook.Page := ⟨eval% tree ps 10 1280 1408, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j11 : JumpBook.Page := ⟨eval% tree ps 10 1408 1536, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j12 : JumpBook.Page := ⟨eval% tree ps 10 1536 1664, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j13 : JumpBook.Page := ⟨eval% tree ps 10 1664 1792, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j14 : JumpBook.Page := ⟨eval% tree ps 10 1792 1920, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j15 : JumpBook.Page := ⟨eval% tree ps 10 1920 2048, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j16 : JumpBook.Page := ⟨eval% tree ps 10 2048 2176, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j17 : JumpBook.Page := ⟨eval% tree ps 10 2176 2304, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j18 : JumpBook.Page := ⟨eval% tree ps 10 2304 2432, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j19 : JumpBook.Page := ⟨eval% tree ps 10 2432 2560, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j20 : JumpBook.Page := ⟨eval% tree ps 10 2560 2688, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j21 : JumpBook.Page := ⟨eval% tree ps 10 2688 2816, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j22 : JumpBook.Page := ⟨eval% tree ps 10 2816 2944, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j23 : JumpBook.Page := ⟨eval% tree ps 10 2944 3072, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j24 : JumpBook.Page := ⟨eval% tree ps 10 3072 3200, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j25 : JumpBook.Page := ⟨eval% tree ps 10 3200 3328, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j26 : JumpBook.Page := ⟨eval% tree ps 10 3328 3456, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j27 : JumpBook.Page := ⟨eval% tree ps 10 3456 3584, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j28 : JumpBook.Page := ⟨eval% tree ps 10 3584 3712, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j29 : JumpBook.Page := ⟨eval% tree ps 10 3712 3840, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j30 : JumpBook.Page := ⟨eval% tree ps 10 3840 3968, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j31 : JumpBook.Page := ⟨eval% tree ps 10 3968 4096, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j32 : JumpBook.Page := ⟨eval% tree ps 10 4096 4224, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j33 : JumpBook.Page := ⟨eval% tree ps 10 4224 4352, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j34 : JumpBook.Page := ⟨eval% tree ps 10 4352 4480, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j35 : JumpBook.Page := ⟨eval% tree ps 10 4480 4491, by decide +kernel⟩
def jumps : JumpBook.Index := (.fork 166610968543 ((.fork 2967949447 ((.fork 100559971 ((.fork 4632871 ((.fork 388111 (.leaf j0) (.leaf j1))) ((.fork 30413287 (.leaf j2) (.leaf j3))))) ((.fork 432589447 ((.fork 205668223 (.leaf j4) (.leaf j5))) ((.fork 867687367 (.leaf j6) ((.fork 1690301287 (.leaf j7) (.leaf j8))))))))) ((.fork 21662494207 ((.fork 8319974911 ((.fork 4898937727 (.leaf j9) (.leaf j10))) ((.fork 13514309383 (.leaf j11) (.leaf j12))))) ((.fork 51040386217 ((.fork 33285860863 (.leaf j13) (.leaf j14))) ((.fork 76604829163 (.leaf j15) ((.fork 111923800063 (.leaf j16) (.leaf j17))))))))))) ((.fork 5472423378943 ((.fork 754239311431 ((.fork 339441216013 ((.fork 252742548991 (.leaf j18) (.leaf j19))) ((.fork 505510087021 (.leaf j20) (.leaf j21))))) ((.fork 1591196738161 ((.fork 1068648612991 (.leaf j22) (.leaf j23))) ((.fork 2374981241923 (.leaf j24) ((.fork 3551394017791 (.leaf j25) (.leaf j26))))))))) ((.fork 59503569403903 ((.fork 17037967499521 ((.fork 8830452758527 (.leaf j27) (.leaf j28))) ((.fork 33805750795903 (.leaf j29) (.leaf j30))))) ((.fork 420541912056703 ((.fork 152319807193087 (.leaf j31) (.leaf j32))) ((.fork 1919867619966847 (.leaf j33) ((.fork 558444083803062271 (.leaf j34) (.leaf j35))))))))))))

end Seed
def jump (p : ℕ) := Seed.jumps.get p
def hitPrime (z : ℕ) := z/32
def hitJump (z : ℕ) := z%32+1

def RowData.valid (r : RowData) : Bool :=
  verifyRow (r.hits.map hitPrime) r.k (2*r.w) r.cert &&
    r.hits.all (fun z => hitJump z == jump (hitPrime z))

theorem next_dyadic {R : Finset ℕ} {O F : List ℕ} {N t p i d : ℕ}
    (s : Feasible R O N (3*O.prod) (2^t)) (hp : p ∈ R) (least : ∀ q ∈ R, p ≤ q)
    (hf : (d,F) ∈ splits O) (eq : p+1=2^i*d) :
    Feasible (R.erase p) (p::F.reverse) (p+1) (3*(p::F.reverse).prod) (2^(t+((p+1)/d).log2)) := by
  have x := next_state s hp least hf eq
  have dd : 0 < d := by
    by_contra! h
    have hz : d=0 := by omega
    simp [hz] at eq
  have eqi : ((p+1)/d).log2 = i := by rw [eq,Nat.mul_div_cancel _ dd, Nat.log2_two_pow]
  rw [eqi]
  have perm : (p::F).Perm (p::F.reverse) := List.Perm.cons p (List.reverse_perm F).symm
  have prodEq := perm.prod_eq
  have scaleA : 3*O.prod*p = d*(3*(p::F.reverse).prod) := by
    rw [←prodEq,(split_resources hf).2,List.prod_cons]; ring
  have scaleB : 2^t*(p+1)=d*2^(t+i) := by rw [eq,pow_add]; ring
  refine ⟨x.primes,fun q h => x.reserves q (perm.mem_iff.mpr h), perm.nodup_iff.mp x.distinct,
    fun q h => x.free q (perm.mem_iff.mpr h),x.absent,x.floor,?_,?_,?_⟩
  · simpa only [←prodEq] using x.ledger
  · have h := x.below
    rw [scaleA,scaleB,mul_assoc,mul_assoc] at h
    exact Nat.lt_of_mul_lt_mul_left h
  · have h := x.near
    rw [scaleA,scaleB] at h
    apply Nat.le_of_mul_le_mul_left (c:=d) _ dd
    simpa only [mul_assoc,mul_left_comm,mul_comm] using h

def Dead (N t : ℕ) (O : List ℕ) : Prop := ∀ R : Finset ℕ, ¬ Feasible R O N (3*O.prod) (2^t)

theorem shape_no_internal {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ}
    (s : Feasible R O N A B) (hp : p ∈ R) (no : ∀ q ∈ R, ¬ q ∣ p+1) :
    ∃ i d F, 1 ≤ i ∧ (d,F) ∈ splits O ∧ p+1 = 2^i*d := by
  obtain ⟨i,d,hd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=p+1) (Nat.succ_ne_zero _) 2 (by decide)
  have pr := (s.primes p hp).1
  have pgt := (s.primes p hp).2
  have evenSucc : 2 ∣ p+1 := by rcases pr.eq_two_or_odd with h|h <;> omega
  have ipos : 1 ≤ i := by
    by_contra! hz
    have : i=0 := by omega
    rw [this,pow_zero,one_mul] at eq
    exact hd (eq ▸ evenSucc)
  have cop : d.Coprime (∏ q ∈ R,q) := Nat.coprime_prod_right_iff.mpr (fun q hq => by
    refine ((s.primes q hq).1.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have hdvd : q ∣ p+1 := eq ▸ h.trans (dvd_mul_left _ _)
    exact no q hq hdvd)
  obtain ⟨a,ledger⟩ := s.ledger
  have dd : d ∣ 2^a*O.prod*(∏ q ∈ R,q) :=
    (show d ∣ p+1 by rw [eq]; exact dvd_mul_left _ _).trans
      ((Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hp).trans ledger)
  have copTwo : d.Coprime (2^a) := (Nat.prime_two.coprime_iff_not_dvd.mpr hd).symm.pow_right a
  obtain ⟨F,hF⟩ := split_of_dvd O s.reserves d (copTwo.dvd_of_dvd_mul_left (cop.dvd_of_dvd_mul_right dd))
  exact ⟨i,d,F,ipos,hF,eq⟩

theorem weight_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ weight p := by
  have hp' : (2:ℚ) ≤ p := by exact_mod_cast hp
  unfold weight
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem jump_pos (p : ℕ) : 1 ≤ jump p := (Seed.jumps.safe p).1
theorem jump_excludes (p j : ℕ) (hj : 1 ≤ j) (lt : j < jump p) : ¬ (2*j*p-1).Prime :=
  (Seed.jumps.safe p).2 j hj lt

theorem edge_floor {r q : ℕ} (hr : r.Prime) (hq : q.Prime) (rgt : 3<r) (qgt : 3<q)
    (hd : r ∣ q+1) : 2*jump r*r-1 ≤ q := by
  obtain ⟨m,hm⟩ := hd
  have evenQ : 2 ∣ q+1 := by rcases hq.eq_two_or_odd with h|h <;> omega
  have oddR : ¬2 ∣ r := by rcases hr.eq_two_or_odd with h|h <;> omega
  obtain ⟨j,hj⟩ := (Nat.prime_two.dvd_mul.mp (hm ▸ evenQ)).resolve_left oddR
  have eq : q+1=2*j*r := by rw [hm,hj]; ring
  have pos : 1 ≤ j := by
    by_contra! h
    obtain rfl : j=0 := by omega
    simp at eq
  have bound : jump r ≤ j := by
    by_contra! hjump
    exact jump_excludes r j pos hjump ((show 2*j*r-1=q by omega).symm ▸ hq)
  have scaled := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 bound)
  omega

def chainWeight (p : ℕ) : ℚ := (1+1/(p:ℚ))*weight (2*jump p*p-1)

theorem jump_floor {p : ℕ} (hp : 2 ≤ p) : 2*p-1 ≤ 2*jump p*p-1 := by
  have h := Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 (jump_pos p))
  omega

theorem chain_le {p : ℕ} (hp : 2 ≤ p) : chainWeight p ≤ weight p := by
  have hf := jump_floor hp
  have floor : 2 ≤ 2*p-1 := by omega
  have hw := B_anti floor hf
  have nn : (0:ℚ) ≤ 1+1/(p:ℚ) := by positivity
  have pos : (2:ℚ) ≤ p := by exact_mod_cast hp
  unfold chainWeight
  calc
    _ ≤ (1+1/(p:ℚ))*weight (2*p-1) := mul_le_mul_of_nonneg_left hw nn
    _ = weight p := by
      unfold weight
      push_cast [Nat.cast_sub (by omega : 1≤2*p)]
      have u : (p:ℚ) ≠ 0 := by linarith
      have frac : (1:ℚ)+1/p = ((p:ℚ)+1)/p := by
        apply (eq_div_iff u).2
        rw [add_mul,one_mul,div_mul_cancel₀ _ u]
      rw [frac,div_mul_div_comm]
      apply (div_eq_div_iff (mul_ne_zero u (by linarith)) (by linarith)).2
      ring

theorem chain_base {p : ℕ} (hp : 2 ≤ p) : 1+1/(p:ℚ) ≤ chainWeight p := by
  have h := jump_floor hp
  have w := weight_one (show 2 ≤ 2*jump p*p-1 by omega)
  exact le_mul_of_one_le_right (by positivity) w

theorem chain_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ chainWeight p :=
  (le_add_of_nonneg_right (by positivity : (0:ℚ) ≤ 1/(p:ℚ))).trans (chain_base hp)

theorem chain_step {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (qgt : 3<q)
    (pgt : 3<p) (hd : q ∣ p+1) : (1+1/(q:ℚ))*chainWeight p ≤ chainWeight q := by
  have lo := edge_floor hq hp qgt pgt hd
  have elementary := jump_floor hq.two_le
  exact mul_le_mul_of_nonneg_left ((chain_le hp.two_le).trans (B_anti (by omega) lo)) (by positivity)

theorem chain_ratio {p : ℕ} (hp : 2 ≤ p) :
    chainWeight p = ((jump p * (p+1) : ℕ) : ℚ) / ((jump p*p-1 : ℕ) : ℚ) := by
  have j := jump_pos p
  have jp : 2 ≤ jump p*p := (Nat.le_mul_of_pos_left p j).trans' hp
  have hh : (2:ℚ) ≤ p := by exact_mod_cast hp
  have jj : (1:ℚ) ≤ jump p := by exact_mod_cast j
  have hhj : (2:ℚ) ≤ (jump p:ℚ)*p := by exact_mod_cast jp
  unfold chainWeight weight
  rw [Nat.mul_assoc 2 (jump p) p]
  push_cast [Nat.cast_sub (by omega : 1≤2*(jump p*p)),Nat.cast_sub (by omega : 1≤jump p*p)]
  have u : (p:ℚ) ≠ 0 := by linarith
  have frac : (1:ℚ)+1/p = ((p:ℚ)+1)/p := by
    apply (eq_div_iff u).2
    rw [add_mul,one_mul,div_mul_cancel₀ _ u]
  rw [frac,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero u (by linarith)) (by linarith)).2
  ring

theorem roots_bound {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
    (s : Feasible R O N A B) (high : 5 ≤ H) (C : Finset ℕ)
    (cp : ∀ p ∈ C, 2 ≤ p)
    (cover : ∀ p ∈ R, p < H → (∀ q ∈ R, ¬q ∣ p+1) → p ∈ C) :
    ∏ q ∈ R, (1+1/(q:ℚ)) ≤
      (∏ q ∈ C, chainWeight q) * (weight H ^ O.length * (((H:ℚ)+1)/((H:ℚ)-3))) := by
  classical
  let F := O.toFinset
  have ids : (∏ q ∈ F,q) = O.prod := by rw [List.prod_toFinset _ s.distinct,List.map_id']
  obtain ⟨a,hled⟩ := s.ledger
  rw [←ids] at hled
  have pr (p : ℕ) (hp : p ∈ R) := (s.primes p hp).1
  have ps : ∀ q ∈ R ∪ F, q.Prime := fun q hq =>
    (Finset.mem_union.mp hq).elim (pr q) (fun h => s.reserves q (List.mem_toFinset.mp h))
  have sep : Disjoint R F := Finset.disjoint_left.mpr (fun q hR hF => s.free q (List.mem_toFinset.mp hF) hR)
  have budget (r : ℕ) (hr : r.Prime) (h2 : r ≠ 2) := factorBudget ps sep hled hr h2
  have demand {q r : ℕ} (hd : r ∣ q+1) (hr : r.Prime) : 1 ≤ (q+1).factorization r :=
    hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
  have info {p r : ℕ} (hp : p ∈ R) (hr : r.Prime) (h2 : r ≠ 2) (hd : r ∣ p+1) :
      r ∈ R ∪ F ∧ 2*r ≤ p+1 := by
    have d := demand hd hr
    have le := Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization r) (fun q _ => Nat.zero_le _) hp
    have b := budget r hr h2
    exact ⟨by by_contra h; rw [if_neg h] at b; omega,
      two_mul_le hr h2 (pr p hp) (by have := (s.primes p hp).2; omega) hd⟩
  have unique {p q r : ℕ} (hp : p ∈ R) (hq : q ∈ R) (hr : r.Prime) (h2 : r ≠ 2)
      (hd : r ∣ p+1) (he : r ∣ q+1) : p=q := by
    by_contra ne
    have dp := demand hd hr
    have dq := demand he hr
    have pair : ({p,q} : Finset ℕ) ⊆ R := Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
    have le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ => (z+1).factorization r) pair (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair ne] at le
    have b := budget r hr h2
    rw [if_pos (info hp hr h2 hd).1] at b
    omega
  obtain ⟨g,hg⟩ := exists_child F
  have internal {p : ℕ} (h : g p ∈ R) : g p ≠ 1 := fun eq => (pr _ h).ne_one eq
  have inc {p : ℕ} (hp : p ∈ R) (h : g p ∈ R) : 2*g p ≤ p+1 := by
    obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 (internal h)
    exact (info hp hr h2 (hg p).1).2
  have paths := path_bound g chainWeight R.card R rfl (fun q hq => (pr q hq).pos)
    (fun p hp h => by have := inc hp h; have := (pr _ h).two_le; omega)
    (fun p hp q hq h eq => by
      obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 (internal h)
      exact unique hp hq hr h2 (hg p).1 (eq ▸ (hg q).1))
    (fun p hp => chain_base (pr p hp).two_le)
    (fun p hp h => chain_step (pr _ h) (pr p hp) (s.primes _ h).2 (s.primes p hp).2 (hg p).1)
  let T := R.filter (fun p => g p ∉ R)
  have term {p : ℕ} (hp : p ∈ T) : ∀ q ∈ R, ¬q ∣ p+1 := by
    obtain ⟨hR,hn⟩ := Finset.mem_filter.mp hp
    have eq : g p = 1 := by
      by_contra h
      obtain ⟨hr,h2,notF⟩ := (hg p).2.2.1 h
      exact notF ((Finset.mem_union.mp (info hR hr h2 (hg p).1).1).resolve_left hn)
    intro q hq hd
    exact s.free q (List.mem_toFinset.mp ((hg p).2.1 eq q (pr q hq) (by have := (s.primes q hq).2; omega) hd)) hq
  let small := T.filter (fun p => p < H)
  let big := T.filter (fun p => ¬p < H)
  have bigR {p : ℕ} (hp : p ∈ big) : p ∈ R := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have bigH {p : ℕ} (hp : p ∈ big) : H ≤ p := Nat.le_of_not_gt (Finset.mem_filter.mp hp).2
  have sm : small ⊆ C := fun p hp => cover p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    (Finset.mem_filter.mp hp).2 (term (Finset.mem_filter.mp hp).1)
  have sml : ∏ p ∈ small, chainWeight p ≤ ∏ p ∈ C, chainWeight p := by
    apply Finset.prod_le_prod_of_subset_of_one_le sm
    · intro p hp; exact zero_le_one.trans (chain_one (cp p (sm hp)))
    · intro p hp _; exact chain_one (cp p hp)
  obtain ⟨f,hf⟩ := exists_child ∅
  let V := big.filter (fun p => f p ≠ 1)
  let M := big.filter (fun p => ¬f p ≠ 1)
  have cV : V.card ≤ F.card := Finset.card_le_card_of_injOn f (by
    intro p hp
    obtain ⟨hb,hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨hr,h2,_⟩ := (hf p).2.2.1 hne
    exact (Finset.mem_union.mp (info (bigR hb) hr h2 (hf p).1).1).resolve_left
      (fun hR => term (Finset.mem_filter.mp hb).1 _ hR (hf p).1)) (by
    intro p hp q hq eq
    obtain ⟨hr,h2,_⟩ := (hf p).2.2.1 (Finset.mem_filter.mp hp).2
    exact unique (bigR (Finset.mem_filter.mp hp).1) (bigR (Finset.mem_filter.mp hq).1)
      hr h2 (hf p).1 (eq ▸ (hf q).1))
  have hV : ∏ p ∈ V, weight p ≤ weight H ^ V.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p hp; exact B_nonneg (pr _ (bigR (Finset.mem_filter.mp hp).1)).pos
    · intro p hp; exact B_anti (by omega) (bigH (Finset.mem_filter.mp hp).1)
  have form (q : ℕ) (hq : q ∈ M) : ∃ k, q+1=2^k := by
    apply two_pow_of_no_odd_prime
    intro c hc h2 hd
    exact Finset.notMem_empty c ((hf q).2.1 (not_not.mp (Finset.mem_filter.mp hq).2) c hc h2 hd)
  have hM : ∏ p ∈ M, weight p ≤ ((H:ℚ)+1)/((H:ℚ)-3) := by
    apply tail_bound _ _ H rfl (by omega) (fun q h => bigH (Finset.mem_filter.mp h).1)
    intro p hp q hq lt
    obtain ⟨i,hi⟩ := form p hp
    obtain ⟨j,hj⟩ := form q hq
    have hij : i < j := by by_contra! h; have := Nat.pow_le_pow_right (by decide : 0 < 2) h; omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hij)
    rw [pow_succ] at this
    omega
  have one := weight_one (show 2 ≤ H by omega)
  have nnM : 0 ≤ ∏ p ∈ M, weight p := Finset.prod_nonneg (fun p hp => B_nonneg (pr _ (bigR (Finset.mem_filter.mp hp).1)).pos)
  have nnB : 0 ≤ ∏ p ∈ big, weight p := Finset.prod_nonneg (fun p hp => B_nonneg (pr _ (bigR hp)).pos)
  have cV' : V.card ≤ O.length := cV.trans_eq (List.toFinset_card_of_nodup s.distinct)
  have bigBound : ∏ p ∈ big, weight p ≤ weight H^O.length * (((H:ℚ)+1)/((H:ℚ)-3)) := by
    rw [←Finset.prod_filter_mul_prod_filter_not big (fun p => f p ≠ 1) weight]
    exact mul_le_mul (hV.trans (pow_le_pow_right₀ one cV')) hM nnM (pow_nonneg (zero_le_one.trans one) _)
  have partialBig : (∏ p ∈ big, chainWeight p) ≤ ∏ p ∈ big, weight p :=
    Finset.prod_le_prod (fun p hp => zero_le_one.trans (chain_one (pr p (bigR hp)).two_le))
      (fun p hp => chain_le (pr p (bigR hp)).two_le)
  calc
    _ ≤ ∏ p ∈ T, chainWeight p := paths
    _ = (∏ p ∈ small, chainWeight p) * ∏ p ∈ big, chainWeight p :=
      (Finset.prod_filter_mul_prod_filter_not T (fun p => p < H) chainWeight).symm
    _ ≤ _ := mul_le_mul sml (partialBig.trans bigBound)
      (Finset.prod_nonneg (fun p hp => zero_le_one.trans (chain_one (pr p (bigR hp)).two_le)))
      (Finset.prod_nonneg (fun p hp => zero_le_one.trans (chain_one (cp p hp))))
structure Entry where
  p : ℕ
  w : ℕ
  kept : List ℕ
  j : ℕ

def entries (r : RowData) (w L H : ℕ) (kept : List ℕ) : Option (List Entry) :=
  if r.w == w && decide (H < 2^(r.k+1)*w) then
    some (((r.hits.filter (fun z => let p := hitPrime z; decide (L ≤ p ∧ p < H) && (decide (547 < p) || decide (p ∉ fixed)))).map
      (fun z => ⟨hitPrime z,w,kept,hitJump z⟩)))
  else none

def gather (f : ℕ → List ℕ → Option (List Entry)) (H : ℕ) :
    List ℕ → ℕ → List ℕ → Option (List Entry)
  | [],d,kept => f d kept
  | c::cs,d,kept => do
    let left ← gather f H cs d (c::kept)
    if H < 2*(c*d) then return left
    let right ← gather f H cs (c*d) kept
    return left ++ right

def collect (pool : ℕ → RowData) (L H : ℕ) (O : List ℕ) : Option (List Entry) :=
  gather (fun w kept => entries (pool w) w L H kept) H O 1 []

theorem weight_list (qs : List ℕ) (ok : ∀ q ∈ qs, 2 ≤ q) :
    (∏ q ∈ qs.toFinset, chainWeight q) ≤ (qs.map chainWeight).prod := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hq := chain_one (ok q (by simp))
    have rest := ih (fun z hz => ok z (List.mem_cons_of_mem q hz))
    have pos : 0 ≤ (qs.map chainWeight).prod := List.prod_nonneg (fun z hz => by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      exact zero_le_one.trans (chain_one (ok x (List.mem_cons_of_mem q hx))))
    by_cases present : q ∈ qs.toFinset
    · simp only [List.toFinset_cons, Finset.insert_eq_of_mem present,List.map_cons,List.prod_cons]
      exact rest.trans (le_mul_of_one_le_left pos hq)
    · simp only [List.toFinset_cons, Finset.prod_insert present,List.map_cons,List.prod_cons]
      exact mul_le_mul_of_nonneg_left rest (zero_le_one.trans hq)

theorem weight_quotient (qs : List ℕ) (ok : ∀ q ∈ qs, 2 ≤ q) :
    (qs.map chainWeight).prod =
      (((qs.map (fun q => jump q*(q+1))).prod : ℕ) : ℚ) / (((qs.map (fun q => jump q*q-1)).prod : ℕ) : ℚ) := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hp := ok q (by simp)
    have rest := ih (fun z hz => ok z (List.mem_cons_of_mem q hz))
    simp only [List.map_cons,List.prod_cons,rest,chain_ratio hp,Nat.cast_mul]
    rw [div_mul_div_comm]

theorem reach_numbers {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
    (s : Feasible R O N A B) (high : 5 ≤ H) (qs : List ℕ) (cp : ∀ q ∈ qs, 2 ≤ q)
    (cover : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) → q ∈ qs) :
    (2^256*A*(H-1)^O.length*(H-3))*(qs.map (fun q => jump q*q-1)).prod ≤
    ((2^256+1)*B*(H+1)^(O.length+1))*(qs.map (fun q => jump q*(q+1))).prod := by
  classical
  have rtail := roots_bound s high qs.toFinset (fun q hq => cp q (List.mem_toFinset.mp hq))
    (fun q hq hh hn => List.mem_toFinset.mpr (cover q hq hh hn))
  have hH : (5:ℚ) ≤ H := by exact_mod_cast high
  have nonneg : 0 ≤ weight H ^ O.length * (((H:ℚ)+1)/((H:ℚ)-3)) :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (weight_one (by omega))) _) (div_nonneg (by linarith) (by linarith))
  have tail := rtail.trans (mul_le_mul_of_nonneg_right (weight_list qs cp) nonneg)
  have product (q : ℕ) (hq : q ∈ R) : (1+1/(q:ℚ))*q=(q:ℚ)+1 := by
    have : (0:ℚ)<q := by exact_mod_cast (s.primes q hq).1.pos
    field_simp
  have prodR : (∏ q ∈ R,(1+1/(q:ℚ))) * ∏ q ∈ R,(q:ℚ) = ∏ q ∈ R,((q:ℚ)+1) := by
    rw [←Finset.prod_mul_distrib]; exact Finset.prod_congr rfl product
  have posR : (0:ℚ) < ∏ q ∈ R,(q:ℚ) := Finset.prod_pos (fun q hq => by exact_mod_cast (s.primes q hq).1.pos)
  have near := (Nat.cast_le (α:=ℚ)).mpr s.near
  push_cast at near
  rw [←prodR] at near
  have near' : 2^256*(A:ℚ) ≤ (2^256+1)*(B:ℚ)*∏ q ∈ R,(1+1/(q:ℚ)) := by
    apply le_of_mul_le_mul_right _ posR
    norm_num [mul_assoc] at near ⊢
    exact near
  have total := near'.trans (mul_le_mul_of_nonneg_left tail (by positivity))
  have dp : 0 < (qs.map (fun q => jump q*q-1)).prod := List.prod_pos (fun z hz => by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    have hpos := (Nat.le_mul_of_pos_left x (jump_pos x)).trans' (cp x hx)
    omega)
  let num := (qs.map (fun q => jump q*(q+1))).prod
  let den := (qs.map (fun q => jump q*q-1)).prod
  have dpos : (0:ℚ) < den := by exact_mod_cast dp
  have h1 : (0:ℚ) < (H:ℚ)-1 := by linarith
  have h3 : (0:ℚ) < (H:ℚ)-3 := by linarith
  rw [weight_quotient qs cp] at total
  change 2^256*(A:ℚ) ≤ (2^256+1)*(B:ℚ)*((num:ℚ)/den*(weight H^O.length*(((H:ℚ)+1)/((H:ℚ)-3)))) at total
  unfold weight at total
  rw [div_pow] at total
  field_simp [ne_of_gt dpos,ne_of_gt h1,ne_of_gt h3] at total
  change 2^256*A*(H-1)^O.length*(H-3)*den ≤ (2^256+1)*B*(H+1)^(O.length+1)*num
  apply (Nat.cast_le (α:=ℚ)).mp
  push_cast [Nat.cast_sub (by omega : 1 ≤ H),Nat.cast_sub (by omega : 3 ≤ H)]
  rw [pow_succ ((H:ℚ)+1)]
  linarith only [total]
def descending (a b : Entry) : Prop := b.p ≤ a.p
instance : DecidableRel descending := fun a b => Nat.decLe b.p a.p
instance : Std.Total descending := ⟨fun a b => Nat.le_total b.p a.p⟩
instance : IsTrans Entry descending := ⟨fun _ _ _ ab bc => Nat.le_trans bc ab⟩

inductive RowTree where
  | x
  | n (row : RowData) (left right : RowTree)

def RowTree.valid : RowTree → Bool
  | .x => true
  | .n r l h => r.valid && l.valid && h.valid

def RowTree.seek (w : ℕ) : RowTree → RowData
  | .x => default
  | .n r l h => if w = r.w then r else if w < r.w then l.seek w else h.seek w

theorem RowTree.seek_valid (w : ℕ) : ∀ t : RowTree, t.valid = true → (t.seek w).valid = true
  | .x,_ => rfl
  | .n r l h,yes => by
    simp only [RowTree.valid,Bool.and_eq_true] at yes
    unfold RowTree.seek
    split
    · exact yes.1.1
    · split
      · exact l.seek_valid w yes.1.2
      · exact h.seek_valid w yes.2

structure GoodTree where
  tree : RowTree
  valid : tree.valid = true

end BudgetWalk



deriving instance Lean.ToExpr for BudgetWalk.RowData
deriving instance Lean.ToExpr for BudgetWalk.RowTree

namespace BudgetWalk.Literal
open Seed
def cells (w : ℕ) : ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ × List ℕ × ℕ
  | 0, _, src, hs, fs => (src,hs,fs)
  | n+1, e, src, hs, fs =>
    let p := (w <<< e)-1
    let f := findHint p
    let v := match f with
      | some d => (d,src)
      | none => word 12 src
    let hs := if v.1==0 then (32*p+(jump p-1))::hs else hs
    cells w n (e+1) v.2 hs (fs+(v.1 <<< (40*(e-1))))
def rows : ℕ → ℕ → ℕ → List RowData
  | 0, _, _ => []
  | n+1, last, src =>
    let (v,src) := word 32 src
    let d := v/8
    let w := if last==0 then d else last+2*d
    let (k,src) := if v%8==7 then let (u,r) := word 3 src; (u+8,r) else (v%8+1,src)
    let (src,hs,fs) := cells w k 1 src [] 0
    ⟨w,k,hs,fs⟩ :: rows n w src
def balance : ℕ → ℕ → List RowData → RowTree × List RowData
  | 0,_,xs => (.x,xs)
  | depth+1,n,xs =>
    if n=0 then (.x,xs) else
      let (l,xs) := balance depth (n/2) xs
      match xs with
      | [] => (.x,[])
      | r::tail =>
        let (h,tail) := balance depth (n-1-n/2) tail
        (.n r l h,tail)

def page (n data : ℕ) : RowTree := (balance (n.log2+2) n (rows n 0 data)).1

inductive Index where
  | leaf (t : GoodTree)
  | fork (bound : ℕ) (l h : Index)

def Index.seek (w : ℕ) : Index → RowData
  | .leaf t => t.tree.seek w
  | .fork bound l h => if w < bound then l.seek w else h.seek w

theorem Index.valid (w : ℕ) : ∀ t : Index, (t.seek w).valid = true
  | .leaf t => t.tree.seek_valid w t.valid
  | .fork b l h => by
    simp only [Index.seek]; split <;> first | exact Index.valid w l | exact Index.valid w h



set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a0 : GoodTree := ⟨eval% page 128 Seed.v0, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a1 : GoodTree := ⟨eval% page 128 Seed.v1, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a2 : GoodTree := ⟨eval% page 128 Seed.v2, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a3 : GoodTree := ⟨eval% page 128 Seed.v3, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a4 : GoodTree := ⟨eval% page 128 Seed.v4, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a5 : GoodTree := ⟨eval% page 128 Seed.v5, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a6 : GoodTree := ⟨eval% page 128 Seed.v6, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a7 : GoodTree := ⟨eval% page 128 Seed.v7, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a8 : GoodTree := ⟨eval% page 128 Seed.v8, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a9 : GoodTree := ⟨eval% page 128 Seed.v9, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a10 : GoodTree := ⟨eval% page 128 Seed.v10, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a11 : GoodTree := ⟨eval% page 128 Seed.v11, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a12 : GoodTree := ⟨eval% page 128 Seed.v12, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a13 : GoodTree := ⟨eval% page 128 Seed.v13, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a14 : GoodTree := ⟨eval% page 128 Seed.v14, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a15 : GoodTree := ⟨eval% page 128 Seed.v15, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a16 : GoodTree := ⟨eval% page 128 Seed.v16, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a17 : GoodTree := ⟨eval% page 128 Seed.v17, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a18 : GoodTree := ⟨eval% page 128 Seed.v18, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a19 : GoodTree := ⟨eval% page 128 Seed.v19, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a20 : GoodTree := ⟨eval% page 128 Seed.v20, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a21 : GoodTree := ⟨eval% page 128 Seed.v21, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a22 : GoodTree := ⟨eval% page 128 Seed.v22, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a23 : GoodTree := ⟨eval% page 128 Seed.v23, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a24 : GoodTree := ⟨eval% page 128 Seed.v24, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a25 : GoodTree := ⟨eval% page 128 Seed.v25, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a26 : GoodTree := ⟨eval% page 128 Seed.v26, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a27 : GoodTree := ⟨eval% page 128 Seed.v27, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a28 : GoodTree := ⟨eval% page 128 Seed.v28, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a29 : GoodTree := ⟨eval% page 128 Seed.v29, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a30 : GoodTree := ⟨eval% page 128 Seed.v30, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a31 : GoodTree := ⟨eval% page 128 Seed.v31, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a32 : GoodTree := ⟨eval% page 128 Seed.v32, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a33 : GoodTree := ⟨eval% page 128 Seed.v33, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a34 : GoodTree := ⟨eval% page 128 Seed.v34, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a35 : GoodTree := ⟨eval% page 128 Seed.v35, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a36 : GoodTree := ⟨eval% page 128 Seed.v36, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a37 : GoodTree := ⟨eval% page 128 Seed.v37, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a38 : GoodTree := ⟨eval% page 128 Seed.v38, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a39 : GoodTree := ⟨eval% page 128 Seed.v39, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a40 : GoodTree := ⟨eval% page 128 Seed.v40, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a41 : GoodTree := ⟨eval% page 128 Seed.v41, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a42 : GoodTree := ⟨eval% page 128 Seed.v42, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a43 : GoodTree := ⟨eval% page 128 Seed.v43, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a44 : GoodTree := ⟨eval% page 128 Seed.v44, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a45 : GoodTree := ⟨eval% page 128 Seed.v45, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a46 : GoodTree := ⟨eval% page 128 Seed.v46, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a47 : GoodTree := ⟨eval% page 128 Seed.v47, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a48 : GoodTree := ⟨eval% page 128 Seed.v48, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a49 : GoodTree := ⟨eval% page 128 Seed.v49, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a50 : GoodTree := ⟨eval% page 128 Seed.v50, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a51 : GoodTree := ⟨eval% page 128 Seed.v51, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a52 : GoodTree := ⟨eval% page 128 Seed.v52, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a53 : GoodTree := ⟨eval% page 128 Seed.v53, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a54 : GoodTree := ⟨eval% page 128 Seed.v54, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a55 : GoodTree := ⟨eval% page 128 Seed.v55, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a56 : GoodTree := ⟨eval% page 128 Seed.v56, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a57 : GoodTree := ⟨eval% page 128 Seed.v57, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a58 : GoodTree := ⟨eval% page 128 Seed.v58, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a59 : GoodTree := ⟨eval% page 128 Seed.v59, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a60 : GoodTree := ⟨eval% page 128 Seed.v60, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a61 : GoodTree := ⟨eval% page 128 Seed.v61, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a62 : GoodTree := ⟨eval% page 128 Seed.v62, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a63 : GoodTree := ⟨eval% page 128 Seed.v63, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a64 : GoodTree := ⟨eval% page 128 Seed.v64, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a65 : GoodTree := ⟨eval% page 128 Seed.v65, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a66 : GoodTree := ⟨eval% page 128 Seed.v66, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a67 : GoodTree := ⟨eval% page 128 Seed.v67, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a68 : GoodTree := ⟨eval% page 128 Seed.v68, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a69 : GoodTree := ⟨eval% page 128 Seed.v69, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a70 : GoodTree := ⟨eval% page 128 Seed.v70, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a71 : GoodTree := ⟨eval% page 128 Seed.v71, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a72 : GoodTree := ⟨eval% page 128 Seed.v72, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a73 : GoodTree := ⟨eval% page 128 Seed.v73, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a74 : GoodTree := ⟨eval% page 128 Seed.v74, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a75 : GoodTree := ⟨eval% page 128 Seed.v75, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a76 : GoodTree := ⟨eval% page 128 Seed.v76, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a77 : GoodTree := ⟨eval% page 128 Seed.v77, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a78 : GoodTree := ⟨eval% page 128 Seed.v78, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a79 : GoodTree := ⟨eval% page 128 Seed.v79, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a80 : GoodTree := ⟨eval% page 128 Seed.v80, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a81 : GoodTree := ⟨eval% page 128 Seed.v81, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a82 : GoodTree := ⟨eval% page 128 Seed.v82, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a83 : GoodTree := ⟨eval% page 128 Seed.v83, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a84 : GoodTree := ⟨eval% page 94 Seed.v84, by decide +kernel⟩
def ix : Index := (.fork 41332060211 ((.fork 1294289587 ((.fork 81344821 ((.fork 8360791 ((.fork 401719 ((.fork 40807 (.leaf a0) (.leaf a1))) ((.fork 1354201 (.leaf a2) ((.fork 3393427 (.leaf a3) (.leaf a4))))))) ((.fork 24882853 ((.fork 15424531 (.leaf a5) (.leaf a6))) ((.fork 40349131 (.leaf a7) ((.fork 60226387 (.leaf a8) (.leaf a9))))))))) ((.fork 349435243 ((.fork 149633411 ((.fork 109412383 (.leaf a10) (.leaf a11))) ((.fork 199376887 (.leaf a12) ((.fork 260966401 (.leaf a13) (.leaf a14))))))) ((.fork 741990497 ((.fork 437528647 (.leaf a15) ((.fork 586081873 (.leaf a16) (.leaf a17))))) ((.fork 875413177 (.leaf a18) ((.fork 1077538303 (.leaf a19) (.leaf a20))))))))))) ((.fork 7336017571 ((.fork 3291078199 ((.fork 1981532293 ((.fork 1605172357 (.leaf a21) (.leaf a22))) ((.fork 2376012481 (.leaf a23) ((.fork 2795492221 (.leaf a24) (.leaf a25))))))) ((.fork 4720249277 ((.fork 3994855141 (.leaf a26) (.leaf a27))) ((.fork 5343861559 (.leaf a28) ((.fork 6417797167 (.leaf a29) (.leaf a30))))))))) ((.fork 16494239743 ((.fork 10329573367 ((.fork 8619282817 (.leaf a31) (.leaf a32))) ((.fork 12339555331 (.leaf a33) ((.fork 13894407451 (.leaf a34) (.leaf a35))))))) ((.fork 25685867173 ((.fork 19005044159 (.leaf a36) ((.fork 21388838851 (.leaf a37) (.leaf a38))))) ((.fork 29353026497 (.leaf a39) ((.fork 36298316287 (.leaf a40) (.leaf a41))))))))))))) ((.fork 936990168601 ((.fork 188558772289 ((.fork 92313397303 ((.fork 55561061251 ((.fork 49737279883 (.leaf a42) (.leaf a43))) ((.fork 66559295581 (.leaf a44) ((.fork 77752969081 (.leaf a45) (.leaf a46))))))) ((.fork 123445780393 ((.fork 104493298561 (.leaf a47) (.leaf a48))) ((.fork 137974769399 (.leaf a49) ((.fork 161324339707 (.leaf a50) (.leaf a51))))))))) ((.fork 394741378879 ((.fork 253636133491 ((.fork 215944186981 (.leaf a52) (.leaf a53))) ((.fork 288251054911 (.leaf a54) ((.fork 331187769097 (.leaf a55) (.leaf a56))))))) ((.fork 608110556017 ((.fork 429077387257 (.leaf a57) ((.fork 528344047423 (.leaf a58) (.leaf a59))))) ((.fork 698986604047 (.leaf a60) ((.fork 821375397187 (.leaf a61) (.leaf a62))))))))))) ((.fork 10672817043841 ((.fork 2453004357631 ((.fork 1357668674233 ((.fork 1103793716257 (.leaf a63) (.leaf a64))) ((.fork 1642756036609 (.leaf a65) ((.fork 2037679328023 (.leaf a66) (.leaf a67))))))) ((.fork 4994680774627 ((.fork 3183212413441 (.leaf a68) ((.fork 3950315542457 (.leaf a69) (.leaf a70))))) ((.fork 6562691249167 (.leaf a71) ((.fork 8519043254401 (.leaf a72) (.leaf a73))))))))) ((.fork 57133160281081 ((.fork 19282582467277 ((.fork 14177108563459 (.leaf a74) (.leaf a75))) ((.fork 26289494806573 (.leaf a76) ((.fork 38569573472641 (.leaf a77) (.leaf a78))))))) ((.fork 340993383252763 ((.fork 91586047207363 (.leaf a79) ((.fork 160527128463721 (.leaf a80) (.leaf a81))))) ((.fork 843000611602241 (.leaf a82) ((.fork 4981606819275071 (.leaf a83) (.leaf a84))))))))))))))
def pool (w : ℕ) := ix.seek w

theorem valid (w : ℕ) : (pool w).valid=true := Index.valid w ix

end BudgetWalk.Literal






/-! Subsets of reserves and their residual lists in the H4 walk. -/
namespace BudgetWalk.Ambient

theorem picked : ∀ {O F : List ℕ} {w : ℕ}, (w,F) ∈ splits O →
    ∃ S : List ℕ, S.Sublist O ∧ S.prod = w ∧ S.length + F.length = O.length
  | [], F, w, sp => by
    simp only [splits,List.mem_singleton,Prod.mk.injEq] at sp
    exact ⟨[],List.Sublist.slnil,by simp [sp.1],by simp [sp.2]⟩
  | c::cs,F,w,sp => by
    rcases List.mem_append.mp sp with h|h
    · obtain ⟨⟨v,G⟩,hv,eq⟩ := List.mem_map.mp h
      cases eq
      obtain ⟨S,sub,prod,len⟩ := picked hv
      exact ⟨S,sub.cons c,prod,by simp only [List.length_cons]; omega⟩
    · obtain ⟨⟨v,G⟩,hv,eq⟩ := List.mem_map.mp h
      cases eq
      obtain ⟨S,sub,prod,len⟩ := picked hv
      exact ⟨c::S,sub.cons_cons c,by simp [prod],by simp only [List.length_cons]; omega⟩

def remains (O : List ℕ) (w : ℕ) := O.filter (fun c => w%c != 0)

theorem rest : ∀ {O F : List ℕ} {w : ℕ},
    (∀ q ∈ O, Nat.Prime q) → O.Nodup → (w,F) ∈ splits O → remains O w = F
  | [],F,w,pr,nd,sp => by
    simp only [splits,List.mem_singleton,Prod.mk.injEq] at sp
    simpa [remains] using sp.2.symm
  | c::cs,F,w,pr,nd,sp => by
    obtain ⟨nc,nd'⟩ := List.nodup_cons.mp nd
    have pc := pr c List.mem_cons_self
    have ps : ∀ q ∈ cs, Nat.Prime q := fun q h => pr q (List.mem_cons_of_mem _ h)
    have ncprod : ¬ c ∣ cs.prod := by
      intro hd
      obtain ⟨q,hq,dq⟩ := (_root_.Prime.dvd_prod_iff (Nat.prime_iff.mp pc)).mp hd
      exact nc ((Nat.prime_dvd_prime_iff_eq pc (ps q hq)).mp dq ▸ hq)
    rcases List.mem_append.mp sp with h|h
    · obtain ⟨⟨v,G⟩,hv,eq⟩ := List.mem_map.mp h
      cases eq
      have nv : ¬ c ∣ v := fun d => ncprod (d.trans ⟨G.prod,(split_resources hv).2⟩)
      have m : v%c != 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using nv
      simpa [remains,List.filter_cons,m] using congrArg (List.cons c) (rest ps nd' hv)
    · obtain ⟨⟨v,G⟩,hv,eq⟩ := List.mem_map.mp h
      cases eq
      have hfilter : remains cs (c*v) = remains cs v := by
        apply List.filter_congr
        intro q hq
        have npc : ¬ q ∣ c := fun h => nc (((Nat.prime_dvd_prime_iff_eq (ps q hq) pc).mp h) ▸ hq)
        have iff : q ∣ c*v ↔ q ∣ v := by rw [(ps q hq).dvd_mul]; simp [npc]
        apply Bool.eq_iff_iff.mpr
        simp only [bne_iff_ne]
        simpa only [Nat.dvd_iff_mod_eq_zero] using not_congr iff
      simpa [remains,List.filter_cons,Nat.mul_mod_right] using (hfilter.trans (rest ps nd' hv))

end BudgetWalk.Ambient



/-! Intersecting freely chosen masks bounds the range required of every subproduct. -/
namespace BudgetWalk.Mask

def fold (tag : ℕ → ℕ) : ℕ → List ℕ → ℕ
  | m,[] => m
  | m,q::qs => fold tag (m &&& tag q) qs

theorem bit (tag : ℕ → ℕ) (i : ℕ) : ∀ m S,
    (fold tag m S).testBit i = true ↔ m.testBit i = true ∧ ∀ q ∈ S,(tag q).testBit i = true
  | m,[] => by simp [fold]
  | m,q::qs => by
    rw [fold,bit tag i,Nat.testBit_and]
    simp only [Bool.and_eq_true,List.mem_cons,forall_eq_or_imp]
    tauto

theorem smaller (tag : ℕ → ℕ) (m : ℕ) {S O : List ℕ} (sub : S ⊆ O) :
    fold tag m O ≤ fold tag m S := by
  apply Nat.le_of_testBit
  intro i b
  obtain ⟨start,all⟩ := (bit tag i m O).mp b
  exact (bit tag i m S).mpr ⟨start,fun q h => all q (sub h)⟩

theorem fold_le (tag : ℕ → ℕ) (m : ℕ) (S : List ℕ) : fold tag m S ≤ m :=
  Nat.le_of_testBit (fun i h => ((bit tag i m S).mp h).1)

namespace BitRank
def index (w : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,m =>
    let t := w*(2^k)
    if m < (1 <<< t) then index w k m else 2^k+index w k (m >>> t)

theorem bound (w : Nat) : ∀ k m,index w k m<2^k
  | 0,_ => by simp [index]
  | k+1,m => by
    simp only [index]; split
    · have := bound w k m; rw [Nat.pow_succ]; omega
    · have := bound w k (m >>> (w*2^k)); rw [Nat.pow_succ]; omega

theorem mono (w : Nat) : ∀ k,Monotone (index w k)
  | 0 => fun _ _ _ => le_rfl
  | k+1 => by
    intro a b le
    simp only [index]
    split <;> split
    · exact mono w k le
    · have := bound w k a; omega
    · omega
    · exact Nat.add_le_add_left (mono w k (by simp only [Nat.shiftRight_eq_div_pow];exact Nat.div_le_div_right le)) _
end BitRank

structure Levels where
  width : Nat
  count : Nat
  data : Nat
  deriving Lean.ToExpr
namespace Levels
def value (t : Levels) (i : Nat) := (t.data >>> (t.width*i)) % 2^t.width
def rank (t : Levels) (stride mask : Nat) := min (BitRank.index stride 8 mask) (t.count-1)
def quick (t : Levels) (stride mask : Nat) := if mask=0 then 0 else t.value (t.rank stride mask)
def sorted (t : Levels) := (List.range (t.count-1)).all (fun i => t.value i ≤ t.value (i+1))

theorem ascending {t : Levels} (h : t.sorted=true) {i j : Nat} (hij : i≤j) (hj : j≤t.count-1) :
    t.value i≤t.value j := by
  induction j with
  | zero =>
    obtain rfl : i=0 := by omega
    exact le_rfl
  | succ j ih =>
    by_cases eq : i=j+1
    · rw [eq]
    · have next := List.all_eq_true.mp h j (List.mem_range.mpr (by omega))
      exact (ih (by omega) (by omega)).trans (of_decide_eq_true next)

theorem ordered {t : Levels} (h : t.sorted=true) (stride : Nat) {x y : Nat} (le : x≤y) :
    quick t stride x ≤ quick t stride y := by
  by_cases hx : x=0
  · simp [quick,hx]
  · have hy : y≠0 := by omega
    simp only [quick,hx,hy,if_false]
    apply ascending h _ (min_le_right _ _)
    have step := BitRank.mono stride 8 le
    unfold rank
    omega
end Levels

def Levels.cap (t : Levels) (m : Nat) := t.quick 80 m
theorem Levels.monotone (t : Levels) (h : t.sorted=true) : Monotone t.cap := fun _ _ le => Levels.ordered h 80 le

def scan (tag : ℕ → ℕ) (bound : Levels) (test : ℕ → ℕ → ℕ → Bool) :
    List ℕ → ℕ → ℕ → ℕ → Bool
  | [],_,_,_ => true
  | q::qs,d,m,n =>
    scan tag bound test qs d m n &&
    (let v := q*d
     let a := m &&& tag q
     if 2*v ≤ bound.cap a then test v a (n+1) && scan tag bound test qs v a (n+1) else true)

theorem scan_sound (tag : ℕ → ℕ) (bound : Levels) (test : ℕ → ℕ → ℕ → Bool) (hm : bound.sorted=true) :
    ∀ {S U : List ℕ}, S.Sublist U → ∀ d m n, (∀ q ∈ S, 0<q) →
      test d m n = true → 2*(d*S.prod) ≤ bound.cap (fold tag m S) →
      scan tag bound test U d m n = true →
      test (d*S.prod) (fold tag m S) (n+S.length) = true := by
  intro S U sub
  induction sub with
  | slnil => intro d m n _ ok _ _; simpa [fold] using ok
  | cons q _ prev =>
    intro d m n pos first lim ok
    simp only [scan,Bool.and_eq_true] at ok
    exact prev d m n pos first lim ok.1
  | @cons_cons S U q _ prev =>
    intro d m n pos first lim ok
    simp only [fold,List.prod_cons,List.length_cons] at lim ⊢
    let m' := m &&& tag q
    have pst : ∀ v ∈ S, 0<v := fun v h => pos v (List.mem_cons_of_mem _ h)
    have spr : 0 < S.prod := by
      clear * - pst
      induction S with
      | nil => simp
      | cons z zs ih => exact Nat.mul_pos (pst _ (by simp)) (ih (fun v h => pst v (List.mem_cons_of_mem _ h)))
    have eq : d*(q*S.prod)=(q*d)*S.prod := by ring
    rw [eq] at lim ⊢
    have maxcap := bound.monotone hm (fold_le tag m' S)
    have le : 2*(q*d) ≤ bound.cap m' := calc
      _ ≤ 2*((q*d)*S.prod) := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ spr)
      _ ≤ _ := lim.trans maxcap
    simp only [scan,Bool.and_eq_true] at ok
    have yes := ok.2
    change (if 2*(q*d) ≤ bound.cap m' then test (q*d) m' (n+1) && scan tag bound test U (q*d) m' (n+1) else true)=true at yes
    rw [if_pos le] at yes
    simp only [Bool.and_eq_true] at yes
    have got := prev (q*d) m' (n+1) pst yes.1 lim yes.2
    simpa only [m',Nat.add_right_comm n 1 S.length,Nat.add_assoc] using got

end BudgetWalk.Mask



/-! Prune a sorted reserve suffix at the first product above the current bound. -/
namespace BudgetWalk.Mask

def fast (tag : ℕ → ℕ) (bound : Levels) (test : ℕ → ℕ → ℕ → Bool) :
    List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [],_,_,_,_ => true
  | q::qs,d,m,n,cap =>
    let v := q*d
    if cap < 2*v then true else
      fast tag bound test qs d m n cap &&
      (let a := m &&& tag q
       let h := bound.cap a
       if 2*v ≤ h then test v a (n+1) && fast tag bound test qs v a (n+1) h else true)

theorem skip (tag : ℕ → ℕ) (bound : Levels) (test : ℕ → ℕ → ℕ → Bool) (hm : bound.sorted=true)
    (d m n : ℕ) : ∀ U, (∀ q ∈ U,bound.cap m < 2*(q*d)) → scan tag bound test U d m n = true
  | [],_ => rfl
  | q::qs,h => by
    have sm := bound.monotone hm (Nat.and_le_left (n:=m) (m:=tag q))
    have fail : ¬ 2*(q*d) ≤ bound.cap (m &&& tag q) := by have := h q (by simp); omega
    simp only [scan,if_neg fail,Bool.and_true]
    exact skip tag bound test hm d m n qs (fun v hv => h v (List.mem_cons_of_mem _ hv))

theorem fast_eq (tag : ℕ → ℕ) (bound : Levels) (test : ℕ → ℕ → ℕ → Bool) (hm : bound.sorted=true) :
    ∀ U d m n, U.Pairwise (· ≤ ·) →
      fast tag bound test U d m n (bound.cap m) = scan tag bound test U d m n
  | [],_,_,_,_ => rfl
  | q::qs,d,m,n,sort => by
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp sort
    by_cases high : bound.cap m < 2*(q*d)
    · rw [skip tag bound test hm d m n (q::qs)]
      · simp [fast,high]
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | h
        · exact high
        · exact high.trans_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (first _ h)))
    · simp only [fast,if_neg high,scan,fast_eq tag bound test hm qs d m n tail]
      split
      · rw [fast_eq tag bound test hm qs _ _ _ tail]
      · rfl

end BudgetWalk.Mask


namespace BudgetWalk.Ambient
open Mask
structure Key where
  N : ℕ
  t : ℕ
  O : List ℕ
  deriving Lean.ToExpr

def children (U : ℕ) : List Entry → ℕ → ℕ → List Entry
  | [],_,_ => []
  | e::es,X,Y =>
    let a := X*(e.j*e.p-1)
    let b := Y*(e.j*(e.p+1))
    let tail := children U es a b
    if e.p < U ∧ a ≤ b then e::tail else tail

def highTree (a : Array (ℕ × ℕ)) (_depth _lo _hi : ℕ) : Levels := Id.run do
  let hs := (a.extract 1 a.size).map Prod.snd
  let w := (hs.foldl max 0).log2+1
  return ⟨w,hs.size,hs.foldr (fun v z => v+(z <<< w)) 0⟩

def products (H : ℕ) (O : List ℕ) : List (ℕ × ℕ) := O.foldl (fun ds q =>
  ds ++ ds.filterMap (fun x => if 2*q*x.1 ≤ H then some (q*x.1,x.2+1) else none)) [(1,0)]

end BudgetWalk.Ambient



/-! Additive integer upper bounds for the deficit of a product. -/
namespace BudgetWalk.Loss

def scale : Nat := 2^56

theorem compose {Q a b A B f F : Nat} (lb : b≤a)
    (x : Q*a ≤ Q*b+a*f) (y : Q*A ≤ Q*B+A*F) :
    Q*(a*A) ≤ Q*(b*B)+(a*A)*(f+F) := by
  calc
    Q*(a*A) = (Q*a)*A := by ring
    _ ≤ (Q*b+a*f)*A := Nat.mul_le_mul_right _ x
    _ = b*(Q*A)+a*A*f := by ring
    _ ≤ b*(Q*B+A*F)+a*A*f := Nat.add_le_add_right (Nat.mul_le_mul_left _ y) _
    _ = Q*(b*B)+b*(A*F)+a*A*f := by ring
    _ ≤ Q*(b*B)+a*(A*F)+a*A*f :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ lb) _) _
    _ = Q*(b*B)+(a*A)*(f+F) := by ring

def up (j p : Nat) := j*(p+1)
def down (j p : Nat) := j*p-1
def fee (j p : Nat) := scale*(j+1)/up j p+1
def bigFee (e H : Nat) := scale*(2*e+4)/(H+1)+1

theorem row (j p : Nat) (hj : 1 ≤ j) (hp : 2 ≤ p) :
    scale*up j p ≤ scale*down j p+up j p*fee j p := by
  have pos : 0 < up j p := Nat.mul_pos (by omega) (by omega)
  have cost := Nat.lt_mul_div_succ (scale*(j+1)) pos
  have posp := Nat.mul_pos (show 0<j by omega) (show 0<p by omega)
  have split : up j p = down j p+(j+1) := by
    simp only [up,down,Nat.mul_add,Nat.mul_one]; omega
  calc
    scale*up j p = scale*down j p+scale*(j+1) := by rw [split,Nat.mul_add]
    _ ≤ scale*down j p+up j p*fee j p := Nat.add_le_add_left (Nat.le_of_lt cost) _

theorem combineList (next : Nat → Nat) (fees : Nat → Nat)
    (h : ∀ p,2≤p → scale * up (next p) p ≤ scale * down (next p) p + up (next p) p * fees p) :
    ∀ xs : List Nat, (∀q ∈ xs, 2≤q) →
      scale*(xs.map (fun p => up (next p) p)).prod ≤
      scale*(xs.map (fun p => down (next p) p)).prod+
        (xs.map (fun p => up (next p) p)).prod*(xs.map fees).sum
  | [],_ => by simp
  | p::ps,pr => by
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    apply compose _ (h p (pr p (by simp))) (combineList next fees h ps (fun q h => pr q (by simp [h])))
    simp only [up,down,Nat.mul_add,Nat.mul_one]; omega

theorem conclude {Q c b u l f : Nat} (pos : 0<u)
    (canReach : c*l ≤ b*u) (loss : Q*u ≤ Q*l+u*f) : Q*c ≤ Q*b+c*f := by
  apply Nat.le_of_mul_le_mul_right (c:=u) _ pos
  calc
    Q*c*u = c*(Q*u) := by ring
    _ ≤ c*(Q*l+u*f) := Nat.mul_le_mul_left _ loss
    _ = Q*(c*l)+c*u*f := by ring
    _ ≤ Q*(b*u)+c*u*f := Nat.add_le_add_right (Nat.mul_le_mul_left _ canReach) _
    _ = (Q*b+c*f)*u := by ring

end BudgetWalk.Loss



/-! The loss certificate uses only integer products and the checked chain bounds. -/
namespace BudgetWalk.Loss

theorem big (e H : Nat) (high : 5 ≤ H) :
    scale*(H+1)^(e+1) ≤ scale*((H-1)^e*(H-3))+(H+1)^(e+1)*bigFee e H := by
  have a : H-3+4=H+1 := by omega
  have b : H-3+2=H-1 := by omega
  have h := tail_loss (H-3) e
  rw [a,b] at h
  have f := Nat.le_of_lt (Nat.lt_mul_div_succ (scale*(2*e+4)) (by omega : 0<H+1))
  calc
    _ ≤ scale*((H-1)^e*(H-3)+(2*e+4)*(H+1)^e) := Nat.mul_le_mul_left _ h
    _ = scale*((H-1)^e*(H-3)) + (scale*(2*e+4))*(H+1)^e := by ring
    _ ≤ scale*((H-1)^e*(H-3)) + ((H+1)*bigFee e H)*(H+1)^e :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ f) _
    _ = _ := by rw [pow_succ]; ring

theorem additive {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
    (s : Feasible R O N A B) (high : 5 ≤ H) (qs : List ℕ) (cp : ∀ q ∈ qs, 2 ≤ q)
    (cover : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) → q ∈ qs) :
    scale*(2^256*A) ≤ scale*((2^256+1)*B) +
      (2^256*A)*(bigFee O.length H+(qs.map (fun p => fee (jump p) p)).sum) := by
  have reach := reach_numbers s high qs cp cover
  let U := (qs.map (fun p => up (jump p) p)).prod
  let D := (qs.map (fun p => down (jump p) p)).prod
  have all := combineList jump (fun p => fee (jump p) p) (fun p hp => row _ _ (jump_pos p) hp) qs cp
  have bigU : (H-1)^O.length*(H-3) ≤ (H+1)^(O.length+1) := by
    rw [pow_succ]; exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
  have price := compose bigU (big O.length H high) all
  have posU : 0<U := List.prod_pos (fun v hv => by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
    exact Nat.mul_pos (by have := jump_pos p; omega) (by omega))
  apply conclude (u:=(H+1)^(O.length+1)*U) (l:=(H-1)^O.length*(H-3)*D)
    (Nat.mul_pos (Nat.pow_pos (by omega)) posU) _ price
  simpa only [U,D,up,down,Nat.mul_assoc] using reach

end BudgetWalk.Loss



/-! A packed prefix sum performs independent, carry-free integer sums in many states. -/
namespace BudgetWalk.Lanes

def base : Nat := 2^80
def spread : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,m => m%2 + base * spread n (m/2)

def packed (n : Nat) (xs : List (Nat × Nat)) := (xs.map (fun x => spread n x.1*x.2)).sum
def total (xs : List (Nat × Nat)) := (xs.map Prod.snd).sum
def lane (i : Nat) (xs : List (Nat × Nat)) :=
  (xs.map (fun x => if x.1.testBit i then x.2 else 0)).sum
def advance (xs : List (Nat × Nat)) := xs.map (fun x => (x.1/2,x.2))
def digit (data i : Nat) := (data >>> (80*i))%base

theorem lane_le (i : Nat) : ∀ xs, lane i xs ≤ total xs
  | [] => by simp [lane,total]
  | x::xs => by
    simp only [lane,total,List.map_cons,List.sum_cons]
    apply Nat.add_le_add _ (lane_le i xs)
    split <;> omega

theorem step (n : Nat) : ∀ xs, packed (n+1) xs = lane 0 xs + base*packed n (advance xs)
  | [] => by simp [packed,lane,advance]
  | (m,v)::xs => by
    change (m%2+base*spread n (m/2))*v+packed (n+1) xs =
      ((if m.testBit 0 then v else 0)+lane 0 xs)+base*(spread n (m/2)*v+packed n (advance xs))
    rw [step n xs]
    have value : (if m.testBit 0 then v else 0) = (m%2)*v := by
      cases bit : m.testBit 0 with
      | false =>
        have odd := Nat.mod_two_eq_one_iff_testBit_zero (x:=m)
        simp [bit] at odd
        simp [odd]
      | true =>
        have odd := (Nat.mod_two_eq_one_iff_testBit_zero (x:=m)).mpr bit
        simp [odd]
    rw [value]; ring

theorem total_advance (xs) : total (advance xs)=total xs := by
  simp [total,advance,List.map_map,Function.comp_def]

theorem lane_advance (i : Nat) (xs) : lane i (advance xs)=lane (i+1) xs := by
  simp only [lane,advance,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro x _
  rw [show x.1/2=x.1 >>> 1 by rw [Nat.shiftRight_eq_div_pow]]
  simp [Nat.testBit_shiftRight,Nat.add_comm]

theorem digit_succ (d i : Nat) : digit d (i+1) = digit (d/base) i := by
  simp only [digit,Nat.shiftRight_eq_div_pow,base,Nat.div_div_eq_div_mul]
  rw [Nat.mul_succ,pow_add,Nat.mul_comm (2^(80*i))]

theorem extracted : ∀ n i xs, i<n → total xs < base → digit (packed n xs) i=lane i xs
  | 0,_,_,lt,_ => by omega
  | n+1,0,xs,_,small => by
    rw [step]
    simp only [digit,Nat.mul_zero,Nat.shiftRight_zero,Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt ((lane_le 0 xs).trans_lt small)
  | n+1,i+1,xs,lt,small => by
    rw [digit_succ,step,Nat.add_mul_div_left _ _ (by decide : 0<base)]
    rw [Nat.div_eq_of_lt ((lane_le 0 xs).trans_lt small),Nat.zero_add]
    rw [extracted n i (advance xs) (by omega) (by rwa [total_advance]),lane_advance]

end BudgetWalk.Lanes



/-! A sparse state mask is already in the correct base for carry-free fee sums. -/
namespace BudgetWalk.Lanes
def basis : Nat → Nat
  | 0 => 0
  | n+1 => 1+base*basis n

def compress : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,m => m%2+2*compress n (m/base)

theorem sparseDigits {n m : Nat} (h : (m &&& basis (n+1))=m) :
    m%base=m%2 ∧ ((m/base) &&& basis n)=m/base := by
  have low := congrArg (fun v : Nat => v%base) h
  simp only [basis,base,Nat.and_mod_two_pow,Nat.add_mul_mod_self_left] at low
  have one : 1%2^80=1 := by decide
  have two : 2 ∣ base := by decide
  rw [one,Nat.and_one_is_mod] at low
  have hi := congrArg (fun v : Nat => v >>> 80) h
  rw [Nat.shiftRight_and_distrib] at hi
  simp only [Nat.shiftRight_eq_div_pow] at hi
  change m/base &&& ((1+base*basis n)/base)=m/base at hi
  have v : 0<base := by decide
  rw [Nat.add_mul_div_left _ _ v,show 1/base=0 by decide,Nat.zero_add] at hi
  change m%base%2=m%base at low
  rw [Nat.mod_mod_of_dvd _ two] at low
  exact ⟨low.symm,hi⟩

theorem recovers : ∀ n m, (m &&& basis n)=m → spread n (compress n m)=m
  | 0,m,h => by simpa [basis,spread,compress] using h
  | n+1,m,h => by
    obtain ⟨lo,hi⟩ := sparseDigits h
    have small := Nat.mod_lt m (by decide : 0<2)
    simp only [compress,spread,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide : 0<2)]
    rw [Nat.mod_eq_of_lt small,Nat.div_eq_of_lt small,Nat.zero_add,recovers n _ hi,←lo,Nat.mod_add_div]

theorem compressedBit : ∀ n m i, i<n → (compress n m).testBit i=m.testBit (80*i)
  | 0,_,_,lt => by omega
  | n+1,m,0,_ => by
    rw [Nat.mul_zero,compress]
    apply Bool.eq_iff_iff.mpr
    rw [←Nat.mod_two_eq_one_iff_testBit_zero,←Nat.mod_two_eq_one_iff_testBit_zero,Nat.add_mul_mod_self_left,Nat.mod_mod]
  | n+1,m,i+1,lt => by
    rw [compress,←Nat.testBit_div_two]
    have small := Nat.mod_lt m (by decide : 0<2)
    rw [Nat.add_mul_div_left _ _ (by decide : 0<2),Nat.div_eq_of_lt small,Nat.zero_add]
    rw [compressedBit n _ i (by omega),show m/base=m >>> 80 by rw [Nat.shiftRight_eq_div_pow]; rfl,Nat.testBit_shiftRight,Nat.mul_succ,Nat.add_comm]

end BudgetWalk.Lanes


namespace BudgetWalk.Lanes

structure Charge where
  p : Nat
  mask : Nat
  value : Nat
  w : Nat := 1
  j : Nat := 1
  i : Nat := 0
  deriving DecidableEq, Lean.ToExpr

def Charge.pair (a : Charge) := (a.mask,a.value)
end BudgetWalk.Lanes



/-! Each sparse prefix contains both the number and the cost of the active rows. -/
namespace BudgetWalk.Prices
open Lanes Loss

def radix : Nat := 65536
def token (fee : Nat) := 1+radix*fee
def stamped (i : Nat) (xs : List Charge) := xs.filter (fun a => a.mask.testBit (80*i))
def totalValue (xs : List Charge) := (xs.map Charge.value).sum

def compact (n : Nat) (xs : List Charge) :=
  xs.map (fun x => (compress n x.mask,x.value))

theorem replaceMask (n : Nat) (xs : List Charge) (ok : ∀ a ∈ xs,a.mask &&& basis n=a.mask) :
    (xs.map (fun x => x.mask*x.value)).sum=packed n (compact n xs) := by
  simp only [packed,compact,List.map_map,Function.comp_def]
  congr 1
  exact List.map_congr_left (fun x hx => by rw [recovers n x.mask (ok x hx)])

theorem activeValue (n i : Nat) (idx : i<n) : ∀ xs, lane i (compact n xs) = totalValue (stamped i xs)
  | [] => rfl
  | a::xs => by
    change (if (compress n a.mask).testBit i then a.value else 0)+lane i (compact n xs)=_
    rw [compressedBit n _ i idx,activeValue n i idx xs]
    simp only [stamped,List.filter_cons]
    split <;> simp_all [totalValue]

theorem exactDigit (n i : Nat) (xs : List Charge) (idx : i<n) (ok : ∀ a ∈ xs,a.mask &&& basis n=a.mask)
    (small : totalValue xs < base) :
    digit ((xs.map (fun x => x.mask*x.value)).sum) i=totalValue (stamped i xs) := by
  rw [replaceMask n xs ok,extracted n i _ idx,activeValue n i idx]
  simpa [total,compact,totalValue,List.map_map,Function.comp_def] using small

theorem splitToken (xs : List Charge) (fee : Charge → Nat)
    (correct : ∀ a ∈ xs,a.value=token (fee a)) :
    totalValue xs=xs.length+radix*(xs.map fee).sum := by
  induction xs with
  | nil => simp [totalValue]
  | cons a xs ih =>
    change a.value+totalValue xs=_ 
    rw [correct a (by simp),ih (fun b hb => correct _ (List.mem_cons_of_mem _ hb))]
    simp only [List.length_cons,List.map_cons,List.sum_cons,token,Nat.mul_add]
    omega

def before (k : Nat) (xs : List Charge) := xs.filter (fun a => a.p<k)
def window (l h : Nat) (xs : List Charge) := xs.filter (fun a => decide (l≤a.p ∧ a.p<h))

theorem splitWindow (l h i : Nat) (lh : l≤h) : ∀ xs,
    totalValue (stamped i (before h xs)) =
    totalValue (stamped i (before l xs))+totalValue (stamped i (window l h xs))
  | [] => rfl
  | a::xs => by
    have ih := splitWindow l h i lh xs
    by_cases bit : a.mask.testBit (80*i)
    all_goals by_cases low : a.p < l
    all_goals by_cases high : a.p < h
    all_goals simp_all [before,window,stamped,totalValue,List.filter_cons,Bool.and_eq_true,Nat.not_le,Nat.not_lt]
    all_goals omega

end BudgetWalk.Prices


/-! Certified sparse prefix queries over sorted candidate primes. -/
namespace BudgetWalk.Book
open Lanes Prices
inductive Prefix where
  | nil
  | node (a : Charge) (sum : Nat) (left right : Prefix)
  deriving Lean.ToExpr

def Prefix.items : Prefix → List Charge
  | .nil => []
  | .node a _ l r => l.items ++ a :: r.items

def Prefix.ok (n lo hi : Nat) : Prefix → Bool
  | .nil => true
  | .node a _ l r => decide (lo ≤ a.p ∧ a.p < hi) && l.ok n lo a.p && r.ok n (a.p+1) hi

def cost (n : Nat) (xs : List Charge) := (xs.map (fun a => a.mask*a.value)).sum

def Prefix.read (n k : Nat) (t : Prefix) := cost n (t.items.filter (fun a => a.p<k))

theorem bounds {n lo hi : Nat} : ∀ t : Prefix, t.ok n lo hi=true →
    ∀ a ∈ t.items, lo ≤ a.p ∧ a.p < hi
  | .nil,_,a,h => by simp [Prefix.items] at h
  | .node x v l r,ok,a,h => by
    simp only [Prefix.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
    change a ∈ l.items++x::r.items at h
    rcases List.mem_append.mp h with left | right
    · have b := bounds l ok.1.2 a left
      exact ⟨b.1,b.2.trans ok.1.1.2⟩
    · rcases List.mem_cons.mp right with rfl | right
      · exact ok.1.1
      · have b := bounds r ok.2 a right
        exact ⟨ok.1.1.1.trans ((Nat.le_succ _).trans b.1),b.2⟩

theorem prefixValue {n lo hi k : Nat} (t : Prefix) (_ : t.ok n lo hi=true) :
    t.read n k=cost n (t.items.filter (fun a => a.p<k)) := rfl

theorem price_order {n lo hi : Nat} : ∀ t : Prefix,t.ok n lo hi=true → t.items.Pairwise (fun a b => a.p≤b.p)
  | .nil,_ => by simp [Prefix.items]
  | .node x _ l r,yes => by
    simp only [Prefix.ok,Bool.and_eq_true] at yes
    apply List.pairwise_append.mpr
    refine ⟨price_order l yes.1.2,List.pairwise_cons.mpr ⟨?_,price_order r yes.2⟩,?_⟩
    · intro a ha
      exact (Nat.le_succ _).trans (bounds r yes.2 _ ha).1
    · intro a ha b hb
      have left := (bounds l yes.1.2 a ha).2
      rcases List.mem_cons.mp hb with rfl | rest
      · exact left.le
      · have right := (bounds r yes.2 _ rest).1
        omega

def Prefix.find (p : Nat) : Prefix → Option Charge
  | .nil => none
  | .node x _ l r => if p<x.p then l.find p else if x.p<p then r.find p else some x

theorem find_mem {p : Nat} {x : Charge} : ∀ t : Prefix,t.find p=some x → x ∈ t.items
  | .nil,h => by simp [Prefix.find] at h
  | .node a v l r,h => by
    simp only [Prefix.find] at h
    simp only [Prefix.items,List.mem_append,List.mem_cons]
    split at h
    · exact Or.inl (find_mem l h)
    split at h
    · exact Or.inr (Or.inr (find_mem r h))
    · exact Or.inr (Or.inl (Option.some.inj h).symm)

theorem found {n lo hi : Nat} : ∀ t : Prefix,t.ok n lo hi=true → ∀ a ∈ t.items,t.find a.p=some a
  | .nil,_,a,h => by simp [Prefix.items] at h
  | .node x v l r,yes,a,h => by
    simp only [Prefix.ok,Bool.and_eq_true] at yes
    simp only [Prefix.find]
    change a ∈ l.items++x::r.items at h
    rcases List.mem_append.mp h with left | right
    · exact (if_pos (bounds l yes.1.2 a left).2).trans (found l yes.1.2 a left)
    rcases List.mem_cons.mp right with rfl | right
    · simp
    · have le := (bounds r yes.2 a right).1
      rw [if_neg (by omega),if_pos (by omega)]
      exact found r yes.2 a right

theorem total_sub {xs ys : List Charge} (sub : xs.Sublist ys) : totalValue xs ≤ totalValue ys := by
  induction sub with
  | slnil => rfl
  | cons a _ ih => exact ih.trans (Nat.le_add_left _ _)
  | cons_cons a _ ih => exact Nat.add_le_add_left ih _
  
theorem prefixDigit {n lo hi i : Nat} (t : Prefix) (yes : t.ok n lo hi=true)
    (idx : i<n) (mask : ∀ x ∈ t.items,x.mask &&& basis n=x.mask) (small : totalValue t.items < base) (k : Nat) :
    digit (t.read n k) i=totalValue (stamped i (before k t.items)) := by
  rw [prefixValue t yes]
  apply exactDigit n i _ idx
  · intro x hx
    exact mask x (List.mem_filter.mp hx).1
  · exact (total_sub List.filter_sublist).trans_lt small

theorem windowValue {n lo hi i l h : Nat} (t : Prefix) (yes : t.ok n lo hi=true)
    (idx : i<n) (mask : ∀ x ∈ t.items,x.mask &&& basis n=x.mask) (small : totalValue t.items < base) (lim : l≤h) :
    digit (t.read n h) i-digit (t.read n l) i=totalValue (stamped i (window l h t.items)) := by
  rw [prefixDigit t yes idx mask small,prefixDigit t yes idx mask small,splitWindow l h i lim]
  omega
end BudgetWalk.Book



/-! The two fields of a range certificate give its precise number of entries and its additive cost. -/
namespace BudgetWalk.Book
open Lanes Prices Loss
def active (i l h : Nat) (t : Prefix) := stamped i (window l h t.items)
def reading (n i l h : Nat) (t : Prefix) := digit (t.read n h) i-digit (t.read n l) i
def chargeFee (x : Charge) := fee x.j x.p

theorem active_sub (i l h : Nat) (t : Prefix) : (active i l h t).Sublist t.items :=
  List.filter_sublist.trans List.filter_sublist

theorem membership {i l h : Nat} {t : Prefix} {x : Charge} :
    x ∈ active i l h t ↔ x ∈ t.items ∧ l≤x.p ∧ x.p<h ∧ x.mask.testBit (80*i)=true := by
  simp only [active,stamped,window,List.mem_filter,decide_eq_true_eq]; tauto

theorem fields {n lo hi i l h : Nat} {t : Prefix} (ok : t.ok n lo hi=true)
    (idx : i<n) (mask : ∀ x ∈ t.items,x.mask &&& basis n=x.mask) (small : totalValue t.items < base)
    (count : t.items.length < radix) (costs : ∀ x ∈ t.items,x.value=token (chargeFee x)) (lim : l≤h) :
    reading n i l h t % radix=(active i l h t).length ∧
    reading n i l h t / radix=((active i l h t).map chargeFee).sum := by
  have size := (active_sub i l h t).length_le.trans_lt count
  have val := windowValue t ok idx mask small lim
  change reading n i l h t=totalValue (active i l h t) at val
  rw [splitToken _ chargeFee (fun x hx => costs x ((active_sub i l h t).subset hx))] at val
  rw [val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt size,Nat.add_mul_div_left _ _ (by decide : 0<radix),Nat.div_eq_of_lt size,Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem covers_by_count {picks : List Nat} {xs : List Charge} (distinct : picks.Nodup)
    (cover : ∀ q ∈ picks,∃ x ∈ xs,x.p=q) (size : xs.length ≤ picks.length) :
    ∀ x ∈ xs,x.p ∈ picks := by
  have sub : picks.Subperm (xs.map Charge.p) := distinct.subperm (fun q h => by
    obtain ⟨x,hx,eq⟩ := cover _ h
    exact List.mem_map.mpr ⟨x,hx,eq⟩)
  obtain ⟨cs,perm,rest⟩ := sub
  have eqLen := perm.length_eq
  have equal : cs=xs.map Charge.p := rest.eq_of_length_le (by simpa using (show xs.length ≤ cs.length by omega))
  intro x hx
  rw [equal] at perm
  exact perm.mem_iff.mp (List.mem_map_of_mem hx)

end BudgetWalk.Book


/-! Every eligible true prime occurs in the certified price book with the required charge and successor. -/
namespace BudgetWalk.Market
open Mask Ambient Lanes Prices
def permits (tree : Book.Prefix) (m p w j i : ℕ) : Bool :=
  match tree.find p with
  | none => false
  | some a => a.p==p && a.w==w && a.i==i && a.j==j && (m &&& a.mask == m)

theorem permits_sound {tree : Book.Prefix} {m p w j i b : ℕ} (ok : permits tree m p w j i=true)
    (bit : m.testBit b=true) :
    ∃ x ∈ tree.items,x.p=p ∧ x.w=w ∧ x.i=i ∧ x.j=j ∧ x.mask.testBit b=true := by
  unfold permits at ok
  split at ok
  · contradiction
  · rename_i x found
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    have eq := congrArg (fun v : Nat => v.testBit b) ok.2
    simp only [Nat.testBit_and,bit,Bool.true_and] at eq
    exact ⟨x,Book.find_mem tree found,ok.1.1.1.1,ok.1.1.1.2,ok.1.1.2,ok.1.2,eq⟩
def allowed (tree : Book.Prefix) (m p w j : ℕ) :=
  match tree.find p with
  | none => false
  | some a => a.p==p && a.w==w && (w <<< a.i)==p+1 && a.j==j && (m &&& a.mask == m)

theorem permits_of {tree : Book.Prefix} {m p w j i : ℕ} (wp : 0<w) (shape : p+1=2^i*w)
    (yes : allowed tree m p w j=true) : permits tree m p w j i=true := by
  unfold allowed at yes
  unfold permits
  cases result : tree.find p with
  | none => simp [result] at yes
  | some a =>
    simp only [result,Bool.and_eq_true,beq_iff_eq] at yes ⊢
    obtain ⟨⟨⟨⟨hp,hw⟩,pw⟩,hj⟩,mask⟩ := yes
    have eq : 2^a.i*w=2^i*w := by simpa [Nat.shiftLeft_eq,Nat.mul_comm] using pw.trans shape
    have identical := Nat.eq_of_mul_eq_mul_right wp eq
    have ex := congrArg Nat.log2 identical
    simp only [Nat.log2_two_pow] at ex
    exact ⟨⟨⟨⟨hp,hw⟩,ex⟩,hj⟩,mask⟩
def rowOK (pool : ℕ → RowData) (tree : Book.Prefix) (low : ℕ) (levels : Levels)
    (w m n : ℕ) : Bool :=
  let r := pool w
  let H := levels.cap m
  (r.w==w) && decide (H < 2^(r.k+1)*w) && r.hits.all fun z =>
    let p := hitPrime z
    decide (p<low ∨ H≤p ∨ (p≤547 ∧ p∈fixed)) || allowed tree m p w (hitJump z)

theorem rowOK_sound {pool : ℕ → RowData} (valid : ∀ w,(pool w).valid=true)
    {tree : Book.Prefix} {low w m n i p : ℕ} {levels : Levels}
    (ip : 1 ≤ i) (eq : p+1=2^i*w) (pr : Nat.Prime p) (lo : low ≤ p)
    (hi : p < levels.cap m) (nf : p ∉ fixed) (ok : rowOK pool tree low levels w m n = true) :
    permits tree m p w (jump p) i = true := by
  simp only [rowOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨tag,cap⟩,hits⟩ := ok
  obtain ⟨j,rfl⟩ : ∃ j,i=j+1 := ⟨i-1,by omega⟩
  have small : j < (pool w).k := by
    by_contra! h
    have v := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : (pool w).k+1 ≤ j+1))
    omega
  have e : 2^j*(2*(pool w).w)-1=p := by rw [tag,←mul_assoc,←pow_succ,←eq]; omega
  have val := valid w
  simp only [RowData.valid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at val
  have mem := verifyRow_sound (pool w).k (2*(pool w).w) (pool w).cert j small val.1 (e ▸ pr)
  rw [e] at mem
  obtain ⟨z,hz,hp⟩ := List.mem_map.mp mem
  have h := hits z hz
  have wp : 0 < w := by
    by_contra! h
    have hw : w=0 := by omega
    rw [hw,Nat.mul_zero] at eq
    omega
  apply permits_of wp eq
  simpa only [hp,val.2 z hz,not_lt.mpr lo,not_le.mpr hi,nf,and_false,or_self,decide_false,Bool.false_or] using h


theorem mask_cover {pool : ℕ → RowData} (valid : ∀ w,(pool w).valid=true)
    {tree : Book.Prefix} {U O F : List ℕ} {w p i low start H b : ℕ} {levels : Levels} {tag : ℕ → ℕ}
    (hm : levels.sorted=true)
    (base : rowOK pool tree low levels 1 start 0 = true)
    (all : scan tag levels (rowOK pool tree low levels) U 1 start 0 = true)
    (sub : O ⊆ U) (nd : O.Nodup) (positive : ∀ q ∈ O,0<q) (sp : (w,F) ∈ splits O)
    (ip : 1 ≤ i) (eq : p+1=2^i*w) (pr : p.Prime) (lo : low≤p) (hi : p<H) (nf : p∉fixed)
    (limit : H ≤ levels.cap (fold tag start O)) (bitOn : (fold tag start O).testBit b=true) :
    ∃ x ∈ tree.items, x.p=p ∧ x.w=w ∧ x.i=i ∧ x.j=jump p ∧ x.mask.testBit b=true := by
  obtain ⟨S,hs,prod,len⟩ := Ambient.picked sp
  have su : S ⊆ U := fun q h => sub (hs.subset h)
  obtain ⟨V,perm,subV⟩ := (hs.nodup nd).subperm su
  have sv : V ⊆ O := fun q h => hs.subset (perm.mem_iff.mp h)
  have pc := levels.monotone hm (smaller tag start sv)
  have value : V.prod=w := perm.prod_eq.trans prod
  have two := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0<2) ip)
  simp only [pow_one] at two
  have bound : 2*(1*V.prod) ≤ levels.cap (fold tag start V) := by rw [one_mul,value]; omega
  have ok := scan_sound tag levels _ hm subV 1 start 0 (fun q h => positive q (sv h)) base bound all
  have length : V.length=O.length-F.length := by have := perm.length_eq; omega
  simp only [one_mul,zero_add,value,length] at ok
  have hit := rowOK_sound valid ip eq pr lo (hi.trans_le (limit.trans pc)) nf ok
  obtain ⟨b0,bo⟩ := (bit tag b start O).mp bitOn
  have ba := (bit tag b start V).mpr ⟨b0, fun q h => bo q (sv h)⟩
  exact permits_sound hit ba

end BudgetWalk.Market



/-! Joint registration of the price book, the dyadic domain, and the per-state readouts. -/
namespace BudgetWalk.Mask
inductive Names where
  | nil
  | node (q mask : Nat) (left right : Names)
  deriving Lean.ToExpr

def Names.get (q : Nat) : Names → Nat
  | .nil => 0
  | .node p m l r => if q<p then l.get q else if p<q then r.get q else m

def Names.keys : Names → List Nat
  | .nil => []
  | .node p _ l r => l.keys++p::r.keys

theorem Names.present {q i : Nat} : ∀ ns : Names,(ns.get q).testBit i=true → q ∈ ns.keys
  | .nil,h => by simp [get] at h
  | .node p m l r,h => by
    simp only [get] at h
    simp only [keys,List.mem_append,List.mem_cons]
    split at h
    · exact Or.inl (l.present h)
    split at h
    · exact Or.inr (Or.inr (r.present h))
    · exact Or.inr (Or.inl (by omega))

theorem Names.covered (ns : Names) {m i : Nat} {O : List Nat} (h : (fold (fun q => ns.get q) m O).testBit i=true) :
    O ⊆ ns.keys := fun q hq => ns.present (((bit _ _ _ _).mp h).2 q hq)

end BudgetWalk.Mask

namespace BudgetWalk.Book.Sweep
open Lanes Prices
structure Event where
  stop : Nat
  lane : Nat
  amount : Nat

def cash (xs : List Charge) := (xs.map (fun x => x.mask*x.value)).sum
def price (k : Nat) (xs : List Charge) := cash (xs.filter (fun a => a.p<k))
def strict {α : Type} (v : Nat) (f : Nat → α) : α :=
  match v with
  | 0 => f 0
  | n+1 => f (n+1)
theorem strict_eq {α : Type} (v : Nat) (f : Nat → α) : strict v f=f v := by cases v <;> rfl

def test (e : Event) (low acc : Nat) := decide (low≤e.stop) && e.amount==digit acc e.lane

def check (query : Nat → Event) : Nat → List Nat → List Charge → Nat → Nat → Bool
  | _,[],_,_,_ => true
  | 0,_::_,_,_,_ => false
  | k+1,i::is,[],low,acc => test (query i) low acc && check query k is [] low acc
  | k+1,i::is,a::as,low,acc =>
    if (query i).stop≤a.p then
      test (query i) low acc && check query k is (a::as) low acc
    else strict (acc+a.mask*a.value) (fun cost => check query k (i::is) as (max low (a.p+1)) cost)

theorem correct (query : Nat → Event) : ∀ fuel ids xs low acc,
    xs.Pairwise (fun a b => a.p≤b.p) → check query fuel ids xs low acc=true →
    ∀ i∈ids,low≤(query i).stop ∧ (query i).amount=digit (acc+price (query i).stop xs) (query i).lane := by
  intro fuel
  induction fuel with
  | zero =>
    intro ids xs low acc _ yes i mem
    cases ids with
    | nil => simp at mem
    | cons j js => simp [check] at yes
  | succ fuel ih =>
    intro ids xs low acc order yes i mem
    cases ids with
    | nil => simp at mem
    | cons j js =>
      cases xs with
      | nil =>
        simp only [check,Bool.and_eq_true] at yes
        rcases List.mem_cons.mp mem with rfl | tail
        · simpa [test,price,cash] using yes.1
        · exact ih _ _ low acc (by simp) yes.2 i tail
      | cons a as =>
        obtain ⟨first,sorted⟩ := List.pairwise_cons.mp order
        simp only [check,strict_eq] at yes
        split at yes
        · rename_i small
          simp only [Bool.and_eq_true] at yes
          obtain ⟨passed,next⟩ := yes
          rcases List.mem_cons.mp mem with rfl | tail
          · have empty : ((a::as).filter (fun x => x.p < (query i).stop))=[] := List.filter_eq_nil_iff.mpr (by
              intro x hx
              have lb : a.p≤x.p := (List.mem_cons.mp hx).elim (fun eq => eq ▸ le_rfl) (first _)
              simp [not_lt.mpr (small.trans lb)])
            simpa [price,empty,cash,test] using passed
          · exact ih _ _ low acc order next i tail
        · have h := ih _ _ (max low (a.p+1)) (acc+a.mask*a.value) sorted yes i mem
          have lt : a.p<(query i).stop := by have := h.1; omega
          have pl : price (query i).stop (a::as)=a.mask*a.value+price (query i).stop as := by
            simp [price,cash,List.filter_cons,lt]
          -- The lower end of the current scan interval is itself checked against the next atom.
          exact ⟨by omega,by simpa only [pl,Nat.add_assoc] using h.2⟩
end BudgetWalk.Book.Sweep

namespace BudgetWalk.Book.Sweep
open Lanes
structure Packet where
  cuts : Nat
  amounts : Nat
  order : List Nat
  deriving Lean.ToExpr

def slot (z i : Nat) := (z >>> (96*i)) % (2^96)
def Packet.query (t : Packet) (i : Nat) : Event := ⟨slot t.cuts i,i/3,slot t.amounts i⟩
def marks : List Nat → Nat
  | [] => 0
  | i::is => (2^i) ||| marks is

theorem marked {i : Nat} : ∀ ids : List Nat,(marks ids).testBit i=true → i∈ids
  | [],h => by simp [marks] at h
  | j::js,h => by
    simp only [marks,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with eq | h
    · simp_all
    · exact List.mem_cons_of_mem _ (marked js h)

def Packet.ok (p : Packet) (n : Nat) (xs : List Charge) : Bool :=
  let seen := marks p.order
  (List.range (3*n)).all (fun i => seen.testBit i) &&
    check p.query (p.order.length+xs.length+1) p.order xs 0 0

theorem Packet.sound {p : Packet} {n : Nat} {xs : List Charge}
    (sorted : xs.Pairwise (fun a b => a.p≤b.p)) (ok : p.ok n xs=true) {i : Nat} (hi : i<3*n) :
    slot p.amounts i = Lanes.digit (price (slot p.cuts i) xs) (i/3) := by
  simp only [Packet.ok,Bool.and_eq_true,List.all_eq_true] at ok
  have mem := marked p.order (ok.1 i (List.mem_range.mpr hi))
  simpa [Packet.query] using (correct _ _ _ _ _ _ sorted ok.2 i mem).2
end BudgetWalk.Book.Sweep

namespace BudgetWalk.Market.LinearBoard

def rising (a : Nat) : List Nat → Bool
  | [] => true
  | b::bs => decide (a≤b) && rising b bs
theorem ascending (a : Nat) : ∀ xs,rising a xs=true → (a::xs).Pairwise (·≤·)
  | [],_ => by simp
  | b::bs,h => by
    simp only [rising,Bool.and_eq_true,decide_eq_true_eq] at h
    have tail := ascending b bs h.2
    apply List.pairwise_cons.mpr
    refine ⟨?_,tail⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | rest
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp tail).1 x rest)
def sorted (xs : List Nat) := rising 0 xs
theorem sound {xs : List Nat} (h : sorted xs=true) : xs.Pairwise (·≤·) := (List.pairwise_cons.mp (ascending 0 xs h)).2
end BudgetWalk.Market.LinearBoard

namespace BudgetWalk.Market
open Ambient Mask Lanes Prices Book

structure Board where
  reserves : List ℕ
  low : ℕ
  levels : Levels
  tags : Names
  start : ℕ
  n : ℕ
  top : ℕ
  book : Book.Prefix
  packet : Sweep.Packet
  deriving Lean.ToExpr

def eligible (mask : ℕ) (x : Charge) := decide (2≤x.p) &&
  (x.mask &&& mask == x.mask) && (x.value == token (chargeFee x))

def boardOK (pool : ℕ → RowData) (t : Board) : Bool := (t.start==basis t.n) && (
  t.packet.ok t.n t.book.items && t.levels.sorted && (
  let test := rowOK pool t.book t.low t.levels
  (t.tags.keys == t.reserves) && LinearBoard.sorted t.reserves && t.book.ok t.n 0 t.top &&
    t.book.items.all (eligible t.start) && decide (totalValue t.book.items < base ∧ t.book.items.length < radix) &&
    test 1 t.start 0 && fast (fun q => t.tags.get q) t.levels test t.reserves 1 t.start 0 (t.levels.cap t.start)))

structure BoardSound (t : Board) : Prop where
  packet : t.packet.ok t.n t.book.items=true
  names : t.tags.keys=t.reserves
  ok : t.book.ok t.n 0 t.top=true
  costs : ∀ x ∈ t.book.items,2≤x.p ∧ x.mask &&& basis t.n=x.mask ∧ x.value=token (chargeFee x)
  limits : totalValue t.book.items < base ∧ t.book.items.length < radix
  cover : ∀ {O F : List ℕ} {w p i b H : ℕ}, O.Nodup → O ⊆ t.reserves → (∀q ∈ O,0<q) →
    (w,F) ∈ splits O → 1 ≤ i → p+1=2^i*w → p.Prime → t.low≤p → p<H → p∉fixed →
    H ≤ t.levels.cap (fold (fun q => t.tags.get q) t.start O) →
    (fold (fun q => t.tags.get q) t.start O).testBit (80*b)=true →
    ∃ x ∈ t.book.items,x.p=p ∧ x.w=w ∧ x.i=i ∧ x.j=jump p ∧ x.mask.testBit (80*b)=true

theorem audit {pool : ℕ → RowData} (valid : ∀ w,(pool w).valid=true) (t : Board) (ok : boardOK pool t=true) :
    BoardSound t := by
  simp only [boardOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨initial,ok⟩ := ok
  obtain ⟨⟨packet,hm⟩,⟨⟨⟨⟨⟨⟨names,sorted⟩,book⟩,items⟩,size⟩,first⟩,all⟩⟩ := ok
  have sorted := LinearBoard.sound sorted
  rw [fast_eq _ _ _ hm _ _ _ _ sorted] at all
  refine ⟨packet,beq_iff_eq.mp names,book,?_,size,?_⟩
  · intro x hx
    specialize items x hx
    simp only [eligible,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at items
    rw [beq_iff_eq.mp initial] at items
    exact ⟨items.1.1,items.1.2,items.2⟩
  · intro O F w p i b H nd sub pos sp ip eq pr lo hi nf lim bit
    exact mask_cover valid hm first all sub nd pos sp ip eq pr lo hi nf lim bit

def lookupPrice (b : Board) (i kind k : Nat) :=
  let id := 3*i+kind
  if Sweep.slot b.packet.cuts id=k then Sweep.slot b.packet.amounts id else digit (b.book.read b.n k) i

theorem lookup_eq {b : Board} (ok : BoardSound b) {i kind k : Nat} (idx : i<b.n) (ty : kind<3) :
    lookupPrice b i kind k=digit (b.book.read b.n k) i := by
  simp only [lookupPrice]
  split
  · rename_i matchCut
    have h := Sweep.Packet.sound (price_order _ ok.ok) ok.packet (i:=3*i+kind) (by omega)
    rw [matchCut,show (3*i+kind)/3=i by omega] at h
    exact h
  · rfl
def rangePrice (b : Board) (i u v l h : Nat) := lookupPrice b i v h-lookupPrice b i u l
theorem range_eq {b : Board} (ok : BoardSound b) {i u v l h : Nat} (idx : i<b.n) (hu : u<3) (hv : v<3) :
    rangePrice b i u v l h=reading b.n i l h b.book := by
  simp only [rangePrice,lookup_eq ok idx hu,lookup_eq ok idx hv,reading]

theorem read_fields {t : Board} (s : BoardSound t) {i l h : ℕ} (idx : i<t.n) (lim : l≤h) :
    reading t.n i l h t.book % radix=(active i l h t.book).length ∧
    reading t.n i l h t.book / radix=((active i l h t.book).map chargeFee).sum :=
  fields s.ok idx (fun _ hx => (s.costs _ hx).2.1) s.limits.1 s.limits.2 (fun _ hx => (s.costs _ hx).2.2) lim

end BudgetWalk.Market



/-! The least prime lies below the certified cutoff and has an explicitly checked successor. -/
namespace BudgetWalk.Market
open Mask Ambient Lanes Prices Book Loss

structure Claim where
  b : ℕ
  cutoff : ℕ
  exactProduct : Bool
  picks : List ℕ
  deriving Lean.ToExpr

def fails (board : Board) (c : Claim) (A B H n : ℕ) : Bool :=
  let V := c.cutoff
  if c.exactProduct then
    let xs := active c.b V H board.book
    xs.all (fun x => x.j==jump x.p) && decide (((2^256+1)*B*(H+1)^(n+1))*(xs.map (fun x => x.j*(x.p+1))).prod <
      (2^256*A*(H-1)^n*(H-3))*(xs.map (fun x => x.j*x.p-1)).prod)
  else decide (scale*((2^256+1)*B)+(2^256*A)*(bigFee n H+rangePrice board c.b 1 2 V H / radix)<scale*(2^256*A))

theorem fails_sound {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ} {board : Board} {c : Claim}
    (s : Feasible R O N A B) (ok : BoardSound board) (high : 5≤H) (idx : c.b<board.n)
    (low : c.cutoff≤H) (run : fails board c A B H O.length=true)
    (cover : ∀ q ∈ R,q<H → (∀ r ∈ R, ¬r ∣ q+1) → ∃ x ∈ active c.b c.cutoff H board.book,x.p=q ∧ x.j=jump q) : False := by
  let xs := active c.b c.cutoff H board.book
  let qs := xs.map Charge.p
  have lift : ∀ q ∈ R,q<H → (∀ r ∈ R, ¬r ∣ q+1) → q ∈ qs := fun q h hh hr =>
    by
      obtain ⟨x,hx,eq,_⟩ := cover q h hh hr
      exact List.mem_map.mpr ⟨x,hx,eq⟩
  have cost (x : Charge) (hx : x ∈ xs) := ok.costs x ((active_sub _ _ _ _).subset hx)
  have cp : ∀ q ∈ qs,2≤q := by
    intro q h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact (cost _ hx).1
  simp only [fails,range_eq ok idx (by decide : 1<3) (by decide : 2<3)] at run
  split at run
  · simp only [Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at run
    have actual : ∀ x∈xs,x.j=jump x.p := run.1
    have reach := reach_numbers s high qs cp lift
    have eq₁ : xs.map (fun x => x.j*x.p-1) = qs.map (fun q => jump q*q-1) := by
      simp only [qs,List.map_map,Function.comp_def]
      exact List.map_congr_left (fun x hx => by rw [actual x hx])
    have eq₂ : xs.map (fun x => x.j*(x.p+1)) = qs.map (fun q => jump q*(q+1)) := by
      simp only [qs,List.map_map,Function.comp_def]
      exact List.map_congr_left (fun x hx => by rw [actual x hx])
    exact (not_lt_of_ge reach) (eq₁ ▸ eq₂ ▸ of_decide_eq_true run.2)
  · let ys := xs.filter (fun x => x.j=jump x.p)
    let ps := ys.map Charge.p
    have reach := additive s high ps (by
      intro p hp
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
      exact (cost _ (List.mem_filter.mp hx).1).1) (by
      intro q h hh hr
      obtain ⟨x,hx,ep,ej⟩ := cover q h hh hr
      exact List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,by simpa [ep] using ej⟩,ep⟩)
    have eqs : ys.map chargeFee = ps.map (fun p => fee (jump p) p) := by
      simp only [ps,List.map_map,Function.comp_def]
      exact List.map_congr_left (fun x hx => by simp only [chargeFee,of_decide_eq_true (List.mem_filter.mp hx).2])
    have sub : (ys.map chargeFee).sum ≤ (xs.map chargeFee).sum :=
      ((List.filter_sublist (l:=xs)).map chargeFee).sum_le_sum (by simp)
    have fees := (read_fields ok idx low).2
    change reading board.n c.b c.cutoff H board.book / radix = (xs.map chargeFee).sum at fees
    rw [eqs,←fees] at sub
    exact (not_lt_of_ge (reach.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left sub _)) _))) (of_decide_eq_true run)


def pickedOK (board : Board) (c : Claim) (L t : ℕ) (O : List ℕ)
    (next : ℕ → ℕ → List ℕ → Bool) (p : ℕ) : Bool :=
  match board.book.find p with
  | none => false
  | some x => decide (L≤x.p ∧ x.p<c.cutoff ∧ x.p=p) && x.mask.testBit (80*c.b) &&
      next (p+1) (t+x.i) (p::(remains O x.w).reverse)

end BudgetWalk.Market
namespace BudgetWalk.Market
open Ambient Mask Book Lanes Prices Loss
structure Trace where
  key : Key
  low : Nat
  high : Nat
  v : Nat
  exactFlag : Bool
  picks : List Nat

def names (a : Array (Nat × Nat)) : Nat → Nat → Nat → Names
  | 0,_,_ => .nil
  | k+1,l,h => if h≤l then .nil else
    let mid := (l+h)/2
    let (q,m) := a[mid]?.getD (0,0)
    .node q m (names a k l mid) (names a k (mid+1) h)

def priceTree (a : Array Charge) : Nat → Nat → Nat → Book.Prefix
  | 0,_,_ => .nil
  | k+1,l,h => if h≤l then .nil else
    let mid := (l+h)/2
    let x := a[mid]?.getD ⟨0,0,0,0,0,0⟩
    let left := priceTree a k l mid
    let right := priceTree a k (mid+1) h
    .node x 0 left right

def packet (states : List Trace) (entries : Array Charge) : Sweep.Packet := Id.run do
  let cuts := (states.flatMap (fun a => [a.low,a.v,a.high])).toArray
  let ids := (Array.range cuts.size).qsort (fun i j => cuts[i]!<cuts[j]!)
  let mut amounts := Array.replicate cuts.size 0
  let mut pos := 0
  let mut acc := 0
  for id in ids do
    while pos < entries.size do
      let a := entries[pos]?.getD ⟨0,0,0,0,0,0⟩
      if cuts[id]!≤a.p then break
      acc := acc+a.mask*a.value
      pos := pos+1
    amounts := amounts.set! id (digit acc (id/3))
  let pack := fun (a : Array Nat) => a.foldr (fun x z => x+(z <<< 96)) 0
  return ⟨pack cuts,pack amounts,ids.toList⟩

def make (pool : ℕ → RowData) (states : List Trace) : Board := Id.run do
  let mut tags : Std.HashMap Nat Nat := {}
  let mut used : Std.HashMap Nat Nat := {}
  let mut mark := 1
  let mut start := 0
  let mut caps : Array (Nat × Nat) := #[(0,0)]
  let mut low := (states.head?.map Trace.low).getD 0
  for a in states do
    for q in a.key.O do tags := tags.insert q (tags.getD q 0 ||| mark)
    caps := caps.push (mark,a.high)
    start := start ||| mark
    mark := mark <<< 80
    low := min low a.low
    if 0<a.high then
      for (w,_) in products a.high a.key.O do used := used.insert w a.high
  let qs := (tags.toList.mergeSort (fun a b => a.1≤b.1)).toArray
  let mut atoms : List Charge := []
  for (w,H) in used.toList do
    let m := qs.foldl (fun v qm => if w%qm.1==0 then v &&& qm.2 else v) start
    for z in (pool w).hits do
      let p := hitPrime z
      if low≤p ∧ p<H ∧ (547<p ∨ p∉fixed) then
        let j := hitJump z
        atoms := ⟨p,m,token (fee j p),w,j,((p+1)/w).log2⟩::atoms
  let entries := (atoms.mergeSort (fun a b => a.p≤b.p)).toArray
  return ⟨qs.toList.map Prod.fst,low,highTree caps (caps.size.log2+3) 0 caps.size,
    names qs (qs.size.log2+3) 0 qs.size,start,states.length,entries.foldl (fun v x => max v (x.p+1)) 1,
    priceTree entries (entries.size.log2+3) 0 entries.size,packet states entries⟩

end BudgetWalk.Market

/-! An odd prime can fund the successors of at most one remaining support prime. -/
namespace BudgetWalk
theorem oneUse {R : Finset ℕ} {O : List ℕ} {N A B : ℕ} (s : Feasible R O N A B)
    {p q r : ℕ} (hp : p ∈ R) (hq : q ∈ R) (pr : r.Prime) (odd : r≠2)
    (dp : r ∣ p+1) (dq : r ∣ q+1) : p=q := by
  classical
  let F := O.toFinset
  have ids : (∏ z ∈ F,z)=O.prod := by rw [List.prod_toFinset _ s.distinct,List.map_id']
  obtain ⟨a,ledger⟩ := s.ledger
  rw [←ids] at ledger
  have ps : ∀ z ∈ R ∪ F,z.Prime := fun z h =>
    (Finset.mem_union.mp h).elim (fun h => (s.primes z h).1) (fun h => s.reserves z (List.mem_toFinset.mp h))
  have separate : Disjoint R F := Finset.disjoint_left.mpr (fun z hR hF => s.free z (List.mem_toFinset.mp hF) hR)
  have budget := factorBudget ps separate ledger pr odd
  have dp' : 1 ≤ (p+1).factorization r := pr.factorization_pos_of_dvd (Nat.succ_ne_zero _) dp
  have dq' : 1 ≤ (q+1).factorization r := pr.factorization_pos_of_dvd (Nat.succ_ne_zero _) dq
  by_contra ne
  have sub : ({p,q}:Finset ℕ) ⊆ R := Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
  have le := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun z : ℕ => (z+1).factorization r) sub
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair ne] at le
  split at budget <;> omega
end BudgetWalk


/-! Distinct proposed rebates each certify a different charge which cannot belong to the actual ledger. -/
namespace BudgetWalk.Market.Rebate
open Book Prices Lanes Loss
structure Pair where
  reserve : ℕ
  x : ℕ
  y : ℕ
  saving : ℕ
  deriving Lean.ToExpr
def ends (d : Pair) := [d.x,d.y]
def coins (ds : List Pair) := (ds.map Pair.saving).sum

theorem select (xs : List Charge) : ∀ ds : List Pair,(ds.flatMap ends).Nodup →
    (∀ d∈ds,∃ a∈xs,a.p∈ends d ∧ d.saving≤chargeFee a) →
    ∃ taken : List Charge,taken.Nodup ∧ taken⊆xs ∧ (∀ a∈taken,a.p∈ds.flatMap ends) ∧
      coins ds ≤ (taken.map chargeFee).sum
  | [],_,_ => ⟨[],by simp [coins]⟩
  | d::ds,nd,h => by
    simp only [List.flatMap_cons,List.nodup_append] at nd
    obtain ⟨a,mem,tag,gain⟩ := h d (by simp)
    obtain ⟨taken,uniq,sub,known,amt⟩ := select xs ds nd.2.1 (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have fresh : a∉taken := fun ha => nd.2.2 _ tag _ (known _ ha) rfl
    refine ⟨a::taken,List.nodup_cons.mpr ⟨fresh,uniq⟩,List.cons_subset.mpr ⟨mem,sub⟩,?_,?_⟩
    · intro b hb
      simp only [List.flatMap_cons,List.mem_append]
      exact (List.mem_cons.mp hb).elim (fun eq => Or.inl (eq ▸ tag)) (fun h => Or.inr (known _ h))
    · exact Nat.add_le_add gain amt

theorem discount (xs : List Charge) (ds : List Pair) (nd : (ds.flatMap ends).Nodup)
    (given : ∀ d∈ds,∃ a∈xs,a.p∈ends d ∧ d.saving≤chargeFee a) : coins ds ≤ (xs.map chargeFee).sum := by
  obtain ⟨taken,uniq,sub,_,amt⟩ := select xs ds nd given
  obtain ⟨zs,perm,sublist⟩ := uniq.subperm sub
  have le : (zs.map chargeFee).sum ≤ (xs.map chargeFee).sum := (sublist.map _).sum_le_sum (by simp)
  rw [(perm.map chargeFee).sum_eq] at le
  exact amt.trans le

def entry (b : Board) (c : Claim) (H p n : ℕ) :=
  match b.book.find p with
  | none => false
  | some x => decide (x.p=p ∧ c.cutoff≤p ∧ p<H ∧ n≤chargeFee x) && x.mask.testBit (80*c.b)

theorem member {b : Board} {c : Claim} {H p n : ℕ} (yes : entry b c H p n=true) :
    ∃ x∈active c.b c.cutoff H b.book,x.p=p ∧ n≤chargeFee x := by
  unfold entry at yes
  split at yes
  · contradiction
  · rename_i x e
    simp only [Bool.and_eq_true,decide_eq_true_eq] at yes
    obtain ⟨⟨eq,lo,hi,amt⟩,bit⟩ := yes
    exact ⟨x,membership.mpr ⟨find_mem _ e,eq ▸ lo,eq ▸ hi,bit⟩,eq,amt⟩

def good (b : Board) (c : Claim) (H : ℕ) (O : List ℕ) (d : Pair) :=
  decide (d.x≠d.y ∧ d.reserve∈O ∧ d.reserve≠2 ∧ d.reserve∣d.x+1 ∧ d.reserve∣d.y+1) &&
  entry b c H d.x d.saving && entry b c H d.y d.saving

theorem missing {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ} {b : Board} {c : Claim} {d : Pair}
    (s : Feasible R O N A B) (h : good b c H O d=true) :
    ∃ a∈active c.b c.cutoff H b.book,a.p∉R ∧ a.p∈ends d ∧ d.saving≤chargeFee a := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ne,rm,odd,rx,ry⟩,ex⟩,ey⟩ := h
  by_cases x : d.x∈R
  · obtain ⟨a,mem,ea,amt⟩ := member ey
    exact ⟨a,mem,ea ▸ (fun hy => ne (oneUse s x hy (s.reserves _ rm) odd rx ry)),by simp [ends,ea],amt⟩
  · obtain ⟨a,mem,ea,amt⟩ := member ex
    exact ⟨a,mem,ea ▸ x,by simp [ends,ea],amt⟩
end BudgetWalk.Market.Rebate


/-! A packed window includes every small actual root. Incompatible pairs lower its available total. -/
namespace BudgetWalk.Market.Rebate
open Book Prices Lanes Loss

theorem splitCost (f : Charge → Bool) : ∀ xs : List Charge,
    ((xs.filter f).map chargeFee).sum + ((xs.filter (fun a => !(f a))).map chargeFee).sum =
      (xs.map chargeFee).sum
  | [] => by simp
  | a::xs => by
    cases h : f a <;> simp [List.filter_cons,h,←splitCost f xs,Nat.add_left_comm,Nat.add_assoc]

def discounted (b : Board) (c : Claim) (ds : List Pair) (A B H : ℕ) (O : List ℕ) :=
  if ds.isEmpty then fails b c A B H O.length else
    decide (scale*((2^256+1)*B)+(2^256*A)*(bigFee O.length H+(rangePrice b c.b 1 2 c.cutoff H/radix-coins ds))
      < scale*(2^256*A)) &&
    decide ((ds.flatMap ends).Nodup) && ds.all (good b c H O)

theorem discounted_sound {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ} {b : Board} {c : Claim} {ds : List Pair}
    (s : Feasible R O N A B) (ok : BoardSound b) (hi : 5≤H) (idx : c.b<b.n) (lo : c.cutoff≤H)
    (yes : discounted b c ds A B H O=true)
    (cover : ∀ q∈R,q<H → (∀ r∈R,¬r∣q+1) → ∃ x∈active c.b c.cutoff H b.book,x.p=q ∧ x.j=jump q) : False := by
  classical
  simp only [discounted,range_eq ok idx (by decide : 1<3) (by decide : 2<3)] at yes
  split at yes
  · exact fails_sound s ok hi idx lo yes cover
  · simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at yes
    obtain ⟨⟨fail,nd⟩,pairs⟩ := yes
    let xs := active c.b c.cutoff H b.book
    let f : Charge → Bool := fun x => decide (x.p∈R ∧ x.j=jump x.p)
    let ys := xs.filter f
    let ps := ys.map Charge.p
    have reach := additive s hi ps (by
      intro q h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact (ok.costs _ ((active_sub _ _ _ _).subset (List.mem_filter.mp hx).1)).1) (by
      intro q h hh root
      obtain ⟨x,hx,eq,ej⟩ := cover q h hh root
      exact List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,by simp [f,eq,h,ej]⟩,eq⟩)
    have amounts : (ys.map chargeFee) = ps.map (fun q => fee (jump q) q) := by
      simp only [ps,List.map_map,Function.comp_def]
      apply List.map_congr_left
      intro x hx
      exact congrArg (fun j => fee j x.p) (of_decide_eq_true (List.mem_filter.mp hx).2 : x.p∈R ∧ x.j=jump x.p).2
    have back := discount (xs.filter (fun x => !(f x))) ds nd (by
      intro d hd
      obtain ⟨a,mem,absent,ends,gain⟩ := missing s (pairs _ hd)
      exact ⟨a,List.mem_filter.mpr ⟨mem,by simp [f,absent]⟩,ends,gain⟩)
    have split := splitCost f xs
    have total := (read_fields ok idx lo).2
    change reading b.n c.b c.cutoff H b.book/radix=(xs.map chargeFee).sum at total
    have budget : (ys.map chargeFee).sum ≤ reading b.n c.b c.cutoff H b.book/radix-coins ds := by
      dsimp only [ys]
      omega
    rw [←amounts] at reach
    exact (not_lt_of_ge (reach.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left budget _)) _))) fail
end BudgetWalk.Market.Rebate

/-! Least-prime closure using either ordinary range prices or exclusive bills. -/
namespace BudgetWalk.Market.Rebate
open Mask Ambient Lanes Prices Book Loss
def accepts (board : Board) (c : Claim) (bs : List Pair) (next : ℕ → ℕ → List ℕ → Bool) (N t : ℕ) (O : List ℕ) : Bool :=
  let A := 3*O.prod
  let B := 2^t
  let U := BudgetWalk.cutoff A B O.length
  let L := max N (B/(A-B)+1)
  let H := 8*U
  let m := fold (fun q => board.tags.get q) board.start O
  decide (B*(2^256+1)<A*2^256) && (decide (U≤L) ||
    (decide (c.b<board.n ∧ board.low≤L ∧ H≤board.levels.cap m ∧ L≤c.cutoff ∧ c.cutoff≤U) &&
    m.testBit (80*c.b) && (decide (U≤c.cutoff) || discounted board c bs A B H O) &&
    decide (c.picks.Nodup ∧ rangePrice board c.b 0 1 L c.cutoff % radix ≤ c.picks.length) &&
    c.picks.all (pickedOK board c L t O next)))

theorem accepts_sound {board : Board} (ok : BoardSound board) (c : Claim) (bs : List Pair) (next : ℕ → ℕ → List ℕ → Bool)
    (children : ∀ N t O,next N t O=true → Dead N t O) {N t : ℕ} {O : List ℕ}
    (res : accepts board c bs next N t O=true) : Dead N t O := by
  intro R s
  let A := 3*O.prod
  let B := 2^t
  let U := BudgetWalk.cutoff A B O.length
  let L := max N (B/(A-B)+1)
  let H := 8*U
  let V := c.cutoff
  simp only [accepts,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at res
  obtain ⟨margin,run⟩ := res
  obtain ⟨z,hz,zU⟩ := ratio_bound s (cutoff_valid A B O.length margin)
  let p := R.min' ⟨z,hz⟩
  have hp : p ∈ R := R.min'_mem _
  have least : ∀ q ∈ R,p ≤ q := fun q hq => R.min'_le q hq
  have hi : p<U := (least z hz).trans_lt zU
  have lb : ∀ q ∈ R,L ≤ q := fun q hq => max_le (s.floor q hq) (within s hq)
  obtain ⟨⟨⟨⟨bounds,bit⟩,short⟩,nums⟩,tested⟩ := run.resolve_left (not_le_of_gt ((lb p hp).trans_lt hi))
  obtain ⟨idx,lo,limit,lv,vu⟩ := bounds
  rw [range_eq ok idx (by decide : 0<3) (by decide : 1<3)] at nums
  have u4 : 4≤U := Nat.le_add_right 4 _
  have uH : U≤H := by dsimp only [H]; omega
  have high : 5≤H := by dsimp only [H]; omega
  have sub : O ⊆ board.reserves := ok.names ▸ board.tags.covered bit
  have lookup {q w i : ℕ} {F : List ℕ} (hq : q ∈ R) (hh : q<H)
      (sp : (w,F) ∈ splits O) (ip : 1 ≤ i) (eq : q+1=2^i*w) :=
    ok.cover s.distinct sub (fun q h => (s.reserves q h).pos) sp ip eq (s.primes q hq).1
      (lo.trans (lb q hq)) hh (fun h => s.absent q h hq) limit bit
  have pv : p<V := by
    rcases short with done | fail
    · exact hi.trans_le done
    · by_contra! beyond
      apply discounted_sound s ok high idx (vu.trans uH) fail
      intro q hq hh root
      obtain ⟨i,w,F,ip,sp,eq⟩ := shape_no_internal s hq root
      obtain ⟨x,hx,e,_,_,ej,on⟩ := lookup hq hh sp ip eq
      exact ⟨x,membership.mpr ⟨hx,e ▸ beyond.trans (least q hq),e ▸ hh,on⟩,e,ej⟩
  obtain ⟨i,w,F,ip,sp,eq⟩ := least_shape s hp least
  obtain ⟨x,hx,ep,ew,ei,_,on⟩ := lookup hp (hi.trans_le uH) sp ip eq
  have hx' : x ∈ active c.b L V board.book := membership.mpr ⟨hx,ep ▸ lb p hp,ep ▸ pv,on⟩
  have inWindow {q : ℕ} (hq : q ∈ c.picks) : ∃ a ∈ active c.b L V board.book,a.p=q := by
    have valid := tested q hq
    simp only [pickedOK] at valid
    split at valid
    · contradiction
    · rename_i a found
      simp only [Bool.and_eq_true,decide_eq_true_eq] at valid
      exact ⟨a,membership.mpr ⟨find_mem _ found,valid.1.1.1,valid.1.1.2.1,valid.1.2⟩,valid.1.1.2.2⟩
  have size := (read_fields ok idx lv).1
  have mem := covers_by_count nums.1 (fun q hq => inWindow hq) (size ▸ nums.2) x hx'
  have yes := tested p (ep ▸ mem)
  have found := Book.found _ ok.ok x hx
  rw [ep] at found
  simp only [pickedOK,found,Bool.and_eq_true,ew,ei] at yes
  have wp : 0<w := by
    by_contra! fail
    have zero : w=0 := by omega
    rw [zero,Nat.mul_zero] at eq
    omega
  have log : ((p+1)/w).log2=i := by rw [eq,Nat.mul_div_cancel _ wp,Nat.log2_two_pow]
  have after := next_dyadic s hp least sp eq
  rw [log] at after
  rw [rest s.reserves s.distinct sp] at yes
  exact children _ _ _ yes.2 _ after

end BudgetWalk.Market.Rebate


/-! Check small groups independently and compose their actual H4 closures. -/
namespace BudgetWalk.Market.Rebate
open Ambient

inductive Routes where
  | nil
  | node (floor : ℕ) (c : Claim) (bs : List Pair) (kids siblings : Routes)
  deriving Lean.ToExpr

def follow (b : Board) (out : ℕ → ℕ → List ℕ → Bool) : Routes → ℕ → ℕ → List ℕ → Bool
  | .nil,_,_,_ => false
  | .node f c bs kids rest,N,t,O =>
    if f=N then accepts b c bs (fun n u os => follow b out kids n u os || out n u os) N t O
    else follow b out rest N t O

theorem follow_sound (b : Board) (ok : BoardSound b) (out : ℕ → ℕ → List ℕ → Bool)
    (closed : ∀ N t O,out N t O=true → Dead N t O) :
    ∀ ns N t O,follow b out ns N t O=true → Dead N t O
  | .nil,_,_,_,h => by simp [follow] at h
  | .node f c bs kids rest,N,t,O,h => by
    simp only [follow] at h
    split at h
    · apply accepts_sound ok c bs _ _ h
      intro n u os next
      simp only [Bool.or_eq_true] at next
      rcases next with inner | outer
      · exact follow_sound b ok out closed kids n u os inner
      · exact closed n u os outer
    · exact follow_sound b ok out closed rest N t O h

inductive Parts where
  | nil
  | group (k : Key) (b : Board) (nodes : Routes) (children siblings : Parts)
  deriving Lean.ToExpr

def hasRoot (N t : ℕ) (O : List ℕ) : Parts → Bool
  | .nil => false
  | .group k _ _ _ rest => (k.N==N && k.t==t && k.O==O) || hasRoot N t O rest

def checkPart (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) (k : Key) (b : Board) (ns : Routes) (kids : Parts) :=
  boardOK pool b && follow b (fun N t O => hasRoot N t O kids || cut N t O) ns k.N k.t k.O

inductive Checked (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) : Parts → Prop where
  | nil : Checked pool cut .nil
  | group {k b ns kids siblings} : checkPart pool cut k b ns kids = true →
    Checked pool cut kids → Checked pool cut siblings → Checked pool cut (.group k b ns kids siblings)

theorem close (pool : ℕ → RowData) (valid : ∀ w,(pool w).valid=true)
    (cut : ℕ → ℕ → List ℕ → Bool) (ext : ∀ N t O,cut N t O=true → Dead N t O)
    {parts : Parts} (ok : Checked pool cut parts) : ∀ N t O,hasRoot N t O parts=true → Dead N t O := by
  induction ok with
  | nil => intro N t O h; simp [hasRoot] at h
  | @group k b ns kids siblings run _ _ ihc ihs =>
    intro N t O h
    simp only [hasRoot,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
    simp only [checkPart,Bool.and_eq_true] at run
    rcases h with ⟨⟨rfl,rfl⟩,rfl⟩ | tail
    · apply follow_sound b (audit valid b run.1) _ _ ns _ _ _ run.2
      intro N t O yes
      rw [Bool.or_eq_true] at yes
      exact yes.elim (ihc N t O) (ext N t O)
    · exact ihs _ _ _ tail

end BudgetWalk.Market.Rebate


/-! Generate numerical price and adjacency data. The subsequent kernel check verifies both independently. -/
namespace BudgetWalk.Market.Rebate
open Ambient Mask Book Lanes Prices Loss
structure Trace where
  key : Key
  low : Nat
  high : Nat
  v : Nat
  exactFlag : Bool
  bills : List Pair
  picks : List Nat

inductive TreeTrace where
  | node (row : Trace) (kids : List TreeTrace)

def options (O : List Nat) (ps : List Entry) : List Pair := Id.run do
  let mut out := []
  for x in ps do
    for y in ps do
      if x.p < y.p then
        let g := Nat.gcd x.w y.w
        if g>1 then
          if let some r := O.find? (fun q => g%q==0) then
            out := ⟨r,x.p,y.p,min (fee x.j x.p) (fee y.j y.p)⟩::out
  return out.mergeSort (fun a b => decide (b.saving<a.saving ∨ (a.saving=b.saving ∧
    (a.x<b.x ∨ (a.x=b.x ∧ a.y≤b.y)))))

def choose (need : Nat) (ds : List Pair) : Option (List Pair) := Id.run do
  let mut used : List Nat := []
  let mut picked := []
  let mut total := 0
  for d in ds do
    if d.x∉used ∧ d.y∉used then
      picked := d::picked
      used := d.x::d.y::used
      total := total+d.saving
      if total≥need then return some picked
      if picked.length≥3 then return none
  return none

def stronger (O : List Nat) (A B H : Nat) (all good : List Entry) : Option (Nat × List Pair) :=
  good.reverse.findSome? fun x =>
    let ps := all.filter (fun y => x.p≤y.p)
    let used := ps.foldl (fun f y => f+fee y.j y.p) (bigFee O.length H)
    let delta := (2^256*A)-(2^256+1)*B
    if 2^256*A*used < Loss.scale*delta then some (x.p,[]) else
      let needed := (2^256*A*used-Loss.scale*delta)/(2^256*A)+1
      (choose needed (options O ps)).map (fun ds => (x.p,ds))

def explore (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) : Nat → Nat → Nat → List Nat → TreeTrace
  | 0,N,t,O => .node ⟨⟨N,t,O⟩,N,0,N,false,[],[]⟩ []
  | k+1,N,t,O =>
    let A : Nat := 3*O.prod
    let B : Nat := 2^t
    let U : Nat := BudgetWalk.cutoff A B O.length
    let L : Nat := max N (B/(A-B)+1)
    let H : Nat := 8*U
    if U≤L then .node ⟨⟨N,t,O⟩,L,0,L,false,[],[]⟩ [] else
      let xs := (collect pool L H O).getD []
      let good := children U (xs.insertionSort BudgetWalk.descending)
        (2^256*A*(H-1)^O.length*(H-3)) ((2^256+1)*B*(H+1)^(O.length+1))
      let picks := good.map Entry.p
      let V : Nat := xs.foldl (fun v x => if x.p<U ∧ x.p∉picks then min v x.p else v) U
      let cost : Nat := xs.foldl (fun f x => if V≤x.p then f+fee x.j x.p else f) (bigFee O.length H)
      let exactFlag : Bool := (V < U) && Nat.ble (Loss.scale*(2^256*A)) (Loss.scale*((2^256+1)*B)+(2^256*A)*cost)
      let selected := stronger O A B H xs good
      let (v,bs) := selected.getD (V,[])
      let children := good.filter (fun y => y.p<v)
      TreeTrace.node ⟨⟨N,t,O⟩,L,H,v,exactFlag,bs,children.map Entry.p⟩ (children.filterMap (fun x =>
        let T := t+((x.p+1)/x.w).log2
        let os := x.p::x.kept
        if cut (x.p+1) T os then none else some (explore pool cut k (x.p+1) T os)))

inductive Draft where
  | nil
  | node (row : Trace) (kids siblings : Draft)

def fill (states : List Trace) : Draft → Routes
  | .nil => .nil
  | .node r kids siblings =>
    let b := states.findIdx (fun t => t.key.N == r.key.N && t.key.t == r.key.t && t.key.O == r.key.O)
    .node r.key.N ⟨b,r.v,r.exactFlag,r.picks⟩ r.bills (fill states kids) (fill states siblings)

structure Bundle where
  row : Trace
  all : List Trace
  count : Nat
  nodes : Draft
  below : Parts

def appendParts : Parts → Parts → Parts
  | .nil,t => t
  | .group k b n c s,t => .group k b n c (appendParts s t)

def emit (pool : ℕ → RowData) (b : Bundle) (rest : Parts) : Parts :=
  let states := b.all.mergeSort (fun a b => a.high ≤ b.high)
  .group b.row.key (Market.make pool (states.map (fun a => ⟨a.key,a.low,a.high,a.v,a.exactFlag,a.picks⟩))) (fill states (.node b.row b.nodes .nil)) b.below rest

def arrange (pool : ℕ → RowData) (cap : Nat) : Nat → TreeTrace → Bundle
  | 0,.node row _ => ⟨row,[row],1,.nil,.nil⟩
  | k+1,.node row kids =>
    kids.foldl (fun acc c =>
      let child := arrange pool cap k c
      if acc.count+child.count ≤ cap then
        ⟨acc.row,child.all++acc.all,acc.count+child.count,.node child.row child.nodes acc.nodes,appendParts child.below acc.below⟩
      else {acc with below := emit pool child acc.below}) ⟨row,[row],1,.nil,.nil⟩

def certificate (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) (cap N t : Nat) (O : List Nat) : Parts :=
  emit pool (arrange pool cap 48 (explore pool cut 48 N t O)) .nil

end BudgetWalk.Market.Rebate
namespace BudgetWalk.Literal
open Ambient Market
def cache (cs : List Key) (N t : ℕ) (O : List ℕ) : Bool :=
  if O.Nodup then cs.any (fun c => c.N == N && c.t == t && c.O == O) else true
def Closed (cs : List Key) := ∀ k ∈ cs, Dead k.N k.t k.O
theorem nilClosed : Closed [] := by simp [Closed]
theorem pushClosed {k : Key} {ks : List Key} (hk : Dead k.N k.t k.O) (hs : Closed ks) : Closed (k::ks) := by
  intro a h
  rcases List.mem_cons.mp h with rfl | tail
  · exact hk
  · exact hs _ tail
theorem cacheClosed (cs : List Key) (c : Closed cs) (N t : ℕ) (O : List ℕ) :
    cache cs N t O = true → Dead N t O := by
  intro yes
  by_cases hd : O.Nodup
  · have hit : cs.any (fun k => k.N == N && k.t == t && k.O == O) = true := by
      simpa only [cache, if_pos hd] using yes
    obtain ⟨k,mem,eq⟩ := List.any_eq_true.mp hit
    simp only [Bool.and_eq_true,beq_iff_eq] at eq
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
    exact c _ mem
  · intro R f
    exact hd f.distinct
def proposeParts (k : Key) (cs : List Key) := Market.Rebate.certificate pool (cache cs) 240 k.N k.t k.O
theorem stitch (k : Key) (cs : List Key) (p : Market.Rebate.Parts) (c : Closed cs)
    (h : Market.Rebate.Checked pool (cache cs) p := by
      repeat' first | apply Market.Rebate.Checked.group | exact Market.Rebate.Checked.nil
      all_goals decide +kernel)
    (ok : Market.Rebate.hasRoot k.N k.t k.O p = true := by decide +kernel) : Dead k.N k.t k.O :=
  Market.Rebate.close pool valid (cache cs) (cacheClosed cs c) h _ _ _ ok

theorem verifyParts (cs : List Key) (p : Market.Rebate.Parts) (h : Market.Rebate.Checked pool (cache cs) p := by
  repeat' first | apply Market.Rebate.Checked.group | exact Market.Rebate.Checked.nil
  all_goals decide +kernel) : Market.Rebate.Checked pool (cache cs) p := h


def ck0 : Key := ⟨44,27,[13, 31, 37, 43, 71]⟩
def cl0 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part0 : Market.Rebate.Parts := eval% proposeParts ck0 cl0
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed0 : Market.Rebate.Checked pool (cache cl0) part0 := verifyParts _ _
theorem done0 : Dead ck0.N ck0.t ck0.O := stitch ck0 cl0 part0 nilClosed passed0
def ck1 : Key := ⟨9932,73,[9931, 7933, 6121, 127, 6277, 8191]⟩
def cl1 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part1 : Market.Rebate.Parts := eval% proposeParts ck1 cl1
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed1 : Market.Rebate.Checked pool (cache cl1) part1 := verifyParts _ _
theorem done1 : Dead ck1.N ck1.t ck1.O := stitch ck1 cl1 part1 nilClosed passed1
def ck2 : Key := ⟨63464,84,[63463, 12241, 8191, 127, 73, 5503, 19861]⟩
def cl2 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part2 : Market.Rebate.Parts := eval% proposeParts ck2 cl2
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed2 : Market.Rebate.Checked pool (cache cl2) part2 := verifyParts _ _
theorem done2 : Dead ck2.N ck2.t ck2.O := stitch ck2 cl2 part2 nilClosed passed2
def ck3 : Key := ⟨19862,81,[19861, 7933, 5503, 73, 127, 8191, 12241]⟩
def cl3 : List Key := [ck2]
set_option maxRecDepth 131072 in
noncomputable def part3 : Market.Rebate.Parts := eval% proposeParts ck3 cl3
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed3 : Market.Rebate.Checked pool (cache cl3) part3 := verifyParts _ _
theorem done3 : Dead ck3.N ck3.t ck3.O := stitch ck3 cl3 part3 (pushClosed done2 nilClosed) passed3
def ck4 : Key := ⟨391712,103,[391711, 16381, 9931, 7933, 5503, 73, 127, 131071]⟩
def cl4 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part4 : Market.Rebate.Parts := eval% proposeParts ck4 cl4
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed4 : Market.Rebate.Checked pool (cache cl4) part4 := verifyParts _ _
theorem done4 : Dead ck4.N ck4.t ck4.O := stitch ck4 cl4 part4 nilClosed passed4
def ck5 : Key := ⟨97928,84,[97927, 127, 73, 5503, 7933, 9931, 16381]⟩
def cl5 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part5 : Market.Rebate.Parts := eval% proposeParts ck5 cl5
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed5 : Market.Rebate.Checked pool (cache cl5) part5 := verifyParts _ _
theorem done5 : Dead ck5.N ck5.t ck5.O := stitch ck5 cl5 part5 nilClosed passed5
def ck6 : Key := ⟨16382,81,[16381, 9931, 7933, 5503, 73, 127, 12241]⟩
def cl6 : List Key := [ck4,ck5]
set_option maxRecDepth 131072 in
noncomputable def part6 : Market.Rebate.Parts := eval% proposeParts ck6 cl6
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed6 : Market.Rebate.Checked pool (cache cl6) part6 := verifyParts _ _
theorem done6 : Dead ck6.N ck6.t ck6.O := stitch ck6 cl6 part6 (pushClosed done4 (pushClosed done5 nilClosed)) passed6
def ck7 : Key := ⟨9344,84,[9343, 7933, 5503, 191, 13, 127, 6121, 8191]⟩
def cl7 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part7 : Market.Rebate.Parts := eval% proposeParts ck7 cl7
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed7 : Market.Rebate.Checked pool (cache cl7) part7 := verifyParts _ _
theorem done7 : Dead ck7.N ck7.t ck7.O := stitch ck7 cl7 part7 nilClosed passed7
def ck8 : Key := ⟨60728,84,[60727, 8191, 5503, 191, 127, 7933, 12241]⟩
def cl8 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part8 : Market.Rebate.Parts := eval% proposeParts ck8 cl8
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed8 : Market.Rebate.Checked pool (cache cl8) part8 := verifyParts _ _
theorem done8 : Dead ck8.N ck8.t ck8.O := stitch ck8 cl8 part8 nilClosed passed8
def ck9 : Key := ⟨7592,66,[7591, 5503, 191, 127, 3967, 6121]⟩
def cl9 : List Key := [ck8]
set_option maxRecDepth 131072 in
noncomputable def part9 : Market.Rebate.Parts := eval% proposeParts ck9 cl9
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed9 : Market.Rebate.Checked pool (cache cl9) part9 := verifyParts _ _
theorem done9 : Dead ck9.N ck9.t ck9.O := stitch ck9 cl9 part9 (pushClosed done8 nilClosed) passed9
def ck10 : Key := ⟨5504,62,[5503, 3061, 73, 191, 13, 127, 3967]⟩
def cl10 : List Key := [ck3,ck6,ck7,ck9]
set_option maxRecDepth 131072 in
noncomputable def part10 : Market.Rebate.Parts := eval% proposeParts ck10 cl10
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed10 : Market.Rebate.Checked pool (cache cl10) part10 := verifyParts _ _
theorem done10 : Dead ck10.N ck10.t ck10.O := stitch ck10 cl10 part10 (pushClosed done3 (pushClosed done6 (pushClosed done7 (pushClosed done9 nilClosed)))) passed10
def ck11 : Key := ⟨97928,85,[97927, 9343, 43, 191, 3967, 8191, 52813]⟩
def cl11 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part11 : Market.Rebate.Parts := eval% proposeParts ck11 cl11
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed11 : Market.Rebate.Checked pool (cache cl11) part11 := verifyParts _ _
theorem done11 : Dead ck11.N ck11.t ck11.O := stitch ck11 cl11 part11 nilClosed passed11
def ck12 : Key := ⟨24482,79,[24481, 9343, 3301, 43, 191, 3967, 8191]⟩
def cl12 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part12 : Market.Rebate.Parts := eval% proposeParts ck12 cl12
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed12 : Market.Rebate.Checked pool (cache cl12) part12 := verifyParts _ _
theorem done12 : Dead ck12.N ck12.t ck12.O := stitch ck12 cl12 part12 nilClosed passed12
def ck13 : Key := ⟨16382,79,[16381, 9343, 3301, 43, 191, 3967, 12241]⟩
def cl13 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part13 : Market.Rebate.Parts := eval% proposeParts ck13 cl13
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed13 : Market.Rebate.Checked pool (cache cl13) part13 := verifyParts _ _
theorem done13 : Dead ck13.N ck13.t ck13.O := stitch ck13 cl13 part13 nilClosed passed13
def ck14 : Key := ⟨12242,78,[12241, 8191, 3967, 191, 43, 3301, 9343]⟩
def cl14 : List Key := [ck11,ck12,ck13]
set_option maxRecDepth 131072 in
noncomputable def part14 : Market.Rebate.Parts := eval% proposeParts ck14 cl14
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed14 : Market.Rebate.Checked pool (cache cl14) part14 := verifyParts _ _
theorem done14 : Dead ck14.N ck14.t ck14.O := stitch ck14 cl14 part14 (pushClosed done11 (pushClosed done12 (pushClosed done13 nilClosed))) passed14
def ck15 : Key := ⟨262112,97,[262111, 26407, 43, 191, 73, 7933, 12241, 131071]⟩
def cl15 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part15 : Market.Rebate.Parts := eval% proposeParts ck15 cl15
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed15 : Market.Rebate.Checked pool (cache cl15) part15 := verifyParts _ _
theorem done15 : Dead ck15.N ck15.t ck15.O := stitch ck15 cl15 part15 nilClosed passed15
def ck16 : Key := ⟨223088,96,[223087, 26407, 8191, 43, 7933, 12241, 131071]⟩
def cl16 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part16 : Market.Rebate.Parts := eval% proposeParts ck16 cl16
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed16 : Market.Rebate.Checked pool (cache cl16) part16 := verifyParts _ _
theorem done16 : Dead ck16.N ck16.t ck16.O := stitch ck16 cl16 part16 nilClosed passed16
def ck17 : Key := ⟨131072,92,[131071, 12241, 7933, 73, 191, 43, 8191, 26407]⟩
def cl17 : List Key := [ck15,ck16]
set_option maxRecDepth 131072 in
noncomputable def part17 : Market.Rebate.Parts := eval% proposeParts ck17 cl17
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed17 : Market.Rebate.Checked pool (cache cl17) part17 := verifyParts _ _
theorem done17 : Dead ck17.N ck17.t ck17.O := stitch ck17 cl17 part17 (pushClosed done15 (pushClosed done16 nilClosed)) passed17
def ck18 : Key := ⟨12242,72,[12241, 7933, 73, 191, 43, 3301, 8191]⟩
def cl18 : List Key := [ck17]
set_option maxRecDepth 131072 in
noncomputable def part18 : Market.Rebate.Parts := eval% proposeParts ck18 cl18
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed18 : Market.Rebate.Checked pool (cache cl18) part18 := verifyParts _ _
theorem done18 : Dead ck18.N ck18.t ck18.O := stitch ck18 cl18 part18 (pushClosed done17 nilClosed) passed18
def ck19 : Key := ⟨6278,58,[6277, 3967, 191, 3301, 6121]⟩
def cl19 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part19 : Market.Rebate.Parts := eval% proposeParts ck19 cl19
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed19 : Market.Rebate.Checked pool (cache cl19) part19 := verifyParts _ _
theorem done19 : Dead ck19.N ck19.t ck19.O := stitch ck19 cl19 part19 nilClosed passed19
def ck20 : Key := ⟨5504,63,[5503, 3301, 191, 73, 3061, 3967]⟩
def cl20 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part20 : Market.Rebate.Parts := eval% proposeParts ck20 cl20
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed20 : Market.Rebate.Checked pool (cache cl20) part20 := verifyParts _ _
theorem done20 : Dead ck20.N ck20.t ck20.O := stitch ck20 cl20 part20 nilClosed passed20
def ck21 : Key := ⟨3302,49,[3301, 31, 43, 191, 73, 3061]⟩
def cl21 : List Key := [ck14,ck18,ck19,ck20]
set_option maxRecDepth 131072 in
noncomputable def part21 : Market.Rebate.Parts := eval% proposeParts ck21 cl21
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed21 : Market.Rebate.Checked pool (cache cl21) part21 := verifyParts _ _
theorem done21 : Dead ck21.N ck21.t ck21.O := stitch ck21 cl21 part21 (pushClosed done14 (pushClosed done18 (pushClosed done19 (pushClosed done20 nilClosed)))) passed21
def ck22 : Key := ⟨9344,89,[9343, 7933, 1531, 127, 191, 1663, 5503, 8191]⟩
def cl22 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part22 : Market.Rebate.Parts := eval% proposeParts ck22 cl22
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed22 : Market.Rebate.Checked pool (cache cl22) part22 := verifyParts _ _
theorem done22 : Dead ck22.N ck22.t ck22.O := stitch ck22 cl22 part22 nilClosed passed22
def ck23 : Key := ⟨131072,92,[131071, 12241, 1663, 191, 31, 127, 16381, 50221]⟩
def cl23 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part23 : Market.Rebate.Parts := eval% proposeParts ck23 cl23
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed23 : Market.Rebate.Checked pool (cache cl23) part23 := verifyParts _ _
theorem done23 : Dead ck23.N ck23.t ck23.O := stitch ck23 cl23 part23 nilClosed passed23
def ck24 : Key := ⟨3405824,138,[3405823, 524287, 253951, 18541, 191, 43, 16381, 131071, 783421]⟩
def cl24 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part24 : Market.Rebate.Parts := eval% proposeParts ck24 cl24
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed24 : Market.Rebate.Checked pool (cache cl24) part24 := verifyParts _ _
theorem done24 : Dead ck24.N ck24.t ck24.O := stitch ck24 cl24 part24 nilClosed passed24
def ck25 : Key := ⟨2373248,134,[2373247, 524287, 253951, 1663, 191, 43, 16381, 131071, 783421]⟩
def cl25 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part25 : Market.Rebate.Parts := eval% proposeParts ck25 cl25
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed25 : Market.Rebate.Checked pool (cache cl25) part25 := verifyParts _ _
theorem done25 : Dead ck25.N ck25.t ck25.O := stitch ck25 cl25 part25 nilClosed passed25
def ck26 : Key := ⟨2288288,132,[2288287, 524287, 253951, 18541, 191, 16381, 131071, 783421]⟩
def cl26 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part26 : Market.Rebate.Parts := eval% proposeParts ck26 cl26
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed26 : Market.Rebate.Checked pool (cache cl26) part26 := verifyParts _ _
theorem done26 : Dead ck26.N ck26.t ck26.O := stitch ck26 cl26 part26 nilClosed passed26
def ck27 : Key := ⟨783422,127,[783421, 131071, 16381, 43, 191, 1663, 18541, 253951, 524287]⟩
def cl27 : List Key := [ck24,ck25,ck26]
set_option maxRecDepth 131072 in
noncomputable def part27 : Market.Rebate.Parts := eval% proposeParts ck27 cl27
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed27 : Market.Rebate.Checked pool (cache cl27) part27 := verifyParts _ _
theorem done27 : Dead ck27.N ck27.t ck27.O := stitch ck27 cl27 part27 (pushClosed done24 (pushClosed done25 (pushClosed done26 nilClosed))) passed27
def ck28 : Key := ⟨391712,107,[391711, 131071, 16381, 43, 191, 1663, 18541, 253951]⟩
def cl28 : List Key := [ck27]
set_option maxRecDepth 131072 in
noncomputable def part28 : Market.Rebate.Parts := eval% proposeParts ck28 cl28
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed28 : Market.Rebate.Checked pool (cache cl28) part28 := verifyParts _ _
theorem done28 : Dead ck28.N ck28.t ck28.O := stitch ck28 cl28 part28 (pushClosed done27 nilClosed) passed28
def ck29 : Key := ⟨18542,72,[18541, 12241, 1663, 191, 43, 31, 16381]⟩
def cl29 : List Key := [ck28]
set_option maxRecDepth 131072 in
noncomputable def part29 : Market.Rebate.Parts := eval% proposeParts ck29 cl29
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed29 : Market.Rebate.Checked pool (cache cl29) part29 := verifyParts _ _
theorem done29 : Dead ck29.N ck29.t ck29.O := stitch ck29 cl29 part29 (pushClosed done28 nilClosed) passed29
def ck30 : Key := ⟨74168,76,[74167, 10663, 1663, 191, 8191, 12241]⟩
def cl30 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part30 : Market.Rebate.Parts := eval% proposeParts ck30 cl30
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed30 : Market.Rebate.Checked pool (cache cl30) part30 := verifyParts _ _
theorem done30 : Dead ck30.N ck30.t ck30.O := stitch ck30 cl30 part30 nilClosed passed30
def ck31 : Key := ⟨10664,72,[10663, 6121, 1663, 73, 191, 127, 8191]⟩
def cl31 : List Key := [ck30]
set_option maxRecDepth 131072 in
noncomputable def part31 : Market.Rebate.Parts := eval% proposeParts ck31 cl31
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed31 : Market.Rebate.Checked pool (cache cl31) part31 := verifyParts _ _
theorem done31 : Dead ck31.N ck31.t ck31.O := stitch ck31 cl31 part31 (pushClosed done30 nilClosed) passed31
def ck32 : Key := ⟨507902,122,[507901, 388111, 43, 1663, 9343, 131071, 262111, 391711]⟩
def cl32 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part32 : Market.Rebate.Parts := eval% proposeParts ck32 cl32
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed32 : Market.Rebate.Checked pool (cache cl32) part32 := verifyParts _ _
theorem done32 : Dead ck32.N ck32.t ck32.O := stitch ck32 cl32 part32 nilClosed passed32
def ck33 : Key := ⟨391712,121,[391711, 262111, 131071, 9343, 1663, 43, 253951, 388111]⟩
def cl33 : List Key := [ck32]
set_option maxRecDepth 131072 in
noncomputable def part33 : Market.Rebate.Parts := eval% proposeParts ck33 cl33
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed33 : Market.Rebate.Checked pool (cache cl33) part33 := verifyParts _ _
theorem done33 : Dead ck33.N ck33.t ck33.O := stitch ck33 cl33 part33 (pushClosed done32 nilClosed) passed33
def ck34 : Key := ⟨262112,102,[262111, 97927, 9343, 1663, 191, 43, 31, 127, 131071]⟩
def cl34 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part34 : Market.Rebate.Parts := eval% proposeParts ck34 cl34
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed34 : Market.Rebate.Checked pool (cache cl34) part34 := verifyParts _ _
theorem done34 : Dead ck34.N ck34.t ck34.O := stitch ck34 cl34 part34 nilClosed passed34
def ck35 : Key := ⟨1048448,136,[1048447, 253951, 97927, 9343, 1663, 191, 43, 127, 131071, 524287]⟩
def cl35 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part35 : Market.Rebate.Parts := eval% proposeParts ck35 cl35
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed35 : Market.Rebate.Checked pool (cache cl35) part35 := verifyParts _ _
theorem done35 : Dead ck35.N ck35.t ck35.O := stitch ck35 cl35 part35 nilClosed passed35
def ck36 : Key := ⟨262112,115,[262111, 131071, 127, 43, 191, 1663, 9343, 97927, 253951]⟩
def cl36 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part36 : Market.Rebate.Parts := eval% proposeParts ck36 cl36
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed36 : Market.Rebate.Checked pool (cache cl36) part36 := verifyParts _ _
theorem done36 : Dead ck36.N ck36.t ck36.O := stitch ck36 cl36 part36 nilClosed passed36
def ck37 : Key := ⟨253952,110,[253951, 97927, 9343, 1663, 191, 43, 127, 8191, 131071]⟩
def cl37 : List Key := [ck35,ck36]
set_option maxRecDepth 131072 in
noncomputable def part37 : Market.Rebate.Parts := eval% proposeParts ck37 cl37
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed37 : Market.Rebate.Checked pool (cache cl37) part37 := verifyParts _ _
theorem done37 : Dead ck37.N ck37.t ck37.O := stitch ck37 cl37 part37 (pushClosed done35 (pushClosed done36 nilClosed)) passed37
def ck38 : Key := ⟨97928,80,[97927, 9343, 1663, 191, 43, 31, 127, 8191]⟩
def cl38 : List Key := [ck34,ck37]
set_option maxRecDepth 131072 in
noncomputable def part38 : Market.Rebate.Parts := eval% proposeParts ck38 cl38
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed38 : Market.Rebate.Checked pool (cache cl38) part38 := verifyParts _ _
theorem done38 : Dead ck38.N ck38.t ck38.O := stitch ck38 cl38 part38 (pushClosed done34 (pushClosed done37 nilClosed)) passed38
def ck39 : Key := ⟨63488,88,[63487, 9343, 1663, 191, 43, 127, 8191, 12241]⟩
def cl39 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part39 : Market.Rebate.Parts := eval% proposeParts ck39 cl39
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed39 : Market.Rebate.Checked pool (cache cl39) part39 := verifyParts _ _
theorem done39 : Dead ck39.N ck39.t ck39.O := stitch ck39 cl39 part39 nilClosed passed39
def ck40 : Key := ⟨10664,79,[10663, 8191, 127, 191, 1663, 6121, 9343]⟩
def cl40 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part40 : Market.Rebate.Parts := eval% proposeParts ck40 cl40
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed40 : Market.Rebate.Checked pool (cache cl40) part40 := verifyParts _ _
theorem done40 : Dead ck40.N ck40.t ck40.O := stitch ck40 cl40 part40 nilClosed passed40
def ck41 : Key := ⟨9344,76,[9343, 6121, 1663, 191, 43, 31, 127, 8191]⟩
def cl41 : List Key := [ck33,ck38,ck39,ck40]
set_option maxRecDepth 131072 in
noncomputable def part41 : Market.Rebate.Parts := eval% proposeParts ck41 cl41
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed41 : Market.Rebate.Checked pool (cache cl41) part41 := verifyParts _ _
theorem done41 : Dead ck41.N ck41.t ck41.O := stitch ck41 cl41 part41 (pushClosed done33 (pushClosed done38 (pushClosed done39 (pushClosed done40 nilClosed)))) passed41
def ck42 : Key := ⟨8192,69,[8191, 127, 31, 43, 191, 73, 1663, 6121]⟩
def cl42 : List Key := [ck23,ck29,ck31,ck41]
set_option maxRecDepth 131072 in
noncomputable def part42 : Market.Rebate.Parts := eval% proposeParts ck42 cl42
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed42 : Market.Rebate.Checked pool (cache cl42) part42 := verifyParts _ _
theorem done42 : Dead ck42.N ck42.t ck42.O := stitch ck42 cl42 part42 (pushClosed done23 (pushClosed done29 (pushClosed done31 (pushClosed done41 nilClosed)))) passed42
def ck43 : Key := ⟨12242,71,[12241, 7873, 43, 191, 73, 1663, 8191]⟩
def cl43 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part43 : Market.Rebate.Parts := eval% proposeParts ck43 cl43
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed43 : Market.Rebate.Checked pool (cache cl43) part43 := verifyParts _ _
theorem done43 : Dead ck43.N ck43.t ck43.O := stitch ck43 cl43 part43 nilClosed passed43
def ck44 : Key := ⟨6278,57,[6277, 127, 31, 191, 1663, 6121]⟩
def cl44 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part44 : Market.Rebate.Parts := eval% proposeParts ck44 cl44
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed44 : Market.Rebate.Checked pool (cache cl44) part44 := verifyParts _ _
theorem done44 : Dead ck44.N ck44.t ck44.O := stitch ck44 cl44 part44 nilClosed passed44
def ck45 : Key := ⟨262112,114,[262111, 131071, 5503, 1663, 191, 6121, 74167, 253951]⟩
def cl45 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part45 : Market.Rebate.Parts := eval% proposeParts ck45 cl45
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed45 : Market.Rebate.Checked pool (cache cl45) part45 := verifyParts _ _
theorem done45 : Dead ck45.N ck45.t ck45.O := stitch ck45 cl45 part45 nilClosed passed45
def ck46 : Key := ⟨223088,108,[223087, 63487, 6121, 127, 1663, 5503, 8191, 131071]⟩
def cl46 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part46 : Market.Rebate.Parts := eval% proposeParts ck46 cl46
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed46 : Market.Rebate.Checked pool (cache cl46) part46 := verifyParts _ _
theorem done46 : Dead ck46.N ck46.t ck46.O := stitch ck46 cl46 part46 nilClosed passed46
def ck47 : Key := ⟨149504,115,[149503, 63487, 6121, 127, 191, 1663, 5503, 8191, 131071]⟩
def cl47 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part47 : Market.Rebate.Parts := eval% proposeParts ck47 cl47
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed47 : Market.Rebate.Checked pool (cache cl47) part47 := verifyParts _ _
theorem done47 : Dead ck47.N ck47.t ck47.O := stitch ck47 cl47 part47 nilClosed passed47
def ck48 : Key := ⟨131072,104,[131071, 8191, 5503, 1663, 73, 191, 127, 6121, 63487]⟩
def cl48 : List Key := [ck46,ck47]
set_option maxRecDepth 131072 in
noncomputable def part48 : Market.Rebate.Parts := eval% proposeParts ck48 cl48
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed48 : Market.Rebate.Checked pool (cache cl48) part48 := verifyParts _ _
theorem done48 : Dead ck48.N ck48.t ck48.O := stitch ck48 cl48 part48 (pushClosed done46 (pushClosed done47 nilClosed)) passed48
def ck49 : Key := ⟨8192,76,[8191, 5503, 1663, 73, 191, 31, 127, 6121]⟩
def cl49 : List Key := [ck45,ck48]
set_option maxRecDepth 131072 in
noncomputable def part49 : Market.Rebate.Parts := eval% proposeParts ck49 cl49
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed49 : Market.Rebate.Checked pool (cache cl49) part49 := verifyParts _ _
theorem done49 : Dead ck49.N ck49.t ck49.O := stitch ck49 cl49 part49 (pushClosed done45 (pushClosed done48 nilClosed)) passed49
def ck50 : Key := ⟨7874,64,[7873, 5503, 1663, 73, 191, 6121]⟩
def cl50 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part50 : Market.Rebate.Parts := eval% proposeParts ck50 cl50
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed50 : Market.Rebate.Checked pool (cache cl50) part50 := verifyParts _ _
theorem done50 : Dead ck50.N ck50.t ck50.O := stitch ck50 cl50 part50 nilClosed passed50
def ck51 : Key := ⟨6122,63,[6121, 127, 31, 191, 73, 1663, 5503]⟩
def cl51 : List Key := [ck49,ck50]
set_option maxRecDepth 131072 in
noncomputable def part51 : Market.Rebate.Parts := eval% proposeParts ck51 cl51
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed51 : Market.Rebate.Checked pool (cache cl51) part51 := verifyParts _ _
theorem done51 : Dead ck51.N ck51.t ck51.O := stitch ck51 cl51 part51 (pushClosed done49 (pushClosed done50 nilClosed)) passed51
def ck52 : Key := ⟨5504,62,[5503, 1663, 73, 191, 31, 127, 3061]⟩
def cl52 : List Key := [ck51]
set_option maxRecDepth 131072 in
noncomputable def part52 : Market.Rebate.Parts := eval% proposeParts ck52 cl52
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed52 : Market.Rebate.Checked pool (cache cl52) part52 := verifyParts _ _
theorem done52 : Dead ck52.N ck52.t ck52.O := stitch ck52 cl52 part52 (pushClosed done51 nilClosed) passed52
def ck53 : Key := ⟨126944,87,[126943, 8191, 3061, 127, 43, 191, 1663, 9343]⟩
def cl53 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part53 : Market.Rebate.Parts := eval% proposeParts ck53 cl53
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed53 : Market.Rebate.Checked pool (cache cl53) part53 := verifyParts _ _
theorem done53 : Dead ck53.N ck53.t ck53.O := stitch ck53 cl53 part53 nilClosed passed53
def ck54 : Key := ⟨9344,82,[9343, 3967, 1663, 191, 43, 127, 3061, 8191]⟩
def cl54 : List Key := [ck53]
set_option maxRecDepth 131072 in
noncomputable def part54 : Market.Rebate.Parts := eval% proposeParts ck54 cl54
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed54 : Market.Rebate.Checked pool (cache cl54) part54 := verifyParts _ _
theorem done54 : Dead ck54.N ck54.t ck54.O := stitch ck54 cl54 part54 (pushClosed done53 nilClosed) passed54
def ck55 : Key := ⟨6278,63,[6277, 3061, 127, 191, 1663, 3967]⟩
def cl55 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part55 : Market.Rebate.Parts := eval% proposeParts ck55 cl55
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed55 : Market.Rebate.Checked pool (cache cl55) part55 := verifyParts _ _
theorem done55 : Dead ck55.N ck55.t ck55.O := stitch ck55 cl55 part55 nilClosed passed55
def ck56 : Key := ⟨6122,63,[6121, 127, 43, 191, 73, 1663, 3967]⟩
def cl56 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part56 : Market.Rebate.Parts := eval% proposeParts ck56 cl56
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed56 : Market.Rebate.Checked pool (cache cl56) part56 := verifyParts _ _
theorem done56 : Dead ck56.N ck56.t ck56.O := stitch ck56 cl56 part56 nilClosed passed56
def ck57 : Key := ⟨5504,69,[5503, 3061, 127, 191, 73, 1663, 3967]⟩
def cl57 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part57 : Market.Rebate.Parts := eval% proposeParts ck57 cl57
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed57 : Market.Rebate.Checked pool (cache cl57) part57 := verifyParts _ _
theorem done57 : Dead ck57.N ck57.t ck57.O := stitch ck57 cl57 part57 nilClosed passed57
def ck58 : Key := ⟨3968,62,[3967, 1663, 73, 191, 43, 127, 3061]⟩
def cl58 : List Key := [ck54,ck55,ck56,ck57]
set_option maxRecDepth 131072 in
noncomputable def part58 : Market.Rebate.Parts := eval% proposeParts ck58 cl58
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed58 : Market.Rebate.Checked pool (cache cl58) part58 := verifyParts _ _
theorem done58 : Dead ck58.N ck58.t ck58.O := stitch ck58 cl58 part58 (pushClosed done54 (pushClosed done55 (pushClosed done56 (pushClosed done57 nilClosed)))) passed58
def ck59 : Key := ⟨3062,55,[3061, 127, 31, 43, 191, 73, 1663]⟩
def cl59 : List Key := [ck42,ck43,ck44,ck52,ck58]
set_option maxRecDepth 131072 in
noncomputable def part59 : Market.Rebate.Parts := eval% proposeParts ck59 cl59
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed59 : Market.Rebate.Checked pool (cache cl59) part59 := verifyParts _ _
theorem done59 : Dead ck59.N ck59.t ck59.O := stitch ck59 cl59 part59 (pushClosed done42 (pushClosed done43 (pushClosed done44 (pushClosed done52 (pushClosed done58 nilClosed))))) passed59
def ck60 : Key := ⟨131072,91,[131071, 8191, 1117, 127, 191, 73, 7933, 48991]⟩
def cl60 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part60 : Market.Rebate.Parts := eval% proposeParts ck60 cl60
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed60 : Market.Rebate.Checked pool (cache cl60) part60 := verifyParts _ _
theorem done60 : Dead ck60.N ck60.t ck60.O := stitch ck60 cl60 part60 nilClosed passed60
def ck61 : Key := ⟨48992,74,[48991, 7933, 73, 191, 127, 1117, 8191]⟩
def cl61 : List Key := [ck60]
set_option maxRecDepth 131072 in
noncomputable def part61 : Market.Rebate.Parts := eval% proposeParts ck61 cl61
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed61 : Market.Rebate.Checked pool (cache cl61) part61 := verifyParts _ _
theorem done61 : Dead ck61.N ck61.t ck61.O := stitch ck61 cl61 part61 (pushClosed done60 nilClosed) passed61
def ck62 : Key := ⟨7934,56,[7933, 1531, 73, 191, 127, 1117]⟩
def cl62 : List Key := [ck61]
set_option maxRecDepth 131072 in
noncomputable def part62 : Market.Rebate.Parts := eval% proposeParts ck62 cl62
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed62 : Market.Rebate.Checked pool (cache cl62) part62 := verifyParts _ _
theorem done62 : Dead ck62.N ck62.t ck62.O := stitch ck62 cl62 part62 (pushClosed done61 nilClosed) passed62
def ck63 : Key := ⟨1118,46,[1117, 127, 31, 191, 73, 383]⟩
def cl63 : List Key := [ck62]
set_option maxRecDepth 131072 in
noncomputable def part63 : Market.Rebate.Parts := eval% proposeParts ck63 cl63
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed63 : Market.Rebate.Checked pool (cache cl63) part63 := verifyParts _ _
theorem done63 : Dead ck63.N ck63.t ck63.O := stitch ck63 cl63 part63 (pushClosed done62 nilClosed) passed63
def ck64 : Key := ⟨16382,71,[16381, 1531, 73, 43, 127, 7927, 9931]⟩
def cl64 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part64 : Market.Rebate.Parts := eval% proposeParts ck64 cl64
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed64 : Market.Rebate.Checked pool (cache cl64) part64 := verifyParts _ _
theorem done64 : Dead ck64.N ck64.t ck64.O := stitch ck64 cl64 part64 nilClosed passed64
def ck65 : Key := ⟨9344,75,[9343, 7927, 127, 13, 43, 191, 1531, 8191]⟩
def cl65 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part65 : Market.Rebate.Parts := eval% proposeParts ck65 cl65
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed65 : Market.Rebate.Checked pool (cache cl65) part65 := verifyParts _ _
theorem done65 : Dead ck65.N ck65.t ck65.O := stitch ck65 cl65 part65 nilClosed passed65
def ck66 : Key := ⟨7928,55,[7927, 127, 13, 43, 191, 73, 1531]⟩
def cl66 : List Key := [ck64,ck65]
set_option maxRecDepth 131072 in
noncomputable def part66 : Market.Rebate.Parts := eval% proposeParts ck66 cl66
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed66 : Market.Rebate.Checked pool (cache cl66) part66 := verifyParts _ _
theorem done66 : Dead ck66.N ck66.t ck66.O := stitch ck66 cl66 part66 (pushClosed done64 (pushClosed done65 nilClosed)) passed66
def ck67 : Key := ⟨6278,53,[6277, 991, 127, 13, 191, 1531]⟩
def cl67 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part67 : Market.Rebate.Parts := eval% proposeParts ck67 cl67
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed67 : Market.Rebate.Checked pool (cache cl67) part67 := verifyParts _ _
theorem done67 : Dead ck67.N ck67.t ck67.O := stitch ck67 cl67 part67 nilClosed passed67
def ck68 : Key := ⟨9932,74,[9931, 5503, 991, 127, 73, 1531, 8191]⟩
def cl68 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part68 : Market.Rebate.Parts := eval% proposeParts ck68 cl68
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed68 : Market.Rebate.Checked pool (cache cl68) part68 := verifyParts _ _
theorem done68 : Dead ck68.N ck68.t ck68.O := stitch ck68 cl68 part68 nilClosed passed68
def ck69 : Key := ⟨131072,96,[131071, 8191, 1531, 191, 13, 127, 991, 5503, 9343]⟩
def cl69 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part69 : Market.Rebate.Parts := eval% proposeParts ck69 cl69
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed69 : Market.Rebate.Checked pool (cache cl69) part69 := verifyParts _ _
theorem done69 : Dead ck69.N ck69.t ck69.O := stitch ck69 cl69 part69 nilClosed passed69
def ck70 : Key := ⟨9344,79,[9343, 5503, 991, 127, 13, 191, 1531, 8191]⟩
def cl70 : List Key := [ck69]
set_option maxRecDepth 131072 in
noncomputable def part70 : Market.Rebate.Parts := eval% proposeParts ck70 cl70
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed70 : Market.Rebate.Checked pool (cache cl70) part70 := verifyParts _ _
theorem done70 : Dead ck70.N ck70.t ck70.O := stitch ck70 cl70 part70 (pushClosed done69 nilClosed) passed70
def ck71 : Key := ⟨5504,59,[5503, 991, 127, 13, 191, 73, 1531]⟩
def cl71 : List Key := [ck68,ck70]
set_option maxRecDepth 131072 in
noncomputable def part71 : Market.Rebate.Parts := eval% proposeParts ck71 cl71
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed71 : Market.Rebate.Checked pool (cache cl71) part71 := verifyParts _ _
theorem done71 : Dead ck71.N ck71.t ck71.O := stitch ck71 cl71 part71 (pushClosed done68 (pushClosed done70 nilClosed)) passed71
def ck72 : Key := ⟨3302,53,[3301, 991, 43, 191, 73, 1531]⟩
def cl72 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part72 : Market.Rebate.Parts := eval% proposeParts ck72 cl72
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed72 : Market.Rebate.Checked pool (cache cl72) part72 := verifyParts _ _
theorem done72 : Dead ck72.N ck72.t ck72.O := stitch ck72 cl72 part72 nilClosed passed72
def ck73 : Key := ⟨3062,53,[3061, 991, 127, 13, 43, 191, 73]⟩
def cl73 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part73 : Market.Rebate.Parts := eval% proposeParts ck73 cl73
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed73 : Market.Rebate.Checked pool (cache cl73) part73 := verifyParts _ _
theorem done73 : Dead ck73.N ck73.t ck73.O := stitch ck73 cl73 part73 nilClosed passed73
def ck74 : Key := ⟨1532,52,[1531, 73, 191, 43, 13, 127, 991]⟩
def cl74 : List Key := [ck66,ck67,ck71,ck72,ck73]
set_option maxRecDepth 131072 in
noncomputable def part74 : Market.Rebate.Parts := eval% proposeParts ck74 cl74
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed74 : Market.Rebate.Checked pool (cache cl74) part74 := verifyParts _ _
theorem done74 : Dead ck74.N ck74.t ck74.O := stitch ck74 cl74 part74 (pushClosed done66 (pushClosed done67 (pushClosed done71 (pushClosed done72 (pushClosed done73 nilClosed))))) passed74
def ck75 : Key := ⟨992,50,[991, 127, 13, 43, 191, 73, 383]⟩
def cl75 : List Key := [ck74]
set_option maxRecDepth 131072 in
noncomputable def part75 : Market.Rebate.Parts := eval% proposeParts ck75 cl75
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed75 : Market.Rebate.Checked pool (cache cl75) part75 := verifyParts _ _
theorem done75 : Dead ck75.N ck75.t ck75.O := stitch ck75 cl75 part75 (pushClosed done74 nilClosed) passed75
def ck76 : Key := ⟨384,45,[383, 73, 191, 43, 31, 13, 127]⟩
def cl76 : List Key := [ck1,ck10,ck21,ck22,ck59,ck63,ck75]
set_option maxRecDepth 131072 in
noncomputable def part76 : Market.Rebate.Parts := eval% proposeParts ck76 cl76
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed76 : Market.Rebate.Checked pool (cache cl76) part76 := verifyParts _ _
theorem done76 : Dead ck76.N ck76.t ck76.O := stitch ck76 cl76 part76 (pushClosed done1 (pushClosed done10 (pushClosed done21 (pushClosed done22 (pushClosed done59 (pushClosed done63 (pushClosed done75 nilClosed))))))) passed76
def ck77 : Key := ⟨1048448,108,[1048447, 131071, 8221, 191, 13, 3967, 18541, 524287]⟩
def cl77 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part77 : Market.Rebate.Parts := eval% proposeParts ck77 cl77
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed77 : Market.Rebate.Checked pool (cache cl77) part77 := verifyParts _ _
theorem done77 : Dead ck77.N ck77.t ck77.O := stitch ck77 cl77 part77 nilClosed passed77
def ck78 : Key := ⟨18542,65,[18541, 8191, 3967, 13, 191, 8221]⟩
def cl78 : List Key := [ck77]
set_option maxRecDepth 131072 in
noncomputable def part78 : Market.Rebate.Parts := eval% proposeParts ck78 cl78
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed78 : Market.Rebate.Checked pool (cache cl78) part78 := verifyParts _ _
theorem done78 : Dead ck78.N ck78.t ck78.O := stitch ck78 cl78 part78 (pushClosed done77 nilClosed) passed78
def ck79 : Key := ⟨8222,64,[8221, 73, 191, 13, 127, 3967, 8191]⟩
def cl79 : List Key := [ck78]
set_option maxRecDepth 131072 in
noncomputable def part79 : Market.Rebate.Parts := eval% proposeParts ck79 cl79
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed79 : Market.Rebate.Checked pool (cache cl79) part79 := verifyParts _ _
theorem done79 : Dead ck79.N ck79.t ck79.O := stitch ck79 cl79 part79 (pushClosed done78 nilClosed) passed79
def ck80 : Key := ⟨7934,51,[7933, 127, 13, 191, 73, 4111]⟩
def cl80 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part80 : Market.Rebate.Parts := eval% proposeParts ck80 cl80
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed80 : Market.Rebate.Checked pool (cache cl80) part80 := verifyParts _ _
theorem done80 : Dead ck80.N ck80.t ck80.O := stitch ck80 cl80 part80 nilClosed passed80
def ck81 : Key := ⟨3968,47,[3967, 257, 73, 191, 3301]⟩
def cl81 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part81 : Market.Rebate.Parts := eval% proposeParts ck81 cl81
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed81 : Market.Rebate.Checked pool (cache cl81) part81 := verifyParts _ _
theorem done81 : Dead ck81.N ck81.t ck81.O := stitch ck81 cl81 part81 nilClosed passed81
def ck82 : Key := ⟨3302,40,[3301, 31, 191, 73, 257]⟩
def cl82 : List Key := [ck81]
set_option maxRecDepth 131072 in
noncomputable def part82 : Market.Rebate.Parts := eval% proposeParts ck82 cl82
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed82 : Market.Rebate.Checked pool (cache cl82) part82 := verifyParts _ _
theorem done82 : Dead ck82.N ck82.t ck82.O := stitch ck82 cl82 part82 (pushClosed done81 nilClosed) passed82
def ck83 : Key := ⟨262112,100,[262111, 131071, 73, 191, 127, 1663, 16447, 253951]⟩
def cl83 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part83 : Market.Rebate.Parts := eval% proposeParts ck83 cl83
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed83 : Market.Rebate.Checked pool (cache cl83) part83 := verifyParts _ _
theorem done83 : Dead ck83.N ck83.t ck83.O := stitch ck83 cl83 part83 nilClosed passed83
def ck84 : Key := ⟨149504,93,[149503, 16447, 1663, 127, 31, 191, 8191, 131071]⟩
def cl84 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part84 : Market.Rebate.Parts := eval% proposeParts ck84 cl84
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed84 : Market.Rebate.Checked pool (cache cl84) part84 := verifyParts _ _
theorem done84 : Dead ck84.N ck84.t ck84.O := stitch ck84 cl84 part84 nilClosed passed84
def ck85 : Key := ⟨74168,68,[74167, 8191, 191, 31, 1663, 16447]⟩
def cl85 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part85 : Market.Rebate.Parts := eval% proposeParts ck85 cl85
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed85 : Market.Rebate.Checked pool (cache cl85) part85 := verifyParts _ _
theorem done85 : Dead ck85.N ck85.t ck85.O := stitch ck85 cl85 part85 nilClosed passed85
def ck86 : Key := ⟨63488,76,[63487, 8191, 73, 191, 127, 1663, 16447]⟩
def cl86 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part86 : Market.Rebate.Parts := eval% proposeParts ck86 cl86
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed86 : Market.Rebate.Checked pool (cache cl86) part86 := verifyParts _ _
theorem done86 : Dead ck86.N ck86.t ck86.O := stitch ck86 cl86 part86 nilClosed passed86
def ck87 : Key := ⟨16448,65,[16447, 1663, 127, 31, 191, 73, 8191]⟩
def cl87 : List Key := [ck83,ck84,ck85,ck86]
set_option maxRecDepth 131072 in
noncomputable def part87 : Market.Rebate.Parts := eval% proposeParts ck87 cl87
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed87 : Market.Rebate.Checked pool (cache cl87) part87 := verifyParts _ _
theorem done87 : Dead ck87.N ck87.t ck87.O := stitch ck87 cl87 part87 (pushClosed done83 (pushClosed done84 (pushClosed done85 (pushClosed done86 nilClosed)))) passed87
def ck88 : Key := ⟨149504,88,[149503, 16381, 1663, 127, 31, 191, 257, 131071]⟩
def cl88 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part88 : Market.Rebate.Parts := eval% proposeParts ck88 cl88
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed88 : Market.Rebate.Checked pool (cache cl88) part88 := verifyParts _ _
theorem done88 : Dead ck88.N ck88.t ck88.O := stitch ck88 cl88 part88 nilClosed passed88
def ck89 : Key := ⟨16382,60,[16381, 1663, 127, 31, 191, 73, 257]⟩
def cl89 : List Key := [ck88]
set_option maxRecDepth 131072 in
noncomputable def part89 : Market.Rebate.Parts := eval% proposeParts ck89 cl89
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed89 : Market.Rebate.Checked pool (cache cl89) part89 := verifyParts _ _
theorem done89 : Dead ck89.N ck89.t ck89.O := stitch ck89 cl89 part89 (pushClosed done88 nilClosed) passed89
def ck90 : Key := ⟨1664,46,[1663, 127, 31, 191, 73, 257]⟩
def cl90 : List Key := [ck87,ck89]
set_option maxRecDepth 131072 in
noncomputable def part90 : Market.Rebate.Parts := eval% proposeParts ck90 cl90
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed90 : Market.Rebate.Checked pool (cache cl90) part90 := verifyParts _ _
theorem done90 : Dead ck90.N ck90.t ck90.O := stitch ck90 cl90 part90 (pushClosed done87 (pushClosed done89 nilClosed)) passed90
def ck91 : Key := ⟨44,30,[3, 13, 31, 37, 43, 191]⟩
def cl91 : List Key := [ck76,ck79,ck80,ck82,ck90]
set_option maxRecDepth 131072 in
noncomputable def part91 : Market.Rebate.Parts := eval% proposeParts ck91 cl91
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed91 : Market.Rebate.Checked pool (cache cl91) part91 := verifyParts _ _
theorem done91 : Dead ck91.N ck91.t ck91.O := stitch ck91 cl91 part91 (pushClosed done76 (pushClosed done79 (pushClosed done80 (pushClosed done82 (pushClosed done90 nilClosed))))) passed91
def ck92 : Key := ⟨7928,63,[7927, 4111, 1663, 127, 73, 6121]⟩
def cl92 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part92 : Market.Rebate.Parts := eval% proposeParts ck92 cl92
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed92 : Market.Rebate.Checked pool (cache cl92) part92 := verifyParts _ _
theorem done92 : Dead ck92.N ck92.t ck92.O := stitch ck92 cl92 part92 nilClosed passed92
def ck93 : Key := ⟨1048448,108,[1048447, 131071, 8221, 191, 13, 3967, 18541, 524287]⟩
theorem done93 : Dead ck93.N ck93.t ck93.O := done77
def ck94 : Key := ⟨18542,65,[18541, 8191, 3967, 13, 191, 8221]⟩
theorem done94 : Dead ck94.N ck94.t ck94.O := done78
def ck95 : Key := ⟨8222,64,[8221, 191, 73, 13, 127, 3967, 8191]⟩
def cl95 : List Key := [ck94]
set_option maxRecDepth 131072 in
noncomputable def part95 : Market.Rebate.Parts := eval% proposeParts ck95 cl95
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed95 : Market.Rebate.Checked pool (cache cl95) part95 := verifyParts _ _
theorem done95 : Dead ck95.N ck95.t ck95.O := stitch ck95 cl95 part95 (pushClosed done94 nilClosed) passed95
def ck96 : Key := ⟨7934,51,[7933, 127, 13, 73, 191, 4111]⟩
def cl96 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part96 : Market.Rebate.Parts := eval% proposeParts ck96 cl96
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed96 : Market.Rebate.Checked pool (cache cl96) part96 := verifyParts _ _
theorem done96 : Dead ck96.N ck96.t ck96.O := stitch ck96 cl96 part96 nilClosed passed96
def ck97 : Key := ⟨3968,47,[3967, 191, 73, 257, 3301]⟩
def cl97 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part97 : Market.Rebate.Parts := eval% proposeParts ck97 cl97
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed97 : Market.Rebate.Checked pool (cache cl97) part97 := verifyParts _ _
theorem done97 : Dead ck97.N ck97.t ck97.O := stitch ck97 cl97 part97 nilClosed passed97
def ck98 : Key := ⟨3302,40,[3301, 31, 257, 73, 191]⟩
def cl98 : List Key := [ck97]
set_option maxRecDepth 131072 in
noncomputable def part98 : Market.Rebate.Parts := eval% proposeParts ck98 cl98
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed98 : Market.Rebate.Checked pool (cache cl98) part98 := verifyParts _ _
theorem done98 : Dead ck98.N ck98.t ck98.O := stitch ck98 cl98 part98 (pushClosed done97 nilClosed) passed98
def ck99 : Key := ⟨262112,100,[262111, 131071, 191, 73, 127, 1663, 16447, 253951]⟩
def cl99 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part99 : Market.Rebate.Parts := eval% proposeParts ck99 cl99
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed99 : Market.Rebate.Checked pool (cache cl99) part99 := verifyParts _ _
theorem done99 : Dead ck99.N ck99.t ck99.O := stitch ck99 cl99 part99 nilClosed passed99
def ck100 : Key := ⟨149504,93,[149503, 16447, 1663, 127, 31, 191, 8191, 131071]⟩
theorem done100 : Dead ck100.N ck100.t ck100.O := done84
def ck101 : Key := ⟨74168,68,[74167, 8191, 191, 31, 1663, 16447]⟩
theorem done101 : Dead ck101.N ck101.t ck101.O := done85
def ck102 : Key := ⟨63488,76,[63487, 8191, 191, 73, 127, 1663, 16447]⟩
def cl102 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part102 : Market.Rebate.Parts := eval% proposeParts ck102 cl102
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed102 : Market.Rebate.Checked pool (cache cl102) part102 := verifyParts _ _
theorem done102 : Dead ck102.N ck102.t ck102.O := stitch ck102 cl102 part102 nilClosed passed102
def ck103 : Key := ⟨16448,65,[16447, 1663, 127, 31, 73, 191, 8191]⟩
def cl103 : List Key := [ck99,ck100,ck101,ck102]
set_option maxRecDepth 131072 in
noncomputable def part103 : Market.Rebate.Parts := eval% proposeParts ck103 cl103
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed103 : Market.Rebate.Checked pool (cache cl103) part103 := verifyParts _ _
theorem done103 : Dead ck103.N ck103.t ck103.O := stitch ck103 cl103 part103 (pushClosed done99 (pushClosed done100 (pushClosed done101 (pushClosed done102 nilClosed)))) passed103
def ck104 : Key := ⟨149504,88,[149503, 16381, 1663, 127, 31, 257, 191, 131071]⟩
def cl104 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part104 : Market.Rebate.Parts := eval% proposeParts ck104 cl104
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed104 : Market.Rebate.Checked pool (cache cl104) part104 := verifyParts _ _
theorem done104 : Dead ck104.N ck104.t ck104.O := stitch ck104 cl104 part104 nilClosed passed104
def ck105 : Key := ⟨16382,60,[16381, 1663, 127, 31, 257, 73, 191]⟩
def cl105 : List Key := [ck104]
set_option maxRecDepth 131072 in
noncomputable def part105 : Market.Rebate.Parts := eval% proposeParts ck105 cl105
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed105 : Market.Rebate.Checked pool (cache cl105) part105 := verifyParts _ _
theorem done105 : Dead ck105.N ck105.t ck105.O := stitch ck105 cl105 part105 (pushClosed done104 nilClosed) passed105
def ck106 : Key := ⟨1664,46,[1663, 127, 31, 257, 73, 191]⟩
def cl106 : List Key := [ck103,ck105]
set_option maxRecDepth 131072 in
noncomputable def part106 : Market.Rebate.Parts := eval% proposeParts ck106 cl106
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed106 : Market.Rebate.Checked pool (cache cl106) part106 := verifyParts _ _
theorem done106 : Dead ck106.N ck106.t ck106.O := stitch ck106 cl106 part106 (pushClosed done103 (pushClosed done105 nilClosed)) passed106
def ck107 : Key := ⟨192,39,[191, 73, 257, 31, 13, 127]⟩
def cl107 : List Key := [ck95,ck96,ck98,ck106]
set_option maxRecDepth 131072 in
noncomputable def part107 : Market.Rebate.Parts := eval% proposeParts ck107 cl107
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed107 : Market.Rebate.Checked pool (cache cl107) part107 := verifyParts _ _
theorem done107 : Dead ck107.N ck107.t ck107.O := stitch ck107 cl107 part107 (pushClosed done95 (pushClosed done96 (pushClosed done98 (pushClosed done106 nilClosed)))) passed107
def ck108 : Key := ⟨44,25,[3, 13, 31, 37, 257]⟩
def cl108 : List Key := [ck92,ck107]
set_option maxRecDepth 131072 in
noncomputable def part108 : Market.Rebate.Parts := eval% proposeParts ck108 cl108
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed108 : Market.Rebate.Checked pool (cache cl108) part108 := verifyParts _ _
theorem done108 : Dead ck108.N ck108.t ck108.O := stitch ck108 cl108 part108 (pushClosed done92 (pushClosed done107 nilClosed)) passed108
def ck109 : Key := ⟨7928,63,[7927, 4111, 1663, 127, 73, 6121]⟩
theorem done109 : Dead ck109.N ck109.t ck109.O := done92
def ck110 : Key := ⟨9932,73,[9931, 7933, 6121, 127, 6277, 8191]⟩
theorem done110 : Dead ck110.N ck110.t ck110.O := done1
def ck111 : Key := ⟨63464,84,[63463, 12241, 8191, 127, 73, 5503, 19861]⟩
theorem done111 : Dead ck111.N ck111.t ck111.O := done2
def ck112 : Key := ⟨19862,81,[19861, 7933, 5503, 73, 127, 8191, 12241]⟩
theorem done112 : Dead ck112.N ck112.t ck112.O := done3
def ck113 : Key := ⟨391712,103,[391711, 16381, 9931, 7933, 5503, 73, 127, 131071]⟩
theorem done113 : Dead ck113.N ck113.t ck113.O := done4
def ck114 : Key := ⟨97928,84,[97927, 127, 73, 5503, 7933, 9931, 16381]⟩
theorem done114 : Dead ck114.N ck114.t ck114.O := done5
def ck115 : Key := ⟨16382,81,[16381, 9931, 7933, 5503, 73, 127, 12241]⟩
theorem done115 : Dead ck115.N ck115.t ck115.O := done6
def ck116 : Key := ⟨9344,84,[9343, 7933, 5503, 191, 13, 127, 6121, 8191]⟩
theorem done116 : Dead ck116.N ck116.t ck116.O := done7
def ck117 : Key := ⟨60728,84,[60727, 8191, 5503, 191, 127, 7933, 12241]⟩
theorem done117 : Dead ck117.N ck117.t ck117.O := done8
def ck118 : Key := ⟨7592,66,[7591, 5503, 191, 127, 3967, 6121]⟩
theorem done118 : Dead ck118.N ck118.t ck118.O := done9
def ck119 : Key := ⟨5504,62,[5503, 3061, 191, 73, 13, 127, 3967]⟩
def cl119 : List Key := [ck112,ck115,ck116,ck118]
set_option maxRecDepth 131072 in
noncomputable def part119 : Market.Rebate.Parts := eval% proposeParts ck119 cl119
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed119 : Market.Rebate.Checked pool (cache cl119) part119 := verifyParts _ _
theorem done119 : Dead ck119.N ck119.t ck119.O := stitch ck119 cl119 part119 (pushClosed done112 (pushClosed done115 (pushClosed done116 (pushClosed done118 nilClosed)))) passed119
def ck120 : Key := ⟨97928,85,[97927, 9343, 43, 191, 3967, 8191, 52813]⟩
theorem done120 : Dead ck120.N ck120.t ck120.O := done11
def ck121 : Key := ⟨24482,79,[24481, 9343, 3301, 43, 191, 3967, 8191]⟩
theorem done121 : Dead ck121.N ck121.t ck121.O := done12
def ck122 : Key := ⟨16382,79,[16381, 9343, 3301, 43, 191, 3967, 12241]⟩
theorem done122 : Dead ck122.N ck122.t ck122.O := done13
def ck123 : Key := ⟨12242,78,[12241, 8191, 3967, 191, 43, 3301, 9343]⟩
theorem done123 : Dead ck123.N ck123.t ck123.O := done14
def ck124 : Key := ⟨262112,97,[262111, 26407, 43, 73, 191, 7933, 12241, 131071]⟩
def cl124 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part124 : Market.Rebate.Parts := eval% proposeParts ck124 cl124
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed124 : Market.Rebate.Checked pool (cache cl124) part124 := verifyParts _ _
theorem done124 : Dead ck124.N ck124.t ck124.O := stitch ck124 cl124 part124 nilClosed passed124
def ck125 : Key := ⟨223088,96,[223087, 26407, 8191, 43, 7933, 12241, 131071]⟩
theorem done125 : Dead ck125.N ck125.t ck125.O := done16
def ck126 : Key := ⟨131072,92,[131071, 12241, 7933, 191, 73, 43, 8191, 26407]⟩
def cl126 : List Key := [ck124,ck125]
set_option maxRecDepth 131072 in
noncomputable def part126 : Market.Rebate.Parts := eval% proposeParts ck126 cl126
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed126 : Market.Rebate.Checked pool (cache cl126) part126 := verifyParts _ _
theorem done126 : Dead ck126.N ck126.t ck126.O := stitch ck126 cl126 part126 (pushClosed done124 (pushClosed done125 nilClosed)) passed126
def ck127 : Key := ⟨12242,72,[12241, 7933, 191, 73, 43, 3301, 8191]⟩
def cl127 : List Key := [ck126]
set_option maxRecDepth 131072 in
noncomputable def part127 : Market.Rebate.Parts := eval% proposeParts ck127 cl127
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed127 : Market.Rebate.Checked pool (cache cl127) part127 := verifyParts _ _
theorem done127 : Dead ck127.N ck127.t ck127.O := stitch ck127 cl127 part127 (pushClosed done126 nilClosed) passed127
def ck128 : Key := ⟨6278,58,[6277, 3967, 191, 3301, 6121]⟩
theorem done128 : Dead ck128.N ck128.t ck128.O := done19
def ck129 : Key := ⟨5504,63,[5503, 3301, 73, 191, 3061, 3967]⟩
def cl129 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part129 : Market.Rebate.Parts := eval% proposeParts ck129 cl129
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed129 : Market.Rebate.Checked pool (cache cl129) part129 := verifyParts _ _
theorem done129 : Dead ck129.N ck129.t ck129.O := stitch ck129 cl129 part129 nilClosed passed129
def ck130 : Key := ⟨3302,49,[3301, 31, 43, 73, 191, 3061]⟩
def cl130 : List Key := [ck123,ck127,ck128,ck129]
set_option maxRecDepth 131072 in
noncomputable def part130 : Market.Rebate.Parts := eval% proposeParts ck130 cl130
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed130 : Market.Rebate.Checked pool (cache cl130) part130 := verifyParts _ _
theorem done130 : Dead ck130.N ck130.t ck130.O := stitch ck130 cl130 part130 (pushClosed done123 (pushClosed done127 (pushClosed done128 (pushClosed done129 nilClosed)))) passed130
def ck131 : Key := ⟨9344,89,[9343, 7933, 1531, 127, 191, 1663, 5503, 8191]⟩
theorem done131 : Dead ck131.N ck131.t ck131.O := done22
def ck132 : Key := ⟨131072,92,[131071, 12241, 1663, 191, 31, 127, 16381, 50221]⟩
theorem done132 : Dead ck132.N ck132.t ck132.O := done23
def ck133 : Key := ⟨3405824,138,[3405823, 524287, 253951, 18541, 191, 43, 16381, 131071, 783421]⟩
theorem done133 : Dead ck133.N ck133.t ck133.O := done24
def ck134 : Key := ⟨2373248,134,[2373247, 524287, 253951, 1663, 191, 43, 16381, 131071, 783421]⟩
theorem done134 : Dead ck134.N ck134.t ck134.O := done25
def ck135 : Key := ⟨2288288,132,[2288287, 524287, 253951, 18541, 191, 16381, 131071, 783421]⟩
theorem done135 : Dead ck135.N ck135.t ck135.O := done26
def ck136 : Key := ⟨783422,127,[783421, 131071, 16381, 43, 191, 1663, 18541, 253951, 524287]⟩
theorem done136 : Dead ck136.N ck136.t ck136.O := done27
def ck137 : Key := ⟨391712,107,[391711, 131071, 16381, 43, 191, 1663, 18541, 253951]⟩
theorem done137 : Dead ck137.N ck137.t ck137.O := done28
def ck138 : Key := ⟨18542,72,[18541, 12241, 1663, 191, 43, 31, 16381]⟩
theorem done138 : Dead ck138.N ck138.t ck138.O := done29
def ck139 : Key := ⟨74168,76,[74167, 10663, 1663, 191, 8191, 12241]⟩
theorem done139 : Dead ck139.N ck139.t ck139.O := done30
def ck140 : Key := ⟨10664,72,[10663, 6121, 1663, 191, 73, 127, 8191]⟩
def cl140 : List Key := [ck139]
set_option maxRecDepth 131072 in
noncomputable def part140 : Market.Rebate.Parts := eval% proposeParts ck140 cl140
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed140 : Market.Rebate.Checked pool (cache cl140) part140 := verifyParts _ _
theorem done140 : Dead ck140.N ck140.t ck140.O := stitch ck140 cl140 part140 (pushClosed done139 nilClosed) passed140
def ck141 : Key := ⟨507902,122,[507901, 388111, 43, 1663, 9343, 131071, 262111, 391711]⟩
theorem done141 : Dead ck141.N ck141.t ck141.O := done32
def ck142 : Key := ⟨391712,121,[391711, 262111, 131071, 9343, 1663, 43, 253951, 388111]⟩
theorem done142 : Dead ck142.N ck142.t ck142.O := done33
def ck143 : Key := ⟨262112,102,[262111, 97927, 9343, 1663, 191, 43, 31, 127, 131071]⟩
theorem done143 : Dead ck143.N ck143.t ck143.O := done34
def ck144 : Key := ⟨1048448,136,[1048447, 253951, 97927, 9343, 1663, 191, 43, 127, 131071, 524287]⟩
theorem done144 : Dead ck144.N ck144.t ck144.O := done35
def ck145 : Key := ⟨262112,115,[262111, 131071, 127, 43, 191, 1663, 9343, 97927, 253951]⟩
theorem done145 : Dead ck145.N ck145.t ck145.O := done36
def ck146 : Key := ⟨253952,110,[253951, 97927, 9343, 1663, 191, 43, 127, 8191, 131071]⟩
theorem done146 : Dead ck146.N ck146.t ck146.O := done37
def ck147 : Key := ⟨97928,80,[97927, 9343, 1663, 191, 43, 31, 127, 8191]⟩
theorem done147 : Dead ck147.N ck147.t ck147.O := done38
def ck148 : Key := ⟨63488,88,[63487, 9343, 1663, 191, 43, 127, 8191, 12241]⟩
theorem done148 : Dead ck148.N ck148.t ck148.O := done39
def ck149 : Key := ⟨10664,79,[10663, 8191, 127, 191, 1663, 6121, 9343]⟩
theorem done149 : Dead ck149.N ck149.t ck149.O := done40
def ck150 : Key := ⟨9344,76,[9343, 6121, 1663, 191, 43, 31, 127, 8191]⟩
theorem done150 : Dead ck150.N ck150.t ck150.O := done41
def ck151 : Key := ⟨8192,69,[8191, 127, 31, 43, 73, 191, 1663, 6121]⟩
def cl151 : List Key := [ck132,ck138,ck140,ck150]
set_option maxRecDepth 131072 in
noncomputable def part151 : Market.Rebate.Parts := eval% proposeParts ck151 cl151
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed151 : Market.Rebate.Checked pool (cache cl151) part151 := verifyParts _ _
theorem done151 : Dead ck151.N ck151.t ck151.O := stitch ck151 cl151 part151 (pushClosed done132 (pushClosed done138 (pushClosed done140 (pushClosed done150 nilClosed)))) passed151
def ck152 : Key := ⟨12242,71,[12241, 7873, 43, 73, 191, 1663, 8191]⟩
def cl152 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part152 : Market.Rebate.Parts := eval% proposeParts ck152 cl152
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed152 : Market.Rebate.Checked pool (cache cl152) part152 := verifyParts _ _
theorem done152 : Dead ck152.N ck152.t ck152.O := stitch ck152 cl152 part152 nilClosed passed152
def ck153 : Key := ⟨6278,57,[6277, 127, 31, 191, 1663, 6121]⟩
theorem done153 : Dead ck153.N ck153.t ck153.O := done44
def ck154 : Key := ⟨262112,114,[262111, 131071, 5503, 1663, 191, 6121, 74167, 253951]⟩
theorem done154 : Dead ck154.N ck154.t ck154.O := done45
def ck155 : Key := ⟨223088,108,[223087, 63487, 6121, 127, 1663, 5503, 8191, 131071]⟩
theorem done155 : Dead ck155.N ck155.t ck155.O := done46
def ck156 : Key := ⟨149504,115,[149503, 63487, 6121, 127, 191, 1663, 5503, 8191, 131071]⟩
theorem done156 : Dead ck156.N ck156.t ck156.O := done47
def ck157 : Key := ⟨131072,104,[131071, 8191, 5503, 1663, 191, 73, 127, 6121, 63487]⟩
def cl157 : List Key := [ck155,ck156]
set_option maxRecDepth 131072 in
noncomputable def part157 : Market.Rebate.Parts := eval% proposeParts ck157 cl157
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed157 : Market.Rebate.Checked pool (cache cl157) part157 := verifyParts _ _
theorem done157 : Dead ck157.N ck157.t ck157.O := stitch ck157 cl157 part157 (pushClosed done155 (pushClosed done156 nilClosed)) passed157
def ck158 : Key := ⟨8192,76,[8191, 5503, 1663, 191, 73, 31, 127, 6121]⟩
def cl158 : List Key := [ck154,ck157]
set_option maxRecDepth 131072 in
noncomputable def part158 : Market.Rebate.Parts := eval% proposeParts ck158 cl158
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed158 : Market.Rebate.Checked pool (cache cl158) part158 := verifyParts _ _
theorem done158 : Dead ck158.N ck158.t ck158.O := stitch ck158 cl158 part158 (pushClosed done154 (pushClosed done157 nilClosed)) passed158
def ck159 : Key := ⟨7874,64,[7873, 5503, 1663, 191, 73, 6121]⟩
def cl159 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part159 : Market.Rebate.Parts := eval% proposeParts ck159 cl159
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed159 : Market.Rebate.Checked pool (cache cl159) part159 := verifyParts _ _
theorem done159 : Dead ck159.N ck159.t ck159.O := stitch ck159 cl159 part159 nilClosed passed159
def ck160 : Key := ⟨6122,63,[6121, 127, 31, 73, 191, 1663, 5503]⟩
def cl160 : List Key := [ck158,ck159]
set_option maxRecDepth 131072 in
noncomputable def part160 : Market.Rebate.Parts := eval% proposeParts ck160 cl160
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed160 : Market.Rebate.Checked pool (cache cl160) part160 := verifyParts _ _
theorem done160 : Dead ck160.N ck160.t ck160.O := stitch ck160 cl160 part160 (pushClosed done158 (pushClosed done159 nilClosed)) passed160
def ck161 : Key := ⟨5504,62,[5503, 1663, 191, 73, 31, 127, 3061]⟩
def cl161 : List Key := [ck160]
set_option maxRecDepth 131072 in
noncomputable def part161 : Market.Rebate.Parts := eval% proposeParts ck161 cl161
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed161 : Market.Rebate.Checked pool (cache cl161) part161 := verifyParts _ _
theorem done161 : Dead ck161.N ck161.t ck161.O := stitch ck161 cl161 part161 (pushClosed done160 nilClosed) passed161
def ck162 : Key := ⟨126944,87,[126943, 8191, 3061, 127, 43, 191, 1663, 9343]⟩
theorem done162 : Dead ck162.N ck162.t ck162.O := done53
def ck163 : Key := ⟨9344,82,[9343, 3967, 1663, 191, 43, 127, 3061, 8191]⟩
theorem done163 : Dead ck163.N ck163.t ck163.O := done54
def ck164 : Key := ⟨6278,63,[6277, 3061, 127, 191, 1663, 3967]⟩
theorem done164 : Dead ck164.N ck164.t ck164.O := done55
def ck165 : Key := ⟨6122,63,[6121, 127, 43, 73, 191, 1663, 3967]⟩
def cl165 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part165 : Market.Rebate.Parts := eval% proposeParts ck165 cl165
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed165 : Market.Rebate.Checked pool (cache cl165) part165 := verifyParts _ _
theorem done165 : Dead ck165.N ck165.t ck165.O := stitch ck165 cl165 part165 nilClosed passed165
def ck166 : Key := ⟨5504,69,[5503, 3061, 127, 73, 191, 1663, 3967]⟩
def cl166 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part166 : Market.Rebate.Parts := eval% proposeParts ck166 cl166
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed166 : Market.Rebate.Checked pool (cache cl166) part166 := verifyParts _ _
theorem done166 : Dead ck166.N ck166.t ck166.O := stitch ck166 cl166 part166 nilClosed passed166
def ck167 : Key := ⟨3968,62,[3967, 1663, 191, 73, 43, 127, 3061]⟩
def cl167 : List Key := [ck163,ck164,ck165,ck166]
set_option maxRecDepth 131072 in
noncomputable def part167 : Market.Rebate.Parts := eval% proposeParts ck167 cl167
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed167 : Market.Rebate.Checked pool (cache cl167) part167 := verifyParts _ _
theorem done167 : Dead ck167.N ck167.t ck167.O := stitch ck167 cl167 part167 (pushClosed done163 (pushClosed done164 (pushClosed done165 (pushClosed done166 nilClosed)))) passed167
def ck168 : Key := ⟨3062,55,[3061, 127, 31, 43, 73, 191, 1663]⟩
def cl168 : List Key := [ck151,ck152,ck153,ck161,ck167]
set_option maxRecDepth 131072 in
noncomputable def part168 : Market.Rebate.Parts := eval% proposeParts ck168 cl168
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed168 : Market.Rebate.Checked pool (cache cl168) part168 := verifyParts _ _
theorem done168 : Dead ck168.N ck168.t ck168.O := stitch ck168 cl168 part168 (pushClosed done151 (pushClosed done152 (pushClosed done153 (pushClosed done161 (pushClosed done167 nilClosed))))) passed168
def ck169 : Key := ⟨131072,91,[131071, 8191, 1117, 127, 73, 191, 7933, 48991]⟩
def cl169 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part169 : Market.Rebate.Parts := eval% proposeParts ck169 cl169
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed169 : Market.Rebate.Checked pool (cache cl169) part169 := verifyParts _ _
theorem done169 : Dead ck169.N ck169.t ck169.O := stitch ck169 cl169 part169 nilClosed passed169
def ck170 : Key := ⟨48992,74,[48991, 7933, 191, 73, 127, 1117, 8191]⟩
def cl170 : List Key := [ck169]
set_option maxRecDepth 131072 in
noncomputable def part170 : Market.Rebate.Parts := eval% proposeParts ck170 cl170
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed170 : Market.Rebate.Checked pool (cache cl170) part170 := verifyParts _ _
theorem done170 : Dead ck170.N ck170.t ck170.O := stitch ck170 cl170 part170 (pushClosed done169 nilClosed) passed170
def ck171 : Key := ⟨7934,56,[7933, 1531, 191, 73, 127, 1117]⟩
def cl171 : List Key := [ck170]
set_option maxRecDepth 131072 in
noncomputable def part171 : Market.Rebate.Parts := eval% proposeParts ck171 cl171
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed171 : Market.Rebate.Checked pool (cache cl171) part171 := verifyParts _ _
theorem done171 : Dead ck171.N ck171.t ck171.O := stitch ck171 cl171 part171 (pushClosed done170 nilClosed) passed171
def ck172 : Key := ⟨1118,46,[1117, 127, 31, 383, 73, 191]⟩
def cl172 : List Key := [ck171]
set_option maxRecDepth 131072 in
noncomputable def part172 : Market.Rebate.Parts := eval% proposeParts ck172 cl172
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed172 : Market.Rebate.Checked pool (cache cl172) part172 := verifyParts _ _
theorem done172 : Dead ck172.N ck172.t ck172.O := stitch ck172 cl172 part172 (pushClosed done171 nilClosed) passed172
def ck173 : Key := ⟨16382,71,[16381, 1531, 73, 43, 127, 7927, 9931]⟩
theorem done173 : Dead ck173.N ck173.t ck173.O := done64
def ck174 : Key := ⟨9344,75,[9343, 7927, 127, 13, 43, 191, 1531, 8191]⟩
theorem done174 : Dead ck174.N ck174.t ck174.O := done65
def ck175 : Key := ⟨7928,55,[7927, 127, 13, 43, 73, 191, 1531]⟩
def cl175 : List Key := [ck173,ck174]
set_option maxRecDepth 131072 in
noncomputable def part175 : Market.Rebate.Parts := eval% proposeParts ck175 cl175
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed175 : Market.Rebate.Checked pool (cache cl175) part175 := verifyParts _ _
theorem done175 : Dead ck175.N ck175.t ck175.O := stitch ck175 cl175 part175 (pushClosed done173 (pushClosed done174 nilClosed)) passed175
def ck176 : Key := ⟨6278,53,[6277, 991, 127, 13, 191, 1531]⟩
theorem done176 : Dead ck176.N ck176.t ck176.O := done67
def ck177 : Key := ⟨9932,74,[9931, 5503, 991, 127, 73, 1531, 8191]⟩
theorem done177 : Dead ck177.N ck177.t ck177.O := done68
def ck178 : Key := ⟨131072,96,[131071, 8191, 1531, 191, 13, 127, 991, 5503, 9343]⟩
theorem done178 : Dead ck178.N ck178.t ck178.O := done69
def ck179 : Key := ⟨9344,79,[9343, 5503, 991, 127, 13, 191, 1531, 8191]⟩
theorem done179 : Dead ck179.N ck179.t ck179.O := done70
def ck180 : Key := ⟨5504,59,[5503, 991, 127, 13, 73, 191, 1531]⟩
def cl180 : List Key := [ck177,ck179]
set_option maxRecDepth 131072 in
noncomputable def part180 : Market.Rebate.Parts := eval% proposeParts ck180 cl180
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed180 : Market.Rebate.Checked pool (cache cl180) part180 := verifyParts _ _
theorem done180 : Dead ck180.N ck180.t ck180.O := stitch ck180 cl180 part180 (pushClosed done177 (pushClosed done179 nilClosed)) passed180
def ck181 : Key := ⟨3302,53,[3301, 991, 43, 73, 191, 1531]⟩
def cl181 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part181 : Market.Rebate.Parts := eval% proposeParts ck181 cl181
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed181 : Market.Rebate.Checked pool (cache cl181) part181 := verifyParts _ _
theorem done181 : Dead ck181.N ck181.t ck181.O := stitch ck181 cl181 part181 nilClosed passed181
def ck182 : Key := ⟨3062,53,[3061, 991, 127, 13, 43, 73, 191]⟩
def cl182 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part182 : Market.Rebate.Parts := eval% proposeParts ck182 cl182
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed182 : Market.Rebate.Checked pool (cache cl182) part182 := verifyParts _ _
theorem done182 : Dead ck182.N ck182.t ck182.O := stitch ck182 cl182 part182 nilClosed passed182
def ck183 : Key := ⟨1532,52,[1531, 191, 73, 43, 13, 127, 991]⟩
def cl183 : List Key := [ck175,ck176,ck180,ck181,ck182]
set_option maxRecDepth 131072 in
noncomputable def part183 : Market.Rebate.Parts := eval% proposeParts ck183 cl183
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed183 : Market.Rebate.Checked pool (cache cl183) part183 := verifyParts _ _
theorem done183 : Dead ck183.N ck183.t ck183.O := stitch ck183 cl183 part183 (pushClosed done175 (pushClosed done176 (pushClosed done180 (pushClosed done181 (pushClosed done182 nilClosed))))) passed183
def ck184 : Key := ⟨992,50,[991, 127, 13, 43, 383, 73, 191]⟩
def cl184 : List Key := [ck183]
set_option maxRecDepth 131072 in
noncomputable def part184 : Market.Rebate.Parts := eval% proposeParts ck184 cl184
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed184 : Market.Rebate.Checked pool (cache cl184) part184 := verifyParts _ _
theorem done184 : Dead ck184.N ck184.t ck184.O := stitch ck184 cl184 part184 (pushClosed done183 nilClosed) passed184
def ck185 : Key := ⟨192,45,[191, 73, 383, 43, 31, 13, 127]⟩
def cl185 : List Key := [ck110,ck119,ck130,ck131,ck168,ck172,ck184]
set_option maxRecDepth 131072 in
noncomputable def part185 : Market.Rebate.Parts := eval% proposeParts ck185 cl185
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed185 : Market.Rebate.Checked pool (cache cl185) part185 := verifyParts _ _
theorem done185 : Dead ck185.N ck185.t ck185.O := stitch ck185 cl185 part185 (pushClosed done110 (pushClosed done119 (pushClosed done130 (pushClosed done131 (pushClosed done168 (pushClosed done172 (pushClosed done184 nilClosed))))))) passed185
def ck186 : Key := ⟨44,31,[3, 13, 31, 37, 43, 383]⟩
def cl186 : List Key := [ck109,ck185]
set_option maxRecDepth 131072 in
noncomputable def part186 : Market.Rebate.Parts := eval% proposeParts ck186 cl186
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed186 : Market.Rebate.Checked pool (cache cl186) part186 := verifyParts _ _
theorem done186 : Dead ck186.N ck186.t ck186.O := stitch ck186 cl186 part186 (pushClosed done109 (pushClosed done185 nilClosed)) passed186
theorem complete71 : Dead 44 27 [13, 31, 37, 43, 71] := done0
theorem complete191 : Dead 44 30 [3, 13, 31, 37, 43, 191] := done91
theorem complete257 : Dead 44 25 [3, 13, 31, 37, 257] := done108
theorem complete383 : Dead 44 31 [3, 13, 31, 37, 43, 383] := done186
end BudgetWalk.Literal

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2_H1_R1_H4_R1
open Finset
private theorem removeOne {R : Finset ℕ} {K D p k d : ℕ} (nz : 0<K)
    (hp : p∈R) (div : d∣K) (eq : p+1=2^k*d)
    (ledger : ∃a : ℕ,(∏q∈R,(q+1))∣2^a*K*(∏q∈R,q))
    (below : D*(∏q∈R,(q+1)) < 3*K*(∏q∈R,q))
    (near : 2^256*(3*K)*(∏q∈R,q) ≤ (2^256+1)*D*(∏q∈R,(q+1))) :
    let Q:=R.erase p
    let u:=p*(K/d)
    let v:=D*2^k
    (∃a : ℕ,(∏q∈Q,(q+1))∣2^a*u*(∏q∈Q,q)) ∧
      v*(∏q∈Q,(q+1))<3*u*(∏q∈Q,q) ∧ 2^256*(3*u)*(∏q∈Q,q)≤(2^256+1)*v*(∏q∈Q,(q+1)) := by
  dsimp only
  have dp : 0<d := Nat.pos_of_dvd_of_pos div nz
  have mul := Nat.div_mul_cancel div
  have hsucc := mul_prod_erase R (fun q : ℕ=>q+1) hp
  have hprod := mul_prod_erase R (fun q : ℕ=>q) hp
  generalize hu : K/d=u at *
  refine ⟨?_,?_,?_⟩
  · obtain ⟨a,w,hw⟩ := ledger
    refine ⟨a,2^k*w,?_⟩
    apply Nat.eq_of_mul_eq_mul_left dp
    calc
      _ = 2^a*K*(∏q∈R,q) := by rw [←hprod,←mul]; ring
      _ = _ := hw.trans (by rw [←hsucc,eq]; ring)
  · apply (Nat.mul_lt_mul_left dp).mp
    calc
      _ = D*(∏q∈R,(q+1)) := by rw [←hsucc,eq]; ring
      _ < _ := below
      _ = _ := by rw [←hprod,←mul]; ring
  · apply (mul_le_mul_iff_right₀ dp).mp
    calc
      _ = 2^256*(3*K)*(∏q∈R,q) := by rw [←hprod,←mul]; ring
      _ ≤ _ := near
      _ = _ := by rw [←hsucc,eq]; ring

def Residual (p K t : ℕ) : Prop :=
  ∀ Q : Finset ℕ, (∀q∈Q,q.Prime ∧ 43<q ∧ q≠47 ∧ q≠61 ∧ q≠103 ∧ q≠137 ∧ q≠547 ∧ q≠p) →
    (∃a:ℕ,(∏q∈Q,(q+1))∣2^a*K*(∏q∈Q,q)) →
    2^t*(∏q∈Q,(q+1)) < 3*K*(∏q∈Q,q) →
    2^256*(3*K)*(∏q∈Q,q) ≤ (2^256+1)*(2^t)*(∏q∈Q,(q+1)) → False
def H1 : Prop := Residual 71 45523283 27
def H2 : Prop := Residual 191 367392129 30
def H3 : Prop := Residual 257 11496381 25
def H4 : Prop := Residual 383 736707777 31

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2_H1_R1.H4 := by
  intro c1 c2 c3 c4 Q pr led lo hi
  rcases W99H4Price.Special.forced pr led hi with h | h | h | h
  · obtain ⟨lg,lower,higher⟩ := removeOne (by decide : 0<5770557) h (by decide : 9∣5770557)
      (by decide : 71+1=2^3*9) led lo hi
    have ka : 71*(5770557/9) = 45523283 := by decide
    have ta : (2:ℕ)^24*2^3=2^27 := by decide
    rw [ka] at lg lower higher
    rw [ta] at lower higher
    refine c1 _ (fun r hr => ?_) lg lower higher
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hr
    obtain ⟨p,fl,b1,b2,b3,b4,b5⟩ := pr r mem
    exact ⟨p,fl,b1,b2,b3,b4,b5,ne⟩
  · obtain ⟨lg,lower,higher⟩ := removeOne (by decide : 0<5770557) h (by decide : 3∣5770557)
      (by decide : 191+1=2^6*3) led lo hi
    have ka : 191*(5770557/3) = 367392129 := by decide
    have ta : (2:ℕ)^24*2^6=2^30 := by decide
    rw [ka] at lg lower higher
    rw [ta] at lower higher
    refine c2 _ (fun r hr => ?_) lg lower higher
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hr
    obtain ⟨p,fl,b1,b2,b3,b4,b5⟩ := pr r mem
    exact ⟨p,fl,b1,b2,b3,b4,b5,ne⟩
  · obtain ⟨lg,lower,higher⟩ := removeOne (by decide : 0<5770557) h (by decide : 129∣5770557)
      (by decide : 257+1=2^1*129) led lo hi
    have ka : 257*(5770557/129) = 11496381 := by decide
    have ta : (2:ℕ)^24*2^1=2^25 := by decide
    rw [ka] at lg lower higher
    rw [ta] at lower higher
    refine c3 _ (fun r hr => ?_) lg lower higher
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hr
    obtain ⟨p,fl,b1,b2,b3,b4,b5⟩ := pr r mem
    exact ⟨p,fl,b1,b2,b3,b4,b5,ne⟩
  · obtain ⟨lg,lower,higher⟩ := removeOne (by decide : 0<5770557) h (by decide : 3∣5770557)
      (by decide : 383+1=2^7*3) led lo hi
    have ka : 383*(5770557/3) = 736707777 := by decide
    have ta : (2:ℕ)^24*2^7=2^31 := by decide
    rw [ka] at lg lower higher
    rw [ta] at lower higher
    refine c4 _ (fun r hr => ?_) lg lower higher
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hr
    obtain ⟨p,fl,b1,b2,b3,b4,b5⟩ := pr r mem
    exact ⟨p,fl,b1,b2,b3,b4,b5,ne⟩
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2_H1_R1_H4_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2_H1_R1_H4_R1

theorem solved71 : H1 := by
  intro Q pr led lo hi
  apply BudgetWalk.Literal.complete71 Q
  have supply : ([13, 31, 37, 43, 71] : List ℕ).prod = 45523283 := by decide
  refine ⟨fun r h => ⟨(pr r h).1, by have := (pr r h).2.1; omega⟩,
    ?_, by decide, ?_, ?_, fun r h => (pr r h).2.1, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro r hr hQ
    obtain ⟨_,fl,h47,h61,h103,h137,h547,hp⟩ := pr r hQ
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    omega
  · intro r hr hQ
    obtain ⟨_,fl,h47,h61,h103,h137,h547,hp⟩ := pr r hQ
    simp only [BudgetWalk.fixed,Finset.mem_insert,Finset.mem_singleton] at hr
    omega
  · simpa only [supply] using led
  · simpa only [supply] using lo
  · simpa only [supply] using hi

theorem solved191 : H2 := by
  intro Q pr led lo hi
  apply BudgetWalk.Literal.complete191 Q
  have supply : ([3, 13, 31, 37, 43, 191] : List ℕ).prod = 367392129 := by decide
  refine ⟨fun r h => ⟨(pr r h).1, by have := (pr r h).2.1; omega⟩,
    ?_, by decide, ?_, ?_, fun r h => (pr r h).2.1, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro r hr hQ
    obtain ⟨_,fl,h47,h61,h103,h137,h547,hp⟩ := pr r hQ
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    omega
  · intro r hr hQ
    obtain ⟨_,fl,h47,h61,h103,h137,h547,hp⟩ := pr r hQ
    simp only [BudgetWalk.fixed,Finset.mem_insert,Finset.mem_singleton] at hr
    omega
  · simpa only [supply] using led
  · simpa only [supply] using lo
  · simpa only [supply] using hi

theorem solved257 : H3 := by
  intro Q pr led lo hi
  apply BudgetWalk.Literal.complete257 Q
  have supply : ([3, 13, 31, 37, 257] : List ℕ).prod = 11496381 := by decide
  refine ⟨fun r h => ⟨(pr r h).1, by have := (pr r h).2.1; omega⟩,
    ?_, by decide, ?_, ?_, fun r h => (pr r h).2.1, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro r hr hQ
    obtain ⟨_,fl,h47,h61,h103,h137,h547,hp⟩ := pr r hQ
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    omega
  · intro r hr hQ
    obtain ⟨_,fl,h47,h61,h103,h137,h547,hp⟩ := pr r hQ
    simp only [BudgetWalk.fixed,Finset.mem_insert,Finset.mem_singleton] at hr
    omega
  · simpa only [supply] using led
  · simpa only [supply] using lo
  · simpa only [supply] using hi

theorem solved383 : H4 := by
  intro Q pr led lo hi
  apply BudgetWalk.Literal.complete383 Q
  have supply : ([3, 13, 31, 37, 43, 383] : List ℕ).prod = 736707777 := by decide
  refine ⟨fun r h => ⟨(pr r h).1, by have := (pr r h).2.1; omega⟩,
    ?_, by decide, ?_, ?_, fun r h => (pr r h).2.1, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro r hr hQ
    obtain ⟨_,fl,h47,h61,h103,h137,h547,hp⟩ := pr r hQ
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    omega
  · intro r hr hQ
    obtain ⟨_,fl,h47,h61,h103,h137,h547,hp⟩ := pr r hQ
    simp only [BudgetWalk.fixed,Finset.mem_insert,Finset.mem_singleton] at hr
    omega
  · simpa only [supply] using led
  · simpa only [supply] using lo
  · simpa only [supply] using hi
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2_H1_R1_H4_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2_H1_R1_H4_R1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2_H1_R1.H4 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2_H1_R1_H4_R1.main solved71 solved191 solved257 solved383
