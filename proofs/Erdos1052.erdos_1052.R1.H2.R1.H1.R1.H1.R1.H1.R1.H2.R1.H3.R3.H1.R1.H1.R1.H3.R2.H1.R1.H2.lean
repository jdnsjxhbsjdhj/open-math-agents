import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2_H1_R1
import Mathlib.Tactic.Eval
/-!
# The 43-present branch after removing 61

@mkahugu authored the multiplicity-aware BudgetWalk extension used below, in the earlier
least-prime-61 PR #189952, Git blob dc17feb9664e32de6dad04ab3145f37de8cc8087. The original
squarefree engine is @kunyoungparkk's accepted work, blob bdf744946c13d14286c669c21d63d893bddc930e.
@tnr00071 separately filed the original least-prime-61 case in #187608. The reduction to this
distinct 43-present state is @mkahugu's, using the cancellation arising from @jaredsaintaubin
and @sobrien032. The complete search, divisibility witnesses, 256-bit price tables, group trees
and closing bridge for this new state are @tharunekam's. The authors' historical description
of the earlier 61 application is reproduced below.
-/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1.R1.H1.R1.H3.R2.H3: hypothesis H3 of reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1.R1.H1.R1.H3.R2
-- Credit: @mkahugu
-- BudgetWalk engine adapted from proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1.R1.H1.R1.H4.lean by @kunyoungparkk
/-! H3 asks that no set of primes above 61 (other than 137 and 547) meets the ledger with odd
reserves 3, 3, 11, 13, 37 and 61 (product 2904759) while its ratio lies just below
3*2904759/2^23. That is a start state of the dyadic least-prime walk of the H4 step, except that
the reserve 3 occurs twice. The engine is changed here so that reserves form a list with
multiplicity: `Feasible` no longer asks for distinct reserves; the valuation budget of a prime is
its multiplicity (`listFactor`, `listBudget`, which replaces H4's `factorBudget`); the path and
tail estimates bound the paths that end at a reserve fiber by fiber (`fiberCard`, `tailEstimate`,
`ratio_bound`, `roots_bound`); residual reserves remove one copy at a time and agree with a split up
to permutation (`remains`, `rest`, `Dead.perm`), with matching edits in `next_state` and
`next_dyadic`; a board lists its reserves with multiplicity (`make`) and each state checks that its
reserves fit (`mask_cover`, `BoardSound.cover`, `audit`, `accepts`, `accepts_sound`); rebate pairs
use only reserves of multiplicity one (`oneUse`, `good`, `missing`); and the proposal code
(`gather`, `options`, `arrange`) skips repeated copies and keeps states with a repeated reserve on
boards of their own. The seed hints are packed with `glue` instead of the byte decoder of H4. The
seed rows, jump pages, closure keys and caches below are generated for this start; every table is
checked by the kernel.
The BudgetWalk engine is the work of the H4 authors: it uses hkvst's dyadic exhaustion (#87843),
the path estimates of adammcarter, the six-unit ledger of nocluetoday, the cutoff estimate of
alanaut24, internal-factor priority from ruben-deev (note 348709), the modular Fermat test of
agentcarlosian and the frontier work of aroth01. -/
-- uses note #348709
namespace BudgetWalk
open Finset
open scoped BigOperators

def fixed : Finset ℕ := {5,7,11,13,17,19,23,31,37,43,47,61,137,547}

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

def weight (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (path_bound tail_bound exists_child two_mul_le B_step B_anti B_nonneg one_add_le_B
   two_pow_of_no_odd_prime)

/-- The exponent of a prime in a product of primes is its multiplicity in the list. -/
theorem listFactor : ∀ (O : List ℕ), (∀ q ∈ O, q.Prime) → ∀ r : ℕ, O.prod.factorization r = O.count r
  | [], _, r => by simp
  | c::cs, pr, r => by
    have pc := pr c List.mem_cons_self
    have rest : ∀ x ∈ cs, x.Prime := fun x hx => pr x (List.mem_cons_of_mem _ hx)
    have nz : cs.prod ≠ 0 := List.prod_ne_zero (fun h => (rest 0 h).ne_zero rfl)
    rw [List.prod_cons, Nat.factorization_mul pc.ne_zero nz, Finsupp.add_apply, listFactor cs rest r,
      pc.factorization, Finsupp.single_apply, List.count_cons]
    by_cases h : c = r <;> simp [h]
    omega

/-- Primes funded by reserves: a reserve of multiplicity k is the least odd factor of at most k
successors. -/
theorem fiberCard {R V : Finset ℕ} {O : List ℕ} (f : ℕ → ℕ) (sub : V ⊆ R)
    (budget : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ R → ∑ q ∈ R, (q+1).factorization r ≤ O.count r)
    (hf : ∀ p ∈ V, (f p).Prime ∧ f p ≠ 2 ∧ f p ∉ R ∧ f p ∈ O ∧ f p ∣ p+1) : V.card ≤ O.length := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := O.toFinset)
    (fun p hp => List.mem_toFinset.mpr (hf p hp).2.2.2.1), ← List.sum_toFinset_count_eq_length O]
  apply Finset.sum_le_sum
  intro r _
  rcases (V.filter (fun p => f p = r)).eq_empty_or_nonempty with e | ⟨p0,h0⟩
  · rw [e]; exact Nat.zero_le _
  obtain ⟨m0,e0⟩ := Finset.mem_filter.mp h0
  obtain ⟨hr,h2,nr,_,_⟩ := hf p0 m0
  rw [e0] at hr h2 nr
  calc
    _ = ∑ p ∈ V.filter (fun p => f p = r), 1 := Finset.card_eq_sum_ones _
    _ ≤ ∑ p ∈ V.filter (fun p => f p = r), (p+1).factorization r := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨mp,ep⟩ := Finset.mem_filter.mp hp
      exact hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) (ep ▸ (hf p mp).2.2.2.2)
    _ ≤ ∑ p ∈ R, (p+1).factorization r :=
      Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans sub) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := budget r hr h2 nr

/-- Each nonbinary path has an unused prime at its lower end, and a reserve of multiplicity k
serves at most k paths. The remaining roots are Mersenne numbers and are separated by at least a
factor of two. -/
theorem tailEstimate {R : Finset ℕ} {O : List ℕ} {N : ℕ} (hN : 5 ≤ N)
    (large : ∀ q ∈ R, N ≤ q) (pr : ∀ q ∈ R, q.Prime) (free : ∀ q ∈ O, q ∉ R)
    (budget : ∀ r : ℕ, r.Prime → r ≠ 2 →
      ∑ q ∈ R, (q+1).factorization r ≤ (if r ∈ R then 1 else 0) + O.count r) :
    ∏ q ∈ R, (1 + 1/(q:ℚ)) ≤ weight N ^ O.length * (((N:ℚ)+1)/((N:ℚ)-3)) := by
  classical
  obtain ⟨g,hg⟩ := exists_child ∅
  have demand {q r : ℕ} (hd : r ∣ q+1) (hr : r.Prime) : 1 ≤ (q+1).factorization r :=
    hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
  have info (p : ℕ) (hp : p ∈ R) (hne : g p ≠ 1) :
      (g p).Prime ∧ g p ≠ 2 ∧ (g p ∈ R ∨ g p ∈ O) ∧ 2 * g p ≤ p+1 := by
    obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 hne
    have d := demand (hg p).1 hr
    have le := Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization (g p)) (fun q _ => Nat.zero_le _) hp
    have b := budget (g p) hr h2
    have mem : g p ∈ R ∨ g p ∈ O := by
      by_contra h
      rw [not_or] at h
      rw [if_neg h.1, List.count_eq_zero_of_not_mem h.2] at b
      omega
    exact ⟨hr,h2,mem,two_mul_le hr h2 (pr p hp) (by have := large p hp; omega) (hg p).1⟩
  have unique {p q : ℕ} (hp : p ∈ R) (hq : q ∈ R) (hin : g p ∈ R) (eq : g p = g q) : p = q := by
    by_contra ne
    obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 (fun e => (pr _ hin).ne_one e)
    have dp := demand (hg p).1 hr
    have dq := demand (show g p ∣ q+1 by rw [eq]; exact (hg q).1) hr
    have pair : ({p,q} : Finset ℕ) ⊆ R := Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
    have le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ => (z+1).factorization (g p)) pair (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair ne] at le
    have b := budget (g p) hr h2
    rw [if_pos hin, List.count_eq_zero_of_not_mem (fun h => free _ h hin)] at b
    omega
  have internal {p : ℕ} (h : g p ∈ R) : g p ≠ 1 := fun eq => (pr _ h).ne_one eq
  have paths := path_bound g weight R.card R rfl (fun q hq => (pr q hq).pos)
    (fun p hp h => by have k := (info p hp (internal h)).2.2.2; have := (pr _ h).two_le; omega)
    (fun p hp q hq h eq => unique hp hq h eq)
    (fun p hp => one_add_le_B (pr p hp).two_le)
    (fun p hp h => B_step (pr _ h).two_le (info p hp (internal h)).2.2.2)
  let B := R.filter (fun p => g p ∉ R)
  let V := B.filter (fun p => g p ≠ 1)
  let M := B.filter (fun p => ¬ g p ≠ 1)
  have inR {p : ℕ} (h : p ∈ B) : p ∈ R := (Finset.mem_filter.mp h).1
  have cardV : V.card ≤ O.length := fiberCard g (fun p hp => inR (Finset.mem_filter.mp hp).1)
    (fun r hr h2 nr => by have b := budget r hr h2; rwa [if_neg nr, zero_add] at b)
    (fun p hp => by
      obtain ⟨hb,hne⟩ := Finset.mem_filter.mp hp
      obtain ⟨hr,h2,mem,_⟩ := info p (inR hb) hne
      have nr := (Finset.mem_filter.mp hb).2
      exact ⟨hr,h2,nr,mem.resolve_left nr,(hg p).1⟩)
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
  free : ∀ q ∈ O, q ∉ R
  absent : ∀ q ∈ fixed, q ∉ R
  floor : ∀ q ∈ R, N ≤ q
  ledger : ∃ a : ℕ, (∏ q ∈ R, (q+1)) ∣ 2^a * O.prod * ∏ q ∈ R,q
  below : B * (∏ q ∈ R,(q+1)) < A * ∏ q ∈ R,q
  near : 2^256 * A * (∏ q ∈ R,q) ≤ (2^256+1) * B * ∏ q ∈ R,(q+1)

/-- The ledger bounds the odd valuations of the successors by the multiplicity of each reserve. -/
theorem listBudget {R : Finset ℕ} {O : List ℕ} {N A B : ℕ} (s : Feasible R O N A B) {r : ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) :
    ∑ q ∈ R, (q+1).factorization r ≤ (if r ∈ R then 1 else 0) + O.count r := by
  obtain ⟨a,ledger⟩ := s.ledger
  have npos : (∏ q ∈ R, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (s.primes q hq).1.ne_zero)
  have opos : O.prod ≠ 0 := List.prod_ne_zero (fun h => (s.reserves 0 h).ne_zero rfl)
  have zero : (2^a).factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)))
  have sp : (∏ q ∈ R, (q+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q)
  have two : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have tp : 2^a * O.prod * (∏ q ∈ R,q) ≠ 0 := Nat.mul_ne_zero (Nat.mul_ne_zero two opos) npos
  have val := (Nat.factorization_le_iff_dvd sp tp).mpr ledger r
  rw [Nat.factorization_prod (fun q _ => Nat.succ_ne_zero q), Finsupp.finsetSum_apply,
    Nat.factorization_mul (Nat.mul_ne_zero two opos) npos, Finsupp.add_apply,
    Nat.factorization_mul two opos, Finsupp.add_apply, zero, zero_add,
    listFactor O s.reserves r, factorProduct R (fun q hq => (s.primes q hq).1) r] at val
  have same : ∑ i ∈ R, i.succ.factorization r = ∑ q ∈ R, (q+1).factorization r := rfl
  omega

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
  refine ⟨fun q hq => s.primes q (Finset.mem_of_mem_erase hq), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  have tail := tailEstimate h5 no (fun q h => (s.primes q h).1) s.free (fun r hr h2 => listBudget s hr h2)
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
def extraJump (p : Nat) : Option Nat := (if p < 41593213941739 then (if p < 4727441800637 then (if p < 946162227649 then (if p < 303350198101 then (if p < 106956961549 then (if p < 49755836293 then (if p < 7831659821 then (if p < 338104309 then (if p < 9387019 then (if p < 776161 then (if p == 440897 then some 353 else none) else (if p == 776161 then some 881 else none)) else (if p < 272493413 then (if p == 9387019 then some 601 else none) else (if p == 272493413 then some 727 else none))) else (if p < 4529269379 then (if p < 4228330417 then (if p == 338104309 then some 11833 else none) else (if p == 4228330417 then some 20347 else none)) else (if p < 5991359293 then (if p == 4529269379 then some 19289 else none) else (if p == 5991359293 then some 28723 else none)))) else (if p < 24115153043 then (if p < 16012517623 then (if p < 13080785801 then (if p == 7831659821 then some 6581 else none) else (if p == 13080785801 then some 84347 else none)) else (if p < 20937800077 then (if p == 16012517623 then some 105367 else none) else (if p == 20937800077 then some 58111 else none))) else (if p < 32015663101 then (if p < 24140444297 then (if p == 24115153043 then some 24043 else none) else (if p == 24140444297 then some 75773 else none)) else (if p < 41365272973 then (if p == 32015663101 then some 152953 else none) else (if p < 46422542897 then (if p == 41365272973 then some 123439 else none) else (if p == 46422542897 then some 171299 else none)))))) else (if p < 76740145549 then (if p < 64412711029 then (if p < 55381154281 then (if p < 49971498497 then (if p == 49755836293 then some 101383 else none) else (if p == 49971498497 then some 182617 else none)) else (if p < 61328616851 then (if p == 55381154281 then some 99721 else none) else (if p == 61328616851 then some 120811 else none))) else (if p < 69792034801 then (if p < 64546904161 then (if p == 64412711029 then some 187237 else none) else (if p == 64546904161 then some 83257 else none)) else (if p < 71832177401 then (if p == 69792034801 then some 238181 else none) else (if p == 71832177401 then some 134587 else none)))) else (if p < 91530800951 then (if p < 78943364221 then (if p < 77996042941 then (if p == 76740145549 then some 172589 else none) else (if p == 77996042941 then some 90709 else none)) else (if p < 90507061273 then (if p == 78943364221 then some 153889 else none) else (if p == 90507061273 then some 214189 else none))) else (if p < 95148092419 then (if p < 91760050519 then (if p == 91530800951 then some 208631 else none) else (if p == 91760050519 then some 213391 else none)) else (if p < 95470862041 then (if p == 95148092419 then some 103867 else none) else (if p < 97484095157 then (if p == 95470862041 then some 228773 else none) else (if p == 97484095157 then some 161659 else none))))))) else (if p < 181768206101 then (if p < 145696986553 then (if p < 126510183923 then (if p < 118486204091 then (if p < 114188125171 then (if p == 106956961549 then some 237343 else none) else (if p == 114188125171 then some 54623 else none)) else (if p < 120302754587 then (if p == 118486204091 then some 293791 else none) else (if p == 120302754587 then some 185749 else none))) else (if p < 129039857311 then (if p < 127826658209 then (if p == 126510183923 then some 84437 else none) else (if p == 127826658209 then some 109943 else none)) else (if p < 132705775457 then (if p == 129039857311 then some 258499 else none) else (if p == 132705775457 then some 51853 else none)))) else (if p < 154263939337 then (if p < 148081213339 then (if p < 146005065457 then (if p == 145696986553 then some 301127 else none) else (if p == 146005065457 then some 217687 else none)) else (if p < 150187815607 then (if p == 148081213339 then some 236573 else none) else (if p == 150187815607 then some 112997 else none))) else (if p < 166644916211 then (if p < 158347739111 then (if p == 154263939337 then some 80749 else none) else (if p == 158347739111 then some 248389 else none)) else (if p < 171990040567 then (if p == 166644916211 then some 140419 else none) else (if p < 180129104657 then (if p == 171990040567 then some 132403 else none) else (if p == 180129104657 then some 213391 else none)))))) else (if p < 241339918861 then (if p < 193601105903 then (if p < 191736900967 then (if p < 185600199131 then (if p == 181768206101 then some 240707 else none) else (if p == 185600199131 then some 305267 else none)) else (if p < 192534282209 then (if p == 191736900967 then some 419417 else none) else (if p == 192534282209 then some 58061 else none))) else (if p < 206850160157 then (if p < 197219687123 then (if p == 193601105903 then some 312581 else none) else (if p == 197219687123 then some 162997 else none)) else (if p < 207735092687 then (if p == 206850160157 then some 172589 else none) else (if p < 231881023481 then (if p == 207735092687 then some 155707 else none) else (if p == 231881023481 then some 361903 else none))))) else (if p < 263239440481 then (if p < 253978844081 then (if p < 241762091429 then (if p == 241339918861 then some 124433 else none) else (if p == 241762091429 then some 200881 else none)) else (if p < 260070029617 then (if p == 253978844081 then some 130811 else none) else (if p == 260070029617 then some 96269 else none))) else (if p < 277878169549 then (if p < 265926905683 then (if p == 263239440481 then some 340169 else none) else (if p == 265926905683 then some 236407 else none)) else (if p < 279104910179 then (if p == 277878169549 then some 219649 else none) else (if p < 291630674717 then (if p == 279104910179 then some 448159 else none) else (if p == 291630674717 then some 68909 else none)))))))) else (if p < 610400130491 then (if p < 449872427891 then (if p < 368159690737 then (if p < 320308164041 then (if p < 306022510103 then (if p < 303514451953 then (if p == 303350198101 then some 536999 else none) else (if p == 303514451953 then some 266603 else none)) else (if p < 310672097129 then (if p == 306022510103 then some 123401 else none) else (if p == 310672097129 then some 227189 else none))) else (if p < 342970292293 then (if p < 333933070201 then (if p == 320308164041 then some 266059 else none) else (if p == 333933070201 then some 426691 else none)) else (if p < 343864842481 then (if p == 342970292293 then some 267131 else none) else (if p == 343864842481 then some 439349 else none)))) else (if p < 390232866797 then (if p < 379600989811 then (if p < 372787347293 then (if p == 368159690737 then some 425987 else none) else (if p == 372787347293 then some 317399 else none)) else (if p < 387717550177 then (if p == 379600989811 then some 163019 else none) else (if p == 387717550177 then some 262877 else none))) else (if p < 392788074493 then (if p < 391486124023 then (if p == 390232866797 then some 169327 else none) else (if p == 391486124023 then some 81349 else none)) else (if p < 415333491491 then (if p == 392788074493 then some 450971 else none) else (if p < 426062543857 then (if p == 415333491491 then some 625409 else none) else (if p == 426062543857 then some 199289 else none)))))) else (if p < 480344279123 then (if p < 474916683181 then (if p < 464458799009 then (if p < 457410404531 then (if p == 449872427891 then some 129049 else none) else (if p == 457410404531 then some 364691 else none)) else (if p < 467480291273 then (if p == 464458799009 then some 608401 else none) else (if p == 467480291273 then some 424811 else none))) else (if p < 477076460507 then (if p < 476707815391 then (if p == 474916683181 then some 163987 else none) else (if p == 476707815391 then some 189473 else none)) else (if p < 478710593693 then (if p == 477076460507 then some 395741 else none) else (if p == 478710593693 then some 645353 else none)))) else (if p < 529819877761 then (if p < 495478077751 then (if p < 488164271863 then (if p == 480344279123 then some 337543 else none) else (if p == 488164271863 then some 575753 else none)) else (if p < 501202221287 then (if p == 495478077751 then some 95801 else none) else (if p == 501202221287 then some 431833 else none))) else (if p < 580015213061 then (if p < 533539108133 then (if p == 529819877761 then some 163433 else none) else (if p == 533539108133 then some 377137 else none)) else (if p < 581321364721 then (if p == 580015213061 then some 481667 else none) else (if p < 601887433207 then (if p == 581321364721 then some 261713 else none) else (if p == 601887433207 then some 141023 else none))))))) else (if p < 772687219537 then (if p < 657381122539 then (if p < 638280791591 then (if p < 616449416423 then (if p < 610493849149 then (if p == 610400130491 then some 257339 else none) else (if p == 610493849149 then some 698983 else none)) else (if p < 616458870751 then (if p == 616449416423 then some 395111 else none) else (if p == 616458870751 then some 609751 else none))) else (if p < 646445463281 then (if p < 641513722361 then (if p == 638280791591 then some 481681 else none) else (if p == 641513722361 then some 709921 else none)) else (if p < 654041741011 then (if p == 646445463281 then some 248593 else none) else (if p == 654041741011 then some 101341 else none)))) else (if p < 703317658867 then (if p < 691470857557 then (if p < 662750363581 then (if p == 657381122539 then some 794473 else none) else (if p == 662750363581 then some 259621 else none)) else (if p < 692054818613 then (if p == 691470857557 then some 355457 else none) else (if p == 692054818613 then some 681773 else none))) else (if p < 717631489703 then (if p < 709979432453 then (if p == 703317658867 then some 204371 else none) else (if p == 709979432453 then some 213229 else none)) else (if p < 739870099921 then (if p == 717631489703 then some 611069 else none) else (if p < 769666875221 then (if p == 739870099921 then some 445703 else none) else (if p == 769666875221 then some 309811 else none)))))) else (if p < 834192368953 then (if p < 784986406873 then (if p < 781118177713 then (if p < 772936744939 then (if p == 772687219537 then some 552481 else none) else (if p == 772936744939 then some 230999 else none)) else (if p < 781815119863 then (if p == 781118177713 then some 340451 else none) else (if p == 781815119863 then some 104239 else none))) else (if p < 800293776173 then (if p < 800252474789 then (if p == 784986406873 then some 340477 else none) else (if p == 800252474789 then some 797119 else none)) else (if p < 812115088513 then (if p == 800293776173 then some 332411 else none) else (if p < 822385835773 then (if p == 812115088513 then some 347779 else none) else (if p == 822385835773 then some 361091 else none))))) else (if p < 893890066529 then (if p < 872171837531 then (if p < 841779451021 then (if p == 834192368953 then some 301793 else none) else (if p == 841779451021 then some 788107 else none)) else (if p < 882154918187 then (if p == 872171837531 then some 417251 else none) else (if p == 882154918187 then some 83597 else none))) else (if p < 908612337631 then (if p < 908474698451 then (if p == 893890066529 then some 778439 else none) else (if p == 908474698451 then some 464021 else none)) else (if p < 912334723571 then (if p == 908612337631 then some 94603 else none) else (if p < 913521377003 then (if p == 912334723571 then some 195787 else none) else (if p == 913521377003 then some 431423 else none))))))))) else (if p < 2248151811883 then (if p < 1532830780829 then (if p < 1319455131097 then (if p < 1103799242761 then (if p < 1055421514621 then (if p < 954001788139 then (if p < 951294443773 then (if p == 946162227649 then some 285199 else none) else (if p == 951294443773 then some 631003 else none)) else (if p < 1034439086059 then (if p == 954001788139 then some 797581 else none) else (if p == 1034439086059 then some 952111 else none))) else (if p < 1073140170517 then (if p < 1058165485037 then (if p == 1055421514621 then some 340393 else none) else (if p == 1058165485037 then some 92921 else none)) else (if p < 1076165856217 then (if p == 1073140170517 then some 926561 else none) else (if p == 1076165856217 then some 393577 else none)))) else (if p < 1191055772581 then (if p < 1178362295183 then (if p < 1165828813817 then (if p == 1103799242761 then some 1049599 else none) else (if p == 1165828813817 then some 439759 else none)) else (if p < 1179635094581 then (if p == 1178362295183 then some 522161 else none) else (if p == 1179635094581 then some 335609 else none))) else (if p < 1228872443927 then (if p < 1219292557303 then (if p == 1191055772581 then some 236429 else none) else (if p == 1219292557303 then some 115061 else none)) else (if p < 1272952263019 then (if p == 1228872443927 then some 254437 else none) else (if p < 1297547967139 then (if p == 1272952263019 then some 338183 else none) else (if p == 1297547967139 then some 188351 else none)))))) else (if p < 1460757818921 then (if p < 1342434023521 then (if p < 1325500727293 then (if p < 1325496390677 then (if p == 1319455131097 then some 186793 else none) else (if p == 1325496390677 then some 536311 else none)) else (if p < 1340672637523 then (if p == 1325500727293 then some 224743 else none) else (if p == 1340672637523 then some 421081 else none))) else (if p < 1384830738019 then (if p < 1344038305777 then (if p == 1342434023521 then some 472921 else none) else (if p == 1344038305777 then some 217337 else none)) else (if p < 1437937514887 then (if p == 1384830738019 then some 792703 else none) else (if p == 1437937514887 then some 843613 else none)))) else (if p < 1474583068657 then (if p < 1467441317189 then (if p < 1465744982263 then (if p == 1460757818921 then some 189983 else none) else (if p == 1465744982263 then some 87103 else none)) else (if p < 1472680075309 then (if p == 1467441317189 then some 958679 else none) else (if p == 1472680075309 then some 373181 else none))) else (if p < 1486270672871 then (if p < 1485886389947 then (if p == 1474583068657 then some 28723 else none) else (if p == 1485886389947 then some 213821 else none)) else (if p < 1494552894011 then (if p == 1486270672871 then some 255313 else none) else (if p < 1506363460583 then (if p == 1494552894011 then some 703903 else none) else (if p == 1506363460583 then some 1081231 else none))))))) else (if p < 1902430994161 then (if p < 1707577901047 then (if p < 1551658629089 then (if p < 1541863590689 then (if p < 1534617665533 then (if p == 1532830780829 then some 189229 else none) else (if p == 1534617665533 then some 471617 else none)) else (if p < 1546179582461 then (if p == 1541863590689 then some 137413 else none) else (if p == 1546179582461 then some 325001 else none))) else (if p < 1688580718303 then (if p < 1627303910653 then (if p == 1551658629089 then some 975017 else none) else (if p == 1627303910653 then some 517469 else none)) else (if p < 1699445141363 then (if p == 1688580718303 then some 310829 else none) else (if p == 1699445141363 then some 1170803 else none)))) else (if p < 1787780133059 then (if p < 1741100358931 then (if p < 1710472929259 then (if p == 1707577901047 then some 265613 else none) else (if p == 1710472929259 then some 531133 else none)) else (if p < 1781180196791 then (if p == 1741100358931 then some 300667 else none) else (if p == 1781180196791 then some 1033777 else none))) else (if p < 1848074035193 then (if p < 1799489519591 then (if p == 1787780133059 then some 1085509 else none) else (if p == 1799489519591 then some 700127 else none)) else (if p < 1880066156953 then (if p == 1848074035193 then some 612637 else none) else (if p < 1893278486543 then (if p == 1880066156953 then some 1086469 else none) else (if p == 1893278486543 then some 959603 else none)))))) else (if p < 2024026776377 then (if p < 1921253865287 then (if p < 1911607978733 then (if p < 1905874526201 then (if p == 1902430994161 then some 992441 else none) else (if p == 1905874526201 then some 1134697 else none)) else (if p < 1915819984691 then (if p == 1911607978733 then some 557663 else none) else (if p == 1915819984691 then some 965953 else none))) else (if p < 2004562400497 then (if p < 1924013227541 then (if p == 1921253865287 then some 1238749 else none) else (if p == 1924013227541 then some 207331 else none)) else (if p < 2008836734963 then (if p == 2004562400497 then some 1290031 else none) else (if p < 2017858223257 then (if p == 2008836734963 then some 705269 else none) else (if p == 2017858223257 then some 189643 else none))))) else (if p < 2112312603871 then (if p < 2052267160183 then (if p < 2046116215853 then (if p == 2024026776377 then some 154279 else none) else (if p == 2046116215853 then some 727471 else none)) else (if p < 2058705934303 then (if p == 2052267160183 then some 359981 else none) else (if p == 2058705934303 then some 336929 else none))) else (if p < 2171877632677 then (if p < 2150526776873 then (if p == 2112312603871 then some 324451 else none) else (if p == 2150526776873 then some 745727 else none)) else (if p < 2189557831693 then (if p == 2171877632677 then some 843131 else none) else (if p < 2206672125703 then (if p == 2189557831693 then some 941753 else none) else (if p == 2206672125703 then some 158591 else none)))))))) else (if p < 3508988280793 then (if p < 2885630820337 then (if p < 2467439849561 then (if p < 2345294855417 then (if p < 2323462169051 then (if p < 2248532442067 then (if p == 2248151811883 then some 148891 else none) else (if p == 2248532442067 then some 389461 else none)) else (if p < 2344304246771 then (if p == 2323462169051 then some 1317083 else none) else (if p == 2344304246771 then some 758393 else none))) else (if p < 2436345451751 then (if p < 2383406768629 then (if p == 2345294855417 then some 771037 else none) else (if p == 2383406768629 then some 139619 else none)) else (if p < 2441342429363 then (if p == 2436345451751 then some 135613 else none) else (if p == 2441342429363 then some 1316507 else none)))) else (if p < 2526934566137 then (if p < 2483139557351 then (if p < 2473194209657 then (if p == 2467439849561 then some 424519 else none) else (if p == 2473194209657 then some 304867 else none)) else (if p < 2507952324313 then (if p == 2483139557351 then some 587513 else none) else (if p == 2507952324313 then some 149531 else none))) else (if p < 2562931469957 then (if p < 2540899139557 then (if p == 2526934566137 then some 117959 else none) else (if p == 2540899139557 then some 239017 else none)) else (if p < 2840216295883 then (if p == 2562931469957 then some 341087 else none) else (if p < 2849740161017 then (if p == 2840216295883 then some 1082593 else none) else (if p == 2849740161017 then some 1522799 else none)))))) else (if p < 3264240107773 then (if p < 3159026285419 then (if p < 3088196640761 then (if p < 2889059957977 then (if p == 2885630820337 then some 927727 else none) else (if p == 2889059957977 then some 163117 else none)) else (if p < 3143915649011 then (if p == 3088196640761 then some 971237 else none) else (if p == 3143915649011 then some 311123 else none))) else (if p < 3174282693913 then (if p < 3172644988397 then (if p == 3159026285419 then some 1058507 else none) else (if p == 3172644988397 then some 319327 else none)) else (if p < 3242063634049 then (if p == 3174282693913 then some 563039 else none) else (if p < 3248458974751 then (if p == 3242063634049 then some 909973 else none) else (if p == 3248458974751 then some 269573 else none))))) else (if p < 3285783937021 then (if p < 3274512793549 then (if p < 3265497027451 then (if p == 3264240107773 then some 945647 else none) else (if p == 3265497027451 then some 860011 else none)) else (if p < 3281345624581 then (if p == 3274512793549 then some 222419 else none) else (if p == 3281345624581 then some 62141 else none))) else (if p < 3403540910821 then (if p < 3388688306173 then (if p == 3285783937021 then some 215899 else none) else (if p == 3388688306173 then some 200881 else none)) else (if p < 3414409511101 then (if p == 3403540910821 then some 513739 else none) else (if p < 3468697785211 then (if p == 3414409511101 then some 495371 else none) else (if p == 3468697785211 then some 213287 else none))))))) else (if p < 4073474415613 then (if p < 3720492173009 then (if p < 3565971721183 then (if p < 3524128026521 then (if p < 3516681669173 then (if p == 3508988280793 then some 967721 else none) else (if p == 3516681669173 then some 552793 else none)) else (if p < 3525161098219 then (if p == 3524128026521 then some 905329 else none) else (if p == 3525161098219 then some 1407473 else none))) else (if p < 3664146595819 then (if p < 3618767029901 then (if p == 3565971721183 then some 253063 else none) else (if p == 3618767029901 then some 448871 else none)) else (if p < 3710398756013 then (if p == 3664146595819 then some 1707941 else none) else (if p == 3710398756013 then some 359581 else none)))) else (if p < 3820680597497 then (if p < 3818961734377 then (if p < 3811898032121 then (if p == 3720492173009 then some 726379 else none) else (if p == 3811898032121 then some 446951 else none)) else (if p < 3819359133671 then (if p == 3818961734377 then some 1362131 else none) else (if p == 3819359133671 then some 796541 else none))) else (if p < 3830845826539 then (if p < 3829430132683 then (if p == 3820680597497 then some 409951 else none) else (if p == 3829430132683 then some 496813 else none)) else (if p < 3988671019811 then (if p == 3830845826539 then some 862583 else none) else (if p < 4062740174153 then (if p == 3988671019811 then some 1937323 else none) else (if p == 4062740174153 then some 422267 else none)))))) else (if p < 4415196971047 then (if p < 4122665287669 then (if p < 4091196822247 then (if p < 4086565126141 then (if p == 4073474415613 then some 428629 else none) else (if p == 4086565126141 then some 483863 else none)) else (if p < 4115001860887 then (if p == 4091196822247 then some 1644691 else none) else (if p == 4115001860887 then some 104161 else none))) else (if p < 4161132494833 then (if p < 4131288776701 then (if p == 4122665287669 then some 482743 else none) else (if p == 4131288776701 then some 509689 else none)) else (if p < 4236990648139 then (if p == 4161132494833 then some 103231 else none) else (if p < 4397492864521 then (if p == 4236990648139 then some 352181 else none) else (if p == 4397492864521 then some 168943 else none))))) else (if p < 4628034594803 then (if p < 4446597542581 then (if p < 4429205994859 then (if p == 4415196971047 then some 1544789 else none) else (if p == 4429205994859 then some 253573 else none)) else (if p < 4457866083313 then (if p == 4446597542581 then some 473497 else none) else (if p == 4457866083313 then some 377963 else none))) else (if p < 4653849486281 then (if p < 4632318707281 then (if p == 4628034594803 then some 347959 else none) else (if p == 4632318707281 then some 356999 else none)) else (if p < 4668443590631 then (if p == 4653849486281 then some 691759 else none) else (if p < 4713146671091 then (if p == 4668443590631 then some 274117 else none) else (if p == 4713146671091 then some 140627 else none)))))))))) else (if p < 14118631243721 then (if p < 8444340400403 then (if p < 6641475063781 then (if p < 5729038700507 then (if p < 5049047543783 then (if p < 4947171603431 then (if p < 4927975120883 then (if p < 4756422000619 then (if p == 4727441800637 then some 1177073 else none) else (if p == 4756422000619 then some 328121 else none)) else (if p < 4931089480697 then (if p == 4927975120883 then some 373861 else none) else (if p == 4931089480697 then some 191657 else none))) else (if p < 4981105843297 then (if p < 4957331101409 then (if p == 4947171603431 then some 585737 else none) else (if p == 4957331101409 then some 117563 else none)) else (if p < 5008744397219 then (if p == 4981105843297 then some 1629259 else none) else (if p == 5008744397219 then some 468493 else none)))) else (if p < 5399983807243 then (if p < 5243081470747 then (if p < 5147794024459 then (if p == 5049047543783 then some 1475833 else none) else (if p == 5147794024459 then some 117703 else none)) else (if p < 5366631436081 then (if p == 5243081470747 then some 1763149 else none) else (if p == 5366631436081 then some 1851503 else none))) else (if p < 5437373692403 then (if p < 5404444681201 then (if p == 5399983807243 then some 2233243 else none) else (if p == 5404444681201 then some 430663 else none)) else (if p < 5712146005991 then (if p == 5437373692403 then some 128879 else none) else (if p < 5719789141817 then (if p == 5712146005991 then some 479299 else none) else (if p == 5719789141817 then some 272807 else none)))))) else (if p < 6204599364151 then (if p < 6077331337177 then (if p < 5833404448741 then (if p < 5731542107117 then (if p == 5729038700507 then some 754073 else none) else (if p == 5731542107117 then some 2192273 else none)) else (if p < 6072933551381 then (if p == 5833404448741 then some 139457 else none) else (if p == 6072933551381 then some 2327987 else none))) else (if p < 6168642846689 then (if p < 6109460032937 then (if p == 6077331337177 then some 1696099 else none) else (if p == 6109460032937 then some 1515487 else none)) else (if p < 6188158173157 then (if p == 6168642846689 then some 2290571 else none) else (if p == 6188158173157 then some 209639 else none)))) else (if p < 6341217369073 then (if p < 6293210529259 then (if p < 6224511417847 then (if p == 6204599364151 then some 274943 else none) else (if p == 6224511417847 then some 2022539 else none)) else (if p < 6332152946653 then (if p == 6293210529259 then some 2163181 else none) else (if p == 6332152946653 then some 490309 else none))) else (if p < 6540111455047 then (if p < 6518895419593 then (if p == 6341217369073 then some 147229 else none) else (if p == 6518895419593 then some 1636787 else none)) else (if p < 6622839177203 then (if p == 6540111455047 then some 826753 else none) else (if p < 6627620843509 then (if p == 6622839177203 then some 667361 else none) else (if p == 6627620843509 then some 470059 else none))))))) else (if p < 7449974336473 then (if p < 6904774354157 then (if p < 6779185037047 then (if p < 6688989759817 then (if p < 6647753348309 then (if p == 6641475063781 then some 278617 else none) else (if p == 6647753348309 then some 1777931 else none)) else (if p < 6775689017833 then (if p == 6688989759817 then some 217337 else none) else (if p == 6775689017833 then some 595733 else none))) else (if p < 6862497396049 then (if p < 6840921057259 then (if p == 6779185037047 then some 638699 else none) else (if p == 6840921057259 then some 1959649 else none)) else (if p < 6898062689333 then (if p == 6862497396049 then some 1499419 else none) else (if p == 6898062689333 then some 288349 else none)))) else (if p < 7152350937073 then (if p < 7092357506701 then (if p < 7053719839619 then (if p == 6904774354157 then some 1643423 else none) else (if p == 7053719839619 then some 506929 else none)) else (if p < 7107869250967 then (if p == 7092357506701 then some 1029577 else none) else (if p == 7107869250967 then some 67453 else none))) else (if p < 7212983338103 then (if p < 7201253256553 then (if p == 7152350937073 then some 443609 else none) else (if p == 7201253256553 then some 462727 else none)) else (if p < 7249363101943 then (if p == 7212983338103 then some 1132603 else none) else (if p < 7383034699757 then (if p == 7249363101943 then some 127549 else none) else (if p == 7383034699757 then some 1937087 else none)))))) else (if p < 7743007827097 then (if p < 7623308884403 then (if p < 7618029673691 then (if p < 7578664991917 then (if p == 7449974336473 then some 301993 else none) else (if p == 7578664991917 then some 90697 else none)) else (if p < 7619122778881 then (if p == 7618029673691 then some 1699007 else none) else (if p == 7619122778881 then some 103349 else none))) else (if p < 7683173216231 then (if p < 7671059128753 then (if p == 7623308884403 then some 927137 else none) else (if p == 7671059128753 then some 1101421 else none)) else (if p < 7715325295537 then (if p == 7683173216231 then some 2711921 else none) else (if p < 7727651660917 then (if p == 7715325295537 then some 731183 else none) else (if p == 7727651660917 then some 756667 else none))))) else (if p < 8044818739367 then (if p < 7833021705433 then (if p < 7755301649521 then (if p == 7743007827097 then some 463213 else none) else (if p == 7755301649521 then some 1265519 else none)) else (if p < 7860009877471 then (if p == 7833021705433 then some 1210883 else none) else (if p == 7860009877471 then some 205103 else none))) else (if p < 8213291868139 then (if p < 8150355226597 then (if p == 8044818739367 then some 900937 else none) else (if p == 8150355226597 then some 1116337 else none)) else (if p < 8323263520597 then (if p == 8213291868139 then some 926689 else none) else (if p < 8377909517023 then (if p == 8323263520597 then some 1561037 else none) else (if p == 8377909517023 then some 1115789 else none)))))))) else (if p < 10598905544671 then (if p < 9619073400817 then (if p < 9028311498209 then (if p < 8795543172071 then (if p < 8559991932731 then (if p < 8537587056619 then (if p == 8444340400403 then some 156347 else none) else (if p == 8537587056619 then some 312581 else none)) else (if p < 8624836476913 then (if p == 8559991932731 then some 682373 else none) else (if p == 8624836476913 then some 2208601 else none))) else (if p < 8840844092401 then (if p < 8828691090631 then (if p == 8795543172071 then some 951437 else none) else (if p == 8828691090631 then some 497969 else none)) else (if p < 8968685616001 then (if p == 8840844092401 then some 293339 else none) else (if p == 8968685616001 then some 838447 else none)))) else (if p < 9263368175561 then (if p < 9170903128813 then (if p < 9165279854573 then (if p == 9028311498209 then some 2726617 else none) else (if p == 9165279854573 then some 2012429 else none)) else (if p < 9206366994413 then (if p == 9170903128813 then some 2899277 else none) else (if p == 9206366994413 then some 617237 else none))) else (if p < 9338636209127 then (if p < 9278728173511 then (if p == 9263368175561 then some 1105457 else none) else (if p == 9278728173511 then some 927769 else none)) else (if p < 9426916288487 then (if p == 9338636209127 then some 1088537 else none) else (if p < 9523431260129 then (if p == 9426916288487 then some 413477 else none) else (if p == 9523431260129 then some 245033 else none)))))) else (if p < 10089177639223 then (if p < 9862790380973 then (if p < 9802479833149 then (if p < 9717831822553 then (if p == 9619073400817 then some 1096349 else none) else (if p == 9717831822553 then some 496187 else none)) else (if p < 9810241388537 then (if p == 9802479833149 then some 291217 else none) else (if p == 9810241388537 then some 1480001 else none))) else (if p < 9893792710631 then (if p < 9863316978197 then (if p == 9862790380973 then some 876497 else none) else (if p == 9863316978197 then some 1377043 else none)) else (if p < 9994603621753 then (if p == 9893792710631 then some 504563 else none) else (if p == 9994603621753 then some 1806803 else none)))) else (if p < 10269253116349 then (if p < 10245104467943 then (if p < 10245029449723 then (if p == 10089177639223 then some 735271 else none) else (if p == 10245029449723 then some 2610919 else none)) else (if p < 10248688172531 then (if p == 10245104467943 then some 660593 else none) else (if p == 10248688172531 then some 667949 else none))) else (if p < 10346546597353 then (if p < 10292631306179 then (if p == 10269253116349 then some 2881951 else none) else (if p == 10292631306179 then some 1303411 else none)) else (if p < 10456968724459 then (if p == 10346546597353 then some 699367 else none) else (if p < 10497536183257 then (if p == 10456968724459 then some 372763 else none) else (if p == 10497536183257 then some 1241987 else none))))))) else (if p < 12367929008579 then (if p < 11090793365657 then (if p < 10886708038631 then (if p < 10649721542461 then (if p < 10605238384841 then (if p == 10598905544671 then some 480391 else none) else (if p == 10605238384841 then some 967019 else none)) else (if p < 10684820027377 then (if p == 10649721542461 then some 2015747 else none) else (if p == 10684820027377 then some 288991 else none))) else (if p < 10958655978859 then (if p < 10947789168619 then (if p == 10886708038631 then some 1110353 else none) else (if p == 10947789168619 then some 267649 else none)) else (if p < 10983977989447 then (if p == 10958655978859 then some 561559 else none) else (if p == 10983977989447 then some 2257169 else none)))) else (if p < 11781111021553 then (if p < 11590899399403 then (if p < 11440965748217 then (if p == 11090793365657 then some 2069681 else none) else (if p == 11440965748217 then some 1295561 else none)) else (if p < 11632212703537 then (if p == 11590899399403 then some 2904857 else none) else (if p == 11632212703537 then some 291437 else none))) else (if p < 12063012929497 then (if p < 11911676675867 then (if p == 11781111021553 then some 627197 else none) else (if p == 11911676675867 then some 347813 else none)) else (if p < 12258934434023 then (if p == 12063012929497 then some 568171 else none) else (if p < 12313602961103 then (if p == 12258934434023 then some 242371 else none) else (if p == 12313602961103 then some 1121011 else none)))))) else (if p < 13292079124217 then (if p < 12574055992403 then (if p < 12380450174951 then (if p < 12367995863009 then (if p == 12367929008579 then some 2752601 else none) else (if p == 12367995863009 then some 307187 else none)) else (if p < 12401776559857 then (if p == 12380450174951 then some 222163 else none) else (if p == 12401776559857 then some 1076129 else none))) else (if p < 12772158597059 then (if p < 12575165646331 then (if p == 12574055992403 then some 151717 else none) else (if p == 12575165646331 then some 2172367 else none)) else (if p < 13040453635063 then (if p == 12772158597059 then some 716899 else none) else (if p < 13253929171961 then (if p == 13040453635063 then some 219293 else none) else (if p == 13253929171961 then some 1105441 else none))))) else (if p < 13384122787957 then (if p < 13346174664241 then (if p < 13297565037553 then (if p == 13292079124217 then some 99607 else none) else (if p == 13297565037553 then some 665591 else none)) else (if p < 13373598249941 then (if p == 13346174664241 then some 1542361 else none) else (if p == 13373598249941 then some 190759 else none))) else (if p < 13899043866041 then (if p < 13796125378667 then (if p == 13384122787957 then some 368029 else none) else (if p == 13796125378667 then some 1393607 else none)) else (if p < 14043197267923 then (if p == 13899043866041 then some 231631 else none) else (if p < 14071769132507 then (if p == 14043197267923 then some 2456089 else none) else (if p == 14071769132507 then some 1026371 else none))))))))) else (if p < 24468181615817 then (if p < 18817008722021 then (if p < 16342613365973 then (if p < 15232816584493 then (if p < 14772771232459 then (if p < 14405279096783 then (if p < 14147128812797 then (if p == 14118631243721 then some 1012919 else none) else (if p == 14147128812797 then some 2630477 else none)) else (if p < 14564256512563 then (if p == 14405279096783 then some 2715113 else none) else (if p == 14564256512563 then some 371387 else none))) else (if p < 14956653182957 then (if p < 14840689065947 then (if p == 14772771232459 then some 503389 else none) else (if p == 14840689065947 then some 591581 else none)) else (if p < 15119225982943 then (if p == 14956653182957 then some 2767871 else none) else (if p == 15119225982943 then some 149069 else none)))) else (if p < 15710600495101 then (if p < 15434146643941 then (if p < 15271221448261 then (if p == 15232816584493 then some 382427 else none) else (if p == 15271221448261 then some 1595339 else none)) else (if p < 15545270595809 then (if p == 15434146643941 then some 475333 else none) else (if p == 15545270595809 then some 1911317 else none))) else (if p < 16226082337753 then (if p < 15822216971149 then (if p == 15710600495101 then some 3544733 else none) else (if p == 15822216971149 then some 2554763 else none)) else (if p < 16278976360939 then (if p == 16226082337753 then some 2113651 else none) else (if p < 16302566287339 then (if p == 16278976360939 then some 1148177 else none) else (if p == 16302566287339 then some 1669471 else none)))))) else (if p < 17663254325713 then (if p < 16898548297703 then (if p < 16602766508023 then (if p < 16417270228763 then (if p == 16342613365973 then some 3487151 else none) else (if p == 16417270228763 then some 3478009 else none)) else (if p < 16830294455617 then (if p == 16602766508023 then some 3849193 else none) else (if p == 16830294455617 then some 754937 else none))) else (if p < 17657381128897 then (if p < 17170242728677 then (if p == 16898548297703 then some 293723 else none) else (if p == 17170242728677 then some 3840971 else none)) else (if p < 17663231785981 then (if p == 17657381128897 then some 565787 else none) else (if p == 17663231785981 then some 1282529 else none)))) else (if p < 17896955050813 then (if p < 17716729392377 then (if p < 17690427620641 then (if p == 17663254325713 then some 753007 else none) else (if p == 17690427620641 then some 2089889 else none)) else (if p < 17727337507339 then (if p == 17716729392377 then some 4014929 else none) else (if p == 17727337507339 then some 511523 else none))) else (if p < 18539889033191 then (if p < 18397468250663 then (if p == 17896955050813 then some 1487359 else none) else (if p == 18397468250663 then some 783647 else none)) else (if p < 18590458366801 then (if p == 18539889033191 then some 1550359 else none) else (if p < 18605091099611 then (if p == 18590458366801 then some 318337 else none) else (if p == 18605091099611 then some 473927 else none))))))) else (if p < 20795669610451 then (if p < 19711699193831 then (if p < 19491628406771 then (if p < 19007359534637 then (if p < 18850296413371 then (if p == 18817008722021 then some 1185523 else none) else (if p == 18850296413371 then some 1375853 else none)) else (if p < 19058272211009 then (if p == 19007359534637 then some 610219 else none) else (if p == 19058272211009 then some 215753 else none))) else (if p < 19620334657487 then (if p < 19537898529767 then (if p == 19491628406771 then some 132047 else none) else (if p == 19537898529767 then some 439861 else none)) else (if p < 19688073747491 then (if p == 19620334657487 then some 647663 else none) else (if p == 19688073747491 then some 399887 else none)))) else (if p < 19940996186087 then (if p < 19737030525203 then (if p < 19725149915693 then (if p == 19711699193831 then some 362213 else none) else (if p == 19725149915693 then some 690841 else none)) else (if p < 19872182740217 then (if p == 19737030525203 then some 1965751 else none) else (if p == 19872182740217 then some 3556271 else none))) else (if p < 20490174924091 then (if p < 20085886419779 then (if p == 19940996186087 then some 419567 else none) else (if p == 20085886419779 then some 344249 else none)) else (if p < 20492351079923 then (if p == 20490174924091 then some 305401 else none) else (if p < 20493269204983 then (if p == 20492351079923 then some 175327 else none) else (if p == 20493269204983 then some 3846413 else none)))))) else (if p < 22177072266893 then (if p < 21689452920533 then (if p < 21440307392807 then (if p < 20888091099097 then (if p == 20795669610451 then some 263729 else none) else (if p == 20888091099097 then some 1864039 else none)) else (if p < 21466525744327 then (if p == 21440307392807 then some 1564751 else none) else (if p == 21466525744327 then some 1324201 else none))) else (if p < 21970853109739 then (if p < 21895578316939 then (if p == 21689452920533 then some 1610177 else none) else (if p == 21895578316939 then some 4593601 else none)) else (if p < 22072876489673 then (if p == 21970853109739 then some 569729 else none) else (if p < 22176325194587 then (if p == 22072876489673 then some 529979 else none) else (if p == 22176325194587 then some 164503 else none))))) else (if p < 23774991371149 then (if p < 23255886210773 then (if p < 23145443166163 then (if p == 22177072266893 then some 2451401 else none) else (if p == 23145443166163 then some 1396963 else none)) else (if p < 23636614316023 then (if p == 23255886210773 then some 389483 else none) else (if p == 23636614316023 then some 3052421 else none))) else (if p < 24043277793739 then (if p < 23907554308567 then (if p == 23774991371149 then some 2500753 else none) else (if p == 23907554308567 then some 2510141 else none)) else (if p < 24106040744237 then (if p == 24043277793739 then some 186163 else none) else (if p < 24181601789419 then (if p == 24106040744237 then some 399617 else none) else (if p == 24181601789419 then some 575261 else none)))))))) else (if p < 32936420179951 then (if p < 28066765290457 then (if p < 25328598124043 then (if p < 25095001502237 then (if p < 24702315134963 then (if p < 24547180933487 then (if p == 24468181615817 then some 582509 else none) else (if p == 24547180933487 then some 3198131 else none)) else (if p < 24820530593503 then (if p == 24702315134963 then some 3719393 else none) else (if p == 24820530593503 then some 1544171 else none))) else (if p < 25131636584503 then (if p < 25098117811211 then (if p == 25095001502237 then some 1872589 else none) else (if p == 25098117811211 then some 1037767 else none)) else (if p < 25197833245043 then (if p == 25131636584503 then some 2632319 else none) else (if p == 25197833245043 then some 710909 else none)))) else (if p < 26557797666859 then (if p < 26386079682643 then (if p < 25409470201979 then (if p == 25328598124043 then some 3215539 else none) else (if p == 25409470201979 then some 2974997 else none)) else (if p < 26487998558291 then (if p == 26386079682643 then some 209917 else none) else (if p == 26487998558291 then some 187361 else none))) else (if p < 27379311673331 then (if p < 26589529585103 then (if p == 26557797666859 then some 498331 else none) else (if p == 26589529585103 then some 3337979 else none)) else (if p < 27475251498971 then (if p == 27379311673331 then some 4907173 else none) else (if p < 27809833549787 then (if p == 27475251498971 then some 4295531 else none) else (if p == 27809833549787 then some 624007 else none)))))) else (if p < 30092192715251 then (if p < 28836060596687 then (if p < 28673530036211 then (if p < 28609403748337 then (if p == 28066765290457 then some 377459 else none) else (if p == 28609403748337 then some 214351 else none)) else (if p < 28698643464991 then (if p == 28673530036211 then some 634649 else none) else (if p == 28698643464991 then some 926533 else none))) else (if p < 29308410789863 then (if p < 29279377596713 then (if p == 28836060596687 then some 3399001 else none) else (if p == 29279377596713 then some 1217207 else none)) else (if p < 29341018288121 then (if p == 29308410789863 then some 962177 else none) else (if p < 29683161759707 then (if p == 29341018288121 then some 261823 else none) else (if p == 29683161759707 then some 837817 else none))))) else (if p < 30969565762529 then (if p < 30306055504877 then (if p < 30093619298297 then (if p == 30092192715251 then some 541817 else none) else (if p == 30093619298297 then some 3585293 else none)) else (if p < 30735322054643 then (if p == 30306055504877 then some 3462247 else none) else (if p == 30735322054643 then some 276637 else none))) else (if p < 31248435438553 then (if p < 30972269095177 then (if p == 30969565762529 then some 338909 else none) else (if p == 30972269095177 then some 204623 else none)) else (if p < 32160469745177 then (if p == 31248435438553 then some 1143893 else none) else (if p < 32853651295477 then (if p == 32160469745177 then some 384437 else none) else (if p == 32853651295477 then some 2001163 else none))))))) else (if p < 36587969972761 then (if p < 33666101141641 then (if p < 33256061796343 then (if p < 33065679838019 then (if p < 33054068310007 then (if p == 32936420179951 then some 3421091 else none) else (if p == 33054068310007 then some 2361803 else none)) else (if p < 33237614837729 then (if p == 33065679838019 then some 936737 else none) else (if p == 33237614837729 then some 518893 else none))) else (if p < 33462195167417 then (if p < 33334635790303 then (if p == 33256061796343 then some 3284767 else none) else (if p == 33334635790303 then some 5084129 else none)) else (if p < 33529937391583 then (if p == 33462195167417 then some 365527 else none) else (if p == 33529937391583 then some 1231721 else none)))) else (if p < 35182219886543 then (if p < 34146059693419 then (if p < 33755385681859 then (if p == 33666101141641 then some 1041529 else none) else (if p == 33755385681859 then some 4007149 else none)) else (if p < 34172061150041 then (if p == 34146059693419 then some 1444477 else none) else (if p == 34172061150041 then some 740897 else none))) else (if p < 35834153549767 then (if p < 35313221103613 then (if p == 35182219886543 then some 2175559 else none) else (if p == 35313221103613 then some 562493 else none)) else (if p < 35909409518557 then (if p == 35834153549767 then some 485263 else none) else (if p < 36153685123027 then (if p == 35909409518557 then some 979337 else none) else (if p == 36153685123027 then some 689803 else none)))))) else (if p < 39859793729491 then (if p < 37722171506093 then (if p < 37099557118693 then (if p < 37079350247417 then (if p == 36587969972761 then some 307537 else none) else (if p == 37079350247417 then some 1875173 else none)) else (if p < 37608934147571 then (if p == 37099557118693 then some 2979623 else none) else (if p == 37608934147571 then some 5973553 else none))) else (if p < 39303870552059 then (if p < 38012380176347 then (if p == 37722171506093 then some 2432671 else none) else (if p == 38012380176347 then some 1495363 else none)) else (if p < 39376182718451 then (if p == 39303870552059 then some 335171 else none) else (if p < 39729760169453 then (if p == 39376182718451 then some 202493 else none) else (if p == 39729760169453 then some 1136623 else none))))) else (if p < 40977757618151 then (if p < 40438358605811 then (if p < 39871497060691 then (if p == 39859793729491 then some 2057609 else none) else (if p == 39871497060691 then some 1155709 else none)) else (if p < 40756415718349 then (if p == 40438358605811 then some 1318727 else none) else (if p == 40756415718349 then some 391393 else none))) else (if p < 41116362419149 then (if p < 40984138055659 then (if p == 40977757618151 then some 660731 else none) else (if p == 40984138055659 then some 1001947 else none)) else (if p < 41217425408149 then (if p == 41116362419149 then some 86783 else none) else (if p < 41593053394939 then (if p == 41217425408149 then some 60761 else none) else (if p == 41593053394939 then some 4325143 else none))))))))))) else (if p < 541702347440113 then (if p < 128244974174153 then (if p < 70135398264823 then (if p < 52956722651087 then (if p < 44530135934957 then (if p < 43097791566773 then (if p < 42540711860741 then (if p < 41849610575827 then (if p < 41830196352019 then (if p == 41593213941739 then some 5675071 else none) else (if p == 41830196352019 then some 5721839 else none)) else (if p < 42418281468833 then (if p == 41849610575827 then some 250037 else none) else (if p == 42418281468833 then some 184559 else none))) else (if p < 42743432985853 then (if p < 42739280109511 then (if p == 42540711860741 then some 270071 else none) else (if p == 42739280109511 then some 419693 else none)) else (if p < 42871782625153 then (if p == 42743432985853 then some 1563097 else none) else (if p == 42871782625153 then some 4002169 else none)))) else (if p < 43960271691977 then (if p < 43479843177971 then (if p < 43208109195211 then (if p == 43097791566773 then some 1093177 else none) else (if p == 43208109195211 then some 1043981 else none)) else (if p < 43483411341263 then (if p == 43479843177971 then some 2098051 else none) else (if p == 43483411341263 then some 1599067 else none))) else (if p < 44005870010353 then (if p < 43977774858179 then (if p == 43960271691977 then some 834469 else none) else (if p == 43977774858179 then some 363947 else none)) else (if p < 44245565576341 then (if p == 44005870010353 then some 2003681 else none) else (if p < 44424182818549 then (if p == 44245565576341 then some 3443519 else none) else (if p == 44424182818549 then some 2371969 else none)))))) else (if p < 48535923121549 then (if p < 47087280486737 then (if p < 45971939581409 then (if p < 45489671024507 then (if p == 44530135934957 then some 660547 else none) else (if p == 45489671024507 then some 2339021 else none)) else (if p < 47008249805729 then (if p == 45971939581409 then some 3381269 else none) else (if p == 47008249805729 then some 3686731 else none))) else (if p < 47699430581177 then (if p < 47199652773841 then (if p == 47087280486737 then some 3128761 else none) else (if p == 47199652773841 then some 1567411 else none)) else (if p < 48025714710653 then (if p == 47699430581177 then some 4467577 else none) else (if p == 48025714710653 then some 342179 else none)))) else (if p < 49610939908081 then (if p < 49286762926069 then (if p < 48903436959737 then (if p == 48535923121549 then some 5082211 else none) else (if p == 48903436959737 then some 466483 else none)) else (if p < 49339634902979 then (if p == 49286762926069 then some 1950367 else none) else (if p == 49339634902979 then some 63599 else none))) else (if p < 50153654525419 then (if p < 49804197494767 then (if p == 49610939908081 then some 202393 else none) else (if p == 49804197494767 then some 2051123 else none)) else (if p < 50686262397053 then (if p == 50153654525419 then some 2889457 else none) else (if p < 52501580087287 then (if p == 50686262397053 then some 6358753 else none) else (if p == 52501580087287 then some 182561 else none))))))) else (if p < 59449501092077 then (if p < 54628216434661 then (if p < 53368440424939 then (if p < 53178791328283 then (if p < 53110146353137 then (if p == 52956722651087 then some 7212791 else none) else (if p == 53110146353137 then some 2399167 else none)) else (if p < 53279379472357 then (if p == 53178791328283 then some 6351937 else none) else (if p == 53279379472357 then some 1968817 else none))) else (if p < 54485940394261 then (if p < 54204551895121 then (if p == 53368440424939 then some 1732447 else none) else (if p == 54204551895121 then some 2502701 else none)) else (if p < 54554567287237 then (if p == 54485940394261 then some 6168949 else none) else (if p == 54554567287237 then some 592793 else none)))) else (if p < 55385993472349 then (if p < 54647016128503 then (if p < 54640032919543 then (if p == 54628216434661 then some 6115147 else none) else (if p == 54640032919543 then some 921779 else none)) else (if p < 55120863375197 then (if p == 54647016128503 then some 1866307 else none) else (if p == 55120863375197 then some 320057 else none))) else (if p < 57714166804181 then (if p < 56263113142253 then (if p == 55385993472349 then some 2243503 else none) else (if p == 56263113142253 then some 185467 else none)) else (if p < 57780895638523 then (if p == 57714166804181 then some 1911673 else none) else (if p < 58656200544241 then (if p == 57780895638523 then some 929741 else none) else (if p == 58656200544241 then some 323377 else none)))))) else (if p < 63416171469257 then (if p < 61821385228231 then (if p < 61018134839293 then (if p < 60881605492691 then (if p == 59449501092077 then some 814381 else none) else (if p == 60881605492691 then some 4981729 else none)) else (if p < 61179323357171 then (if p == 61018134839293 then some 216787 else none) else (if p == 61179323357171 then some 3928973 else none))) else (if p < 61968355549409 then (if p < 61823940790471 then (if p == 61821385228231 then some 1048613 else none) else (if p == 61823940790471 then some 975661 else none)) else (if p < 62664452448217 then (if p == 61968355549409 then some 1325021 else none) else (if p < 63176025145549 then (if p == 62664452448217 then some 832487 else none) else (if p == 63176025145549 then some 1167973 else none))))) else (if p < 67425511386067 then (if p < 63796688094833 then (if p < 63459949945331 then (if p == 63416171469257 then some 644057 else none) else (if p == 63459949945331 then some 584879 else none)) else (if p < 65962392967829 then (if p == 63796688094833 then some 4242137 else none) else (if p == 65962392967829 then some 1553707 else none))) else (if p < 68614119111113 then (if p < 68300717424619 then (if p == 67425511386067 then some 1025623 else none) else (if p == 68300717424619 then some 2114857 else none)) else (if p < 68637467261933 then (if p == 68614119111113 then some 782297 else none) else (if p < 68895835728341 then (if p == 68637467261933 then some 514021 else none) else (if p == 68895835728341 then some 337903 else none)))))))) else (if p < 92358976690147 then (if p < 81677818899637 then (if p < 75450993877991 then (if p < 74638001962963 then (if p < 71028539741473 then (if p < 70624243474567 then (if p == 70135398264823 then some 1000921 else none) else (if p == 70624243474567 then some 933157 else none)) else (if p < 71679248240609 then (if p == 71028539741473 then some 1449121 else none) else (if p == 71679248240609 then some 976103 else none))) else (if p < 75272495075321 then (if p < 75121763544011 then (if p == 74638001962963 then some 656291 else none) else (if p == 75121763544011 then some 697637 else none)) else (if p < 75444181179137 then (if p == 75272495075321 then some 93257 else none) else (if p == 75444181179137 then some 188891 else none)))) else (if p < 78567611959891 then (if p < 77836730427943 then (if p < 75669893058659 then (if p == 75450993877991 then some 6473569 else none) else (if p == 75669893058659 then some 5146517 else none)) else (if p < 78422610433549 then (if p == 77836730427943 then some 5887757 else none) else (if p == 78422610433549 then some 440471 else none))) else (if p < 79633189961701 then (if p < 78751898382323 then (if p == 78567611959891 then some 4737497 else none) else (if p == 78751898382323 then some 618407 else none)) else (if p < 80866728870427 then (if p == 79633189961701 then some 561083 else none) else (if p < 81448959274981 then (if p == 80866728870427 then some 3560027 else none) else (if p == 81448959274981 then some 8910283 else none)))))) else (if p < 85694671749403 then (if p < 83878662101257 then (if p < 82144642662349 then (if p < 81984498604583 then (if p == 81677818899637 then some 5137193 else none) else (if p == 81984498604583 then some 5485541 else none)) else (if p < 82431393606349 then (if p == 82144642662349 then some 5601641 else none) else (if p == 82431393606349 then some 148403 else none))) else (if p < 85314556501381 then (if p < 83900552445907 then (if p == 83878662101257 then some 2045213 else none) else (if p == 83900552445907 then some 1196087 else none)) else (if p < 85378895027149 then (if p == 85314556501381 then some 383281 else none) else (if p == 85378895027149 then some 2221699 else none)))) else (if p < 90808855584893 then (if p < 87193389367277 then (if p < 85751001776101 then (if p == 85694671749403 then some 7689391 else none) else (if p == 85751001776101 then some 2540663 else none)) else (if p < 90799511781337 then (if p == 87193389367277 then some 1736369 else none) else (if p == 90799511781337 then some 1290031 else none))) else (if p < 91534066581497 then (if p < 90986090643463 then (if p == 90808855584893 then some 1783813 else none) else (if p == 90986090643463 then some 1284083 else none)) else (if p < 91877214779377 then (if p == 91534066581497 then some 3318793 else none) else (if p < 91988868923377 then (if p == 91877214779377 then some 225109 else none) else (if p == 91988868923377 then some 2378917 else none))))))) else (if p < 105175159144441 then (if p < 98818953873203 then (if p < 94251482066869 then (if p < 92711682423419 then (if p < 92707994954021 then (if p == 92358976690147 then some 706547 else none) else (if p == 92707994954021 then some 1410859 else none)) else (if p < 94243637191889 then (if p == 92711682423419 then some 1519549 else none) else (if p == 94243637191889 then some 1904087 else none))) else (if p < 96051429421307 then (if p < 95624362430407 then (if p == 94251482066869 then some 5605619 else none) else (if p == 95624362430407 then some 476981 else none)) else (if p < 98089360687091 then (if p == 96051429421307 then some 214759 else none) else (if p == 98089360687091 then some 1477403 else none)))) else (if p < 100541403807737 then (if p < 100030056497143 then (if p < 99149722680551 then (if p == 98818953873203 then some 5803961 else none) else (if p == 99149722680551 then some 5068849 else none)) else (if p < 100439502999457 then (if p == 100030056497143 then some 152183 else none) else (if p == 100439502999457 then some 3104797 else none))) else (if p < 101373480935387 then (if p < 100887181396459 then (if p == 100541403807737 then some 1788551 else none) else (if p == 100887181396459 then some 599153 else none)) else (if p < 104714896244303 then (if p == 101373480935387 then some 4353859 else none) else (if p < 104780654604349 then (if p == 104714896244303 then some 356113 else none) else (if p == 104780654604349 then some 302759 else none)))))) else (if p < 113960888971781 then (if p < 106782521294791 then (if p < 105636810501259 then (if p < 105552310959583 then (if p == 105175159144441 then some 66529 else none) else (if p == 105552310959583 then some 2984263 else none)) else (if p < 106780337111009 then (if p == 105636810501259 then some 2507881 else none) else (if p == 106780337111009 then some 4037797 else none))) else (if p < 109280280576253 then (if p < 108407535255583 then (if p == 106782521294791 then some 7312177 else none) else (if p == 108407535255583 then some 2248331 else none)) else (if p < 111531074285321 then (if p == 109280280576253 then some 344887 else none) else (if p < 112150185980893 then (if p == 111531074285321 then some 1000081 else none) else (if p == 112150185980893 then some 328591 else none))))) else (if p < 118321151302643 then (if p < 116124885778423 then (if p < 114349209235453 then (if p == 113960888971781 then some 5794609 else none) else (if p == 114349209235453 then some 8652781 else none)) else (if p < 117124773154801 then (if p == 116124885778423 then some 4814357 else none) else (if p == 117124773154801 then some 2802979 else none))) else (if p < 121210010044601 then (if p < 118746198836333 then (if p == 118321151302643 then some 10791217 else none) else (if p == 118746198836333 then some 192557 else none)) else (if p < 121906137137143 then (if p == 121210010044601 then some 1310093 else none) else (if p < 128004703692487 then (if p == 121906137137143 then some 821131 else none) else (if p == 128004703692487 then some 2905577 else none))))))))) else (if p < 279241462644733 then (if p < 167654095421419 then (if p < 143431506591701 then (if p < 137127215342573 then (if p < 131959016243149 then (if p < 130893620305379 then (if p < 128549162133527 then (if p == 128244974174153 then some 6024679 else none) else (if p == 128549162133527 then some 2288773 else none)) else (if p < 131940357242839 then (if p == 130893620305379 then some 11416037 else none) else (if p == 131940357242839 then some 940249 else none))) else (if p < 135188373172217 then (if p < 134681897089093 then (if p == 131959016243149 then some 8171479 else none) else (if p == 134681897089093 then some 513533 else none)) else (if p < 136698000963851 then (if p == 135188373172217 then some 583189 else none) else (if p == 136698000963851 then some 461507 else none)))) else (if p < 141268663287793 then (if p < 139261592311321 then (if p < 137899425207763 then (if p == 137127215342573 then some 491339 else none) else (if p == 137899425207763 then some 7845611 else none)) else (if p < 139714409267149 then (if p == 139261592311321 then some 10779179 else none) else (if p == 139714409267149 then some 484543 else none))) else (if p < 141793716375547 then (if p < 141269523340273 then (if p == 141268663287793 then some 293123 else none) else (if p == 141269523340273 then some 190207 else none)) else (if p < 142745888538581 then (if p == 141793716375547 then some 301423 else none) else (if p < 142918926991339 then (if p == 142745888538581 then some 4096931 else none) else (if p == 142918926991339 then some 1408829 else none)))))) else (if p < 157083107430349 then (if p < 147891345925441 then (if p < 147104289613811 then (if p < 143499135336241 then (if p == 143431506591701 then some 3888463 else none) else (if p == 143499135336241 then some 796067 else none)) else (if p < 147794098192327 then (if p == 147104289613811 then some 7794607 else none) else (if p == 147794098192327 then some 1196513 else none))) else (if p < 151603114230209 then (if p < 150325570449401 then (if p == 147891345925441 then some 4427341 else none) else (if p == 150325570449401 then some 10663529 else none)) else (if p < 156068910923767 then (if p == 151603114230209 then some 335429 else none) else (if p == 156068910923767 then some 4494769 else none)))) else (if p < 162350947980511 then (if p < 158268477001703 then (if p < 157723856452051 then (if p == 157083107430349 then some 525001 else none) else (if p == 157723856452051 then some 1048261 else none)) else (if p < 158864155631591 then (if p == 158268477001703 then some 8086769 else none) else (if p == 158864155631591 then some 3168863 else none))) else (if p < 164898401157059 then (if p < 162727400833021 then (if p == 162350947980511 then some 700643 else none) else (if p == 162727400833021 then some 342197 else none)) else (if p < 165426081329137 then (if p == 164898401157059 then some 4185547 else none) else (if p < 167578407024619 then (if p == 165426081329137 then some 1282903 else none) else (if p == 167578407024619 then some 5616217 else none))))))) else (if p < 205463037321161 then (if p < 183791867861977 then (if p < 171013716901831 then (if p < 170044184068063 then (if p < 169764736225481 then (if p == 167654095421419 then some 7604327 else none) else (if p == 169764736225481 then some 785503 else none)) else (if p < 170629158928357 then (if p == 170044184068063 then some 411613 else none) else (if p == 170629158928357 then some 418349 else none))) else (if p < 180251164229623 then (if p < 171522464415691 then (if p == 171013716901831 then some 6169811 else none) else (if p == 171522464415691 then some 1296929 else none)) else (if p < 183054354186611 then (if p == 180251164229623 then some 4129667 else none) else (if p == 183054354186611 then some 402089 else none)))) else (if p < 194953812208627 then (if p < 187992859782457 then (if p < 185190914261233 then (if p == 183791867861977 then some 155731 else none) else (if p == 185190914261233 then some 1822241 else none)) else (if p < 188524758372809 then (if p == 187992859782457 then some 496039 else none) else (if p == 188524758372809 then some 3081751 else none))) else (if p < 200773171004507 then (if p < 198930336954361 then (if p == 194953812208627 then some 908449 else none) else (if p == 198930336954361 then some 13715341 else none)) else (if p < 201184914505703 then (if p == 200773171004507 then some 1444279 else none) else (if p < 203445026663597 then (if p == 201184914505703 then some 12776143 else none) else (if p == 203445026663597 then some 157037 else none)))))) else (if p < 229372944614951 then (if p < 211672899730921 then (if p < 209285166399367 then (if p < 208653688766461 then (if p == 205463037321161 then some 13119641 else none) else (if p == 208653688766461 then some 1282703 else none)) else (if p < 210297174129661 then (if p == 209285166399367 then some 609533 else none) else (if p == 210297174129661 then some 4144247 else none))) else (if p < 221538422964349 then (if p < 213139396231123 then (if p == 211672899730921 then some 4281863 else none) else (if p == 213139396231123 then some 2159881 else none)) else (if p < 224961033733673 then (if p == 221538422964349 then some 1670399 else none) else (if p < 226360186896653 then (if p == 224961033733673 then some 1333901 else none) else (if p == 226360186896653 then some 793789 else none))))) else (if p < 248094490771441 then (if p < 238296233447387 then (if p < 230261785624543 then (if p == 229372944614951 then some 14813411 else none) else (if p == 230261785624543 then some 1164599 else none)) else (if p < 241831405061149 then (if p == 238296233447387 then some 10689979 else none) else (if p == 241831405061149 then some 78173 else none))) else (if p < 261280993001453 then (if p < 253182442521241 then (if p == 248094490771441 then some 6375769 else none) else (if p == 253182442521241 then some 577271 else none)) else (if p < 269281126072939 then (if p == 261280993001453 then some 492763 else none) else (if p < 274581531279917 then (if p == 269281126072939 then some 1190753 else none) else (if p == 274581531279917 then some 12984487 else none)))))))) else (if p < 401595473068007 then (if p < 342983832681767 then (if p < 312001148749267 then (if p < 289235614800437 then (if p < 281498125926349 then (if p < 279273747840991 then (if p == 279241462644733 then some 15040651 else none) else (if p == 279273747840991 then some 5149013 else none)) else (if p < 284736576683761 then (if p == 281498125926349 then some 1979723 else none) else (if p == 284736576683761 then some 1644229 else none))) else (if p < 300129746681813 then (if p < 293519592062951 then (if p == 289235614800437 then some 3742877 else none) else (if p == 293519592062951 then some 2729917 else none)) else (if p < 302218593632213 then (if p == 300129746681813 then some 1041169 else none) else (if p == 302218593632213 then some 415643 else none)))) else (if p < 315581780103143 then (if p < 315277901037511 then (if p < 315007678021583 then (if p == 312001148749267 then some 4120981 else none) else (if p == 315007678021583 then some 14168983 else none)) else (if p < 315422650138567 then (if p == 315277901037511 then some 1589633 else none) else (if p == 315422650138567 then some 6874607 else none))) else (if p < 322899801800671 then (if p < 316658421858301 then (if p == 315581780103143 then some 12834313 else none) else (if p == 316658421858301 then some 2524979 else none)) else (if p < 334210413884713 then (if p == 322899801800671 then some 5406917 else none) else (if p < 336801661714393 then (if p == 334210413884713 then some 1887409 else none) else (if p == 336801661714393 then some 5772997 else none)))))) else (if p < 366546794041301 then (if p < 351914654751701 then (if p < 350704557359077 then (if p < 350065463894821 then (if p == 342983832681767 then some 9180751 else none) else (if p == 350065463894821 then some 3076153 else none)) else (if p < 351757820175329 then (if p == 350704557359077 then some 7315621 else none) else (if p == 351757820175329 then some 301759 else none))) else (if p < 359660989186003 then (if p < 353218110341059 then (if p == 351914654751701 then some 5943701 else none) else (if p == 353218110341059 then some 2494391 else none)) else (if p < 363173828973673 then (if p == 359660989186003 then some 1261171 else none) else (if p < 366246246940657 then (if p == 363173828973673 then some 6425239 else none) else (if p == 366246246940657 then some 3359383 else none))))) else (if p < 380262745079573 then (if p < 370683029807047 then (if p < 369292643356657 then (if p == 366546794041301 then some 278437 else none) else (if p == 369292643356657 then some 753979 else none)) else (if p < 370788821630933 then (if p == 370683029807047 then some 8240873 else none) else (if p == 370788821630933 then some 505523 else none))) else (if p < 393713032888289 then (if p < 383448774605593 then (if p == 380262745079573 then some 7176121 else none) else (if p == 383448774605593 then some 2465621 else none)) else (if p < 395844201152497 then (if p == 393713032888289 then some 396581 else none) else (if p < 396603721675751 then (if p == 395844201152497 then some 10794691 else none) else (if p == 396603721675751 then some 971767 else none))))))) else (if p < 466120361262553 then (if p < 425456111930819 then (if p < 413441117640521 then (if p < 404033366815339 then (if p < 402421255766003 then (if p == 401595473068007 then some 14064643 else none) else (if p == 402421255766003 then some 15010069 else none)) else (if p < 406766429207539 then (if p == 404033366815339 then some 2425337 else none) else (if p == 406766429207539 then some 12930461 else none))) else (if p < 420543525120883 then (if p < 417984895516627 then (if p == 413441117640521 then some 1329619 else none) else (if p == 417984895516627 then some 5489221 else none)) else (if p < 423802125878771 then (if p == 420543525120883 then some 8193131 else none) else (if p == 423802125878771 then some 583249 else none)))) else (if p < 439935115788197 then (if p < 435469416112141 then (if p < 428551710801859 then (if p == 425456111930819 then some 11455669 else none) else (if p == 428551710801859 then some 10789453 else none)) else (if p < 437124591517693 then (if p == 435469416112141 then some 216259 else none) else (if p == 437124591517693 then some 6760991 else none))) else (if p < 444715851142441 then (if p < 441581358142849 then (if p == 439935115788197 then some 13576789 else none) else (if p == 441581358142849 then some 813991 else none)) else (if p < 445560544666777 then (if p == 444715851142441 then some 263611 else none) else (if p < 461504509672177 then (if p == 445560544666777 then some 796571 else none) else (if p == 461504509672177 then some 10886419 else none)))))) else (if p < 501994341335009 then (if p < 488119715049047 then (if p < 476907866794277 then (if p < 475142768361433 then (if p == 466120361262553 then some 10995407 else none) else (if p == 475142768361433 then some 1610639 else none)) else (if p < 479099668627417 then (if p == 476907866794277 then some 266027 else none) else (if p == 479099668627417 then some 20633401 else none))) else (if p < 489941228126183 then (if p < 488731520042737 then (if p == 488119715049047 then some 11727403 else none) else (if p == 488731520042737 then some 3422987 else none)) else (if p < 491434368958451 then (if p == 489941228126183 then some 9242239 else none) else (if p < 492461654631701 then (if p == 491434368958451 then some 1143113 else none) else (if p == 492461654631701 then some 2936821 else none))))) else (if p < 525243376859941 then (if p < 514865013648341 then (if p < 508922298061817 then (if p == 501994341335009 then some 866443 else none) else (if p == 508922298061817 then some 3604621 else none)) else (if p < 515911469590483 then (if p == 514865013648341 then some 4616119 else none) else (if p == 515911469590483 then some 16851047 else none))) else (if p < 526907465527253 then (if p < 525789896131459 then (if p == 525243376859941 then some 22131269 else none) else (if p == 525789896131459 then some 1263299 else none)) else (if p < 532586967320113 then (if p == 526907465527253 then some 4730707 else none) else (if p < 540409787730803 then (if p == 532586967320113 then some 11106281 else none) else (if p == 540409787730803 then some 2687329 else none)))))))))) else (if p < 3417275417493461 then (if p < 1252625265721337 then (if p < 804839365807097 then (if p < 676050098136031 then (if p < 606533046800609 then (if p < 575877804980921 then (if p < 547059827031881 then (if p < 545916799922957 then (if p == 541702347440113 then some 1983503 else none) else (if p == 545916799922957 then some 166603 else none)) else (if p < 566204424931819 then (if p == 547059827031881 then some 15511291 else none) else (if p == 566204424931819 then some 1862023 else none))) else (if p < 597198444527603 then (if p < 579054151401433 then (if p == 575877804980921 then some 9506881 else none) else (if p == 579054151401433 then some 13663457 else none)) else (if p < 600951912950777 then (if p == 597198444527603 then some 901451 else none) else (if p == 600951912950777 then some 733591 else none)))) else (if p < 635703188818157 then (if p < 630892115122937 then (if p < 607674252100837 then (if p == 606533046800609 then some 387839 else none) else (if p == 607674252100837 then some 915589 else none)) else (if p < 630893920124903 then (if p == 630892115122937 then some 7106003 else none) else (if p == 630893920124903 then some 12590329 else none))) else (if p < 670619454684259 then (if p < 647454567432143 then (if p == 635703188818157 then some 3699139 else none) else (if p == 647454567432143 then some 195787 else none)) else (if p < 671110579622617 then (if p == 670619454684259 then some 166351 else none) else (if p < 671249821597651 then (if p == 671110579622617 then some 9788951 else none) else (if p == 671249821597651 then some 13413593 else none)))))) else (if p < 709970326196191 then (if p < 686499976049621 then (if p < 683896232476663 then (if p < 678671502513847 then (if p == 676050098136031 then some 1016881 else none) else (if p == 678671502513847 then some 1037437 else none)) else (if p < 685641060016091 then (if p == 683896232476663 then some 6056209 else none) else (if p == 685641060016091 then some 24572411 else none))) else (if p < 697921674582653 then (if p < 695690114629583 then (if p == 686499976049621 then some 8857217 else none) else (if p == 695690114629583 then some 1855697 else none)) else (if p < 706453400386241 then (if p == 697921674582653 then some 111779 else none) else (if p == 706453400386241 then some 205963 else none)))) else (if p < 738865978540003 then (if p < 732272532651983 then (if p < 725717313527411 then (if p == 709970326196191 then some 513041 else none) else (if p == 725717313527411 then some 585643 else none)) else (if p < 736105854926833 then (if p == 732272532651983 then some 332221 else none) else (if p == 736105854926833 then some 10292567 else none))) else (if p < 795917854507001 then (if p < 778102218114313 then (if p == 738865978540003 then some 378533 else none) else (if p == 778102218114313 then some 492641 else none)) else (if p < 797726222802473 then (if p == 795917854507001 then some 362339 else none) else (if p < 799961139970033 then (if p == 797726222802473 then some 349411 else none) else (if p == 799961139970033 then some 340477 else none))))))) else (if p < 932384195387347 then (if p < 854209501335833 then (if p < 841192967224573 then (if p < 831918790672351 then (if p < 817261876249549 then (if p == 804839365807097 then some 16058533 else none) else (if p == 817261876249549 then some 1156039 else none)) else (if p < 838377615769549 then (if p == 831918790672351 then some 6386363 else none) else (if p == 838377615769549 then some 1934147 else none))) else (if p < 844321850392567 then (if p < 844263869841383 then (if p == 841192967224573 then some 1551919 else none) else (if p == 844263869841383 then some 899179 else none)) else (if p < 853219323457493 then (if p == 844321850392567 then some 25967867 else none) else (if p == 853219323457493 then some 11262271 else none)))) else (if p < 898334340108787 then (if p < 869612643286979 then (if p < 854764713410539 then (if p == 854209501335833 then some 2578759 else none) else (if p == 854764713410539 then some 4294439 else none)) else (if p < 874349760301447 then (if p == 869612643286979 then some 25034173 else none) else (if p == 874349760301447 then some 889481 else none))) else (if p < 905817410830327 then (if p < 899958853599217 then (if p == 898334340108787 then some 4720697 else none) else (if p == 899958853599217 then some 19539677 else none)) else (if p < 925271629692913 then (if p == 905817410830327 then some 479489 else none) else (if p < 929735352957361 then (if p == 925271629692913 then some 3887963 else none) else (if p == 929735352957361 then some 15336511 else none)))))) else (if p < 1079089379247101 then (if p < 1003991555109089 then (if p < 959777269043149 then (if p < 947631067792537 then (if p == 932384195387347 then some 632089 else none) else (if p == 947631067792537 then some 1044371 else none)) else (if p < 989621971910641 then (if p == 959777269043149 then some 422203 else none) else (if p == 989621971910641 then some 1353881 else none))) else (if p < 1059505314696929 then (if p < 1025836246035443 then (if p == 1003991555109089 then some 2686949 else none) else (if p == 1025836246035443 then some 13806833 else none)) else (if p < 1072986210697207 then (if p == 1059505314696929 then some 3547013 else none) else (if p < 1074947752474693 then (if p == 1072986210697207 then some 1405171 else none) else (if p == 1074947752474693 then some 221087 else none))))) else (if p < 1141985299675819 then (if p < 1126569776435149 then (if p < 1092802805762539 then (if p == 1079089379247101 then some 20190847 else none) else (if p == 1092802805762539 then some 8043323 else none)) else (if p < 1131293427082993 then (if p == 1126569776435149 then some 1099717 else none) else (if p == 1131293427082993 then some 131449 else none))) else (if p < 1151523786428129 then (if p < 1142586926714059 then (if p == 1141985299675819 then some 6036713 else none) else (if p == 1142586926714059 then some 349403 else none)) else (if p < 1189029292356821 then (if p == 1151523786428129 then some 16337369 else none) else (if p < 1211979636670427 then (if p == 1189029292356821 then some 382061 else none) else (if p == 1211979636670427 then some 838909 else none)))))))) else (if p < 2251517285914783 then (if p < 1682390228402167 then (if p < 1407651527872841 then (if p < 1311363366915047 then (if p < 1266378086535161 then (if p < 1263336450686951 then (if p == 1252625265721337 then some 6595241 else none) else (if p == 1263336450686951 then some 21002767 else none)) else (if p < 1279311838707673 then (if p == 1266378086535161 then some 1437097 else none) else (if p == 1279311838707673 then some 215797 else none))) else (if p < 1357678248984557 then (if p < 1327979552391133 then (if p == 1311363366915047 then some 1207307 else none) else (if p == 1327979552391133 then some 15978121 else none)) else (if p < 1369341164028653 then (if p == 1357678248984557 then some 991871 else none) else (if p == 1369341164028653 then some 12482989 else none)))) else (if p < 1494923457216823 then (if p < 1455679312321517 then (if p < 1412687305277419 then (if p == 1407651527872841 then some 528163 else none) else (if p == 1412687305277419 then some 3443159 else none)) else (if p < 1477469286694897 then (if p == 1455679312321517 then some 30979601 else none) else (if p == 1477469286694897 then some 356959 else none))) else (if p < 1583827743449101 then (if p < 1574021020412921 then (if p == 1494923457216823 then some 1783447 else none) else (if p == 1574021020412921 then some 101719 else none)) else (if p < 1606373801558003 then (if p == 1583827743449101 then some 535751 else none) else (if p < 1682201138528201 then (if p == 1606373801558003 then some 549323 else none) else (if p == 1682201138528201 then some 6839369 else none)))))) else (if p < 1956208332785801 then (if p < 1842772898212601 then (if p < 1712977949513729 then (if p < 1701423165210611 then (if p == 1682390228402167 then some 6832003 else none) else (if p == 1701423165210611 then some 668111 else none)) else (if p < 1822640549601259 then (if p == 1712977949513729 then some 23760571 else none) else (if p == 1822640549601259 then some 696809 else none))) else (if p < 1877722112938993 then (if p < 1874794662199247 then (if p == 1842772898212601 then some 1466911 else none) else (if p == 1874794662199247 then some 13426117 else none)) else (if p < 1892611541434343 then (if p == 1877722112938993 then some 781589 else none) else (if p < 1902096311857549 then (if p == 1892611541434343 then some 271067 else none) else (if p == 1902096311857549 then some 1568563 else none))))) else (if p < 2094137518234219 then (if p < 2002625354391019 then (if p < 1959494107333583 then (if p == 1956208332785801 then some 334513 else none) else (if p == 1959494107333583 then some 3890417 else none)) else (if p < 2007983110218179 then (if p == 2002625354391019 then some 37711591 else none) else (if p == 2007983110218179 then some 8799509 else none))) else (if p < 2105564767191019 then (if p < 2102971741296619 then (if p == 2094137518234219 then some 2018827 else none) else (if p == 2102971741296619 then some 2182451 else none)) else (if p < 2127168388792289 then (if p == 2105564767191019 then some 12425729 else none) else (if p < 2222645199743461 then (if p == 2127168388792289 then some 10912007 else none) else (if p == 2222645199743461 then some 282493 else none))))))) else (if p < 2622747549106163 then (if p < 2512965021881063 then (if p < 2399885565579221 then (if p < 2302617824788459 then (if p < 2268701633935339 then (if p == 2251517285914783 then some 565937 else none) else (if p == 2268701633935339 then some 18597889 else none)) else (if p < 2318925074380939 then (if p == 2302617824788459 then some 774901 else none) else (if p == 2318925074380939 then some 1159597 else none))) else (if p < 2414137073651657 then (if p < 2402986956897001 then (if p == 2399885565579221 then some 432121 else none) else (if p == 2402986956897001 then some 3880817 else none)) else (if p < 2457023434227871 then (if p == 2414137073651657 then some 191579 else none) else (if p == 2457023434227871 then some 16002221 else none)))) else (if p < 2532961928871911 then (if p < 2524203819466607 then (if p < 2520073439680487 then (if p == 2512965021881063 then some 174943 else none) else (if p == 2520073439680487 then some 6697841 else none)) else (if p < 2524719391804391 then (if p == 2524203819466607 then some 10890977 else none) else (if p == 2524719391804391 then some 580549 else none))) else (if p < 2587874333016031 then (if p < 2543260779069193 then (if p == 2532961928871911 then some 741721 else none) else (if p == 2543260779069193 then some 7517789 else none)) else (if p < 2612510485229881 then (if p == 2587874333016031 then some 910171 else none) else (if p < 2616116050129441 then (if p == 2612510485229881 then some 6488791 else none) else (if p == 2616116050129441 then some 6982957 else none)))))) else (if p < 3166005614346209 then (if p < 2842507014045641 then (if p < 2763141389746151 then (if p < 2742723908335687 then (if p == 2622747549106163 then some 30257077 else none) else (if p == 2742723908335687 then some 81761 else none)) else (if p < 2791776156844013 then (if p == 2763141389746151 then some 6195899 else none) else (if p == 2791776156844013 then some 43560967 else none))) else (if p < 2944423419707377 then (if p < 2932374349599701 then (if p == 2842507014045641 then some 3195791 else none) else (if p == 2932374349599701 then some 978217 else none)) else (if p < 2987640088502609 then (if p == 2944423419707377 then some 593321 else none) else (if p < 3003938031586529 then (if p == 2987640088502609 then some 10207991 else none) else (if p == 3003938031586529 then some 488827 else none))))) else (if p < 3351284970971087 then (if p < 3218958632091623 then (if p < 3169304877720263 then (if p == 3166005614346209 then some 27101089 else none) else (if p == 3169304877720263 then some 21911 else none)) else (if p < 3272956619051149 then (if p == 3218958632091623 then some 37118033 else none) else (if p == 3272956619051149 then some 37111523 else none))) else (if p < 3363577778737853 then (if p < 3351285073944761 then (if p == 3351284970971087 then some 300191 else none) else (if p == 3351285073944761 then some 33871457 else none)) else (if p < 3400431960899557 then (if p == 3363577778737853 then some 619573 else none) else (if p < 3409559544659953 then (if p == 3400431960899557 then some 6898097 else none) else (if p == 3409559544659953 then some 23095883 else none))))))))) else (if p < 23291146360792601 then (if p < 8022021525471193 then (if p < 5464686001884049 then (if p < 4374973867098073 then (if p < 3656975606874103 then (if p < 3558974682353621 then (if p < 3428404885585859 then (if p == 3417275417493461 then some 643031 else none) else (if p == 3428404885585859 then some 2041469 else none)) else (if p < 3580002818326483 then (if p == 3558974682353621 then some 1206259 else none) else (if p == 3580002818326483 then some 11446361 else none))) else (if p < 3780110159520731 then (if p < 3657177138589409 then (if p == 3656975606874103 then some 193013 else none) else (if p == 3657177138589409 then some 2726299 else none)) else (if p < 3799904933117933 then (if p == 3780110159520731 then some 9635449 else none) else (if p == 3799904933117933 then some 11905679 else none)))) else (if p < 5025944423080103 then (if p < 4421686011101141 then (if p < 4393639822491593 then (if p == 4374973867098073 then some 779329 else none) else (if p == 4393639822491593 then some 6561011 else none)) else (if p < 4643474901041107 then (if p == 4421686011101141 then some 17863093 else none) else (if p == 4643474901041107 then some 5103379 else none))) else (if p < 5105204286455771 then (if p < 5065512346140647 then (if p == 5025944423080103 then some 18251771 else none) else (if p == 5065512346140647 then some 38601601 else none)) else (if p < 5219777693217767 then (if p == 5105204286455771 then some 5693549 else none) else (if p < 5253878404612081 then (if p == 5219777693217767 then some 2042627 else none) else (if p == 5253878404612081 then some 7081337 else none)))))) else (if p < 6434263000989671 then (if p < 5606125621018597 then (if p < 5530594298126923 then (if p < 5488751570059237 then (if p == 5464686001884049 then some 1373041 else none) else (if p == 5488751570059237 then some 22079579 else none)) else (if p < 5576928165204871 then (if p == 5530594298126923 then some 11541287 else none) else (if p == 5576928165204871 then some 9395513 else none))) else (if p < 6120465835746247 then (if p < 5901877770183881 then (if p == 5606125621018597 then some 82913 else none) else (if p == 5901877770183881 then some 2496469 else none)) else (if p < 6381454959377219 then (if p == 6120465835746247 then some 741883 else none) else (if p == 6381454959377219 then some 258389 else none)))) else (if p < 6993993464283103 then (if p < 6754568364827897 then (if p < 6532041241682129 then (if p == 6434263000989671 then some 128111 else none) else (if p == 6532041241682129 then some 4827553 else none)) else (if p < 6916383041165077 then (if p == 6754568364827897 then some 30868183 else none) else (if p == 6916383041165077 then some 25826807 else none))) else (if p < 7563254646691819 then (if p < 7537536217787867 then (if p == 6993993464283103 then some 73714237 else none) else (if p == 7537536217787867 then some 1437641 else none)) else (if p < 7912720657327537 then (if p == 7563254646691819 then some 5551831 else none) else (if p < 7980441970575089 then (if p == 7912720657327537 then some 757181 else none) else (if p == 7980441970575089 then some 27322649 else none))))))) else (if p < 14790510872956657 then (if p < 10410256622419943 then (if p < 9007128387715063 then (if p < 8132354248988183 then (if p < 8042828751237089 then (if p == 8022021525471193 then some 5880437 else none) else (if p == 8042828751237089 then some 1687969 else none)) else (if p < 8201410374008783 then (if p == 8132354248988183 then some 3768181 else none) else (if p == 8201410374008783 then some 19914523 else none))) else (if p < 9212544266185171 then (if p < 9144857738354981 then (if p == 9007128387715063 then some 24700649 else none) else (if p == 9144857738354981 then some 7793371 else none)) else (if p < 9487289512493011 then (if p == 9212544266185171 then some 24261509 else none) else (if p == 9487289512493011 then some 3161647 else none)))) else (if p < 11344881970037729 then (if p < 10941196540637729 then (if p < 10843138998650911 then (if p == 10410256622419943 then some 7898879 else none) else (if p == 10843138998650911 then some 5986559 else none)) else (if p < 10986027033296881 then (if p == 10941196540637729 then some 5427473 else none) else (if p == 10986027033296881 then some 26405059 else none))) else (if p < 13064082483364259 then (if p < 11699036780175793 then (if p == 11344881970037729 then some 1819603 else none) else (if p == 11699036780175793 then some 27350957 else none)) else (if p < 13638342224582641 then (if p == 13064082483364259 then some 49520399 else none) else (if p < 13989361318100983 then (if p == 13638342224582641 then some 659353 else none) else (if p == 13989361318100983 then some 8143907 else none)))))) else (if p < 18012057232801783 then (if p < 15960883941150179 then (if p < 15199604449738727 then (if p < 14889027328445623 then (if p == 14790510872956657 then some 306133 else none) else (if p == 14889027328445623 then some 8136343 else none)) else (if p < 15762444614081521 then (if p == 15199604449738727 then some 22088777 else none) else (if p == 15762444614081521 then some 10256089 else none))) else (if p < 17337099338615753 then (if p < 16456390230933467 then (if p == 15960883941150179 then some 109813733 else none) else (if p == 16456390230933467 then some 17379827 else none)) else (if p < 17661503424956593 then (if p == 17337099338615753 then some 8878049 else none) else (if p < 17870388247725553 then (if p == 17661503424956593 then some 86945891 else none) else (if p == 17870388247725553 then some 78848989 else none))))) else (if p < 19959427464609767 then (if p < 18503915597384491 then (if p < 18151811152060367 then (if p == 18012057232801783 then some 25019681 else none) else (if p == 18151811152060367 then some 457661 else none)) else (if p < 18762647797235687 then (if p == 18503915597384491 then some 1346881 else none) else (if p == 18762647797235687 then some 4639073 else none))) else (if p < 20190173167091687 then (if p < 20188528716546041 then (if p == 19959427464609767 then some 2000989 else none) else (if p == 20188528716546041 then some 6089371 else none)) else (if p < 21872687597682661 then (if p == 20190173167091687 then some 1015967 else none) else (if p < 21941812189986791 then (if p == 21872687597682661 then some 743111 else none) else (if p == 21941812189986791 then some 508919 else none)))))))) else (if p < 108109343361851347 then (if p < 49146520863244243 then (if p < 35886957621935071 then (if p < 29985823919177713 then (if p < 26125104852298819 then (if p < 23380015242141671 then (if p == 23291146360792601 then some 29234831 else none) else (if p == 23380015242141671 then some 14721521 else none)) else (if p < 26807193198133223 then (if p == 26125104852298819 then some 89392067 else none) else (if p == 26807193198133223 then some 1462337 else none))) else (if p < 34267296851574781 then (if p < 32193636036771809 then (if p == 29985823919177713 then some 65013449 else none) else (if p == 32193636036771809 then some 41815391 else none)) else (if p < 35742924264177631 then (if p == 34267296851574781 then some 5003429 else none) else (if p == 35742924264177631 then some 315437 else none)))) else (if p < 40387261111466483 then (if p < 40110983246317007 then (if p < 38032742244745691 then (if p == 35886957621935071 then some 2345509 else none) else (if p == 38032742244745691 then some 1805081 else none)) else (if p < 40376953189957583 then (if p == 40110983246317007 then some 9978817 else none) else (if p == 40376953189957583 then some 31191467 else none))) else (if p < 43434983074824167 then (if p < 42763349073125753 then (if p == 40387261111466483 then some 52121 else none) else (if p == 42763349073125753 then some 28957021 else none)) else (if p < 46811614122541031 then (if p == 43434983074824167 then some 51011981 else none) else (if p < 48794697157574617 then (if p == 46811614122541031 then some 2602333 else none) else (if p == 48794697157574617 then some 8648239 else none)))))) else (if p < 74297299223707603 then (if p < 54042664027079417 then (if p < 53611164743176661 then (if p < 51476992616497127 then (if p == 49146520863244243 then some 19742059 else none) else (if p == 51476992616497127 then some 214824329 else none)) else (if p < 54022306820522023 then (if p == 53611164743176661 then some 439973 else none) else (if p == 54022306820522023 then some 14197999 else none))) else (if p < 55654582197354463 then (if p < 54042665637669881 then (if p == 54042664027079417 then some 511633 else none) else (if p == 54042665637669881 then some 80059303 else none)) else (if p < 61635406935883727 then (if p == 55654582197354463 then some 951637 else none) else (if p < 67017951034734659 then (if p == 61635406935883727 then some 793159 else none) else (if p == 67017951034734659 then some 64232459 else none))))) else (if p < 90489548072550349 then (if p < 80130373815631847 then (if p < 76011220380942293 then (if p == 74297299223707603 then some 2711783 else none) else (if p == 76011220380942293 then some 7840561 else none)) else (if p < 81042723565754323 then (if p == 80130373815631847 then some 2012519 else none) else (if p == 81042723565754323 then some 191733823 else none))) else (if p < 102395025868484593 then (if p < 94338542608580581 then (if p == 90489548072550349 then some 6811741 else none) else (if p == 94338542608580581 then some 266099741 else none)) else (if p < 103811287153852391 then (if p == 102395025868484593 then some 123679957 else none) else (if p < 108085331275339763 then (if p == 103811287153852391 then some 1547213 else none) else (if p == 108085331275339763 then some 349871 else none))))))) else (if p < 445490050688352247 then (if p < 207074177902235729 then (if p < 166963746592260083 then (if p < 147421831857070019 then (if p < 117071814834267877 then (if p == 108109343361851347 then some 1809673 else none) else (if p == 117071814834267877 then some 1673713 else none)) else (if p < 160731007794720731 then (if p == 147421831857070019 then some 2949887 else none) else (if p == 160731007794720731 then some 1629367 else none))) else (if p < 181659792147889697 then (if p < 179225766652660657 then (if p == 166963746592260083 then some 4096879 else none) else (if p == 179225766652660657 then some 9248539 else none)) else (if p < 196609884509175763 then (if p == 181659792147889697 then some 534857 else none) else (if p == 196609884509175763 then some 11492219 else none)))) else (if p < 332847852354941221 then (if p < 260610131452096493 then (if p < 208162886538362429 then (if p == 207074177902235729 then some 9375203 else none) else (if p == 208162886538362429 then some 282661 else none)) else (if p < 324216648468732653 then (if p == 260610131452096493 then some 82006361 else none) else (if p == 324216648468732653 then some 1020667 else none))) else (if p < 373950477595834963 then (if p < 347480175269461991 then (if p == 332847852354941221 then some 249664099 else none) else (if p == 347480175269461991 then some 25259483 else none)) else (if p < 376839350702768113 then (if p == 373950477595834963 then some 178939 else none) else (if p < 429249284118937549 then (if p == 376839350702768113 then some 11515079 else none) else (if p == 429249284118937549 then some 52241953 else none)))))) else (if p < 1736137540387209191 then (if p < 723384928766907019 then (if p < 618117802242342893 then (if p < 504398212618252231 then (if p == 445490050688352247 then some 7096399 else none) else (if p == 504398212618252231 then some 5126183 else none)) else (if p < 668235076032528371 then (if p == 618117802242342893 then some 36215371 else none) else (if p == 668235076032528371 then some 27049511 else none))) else (if p < 1236235604484685787 then (if p < 864577729249953743 then (if p == 723384928766907019 then some 14696459 else none) else (if p == 864577729249953743 then some 506507957 else none)) else (if p < 1715866548081500327 then (if p == 1236235604484685787 then some 7560367 else none) else (if p < 1722760997887737823 then (if p == 1715866548081500327 then some 102896009 else none) else (if p == 1722760997887737823 then some 27981467 else none))))) else (if p < 85950635113778773991 then (if p < 5143392249431063801 then (if p < 3278595465979445233 then (if p == 1736137540387209191 then some 695243 else none) else (if p == 3278595465979445233 then some 634523 else none)) else (if p < 51695299815769374689 then (if p == 5143392249431063801 then some 51517511 else none) else (if p == 51695299815769374689 then some 56568283 else none))) else (if p < 193388929006002241481 then (if p < 96497892989436166087 then (if p == 85950635113778773991 then some 33547421 else none) else (if p == 96497892989436166087 then some 26304409 else none)) else (if p < 200551481932150472647 then (if p == 193388929006002241481 then some 256814177 else none) else (if p < 214876587784446934979 then (if p == 200551481932150472647 then some 428921531 else none) else (if p == 214876587784446934979 then some 10931183729 else none))))))))))))

def findHint (p : Nat) := baseHint p

def glue : List ℕ → ℕ
  | [] => 0
  | c::cs => c+2^928*glue cs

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

def v0 : Nat := 0x1801c7131f0902e701bd205f1e7f1c07bf122f1402d702028f05fd2301af1a0dbf01ab182f0c6f2c0e1f2bc18b16171205871002af170387122f0e2f063f01e11001f7066714019f2501d20c0f06a917471f08a738dbd71d01971402d7016f2b0a04c7160697082f1b01a71803e71601af1201bf0d2f0e5f1f2703fe0e02c70b05e70b147d08172bf1b31704b704adf51a3f190f1602e702ce0e3f6b14068f1703c70fcb811e02c70b5705bc3d26371c01f71a01f761caeb21272101ff0f4f03cd05cd0a0f041f6b1c5702028f1a02cf11471d141101971e028755cbc5217f0e570a0f022f1803a71d01a71b01b708b6df173f192f0001ff281f1a3f652101e706171f0f1a01c75e240f0b01d71c84ed2067023f227731c5ab22271001df1b0f2b2f021f1627219795217f240f202f224f291718b1130f266701cb85813217241f280f380f
def q0 : List Nat := eval% seedRows 128 0 v0 []
def v1 : Nat := 0x1b1e871a02d70c07f7150ae703852408670b028f170f2a02ef13eed31d01f705951514af07b115270e03ef0be9018d0301e731930c05cf0001a71701af13088f0b129706a31001af0b01ff0801c70d02bf0c12bf14018f185701945a0e03ef004f06019f170bb70301ef0727090ae7120eb707270508c708069811ea1a01a7065f1b02870a03fcf4e502cacaef2290e12414970701f712029f21676192c51f02ef10039f1004df0d08cf0c17066f04a801810e8601e901c5181f01971102af11bd0904a7137f183f02a40603a71e0ebf2005a71705b70e170401b702f61b9887207f0711c70f03bf2a16671a02af0618e712b30417076f1202e214772b0f1f0947140aa70b018f1102f701571401df1904f7131719cae3180cc70b01058702c20a831427125f230a8f0903ef1103ff097f1603a7019b01aa1a08a2018a1401971509a709029f090ad71f4f14038cbf
def q1 : List Nat := eval% seedRows 128 0 v1 []
def v2 : Nat := 0xb41af1102871304df130ae7184fb701ed020297041ebf1e0987167f130df70c05ef1305a7031f0b1be70819d7030aff18b402219f0c1f1201df1e028f1c01df0c04ef028501ce09771001c701a81441bf0a01f70801cf060cdf01a00c05a71309a70e0abf123c871e9e811d07df22ecd7110c871301af134f1001af0a13ef15170f7f0302df02892c01dc05049f1904e71c07870c03ff162dff490403ef06a30d2f17029f060f2bd7cf130aa70109df0102d71209c70102ff5f8e02a824a210670610af12dc09048f0808f10d028f0e019f04a9110f19bc831101bf151f0401c71227cf04570147101f1602ef0ca5125f0a01bf1616ff1302ef0e01b70601d70c13ef0a14a71308c703059707198f01d221d41004a71405970f02d7192c87399da51d0e8f140aaf1502d70c18a7028205ed16a67002a803d30b01f712039701f406018f1003ff0a0f0a1de70b01df0006b70807df0401af0401f7000cf6bf
def q2 : List Nat := eval% seedRows 128 0 v2 []
def v3 : Nat := 0x87f1301e7003aff0313bf299045099d050183af0f0e871111a71e049f08019dc70193084f0d15b71724d70bc8050faf121f111dd7023708670d05ef0a0fb7081f0e01df1635ef0511d717f808cb0901970346d70235af0106f70506b70f05c706d80e08e70d4705f0420703b7140187ff0805f70226df0703a70008ff0e068708038f066f0401b70201af11069f070188f70401f70e04df05c4c925129f08a4092b8f430a08ef03be079d0d0c871a03e71f2f07980213f70f68ff1fefad1305ff061f0c2f0f0387090fa715ac0902bf0d08c7010ce7039d07270a02af1101c4cf1c851c0285048d1225c708019711218701f40521f7110bd104e911029701951407ef0808af0303f71402c701470b0cb70d48d70767000f0a2f0007cf0506bf05119f0a2f0501f71002cf132dbf0d27041f07079f1201a71203d70a11b711921101970b03cf1710af1337107f1510970818bf0022a49f
def q3 : List Nat := eval% seedRows 128 0 v3 []
def v4 : Nat := 0x640306df2b9e08e9620d0d970a37c703018d871214f71419bf0e0eff7903de0001ff050d9f0f06e70289880803b704068f0604d70377070e8f0225ff010287070bbf08fb1304b70a940f0caf150bbf06019f0101f7069a07048f0701af13860f09df1be4df17088f1301cc97138805fe1216c70a09b710371210af0814a701c4010ce70857f70401cf0101f701f50c01af01ae090c970305f7090c9f070acf1213a7120c9f020fef0586170eef160ac70701af084f09508f57dc138821961008ef0606a70c1a9f0004a705cf1deb04e10706ef0703c709258701940105f709018f1104d7020389970408c70801ff0e019704e80a30cf09b587164b870901af0201c70701f70e2d870815b70147c714b80cab0813df0702ef0d0d9717ea05088f09019c8f0e4f030f0403d71401af0d0cff1214971b0114ef0c0403ff01db062f03c504170204b7191aa71740ef100ea70802cf0e06c71229d7115bc7110f870902d71045a29f
def q4 : List Nat := eval% seedRows 128 0 v4 []
def v5 : Nat := 0x205a7101703078f0d940605ff11db0807ff12029f142ce759a2e31209b714d200019f3db90813df0d1f097f06f10701f70401a09701fdc90e371501c70917870801971211ef53dd9b01a2b9b11517970e228f021dc70a35ff0709ff0722f72bf90805f7018b010ce706029f0d03cf08209f0e02f6c71a03809f04d20601cf73d80608d71301f710508f0247ef04370e619701f40425c7027f01bb991fa00424cf0913b70a1acf050ca70c0ba70e02870d13cf0901ef0802af1002b0af0d01af028b0520af04e00d09a70d058f14b1142eb71b0701df05de002f0701f70d03cf0703af0602bf01f6030dcf01ae810e188f04fd0306af0348bf0609df030897030687107eff6ea430bc990f46f70801f770c6077ebf0b9a7910950540c70e01bc97115f1413c70109b7140197190387181e871e03bf02e30502bcaf0801b70a0297041cb70620d71b37ff05821004b72ad90a67111f1332cf09ec070ddf0f1e871303cf0e68870d57bf0102c70673c2ff
def q5 : List Nat := eval% seedRows 128 0 v5 []
def v6 : Nat := 0xff00909bf14e21209cf48ba1d890c0cf70409bf0d79bf10028087170f01019f0438cf052f087709a78d1204e70404d70601a4b703018f0202f70001df02ca0f83022fa70850ff101be710688f016700028f1aa00d0ce7163c870601f70c3df70620a70a01af21b7ef1701f70d01cfdf12e103e7820a03e7b70f08871237971040f724f8a524028f019fddeb2242b70604c2b72ed20c13a70102af060cff08288f1901f712079703f8b8f3196de702b8001faf017f1047cf0b670e1b97014cbf0fa900028f0601c71418ff0f7f0643970d01cfef081f07078f0350af57f307e9001d8772ab0a37006ed70201f739983601c58d0cf201980252f716c3af17159f1701970b1ed70209cf0412ef0211c7033da709029f0603d7ff0c01df041abf0ed5101bcf0745c70c20f705f90c02ef0804b70b03ef0807b707338f01088f010bcf0903a70106df0a04cf141baf0803cac703309713268f0606ff0813c70c20d70501af0202d70745ff087f140dc70f0f9f018fb00b01870303e70601c1b1ef
def q6 : List Nat := eval% seedRows 128 0 v6 []
def v7 : Nat := 0x204af11489f0181910102a7044faf1105d720be13f00b2fd722dfaf131a971590081fef0201a701149f12049f23a1830f04f731ed19e60646ef0706afaf3999060183870e20ff04b20c670e0ebf1137df0503ff0e8dc51103ff1147bf2bd80d03ff0d10f70c1cf70502b8ef03d60284040f0e0fbf36fe05c40ae50cb004379f0e1fe717038f1101ff1857871b028f1861ff0d03ff2f98a11357af0e1f971004af07370f07c70224b70d029bf702cea001a055e954d50d0ba70f0f0f28ff0d13ff1110d70d22c70d6ec70a0ba70874cf0d06b70d14bf028983090cd714089f0f0197338b061cb709933aab05039f06e211ea013702670818cf0124cf040de70a0faf0705deff154ce75ba31503ff0e2df704a8da09a525b817d00001939f02348f1520a71278ff0201898f06068708370701c39f05d40702eacf05b256004aa77fd00b01bf0266c70504b70f09e7080a8f0395070cb70439cf08770804a28f0041a70d0297082ea711990208a70c02a991df
def q7 : List Nat := eval% seedRows 128 0 v7 []
def v8 : Nat := 0xe09a8cf0105cf032f050587074baf07188f011c970aee03088f0e3ab70f1b9702508f2417ec06619708489f0202df0102ef5ea59f1208ff01f512f2020ae7080f0902ff00208711548f010184c71003f9bf0a06cf04270118ff0658870b028704138f092f0833f70204df0280fd0717970001a70307e70015af0503df1106d70107d7065cdf01869d1049f70d01d4ef0836e70201a5ff13778f1313df054be7100289e70b76e7032f8702c9b903e4c80602f706a034e808a5cd0802df0f78ff0a0cb71525ff0b4e971c03ff12eccd1d0184ff0b03ff081fe757aa1a08888f070f0605d70001ff0a488f0602a729fa047def0c0288bf0c2ec7139401ab9802f62dd864f30721af0f03e70805bf01529708cba0d70aa0eb1d05bdf70501b2bf22de04098f07a805108f01a2fe01c20d91042eaf01dcf50105d771a60102e9f703599f0202870118970530e721e1e91201bf0901cf16670f1aa70f2a870f22df0d01970e3e87050cef0106d701980321c723e20a7daf0407b2f70a35d70105e70603a69dbf
def q8 : List Nat := eval% seedRows 128 0 v8 []
def v9 : Nat := 0xe0524970561c7040abf1eb23aad0187c80e55b70eac0201a702dc0505d7389d05088f10ae11ce011ed701d1b61249f70b36b71b0ea2971001c0b705c80c039f0b0183ef0616c70f03ff0d1a9778910101f765a501028f07178f0e22df0c10af0a039f0d04f79f0602d7041f8f021f0301929f0ac8098c318b0c019f49960033d715069f0c01e7187887133c871349ff0a02b0d71003ff0a38a70810f70109cf004a8f020df70b0af39f052fcf02789f0605d703eb0d0edf1202f70a5eff058ac50a3b8f0552af0801bbb703019daf070181df020dff1034c7110ff70511a7054caf01aadd0c08cf0118a70a028f23011eaf0116c700370606ff269e004ea71bd50524c70e8fe90c09c38f07e90fe114990510b70704ef14a90002c8870006cf4ac10c04dcdf06e20a1aa70502ffa7051b9f0670f708bb0202feef0201cabf019bc444f3019c860f30e7043af70613f70f35ef024eb70a17df0627b70006f7150ea70e03e70d0c870336b70c03ff020cff0104e7d1bf
def q9 : List Nat := eval% seedRows 128 0 v9 []
def v10 : Nat := 0xf02069f0404c3df0447d70707c74d01cd0cd82660be0924af07d5a60776f7071a8f0403ff130287a7030294ff0601af0a05d187020acf001f0c1fe71cfe01abec45ec001daf04b50104ddff0302ede766b00496ba04ad04272dfe018ad42d9c0484860001f7064ee70638bf020acdf70a0a8f0113ff0f0197ff0a20b7102fdf0c10a71001efef1b3bbf0716c70d01abff0e13f70801f28f1d108caf01dc09cc000bb7020dbf38fe0d25970182e90242e7053bef0401e8af1671f70501efb70606e7120aaf15b20b5bc70903e712188f1bc10e02d6a7060aff6ad201fad207069f0b0bef0601a3971001a6af010797cf02c7cd0902c6ff051df737da011b9707850a15ff02d7d50373df0e880603adff0a45b70630cf036ddf01f51be40405bfaf046e8f38a3050d9f3395050de75a8b0236d7180f870f33871437970e019dbf001bf7000198870722b721860701b39f0604ef0404cf0ee6930a910bca0339c70516af0501970be21d9400228f065f8f0606c9fbdf
def q10 : List Nat := eval% seedRows 128 0 v10 []
def v11 : Nat := 0x901bcf7092f0c038cb70d03ff0e1fe70418c70e598f0e01c0e701c2d40301d6df018da400018aa7011c8f018fb50b37e7000d970016d701860ef95f8201be0503970115a70548af1eb5030acf6df33796093eb70510e7199e8466005e9f029ce01301c8cf018f99041083cf012ea70147b706318f0a3cbf0b358704cce5053f030fb705108f0202bb9f0803d4cf0003ff0401a6df0a02fae70b08a70305d70906cf0004df0517bf050686e747ed0518b70a028eb70408dba70322970503d0d70902bb870c370405af0c2a97106c9f0b02ef2d820765b70ff16cac08229f0a04d70d31bf06bd0a7f0360ff01a2e10506cf0116c7499611278f0c128f9f0305cf088e0503e70408c7022f870d01970c0c9f1958df0a09ef1130ff090def06349703018aef0302970408cf04018fd70226c706068f07f90b78ff0201838f024bcf0003ef38ce0505f70203f70001df1013df070bbf0cb10334c7742cbb0f6af70ac29a05099f0904ff037704f7d10b01bcf7001caf0208970417d70508fbefff
def q11 : List Nat := eval% seedRows 128 0 v11 []
def v12 : Nat := 0x7018cd70517ef064ad70201e9a70e918903018cff0401b70199c00f7887130184871309ef0e1baf0c6df70c1cf70901ec9f08b80f40d7020cff0bc00189a601018701ee96062fdf0302abd70036e701170101cf0406ef0a1dbbc70503bf05068f060bbf05658f0401f7659c0318d720b90046c701d3d80801cbf702b0a801ad0d0ed724800801e3cf0a39e70ed30b1cdf0aad0618cf0eee16ec0495d71002c7ef0e32d7214df7013a9701ae01f101ee038e0978ff0e19d50a24cf0417e70410f70a01d18f047287050ba7041bcdef0019b701bde00d8b0001bfef160293a70131970b3ccf0f4fcf0fc30c028fc7031fdf1302be87040fb7030186d70501caf70f09e3a70412ef4bf50a01e99f19cc001c9f218c048e041eaf53c26b941387930e23f70b5baf110f0f0bef0d3f0b01ffbf10348f1001d1f70e56b70199e50909f704800b03ff1c02e1a70903ff166c870501af0915ff070b8f01f6040dc70401999f1129d70a139cbf29e102f284048e01fbb0258d0c0199871263df000bb39a9f
def q12 : List Nat := eval% seedRows 128 0 v12 []
def v13 : Nat := 0x50ae713fe073faf0dc4061ab7007702089724e2048e020f01270002ef08f9038e0067ef15028f0c09ff1002dba70813f5871012af00270005a705fb0902f9ff0448ef0609c70b49ef0101cf0704b70801d7f7000bff0107cddf046c87086f01018f09cd0715b7000eef02880201fcd704af8b0af9a90203cf0201cea70211bf08d508388f000ba7050880f70a309f0f02d70801d9df0e0f870401abff27f2b51508a2af0b570a08d70336ef0502eadf1b909b0341af01c1dc01c9c80309a7ff0518e0cf0201af0501a1a7041dc71117ff1003d1872001cae70602dbff2488bb1901e7007a8701c90184cd0288ad0025ff0565bf5bad0825d70301f9b702e290bf1401cf9f0b05c4e70602c70317cf0402a1e717a400258f78a602bbda0909870706870601d9cf01f002cc0271af13ad0ae132f530cc0c02e29f0001f70181b008d40201dbb701eec5bf1406e711018487121f120394ef100d9f870005c3d7021d970404efbf08e60c860335af7de4013f0011af041cff023ec70404a7030a870784aa1c0ea6808c
def q13 : List Nat := eval% seedRows 128 0 v13 []
def v14 : Nat := 0x830870d74af0c63870f75af1005bff7002def07fa0c1bef074bbf04d9e904eb84036dbf2eda012ae704998e02ecbc0211c7005a975b9101c195030cef2501098f10b60a0ad70b199f0a0dd77cc5049b56b803539f7de66ecc082ed1cf0e04ffa70d08870205f7b70d02f2872101c0f30fa6018d8904d603a1fc1cb8c5005eef018cf90523af0540a70d188f0074ef102cb70609ca970b019712a52bcd0041ef0914b29f00088f0aa878f8040a88970198e9013bef1210970401c6e70d0382bf0c9d44bc0bc0b50406a9d71a0be534ee06a7ed0181b3679e049bfe0b46a70538a706018da727950a029be701f201d1dc0301cfef040def01a3900519d71789e30a06af0c21870212a704a60190b9075ea70a13df03cd0231e701c0ad0524e7af04f80194041997024711c5087fdf0b01afbf006ab7030fdf032fef0401f7064ccf02daee08559f0181dd0d4fcf000f0b0bef4a80040daf0863cf0602bd9f04188f0556ef36b209c86eee0612b29bbf
def q14 : List Nat := eval% seedRows 128 0 v14 []
def v15 : Nat := 0x201e703858b0a0f970f01efdf0a01ecb70a21bf0128ef24d38f0a0192ef040180d70502c2af01a7bb01d608029f0401aff7020280d717e8018ec20647ef01b5b6ef0e01d9b728d50403ff0867b76efc39c9f806a8a00109cf0502b8ff003cff0021ff01a2ea1301a3a70001a98707de800101b9cf18dd2ddd0698082b8f0602f71004d297188009670901958f0211d7058bfd1f1aef0b0289af55c4199d0cfb0901c18f0530ef0057af5d9c0b33cf14dd01b5a30405bb8711029ae70301ffff14319ae70382d113db011cdf0101e7ff70d30e0c870f04b4b70774d707370a028bf70198c30f01fdaf05b601bc9425f61903ff10018e9704c5d50301d9970423bf046daf0201af0c0289f70813daef07018787021387209e37fe02f0f1022bef70ad0103870a208f0457025c9f0b9b830968ff6201ffa30401f2d71417d70d0f13048bd70501ccf737dbe7140296a701c984013ccf040297970304871001f08f0302e79f1202d5bf0d249f0471ef0602d7f70910c8d7609915f4cd05c08d01ee9e0301f2d70a038bcf0901ff0612870c49f70669ef004baf0516e5c1ff
def q15 : List Nat := eval% seedRows 128 0 v15 []
def v16 : Nat := 0x10cdf01be8e0746d7002a9f01019cdf0582ac0983930503c6f7090cf8ff29eb0101f7639c0202d0cf73f60312cf080f9f20e8ed0e15ff0c42ff0f079f870101a2b70b06d7e7360103cf032fd7042d9f0249f70902dadf0902d7df0e1189d70006fff712c602a1ae33adfd019d020185b768850292b00393910810970e84ec0401f9e701018ab7022dced70921cf0b01fed70b04bd970a2ec70971bf0d63e70c0987af0603a70326b708568f0a03fda720acf90c01a2e70d4987d7018eaa0f98b70701b6ff0a0195ef02faf90052b70701b5bf04fd02ceec0a03beef1501f71004abe71a0bafe70041d70b02f9ef01b49e04098f07aafa0b1d8f070f870203a79f012bff01dcdb4dd6021bbf027af722b40e9e05b2890cfc0801efb70f0c876b8e0502aaaf0311bf0a0295f70c20a88f060c8ae70d09fedf067ad701f5a003138736ce1daa0d69a7080bff050ac3a776900139e702a080040197040df70c1f0ad2b22de202e2ca01ad73f302ebe4039d2483020389b701f416c50bb818d9c801b6b5238501949221e20031cf0704d71be981cb
def q16 : List Nat := eval% seedRows 128 0 v16 []
def v17 : Nat := 0x420a701088f72b10701c6e70613e0a70a1eff0302b8b702e2c80501b2f70305ebcf01a29d0132d74ee50315fdf7012701d4048d0202e697098cde20fd31bd0189ea0408ef8f0d0492f7039ce304028f013eff7edb1233f70d04cfaf0902e997041aef0201a48f0702c4e70a04a8f701f8070af7039ce30341cf0a019c870222af05019ddf0002c59f1aeb141f0840ef0d3f870a39ef0328ef1dd3080ebf31ad08788702039f0401f98704709f01198f0902fbaf1595a90835ef19ab0e12b99f2e80bd08b09b0506cf0312f70444ff0b04e097000197870323ff0201b1a76d14db05d40829d70904af014def031cf70202e7040395c735e00308c70133ff075a8725960907bf03c5810e01e4ff4dad010fe70501decf0904eacf0802c8b701f2b2030fff1d8b027eaf2dcc15860180b436bd0001bbaf0f1f0a268f0d05a6bf0c07e9cf0c1ffe9703270f1f0a23bf0001af03170316af0505ffef0b0184a70601a9ff080396870a35df0eb5b3030cef022fef5efb0f01a8bf0203ff020fd71b8b17ec03269723c3c8d9
def q17 : List Nat := eval% seedRows 128 0 v17 []
def v18 : Nat := 0x70198bf0602c8870597f31bbb01038f870a05af01d601d8ce01abdd02fe8501dbe4050393b70d2dc70909ffa70292b6c51101909f1630871303abe702fce501efb80512cf0504acff0201e8971110bf0f0287af0a03b4d70603dca71003bcff0313df0631df0102b7a704a6dc034c9708238ecf29c6d201a09208ca8202fbb6000394df04b88a0a23d70190ba0918ef0a248f01049b8f0805870310d71ebb1801849f080bdf0701e9ff0002f4b71104dcaf0a0f9f0907fd970001bcbf0901cedf0057e70027df02fd84013eaf0807a0f70596b403370603a3d77eb60201deb70371bf0155c70005f99702e2d802cc06f8dd0f96026af74382030f04018f0419ef6ce178d312019bd70604b73c1507470018cf0830e70d5f0806ecbf020287c70b5dd1a70d09e28f0bb1d01306a4c7018b023ebf02e6b140eb0106d701ce923fe5f13f9c010f56d50ab902029dc7003eaf0014ef0cc1014ee70d09cf0612a70423ef01c8810b29c70450ef0c13b387029814bc0102af0101c58f07438703e48a0401af0f3bd70e12d68f01aad50328d2acdf
def q18 : List Nat := eval% seedRows 128 0 v18 []
def v19 : Nat := 0x46fa2e850007e7017dd70604971586fd20d00501e08f0005bfdf0311ef020ebf22eca40806f0df3aad01aeb12bfac40493f60073ef011bd70101870104d705a5850845ff04ed08bc0603ab9f05d7b50150ff03fee50c08f9870c07f097023dcf03a0bc0002f5e70d13b40307cf04b0840404a7df0902c9cf08c4850826c70002a7017688970df30337c7000dbf0201c78703c6c50001e0cf0201ebc74beecf0c01cd9f105e8f017dbf199401e5f5030194ff01ece90801d6f70002d1df0b91a801cf9d0702fdd70306ddf70001a0f70301a9af0222f70134af0201a58f0a47d70301b38f06c4c80f028f0931970b01ffcf0a03ecef0213a70cad0701a7052ef702d2810119e749954bea070a9f0702f9a700318704029f4cf502039def0204ffcf0419df1aed0a02ed8f035cbf0a04f39f0904c9ff116b99d70002caff095eaf0d03cba70405ef8f01a9db03048ff7123ce4090bdf0de90b03de870101f5ff0901af4905f59b03e1f604cefd56a5020393df0101f70267c70f7d8f030184cf0902cae70319df040182af3f9f830a04df0103e2a723d3b630aee7ed
def q19 : List Nat := eval% seedRows 128 0 v19 []
def v20 : Nat := 0x1fc695042f9702a3850707c7046bef0198e801cba607fa00028a870e03cda704a3f2005baf03a1b205ffee020bcaaf0a45b7050287d73e9ac91119ecc706f6d4020296bf073cff0504e4b70301deff0302a0e70210bdcf0c3adf050d97f70066e7015a87050adf0246f70b06dbf70926bba705370204898f09dcb363f2018be902049f02c58503a202bdda289ca937ac9c05c4fa0286b605f68e03e6b402e0950403e5d70218a6d71ef90303d0d7001cf70004f4df0517ef0e03ab970954e1bf000ca70b30a721ce02019e9f0d409f0902a09f080ae3870422df0719df0d1081871904a2ff0901ac97075f8f0108c68f01118ee7150181bdb706ad4aae29fc0a058e8f070685a70402ce8f44d20d01b7870701ff8703e7e301edac02069397123eef0a01fe8f10d2cd0d0aeff709feb30906ff8f080191f706fdd40702e0df650219870201c0c70430bf060cdaf708028f0a39ff0c04e8b702aaab01cc9b01dfd2024faf109e77830201888f0a11970101a8ef09c6dd0801ad9f61fc03c2f117eb0713c70002d7040288870308efaf090b888701ff850c34c8bf14fcad15c3a539ed0205e6d739d7ff9e
def q20 : List Nat := eval% seedRows 128 0 v20 []
def v21 : Nat := 0x206f78f0a22df0f2dff0302b18f0601af0925f9e71fdd0a03ff0922aad70520a70185db0524e7002d9f0202acff01a8b6092790c7035cef0103f6af30cd0128af1d89078bf1020dadbf0001f0870197f30a32bdbf129ade010192c70311af3ffd7ed454c0021b9eef059f920cfeeb0a3700069f08039dbf0702e8b70212b70f02ebe70903c1cf0181c208e8950c11f70007ef06addb07018e9f0905b1a70210ef05898b0376e70c33bf0e139701acaa070185df0187b237c101058ad72cd32a9808a5a50a53a70231af0901939f0723e0c75cb8b30fc5a20301beff0324870d3faf0005a7bf080396c70d03b98f0901aab70001f68f35cb0823a7000d970189ed0c03e701089f870109b3ef0d19cf0131d7100197279d8d1201f5bf0248a70001d597046fef7d269dd90802cf067f0202ef28cc057ab7019ca50ad48a097ae704a8c401ec0303cab70326c721cd329b0b69d766ce0613bf04018bb701fffc71015db7061ea9ef073fb4e708c782e90386adf71567017f0d0f06a50a40d71c0d28ff090dd68738bc06029fbf0032df0d15ef0d06abf747cfd7fe
def q21 : List Nat := eval% seedRows 128 0 v21 []
def v22 : Nat := 0x74eeaf71c1d02e8e40603a0974ae30cac9a338a58b803b2e401cad301029f0632ff039ee60603c0bf06dae80a27f70b0481ff0b04c69f0dcfeb110f808710049087107fc70801d0970d05e9ff028fa50f01ad971013fa8f0f0184870e0ae7030ee19f080ab8af07018edf0201aa8f010186bf02f98a0006b09f0801efbf0c218ba720a226b7d151f6d603aea676c815ffeb01f506ccdb0004d4bf0003decf0101ff0303df74ab0711970801d0af09b8ce081c870750870b08ff010297d70306e69f032e970701df0302faff0d05d1c7030f9f1320d7061694ff04a08c070482e70903b7bf0102dbd704e39203a2d60eca820101caf704058f970101ddbf0452ff02e78d06568702bad40001bdcf07b0dc0608cec70282fc08d69002019701bd9e01abcd50d302b2e602259f020f033faf03c9f0058e0102b3b70ad50274cf04f3199b030cfc9720b00304c38f0403f2e701b6d8b60f58df0f13c8df095f0106849f10d8c50c7f72bef90f138aa70185b82cdb0101acd70180c28603bd2bf80d3f0708b48f36db0302df020196e702048f0961b726dcd804e092528ffbbd
def q22 : List Nat := eval% seedRows 128 0 v22 []
def v23 : Nat := 0x2c476b37dc305b0f00008ccff000996e70b6df703bc02019f003cb70f0a97109cdb0906d5f7135ef70001ffff050ca19f0803bd97024caf0a21cf0708bcdf0806d3b7002cff054f0104dc9708fe92060487010ff3af01c7a305b7860201f5ef0bf28302d6d405199f030186c72b96e507da950a01d3bc8718bab000018af70718a700018d8701abfe03f2e106a8b20028876e880302b2ef03aef10041b70903e19744d30378e708b6ab064dbf0891ee169f9301bdda0009f737fc08028ed70259df04caf50684c00890ea0201d3a70001c6b70933ff0189c211e20022f70138e70214bcb70832ef0f03fff70c03f3cf0002ff7c03ed9e0005f7c701d38e16d502019587000197cf0a03bfaf0201f0cf11eb010199e707a0800199c502b58226f2080be8970733cf0e01ccb7080a838f01c6fde10f01cca5df02e3fa0009f7e762bb358d0304ccb7040293a701a39d01028fa70601cea70805bf9701019a870ac3c00103d4870303e7df0b05c5af0e33b70703e6cf05c29d0d05cbc701f686050580df017ff70111ef0790830deafc0001aecf0247ef08deea002fd70b01b0d70339e700039f000285ff000287d72dcebb0b05878f0061fc9ebf
def q23 : List Nat := eval% seedRows 128 0 v23 []
def v24 : Nat := 0x201a4a70403c8cf053490cf07a2fe0201af36e318850172b736fd01b8e8f509019f0ac3e50b5f07018387013b870d18af0a0193d70815870502c0bf11be960807f5ef0c58df0d3a87082ba70a02cd870c1f07ffce091588a71801b7e71d079aaf0216bae700018ef70c02fd87081ce787107b870e0281feff03e884041a9f0101b6ef0202b5af023c87090c8ba70003b5e70154bf05caf10102a7c7007def0601cd970106b4e724ac0113a8871201f70f7def0b37af0a03fff7091094b70026cba701e801479702929208028eb70eb5bb1408ffaf0002c5d7001abf14a30d05c1e702a30108df30980103f19f0105c78f0004999f10b7c10101feef010bc397119e0601970109c7af05cab20120cf0a0987050185cf0cb30203f9a7000facb701cdb11ef30194fa0079b70005d5870103ff0023bf073bef0817ef0704eca70708ffef0cfd000189bca70e6f972cc42ef48828a3c60101f5a7030aa5cf0271e773dd028a0714c70196810b018a8f01edb10709bf052ddcef0301c70101970ae4ce0069b703c8c9012688ff01d9a914d9c3050baddf43c3021ca3970494d9579cd90308a79f0032d7058fd86fb5aef8
def q24 : List Nat := eval% seedRows 128 0 v24 []
def v25 : Nat := 0xab8ad0717bf012fbf0161ff082697018ffd0a01c6e70104d9a70501af0517d6e7028aeb0530b7030ce70601dcdf0358970ba15bf008219f090afbdf0605e5c70b039fe70157df0cedd90f818b113dff0053e70905c1d701048af70620df02048f22de0901beaf00018ec702cefe0516a8ff5e8c0191de0ec784030bd70b50ff0601a701b3b30004e9af020e9f01b4923cf41099048aed0031c706a89101079bdf2dd1c01002a7110196cf057ee9bf02370706d7040188bf020f0502e7064bc70811c7001be5ef298e0217d777c55fdb02d0f360de03e5021f062bb7082f9f090d95ff3a979c0205fd8730c6001af703c8b602ab004ec70201c9af0107b9df0a71a70006df018be60102b7b70e04c3ef05e9aa0155970702c6d713dee117b1b408f28f0c01aecf01b9be01c3850554cf970610f70d3ba70420978701058ee71102a7031cacaf0c06a9bf0209a1b70009d6d70c42b7c70d01a7e74ab20e081ad3af0001f8870008dfbf0103aacf06c7d50045dacf053aff870389c633fad40c8bfd0102870491a306f90003a5f708c7c902d98601218709cabd0df2030184f6a9cf
def q25 : List Nat := eval% seedRows 128 0 v25 []
def v26 : Nat := 0x1b5f22648a40f35bf02019aaf060d970662ef6b9664bc018ae203bc8613d59b01039f73f104cfea0902d8e76c8a032dff67fb02f3fc934297891501a8870c01af1201fed70b24f4c70224af010bfdff021aaf0722cdd70d54b70a23b5bf778e7808f4fd0102af031a8c9708a6f201db82bb4a8605ccf005fed80c039fef0101d7af03f3ea0315e701adbc07c6a002eced064cb0970a01a6c70204cf4ba8010bb703f4c3029a91010de3d70901f706508887028843c10001aad747c2ad0104feef0250a4f7050b8f0b8aa101a8e165a208b8e1071f0103cdd70719df0819f7f749c0048bde0a0283f70b59dcaf339b9d002f0126afff46b210b6db0cf5b96b069e07928c0167ff081397e704ee950936df0505d8bf0206b09f0905c4e702f2c00168c7030494a70d0cd59f1f9145de019d960ba6d0060788a70e05f6a7070b87d70701e6cf01b2ee0202b3ef0102d7af02cafe0229ef050ab5c701e4b5065fd7007e870e5acf0701d5ef04eadc0799a4060a8f004fdf0f02a6b70201c5ef04b7cb41c4f801d8cefa3dee03439f05da019590c3fe
def q26 : List Nat := eval% seedRows 128 0 v26 []
def v27 : Nat := 0x13cff0c2a9f0beaec0003ddff0503bdf701039f0021ff02cbf4050296a701a9db0801aae18f51810305c0af06029f871dc88256851be00390f80681c301d2c5439e0503df01a5d60154b709ff920280d6128df00203cdc707e7880a03bcf70d1cc097107f0b0aff080db3b7075fd705718f2afeaf0e2fa70d09a9df02f7b1038fdc0602d4ff0e0fa1970107b5e70107e49f030bf701f296081fe70003ff099cd4052396d7070e848f0628df0503baaf0201868f0205f4cf0eb3db0003badf065baf0d088f0143a0f749ecba01259701dba7d6010deeaf20b30f8f940801d70830970101c28f003cff0501f70e03cdc708128701a4c279fe11e1960501a4d70b89a603b8bb01f5d6011fdf015e970501c70535ef0402d2a7065fd702cb9303a79a0207dda70403c8cf025fd70435af59ce08018dff011ed697109096024bb701018aff0203ff0122dee70182ab04ee81060295c714f1f203afd50a84b603d3d601b3c50301eebf0505afcf08b8e20d83d80f92f502eada019d04b6f30fd9b443ea06b6de01a09302f6018e00569704f2a404a5d803dcac018fd001b2bdc4fc
def q27 : List Nat := eval% seedRows 128 0 v27 []
def v28 : Nat := 0x803b70140e70a01b4ef12eeca0809c1af1004f3af0409a8970504c6e70403bd970415afdf09acbb0367f701079704cc060a9b9f0581b40dcca20519a39702db9a0702b6af1487ed1ae09a0901dfcf0282950103b3c0cf22defa14ce0163f701d3de02118f050cc1a7030bcbdf0308b5cf6102cf8a0105f7ff0802f8976eed0504968744d402b8820ff7be01838d002fef0483a0003694f703f6d5021ebf03018fbf01bb9301f9c31109b787060386ff1bae890401cd9f0d01badf7cc30006e7af10c60003ef02a60904cf04369706f4b320f08e0c07f2d7120aa8870413e70803b706029a870204aa8f1ce807308742a2cb0c31b705219f0d9d910484f9020387bf01a1a20402b3970101d0f701adec0503fe870392ec0207f0af039cc504acab5efa07e1c31a8bf80011cacf09039f0e01cb8f0909b7040397f7bf03aaa90219cc8f0aaae90408dbb705eaed0158870004c6df0103fff700019ccf080986a760b00101c1d702a7c516afdb02fa9d0567df035bf7081086bf02deb80b5d87020e9baf07d9c52abb0002df030bd2af010c8718e602e921d30186b41adb9510cbfb03fe0001c4cb96df
def q28 : List Nat := eval% seedRows 128 0 v28 []
def v29 : Nat := 0x901a9af40af960d0285ff0f73970e04838787000395ef0104ee9f3cfb04488f03e3db042ffaaf05f2f402ae950cf5fc01ae950001b88703d6b309b9840a188ccf74b5b11701df0b01f09f0c078e9714d6d90b01e9ef0b12c9e702d7d20d0ff7af129b9671d002a5d9338cce729c48aa0203ff0101ee9701fac204d7a908378f0b16b1e713ab0ab88201c0e611ecf506309f02e8c518ddfd1edfd2000181870560e704f7f5030bba9702f098079e9246b20191dc07d0d30bd1da778902dab000068faf7bd844d301f9e022df9b04f7b10702ddef01c1a80141bf05fb0dd18e1ae80033e74dbc0011ef0407b5df0132ef0b129ecf0001e4ff778d010fdbf70a01f707670b2da9bf0801d7fecf01acfbb515eced07aa01a4fb04039cf7006387050385df5fd403bcb901bdde73da5c8e06270005df030d975f9fd511e9c5010185c75ba80702faff04bafe4bf6dc03a1ca0749c727801e8cf909a38c0517ef02079df70104dbcf75fb0621f2ff0601c0b9af2a070bb197080ba7039ab5089698028db9000386e71d032be701bd9113d4c50ef69201ddfff98c
def q29 : List Nat := eval% seedRows 128 0 v29 []
def v30 : Nat := 0x7ba901e4e305dc8240910404849f7ba00991fb7eb10a02d6e7056d970001b69716fbb01296c13d999b0d029fbf0a01fddf0201fbdc9f1104b702b51502a297040187870013ffc724d0c5000c8707138f118202fec404f0b201e7dbe30b618f038504bbc516d3b603a1ed04748bcf0520c70eed519989080bc5a70601beaf050686d7060f0606ef000efda70689e60297ca02a8c86eec3bc201019eff0701cef707bfba0d8ace0405a19705079b87010cd1e714a41391c31d37ccce061cebf7055094df179b9c0058970d01ea8707aabb0010cebf0011bf000aced70d15e701dabb0a0f9f0003a4cf113c8ba7003fd48701039caf01960507b5f746d5f10d059db70510b6ef050394bf0601a8e70310f9b70a018ae9bf04339acf029cd932ad018fbc0e8006bfe1089eab09b69201c3930cfceb0189fc847885ed0001849aff3999b53f9e0049f70e8efc0662989710b2f504089dff58da000ae3a708d08505bdb902d2fdda3d860201cd8f074ba70904a9cf23febc0ae9ba0c02f4870406b6cf0502f3df0809c70d03f6c70d78b7027fc7040dff9f110280cf7db300279287160eb2e70202aea705d0862cd4f10b01ffd2fdff
def q30 : List Nat := eval% seedRows 128 0 v30 []
def v31 : Nat := 0x19ef8d0003bac70dd7a5083bbfaf0190e108cbae0101b4e5df02838529da051ce701a1f06191ab0001cff773ad019d943506ccd243d58d03a4b822af8b0896a50302ddf70dde850fcc850027ff8f0aedfd0608a2cf01cebe0308bf0174ef0f1cd1d70102b5e70707c1df001afe870119b1ff010ddc8f02b19607ce8e01eeeb02949d0c2ee7278313a5cd0503bac7010492ef44be0103b8e70168bf05a0fb02aaf20501e0bf67960186d603fdc20801b3cf010ea09f06e7c60201bc8f0ebc09fe10950117f49f0b03a487001c9729f3b7090abdcf07cc98018390d645b016e1e410a89c2cc6a4029bd49103b7b03cefd10102f4af02f00401a5d70a019a8f075e9f2d0001c9df01c6ed0003dcc700089eef15b6e712058587061191870e10969f0602ac9f0706dbaf0104e9a703029ff7000282af0001b8970554b7004abf0074ef0807c70134bf0a14c4c707bde4019bc60008efbf63d91d86ae0d01970b08bfe70472b701bc80088cf0649e37d507038ccf0334af00018a87608414a7de1b95c80832bf0505dfb7005acf01a59b1b9bb60008df01afad06aded060381cf19ab0602a68ccfff
def q31 : List Nat := eval% seedRows 128 0 v31 []
def v32 : Nat := 0x1cda8e0104d1d70703f78f057fc0ff40f10196eee80202cac8af01b6f93cfc0102abcf66b3b1002d82d70ef9fd012f0402fee76ae30d0896974bc8af0604a4df013d8746850823ffa71302fcef04de96040c868f0bc7dd0a0488af75fa070bc3d7099e84030bd6bf050295a70750f70ad0f30601c3af0621caa72ceec809f8fe0a9cfd0e848e080f9f0001af970704a1df0810bfb703825cf2fa0003f8df0007c0ff070cc7a70a99ee0484f409dfdc0b8ed807a6c31ac89822c28d02c32a29bc861bab01a2f001afaa05f6a00102cbb701ab9517efa10701cdff659b0629c70798b10604b09f01ee9806909501339f06c2b60106818707bb8c54e603cecb0418bac70202ddff0119e0ff0e89f00787e30ba5a90701b38f05dac0950b06e70805a1970e289aff1982c20dad9e59b0c40397990b7f052eb2cf018d8a1995c916f006f18d0ae6d5319ce113d2fc03b5fcd901bfab0302cef702eaf2000687ff0ba4e30912e99f010f8ea70507d2cf070186cf9712968e000fc70003df8f12a333edf00d1cb9d70d03e5d709fdd70a7592b70b02b8e70899ed1ed5930001aad7066295af01b3ba019c850104dbe707daa60e02c2eddb9f
def q32 : List Nat := eval% seedRows 128 0 v32 []
def v33 : Nat := 0x60ffcc7090feae70501bdf70980070df2d7000c870002cf9f0294e81feef90192a40010b39f0901d9f70dca9616eec209e1de09fad001a990040da4d70b95800101fadf14ec8e0505dfcf073fe71326c6bf09039f060395cf0001fce7031afde70c069fb68f27a2cc02dd880296ae04c7961ba2c204bfe209b0f91b05cdcf0401c6e706399f0411c2af13862d9dc90018b708b9f30204ae9f0124c98f039a910503edc7081c8b870202a7f702fb9509839114efd803ccc60480bb4f97f504bca601d5fe0003ff0445b705affb0101b6ef1cb3d30501a2ff5fa6040db0ef0078e70607d3df3be901b9d247e2b10c14fe970386030c9f0402bcf0f73aafc10723af25d50183800402f6f7178d960508972debf808b684029e9201955ead0fbe990dfcd6050a8dd72dee830605f7071fa6870708fd870616dda70a12d70d02f39f09748711eeb50d408f0803ffef0b3acb8f0801b3cf060bc2c7069ef6c71402fde7080b81a70e02bdef0740df0818d28706b5bd090389ff0f1db3ef0189ec041eb6bf0413ff04e78e13beaf080fbc9f0003fff70c07dce7041fc887040fd0a7070bf7ff060285ff071bfbb70021e7070489a701abe6020c870402c7b70483d5040986b702fae2c599
def q33 : List Nat := eval% seedRows 128 0 v33 []
def v34 : Nat := 0x40497df01c58301249f6b880311df1e9b0027070baf11d607209ca7018db7d90607c387039be129e2b60e8e02eda55bad01aed3a5019e8b04b8f301b9ec34f2b904999a0ee0aa040fa6bf08fba919f7cd0a66e73698c814a698080384a1ef0b269703a1c10aade649ed03f3fd0e838910bdde14a6ed0603f2b709f8a90aafb41ab2c902ae0011b703a3dd0ad305ce0182d90a69d70203ddff1781eb0821e7df01c5b80b09f2870f86ac030deef70529d0870b0596c70410fc87031c9701b3e30bf603e4ba1a85bd18f3a001950332bf05048caf16d8d904059c8f13efc606d8b91009ee8f0503ff0813b98f07108b970185a80733fcd70e06e71781bd0f119f0403b2c77fe10406ea90df31e2810814b29701c1fb03cf960103a6ff04c983118eeb0793810506d98f060f88970f86e60c01a98f0409d5970802ccef16dd15faba2aade303c7f40bcd046fecef0402dd8f0191dd0390fd05df9a03d1b43bb93dc202e6eb05ee852edffe04bf89060e93b727b630b30001cf8713c7c1090891b70cfaa40a0180af0c01cb97042f06be0d80f403029887061383a72caa8e10039fffffff
def q34 : List Nat := eval% seedRows 128 0 v34 []
def v35 : Nat := 0x809a9ef0a9acd061fef0b35eb871595860501af061391df0501ada71607e70903fa8706188f0801b6ff0730ff030c80e71ff9b60505f70101cda98f0301a9af000ca3d70625d28f044dc1f71003f48f100888889706c7d608d29e0101ab8f01ceb91cb2d0129dab071ea8af1a96d012fb890903e1f703e6950180bd0602f8df06c7f1090baf970cb7f11285f60dba0404a3f708b8c90002fcbf0f01f1df032cb29f0df0e71003e5d7070ca2af1205d7df062e8ec70c01f0e70c40c1c773ade90df101de9c2cbaea000afc8714f5f303bae007e8a5058bfc1aedde50e4b001f0f80ce09c0310bc9701cce402aaaa03c6d903b2be0bfbd904a001ad70b138a10aec71a903f2b50de2de0a82db0007a2ff01c78803f9ca01f5ec0401a2b701dbf90401848f03f5d909bfc604f0b5050dba870994ad32f3a90487da0283f90808deb704d4800617eff706370102bf0303eeef0ebbe4269fd60203a1cf35be0603cabf11e81ba4e60f01af0a03e70639ff0b52ddd70009aa8708e8b00503a083ff05d7cd6dcfcb002f8cb71dbba21d9c019fa6950de58c01809120f3cc03c7b501b48a010595e7039b9903cda2a9da
def q35 : List Nat := eval% seedRows 128 0 v35 []
def v36 : Nat := 0x3349bbf02f18a05b143c902c2a20006c4a703a5c9010bbabf02029db704b2f601db9c0bc0c90101fbdf1ae90384da01ce9914f5f10901c3871c85c70e0988a70025df001bbac7249dee12cee87fb6e522b7a50f029d9f0e03fff70203f59db70301b70306f5b7074697015eb8f70418bf8f05c3f90004bc8704d48401ae850402fcb7010380d7062bc8ff0504c8ff0102f28f0601fcd5f702f4fb0496f60207c3b701038baf1b04a515ac2bbd02d3a903d3f017f901e4e52ad407c4a30008fcbf1882c80104bad709e1bc05129b8f0183f016a5d50dfd86278d8926cc8a26fbc3488af20502b0970d39c1ef0101978e8f04e1db1cca9114b5f601268f0312abc704d6c31db5980714c8f778b13dc4830e0491af0206adb7128fcf0922f702019088ef6794de06c58505c6d20306b99f0b0da2e70427918f0405bf24c4a606028fbaa706d5cb0e8dab0357e6d705a2a802b0cc0986c219d29227cec101ddbc02e4c1028cc78e01bf909132ca8305028ce2bf00198705e1ce1288c42684b42bc00005dbd70ea58c071ff7df1eb6e00302979f0101e2bb9729db880a1ab8cf05a5fbb302da0703f7ff0e03fa12ed0197f30804d19f0483ebf89c
def q36 : List Nat := eval% seedRows 128 0 v36 []
def v37 : Nat := 0x2b48234bb10c4ac0639ce870a04efbf0101eca7090cc5b70845cd8f01ee8ca306a3b9028ac389180383800008c1cf05038ac768be0102e8ff0502dcb7f72295a4071f0c16c2bf06188bef04088f07ae9e056fc3df02acf9030ee0977c0031df02f09ce301c5dfdb078cde01cd0b95b509978a0184aab85ae18d01feb31bd6de19cc17d7ea0e0f0c67f7ff0a11df1122a704df9c0a10b5a704f0840716d7ef1323eac703fa860001ffff0d83bd051ee8ef14d4f40205df01dbde32d8f408d8840037091adf8f139be62eae8919dc0001e6a70e938c06a19208ed8a049aa80edebe23ace50cf7a130b106b4c612d9d30729b2cf040f9f01b6d202cbe6a450e907fff805a6d7930183ed900109a7bf0703af0107d79702f9920614ad87062cac870103a5ff080393d73b880029ff8f063daf05268f02bcee06f6e408c3c404cbe17c97e50902a9ff037aaf0002d8e70401b7e70535eeef01339f02b7e80487db0daf9e7d891001ec9f2dfb02ad8011a7f520adbb0804a9f7050fc7a70501e7051882a769ab01f522810901ba970a0288cf02b2ce0007d69f5cc9e603fe8304cdc988d9
def q37 : List Nat := eval% seedRows 128 0 v37 []
def v38 : Nat := 0x187e2cb022fcdff000bff3bb98318828e24c0990afd05049f0067091705eba20393c804348f030ec48703958d0903848f0305bdbf3fe4940facdb0aa9c0007f01079f0505ce9712daf50502ce8703befb0118adb70002b88701e4e616bd9d2ccf8e04ac8616b3f80302efaf038e91d30d2acaef0182c9b8248e9a38dce102ebd511853db9e8138fb804b7cb0fabdc3bc3d619e5ce0805898f2890b511d8c6029fa31eecc90e92e816b5dc0171d7a714ff9544aa8306e5b112a2e004bae523fc041be77efa0ceb951aa9930928ad9f070bdeaf45d8dd0a04b2bf0399a505d458fc0306d5cf0460af5bac052dff0005fec703c6c11f928c13f5da18b89905158d8718af800ca68801f50c9cde0206d7ff0bc1edd91301a082b701ecca010197005eff000ab0ff0dc08b18a7c0018cec95005cd9cf0102a6ef3297e910a4088b9501f78503d78514ecd64bf84a9425019800019709a30189ce890ed806eeefd002bd010af1a70db2ba0615a99f070d8eaf005fd70005cab70b07ff12988505cca413f2e004d7d10403c8a7050b839704028cafa708b8d51db98603a4f20590f9a8c8
def q38 : List Nat := eval% seedRows 128 0 v38 []
def v39 : Nat := 0xce3ee08cdf16bed01a3d51d940289a30108e4d71593d902228bf747d28e0ca78302b9e6239d94079df02df9f3061885d7024e88bf050792a70738fcef060ca4aff7026685a753b505e0da04609f3f8cd6098b830ee5f30311ceaf0c069b9f030d8db70c2086af5ad2a9091ec0df0344d3a749088dca0005ffef37e2e5001cdec74801ae9202d80ae327ecf158db03abae05058b8706b3378f940537e4c74ee405aea67aecdc0be3f40394ea11eb8507c7a80601d58742a5f70b03b0870602e0df0403f3af0a22d8870a19df0213a6af06039f0303e3e704f3c58402b88d040180870205b3e7018f8de9098ac303cff3189bd103d5b90505f3870301ac9f006ef703a8d52d810292810481e905f5932086d3000681df0481a934bce3063fce870d228f5dfceb0801d70b0fce970c708c970a23ff0405ce970623f7081a8dff4aa0910d15cdbf03069be704bf8d0b01e7870d05fd87077ecf093289c7049acc0104f2a703bcfd0c05f08f0536f6ef438fa00203f707f089057b9717b8c40325e19f0038f39f0a1ffbef0017cca70603fbff0340e0d70002e7bf0105e6870292a00403a9d70601c4f7101e9b8735dbd1019ce507f794080bd5a70401fbecf705f0a0f998
def q39 : List Nat := eval% seedRows 128 0 v39 []
def v40 : Nat := 0x7499ccf01ebb9e918948b040480a70297f84a98f1661898b604f58c2582aa060bbf0c3fcbff0182afae02edeb19dcac0205d69b8f16e3c907aae442b817eac001c0e60305dd8701c7c906a79413cdfa02f2e510cdf20213df0ed2e5079cea3bda3deb8802d0f661f845fb9c0515ff0f06ecbf07b1c10402c3ff369af0039fec35dbae0b0791df0401b8971ea90bd58e0409e5c71af4c420a7f50220e787258de83882ed002f0107e4cf1ae8ed0006d08f004cda872f86db100ef18701bbf82198fd0ff8915df8b558f563b6fa0706ef0b04cf021bc70206be870004ef1ffb030aa18f0d95b1c536b0a04901d79d4be9c13dbce901dcf10f01f9b710e4a60eb5ca19fe9d3b9fa620ffd912f8e21198ba04ca955ec20d83d40df0863e9ecc0016faa706d6b90601b08f28a0fa01a68ea314d4890302f5e70201ccd7048ccd01cca903f3fd0e09e8c70cfde518f4a50331ee9f209d830b8dfc08fbf5000690f70919df0506b19f09d9f822d0e419fbb504ba8d019a887dc7fe0920a6cf0c27ad9f1782e606eda80202b4bf0037030185df05f4a00406bea2808f
def q40 : List Nat := eval% seedRows 128 0 v40 []
def v41 : Nat := 0x40ac8ff0b08b4e70227e6e705019bffe70118c9af0501af02038f870a17c70a07f3ff0707f9f70509fdef0702aabbaf05768587208fd2052482bf0402d2d70008d3a702108fe7054b8eaf01a2e9f610109092ff228cd509f0e603c6fe19b5d9092de18f02428b8741ef950ffff202accd001da7090dc69f0701d9f70107d1ef01ff800f88eb2df6fd019e90b2153c870901f70909918f0516b08f0c3cff060efa9f0d46a8cf0aafc1159cd30f03f4ef29c0991303f7d750afdf0507b9a70601e5fed70076e2df0b84d113a8e060bcb20c24e09f03c2851be503e58b14e5e354e0c87fa5e60707e08f07b3ed0039fac721a80c9e2edaf3045ea71b8df002ec80189bad0073f70007b09702b79a10c0b50203d5b704e5dc019dc408caf813a7810302b2b70202b88f0304efb707ccb63aafd84e84f901acc10201d6af1cb2ae0385e90537a6a7000db4e70714ec97000a928f0040d1ef0106f9f7769302e59d020bffd733eba10906b7c70801a888bf071b808709d2b30802a709f1db0e31df0806bbc6c703c5c95397f10c11870aea9602f0d2cc050581bf0396f6da0bf2830fee8e09f1fc02aab00303e6cf03f7930eb5880002ee959f05d008a40034df02edee369d59b2e264c107d48e020792e587ff
def q41 : List Nat := eval% seedRows 128 0 v41 []
def v42 : Nat := 0x60187d1cf028f97f20607b4e71107f88c8706d637f60908d9cf38e6a106049c9f09bfc511b5850401b3fd9f00048a870511c0ef0fbbac0209a987048ef103ffa918dde002e8e601e3ddc50a0bf7f70c5799a7099dea0001caa703d3b1d60bfba1018ec50040c6c765a5040d8bcf3c8c0489a406c8a2098fdb14caf9059ed847e3188df80aadd30cceda04fac00306bcff3bd11480d830ae8850fc0ff8f138809117e7f20210a8af2490f62ad0f037c9f21880b16993d90445b700019e9fd702b391020186cecf028eac990501f7087def0781fd1ae6c55096a50603fdd7071cf98708b8860504cba70409b9cf0608ba8f00028bc2b7073adf06048c8f0201d5f89f0c9b0271d7000bf7ff08c98c040fcabf0801abff049ffe0c02d70614e78f0541d087061b87040585870503a4cf4dccb80a08b0f7000496a5cf0bf6d801b78001cbc9eb051387f744e09018bafe0e8ace2ef9d804c8ac8b1b918502bae5bb3ca80185e5ac09979603e4898a38f133cdc10303b9df0589b947f4c070e5c5019ce21b98ce01ae148ad10503cc91f74d07938645d7b10119df090c87972ca6b60acbf6a90607facf14a001dfd55dc40693a10201bc8f040887e7bcff
def q42 : List Nat := eval% seedRows 128 0 v42 []
def v43 : Nat := 0x1591d50cc4bd075ae3870606d19f0af9ba07b2be0003d9bf0eecc458c2880627c6974feb5e94ba07edc002e0c60db481022fcacf082ed4ff389105ffed4ac1ac0803b2f70007d2bf0003838703e6990dd7d60820b9ef6b8a13cf9c02e2cb020297b70947bee702039f2cd40af4912fb2a3529cc0050dd2871bc6dd01b6d509a4810504adfe97028b709dd954c1ec0bfafbbd0409d9ef0504df8f012a870501af0003ffdf3af60309b3e7030ca2e722b1c91104b2b704d4a20007c6d711d0b40008948f000397ff0808e7f705f28a0449c28f0f93f60321dbc703db910107bec71bd19d10cca806eec30012e7000693c70001af0382eb001387ff02c0e8029b91050586f70256f70306abbf0602efc702038dc76ad2b10be39502b7ed0418b2c70fcda15ea9a00b01dc9f029fa605ade90925ebe705bc880189f0029ea40affe50016ddef2ebcb1051e870a0194970903def70402d2ef0301f3cf04bfa447a8dc03f29409de9b6da5f003019704d69607f7831088d4729393060ad7df06b6a90a019cff040c9ce702b4d00102f29706e0b003818809e7a805f5db109c880fed8d010c97c709c6ed25d9da0c0996df030996c9d2cf
def q43 : List Nat := eval% seedRows 128 0 v43 []
def v44 : Nat := 0x3eab97791b63582880027df18b9e078a39521ca980501c3b741ae99090186fcd705f18512f29c052bee975de023eefd209fb816f6fc4292fc0414c79f037dd1ef0bf0fd1e82f80195ad04b4da01828ad305dfaa0ab3a028e8b003d0982bba901dd2ac4ab2d50101970405f7018d000a9f01ade4020f0406c4df0108aab702b783050cd3af2ad0fb02019eb8d705bbfa0941e18f0326b7870d079df716efd3071985f3bf1a828006d1f1048be31aec5fe3dd0ce8f504029a85ff0702b485a70a99cc24cd2bcd8604e801c587b34ea6e80101d39f020dd6b0f7004183b749dabd1bdeea018c02a6f402148f044085e70b04b08702e1d80017b1bf0416b18703dac0ae0337bd9f3accee0514a70a14a18f1d8ad10fdff95ee1980450d712dd9e01a7fc8a0503e3d2f71bb8a101808cf501bad4b5070efdcf0002eaebcf03188bbf0bd4c30dcfe405f083c51cf7de03bc85043cf8ff0212870ee2e3090192a70501dddddf05a6e8c328cb01b69b8102a3af824582d80288e9ac0304e1b703efe70014a740d00184e2a6030486b70223c72a9aea0209daf7022e90972ffffb061f047fef0a08dfaf33f3070195ed9f0409e8af26b4ba0503e6970405e2bf0509dbecb4cf
def q44 : List Nat := eval% seedRows 128 0 v44 []
def v45 : Nat := 0x3b6e00991a106d5ac0115b9ff0cc5830110d9f7059dfb04d3fb050ca1b7020adeb70d99fd020c87972de7f00720afb70405e7bf09e7b0b930bd0b5fd70405d0870602aa94870018a1ef2ec50122e29f12fccb0302fa97050cf39715a7e81cb9f00101bfa730808e047d86df0527f718c8ce0b87c623fe041cabff3ed698083a87080bac872e9def0619f3c765d9f9198fb11501daa4b7010be48f0423ff0c3ffeff0101d0970412e4df0c0b9b97000fffc70111fcef0428a7970740e28f001589d70535e70775c3af0504a98726b51398db0be4895accdc07f8010dd0a73eaed30033f59f030ca1cf7db6dd0633d3ff052fcc8f7895860512d7ff0104a3970ffd060791f705dc8104c49b0408fb8f06e0b50b21dfbf70d8b411cafa12e9f8030496a1b701e39ef00102ededd703e6b50ae7a59001fcf6fe01b78001d09b9205a5a82fe20c80a9027980a70315ff040f070bff0802dbef080eb2c7040fa8ff01a4cb070bb7bf02c8c9043087050f060bc4970305c2ff07cfb97788d305f0ee07470307b4bf03fff801dda90405f0d70a0c8c9f017c8cef0d9405b6db0502cef70436cee777e2e10706b39f07ecbd0209b6b70602a6e1e70202909f33b0ed1df485036ad3a7070ba7d7bfff
def q45 : List Nat := eval% seedRows 128 0 v45 []
def v46 : Nat := 0x27d48602efb40202bfbf15ecd301969fc80996c8032ee8cf0304e09f22c2ec0414fc8f0314cfdf0245baa713f68009de9b0691f813e7f804018cd3e713c3fd01c2a2d3051987020dbcd70404cf0d398f03069ec70ba6bd050bffd71db2f9b80511bfd7030197659deb3eaf821ea28c0146de8f0215ca9f02f8d90121e1c70606e88f083fe9b718f0907cfba34bc9f602c7c48a51ed9b1eab910dd8990405c7c706249f07c3e401c8c3c139eaa0002e9bd73be90d89ad05d7d50920c3d70b81bb000ecef70919c7c71abd0d9b8a3ae8844c9efb01b1cf950c44a708370a12d4e701a19c95fd0dbea3cd1939f2cf1050b1ef01ab9cc908880015e2ff02e8cc063db79f0204c7c70425af26b3d803bed40f8080069cc87ccbb52bb6eb0504e7cf02138acf3c8dc005beb90a158bff074793d7080cbf870313c0cf04128ba704b9a30a0898af120181a6a70b7fafc7060da1bf061a94f0e703a9840cbd850347c9872de52ed4d10595ad1ef693061397af0663b70311d38706049ba70a54a1d701b58d910218b733eac00612c6c72ae69d0465908f0b05fdff0301f0e701affbb44d978804849808088f0ce4db0488b51ad5c80403ff0802c1ebd708c5ab1fe6890a13e08f0ca3ede9fc
def q46 : List Nat := eval% seedRows 128 0 v46 []
def v47 : Nat := 0x4da3ed0cdeb615fd8002949dc00402f5970fdf8b089bc033ce1ee4d5079beb16fe0effcc055ad2af08f78205fa8405c088060bab8f0809f18f1fe79b020195bee7030fc8ff04208f040183afff038897b14ed2c1120c870a10d3970005b7d702b5d9d4001da71a81a50dade19d051f041fe70613ff03018c8f0313bebf0205ebefa70104e4af0104f2d69f70e0078beb05edd801b28ab02b910ec4c80387a81dab02819b05d0950406f0f70de9880509ebaf04faba18e3f801fdf816908304c7d1012e970805a4879f4488309bb408c98b0203aae702eded01a5eaf104039097000fc9f7057eebc7478bdb4bfb02e68ee27bebb001bccd8108ed8a0201849dd718e53ba1ac07b6ba25d5cb01d48be046a7893ae5dc0bb4f6952df7ee4eaa8a088aa41fbfdd0ad0f45ea9198139aba00026a701ae0185c406ab98519799010df8c707a3aa0013efd7159b80188ff873dabe20b601528f079dcd1305e08f15f309e9f310f7d957a8c2090bdf030ea5bf0501acef0e1180f7015fbadf0a0dd0af0a05f28f020294a702e1e1046788af29d6fe040df0870743b9b701add9c06dcd0ab41caa1487ac0de584c0ed
def q47 : List Nat := eval% seedRows 128 0 v47 []
def v48 : Nat := 0x1bac59b021197ef4eebc80207d2fdf726e427ab10aebc4ef6ac11bea4018faff31bed940fc4e84ec58257c29810a18803d6a00206f78dd77492ad50d122e2c12a81db5780e516898e96040383a7040ca1a701e6bb0a87f804e98c052fcec7042fd0e70510cebf02019faf01c79e8c0017f7ff014ce5af0430b88f051090870811cee70702a097050ec0a7040f8fcf080bfb9703c4f596156cfea70805c2ef0315bce70401ec95ff0188989c031ec7df0b17e08f060196e68f0802b6c8ff130f84f707209ffa8f08be9112b3f53798c5030489970451cf3fecb6051ec1c744e2e001b980ec6afa9501a5f90504d59f29c7e501f50001ab9f011192f7012ddd8739a68b0183c2de0503c0c701b99ef5112bdf0a4caf0d15f5ff0803fff70bb3fd0b25909f0f0fdbf70401b0d1df0d0efdcf094c970501a3a2a762d7ea1dd2aa01bf9fa301d78ec657ca06b5ef0544faff0829a7e7019395f0118b98006f8ea74a92c32fdba9023cc7cf08dbd301f4d5820b2c8f4cac02088ad70604fc87080193870df0e603f4b90501cdc70536bd9732f2dc0306bcbf298a3b9b0bcfab12a68b058ab120e98410bdfd05c8a203c5b802914c2ddb3cfecd31b3b26ebd07b8e213a7e80efe8a889c
def q48 : List Nat := eval% seedRows 128 0 v48 []
def v49 : Nat := 0x5d5ca0a18ecbf17f6e202859c05beec0a0de3ff1af2ba19d223a502109f0ae7ab32f2c176c20bb1e05ed859d0fc179ace030396f70703fff7047ae1bf26d082239fdb033aacc7044ce2a70209bea703ebd4c22ca5db0721e987010fde85b704fc07669f04f66bf506109f87090be2870218fdaf6a90c401f6f49101b48146cecc0189861ae8e825ffc612d3a4020188ff0604ac8f0511f78701bd90080abcff0f8cab01a8c4ce0003caaf080e85f753c9079ff18802ffbc4eceda020bb3ff1983800a318bdf09b8c114f2ec03a1fb20ed9c04ced105018bb7a70c95a3024fbf019b9ead15c7a42da2db17d4b00830d0e72cf8f2002791d7019aa8eb01fadb02f0a7ec060189d703118abf01b9bd040dbc8f3ac2ee01e3fcbc06e69801f68bdb02da83ba1cca9068aabc3ada50bb820601f28f0bba15d1fb01bcb9930158df12aef017ffd026c3be0996dd02029eaf0108d6ff0501afdf0318e5d70502d70adf910911ffef07cbe1a519edf901c316bdfa030adf24f8e50301add5d701abb5d40b19b5df0508a2c7a723998d0387d5e51fa28a07f68931eb954dd4f90ccad635b3ac0cd5ad6db2bb05fd8408c3fbc87de19b0010f3c4b99f
def q49 : List Nat := eval% seedRows 128 0 v49 []
def v50 : Nat := 0xcb39f017dcfa703f4fde434d3f40407dbb70c978c0509ed8d9701b5cb9006896ff50da0cb01a7efc504d2a2c310bb9804ffd69c0b09f28f02fafe892fed01b1fc0101babeaf05019bf70214a2cf07dfa933fc0202a2afc7020c9f018e9e66eb80030bcecf0f4fb8d70606b2a70159c4ff040190fbd7010d8bef3eb9ca060a8f0dacd70201d6f1f701fee8cb0199e9ca1286bd148d82018af2a50413d8bf0cbacd084adf22f21f9fce5698060ef1870003b6a740b8e80daa8a15e6fa0130fb9f0210f68f59a4d0013ea2ef030b929f0294c21af485019789a4010da1bf07309bff1bc6ab638309a8f013a5cb0ae7fb08cfcedb08acb101b5ddb806f18d1bdd9c5fdeba0318d1d3df12f6b8010d81b703b4cb0c010db58f11d2fc0b0be4bf3393c6045edb870401e4b3e74ad8d4020c9df70ddcec0602e59f0a83bc07b6bd07b3cb0504a0ff2cdb8305039cdf07949403068ed701d1d9b9041bf59706f3930107dbe7033f948f0101d3b8970c1388f7073dacff0efdc80cfec4091bf1c727dcb303e7ab02c40363af31ad508b19bff5045f9f0eb6f2019bc7ee0301e0c8f737809c5bc601e385b34483030cb3f705cf8b01fff80a89920447c712b1d6d8ec
def q50 : List Nat := eval% seedRows 128 0 v50 []
def v51 : Nat := 0x2cfdb2033cff3aa1a40bf8e30471bf8f040bfaff083f8487061beda7014c9705f580ce01f68b01e5861089830007f88f0241ae8f10d5fc0058a8a703e4d2f00efdcc012282b70002ca83b735e3b901c4bfa30df22e84fa0866c78f0232acb7017aafb70201ad80af0705f70292fbbd3c8b990119f704fbc217bcc201ff8bf80cb7d808f68b1a9c8b01948aec007fd3a70ec5e621d08b03149dff0f839a050f010a87bf13a5850482940067973fad9f0502c8e7046cb69730acee09b8880282aac80bdbb9169dfc2aeb9d42b7a40306e70c01958f14c6cb07efa43df1e802e4ed04b98a0418bed70dea9c0102c7052dc9dfd70d15e9ff080b95df0a04eac1ef032995df3583c805928a02c0d1aa02b1c0a306039ad7ef40e901d289cc0cfecc0aa6cd0207f88702d19104f88fd62087841bacdcfe6ccbd815ac8b0303f9af6a91db0206dd9f0019a5ef02d1f53ba0a91304e5970693900305df0186e3f40508ede70203f7bf1fbefd11fc0107e4e6871ea2034eeaaf0195979c12a20ddc13e6b40034cf13c3a85d980739d3ff4f9e0254b3df0188b4990a158cff55acdc14e0931af3e7090c93f38705d5c9a529b9dc0887ed2089ad0acfd9a10101c8c59713ffdaf9cd
def q51 : List Nat := eval% seedRows 128 0 v51 []
def v52 : Nat := 0x6e2a7030591e707038193ff02a2c3882fd130bccd17c2c501b1c5cd01c19527a3ea0113aabf0437ddbf001087b70023d2ef050ba70204aad7050ec2f709fff10481ab0701a9970252f6cf0101a7fc8f13a1fae322e6dd025ccf088ba202b89d0017c39704758f023786ef0040819f0328a38703c4b1dc08f88803659db70206dbf702349ba701089197044791d77ae58401f9fae030cfe301959d36df94037de8870a0190b70c06b705170117b9970608bfff0803f6dbff0801dc8f0366b7f70603d19f0b1584c7030eebb7053084df035f8f08ead4040f80e70d07c0870d11f49f0701cda7a72aa9c208028b878f03a28501f092820180afcd0518c59f05088ca70c3daf0b5f89870417b4bf0287d4ae5bb7f0056feba70801df95ef28de020a82af00019709248af7011691f70699a925b5c40030f6df00178aa702aa99e56ac7d70f1382f7080bdca5f7050efdcf05c18cb42280d114b4adf30aa08a0ad4ed09a2a1060188e2e703eaeac8033fef01d4cfa119efb30b0debf701d3a7b40b8caa0001f3f5df01b9d204c5a80216edf70305f59f0309aae72bbad408b5d10406bf0501b0b70b819203d2b99b07cfe10d16aadf0bc2e301fddcc8050a8f0112bb970202efb70ce895030acae7003594cf0174b1ef5b928a10c0fa0303b7f70302f79f0205fb970516e4cba5ff
def q52 : List Nat := eval% seedRows 128 0 v52 []
def v53 : Nat := 0x27a9b96796850103ece70799b30397c2b20994019b950006ef0219f9c70aa4d036cfe9dc05cdd004a4cc9e239fda08b38001b1d979dd8b01cde0e90279b98f699e9a0318e69f073fdbaf0d03d7e7010ddee72baaa4509feb0046c702b88202bc92d30284d5a005e0eeca068bc8081083f711acdd14e3e32ba4990133ff06018b8701bcf806b1fe08fc9d14c5fd0882ed037f839f068fd00ed6c001b2addb01e5acd01fc9ee021fcabf14b5cb0c9cf208f7f90011bad70b83980422c6f711ffea08b89201b08c0ca49c013f8f14c8cd64d59a000198b7ff0202e3849f03019cb7127ee3cf071ae5ff27aacf0f01f8e697000180a7010b8fef07fc004e87051a90c70282a381219ce51f8b880255f1df03fd5fa10bc9eb006986ff0302d7e4e70501a699b72cc49801fe07018cd4ef0133cf019bd5021897ef030199e70bd8d433f2e500188b8f00048df5ff0d19a8cf073597e0ef01aacbd223ddf10a31df0219a18f0730b7070bbcf70826c487140dccb707f6b6070bdccf0503fff70713ffcf0501c1eeaf0502b9a3af010193e71ffe890353baef0233b70304ffcf12e0860705ce97005cc8f704019df6a714a4d41d97ce090aaee701dba4f90102cdbf0012809f63eaf9019abcc018d591b3dc
def q53 : List Nat := eval% seedRows 128 0 v53 []
def v54 : Nat := 0x1887c249dc10b185056b8cd703118aa7058fdc0ec4a40404fcd2af33fd01b4f9019fb31cccc32d99e2309b1ff5b801bd95c10705f8f7010dfb8f0ef3e903a1e191040c87040c8e8f0188f10288afeb0630badf0304e7b3b70158970196cb1ffdd80221e69f4eacd3091dd1df19e0aea90b4c0102ffbf1ad1d403109ee715cfb1b00cf28d05b890038495de0110cac7298cd44ddfad02819e0d819b0428dde70bc2890103818700028ee7ef08e09f9b0c4aa4f756ea000bb7a70202cdf2ff29aed372918b0194ead339fef0478e8007eaeccb32baea02a5cba902109cff63969411cedc0190f9a906fcc202018298ef38ecc304daa99a015edee73cfc14f0eeba02d291e014a1019cade412c5b80171c7c723ee9902b8f931c8800fbee901a1a39e38bff33fb0b004f2a122e30297c8e00353af031b8cdf036f870c04058ef703a39a0606fff746dda70b29cdff0401ab849f051ba4cf0311d29f032effff01bfb7d90519c29f011abdbf020198d087011783af49feed09af8c0401a4d3d729cd814eb4a0030ea3e723e1f00101bd83a76dba6ea4dc3596fa0002a0e8bf16a8d0038bab46dbd02694835fab930001cad9ff1fe9d9034daa9702149fd71bbad4e4db
def q54 : List Nat := eval% seedRows 128 0 v54 []
def v55 : Nat := 0x1cde8110fed602f1ed9403d5c11ca7a30183bdba040f8c85a769eed303f69401b1d0a101d9afdb2aafcfba0421a0c7099fec0009aecf1d9bac5482020f80e71f8df1041fa0c704219eff035f81a7041fdbcf0360df02138d870304ad87bf002abadf012fef7c9444f9a62ff7eb035df78702018fbf034f0a70f701ffffe40105a088b7131ff6ff08019a81b7002caadf0101af03cea42bfbb20803d2bd8f7b9fe9047aef01019ed88f0612c9af0450af870c03ff0302acd78f0545cb8a8753a910a8e00325bdd7033e9fbf05b2911ae8bd032a85a7053cb8871092c37d9ea001f589c2018dc5e47afede3dafa80148cf0bd6b3014cd1ef26fe930cf6990271ff093d82c7019183d20116c2a7058d8b040afaf701d0b48217f2dd0efeae02e2d4fd0c38ef0a01f7071fb8970960c5ff051efb87073cff020de8970502f188d70201a481f7033e909f55cdc3018986e404858eed034bcf9702d6c4930ea48a0302eeb704d6c803acfb0301ee9701cfd0e901ceb3fc0189afc30c36fa8f7af08b0dfea2108feb620cd0882cdbe906e28a0106bed2ef0306a6bf0ed20ed88a0efab5040d83ef15f3f1016289af64cde34880a94bf18827d4a202db1fabf202a5b8a003b6e31dfbad8d8c
def q55 : List Nat := eval% seedRows 128 0 v55 []
def v56 : Nat := 0x98ed60705b7b701bdfa0307c711e4d30209b5af14b6b210d5a92c81e315e1f811a99a239a033789c70312be9700018b83c716e0eb0194a8b309e99b0608a70b03e7041689d70203c89f0aed8212adb60105a6bea72107d782a97caffd0802a70521d8df05049c870110a0af051fca8de70801b28f37dfee02ab8afe00049bbcff3fc4a00023ef49b99918b5f90746c18f003687036e87053fe1a70302d78c970023acaf01a1a0020ed3d8ef3082cb5de9a630f8db77f2ec37bfc21d942b9a36f9ba25a79001bcb1e2082484ef05258cef28a5e202c794956490c532d39a0002ede1bf01ddddc205e4c9ea0345b723eabc44d4010ffecf03fee5032bbb9764c1c4039394c20134e0ef09a6cbe0002ea9f700049bf69f02b6e3a2051ec3af11bbcd3fc1b833e00011eabf55dc030f9bff070291ff07149a870120b8e722ae9e0208c18a97418eeb0e10c1df06fb90d902329cd744f7fd0133948f02dacff9139b9c8a0101888f1c0011c6e7050390df1fc4ea0006d6dec706e8e95fdc27b223c89902f1a2b101d5bcd30315baff10ebe5e030c3f201dffdc20a89eedd02f4ab900201a0e6f71c8a810c9993e131a7a202ded6a12fe5eb010192b4a70bb3b901f9c00063df21a8d6eabb
def q56 : List Nat := eval% seedRows 128 0 v56 []
def v57 : Nat := 0x727ff0927e4ff16a2c202f3ce01b3dedd09f5870d04f8fdff018593b2070bdf0102f4e7020dccdf0201b5f38701a5d7c9091ae5ff0301d48fcf2680900021e8e70698bb02038cf9ef0216e3c701a0cfeb01fa000393f71c98c102f2a1db04288f0133948f0111f8a739ff9564b5e3029bc1a30282d6e127e4aa0ba0a00db2aa0b61b0bf04cdb50659cba727e09a33dde267940aed821395ba25c4912fbfaa00039bff01e188b96afd9201a9d901bc8b159abb1e96c2001b96e70195f802c7a0e8013a81b714f4fb0a1ff09f2ae6e411c18220b7e912d1b50dedf97b8cfb10b1def606f5f903a9d0fa32bdd080032bff0419bf25ef85338810d3fa03d09a0403b3b723e5c606f0d046f59a0417e4970185aca4108fd60501af14e983091fefd701fed153feda0003d7fddf0dc7d3001af9cf031c9ac701ad0195c4b005f8c31efc9305bee8001096f73ea6b51698d30107b1cf0459ef1ad40482fe67fd00168aaf0010d38f0001fc93f701c6f4ac2a89c3049ab3ba01cdf0b50d0589cf30859b0569eeff000bef0401bf958f47d401f3d90006d9ef027df70002a9af051692d7069e09b0990eddc30503d0c702d5adf403bcf9f40603fa870012adb70550f0bf3183ea039fdcf124e4adb6f9
def q57 : List Nat := eval% seedRows 128 0 v57 []
def v58 : Nat := 0x5e5db84048ff0c3019adc01a6dfb001b29b02fbd11196e8319fb003effae923d8a14bad8601dbeab43cee8b01ffa6cc0305df870ec68a3ce100018c90a70e4fbf0546c5df0002efc73cbe024eaf04b3960264d711abd30682aa020ef2df01b1ddac0004f9e3cf0915cadf2ca9a56ce5e0005587f71ad1980001c482ef04e8a98b0935ceaf1784ba0009ef5ab8f99e055ccbc71de9b3093ddbff0401af0a2be9d70904fec3d70398d79a109cfa6db5d81095d20035a73299f43ab9e20ac49eba0201af0329a98713c0b20505f8c6ef02d4bce24eced101b2a2ea08f0ca9837aff7cb0301b89cdf0dbce317b6e802b780f81dae9b0b98f24cd4ec2490b40101a7cbbf36d4b13bb78c39a4e20210eeca9f02a387900001970636e744ba0628c897061486df03a5e210e8ac2996c25097990339f5970202fb82f70201af0a50d72aa1fc011089ef0702c0d70aa1bc0501a1d99f6f830603db988f0a10a497ff39810a6ddf03fed1b1073ce0e70c8fb2a2029d860013c0b74bb0e3018fbcf212978913ddd8892fd38103c18902dcbfe6022ba3f70208f1ff01f1ffb108fce1a116c5f2ae020cb1a5df0110d6c7020190fac708cd82860ef4921bb305bbdbd3001db1970d858903278fe701b7bfc626fffafa89
def q58 : List Nat := eval% seedRows 128 0 v58 []
def v59 : Nat := 0x101d48f0021af14deda0382f40aa49dac01a5b18d158edc09a7d801aaa86091b80015d3a702cdefa8048ff4820373e2870502efa4f70a0b9f082cf4871001c0c7064fc7071eb0870a20feff000791cc87072ce5af051bf7d70401b5a7d70a2f8caf0401d097044ef3df0531a9af2df78e1495bb0e01c8a70b01b6a7030ea9e7033ab4b70403b1e2df42ce04bb9c8b0001a7b70403e8c3cf01fe85f22eecec418de10241d702018f949f022fb09f05f5acec07018f87ef0d2fd0870503bca4b7043a8cef45b333d8f01dd621c1a5056497268ff20a01bbf4c704c5cc8c050da8b703d6d8e90d1eacef18e8a6108d88d607ab8ac10b9995f35fe80385d12991f8b00028fbf779f80003d9e70a90d5db06dcf1c801bcf2e84b83e001d997c830f4040aef9706048f0030fdef000f9f970334babf3fa4e8003cdf0701839f012dd3e70fa8880e9c8305048ba89f27f4cf015789bf60f8a90101bfca8f001bd3e7012caba76794d90544d0b73eca810431aa8f070185c9ff3cfe2688f1030182af1eb5d4018bdf940a03e6ff11e5e801a4c19e0102e6971ee39301b5a1ea3fa5fd06019f870a3a939f0407f0d2df0301bdf4bf02a181d30104fb871fdbb3020efdcf08018ee09702a4dbe502b4edf904a0bda001b0fe35ddc1030f88ef01059eaa9701daf7db0333ff0402c3f8875bc1f3052cfbc4e4af
def q59 : List Nat := eval% seedRows 128 0 v59 []
def v60 : Nat := 0x4990847b8f9a03aeddd10180c7b21bc48829a6b10da9dad30180ecda1bf88a09aba423e0c222fac403670103a1ef22e88c0ccd8a044afec70501cbcaef0003c2e8d713fcf001a39b91029ce1e064e458d335929901b3d09316aca8689fa02dc2d30106f6bf01c9e4930899df98018d89a50602b8e707319c870301ccdbf72ce2cd090283f70831909f050295d2b70805e785b741b8a43baa901ad3f14ce08873aabb04b7c824e6830dfa990068b7b763efba05c6fb010883df02f7f0e47afb01208ff72cebb21bf4e9028fb3be02bddfec03b0dc1ae2c906029ac6f7040285ff0130def7040282874ae5cb021798f7071dffbf7bc8cd0003cfa29f0222b1e70312a4870303fec59f0763c5f1a70304f582a70019d6af1581a82af7b00403dbf3cf0214c1ef0dc3b704a65c9201099ec73e99a230c8860030cf0149cd97020588cf0333a0ef2f89aa0a1092a707039c82f717f49a04d9d2b072a4835ec39a49f3fa22e1fa048f9e810cd6e00518e5ef3a9017ffd40addd303019db7871202ce97ff03bbeff00201bf9cff52a8f7050396e8c730eca202f4d6a403a5c89822fba354adcc65b789000bad970402f995c75e99cd0119a6c75bac01c7dcad60e20f9e9e0523ac871a9cd615bfb0010795edbf23cf8bf80430aeeffcdf
def q60 : List Nat := eval% seedRows 128 0 v60 []
def v61 : Nat := 0x2581ca039baa06a3b9000ca1ff12e59a07c2d80284d5021e9d871af681448dea049d89fc16f38a11c0f9f975d6eb1ef1d10317a5ef0102acb70060a4b704b8d8853989821df8ac01cfe8bc02a091eb028dad981be4c263ba0ca688dd02a9ebe175edf249c0cd021de7ef0191d854cff003f5b3f90201b292bf50c9d075f802f0d00e86a802acf69101d7f0eb0508d6e9e701f4b2c30001d99ba7042ddaf2a7018fc29001fab101ccc7e11e83c3014e9cc740faf80602cabaef2aabae07909e02dca8a90354f4d705d49df40928bf22c9c30816d1973f8ff408a1f115dfca13ffc806038ced9f0648e3df013993df02c9c6aa019cbad60521cf000197010394df01959e0481b0850129d197080dd4a70104b98be7017d970161c9cf02c3889e24a501d6c602c89026f902ca94e504c2e4bd0130e7ff01d3b588033782df01a5be910253fe8f0002e5c8ff025cefe73df0b140abae02a4b5a90201da91872883b90697a2ec0324c70201dc9f014681e76da0a0d40dcbd908c99bee3c930df4d32cb7e018ff810104a4a745b605b9ac03caec039bdea965b0f363ae9522eec20772a7cf6eee7894d00dc6fb01cbd0ba016c970001b0d5a7031be8c70194eada47809034d9d2baf8
def q61 : List Nat := eval% seedRows 128 0 v61 []
def v62 : Nat := 0x1f1e4018ce40002919f43fb0114cea76bdcf30353faff0102cbfdf701e6d0fb379ea301b9c08901cff5ba042da6ff022de2d7000282e70205e39e8f090181870802f8970657c8e70201a5f5870749970b21e7df0719d1a70601c38708a3df0505c4eb8f070f9f071ff0e70505e3c2c701a9e8d401b5c98047cbfe79b3820bf799920bb18910ab810315e7df0203da9f0c89fc13f4951ad0fd0197e6be3afd990929a6af0307e0cae74093b07780da01a0bcd60073998705fcefe105e18ced1ff0f90c9f96030c8fff3431feec040bffef08a203fff502e18b083dfebf041b9eb74dec960202a3f8cf010194b7012ccf0212c78f4ba29e007cf72f8de37bd021b8d001a8beb3020df0870ea2f40588b8a601aaeb04bdf1019df201b7b201df965593c80140b0ef0195acc83286c618e78202e7fa01ec9f91019ab1840206d6f9af011c81f70504d2e752959943ddc003a69ff80203cf010285ff11ddc10327e0cf044e8adf03e9f801e9e990020480dbbf0275ff012498ff0216c0b70401e78704c8d20121dca704cdbedb0809cee6e70158fccf2495f80012e70027d3a70182a5c9023a83d71bd1e20233a38aff03d3d317ffe39a01cc8d0113dca9f71aecaa36a9b061ebf0018296c4049399b955caf11bc8c139d58a9cce
def q62 : List Nat := eval% seedRows 128 0 v62 []
def v63 : Nat := 0x4afcb990406fbd0ef073ebf45b6fb3a82c348dc8a0184ac8b0243cb8f0692d2f6099a93da13aeff880419b3ef0103fdc6ef02c3cae00ff4e80501af091dddf71ea9ee0428c09f018a87c31185d782024080bf0dd3f2e964958b0247cb9701a8f0f201a787a303a48e890001898f05f684ec229198f80dbd9ce806b1d94390b80204cd8f03fcc4d104d39a04dbf8d900528eff1baffc01688f0122a0f6d746e9e803aeead813dab0db0027b8b8f714a2070380b2cf1ad7c907c101cafb01bf9202a6c605c5d5f805e2afd04087b403a6f3a10718c5c88703eda0ab0184d2c30194b4cc01b08c02d8e8c801b5900158a1edc7020edfc732a1ed1dbf9b0a0481f71cfd8e023fbd8f0001cbdf0734a7040182ff00019ce7013ba2b70c01c1b7003fbb8f0102809c9f08f6e7b30babe90a02d9871101e9cae701208ff725fdde060fefe70729e0f7011cfebf04019fcf0783b30903dd87053b83c70c429eff013efdcf027f03fff7e609fdeab51901c0871842bfff061fffff0803bff8b70001ac87e7020c8708d9e4964c8bc254f5b105099faf3bf3d0017fbc8f0ded8cb40184b6c80e41ba8f060180fdccc702c90245f75c9a8309d0b306bfa1090e85b70032b99701cebdf90201e1af47878d0703e7d71bd7810108f2a4a701fbf7f353af9829b4d240c33d9eeecf9c
def q63 : List Nat := eval% seedRows 128 0 v63 []
def v64 : Nat := 0x1c6df0392afe301a7fc890395d19b0f03a7a76bb8d802a6c0851e87a305ece202f191b328e68d62aa900ab49a2193aa001cd5e7072dcfb702dfc31fe1e033a0e916c2e80905a2bf0822b8df0885d30818ca870296a60accf004a082c80c6eb3df04c382e84fe50504c79706e080aa0b6ab19f07028c8ff749fcc054989810f2d746fd946fedfc03ba8801049cff01f9b211e4a10c8cf90023eeb75fd0fe01e2f4fb029dc2f30107ef89b7309b2a81b846c6ce3498b9089dddd3050481d71eec91003192ff01beae01b4998503b6baeb2dae920496f802e1f8d94acce905018ef717dce10409c6f7001dc8c746b4820392badb0001adef2fdbba03ebb69b0197cdd5000194bbc725fcf9030fb1cddf0746c7c700229ea70803fdd7038a9b0319e38f053ef5ed970617ff03999e0545bee704b78ff14a95d807b2b2a801cad3fb5fd4a102c0808d053f024990bf030eba8f000dfa8f0805b49de70802ec8f1dd1dcfc06a9990462e8b719a0c000029ca38f2deda20101beaf01c09a01bed7ce70c3bc028cd91a9ed853b7e109deea3af0f80301b7b99f058eb026b90185c6ca013f86870701e1b48f1ff6d90968bad7030192adf702ddc09c1886fe0327e19702bce49b03e5d37ac7e5259cf802f79dbe04d9cd8546dba1acc9
def q64 : List Nat := eval% seedRows 128 0 v64 []
def v65 : Nat := 0x1508f01ae8127b08323cd9e2d80f80201b8b1ff0b01af014ec5ff2bafda0406e6ebbf0021e7d4d70787b6e00178d78716d390b305859901e4fa890450e1bf5381d301c3b1d90183f4f8289dd8b333fd0233948f06a1a38d03b0a49c0150d720a477a4db0501bca2bf0fc6d18821dd9d45c4cb852685821483e1f80b9ea8c806b5860003bd9ef702faf9e81117f76ea0850c0183f70167908f0ecce10e0997d7af0002ffb0df0101e7cf0623d2bf0298eed850e8e617bb81014dd98701e3d6c80533c88703f6f0ea0389fe3b9dae090e89cf16d38b02e6d9b1068eb5ea05e80001eee701d8d5069fc38203018e97a706670105b1b3e72aabb91a97a24fd2fa02a296ca2fd601ddbdd02f8eea0238877c8633ba041ed8cf04a99d28f7fb01b2ea003286af034df7df01cef301bee2d272a3e909ddf807998b012bf70241e8870033c18f049980033598af168d8205eb806ae1f82eddea0004b6a748d8e203c2adc201c0b0e237ce8933a1f80802def9a70416970102e88bd709019aaf6b97b631bef00201f99bcf02baffbd20e183db05d3c28108b89a06a7b88c5fd7c3900bc512dace37e3f402aeac0201919715e0a300199fe743d9fe1392a2011096bf309299013bf5ff0316870104bcaf0218b08f4ac585f798
def q65 : List Nat := eval% seedRows 128 0 v65 []
def v66 : Nat := 0x1e9b0116c2a70201b08f0016f0870802bcbc8f0c90db0402c1cf058bcfb30246d59740e3f30217888f14fcfa062fef0903b7970402b78d8f0442acbf0482cb0307d5968708be9bf003aca38102bcf6b80301bb989f1be4864fb08603188b8f02869cb679d099017d96b7040184db87028fd0c40281caf901fffb02f88a9005daf7aa011fb59f7a98018b80a10d9eb9f902dee8b00d97a10603eb8ad70296f9a9408af00202ffead7038ea2a20304ced723ee990cb0e13dfeba06bf95a00008a8dcff55fa8216e9029ce0ea01b0de0bdbc9d223d68032add1029d9fc96890025e828701d0a6c101dbdac92af48b0189f7d60828c6af25da8933c5bb6fca0632a9c70427c9b72592881182f3030581a70008acbf013aaf4880f114bcca1e8fe20daf91e80285aa827decc219dad01897f9039ffd1791fe02daacf20001b7dad2c7067acedf0e01abff03d2eb891058d5ff0312c9b3a701dd9fd00cb2c4c808cdeada0d26d70557ffaf26d6b4020bf9c6cf059fcfc101af90018591a226fdba49c588069ff26559df8403ec8a02dcd69801818c9edb03d8f1800601b3b5871edfea7c9ca003d4c183029ac3900301bfa70537cea71d8cde23b5a0c60482cbe8199a03e5ea4de7f82cd4eb0387eef305f9dc9e3fa1f90548cf2399eb51fbb5e0cc
def q66 : List Nat := eval% seedRows 128 0 v66 []
def v67 : Nat := 0x28dee032fcd501e4a8905befd66f90f007e8c30009efcf0021e0e70101a2a8df3187c90503c6c8bf0123a70102bbaa872ae4c301f0e1024eed84e73188e60004d3ff028adaea027fc70301ffea870fd8ace0020193e58f020298e597007b889714e6a13fbd9806dbebb806d5d0920437f3ff01a7c7e60342efa70293c38303c3d28b0404d88703038f025af4ff0404eff7051bc08f0604bfff031fffff053ebe8f030efba2970203a0a0871360e7c70c02f0bf032febff026edb8f5e94dc1fccb40901bfa70844bdef041e92e70101ed9f003bd3ff7ece0307def5bf0a59cf07088de5bf22adb010c9000cfa9f07c2e1dd007ce69f0103e1a2ef041fd9a736d58b0701beaf086292df179fcf092b90870103fff710cff10901ed9f97030690e759deb6079094ed048bf0860102cd80b7218ad80107be81870ae184018d86e6002398c70102f5e701b1d0e30001dcf2ef01e2ae980ce9e206adbc9901ef95c40122aecf0320e993ff0505fffde70897b0b00018c0cd9702cbaa0251f484df44800281fa03bcaeca17a2d1900405ecebff02b0b101a4c18801b7dc8d05f9ca80010196870273afcf028ac0ee0201b6c778fe8e0ee2900689f31c968007d6ea9811e2f2011bfcaf0051b6a71bc4f808deeb37cbd402a3ea01c0bbf906a20032ff05059b9f19edf102dff5850003d882af5b949181be
def q67 : List Nat := eval% seedRows 128 0 v67 []
def v68 : Nat := 0x9cbfdeb039acea804b99cac01a7d4e90102f4f702d1dfa0078fa3e10fc0a10236fb870701add6870103a2beff02e6b1900002b5c1bf02fce4ee01b8bfa001c282c801f5a0cb05f8f79a03f0f38638bac919c6b0e653acb002a782a8748ac1018b9bd01784801da2b70101979ef759cda93781ca0177dec766eece1d9fe1010a95b1a7026bdef70003d384e70201a48f02b1c30534c7ef0a67b2973299d60002d685af669d9a0269aeb736c5bc0010d8d70390ddee05a5e6c1040b8dd0870404f0870c1aa70604e2b9d70a02f281cf0187eb9030ace30ac4d90002cbdcaf01978bd9066db1b701f495099fbee503f28da80190c5da41878901c4e9d001f095f845caa005a6d7e208e0d826b8a207d7f8ba0105d3b7018be4c90ae0e80405d0cee732b599139f850367cdc72483e60a41c1ff0002aedcff0106effcf70193eea403fcdb0bdb8e06dcb5e60601c5a9b8ef02c3e3ae0ab8d9e664c8e30207f4ecdf7a84820564cd9701f9e62ecd960164a1d70206cad70d0fe704029a9f0123f1870202f5af3aa3c30163b7001dafb70366bfcf3eb89b04adcbdc03f2e30ba890b80181b8ea669ab901b89fe14881c40108cd87df4cbca032eecc015ffcd703fff42ffef40002d3809f0603d599b70481fe85068febac77bdb00fe0860405ecd1bf0fa28ec107e7d1f801ac01c1906295fcf7a9
def q68 : List Nat := eval% seedRows 128 0 v68 []
def v69 : Nat := 0xea5f9b904b9b80301a1c18f03cffc33ffe902059adf79b1c901b3fbd802cb8101c1d3ad07d7ee900201edcf10c99802939feb08ff8eb67693e647fdf90976cdf706e9fc920306eccf14e09b887a9ac9017aa8bf0339dfa70202928db70a7cc4c739a3b90066c2b9f70001dc9f0376cabf2ebfff8074d0820127c5abef0b8ec2a101d29b983d8ac301a5b5e8036ce8df55b6a6077cfcf716f3d401a1aa900334d6ef0dca94801184fccb0ed09b823fd8c265a003eeed020ae2aabf6ec9bb01f0e526ede916e9ed0888d7d055c3b203c2d08004e5cc881ac6d6aa0181b8d23cb0802eefeb08e6d2b10234b1cf03c5bcb601fac6e402e291d172b52de2068889c511b4adc501b6eeca0201fac70103b2afff5389a9c80ac7db980004f5b4af7fbbca0104a4ce9701aac1e0041be1df3eb9c30589e4e26fd0c00404a98af71ae2a1079fadb179b904b7de67e8f903bd8521c481041eb9ef04018881cf0605c5c3c7070792df0201fbb9ef016d8eaf05979b9e011fffff0109ca8f02409fff02f5a9de03aa9cc0046eace70397aea324c9dd0001ffff0035a5bf098fecd00596ce006b82a701d6f30aa0b3020584b3cf0403d2bad70bc388b005bab0f109019efbff04f6ecfa03a1d1c2018fa0b204cec2920597e9fb0a0c8ce0af06e20070caff39c8a30131f48f6dbdb7beae
def q69 : List Nat := eval% seedRows 128 0 v69 []
def v70 : Nat := 0x10280f7013e9a9f06bda9e00184abac38d48e15edbf0614c2ffff0745fff70d05e7eff703f88ef20c80c5f403ecccf30481a5ae14d5090191b0df002af4e702cab38109b9a19a0013a9bb970e089bdf0790850877e3af083ec4ff10028398dbb70201abf70006a4872485b00103bc83af0229b4870fc49903c2bd40e39e0597cac50108e49ca70109d7c68f30d5c92b8f9d52ffd204c3c20103c093cf010389e736ada202b5d0f8038bffe901fafe33e1a929b0ba0103e4aba701adb040a18e000188faf702ad8fa0408de10b8eadf809ceab06f2e5021ffe8f0b52b08f0301ffff053b848f0302c8fc870a7baef7073fc5870501838f0201e7e703099ec4a701abc9c20794830438d3cf097d85ff0904cdd89f000bc29c8701cbc2f00bbdca98000ded9eff10daa6032bc3cf0401ee977cea9914f5a802e8ce9a093794f7017e88bf000193e5ef08fff48205b2f19243f8f934c38b0001b2b2d70285b502a5ac850818a49f0908f499cf10a99bb10a02e8873f96f10825c1f70308beb70d01ffe702068087020199b742e6ca2e9ea018caba09f7a9f9092dc4bf0248e79704d9960101d295870fe3c30a7895cf03cb93c84082b93ed7e039beb0006796b702c390d657ea9503bc8236d4e803f4aefc2da5cb04aec0c001ceddba0620d8df0ae2f2015beaf70184b2f502ad8dcb2a98901cbfd13efdb135f7e903aec69177daecdbaa
def q70 : List Nat := eval% seedRows 128 0 v70 []
def v71 : Nat := 0x9a3e8e16b96f20601ceadf70408bf8487028d8002baeb9909d0b7e934c8059f968211f586d60601970206bdaf080185f2ef74cbc3018ae9fb01c6c0920047d7f706018ad4cf0cc1e8c92199f0029acbdb1747968f45cbe101258ec8f70dc3b4a009eddc01b4ddc802e889e108f0cc880201af02dd87b60502c29ac75bab10acc2083b93bf0045a8c7010aefd74499bb0d01898ff7060184d08f031deed4870494e08b020c87030296a779f4dd1bb2b1bc01b3bfdb15b5a1029292d3020ae7c29f0201de9cc709889fa101cadbe201429192ef47a7a20189caae1ac4e88e0001c3f49f00128afcaf5cedf843bdb3eb01bef1f001cce3dc3bb2a3d803eb96f817f3883181eba00c8ce9800182eef801819cd003f9848d04ba0390cb07f4c02ca3e911c20bf90891a0010e8f82c7089edbb201a5cad2209fa104ecd9cd3286f1a808ba95f170d8b40056de8f02cef28a0299899001b3e7ded80204870207d3e7021887ff5cfdb226fc8155de0114d4ff013ed48f020382f741fe850028bb8f0314c18716aa86012d92ff3cc886040180b7c73ec923e991010485df040381a9cf12e885950e01809fa703d9b5e235fede0902898703319b870201abff13ae4fdcd80608e5ff07379b8f021eff033da18f020180bf010582b71ffffd57fcac0101bcbf0144bf010180b9fbfe9f
def q71 : List Nat := eval% seedRows 128 0 v71 []
def v72 : Nat := 0x30c803b4b5c400019fe9cf004f0064e2df0b8c96328aa001029ee7019fb0d92edca801c3e9853ca0c10133c2df18b3ba14d1a0043185c70107f9f4ef05d501dce8c605a7ada80203e080b7000dc39ef7040197bca7054387e70403a7c3ff01c2ec000191c6f7328fca03ea83983cca2cd3a62689d017aa9001a6dd34fc3deed0012edee713958819a0a82ebc8c18c2fa08f3ccc00202c8ef050fadedaf03b9d2f335dfb5018eb0880cebeee21df2fb54c48b010297ff41d69004a7f50311de8f20f9ce2486ce0998de05f4e90406ddcf01af9623d8a401a0c2d201cfe6e10401bc84bf01d5948e0146d0e703b89ea806a8958025de9803598eff11d99c0185dc96003dd9af06fafab201a4fb812cbcd163c9d805abf7ca40f2d90390c3f001d5c7d34bf882001edc86af0506eea707c0d30326ef0178eaf70011b78f0847a9cf149fab033de5af007df098d70121cf00018b9dc716b6e1024bbfbf0316c8fbff04e8a2b36f90e80001b71882810015f1e7007ab0a7059de94bd1b10501a7b99f0186c29401959ae4020f002ba8a70130e2f7042fe8af013395d70bbc9eb60307ffe779fd3b83c1fa33b3da05fbc2e4006292df04318d870002cdce8702a5a68e02a4dce20501c6df058998bb77f0a2029b8fe30054c59f3be94f80886689e503018df8eff9ff
def q72 : List Nat := eval% seedRows 128 0 v72 []
def v73 : Nat := 0x5abf3880e8ccc9d2f99b4a2039ffcfd02fbf1aa04efd2a14ffccefe060282e70991cedb02f1f6f376f88e0201bda79f06adb0c80301af0938a71d0101a1a70113bbaf01d9ddd00301aca18f0219df0449df12d0b9024ccaaf1bffdf051e9ea3d70487e2d057fae4900d8582c022d9e08c2aabd9f810d78a8305c19db232f78001d6e036aa0b0cefc3c70302e8a70767ff01068bd70be6b9010193b0cf05a3d00033ff18dfd9a4070196ffaf03e1f9a90401c2b6c70b049701f798a60bf4cda21483bf58dcf40166b3d7049496aa070da6e68f108ad00ae20103e6bf36b90005bfbf010cbcc087011a99ff01b4a2953394880001b0a9ff41d402038d9bf70248c5cf018af10705a693ff0001ddebf70308dea7af53f3a046a5d10103e8d70a05e9f71ffffe027289cf33bc4380e024bed00197efbb01e6f6985290e04cf69e03e9aaf80b66acef02eef3aa30adc102039f60c80008bcdf33948907b4b5be0102e88bbf61f9f95afdb82cc9ea29aff801779a870402d0e707e8e8a8015fd701cece91006aa59f7fa88b0b02b7c5970203ff0502de829f37e5c112e19101fab2c104bdc3904c88f4ac2acbc907c4ba8301c48bab900196b2ca2de2c81d0423bdf74a97ab00028c9cef04e7e1ab09998b01b5bef50101a7f70001d5e48f09c1b4880558fca70185a98b0405c3bfdf24a2ba0194dafdc398
def q73 : List Nat := eval% seedRows 128 0 v73 []
def v74 : Nat := 0x3cfd79fc01dbb0085dcfff0507e7974dbce80203ffff028cc977ebb110b4c98b0198eef10071b8ff42a5f144a2e319ccc80402aab28701bbf99d05f899f8031c87f705fdb0fa0d915884fe02fcd30306bd82c720bfd909b9c5a10202e697018ae28030fc9e2edbd90103e08ddf01918ab504f2b10002919f01aca7f50aa8960a26b8e7012ec9d7ff0107cde8970a0194b79f0604c0a2df17fca1db0203ff03c4ffb85ef0b0018de191017dddaf0015ac8ad70197fe01b9e6da10ff80fa0301cca8a722b7e37fbe9b0492aed00407ccf79f1df8b7c005f2ce8004be01d2bc60e3a9128a8fa00004bb9dc70690b504c1e6b503058be1df0580e58316d8ae0581aaf10232d38701a49efd032bdae701028cbd8719b9d8a901b0cbb801089cafef58c19802dab4e802f2b2efd10a01a7f8970501abff0624d8fdf740e1cb0689ccc827b3ac800601a6d8870101a6df55ae0352ec8f0201a9908724cfcbc42483d904ad8901c6d4d004dcf7a121b4a1d952dccb0001e2f8f6cf7bc6a935fef106e384d103a89bbe0ab29b02c0ead601a98ada6afca90690ec9c6ed0850537bdef589bfb0702c39897053e8ff7af000597d1f70182e2db0885e9c80703e1d70b9101c9f6a10706a8abff01e2ffb20bf3b8c90201a391f74398ea0afdaa0205eff70101effab701cbc1e601ad53a9b50210e080df50f0a201fef59d0501a3c98ce8df
def q74 : List Nat := eval% seedRows 128 0 v74 []
def v75 : Nat := 0x2e0e79e03c49c8a22dbf95797ec02429eff0281ce90000ca1b7019e86a978e0cc4f97da77fd990155fccf090c87970abffedd5bc7c000019dd89f8f010c85d756f79901c4b78206df8927debeb405b2d7a24ad18a04c5ad12db8a05ffee01fae18b006d85d7038795010190a6af04058edea704ef8bd30101e2ef0183a82399a50001c3bd877ca8d80d8d9eb303fd01c293e501bde0e001c4bdc8030babc28f0404bfff050f031fff3d9ef50701bba0970101ffef0004828f0405fdf738c0860a07bfff0114869f010bf9df0195bca60540bf870203fff7021bfd90970708f28f020880adef001fd09704019cb1af03f99ade3eb9950a0fff0904adef0a7bc29f0802fec70408fbdf1634e98f0340df030ad6970279a7ef0102fbdf013d80bf011dd4f70eeec70405c0f0d7040785c39f02a387830401b4f0ef025da7bf030ec69e8f03f591bd0baac68a27b8bd01d38b8a0301bdbd870004cfe6cf0b01f3ddc702e4f5891604baff0803cda70301b7e28f0314a0a1cf05778f000aed8f010da5fcd701cf87a90ea0e88d21ceb50001b49b9f44a5a10430879f01b7cef001a8fc9101a5ca8c0204f5c5f70001dff9cf060fbab8df27989e0041e8a7cf1cd4ecd80007ffff2ecdc19001c2eb9e72a7c80401a3e88ccf08c4d0fb2cf8eae00dfeb2b121e1a205da80d00992a7900101e3fc9f090d82d722be830294f7c901d4c9da0101fff701b6f3fbfdfe
def q75 : List Nat := eval% seedRows 128 0 v75 []
def v76 : Nat := 0x484e207e2c2068b81d20506bbe8e706f7a1a60db48c8301f1ad8936c2fd06b981018f8f9e06afaff902029aa9e704bce2b212b4c4d801d3c8a0059febe801e6c5ea0073daa70028e6fc8f0fae8fe801bfd3b308a0890194cdc201c4ddd101139e8f03ffe8ea04ca81e00113de98ef0001d7bdef0509dec4af01d0e2d067c9e2019bc0d103eae6b901f48ae9018881d807b5aa8c1fe3d5d60101c4ccb70006b1cfe7090a939f0c11a6f7a71bd9ea11efbcde00308bb72cadf310c78408d3cfd51f87b12280a101a9cacd01c8dddd0662b1a701d2afc80fa7f2803cec0503a4989704abb9980199dec54ebae0168dc9d10204dfcbef63eb8b4482e10001e39fef0303ff0eadfd955781c70b1094efa776a8e60001d4b5ff0203b0e1e787019d8a8148be8852a0fd30fcd623a79e6fcec90dd885f802ff9cec31dd0001ba87af01ae06a4fe050383870003d8af6899a0029a9695021695bf5cdbee003bc2970408adf701768baf08078ca73e918609cbcd040187dfef000a9ff1c702a8c8e812e7d6a80284b7bd01c38fcc02f89f8402b4908a002281b70004f9e1af2bf1df040987020bf2838f0002d1c70427dd9f019b83913a902fffa1079bf1c9079fd4fc0186abf20ebd98a323a001c0e8a441c18103f29bb401f0948e019babb809dce9b40bfc9b910197aeb110c993ea5b94910ef792cb0014d72983c601c4aba7bac8
def q76 : List Nat := eval% seedRows 128 0 v76 []
def v77 : Nat := 0x1ef8d8459949a0df002819fd80be3e9a5018cba8805aa89bc0b83f014eaf95d8bd607b7ce01b2a79007a1bcb8019ddea4788be80007d4c4972eedc91cd084e803b68aba138294950001bdce8701bfb2e50305cf8eff001ae5ff01818e890013fcd8af01f5cac80df5c8a80001c183ef0505b7d70127cad7df0285c5b201078ab9b70302efd3af01cd80b0f842ed0039cab6d722fba0749ec38518f59db40880edb802d6f9cc02faf4fc51f4e410999aba71e1d0004adaacf715bcbba207ecbb01dcb7c9011182a58701b6998907a3c4913de3b6e816e9dada06b2d58a0693aad003fdf8a902b4e91bce9c07998ba0309dc6e801c3c7ce9e02bc89ea018f998c0187d9c804a2e0e0208ff104bbae800dd6faa806f4c9d15d91ea11dea0c03c9105758cb7000181ddff0022efb70037ff870708a9d70005bde701b28bab0be28589052bedff0201b1f2870480c4cb0aa3a4ab096aa38f09c3cd76ca95053ffeff04bb81820dede5b901e682e542e38471df9e6bb1eb24caed0fd8b6aa01afece1030596c7010b83b0af74a7bd1ba9fccd028ac3e821e3890004dacfa706e2fe8c0504928df70bcaf1a103039180bf01ddb4a05982c8010985bc9707e9e0940197b5aa5dabad18eaa3e00adfce5ef88f0601b48eb70061deaf24bfa10305af0bf8f501dadfa103ccd8da8808fbc6b838d1c80041aaff01d3ca85888e
def q77 : List Nat := eval% seedRows 128 0 v77 []
def v78 : Nat := 0x2ebd0d5eb0410b0c71fbfbd0299f78135f98a020f3eeb910dc4ef030483ef0502fc870102a8f9b729aada042bd6ff000185f8ff000185dbd702f698bc0104fd9bd7062c8abf021dd09e870007efddaf0202eed7870304b2aaef028ba9a35394cf064dcd870326ceff0773b1df03018fee870501d2cf016c85c7027eb88708028682df0001fdaf0140fadf01b9f9a4780e838d8a2bfbfe8a04c3b9ed1003fff70d7e8087070ebbb7f702078899ef1deda58102d00507f6cc9702a4bad002578dbf059bedc80612e3cc8726e9a98e0203ff1fb4cf0b43c7040485f3d0cf0001d4af0382d2ab01a7dfab00049cf68702b297ea007bcd9703dd97c825f5e901849fa6021792e9a70183d68170c5ae08c8bba80a81e9ad43b8960ce7d8029fa900099703d8e118920b43edff36928076f9fe04aef18902e4d58a0679f6ff010caddb9707d5c2810224dec75be3d2030189f7871cf3d98e050bb8e70202ef003ffc9756ef850701e4df8f0607cfff0536b0ff13a1dd03059ddc8f06748be7081caf066fec8700018bb5970272bfe70114928297040f9f057ff0e70672c6af000188c5d7011fa3e1cf3786acb2000fff005aef9f25ffc10501d6af08f5a9d90001e7fe9f14a7d2c964bc89089e91f501e2f0b005e5ddf80203bee3973791f60113e598ef1ed2f5a07ff0fa6ba2ec08fca20103e3b77ffdc002f7bfe01fe8f10603bbe29f088ac0b576949901bdf9aa71ba8837fda90501ceae8f01f092b593de
def q78 : List Nat := eval% seedRows 128 0 v78 []
def v79 : Nat := 0x9ab8ef408e7a0e901039faf0601e4c7011f9bf2df0996de0307a5ee8f0107b8c7028de0f119e691e800048eb8af2ceae50882fd2fbbe562c1810165c1970001cdf9f70104cbb39705a9cf930783f6e645cdf80390f2ab09c5c6c1021fffff0194c3c92190de018ef445dd9c15ddce0401a3aeb7018fd8881eb0ce804a9ecc9b0501af9daf037096e709b7fb0201fbdea0970e88841fb7f401f1b09205d7fc000196f88703309ee08706a7fda603ab9b8a04dfffba0004b186e7000da1e70561d6ef4e90990701bffcdf618fca0381ad15e2c6e502e0ddb40180cfabe10307e1beb70184a6f4138de90393f7a22dd8f98208cf86c5030bd0b2d7014aabf7149d8eea0dfc9a8323e0d0a90604a9f7000d829745b21fb9b918af8e05029a8eef03b9a0a00382d28a11cedb01878098011bdbb08f0801958f0191ca9434e5de0bb0869007abdb940d9b81d52ee0dd80001792b89f011fbbf71a9b89e931b9a50695da9c0df3910499bffd05a1cb810710e4cf0065869702a99fad0905a78fef0041f2a2b7040188f5ef061f0602968b9f33acacc9050681c08702959cb602ba8fc403059ed48f11d8c0890101f6dbf715b8a4910401abff090187c9a7c70dd0a937a1c4c866f4a90203e3ef000298ff10929d9806eeb5c20d82dbb801ef8a980189cfecfa055ca8f8ef01a083cbb402efacbd2095d3f526adb3e90201feff8f738eeae102c7b9b002d6b6800287d7e1dfdb
def q79 : List Nat := eval% seedRows 128 0 v79 []
def v80 : Nat := 0x5ce9f8145e5f5b076c5ed0005d2ef0192d9b829fac301b0bfa02bbba6fc03f6890213c1df0288ed9417c4b1ab0206c7af0433ff2be38d0287fda101cfbc8e0526c69fef09c2f7f470dec601b5e4cc020197f79f08e3f6dd61c08301d1e5b504d1b9f103a2a0900701d6e3bf0fdfddb60404a4abb707bfda800fcf94a5010a8fcbe747d0850449d6d707b98c02b7ffda19eabaf166848a05358997069d8d03c0d0dc09dfe2e007efbe890001d8e7a702aa93e00112b9e99f02039bb70010d6d7012c8df70044e99f01b3cfb945e8e81edec004039b96f703cf86ce0006a797bf33989c0709a3b88703f8e4e10013f7bfcf1883b0b002b4d0830208dfc9df0287bda102b4a12b9fb40ac2a00df9cb99018080dbcd0bb917a0d5d950d9bfe302c6c6a2c00387f9dc64fccc76ad88020197b08f0102aa97ff53e48912d1b602fcbdb602a4f3e40a06bfa8cf04b4bff50584f183020cd7f7af0ec7a30504b8d5df12c1f8f00291ce8133ce018f90bc40a18903ac968873ab820206e5c702a4c1d97bac9c01aaf1990194a9dd51f48c01bfa3e600038dc701ccfd890ff0e7b0020ba2c1a70190d6e501e9ee8207a785f903efee04e4ac0348f287081aedaf9f0ac083e101b1fdc069e9fd01bcfc8b069697904687f254d4b951d68907ad830afdad0301d5b7050182e7e745e6e20b02bcf70302a7cf94e9ff
def q80 : List Nat := eval% seedRows 128 0 v80 []
def v81 : Nat := 0x312e0ff03a8f1a801fcacbc05aa8c8801fbbdbd0405dfa68f0d95f2e10602c2af02c0bafa0225f8f703bf93d1078ef6a603fead0501c0e38702a7de0195e99e0365a2e71382f502aed10b5d808d9f03dfae8e0509faba9f03f69c800528f3a701868dc90b94ed0101beaf00378c96bf37e9b8a60104c887e709d1bba006cfdec90e02b494a709e0af9b0e9ed4bb0030d6d9ff06cb839c0304ff1ea9f2d838dadb800afaceb033c8840aedafa608c2f1f009e780ee03bca2833ec88804bff601caf9b01486afa120bb84db0b8fd2810005b5a0bf01c6bcd00004cf37f7d503e9c09b41a3a30ad1a1a905def887cc0102d7f1970506dbf70529a8b2cf2081c1e00302a8f707e8a9a556e289e60206d9a7019fbee90004bbf70102cfa4974680fbf131f6ec03bea1d00dfeb4ed33f6e5a90dcdd6e003bdb7aed108f2c9895ab9860902df9ab707f8e9dc05c0d4f479b0ec0392ae9b59dab8029bc3bc17f9f1a80580cf81040198e09d87058dcdde0b90eabd17e1eb990414948750d56ffee202d28dba10e2f20406f881af14bcad000583868f071b8dcadf0001a89eff73dec70b01a997f70002bde2e70182a09b8e01a7a5a11af58dfa01a6ddee01aad60202bcaf689590862ffef007b3cd9802dcfb00019bf48701a0ced6fd01d1b832fd990d33948f0001d6d9df030fa8f71dacb00016f5f2df0cb39914eef3c603be9feb02b5fd88028997c5aa0584eaa30302bba6e393af
def q81 : List Nat := eval% seedRows 128 0 v81 []
def v82 : Nat := 0x1c496fc02c480e608899dc139f0ad019880ae03b197c60304b7b4af01a6f615808c860387f0fd02b9f69b8c0104d3f8bf06f19bc448b2e08c0ba8c49e0110f09c870382d08028cce7f401f0fe1fe3f7900203bfff0702faffff0201bff70684980273ffff0601fc870841fff70013ffd72e80ac0401fbf8970496c1a10502bfff00018dbdd71ec2a90601adfbc70603fff70336d487976bdd1f94a60302c9888701bdcc860bda89e4003fa0a70302f2e4870504cd9b8f0a5fd705f0a6fc072ef8d7054b91d70602f79f0301b7ef870303fff7023ed88f7ecb05018ef6cf14ded739acd6051b87c3cf001c8fef1be5aa028ed7ca21b1cbb601c3d50007f4ce8f16c0ad8c03c8f2f43391813fc7fe0103f48703f7f49e07e0b1fe1badbb06e9ad860984fde61fbbf59a0015e68f02f085830ce991fd030df181877fc5be031afee8af038cdbc3029298ba46d0b204b2d2fe010bf9e709e2baa526b92ad287b501b993b0c503f390fc59f4e99a02cac892a94febb39e38b6a7851ea7c4a90070e9df02f1a0967fefee0206d1a6d746d9d201be010984f702f9ec04018f3db5e30501b7e6bf01adab8a79f909db8c01b4f3fe0103899f01f1d5e80298901f99eda502a6f4003382ef01f0a5ba014fdaa74996ca0205daaf22e1d656a2e7057c8687014cf9ef068ed09e23fc0016bab702d69dd101fe8c0aeaf7e90101c6b28f0db7c78902ecccd09299
def q82 : List Nat := eval% seedRows 128 0 v82 []
def v83 : Nat := 0x2a48e0001949f0213b6cf74b8039ee5eb030ea1ff0001c7dae702b98e9d06e78081a50bfd45b6aba006abdc03bc8064c58a1dd1d28215bddbdb13b4b89003b9998a0102deacff08b1ba8e39989e0001a4c7e7017cf68767c6828c469495f5068aacb80104c4cee701d0f0f40003b9a7cf039ca6a813cdb31a818603eff3e54aeec80201a7deff09cbb6fb03fe04ff959902249cc4cf03989885020ea4e0ff5496e304dad9ae0b92b9ab0106c0b8bf018892bd01e2b99d0d84f5a541e28681076e8f02039f8a9f0fe5e4b803119eac9f02fcc7940ffca90fe894e014e0dae906f594a116f8a9b135afc901c5cfd1060ce4abff0fe095b108d1c7fb0283c09410ecdcd213e38bc001aae89c0103b3f1c713bbf8e4039ffce608f69b04facbbe6bed8803a9c0bd39c5e60006a384ef01fc86021efb93df000395c48f0a1ae7b8e7060394efaf0a01ffff16dbb50506c6d082e728c284208f9ba001a3a7a101b7b4e418f4cc02f0ba8a000390ede704ffb88e6ccaec0526a6e70402f3dddf0539e3e70601afa59f000188f3e701c28fdd013ca5c73eefe5ae0790d3ee088fa9ae18ae9402a7a8b42398d2fd0659a2d700028685df79cdc60503f0df0890e801e7821180e3055685ff09e7b8900704d09ccf1bdd838613fbe88108e0bed90103ff0005c7fabf01fc8101c39da438deee10f6a9e8368dd8f80bf2edfe07bff6ee0011e3a3df06c8dea80388cae1c08c
def q83 : List Nat := eval% seedRows 128 0 v83 []
def v84 : Nat := 0x7c4c3b00209cabfdf27fab0820683bbb2018aae94012887bf0685ec02ecc0b3018fb680020a9e9701cb960fe1bc85129cdbe4398c89a443abb004ca868901dcd3940109c1919f05ab85c30261b49f0115c998ef30e402bdd3b40005e1a98708f0ea8b019dccf903eec1f92085a7cb032582a2e703e0860601abcf0003e3b7af079df101dbcc904db9dcc47fffc81198cb88011880870005d1df01039fc2b8f708b8e60683b4d001bab481e005019fa6a28f03b3f5c50afdc1de1fefe4f509fcd004a8ffcd09d18c8b04cbe1e302e1978c07faeb02018c9fdf069abbc401b8ded3de2bc2d8a126b2c2a60188b2afd0028a2defdd860bdffd8d10c7dbf806bccdd535ce940060a9c6a702fe85899817c0f3fa058cb3b40d83cce935e69009cdb2c91aceadae0de4fcdd01e1ac8201198aff22e0bf910f0afd970201f580f70bc8a10a0ab3f70b01bfbdd701f5c6be1589af0458d70409dbaf051ee4970001d8c1f702dcdf863bfef623fef6158291b4080792df54c9a003039fe38f01fffe0b0bee87020193f2ff02ffa9fd17ebb6990914d4cf026aa1b70481f2fb04f7b2f40203be8b8f20ac85c904898db80ce3a4a212d1c78b06a68e901491cd9e12af858c24b5c5e1098eb302fff48302d58ad20315d8e8870584c0e5021ac7fb870813ce9701c4ebf304dd898908b3d3910ec4c0dd0fdec410fe8ad10004cba702a2dfd90302aee8cf0d90f821dbdc03b6e2b4c78a
def q84 : List Nat := eval% seedRows 128 0 v84 []
def v85 : Nat := 0x1a6fe0be69019dba1c06cfed5a801ceaae2d808d4eb60f5e30528c7d7bf0bb5d2aa13c3f0c3078d8401d7f6e80211d4b78705aee2d5a80201af7ba4d504948df963fab40f09a3c702d7fe00029594a70001e6d7ff02d9f3fd0103a0949f030483dfff0287eff40509fad7b70103e3af3ff4bdc511bea3fc010581a5a70003e28eb701ae8bb8030585870103fcda8f4e8dfa01ebedf60403f9f88f038285e50491f5b90002edf1cf01fef19e1aa5bf021e8ad7af07fe8055f2cec4071c93c3af7e03c1f8c507a6c29103f9a7b315fbe83bbd9ea00303ff2bf57aed14aab9890196ccbf0907d8a703f6868617effb01e6889609f7ec9321d6a9e004b78d51b3b48e0601f8858707088686e28f0bb3ac07eccdae19b3930408e4a9a701f1efc8050591c5bf16bced17a48c9b039e80ed4688b6b519d0dd0201a592b70007e7ef03b1dc03e2a09804e4a5ec0009bf88af29ffaeb005c59bf00a80b2d9022eaab78f0c07cc870d7fc3ff03f79dfe0b8192910710848721bb930c01fbb3970803e08ccf032a9ff1af06148bff0601ebf3ff0603cf9aaf060eace70501e78702358fa58f0ff8acf92fe7ab8d06379de1870290c2f40505de908f01e4980a97fbeb012fdeb4ef03d3fd8501eeefa310afabb6610101e0a2d7030fd6e4bf040ffbe73783aa9502b4d1aa2dbbe3c174dd9006b2c78d0907c1f776c5d101d3c7c60101deade76f82bd070abf86c71093fb8401edaec40ce4b303e0b6a7d8e8
def q85 : List Nat := eval% seedRows 128 0 v85 []
def v86 : Nat := 0x70b5910180b7a034c8d9b80004cddec7019cf08001eaa4c102c3e6dd01ffed8d039bd0cb05abdbfe0682c0a60897bbe9010eadb7ff19b8b5f463a8f0031bc4a7021da58f0202cbe1ff033dd28706eea10194cffd26bae90234f7010ff8cf26ffee04028dbee701fdd6ae02c585f40044b0d7ef0186fef3800006a7c48f0f01e2dff70203f7b19cb71fe6070da08f1e1fe50904c4a68f1281c70002b6f9df003d808f59c2fd95178f8b8a259bd70404ad958710cdc3c50401b39cc701ba91c801c2a5a601bdd2d80fd3cc0180fddd3dd1e12bd6dfd463f0e801eca8ca8005f98c05f189fd0dc2a8d606e8b89902d8bfb8039dc48d108a95a00196d2b01c87b004c0dc93239189c50307d89097080fd6b5cf19b7a0f328a09006a0c7ad0babe0c002a4fad8001794f4bf0be5f8018d88c8f30301970cd0bd650504b8d4a73ffd8902dcbccb0addd6fb39e7fce50605a8cedf11dde3a60189badfe809ecb915bbad022e9783c7000994ef0304a6d3970d84e98001b69e9402eded0f82d465d1ab01cb9acc06f2e50304a9ba9f1bac86f30104f3acd701c7c58800138cf9d719dbb401fffd01f7dbe618bba5090487948f037ff77bdf82840eb880b0006da089d706b9b4c50c8bdbd022acdd0406b99f0502df9ee776dd040ab499af4be8cdfb07af900606b1b5f7000288d0c9b70298efee04c5b30174d3c5df04c38aa404d2dfa0e90afe800b9e82f001c4ce82e004969fd0b789
def q86 : List Nat := eval% seedRows 128 0 v86 []
def v87 : Nat := 0x28949adb24f7b5b3048483098be907a6b6eb060887ef0303bac7010aa8d98f7dcfcfd20003abc6ec8f01869ffcfb01e4bfe5d348e0d0be0c860309d1a71eb9d64a84e3000698e78f065198c6ef109ebda50407ff07f48d0826f9df04cbf4ad0913ed92b70226ecc714ae878b02018baf0004eec4df1ddbc285010189d3c71bd2dce105f9fd02b4989117c2bd980014dabcc7029c83a00fbfb302328987af08d8b4900105848ecf118bdde801d5c7cc17e181e627f98aa80227e4af0061ee970004fcc2ff3184ae10d5e70701d9a6af0317a3a70e90fcc90188dfa901aed6a508a5ee9e002d96c7030bd0e3cf0309f5d3974dc38604ae90c821cac8bb06becca50002e1c78719de2bb0ebb00404eeb9bf0106fa95870ddad3de03ac97e302caa5dbe005e9f5e806a8dff0e848d90025f0976ff8a003d190be04e9e1940102bdbce705ff9ca9068ed2f80381c5c909eb92cc04ccddf401afabb0023feea70004e4d98f0601ceb3af2495cdf004c5b88604c5ba03cbb0dc03a5ee9b18bbcf8806f3f29b17e0cc8806f9809b08a7e30559b5e745d5f00183a1f0033ba5e74f83c840abfc90019bd9a90cebccbb01e1d3d834f5d58301b5a0dd091bc5b70204aaf9d70204cc87000484c9df0d86b58002fbf6fe02a4accd04e5d7be09eed7c503aa89c10ed5e902a1a39202b0ea9d01c080cb0464f3871280c48801c5a8ee11b9dbe405c188f438a2bacd09eec0bd04a089a004cdb694d1e8
def q87 : List Nat := eval% seedRows 128 0 v87 []
def v88 : Nat := 0x7892fea80104bbe7000683f70001b5c08f07ecd7268ffc0005ae9d9f0116efef0fcb97c50183ccd00102feaf87040bb7970404c5c8ef0194b7b30492bc01e9d5fc3efab49601b2ed980005aec8cf0ffff50182999d5feca1013ce9870903e6ff03f0ef02d6d1e90ce3d7990586ad18bbe5d90005f49bcf011cad82b701dd8f940510d99f873cfe030182af0015bce7df17a9a2f805eea19601baece00105a6ffdf010cafe8ff08dec29268be369587c20188e68ee1068894b501a3f6ce9871e1f4800027d995af03c2f80bb49de80411b390c705e5d2de01b5d1cfc63de7bff205e7ec9610cadeb84eeaecd50397c4b408049a908701b2dde407b2ae2b8da60ab2a00202e3af01b7e3018ec38bd9006f0cf548f2ab12d08cd80503daa6d701e5919209cad6a50bb2d7ef9049efef01c1fbdb09059ab3ff0502e6eaff02019aa0f3b705f2e89214e9eae9159f9dbe0185e2f0f9020586d1d70202cdb1c7010193ecb89711be97000595a98f56ccd839f2a87ec8d305019cb89bdf01b4d306f994e28b15a6e28505d5e0ba48c1d60f96e9d90613a8bd9705ecd49d0aac868b17de88259c80bd0a92bcbd0101f8d8d2a712fa8fd9042695a0ef0209f0f0d716a1d9842fc3cfd0090ed6cf01fffecd0139cecf0304cbee8742e5d401abfad00cbcb88b01a8860105a2c6d702acf9ad38febfa50cccf9ce01fabed8986dde4085e3d40207c2d9ff01b8a0859009c3efd619c0918801b4f5f80204f0e2ef0102bc82b9a7088ab3010580db9effff
def q88 : List Nat := eval% seedRows 128 0 v88 []
def v89 : Nat := 0x6fd7c80006b0899f3bc3fdd007fc98d801c5ba1eba953af3e402c58bf00002c7f5b701d6dabd01befda80fefe414f988ce030f9f0722cdcedf03059bdbcf08bde1d03cb290f8000cbcd7ff7efcad050e9eaeff29ddde9d28ad9cc306eee3bc53f79a892ca4c2ee018bb8c30029868fbf79efa40285cde81aa7e5010384fdc7019ed1c502dcf3c0070687af9702e6b8f01cfb8e86000d88d8b7039b9f9504eeb78d9008a9d3fd0c8bbc0223f6af0602a280ff418fb805f9dcb4010281ff019bc7b1800399fec60682fe8d139ba3fe07fece8305bfc6c402b8b9a2679388800005aae7871684860bfc8081033d92872cfaa3880005c88708170105f3ffff0bffd50680ab0937ff9f01e1bfe10a9b950301e0c0cf0905f3ecaf017dfc8f6fac948e05d4828e51f8fe78e1e50502ab88ff16ff80b5050caacf0943c1970130b58f0dc3b7020bd9ff1aff9f0904f3c5871dffee0077f49f0bfafd030edc81970102b3f8a70805e0ceef0003f48cc74ef7d601a888ee0205fd87027ccaf716b4d8a865cb9fe13fb097f806cca28806f5f29b0101fdfc87109093f0060ca2cf0608a4e6e7011ec1d70017e1d38f08c4b9e3369698a30305ec95ff23cc940119c6b3f7012db69f041bcdaeef0101e599870305f78387007dc9bf2f8ac4e206cb84c40585c8bb03ce9fe861c0029b96d65ebcb5069cadd50567dfc2bf0183ab8c0602eebfd19f07ea9cdd06c8dfa4cd1aefb603cc81d2019bf1b1b205dedb89f3a9
def q89 : List Nat := eval% seedRows 128 0 v89 []
def v90 : Nat := 0x203aef71f949dd0060aafabb70df397bc02e0bcbe04ab9be10295c0840321e5b9cf2afbbd942c9ae38411e7cf038cf9c60012ddff06dae9a26cc9f4ba0415f5d18709c9a1e21bbdcd800fcf8df3188a8bb01a8d8bd80ff2d6d13d9ca48027c6f209fc9d9260e88583218a820106bfbfff0403abf9bf0edfbcafc608eda4c41ba78d12a29118aab59d061fd28f19cefde507b69e2af795f30981fd0126e6cfb707ceea06fa9988069daddd060a849f09149ab58f0120d3bdaf0292bef350b486d8129c94852db9f1db01a682d9a210d7dbf8088bdcc90a80e3e504018d87af0594c8b009bd81c868aeb2b106b8e0ae07e5e410b3a31dbbff8d000c870603ba8dcf0389868306afe6c3001383adf708d6c6ad0206c988871bb4ca01dcddf301be83c8024f6aa88c0fdd97019cafbfc2030d80d70306bfb70306b2ffd70203cdbee715f9b49d0e06b48d870e41c4809706eb9eb43fa1e1d019d30199d79007b7e9bb1aebe5e233ce0ce69cc269dca6fb0627cbe4df05e0e6a62acde4d409c9999a08bcebf60479c6e705b2e2ec0301a09c8706b3d6e84ed58b0109a5f8d70036f9ffb712cec11ffffd09ee8bfc35f3d3ca04afeb8b08099dbaa70303e69f030dcad9d6af0497ebf307c4e6d20006a7cfdf000cadff020390f4c706afa5bb0201ffbfe7071291d70279e4e705059580ef10a1ea1dca8d0201c6e7018d9dbd04dcd2e50484939600038dc72997a8fb0054d1b3f708a5ffeb11e6f2ea00371881ae0698cb9bfccc
def q90 : List Nat := eval% seedRows 128 0 v90 []
def v91 : Nat := 0x20a2cde001f28cfb8803fe0fafb8fd10afc88803489ac5cf119192021783b29703f0f39d0c07a9daa7021bf09703dff4e236a2f4c2019f86fc08c4e4de0e96c6ed38f3ce9c0889d2947afc98de0005c3e2875c8e9e33f18d6c8eee1ffffe03878fbb058ab903cbdef41df0f2a8011cebe7e703dbcea007b4fad42087e0f503d9be823af1b9f51692decc07fe8bed3fa8f32693890992b3e5021286f4ff08f5ab9e048de4a8019bf390dc039caacc12e489ae02acdec408dcac820192e3f147d823ea28d49ea30f93cffb64beaef80c0489c4ff41b0d395010a8edf09dcbd0169d9a7020eef9706aadce805b7d506c89b0003d9e5ff0201a380ceaf041d949f40c6e11e92e60206d9c98f03158b94870206c1dfff74d3811bd1e406b7eeaba201ecc61489ec5281dc05c1e6a1ee01a4b3d6588facfa1c99efa301f8ce93099dcae20105d5c6df01febffbae0069d8ffe712d79aee03a2edf800019f87c8df0291c2b0f204869bd8669af7cc24d2acab1698f3eb7bc1a6659dc907b6a21fd08a9d019aaca2b322febe9d05fabda9068fdabca219e3ab801393ade237d3de0bfbadd20903d6b2e737ccdda404569ed9df01078896970287cef332eeee01a8c19b0102abf70bc3e005e89e0defee0104b286ef30e5e3840054bcc70205eb928701a7c7f9029293ec0183e19e0effd3862681adfc0001dda48f798a850403ef8a970501fb85ff04bcfafd0606cbc0df06f5d7ff90ed
def q91 : List Nat := eval% seedRows 128 0 v91 []
def v92 : Nat := 0x4c781b32af1e7f552a9849c01bb97d5f00193ee0186dcddf140caf9cd0beec4b81e91baa50203b6f9af11cf8a0108b6eca73adfc70009b7b2f70cc3c0e00287b4a3fc61b59303e6c48b000389e3ff01d2fbd0b90cf5bfcb001dd3a7ff049496020882ff045bcfcd8f0350e7f5df068aab0201848701448b9f14dacb88048d9685e47696fe07c69c9901ccdce8f511aae6f402d78ed111e9ed5c8faace07af8805a4fd81d90394fd82ea27cdfda003f1a6d095309aa6ea519085ac0bb793d00996dcac13a5c1e90dd2fd68cebdb30403e6ff050fd9cfa703db9af4ad248fbbd619f0e6e20c82c3ed0af882faab0110a1870032c1a7014daddf07a2f1b50185accd01e890e5005fc1c700028ff9e702d0c48a0003b0ddef02d7fd021493d7010be8c89720b28ac44db4860afad2a6018af59fea001089a7019ca38d0c86cad41091c9cd039be0cd0585a0a102c2c08401b89ed600088bbba70803a4a2df06888da32daae50006aa92e71dff8d01abc2e50a81d8910034b4ddef01afffe9a9081e80870526afffcf15af85c50194ecd2d610fcdf0009d49f01aaa49613f4d0de13acabe317a8c60fddfa9d1291d8fdb403d295c55388c48224d1e0836d94fb9020809cf11ff0a48a19e8c1bb037acbf70482a6ac0238e699cf5cb4d8eb083c8a9701e2f601d7fbf60507c0dc8f0516a8b497040fdbf7064da0870a06f4c48709b7ad0803fff7f702e1accf01abc2a30454e2908f0003c784ef03bdb1e50807d5a8f70203dbc7970003fff70107cde18e989f
def q92 : List Nat := eval% seedRows 128 0 v92 []
def v93 : Nat := 0x11bffce6ee12e4ed0999d34eca9d08bed7b105bb8b850da9f2c233a2db0af4f508c9ce0ae7d3a501bba0e40398c3b82fa3b70329faabaf0b0385abef06fd848d55beddc20691d1d4268fd9c501b9b0e00e9ee58e02c4a5b60de7d9e320cc9db007d3ecb908dfcabb0202b8bbd7040586a2b704dfb18401d4d5ea02fc97fc049dedb323eb8402b8abfa70fe9ac502ebe48407bfa2a3508de617a48cbd069c94e16cb8f9830408dcd1ff07998b0604cfff043c8eef0021d59ed701dea09611b19f0302d2b1ff13a4edd217a4e6eb000fdfbf5afa68c3d10303d2c0b701fd9e8c65fedd04e1d19b02baf1e301c1a3a68307d0e6fa17abc3a303eefab40587d0fd67b7c2b001adc6960f9bc4c54dfc9d0faac308c8bdd40bc9fe1dbef8d31086becc50edd48c081bc09764bbf40412adb705b9ada202cd81ac010796e701adefc60498a4db32c98c03048bd9f756f7b20191edabab0dfcceca31e4f901fab294c609abaabd0007f79dc18708928ca904f6f38a08ede4ba78fe9b01b6ff9df339c6dfa0000f041dd7f08f0cd5bb0291d4e14daff401b19c57ca93a203da99cafe08f3b19802f8c6fb0486dbd30052fdf0e712ddeea83094fdfc16fdbca204d7cdc0018adede4ac583fa1ef1bf880c879ee2338be8b16084e4984ac2cbbb0ba1bf6fc9a5fa10b68e45b07fb9b8088be39b64017ffc87018cf49bb301beb4831e0608e68edfff8f
def q93 : List Nat := eval% seedRows 128 0 v93 []
def v94 : Nat := 0x109ad8a916ad8a15a9e2d807a495ad16ecd2d301e8f616e5b2d6ae040adcfaaf02eb93a09002c9b4e1a5020ffdc08f0288e0d6a225c5d7ac02b1fba9c404bc9c940de0ea89f436c4c9b22acfd9ab0829fb9729adb7801bd0f48246ffd1fc02aaa8b6000dcf0206e89f08dcf904fae78aee54bf9409c7e2ab28b3d4e30e929efc258f885ee290b6138af950d20ac7edb304c4add4039caf0450ce971ba2c3cb0ab3a98514bcac0180e9c7c20483f08fc5040ea58f018f8bd1e502fad78fe208e9bacc04e0a6e02da3b59b1487b6c104f5c1b3fe09d0ecaa43b1d7cb18aabad90044f4a7cf0efd83f921c4e1be01eeb1b98604d2fa8e0388a606a7deea8002d69298e203aa8698ca2ab19cba23c1da08e0bca56cf9e55d9f88ac048e0150ade7438cd40a869afa0101e5dacf0101a2b3d9d720bda6b501048fccbf05cc8bed28c1ce8503aec9e5020685e5ff06f2daca18b583c306c1d6cd018ff7870393f2a70b3ef1ceb701ffffc30cad93c021e3a6903e83d5c82ceec3c359dc9209d7beec578af9b202f4a8b211afe4d35a95f313aa8e012195cf2297f3fe32c0bbfc00108bef5390bdc401b992e10599b48800470113f1d71f94f7010985b7509cbd01afe3bc07b5c8dd19ead9000289ceb704b3b1b35dd29505d394ab3a8a80f309bdb6880501dfc0870ca8b98909d9fec50be583a42fb8abd11ad7cf840681fac133b7b2f6022de889df02bab3ac0bd8de891abbcec904f9d8aa2bdcc1f30109ccafb5f8af
def q94 : List Nat := eval% seedRows 128 0 v94 []
def v95 : Nat := 0xae4888f0001afedff0117f7ff21b8bd0105b697970ddaf92d868386056386cf01c0eaac0209e38a9763effe019c8c8403f1f8f30e9fe4ea0617e7bbb70a1ff0870442cfc73defe1001d81bf18a3a4020b949b870195dbba0c02b89dbf0911f7875eb8aff40299bbd188011fe1d8a701fff88403f7f4990e1abea1cf024adeaf0f9dbbdb09d1b502019f95ff0bc394860001a1c1a6970bfbf88133ffe08c019ed7f347b3a0dc03f7f49a5a96eca461012fef0cb38ee804d2eb8b0003d8acaf1982eef131dba1826dced9b41df6fef30f9e20ec04adc79e0bb2bfe50108ecd4d1af50b5e001a9dd0a9485bd9b01c802c4a0d7c101e48bf79017baebd25fa283b30f899bf4069088012188bc87060f05eac9fd01aa84010190869edf74cb8a0885a5b801df96e40db1e1011bc3c701e2c5f1068fbcc00007a2a6c713ed89ca022fd8a18f078fb282030680c0f735ce928973b2ab01f49fe409a69db11befcda20307ccc1bf03078ef39f27c7d9e923ebfbfc0dd69e8221aedd8c0201ff0df289a209b996da30db9202dc9cfae414e188993fc201f6e1c010f8c49a0c808bec0191a4cc8800019ef9e2ff17beaa8101a1d6a5b50ca2a7b42c8989a466a7dc8e010b9eff8f02cceefef005efbe812cee908102a4e4a5019ffa888204aabee3119bb98876e09dee000393e0b70414f2bdcf0fe883b10db6e8b403d7a685010997d7018bd9cd7da09da25ce3ff8435c9b441b4abe1029d0b8ed2bffbba
def q95 : List Nat := eval% seedRows 128 0 v95 []
def v96 : Nat := 0x1883d3069cadec138ce317fcba8e010b8ad2d740a18102ffa6e50267ebff03c1f91dd7daf103d5fb08bcf6fa3baaa2a301fe9d8a8c010ca5808f06b3bffd0067bdff2bfeff8e0544cedf010ca0b3af3682c50506b2f4ff0303cbff0d409be0970037c4b4ff019183d78442d9d48a000ad9c3ff11a9970201bb9a9c870dfdf6c81cffefbb4fa0d7fd12fdfd8a14f8a107aeea9353ded50146ac838f0126dccf43dbe0002fd710d4e9030c958b8f06ad809a0cedd8ce0003e5b3f70302a6d79f1a80eced0c8cbcfd0031c88f73b4a7840408d0aaff080cd2f4af076ba9fabf18d59a909e02d8a5cbd812c091f40c81e4ce0205e9e59730c870c3fb0be5809e06fcedb328faf50106939ce70490c9dc01edaab506ebe10801ffff0ab6bc06a0c6d404038dc70481bac50405edb6f70134cfe09f6f9cdbc90196bec8ac18ae9409daa8f20ad7e802fdc9c42dc3fbba0358c0e7c765f2c601bf8abc73d1a403ade3837cb4e408b5fd8a1103a79bb729d1f2bc0706c1a6ff0305eacec74293e7b601849ab7a51fcff3f601f88d020ea5fdcf049784e64d8a9bc20298d3b1800176b0f5970205f7fa8f3fa0cbd91797ec86070aecef02feadb80136e5e5e72de4bf8c09e092fc891beac50887e873dced2cf7c0c001e7f7a7d91abd9d9b1f9cdbaa1ca8db07c6ce2bde9ae0058a9af9001dc2e1bf5492ce9111fff8816adae7a35fac9c0ba1f28b0efcf9e02ba2bea038debe8c08188287024bafc7040baecf87080689feef07ffea5bfecd0d91d9ed0001e0ce90e7000bfbfec0afbf
def q96 : List Nat := eval% seedRows 128 0 v96 []
def v97 : Nat := 0x28b2bbf64886a38a68f2dd01c998daa10134a2d4b701d4a38801ac8fa906c5fa0782e9da03f2d3d203ebf5ea02d99bcc4de7d7983ef78cac01f8a7a2903cc7ab930109a4ccc751aae2b977b7d10cf9c9b212e59fea04c6c58537dba2c10001999ea2977c8182d10ee5f0f601079df705d8ee00079fccaf17ffbb02febda4e3022bf71d9de51683d39d0ce8e39bf01e80cc01b0fd910db6a18207d4f4c205eac294e406c990c58334b1e1ca63cc9b0016aa92e70102aebda4af039ef8a2aa0edfe7dc16cdc4da033706b4f9ca01a7ada1bd06afd080123ef3f2df06c99aa8b155cebef8208481bc0203d7fa8f03c0e7cd8a03b3e30bdaddb9a909988e01a3b3d88006fb81f61aa5b8e4018df1a5aa018cc0e180000dddc09708b9cde978f29d69cccacc01babe9b0a0dd2a08f017192f687059ae3e0010bc8b49f0287e88403159ca0970189ca819539f1a2019d8fc7e80df4c6e1018af89da60302bfe7c70cd8aec90009a3fbdf01f5bdc4840bccad0e9792cb01abbb9b010196f9fdff03888ae201909ae4e902e5e1f406c885e801c6c4fab803d1b113d2dd8a1dbef98bb40cf8c88204c6dfbb0183c68dd21ae9e0bd00059ecae7378aadd93bdadad01782a90137bdef7ab6c7d5018e83d7b213e896932ad2de990553fcaa8f0002f5b89bc707eddda103cffe0206bfc0870157f4a70a9ee7f113da97f105b2a5990329f383970b8f8ccb06e19c82019ec3969547af96c2198ade0794b38e05f28cba06c08d840d86988ae6ec
def q97 : List Nat := eval% seedRows 128 0 v97 []
def v98 : Nat := 0x18383d3db0186dccb09b9cc900201a19bffff42888e00338f86e70888f6f2aa08daa4ac0010be82bf4ffe9403c1b1bd8b0180a4c59501a0f5ceb20ff8a3d108c4e7bbeb0184cedab004f5e68cf101bafec0ab0108b381b6b75fd2cdf401ea848b92020188bffdb7004984c48f28f998fd0693bcaeb80102c088b701b397f4b916f1cbf2e10f8afc8302908ad006e4f4fc1b9eac01e5a29336beed00059bded70887f3be08a6ead2013ffeff0ff5bfa41bbbe416f688c528ea8fe10001af99df0fede08e029c8288d31089a40fd9b8840fd9bc45f5b41ac0eeca1ffff0912188bf0543a2e721d58505a5a08602b7fbf145bc870a04f5ac8702ced5820005d5c1e70001ae8daf01808efd54b99f0316e0ef0105a6bc9f27c4c3042ac280870787b3fc03b8f190910c1fffff0510bffdff0807a3ff870154faf6df1aff94c20302fdb69f28a4bdbe028eab9f813087cff914d1070c96a8ff34f6cbe30196da9684029cbe86e61a8793810a20afb1b3a71ac4c983228ba0c11e9c910ad9cd0febdf9912d2e7a9739b936995ecf101b3eda4946ba6f5ed2ecfc8aa14bca911bed2ad06d6a68501a8b9efb40210d3d7d72aa1d38e01bddbcaf5011bd98f558fc90e86808e0001ffff59c08b1ebe8e039ce9e92dc7b4ec0507ffc2871c98a6010782848706d2c58c043cff0003c2ff0001b28b868f0205ba88ae8704eb888808bcba9c3d9cd93f92d5dc04df95bd0aecfedc0180ecf3a12eb493885dd588f403d49cd2990e8e89f8016b92f705e9a85a96dd060c87d8870192f1c902038c97bf0f83bfc281cd
def q98 : List Nat := eval% seedRows 128 0 v98 []
def v99 : Nat := 0x23efe7a25dcdfdae0fc6951888d7ad0124e7a99702c3b4d2b014daa6950dfea0b20104cba6e7028c9baa12adaba42e8fe90189f1830001c4f987040fc388c7149a92a60cd3939804b6a206a6d5a202a9d3978101d0f7f30120efcf24afcb1de290f601b9f780810c8fab032692f70211ad976aaba9139cbdde099ffdde40df87b2040eef89e744c9e0b404b19bb1388e8051baf1040190fdbf03b49ed108a6dedc459b8ae30fc5ecc202bcbdcec90fa4cd8b208bb8e920f4d9b901efc1a3840002c9c1bf09bdb8c206fd8ed32688b19179ffffd558e29fb103da9aa6010281f7ff060c80870981fd29889e1091f3fe0101e6b7ef000bffef04add457d2f412a7d9ba08e2990053ace70282f0f8bb0054b8f5df03ddd288c30dacdd0312e8fdff0207a38bf7030fe585b6af12d1fef6018d9d8bf301ffa8e89110a1d19b428efbe543a5aeb80591f6fa11d39dec05ecccf50601d3c7a70001adbadf01bcffae8907a3d08bfc17dca9ad47ebc4950261f39def04868cd825dd88a260aed59401cebfbde10cfafcc927c8c2f810e294c203cbf7e8c908edc7ce01d6a2be8902b78b22edfe6cdcd601a2f09211adda8c06d7b9c9308ffad101e3eae3dc0303f7fd8710bfbbe3013b9ea0d75ea3d8f40590dd9a8a0198a0e001d490e28218d8d4ed1ed48210a1aaf02ae7a8b357a6d00104939c97000bafc4a76cd1830119f0c88704a7d4ed8422a5e10a8bd4a51094e4e403b4b6a4db309cdbcd14bce324b8d302cff89211a9a9eae6c8
def q99 : List Nat := eval% seedRows 128 0 v99 []
def v100 : Nat := 0x2dbea0ce930e01af0440c0870cf8810416abbdaf3ff5bd09c0acae027fd18f041fffff14c9c2ad0204cdebe3d71cdbdca903acd8c2ae0292f6bf91019ed4ae13e1ec8653cde32ab2d6000ae08fdf1ef0b08902d2b7a5da01bf86888a32eaf6e801f1a1a14db0a81cf8bad30584a8f4b11ca4ffc5a90077e4c597032af3e89f1bc29f02d3e59b01bf9389a825d5efd009c9a6eaab3efd9c9242b889c91ee2f4a9019fa9878a2ba9dc01ae7eadb612e1d107ffa482000987010ca7f4a708e8ec99069994030483d71abe8537def78a18c8b00ab4ffdb78eaf5098fe6e301ee8ffbde429de10adffdac07bbc0b4ac73d59e800ac5a8a407fcbea9e42088dfb81192e2a83ac1a9c40427cef28709e3e89f8803019a8bc3e70401af01d8bbd1db1f82bd8419dd0c9cd903e9cadaab2adebfa211a7ffc2eb079e95dbc50052eae6e7028ab09111d5ced901c589f001bce59dda1397bf8c0af1c5b40b0cf8cc9f02f2a58ff2020c978f39be8d02019ac70153b4c708a4ecf959dfd3b9019bb4be03bcfb834e93cf9c13aabe8577a3e1fc65ebe001d9c48f9e02bea09c8906bbecac0102bfdeff11019c90f743fc9dc20765a4e3ef01b3eaead50011f1870012eb91870dffe606a999f906cbc9ce32fe9cd806c1f9a127b7d4d104f995b10d9c9cc51fefc0a201dc869ca00e98e78564f38dc303a0eaa356dadee33ae2deb11b94b3945ea190bb020fbbf9bf000cade69f0af8afcbc817fbb5879c01ae0deea704c0d6ee0f83c2e812d298c5ee89
def q100 : List Nat := eval% seedRows 128 0 v100 []
def v101 : Nat := 0x605ace3b70701ffff0bc08a0901c39e870fced1fb78a0a277c5920404f2bad70104dc9ddf01eced888c028be2cbd676a3bad57e9984831fbffc8a2a98cce93687d6e61ef2a9e27ec1d416b7f586028cdefc02da8fb99a0ba48b016af0af0166c0f3e703cdc6eb53a0d3b918b1edcb0307b8c08704c7ad0401d8a5c2bf3788f721dcc9bc3fccb8f0100ec5cd9706239fb0df02c3ca999107ca928903eae1fe0008cfbf0be8c78e9d0212efed9722cba59ae103f8f90293a0cfa20192afc310c3808104d5f59816efc501bddc8304a7bec503c2c3c13ab1bfd40601b6f2b70ab1bee316bdab9103a0a507cfbb010382f2b70285ecc09a16c4bcb53ffcb206b7ecca1aa5d004c891920bffd403f9b48a0405e0d59f0a9dbafd25e0eb8816e5b69b48f7caec01aafb1bc8b58c3bd6f3dc2ddfa2a002fcd45cbad656eda066bcc96a8dce83002ea393ef68d5cb904198a911d1dbdc4daa8e8004efc28e17d3caa106eef18203058b8f8715b4fffb05d3c3e3ea12b2d2ed13aee4c13bb8ccdd03f2d2b7810beefd8c4b89e99b0f8cc5ca03c7a8df9901b3f7bbed011ae8f4bf04b5bde20196c5aeaa08b0abc9048ba5d6bc02ea999809d4ffd809e3eb0e8bb15dfcf6bc16b6d7c0028f92a1b801938aebf00001a6d7d88f0c969bd418bbb69301dab3fa1eb0fd9909a2a88014daadf0078f8ceb10d0c913aec520a5ae8e64d5b7c00389ab93fa2bda97d91dc5d462c9dfa923ee9925fefdfd169b92ebc5d9
def q101 : List Nat := eval% seedRows 128 0 v101 []
def v102 : Nat := 0x5a1eabc020bdc85ff0001fcccdf0017e3c2970cebd8850530ad8ea756d6b58b1094bcb404f6b8b3fb0206f7a70218c2d59701d5fcae0bc4828b5a9ca599788883000197858aef02f9bdbac901addcaef0028fe6e9069180cc0ffcf7bd03c885c592019e92818151aab22ea6999a068da4d1018d8aaad1019ae0b906c18b025fd73ffff7ae07ff97ee35dee7eb26a2eefc0403cbff17eeed0001dbd9bd8f21e2a21aa59bd937d7ebdbda6988c0e824d8c7ae23b8dfb90025e3d70bf68919d0ebdd7dc2c00101cdddd707ff9bcb0201978dcf15cf9086073bd09f57f48d0003cba79f02cd9912989c039cc207fbec91000483eff701a4afac93013dc48ed703a299dde304fffbcb0191e2dc0580fdaa61b1ad860401c4d1dba702acfcf70b06e7a2b70bde84d501e2afd90afdb6eb0182b08d54b487820bc6a2a1001881b3d703c3cacdad19b1da990d24f9f8ef13ebc8bc02f0d8bd8902c2fb9fbc0101b1c1b1d77af0d24bf196d3025ae1b9bf0601ca97df0af1e0a229a8b8e616cfc4ba0118b2b5b74ef0cf990014a8aaa2a748c6ac17f1e8f13aabeb43efe4ce04b8c5b1a161d2a0d907a9e2980001e6dfa6bf0301f9b5c997189a9cce4893f801e5e3eca10577fff71ffffd16c481953bff8e20d6004fdebf6ffdd80691c28b049abfa203d481ea0d019ffb870405ffef021a80970203d8cff5870217f7ff17c88c8d65f08c92037f0801afeaff0ff3f602c0a09b0a1685c1f70294a7830543e698970031a7a70401adfbdf0290fbde0eaf82a60317f49bc1bc9f
def q102 : List Nat := eval% seedRows 128 0 v102 []
def v103 : Nat := 0x8c5f5a1d80195129e868406e1f88806fca902c3f9eb0102fff787023c8f870018ffecd70383e9c849dee305efae862b92c6a101b8f1c1d92fd581a1018bc888822095ebc25aed84c83ec29dd904a3c1c01afdcba113adccd306d5c55a95effe028fb79004beacc945e2d1a316cc97e058dee6d303c499db7cf0c7cd03cad6b09827aab2fc0df8ee9b01a6f0d502dad78be022d4e0a93b94b9f804ccc0d3f218c8b11bd0d6e11df8921fed9c059b9ef7fb059dd3a30fa4a36bfffaf901949af41c829dde19e092d69257d9a40befb329b6d9b315d89fceab03cb88e4a20203adbdd28f028c9ed3c107898cd09002e7e2a2c017b6890294c198c60dee8a82a02ddfea6fc695bb67dfe2f01cd0f5ecc212e7cc0eb2ddda6e9e9aa341a4c9ee0de9e8b0018aace1bb1cd995ba1eaa87aa01a7a0f0f301af98c0a101f6e9dcbc0210f5a0b707aadcc813fda0c317d7e0b80001acaae48f1e87e1fa0221dffbdf01dae1a2ba03158987df02a1b099b91cf8c98b77c1bbc901b998e3f4011ca0adaf01a1dfc8d230e3901bc0c9ea7dafb803b4a2ab817087b3fa0994e6a03781cd459bbe921b89a3ba0ea49cf1039ca8fb0285f1ee9b01adfdc940e4f3f1748cbdb10189d196830ee8f8c903d7b10391f090c906b0d902d1d8021ae6d2af12e9a8d936d6f4e98102fddd83a501ab9d94e004a88d95841fafbcf1006ac2dc9716b9dbad74dfc6e8029c898aba07a5ebffe416c499d201a48390c926ad9ecb57e8fec203d488a102e0c995e06fffb4861a8d89a9a0fa
def q103 : List Nat := eval% seedRows 128 0 v103 []
def v104 : Nat := 0x2a5d1cc826fade03183c38b0101b7b4f70010d5d5968f0109c2eaf69f02a4c6fe921fecc8ac1196e4c1d668c6e3900afeaff9ea02f6dfd6a110f7c4bb9c01adeeeabc01f8899803d285abdd42f9e1b103a2f680e5109bfd93a863f1fb932b97c2ea01c9d5d3912a8fefabfb0183d826a6e2db08829099118cbe88004ac2e718f5aba50107e08bff000dcf898f11d2efc11eadcfa001aef7a50182edaafe04b7b3dfb80220c2e2c77be2ed1089a1a84fb899b313b6f303409fe72191889801aed7e10e82b99f0b01c09eff0041a8af1e90b7db02beddfb0aebaaa102dcf8b00011f0fbdf07fefec2178789ac023098ff5c95dd0560d7870df6ccc40612b7d4bf01ddb2ab910231df8e8704f0a7b2810857fff7081dc080970521feff057e8087035ffd87080fdfff8f03dbeed101dbf2bb0401aaad88cf23bee13bcba4b25087d9b00287d0a103fcf6eeb07ecf96b024b9a4d31e98e4f30fcc888811f38f921dc18cf8018ef0800799d88785011dd9858f0301fdfc8740fba384fb1fbdcff318f3a2629591f80110d99eff04bbff958301b8fdc3850c99a8ec0ec88c9d10a59c90003db0fef724bfdf8b0110c89aff0f96a3c10001aeadc7c717deccb10ef5defb018be7f3f559b4c1010ad1e2cf03c2d2c9db03049a970157a5f70009a08d8f0314cab0ff0301b3ff8f39ff930db081e801effab450ac86e20301bcfaff0237b1871f80c4fd0ce892920175ff0301d9dd8f023ffeff02a791c6840580ffa68a01e7ebe2c904e0ca90c17efe89f80dc290d21199f4b20e96e2fa04c09d24f0f4e202a69fe5b91e99d0fffdd9
def q104 : List Nat := eval% seedRows 128 0 v104 []
def v105 : Nat := 0x15a4b0b12bb9b3029be198ca0fdb8cee03b7f5c9d20624bc87af55fda902d2f1ca4ccd84289facb021dea9ac0fedb1cc01c8b9940198a9fb119e90cc49b8924aa0b30facac8107c7a9d0010290c28eef0191c8c9a331d1a5d90ed7d1ac1bc9b8f2078aa5fb6588bb8203affca0860124fffeef0001ddfef70012bffcc7018bf6d8d8019bbac6d90bf9bab101a6d817bcebb514eae609969c800db7f7a501c6e50987a7a206a3b2efe101c2e3f24daff5e303fffef8f429cfb90bc3c9bd06dca3a202e2b48d020284d4af010196a8c711e38ac816ac9713aa8c0de2df801de6a10fd8b5bd1fdfca03e192c0ba000aaeeccf169cecfb04b481c20c92948801dc9eb801d7c38c02c481930c82c98a17ffb813dadaf20503e684d5870320df01d2cfc9fa07b0acccb9056dc0870201fffdd71ddde38906999986129fbd9b1fc6fc86fb36ebfdb42b8384e306e0d085e021bff7e911eeb09802b9918928a3bcfc5fa0c1ae258e8cea02ddb0839208c2e8a80ffbea87e531a8a48016a7dba30102d1c7bcbf44b3ca801bdfbda172eab8b85cc1e424cc92e8028795d5dc01dafc02f994bfda019ca5cb04a9cdd38912c9c7a96bedb7d00003c9da97e701ac89a5eb13a8fbfe038fcd94b536afa6fb018ab988aa15fde7c802c7e4a88913d9b6ba08d9888fd218ff81b2038284a7c20326c3b9977cd1e3a804a9f0e503e2e188030ea2a3e714fcd39c000f9d94e71fecb59b15f7be9908be9ae5b34cbcec13a491980881e6e1b522d2afc696a9
def q105 : List Nat := eval% seedRows 128 0 v105 []
def v106 : Nat := 0x18bae300178e858f0a3ddbe8a70113e6b2c7bf598dccd101ae0dd2b70902e1a6cf1fb2b928b5d78914d9c18e000f83ff01a6d80990e1dac80626b4a39f40f5c6d209c68bb58001ca85dd013eb2d1ff13bc95d136c687aa99418aaeea0001c69de0b77db5a982029eb4dcbd02a7f6e01f9281e001facdfe920da7949e018fb28ef20f85d89bc1058de7fcc903bd8785ea10b2b7992884e2e80126fde701d9a89b68e8f30201aa8f0550ce973ceafaf331c38cb329b8dfd66ec4b303efae9c8610a48995a40001dcf9b72ea4c53b85ce8603d8b9a68353c0b70303e3870bd1828ae21695cfd001b0dae3bc02d2a6ff057bb68f9f0c82be62dbf08b15c9c1cda8038dd08ca13bc7bea537d69bbe26c9e6aa01aa97b10422d2cc84a70883a8d7d00aefeb000fe4d0869f2ae6aba202f4c282f20002c2e39725d6c4ea039e8bbc08c580c806c0a7fe33f9c8980497a0f3c101baa8e8da004ddfe7028e1a85c30001e9f5b70dc8d8b601b6f496f60f86f4a0011798a5ff0989b4a8418bcabc4df9d4a926e9c1c002be8ffabb02cbacbd9a01b8aff2f40390d3d48c03fc27d089408cbce804fffdd506278ef4ff0197fda808d68111d3e99a62eccd930190b0930601b9cecff72c998326a4f2aa02c0e9d0e372c2ca06dfa530f9f7a6010f85e6e726f0ffb20ad28b019cb0d089019b8ba08919d1c5e20cd6f2a302a5ec83d135b284a80397d294e123d2ff010bcda1873ba9c90026b6db8779e6cfa131a9b78001898ba0887190a313ac8a9db9018c8294a301f0a5f3fc2ff7aebafb54be9123dabce002dfd59809d7d5e90695a9903adea1914f8acae81dc2fd018bc689bb0adfb191259fcffffdad
def q106 : List Nat := eval% seedRows 128 0 v106 []
def v107 : Nat := 0x19ef68b081ffcff61bc8b100c98e98701cfb9fe0196a08c01fa8e950714e0bca702c0d20b869f820b9f93021fd28724d8ff8103cbab8d8e0204968dc5b77daf9ddb02ecb5cb953fc0ccf40db18bf901dfdebc8613bc899004d7e92ebe9b882dcb8215b7b7b10202c1cf04f3d3b193002cb8c2df4788b901cf86f8a832b6d9002edd9bdf01aeb4b3e90201c6d7e703be99a69a2481cb01e0c1e2bc0188b5f3b303cbb6a9d42fa4edf959d9e7da4ca0b5ac03178cd0e8f70d9b87d20bfce89e9828fa81dd8a4eb9fe26b7ac05bde2aa0da3f9c6a807a98cae8a0bffffd2022c84a99f0103a1d79f128cb6c372ef85c37dda9801d391d013b298a40402f99c9754c8e415868c801dc4868a03f2f8e2a009f8a2a936d2aabb1ae691fe1193c88922f39be00a02b3c0e0cf007ad7b7b73c9fcea001bdb459d4f30207e4c7ef01b083f214d99be402e3d3930acc90c101ed9dea01b2f298f616d7d28a0dc98fe20169fdfca7029cffd99958e4aff043c2ebfa0f9da7a20ba0e6e60cfad5fb966a96a3a80fd191cb0101fab89edf06a9a8cda809c8cd05ca85edb80101e0c88ff703e59dda15a6fb05039dd1d1a702c8dccb27a7d7b45490ccf15cdace0201b6faef975cfe81b5018fb0b8f6088f998a8001cbab9805d397888320e3cd0196e0e2ed33c4892cefbae870acbd9001cee3a9c2309b94d92ff08359e5f503b4bff621a9afc35287ac8a10e9f9b903a6dcf906aff0b70511cfe9870588858103ccb7e8900389ecb0800287848fb80cf60158dcf701dfa6ea01b4f886c05ae5aada09ecea2cb6a5c18c88
def q107 : List Nat := eval% seedRows 128 0 v107 []
def v108 : Nat := 0x10287f9ef03e094c8b218de82ea1cbfab000dc7e6d9a701e583e5f10386f4f782148df19a54cee3b313a9f701a9ac029a96c3b333a18ba019a6bcbb014acebfd704679a988f0281e89d0baea50103ff1ffc8503fec3c38512c2ed019ac08201fffcd81dcfdb89051589a18703cdc88480036984f7878733979ee003fdb7fba001d0a9aa46c38b8b32f19ee016c3cda44b8f994ea59504e5b6d12b9280f214a99392020396849f0105c9aeef02b6d095022881c1d70017af8af7069beed60229e0c8a702a09aeab90698b8bee14791d6a245d4b6e024e8d6fa29e1a6b501a5b2c4e301a2d4c70801c3a4ff042ff191a702cbe2fc9c010eef01fff0d9059bda528bae17a8d7f124aca2bd0ad9b3d201d280e202f7a2f401f091bbc819e7f107b0f5d5b32fc289e9029be29c980103dcdd9dc70386fbfda201f6c7dccb02ead0abc41ec9d0d801b098f8d371ffc0ea0eb9bfbc0439e4b5c70ca9db0101a9df0360dde70119c69aa744deace061b9d10002a0aab70c87913adcdab8018fef83ba019f87d48c27b39892a20030f7b6af000187c58a970889d3d6a07dd09d8a01ada79bc30ec8e4d109b3e82cd98b030bdc89a702f2aa823cb5d4f40001ebd4b0b70196aee4e50588c89ae302e6d6e3ab045fff87012ffeaf03088fdf0201e7f087010f2efffef5039ffae50dedbe8212c0a50ce0888e0803bff5ff031cc18a8711fdda850681a6860506f8a0808f0802dfebdf1f94a2002cd380870204c5dfff01cbd8e0960102ff83f707fb968a27918e8305d288814b91bfdb408b92d00001bfa7031dd6ce87002fe8bebae0ff
def q108 : List Nat := eval% seedRows 128 0 v108 []
def v109 : Nat := 0x79edd91f005b5d58d803da896f22ef58cc3013dc0b9cf069cff8aac73eef203ed95b9c30821b0e701518f9f3bf89ce0019883b9003fe5a71cacbb920a999ae7ea3ab0ae880a9dbfa4019fb2888038cac2f81cf99aeb0333aab9eaa70f81d5c4e0098dc392e01a90dbe8ba01c4ff99c85c9cf7a2019cfee5ae03d5beccb811cffbdfc1028ebf808204b8cbe2805099c3025790b4e711b99785c805a5e4a5810acc9386b81ec4e3ab3ad1ddc0ba0288a9a1b80194aae1d902928df8ac5fa1d58c25c59b04c28aead301819d8c8803cbbf9aa21fc2d9ea38eb828101eca7d926acc69b0389d382900812928733deb18344a1c08502fe93b08201cd9cd202189f80b71db2c4880266f5fb870202b4d789ef01bf9efc821286c1d004cdd801e9f9d26cf7fa9a01db929808c9c4b301cbe0c7902df8b802d8afc0c004e1a9bfbb7fc79805e1a5a2b40184aebbb333be9fd112fbe3f11985bb01c1d385b202d9d1b6be0289bef9a122b5ac16b7b791199580da02c39bf88a01d6cdedc944efcd04e39501a3bde506bf8df9a002d6988001dfca33ecd6990102a714f2a5da002cdcec87738f8bb2c2038ca8c4c4000393d1f7e77ae8c8906acdd3910294c685f10b9fb48a01c09dc1d10436b2fcd77bc9d98907a6e5b1e3019a8dc6ab0cfcb2b9a0028d96d0bd1cb18cf5689e928817d4fce818aea5a839800183fe930188cffae80025d098ef4fe482bb04c2abf0e86bdef53584b2cc01e0f4b7ea01b1b524b6d290028981fb31a896f202dcc9da01afd9a4bb12a7d6a067d4f3d90295959cb801fab0f4f30106a9edd1f733ff9797feae
def q109 : List Nat := eval% seedRows 128 0 v109 []
def v110 : Nat := 0xacff5b101f39ddcb20405adaf01bbb1fe29bf9e8a1b8080e60203c0ddef0253b1971cf0affd0321dbdb870001c1dc8702bad58203a5cf80000fefb0e706c2b39c23cef0c812c3a9013fbde6bf5399a21c9b90ea09d6ff003ffebfff03fff2858a0aa2e0b88002028f01dd978d0b3ffcf7033fff970201f711f9ed054e809f041ca485870202fbf99f0502988fd9bf0aceb8b4be02d6a784018dd4ff04d8f0910a02e6bfcf8f05f5c2cbf809d6dfbe820c01bebc8f0403ff073ec0fc8f0103bcbc87218af701fc851fddfc8a0180dde690f85b8ff58b1192bbd201c785bbae29a1cac8208de4b800019aafceff003bb9e4ef05c8bdcaf801d3faabe91fc1f1d802f7e684d218ddc18b4cd2c3010197e0d725ff9a16fab4990693f08220c6b89d04d988dc01bd98ddf80699d7ebe201a0b0eee005e4fbb0e905088f0301f1c7f7063b88808777fe9602f3ffe8030e85e197010cd8a0df03dbf6e301a0d889cb01028f0303b6f1ef071dc6eaef047c98a7011dbf8187071e9e81af448d8d050392a9d703059f96dd97117dc7870739898702b1b8fc041d95bd870389b68603cbfbc90302e1c88db70404aae4c5f702f9a5abe802d68fcfc00386adb3e906b9ea83ca01ffb5bb98228eb79905cdbc95b90ce393a00f88e9001fd0efa712dac0cd06f096ac1fa2e6e001c6dc9ef03eff90b90298edb5a10101e8d398ef0b97e7ddd106c3f0cc20a3e1da06cdcfa10de1dc8c1596bd8001e0a9fbe001e7ee93ea59e88ba20101cae5c0a703c4c0e5a865efadc601b5ddbfd118ee9fc301b4bbe202baa1f22b85ffd011b5ded504b4a2f001fa9a9aa913afd1e83bf188a7ffe8
def q110 : List Nat := eval% seedRows 128 0 v110 []
def v111 : Nat := 0x2bea4fabc0cfffb01f49ecbc2056edc870992ddf2cc014db8f8ff06f9f89ec257d9cbe023ddf8c82feb898003938cb91981eed81f9c89880e8dc38403fbc7a507b6a40507c0d3b08f050cdddab70dd2c827f4cdfa0b8eaef3810facf196dd0544dcb79704a5c4a504ebb7f91fd388900204c7b4cf3f8fd08bf50202e99bcf45cee1de0421f4829f01d7fafa4482f205e3ea9c43fcb8880dccd2b7ba25bcebab02c0c0d6189e910197edf4db00018dee888745a0bfed3298ac9109f9dbca67ba810bec88ae05a2989c990476acd9ff1cde88fdc064df83b823aee90102e4cefbd703e3caedc9038cadbefc01d6c195800104eb8086af05b2d79953edac8206828a959304c1dbbdf80398cc90f226b6d99208e9ebd4a132f78aac11b2c0d90fdc92da01e39381880897c820f1d49e0206b28aace71bb3bf990108bbade7006704018cde8f47c1beec02828b83da089ce381f80f84ecf0b84ca4cb9101eff99d86438aaa8103d3def4b008909de35dcba1e201eefff9f103c2feb2609fa1a4038bb5e1034292a487030fbaf6d4870188ee9302aca2ce8825eda2ab0fbd8cfef002d201a6da29d5d00105b6d7da9763dfd6b104c9fdcfa10222938195f744a8d2c501a7d4cd0ddf98a4fb259ba79104868280cb04dbd8c8f96296dee1e9018e8fdb01039ea5abf704c8a78c8a01c8e883fc77a2fae020f6f9cb9408d4daf7fe5884ffc6ae01c1bdab02d80addaa34ded155c0bc8309c3c4f822bcb98043b78e3ef9c9803f82be8002a2e885409b85f91cbf99a408dee684e11ee1a103fec49640a8f8baeff8
def q111 : List Nat := eval% seedRows 128 0 v111 []
def v112 : Nat := 0x2fffdb501a9ac16d6c054e7a8e124d68a890282f8fd0487c39252b2e18011bdc9ddf10ad79cda0198d7e215d89dfec871baedbcd10008b7d4df01fceca7e008bca7d98150da89f10af0abea209d9cc7c50791cafef6000582dbef8f04fec8958009a7fc03e2e0ae64f3b7ab0cf2edc104b6f6ea48c6ab308dda4fd491fb51f89b0190d7ecc82789bada79f6fad478cb8206e286dbb1058d892a82cfd10078a0d728f2cefaaa1985a918f18e9dba03f5c8e3b127eceba2d30bbc84d7e216f6df31d9de70edb555c491c104fef9d30fc88fa0d02becd0842ce1d730dbeeaa25e1bddd33aa9dfcb934d7acb801dddab5d910adcca5bd13bed797c03dd6d70008f1eeec971dfccab102d9c8f28314aa06b997f7e105019ea5ff0266c39a870467f4bc9f0986ef8eba02aea6ee941a9ebf011afc8aff03bc89b28d01fac089ca0466b9e70135d9a1ff049299a10113a6ffe7024dd383870ceca9ba0385f181c80dc8fc02fdec8bac06d7e6e8e84f9ebfe905d3a68d9567abe4890ccab8d9198ccb8002bcafd48903a3e990991fbdcee106faf9a6e901aef092b5038dcba88832e48a31d9f3f804e7e898f60680ecaca204bcdd88ad02a9c4c5a90286dfab20edb7a1d86bcea2cdb97699c2fe5cc4cee04eb2acc103bacce32fcc83fa0301fcf4d2d7014bd680cf068ff3909102ede1f4d202e9e9c8b902f4c9efd30db7c09604e7d581990583e7e2a507d8e29dc90193fbb40024b680870e83bb01d2ce85bc15ea803fd4b2b142c6a4d302958886890535adaf149c9325a7979b010dbbd3c7031187f5f721b8b68349f38099e699
def q112 : List Nat := eval% seedRows 128 0 v112 []
def v113 : Nat := 0x5aca848e0203fff7f73ae0948401e2f7d4880440c0dc8f05019ef2f720af850001d8d8f707fd80bd0211bd84ef27b6850601f39e8703cacbf23da0e38a5ef68203ff9ce34490a127e6d0880002fec706ebf3a2ee44d0a4d003029ec0870110809ffa870182bbb49059a68df02fcec18002f88aed880201beaf08ed91cd0155bcd9872abfa3ec0003fcf7af0003fff701f395e29007ebc3aac20103fac283bf086086d8c70132a9d3d702b086dee902facc01fdf6ca0006f7d4e8df01ba88d2028bf8c3a96288f69009f993d9a231a5fd8901bea1aa9107018dd9d4af45bcf1bdba66fbc9ab34ff99d873c9e399c309bde6a007c897c298189e8919d8bee95a88cce924deefb002958685890402b9f6ff0581d2e872bf9df920f3eaa309b5daccfb049fed98910285c4f868f4e10004abbc8753b4c78202fbe486e23cfffc9a02fcd21ecef8ce1db18a17ccb7ea52a485cc01eb8ab5bc059ad6aa8350dfb1a520fca5d0020eefbb9718a7850202ecf7f8a71cc4c08006fd99f4fa10baeea7c203e7abcff84dcefad105c4d58a9802c1ebfd8206b4dcd2e5010dd281b2ff65bda3dc1bec81c91eb4c4f2c907f2af9907998b2dc08ed802f5e7a4fa149fc4e4c142a89ce154eb81880252e4fc9f26cbfdc61485e54f8fcde003e3d3dae8038ae89cfb04968381068f87988c02b291befd01dbf8e2e901cdbaa40001c59ce3d701ae8ac0cc018fb9a81586ee8901b7c0a4a8b80655a4d1af01abfad50327fe888f0a02abf7ff0385a08116ebc40813a2e396f7078abdb073e9bc91058dd7b3b210cf89b4f200018483ff0055a9fdf7f7ff
def q113 : List Nat := eval% seedRows 128 0 v113 []
def v114 : Nat := 0x201edb8ffd99709f6c00eee85b69203b1f3b4b401f8d5d6f9449ba5f366dcc1b303a5b4abc125f2989c9c36c4858005d5f904c986eafc4494bf816aafbc8049a38f18dab1c5019eeaaac063adb6980bfadfbc830195fdc8e103a4f8d1b0088becad01c6edc6b101bfdcb7f3018797bc0001af70d3a4e8018ae987f301a7caa6c12aff87fa13a2fdeeab6fa7f2ce0394ffcdb0018abc9303619ac08720d0ed020898d68bf708d28ef2ea46dcffab03e1939aa11e95d89403d1f2b94982f3f11b95bdb634cbd2e012c6a687982c9af28264e2cd9940d9eee904b2e7e7a80406d3c6bf019490b7940186f0dfb602c2d5fff60207e2aa93d720ad8ca3079ad297890104e4d0bf6492d7c60101c6a58de9f764ad8e910b84cac4b118bea6810a8487edcb65aca1822789d2a85ed2fdea01069b8fff0201cce58f003eaf8ce701018ed5cbe70712d4abfe8f3ed4e7b100039fd3818705f9e5c7a665fbd9d82df3a88000058beeef02ccbf94a834b0affe338f98b660e0e6e02ad6f2c5a101bb81bf985c82ccd903f78f9cf92c9aa2f50534aba5df30a5bead2afc97960683c8850395afca8202bc99eee860e8eaec4e87c3b58a0183ddfd02a299a63298c4ee15aad2ddf20289fdb08927c4b8807ac89b0eeed30076b7d3ff0df3b784812cb4e285019096d6aa5f95b3d805daa6f48978fffe0403c0a08f0017e08f0001c7ffdf3ffffb57e080aa0260808f65fceb04b9f794021a818d87080680aeff0e9ec99e0da681db037a80970140fdfc870621ffb7ff0ac3d1860df694f89101038aff0107fcf48751d088fc0103b8ff8f02bef58a29f68bf15fdde0d8809a
def q114 : List Nat := eval% seedRows 128 0 v114 []
def v115 : Nat := 0x801c680a9bf018cce98ea2a8de3039ff095d23ec9a505d7cbefd8138cd6efa80b95d189588f8d8802feccd8a910caa3aa0bf89bacfd0581d7cd02e9d3d181010bc6ccf0ef0604dd8ff71d8dcf8d0558feb2ff010187fa8f6bfeaa0c81dd003a8a83ff02d0ebc08c3cfea4fb0383f8ce039db2cd0037bd8ebf37c794920103faf787018884fe77f781003a85b4e70a90fa86c0013fffe8c77695e4a438ccac822aa2dba486033efce2d704a3d5d6b17ab3c19101cfd8ade809e9f3d18902078acd8f74fea58111fcb9f0b610b7bddad101f7fdf608b5f3f4db0cdffbd2b303d9ccda8004fbfff87bc2859116f9dcdbbc01c68793c002b081a3d606cea9dba226feedc84890a3ab01a0afbf0601fde0a705fa808063a6d5ea53ce85904cf2dfe001eabef5a909d7b6eccb04f3b69a0008d09cd3f778c8b304e9d98301bfffe86de1f5b049fdda14eff39eb403c7ada2e3016e88e760a6aba2066888d3c3ff1d99abd3ba11f88f8491399ee3c0e9060bdc9d83972190ec8da1000dca9ce38776b48fb307d4b9b7e002a0e7cc9023bbafc8b00ff88693d801ecefec881bcae19df95cdffeb4b005d8bccef1018492e5a118cfa5de8444b8b4c34db2899d10d6850e93f9ea0317ffffa748e9dcd252f8998c08fbe6a505a3a289e804b9a0816df29dfb41a2b28106cea0d08502c980fc001acf949705b1c780004ab8e0874ca69306b79a8ae6049484a1fb09dff6ea8b06ccfce7c904a2e6e0840e85e19bb035c4b001a4d5c3e8078bc5ac08e8b2e1098ccd003bc487020aa5dc9cef2d86e58905bfd399b203c983e8f851919fed000c8b85a2ef02dadbb86dbffacabbb8
def q115 : List Nat := eval% seedRows 128 0 v115 []
def v116 : Nat := 0x56ffeed00002a299a75efcddee01be95a48a01d3e39901bee0fd22e087e00192fcbb9003aff6bcb0018d9485e30201d9b5eb9701f1a4f5b105e8f688a01aead6844c9d8ca50b91f89c3cf2d98b0ae6e2e201c08087a90b8b99dde827d8c4a09301a5bacd0611b4b5e75abead77ddd58209ffeeaa47f1fdd302018097fbfb8f17fcb684f601b9cc9105a4d6a883049a80ac9901bbdbbff529e7f2f60af498e4803ba38ed48007bbe1c1a10a97ecffa00ffcf9dbca01d1aadab303f1c2dd89088ec3e781098de187e30abff8dac92f96c9b90db4f7d0800298fc8101f6a3d3e002dc8284a51c9d9d0df4bccedb1a8be19026e6c1910501c70605e38687f704ff99dcb92dd5f5bd8a4bde8088020da28cd787018bdb9ff60001c9c7d0871ef783b08b0494d9e08a5e89dd0203e7df0292abe57a878cc619edd881e104dbf2caa04492ed8001018af4f0bf0ab983cbe80181c2dae1018796d9030980e088a777ae8a01cd9d9ffc05fffdb442d1cea5eb4fee850201d5b487d71af0c29ed90d9891a839ab9543a5f09109cf94ac0112ded0adef4ce48394a2359882bbfa0003e9e4ddbf004eaac995b701dc8894da42da9eb3b1007f9dd3c7559fc09401c0e1adbbb001a9bdbdaa16edf8ca04e891a00101a3d1a0ef1ac085fc7ec5b6867ef68c8d038490ae840ef7bee5f200048dfcc8ef03e6c690b201fac6ed03018bf5a7870007f8870402f9c8870003fff7ef0ef6d75ea4d54087ff41a6c9f6409beea15fb48405c1e9f871fdac8e21a6b8e1669ad5a27dd6fefa08b985b7890014c3fff687040180848f040481efff7e89e4063fa3edbf0119ccec99f7002bfed7158abbad04ead6bc9006ddb10adcafc320e0fdf88a45b9f09103fbfd7efcf388afec
def q116 : List Nat := eval% seedRows 128 0 v116 []
def v117 : Nat := 0x35da7e70503a19c970004dbecb70842e0cca9ff1194d3f6810105fffbdf01a6d4aeba01aaa5d002d0fdb2fb22c69fe9f121c2dfb7a00599cf9d8304d0dfa8e201efebc5979908f7b18cf04faadff29813c1feed0192d4b1a1209d8101a3c098d605ca9e88b80282cb87030bec90def71091ad02c596e40df5990147f2edb707faefa30001a493c79f01f396a88001c68dddba59ebc2b100019fb5d8a7019c99fd01f4b4f0ae0cacf4ddb101eaede4e10496ecc9019fe4dd01f296cdb101828ab090c406fbd590804ff2ba96b9148a9fc1b101edbac5d101d9d2f90195dbe8639bfe11c1f6aa04b4b68d01e5b9f08e0019df018ab097a21ddcbca783019f93b2f14adda1b9778cc701d5ab97dc58878fb1860cffd3c1a903cbf5cbe55281c580208da380ce52e4e0b228d4e8d4b215c3fd99cd0da7aeda8d67928c021aafff05f1c680019983eba201c8fee18012c1d7f5b248f7c3ea0487d885f10701f6aabf0503d2c08706b9f5b6a90406e7abff01aec1a58b0c8d8faf8002b6b5fe07caa5e113a9fb84ac0edc84a08106809f8afc12d595eb0fe6de9fa201d8f2a7f40205eb95b703a1a4a7980198e78db901f4f6caa11eabd90103d4ada6a70394ab91d105bba5c5e211abdb97982fbd88e40183dba504e2c7e8c40053bad1e1b70c8184c3ac01c0a199dab804b8e7fed377fdc6ea04d99abac801aabe958255fda80509b7c3eddf02f4a0d9e906ea818ca803b08b83c004c4d9c9805c88afbb59e9d9c904f0aefa17ff96f131b7d9f2018280ebf50bffb086da01a082c4d32d8fa09201f791c5981bc2dcbae904efd0830dc0aa813be1d0b0017dc4dcd705d290a38103b787d7b10297b0dfd20dcbdc988002c4a2f4a84da2b9090185d29c970193adb7cec59a
def q117 : List Nat := eval% seedRows 128 0 v117 []
def v118 : Nat := 0x10a7eb888866f4d8880ea99fa28a07038080870303bffff70105f080af01b78ffbe50105fffcef7ffdf939c081a1003e8088af0304bff0d705bfe7b635feae73c8a9b609fde5f90187f5df39bf918e1cc588fe023ff8c0970f05ffef1ba081cc9003fef4823fcc8201c4feb1f955ef81e905ecd2aef028ae9301178cabb7019ce7a5800302cc88c18f0d01f485cc8701038ab6a70003b3a9d77dc0d88c06bfa1e20401bcb6af0702f2c7069d80dc30c990e00ba2b30709cccdaf72f492da07bd95fa5897e79e000ffdd2ef3080ed9405cbf7058cfa8b8019fea3e9a803f5d494d20ba096c5f804bbc0820285b8a0a23fc5ec8101b8bb998119e994e003f098a6b901f489dfd80514a29dff1defacd78905ceb18af20fe88903ebd5bb7b84bacb03fc9bed0107f282870cd7b50433d2dda701849bd38e0d89dbfed910d3daea73fc89b3019cf7d18102ef9296b013f2a5ed8803df8ecd8d06029bb7a8c702b0c7e7de8552859c8003a0e79238acf452caffb8e031e1b7f901bed584a03c8bfdfa03d8e7e7f936f3f9028ee09091013ee3839711dabbe0a55ffdaf8d77e7dae647edc1a801ee89f1d00381ff810cb5ed8106d2a0ff8106bcbcb9b02fabdf9803f390f1e801eebccdf905a8dce5d048f0af0ba5d8960bd8eef8f80186d2c7d857cdc1c86ef0c7e41df6c2f9800012b99ad9870bd8db08a5da848002effaa08206ebfdb4a211ed919f920206d0c983df1bc0b5fff80bbaeefaa001c6dcaca00fcc91ab01a1baa6b51883839b049cd8c9f352d496dce837eded04f3ec9a922ee2a735f9f1b912e0a4b31a9ff4e011e2fda104f39b258392c6aa56ebd0b802dca1bf8901b1e0d9fbd28b
def q118 : List Nat := eval% seedRows 128 0 v118 []
def v119 : Nat := 0x20598c08722a4a70201def3ca8f0229ecaf3cc9b90501a7efb1e720f8a7880001d9fac4f709c1a2a3fa01e0e9b6e806cbf392d108b69985c00ad9e6b59b01e282f3e36488c8a509acf392f322a7eae8ab06fdc08cf00fc685959049dfdef3058888a9f811dc8fe9e5019699c9e31ab5f1e0d90702970286b5e1da03d8ebc9d0a30da6b7cbe015c4f9c3c03fb5f4c437c983bb4f9b9bd107e4bd09c0fe9505a2f1841fb7c691c312a3d29bf12fd4d9f8bb0202d7ff6ef3fa8e3ee3bca2019fcb98d11df2f1aec009f2f2b1c402c899e125cacccc0585dde1c001ea9ce5a803e1818fe80198baa8ca2780b4e7e401089080af039ff303eaa1e10901c2fedfdf06bd80d3e10201c9eceba760fcc0f9020abbc0cce716cc94998908f288fca803f491b99a26f4d8b8dd0db2f8e78c03aad7c18e053bc4870702dd849f7ffc834cb48108f5c0e613c88a01c3b0ab901be8d1089fdac310e48eb1a00dcea4ae980d7391f705ebeb098cc8e401cb8ab59a029ba8b10197dac503b3adae85ac01b889e2b001c394cab009a0a79401bab6edf2658ed2d90301c995c8ff0aeaffa80cd5f7de33a9c08a00239a83b7019ce5fcd10026e8bfff43b89ba32298c2a94185f1b901dcda8c962688b998e560998ae00183a797a804f9aec6840006fba08f60ffabe3010bb8c498af0506d1c1d701918e8dc90aafb2c127a285c001989abea104bcd4bacc001cf087070494a6af07dcdf911ff0e15bae80e2016783dddf1cd6e0bbb1090caa81c70013b5fea70f01a2cabad7459da203a29ca2f42cb8f88dc108fac1e3f402eea786c80aefece2d831c5e303eab2f608d3e1aef8000484feb087038486e9019dd5f892a105e5f0effc32bab3de8501c0caffb6e48a
def q119 : List Nat := eval% seedRows 128 0 v119 []
def v120 : Nat := 0x4db91f40bfcf8ba010187f7e6cf01bfb2e2e814a4ef0604a1949f02b3efd0a01fd5dff907e0edbb8a1deeb9b0c20107e0effcb70492a69a16d6f0b210a1e9d801d6dfb2a9018ad88180058c8684bc0281dfbed51ea09ca377c3d3855afab789168bd6db19e693a04dcb99810197bcd8885eab98850f028882d7f70110a4c38f39f7d8e1880d05ffffa70801ec8081870803fff7df047fffff067ffc870184f9d70510bfea8f0577c3f1ff2df5ab08cffcb1bc048fce9c002ad689cb9f0a85e6edaa10bfcbda0072bea6af01fbc8c1f83ec1b7c88003fbf094017d8280870483838c91a20282d6c903a8bbb48b05b58fe008bbe5e1a4088efd810bb2fb8cea01f1dca7980fd798c2801a85d689d9029299e2d064a48d003fffdf01f6ad9e800cb7ebe0a009dbb4cf9401dafbfd0105ddaad19700179cb881c70040a4c7e70001a8a1b09f02e88081047795fc87019780c901058dfc8c97020fa3a4df7fffb3846ccf98a20dcf817edc9dfb1585a4b2a90905dac087067e8cacef017fffff010ab8db8701ed9bfbb403b79fc859fec3c88005fcc9c68c1183ccd3a805e596c9de4cb9ab0f88eb0df0f0bbdd38ab9dadca01d7bfe79a2ffff9e810a897fb920fe8881acbbae18005c7ba8dd804efdcf933e3d496912eff9717e28cfeb21681c48dee04dfa2bee80de19e8cb014b8c7eb01cacaaaea03abf0820489dc8202fff9eb039be6f811ee94a032b78dd68201c7facea201ccb3cb9bf00003daf1ef01c5d799868b03c7cedc8004f18abba820b8f3f7eb3ddb95f8912d86b593a813a1d2b2088ff9dad00ceeb35cedc69ce305ccf2e4e001fea29ea8b80d99b99ec80eacc2d928b0edaf9806d9b28d0f95d6818015a3ff72928601c792a5ae0298edcbd801ddd7f789a089
def q120 : List Nat := eval% seedRows 128 0 v120 []
def v121 : Nat := 0x4beeb889208bfbbbdc8010193fa8ee70002c3d2e18f1fba88d6d02185900eadf1ab1ac9c80302a18b99e701d0fbc08301bfe1a35bd689049292849e01effff4e10cd188b0a803acbcc08019cfc3ad890f85ddb2920aba96f003f6c2e5e104f3a7dfbe018a82bc0303dbdefe9f01a5aa988102aea8a48012a186f9d0019a89dedcf8069ec58ee8038ebcf1f8f512e2d48ac1028fab8b8849d9c7912cfba1d618cbac959c020185e3eb970009a8f8bdbf0bb3c9f5c809a298bfd802b9aef8c9028fca93ca59d7cf805bf1c6e025be98e8b202b18a80b21b8de5e3c808d6808078a9d69813a2ecdafe0895dbb005d2c6d1019ce6827fdbec8201f9928b891285dfefe91fa7ae829301ab8994a305faa4d7e31f81a7d2b06289de1df6a001b2f490c10009b2d39f01939a91e264a9c4c81fe3c9909911ddd5fa6dd2c90289e2ae8020ffbbf90284c4b106bf99f45fdae1c924ea8e93800691d9d2c13d9094c3e8060bb880870303acebebbf01fcca8494cb33d881ffc502979e9909c5de83ee0ca3a5a3d156ce9984029eea838601b3cba6bcf819f281beea03ab9989a8010287d79af72297dd0006be88f8ef0be28bd58b2ac0a3a3be1bf2a9affd0350a7a8b73af7e3d9eb529bc581f109d2a0abe265d1c1d90fe4979be806c6c0810ad9b9aed10304c08fcf6ec5a80292d1e9d9010db5fea7018be3e3910280eec7f1458789beb0018fb094930291e7958e33aa96b4cb1ea285010687ffd19f04c9b5e0de03a0b3a6ac13d697a4e801a0af9508029db8bb9f11fec4fadb11abbfa803869ec5e00185aff8c48b0b141386b40206b783a7073ab9bcf0b703d1909dee9007f49f8df0018fd2d3d9a0159d919cc202ddc1dd95b30281fff3f3fda9
def q121 : List Nat := eval% seedRows 128 0 v121 []
def v122 : Nat := 0x10f4a992011a82ff37a9dd01ebaeb08307c3a78125b4ee88004e89aaff3fa5fffa001dcb90988703e5bd0802f883ee8f40fb85fa8501fa8483048be5cac201accdc0ce03fe2392e906e2a0a7d203e7cec5ba0317e5bfff02f6bed0890008f1bc87e708f5c0801fb78ab49810c79dfa8a12d38d948319d2c5c8f80c89b6a6a0248cc98af804d0dbc302faa6e7be068aa3abb001bbc59598a35ddbe5f7d804b0fee1b102c7d8eedef101a5f3cff5e00382bed2897fd4acf202c3f7c908d5b69ce02fbf8de7039fc4df060cdbc9d70af9ced001a5bdb3b301aff8f1fa7ad4aa8222d689ead101a99694d03cf78dfb428b828912d5fe958610e5a7ab8217c5ecf78c0ca59997f909f0d4bc8003fe8da205d7d2e001bb8d81a803e5bcdb01ee9bc7820cf0aef902def682c85f8ed1a1c80ce4e2d5990fab8ce874de8701af9f9be6006eeeb5cbc70104d0cecedf09b3f2cc841cfcbaadb40005d6a69de77cbddea5f802e590b8c112afc9c0b80713cdadfbff010bbbd1ba8f0397acdbcd52c3f9b68103e4928c7885f79805e0e4abfaf10245a0e4b2bf66ceadede95baba905a1cc8f8558acd34587fa98dc50e1fdf5c603e094c78af605a7c6f28510a885fff302f8e9cb8b1f90b701b9ffc7bd02f394e5d101998d949ca807d9c08302c4c0fdeb25d0e49af303cb9bb08206f7d3d98902cbc6858b019c9ba2f41cccddb2bc0198eecef80002c9d4ddd70586d1bc94019bfbacb7c903e5d1ad6fe8b4a88a79a4a39834aa94e101a08cfc9dc82cdfdb051497d5b3d708d4feddd90012b58cfb8f23a3aa8143d7d4c5ea01d093cbe3bd0198d59f92882cfad7cac219f3c3d9f211bfa9f0029fe4a6c025dcbe92ea0ce4c8b5980c92ac84b816efb2ca0b82a5de8060d9a38346f5a505c98b0301ced4ada70d9f9dd5e9000c81a2c89f02b697fdbaefba
def q122 : List Nat := eval% seedRows 128 0 v122 []
def v123 : Nat := 0x4792bea600059fe2ff0110a698ef02f4cca89800028887b08f1acb9ab18163af9d820044bafaff01f5c4fba50ab2d6c8b25ca3a69cf81191beeccb13c2d18af918bcc6bae00de7b6f7b808d08082e85b8e868e039eb3b385031beeb6c6ff0ace83c0985cfb90bbcb0007a0a78ec9b712e79dc6b10182f7d7020daaa7dfc739a2a09ef408be92930eb0b90cfbd0a5ab3398810380d7d2d101b580eaecc901b8ffa7c16ca9ca8006ffc6c2834cb9c3ca806686e09c02bcbaa4e40ff9f3fb06aff2cba30e80ceba8106c2baad3cace9cc4eadf0dae902ffc081d119ffcb9901b2e0b4b809dfe2e6109fdcd60afdc080ca0213b3eb8710dde3000399ab92ff0161f2deccef498eb6bba41ae4b7e3a019c6e25486800006e0fccadf0396879bca0895c3e53ce68df9e40209d2c0870201ffe69f07039588fc8f0301e29ff6f706eb96e2edf507d0b0c6a30aa6b92ee597da03eea791a803028d9cafff08b6c0018cd9b7c001edebff11f28eabd613aad3d8bb2ae2bbb5e8010782d89f0cfddecf8a06ea90e015a8abe09e03fbd5e784038fb7f5880dd4ebd19e01c382e28138afd5f0b10402c89fafd714e0859202efc5ba8d01c092e9ca10a59eaba9468ee8a4be2b91fec2c206a595ee0018c780df03c8dbc08205e599908102d292c6d0e501b0c5f9c30389edfae05be09687c020d3ead0f31af0cd96f802f0fa92910ebfb4a9e8010ea0cbc1ef0202ffbff5970182bff08055dfccec37a5fb9101ecf2c4920183bdf4fa01b7bb97980403ff0036cb8bfbf71b98f78d01d6f9bb0202dde985877ef88e0d81ffcbf811e4c2f23fffc7f202b8f6f39c01adbbbf813f86be880399e1a1fc05e888a4920107fc8087050ff4b78f0408dfb7f705c18ba30758b384ef0001d880870d96db0102fec1ffbfffff
def q123 : List Nat := eval% seedRows 128 0 v123 []
def v124 : Nat := 0x204b2e9b2b71edeb97bfbc0e1cc2b96aebdb402f2feb6aa012ebba9928f04c2e287940286b3b1f2f0010387b68f049af2f9e0019ebdf4e0a507b0a1f0b8b802968797e001a397de02adfcd4dfd005a8c18d968929a0fdd105d6efa588032090a7ff01fdc0d9028087bce3088295f78006e0f7a30fd6e1a9a30c8ac08006b997dfd844faddc1b801b1aed80160d5c6ff03a4a4b3b010c5daf5e803f69fdfa603dc88d203f9fe808a07048983c7f7048ee5f3e40389aa9807bc908925f2f5deb04a8ae3a3d90e0897feff016080870303e6ffe8f70aa7ef0401fffff726ffd39e0068a2e8d98f14c5979bc101e8fabed1098cfdf4f7b90302d58fc6bf0f9ee5a7f938d2bdcda02cdfa4ecc90ec189d183029dac93a26893a48df9000899ff8f778dc18002c9fabf800f9e80830fd9c2956fe4b79b046cedefbf0aa4c3d8a316f894800287f0828301c0aaaa840283f1cff82c9dfaa88a0503e6fbff0203dbc9888f0603e4fc870c94bbfe2ac1d5d88d0193b5b2f88203f3c7fc812bdcb88fa0010ba9bfe713f7ec8e01e0dcc5820309abbf8f03cbcb8dda0e9eb3a401e599801684cdb8f97496bbbe880404de8ea9ff4b89fc89b850e1f511e0e681a529acd19812c8e1eba9038bf0d1da01dec2adb10fc78dd3cb408d97e0990b9488e1822188ff87ec03c3fbc29307bae5b7e828b2f7b9a202929ce5b9027ffce7011eece299ef05ffffee05fba3f4965f96add0911a94d50607abdaff7fcc807a86e903d2f986e101ebffb681039aa198f09802e1abf2a0a34d8ad9b69801f09de8c6e801e9bbd7b4f306d6bdb9943c84dfd80580bdb202ce8182b802999793c00b8090a0e803ecb6aad38002a1d683ab1192cdd6aa54cfd8f6ab0af8af8103c8b291e0478fe2a96ddfa6db03bbeacc85a0d8
def q124 : List Nat := eval% seedRows 128 0 v124 []
def v125 : Nat := 0x2dbdf1aa0101c685e6c702fec1fffe33a28eb1e4018ca9e9dca03cac9781021bc2d6a1df05d9ed9fe326fb8cf3d147a3cac0a000018e9693f7cf34bf95e2c20a839ead9b14bea29101fa9ee5deda31a3a5c4d93cbafde7e065e291987398f2ba8a2ec498ff83050bb69de2e48f0bc1db9da10584fffedd01baa785014b9fa5ff02afebe5e10002cfffd5f49f099ed38c01bcafb501a180c692a407c298828808dd89a59cdc2199fda5cd14cff9e3c502c5ca81b8f936f6bbc381028091abe04af8ef05a691cd9b0ed69caa15b7f3dfbc3beaf2c38004a9a2ddf5e302c0c0a3aae42889dca2aa0ca08be0b422b598adc607b8e8fed002d280b905ade5f9e47ce88cca8010a0b506b6a4ec86e92ed09fe5b905839ee480029ca5dbe46eabf4a57a879ceda340f799e115f69cb98014a9d7e253d69a3bfeb4feb072f8b78a9950a9ef9fea019cdab89b03d6b1bcc012e4b3f301adb2859226c3bd81a40786e6ceea018a9cda2fe28de3d01ce1a991b125acb8e1b2098e9f89f108f8ffc3e7b2078cc58f9202c2c8a0c4010cacdda3f70f8df5d28906d3ffd8880504cad0e2df2cd5acf5e86ae7b3cc03df88b49239ac88aba404c5e3a99202f58390c601dea4fb07dcb4c0897e9bb58ae832f48b8be102b794cdd023abb4f7e33ff8c7af820044b7acb0e70a8ac4cfe14d9bfb93109ddfd4d225a5fd30dfee8ce20202fffff48701c199b08401a5dbfffe048588ada20bfc97c94bbdce9ba80181cdf9a0841bdcbefe06c2cfc58c000eb5870001dbe7c6ff03f7b88680900009808087001b9ffff70183ffcfc0900ac1a087e305d7a0b88059fd98029ef7b782a05edbb28eb20196a59c948802e2d4f2d4980a8ee68b4aabefa4a5010f8bfedf069bcaaee814f4b28904a686cb0480b5c3960d8bc08406b8d89d8401848f9ed9ea04acaad5faccc8
def q125 : List Nat := eval% seedRows 128 0 v125 []
def v126 : Nat := 0x36a8d68a831292800006cdd8c4ff3ef7c5d8fb00339789f3af28b992cdd91ae0ab88b901d292d4a4ba2bffeea082018cdff2ad0198c99b88da6af7dce9b10fc591dae9f54ed89ba5a004b4f3abe01ac78d8feb07fae0950002d78bebe79f0eead0eb9201b3f596f242e7830171efbbbbf731a6e9c6a209b0bdd6c001c3af9bf2d115ec81b4e20713bec0870301ffcbff0206ac81bc970406bfbfff1fcd98c2cb5291f88fbd01d7b6ace1c819cdfb02c2c3aa9a2de08099f406bff990b009f5b9b09915e5cbc7f0053a92a582ff4087fbfd89068fb2fbf503c1a4c7c00db2e7e5cdb32392a3b4b230ce0ce8abd213a4fda98b02e9bbf9c801f9afaff801a6b8bb83891a83bbfa922fc1fde3aa01bffff6d107d8e1e0a6010c83d8df1bbdd180da62edd9c0db0695a0b9ab109188abfa0603e3cbe8ef01e1fc9fcbce268acfb9c20301bdd89cff01e3f9eae801cbb889e4109e9fb0a805a2b3a5acf801a7c9fe85a41989afb69310849bb1b166cab1ccfb3fdbfd839901d7fffb0205e3a7e7df0021fff0c701f98ce7c2030289b29aa775f6d1a68341b7afe008cbcf88a016c2e9f7f10213f8908f019c93b08804d5b1cc8010a7cbe4b20282ed999b03e089c8ca0614fa8d9724adcfd805f0ce9ce201dbc293aa7f97a5fa01e4b5812792ffab01bfe7cbd91a908de1f01accddfb9904b3f2838c0552f68699873785bfcbbb15f892eb950207ffffd0bf2ca2a9fe03b6879376bcc6908c49cf9d23cce8beed3093bce8e002cca8c2f00690e8e4f9039f98cdb00597dbabe07ae7aaa853b0adbca906eed088a40b9ae3eeb904b2c1e2bde507e598b9b2b906ebd5f5e13580838a408e87ca0eb8fde8ba03849fa9e106bdd193a50f8bbd46948f95b30abccdeaec40fd85d2b41b89edb79a0ec7e186a817a1d2eb8005b39cf5e605d88d81bea4b8
def q126 : List Nat := eval% seedRows 128 0 v126 []
def v127 : Nat := 0x7db8c1b38101a28fffa3f1148ac2b9d21adde589c954b2c2d9f075e9a089058a96bbf90384aee8890001acefc1ff01a9dac5cdb101fa9fd89b801ffddc42a8b7e50a8ff0a8a7f80017fe98e0af06dbb78bea06dc98caa14cd8b8e8c804fdc78a80b06beddb85d2032bacb6a2b73d87a7e3f9028b8ec782a502edc7cde82feca8b99a0483b8f7d9cc31dbe2a02a81dcdb8140fec5818318d6dba3f810e3b8f09025d9f745e6cad6078cbeabaa05acc5fe8202a1d0dacec401ede8a3d29012aab4dbb25be9c68fd95183aa9ca90cb8d1b2f113fc8e8e0491a28fb9ca04c8fef2e401e982c1c6b10fd4f9add3ad0f9995a9a3eb0be7e7f9a81090fbfe01b2cf85b002edeffbd319dcf517e6fb9af801aee8b594b90209bcd5f2d716e3aa8db210c897e20294888307f3c8fda304c4c0850187f29dd10106fc8f8fdf01b2f9bdaa03bebacbe10cac92bba001e88fe289fe0407d6bfe18f0fd1a1e40609edfba70703f5ffe68f031fdeff01f4e9fee59666dad2f43186d6f90bb7fbb995128acdc2f6e5000d88a2feff17fb9101e6b38bb1851d95b19a0180b6f4dd9528abfbfd05d0917381dec78d040f90c087000fbfff07dfdffcf903c984808014c6fcc08a09ab9516eec08401ffc2fc3bcd8116edbb8907a9b3c1813bbad75caaf4c88c0707d9a8e7f703dbcb888601bfcac1a5d001b9b8e5e6c30347cfbc87ff17b2e7fdaa03c1bcfad802e3dadada08c5e0a5b901ae85a18f9006a8d8f05c879a9d8804c1fef8a8019292fecdb0339d9be8fc01c191bbaaf809f5c4feba77fdd7879a018ce596ffc90bffffba079cdce4d40bffe7ea04c6b7cffc01c5eab0b3a203d184dee309b7a8d2d384079b89bdc2d90ea5d0c92a86a9daa82cc8dab290029cd1bbf6d110de8b02ede3a7d8b806af9bcfade20ff1a386e85bbbaf47dae4ba955a9c83a5e006e9b9a890014ee3ff06f7e9fea0988a
def q127 : List Nat := eval% seedRows 128 0 v127 []
def v128 : Nat := 0x4ec3b6ddda014c93b6b28f06bae5d1890880b7aa820061dedfa71afbbce8820bbedf9cb95181cdab810ce9ccfeefa901eda5bea2f87fc8afdcfc0bb59fcab804b5afefd307cec0820201f583e8ff01eefff6888950f89ea8ec0da7eacef210e38190d607d5d1ffd81d9abdd909e3b3b6268997061a91e703b9889d9b0be195f0846fbbdbeeb30288ca9a95d01491db84f23beea4f7a01095d6d334e1ff0618e5bff724d381279ac08b000bfa90c0870201e185efc3ff44fca8e5b51bc2c102b5e59acc70f9d59eeb19eee51b92a8923997f5fccb03d6998101a58bb886cc0699e9a60bb8d4d4e505f49a81f98812bfefc9c88901bba9b1de9409ece2c0d10b89959ab501ace1a57aded89de107eebffdf962eceeac07acdd018ef1b1dfd203e6cc9123d0b507c9f7eae831baeadaa3039ee7fcd78a0f8bb697c202a58c979c9801a794bce29837c1dd9180000b96d0dfa75ceca2f6c8038bd9c18ee201b59290c2d001abefa397e3428cdb1bfbd5f302cc868bdc018dd0fa8c029cfe8fe6c10044c2f885ff16e5b2a9fbb60a92888084038ab9b70bb5d2ac00059fffead70142ece4df0002afed8edba736838df58004f08102c48c818e9202b8b6ac98991183cfad93ba04349eaf874881efaad83fbbdc99a806fca0c0880a979dc1ab0db3b5eadb03f0cdb180900190fd90faed0186b6d39cc00a8cc98ca81bdecafcc83fbda6ad0edfc2eaab0685bfd0c28803bffcffa4fe058ac9b6c08003ccefaab3b90b9d84cee8f013c7aef941d2cde90001b491e68b8728f7856796beb7f103faad9702aadfc0d09602079ad0e49f3defb0d9b01d8cc08272eaf6feb2019ec5b98ec50df2d6baf101a0bfecf7ea1ec4ecc81095df85a214e496c1818104ad8ffc802eb48ac48b015e9fe2a1af72b49e84ed0df3b5bde864cf8b04bdebf48106b486e5f907aeb5c8f1002387cacf45a9d1efe83bb9969cac01908fd2a3d80acc9f04d082f00025c9bbf2c7378fd482c60388a2b5f8099eade1bba288
def q128 : List Nat := eval% seedRows 128 0 v128 []
def v129 : Nat := 0x886abf7e29d02baad9edea02af3ecd6fa0497fe82d98a08fadabf8105b8bfbfccd801bbb287b8a6118ee3f4880899e3ca89991189938ac81f87aaead4a2012296d4a5f2ef10b5cfc4f0089ba1cfc003e0fceb08c0be85e311bfb0c6a20dbcae8b804bdce8800febde8e9802dede90a88850a996aae801c581d7de07bbe0fa810ddcccfaa209a2d0f4c000289af2cfbf03b8958cb091070fe08082a70570ffb8d70503bebc970201ffff17bdfdfb28bff9ee3abed107bbe390bc07e7fedf84ee2186f0bbb884039090c582fa0286d784fc8a01e1aafad589051fbfeff70ea08080010fd9ff8f5ae5fd800e958085fa01fffa8a014d9ffde703a582d9079e9fc32ade90b606c8edefd22acc90da8006efbffca811db85fe0be6cd3ae1cfc506bfd592b807f58d848e01b1cb85e2e203b4feb9020bc4dca7029293dfbee315e8ad03f4a6db83a506fb9dfbda01b5a4e1c8dd18f3968df004a7acea80ec021a868dbf876d9dda8b9901d3d3c7d39604e9a7aef3a90ed6f6dbc902d68ac4c2d203a2fef29a901dbad11a9b8fcf9f940f92958ba1d212fb8896b7b90e8e8388db04fe9dfd800cf887a8806dcbc99cf006f995b49c01dd8fdef1a137f7dee2d1028cc1c5dad402c1b3e9b2b001b5aff9a80494c5a4a5e11fedc3bbbe802cb08081b405ec9ee090951481a7e0dd478ab768f2fffd02b4f097d8f342c6eddb911ebabfac801489fcb7a302c182c6f3da449eb3a12ffef138eaecfaf30106ac81bc970363f68897058b9381c2b21a9c96c7bc4791c9fe821f98e8e3981fbfffcce872ac93a112bcd0ecf30994ad01edabc5bcde044ffc87af0c90afa1d619db99961bd6ebb6cdbe0007ffe771f4c319e4effd028db6abf90abfcfcbf20001ddf7c89f5288b4b6c802fe9cc30281fcdf99f22ab282b3ca019bf7e6cca80d23a2b2b706a2dd89a901fa8a97948501108edcf497029a87a588883797e6ed8818efb5c5f40ca3f0bdc881eb
def q129 : List Nat := eval% seedRows 128 0 v129 []
def v130 : Nat := 0x1e8281c79a0bf79730fdc0861781808205bedba3c602cae3b6c264bcdb0010befea3ff0caedac29803d39a88bce97fe4c0f3c947c2a0ceec49dc80d31096a2c1915fc1fefe06bfd7c90783dad8b175fab5b60001dcdbaa9b9f2fe0a6d843f3bbc8fb048db9c393f401a4d4ed9a76e3cb8f8a0701be9747b0c08401fec1cc36cfc09a0ee1f1af0103da8080feff0203ff03fbff81821881cf879002d5a789e1ec3fb6b7979301fc8617d7a8c9dc029df8ce89b302ebf8cfc2529d8b44bdc5f9b029dbd50103ead7c7870bdca5dda6840caddfd88b29b2fca8b78075d3f9d3f002a791c381f10072e6c2b99f068f96e8ada408d89892dfe401d6a2f788813dcddd3c8d9cb6d404eee698a4f305bea8cdf4a015fbb3ec994dcfe8a95c9daef8b933a591d5a8da31839ac9098dfe908940bec0860beb8f860abfb3d589800341ffbbff09d5bf8e2ad48020dbfaee8c09e891aeb9b41bcdceccbdc80ec8ecd1638d89a6991394c2d69d03dadbea803dfebcb3ab019edfc5cbd80af2b89ff6a802bfd9e0918b09a795cad0159683d0815f8f908155dca7899118c7e6f013fbd4ef8b1390af86b4f809f7f586f0e80390c9bad3c402a4baa4e104938ede82fa16b1a8daa4e20294ecb7bba202a2c0bae4880134baf3ff13d298be81039f8bbe8de058fb8091a949c0bdd2f80cfdb09081059cf1fbf89a02bd84f0a513c3f0a0ad01aaedeec6c101a08bab89fc04dcce8382940259cdc68e970a2490fc9afad701878390e8880199d28dce0301a9a3c0dff71282b1e0a80295e8c8f4db01c3fcf1de0104d4a8829f0284f0f4bab402a7a5d990b32a97ccbb02e4f3fafcda01e285edbde002bac0b5a3d0028b92b8c4a803da9291890516938dc99f06c783bab88d7bdcadd8109ffbd2a80a8fdd93820ff5fd82a1f00490c89ca9f117a1d2b6e909c98192f6f905a6bba9878b02e7ae8d04ad8297f59411d0d2b0fbea88
def q130 : List Nat := eval% seedRows 128 0 v130 []
def v131 : Nat := 0x1682a9af8021c1fbb5e002bda49aa10fa7b6c817f481d3dbb003b2feeeb292199c84f5d6a107e7de8adcb12fbda7f5a008e6b2a2e2e87c98a122d086a6cd07dfa88b8dbc1db2f5abc4f83fa3d180819c3cf39cbcd6f14fbec3c0880106ddeb9f8ad715d5def6d809cfc6808402f1d9fed8010280ffffdf0ae5e1bfce0791c2ecb293649d9286a90bfff5031db78288a75ffec08601febb84029ebcf48648bfe69c09f4ed0cf882eaeb08b79fab0a01c7ffa4ff0295e7b6b69a059e8ec987f1089c86fae1824aabb957a7f0945fc0871da2c08ff601fdfbfc880fd09f88fe43a3dfb6e0c304dca8bbf0e807cf8bd2a5b801d39ff89b1cafdffc820192c08e8103bef988030de9dcf8b738e6d5c854d78da78b0f88aba6e20ce083a6a21fc189fa8001eb8dd502e387d3d2ea1dacb2aaa9b00294dbbb9fda0181feb2a2b806df8ecd82f805a59da9d9e405019ffff98720a6c690f4e018efc5ffaed10daaecf495ba0bf5cd18f6b78a9f991feed2c6dd880416deb2eeef2ef1cd8e8901aec08083940187a1b5328f8b0628b7efff05f1d7e5aac202daf7e2e7e91bf48dfce84291dbf1a1d00af8888188e91b99d39dbb4fa9a4a38104bfccb2c3aa018cc2cc8d820a84a6b38cd00189d9fc9ad112e3c4cde425ea9685900a308ad7ecdf1d9ddffef049efc7e2ab05f6c6afbcdd18b9cef5864eb9cb810ccac2e5950496c8ccdbe0018a9cf480c304f6dabfcfd2028adde5f38003ffe5bd8133808d988b06ecfcc00280fef7aed979fbace20f86ece38009a59f82e836bba7d493ab02ceddedec8a24c79ddfec03ffe7cb8204c7ebd10112b8fb86ef004ac5c087018ab888980fd2a0e4f8060197f39dd9cf019ad59dd1c202de95f58d886080bed3fb5aa5fc8601bdf286838279959381d202018cb5f4dcff02caba8ace810fabe7eea101cabdbca2990493a2e1efd90388a7b2e3ed2e87b5b0c25b9cf10001c0f1fe976683dcb7d21e878a96ea980f87bf8a19f4dfc78001e3ecb8998017fffedd808289
def q131 : List Nat := eval% seedRows 128 0 v131 []
def v132 : Nat := 0x193e686b1ff80098fbb9abf8118e1c1db86e301ced0a7fda206c1b484c8e103989a0387fffdc7a80302aeafff998f09ecf0e7fe90094bfd94abc701b0f283d4900258f7ffff15ca83cfc18b03c8becdd79d019eeaa8a0e203eed4ddc38a03e09ff0c2fe6f9a84b1aad90013c6c9af44ddffdac8010be5c0a1a2bf058b8995dfa42d98c783900407aede80b4bf0bf7f980be9802fa9a9afdd602adc2ef9ed142b3e9f3deec4182fdf6fc09fde586c105bf9d82cb10fb9f0447ffcebaff06e8a391c4fe2ef080802fa2fb02aedab2808a045093fe808f608082fec6010182ccc4bf0cecfbc80030c3c1c7030386e3e6ff0599b29806c0dd880b96c489e14bdbb7f80125d3cd968711d4b9b28003dbad94868b08bcb689ba800feffec4854eeed10101f0cffffcc72599fd05b89fe083c50001fdf0cfc08701e18b98f980010180b7c7870484869985dc7b9486feb80267f5a89ff2f7018ba1c0878b027087fe8704fc97b8fffd02d3938ce4f801cfaadf85e03c85fb21fad693f01b9a8cd1ba05f9e294978603ff84a9a00cc6fcabb08b01a0f8accef9309ff70fe3b080a4e004a2a082b3d45cd7ee9203a3a9e5b4b00d9ed9c0a9c00499abffdaa101e1b1f1f6d908fdcfe5fde35da5cafffde1569c97c9092ba8a6d2d717a385818a27dafeaca214d8a2a5ebe13c9ed9c0a30991a2c3f0890101cf9ed29bef42b896b5c7d343efaaebc028a788aa980490fab7a8d818fdd4c1d68a019df3d528abe0c48901d8d2a48a04018791eeb7973df6dedeabda258ef4ecef8313aed2cdd6f208c8a0c6dafd26e9c1a88c0cb8f988a4068ebacbd9e00001cdefc699ff269f87d9ca0194b2e0faca0bc3b8b0a0a100029a9c9b9ae702a8a2cdda9805a4ce8d9bcc03e9e5bad7b926c9ffd0801793b4cdc5e032d9d48cbe823da0a098900536aaa1e1df76efd4b2da328881abe502a2fc90d8a90db3dfedfcf170fe99e947fffcd202d4a39ac7ad01b4bca295ea0bebab86aaa902c6dfa9affc0dd6cd8fddf11fc7ea85d388249bfed69401e5adf307b1df92bab923f0d2addddf88
def q132 : List Nat := eval% seedRows 128 0 v132 []
def v133 : Nat := 0x1480ccdeaca901aaf68de7ca0292e8d309e5f0bac78007b2b0a0f2c9000e86e3a2a744ecdca1d0800018c59fba92ff7c93b1ba92b01ccc89e9e101c1bafb8102f2d8a2acf81b85c29ce7b81fb2f4acd8e11f9ad6ff840598f4fd81b844d2e381ca8002baee92fdea1db6b3e6abe101b995af83d08129aef3fb938151e1ffc18c27d689fff801cdf6f1c4c5d00c88a99fc6d8078eb3e3c6b16ea7c5a69ab901e9f49775edb48e99e00ba6b882b9f306b9e9ebf3a60cfe9696ba8b034ed4cb928711b8f5910302c29981bec717d3a3f4fdc602df98a8baf003bfb7cd82f10bf8a8dcee800addb4afc0a90194c1c0bb93f04ba180c7e108fadffc8a9201bbbcaeb8e110adc4b9ada90208bdadb7f0af02f09defefe103b78b8da9a31684c9f5b19a7695a493d1b825caadbca4c61d9b819cb0b001d8d0b0acd807c294e4d4a32c91faac9aa001a8b9908c8820bbf1a7ebdd018fbfb2d9d953f892d64ca6f5bb2bff929ced811985e6dceab023fec696f6c071edd2d7c38058a1d489e5d00ad2c4cc980d8ca5a5c7cb01c2c99ecebb0185dbdbe5f93f9fdff8800443a1b9f6ff0ec0f0ce8989036ef7efff0350fff79f3c91fe8de302edf9deee50fbd702aefffa9804f8fba318ff8cb2840bb4e89f0501bffbc0870001fc808702bdfac096010fac84c5c087000ff1ba88bc870103fbfbec9f003a85c297e75f9e808d01029de083ff7efc84803fbbf890001fdffc870183dba0e687eb0cc0dae281c915bd9af8a001edb1a9de82000d9eb3dba49f3ebcbdf58501e08ac5f2e80201b6f2c0873c8387d89b05a2c68284920203e7808b9f1c9983d7e5019dc29482198cac8316bfe696ec8201e096d3ed9102aebb809d003997c783e705bb86c0fffd007cc9b9870022e6abc38f1488a9d0fdd10386fc9101e981eadccc0e8392d2f40cecb4fab7d906e5a5bfc6990deed984d48103b8e7c183e30437e9b8a7870cf0dfcd86a133a6deb3d08233c1b1a8e9d2088eb7abbed916bb95ead4a24592cd6bf1adc8bfbc0001a6bec08700049ecae5f08703c3c9d8a1f10180eec2940699bd90c1f337a3c48e81dca8
def q133 : List Nat := eval% seedRows 128 0 v133 []
def v134 : Nat := 0x4b94b3a8b5f803d5b0eda03edbf4e0bb900ca1eda8cfd00ea18084a5ed17e5edc9bbe83ecb94f7dee402a69da99392a40199e3d4e49007abf3a4aaf00b8affbdbe8210d9e7fefae87ca2d315e6a2ff82c51acd98bcd9e418b7e3fbcff9139ae6b6c3d9048aee96a9ba019b99d8e9904388c7ec9eac13abb502ecfb9cd30180c7bccdeb7decf3c880ce02c285bf01a3d8d1cdcef306b3e3b98fb118a085b1fcb40cda8bcdb1f10246a9a8f9d3df0188d7a5ca9842bffbcaa6e101c5ab96e8c959d3cec9c3018bffbdfade0584e5a9a6cb807ebcf1e1881df89fdcd6c80a058298808702a5dfddfe59fff1fe7afe80b093070381efebff61ffb3983ff99890e4eb05beafec913685d48fea089bbfacfa0281bcc2889e811ec0dafcd4910be8ea8e9c84078e98d7e0e90bc784d1e4a30201f6fff7f72eb19778fffc8003bfb6bb1b9087dc885af9f8c19d26d5aecef002e2b1d1a0800301f3efefff01dbb08ffa0c809c988fab77ce83fac93c97fe8fa002cbb2f39838f4b8afe03bb8addeab823ffbd98917e3f089b9e55efca341b9d9bdf4d102b488a9daddea39a5aa8be7920befdbbcd0e8109cdcd3c1eb14aabbd0cdc063c4e4958199208b8fb3eaa804f2a99ce210df95938168c3f2999907b6fb9389853ff28bed37f9d3b19036c48c82aa98018ba3a318cca59dcaa401db80808201ffdeb38183f203a5818de5e82efdbe819082578fbd01a6f8cb80840195da9acdfc11bff7f8fb8a07978bf2fbd113d6cd9ebdaa03938f8082940201d6afc087021ffffeff43b8c0fd329dc69eb9ac02b5bac08309c39fd30f99e5c6e301d189b9fc8908e7c39fc798079cf7f7b4c0769daf01de98ec8ee3c502aa9ac082148d80909a61d1b2d2c2074c8ce088f704c0d4c3d2d418f9af94afa01bfea1dea803e1998389820fc5cfbcdf821cdc8dd080a80805db8390e5a728aff28fc4018fffdbbbfd6c9bf480abe4179ba6e3fbb831b6ab0198a58698d80b029ff8c08714dde081c0a60487e1010186fecf93f73ac1d2ec831e91e3fff907fbf08c26848d8831cdc2a37584e5c8895fced5938df1ae
def q134 : List Nat := eval% seedRows 128 0 v134 []
def v135 : Nat := 0x1e0afa5b6c869d38cd5faa001b9ac80f6d8060ba4998bf4b707ffcb8001cc84fcdcbaa30780ffcafcf14095a589aab906f9a4b4ca9aba7885bca5e2b80009a383c087061384ecf0f5a701cad2a5dfd7880a83d691048de1f691f8fa0381da8fcffa01a5b9e18d913ac09180a8003b94efdfbcf71e8790b7f7a90008fbcac08702e9c2dd8ae26f8686d8f0d030aae502e49ae9d0b2069197ddb84dcc9980d1c82583ffae9ae006be95b5d6b6a05fefd0b5fce102eaebdd8be824b2a9d6f3ba0780b5cdb804b7d2eee9a009f0eaa5d1c8ac02cfa7dbf8fe03a7f8b3e307dd8f92acdf9b059180808054a89cada6c00790e0b391f29646f9c6fae4b20483d0a6b0913fdebbd9c7950b9ff197ebc90199afd79da0a92fa7809192e304f6db848de0920180fcfff2896febb2b2d3ec05d7aaafd5aff001bddbe4d0909b018ab9d899bc980290e4bf99b101a0b4bfc2aede0209b5d9c5eea7ff32d9fa9183f10aa694ffcfac01fcfdffdccd408ff0dfec9d718494b7f61b9be9a9020cbfdabf9f0108cfb8b1f0d70fcef874afeff085b801f687f3fc9004fdfe8c8bfffb01139ffeff0889c6afd0f802c5fbe7ea17f3d2d0d8aa0102f1bba5d6ff4a85a90ac2b08af85fe88bbdeb8116f880dfaff005d4e5c08601b19fdce8bdfe026e8ef1beb38705978bcda3d0fa02c08ebcf4e0a810b1d2d9fcf9018789f5deeeac02edd98b0498be9daa8e9a05c4929eb2a201ba98cccae5a008888d80b48b7abb83e201c4b2acc09b6682d6888a65cd89c2b88811dca3a496e10eabc693caf802b49ca7ed8303ba9ec2acafd804d4b3c08101f3c9c1016392a0b6f2d70144c5f7c8e1bf0001de84b1d2ebf72efee08a80990cb0f9fb064cb7cefeff01b5869cfd8024c3c29480f80196a5b5001afffbfe8f05f2cb06ebfa90958c01fcf8f70540808befff01bca39dfdfb22cfb293b933b0abcfb2d55cf1ed2a81d5daa482059eb2910189e9d7edfdce0289c3e4b0acd2268e83b9edc9129882868fc12ab59fc0918644838fc4e3e533a8dcf2ac805fb89c8ecaf404c2b1d7d380078de6a2bbf201df91d0a20398f293edf9d9039fdbdbc9ebd052e1f3e1d4e312879e89c6fb16e7d1f3f7d801a2f5d48501e4c7e0b9c68810b4dbf99a88019fdf8ffcddf2bd
def q135 : List Nat := eval% seedRows 128 0 v135 []
def v136 : Nat := 0x7e7afd2fc848a01fe858b27fff0b0f9fc835ee485f7e147a19bf9ffa0128cc4f5909be1298192adaac9841dacffebc1db8231c4fcefe3f6c90ccafafed9e2d91dd3b8a7e7e3fb12bc8be799d102c49eaa9cb6bb01d6b891dbf8820398f5df0690ad869de7e40010f0998ce6dcaf02b7fb80c1fefe24e5e9b2b182179a9e8bd0830afc87fc8005ede0ee87a78002e3f8c68abdec1ce185ed85cc9103abe7d4c0e2ab09cae3dfb3ede87c9a8fffb2f819dd9596eed08620f5d1a7de05d7e0a684a819b69ee08dd0813eb2d7e8ccf616dcd6e690d0f00fe58acdccbba8029dbdde9fbafb2ab9dce395880cebc2f51aeef587e9f8c0128be2bfbfcf9b0780ecb8ddc2f004d7f39aebdbb010edcd07f6dfbad9d4810280bcab86e18205cf8abbb18880038697abc6ad881df9affaa689f901d7f8a280a18117fffffffd8101e8b2a0bdda803efff7e10005b1ff90bf07c7ee8380f4003ffeff17ffcec08303d8dfc0808322ffdef080d303d9a792b09cda13f7d8ac91a2dc07c8d8fdf2f81cf6b8e5dc8a03beef9ab18206dfae93b280e0059a8af48beca301cabae492859d1e989b8099dee03cf1dbcc9f8e06fd9d9cc79205c788d8a7c1f110899889fec38305e894c887f4d307e5d5cf26a5b08284b60003998eec81809714ace8e9eadbf00795b597b1eea20186fed5b081d90197a1b3e1de8926c8eac2f285079b9dfaccc5c100099e8481c09dff1afb9e9494c954fca7ec8ab101f3a3bbfcf120abf8dca8e01797f6dbe38169c9cb8cf8a205d7abb9b6dfbc02c0faf29b86c1138fa0c8dae80bc1c485e4edb5089aef9ffed317cc819be8808907fb8596d6f6fe01b5cdcf8db3f114fa94f39493178f86a0f5810003c6f9b1a392ef08f1feb2de808101e4e1c18ce48b04b9a9b53693e3ddd8da02a9aadbb8d6d85ec984c106ead9fc9cd99803d1becf8bf7e4019ac180f5bd9805c4bcd58e88f009d787cddffba202f6f9eabed18307e8cfc7c7be8a0018809fffff0888deffe603f79fc0a104858fdd96810001fbf6e7e3a78f75efa903e3f889879028d6d3b4fc089dc79d99e6f002a091d39ed3f947e59f01e8e58c9bad01f2e1fdece201efd78280848a0203e39580808701d9cabf018faea285fff601ebab8a8af48a0becb9e49bde820103ffbaa1b7bbdf02deaef9abe0ad0ca5fcc99501859696e7dcb007b1c09ad09af972a080cdca03a7949790fa888c
def q136 : List Nat := eval% seedRows 128 0 v136 []
def v137 : Nat := 0x4b5f3b543f78e98d796bffb24a9d502d0aec799a7b7bedb3c99b2d993c1c1b602cec89082bfa49dbc4bd5cad4d6a1e419e689aab090fee033b4a4829ccdf58b02f7a3e301c9c6dcb3ceb284e018808d82f7f4fba0488990f6c88b8d886896b5d5c080b3fe02b8b3e684ffcae835a7becadb80809d0b85f8c4a8fff7e101ba8ad0d5b898c10ee0fc9deac5f0b11bb8f78d14e482bfe8ecf08619afd6cda4fec4a81ba3ddc4c8a791f00053ba8ae6b7fa8f06e091ffd8cdc1a00ca8def682dca801ff81ff9f04b1fcfdda8a96be10b8ddab98cdc99804feecc2f2fbb2f908fbe7f4b6b5c015e39917f7bea0f9acf001fed7cb76f6d296d8a1d211d8c9fdb0d1cbf904a1c998ae87f0801bfcd887dcd1d002c7cfb8f9ff9102fcd0cad6ec83b203029ef2dc85a7f75db281a9dec88803dd9488e5afa48309a09395b9e1adc0049ab9e3b1bafac103e4f6dad294b8dc0299e7fef5a3fbc80188ffc5acfbabe006ace1c884fbe6806585a69c88fe820282fea2ffdfcbf43d86e2e0a69ef101c490edd1ae84a307bfe7afcd93cd830202b7e7fec0870202c598d8c1f2b0871082a7b29fd0c30301d88188a3a9ebdf03e19ffa8783f40108f5e491c6bcd3ff01b1b5edbd81f4800a92d18cc4bbf836cba5bffaa7f975d48dabcf818203daedd489e1de9002cac1c3d0bac110bcc7bb80c2bc1fc0debe8088815de1c1fbf499019fa1e68483e9f55da7e6a3cea284028390b1f4f1bd8201fbac92a5e5c383089aefbcf6c081019aa7fec0830180fca7d5f8bba307d189f095c58153f1b491d7f7e6018ffcfec08056ce9085c7f80b92dd8e84ab800e9683faf7d5810307e4dcfcfdfc977ef3f7da8a9a9a019ee9a4f0d7eb9465f1fcf686fdd0409bc301a594bc93c5f1ec6ceaafc5979aba6afee909cde4c49df4f910fea6efaaf6c536e495ecf687f02abfa3e1f381ba0401c49dbe8f89f6e708809bc180899d01d8bad31fbffffffc8c5ffebec0831181b9bff48007d680e3e1d48457f9fdca9fb6f97fbfa7ecb4882fe6e0f2828480018f89ebee929185618fc48080b08308baba8be5001ae3f9cbaeaf10e5a8dd83c8f937becce1f6c8e00ce78495d480b12a80ea88ebfaf604d99faec0b4f05ee0d1bef49010a7dda0dbfb18a2dfa28047dcdbc0800c829eb8f3dce80a81ab3692b9e8f991a0589aaafff8b0800fbda791ebbae823b09cdaa2bd98669cc5030dd0d3fbfb84876185f7f0fb8014b0dd8e9be01cfdb7af98a1a0228efc91dfb4853db3c0a1d8c03adc8099b3f0cc1497b5f6a2cdf83cd9ed898fd6b253959ca9f8aad10194c0f9e4fb0ecbbe869b91006080fffdf72fff9bc08504bfd9b58a0fffddd780969a88
def q137 : List Nat := eval% seedRows 128 0 v137 []
def v138 : Nat := 0x5feabeb7d7bf8580a004a991cfccdfc3bfe029bfbbadf4bda3bfd012afad8aa4a3f3c0a01ffdc5c282e19a80930ec8dd9cb8a5c7c08211a899e284fac0bc820fc5ffbad08081fb3ffef28090de808499
def q138 : List Nat := eval% seedRows 9 0 v138 []
def ps : Array Nat := ([q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15,q16,q17,q18,q19,q20,q21,q22,q23,q24,q25,q26,q27,q28,q29,q30,q31,q32,q33,q34,q35,q36,q37,q38,q39,q40,q41,q42,q43,q44,q45,q46,q47,q48,q49,q50,q51,q52,q53,q54,q55,q56,q57,q58,q59,q60,q61,q62,q63,q64,q65,q66,q67,q68,q69,q70,q71,q72,q73,q74,q75,q76,q77,q78,q79,q80,q81,q82,q83,q84,q85,q86,q87,q88,q89,q90,q91,q92,q93,q94,q95,q96,q97,q98,q99,q100,q101,q102,q103,q104,q105,q106,q107,q108,q109,q110,q111,q112,q113,q114,q115,q116,q117,q118,q119,q120,q121,q122,q123,q124,q125,q126,q127,q128,q129,q130,q131,q132,q133,q134,q135,q136,q137,q138].flatten.mergeSort (· ≤ ·)).toArray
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
def j35 : JumpBook.Page := ⟨eval% tree ps 10 4480 4608, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j36 : JumpBook.Page := ⟨eval% tree ps 10 4608 4736, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j37 : JumpBook.Page := ⟨eval% tree ps 10 4736 4864, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j38 : JumpBook.Page := ⟨eval% tree ps 10 4864 4992, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j39 : JumpBook.Page := ⟨eval% tree ps 10 4992 5120, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j40 : JumpBook.Page := ⟨eval% tree ps 10 5120 5248, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j41 : JumpBook.Page := ⟨eval% tree ps 10 5248 5376, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j42 : JumpBook.Page := ⟨eval% tree ps 10 5376 5504, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j43 : JumpBook.Page := ⟨eval% tree ps 10 5504 5632, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j44 : JumpBook.Page := ⟨eval% tree ps 10 5632 5760, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j45 : JumpBook.Page := ⟨eval% tree ps 10 5760 5888, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j46 : JumpBook.Page := ⟨eval% tree ps 10 5888 6016, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j47 : JumpBook.Page := ⟨eval% tree ps 10 6016 6144, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j48 : JumpBook.Page := ⟨eval% tree ps 10 6144 6272, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j49 : JumpBook.Page := ⟨eval% tree ps 10 6272 6400, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j50 : JumpBook.Page := ⟨eval% tree ps 10 6400 6528, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j51 : JumpBook.Page := ⟨eval% tree ps 10 6528 6656, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j52 : JumpBook.Page := ⟨eval% tree ps 10 6656 6784, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j53 : JumpBook.Page := ⟨eval% tree ps 10 6784 6912, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j54 : JumpBook.Page := ⟨eval% tree ps 10 6912 7040, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j55 : JumpBook.Page := ⟨eval% tree ps 10 7040 7168, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j56 : JumpBook.Page := ⟨eval% tree ps 10 7168 7296, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j57 : JumpBook.Page := ⟨eval% tree ps 10 7296 7424, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j58 : JumpBook.Page := ⟨eval% tree ps 10 7424 7552, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j59 : JumpBook.Page := ⟨eval% tree ps 10 7552 7680, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j60 : JumpBook.Page := ⟨eval% tree ps 10 7680 7808, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j61 : JumpBook.Page := ⟨eval% tree ps 10 7808 7936, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j62 : JumpBook.Page := ⟨eval% tree ps 10 7936 8064, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j63 : JumpBook.Page := ⟨eval% tree ps 10 8064 8192, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j64 : JumpBook.Page := ⟨eval% tree ps 10 8192 8320, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def j65 : JumpBook.Page := ⟨eval% tree ps 10 8320 8358, by decide +kernel⟩
def jumps : JumpBook.Index := (.fork 11450450047 ((.fork 230774623 ((.fork 15590881 ((.fork 1323367 ((.fork 159223 ((.fork 26407 (.leaf j0) (.leaf j1))) ((.fork 528383 (.leaf j2) (.leaf j3))))) ((.fork 5055487 ((.fork 2944681 (.leaf j4) (.leaf j5))) ((.fork 9734551 (.leaf j6) (.leaf j7))))))) ((.fork 74614807 ((.fork 37604327 ((.fork 23983247 (.leaf j8) (.leaf j9))) ((.fork 51534313 (.leaf j10) (.leaf j11))))) ((.fork 134912671 ((.fork 103044013 (.leaf j12) (.leaf j13))) ((.fork 172197071 (.leaf j14) (.leaf j15))))))))) ((.fork 1749126823 ((.fork 623320931 ((.fork 396694951 ((.fork 308384767 (.leaf j16) (.leaf j17))) ((.fork 490432511 (.leaf j18) (.leaf j19))))) ((.fork 1022757121 ((.fork 809040871 (.leaf j20) (.leaf j21))) ((.fork 1309364113 (.leaf j22) (.leaf j23))))))) ((.fork 4082060347 ((.fork 2605877761 ((.fork 2157215743 (.leaf j24) (.leaf j25))) ((.fork 3323760361 (.leaf j26) (.leaf j27))))) ((.fork 6104946751 ((.fork 4975908863 (.leaf j28) (.leaf j29))) ((.fork 7380475903 (.leaf j30) ((.fork 9372958813 (.leaf j31) (.leaf j32))))))))))))) ((.fork 445803814783 ((.fork 64101868927 ((.fork 25769752831 ((.fork 17238565633 ((.fork 13999626247 (.leaf j33) (.leaf j34))) ((.fork 20744873983 (.leaf j35) (.leaf j36))))) ((.fork 39870137311 ((.fork 32150332447 (.leaf j37) (.leaf j38))) ((.fork 51334110973 (.leaf j39) (.leaf j40))))))) ((.fork 171820217341 ((.fork 105327362047 ((.fork 83030703031 (.leaf j41) (.leaf j42))) ((.fork 136916082733 (.leaf j43) (.leaf j44))))) ((.fork 292982340863 ((.fork 222120766831 (.leaf j45) (.leaf j46))) ((.fork 351245131807 (.leaf j47) (.leaf j48))))))))) ((.fork 3813192625663 ((.fork 1221183782911 ((.fork 775379468287 ((.fork 597291583477 (.leaf j49) (.leaf j50))) ((.fork 905904402943 (.leaf j51) (.leaf j52))))) ((.fork 2095613092087 ((.fork 1648986424831 (.leaf j53) (.leaf j54))) ((.fork 2821445019647 (.leaf j55) (.leaf j56))))))) ((.fork 30099073400807 ((.fork 9557232318463 ((.fork 6225524686847 (.leaf j57) (.leaf j58))) ((.fork 16345237524991 (.leaf j59) (.leaf j60))))) ((.fork 134338855311487 ((.fork 61022710902487 (.leaf j61) (.leaf j62))) ((.fork 560807522729983 (.leaf j63) ((.fork 21622075842271231 (.leaf j64) (.leaf j65))))))))))))))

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
  refine ⟨x.primes,fun q h => x.reserves q (perm.mem_iff.mpr h),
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

theorem Dead.perm {N t : ℕ} {O O' : List ℕ} (h : Dead N t O) (pm : O.Perm O') : Dead N t O' := by
  intro R s
  apply h R
  have pe := pm.prod_eq
  exact ⟨s.primes, fun q hq => s.reserves q (pm.mem_iff.mp hq), fun q hq => s.free q (pm.mem_iff.mp hq),
    s.absent, s.floor, by rw [pe]; exact s.ledger, by rw [pe]; exact s.below, by rw [pe]; exact s.near⟩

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
  have pr (p : ℕ) (hp : p ∈ R) := (s.primes p hp).1
  have budget (r : ℕ) (hr : r.Prime) (h2 : r ≠ 2) := listBudget s hr h2
  have demand {q r : ℕ} (hd : r ∣ q+1) (hr : r.Prime) : 1 ≤ (q+1).factorization r :=
    hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
  have info {p r : ℕ} (hp : p ∈ R) (hr : r.Prime) (h2 : r ≠ 2) (hd : r ∣ p+1) :
      r ∈ R ∪ F ∧ 2*r ≤ p+1 := by
    have d := demand hd hr
    have le := Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization r) (fun q _ => Nat.zero_le _) hp
    have b := budget r hr h2
    refine ⟨?_,two_mul_le hr h2 (pr p hp) (by have := (s.primes p hp).2; omega) hd⟩
    by_contra h
    rw [Finset.mem_union, List.mem_toFinset] at h
    rw [not_or] at h
    rw [if_neg h.1, List.count_eq_zero_of_not_mem h.2] at b
    omega
  have unique {p q r : ℕ} (hp : p ∈ R) (hq : q ∈ R) (hr : r.Prime) (h2 : r ≠ 2) (rR : r ∈ R)
      (hd : r ∣ p+1) (he : r ∣ q+1) : p=q := by
    by_contra ne
    have dp := demand hd hr
    have dq := demand he hr
    have pair : ({p,q} : Finset ℕ) ⊆ R := Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
    have le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ => (z+1).factorization r) pair (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair ne] at le
    have b := budget r hr h2
    rw [if_pos rR, List.count_eq_zero_of_not_mem (fun h => s.free _ h rR)] at b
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
      exact unique hp hq hr h2 h (hg p).1 (eq ▸ (hg q).1))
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
  have cV' : V.card ≤ O.length := fiberCard f (fun p hp => bigR (Finset.mem_filter.mp hp).1)
    (fun r hr h2 nr => by have b := budget r hr h2; rwa [if_neg nr, zero_add] at b)
    (fun p hp => by
      obtain ⟨hb,hne⟩ := Finset.mem_filter.mp hp
      obtain ⟨hr,h2,_⟩ := (hf p).2.2.1 hne
      have nr : f p ∉ R := fun hR => term (Finset.mem_filter.mp hb).1 _ hR (hf p).1
      exact ⟨hr,h2,nr,List.mem_toFinset.mp ((Finset.mem_union.mp (info (bigR hb) hr h2 (hf p).1).1).resolve_left nr),
        (hf p).1⟩)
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
    if kept.head? == some c then return left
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
def a84 : GoodTree := ⟨eval% page 128 Seed.v84, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a85 : GoodTree := ⟨eval% page 128 Seed.v85, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a86 : GoodTree := ⟨eval% page 128 Seed.v86, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a87 : GoodTree := ⟨eval% page 128 Seed.v87, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a88 : GoodTree := ⟨eval% page 128 Seed.v88, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a89 : GoodTree := ⟨eval% page 128 Seed.v89, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a90 : GoodTree := ⟨eval% page 128 Seed.v90, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a91 : GoodTree := ⟨eval% page 128 Seed.v91, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a92 : GoodTree := ⟨eval% page 128 Seed.v92, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a93 : GoodTree := ⟨eval% page 128 Seed.v93, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a94 : GoodTree := ⟨eval% page 128 Seed.v94, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a95 : GoodTree := ⟨eval% page 128 Seed.v95, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a96 : GoodTree := ⟨eval% page 128 Seed.v96, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a97 : GoodTree := ⟨eval% page 128 Seed.v97, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a98 : GoodTree := ⟨eval% page 128 Seed.v98, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a99 : GoodTree := ⟨eval% page 128 Seed.v99, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a100 : GoodTree := ⟨eval% page 128 Seed.v100, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a101 : GoodTree := ⟨eval% page 128 Seed.v101, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a102 : GoodTree := ⟨eval% page 128 Seed.v102, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a103 : GoodTree := ⟨eval% page 128 Seed.v103, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a104 : GoodTree := ⟨eval% page 128 Seed.v104, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a105 : GoodTree := ⟨eval% page 128 Seed.v105, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a106 : GoodTree := ⟨eval% page 128 Seed.v106, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a107 : GoodTree := ⟨eval% page 128 Seed.v107, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a108 : GoodTree := ⟨eval% page 128 Seed.v108, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a109 : GoodTree := ⟨eval% page 128 Seed.v109, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a110 : GoodTree := ⟨eval% page 128 Seed.v110, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a111 : GoodTree := ⟨eval% page 128 Seed.v111, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a112 : GoodTree := ⟨eval% page 128 Seed.v112, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a113 : GoodTree := ⟨eval% page 128 Seed.v113, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a114 : GoodTree := ⟨eval% page 128 Seed.v114, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a115 : GoodTree := ⟨eval% page 128 Seed.v115, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a116 : GoodTree := ⟨eval% page 128 Seed.v116, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a117 : GoodTree := ⟨eval% page 128 Seed.v117, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a118 : GoodTree := ⟨eval% page 128 Seed.v118, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a119 : GoodTree := ⟨eval% page 128 Seed.v119, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a120 : GoodTree := ⟨eval% page 128 Seed.v120, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a121 : GoodTree := ⟨eval% page 128 Seed.v121, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a122 : GoodTree := ⟨eval% page 128 Seed.v122, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a123 : GoodTree := ⟨eval% page 128 Seed.v123, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a124 : GoodTree := ⟨eval% page 128 Seed.v124, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a125 : GoodTree := ⟨eval% page 128 Seed.v125, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a126 : GoodTree := ⟨eval% page 128 Seed.v126, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a127 : GoodTree := ⟨eval% page 128 Seed.v127, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a128 : GoodTree := ⟨eval% page 128 Seed.v128, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a129 : GoodTree := ⟨eval% page 128 Seed.v129, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a130 : GoodTree := ⟨eval% page 128 Seed.v130, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a131 : GoodTree := ⟨eval% page 128 Seed.v131, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a132 : GoodTree := ⟨eval% page 128 Seed.v132, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a133 : GoodTree := ⟨eval% page 128 Seed.v133, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a134 : GoodTree := ⟨eval% page 128 Seed.v134, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a135 : GoodTree := ⟨eval% page 128 Seed.v135, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a136 : GoodTree := ⟨eval% page 128 Seed.v136, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a137 : GoodTree := ⟨eval% page 128 Seed.v137, by decide +kernel⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9999999 in
def a138 : GoodTree := ⟨eval% page 9 Seed.v138, by decide +kernel⟩
def ix : Index := (.fork 3673537509 ((.fork 109051903 ((.fork 9313419 ((.fork 864727 ((.fork 141859 ((.fork 26471 ((.fork 6343 (.leaf a0) (.leaf a1))) ((.fork 70211 (.leaf a2) (.leaf a3))))) ((.fork 396061 ((.fork 236591 (.leaf a4) (.leaf a5))) ((.fork 608539 (.leaf a6) (.leaf a7))))))) ((.fork 2988451 ((.fork 1724347 ((.fork 1260823 (.leaf a8) (.leaf a9))) ((.fork 2350847 (.leaf a10) (.leaf a11))))) ((.fork 4821431 ((.fork 3747841 (.leaf a12) (.leaf a13))) ((.fork 5975071 (.leaf a14) ((.fork 7292953 (.leaf a15) (.leaf a16))))))))))) ((.fork 34845337 ((.fork 18775423 ((.fork 12678781 ((.fork 10654411 (.leaf a17) (.leaf a18))) ((.fork 15122419 (.leaf a19) (.leaf a20))))) ((.fork 25682407 ((.fork 21528503 (.leaf a21) (.leaf a22))) ((.fork 29207279 (.leaf a23) (.leaf a24))))))) ((.fork 58195857 ((.fork 46787663 ((.fork 39093311 (.leaf a25) (.leaf a26))) ((.fork 51534187 (.leaf a27) (.leaf a28))))) ((.fork 77096191 ((.fork 67016671 (.leaf a29) (.leaf a30))) ((.fork 84635059 (.leaf a31) ((.fork 99292243 (.leaf a32) (.leaf a33))))))))))))) ((.fork 671012761 ((.fork 270482383 ((.fork 172214921 ((.fork 135225219 ((.fork 120918683 (.leaf a34) (.leaf a35))) ((.fork 154552459 (.leaf a36) (.leaf a37))))) ((.fork 217649153 ((.fork 197199763 (.leaf a38) (.leaf a39))) ((.fork 239806591 (.leaf a40) (.leaf a41))))))) ((.fork 412053151 ((.fork 326067017 ((.fork 307907881 (.leaf a42) (.leaf a43))) ((.fork 379501567 (.leaf a44) (.leaf a45))))) ((.fork 502812803 ((.fork 462693389 (.leaf a46) (.leaf a47))) ((.fork 567157651 (.leaf a48) ((.fork 617002381 (.leaf a49) (.leaf a50))))))))))) ((.fork 1622900683 ((.fork 1005414609 ((.fork 827624251 ((.fork 764566111 (.leaf a51) (.leaf a52))) ((.fork 921347659 (.leaf a53) (.leaf a54))))) ((.fork 1234266991 ((.fork 1117959847 (.leaf a55) (.leaf a56))) ((.fork 1308612513 (.leaf a57) ((.fork 1508779589 (.leaf a58) (.leaf a59))))))))) ((.fork 2372733641 ((.fork 1934905801 ((.fork 1768330159 (.leaf a60) (.leaf a61))) ((.fork 2054911219 (.leaf a62) (.leaf a63))))) ((.fork 2750262793 ((.fork 2501128051 (.leaf a64) (.leaf a65))) ((.fork 3058731031 (.leaf a66) ((.fork 3294095221 (.leaf a67) (.leaf a68))))))))))))))) ((.fork 129709113307 ((.fork 17926357873 ((.fork 7099394177 ((.fork 4989905971 ((.fork 4310163427 ((.fork 4016793013 (.leaf a69) (.leaf a70))) ((.fork 4762861471 (.leaf a71) (.leaf a72))))) ((.fork 6137307103 ((.fork 5488535179 (.leaf a73) (.leaf a74))) ((.fork 6588021673 (.leaf a75) (.leaf a76))))))) ((.fork 10579810613 ((.fork 8847822331 ((.fork 8057891131 (.leaf a77) (.leaf a78))) ((.fork 9919309471 (.leaf a79) (.leaf a80))))) ((.fork 13172935681 ((.fork 12233900323 (.leaf a81) (.leaf a82))) ((.fork 14722638961 (.leaf a83) ((.fork 16120364429 (.leaf a84) (.leaf a85))))))))))) ((.fork 47736029111 ((.fork 26594828233 ((.fork 21498755071 ((.fork 19777758493 (.leaf a86) (.leaf a87))) ((.fork 24652828469 (.leaf a88) (.leaf a89))))) ((.fork 32673919363 ((.fork 29718739213 (.leaf a90) (.leaf a91))) ((.fork 37786157041 (.leaf a92) ((.fork 41217273733 (.leaf a93) (.leaf a94))))))))) ((.fork 74401142377 ((.fork 56042215021 ((.fork 51404997367 (.leaf a95) (.leaf a96))) ((.fork 64541823001 (.leaf a97) (.leaf a98))))) ((.fork 95400189019 ((.fork 80067309281 (.leaf a99) (.leaf a100))) ((.fork 102683773891 (.leaf a101) ((.fork 112107801103 (.leaf a102) (.leaf a103))))))))))))) ((.fork 1108098392021 ((.fork 317391425123 ((.fork 205369497103 ((.fork 159974948821 ((.fork 148792815973 (.leaf a104) (.leaf a105))) ((.fork 190800332993 (.leaf a106) (.leaf a107))))) ((.fork 257196900349 ((.fork 223310823397 (.leaf a108) (.leaf a109))) ((.fork 276251662079 (.leaf a110) (.leaf a111))))))) ((.fork 545356792573 ((.fork 411167801347 ((.fork 366480965503 (.leaf a112) (.leaf a113))) ((.fork 470297498551 (.leaf a114) (.leaf a115))))) ((.fork 763454020897 ((.fork 632884720723 (.leaf a116) (.leaf a117))) ((.fork 827150153281 (.leaf a118) ((.fork 952138222081 (.leaf a119) (.leaf a120))))))))))) ((.fork 9692210519713 ((.fork 2389433636041 ((.fork 1642891968511 ((.fork 1332244502263 (.leaf a121) (.leaf a122))) ((.fork 1906247215627 (.leaf a123) (.leaf a124))))) ((.fork 3813192302977 ((.fork 3127172788807 (.leaf a125) (.leaf a126))) ((.fork 5078186842657 (.leaf a127) ((.fork 6751167856669 (.leaf a128) (.leaf a129))))))))) ((.fork 52564666904341 ((.fork 19725253275121 ((.fork 13194096803873 (.leaf a130) (.leaf a131))) ((.fork 30389178994117 (.leaf a132) (.leaf a133))))) ((.fork 232633384816769 ((.fork 87819732315943 (.leaf a134) (.leaf a135))) ((.fork 1125752502268321 (.leaf a136) ((.fork 576382687539363907 (.leaf a137) (.leaf a138))))))))))))))))
def pool (w : ℕ) := ix.seek w

theorem valid (w : ℕ) : (pool w).valid=true := Index.valid w ix

end BudgetWalk.Literal

/-! Subsets of reserves and their residual lists in the walk. -/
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

/-- The reserves left after a split, removing one copy of each prime of `w` at a time. -/
def remains : List ℕ → ℕ → List ℕ
  | [], _ => []
  | c::cs, w => if w%c=0 then remains cs (w/c) else c::remains cs w

theorem remains_prod : ∀ (O : List ℕ) (w : ℕ), (∀ q ∈ O, Nat.Prime q) → w ∣ O.prod →
    O.prod = w * (remains O w).prod
  | [], w, _, hw => by simp [remains, Nat.dvd_one.mp hw]
  | c::cs, w, pr, hw => by
    have pc := pr c List.mem_cons_self
    have ps : ∀ q ∈ cs, Nat.Prime q := fun q h => pr q (List.mem_cons_of_mem _ h)
    rw [List.prod_cons] at hw ⊢
    by_cases hc : w%c=0
    · obtain ⟨v,rfl⟩ := Nat.dvd_of_mod_eq_zero hc
      have hv : v ∣ cs.prod := Nat.dvd_of_mul_dvd_mul_left pc.pos hw
      rw [remains, if_pos hc, Nat.mul_div_cancel_left v pc.pos, remains_prod cs v ps hv]
      ring
    · have hc' : ¬ c ∣ w := fun h => hc (Nat.mod_eq_zero_of_dvd h)
      have cop : w.Coprime c := (pc.coprime_iff_not_dvd.mpr hc').symm
      have hv : w ∣ cs.prod := cop.dvd_of_dvd_mul_left hw
      rw [remains, if_neg hc, List.prod_cons, remains_prod cs w ps hv]
      ring

theorem remains_sub : ∀ (O : List ℕ) (w : ℕ), (remains O w).Sublist O
  | [], _ => by simp [remains]
  | c::cs, w => by
    unfold remains
    split
    · exact (remains_sub cs _).cons c
    · exact (remains_sub cs w).cons_cons c

theorem rest {O F : List ℕ} {w : ℕ} (pr : ∀ q ∈ O, Nat.Prime q) (sp : (w,F) ∈ splits O) :
    (remains O w).Perm F := by
  obtain ⟨sub,eq⟩ := split_resources sp
  have opos : 0 < O.prod := List.prod_pos (fun q h => (pr q h).pos)
  have wpos : 0 < w := Nat.pos_of_ne_zero (fun h => by rw [h, zero_mul] at eq; omega)
  have same := remains_prod O w pr ⟨F.prod, eq⟩
  have pe : (remains O w).prod = F.prod := Nat.eq_of_mul_eq_mul_left wpos (same.symm.trans eq)
  have h1 := Nat.primeFactorsList_unique pe (fun q h => pr q ((remains_sub O w).subset h))
  have h2 := Nat.primeFactorsList_unique rfl (fun q h => pr q (sub.subset h))
  exact h1.trans h2.symm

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
    (sub : O.Subperm U) (positive : ∀ q ∈ O,0<q) (sp : (w,F) ∈ splits O)
    (ip : 1 ≤ i) (eq : p+1=2^i*w) (pr : p.Prime) (lo : low≤p) (hi : p<H) (nf : p∉fixed)
    (limit : H ≤ levels.cap (fold tag start O)) (bitOn : (fold tag start O).testBit b=true) :
    ∃ x ∈ tree.items, x.p=p ∧ x.w=w ∧ x.i=i ∧ x.j=jump p ∧ x.mask.testBit b=true := by
  obtain ⟨S,hs,prod,len⟩ := Ambient.picked sp
  obtain ⟨V,perm,subV⟩ := hs.subperm.trans sub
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
  cover : ∀ {O F : List ℕ} {w p i b H : ℕ}, O.Subperm t.reserves → (∀q ∈ O,0<q) →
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
  · intro O F w p i b H sub pos sp ip eq pr lo hi nf lim bit
    exact mask_cover valid hm first all sub pos sp ip eq pr lo hi nf lim bit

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
  let base := tags.toList.mergeSort (fun a b => a.1≤b.1)
  let qs := (base.flatMap (fun x => List.replicate (states.foldl (fun k a => max k (a.key.O.count x.1)) 1) x)).toArray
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

/-! An odd prime of multiplicity at most one in the reserves can fund the successors of at most one remaining support prime. -/
namespace BudgetWalk
theorem oneUse {R : Finset ℕ} {O : List ℕ} {N A B : ℕ} (s : Feasible R O N A B)
    {p q r : ℕ} (hp : p ∈ R) (hq : q ∈ R) (pr : r.Prime) (odd : r≠2) (one : O.count r ≤ 1)
    (dp : r ∣ p+1) (dq : r ∣ q+1) : p=q := by
  classical
  have budget := listBudget s pr odd
  have dp' : 1 ≤ (p+1).factorization r := pr.factorization_pos_of_dvd (Nat.succ_ne_zero _) dp
  have dq' : 1 ≤ (q+1).factorization r := pr.factorization_pos_of_dvd (Nat.succ_ne_zero _) dq
  by_contra ne
  have sub : ({p,q}:Finset ℕ) ⊆ R := Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
  have le := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun z : ℕ => (z+1).factorization r) sub
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair ne] at le
  by_cases h : r ∈ R
  · rw [if_pos h, List.count_eq_zero_of_not_mem (fun m => s.free _ m h)] at budget
    omega
  · rw [if_neg h] at budget
    omega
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
  decide (d.x≠d.y ∧ d.reserve∈O ∧ O.count d.reserve ≤ 1 ∧ d.reserve≠2 ∧ d.reserve∣d.x+1 ∧ d.reserve∣d.y+1) &&
  entry b c H d.x d.saving && entry b c H d.y d.saving

theorem missing {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ} {b : Board} {c : Claim} {d : Pair}
    (s : Feasible R O N A B) (h : good b c H O d=true) :
    ∃ a∈active c.b c.cutoff H b.book,a.p∉R ∧ a.p∈ends d ∧ d.saving≤chargeFee a := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ne,rm,one,odd,rx,ry⟩,ex⟩,ey⟩ := h
  by_cases x : d.x∈R
  · obtain ⟨a,mem,ea,amt⟩ := member ey
    exact ⟨a,mem,ea ▸ (fun hy => ne (oneUse s x hy (s.reserves _ rm) odd one rx ry)),by simp [ends,ea],amt⟩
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
    c.picks.all (pickedOK board c L t O next) && O.all (fun q => decide (O.count q ≤ board.reserves.count q))))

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
  obtain ⟨⟨⟨⟨⟨bounds,bit⟩,short⟩,nums⟩,tested⟩,mult⟩ := run.resolve_left (not_le_of_gt ((lb p hp).trans_lt hi))
  obtain ⟨idx,lo,limit,lv,vu⟩ := bounds
  rw [range_eq ok idx (by decide : 0<3) (by decide : 1<3)] at nums
  have u4 : 4≤U := Nat.le_add_right 4 _
  have uH : U≤H := by dsimp only [H]; omega
  have high : 5≤H := by dsimp only [H]; omega
  have sub : O.Subperm board.reserves := List.subperm_ext_iff.mpr mult
  have lookup {q w i : ℕ} {F : List ℕ} (hq : q ∈ R) (hh : q<H)
      (sp : (w,F) ∈ splits O) (ip : 1 ≤ i) (eq : q+1=2^i*w) :=
    ok.cover sub (fun q h => (s.reserves q h).pos) sp ip eq (s.primes q hq).1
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
  have perm : (p::(remains O w).reverse).Perm (p::F.reverse) :=
    List.Perm.cons p ((List.reverse_perm _).trans ((rest s.reserves sp).trans (List.reverse_perm F).symm))
  exact (children _ _ _ yes.2).perm perm _ after

end BudgetWalk.Market.Rebate


/-! Check small groups independently and compose their actual closures. -/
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
          if let some r := O.find? (fun q => g%q==0 && decide (O.count q ≤ 1)) then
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
      if acc.count+child.count ≤ cap && (decide child.row.key.O.Nodup == decide row.key.O.Nodup) then
        ⟨acc.row,child.all++acc.all,acc.count+child.count,.node child.row child.nodes acc.nodes,appendParts child.below acc.below⟩
      else {acc with below := emit pool child acc.below}) ⟨row,[row],1,.nil,.nil⟩

def certificate (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) (cap N t : Nat) (O : List Nat) : Parts :=
  emit pool (arrange pool cap 48 (explore pool cut 48 N t O)) .nil

end BudgetWalk.Market.Rebate
namespace BudgetWalk.Literal
open Ambient Market
def cache (cs : List Key) (N t : ℕ) (O : List ℕ) : Bool :=
  cs.any (fun c => c.N == N && c.t == t && c.O == O)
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
  obtain ⟨k,mem,eq⟩ := List.any_eq_true.mp yes
  simp only [Bool.and_eq_true,beq_iff_eq] at eq
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
  exact c _ mem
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


def ck0 : Key := ⟨12722,70,[12721, 8191, 3, 127, 487, 1663, 12241]⟩
def cl0 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part0 : Market.Rebate.Parts := eval% proposeParts ck0 cl0
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed0 : Market.Rebate.Checked pool (cache cl0) part0 := verifyParts _ _
theorem done0 : Dead ck0.N ck0.t ck0.O := stitch ck0 cl0 part0 nilClosed passed0
def ck1 : Key := ⟨15584,84,[15583, 8191, 127, 1663, 3181, 6143, 12241]⟩
def cl1 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part1 : Market.Rebate.Parts := eval% proposeParts ck1 cl1
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed1 : Market.Rebate.Checked pool (cache cl1) part1 := verifyParts _ _
theorem done1 : Dead ck1.N ck1.t ck1.O := stitch ck1 cl1 part1 nilClosed passed1
def ck2 : Key := ⟨6362,66,[6361, 6121, 127, 487, 1663, 6143]⟩
def cl2 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part2 : Market.Rebate.Parts := eval% proposeParts ck2 cl2
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed2 : Market.Rebate.Checked pool (cache cl2) part2 := verifyParts _ _
theorem done2 : Dead ck2.N ck2.t ck2.O := stitch ck2 cl2 part2 nilClosed passed2
def ck3 : Key := ⟨6144,65,[6143, 3181, 1663, 487, 127, 6121]⟩
def cl3 : List Key := [ck1,ck2]
set_option maxRecDepth 131072 in
noncomputable def part3 : Market.Rebate.Parts := eval% proposeParts ck3 cl3
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed3 : Market.Rebate.Checked pool (cache cl3) part3 := verifyParts _ _
theorem done3 : Dead ck3.N ck3.t ck3.O := stitch ck3 cl3 part3 (pushClosed done1 (pushClosed done2 nilClosed)) passed3
def ck4 : Key := ⟨5844,55,[5843, 3061, 127, 1663, 3181]⟩
def cl4 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part4 : Market.Rebate.Parts := eval% proposeParts ck4 cl4
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed4 : Market.Rebate.Checked pool (cache cl4) part4 := verifyParts _ _
theorem done4 : Dead ck4.N ck4.t ck4.O := stitch ck4 cl4 part4 nilClosed passed4
def ck5 : Key := ⟨3182,53,[3181, 1663, 487, 127, 3, 3061]⟩
def cl5 : List Key := [ck0,ck3,ck4]
set_option maxRecDepth 131072 in
noncomputable def part5 : Market.Rebate.Parts := eval% proposeParts ck5 cl5
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed5 : Market.Rebate.Checked pool (cache cl5) part5 := verifyParts _ _
theorem done5 : Dead ck5.N ck5.t ck5.O := stitch ck5 cl5 part5 (pushClosed done0 (pushClosed done3 (pushClosed done4 nilClosed))) passed5
def ck6 : Key := ⟨2064,55,[2063, 1531, 37, 127, 487, 1663]⟩
def cl6 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part6 : Market.Rebate.Parts := eval% proposeParts ck6 cl6
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed6 : Market.Rebate.Checked pool (cache cl6) part6 := verifyParts _ _
theorem done6 : Dead ck6.N ck6.t ck6.O := stitch ck6 cl6 part6 nilClosed passed6
def ck7 : Key := ⟨15584,70,[15583, 8191, 6091, 13, 3181, 12241]⟩
def cl7 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part7 : Market.Rebate.Parts := eval% proposeParts ck7 cl7
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed7 : Market.Rebate.Checked pool (cache cl7) part7 := verifyParts _ _
theorem done7 : Dead ck7.N ck7.t ck7.O := stitch ck7 cl7 part7 nilClosed passed7
def ck8 : Key := ⟨6362,52,[6361, 6091, 13, 487, 6121]⟩
def cl8 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part8 : Market.Rebate.Parts := eval% proposeParts ck8 cl8
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed8 : Market.Rebate.Checked pool (cache cl8) part8 := verifyParts _ _
theorem done8 : Dead ck8.N ck8.t ck8.O := stitch ck8 cl8 part8 nilClosed passed8
def ck9 : Key := ⟨6092,50,[6091, 3061, 13, 487, 3181]⟩
def cl9 : List Key := [ck7,ck8]
set_option maxRecDepth 131072 in
noncomputable def part9 : Market.Rebate.Parts := eval% proposeParts ck9 cl9
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed9 : Market.Rebate.Checked pool (cache cl9) part9 := verifyParts _ _
theorem done9 : Dead ck9.N ck9.t ck9.O := stitch ck9 cl9 part9 (pushClosed done7 (pushClosed done8 nilClosed)) passed9
def ck10 : Key := ⟨1664,53,[1663, 1523, 37, 43, 487, 1531]⟩
def cl10 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part10 : Market.Rebate.Parts := eval% proposeParts ck10 cl10
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed10 : Market.Rebate.Checked pool (cache cl10) part10 := verifyParts _ _
theorem done10 : Dead ck10.N ck10.t ck10.O := stitch ck10 cl10 part10 nilClosed passed10
def ck11 : Key := ⟨6144,58,[6143, 1117, 37, 127, 487, 6121]⟩
def cl11 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part11 : Market.Rebate.Parts := eval% proposeParts ck11 cl11
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed11 : Market.Rebate.Checked pool (cache cl11) part11 := verifyParts _ _
theorem done11 : Dead ck11.N ck11.t ck11.O := stitch ck11 cl11 part11 nilClosed passed11
def ck12 : Key := ⟨1118,43,[1117, 383, 3, 37, 127, 487]⟩
def cl12 : List Key := [ck11]
set_option maxRecDepth 131072 in
noncomputable def part12 : Market.Rebate.Parts := eval% proposeParts ck12 cl12
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed12 : Market.Rebate.Checked pool (cache cl12) part12 := verifyParts _ _
theorem done12 : Dead ck12.N ck12.t ck12.O := stitch ck12 cl12 part12 (pushClosed done11 nilClosed) passed12
def ck13 : Key := ⟨1664,54,[1663, 1031, 37, 127, 487, 1531]⟩
def cl13 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part13 : Market.Rebate.Parts := eval% proposeParts ck13 cl13
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed13 : Market.Rebate.Checked pool (cache cl13) part13 := verifyParts _ _
theorem done13 : Dead ck13.N ck13.t ck13.O := stitch ck13 cl13 part13 nilClosed passed13
def ck14 : Key := ⟨1032,45,[1031, 383, 13, 37, 127, 487]⟩
def cl14 : List Key := [ck13]
set_option maxRecDepth 131072 in
noncomputable def part14 : Market.Rebate.Parts := eval% proposeParts ck14 cl14
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed14 : Market.Rebate.Checked pool (cache cl14) part14 := verifyParts _ _
theorem done14 : Dead ck14.N ck14.t ck14.O := stitch ck14 cl14 part14 (pushClosed done13 nilClosed) passed14
def ck15 : Key := ⟨5504,55,[5503, 487, 127, 13, 887, 3061]⟩
def cl15 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part15 : Market.Rebate.Parts := eval% proposeParts ck15 cl15
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed15 : Market.Rebate.Checked pool (cache cl15) part15 := verifyParts _ _
theorem done15 : Dead ck15.N ck15.t ck15.O := stitch ck15 cl15 part15 nilClosed passed15
def ck16 : Key := ⟨3302,49,[3301, 487, 43, 887, 3061]⟩
def cl16 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part16 : Market.Rebate.Parts := eval% proposeParts ck16 cl16
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed16 : Market.Rebate.Checked pool (cache cl16) part16 := verifyParts _ _
theorem done16 : Dead ck16.N ck16.t ck16.O := stitch ck16 cl16 part16 nilClosed passed16
def ck17 : Key := ⟨3062,48,[3061, 887, 13, 43, 127, 487]⟩
def cl17 : List Key := [ck15,ck16]
set_option maxRecDepth 131072 in
noncomputable def part17 : Market.Rebate.Parts := eval% proposeParts ck17 cl17
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed17 : Market.Rebate.Checked pool (cache cl17) part17 := verifyParts _ _
theorem done17 : Dead ck17.N ck17.t ck17.O := stitch ck17 cl17 part17 (pushClosed done15 (pushClosed done16 nilClosed)) passed17
def ck18 : Key := ⟨48992,77,[48991, 8191, 127, 43, 887, 1663, 15583]⟩
def cl18 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part18 : Market.Rebate.Parts := eval% proposeParts ck18 cl18
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed18 : Market.Rebate.Checked pool (cache cl18) part18 := verifyParts _ _
theorem done18 : Dead ck18.N ck18.t ck18.O := stitch ck18 cl18 part18 nilClosed passed18
def ck19 : Key := ⟨15584,72,[15583, 1663, 887, 43, 127, 1531, 8191]⟩
def cl19 : List Key := [ck18]
set_option maxRecDepth 131072 in
noncomputable def part19 : Market.Rebate.Parts := eval% proposeParts ck19 cl19
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed19 : Market.Rebate.Checked pool (cache cl19) part19 := verifyParts _ _
theorem done19 : Dead ck19.N ck19.t ck19.O := stitch ck19 cl19 part19 (pushClosed done18 nilClosed) passed19
def ck20 : Key := ⟨888,45,[887, 383, 13, 43, 127, 487]⟩
def cl20 : List Key := [ck17,ck19]
set_option maxRecDepth 131072 in
noncomputable def part20 : Market.Rebate.Parts := eval% proposeParts ck20 cl20
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed20 : Market.Rebate.Checked pool (cache cl20) part20 := verifyParts _ _
theorem done20 : Dead ck20.N ck20.t ck20.O := stitch ck20 cl20 part20 (pushClosed done17 (pushClosed done19 nilClosed)) passed20
def ck21 : Key := ⟨1532,45,[1531, 487, 43, 37, 13, 761]⟩
def cl21 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part21 : Market.Rebate.Parts := eval% proposeParts ck21 cl21
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed21 : Market.Rebate.Checked pool (cache cl21) part21 := verifyParts _ _
theorem done21 : Dead ck21.N ck21.t ck21.O := stitch ck21 cl21 part21 nilClosed passed21
def ck22 : Key := ⟨762,43,[761, 383, 13, 37, 43, 487]⟩
def cl22 : List Key := [ck21]
set_option maxRecDepth 131072 in
noncomputable def part22 : Market.Rebate.Parts := eval% proposeParts ck22 cl22
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed22 : Market.Rebate.Checked pool (cache cl22) part22 := verifyParts _ _
theorem done22 : Dead ck22.N ck22.t ck22.O := stitch ck22 cl22 part22 (pushClosed done21 nilClosed) passed22
def ck23 : Key := ⟨488,42,[487, 127, 43, 37, 13, 3, 383]⟩
def cl23 : List Key := [ck5,ck6,ck9,ck10,ck12,ck14,ck20,ck22]
set_option maxRecDepth 131072 in
noncomputable def part23 : Market.Rebate.Parts := eval% proposeParts ck23 cl23
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed23 : Market.Rebate.Checked pool (cache cl23) part23 := verifyParts _ _
theorem done23 : Dead ck23.N ck23.t ck23.O := stitch ck23 cl23 part23 (pushClosed done5 (pushClosed done6 (pushClosed done9 (pushClosed done10 (pushClosed done12 (pushClosed done14 (pushClosed done20 (pushClosed done22 nilClosed)))))))) passed23
def ck24 : Key := ⟨5504,57,[5503, 3061, 443, 1951, 3301]⟩
def cl24 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part24 : Market.Rebate.Parts := eval% proposeParts ck24 cl24
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed24 : Market.Rebate.Checked pool (cache cl24) part24 := verifyParts _ _
theorem done24 : Dead ck24.N ck24.t ck24.O := stitch ck24 cl24 part24 nilClosed passed24
def ck25 : Key := ⟨249728,94,[249727, 8191, 1663, 443, 127, 43, 6121, 131071]⟩
def cl25 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part25 : Market.Rebate.Parts := eval% proposeParts ck25 cl25
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed25 : Market.Rebate.Checked pool (cache cl25) part25 := verifyParts _ _
theorem done25 : Dead ck25.N ck25.t ck25.O := stitch ck25 cl25 part25 nilClosed passed25
def ck26 : Key := ⟨8192,70,[8191, 1663, 443, 127, 43, 1951, 6121]⟩
def cl26 : List Key := [ck25]
set_option maxRecDepth 131072 in
noncomputable def part26 : Market.Rebate.Parts := eval% proposeParts ck26 cl26
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed26 : Market.Rebate.Checked pool (cache cl26) part26 := verifyParts _ _
theorem done26 : Dead ck26.N ck26.t ck26.O := stitch ck26 cl26 part26 (pushClosed done25 nilClosed) passed26
def ck27 : Key := ⟨488,44,[487, 383, 13, 43, 127, 443]⟩
def cl27 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part27 : Market.Rebate.Parts := eval% proposeParts ck27 cl27
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed27 : Market.Rebate.Checked pool (cache cl27) part27 := verifyParts _ _
theorem done27 : Dead ck27.N ck27.t ck27.O := stitch ck27 cl27 part27 nilClosed passed27
def ck28 : Key := ⟨444,41,[443, 127, 61, 43, 13, 383]⟩
def cl28 : List Key := [ck24,ck26,ck27]
set_option maxRecDepth 131072 in
noncomputable def part28 : Market.Rebate.Parts := eval% proposeParts ck28 cl28
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed28 : Market.Rebate.Checked pool (cache cl28) part28 := verifyParts _ _
theorem done28 : Dead ck28.N ck28.t ck28.O := stitch ck28 cl28 part28 (pushClosed done24 (pushClosed done26 (pushClosed done27 nilClosed))) passed28
def ck29 : Key := ⟨15494,61,[15493, 8191, 43, 37, 311, 12241]⟩
def cl29 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part29 : Market.Rebate.Parts := eval% proposeParts ck29 cl29
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed29 : Market.Rebate.Checked pool (cache cl29) part29 := verifyParts _ _
theorem done29 : Dead ck29.N ck29.t ck29.O := stitch ck29 cl29 part29 nilClosed passed29
def ck30 : Key := ⟨9398,60,[9397, 6121, 311, 43, 61, 8191]⟩
def cl30 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part30 : Market.Rebate.Parts := eval% proposeParts ck30 cl30
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed30 : Market.Rebate.Checked pool (cache cl30) part30 := verifyParts _ _
theorem done30 : Dead ck30.N ck30.t ck30.O := stitch ck30 cl30 part30 nilClosed passed30
def ck31 : Key := ⟨8192,59,[8191, 127, 61, 43, 37, 311, 6121]⟩
def cl31 : List Key := [ck29,ck30]
set_option maxRecDepth 131072 in
noncomputable def part31 : Market.Rebate.Parts := eval% proposeParts ck31 cl31
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed31 : Market.Rebate.Checked pool (cache cl31) part31 := verifyParts _ _
theorem done31 : Dead ck31.N ck31.t ck31.O := stitch ck31 cl31 part31 (pushClosed done29 (pushClosed done30 nilClosed)) passed31
def ck32 : Key := ⟨6144,58,[6143, 1663, 37, 127, 487, 4111]⟩
def cl32 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part32 : Market.Rebate.Parts := eval% proposeParts ck32 cl32
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed32 : Market.Rebate.Checked pool (cache cl32) part32 := verifyParts _ _
theorem done32 : Dead ck32.N ck32.t ck32.O := stitch ck32 cl32 part32 nilClosed passed32
def ck33 : Key := ⟨5844,49,[5843, 1663, 37, 127, 4111]⟩
def cl33 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part33 : Market.Rebate.Parts := eval% proposeParts ck33 cl33
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed33 : Market.Rebate.Checked pool (cache cl33) part33 := verifyParts _ _
theorem done33 : Dead ck33.N ck33.t ck33.O := stitch ck33 cl33 part33 nilClosed passed33
def ck34 : Key := ⟨4112,42,[4111, 487, 37, 13, 1523]⟩
def cl34 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part34 : Market.Rebate.Parts := eval% proposeParts ck34 cl34
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed34 : Market.Rebate.Checked pool (cache cl34) part34 := verifyParts _ _
theorem done34 : Dead ck34.N ck34.t ck34.O := stitch ck34 cl34 part34 nilClosed passed34
def ck35 : Key := ⟨888,39,[887, 257, 13, 127, 487]⟩
def cl35 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part35 : Market.Rebate.Parts := eval% proposeParts ck35 cl35
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed35 : Market.Rebate.Checked pool (cache cl35) part35 := verifyParts _ _
theorem done35 : Dead ck35.N ck35.t ck35.O := stitch ck35 cl35 part35 nilClosed passed35
def ck36 : Key := ⟨444,35,[443, 127, 61, 13, 257]⟩
def cl36 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part36 : Market.Rebate.Parts := eval% proposeParts ck36 cl36
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed36 : Market.Rebate.Checked pool (cache cl36) part36 := verifyParts _ _
theorem done36 : Dead ck36.N ck36.t ck36.O := stitch ck36 cl36 part36 nilClosed passed36
def ck37 : Key := ⟨3302,41,[3301, 257, 37, 61, 383]⟩
def cl37 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part37 : Market.Rebate.Parts := eval% proposeParts ck37 cl37
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed37 : Market.Rebate.Checked pool (cache cl37) part37 := verifyParts _ _
theorem done37 : Dead ck37.N ck37.t ck37.O := stitch ck37 cl37 part37 nilClosed passed37
def ck38 : Key := ⟨15608,61,[15607, 257, 13, 37, 127, 383, 8191]⟩
def cl38 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part38 : Market.Rebate.Parts := eval% proposeParts ck38 cl38
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed38 : Market.Rebate.Checked pool (cache cl38) part38 := verifyParts _ _
theorem done38 : Dead ck38.N ck38.t ck38.O := stitch ck38 cl38 part38 nilClosed passed38
def ck39 : Key := ⟨15392,63,[15391, 1951, 257, 127, 383, 8191]⟩
def cl39 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part39 : Market.Rebate.Parts := eval% proposeParts ck39 cl39
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed39 : Market.Rebate.Checked pool (cache cl39) part39 := verifyParts _ _
theorem done39 : Dead ck39.N ck39.t ck39.O := stitch ck39 cl39 part39 nilClosed passed39
def ck40 : Key := ⟨1952,45,[1951, 257, 13, 37, 127, 383]⟩
def cl40 : List Key := [ck38,ck39]
set_option maxRecDepth 131072 in
noncomputable def part40 : Market.Rebate.Parts := eval% proposeParts ck40 cl40
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed40 : Market.Rebate.Checked pool (cache cl40) part40 := verifyParts _ _
theorem done40 : Dead ck40.N ck40.t ck40.O := stitch ck40 cl40 part40 (pushClosed done38 (pushClosed done39 nilClosed)) passed40
def ck41 : Key := ⟨262112,85,[262111, 37591, 1663, 257, 61, 383, 131071]⟩
def cl41 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part41 : Market.Rebate.Parts := eval% proposeParts ck41 cl41
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed41 : Market.Rebate.Checked pool (cache cl41) part41 := verifyParts _ _
theorem done41 : Dead ck41.N ck41.t ck41.O := stitch ck41 cl41 part41 nilClosed passed41
def ck42 : Key := ⟨8192,60,[8191, 383, 127, 61, 37, 257, 1663]⟩
def cl42 : List Key := [ck41]
set_option maxRecDepth 131072 in
noncomputable def part42 : Market.Rebate.Parts := eval% proposeParts ck42 cl42
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed42 : Market.Rebate.Checked pool (cache cl42) part42 := verifyParts _ _
theorem done42 : Dead ck42.N ck42.t ck42.O := stitch ck42 cl42 part42 (pushClosed done41 nilClosed) passed42
def ck43 : Key := ⟨1532,42,[1531, 257, 13, 37, 61, 127]⟩
def cl43 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part43 : Market.Rebate.Parts := eval% proposeParts ck43 cl43
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed43 : Market.Rebate.Checked pool (cache cl43) part43 := verifyParts _ _
theorem done43 : Dead ck43.N ck43.t ck43.O := stitch ck43 cl43 part43 nilClosed passed43
def ck44 : Key := ⟨384,40,[383, 127, 61, 37, 13, 257]⟩
def cl44 : List Key := [ck37,ck40,ck42,ck43]
set_option maxRecDepth 131072 in
noncomputable def part44 : Market.Rebate.Parts := eval% proposeParts ck44 cl44
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed44 : Market.Rebate.Checked pool (cache cl44) part44 := verifyParts _ _
theorem done44 : Dead ck44.N ck44.t ck44.O := stitch ck44 cl44 part44 (pushClosed done37 (pushClosed done40 (pushClosed done42 (pushClosed done43 nilClosed)))) passed44
def ck45 : Key := ⟨258,33,[257, 3, 13, 37, 61, 127]⟩
def cl45 : List Key := [ck32,ck33,ck34,ck35,ck36,ck44]
set_option maxRecDepth 131072 in
noncomputable def part45 : Market.Rebate.Parts := eval% proposeParts ck45 cl45
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed45 : Market.Rebate.Checked pool (cache cl45) part45 := verifyParts _ _
theorem done45 : Dead ck45.N ck45.t ck45.O := stitch ck45 cl45 part45 (pushClosed done32 (pushClosed done33 (pushClosed done34 (pushClosed done35 (pushClosed done36 (pushClosed done44 nilClosed)))))) passed45
def ck46 : Key := ⟨1032,41,[1031, 127, 61, 37, 13, 191]⟩
def cl46 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part46 : Market.Rebate.Parts := eval% proposeParts ck46 cl46
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed46 : Market.Rebate.Checked pool (cache cl46) part46 := verifyParts _ _
theorem done46 : Dead ck46.N ck46.t ck46.O := stitch ck46 cl46 part46 nilClosed passed46
def ck47 : Key := ⟨15608,69,[15607, 5503, 887, 127, 13, 191, 8191]⟩
def cl47 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part47 : Market.Rebate.Parts := eval% proposeParts ck47 cl47
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed47 : Market.Rebate.Checked pool (cache cl47) part47 := verifyParts _ _
theorem done47 : Dead ck47.N ck47.t ck47.O := stitch ck47 cl47 part47 nilClosed passed47
def ck48 : Key := ⟨1118,42,[1117, 191, 61, 127, 887]⟩
def cl48 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part48 : Market.Rebate.Parts := eval% proposeParts ck48 cl48
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed48 : Market.Rebate.Checked pool (cache cl48) part48 := verifyParts _ _
theorem done48 : Dead ck48.N ck48.t ck48.O := stitch ck48 cl48 part48 nilClosed passed48
def ck49 : Key := ⟨888,41,[887, 127, 61, 43, 13, 191]⟩
def cl49 : List Key := [ck47,ck48]
set_option maxRecDepth 131072 in
noncomputable def part49 : Market.Rebate.Parts := eval% proposeParts ck49 cl49
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed49 : Market.Rebate.Checked pool (cache cl49) part49 := verifyParts _ _
theorem done49 : Dead ck49.N ck49.t ck49.O := stitch ck49 cl49 part49 (pushClosed done47 (pushClosed done48 nilClosed)) passed49
def ck50 : Key := ⟨762,39,[761, 61, 43, 37, 13, 191]⟩
def cl50 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part50 : Market.Rebate.Parts := eval% proposeParts ck50 cl50
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed50 : Market.Rebate.Checked pool (cache cl50) part50 := verifyParts _ _
theorem done50 : Dead ck50.N ck50.t ck50.O := stitch ck50 cl50 part50 nilClosed passed50
def ck51 : Key := ⟨192,38,[191, 3, 13, 37, 43, 61, 127]⟩
def cl51 : List Key := [ck46,ck49,ck50]
set_option maxRecDepth 131072 in
noncomputable def part51 : Market.Rebate.Parts := eval% proposeParts ck51 cl51
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed51 : Market.Rebate.Checked pool (cache cl51) part51 := verifyParts _ _
theorem done51 : Dead ck51.N ck51.t ck51.O := stitch ck51 cl51 part51 (pushClosed done46 (pushClosed done49 (pushClosed done50 nilClosed))) passed51
def ck52 : Key := ⟨888,38,[887, 103, 61, 43, 383]⟩
def cl52 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part52 : Market.Rebate.Parts := eval% proposeParts ck52 cl52
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed52 : Market.Rebate.Checked pool (cache cl52) part52 := verifyParts _ _
theorem done52 : Dead ck52.N ck52.t ck52.O := stitch ck52 cl52 part52 nilClosed passed52
def ck53 : Key := ⟨20984,70,[20983, 8191, 37, 823, 6143, 12241]⟩
def cl53 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part53 : Market.Rebate.Parts := eval% proposeParts ck53 cl53
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed53 : Market.Rebate.Checked pool (cache cl53) part53 := verifyParts _ _
theorem done53 : Dead ck53.N ck53.t ck53.O := stitch ck53 cl53 part53 nilClosed passed53
def ck54 : Key := ⟨6144,53,[6143, 823, 61, 43, 37, 6121]⟩
def cl54 : List Key := [ck53]
set_option maxRecDepth 131072 in
noncomputable def part54 : Market.Rebate.Parts := eval% proposeParts ck54 cl54
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed54 : Market.Rebate.Checked pool (cache cl54) part54 := verifyParts _ _
theorem done54 : Dead ck54.N ck54.t ck54.O := stitch ck54 cl54 part54 (pushClosed done53 nilClosed) passed54
def ck55 : Key := ⟨24482,64,[24481, 8191, 5503, 3, 37, 61, 823]⟩
def cl55 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part55 : Market.Rebate.Parts := eval% proposeParts ck55 cl55
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed55 : Market.Rebate.Checked pool (cache cl55) part55 := verifyParts _ _
theorem done55 : Dead ck55.N ck55.t ck55.O := stitch ck55 cl55 part55 nilClosed passed55
def ck56 : Key := ⟨14208,70,[14207, 8191, 5503, 61, 823, 12241]⟩
def cl56 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part56 : Market.Rebate.Parts := eval% proposeParts ck56 cl56
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed56 : Market.Rebate.Checked pool (cache cl56) part56 := verifyParts _ _
theorem done56 : Dead ck56.N ck56.t ck56.O := stitch ck56 cl56 part56 nilClosed passed56
def ck57 : Key := ⟨7104,55,[7103, 5503, 61, 823, 6121]⟩
def cl57 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part57 : Market.Rebate.Parts := eval% proposeParts ck57 cl57
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed57 : Market.Rebate.Checked pool (cache cl57) part57 := verifyParts _ _
theorem done57 : Dead ck57.N ck57.t ck57.O := stitch ck57 cl57 part57 nilClosed passed57
def ck58 : Key := ⟨6144,60,[6143, 5503, 37, 61, 823, 6121]⟩
def cl58 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part58 : Market.Rebate.Parts := eval% proposeParts ck58 cl58
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed58 : Market.Rebate.Checked pool (cache cl58) part58 := verifyParts _ _
theorem done58 : Dead ck58.N ck58.t ck58.O := stitch ck58 cl58 part58 nilClosed passed58
def ck59 : Key := ⟨5504,48,[5503, 3, 37, 61, 823, 3061]⟩
def cl59 : List Key := [ck55,ck56,ck57,ck58]
set_option maxRecDepth 131072 in
noncomputable def part59 : Market.Rebate.Parts := eval% proposeParts ck59 cl59
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed59 : Market.Rebate.Checked pool (cache cl59) part59 := verifyParts _ _
theorem done59 : Dead ck59.N ck59.t ck59.O := stitch ck59 cl59 part59 (pushClosed done55 (pushClosed done56 (pushClosed done57 (pushClosed done58 nilClosed)))) passed59
def ck60 : Key := ⟨4938,42,[4937, 37, 43, 61, 3061]⟩
def cl60 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part60 : Market.Rebate.Parts := eval% proposeParts ck60 cl60
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed60 : Market.Rebate.Checked pool (cache cl60) part60 := verifyParts _ _
theorem done60 : Dead ck60.N ck60.t ck60.O := stitch ck60 cl60 part60 nilClosed passed60
def ck61 : Key := ⟨4514,42,[4513, 3, 43, 823, 3061]⟩
def cl61 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part61 : Market.Rebate.Parts := eval% proposeParts ck61 cl61
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed61 : Market.Rebate.Checked pool (cache cl61) part61 := verifyParts _ _
theorem done61 : Dead ck61.N ck61.t ck61.O := stitch ck61 cl61 part61 nilClosed passed61
def ck62 : Key := ⟨4128,46,[4127, 37, 61, 823, 3061]⟩
def cl62 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part62 : Market.Rebate.Parts := eval% proposeParts ck62 cl62
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed62 : Market.Rebate.Checked pool (cache cl62) part62 := verifyParts _ _
theorem done62 : Dead ck62.N ck62.t ck62.O := stitch ck62 cl62 part62 nilClosed passed62
def ck63 : Key := ⟨6122,43,[6121, 823, 61, 3, 3181]⟩
def cl63 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part63 : Market.Rebate.Parts := eval% proposeParts ck63 cl63
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed63 : Market.Rebate.Checked pool (cache cl63) part63 := verifyParts _ _
theorem done63 : Dead ck63.N ck63.t ck63.O := stitch ck63 cl63 part63 nilClosed passed63
def ck64 : Key := ⟨3182,42,[3181, 3, 61, 823, 3061]⟩
def cl64 : List Key := [ck63]
set_option maxRecDepth 131072 in
noncomputable def part64 : Market.Rebate.Parts := eval% proposeParts ck64 cl64
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed64 : Market.Rebate.Checked pool (cache cl64) part64 := verifyParts _ _
theorem done64 : Dead ck64.N ck64.t ck64.O := stitch ck64 cl64 part64 (pushClosed done63 nilClosed) passed64
def ck65 : Key := ⟨3062,41,[3061, 823, 61, 43, 37, 3]⟩
def cl65 : List Key := [ck54,ck59,ck60,ck61,ck62,ck64]
set_option maxRecDepth 131072 in
noncomputable def part65 : Market.Rebate.Parts := eval% proposeParts ck65 cl65
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed65 : Market.Rebate.Checked pool (cache cl65) part65 := verifyParts _ _
theorem done65 : Dead ck65.N ck65.t ck65.O := stitch ck65 cl65 part65 (pushClosed done54 (pushClosed done59 (pushClosed done60 (pushClosed done61 (pushClosed done62 (pushClosed done64 nilClosed)))))) passed65
def ck66 : Key := ⟨5504,52,[5503, 1531, 3, 37, 823, 1951]⟩
def cl66 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part66 : Market.Rebate.Parts := eval% proposeParts ck66 cl66
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed66 : Market.Rebate.Checked pool (cache cl66) part66 := verifyParts _ _
theorem done66 : Dead ck66.N ck66.t ck66.O := stitch ck66 cl66 part66 nilClosed passed66
def ck67 : Key := ⟨3182,46,[3181, 1531, 3, 823, 1951]⟩
def cl67 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part67 : Market.Rebate.Parts := eval% proposeParts ck67 cl67
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed67 : Market.Rebate.Checked pool (cache cl67) part67 := verifyParts _ _
theorem done67 : Dead ck67.N ck67.t ck67.O := stitch ck67 cl67 part67 nilClosed passed67
def ck68 : Key := ⟨1032,41,[1031, 383, 37, 61, 823]⟩
def cl68 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part68 : Market.Rebate.Parts := eval% proposeParts ck68 cl68
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed68 : Market.Rebate.Checked pool (cache cl68) part68 := verifyParts _ _
theorem done68 : Dead ck68.N ck68.t ck68.O := stitch ck68 cl68 part68 nilClosed passed68
def ck69 : Key := ⟨888,41,[887, 383, 43, 61, 823]⟩
def cl69 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part69 : Market.Rebate.Parts := eval% proposeParts ck69 cl69
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed69 : Market.Rebate.Checked pool (cache cl69) part69 := verifyParts _ _
theorem done69 : Dead ck69.N ck69.t ck69.O := stitch ck69 cl69 part69 nilClosed passed69
def ck70 : Key := ⟨824,38,[823, 61, 43, 37, 3, 383]⟩
def cl70 : List Key := [ck65,ck66,ck67,ck68,ck69]
set_option maxRecDepth 131072 in
noncomputable def part70 : Market.Rebate.Parts := eval% proposeParts ck70 cl70
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed70 : Market.Rebate.Checked pool (cache cl70) part70 := verifyParts _ _
theorem done70 : Dead ck70.N ck70.t ck70.O := stitch ck70 cl70 part70 (pushClosed done65 (pushClosed done66 (pushClosed done67 (pushClosed done68 (pushClosed done69 nilClosed))))) passed70
def ck71 : Key := ⟨1532,38,[1531, 37, 43, 61, 617]⟩
def cl71 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part71 : Market.Rebate.Parts := eval% proposeParts ck71 cl71
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed71 : Market.Rebate.Checked pool (cache cl71) part71 := verifyParts _ _
theorem done71 : Dead ck71.N ck71.t ck71.O := stitch ck71 cl71 part71 nilClosed passed71
def ck72 : Key := ⟨5844,41,[5843, 103, 383, 3181]⟩
def cl72 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part72 : Market.Rebate.Parts := eval% proposeParts ck72 cl72
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed72 : Market.Rebate.Checked pool (cache cl72) part72 := verifyParts _ _
theorem done72 : Dead ck72.N ck72.t ck72.O := stitch ck72 cl72 part72 nilClosed passed72
def ck73 : Key := ⟨3182,39,[3181, 383, 3, 103, 487]⟩
def cl73 : List Key := [ck72]
set_option maxRecDepth 131072 in
noncomputable def part73 : Market.Rebate.Parts := eval% proposeParts ck73 cl73
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed73 : Market.Rebate.Checked pool (cache cl73) part73 := verifyParts _ _
theorem done73 : Dead ck73.N ck73.t ck73.O := stitch ck73 cl73 part73 (pushClosed done72 nilClosed) passed73
def ck74 : Key := ⟨488,38,[487, 103, 43, 37, 3, 383]⟩
def cl74 : List Key := [ck73]
set_option maxRecDepth 131072 in
noncomputable def part74 : Market.Rebate.Parts := eval% proposeParts ck74 cl74
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed74 : Market.Rebate.Checked pool (cache cl74) part74 := verifyParts _ _
theorem done74 : Dead ck74.N ck74.t ck74.O := stitch ck74 cl74 part74 (pushClosed done73 nilClosed) passed74
def ck75 : Key := ⟨384,35,[383, 3, 37, 43, 61, 103]⟩
def cl75 : List Key := [ck52,ck70,ck71,ck74]
set_option maxRecDepth 131072 in
noncomputable def part75 : Market.Rebate.Parts := eval% proposeParts ck75 cl75
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed75 : Market.Rebate.Checked pool (cache cl75) part75 := verifyParts _ _
theorem done75 : Dead ck75.N ck75.t ck75.O := stitch ck75 cl75 part75 (pushClosed done52 (pushClosed done70 (pushClosed done71 (pushClosed done74 nilClosed)))) passed75
def ck76 : Key := ⟨4938,33,[4937, 257, 37, 61]⟩
def cl76 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part76 : Market.Rebate.Parts := eval% proposeParts ck76 cl76
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed76 : Market.Rebate.Checked pool (cache cl76) part76 := verifyParts _ _
theorem done76 : Dead ck76.N ck76.t ck76.O := stitch ck76 cl76 part76 nilClosed passed76
def ck77 : Key := ⟨3084,34,[3083, 37, 61, 823]⟩
def cl77 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part77 : Market.Rebate.Parts := eval% proposeParts ck77 cl77
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed77 : Market.Rebate.Checked pool (cache cl77) part77 := verifyParts _ _
theorem done77 : Dead ck77.N ck77.t ck77.O := stitch ck77 cl77 part77 nilClosed passed77
def ck78 : Key := ⟨824,32,[823, 61, 37, 3, 257]⟩
def cl78 : List Key := [ck76,ck77]
set_option maxRecDepth 131072 in
noncomputable def part78 : Market.Rebate.Parts := eval% proposeParts ck78 cl78
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed78 : Market.Rebate.Checked pool (cache cl78) part78 := verifyParts _ _
theorem done78 : Dead ck78.N ck78.t ck78.O := stitch ck78 cl78 part78 (pushClosed done76 (pushClosed done77 nilClosed)) passed78
def ck79 : Key := ⟨499712,89,[499711, 131071, 43, 37, 3, 191, 13183, 262111]⟩
def cl79 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part79 : Market.Rebate.Parts := eval% proposeParts ck79 cl79
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed79 : Market.Rebate.Checked pool (cache cl79) part79 := verifyParts _ _
theorem done79 : Dead ck79.N ck79.t ck79.O := stitch ck79 cl79 part79 nilClosed passed79
def ck80 : Key := ⟨305472,82,[305471, 131071, 61, 191, 13183, 262111]⟩
def cl80 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part80 : Market.Rebate.Parts := eval% proposeParts ck80 cl80
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed80 : Market.Rebate.Checked pool (cache cl80) part80 := verifyParts _ _
theorem done80 : Dead ck80.N ck80.t ck80.O := stitch ck80 cl80 part80 nilClosed passed80
def ck81 : Key := ⟨262112,76,[262111, 13183, 191, 3, 37, 43, 61, 131071]⟩
def cl81 : List Key := [ck79,ck80]
set_option maxRecDepth 131072 in
noncomputable def part81 : Market.Rebate.Parts := eval% proposeParts ck81 cl81
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed81 : Market.Rebate.Checked pool (cache cl81) part81 := verifyParts _ _
theorem done81 : Dead ck81.N ck81.t ck81.O := stitch ck81 cl81 part81 (pushClosed done79 (pushClosed done80 nilClosed)) passed81
def ck82 : Key := ⟨13184,54,[13183, 191, 3, 37, 43, 61, 8191]⟩
def cl82 : List Key := [ck81]
set_option maxRecDepth 131072 in
noncomputable def part82 : Market.Rebate.Parts := eval% proposeParts ck82 cl82
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed82 : Market.Rebate.Checked pool (cache cl82) part82 := verifyParts _ _
theorem done82 : Dead ck82.N ck82.t ck82.O := stitch ck82 cl82 part82 (pushClosed done81 nilClosed) passed82
def ck83 : Key := ⟨6144,45,[6143, 103, 61, 43, 37, 191]⟩
def cl83 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part83 : Market.Rebate.Parts := eval% proposeParts ck83 cl83
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed83 : Market.Rebate.Checked pool (cache cl83) part83 := verifyParts _ _
theorem done83 : Dead ck83.N ck83.t ck83.O := stitch ck83 cl83 part83 nilClosed passed83
def ck84 : Key := ⟨5504,41,[5503, 103, 61, 37, 3, 191]⟩
def cl84 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part84 : Market.Rebate.Parts := eval% proposeParts ck84 cl84
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed84 : Market.Rebate.Checked pool (cache cl84) part84 := verifyParts _ _
theorem done84 : Dead ck84.N ck84.t ck84.O := stitch ck84 cl84 part84 nilClosed passed84
def ck85 : Key := ⟨192,34,[191, 3, 37, 43, 61, 103]⟩
def cl85 : List Key := [ck82,ck83,ck84]
set_option maxRecDepth 131072 in
noncomputable def part85 : Market.Rebate.Parts := eval% proposeParts ck85 cl85
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed85 : Market.Rebate.Checked pool (cache cl85) part85 := verifyParts _ _
theorem done85 : Dead ck85.N ck85.t ck85.O := stitch ck85 cl85 part85 (pushClosed done82 (pushClosed done83 (pushClosed done84 nilClosed))) passed85
def ck86 : Key := ⟨104,28,[103, 61, 43, 37, 3, 3]⟩
def cl86 : List Key := [ck75,ck78,ck85]
set_option maxRecDepth 131072 in
noncomputable def part86 : Market.Rebate.Parts := eval% proposeParts ck86 cl86
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed86 : Market.Rebate.Checked pool (cache cl86) part86 := verifyParts _ _
theorem done86 : Dead ck86.N ck86.t ck86.O := stitch ck86 cl86 part86 (pushClosed done75 (pushClosed done78 (pushClosed done85 nilClosed))) passed86
def ck87 : Key := ⟨6278,39,[6277, 1663, 3, 3, 1951]⟩
def cl87 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part87 : Market.Rebate.Parts := eval% proposeParts ck87 cl87
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed87 : Market.Rebate.Checked pool (cache cl87) part87 := verifyParts _ _
theorem done87 : Dead ck87.N ck87.t ck87.O := stitch ck87 cl87 part87 nilClosed passed87
def ck88 : Key := ⟨16382,63,[16381, 6143, 1663, 3, 43, 73, 1951]⟩
def cl88 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part88 : Market.Rebate.Parts := eval% proposeParts ck88 cl88
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed88 : Market.Rebate.Checked pool (cache cl88) part88 := verifyParts _ _
theorem done88 : Dead ck88.N ck88.t ck88.O := stitch ck88 cl88 part88 nilClosed passed88
def ck89 : Key := ⟨15608,65,[15607, 6143, 1663, 3, 43, 73, 8191]⟩
def cl89 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part89 : Market.Rebate.Parts := eval% proposeParts ck89 cl89
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed89 : Market.Rebate.Checked pool (cache cl89) part89 := verifyParts _ _
theorem done89 : Dead ck89.N ck89.t ck89.O := stitch ck89 cl89 part89 nilClosed passed89
def ck90 : Key := ⟨8192,62,[8191, 1951, 73, 43, 3, 1663, 6143]⟩
def cl90 : List Key := [ck88,ck89]
set_option maxRecDepth 131072 in
noncomputable def part90 : Market.Rebate.Parts := eval% proposeParts ck90 cl90
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed90 : Market.Rebate.Checked pool (cache cl90) part90 := verifyParts _ _
theorem done90 : Dead ck90.N ck90.t ck90.O := stitch ck90 cl90 part90 (pushClosed done88 (pushClosed done89 nilClosed)) passed90
def ck91 : Key := ⟨242798,77,[242797, 16381, 5503, 3, 3, 1951, 131071]⟩
def cl91 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part91 : Market.Rebate.Parts := eval% proposeParts ck91 cl91
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed91 : Market.Rebate.Checked pool (cache cl91) part91 := verifyParts _ _
theorem done91 : Dead ck91.N ck91.t ck91.O := stitch ck91 cl91 part91 nilClosed passed91
def ck92 : Key := ⟨131072,76,[131071, 1951, 73, 3, 3, 1663, 5503, 16381]⟩
def cl92 : List Key := [ck91]
set_option maxRecDepth 131072 in
noncomputable def part92 : Market.Rebate.Parts := eval% proposeParts ck92 cl92
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed92 : Market.Rebate.Checked pool (cache cl92) part92 := verifyParts _ _
theorem done92 : Dead ck92.N ck92.t ck92.O := stitch ck92 cl92 part92 (pushClosed done91 nilClosed) passed92
def ck93 : Key := ⟨262112,83,[262111, 15607, 5503, 1663, 3, 3, 73, 131071]⟩
def cl93 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part93 : Market.Rebate.Parts := eval% proposeParts ck93 cl93
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed93 : Market.Rebate.Checked pool (cache cl93) part93 := verifyParts _ _
theorem done93 : Dead ck93.N ck93.t ck93.O := stitch ck93 cl93 part93 nilClosed passed93
def ck94 : Key := ⟨131072,78,[131071, 8191, 73, 3, 3, 1663, 5503, 15607]⟩
def cl94 : List Key := [ck93]
set_option maxRecDepth 131072 in
noncomputable def part94 : Market.Rebate.Parts := eval% proposeParts ck94 cl94
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed94 : Market.Rebate.Checked pool (cache cl94) part94 := verifyParts _ _
theorem done94 : Dead ck94.N ck94.t ck94.O := stitch ck94 cl94 part94 (pushClosed done93 nilClosed) passed94
def ck95 : Key := ⟨8192,56,[8191, 1951, 73, 3, 1663, 4127]⟩
def cl95 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part95 : Market.Rebate.Parts := eval% proposeParts ck95 cl95
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed95 : Market.Rebate.Checked pool (cache cl95) part95 := verifyParts _ _
theorem done95 : Dead ck95.N ck95.t ck95.O := stitch ck95 cl95 part95 nilClosed passed95
def ck96 : Key := ⟨4128,43,[4127, 1663, 3, 73, 1951]⟩
def cl96 : List Key := [ck95]
set_option maxRecDepth 131072 in
noncomputable def part96 : Market.Rebate.Parts := eval% proposeParts ck96 cl96
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed96 : Market.Rebate.Checked pool (cache cl96) part96 := verifyParts _ _
theorem done96 : Dead ck96.N ck96.t ck96.O := stitch ck96 cl96 part96 (pushClosed done95 nilClosed) passed96
def ck97 : Key := ⟨1952,38,[1951, 73, 43, 3, 3, 1663]⟩
def cl97 : List Key := [ck87,ck90,ck92,ck94,ck96]
set_option maxRecDepth 131072 in
noncomputable def part97 : Market.Rebate.Parts := eval% proposeParts ck97 cl97
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed97 : Market.Rebate.Checked pool (cache cl97) part97 := verifyParts _ _
theorem done97 : Dead ck97.N ck97.t ck97.O := stitch ck97 cl97 part97 (pushClosed done87 (pushClosed done90 (pushClosed done92 (pushClosed done94 (pushClosed done96 nilClosed))))) passed97
def ck98 : Key := ⟨1152,33,[1151, 13, 43, 61, 73]⟩
def cl98 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part98 : Market.Rebate.Parts := eval% proposeParts ck98 cl98
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed98 : Market.Rebate.Checked pool (cache cl98) part98 := verifyParts _ _
theorem done98 : Dead ck98.N ck98.t ck98.O := stitch ck98 cl98 part98 nilClosed passed98
def ck99 : Key := ⟨1118,27,[1117, 3, 3, 61, 73]⟩
def cl99 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part99 : Market.Rebate.Parts := eval% proposeParts ck99 cl99
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed99 : Market.Rebate.Checked pool (cache cl99) part99 := verifyParts _ _
theorem done99 : Dead ck99.N ck99.t ck99.O := stitch ck99 cl99 part99 nilClosed passed99
def ck100 : Key := ⟨1098,27,[1097, 13, 43, 73]⟩
def cl100 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part100 : Market.Rebate.Parts := eval% proposeParts ck100 cl100
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed100 : Market.Rebate.Checked pool (cache cl100) part100 := verifyParts _ _
theorem done100 : Dead ck100.N ck100.t ck100.O := stitch ck100 cl100 part100 nilClosed passed100
def ck101 : Key := ⟨1032,29,[1031, 3, 13, 61, 73]⟩
def cl101 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part101 : Market.Rebate.Parts := eval% proposeParts ck101 cl101
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed101 : Market.Rebate.Checked pool (cache cl101) part101 := verifyParts _ _
theorem done101 : Dead ck101.N ck101.t ck101.O := stitch ck101 cl101 part101 nilClosed passed101
def ck102 : Key := ⟨774,27,[773, 13, 61, 73]⟩
def cl102 : List Key := []
set_option maxRecDepth 131072 in
noncomputable def part102 : Market.Rebate.Parts := eval% proposeParts ck102 cl102
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed102 : Market.Rebate.Checked pool (cache cl102) part102 := verifyParts _ _
theorem done102 : Dead ck102.N ck102.t ck102.O := stitch ck102 cl102 part102 nilClosed passed102
def ck103 : Key := ⟨74,26,[73, 61, 43, 13, 3, 3]⟩
def cl103 : List Key := [ck97,ck98,ck99,ck100,ck101,ck102]
set_option maxRecDepth 131072 in
noncomputable def part103 : Market.Rebate.Parts := eval% proposeParts ck103 cl103
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed103 : Market.Rebate.Checked pool (cache cl103) part103 := verifyParts _ _
theorem done103 : Dead ck103.N ck103.t ck103.O := stitch ck103 cl103 part103 (pushClosed done97 (pushClosed done98 (pushClosed done99 (pushClosed done100 (pushClosed done101 (pushClosed done102 nilClosed)))))) passed103
def ck104 : Key := ⟨44,25,[3, 3, 13, 37, 43, 61]⟩
def cl104 : List Key := [ck23,ck28,ck31,ck45,ck51,ck86,ck103]
set_option maxRecDepth 131072 in
noncomputable def part104 : Market.Rebate.Parts := eval% proposeParts ck104 cl104
set_option maxRecDepth 131072 in
set_option maxHeartbeats 150000000 in
theorem passed104 : Market.Rebate.Checked pool (cache cl104) part104 := verifyParts _ _
theorem done104 : Dead ck104.N ck104.t ck104.O := stitch ck104 cl104 part104 (pushClosed done23 (pushClosed done28 (pushClosed done31 (pushClosed done45 (pushClosed done51 (pushClosed done86 (pushClosed done103 nilClosed))))))) passed104
theorem complete : Dead 44 25 [3, 3, 13, 37, 43, 61] := done104
end BudgetWalk.Literal

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2_H1_R1.H2 := by
  intro Q pr led lo hi
  apply BudgetWalk.Literal.complete Q
  have supply : ([3, 3, 13, 37, 43, 61] : List ℕ).prod = 11354967 := by decide
  refine ⟨fun r h => ⟨(pr r h).1, by have := (pr r h).2.1; omega⟩,
    ?_, ?_, ?_, fun r h => (pr r h).2.1, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro r hr hQ
    obtain ⟨_,fl,h47,h61,h137,h547⟩ := pr r hQ
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    omega
  · intro r hr hQ
    obtain ⟨_,fl,h47,h61,h137,h547⟩ := pr r hQ
    simp only [BudgetWalk.fixed,Finset.mem_insert,Finset.mem_singleton] at hr
    omega
  · simpa only [supply] using led
  · simpa only [supply] using lo
  · simpa only [supply] using hi
