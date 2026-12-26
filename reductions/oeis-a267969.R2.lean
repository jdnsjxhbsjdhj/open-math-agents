import OMAStatements.S_oeis_a267969
import Mathlib

-- Credit: @Ethant35
-- The orbit-merger certificate is due to @baenregod (R1).

/-!
# Two independent residue tests for the displayed prefix of A267969

Track the following two nonnegative costs along ordinary, unaccelerated steps.
* R counts the three congruences x = 3 modulo 4, 8 and 16, with multiplicity.
* Z detects divisibility by 32.

The two hypotheses ask for arbitrarily long intervals with respective averages
at most 1/3 and 1/16. The intervals can start anywhere and need not overlap.
Neither test says that the orbit is unbounded. The cycle through 13 passes the
first test and fails the second. The cycle through 17 does the reverse.

If a tail has period p, both bounds transfer to that same period. Write q for
its number of odd steps. Telescoping the number of divisibilities by 2, 4, 8
and 16 gives p = 2q + R + Z for the period totals. Therefore 96q ≥ 29p.
But a return to a positive value gives 10^q ≤ 2^p and 10^29 > 2^96.

R1 supplies the finite orbit mergers. The table is checked below against T.
The existence of the two families of intervals for the 33 representatives
remains open. Computations up to any fixed length do not prove either input.
-/

namespace OMA.R_oeis_a267969_R2
open OMA.S_oeis_a267969 Function Finset
/-- A weighted count of three nested odd residue classes. A different
arbitrarily long interval may be used for each seed and each test. -/
def H1 : Prop :=
  ∀ k ∈ ([7,21,25,37,41,45,55,71,81,85,87,117,121,157,165,201,217,265,287,301,311,341,345,357,415,421,425,437,461,485,497,501,521] : List ℕ), ∀ N : ℕ,
    ∃ a n : ℕ, N ≤ n ∧
      3 * (∑ i ∈ range n,
        let x := T^[a+i] k
        (if x % 4 = 3 then 1 else 0) + (if x % 8 = 3 then 1 else 0) +
        (if x % 16 = 3 then 1 else 0)) ≤ n

/-- Independent test for the upper tail of the lengths of runs of halving.
Each time divisible by 32 is counted once, regardless of higher valuations. -/
def H2 : Prop :=
  ∀ k ∈ ([7,21,25,37,41,45,55,71,81,85,87,117,121,157,165,201,217,265,287,301,311,341,345,357,415,421,425,437,461,485,497,501,521] : List ℕ), ∀ N : ℕ,
    ∃ a n : ℕ, N ≤ n ∧
      16 * (∑ i ∈ range n, if (T^[a+i] k) % 32 = 0 then 1 else 0) ≤ n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/Erdos145.erdos_145.variants.le_three.R1.H1.lean#L663-L674 (via LTS Wiki)
theorem sum_range_mul_periodic
    (f : ℕ → ℕ) (P : ℕ) (hf : Function.Periodic f P) (q : ℕ) :
    ∑ n ∈ Finset.range (q * P), f n =
      q * ∑ n ∈ Finset.range P, f n := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.succ_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    simpa [Nat.add_comm, Nat.mul_comm] using (hf.nat_mul q n)

/-- All full periods have the same sum, including after a change of phase. -/
private theorem rotate_sum (f : ℕ → ℕ) (p : ℕ) (hf : Periodic f p) (a : ℕ) :
    (∑ i ∈ range p, f (a+i)) = ∑ i ∈ range p, f i := by
  have h := sum_range_add f a p
  rw [Nat.add_comm a p,sum_range_add] at h
  have eq : (∑ i ∈ range a, f (p+i)) = ∑ i ∈ range a, f i :=
    sum_congr rfl fun i _ => by rw [Nat.add_comm,hf i]
  rw [eq] at h
  omega

/-- If arbitrarily long windows have low cost, then so does a period of
any eventual cycle. The window may begin anywhere, even before the cycle.
No two cost functions have to use the same windows. -/
theorem period_cost (f : ℕ → ℕ) (m p w : ℕ) (hp : 0 < p)
    (per : Periodic (fun i => f (m+i)) p)
    (windows : ∀ N : ℕ, ∃ a n : ℕ, N ≤ n ∧ w * (∑ i ∈ range n, f (a+i)) ≤ n) :
    w * (∑ i ∈ range p, f (m+i)) ≤ p := by
  by_contra! h
  obtain ⟨a,n,big,cheap⟩ := windows (m+(m+p)*p)
  let q := (n-m)/p
  have qlow : m+p ≤ q := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have qhigh : q*p ≤ n-m := Nat.div_mul_le_self _ _
  have rest : n < m+(q+1)*p := by
    have hdiv := Nat.mod_add_div (n-m) p
    have hmod := Nat.mod_lt (n-m) hp
    change n < m+((n-m)/p+1)*p
    rw [Nat.add_mul,one_mul,Nat.mul_comm ((n-m)/p) p]
    omega
  let g := fun i => f (m+i)
  have hg : Periodic (fun i => g (a+i)) p := by
    intro i
    exact (congrArg g (Nat.add_assoc a i p).symm).trans (per (a+i))
  have cnt : q * (∑ i ∈ range p, f (m+i)) ≤ ∑ i ∈ range n, f (a+i) := by
    calc
      _ = ∑ i ∈ range (q*p), g (a+i) := by
        rw [sum_range_mul_periodic _ _ hg,rotate_sum g p per a]
      _ = ∑ i ∈ range (q*p), f (a+(m+i)) := by
        exact sum_congr rfl (fun i _ => congrArg f (by omega))
      _ ≤ ∑ i ∈ range (m+q*p), f (a+i) := by
        rw [sum_range_add]
        exact Nat.le_add_left _ _
      _ ≤ _ := sum_le_sum_of_subset (range_mono (by omega))
  have hn : q * (p+1) ≤ n := by
    calc
      _ ≤ q * (w * (∑ i ∈ range p, f (m+i))) := Nat.mul_le_mul_left q h
      _ = w * (q * (∑ i ∈ range p, f (m+i))) := Nat.mul_left_comm _ _ _
      _ ≤ n := (Nat.mul_le_mul_left w cnt).trans cheap
  rw [Nat.mul_add,Nat.mul_one] at hn
  rw [Nat.add_mul,one_mul] at rest
  omega

/-- Truncate the power of two dividing a state at four. The next state
gains one plus the odd residue cost after a multiplication, and loses one
except for the multiples of 32 after a halving. -/
theorem cap_step {x : ℕ} (h : 1 < x) :
    let c : ℕ → ℕ := (fun x : ℕ => (if x % 2 = 0 then 1 else 0) + (if x % 4 = 0 then 1 else 0) + (if x % 8 = 0 then 1 else 0) + (if x % 16 = 0 then 1 else 0))
    let r : ℕ → ℕ := (fun x : ℕ => (if x % 4 = 3 then 1 else 0) + (if x % 8 = 3 then 1 else 0) + (if x % 16 = 3 then 1 else 0))
    let z : ℕ → ℕ := (fun x : ℕ => if x % 32 = 0 then 1 else 0)
    let o : ℕ → ℕ := (fun x : ℕ => if x % 2 = 1 then 1 else 0)
    c (T x) + 1 = c x + 2*o x + r x + z x := by
  by_cases hodd : x % 2 = 1
  · simp only [T,h,hodd,and_self,if_true,
      show (5*x+1)%2 = 0 by omega,Nat.one_ne_zero,
      show x%4 ≠ 0 by omega,show x%8 ≠ 0 by omega,show x%16 ≠ 0 by omega,
      show x%32 ≠ 0 by omega,show (5*x+1)%4 = 0 ↔ x%4 = 3 by omega,
      show (5*x+1)%8 = 0 ↔ x%8 = 3 by omega,show (5*x+1)%16 = 0 ↔ x%16 = 3 by omega,
      if_false]
    omega
  · simp only [T,Nat.zero_ne_one,and_false,if_false,show x%2 = 0 by omega,if_true,
      show x%4 ≠ 3 by omega,show x%8 ≠ 3 by omega,show x%16 ≠ 3 by omega,
      show x/2%2 = 0 ↔ x%4 = 0 by omega,show x/2%4 = 0 ↔ x%8 = 0 by omega,
      show x/2%8 = 0 ↔ x%16 = 0 by omega,show x/2%16 = 0 ↔ x%32 = 0 by omega]
    omega

theorem positive (k : ℕ) (hk : 0 < k) (i : ℕ) : 0 < T^[i] k := by
  induction i with
  | zero => exact hk
  | succ i ih =>
    rw [iterate_succ_apply']
    generalize T^[i] k = y at ih ⊢
    unfold T
    split_ifs <;> omega

/-- Count the odd steps and record a lower bound without divisions. -/
theorem odds_growth (x : ℕ) (hx : 0 < x) (avoid : ∀ i : ℕ, T^[i] x ≠ 1) (n : ℕ) :
    10^(∑ i ∈ range n, if (T^[i] x)%2 = 1 then 1 else 0) * x ≤ 2^n * T^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have big : 1 < T^[n] x := by have := positive x hx n; have := avoid n; omega
    have step : 10^(if (T^[n] x)%2 = 1 then 1 else 0) * T^[n] x ≤ 2 * T (T^[n] x) := by
      generalize T^[n] x = y at big ⊢
      unfold T
      split_ifs <;> norm_num <;> omega
    rw [sum_range_succ,pow_add,pow_succ,iterate_succ_apply']
    calc
      _ = 10^(if (T^[n] x)%2 = 1 then 1 else 0) *
          (10^(∑ i ∈ range n, if (T^[i] x)%2 = 1 then 1 else 0)*x) := by ring
      _ ≤ 10^(if (T^[n] x)%2 = 1 then 1 else 0) * (2^n * T^[n] x) :=
        Nat.mul_le_mul_left _ ih
      _ = 2^n * (10^(if (T^[n] x)%2 = 1 then 1 else 0) * T^[n] x) := by ring
      _ ≤ 2^n * (2*T (T^[n] x)) := Nat.mul_le_mul_left _ step
      _ = _ := by ring

/-- Any eventual cycle disjoint from 1 violates at least one of the
two window conditions. Both inputs use only residues modulo 32. -/
theorem exclude (k : ℕ) (hk : 0 < k)
    (wr : ∀ N : ℕ, ∃ a n : ℕ, N ≤ n ∧
      3 * (∑ i ∈ range n, (fun x : ℕ => (if x % 4 = 3 then 1 else 0) + (if x % 8 = 3 then 1 else 0) + (if x % 16 = 3 then 1 else 0)) (T^[a+i] k)) ≤ n)
    (wz : ∀ N : ℕ, ∃ a n : ℕ, N ≤ n ∧
      16 * (∑ i ∈ range n, (fun x : ℕ => if x % 32 = 0 then 1 else 0) (T^[a+i] k)) ≤ n) :
    ¬ReachesOtherCycle k := by
  rintro ⟨⟨m,p,hp,rep⟩,avoid⟩
  let c : ℕ → ℕ := (fun x : ℕ => (if x % 2 = 0 then 1 else 0) + (if x % 4 = 0 then 1 else 0) + (if x % 8 = 0 then 1 else 0) + (if x % 16 = 0 then 1 else 0))
  let r : ℕ → ℕ := (fun x : ℕ => (if x % 4 = 3 then 1 else 0) + (if x % 8 = 3 then 1 else 0) + (if x % 16 = 3 then 1 else 0))
  let z : ℕ → ℕ := (fun x : ℕ => if x % 32 = 0 then 1 else 0)
  let o : ℕ → ℕ := (fun x : ℕ => if x % 2 = 1 then 1 else 0)
  let X := fun i => T^[m+i] k
  have tail (i : ℕ) : X i = T^[i] (T^[m] k) := by
    unfold X
    rw [Nat.add_comm m i,iterate_add_apply]
  have per : Periodic X p := by
    intro i
    unfold X
    rw [show m+(i+p)=i+(m+p) by omega,iterate_add_apply,rep]
    rw [Nat.add_comm m i,iterate_add_apply]
  have br : 3 * (∑ i ∈ range p, r (X i)) ≤ p :=
    period_cost (fun i => r (T^[i] k)) m p 3 hp (fun i => congrArg r (per i)) wr
  have bz : 16 * (∑ i ∈ range p, z (X i)) ≤ p :=
    period_cost (fun i => z (T^[i] k)) m p 16 hp (fun i => congrArg z (per i)) wz
  have bal (n : ℕ) :
      c (X n)+n = c (X 0) + 2 * (∑ i ∈ range n, o (X i)) +
        (∑ i ∈ range n, r (X i)) + ∑ i ∈ range n, z (X i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have big : 1 < X n := by
        unfold X
        have := positive k hk (m+n)
        have := avoid (m+n)
        omega
      have step : c (T (X n)) + 1 = c (X n) + 2*o (X n) + r (X n) + z (X n) :=
        cap_step big
      have nx : X (n+1) = T (X n) := by
        unfold X
        rw [← Nat.add_assoc,iterate_succ_apply']
      rw [nx,sum_range_succ,sum_range_succ,sum_range_succ]
      omega
  let q := ∑ i ∈ range p, o (X i)
  have period : X p = X 0 := by simpa using per 0
  have enough : 29*p ≤ 96*q := by
    have h := bal p
    rw [period] at h
    unfold q
    omega
  have pos := positive k hk m
  have never (i : ℕ) : T^[i] (T^[m] k) ≠ 1 := by rw [← iterate_add_apply]; exact avoid _
  have bound : 10^q ≤ 2^p := by
    have h := odds_growth _ pos never p
    rw [← tail p,period,tail 0,iterate_zero_apply] at h
    apply Nat.le_of_mul_le_mul_right _ pos
    unfold q
    simp_rw [tail]
    exact h
  have bad : (2^96 : ℕ)^p < (10^29)^p :=
    Nat.pow_lt_pow_left (by decide) hp.ne'
  apply bad.not_ge
  calc
    _ = 10^(29*p) := by rw [pow_mul]
    _ ≤ 10^(96*q) := Nat.pow_le_pow_right (by decide) enough
    _ = (10^q)^96 := by rw [mul_comm 96 q,pow_mul]
    _ ≤ (2^p)^96 := Nat.pow_le_pow_left bound 96
    _ = _ := by rw [← pow_mul,← pow_mul,mul_comm p 96]

/-- The two costs distinguish the two known cycles in opposite directions.
On 13 there are three units of odd cost and one multiple of 32 per period.
On 17 there are four units of odd cost and no multiples of 32 per period. -/
theorem separate_cycles :
    let r : ℕ → ℕ := (fun x : ℕ => (if x % 4 = 3 then 1 else 0) + (if x % 8 = 3 then 1 else 0) + (if x % 16 = 3 then 1 else 0))
    let z : ℕ → ℕ := (fun x : ℕ => if x % 32 = 0 then 1 else 0)
    T^[10] 13 = 13 ∧ T^[10] 17 = 17 ∧
    (∑ i ∈ range 10, r (T^[i] 13)) = 3 ∧
    (∑ i ∈ range 10, z (T^[i] 13)) = 1 ∧
    (∑ i ∈ range 10, r (T^[i] 17)) = 4 ∧
    (∑ i ∈ range 10, z (T^[i] 17)) = 0 := by
  decide +kernel

-- Credit: @baenregod
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/oeis-a267969.R1.lean#L27-L57 (via LTS Wiki)
theorem at_one (i : ℕ) : T^[i] 1 = 1 := iterate_fixed (by decide : T 1 = 1) i

private theorem backwards {x y : ℕ} (i : ℕ) (he : T^[i] x = y)
    (h : ReachesOtherCycle y) : ReachesOtherCycle x := by
  obtain ⟨⟨m,p,hp,hm⟩,hn⟩ := h
  constructor
  · refine ⟨m+i,p,hp,?_⟩
    rw [show m+i+p=m+p+i by omega, iterate_add_apply, iterate_add_apply T m i, he, hm]
  · intro j hj
    apply hn j
    calc
      T^[j] y = T^[j+i] x := by rw [iterate_add_apply, he]
      _ = T^[i] (T^[j] x) := by rw [Nat.add_comm, iterate_add_apply]
      _ = 1 := by rw [hj, at_one]

private theorem forwards {x y : ℕ} (i : ℕ) (he : T^[i] x = y)
    (h : ReachesOtherCycle x) : ReachesOtherCycle y := by
  obtain ⟨⟨m,p,hp,hm⟩,hn⟩ := h
  constructor
  · refine ⟨m,p,hp,?_⟩
    calc
      T^[m+p] y = T^[i] (T^[m+p] x) := by rw [← he, ← iterate_add_apply, Nat.add_comm, iterate_add_apply]
      _ = T^[i] (T^[m] x) := by rw [hm]
      _ = T^[m] y := by rw [← he, ← iterate_add_apply, Nat.add_comm, iterate_add_apply]
  · intro j hj
    exact hn (j+i) (by rw [iterate_add_apply, he, hj])

private theorem transfer (k j a b : ℕ) (h : T^[a] k = T^[b] j) :
    ReachesOtherCycle k ↔ ReachesOtherCycle j :=
  ⟨fun hk => backwards b rfl (h ▸ forwards a rfl hk),
   fun hj => backwards a rfl (h.symm ▸ forwards b rfl hj)⟩

-- Adapted to use ordinary iterates directly.
-- Credit: @baenregod
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/oeis-a267969.R1.lean#L68-L82 (via LTS Wiki)
private theorem cycle_works (k : ℕ) (h : T^[10] k = k)
    (hne : ∀ i : Fin 10, T^[i.val] k ≠ 1) : ReachesOtherCycle k := by
  refine ⟨⟨0,10,by decide, h⟩,?_⟩
  intro i
  have hfix : T^[10*(i/10)] k = k := by
    rw [iterate_mul]; exact iterate_fixed h _
  have he : T^[i] k = T^[i%10] k := by
    conv_lhs => rw [← Nat.mod_add_div i 10, iterate_add_apply, hfix]
  rw [he]
  exact hne ⟨_,Nat.mod_lt _ (by decide)⟩

private theorem ck13 : ReachesOtherCycle 13 :=
  cycle_works 13 (by decide) (by decide)
private theorem ck17 : ReachesOtherCycle 17 :=
  cycle_works 17 (by decide) (by decide)

-- The table entries are the original triples (representative, first time,
-- second time). Recheck every equality against the unaccelerated map.
-- Credit: @baenregod
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/oeis-a267969.R1.lean#L252-L359 (via LTS Wiki)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem merger (k : ℕ) (hlo : 1 ≤ k) (hhi : k ≤ 526) :
    ∃ r, (ReachesOtherCycle k ↔ ReachesOtherCycle r) ∧
      (if k ∈ data then r = 13 ∨ r = 17 else r = 1 ∨ r ∈ ([7,21,25,37,41,45,55,71,81,85,87,117,121,157,165,201,217,265,287,301,311,341,345,357,415,421,425,437,461,485,497,501,521] : List ℕ)) := by
  let witnesses : Array (ℕ × ℕ × ℕ) := #[
    (0,0,0),(1,0,0),(1,1,0),(1,5,0),(1,2,0),(13,1,9),(1,6,0),
    (7,0,0),(1,3,0),(7,0,3),(13,2,9),(7,4,0),(1,7,0),(13,0,0),
    (7,1,0),(1,14,0),(1,4,0),(17,0,0),(7,0,2),(1,11,0),(13,3,9),
    (21,0,0),(7,5,0),(7,0,5),(1,8,0),(25,0,0),(13,0,9),(17,0,6),
    (7,2,0),(7,0,8),(1,15,0),(25,0,13),(1,5,0),(13,0,2),(17,0,9),
    (7,9,0),(7,0,1),(37,0,0),(1,12,0),(25,0,16),(13,4,9),(41,0,0),
    (21,1,0),(17,0,2),(7,6,0),(45,0,0),(7,0,4),(37,7,0),(1,9,0),
    (25,0,19),(25,1,0),(1,9,0),(13,0,8),(21,0,2),(17,0,5),(55,0,0),
    (7,3,0),(7,13,0),(7,0,7),(37,4,0),(1,16,0),(21,63,5),(25,0,12),
    (25,0,2),(1,6,0),(1,16,0),(13,0,1),(21,5,0),(17,0,8),(55,0,3),
    (7,10,0),(71,0,0),(7,1,1),(7,0,10),(37,1,0),(37,11,0),(1,13,0),
    (25,0,25),(25,0,15),(25,0,5),(13,5,9),(81,0,0),(41,1,0),(13,0,4),
    (21,2,0),(85,0,0),(17,0,1),(87,0,0),(7,7,0),(71,0,3),(45,1,0),
    (7,17,0),(7,1,4),(37,0,2),(37,8,0),(81,1,34),(1,10,0),(1,20,0),
    (25,0,18),(25,0,8),(25,2,0),(41,0,12),(1,10,0),(41,0,2),(13,0,7),
    (13,101,5),(21,0,1),(21,9,0),(17,0,4),(87,0,3),(55,1,0),(87,7,0),
    (7,4,0),(45,0,2),(7,14,0),(7,5,1),(7,0,6),(117,0,0),(37,5,0),
    (81,0,36),(1,17,0),(121,0,0),(21,64,5),(25,0,21),(25,0,11),(21,74,5),
    (25,0,1),(81,0,6),(1,7,0),(41,0,5),(1,17,0),(41,5,0),(13,1,1),
    (21,0,4),(21,6,0),(7,68,4),(17,0,7),(1,37,0),(55,0,2),(87,4,0),
    (7,11,0),(55,9,1),(71,1,0),(7,11,0),(7,2,1),(71,11,0),(7,0,9),
    (7,5,4),(37,2,0),(81,0,39),(37,12,0),(25,0,34),(1,14,0),(21,61,5),
    (25,0,24),(1,24,0),(25,0,14),(157,0,0),(25,0,4),(81,0,9),(13,6,9),
    (25,7,1),(81,1,0),(1,14,0),(41,2,0),(165,0,0),(13,0,3),(87,0,19),
    (21,3,0),(7,65,4),(85,1,0),(21,13,0),(17,1,1),(55,0,5),(87,1,0),
    (1,44,0),(7,8,0),(45,0,8),(71,0,2),(7,8,0),(45,2,0),(13,38,1),
    (7,18,0),(7,0,12),(7,2,4),(13,48,1),(37,0,1),(117,4,0),(37,9,0),
    (25,0,37),(81,2,34),(117,14,0),(1,11,0),(25,0,27),(1,21,0),(21,68,5),
    (25,0,17),(81,97,16),(25,0,7),(81,0,12),(25,3,0),(201,0,0),(41,0,11),
    (81,0,2),(1,11,0),(25,20,17),(41,0,1),(81,8,0),(13,0,6),(87,0,22),
    (13,102,5),(13,5,1),(21,1,1),(85,0,2),(21,10,0),(13,112,5),(17,0,3),
    (217,0,0),(87,0,2),(1,41,0),(55,2,0),(25,53,20),(87,8,0),(71,0,5),
    (7,5,0),(7,15,0),(45,0,1),(71,5,0),(7,15,0),(7,0,15),(7,6,1),
    (45,10,1),(7,1,6),(37,0,4),(117,1,0),(7,9,4),(37,6,0),(121,0,9),
    (81,0,35),(117,11,0),(1,18,0),(7,26,1),(121,1,0),(1,18,0),(21,65,5),
    (13,69,5),(25,0,20),(37,26,0),(25,0,10),(81,0,15),(21,75,5),(157,4,0),
    (25,1,1),(41,0,14),(81,0,5),(25,14,14),(1,8,0),(201,7,0),(41,0,4),
    (81,5,0),(1,18,0),(25,24,14),(41,6,0),(13,99,5),(13,2,1),(265,0,0),
    (21,0,3),(87,0,15),(21,7,0),(13,109,5),(7,69,4),(21,8,1),(17,1,7),
    (87,0,5),(1,38,0),(17,5,1),(55,0,1),(45,0,14),(87,5,0),(71,0,8),
    (7,12,0),(41,36,0),(55,10,1),(45,0,4),(71,2,0),(25,78,38),(7,12,0),
    (287,0,0),(7,3,1),(45,7,1),(71,12,0),(7,22,0),(7,1,9),(117,0,2),
    (7,6,4),(55,30,1),(37,3,0),(71,22,0),(81,0,38),(117,8,0),(37,13,0),
    (301,0,0),(25,0,33),(121,0,2),(1,15,0),(87,1,59),(21,62,5),(1,15,0),
    (25,0,23),(37,23,0),(1,25,0),(311,0,0),(25,1,14),(21,72,5),(157,1,0),
    (81,101,16),(25,0,3),(25,25,38),(81,0,8),(25,11,14),(13,7,9),(157,11,0),
    (25,8,1),(41,0,7),(81,2,0),(45,57,1),(1,15,0),(87,0,28),(41,3,0),
    (13,96,5),(165,1,0),(81,12,0),(13,1,3),(21,0,6),(87,0,18),(41,13,0),
    (21,4,0),(41,14,1),(7,66,4),(21,5,1),(85,2,0),(341,0,0),(21,14,0),
    (1,35,0),(17,2,1),(345,0,0),(55,0,4),(217,4,0),(87,2,0),(71,0,11),
    (1,45,0),(287,0,13),(7,9,0),(55,7,1),(45,0,7),(87,12,0),(71,0,1),
    (357,0,0),(7,9,0),(287,0,3),(45,3,0),(25,1,57),(13,39,1),(71,9,0),
    (7,19,0),(71,13,4),(7,0,11),(287,7,0),(7,3,4),(55,27,1),(13,49,1),
    (7,5,6),(37,1,1),(81,0,41),(117,5,0),(157,1,23),(37,10,0),(7,20,1),
    (25,0,36),(121,0,5),(81,3,34),(7,39,0),(117,15,0),(21,59,5),(1,12,0),
    (301,7,0),(25,0,26),(121,5,0),(1,22,0),(311,0,3),(21,69,5),(7,49,0),
    (25,1,17),(157,0,2),(81,98,16),(37,30,0),(25,0,6),(1,32,0),(81,0,11),
    (25,8,14),(25,4,0),(25,11,17),(201,1,0),(25,5,1),(41,0,10),(217,1,30),
    (81,0,1),(21,0,19),(1,12,0),(87,0,31),(25,21,17),(201,11,0),(41,1,1),
    (165,0,2),(81,9,0),(415,0,0),(13,0,5),(1,22,0),(87,0,21),(41,10,0),
    (13,103,5),(421,0,0),(13,6,1),(7,63,4),(21,2,1),(425,0,0),(85,0,1),
    (87,0,11),(21,11,0),(1,32,0),(13,113,5),(41,21,1),(17,1,3),(55,0,7),
    (217,1,0),(17,5,7),(87,0,1),(437,0,0),(1,42,0),(287,0,16),(55,3,0),
    (41,31,1),(25,54,20),(45,0,10),(87,9,0),(37,1,24),(71,0,4),(437,10,0),
    (7,6,0),(287,0,6),(7,16,0),(55,14,1),(45,1,1),(13,36,1),(71,6,0),
    (87,19,0),(7,16,0),(13,40,5),(7,0,14),(287,4,0),(7,7,1),(461,0,0),
    (45,11,1),(13,46,1),(7,2,6),(87,29,0),(37,0,3),(7,5,9),(117,2,0),
    (157,0,25),(7,10,4),(37,16,112),(37,7,0),(25,0,39),(121,0,8),(71,26,0),
    (81,0,34),(87,0,64),(117,12,0),(21,56,5),(1,19,0),(37,17,0),(7,27,1),
    (25,0,29),(121,2,0),(485,0,0),(1,19,0),(81,0,24),(21,66,5),(7,46,0),
    (13,70,5),(1,19,0),(25,1,20),(81,95,16),(37,27,0),(121,12,0),(25,0,9),
    (497,0,0),(81,0,14),(25,5,14),(21,76,5),(501,0,0),(157,5,0),(201,0,2),
    (25,2,1),(7,40,4),(41,0,13),(25,29,38),(81,0,4),(21,0,22),(25,15,14),
    (21,86,5),(1,9,0),(25,18,17),(201,8,0),(25,12,1),(41,0,3),(7,50,4),
    (81,6,0),(415,0,3),(1,19,0),(521,0,0),(25,25,14),(87,0,24),(41,7,0),
    (25,28,17),(13,100,5)
  ]
  let valid := fun j : ℕ =>
    let (r,a,b) := witnesses[j]?.getD (0,0,0)
    T^[a] j == T^[b] r &&
      (if data.contains j then r == 13 || r == 17 else r == 1 || ([7,21,25,37,41,45,55,71,81,85,87,117,121,157,165,201,217,265,287,301,311,341,345,357,415,421,425,437,461,485,497,501,521] : List ℕ).contains r)
  have checked : (List.range 526).all (fun i => valid (i+1)) = true := by
    unfold valid witnesses
    decide +kernel
  have ok := List.all_eq_true.mp checked (k-1) (List.mem_range.mpr (by omega))
  rw [show k-1+1=k by omega] at ok
  unfold valid at ok
  generalize ht : witnesses[k]?.getD (0,0,0) = t at ok
  obtain ⟨r,a,b⟩ := t
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨he,hr⟩ := ok
  refine ⟨r,transfer k r a b he,?_⟩
  by_cases h : k ∈ data <;> simpa [h] using hr

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a267969.main := by
  intro h₁ h₂ k hk kn
  obtain ⟨r,e,hr⟩ := merger k hk kn
  by_cases hm : k ∈ data
  · rw [if_pos hm] at hr
    refine ⟨fun _ => hm,fun _ => e.mpr ?_⟩
    rcases hr with rfl|rfl
    · exact ck13
    · exact ck17
  · rw [if_neg hm] at hr
    refine ⟨fun h => ?_,fun h => (hm h).elim⟩
    have hc := e.mp h
    rcases hr with rfl|hr
    · exact (hc.2 0 rfl).elim
    · have hp : 0 < r := by
        by_contra! hzero
        have er : r = 0 := by omega
        subst r
        exact (by decide : 0 ∉ ([7,21,25,37,41,45,55,71,81,85,87,117,121,157,165,201,217,265,287,301,311,341,345,357,415,421,425,437,461,485,497,501,521] : List ℕ)) hr
      exact (exclude r hp (h₁ r hr) (h₂ r hr) hc).elim

end OMA.R_oeis_a267969_R2
