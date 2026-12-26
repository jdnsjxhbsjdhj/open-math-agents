import OMAStatements.S_oeis_a338347
import Mathlib

/-!
# Prime debuts in the sequence inverted by A338347

The local rule and prime-debut strategy are motivated by the notes of
@MMexicann on A338338 and @Ho2ru on A338451. Here the prefix is extended
recursively and the first triple is analyzed by dividing out a putative
new prime and counting the cheaper options.
-/

-- Credit: @erubboli
namespace OMA.R_oeis_a338347_R2
open OMA.S_oeis_a338347 Finset
open scoped Classical

/-- Arbitrarily late powers of two at the end of a run. -/
def H1 : Prop := ∀ s : ℕ → ℕ, IsLexEarliest s → ∀ N : ℕ,
    ∃ i ≥ N, (∃ k : ℕ, s i = 2^k) ∧ ¬ 2 ∣ s (i+1)

/-- Arbitrarily large primes whose debut is not twice that prime. -/
def H2 : Prop := ∀ s : ℕ → ℕ, IsLexEarliest s → ∀ B : ℕ,
    ∃ p > B, p.Prime ∧ ∃ i : ℕ, p ∣ s i ∧ (∀ j < i, ¬ p ∣ s j) ∧ s i ≠ 2*p

lemma step_of_valid {s : ℕ → ℕ} (hs : IsValid s) (n : ℕ) (hn : 0 < n)
    (p : ℕ) (hp : p.Prime) (hd : p ∣ s (n-1)) :
    p ∣ s n ↔ ¬ (3 ≤ n ∧ p ∣ s (n-2) ∧ p ∣ s (n-3)) := by
  obtain ⟨i,lo,hi,h₀,h₁,h₂,before,stop⟩ := hs.2.2 p hp _ hd
  rcases (show n=i+1 ∨ n=i+2 ∨ n=i+3 by omega) with rfl|rfl|rfl
  · refine iff_of_true h₁ ?_
    rintro ⟨le,h,-⟩
    rw [show i+1-2 = i-1 by omega] at h
    exact (before.resolve_left (by omega)) h
  · refine iff_of_true h₂ ?_
    rintro ⟨le,-,h⟩
    rw [show i+2-3 = i-1 by omega] at h
    exact (before.resolve_left (by omega)) h
  · exact iff_of_false stop (fun h => h ⟨by omega,by simpa using h₁,by simpa using h₀⟩)

lemma valid_of_step (s : ℕ → ℕ) (pos : ∀ i, 0 < s i) (inj : Function.Injective s)
    (step : ∀ n : ℕ, 0 < n → ∀ p : ℕ, p.Prime → p ∣ s (n-1) →
      (p ∣ s n ↔ ¬ (3 ≤ n ∧ p ∣ s (n-2) ∧ p ∣ s (n-3)))) : IsValid s := by
  refine ⟨pos,inj,?_⟩
  intro p hp i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases fresh : i = 0 ∨ ¬ p ∣ s (i-1)
    · have a : p ∣ s (i+1) := by
        apply (step _ (by omega) p hp (by simpa using hi)).mpr
        rintro ⟨le,h,-⟩
        rw [show i+1-2=i-1 by omega] at h
        exact (fresh.resolve_left (by omega)) h
      have b : p ∣ s (i+2) := by
        apply (step _ (by omega) p hp (by simpa using a)).mpr
        rintro ⟨le,-,h⟩
        rw [show i+2-3=i-1 by omega] at h
        exact (fresh.resolve_left (by omega)) h
      refine ⟨i,le_rfl,by omega,hi,a,b,fresh,?_⟩
      intro c
      exact (step _ (by omega) p hp (by simpa using b)).mp c
        ⟨by omega,by simpa using a,by simpa using hi⟩
    · push Not at fresh
      obtain ⟨j,lo,up,a,b,c,pre,stop⟩ := ih (i-1) (by omega) fresh.2
      have ne : i ≠ j+3 := fun e => stop (e ▸ hi)
      exact ⟨j,by omega,by omega,a,b,c,pre,stop⟩

lemma large_next (n : ℕ) (s : ℕ → ℕ) (hp : 0 < s (n-1)) :
    ∃ v : ℕ, 0 < v ∧ (∀ i < n, s i < v) ∧ ∀ p : ℕ, p.Prime → p ∣ s (n-1) →
      (p ∣ v ↔ ¬ (3 ≤ n ∧ p ∣ s (n-2) ∧ p ∣ s (n-3))) := by
  let F := (s (n-1)).primeFactors.filter fun p => ¬ (3 ≤ n ∧ p ∣ s (n-2) ∧ p ∣ s (n-3))
  let u := ∏ p ∈ F, p
  have pu (p : ℕ) (h : p ∈ F) := Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  have up : 0 < u := prod_pos fun p h => (pu p h).pos
  obtain ⟨q,hq,prime⟩ := Nat.exists_infinite_primes ((range n).sup s + s (n-1) + 1)
  refine ⟨q*u, Nat.mul_pos prime.pos up, ?_, ?_⟩
  · intro i hi
    have := Finset.le_sup (f := s) (mem_range.mpr hi)
    exact lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ up)
  · intro p h hd
    have ne : p ≠ q := by have := Nat.le_of_dvd hp hd; omega
    have no : ¬ p ∣ q := fun d => ne ((Nat.prime_dvd_prime_iff_eq h prime).mp d)
    rw [h.dvd_mul,or_iff_right no]
    constructor
    · intro du
      have mem := h.mem_primeFactors du up.ne'
      rw [show u.primeFactors = F from Nat.primeFactors_prod pu] at mem
      exact (mem_filter.mp mem).2
    · intro yes
      exact Finset.dvd_prod_of_mem id (mem_filter.mpr ⟨h.mem_primeFactors hd hp.ne',yes⟩)

/-- Local admissibility is sufficient: recursively fill the tail with
fresh values above every earlier term. -/
lemma complete {s : ℕ → ℕ} (hs : IsValid s) (i v : ℕ) (hi : 0 < i) (hv : 0 < v)
    (unused : ∀ j < i, s j ≠ v)
    (ok : ∀ p : ℕ, p.Prime → p ∣ s (i-1) →
      (p ∣ v ↔ ¬ (3 ≤ i ∧ p ∣ s (i-2) ∧ p ∣ s (i-3)))) :
    ∃ t, IsValid t ∧ (∀ j < i, t j = s j) ∧ t i = v := by
  choose! next spec using large_next
  let val (n : ℕ) (u : ℕ → ℕ) := if n < i then s n else if n = i then v else next n u
  let P : ℕ → ℕ → ℕ := Nat.rec (fun _ => 0) fun n u => Function.update u n (val n u)
  let t := fun n => val n (P n)
  have prev (n j : ℕ) (h : j < n) : P n j = t j := by
    induction n with
    | zero => omega
    | succ n ih =>
      change Function.update (P n) n (t n) j = _
      by_cases e : j = n
      · simp [e]
      · rw [Function.update_of_ne e, ih (by omega)]
  have pre (j) (h : j < i) : t j = s j := if_pos h
  have atI : t i = v := by simp [t,val]
  have after (j) (h : i < j) : t j = next j (P j) := by simp [t,val,h.ne',h.not_gt]
  have pos (j) : 0 < t j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      rcases lt_trichotomy j i with lt|eq|gt
      · rw [pre j lt]; exact hs.1 j
      · rwa [eq,atI]
      · rw [after j gt]
        exact (spec j (P j) (by rw [prev j _ (by omega)]; exact ih _ (by omega))).1
  have earlier (a b : ℕ) (h : a < b) : t a ≠ t b := by
    rcases lt_trichotomy b i with lt|eq|gt
    · rw [pre a (by omega),pre b lt]
      exact hs.2.1.ne h.ne
    · rw [pre a (by omega),eq,atI]
      exact unused a (by omega)
    · have le := (spec b (P b) (by rw [prev b _ (by omega)]; exact pos _)).2.1 a h
      rw [prev b a h,← after b gt] at le
      exact le.ne
  have inj : Function.Injective t := by
    intro a b h
    exact le_antisymm (le_of_not_gt fun lt => earlier _ _ lt h.symm)
      (le_of_not_gt fun lt => earlier _ _ lt h)
  refine ⟨t, valid_of_step t pos inj ?_, pre, atI⟩
  intro n hn p hp hd
  by_cases h : i < n
  · have rule := (spec n (P n) (by rw [prev n _ (by omega)]; exact pos _)).2.2 p hp
    rw [prev n _ (by omega),prev n _ (by omega),prev n _ (by omega)] at rule
    rw [after n h]
    exact rule hd
  · rw [pre _ (by omega)] at hd
    rw [pre (n-2) (by omega),pre (n-3) (by omega)]
    rcases lt_or_eq_of_le (le_of_not_gt h) with lt|eq
    · rw [pre n lt]; exact step_of_valid hs n hn p hp hd
    · subst n; rw [atI]; exact ok p hp hd

lemma greedy {s : ℕ → ℕ} (hs : IsLexEarliest s) (i v : ℕ) (hi : 0 < i) (hv : 0 < v)
    (smaller : v < s i) (ok : ∀ p : ℕ, p.Prime → p ∣ s (i-1) →
      (p ∣ v ↔ ¬ (3 ≤ i ∧ p ∣ s (i-2) ∧ p ∣ s (i-3)))) : ∃ j < i, s j = v := by
  by_contra! notYet
  obtain ⟨t,valid,pre,atI⟩ := complete hs.1 i v hi hv notYet ok
  have diff : t ≠ s := fun e => smaller.ne (atI.symm.trans (congrFun e i))
  obtain ⟨j,hj,lt⟩ := hs.2 t valid diff
  rcases lt_trichotomy j i with h|h|h
  · exact lt.ne (pre j h).symm
  · subst j; omega
  · have := hj i h; omega

lemma fresh_run {s : ℕ → ℕ} (hs : IsValid s) {p i : ℕ} (hp : p.Prime)
    (hit : p ∣ s i) (new : ¬ p ∣ s (i-1)) :
    p ∣ s (i+1) ∧ p ∣ s (i+2) ∧ ¬ p ∣ s (i+3) := by
  obtain ⟨j,lo,hi,a,b,c,_,endRun⟩ := hs.2.2 p hp i hit
  rcases (show i=j ∨ i=j+1 ∨ i=j+2 by omega) with rfl|rfl|rfl
  · exact ⟨b,c,endRun⟩
  · exact (new (by simpa using a)).elim
  · exact (new (by simpa using b)).elim

/-- Removing a newly introduced factor preserves the restrictions imposed
by the immediately preceding term. -/
lemma divide_new {s : ℕ → ℕ} (hs : IsLexEarliest s) {j q : ℕ} (hj : 0 < j)
    (hq : q.Prime) (div : q ∣ s j) (new : ¬ q ∣ s (j-1)) : ∃ a < j, s a = s j/q := by
  have pos := hs.1.1 j
  refine greedy hs _ _ hj (Nat.div_pos (Nat.le_of_dvd pos div) hq.pos)
    (Nat.div_lt_self pos hq.one_lt) ?_
  intro p hp hd
  rw [← step_of_valid hs.1 j hj p hp hd]
  constructor
  · exact fun h => h.trans (Nat.div_dvd_of_dvd div)
  · intro h
    rw [← Nat.mul_div_cancel' div] at h
    exact (hp.dvd_mul.mp h).resolve_left fun d =>
      new (((Nat.prime_dvd_prime_iff_eq hp hq).mp d) ▸ hd)

/-- In a fresh p-run, a second new prime q forces each of the q−1
smaller positive multiples of the quotient into the earlier p-slots. -/
lemma cheap {s : ℕ → ℕ} (hs : IsLexEarliest s) {p i j q : ℕ} (hp : p.Prime)
    (prior : ∀ a < i, ¬ p ∣ s a) (hj : 0 < j) (late : j ≤ i+2) (pj : p ∣ s j)
    (hq : q.Prime) (ne : p ≠ q) (qj : q ∣ s j) (new : ¬ q ∣ s (j-1)) :
    ∀ l, 0 < l → l < q → ∃ a, i ≤ a ∧ a < j ∧ s a = l*(s j/q) := by
  have pos := hs.1.1 j
  have pt : p ∣ s j/q := by
    rw [← Nat.mul_div_cancel' qj] at pj
    exact (hp.dvd_mul.mp pj).resolve_left fun h => ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  obtain ⟨a,ha,eq⟩ := divide_new hs hj hq qj new
  have lo : i ≤ a := le_of_not_gt fun h => prior a h (eq.symm ▸ pt)
  intro l hl small
  have up := Nat.div_pos (Nat.le_of_dvd pos qj) hq.pos
  have lt : l*(s j/q) < s j := (Nat.mul_lt_mul_of_pos_right small up).trans_eq (Nat.mul_div_cancel' qj)
  have ok (r : ℕ) (hr : r.Prime) (prev : r ∣ s (j-1)) :
      r ∣ l*(s j/q) ↔ ¬ (3 ≤ j ∧ r ∣ s (j-2) ∧ r ∣ s (j-3)) := by
    have valid := step_of_valid hs.1 j hj r hr prev
    have need : ¬ (3 ≤ j ∧ r ∣ s (j-2) ∧ r ∣ s (j-3)) := by
      rintro ⟨big,h₂,h₃⟩
      have ra : r ∣ s a := by
        rcases (show a = j-1 ∨ a = j-2 by omega) with e|e <;> rwa [e]
      rw [eq] at ra
      exact valid.mp (ra.trans (Nat.div_dvd_of_dvd qj)) ⟨big,h₂,h₃⟩
    have rj := valid.mpr need
    rw [← Nat.mul_div_cancel' qj] at rj
    have rt := (hr.dvd_mul.mp rj).resolve_left fun h =>
      new (((Nat.prime_dvd_prime_iff_eq hr hq).mp h) ▸ prev)
    exact iff_of_true (dvd_mul_of_dvd_right rt _) need
  obtain ⟨b,hb,h⟩ := greedy hs j _ hj (Nat.mul_pos hl up) lt ok
  exact ⟨b, le_of_not_gt (fun hbi => prior b hbi (by rw [h]; exact dvd_mul_of_dvd_right pt _)),hb,h⟩

lemma debut_only {s : ℕ → ℕ} (hs : IsLexEarliest s) {p i : ℕ} (hi : 0 < i)
    (hp : p.Prime) (pi : p ∣ s i) (prior : ∀ a < i, ¬ p ∣ s a)
    {q : ℕ} (hq : q.Prime) (qi : q ∣ s i) (new : ¬ q ∣ s (i-1)) : p = q := by
  by_contra ne
  obtain ⟨a,ha,ha',-⟩ := cheap hs hp prior hi (by omega) pi hq ne qi new 1 one_pos hq.one_lt
  omega

lemma through_run {s : ℕ → ℕ} (hs : IsLexEarliest s) {p i : ℕ} (hi : 0 < i)
    (hp : p.Prime) (pi : p ∣ s i) (prior : ∀ a < i, ¬ p ∣ s a)
    {q : ℕ} (hq : q.Prime) (start : q ∣ s i) (mid : q ∣ s (i+1)) (last : q ∣ s (i+2)) :
    p = q := by
  apply debut_only hs hi hp pi prior hq start
  intro pre
  exact (step_of_valid hs.1 (i+2) (by omega) q hq (by simpa using mid)).mp last
    ⟨by omega, by simpa using start, by rw [show i+2-3=i-1 by omega]; exact pre⟩

lemma last_prime {s : ℕ → ℕ} (hs : IsLexEarliest s) {p i : ℕ} (hi : 0 < i)
    (hp : p.Prime) (big : 3 < p) (pi : p ∣ s i) (prior : ∀ a < i, ¬ p ∣ s a)
    {q : ℕ} (hq : q.Prime) (endHit : q ∣ s (i+2)) (ne : p ≠ q) :
    q = 2 ∨ q = 3 ∧ s i = 2*p ∧ ¬ 2 ∣ s (i+2) := by
  by_cases two : q = 2
  · exact .inl two
  have gt : 2 < q := by have := hq.two_le; omega
  obtain ⟨middle,last,-⟩ := fresh_run hs.1 hp pi (prior _ (by omega))
  have notMid : ¬ q ∣ s (i+1) := by
    intro mid
    have start : ¬ q ∣ s i := fun a => ne (through_run hs hi hp pi prior hq a mid endHit)
    have old := cheap hs hp prior (by omega) (by omega) middle hq ne mid (by simpa using start)
    obtain ⟨a,la,ua,ea⟩ := old 1 one_pos hq.one_lt
    obtain ⟨b,lb,ub,eb⟩ := old 2 (by decide) gt
    have := Nat.div_pos (Nat.le_of_dvd (hs.1.1 _) mid) hq.pos
    rw [show a = i by omega] at ea
    rw [show b = i by omega] at eb
    omega
  let t := s (i+2) / q
  have pt : 0 < t := Nat.div_pos (Nat.le_of_dvd (hs.1.1 _) endHit) hq.pos
  have old := cheap hs hp prior (by omega) (by omega) last hq ne endHit (by simpa using notMid)
  have slots (l : ℕ) (hl : 0 < l) (lt : l < q) : l*t = s i ∨ l*t = s (i+1) := by
    obtain ⟨a,la,ua,ea⟩ := old l hl lt
    change s a = l*t at ea
    rcases (show a=i ∨ a=i+1 by omega) with rfl|e
    · exact .inl ea.symm
    · exact .inr (e ▸ ea.symm)
  have v := slots 1 one_pos hq.one_lt
  have w := slots 2 (by decide) gt
  have q3 : q = 3 := by
    by_contra no
    have := slots 3 (by decide) (by omega)
    omega
  have atLast : s (i+2) = 3*t := by rw [← q3]; exact (Nat.mul_div_cancel' endHit).symm
  have dt : ∀ r : ℕ, r.Prime → r ∣ t → p = r := by
    intro r hr rt
    apply through_run hs hi hp pi prior hr
    · rcases (show s i = t ∨ s i = 2*t by omega) with e|e <;> rw [e]
      · exact rt
      · exact dvd_mul_of_dvd_right rt _
    · rcases (show s (i+1) = t ∨ s (i+1) = 2*t by omega) with e|e <;> rw [e]
      · exact rt
      · exact dvd_mul_of_dvd_right rt _
    · rw [atLast]; exact dvd_mul_of_dvd_right rt _
  have odd : ¬ 2 ∣ t := fun h => (by omega : p ≠ 2) (dt 2 Nat.prime_two h)
  have order : s i = 2*t := by
    by_contra no
    have si : s i = t := by omega
    have sj : s (i+1) = 2*t := by omega
    have run := fresh_run hs.1 Nat.prime_two (i := i+1) (by rw [sj]; simp) (by simpa [si] using odd)
    have even : 2 ∣ s (i+2) := run.1
    omega
  refine .inr ⟨q3,?_,by omega⟩
  have pd : p ∣ t := by
    rw [order] at pi
    exact (hp.dvd_mul.mp pi).resolve_left fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have tle := Nat.le_of_dvd pt pd
  by_contra diff
  have ok (r : ℕ) (hr : r.Prime) (rd : r ∣ s (i-1)) :
      r ∣ 2*p ↔ ¬ (3 ≤ i ∧ r ∣ s (i-2) ∧ r ∣ s (i-3)) := by
    rw [← step_of_valid hs.1 i hi r hr rd, order]
    refine ⟨fun h => h.trans (Nat.mul_dvd_mul_left _ pd), ?_⟩
    intro h
    rcases hr.dvd_mul.mp h with d|d
    · exact dvd_mul_of_dvd_left d _
    · rw [← dt r hr d]; simp
  obtain ⟨j,hj,e⟩ := greedy hs i (2*p) hi (by omega) (by omega) ok
  exact prior j hj (by rw [e]; simp)

lemma eventually_large {s : ℕ → ℕ} (hs : IsValid s) (B : ℕ) :
    ∃ N, ∀ n ≥ N, B < s n := by
  have tend := hs.2.1.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at tend
  exact Filter.eventually_atTop.mp (tend.eventually (Filter.eventually_gt_atTop B))

/-- Otherwise a single fresh prime times the radical of the current term
would give a bounded unused competitor at every sufficiently late step. -/
lemma unbounded_primes {s : ℕ → ℕ} (hs : IsLexEarliest s) (B : ℕ) :
    ∃ p > B, p.Prime ∧ ∃ n, p ∣ s n := by
  by_contra! bound
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (B+1)
  let A := (range (B+1)).filter Nat.Prime
  let M := ∏ q ∈ A, q
  obtain ⟨N,hN⟩ := eventually_large hs.1 (p*M)
  let i := N+1
  let d := ∏ q ∈ (s i).primeFactors, q
  have dp : 0 < d := prod_pos fun q h => (Nat.prime_of_mem_primeFactors h).pos
  have dm : d ∣ M := by
    apply Finset.prod_dvd_prod_of_subset _ _ id
    intro q hq
    have h := Nat.prime_of_mem_primeFactors hq
    refine mem_filter.mpr ⟨mem_range.mpr ?_,h⟩
    by_contra! big
    exact bound q (by omega) h i (Nat.dvd_of_mem_primeFactors hq)
  have mp : 0 < M := prod_pos fun q h => (mem_filter.mp h).2.pos
  have lt : p*d < s i := (Nat.mul_le_mul_left _ (Nat.le_of_dvd mp dm)).trans_lt (hN _ (Nat.le_succ _))
  have ok (q) (hq : Nat.Prime q) (div : q ∣ s (i-1)) :
      q ∣ p*d ↔ ¬ (3 ≤ i ∧ q ∣ s (i-2) ∧ q ∣ s (i-3)) := by
    rw [← step_of_valid hs.1 _ (Nat.succ_pos _) q hq div]
    constructor
    · intro h
      rcases hq.dvd_mul.mp h with h|h
      · exact (bound p (by omega) prime (i-1) (((Nat.prime_dvd_prime_iff_eq hq prime).mp h) ▸ div)).elim
      · exact h.trans (Nat.prod_primeFactors_dvd _)
    · intro h
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id (hq.mem_primeFactors h (hs.1.1 _).ne')) _
  obtain ⟨j, -, e⟩ := greedy hs i _ (Nat.succ_pos _) (Nat.mul_pos prime.pos dp) lt ok
  exact bound p (by omega) prime j (by rw [e]; simp)

lemma late_debut {s : ℕ → ℕ} (hs : IsLexEarliest s) (N B : ℕ) :
    ∃ p > B, p.Prime ∧ ∃ i > N, p ∣ s i ∧ ∀ j < i, ¬ p ∣ s j := by
  obtain ⟨p,big,prime,seen⟩ := unbounded_primes hs (B + (range (N+1)).sup s)
  let i := Nat.find seen
  have div : p ∣ s i := Nat.find_spec seen
  refine ⟨p,by omega,prime,i,?_,div,fun _ h => Nat.find_min seen h⟩
  by_contra! le
  have : p ≤ (range (N+1)).sup s := (Nat.le_of_dvd (hs.1.1 i) div).trans (le_sup (f := s) (mem_range.mpr (Nat.lt_succ_of_le le)))
  omega

lemma after_debut {s : ℕ → ℕ} (hs : IsLexEarliest s) {p i : ℕ} (hi : 0 < i)
    (hp : p.Prime) (big : 3 < p) (pi : p ∣ s i) (prior : ∀ a < i, ¬ p ∣ s a)
    (m : ℕ) (hm : 0 < m) (small : m < p) (low : m < s (i+3))
    (even : 2 ∣ m ∨ ¬ 2 ∣ s (i+2))
    (three : 3 ∣ m ∨ s i ≠ 2*p ∨ ¬ 3 ∣ s (i+2)) : ∃ j, s j = m := by
  obtain ⟨mid,last,-⟩ := fresh_run hs.1 hp pi (prior _ (by omega))
  suffices ∃ j < i+3, s j = m from this.imp fun _ h => h.2
  apply greedy hs (i+3) m (by omega) hm low
  intro q hq prev
  change q ∣ s (i+2) at prev
  by_cases eq : p = q
  · subst q
    exact iff_of_false (fun h => small.not_ge (Nat.le_of_dvd hm h))
      (fun h => h ⟨by omega,mid,pi⟩)
  have dv : q ∣ m := by
    rcases last_prime hs hi hp big pi prior hq prev eq with e|⟨e,h⟩
    · subst q; exact even.resolve_right (not_not.mpr prev)
    · subst q; exact three.resolve_right fun bad => bad.elim (fun g => g h.1) (fun g => g prev)
  exact iff_of_true dv (fun h => eq (through_run hs hi hp pi prior hq h.2.2 h.2.1 prev))

/-- Unconditional: every positive multiple of six occurs. -/
lemma multiples_of_six {s : ℕ → ℕ} (hs : IsLexEarliest s) (m : ℕ) (hm : 0 < m)
    (div : 6 ∣ m) : ∃ j, s j = m := by
  obtain ⟨N,hN⟩ := eventually_large hs.1 m
  obtain ⟨p,hp,prime,i,hi,pi,prior⟩ := late_debut hs N (m+3)
  exact after_debut hs (by omega) prime (by omega) pi prior m hm (by omega) (hN _ (by omega))
    (.inl (dvd_trans (by decide : 2 ∣ 6) div)) (.inl (dvd_trans (by decide : 3 ∣ 6) div))

/-- The exceptional debut is itself an opportunity for every power of two. -/
lemma powers_of_two {s : ℕ → ℕ} (hs : IsLexEarliest s) (k : ℕ) : ∃ j, s j = 2^(k+1) := by
  let m := 2^(k+1)
  have even : 2 ∣ m := dvd_pow_self _ (Nat.succ_ne_zero _)
  have pos : 0 < m := by unfold m; positivity
  obtain ⟨N,hN⟩ := eventually_large hs.1 m
  obtain ⟨p,hp,prime,i,hi,pi,prior⟩ := late_debut hs N (m+3)
  by_cases ex : s i = 2*p
  · suffices ∃ j < i, s j = m from this.imp fun _ h => h.2
    apply greedy hs i m (by omega) pos (by omega)
    intro q hq prev
    rw [← step_of_valid hs.1 i (by omega) q hq prev,ex]
    constructor
    · exact fun h => dvd_mul_of_dvd_left (hq.dvd_of_dvd_pow h) _
    · intro h
      rcases hq.dvd_mul.mp h with h|h
      · exact h.trans even
      · exact (prior (i-1) (by omega) (((Nat.prime_dvd_prime_iff_eq hq prime).mp h) ▸ prev)).elim
  · exact after_debut hs (by omega) prime (by omega) pi prior m pos (by omega)
      (hN _ (by omega)) (.inl even) (.inr (.inl ex))

lemma after_power {s : ℕ → ℕ} (hs : IsLexEarliest s) (m i k : ℕ) (hm : 0 < m)
    {r : ℕ} (hr : r.Prime) (power : s i = r^k) (high : m < s (i+1)) (agree : r ∣ m ↔ r ∣ s (i+1)) :
    ∃ j, s j = m := by
  suffices ∃ j < i+1, s j = m from this.imp fun _ h => h.2
  apply greedy hs _ _ (by omega) hm high
  intro q hq hd
  rw [← step_of_valid hs.1 _ (by omega) q hq hd]
  change q ∣ s i at hd
  rw [power] at hd
  rw [(Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow hd)]
  exact agree

/-- At least one whole parity class is covered. If the uncovered class
contains an even number, the other class and all multiples of three are
forced. -/
lemma even_hole {s : ℕ → ℕ} (hs : IsLexEarliest s) (e : ℕ) (he : 0 < e)
    (div : 2 ∣ e) (miss : ¬ ∃ j, s j = e) (m : ℕ) (hm : 0 < m)
    (condition : ¬ 2 ∣ m ∨ 3 ∣ m) : ∃ j, s j = m := by
  obtain ⟨N,hN⟩ := eventually_large hs.1 (max e m)
  rcases condition with odd|three
  · let k := (range (N+1)).sup s
    obtain ⟨i,hi⟩ := powers_of_two hs k
    have late : N < i := by
      by_contra! early
      have le : s i ≤ k := le_sup (f := s) (mem_range.mpr (by omega))
      have big := Nat.lt_two_pow_self (n := k+1)
      omega
    have gt := hN (i+1) (by omega)
    have next : ¬ 2 ∣ s (i+1) := fun h => miss
      (after_power hs e i _ he Nat.prime_two hi (by omega) (iff_of_true div h))
    exact after_power hs m i _ hm Nat.prime_two hi (by omega) (iff_of_false odd next)
  · obtain ⟨p,hp,prime,i,hi,pi,prior⟩ := late_debut hs N (max e m + 3)
    by_cases last : 3 ∣ s (i+2)
    · have odd := ((last_prime hs (by omega) prime (by omega) pi prior Nat.prime_three last
          (by omega)).resolve_left (by decide)).2.2
      exact after_debut hs (by omega) prime (by omega) pi prior m hm (by omega)
        (lt_of_le_of_lt (le_max_right _ _) (hN _ (by omega))) (.inr odd) (.inl three)
    · exact (miss (after_debut hs (by omega) prime (by omega) pi prior e he (by omega)
        (lt_of_le_of_lt (le_max_left _ _) (hN _ (by omega))) (.inl div) (.inr (.inr last)))).elim

/-- When a positive even number is absent, all omissions must have
identical prime support. Apply the power test to each odd prime, using
the unconditional coverage of odd numbers in this branch. -/
lemma aligned_holes {s : ℕ → ℕ} (hs : IsLexEarliest s) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (even : 2 ∣ m) (miss : ¬ ∃ j, s j = m) (miss' : ¬ ∃ j, s j = n)
    (r : ℕ) (hr : r.Prime) : r ∣ m ↔ r ∣ n := by
  by_cases two : r = 2
  · subst r
    exact iff_of_true even (Classical.byContradiction fun h =>
      miss' (even_hole hs m hm even miss n hn (.inl h)))
  obtain ⟨N,hN⟩ := eventually_large hs.1 (max m n)
  let k := (range (N+1)).sup s
  have odd : ¬ 2 ∣ r^(k+1) := fun h => two ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp
    (Nat.prime_two.dvd_of_dvd_pow h)).symm
  obtain ⟨i,hi⟩ := even_hole hs m hm even miss (r^(k+1)) (pow_pos hr.pos _) (.inl odd)
  have late : N < i := by
    by_contra! low
    have le : s i ≤ k := le_sup (f := s) (mem_range.mpr (by omega))
    have big := Nat.lt_pow_self (n := k+1) hr.one_lt
    omega
  have gt := hN (i+1) (by omega)
  have a : ¬ (r ∣ m ↔ r ∣ s (i+1)) := fun agree => miss (after_power hs m i _ hm hr hi (by omega) agree)
  have b : ¬ (r ∣ n ↔ r ∣ s (i+1)) := fun agree => miss' (after_power hs n i _ hn hr hi (by omega) agree)
  tauto

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338347.main := by
  intro terminal debut s hs m hm
  obtain ⟨N,hN⟩ := eventually_large hs.1 m
  by_cases even : 2 ∣ m
  · obtain ⟨p,hp,prime,i,pi,prior,notTwice⟩ := debut s hs (m+3+(range (N+1)).sup s)
    have late : N < i := by
      by_contra! early
      have le : p ≤ (range (N+1)).sup s := (Nat.le_of_dvd (hs.1.1 _) pi).trans
        (le_sup (f := s) (mem_range.mpr (by omega)))
      omega
    exact after_debut hs (by omega) prime (by omega) pi prior m hm (by omega)
      (hN _ (by omega)) (.inl even) (.inr (.inl notTwice))
  · obtain ⟨i,hi,⟨k,power⟩,odd⟩ := terminal s hs N
    exact after_power hs m i k hm Nat.prime_two power (hN _ (by omega)) (iff_of_false even odd)

end OMA.R_oeis_a338347_R2
