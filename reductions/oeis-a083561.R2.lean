import OMAStatements.S_oeis_a083561

/-!
# A083561 from two one-sided estimates for moments of the depth

Moussa El Najmi (@moussan), assisted by Codex. Source https://oeis.org/A083561.
Robert Israel's conjecture, statement by @Dugongue.

Let h(i) count the vertices on a maximizing path from i down to 1.
The estimates are only needed at powers of two. They give mean-square
concentration around 2i/3, allowing exceptions of zero density. Counting
exceptional ancestors controls a whole path starting at a good endpoint.
The final passage to all endpoints uses an unconditional proof of uniform
lag below the running maximum. In particular this reduction needs no
separate asymptotic law for long jumps. The converse theorem also shows
that the two moment bounds are necessary.

The lag argument follows the prime-transfer idea of @wzwzwz9394 (desk
note 2442520). The earlier reduction #335018 supplied the maximizing-path
framework, and #370101 contains the finite scheduling lemmas. This file
includes their proofs so that it depends only on the original statement.
-/

namespace OMA.R_oeis_a083561_R2

open OMA.S_oeis_a083561 Filter

/-- A lower bound for the mixed moment at dyadic cutoffs. -/
def H1 : Prop :=
  ∀ p h : ℕ → ℕ, (∀ i, 0 < i → p i < i ∧ i.Coprime (a (p i)) ∧ a i = i + a (p i)) →
    h 0 = 0 → (∀ i, 0 < i → h i = h (p i) + 1) →
    ∀ s : ℝ, 0 < s → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      let m : ℕ := 2^k
      (∑ i ∈ Finset.range (m+1), (4:ℝ)*(i:ℝ)^2) ≤
        (∑ i ∈ Finset.range (m+1), 6*(i:ℝ)*(h i:ℝ)) + s*(m:ℝ)^3

/-- A matching upper bound for the second moment, again only at powers of two. -/
def H2 : Prop :=
  ∀ p h : ℕ → ℕ, (∀ i, 0 < i → p i < i ∧ i.Coprime (a (p i)) ∧ a i = i + a (p i)) →
    h 0 = 0 → (∀ i, 0 < i → h i = h (p i) + 1) →
    ∀ s : ℝ, 0 < s → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      let m : ℕ := 2^k
      (∑ i ∈ Finset.range (m+1), (9:ℝ)*(h i:ℝ)^2) ≤
        (∑ i ∈ Finset.range (m+1), 4*(i:ℝ)^2) + s*(m:ℝ)^3


-- Credit: @moussan. Parent extraction and well-founded counts, #335018.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a083561.R1.lean
theorem occurs (n x : ℕ) : x ∈ seqRev n → ∃ i, 0 < i ∧ i ≤ n+1 ∧ a i = x := by
  induction n with
  | zero =>
    simp only [seqRev, List.mem_singleton]
    rintro rfl
    exact ⟨1, by decide, le_rfl, rfl⟩
  | succ n ih =>
    rw [seqRev, List.mem_cons]
    rintro (h | h)
    · exact ⟨n+2, by omega, le_rfl, h.symm⟩
    obtain ⟨i,hi,li,ai⟩ := ih h
    exact ⟨i,hi,by omega,ai⟩

theorem fold_source (l : List ℕ) (b : ℕ) :
    l.foldl max b = b ∨ l.foldl max b ∈ l := by
  induction l generalizing b with
  | nil => exact Or.inl rfl
  | cons x l ih =>
    rw [List.foldl_cons, List.mem_cons]
    rcases ih (max b x) with h | h
    · rw [h]
      rcases le_total b x with h' | h'
      · exact Or.inr (Or.inl (max_eq_right h'))
      · exact Or.inl (max_eq_left h')
    exact Or.inr (Or.inr h)

theorem fold_bound (l : List ℕ) (x b : ℕ) (hx : x ∈ l) : x ≤ l.foldl max b := by
  have start (s : List ℕ) (y : ℕ) : y ≤ s.foldl max y := by
    induction s generalizing y with
    | nil => exact le_rfl
    | cons z s ih => exact (le_max_left y z).trans (ih _)
  induction l generalizing b with
  | nil => simp at hx
  | cons y l ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact (le_max_right b x).trans (start l _)
    exact ih _ h

theorem parents : ∃ p : ℕ → ℕ, ∀ n, 0 < n →
    p n < n ∧ n.Coprime (a (p n)) ∧ a n = n + a (p n) := by
  have one (n : ℕ) : 1 ∈ seqRev n := by
    induction n with
    | zero => simp [seqRev]
    | succ n ih => exact List.mem_cons_of_mem _ ih
  have pick (i : ℕ) : ∃ k, 0 < i → k < i ∧ i.Coprime (a k) ∧ a i = i + a k := by
    match i with
    | 0 => exact ⟨0, by omega⟩
    | 1 => exact ⟨0, fun _ => ⟨by decide, Nat.coprime_one_left _, rfl⟩⟩
    | n+2 =>
      let l := (seqRev n).filter (fun v => Nat.Coprime (n+2) v)
      have b := fold_bound l 1 0 (List.mem_filter.mpr
        ⟨one n, decide_eq_true (Nat.coprime_one_right _)⟩)
      have mem := (fold_source l 0).resolve_left (by omega)
      obtain ⟨hx,hc⟩ := List.mem_filter.mp mem
      obtain ⟨k,_,lt,eq⟩ := occurs n _ hx
      refine ⟨k,fun _ => ⟨by omega, ?_, ?_⟩⟩
      · rw [eq]
        exact of_decide_eq_true hc
      · rw [eq]
        rfl
  exact ⟨fun i => (pick i).choose, fun i => (pick i).choose_spec⟩

theorem count_path (p w : ℕ → ℕ) (hp : ∀ n, 0 < n → p n < n) :
    ∃ f : ℕ → ℕ, f 0 = 0 ∧ ∀ n, 0 < n → f n = f (p n) + w n := by
  let F := fun (n : ℕ) (priorCount : ∀ j : ℕ, j < n → ℕ) =>
    if h : 0 < n then priorCount (p n) (hp n h) + w n else 0
  refine ⟨Nat.lt_wfRel.wf.fix (C := fun _ => ℕ) F, ?_, ?_⟩
  · rw [WellFounded.fix_eq]
    rfl
  intro n hn
  rw [WellFounded.fix_eq]
  exact dif_pos hn


-- Credit: @moussan. Transfer and finite schedules, #370101.
-- Source: https://github.com/moussan/open-math-agents/blob/eadfe26f28a766c7592ddc3bb3533cf02542d131/reductions/oeis-a083561.R1.H2.R1.lean
lemma history_contains {i : ℕ} (hi : 0 < i) (n : ℕ) (le : i ≤ n+1) :
    a i ∈ seqRev n := by
  induction n with
  | zero =>
    have : i = 1 := by omega
    subst i
    exact List.mem_singleton.mpr rfl
  | succ n ih =>
    rw [seqRev]
    by_cases e : i = n+2
    · subst i
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by omega))

lemma transfer_parent {i y : ℕ} (hi : 0 < i) (iy : i < y) (hy : y.Coprime (a i)) :
    ∃ j, 0 < j ∧ j < y ∧ a i ≤ a j ∧ y.Coprime (a j) ∧ a y = y + a j := by
  obtain ⟨n,eq⟩ := Nat.exists_eq_add_of_le (show 2 ≤ y by omega)
  have en : y = n+2 := by omega
  rw [en] at iy hy ⊢
  let L := (seqRev n).filter (fun v => Nat.Coprime (n+2) v)
  have hit : a i ∈ L := List.mem_filter.mpr
    ⟨history_contains hi n (by omega),decide_eq_true hy⟩
  have le := fold_bound L (a i) 0 hit
  have one : 1 ∈ L := List.mem_filter.mpr
    ⟨history_contains (i := 1) (by decide) n (by omega),
      decide_eq_true (Nat.coprime_one_right _)⟩
  have pos := fold_bound L 1 0 one
  obtain ⟨mem,cop⟩ := List.mem_filter.mp ((fold_source L 0).resolve_left (by omega))
  obtain ⟨j,hj,b,e⟩ := occurs n _ mem
  refine ⟨j,hj,by omega,?_,?_,?_⟩
  · rwa [e]
  · rw [e]
    exact of_decide_eq_true cop
  · rw [e]
    rfl

/-- At y we can keep the maximizing parent or move to y itself.
At least one avoids p, and both avoid every prime dividing Q. -/
lemma prime_transfer {i y Q p : ℕ} (hi : 0 < i) (iy : i < y) (hy : y.Coprime (a i))
    (qy : Q ∣ y) (hp : p.Prime) (py : ¬p ∣ y) :
    ∃ j, 0 < j ∧ j ≤ y ∧ a i ≤ a j ∧ (Q*p).Coprime (a j) := by
  obtain ⟨j,hj,jy,le,cop,eq⟩ := transfer_parent hi iy hy
  by_cases pj : p ∣ a j
  · have cp : p.Coprime (a y) := by
      rw [eq,Nat.add_comm,Nat.coprime_add_iff_right pj]
      exact hp.coprime_iff_not_dvd.mpr py
    have cy : y.Coprime (a y) := by rw [eq,Nat.coprime_self_add_right]; exact cop
    exact ⟨y,by omega,le_rfl,by omega,(cy.of_dvd_left qy).mul_left cp⟩
  · exact ⟨j,hj,jy.le,le,(cop.of_dvd_left qy).mul_left (hp.coprime_iff_not_dvd.mpr pj)⟩

/-- Unwind a finite backward schedule. Every prime in the target index
must be covered by the transfer product, with no requirement on exponents. -/
lemma schedule_transfer (t : ℕ → ℕ) (k : ℕ)
    (step : ∀ j < k, t (j+1) < t j ∧ ∃ Q p : ℕ, Q ∣ t (j+1) ∧ p.Prime ∧
      ¬p ∣ t (j+1) ∧ ∀ q : ℕ, q.Prime → q ∣ t j → q ∣ Q*p)
    {i : ℕ} (hi : 0 < i) (it : i < t k) (ci : (t k).Coprime (a i)) :
    ∃ j, 0 < j ∧ j < t 0 ∧ a i ≤ a j ∧ (t 0).Coprime (a j) := by
  induction k generalizing i with
  | zero => exact ⟨i,hi,it,le_rfl,ci⟩
  | succ k ih =>
    obtain ⟨lt,Q,p,qy,hp,py,hcover⟩ := step k (by omega)
    obtain ⟨v,hv,vy,av,cv⟩ := prime_transfer hi it ci qy hp py
    have c : (t k).Coprime (a v) := by
      by_contra nc
      obtain ⟨q,hq,qt,qa⟩ := Nat.Prime.not_coprime_iff_dvd.mp nc
      exact hq.ne_one (Nat.eq_one_of_dvd_coprimes cv (hcover q hq qt) qa)
    obtain ⟨j,hj,jt,aj,cj⟩ :=
      ih (fun u hu => step u (by omega)) hv (vy.trans_lt lt) c
    exact ⟨j,hj,jt,av.trans aj,cj⟩

/-- Process an initial set of primes. Each consumes at most D*H time
when blocks of length H allow us to avoid all factors in the test. -/
lemma initial_transfer (S : Finset ℕ) (v D H : ℕ)
    (pos : 0 < D) (pr : ∀ p ∈ S, Nat.Prime p) (pd : (∏ p ∈ S, p) ∣ D)
    (avoid : ∀ p ∈ S, ∀ j : ℕ, 0 < j → j ≤ v + S.card * (D*H) → ∀ b : ℕ,
      ∃ z : ℕ, b < z ∧ z ≤ b+H ∧ z.Coprime (a j * p))
    {i : ℕ} (hi : 0 < i) (iv : i ≤ v) :
    ∃ j, 0 < j ∧ j ≤ v + S.card * (D*H) ∧ a i ≤ a j ∧ (∏ p ∈ S, p).Coprime (a j) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨i,hi,by omega,le_rfl,by simp⟩
  | @insert p S out ih =>
    let Q := ∏ q ∈ S, q
    have hp := pr p (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert out] at pd ⊢
    rw [Finset.card_insert_of_notMem out, Nat.succ_mul] at avoid ⊢
    have qd : Q ∣ D := dvd_trans (dvd_mul_left Q p) pd
    obtain ⟨j,hj,jt,aj,cq⟩ := ih (fun q hq => pr q (Finset.mem_insert_of_mem hq)) qd
      (fun q hq l hl le => avoid q (Finset.mem_insert_of_mem hq) l hl (by omega))
    have qp : 0 < Q := Nat.pos_of_dvd_of_pos qd pos
    obtain ⟨z,zl,zu,cz⟩ := avoid p (Finset.mem_insert_self _ _) j hj (by omega) (j/Q)
    have jl : j < Q*z := (Nat.div_lt_iff_lt_mul qp).mp zl |>.trans_eq (Nat.mul_comm _ _)
    have cv : (Q*z).Coprime (a j) :=
      cq.mul_left (cz.of_dvd_right (dvd_mul_right _ _))
    have pc : p.Coprime Q := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hp (pr q (Finset.mem_insert_of_mem hq))).mpr
        (by rintro rfl; exact out hq)
    have pz : p.Coprime z := (cz.of_dvd_right (dvd_mul_left _ _)).symm
    obtain ⟨u,hu,ul,au,cu⟩ := prime_transfer hj jl cv (dvd_mul_right Q z)
      hp (hp.coprime_iff_not_dvd.mp (pc.mul_right pz))
    have ybound : Q*z ≤ j+D*H := by
      apply (Nat.mul_le_mul_left Q zu).trans
      rw [Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_div_le _ _) (Nat.mul_le_mul_right _ (Nat.le_of_dvd pos qd))
    refine ⟨u,hu,by omega,aj.trans au,?_⟩
    rw [Nat.mul_comm p]
    exact cu

/-- Finite lag estimate. All remaining input is an avoidance bound and
a descending schedule of indices satisfying local conditions. -/
lemma schedule_lag (M : ℕ → ℕ) (mz : M 0 = 0)
    (ms : ∀ j, M (j+1) = max (M j) (a (j+1)))
    (t : ℕ → ℕ) (k v D H : ℕ) (S : Finset ℕ)
    (hv : 0 < v) (pos : 0 < D) (pr : ∀ p ∈ S, Nat.Prime p)
    (pd : (∏ p ∈ S, p) ∣ D)
    (cover : ∀ q : ℕ, q.Prime → q ∣ t k → q ∈ S)
    (room : v + S.card * (D*H) < t k)
    (avoid : ∀ p ∈ S, ∀ j : ℕ, 0 < j → j ≤ v + S.card * (D*H) → ∀ b : ℕ,
      ∃ z : ℕ, b < z ∧ z ≤ b+H ∧ z.Coprime (a j * p))
    (step : ∀ j < k, t (j+1) < t j ∧ ∃ Q p : ℕ, Q ∣ t (j+1) ∧ p.Prime ∧
      ¬p ∣ t (j+1) ∧ ∀ q : ℕ, q.Prime → q ∣ t j → q ∣ Q*p) :
    M (t 0) ≤ a (t 0) + (t 0 - v) * t 0 := by
  have mon : Monotone M := monotone_nat_of_le_succ fun u => by rw [ms]; exact le_max_left _ _
  have le (u : ℕ) : a u ≤ M u := by
    cases u with
    | zero => rw [a]; omega
    | succ u => rw [ms]; exact le_max_right _ _
  have hit (u : ℕ) (hu : 0 < u) : ∃ i, 0 < i ∧ i ≤ u ∧ M u = a i := by
    induction u with
    | zero => omega
    | succ u ih =>
      by_cases c : M u ≤ a (u+1)
      · exact ⟨u+1,by omega,le_rfl,by rw [ms,max_eq_right c]⟩
      obtain ⟨i,hi,iu,e⟩ := ih (by by_contra! h; rw [show u = 0 by omega,mz] at c; omega)
      exact ⟨i,hi,by omega,by rw [ms,max_eq_left (by omega),e]⟩
  obtain ⟨i,hi,iv,ei⟩ := hit v hv
  obtain ⟨j,hj,jt,aj,cp⟩ := initial_transfer S v D H pos pr pd avoid hi iv
  have cj : (t k).Coprime (a j) := by
    by_contra nc
    obtain ⟨q,hq,qt,qa⟩ := Nat.Prime.not_coprime_iff_dvd.mp nc
    have qd : q ∣ ∏ p ∈ S, p := Finset.dvd_prod_of_mem (fun p => p) (cover q hq qt)
    exact hq.ne_one (Nat.eq_one_of_dvd_coprimes cp qd qa)
  obtain ⟨u,hu,ut,au,cu⟩ := schedule_transfer t k step hj (jt.trans_lt room) cj
  obtain ⟨w,_,_,aw,_,eq⟩ := transfer_parent hu ut cu
  have base : M v ≤ a (t 0) := by omega
  obtain ⟨p,hp⟩ := parents
  have rise (r : ℕ) (hr : r ≤ t 0) : M r ≤ a (t 0) + (r-v) * t 0 := by
    induction r with
    | zero => rw [mz]; omega
    | succ r ih =>
      by_cases b : r+1 ≤ v
      · have := mon b
        omega
      obtain ⟨lt,_,e⟩ := hp (r+1) (by omega)
      have sub := (le _).trans (mon (Nat.le_of_lt_succ lt))
      specialize ih (by omega)
      rw [ms,show r+1-v = (r-v)+1 by omega,Nat.succ_mul]
      omega
  exact rise _ le_rfl

/-- A uniform upper bound on the number of distinct prime factors of every
positive integer up to n³. The power budget is available for each fixed K. -/
theorem parameters (K : ℕ) (hk : 2 ≤ K) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ R : ℕ, 4*K ≤ R ∧ 2^(2048*K*R) ≤ n ∧
      (∀ u : ℕ, 0 < u → u ≤ n^3 → u.primeFactors.card ≤ R) := by
  let B : ℕ := 2^(2048*K)
  have hb : 1 < B := Nat.one_lt_pow (by omega : 2048*K ≠ 0) (by decide : 1 < (2 : ℕ))
  let T := B^12
  let L := 2*T+2+4*K
  refine ⟨B^L, fun n hn => ?_⟩
  have nz : n ≠ 0 := (lt_of_lt_of_le (pow_pos (by omega : 0 < B) L) hn).ne'
  let R := Nat.log B n
  have lr : 2*T+2+4*K ≤ R := Nat.le_log_of_pow_le hb hn
  refine ⟨R, by omega, ?_, fun u hu un => ?_⟩
  · rw [pow_mul]
    exact Nat.pow_log_le_self B nz
  let s := u.primeFactors.filter (fun p => p < T)
  let t := u.primeFactors.filter (fun p => ¬ p < T)
  have parts : s.card + t.card = u.primeFactors.card :=
    Finset.card_filter_add_card_filter_not (s := u.primeFactors) (fun p => p < T)
  have small : s.card ≤ T := by
    have h : s ⊆ Finset.range T :=
      fun _ hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    exact (Finset.card_le_card h).trans_eq (Finset.card_range T)
  have prod : T^t.card ≤ u := by
    calc
      T^t.card = ∏ _p ∈ t, T := (Finset.prod_const (s := t) T).symm
      _ ≤ ∏ p ∈ t, p := Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        (fun _ hp => le_of_not_gt (Finset.mem_filter.mp hp).2)
      _ ≤ u := Nat.le_of_dvd hu
        ((Finset.prod_dvd_prod_of_subset t u.primeFactors (fun p => p)
          (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd u))
  have top : n < B^(R+1) := Nat.lt_pow_of_log_lt hb (Nat.lt_succ_self R)
  have g : B^(12*t.card) < B^((R+1)*3) := by
    rw [pow_mul, pow_mul B (R+1)]
    exact lt_of_le_of_lt (prod.trans un) (Nat.pow_lt_pow_left top (by decide))
  have large : 12*t.card < (R+1)*3 := by
    by_contra! bad
    exact (not_le.mpr g) (Nat.pow_le_pow_right (by omega : 0 < B) bad)
  omega


open Finset

/-- Split the sifted interval by multiples of a new prime. -/
lemma avoid_split (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (p b c : ℕ) (hp : p.Prime) (out : p ∉ S) :
    ((Ioc (b/p) (c/p)).filter fun x => ∀ q ∈ S, ¬ q ∣ x).card +
      ((Ioc b c).filter fun x => ∀ q ∈ insert p S, ¬ q ∣ x).card =
    ((Ioc b c).filter fun x => ∀ q ∈ S, ¬ q ∣ x).card := by
  let T := (Ioc b c).filter fun x => ∀ q ∈ S, ¬ q ∣ x
  have hmul :
      ((Ioc (b/p) (c/p)).filter fun x => ∀ q ∈ S, ¬ q ∣ x).card =
      (T.filter fun x => p ∣ x).card := by
    refine card_bij (fun x _ => x*p) ?_ ?_ ?_
    · intro x hx
      obtain ⟨h,havoid⟩ := mem_filter.mp hx
      obtain ⟨hb,hc⟩ := mem_Ioc.mp h
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨
        (Nat.div_lt_iff_lt_mul hp.pos).mp hb, (Nat.le_div_iff_mul_le hp.pos).mp hc⟩, ?_⟩,
        dvd_mul_left p x⟩
      intro q hq hd
      rcases (hS q hq).dvd_mul.mp hd with hm|hm
      · exact havoid q hq hm
      exact out ((Nat.prime_dvd_prime_iff_eq (hS q hq) hp).mp hm ▸ hq)
    · intro x _ y _ h
      exact mul_right_cancel₀ hp.ne_zero h
    · intro y hy
      obtain ⟨h,hd⟩ := mem_filter.mp hy
      obtain ⟨h,havoid⟩ := mem_filter.mp h
      obtain ⟨hb,hc⟩ := mem_Ioc.mp h
      have eq := Nat.div_mul_cancel hd
      refine ⟨y/p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨
        (Nat.div_lt_iff_lt_mul hp.pos).mpr (by rwa [eq]),
        (Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [eq])⟩, ?_⟩,eq⟩
      intro q hq hdq
      exact havoid q hq (eq ▸ dvd_mul_of_dvd_left hdq p)
  have hfree : ((Ioc b c).filter fun x => ∀ q ∈ insert p S, ¬ q ∣ x) =
      T.filter fun x => ¬ p ∣ x := by
    ext x
    simp [T, and_comm, and_left_comm, and_assoc]
  rw [hmul, hfree]
  exact card_filter_add_card_filter_not _

lemma avoid_div_error (p b c : ℕ) (hp : 0 < p) :
    |((c : ℝ) - b) / p - ((↑(c/p) : ℝ) - ↑(b/p))| ≤ 1 := by
  have pp : 0 < (p : ℝ) := by exact_mod_cast hp
  have h (x : ℕ) : (↑(x/p) : ℝ) ≤ (x : ℝ)/p ∧ (x : ℝ)/p ≤ ↑(x/p) + 1 := by
    constructor
    · apply (le_div_iff₀ pp).mpr
      exact_mod_cast (Nat.le_div_iff_mul_le hp).mp (le_refl (x/p))
    · apply (div_le_iff₀ pp).mpr
      exact_mod_cast Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (x/p)))
  rw [sub_div]
  exact abs_le.mpr ⟨by linarith [(h c).1,(h b).2],by linarith [(h c).2,(h b).1]⟩

lemma avoid_discrepancy (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ 1 ∧ 1 ≤ 2^S.card * δ ∧
      ∀ b c : ℕ, b ≤ c →
      |(((Ioc b c).filter fun x => ∀ q ∈ S, ¬ q ∣ x).card : ℝ) - ((c : ℝ) - b)*δ| ≤
      2^S.card - 1 := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1,by norm_num,le_rfl,by simp,?_⟩
    intro b c bc
    simp [Nat.card_Ioc, Nat.cast_sub bc]
  | @insert p S hnot ih =>
    have hp := hS p (mem_insert_self p S)
    have hs : ∀ q ∈ S, Nat.Prime q := fun q hq => hS q (mem_insert_of_mem hq)
    obtain ⟨δ,hd,hu,hl,hh⟩ := ih hs
    have pp : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have pos : 0 < (p:ℝ) := by linarith
    have half : 1/2 ≤ (1:ℝ)-1/p := by
      have : (1:ℝ)/p ≤ 1/2 := by rw [div_le_iff₀ pos]; linarith
      linarith
    refine ⟨δ*(1-1/p), mul_nonneg hd (by linarith), ?_, ?_, ?_⟩
    · exact (mul_le_of_le_one_right hd (sub_le_self _ (by positivity))).trans hu
    · rw [card_insert_of_notMem hnot, pow_succ]
      have h := mul_le_mul_of_nonneg_left half (show (0:ℝ) ≤ 2^S.card * 2 * δ by positivity)
      linarith only [h, hl]
    intro b c bc
    rw [card_insert_of_notMem hnot, pow_succ]
    have h1 := abs_le.mp (hh b c bc)
    have h2 := abs_le.mp (hh (b/p) (c/p) (Nat.div_le_div_right bc))
    have sp := congrArg Nat.cast (avoid_split S hs p b c hp hnot) (α := ℕ) (β := ℝ)
    rw [Nat.cast_add] at sp
    have e := abs_le.mp (avoid_div_error p b c hp.pos)
    have lo := mul_le_mul_of_nonneg_right e.1 hd
    have hi := mul_le_mul_of_nonneg_right e.2 hd
    simp only [div_eq_mul_inv] at lo hi ⊢
    exact abs_le.mpr ⟨by linarith only [sp,h1.1,h2.2,lo,hu],
      by linarith only [sp,h1.2,h2.1,hi,hu]⟩

/-- Every interval of 4^R consecutive integers contains a number coprime to u. -/
theorem avoid (u R b : ℕ) (hu : 0 < u) (hc : u.primeFactors.card ≤ R) :
    ∃ z : ℕ, b < z ∧ z ≤ b + 4^R ∧ z.Coprime u := by
  obtain ⟨δ,hd,_,hl,hh⟩ := avoid_discrepancy u.primeFactors
    (fun _ h => Nat.prime_of_mem_primeFactors h)
  have h := (abs_le.mp (hh b (b+4^R) (Nat.le_add_right _ _))).1
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,add_sub_cancel_left] at h
  have large : (2:ℝ)^u.primeFactors.card ≤ 4^R * δ := by
    have h0 : (2:ℝ)^u.primeFactors.card * (2^u.primeFactors.card * δ) ≤ 4^R * δ := by
      rw [← mul_assoc,← mul_pow,show (2:ℝ)*2=4 by norm_num]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hc) hd
    exact (le_mul_of_one_le_right (by positivity) hl).trans h0
  have hpos : 0 < ((Ioc b (b+4^R)).filter fun z => ∀ p ∈ u.primeFactors, ¬ p ∣ z).card := by
    apply Nat.cast_pos (α := ℝ) |>.mp
    linarith only [h,large]
  obtain ⟨z,hz⟩ := Finset.card_pos.mp hpos
  obtain ⟨hz,hs⟩ := Finset.mem_filter.mp hz
  obtain ⟨hb,hc'⟩ := Finset.mem_Ioc.mp hz
  refine ⟨z,hb,hc',Nat.Coprime.symm (Nat.coprime_of_dvd ?_)⟩
  intro p hp hdv
  exact hs p (Nat.mem_primeFactors.mpr ⟨hp,hdv,hu.ne'⟩)



/-- If all prime divisors are small, their product is bounded by a primorial. -/
lemma pick (t B : ℕ) (big : 4^B < ∏ p ∈ t.primeFactors, p) :
    ∃ p ∈ t.primeFactors, B < p := by
  by_contra! h
  have hs : t.primeFactors ⊆ (primorial B).primeFactors := by
    rw [primeFactors_primorial]
    exact fun p hp => Nat.mem_primesLE.mpr ⟨h p hp,Nat.prime_of_mem_primeFactors hp⟩
  exact big.not_ge ((Nat.le_of_dvd (primorial_pos B)
    ((Nat.prod_primeFactors_dvd_iff (primorial_ne_zero B)).mpr hs)).trans
    (primorial_le_four_pow B))

/-- Remove one large prime from a target time t, rounding down on a dyadic
grid. The radical at least halves at a time cost at most 8t/p. -/
lemma descend (t p : ℕ) (pm : p ∈ t.primeFactors) (large : 8 < p) :
    ∃ y Q : ℕ, 0 < y ∧ y < t ∧ (t-y)*p ≤ 8*t ∧
      2 * (∏ q ∈ y.primeFactors, q) ≤ ∏ q ∈ t.primeFactors, q ∧
      Q ∣ y ∧ ¬p ∣ y ∧ ∀ q : ℕ, q.Prime → q ∣ t → q ∣ Q*p := by
  obtain ⟨hp,_,tn⟩ := Nat.mem_primeFactors.mp pm
  let Q := ∏ q ∈ t.primeFactors.erase p, q
  have Qp : Q*p = ∏ q ∈ t.primeFactors, q :=
    Finset.prod_erase_mul _ (fun q => q) pm
  have qp : 0 < Q := Finset.prod_pos fun _ h =>
    Nat.pos_of_mem_primeFactors (Finset.mem_of_mem_erase h)
  have pq : ¬p ∣ Q := by
    have c : p.Coprime Q := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hp (Nat.prime_of_mem_primeFactors
        (Finset.mem_of_mem_erase hq))).mpr (Finset.ne_of_mem_erase hq).symm
    exact hp.coprime_iff_not_dvd.mp c
  obtain ⟨h,th⟩ : Q*p ∣ t := Qp.symm ▸ Nat.prod_primeFactors_dvd t
  have ph : 0 < h := Nat.pos_of_dvd_of_pos (dvd_mul_left h (Q*p)) (by omega)
  let e := Nat.log 2 h + 3
  let d := 2^e
  have dlo : 4*h < d := by
    have a := Nat.lt_pow_succ_log_self (by decide : 1 < 2) h
    rw [pow_succ] at a
    unfold d e
    rw [pow_add]
    omega
  have dhi : d ≤ 8*h := by
    have a := Nat.pow_log_le_self 2 ph.ne'
    unfold d e
    rw [pow_add]
    omega
  have dp : 0 < d := by omega
  let b := (p*h - 1) / d
  have db : d*b < p*h := by
    have a : d*b ≤ p*h - 1 := Nat.mul_div_le _ _
    have : 0 < p*h := by positivity
    omega
  have near : p*h ≤ d*b + d := by
    have a := Nat.mod_add_div (p*h - 1) d
    have l := Nat.mod_lt (p*h - 1) dp
    unfold b
    omega
  have bp : 0 < b := by
    have dd := (Nat.mul_lt_mul_right ph).mpr large
    by_cases hb : b = 0
    · rw [hb,mul_zero] at near
      omega
    exact Nat.pos_of_ne_zero hb
  have pb : 4*b < p := by
    apply (Nat.mul_lt_mul_right ph).mp
    calc
      _ = 4*h*b := by ring
      _ ≤ d*b := Nat.mul_le_mul_right _ dlo.le
      _ < _ := db
  let y := Q*(d*b)
  have yp : 0 < y := by unfold y; positivity
  have yt : y < t := by rw [th,mul_assoc]; exact (Nat.mul_lt_mul_left qp).mpr db
  refine ⟨y,Q,yp,yt,?_,?_,dvd_mul_right _ _,?_,?_⟩
  · have le : t ≤ y + Q*d := by
      rw [th,mul_assoc]
      exact (Nat.mul_le_mul_left Q near).trans_eq (Nat.mul_add _ _ _)
    calc
      (t-y)*p ≤ Q*d*p := Nat.mul_le_mul_right _ (by omega)
      _ ≤ Q*(8*h)*p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ dhi)
      _ = 8*t := by rw [th]; ring
  · have pos : 0 < Q*(2*b) := by positivity
    have sub : y.primeFactors ⊆ (Q*(2*b)).primeFactors := by
      intro q hq
      obtain ⟨hq,dq,_⟩ := Nat.mem_primeFactors.mp hq
      apply hq.mem_primeFactors _ pos.ne'
      rcases hq.dvd_mul.mp dq with hq'|hq'
      · exact dvd_mul_of_dvd_left hq' _
      refine dvd_mul_of_dvd_right ?_ Q
      rcases hq.dvd_mul.mp hq' with h|h
      · exact dvd_mul_of_dvd_left (hq.dvd_of_dvd_pow h) _
      exact dvd_mul_of_dvd_right h _
    have le := Nat.le_of_dvd pos ((Nat.prod_primeFactors_dvd_iff pos.ne').mpr sub)
    calc
      _ ≤ 2 * (Q*(2*b)) := Nat.mul_le_mul_left _ le
      _ = Q*(4*b) := by ring
      _ ≤ Q*p := Nat.mul_le_mul_left _ pb.le
      _ = _ := Qp
  · intro div
    rcases hp.dvd_mul.mp div with h|h
    · exact pq h
    rcases hp.dvd_mul.mp h with h|h
    · have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h)
      omega
    have := Nat.le_of_dvd bp h
    omega
  · intro q hq dq
    rw [Qp]
    exact Finset.dvd_prod_of_mem (fun i => i) (hq.mem_primeFactors dq tn)

/-- Repeatedly descend until the radical is small enough for the forward
construction. The output includes a bound on the total length of the schedule. -/
lemma plan (n B L : ℕ) (b : 8 ≤ B) (budget : 4^B * 2^L ≤ n)
    (l x : ℕ) (pos : 0 < x) (xn : x ≤ n)
    (room : (∏ p ∈ x.primeFactors, p) * 2^L ≤ n * 2^l) :
    ∃ (t : ℕ → ℕ) (k : ℕ), t 0 = x ∧ 0 < t k ∧ t k ≤ x ∧
      (x-t k)*B ≤ l*(8*n) ∧ (∏ p ∈ (t k).primeFactors, p) * 2^L ≤ n ∧
      ∀ j < k, t (j+1) < t j ∧ ∃ Q p : ℕ, Q ∣ t (j+1) ∧ p.Prime ∧
        ¬p ∣ t (j+1) ∧ ∀ q : ℕ, q.Prime → q ∣ t j → q ∣ Q*p := by
  induction l generalizing x with
  | zero =>
    rw [pow_zero,mul_one] at room
    exact ⟨fun _ => x,0,rfl,pos,le_rfl,by simp,room,fun j hj => by omega⟩
  | succ l ih =>
    by_cases done : (∏ p ∈ x.primeFactors, p) * 2^L ≤ n
    · exact ⟨fun _ => x,0,rfl,pos,le_rfl,by simp,done,fun j hj => by omega⟩
    have big : 4^B < ∏ p ∈ x.primeFactors, p :=
      (Nat.mul_lt_mul_right (show 0 < 2^L by positivity)).mp
        (lt_of_le_of_lt budget (lt_of_not_ge done))
    obtain ⟨p,pm,hp⟩ := pick x B big
    obtain ⟨y,Q,py,yx,cost,shrink,qy,pny,cover⟩ := descend x p pm (b.trans_lt hp)
    have small : (∏ q ∈ y.primeFactors, q) * 2^L ≤ n * 2^l := by
      refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 2)
      rw [← mul_assoc]
      apply (Nat.mul_le_mul_right _ shrink).trans
      rw [pow_succ] at room
      exact room.trans_eq (by ring)
    obtain ⟨s,k,s0,ps,sk,delay,rad,step⟩ := ih y py (yx.le.trans xn) small
    let t : ℕ → ℕ := fun i => Nat.casesOn i x s
    have e (j : ℕ) : t (j+1) = s j := by rfl
    refine ⟨t,k+1,rfl,?_,?_,?_,?_,?_⟩
    · exact ps
    · exact sk.trans yx.le
    · rw [e,show x-s k = (x-y)+(y-s k) by omega, add_mul,Nat.succ_mul]
      have first := (Nat.mul_le_mul_left (x-y) hp.le).trans
        (cost.trans (Nat.mul_le_mul_left 8 xn))
      omega
    · exact rad
    · intro j hj
      cases j with
      | zero =>
        rw [e,s0]
        exact ⟨yx,Q,p,qy,Nat.prime_of_mem_primeFactors pm,pny,cover⟩
      | succ j => exact step j (by omega)

/-- The two constructions together consume at most n/K indices. -/
lemma allowance (K R n y D c : ℕ)
    (hk : 2 ≤ K) (hR : 4*K ≤ R) (dp : 0 < D) (cc : c ≤ R)
    (yn : y ≤ n) (delay : (n-y)*(512*K*R) ≤ (4*R)*(8*n))
    (small : D*2^(4*R) ≤ n) :
    ∃ v : ℕ, 0 < v ∧ v + c*(D*4^R) < y ∧ (n-v)*K ≤ n := by
  have rp : 0 < R := by omega
  have back : (n-y)*K*16 ≤ n := by
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < 32*R by positivity)
    calc
      _ = (n-y)*(512*K*R) := by ring
      _ ≤ _ := delay
      _ = n*(32*R) := by ring
  have pw : R*R ≤ 4^R := by
    have a := (Nat.lt_two_pow_self (n := R)).le
    apply (Nat.mul_le_mul a a).trans
    rw [← pow_two,← pow_mul,mul_comm R,pow_mul]
    norm_num
  have fwd : R*(D*4^R)*K*4 ≤ n := by
    have le := (Nat.mul_le_mul_left R hR).trans pw
    calc
      _ = D * (4^R * (R*(4*K))) := by ring
      _ ≤ D * (4^R * 4^R) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le)
      _ = D * 2^(4*R) := by
        rw [← pow_two,← pow_mul,show 4*R = 2*(R*2) by ring,pow_mul 2 2]
        norm_num
      _ ≤ _ := small
  have nlarge : 4*K ≤ n := by
    have le : 1 ≤ R*(D*4^R) := show 0 < R*(D*4^R) by positivity
    have := Nat.mul_le_mul_right 4 (Nat.mul_le_mul_right K le)
    rw [one_mul] at this
    omega
  let w := R*(D*4^R)
  have both : (n-y + w + 1)*K ≤ n := by
    rw [add_mul,add_mul,one_mul]
    unfold w
    omega
  have low := Nat.mul_le_mul_left (n-y+w+1) hk
  have fit : w+1 < y := by omega
  refine ⟨y-(w+1),by omega,?_,?_⟩
  · have a : c*(D*4^R) ≤ w := Nat.mul_le_mul_right _ cc
    omega
  · rw [show n-(y-(w+1)) = n-y+w+1 by omega]
    exact both


/-- The avoidance argument will only be applied to numbers at most n³. -/
lemma height (j : ℕ) : a j ≤ j^2 := by
  obtain ⟨p,hp⟩ := parents
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases j0 : j = 0
    · simp [j0,a]
    obtain ⟨pj,_,eq⟩ := hp j (Nat.pos_of_ne_zero j0)
    have sq := Nat.pow_le_pow_left (show p j+1 ≤ j by omega) 2
    have h := ih (p j) pj
    rw [eq]
    nlinarith

/-- An integer form of the uniform lag estimate, with no asymptotic
assumptions on the sequence or on the maximizing predecessors. -/
theorem lag_nat (M : ℕ → ℕ) (mz : M 0 = 0)
    (ms : ∀ j, M (j+1) = max (M j) (a (j+1))) (K : ℕ) (hk : 2 ≤ K) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (M n)*K ≤ a n*K + n^2 := by
  obtain ⟨N,hN⟩ := parameters K hk
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨R,hr,large,few⟩ := hN n hn
  have np : 0 < n := lt_of_lt_of_le (by positivity) large
  have kr : R ≤ K*R := Nat.le_mul_of_pos_left R (by omega)
  have budget : 4^(512*K*R) * 2^(4*R) ≤ n := by
    rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul, ← pow_add]
    apply le_trans _ large
    apply Nat.pow_le_pow_right (by decide)
    simp only [mul_assoc]
    omega
  have b : 8 ≤ 512*K*R := by rw [mul_assoc]; omega
  have init := Nat.le_of_dvd np (Nat.prod_primeFactors_dvd n)
  obtain ⟨t,k,t0,pt,tn,delay,small,steps⟩ :=
    plan n (512*K*R) (4*R) b budget (4*R) n np le_rfl (Nat.mul_le_mul_right _ init)
  let S := (t k).primeFactors
  let D := ∏ p ∈ S, p
  have pos : 0 < D := Finset.prod_pos fun _ h => Nat.pos_of_mem_primeFactors h
  have cc : S.card ≤ R := few (t k) pt (tn.trans (Nat.le_self_pow (by decide) n))
  obtain ⟨v,hv,room,cost⟩ := allowance K R n (t k) D S.card hk hr pos cc tn delay small
  have av (p : ℕ) (pm : p ∈ S) (j : ℕ) (pj : 0 < j) (hj : j ≤ v + S.card * (D*4^R))
      (x : ℕ) : ∃ z : ℕ, x < z ∧ z ≤ x + 4^R ∧ z.Coprime (a j * p) := by
    have pn := (Nat.le_of_mem_primeFactors pm).trans tn
    have jn : j ≤ n := hj.trans (room.le.trans tn)
    have maxa := (height j).trans (Nat.pow_le_pow_left jn 2)
    have lim : a j * p ≤ n^3 :=
      (Nat.mul_le_mul maxa pn).trans_eq (pow_succ n 2).symm
    obtain ⟨q,hq⟩ := parents
    have eq := (hq j pj).2.2
    have ap : 0 < a j := by omega
    have pp := Nat.pos_of_mem_primeFactors pm
    have pp' := Nat.mul_pos ap pp
    exact avoid _ R x pp' (few _ pp' lim)
  have bound := schedule_lag M mz ms t k v D (4^R) S hv pos
    (fun _ h => Nat.prime_of_mem_primeFactors h) dvd_rfl
    (fun _ hq dq => hq.mem_primeFactors dq pt.ne') room av steps
  rw [t0] at bound
  calc
    _ ≤ (a n + (n-v)*n)*K := Nat.mul_le_mul_right _ bound
    _ = a n*K + ((n-v)*K)*n := by ring
    _ ≤ a n*K + n^2 := by rw [pow_two]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ cost) _

/-- The mixed moment and the second moment control the number of
depths which deviate from the reference line on the scale of the endpoint. -/
lemma bad_count (h : ℕ → ℕ) (n : ℕ) (r : ℝ) (hr : 0 < r) (hn : 0 < n)
    (lo : (∑ i ∈ Finset.range (n+1), (4:ℝ)*(i:ℝ)^2) ≤
      (∑ i ∈ Finset.range (n+1), 6*(i:ℝ)*(h i:ℝ)) + r^3*(n:ℝ)^3/4)
    (hi : (∑ i ∈ Finset.range (n+1), (9:ℝ)*(h i:ℝ)^2) ≤
      (∑ i ∈ Finset.range (n+1), 4*(i:ℝ)^2) + r^3*(n:ℝ)^3/2) :
    (((Finset.range (n+1)).filter
      (fun i => r*(n:ℝ) < |3*(h i:ℝ)-2*(i:ℝ)|)).card:ℝ) ≤ r*(n:ℝ) := by
  let I := Finset.range (n+1)
  let B := I.filter (fun i => r*(n:ℝ) < |3*(h i:ℝ)-2*(i:ℝ)|)
  let d (i : ℕ) := 3*(h i:ℝ)-2*(i:ℝ)
  have energy : (∑ i ∈ I, (d i)^2) ≤ r^3*(n:ℝ)^3 := by
    have eq : (∑ i ∈ I, (d i)^2) = (∑ i ∈ I, (9:ℝ)*(h i:ℝ)^2) -
        2 * (∑ i ∈ I, 6*(i:ℝ)*(h i:ℝ)) + ∑ i ∈ I, 4*(i:ℝ)^2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold d
      ring
    rw [eq]
    unfold I
    linarith only [lo, hi]
  apply (mul_le_mul_iff_left₀ (show 0 < (r*(n:ℝ))^2 by positivity)).mp
  calc
    (B.card:ℝ) * (r*(n:ℝ))^2 = ∑ _i ∈ B, (r*(n:ℝ))^2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ B, (d i)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hlt : r*(n:ℝ) < |d i| := (Finset.mem_filter.mp hi).2
      exact (pow_le_pow_left₀ (by positivity) hlt.le 2).trans_eq (sq_abs _)
    _ ≤ ∑ i ∈ I, (d i)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => sq_nonneg _)
    _ ≤ r^3*(n:ℝ)^3 := energy
    _ = (r*(n:ℝ)) * (r*(n:ℝ))^2 := by ring

/-- Count the exceptional indices cumulatively and locate a good endpoint
within the budget of the last index. -/
lemma outliers (D : ℕ → ℝ) (n : ℕ) (C : ℝ) (hc : 0 ≤ C) (h0 : D 0 = 0)
    (few : (((Finset.range (n+1)).filter (fun i => C < |D i|)).card : ℝ) ≤ C) :
    ∃ b : ℕ → ℕ, Monotone b ∧ (b n : ℝ) ≤ C ∧
      (∀ i : ℕ, i ≤ n → C < |D i| → ∀ j : ℕ, j < i → b j + 1 ≤ b i) ∧
      ∃ v : ℕ, v ≤ n ∧ (n:ℝ) ≤ (v:ℝ) + C ∧ |D v| ≤ C := by
  let B (i : ℕ) := (Finset.range (i+1)).filter (fun j => C < |D j|)
  let b (i : ℕ) := (B i).card
  have sub {i j : ℕ} (h : i ≤ j) : B i ⊆ B j := by
    exact Finset.filter_subset_filter _ (Finset.range_mono (Nat.succ_le_succ h))
  have mono : Monotone b := fun _ _ h => Finset.card_le_card (sub h)
  have count : (b n : ℝ) ≤ C := few
  have incr (i : ℕ) (hi : C < |D i|) (j : ℕ) (hj : j < i) : b j + 1 ≤ b i := by
    have good : i ∈ B i :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self i),hi⟩
    have absent : i ∉ B j := by
      intro hm
      have := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
      omega
    exact Finset.card_lt_card ⟨sub hj.le, fun rev => absent (rev good)⟩
  have find (i : ℕ) : ∃ v : ℕ, v ≤ i ∧ i ≤ v + b i ∧ |D v| ≤ C := by
    induction i with
    | zero => exact ⟨0,le_rfl,Nat.zero_le _,by simpa only [h0,abs_zero] using hc⟩
    | succ i ih =>
      by_cases h : C < |D (i+1)|
      · obtain ⟨v,hv,hd,hg⟩ := ih
        have := incr _ h i (Nat.lt_succ_self i)
        exact ⟨v,by omega,by omega,hg⟩
      · exact ⟨i+1,le_rfl,Nat.le_add_right _ _,le_of_not_gt h⟩
  obtain ⟨v,hv,hd,hg⟩ := find n
  have cast : (n : ℝ) ≤ (v : ℝ) + b n := by exact_mod_cast hd
  exact ⟨b,mono,count,fun i _ hi => incr i hi,v,hv,
    cast.trans (add_le_add_right count _),hg⟩

/-- Transfer an approximation at a nearby earlier index to the endpoint.
The running maximum is monotone and can increase by at most the new index. -/
lemma lift (M : ℕ → ℕ) (mz : M 0 = 0)
    (ms : ∀ j, M (j+1) = max (M j) (a (j+1))) (n v : ℕ) (r : ℝ)
    (pos : 0 < r) (vn : v ≤ n) (near : (n : ℝ) ≤ (v : ℝ) + r*n)
    (lag : (M v : ℝ) ≤ a v + r*(v : ℝ)^2)
    (lag2 : (M n : ℝ) ≤ a n + r*(n : ℝ)^2)
    (good : |3*(a v : ℝ)-(v : ℝ)^2| ≤ (4*r*(n : ℝ)+2)*v) :
    |3*(a n : ℝ)-(n : ℝ)^2| ≤ 12*r*(n : ℝ)^2 + 2*n := by
  have mon : Monotone M := monotone_nat_of_le_succ fun i => by
    rw [ms]
    exact le_max_left _ _
  have dom (i : ℕ) : a i ≤ M i := by
    cases i with
    | zero => rw [a, mz]
    | succ i => rw [ms]; exact le_max_right _ _
  obtain ⟨p,hp⟩ := parents
  have rise (i : ℕ) (hi : i ≤ n) : M i ≤ M v + (i-v)*n := by
    induction i with
    | zero => rw [mz]; omega
    | succ i ih =>
      by_cases b : i+1 ≤ v
      · exact (mon b).trans (Nat.le_add_right _ _)
      obtain ⟨lt,_,eq⟩ := hp (i+1) (by omega)
      have prev := (dom _).trans (mon (Nat.le_of_lt_succ lt))
      specialize ih (by omega)
      rw [ms, show i+1-v = (i-v)+1 by omega, Nat.succ_mul]
      omega
  have up : (a n : ℝ) ≤ M v + ((n-v : ℕ) : ℝ)*n := by
    exact_mod_cast (dom n).trans (rise n le_rfl)
  rw [Nat.cast_sub vn] at up
  have lo : (a v : ℝ) ≤ M n := by exact_mod_cast (dom v).trans (mon vn)
  have h : (v : ℝ) ≤ n := by exact_mod_cast vn
  have nn : 0 ≤ (n : ℝ) := by positivity
  have ss : (v : ℝ)^2 ≤ (n : ℝ)^2 := by gcongr
  have small := mul_le_mul_of_nonneg_left ss pos.le
  have step := mul_le_mul_of_nonneg_right near nn
  have scale := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4*r*(n : ℝ)+2)
  have cost : 0 ≤ r*(n : ℝ)^2 := by positivity
  obtain ⟨g₁,g₂⟩ := abs_le.mp good
  apply abs_le.mpr
  constructor
  · linarith only [g₁,scale,lo,lag2,step,sq_nonneg ((n : ℝ)-v),cost]
  · linarith only [g₂,scale,up,lag,small,step,ss,cost]

/-- A sparse set of exceptional depths cannot create a large discrepancy
anywhere on the path of a good endpoint. In the increasing direction the
discrepancy rises by at most one per edge. The same bound controls its
decrease on the way down. -/
lemma good_path (p h : ℕ → ℕ)
    (hp : ∀ i, 0 < i → p i < i ∧ i.Coprime (a (p i)) ∧ a i = i + a (p i))
    (hz : h 0 = 0) (hh : ∀ i, 0 < i → h i = h (p i) + 1)
    (n : ℕ) (C : ℝ) (hc : 0 ≤ C)
    (few : (((Finset.range (n+1)).filter
      (fun i => C < |3*(h i:ℝ)-2*(i:ℝ)|)).card:ℝ) ≤ C) :
    ∃ v : ℕ, v ≤ n ∧ (n : ℝ) ≤ (v : ℝ) + C ∧
       |3*(a v:ℝ)-(v:ℝ)^2| ≤ (4*C+2)*v := by
  let D (i : ℕ) := 3*(h i:ℝ)-2*(i:ℝ)
  have d0 : D 0 = 0 := by simp [D,hz]
  obtain ⟨b,mon,bn,jump,v,vn,near,g⟩ := outliers D n C hc d0 few
  have cost (i : ℕ) (pos : 0 < i) : D i = 3 - 2*((i : ℝ)-p i) + D (p i) := by
    unfold D
    rw [hh i pos,Nat.cast_add,Nat.cast_one]
    ring
  have one (i : ℕ) (pos : 0 < i) : D i ≤ D (p i) + 1 := by
    have a1 : (p i : ℝ) + 1 ≤ i := by exact_mod_cast (hp i pos).1
    linarith only [cost i pos,a1]
  have up (i : ℕ) (l : i ≤ n) : D i ≤ C + b i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases good : |D i| ≤ C
      · exact (abs_le.mp good).2.trans (le_add_of_nonneg_right (by positivity))
      have pos : 0 < i := Nat.pos_of_ne_zero fun z =>
        good (by rw [z,d0,abs_zero]; exact hc)
      have lt := (hp i pos).1
      have jj : (b (p i) : ℝ) + 1 ≤ b i := by
        exact_mod_cast jump i l (lt_of_not_ge good) (p i) lt
      linarith only [one i pos,ih _ lt (lt.le.trans l),jj]
  have down (i : ℕ) (l : i ≤ n) (pos : 0 < i)
      (low : (b (i-1) : ℝ) - 2*C ≤ D i) :
      (b (p i-1) : ℝ) - 2*C ≤ D (p i) := by
    have lt := (hp i pos).1
    by_cases good : |D (p i)| ≤ C
    · have bnd : (b (p i-1) : ℝ) ≤ C :=
        le_trans (by exact_mod_cast mon (by omega : p i-1 ≤ n)) bn
      linarith only [bnd,(abs_le.mp good).1]
    have pp : 0 < p i := Nat.pos_of_ne_zero fun z =>
      good (by rw [z,d0,abs_zero]; exact hc)
    have jj : (b (p i-1) : ℝ) + 1 ≤ b (i-1) := by
      exact_mod_cast (jump _ (lt.le.trans l) (lt_of_not_ge good) (p i-1)
        (by omega)).trans (mon (by omega : p i ≤ i-1))
    linarith only [jj,low,one i pos]
  have uniform (j : ℕ) (l : j ≤ n) (low : (b (j-1) : ℝ) - 2*C ≤ D j) :
      |D j| ≤ 2*C := by
    have bnd : (b j : ℝ) ≤ C := le_trans (by exact_mod_cast mon l) bn
    exact abs_le.mpr ⟨by linarith only [low,Nat.cast_nonneg (α := ℝ) (b (j-1))],
      by linarith only [up j l,bnd]⟩
  let F (j : ℕ) := 4 * (3 * (a j : ℝ) - (j : ℝ)^2) - 4 * j * D j
  have total (j : ℕ) (l : j ≤ n) (low : (b (j-1) : ℝ) - 2*C ≤ D j) :
      |F j| ≤ (6 + 8*C) * j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      rcases Nat.eq_zero_or_pos j with h0|pos
      · simp [h0,F,a]
      obtain ⟨lt,_,eq⟩ := hp j pos
      have pl := lt.le.trans l
      have lp := down j l pos low
      have nonneg : 0 ≤ (j : ℝ) - p j := sub_nonneg.mpr (by exact_mod_cast lt.le)
      have iden : F j = F (p j) + ((j : ℝ) - p j) * (6 - 2*D j - 2*D (p j)) := by
        unfold F
        rw [eq,Nat.cast_add,cost j pos]
        ring
      have pair : |6 - 2*D j - 2*D (p j)| ≤ 6 + 8*C := by
        have u := abs_le.mp (uniform j l low)
        have w := abs_le.mp (uniform _ pl lp)
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      rw [iden]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_nonneg nonneg]
      exact (add_le_add (ih _ lt pl lp) (mul_le_mul_of_nonneg_left pair nonneg)).trans
        (le_of_eq (by ring))
  have bv : (b (v-1) : ℝ) ≤ C := le_trans (by exact_mod_cast mon (by omega : v-1 ≤ n)) bn
  have low : (b (v-1) : ℝ) - 2*C ≤ D v := by linarith only [bv,(abs_le.mp g).1]
  have w := abs_le.mp (total _ vn low)
  unfold F at w
  have vp : 0 ≤ (v : ℝ) := by positivity
  have x := mul_le_mul_of_nonneg_left (abs_le.mp g).1 vp
  have y := mul_le_mul_of_nonneg_left (abs_le.mp g).2 vp
  have z := mul_nonneg hc vp
  exact ⟨v,vn,near,abs_le.mpr ⟨by linarith only [w.1,x,vp,z],by linarith only [w.2,y,vp,z]⟩⟩

/-- Transfer the exceptional-set bound from the next power of two. -/
lemma typical (lo : H1) (hi : H2) (p h : ℕ → ℕ)
    (hp : ∀ i, 0 < i → p i < i ∧ i.Coprime (a (p i)) ∧ a i = i + a (p i))
    (hz : h 0 = 0) (hh : ∀ i, 0 < i → h i = h (p i) + 1)
    (r : ℝ) (hr : 0 < r) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ v : ℕ, v ≤ n ∧ (n : ℝ) ≤ (v : ℝ) + r*n ∧
      |3*(a v:ℝ)-(v:ℝ)^2| ≤ (4*r*(n:ℝ)+2)*v := by
  let t := r/2
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨k₁,l⟩ := lo p h hp hz hh (t^3/4) (by positivity)
  obtain ⟨k₂,u⟩ := hi p h hp hz hh (t^3/2) (by positivity)
  refine ⟨2^(max k₁ k₂),fun n hn => ?_⟩
  have np : 0 < n := lt_of_lt_of_le (by positivity) hn
  let k := Nat.log 2 n + 1
  let m : ℕ := 2^k
  have kk : max k₁ k₂ ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  have nm : n < m := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have mn : m ≤ n*2 := by
    unfold m k
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ np.ne')
  have sm : t*(m : ℝ) ≤ r*n := by
    have le : (m : ℝ) ≤ (n : ℝ)*2 := by exact_mod_cast mn
    unfold t
    linarith only [mul_le_mul_of_nonneg_left le hr.le]
  have b := bad_count h m t ht (by omega) (by
    rw [show t^3*(m:ℝ)^3/4 = t^3/4*(m:ℝ)^3 by ring]
    exact l k (by unfold k; omega)) (by
    rw [show t^3*(m:ℝ)^3/2 = t^3/2*(m:ℝ)^3 by ring]
    exact u k (by unfold k; omega))
  rw [show 4*r*(n:ℝ) = 4*(r*n) by ring]
  apply good_path p h hp hz hh _ _ (by positivity)
  apply le_trans _ (b.trans sm)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro i hmem
  obtain ⟨ir,il⟩ := Finset.mem_filter.mp hmem
  exact Finset.mem_filter.mpr
    ⟨Finset.range_mono (by omega : n+1 ≤ m+1) ir,lt_of_le_of_lt sm il⟩

lemma prefix_bound (f : ℕ → ℝ) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n < N, |f n| ≤ B := by
  induction N with
  | zero => exact ⟨0,le_rfl,fun n hn => by omega⟩
  | succ N ih =>
    obtain ⟨B,hB,hf⟩ := ih
    refine ⟨max B |f N|,hB.trans (le_max_left _ _),fun n hn => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl|h
    · exact le_max_right _ _
    exact (hf n h).trans (le_max_left _ _)

/-- The correction H(j) = 2(3a(j) - j²)/j makes changes of D - H
small relative to the edge length when H is small across the prefix. -/
lemma corrected_step (n p s x y d : ℝ)
    (hn : 0 < n) (hp : 0 ≤ p) (lt : p < n) (hs : 6 ≤ s*n)
    (hx : |x| ≤ s*n) (hy : |y| ≤ s*n)
    (hF : n*x - p*y = 6*n - 2*(n+p)*(n-p)) (hD : d = 6-4*(n-p)) :
    |d-(x-y)| ≤ 4*s*(n-p) := by
  have np := sub_nonneg.mpr lt.le
  have small : n-p ≤ 3 + s*n := by
    apply le_of_mul_le_mul_left _ hn
    have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 hn.le
    have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hy).2 hp
    have h₃ := mul_le_mul_of_nonneg_right lt.le (by linarith only [hs] : 0 ≤ s*n)
    have h₄ := mul_nonneg hp np
    linarith only [h₁,h₂,h₃,h₄,hF]
  have eq : n*(d-(x-y)) = (n-p)*(y-2*(n-p)) := by
    rw [hD]
    linarith only [hF]
  have b : |y-2*(n-p)| ≤ 4*s*n := by
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp hy).1,small,hs],
      by linarith only [(abs_le.mp hy).2,np,hs]⟩
  apply le_of_mul_le_mul_left _ hn
  rw [← abs_of_pos hn, ← abs_mul,eq,abs_mul,abs_of_nonneg np,abs_of_pos hn]
  exact (mul_le_mul_of_nonneg_left b np).trans (le_of_eq (by ring))

theorem necessary
    (lim : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / ((n : ℝ)^2 / 3))
      Filter.atTop (nhds (1 : ℝ)))
    (p depth : ℕ → ℕ)
    (hp : ∀ n, 0 < n → p n < n ∧ n.Coprime (a (p n)) ∧ a n = n + a (p n))
    (zero : depth 0 = 0) (hh : ∀ n, 0 < n → depth n = depth (p n) + 1) :
    ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |2 * (3*(depth n:ℝ) - 2*(n:ℝ))| ≤ r * n + C := by
  intro r hr
  let s : ℝ := r/5
  have hs : 0 < s := by unfold s; positivity
  let H (n : ℕ) : ℝ := 2*(3*(a n : ℝ) - (n : ℝ)^2)/n
  let D (n : ℕ) : ℝ := 2 * (3*(depth n:ℝ) - 2*(n:ℝ))
  have idH (n : ℕ) : (n : ℝ) * H n = 2*(3*(a n : ℝ) - (n : ℝ)^2) := by
    rcases Nat.eq_zero_or_pos n with h|h
    · simp [h, a]
    exact mul_div_cancel₀ _ (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp lim (s/2) (by positivity))
  have eventual (j : ℕ) (hj : N ≤ j) (pos : 0 < j) : |H j| ≤ s*j := by
    have h := hN j hj
    have pj : 0 < (j : ℝ) := by exact_mod_cast pos
    rw [Real.dist_eq,show (a j : ℝ) / ((j : ℝ)^2 / 3) - 1 =
      (3*(a j : ℝ)-(j : ℝ)^2)/(j : ℝ)^2 by field_simp,abs_div,
      abs_of_pos (sq_pos_of_pos pj)] at h
    apply le_of_mul_le_mul_left _ pj
    calc
      (j : ℝ) * |H j| = |(j : ℝ) * H j| := by rw [abs_mul,abs_of_pos pj]
      _ = 2 * |3*(a j : ℝ) - (j : ℝ)^2| := by rw [idH,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      _ ≤ _ := by linarith only [(div_lt_iff₀ (sq_pos_of_pos pj)).mp h]
  obtain ⟨A,hA,hf⟩ := prefix_bound H (N+1)
  obtain ⟨K,hK⟩ := exists_nat_gt ((A+6)/s)
  have large (n : ℕ) (hn : K ≤ n) : A + 6 ≤ s*n := by
    have h := (div_lt_iff₀ hs).mp (hK.trans_le (show (K : ℝ) ≤ n by exact_mod_cast hn))
    linarith only [h]
  have uniform (n : ℕ) (hn : K ≤ n) (j : ℕ) (le : j ≤ n) : |H j| ≤ s*n := by
    by_cases h : j < N+1
    · exact (hf j h).trans (by linarith only [large n hn])
    exact (eventual j (by omega) (by omega)).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast le) hs.le)
  obtain ⟨B,hB,hg⟩ := prefix_bound (fun n => D n - H n) K
  have corr (n : ℕ) : |D n - H n| ≤ 4*s*n+B := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases Nat.eq_zero_or_pos n with h|h
      · simpa [h,D,H,zero] using hB
      by_cases small : n < K
      · exact (hg n small).trans (le_add_of_nonneg_left (by positivity))
      have kn := le_of_not_gt small
      obtain ⟨lt,_,val⟩ := hp n h
      have eq : (n : ℝ) * H n - (p n : ℝ) * H (p n) =
          6*(n : ℝ) - 2*((n : ℝ)+p n)*((n : ℝ)-p n) := by
        rw [idH,idH,val,Nat.cast_add]
        ring
      have step : D n - D (p n) = 6 - 4*((n : ℝ)-p n) :=
        by
          unfold D
          rw [hh n h,Nat.cast_add,Nat.cast_one]
          ring
      have diff := corrected_step n (p n) s (H n) (H (p n)) (D n - D (p n))
        (by positivity) (by positivity) (by exact_mod_cast lt)
        (by linarith only [large n kn,hA]) (uniform n kn n le_rfl)
        (uniform n kn (p n) lt.le) eq step
      rw [show D n - H n = D (p n) - H (p n) + (D n - D (p n) - (H n - H (p n))) by ring]
      exact (abs_add_le _ _).trans ((add_le_add (ih _ lt) diff).trans (le_of_eq (by ring)))
  refine ⟨B + A,by positivity,fun n => ?_⟩
  have full : |H n| ≤ s*n+A := by
    by_cases h : n < N+1
    · exact (hf n h).trans (le_add_of_nonneg_left (by positivity))
    exact (eventual n (by omega) (by omega)).trans (le_add_of_nonneg_right hA)
  change |D n| ≤ _
  rw [show D n = (D n - H n) + H n by ring]
  exact (abs_add_le _ _).trans ((add_le_add (corr n) full).trans (le_of_eq (by
    unfold s
    ring)))

theorem small_depth
    (lim : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / ((n : ℝ)^2 / 3))
      Filter.atTop (nhds (1 : ℝ)))
    (p h : ℕ → ℕ)
    (hp : ∀ i, 0 < i → p i < i ∧ i.Coprime (a (p i)) ∧ a i = i + a (p i))
    (hz : h 0 = 0) (hh : ∀ i, 0 < i → h i = h (p i) + 1) :
    ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |3*(h n:ℝ)-2*(n:ℝ)| ≤ r*n + C := by
  intro r hr
  obtain ⟨C,c,ub⟩ := necessary lim p h hp hz hh (2*r) (by positivity)
  refine ⟨C/2,by positivity,fun n => ?_⟩
  have b := ub n
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at b
  linarith only [b]

/-- Sublinear depth discrepancy forces both moment bounds, even without
any information on the recurrence or on the choice of predecessors. -/
theorem moments_of_depth (h : ℕ → ℕ)
    (small : ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, |3*(h n:ℝ)-2*(n:ℝ)| ≤ r*n + C) (s : ℝ) (hs : 0 < s) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → let m : ℕ := 2^k
      ((∑ i ∈ Finset.range (m+1), (4:ℝ)*(i:ℝ)^2) ≤
        (∑ i ∈ Finset.range (m+1), 6*(i:ℝ)*(h i:ℝ)) + s*(m:ℝ)^3) ∧
      ((∑ i ∈ Finset.range (m+1), (9:ℝ)*(h i:ℝ)^2) ≤
        (∑ i ∈ Finset.range (m+1), 4*(i:ℝ)^2) + s*(m:ℝ)^3) := by
  let r := min 1 (s/24)
  have hr : 0 < r := by unfold r; positivity
  have r1 : r ≤ 1 := min_le_left _ _
  have rs : r ≤ s/24 := min_le_right _ _
  obtain ⟨C, _, bound⟩ := small r hr
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (C/r)
  refine ⟨k₀, fun k hk => ?_⟩
  let m : ℕ := 2^k
  have mp : 0 < m := by unfold m; positivity
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have km : k₀ ≤ m := hk.trans (Nat.lt_two_pow_self (n := k)).le
  have cm : C ≤ r*(m:ℝ) := by
    have hkm : (k₀:ℝ) ≤ m := by exact_mod_cast km
    rw [mul_comm]
    exact (div_le_iff₀ hr).mp (hk₀.le.trans hkm)
  let t : ℝ := 12*r*(m:ℝ)^2
  have point (i : ℕ) (hi : i ∈ Finset.range (m+1)) :
      4*(i:ℝ)^2 ≤ 6*(i:ℝ)*(h i:ℝ)+t ∧
      9*(h i:ℝ)^2 ≤ 4*(i:ℝ)^2+t := by
    have im : (i:ℝ) ≤ m := by
      exact_mod_cast (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    have ri := mul_le_mul_of_nonneg_left im hr.le
    have rm := mul_le_mul_of_nonneg_right r1 (Nat.cast_nonneg (α := ℝ) m)
    obtain ⟨a,b⟩ := abs_le.mp (bound i)
    have low : 2*(i:ℝ)-3*(h i:ℝ) ≤ 2*r*m := by linarith only [a,ri,cm]
    have high : 3*(h i:ℝ)-2*(i:ℝ) ≤ 2*r*m := by linarith only [b,ri,cm]
    have size : 3*(h i:ℝ)+2*(i:ℝ) ≤ 6*(m:ℝ) := by linarith only [high,im,rm]
    constructor
    · have e := mul_le_mul_of_nonneg_left low (show 0 ≤ 2*(i:ℝ) by positivity)
      have f := mul_le_mul_of_nonneg_right im (show 0 ≤ 2*r*(m:ℝ) by positivity)
      unfold t
      linarith only [e,f,show 0 ≤ r*(m:ℝ)^2 by positivity]
    · have e := mul_le_mul_of_nonneg_right high
        (show 0 ≤ 3*(h i:ℝ)+2*(i:ℝ) by positivity)
      have f := mul_le_mul_of_nonneg_left size (show 0 ≤ 2*r*(m:ℝ) by positivity)
      unfold t
      linarith only [e,f]
  have budget : (∑ _i ∈ Finset.range (m+1), t) ≤ s*(m:ℝ)^3 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ 2*(m:ℝ)*t := mul_le_mul_of_nonneg_right (by linarith only [m1])
        (by unfold t; positivity)
      _ = 24*r*(m:ℝ)^3 := by unfold t; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [rs]) (by positivity)
  constructor
  · have u := Finset.sum_le_sum (s := Finset.range (m+1)) (fun i hi => (point i hi).1)
    rw [Finset.sum_add_distrib] at u
    exact u.trans (add_le_add_right budget _)
  · have u := Finset.sum_le_sum (s := Finset.range (m+1)) (fun i hi => (point i hi).2)
    rw [Finset.sum_add_distrib] at u
    exact u.trans (add_le_add_right budget _)

/-- Neither proposed moment condition imposes an extra assumption if the
conjecture holds. This is the reverse implication to main. -/
theorem converse
    (lim : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / ((n : ℝ)^2 / 3))
      Filter.atTop (nhds (1 : ℝ))) : H1 ∧ H2 := by
  constructor
  · intro p h hp hz hh s hs
    obtain ⟨k,b⟩ := moments_of_depth h (small_depth lim p h hp hz hh) s hs
    exact ⟨k,fun i hi => (b i hi).1⟩
  · intro p h hp hz hh s hs
    obtain ⟨k,b⟩ := moments_of_depth h (small_depth lim p h hp hz hh) s hs
    exact ⟨k,fun i hi => (b i hi).2⟩

/-- With uniform lag, reaching a nearby typical endpoint suffices. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083561.main := by
  intro lo hi
  obtain ⟨p,hp⟩ := parents
  obtain ⟨h,hz,hh⟩ := count_path p (fun _ => 1) (fun i pos => (hp i pos).1)
  let M : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun j x => max x (a (j+1)))
  have mz : M 0 = 0 := rfl
  have ms : ∀ j, M (j+1) = max (M j) (a (j+1)) := fun _ => rfl
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let r := min (ε/24) (1/2)
  have pos : 0 < r := by unfold r; positivity
  have small : r ≤ ε/24 := min_le_left _ _
  have half : r ≤ 1/2 := min_le_right _ _
  obtain ⟨N,hN⟩ := typical lo hi p h hp hz hh r pos
  obtain ⟨k,kg⟩ := exists_nat_gt (1/r+2)
  have kp : 0 < (k : ℝ) := by linarith [show 0 < 1/r by positivity]
  have hk : 2 ≤ k := by
    exact_mod_cast (show (2 : ℝ) ≤ k by linarith [show 0 < 1/r by positivity])
  obtain ⟨B,hB⟩ := lag_nat M mz ms k hk
  have lag (j : ℕ) (bj : B ≤ j) : (Nat.cast (M j) : ℝ) ≤ a j + r*(j:ℝ)^2 := by
    have est : (Nat.cast (M j) : ℝ)*k ≤ (a j:ℝ)*k + (j:ℝ)^2 := by exact_mod_cast hB _ bj
    have kr : 1 ≤ (k:ℝ)*r := (div_le_iff₀ pos).mp (by linarith)
    apply (mul_le_mul_iff_left₀ kp).mp
    linarith only [est,mul_le_mul_of_nonneg_right kr (sq_nonneg (j:ℝ))]
  obtain ⟨A,hA⟩ := exists_nat_gt (4/ε)
  refine eventually_atTop.mpr ⟨N + 2*B + A + 1, fun n hn => ?_⟩
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨v,vn,near,g⟩ := hN n (by omega)
  have bv : B ≤ v := by
    have bn : 2*(B:ℝ) ≤ n := by exact_mod_cast (show 2*B ≤ n by omega)
    exact_mod_cast (show (B:ℝ) ≤ v by
      linarith only [bn,near,mul_le_mul_of_nonneg_right half np.le])
  have b := lift M mz ms n v r pos vn near (lag _ bv) (lag _ (by omega)) g
  have big : 4 < (n:ℝ)*ε := (div_lt_iff₀ hε).mp
    (hA.trans (by exact_mod_cast (show A < n by omega)))
  rw [Real.dist_eq,show (a n : ℝ) / ((n : ℝ)^2 / 3) - 1 =
    (3*(a n:ℝ)-(n:ℝ)^2)/(n:ℝ)^2 by field_simp,abs_div,abs_of_pos (sq_pos_of_pos np)]
  apply (div_lt_iff₀ (sq_pos_of_pos np)).mpr
  linarith only [b,mul_lt_mul_of_pos_right big np,
    mul_le_mul_of_nonneg_right small (sq_nonneg (n:ℝ))]

end OMA.R_oeis_a083561_R2
