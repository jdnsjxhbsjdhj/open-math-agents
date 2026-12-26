import OMAReductions.R_mo_152946_R1_H2_R1
import Mathlib

-- Reduction mo-152946.R1.H2.R1.H2.R1 of step mo-152946.R1.H2.R1.H2
-- Credit: @Genbox
-- Use the forbidden blocks and transfer identity of @jh005479-sudo.
-- Starting from @kimihiro64's simultaneous concentration, extract one
-- infinite chain of first crossings, with increasing times and divergent jumps.

open OMA.S_mo_152946 PrimeTransfer

namespace OMA.R_mo_152946_R1_H2_R1_H2_R1


private lemma depth_blocks (n : ℕ)
    (b : ¬ ∃ p : ℕ, p.Prime ∧ ¬ ∃ B, ∀ t : ℕ, (f^[t] n).factorization p ≤ B) :
    ∃ A : ℕ → ℕ, StrictMono A ∧ (∀ i, n < A i) ∧
      ∀ i t q j : ℕ, j ≤ i^2 → (f^[t] n).factorization q ≠ A i+j := by
  have blocks (i H : ℕ) : ∃ a > H, ∀ t q j : ℕ,
      j ≤ i^2 → (f^[t] n).factorization q ≠ a+j := by
    let ps (j : Fin (i^2+1)) := Nat.nth Nat.Prime j.val
    have inj : Function.Injective ps := fun _ _ he =>
      Fin.ext (Nat.nth_injective Nat.infinite_setOfPred_prime he)
    have prime (j) : (ps j).Prime := Nat.prime_nth_prime j.val
    have bd (j) : ∃ B, ∀ t : ℕ, (f^[t] n).factorization (ps j) ≤ B :=
      Classical.byContradiction fun h => b ⟨ps j, prime j, h⟩
    obtain ⟨a, ha, gap⟩ := forbidden_blocks (n := n) ps inj prime bd H
    exact ⟨a, ha, fun t q j hj => gap t q j (Nat.lt_succ_of_le hj)⟩
  choose pick large gap using blocks
  let A : ℕ → ℕ := Nat.rec (pick 0 n) (fun i a => pick (i+1) a)
  have mono : StrictMono A := strictMono_nat_of_lt_succ fun i => large (i+1) (A i)
  have base : n < A 0 := large 0 n
  refine ⟨A, mono, fun i => base.trans_le (mono.monotone (Nat.zero_le i)), ?_⟩
  rintro (_ | i)
  · exact gap 0 n
  · exact gap (i+1) (A i)


private lemma depth_flux (S : Finset ℕ) (g : ℕ → ℕ) (k : ℕ)
    (big : k^2 < ∑ q ∈ S, g q) :
    ∃ q ∈ S, 0 < g q ∧ (k < g q ∨ k < (S.filter fun r => 0 < g r).card) := by
  let T := S.filter fun r => 0 < g r
  have same : ∑ q ∈ T, g q = ∑ q ∈ S, g q := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hn => ?_
    exact Nat.eq_zero_of_not_pos fun pos => hn (Finset.mem_filter.mpr ⟨hq, pos⟩)
  rw [← same] at big
  have hn : T.Nonempty := by
    by_contra ht
    rw [Finset.not_nonempty_iff_eq_empty.mp ht, Finset.sum_empty] at big
    omega
  by_contra! small
  obtain ⟨q, hq⟩ := hn
  obtain ⟨hqS, hqg⟩ := Finset.mem_filter.mp hq
  have card : T.card ≤ k := (small q hqS hqg).2
  apply big.not_ge
  calc
    ∑ r ∈ T, g r ≤ ∑ _r ∈ T, k := by
      refine Finset.sum_le_sum fun r hr => ?_
      obtain ⟨hrS, hrg⟩ := Finset.mem_filter.mp hr
      exact (small r hrS hrg).1
    _ = T.card * k := by simp
    _ ≤ k^2 := by rw [sq]; exact Nat.mul_le_mul_right k card

private lemma depth_escape (p : ℕ → ℕ) (h : Function.Injective p) :
    ∀ B : ℕ, ∃ N, ∀ i ≥ N, B < p i := by
  intro B
  obtain ⟨M, hM⟩ := ((Set.finite_Iic B).preimage h.injOn).bddAbove
  refine ⟨M+1, fun i hi => ?_⟩
  by_contra! low
  exact (Nat.not_le_of_lt hi) (hM (show i ∈ p ⁻¹' Set.Iic B from low))

private lemma depth_cut (E : ℕ → ℕ → ℕ) (A : ℕ → ℕ)
    (wide : ∀ i B, ∃ t p, B < p ∧ A i ≤ E t p) :
    ∃ T : ℕ → ℕ, Monotone T ∧ (∀ i, ∃ t ≤ T i, ∃ p > i, A i ≤ E t p) ∧
      (∀ i p, p ≤ A (i+1) → (∃ t, A i ≤ E t p) → ∃ t ≤ T i, A i ≤ E t p) := by
  classical
  choose t p hp ht using fun i => wide i i
  let hit (i q : ℕ) := if h : ∃ k, A i ≤ E k q then h.choose else 0
  let bound (i : ℕ) := max (t i) ((Finset.range (A (i+1) + 1)).sup (hit i))
  let T (i : ℕ) := (Finset.range (i+1)).sup bound
  have le (i : ℕ) : bound i ≤ T i := Finset.le_sup (Finset.mem_range.mpr (by omega))
  refine ⟨T, ?_, ?_, ?_⟩
  · intro i j hij
    exact Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hij))
  · intro i
    exact ⟨t i, (le_max_left _ _).trans (le i), p i, hp i, ht i⟩
  · intro i q hq h
    refine ⟨hit i q, ?_, ?_⟩
    · refine le_trans ?_ ((le_max_right _ _).trans (le i))
      exact Finset.le_sup (Finset.mem_range.mpr (by omega))
    · unfold hit
      rw [dif_pos h]
      exact h.choose_spec


private lemma depth_pick (E : ℕ → ℕ → ℕ) (A T : ℕ → ℕ) (ma : StrictMono A)
    (early : ∀ i p, p ≤ A (i+1) → (∃ t, A i ≤ E t p) → ∃ t ≤ T i, A i ≤ E t p) :
    ∃ L U : ℕ → ℕ, ∀ p : ℕ, (∃ i, ∃ t ≤ T i, A i ≤ E t p) →
      U p ≤ T (L p) ∧ A (L p) ≤ E (U p) p ∧ (∀ t < U p, E t p < A (L p)) ∧
      (∀ i t, t ≤ T i → A i ≤ E t p → L p ≤ i) ∧ (A 0 < p → A (L p) < p) := by
  classical
  have pick (p : ℕ) : ∃ l u : ℕ, (∃ i, ∃ t ≤ T i, A i ≤ E t p) →
      u ≤ T l ∧ A l ≤ E u p ∧ (∀ t < u, E t p < A l) ∧
      (∀ i t, t ≤ T i → A i ≤ E t p → l ≤ i) ∧ (A 0 < p → A l < p) := by
    by_cases h : ∃ i, ∃ t ≤ T i, A i ≤ E t p
    · let l := Nat.find h
      have hl : ∃ t ≤ T l, A l ≤ E t p := Nat.find_spec h
      let u := Nat.find hl
      have hu : u ≤ T l ∧ A l ≤ E u p := Nat.find_spec hl
      refine ⟨l, u, fun _ => ⟨hu.1, hu.2, ?_, ?_, ?_⟩⟩
      · intro t ht
        exact lt_of_not_ge fun ge => Nat.find_min hl ht ⟨ht.le.trans hu.1, ge⟩
      · intro i t ht ge
        exact Nat.find_min' h ⟨t, ht, ge⟩
      · intro hp
        by_cases hz : l = 0
        · rwa [hz]
        by_contra! hle
        have hprev : p ≤ A (l-1+1) := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ l)]
        have cross : A (l-1) ≤ E u p := (ma.monotone (Nat.sub_le l 1)).trans hu.2
        exact Nat.find_min h (show l-1 < l by omega) (early (l-1) p hprev ⟨u, cross⟩)
    · exact ⟨0, 0, fun he => (h he).elim⟩
  choose L U h using pick
  exact ⟨L, U, h⟩

private lemma depth_ray (S : Set ℕ) (g t : ℕ → ℕ) (unb : ∀ B, ∃ p ∈ S, B < p)
    (L : ℕ) (parent : ∀ p ∈ S, L < p → g p ∈ S ∧ t (g p) < t p)
    (fin : ∀ q ∈ S, ∃ B, ∀ p ∈ S, g p = q → p ≤ B) :
    ∃ f : ℕ → ℕ, (∀ i, f i ∈ S ∧ L < f i) ∧ (∀ i, g (f (i+1)) = f i) ∧
      StrictMono (fun i => t (f i)) := by
  let desc (q p : ℕ) := ∃ k : ℕ, g^[k] p = q ∧ ∀ j < k, g^[j] p ∈ S ∧ L < g^[j] p
  let large (q : ℕ) := ∀ M, ∃ p, M < p ∧ desc q p
  have pick (B : ℕ) (P : ℕ → Prop)
      (many : ∀ M, ∃ p, M < p ∧ ∃ q ≤ B, P q ∧ desc q p) :
      ∃ q, P q ∧ large q := by
    by_contra fail
    have small : ∀ q, ∃ m, ∀ p, m < p → P q → ¬ desc q p := by
      intro q
      by_cases hq : P q
      · have bad : ¬ ∀ M, ∃ p, M < p ∧ desc q p := fun h => fail ⟨q, hq, h⟩
        push Not at bad
        obtain ⟨m, hm⟩ := bad
        exact ⟨m, fun p hp _ => hm p hp⟩
      · exact ⟨0, fun _ _ h => (hq h).elim⟩
    choose m hm using small
    obtain ⟨p, hp, q, hq, pq, d⟩ := many ((Finset.range (B+1)).sup m)
    exact hm q p (lt_of_le_of_lt (Finset.le_sup (Finset.mem_range.mpr (by omega : q < B+1))) hp) pq d
  have root (b p : ℕ) (hp : p ∈ S) (ht : t p ≤ b) :
      ∃ q ≤ L, q ∈ S ∧ desc q p := by
    induction b generalizing p with
    | zero =>
      have le : p ≤ L := le_of_not_gt fun h => (parent p hp h).2.not_ge (by omega)
      exact ⟨p, le, hp, 0, rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ b ih =>
      by_cases h : L < p
      · obtain ⟨hg, htg⟩ := parent p hp h
        obtain ⟨q, le, hq, k, hk, hs⟩ := ih (g p) hg (by omega)
        refine ⟨q, le, hq, k+1, hk, ?_⟩
        rintro (_ | j) hj
        · exact ⟨hp, h⟩
        · exact hs j (by omega)
      · exact ⟨p, le_of_not_gt h, hp, 0, rfl, fun _ hh => (Nat.not_lt_zero _ hh).elim⟩
  obtain ⟨q₀, h₀, l₀⟩ := pick L (fun q => q ∈ S) fun M => by
    obtain ⟨p, hp, hMp⟩ := unb M
    exact ⟨p, hMp, root (t p) p hp le_rfl⟩
  let Q := {q : ℕ // q ∈ S ∧ large q}
  have child (q : Q) : ∃ r : Q, L < r.val ∧ g r.val = q.val ∧ t q.val < t r.val := by
    obtain ⟨B, bound⟩ := fin q.val q.property.1
    obtain ⟨r, ⟨hr, hl, hg⟩, lr⟩ :=
        pick B (fun r => r ∈ S ∧ L < r ∧ g r = q.val) fun M => by
      obtain ⟨p, hp, k, hk, hs⟩ := q.property.2 (max M q.val)
      cases k with
      | zero =>
        rw [Function.iterate_zero_apply] at hk
        omega
      | succ k =>
        rw [Function.iterate_succ_apply'] at hk
        obtain ⟨hr, hl⟩ := hs k (by omega)
        exact ⟨p, by omega, g^[k] p, bound _ hr hk, ⟨hr, hl, hk⟩, k, rfl,
          fun j hj => hs j (by omega)⟩
    exact ⟨⟨r, hr, lr⟩, hl, hg, hg ▸ (parent r hr hl).2⟩
  choose step hstep using child
  let F (i : ℕ) := step^[i] (⟨q₀, h₀, l₀⟩ : Q)
  have succ (i : ℕ) : F (i+1) = step (F i) := Function.iterate_succ_apply' _ _ _
  refine ⟨fun i => (F (i+1)).val, ?_, ?_, strictMono_nat_of_lt_succ ?_⟩
  all_goals intro i; dsimp only
  · exact ⟨(F (i+1)).property.1, by rw [succ i]; exact (hstep (F i)).1⟩
  · rw [succ (i+1)]
    exact (hstep (F (i+1))).2.1
  · rw [succ (i+1)]
    exact (hstep (F (i+1))).2.2


private lemma depth_support (x p : ℕ) (h : 0 < x.factorization p) :
    p ∈ x.primeFactors := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff]
  exact h.ne'

-- Pick one transfer responsible for crossing a missing block of length k²+1.
private lemma depth_step (n p u a k : ℕ) (hn : n < a)
    (earlier : ∀ s < u, (f^[s] n).factorization p < a)
    (hit : a ≤ (f^[u] n).factorization p)
    (gap : ∀ j ≤ k^2, (f^[u] n).factorization p ≠ a+j) :
    let E := fun t q : ℕ => (f^[t] n).factorization q
    0 < u ∧ E (u-1) p + k^2 < E u p ∧
    ∃ q, p ≤ E (u-1) q ∧ 0 < (E (u-1) q).factorization p ∧
      (k < (E (u-1) q).factorization p ∨
       k < ((f^[u-1] n).primeFactors.filter fun r => 0 < (E (u-1) r).factorization p).card) := by
  intro E
  have pos : 0 < u := by
    by_contra! h
    rw [show u = 0 by omega, Function.iterate_zero_apply] at hit
    exact (hn.not_ge (hit.trans (exponent_le_number n p)))
  have jump : E (u-1) p + k^2 < E u p := by
    have low : E (u-1) p < a := earlier _ (by omega)
    change a ≤ E u p at hit
    by_contra! bad
    exact gap (E u p - a) (by omega) (Nat.add_sub_of_le hit).symm
  have eq : E u p = E (u-1) p - 1 +
      ∑ q ∈ (f^[u-1] n).primeFactors, (E (u-1) q).factorization p := by
    have h := valuation_formula (f^[u-1] n) p
    rw [← Function.iterate_succ_apply' f (u-1), show (u-1).succ = u by omega] at h
    exact h
  obtain ⟨q, _, edge, fork⟩ := depth_flux (f^[u-1] n).primeFactors
    (fun q => (E (u-1) q).factorization p) k (by omega)
  exact ⟨pos, jump, q, Nat.le_of_dvd (edge.trans_le (exponent_le_number _ _))
    (Nat.dvd_of_mem_primeFactors (depth_support _ _ edge)), edge, fork⟩

/-- Assign a single first crossing to each eligible prime. Level i has
a deadline T i covering the first hits by all labels up to A (i+1).
This ensures that a donor has itself crossed some eligible block earlier. -/
def H1 : Prop :=
  ∀ n : ℕ, (¬ ∃ r : ℕ, r.Prime ∧ ¬ ∃ B, ∀ t : ℕ, (f^[t] n).factorization r ≤ B) →
    (∀ B : ℕ, ∃ t p, B < p ∧ B < (f^[t] n).factorization p) →
    let E := fun t q : ℕ => (f^[t] n).factorization q
    ∃ P U : ℕ → ℕ, (Function.Injective P ∧ StrictMono U ∧
    (∀ i, (P i).Prime ∧ 0 < U i ∧
      (∀ s < U i, E s (P i) < E (U i) (P i)) ∧
      0 < (E (U (i+1)-1) (P i)).factorization (P (i+1))) ∧
    (∀ k : ℕ, ∃ N, ∀ i ≥ N, E (U i-1) (P i) + k < E (U i) (P i) ∧
      k < P i ∧ ∀ s ≥ U i, k < E s (P i))) ∧
    (∀ k : ℕ, ∃ N, ∀ i ≥ N, k < (E (U (i+1)-1) (P i)).factorization (P (i+1)) ∨
      k < ((f^[U (i+1)-1] n).primeFactors.filter fun q =>
        0 < (E (U (i+1)-1) q).factorization (P (i+1))).card)

theorem H1_holds : H1 := by
  classical
  intro n b wide E
  obtain ⟨A,ma,above,gap⟩ := depth_blocks n b
  obtain ⟨T,mt,rich,early⟩ := depth_cut E A (by
    intro i B
    obtain ⟨t,p,hp,h⟩ := wide (max B (A i))
    exact ⟨t,p,by omega,le_trans (le_max_right _ _) h.le⟩)
  obtain ⟨L,U,pick⟩ := depth_pick E A T ma early
  let S : Set ℕ := {p | ∃ i, ∃ t ≤ T i, A i ≤ E t p}
  have unb : ∀ B, ∃ p ∈ S, B < p := by
    intro B
    obtain ⟨t,ht,p,hp,h⟩ := rich B
    exact ⟨p, ⟨B,t,ht,h⟩,hp⟩
  have prime (p : ℕ) (hp : p ∈ S) : p.Prime :=
    Nat.prime_of_mem_primeFactors (depth_support _ _
      ((Nat.zero_le n).trans_lt ((above _).trans_le (pick p hp).2.1)))
  have step (p : ℕ) (hp : p ∈ S) :=
    depth_step n p (U p) (A (L p)) (L p) (above _) (pick p hp).2.2.1
      (pick p hp).2.1 (gap _ _ _)
  have link (p : ℕ) (hp : p ∈ S) := (step p hp).2.2
  choose! g large edge fork using link
  have parent (p : ℕ) (hp : p ∈ S) (big : A 0 < p) :
      g p ∈ S ∧ U (g p) < U p := by
    have le : U p - 1 ≤ T (L p) := (Nat.sub_le _ _).trans (pick p hp).1
    have high : A (L p) ≤ E (U p-1) (g p) :=
      ((pick p hp).2.2.2.2 big).le.trans (large p hp)
    have mem : g p ∈ S := ⟨L p, U p-1, le, high⟩
    refine ⟨mem, ?_⟩
    have low := ma.monotone ((pick _ mem).2.2.2.1 (L p) (U p-1) le high)
    by_contra! h
    have hpos := (step p hp).1
    exact ((pick _ mem).2.2.1 (U p-1) (by omega)).not_ge (low.trans high)
  have fin (q : ℕ) (hq : q ∈ S) : ∃ B, ∀ p ∈ S, g p = q → p ≤ B := by
    have bd : ∃ B, ∀ t, E t q ≤ B := by
      by_contra bad
      exact b ⟨q,prime q hq,bad⟩
    obtain ⟨B,hB⟩ := bd
    refine ⟨B, ?_⟩
    rintro p hp rfl
    exact (large p hp).trans (hB _)
  obtain ⟨P,mem,chain,inc⟩ := depth_ray S g U unb (A 0) parent fin
  have grow (k i : ℕ) (hi : T k < i) : k < L (P i) := by
    by_contra! bad
    exact hi.not_ge ((inc.id_le i).trans ((pick _ (mem i).1).1.trans (mt bad)))
  refine ⟨P, fun i => U (P i), ⟨fun i j h => inc.injective (congrArg U h), inc, ?_, ?_⟩, ?_⟩
  · intro i
    have hp := (mem i).1
    refine ⟨prime _ hp, (step _ hp).1, fun s hs =>
      ((pick _ hp).2.2.1 s hs).trans_le (pick _ hp).2.1, ?_⟩
    have he := edge _ (mem (i+1)).1
    rw [chain i] at he
    exact he
  · intro k
    have b2 : ∃ B, ∀ t, (f^[t] n).factorization 2 ≤ B := by
      by_contra bad
      exact b ⟨2,Nat.prime_two,bad⟩
    obtain ⟨V,stay⟩ := common_barriers (n := n) b2
    obtain ⟨W,out⟩ := depth_escape P (fun i j h => inc.injective (congrArg U h)) (k+2)
    refine ⟨max (max V W) (T (4*(k+1))+1), fun i hi => ?_⟩
    have e : 4*(k+1) ≤ L (P i)^2 :=
      (grow _ i (by omega : T (4*(k+1)) < i)).le.trans (Nat.le_self_pow (by decide) _)
    have jump : E (U (P i)-1) (P i) + 4*(k+1) < E (U (P i)) (P i) :=
      lt_of_le_of_lt (Nat.add_le_add_left e _) (step _ (mem i).1).2.1
    have pl := out i (by omega)
    dsimp only
    refine ⟨by omega,by omega,fun s hs => ?_⟩
    have perm : 4*(k+1) < E s (P i) :=
      stay (U (P i)) (le_trans (by omega : V ≤ i) (inc.id_le i))
        (P i) (by omega) (k+1) (by omega)
        (show 4*(k+1) < E (U (P i)) (P i) by omega) s hs
    omega
  · intro k
    refine ⟨T k, fun i hi => ?_⟩
    have h := fork _ (mem (i+1)).1
    rw [chain i] at h
    exact h.imp (lt_trans (grow k (i+1) (by omega))) (lt_trans (grow k (i+1) (by omega)))

/-- Along a single chain the multiplicities of its distinguished edges are unbounded. -/
def H2 : Prop :=
  ∀ (n : ℕ) (P U : ℕ → ℕ),
    let E := fun t q : ℕ => (f^[t] n).factorization q
    (Function.Injective P ∧ StrictMono U ∧
    (∀ i, (P i).Prime ∧ 0 < U i ∧
      (∀ s < U i, E s (P i) < E (U i) (P i)) ∧
      0 < (E (U (i+1)-1) (P i)).factorization (P (i+1))) ∧
    (∀ k : ℕ, ∃ N, ∀ i ≥ N, E (U i-1) (P i) + k < E (U i) (P i) ∧
      k < P i ∧ ∀ s ≥ U i, k < E s (P i))) →
    (∀ k : ℕ, ∃ i : ℕ, k < (E (U (i+1)-1) (P i)).factorization (P (i+1))) →
    ∃ r : ℕ, r.Prime ∧ ¬ ∃ B, ∀ t : ℕ, (f^[t] n).factorization r ≤ B

/-- Otherwise the numbers of distinct donors tend to infinity along that same chain. -/
def H3 : Prop :=
  ∀ (n : ℕ) (P U : ℕ → ℕ),
    let E := fun t q : ℕ => (f^[t] n).factorization q
    (Function.Injective P ∧ StrictMono U ∧
    (∀ i, (P i).Prime ∧ 0 < U i ∧
      (∀ s < U i, E s (P i) < E (U i) (P i)) ∧
      0 < (E (U (i+1)-1) (P i)).factorization (P (i+1))) ∧
    (∀ k : ℕ, ∃ N, ∀ i ≥ N, E (U i-1) (P i) + k < E (U i) (P i) ∧
      k < P i ∧ ∀ s ≥ U i, k < E s (P i))) →
    (∃ k : ℕ, ∀ i : ℕ, ¬ k < (E (U (i+1)-1) (P i)).factorization (P (i+1))) →
    (∀ k : ℕ, ∃ N, ∀ i ≥ N, k < ((f^[U (i+1)-1] n).primeFactors.filter fun q =>
        0 < (E (U (i+1)-1) q).factorization (P (i+1))).card) →
    ∃ r : ℕ, r.Prime ∧ ¬ ∃ B, ∀ t : ℕ, (f^[t] n).factorization r ≤ B

theorem main : H1 → H2 → H3 → OMA.R_mo_152946_R1_H2_R1.H2 := by
  intro extract heavy many n concentration
  by_contra b
  have wide : ∀ B : ℕ, ∃ t p, B < p ∧ B < (f^[t] n).factorization p := by
    intro B
    obtain ⟨d,hd,t,_,p,S,hp,all,_⟩ := concentration B
    obtain ⟨_,large,_,permanent⟩ := all p hp
    have := permanent (t+1) le_rfl
    exact ⟨t+1,p,by omega,by omega⟩
  obtain ⟨P,U,path,split⟩ := extract n b wide
  let E := fun t q : ℕ => (f^[t] n).factorization q
  by_cases h : ∀ k : ℕ, ∃ i : ℕ, k < (E (U (i+1)-1) (P i)).factorization (P (i+1))
  · exact b (heavy n P U path h)
  push Not at h
  obtain ⟨B,hB⟩ := h
  apply b
  refine many n P U path ⟨B,fun i => not_lt.mpr (hB i)⟩ ?_
  intro k
  obtain ⟨N,hN⟩ := split (max B k)
  refine ⟨N, fun i hi => ?_⟩
  rcases hN i hi with thick | broad
  · exact False.elim (thick.not_ge ((hB i).trans (le_max_left _ _)))
  · exact lt_of_le_of_lt (le_max_right _ _) broad

end OMA.R_mo_152946_R1_H2_R1_H2_R1
