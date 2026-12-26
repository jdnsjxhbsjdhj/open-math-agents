import OMAReductions.R_oeis_a397128_R2_H2_R1

/-!
A shattered set forces every support containing two primes outside a fixed
finite set to be incomplete. Consequently, whenever few runs end at a late
entry, a run for a large prime must start. Applying this twice after a new
prime appears contradicts the local greedy rule.

The propagation argument follows @vavo (A397128 board notes 2985033 and
2985040). The fresh prime and small multiple arguments draw on @csjune
and @brennanmceachran (notes 1623912, 2405351 and 2405358).
-/

open Finset Filter OMA.S_oeis_a397128 ParallelPrimeRuns OMA.R_oeis_a397128_R2_H2_R1

namespace PrimeRunVC

private abbrev supp (a : ℕ → ℕ) (i : ℕ) := (a i).primeFactors
private abbrev start (a : ℕ → ℕ) (i : ℕ) := supp a i \ supp a (i - 1)
private abbrev finish (a : ℕ → ℕ) (i : ℕ) := supp a i ∩ supp a (i - 1)
private def primes (T : Finset ℕ) := ∀ p ∈ T, Nat.Prime p
private def missing (a : ℕ → ℕ) (T : Finset ℕ) :=
  ∃ m : ℕ, S m ∧ m ∉ Set.range a ∧ m.primeFactors = T

variable {a : ℕ → ℕ} {i p q n : ℕ} {X T : Finset ℕ}

private lemma prime_supp (a : ℕ → ℕ) (i : ℕ) : primes (supp a i) :=
  fun _ h => Nat.prime_of_mem_primeFactors h

private lemma transition (ha : IsLexLeast a) (hi : 0 < i) :
    finish a (i + 1) = start a i := by
  simpa only [finish, Nat.add_sub_cancel] using following ha hi


/-- Realising all the traces on X while avoiding T \ X forces T itself
to be incomplete. -/
private lemma propagate (ha : IsLexLeast a) (hc : 2 ≤ X.card)
    (sub : X ⊆ T) (hp : primes T)
    (trace : ∀ B ⊆ X, ∃ Y, missing a Y ∧ Y ∩ T = B) : missing a T := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    have before : ∀ᶠ j in atTop, ∀ p ∈ T \ X,
        T.erase p ∩ supp a j ≠ start a j := by
      apply (eventually_all_finset _).mpr
      intro p h
      obtain ⟨pt, px⟩ := mem_sdiff.mp h
      have sub' : X ⊆ T.erase p := by
        intro q hq
        exact mem_erase.mpr ⟨fun e => px (e ▸ hq), sub hq⟩
      apply blocked ha
      apply ih _ (erase_ssubset pt) sub' (fun q hq => hp q (mem_erase.mp hq).2)
      intro B hB
      obtain ⟨Y, my, ey⟩ := trace B hB
      refine ⟨Y, my, ?_⟩
      ext q
      constructor
      · intro hq
        rw [← ey]
        exact mem_inter.mpr ⟨(mem_inter.mp hq).1, (mem_erase.mp (mem_inter.mp hq).2).2⟩
      · intro hq
        have hy : q ∈ Y ∩ T := ey.symm ▸ hq
        exact mem_inter.mpr ⟨(mem_inter.mp hy).1, sub' (hB hq)⟩
    have after : ∀ᶠ j in atTop, ∀ B ∈ X.powerset,
        supp a j = T → B ≠ start a j := by
      apply (eventually_all_finset _).mpr
      intro B hB
      obtain ⟨Y, my, ey⟩ := trace B (mem_powerset.mp hB)
      filter_upwards [blocked ha my] with j hj
      intro eq
      exact fun e => hj (by rw [show (a j).primeFactors = T from eq, ey]; simpa [start, supp, eq] using e)
    by_contra full
    obtain ⟨m, hm, em⟩ := (possible_prime_supports T).mpr ⟨hc.trans (card_le_card sub), hp⟩
    have recurs : ∀ B : ℕ, ∃ i, B < a i ∧ supp a i = T := by
      rw [← em]
      apply (coverage_of_each_prime_support a ha m hm).mp
      intro x hx ex
      by_contra om
      exact full ⟨x, hx, om, ex.trans em⟩
    obtain ⟨N, large⟩ := eventually_atTop.mp (before.and after)
    obtain ⟨j, hj, eq⟩ := recurs ((range (N + 2)).sup a)
    have late : N + 1 < j := by
      by_contra! e
      exact hj.not_ge (le_sup (f := a) (mem_range.mpr (by omega)))
    have starts : start a j ⊆ X := by
      intro p h
      obtain ⟨pj, notprev⟩ := mem_sdiff.mp h
      by_contra px
      apply (large (j - 1) (by omega)).1 p (mem_sdiff.mpr ⟨eq ▸ pj, px⟩)
      have e := following ha (show 0 < j - 1 by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at e
      change supp a j ∩ supp a (j - 1) = start a (j - 1) at e
      rw [← e, eq]
      ext q
      by_cases hq : q = p
      · subst q
        simp [notprev]
      simp [hq]
    exact (large j (by omega)).2 _ (mem_powerset.mpr starts) eq rfl

private lemma fresh (W : Finset ℕ) (k : ℕ) :
    ∃ D : Finset ℕ, D.card = k ∧ primes D ∧ Disjoint D W := by
  induction k with
  | zero => exact ⟨∅, rfl, by simp [primes], by simp⟩
  | succ k ih =>
    obtain ⟨D, cd, pd, dw⟩ := ih
    obtain ⟨p, big, pp⟩ := Nat.exists_infinite_primes (D.sup id + W.sup id + 1)
    have outD : p ∉ D := by
      intro h
      have : p ≤ D.sup id := le_sup (f := id) h
      omega
    have outW : p ∉ W := by
      intro h
      have : p ≤ W.sup id := le_sup (f := id) h
      omega
    refine ⟨insert p D, by rw [card_insert_of_notMem outD, cd], ?_, ?_⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl | mem
      · exact pp
      exact pd _ mem
    · exact disjoint_insert_left.mpr ⟨outW, dw⟩

/-- Outside a fixed finite set W, any two primes can be used as the
coordinates of a new shattered pair, with witnesses avoiding the other
primes of any prescribed finite support. -/
private lemma spread (ha : IsLexLeast a) (hc : 2 ≤ X.card) (hp : primes X)
    (trace : ∀ B ⊆ X, ∃ m : ℕ, S m ∧ m ∉ Set.range a ∧ m.primeFactors ∩ X = B) :
    ∃ W : Finset ℕ, ∀ T : Finset ℕ, primes T → 2 ≤ (T \ W).card → missing a T := by
  classical
  choose! m sm om em using trace
  let W := X ∪ X.powerset.biUnion (fun B => (m B).primeFactors)
  have extended (E : Finset ℕ) (pe : primes E) (ew : Disjoint E W) :
      missing a (X ∪ E) := by
    apply propagate ha hc subset_union_left
    · intro p h
      exact (mem_union.mp h).elim (hp p) (pe p)
    intro B hB
    refine ⟨(m B).primeFactors, ⟨m B, sm B hB, om B hB, rfl⟩, ?_⟩
    have disj : Disjoint (m B).primeFactors E := by
      apply disjoint_left.mpr
      intro p hm he
      exact disjoint_left.mp ew he (mem_union_right _
        (mem_biUnion.mpr ⟨B, mem_powerset.mpr hB, hm⟩))
    rw [inter_union_distrib_left, em B hB, disjoint_iff_inter_eq_empty.mp disj, union_empty]
  have outside (E : Finset ℕ) (ce : 2 ≤ E.card) (pe : primes E)
      (ew : Disjoint E W) : missing a E := by
    apply propagate ha ce (Subset.refl _) pe
    intro B hB
    have dx : Disjoint X E :=
      (ew.mono_right (show X ⊆ W from subset_union_left)).symm
    refine ⟨X ∪ B, extended _ (fun p h => pe p (hB h)) (ew.mono_left hB), ?_⟩
    rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp dx,
      inter_eq_left.mpr hB, empty_union]
  refine ⟨W, ?_⟩
  intro T pt ct
  obtain ⟨D, cd, pd, dd⟩ := fresh (W ∪ T) 2
  apply propagate ha ct sdiff_subset pt
  intro B hB
  have bt : B ⊆ T := hB.trans sdiff_subset
  refine ⟨D ∪ B, outside _ (by rw [← cd]; exact card_le_card subset_union_left) ?_ ?_, ?_⟩
  · intro q hq
    exact (mem_union.mp hq).elim (pd q) (fun h => pt q (bt h))
  · exact disjoint_union_left.mpr ⟨dd.mono_right subset_union_left,
      disjoint_left.mpr fun _ h => (mem_sdiff.mp (hB h)).2⟩
  · rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp (dd.mono_right subset_union_right),
      inter_eq_left.mpr bt, empty_union]


/-- At a late step with few runs ending, at least one large prime must
start a run. Otherwise two free primes in a fixed pool would extend the
set of starts to an incomplete support allowed at the next step. -/
private def Escapes (a : ℕ → ℕ) : Prop :=
  ∀ c : ℕ, ∀ᶠ i in atTop, (finish a i).card ≤ c → ∃ v ∈ start a i, c < v

private lemma escape (ha : IsLexLeast a) {W : Finset ℕ}
    (spreadOut : ∀ T : Finset ℕ, primes T → 2 ≤ (T \ W).card → missing a T) :
    Escapes a := by
  intro c
  obtain ⟨D, cd, pd, dw⟩ := fresh W (c + 2)
  let C := range (c + 1) ∪ D
  have ev : ∀ᶠ i in atTop, ∀ T ∈ C.powerset, primes T → 2 ≤ (T \ W).card →
      T ∩ supp a i ≠ start a i := by
    apply (eventually_all_finset _).mpr
    intro T _
    by_cases h : primes T ∧ 2 ≤ (T \ W).card
    · filter_upwards [blocked ha (spreadOut T h.1 h.2)] with i hi
      exact fun _ _ => hi
    exact Eventually.of_forall fun _ hp hc => (h ⟨hp, hc⟩).elim
  filter_upwards [ev] with i hi
  intro few
  by_contra! small
  let E := D \ finish a i
  let T := start a i ∪ E
  have sub : T ⊆ C := by
    intro p h
    rcases mem_union.mp h with h | h
    · exact mem_union_left _ (mem_range.mpr (Nat.lt_succ_of_le (small p h)))
    · exact mem_union_right _ (mem_sdiff.mp h).1
  apply hi T (mem_powerset.mpr sub)
  · intro p h
    rcases mem_union.mp h with h | h
    · exact prime_supp a i p (mem_sdiff.mp h).1
    · exact pd p (mem_sdiff.mp h).1
  · have es : E ⊆ T \ W := by
      intro p h
      exact mem_sdiff.mpr ⟨mem_union_right _ h, disjoint_left.mp dw (mem_sdiff.mp h).1⟩
    exact le_trans (by omega : 2 ≤ D.card - (finish a i).card)
      ((le_card_sdiff _ _).trans (card_le_card es))
  · ext p
    constructor
    · intro h
      obtain ⟨t, si⟩ := mem_inter.mp h
      rcases mem_union.mp t with h | h
      · exact h
      exact mem_sdiff.mpr ⟨si, fun prev => (mem_sdiff.mp h).2 (mem_inter.mpr ⟨si, prev⟩)⟩
    · intro h
      exact mem_inter.mpr ⟨mem_union_left _ h, (mem_sdiff.mp h).1⟩


private lemma offer (ha : IsLexLeast a) (hi : 0 < i) {z : ℕ} (sz : S z)
    (free : ∀ j < i + 1, a j ≠ z)
    (ok : z.primeFactors ∩ supp a i = start a i) : a (i + 1) ≤ z := by
  apply local_greedy_minimum a ha _ _ sz free
  intro p pp _ pd
  rw [Nat.add_sub_cancel] at pd
  have ps := (prime_mem pp (ha.1.2.1 i).1).mpr pd
  rw [show i + 1 - 2 = i - 1 by omega, or_iff_right (by omega : i + 1 ≠ 1),
    ← prime_mem pp sz.1, ← prime_mem pp (ha.1.2.1 (i - 1)).1]
  constructor
  · intro h
    have h' : p ∈ z.primeFactors ∩ supp a i := mem_inter.mpr ⟨h, ps⟩
    rw [ok] at h'
    exact (mem_sdiff.mp h').2
  · intro h
    have h' : p ∈ start a i := mem_sdiff.mpr ⟨ps, h⟩
    rw [← ok] at h'
    exact (mem_inter.mp h').1

private lemma offer_subset (ha : IsLexLeast a) (hi : 1 < i) {z : ℕ} (sz : S z)
    (free : ∀ j < i, a j ≠ z)
    (lo : finish a i ⊆ z.primeFactors) (up : z.primeFactors ⊆ supp a i) : a i ≤ z := by
  have eq := following ha (show 0 < i - 1 by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at eq
  have ok : z.primeFactors ∩ supp a (i - 1) = start a (i - 1) := by
    change finish a i = start a (i - 1) at eq
    rw [← eq]
    ext p
    exact ⟨fun h => mem_inter.mpr ⟨up (mem_inter.mp h).1, (mem_inter.mp h).2⟩,
      fun h => mem_inter.mpr ⟨lo h, (mem_inter.mp h).2⟩⟩
  simpa [Nat.sub_add_cancel (show 1 ≤ i by omega)] using
    offer ha (show 0 < i - 1 by omega) sz
      (by rwa [Nat.sub_add_cancel (show 1 ≤ i by omega)]) ok

private lemma prod_pos_of_primes (ht : primes T) : 0 < T.prod id :=
  prod_pos fun p h => (ht p h).pos

/-- A repeated prime q and a different prime p of exponent one make
a legal candidate. -/
private lemma candidate (ht : primes T) (pt : p ∈ T) (pq : p ≠ q)
    (hq : Nat.Prime q) {e : ℕ} (he : 2 ≤ e) :
    S (q ^ e * T.prod id) ∧ (q ^ e * T.prod id).primeFactors = insert q T := by
  have hp := ht p pt
  have pos := prod_pos_of_primes ht
  refine ⟨⟨Nat.mul_pos (pow_pos hq.pos _) pos, ?_, ?_⟩, ?_⟩
  · intro sq
    apply Nat.squarefree_iff_prime_squarefree.mp sq q hq
    rw [← pow_two]
    exact dvd_mul_of_dvd_left (pow_dvd_pow q he) _
  · intro powerful
    have form : q ^ e * T.prod id = p * (q ^ e * (T.erase p).prod id) := by
      rw [← T.mul_prod_erase id pt]
      simp only [id_eq]
      ring
    rw [form] at powerful
    have bad := powerful p hp (dvd_mul_right _ _)
    rw [pow_two] at bad
    rcases hp.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left hp.pos bad) with h | h
    · exact pq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))
    · obtain ⟨r, hr, d⟩ := (hp.prime.dvd_finsetProd_iff id).mp h
      have eq := (Nat.prime_dvd_prime_iff_eq hp (ht r (mem_erase.mp hr).2)).mp d
      exact (mem_erase.mp hr).1 eq.symm
  · rw [Nat.primeFactors_mul (pow_pos hq.pos e).ne' pos.ne',
      Nat.primeFactors_pow _ (by omega : e ≠ 0), hq.primeFactors]
    have prodeq : (T.prod id).primeFactors = T := Nat.primeFactors_prod ht
    rw [prodeq, singleton_union]

private lemma pair_candidate (hp : Nat.Prime p) (pq : p ≠ q)
    (hq : Nat.Prime q) {e : ℕ} (he : 2 ≤ e) :
    S (q ^ e * p) ∧ (q ^ e * p).primeFactors = {q, p} := by
  have ht : primes {p} := by simpa [primes]
  simpa using candidate ht (mem_singleton_self p) pq hq he

private lemma product_lower (ha : IsLexLeast a) (sub : T ⊆ supp a i) :
    T.prod id ≤ a i :=
  Nat.le_of_dvd (ha.1.2.1 i).1
    ((prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd _))

private lemma extra_lower (ha : IsLexLeast a) (sub : T ⊆ supp a i)
    (qs : q ∈ supp a i) (qt : q ∉ T) : q * T.prod id ≤ a i := by
  have le := product_lower ha (insert_subset qs sub)
  rwa [prod_insert qt, id_eq] at le

private lemma two_lower (ha : IsLexLeast a) (ps : p ∈ supp a i)
    (qs : q ∈ supp a i) (ne : q ≠ p) : q * p ≤ a i := by
  simpa using extra_lower ha (singleton_subset_iff.mpr ps) qs (by simp [ne])

/-- Suppose T includes the required primes and a prime p. If p has
not previously occurred with any of the extra primes, there is at
most one extra. Indeed two extras r < s are beaten by repeating r. -/
private lemma one_extra (ha : IsLexLeast a) (hi : 1 < i) (pt : p ∈ T)
    (lo : finish a i ⊆ T) (up : T ⊆ supp a i)
    (new : ∀ j < i, p ∈ supp a j → ∀ q ∈ supp a i \ T, q ∉ supp a j) :
    (supp a i \ T).card ≤ 1 := by
  have ht : primes T := fun r h => prime_supp a i r (up h)
  have no (r s : ℕ) (hr : r ∈ supp a i \ T) (hs : s ∈ supp a i \ T) (rs : r < s) :
      False := by
    have rp := prime_supp a i r (mem_sdiff.mp hr).1
    have pr : p ≠ r := fun eq => (mem_sdiff.mp hr).2 (eq ▸ pt)
    obtain ⟨sz, eq⟩ := candidate ht pt pr rp (le_refl 2)
    have le : a i ≤ r ^ 2 * T.prod id := by
      apply offer_subset ha hi sz
      · intro j hj ej
        have se : supp a j = insert r T := by rw [supp, ej, eq]
        apply new j hj (by rw [se]; exact mem_insert_of_mem pt) r hr
        rw [se]
        exact mem_insert_self _ _
      · rw [eq]
        exact lo.trans (subset_insert _ _)
      · rw [eq]
        exact insert_subset (mem_sdiff.mp hr).1 up
    have low := extra_lower ha (insert_subset (mem_sdiff.mp hr).1 up) (mem_sdiff.mp hs).1
      (by simp [rs.ne', (mem_sdiff.mp hs).2])
    rw [prod_insert (mem_sdiff.mp hr).2, id_eq, ← mul_assoc] at low
    rw [pow_two] at le
    exact (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right rs rp.pos)
      (prod_pos_of_primes ht)).not_ge (low.trans le)
  apply card_le_one.mpr
  intro r hr s hs
  exact le_antisymm (le_of_not_gt (no s r hs hr)) (le_of_not_gt (no r s hr hs))


private lemma supp_bound {B : ℕ} (ha : IsLexLeast a)
    (small : i ≤ B) (mem : p ∈ supp a i) : p ≤ (range (B + 1)).sup a :=
  (Nat.le_of_dvd (ha.1.2.1 i).1 (Nat.dvd_of_mem_primeFactors mem)).trans
    (le_sup (f := a) (mem_range.mpr (by omega)))

/-- The earlier of 4v and 9v, for a large prime v, would have to start
a v-run. If the small prime is finishing, the other multiple is a legal
successor. If it is starting, one more copy of that prime works.
Either way, the next entry is too small to start another large run. -/
private lemma no_small_multiple (ha : IsLexLeast a) (esc : Escapes a) :
    ∃ M : ℕ, 27 ≤ M ∧ ∀ v > M, Nat.Prime v → ∀ i, a i ≠ 2 ^ 2 * v := by
  classical
  obtain ⟨N, late⟩ := eventually_atTop.mp (esc 27)
  refine ⟨(range (N + 1)).sup a + 27, by omega, ?_⟩
  intro v large pv n hn
  have occ : ∃ j, a j = 2 ^ 2 * v ∨ a j = 3 ^ 2 * v := ⟨n, Or.inl hn⟩
  let i := Nat.find occ
  obtain ⟨r, s, hr, hs, rs, r3, s3, ei, first⟩ :
      ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r ≤ 3 ∧ s ≤ 3 ∧
        a i = r ^ 2 * v ∧ ∀ j < i, a j ≠ s ^ 2 * v := by
    rcases Nat.find_spec occ with h | h
    · exact ⟨2, 3, Nat.prime_two, Nat.prime_three, by decide, by decide, by decide, h,
        fun j hj e => Nat.find_min occ hj (Or.inr e)⟩
    · exact ⟨3, 2, Nat.prime_three, Nat.prime_two, by decide, by decide, by decide, h,
        fun j hj e => Nat.find_min occ hj (Or.inl e)⟩
  have vs : v ≠ s := by omega
  have vr : v ≠ r := by omega
  have si : supp a i = {r, v} := by
    rw [supp, ei, (pair_candidate pv vr hr (le_refl 2)).2]
  have vi : v ∈ supp a i := by simp [si]
  have big : N < i := by
    by_contra! small
    have := supp_bound ha small vi
    omega
  have pos : 0 < i := by omega
  have few : (supp a i).card ≤ 2 := by simp [si, vr.symm]
  obtain ⟨w, hw, wbig⟩ := late i big.le
    ((card_le_card inter_subset_left).trans (by omega : (supp a i).card ≤ 27))
  have vw : v ∈ start a i := by
    have mem := (mem_sdiff.mp hw).1
    rw [si] at mem
    have eq : w = v := by simp only [mem_insert, mem_singleton] at mem; omega
    exact eq ▸ hw
  have vn : v ∈ supp a (i + 1) := by
    rw [← transition ha pos] at vw
    exact (mem_inter.mp vw).1
  have bound : a (i + 1) ≤ 27 * v := by
    by_cases ru : r ∈ start a i
    · have full : start a i = supp a i := by
        refine Subset.antisymm sdiff_subset ?_
        rw [si]
        exact insert_subset ru (singleton_subset_iff.mpr vw)
      obtain ⟨z, ez⟩ := pair_candidate pv vr hr (show 2 ≤ 3 by decide)
      refine le_trans (offer ha pos z ?_ ?_)
        (Nat.mul_le_mul_right v (by simpa using Nat.pow_le_pow_left r3 3))
      · intro j hj ej
        have smaller : a i < a j := by
          rw [ei, ej]
          exact Nat.mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hr.one_lt (by decide)) pv.pos
        have same : supp a i = supp a j := by rw [si, supp, ej, ez]
        obtain ⟨k, hk, ek⟩ := smaller_values_already_occur a ha j (a i) (ha.1.2.1 i)
          (fun p pp => by
            rw [← prime_mem pp (ha.1.2.1 i).1, ← prime_mem pp (ha.1.2.1 j).1]
            exact Iff.of_eq (congrArg (fun t : Finset ℕ => p ∈ t) same)) smaller
        have := ha.1.1 ek
        omega
      · rw [ez, full, si, inter_self]
    · obtain ⟨z, ez⟩ := pair_candidate pv vs hs (le_refl 2)
      refine le_trans (offer ha pos z ?_ ?_)
        (Nat.mul_le_mul_right v ((Nat.pow_le_pow_left s3 2).trans (by decide)))
      · intro j hj ej
        rcases (show j < i ∨ j = i by omega) with h | rfl
        · exact first j h ej
        · have eq : supp a i = {s, v} := by rw [supp, ej, ez]
          have : r ∈ ({s, v} : Finset ℕ) := eq ▸ (by simp [si] : r ∈ supp a i)
          simp [rs, vr.symm] at this
      · rw [ez]
        ext p
        by_cases ep : p = v
        · subst p
          simp [vi, vw]
        by_cases ep' : p = r
        · subst p
          simp [rs, ep, ru]
        have out : p ∉ supp a i := by simp [si, ep, ep']
        have no : p ∉ start a i := fun h => out (mem_sdiff.mp h).1
        simp [out, no]
  have few' : (finish a (i + 1)).card ≤ 27 := by
    rw [transition ha pos]
    exact (card_le_card sdiff_subset).trans (by omega : (supp a i).card ≤ 27)
  obtain ⟨u, hu, ub⟩ := late (i + 1) (by omega) few'
  have uv : u ≠ v := by
    intro e
    apply (mem_sdiff.mp hu).2
    rw [Nat.add_sub_cancel, e]
    exact vi
  exact (Nat.mul_lt_mul_of_pos_right ub pv.pos).not_ge
    ((two_lower ha vn (mem_sdiff.mp hu).1 uv).trans bound)


private lemma late_debut (ha : IsLexLeast a) (esc : Escapes a) (N : ℕ) :
    ∃ i p, N + 1 < i ∧ 2 < p ∧ p ∈ supp a i ∧ ∀ j < i, p ∉ supp a j := by
  classical
  have unbounded (B : ℕ) : ∃ i p, p ∈ supp a i ∧ B < p := by
    by_contra! bounded
    obtain ⟨i, hi⟩ := (esc (B + 1)).exists
    have sub : finish a i ⊆ range (B + 1) := by
      intro p h
      exact mem_range.mpr (Nat.lt_succ_of_le (bounded i p (mem_inter.mp h).1))
    obtain ⟨p, hp, big⟩ := hi (by simpa using card_le_card sub)
    have := bounded i p (mem_sdiff.mp hp).1
    omega
  obtain ⟨j, p, pj, big⟩ := unbounded ((range (N + 2)).sup a + 2)
  have occ : ∃ i, p ∈ supp a i := ⟨j, pj⟩
  refine ⟨Nat.find occ, p, ?_, by omega, Nat.find_spec occ, fun _ h => Nat.find_min occ h⟩
  by_contra! early
  have h := supp_bound ha early (Nat.find_spec occ)
  rw [show N + 1 + 1 = N + 2 by omega] at h
  omega

/-- The first entry containing p starts at most one further run.
Its successor has at most one start in all. -/
private lemma debut_counts (ha : IsLexLeast a) (hi : 1 < i) (pi : p ∈ supp a i)
    (new : ∀ j < i, p ∉ supp a j) :
    p ∈ finish a (i + 1) ∧ (finish a (i + 1)).card ≤ 2 ∧
    (start a (i + 1)).card ≤ 1 := by
  have pos : 0 < i := by omega
  have prev : p ∉ supp a (i - 1) := new _ (by omega)
  have pn : p ∈ finish a (i + 1) := by
    rw [transition ha pos]
    exact mem_sdiff.mpr ⟨pi, prev⟩
  refine ⟨pn, ?_, ?_⟩
  · let T := insert p (finish a i)
    have one : (supp a i \ T).card ≤ 1 :=
      one_extra ha hi (mem_insert_self p _) (subset_insert _ _)
        (insert_subset pi inter_subset_left) (fun j hj h => (new j hj h).elim)
    have sub : start a i ⊆ insert p (supp a i \ T) := by
      intro q hq
      by_cases e : q = p
      · exact mem_insert.mpr (Or.inl e)
      obtain ⟨h, nh⟩ := mem_sdiff.mp hq
      exact mem_insert_of_mem (mem_sdiff.mpr ⟨h, by simp [T, finish, e, nh]⟩)
    rw [transition ha pos]
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by omega))
  · have sub : start a (i + 1) ⊆ supp a (i + 1) \ finish a (i + 1) := by
      intro q hq
      obtain ⟨h, nh⟩ := mem_sdiff.mp hq
      exact mem_sdiff.mpr ⟨h, fun f => nh (mem_inter.mp f).2⟩
    apply (card_le_card sub).trans
    apply one_extra ha (by omega) pn (Subset.refl _) inter_subset_left
    intro j hj pj q hq qj
    have e : j = i := by
      by_contra h
      exact new j (by omega) pj
    subst j
    exact (mem_sdiff.mp hq).2 (mem_inter.mpr ⟨(mem_sdiff.mp hq).1, by simpa using qj⟩)

/-- If 2 finishes alongside the debuting prime, two inexpensive labels
on just the finishing primes compete for the second place. At most one
of them could have been used before it. -/
private lemma two_not_finishing (ha : IsLexLeast a) (hi : 0 < i) (big : 2 < p)
    (pn : p ∈ finish a (i + 1)) (new : ∀ j < i, p ∉ supp a j)
    {v : ℕ} (vn : v ∈ start a (i + 1)) (hv : 8 < v) : 2 ∉ finish a (i + 1) := by
  intro two
  let U := finish a (i + 1)
  have pu : primes U := fun r hr => prime_supp a _ r (mem_inter.mp hr).1
  have pos := prod_pos_of_primes pu
  obtain ⟨e, low, high, diff⟩ :
      ∃ e : ℕ, 2 ≤ e ∧ e ≤ 3 ∧ a i ≠ 2 ^ e * U.prod id := by
    by_cases h : a i = 2 ^ 2 * U.prod id
    · refine ⟨3, by decide, le_rfl, ?_⟩
      rw [h]
      exact (Nat.mul_lt_mul_of_pos_right (by decide : (2 : ℕ) ^ 2 < 2 ^ 3) pos).ne
    exact ⟨2, le_rfl, by decide, h⟩
  obtain ⟨sz, ez⟩ := candidate pu pn big.ne' Nat.prime_two low
  rw [insert_eq_of_mem two] at ez
  have le : a (i + 1) ≤ 2 ^ e * U.prod id := by
    apply offer ha hi sz
    · intro j hj ej
      by_cases ji : j = i
      · exact diff (ji ▸ ej)
      apply new j (by omega)
      rw [supp, ej, ez]
      exact pn
    · have sub : U ⊆ supp a i := by
        simpa only [U, finish, Nat.add_sub_cancel] using
          (inter_subset_right : supp a (i + 1) ∩ supp a i ⊆ supp a i)
      rw [ez, inter_eq_left.mpr sub]
      exact transition ha hi
  have vu : v ∉ U := fun h => (mem_sdiff.mp vn).2 (mem_inter.mp h).2
  have lower := extra_lower ha (show U ⊆ supp a (i + 1) from inter_subset_left)
    (mem_sdiff.mp vn).1 vu
  have powle : 2 ^ e ≤ (8 : ℕ) := Nat.pow_le_pow_right (by decide) high
  exact (Nat.mul_lt_mul_of_pos_right (powle.trans_lt hv) pos).not_ge (lower.trans le)

private lemma no_escape (ha : IsLexLeast a) (esc : Escapes a) : False := by
  obtain ⟨M, mm, small⟩ := no_small_multiple ha esc
  obtain ⟨N, late⟩ := eventually_atTop.mp (esc M)
  obtain ⟨i, p, hi, big, pi, new⟩ := late_debut ha esc N
  obtain ⟨pn, few, one⟩ := debut_counts ha (by omega) pi new
  obtain ⟨v, vn, large⟩ := late (i + 1) (by omega) (by omega)
  have pv := prime_supp a _ v (mem_sdiff.mp vn).1
  have two := two_not_finishing ha (by omega) big pn new vn (by omega)
  have eq : start a (i + 1) = {v} :=
    eq_singleton_iff_unique_mem.mpr ⟨vn, fun w hw => card_le_one.mp one w hw v vn⟩
  have vs := (mem_sdiff.mp vn).1
  have out : 2 ∉ supp a (i + 1) := by
    intro h
    have mem : 2 ∈ start a (i + 1) := mem_sdiff.mpr ⟨h, fun f => two (mem_inter.mpr ⟨h, f⟩)⟩
    rw [eq, mem_singleton] at mem
    omega
  obtain ⟨sz, ez⟩ := pair_candidate pv (by omega) Nat.prime_two (le_refl 2)
  have le : a (i + 1 + 1) ≤ 2 ^ 2 * v := by
    apply offer ha (by omega : 0 < i + 1) sz (fun j _ => small v large pv j)
    rw [ez, eq]
    ext q
    by_cases e : q = 2
    · subst q
      simp [out, show 2 ≠ v by omega]
    simp only [mem_insert, mem_singleton, mem_inter, e, false_or]
    exact ⟨And.left, fun h => ⟨h, h.symm ▸ vs⟩⟩
  have tr := transition ha (show 0 < i + 1 by omega)
  have next : v ∈ supp a (i + 1 + 1) := (mem_inter.mp (tr.symm ▸ vn :
    v ∈ finish a (i + 1 + 1))).1
  obtain ⟨q, hq, qbig⟩ := late (i + 1 + 1) (by omega) (by rw [tr]; omega)
  have qv : q ≠ v := by
    intro e
    apply (mem_sdiff.mp hq).2
    rw [Nat.add_sub_cancel, e]
    exact vs
  exact (Nat.mul_lt_mul_of_pos_right (show 2 ^ 2 < q by omega) pv.pos).not_ge
    ((two_lower ha next (mem_sdiff.mp hq).1 qv).trans le)

end PrimeRunVC

theorem OMA.solution : OMA.R_oeis_a397128_R2_H2_R1.H1 := by
  intro a ha X hc hp trace
  obtain ⟨W, hw⟩ := PrimeRunVC.spread ha hc hp trace
  exact PrimeRunVC.no_escape ha (PrimeRunVC.escape ha hw)

