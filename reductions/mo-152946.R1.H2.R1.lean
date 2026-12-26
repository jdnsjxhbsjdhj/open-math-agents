import OMAReductions.R_mo_152946_R1

/-!
# Distinct prime divisors in the part of an iterate feeding one prime

Reduction mo-152946.R1.H2.R1 of step mo-152946.R1.H2
Credit: @kimihiro64. Source: Kovács and Soltész, MathOverflow 152946.
Uses PrimeTransfer by @jh005479-sudo in the merged R1.
The two-time parity observation is also used in @Aranduil's PR #280578.

Draw q → r when r divides the positive exponent of q. Count each edge once,
regardless of the power of r. A large indegree at p forces excess outdegree
even when restricted to vertices with a path to p. All vertices can be
required to have large labels and permanently large exponents after the step.
-/

open OMA.S_mo_152946 PrimeTransfer Finset

namespace OMA.R_mo_152946_R1_H2_R1

/-- The deficit of vertices with no incoming edge is charged only once.
Loops are allowed and the distinguished column is counted separately. -/
lemma incidence (S Z : Finset ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P]
    (p : ℕ) (hp : p ∈ S)
    (live : ∀ r ∈ S, r ≠ p → r ∉ Z → ∃ q ∈ S, P q r) :
    (S.filter (fun q => P q p)).card ≤
      (∑ q ∈ S, ((S.filter (P q)).card - 1)) + Z.card + 1 := by
  let I (r : ℕ) := (S.filter (fun q => P q r)).card
  let O (q : ℕ) := (S.filter (P q)).card
  have eq : ∑ r ∈ S, I r = ∑ q ∈ S, O q := by
    have count (Q : ℕ → Prop) [DecidablePred Q] :
        (S.filter Q).card = ∑ r ∈ S, if Q r then 1 else 0 := by
      rw [← sum_filter]
      simp
    calc
      _ = ∑ r ∈ S, ∑ q ∈ S, if P q r then 1 else 0 :=
        sum_congr rfl fun r _ => count (fun q => P q r)
      _ = ∑ q ∈ S, ∑ r ∈ S, if P q r then 1 else 0 := sum_comm
      _ = _ := sum_congr rfl fun q _ => (count (P q)).symm
  have small : (S.erase p \ Z).card ≤ ∑ r ∈ S.erase p, I r := by
    calc
      _ = ∑ _r ∈ S.erase p \ Z, 1 := by simp
      _ ≤ ∑ r ∈ S.erase p \ Z, I r := by
        apply sum_le_sum
        intro r hr
        obtain ⟨m,nz⟩ := mem_sdiff.mp hr
        obtain ⟨q,hq,edge⟩ := live r (mem_erase.mp m).2 (mem_erase.mp m).1 nz
        exact card_pos.mpr ⟨q,mem_filter.mpr ⟨hq,edge⟩⟩
      _ ≤ _ := sum_le_sum_of_subset (sdiff_subset ..)
  have cap : ∑ q ∈ S, O q ≤ (∑ q ∈ S, (O q - 1)) + S.card := by
    calc
      _ ≤ ∑ q ∈ S, (O q - 1 + 1) := sum_le_sum fun q _ => by omega
      _ = _ := by simp [sum_add_distrib]
  have loss := le_card_sdiff Z (S.erase p)
  have remove := card_erase_add_one hp
  have split := add_sum_erase S I hp
  change I p ≤ (∑ q ∈ S, (O q - 1)) + Z.card + 1
  omega

lemma branching (S : Finset ℕ) (O : ℕ → ℕ) (d : ℕ)
    (excess : d*d < ∑ q ∈ S, (O q - 1)) :
    (∃ q ∈ S, d < O q) ∨ d < (S.filter fun q => 1 < O q).card := by
  by_contra! h
  obtain ⟨each,few⟩ := h
  let A := S.filter fun q => 1 < O q
  have eq : ∑ q ∈ A, (O q - 1) = ∑ q ∈ S, (O q - 1) := by
    refine sum_subset (filter_subset _ _) ?_
    intro q hq nq
    have ne : ¬ 1 < O q := fun z => nq (mem_filter.mpr ⟨hq,z⟩)
    omega
  apply excess.not_ge
  rw [← eq]
  calc
    _ ≤ ∑ _q ∈ A, d := sum_le_sum fun q hq =>
      (Nat.sub_le _ _).trans (each q (mem_filter.mp hq).1)
    _ = A.card * d := by simp
    _ ≤ d*d := Nat.mul_le_mul_right d few

lemma supply {n : ℕ}
    (b : ∃ B, ∀ t : ℕ, (f^[t] n).factorization 2 ≤ B) :
    ∃ T, ∀ t ≥ T, ∃ Z : Finset ℕ, Z.card ≤ 2 ∧ ∀ r : ℕ, r ≠ 2 →
      1 < (f^[t] n).factorization r → r ∉ Z →
      ∃ q ∈ (f^[t] n).primeFactors, 0 < ((f^[t] n).factorization q).factorization r := by
  obtain ⟨T,h⟩ := eventual_parity (n := n) b
  let W (s : ℕ) := (f^[s] n).primeFactors.filter fun q =>
    q ≠ 2 ∧ 2 ∣ (f^[s] n).factorization q
  have one (s : ℕ) (hs : T ≤ s) : (W s).card ≤ 1 := by
    apply card_le_one.mpr
    intro q hq r hr
    obtain ⟨a,u,v⟩ := mem_filter.mp hq
    obtain ⟨a',u',v'⟩ := mem_filter.mp hr
    exact (h s hs).2 q a r a' u u' v v'
  refine ⟨T, ?_⟩
  intro t ht
  refine ⟨W t ∪ W (t+1), (card_union_le _ _).trans
    (Nat.add_le_add (one t ht) (one (t+1) (by omega))), ?_⟩
  intro r ne hi nz
  by_contra! no
  have drop : (f^[t+1] n).factorization r = (f^[t] n).factorization r - 1 := by
    rw [Function.iterate_succ_apply', valuation_formula, sum_eq_zero, Nat.add_zero]
    exact fun q hq => Nat.eq_zero_of_le_zero (no q hq)
  have m (s : ℕ) (pos : 0 < (f^[s] n).factorization r) :
      r ∈ (f^[s] n).primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff]
    exact pos.ne'
  apply nz
  by_cases ev : 2 ∣ (f^[t] n).factorization r
  · exact mem_union.mpr (.inl (mem_filter.mpr ⟨m t (by omega),ne,ev⟩))
  · exact mem_union.mpr (.inr (mem_filter.mpr ⟨m (t+1) (by omega),ne,by omega⟩))

lemma late {n : ℕ}
    (b : ¬ ∃ r : ℕ, r.Prime ∧ ¬ ∃ B, ∀ t : ℕ, (f^[t] n).factorization r ≤ B)
    (wide : ∀ D : ℕ, ∃ t p : ℕ, D <
      ((f^[t] n).primeFactors.filter (fun q => 0 < ((f^[t] n).factorization q).factorization p)).card)
    (C D T : ℕ) :
    ∃ t ≥ T, ∃ p > C, p.Prime ∧ D < (f^[t+1] n).factorization p ∧ D <
      ((f^[t] n).primeFactors.filter (fun q => 0 < ((f^[t] n).factorization q).factorization p)).card := by
  obtain ⟨B,hB⟩ := bounded_on_initial (n := n) b C
  let M := ∑ s ∈ range T, f^[s+1] n
  obtain ⟨t,p,h⟩ := wide (max D (max B M))
  have big : max D (max B M) < (f^[t+1] n).factorization p := by
    rw [Function.iterate_succ_apply']
    exact h.trans_le (donor_count_le _ _)
  have hp : p.Prime := by
    by_contra bad
    rw [Nat.factorization_eq_zero_of_not_prime _ bad] at big
    omega
  refine ⟨t,?_,p,?_,hp,by omega,by omega⟩
  · by_contra! earlier
    have le : f^[t+1] n ≤ M := single_le_sum (f := fun s => f^[s+1] n)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr earlier)
    have := exponent_le_number (f^[t+1] n) p
    omega
  · by_contra! small
    have : (f^[t+1] n).factorization p ≤ B := hB p small hp (t+1)
    omega

/-- Use only primes which can send factors to p along a finite chain.
All edges on a witnessing path start at high labels with high exponents.
The gap between the two cutoffs absorbs every possible small-label source. -/
lemma concentration {n : ℕ}
    (b : ¬ ∃ r : ℕ, r.Prime ∧ ¬ ∃ B, ∀ t : ℕ, (f^[t] n).factorization r ≤ B)
    (wide : ∀ D : ℕ, ∃ t p : ℕ, D <
      ((f^[t] n).primeFactors.filter (fun q => 0 < ((f^[t] n).factorization q).factorization p)).card)
    (d : ℕ) :
    ∃ t ≥ d, ∃ p : ℕ, ∃ S : Finset ℕ, p ∈ S ∧
      (∀ r ∈ S, r.Prime ∧ 4*(d+1) < r ∧
        Relation.ReflTransGen (fun q v : ℕ => 4*(d+1) < q ∧
          4*(d+1) < (f^[t] n).factorization q ∧
          0 < ((f^[t] n).factorization q).factorization v) r p ∧
        (∀ u ≥ t+1, 4*(d+1) < (f^[u] n).factorization r)) ∧
      d < (S.filter fun q => 0 < ((f^[t] n).factorization q).factorization p).card ∧
      d*d < ∑ q ∈ S, ((S.filter fun v =>
        0 < ((f^[t] n).factorization q).factorization v).card - 1) := by
  classical
  have two : ∃ B, ∀ t : ℕ, (f^[t] n).factorization 2 ≤ B := by
    by_contra bad
    exact b ⟨2,Nat.prime_two,bad⟩
  obtain ⟨T,hT⟩ := supply two
  obtain ⟨U,hU⟩ := common_barriers (n := n) two
  let L := 4*(d+1)
  have l2 : 2 < L := by unfold L; omega
  obtain ⟨B,hB⟩ := bounded_on_initial (n := n) b L
  let C := max B L
  let D := d*d + (C+3) + 1 + d
  obtain ⟨t,ht,p,hp,pr,top,many⟩ := late b wide C D (max d (max U T))
  obtain ⟨Z,hZ,alive⟩ := hT t (by omega)
  let x := f^[t] n
  let P (q r : ℕ) := 0 < (x.factorization q).factorization r
  let : DecidableRel P := fun q r => inferInstanceAs (Decidable (0 < (x.factorization q).factorization r))
  let Q (q r : ℕ) := L < q ∧ L < x.factorization q ∧ P q r
  let S := insert p (x.primeFactors.filter fun q => L < q ∧ L < x.factorization q ∧
    Relation.ReflTransGen Q q p)
  have inside : p ∈ S := mem_insert_self ..
  have props (r : ℕ) (hr : r ∈ S) : r.Prime ∧ L < r ∧
      Relation.ReflTransGen Q r p ∧ (r = p ∨ L < x.factorization r) := by
    rcases mem_insert.mp hr with rfl|hr'
    · exact ⟨pr,by omega,.refl,.inl rfl⟩
    obtain ⟨mem,lr,high,path⟩ := mem_filter.mp hr'
    exact ⟨Nat.prime_of_mem_primeFactors mem,lr,path,.inr high⟩
  have incoming (r : ℕ) (hr : r ∈ S) (cr : C < r) (q : ℕ) (hq : q ∈ x.primeFactors)
      (edge : P q r) : q ∈ S := by
    have pos : 0 < x.factorization q := lt_of_lt_of_le edge (exponent_le_number _ _)
    have dv : r ∣ x.factorization q := Nat.dvd_of_mem_primeFactors (by
      rw [← Nat.support_factorization,Finsupp.mem_support_iff]
      exact ne_of_gt edge)
    have le := Nat.le_of_dvd pos dv
    have qbig : L < q := by
      by_contra! h
      have : x.factorization q ≤ B := hB q h (Nat.prime_of_mem_primeFactors hq) t
      omega
    have big : L < x.factorization q := by omega
    have path := (props r hr).2.2.1
    exact mem_insert_of_mem (mem_filter.mpr ⟨hq,qbig,big,
      Relation.ReflTransGen.head (show Q q r from ⟨qbig,big,edge⟩) path⟩)
  have huge : D < (S.filter fun q => P q p).card := by
    apply lt_of_lt_of_le many
    apply card_le_card
    intro q hq
    obtain ⟨m,u⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨incoming p inside hp q m u,u⟩
  have count := incidence S (Z ∪ range (C+1)) P p inside (by
    intro r hr ne nz
    simp only [mem_union,mem_range] at nz
    obtain ⟨_,lr,_,alt⟩ := props r hr
    have high : 1 < x.factorization r := by omega
    obtain ⟨q,hq,edge⟩ := alive r (by omega) high (by intro h; exact nz (.inl h))
    exact ⟨q,incoming r hr (by omega) q hq edge,edge⟩)
  have cost : (Z ∪ range (C+1)).card ≤ C+3 := by
    have := card_union_le Z (range (C+1))
    rw [card_range] at this
    omega
  refine ⟨t,by omega,p,S,inside,?_,?_,?_⟩
  · intro r hr
    obtain ⟨prime,lr,path,alt⟩ := props r hr
    refine ⟨prime,lr,path,?_⟩
    intro u hu
    rcases alt with rfl|high
    · exact hU (t+1) (by omega) r (by omega) (d+1) (by omega)
        (show L < (f^[t+1] n).factorization r by omega) u hu
    · exact hU t (by omega) r (by omega) (d+1) (by omega) high u (by omega)
  · exact lt_trans (show d < D by omega) huge
  · change d*d < ∑ q ∈ S, ((S.filter (P q)).card - 1)
    omega

/-- One vertex sends to arbitrarily many vertices in the same set. -/
def H1 : Prop := ∀ n : ℕ,
  (∀ k : ℕ, ∃ d ≥ k,
    ∃ t ≥ d, ∃ p : ℕ, ∃ S : Finset ℕ, p ∈ S ∧
      (∀ r ∈ S, r.Prime ∧ 4*(d+1) < r ∧
        Relation.ReflTransGen (fun q v : ℕ => 4*(d+1) < q ∧
          4*(d+1) < (f^[t] n).factorization q ∧
          0 < ((f^[t] n).factorization q).factorization v) r p ∧
        (∀ u ≥ t+1, 4*(d+1) < (f^[u] n).factorization r)) ∧
      d < (S.filter fun q => 0 < ((f^[t] n).factorization q).factorization p).card ∧
      (∃ q ∈ S, d < (S.filter fun v =>
        0 < ((f^[t] n).factorization q).factorization v).card)) →
    ∃ r : ℕ, r.Prime ∧ ¬ ∃ B, ∀ t : ℕ, (f^[t] n).factorization r ≤ B

/-- Many vertices each send to at least two vertices in the same set. -/
def H2 : Prop := ∀ n : ℕ,
  (∀ k : ℕ, ∃ d ≥ k,
    ∃ t ≥ d, ∃ p : ℕ, ∃ S : Finset ℕ, p ∈ S ∧
      (∀ r ∈ S, r.Prime ∧ 4*(d+1) < r ∧
        Relation.ReflTransGen (fun q v : ℕ => 4*(d+1) < q ∧
          4*(d+1) < (f^[t] n).factorization q ∧
          0 < ((f^[t] n).factorization q).factorization v) r p ∧
        (∀ u ≥ t+1, 4*(d+1) < (f^[u] n).factorization r)) ∧
      d < (S.filter fun q => 0 < ((f^[t] n).factorization q).factorization p).card ∧
      d < (S.filter fun q => 1 < (S.filter fun v =>
        0 < ((f^[t] n).factorization q).factorization v).card).card) →
    ∃ r : ℕ, r.Prime ∧ ¬ ∃ B, ∀ t : ℕ, (f^[t] n).factorization r ≤ B

/-- The two cases also follow from the original step. In particular the
reduction does not assume a stronger conjecture about unrelated orbits. -/
theorem necessary (step : OMA.R_mo_152946_R1.H2) : H1 ∧ H2 := by
  constructor
  all_goals
    intro n bad
    apply step n
    intro k
    obtain ⟨d,hk,t,_,p,S,_,_,many,_⟩ := bad k
    refine ⟨t,p,?_⟩
    apply lt_of_le_of_lt hk
    apply lt_of_lt_of_le many
    apply card_le_card
    intro q hq
    obtain ⟨_,edge⟩ := mem_filter.mp hq
    have pos : 0 < (f^[t] n).factorization q := edge.trans_le (exponent_le_number _ _)
    have mem : q ∈ (f^[t] n).primeFactors := by
      rw [← Nat.support_factorization,Finsupp.mem_support_iff]
      exact pos.ne'
    exact mem_filter.mpr ⟨mem,edge⟩

theorem main : H1 → H2 → OMA.R_mo_152946_R1.H2 := by
  intro one many n wide
  change ∀ D : ℕ, ∃ t p : ℕ, D <
    ((f^[t] n).primeFactors.filter (fun q => 0 < ((f^[t] n).factorization q).factorization p)).card at wide
  change ∃ r : ℕ, r.Prime ∧ ¬ ∃ B, ∀ t : ℕ, (f^[t] n).factorization r ≤ B
  by_contra b
  obtain ⟨k,hk⟩ := not_forall.mp (mt (one n) b)
  obtain ⟨l,hl⟩ := not_forall.mp (mt (many n) b)
  let d := max k l
  obtain ⟨t,ht,p,S,hp,good,large,excess⟩ := concentration b wide d
  let O (q : ℕ) := (S.filter fun v => 0 < ((f^[t] n).factorization q).factorization v).card
  rcases branching S O d excess with a|a
  · exact hk ⟨d,le_max_left ..,t,ht,p,S,hp,good,large,a⟩
  · exact hl ⟨d,le_max_right ..,t,ht,p,S,hp,good,large,a⟩

end OMA.R_mo_152946_R1_H2_R1
