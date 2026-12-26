import OMAReductions.R_oeis_a397128_R2

/-!
# Missing supports cannot realize all four traces on a pair

Credit: @vavo. Uses the local and exact-support criteria of @jh005479-sudo
in R2. The trace approach starts from @brennanmceachran's root desk notes
2405801 and 2405861. Here we propagate a shattered pair to arbitrary fresh
extensions, then use fresh witnesses to shatter even the seed support.
-/

namespace OMA.R_oeis_a397128_R2_H1_R1
open OMA.S_oeis_a397128 ParallelPrimeRuns Finset Filter
open scoped Classical

/-- Some fixed support recurs at unbounded values. -/
def H1 : Prop := ∀ a : ℕ → ℕ, IsLexLeast a →
  ∃ Z : Finset ℕ, ∀ b : ℕ, ∃ i, b < a i ∧ (a i).primeFactors = Z

/-- Transfer from full coverage of one mixed class to the pair. -/
def H2 : Prop := ∀ a : ℕ → ℕ, IsLexLeast a → ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
  (∀ m : ℕ, S m → p ∣ m → ¬ q ∣ m → ∃ i, a i = m) →
  ∀ m : ℕ, S m → m.primeFactors = {p,q} → ∃ i, a i = m

/-- Transfer from full coverage away from both primes to the pair. -/
def H3 : Prop := ∀ a : ℕ → ℕ, IsLexLeast a → ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
  (∀ m : ℕ, S m → ¬ p ∣ m → ¬ q ∣ m → ∃ i, a i = m) →
  ∀ m : ℕ, S m → m.primeFactors = {p,q} → ∃ i, a i = m

variable {a : ℕ → ℕ}

lemma large_index (a : ℕ → ℕ) {Z : Finset ℕ}
    (h : ∀ b : ℕ, ∃ i, b < a i ∧ (a i).primeFactors = Z)
    (he : ∀ᶠ i in atTop, (a i).primeFactors ≠ Z) : False := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 he
  obtain ⟨i, hi, hz⟩ := h ((range n).sup a)
  exact hn i (le_of_not_gt fun lt => hi.not_ge (le_sup (f := a) (mem_range.mpr lt))) hz

lemma blocked (ha : IsLexLeast a) {m : ℕ} (hm : S m) (miss : ¬ ∃ i, a i = m) :
    ∀ᶠ k : ℕ in atTop, ¬ (∀ p : ℕ, p.Prime → 0 < k → p ∣ a (k-1) →
      (p ∣ m ↔ k = 1 ∨ ¬ p ∣ a (k-2))) := by
  have h := mt (local_support_criterion a ha m hm).mpr (fun f => miss (f m hm rfl))
  obtain ⟨n, hn⟩ := not_forall.mp h
  exact (eventually_gt_atTop n).mono fun k hk hc => hn ⟨k, hk, hc⟩

lemma factor {m p : ℕ} (hm : S m) (hp : p.Prime) : p ∈ m.primeFactors ↔ p ∣ m := by
  simp [Nat.mem_primeFactors, hp, hm.1.ne']


/- Fresh factors of a recurring extension must all be present at the
preceding position. Otherwise delete one and use the induction hypothesis. -/
set_option maxHeartbeats 1200000 in
lemma propagate (ha : IsLexLeast a) (X E : Finset ℕ) (hx : 2 ≤ X.card)
    (hp : ∀ p ∈ X ∪ E, Nat.Prime p)
    (ht : ∀ B ∈ X.powerset, ∃ m : ℕ, S m ∧ (¬ ∃ i, a i = m) ∧
      m.primeFactors ∩ (X ∪ E) = B) :
    ∃ m : ℕ, S m ∧ (¬ ∃ i, a i = m) ∧ m.primeFactors = X ∪ E := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    obtain ⟨z,hz,ez⟩ := (possible_prime_supports (X ∪ E)).mpr
      ⟨hx.trans (card_le_card subset_union_left),hp⟩
    by_contra no
    have all : ∀ m : ℕ, S m → m.primeFactors = z.primeFactors → ∃ i, a i = m := by
      intro m hm em
      exact Classical.byContradiction fun h => no ⟨m,hm,h,em.trans ez⟩
    have recurs := (coverage_of_each_prime_support a ha z hz).mp all
    rw [ez] at recurs
    have prior : ∀ᶠ k : ℕ in atTop, ∀ u ∈ E, (a k).primeFactors = X ∪ E →
        u ∣ a (k-1) := by
      refine (eventually_all_finset E).mpr fun u hu => ?_
      have sub : X ∪ E.erase u ⊆ X ∪ E := union_subset_union Subset.rfl (erase_subset _ _)
      obtain ⟨m,hm,hmiss,em⟩ := ih (E.erase u) (erase_ssubset hu)
        (fun p h => hp p (sub h)) (by
          intro B hB
          obtain ⟨m,hm,hmiss,htr⟩ := ht B hB
          refine ⟨m,hm,hmiss,?_⟩
          have sb := mem_powerset.mp hB
          exact le_antisymm (by rw [← htr]; exact inter_subset_inter Subset.rfl sub)
            (subset_inter (htr ▸ inter_subset_left) (sb.trans subset_union_left)))
      filter_upwards [blocked ha hm hmiss] with k hk ek
      by_contra hu'
      apply hk
      obtain ⟨g,hg,hfull,hpre⟩ := finite_prefix_completion a ha.1 (k+1)
      have adm := ((admissible_next_iff a ha.1 k (a k)).mp
        ⟨g,hg,hfull,hpre k (by omega),fun j hj => hpre j (by omega)⟩).2.2
      intro p hprime hkpos hd
      rw [← adm p hprime hkpos hd, ← factor hm hprime, ← factor (ha.1.2.1 k) hprime, em, ek]
      have ne : p ≠ u := fun e => hu' (e ▸ hd)
      simp [ne]
    have next : ∀ᶠ k : ℕ in atTop, ∀ B ∈ X.powerset, (a k).primeFactors = X ∪ E →
        (a k).primeFactors \ (a (k-1)).primeFactors ≠ B := by
      refine (eventually_all_finset X.powerset).mpr fun B hB => ?_
      obtain ⟨m,hm,hmiss,htr⟩ := ht B hB
      have shifted : ∀ᶠ k : ℕ in atTop, ¬ (∀ p : ℕ, p.Prime → 0 < k+1 → p ∣ a (k+1-1) →
          (p ∣ m ↔ k+1 = 1 ∨ ¬ p ∣ a (k+1-2))) := by
        obtain ⟨n,hn⟩ := eventually_atTop.mp (blocked ha hm hmiss)
        exact eventually_atTop.mpr ⟨n,fun k hk => hn (k+1) (by omega)⟩
      filter_upwards [shifted,eventually_gt_atTop 0] with k hk hpos ek eB
      apply hk
      intro p hprime _ hd
      rw [Nat.add_sub_cancel] at hd
      have hpk := (factor (ha.1.2.1 k) hprime).mpr hd
      have he : p ∈ m.primeFactors ∩ (X ∪ E) ↔
          p ∈ (a k).primeFactors \ (a (k-1)).primeFactors := by rw [htr,eB]
      have he' : p ∈ m.primeFactors ∩ (X ∪ E) ↔
          p ∈ (a k).primeFactors ∧ p ∉ (a (k-1)).primeFactors :=
        he.trans Finset.mem_sdiff
      simpa only [mem_inter,← ek,hpk,and_true,true_and,factor hm hprime,
        factor (ha.1.2.1 (k-1)) hprime,show k+1 ≠ 1 by omega, false_or,
        show k+1-2 = k-1 by omega] using he'
    apply large_index a recurs
    filter_upwards [prior,next] with k hprev hn ek
    refine hn _ (mem_powerset.mpr ?_) ek rfl
    intro u hu
    obtain ⟨h,hnm⟩ := mem_sdiff.mp hu
    rw [ek] at h
    exact (mem_union.mp h).resolve_right fun hE =>
      hnm ((factor (ha.1.2.1 (k-1)) (hp u h)).mpr (hprev u hE ek))

lemma shift (ha : IsLexLeast a) (X E : Finset ℕ) (hx : 2 ≤ X.card)
    (hp : ∀ p ∈ X ∪ E, Nat.Prime p)
    (ht : ∀ B ∈ X.powerset, ∃ m : ℕ, S m ∧ (¬ ∃ i, a i = m) ∧
      m.primeFactors ∩ (X ∪ E) = B) :
    ∀ B ∈ E.powerset, ∃ m : ℕ, S m ∧ (¬ ∃ i, a i = m) ∧ m.primeFactors = X ∪ B := by
  intro B hB
  have sub : X ∪ B ⊆ X ∪ E := union_subset_union Subset.rfl (mem_powerset.mp hB)
  apply propagate ha X B hx (fun p h => hp p (sub h))
  intro D hD
  obtain ⟨m,hm,miss,eq⟩ := ht D hD
  refine ⟨m,hm,miss,?_⟩
  have ds := mem_powerset.mp hD
  exact Subset.antisymm (by rw [← eq]; exact inter_subset_inter Subset.rfl sub)
    (subset_inter (eq ▸ inter_subset_left) (ds.trans subset_union_left))

lemma fresh (W : Finset ℕ) :
    ∃ Y : Finset ℕ, 2 ≤ Y.card ∧ (∀ p ∈ Y, Nat.Prime p) ∧ Disjoint W Y := by
  obtain ⟨p,hp,pp⟩ := Nat.exists_infinite_primes (W.sup id + 1)
  obtain ⟨q,hq,pq⟩ := Nat.exists_infinite_primes (p + 1)
  have ne : p ≠ q := by omega
  refine ⟨{p,q},by simp [ne],by simp [pp,pq],disjoint_left.mpr ?_⟩
  intro t ht he
  have h : t ≤ W.sup id := le_sup (f := id) ht
  simp only [mem_insert,mem_singleton] at he
  omega

set_option maxHeartbeats 1000000 in
lemma lift_trace (ha : IsLexLeast a) (X : Finset ℕ) (hx : 2 ≤ X.card)
    (hp : ∀ p ∈ X, Nat.Prime p)
    (ht : ∀ B ∈ X.powerset, ∃ m : ℕ, S m ∧ (¬ ∃ i, a i = m) ∧ m.primeFactors ∩ X = B)
    (Z : Finset ℕ) (hz : ∀ p ∈ Z, Nat.Prime p) :
    ∀ B ∈ Z.powerset, ∃ m : ℕ, S m ∧ (¬ ∃ i, a i = m) ∧ m.primeFactors ∩ Z = B := by
  choose f hf using ht
  let W := X.powerset.attach.biUnion fun b => (f b.val b.property).primeFactors
  obtain ⟨U,cu,pu,du⟩ := fresh (X ∪ W ∪ Z)
  obtain ⟨Y,cy,py,dy⟩ := fresh (X ∪ W ∪ Z ∪ U)
  have uw : Disjoint W (U ∪ Y) := by
    simp only [Finset.disjoint_left] at du dy ⊢
    grind
  have xu : Disjoint X (U ∪ Y) := by
    simp only [Finset.disjoint_left] at du dy ⊢
    grind
  have uy : Disjoint U (Y ∪ Z) := by
    simp only [Finset.disjoint_left] at du dy ⊢
    grind
  have yz : Disjoint Y Z := by
    simp only [Finset.disjoint_left] at du dy ⊢
    grind
  have first := shift ha X (U ∪ Y) hx (by grind) (by
    intro B hB
    obtain ⟨hm,miss,eq⟩ := hf B hB
    refine ⟨f B hB,hm,miss,?_⟩
    have sub : (f B hB).primeFactors ⊆ W := by
      intro t h
      exact mem_biUnion.mpr ⟨⟨B,hB⟩, mem_attach _ _, h⟩
    have dis := disjoint_left.mp uw
    refine Eq.trans ?_ eq
    ext t
    simp only [mem_inter,mem_union]
    grind)
  have second := shift ha Y Z cy (by grind) (by
    intro B hB
    have sub := mem_powerset.mp hB
    obtain ⟨m,hm,miss,eq⟩ := propagate ha (U ∪ B) ∅
      (cu.trans (card_le_card subset_union_left)) (by grind) (by
        intro D hD
        have ds := mem_powerset.mp hD
        obtain ⟨n,hn,miss',en⟩ := first D (mem_powerset.mpr (by grind))
        refine ⟨n,hn,miss',?_⟩
        rw [en,union_empty]
        have dis := disjoint_left.mp xu
        ext t
        simp only [mem_inter,mem_union]
        grind)
    refine ⟨m,hm,miss,?_⟩
    rw [eq,union_empty]
    have dis := disjoint_left.mp uy
    ext t
    simp only [mem_inter,mem_union]
    grind)
  intro B hB
  have bs := mem_powerset.mp hB
  obtain ⟨m,hm,miss,eq⟩ := second B hB
  refine ⟨m,hm,miss,?_⟩
  rw [eq]
  have dis := disjoint_left.mp yz
  ext t
  simp only [mem_inter,mem_union]
  grind

lemma seed_obstruction (ha : IsLexLeast a) (h : H1) (X : Finset ℕ)
    (hx : 2 ≤ X.card) (hp : ∀ p ∈ X, Nat.Prime p)
    (ht : ∀ B ∈ X.powerset, ∃ m : ℕ, S m ∧ (¬ ∃ i, a i = m) ∧ m.primeFactors ∩ X = B) :
    False := by
  obtain ⟨Z,hr⟩ := h a ha
  obtain ⟨i,_,hi⟩ := hr 0
  have hz : 2 ≤ Z.card ∧ ∀ p ∈ Z, Nat.Prime p :=
    (possible_prime_supports Z).mp ⟨a i,ha.1.2.1 i,hi⟩
  have tr := lift_trace ha X hx hp ht Z hz.2
  obtain ⟨m,hm,miss,eq⟩ := propagate ha Z ∅ hz.1 (by simpa using hz.2) (by simpa using tr)
  rw [union_empty] at eq
  rw [← eq] at hr
  exact miss (((coverage_of_each_prime_support a ha m hm).mpr hr) m hm rfl)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a397128_R2.H1 := by
  intro h1 h2 h3 a ha T hT hp
  obtain ⟨z,hz,ez⟩ := (possible_prime_supports T).mpr ⟨hT.ge,hp⟩
  rw [← ez]
  apply (coverage_of_each_prime_support a ha z hz).mp
  rw [ez]
  intro m hm em
  by_contra miss
  obtain ⟨p,q,ne,rfl⟩ := card_eq_two.mp hT
  have pp := hp p (by simp)
  have pq := hp q (by simp)
  have mixed (r s : ℕ) (pr : r.Prime) (ps : s.Prime) (rs : r ≠ s)
      (e : m.primeFactors = {r,s}) :
      ∃ t : ℕ, S t ∧ (¬ ∃ i, a i = t) ∧ r ∣ t ∧ ¬ s ∣ t := by
    by_contra no
    apply miss
    refine h2 a ha r s pr ps rs ?_ m hm e
    intro t ht hr hs
    exact Classical.byContradiction fun ht' => no ⟨t,ht,ht',hr,hs⟩
  have neither : ∃ t : ℕ, S t ∧ (¬ ∃ i, a i = t) ∧ ¬ p ∣ t ∧ ¬ q ∣ t := by
    by_contra no
    apply miss
    refine h3 a ha p q pp pq ne ?_ m hm em
    intro t ht hr hs
    exact Classical.byContradiction fun ht' => no ⟨t,ht,ht',hr,hs⟩
  apply seed_obstruction ha h1 {p,q} hT.ge hp
  intro B hB
  have sub := mem_powerset.mp hB
  by_cases bp : p ∈ B
  · by_cases bq : q ∈ B
    · refine ⟨m,hm,miss,?_⟩
      rw [em,inter_self]
      exact Subset.antisymm (by simp [insert_subset_iff,bp,bq]) sub
    · obtain ⟨t,ht,mt,hp',hq'⟩ := mixed p q pp pq ne em
      refine ⟨t,ht,mt,?_⟩
      rw [← factor ht pp] at hp'
      rw [← factor ht pq] at hq'
      ext u
      simp only [mem_inter,mem_insert,mem_singleton]
      grind
  · by_cases bq : q ∈ B
    · obtain ⟨t,ht,mt,hq',hp'⟩ := mixed q p pq pp ne.symm (em.trans (pair_comm p q))
      refine ⟨t,ht,mt,?_⟩
      rw [← factor ht pp] at hp'
      rw [← factor ht pq] at hq'
      ext u
      simp only [mem_inter,mem_insert,mem_singleton]
      grind
    · obtain ⟨t,ht,mt,hp',hq'⟩ := neither
      refine ⟨t,ht,mt,?_⟩
      rw [← factor ht pp] at hp'
      rw [← factor ht pq] at hq'
      ext u
      simp only [mem_inter,mem_insert,mem_singleton]
      grind

end OMA.R_oeis_a397128_R2_H1_R1
