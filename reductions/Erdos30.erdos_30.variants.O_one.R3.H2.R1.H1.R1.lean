import OMAReductions.R_Erdos30_erdos_30_variants_O_one_R3_H2_R1

-- Reduction Erdos30.erdos_30.variants.O_one.R3.H2.R1.H1.R1 of step Erdos30.erdos_30.variants.O_one.R3.H2.R1.H1
-- Credit: @marksbuild

/-!
# Packing even differences and bounding disjoint parity conflicts

H1 concerns only uniqueness of positive even differences, with bounded
cardinality loss at exact squares. H2 compares the relaxed packing
capacity with a second one that allows only boundedly many pairwise
disjoint conflicts between even-even and odd-odd sums. There is no
requirement that the second ruler be a subruler of the first.

* A maximal disjoint family costs at most four marks per conflict.
  After deleting these marks the ruler is Sidon, also accounting for
  repeated summands.
* Shift by 0, 2, ..., 2(L-1). Each pair of translates intersects at most
  once. A missing even difference 2k with 1 ≤ k ≤ L/2 forces a vacant
  position in every row of the overlap matrix. A second moment estimate
  shows that a near-full relaxed ruler must realize all but at most
  5t² of these differences, for t = floor(sqrt n)+1 and L = nt. Thus
  H2 only needs to deal with rulers under that additional constraint.
* The relaxed upper bound still has leading term n at length n².
  Both hypotheses are necessary as well as jointly sufficient. Moving
  by a constant absorbs all losses and changes the prime-power window.
-/

namespace OMA.R_Erdos30_erdos_30_variants_O_one_R3_H2_R1_H1_R1

open Finset

/-- Distinct positive even differences are all we require of a relaxed ruler. -/
lemma separated {S : Finset ℕ}
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → c < d →
      b-a = d-c → a%2 = b%2 → a = c)
    {a b c d : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (eq : a+b = c+d) (first : a ≠ c) (second : a ≠ d) : a%2 ≠ c%2 := by
  intro same
  rcases lt_or_gt_of_ne first with l|l
  · have := h a ha c hc d hd b hb l (by omega) (by omega) same
    omega
  · have := h c hc a ha b hb d hd l (by omega) (by omega) same.symm
    omega

lemma to_even {S : Finset ℕ} (hs : IsSidon (S : Set ℕ)) :
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → c < d →
      b-a = d-c → a%2 = b%2 → a = c := by
  intro a ha b hb c hc d hd ab cd en _
  rcases hs a ha c hc d hd b hb (by omega) with h|h <;> omega

/-- A common sum of two even and two odd marks, allowing a repeated mark
on either side, is exactly the remaining type of obstruction. -/
lemma conflict {S : Finset ℕ}
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → c < d →
      b-a = d-c → a%2 = b%2 → a = c)
    (bad : ¬ IsSidon (S : Set ℕ)) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, ∃ w ∈ S,
      x%2=0 ∧ y%2=0 ∧ z%2=1 ∧ w%2=1 ∧ x+y=z+w := by
  unfold IsSidon at bad
  push Not at bad
  obtain ⟨a,ha,c,hc,b,hb,d,hd,eq,m1,m2⟩ := bad
  have ac := separated h ha hb hc hd eq (by omega) (by omega)
  have ad := separated h ha hb hd hc (by omega) (by omega) (by omega)
  by_cases even : a % 2 = 0
  · exact ⟨a, ha, b, hb, c, hc, d, hd, even, by omega, by omega, by omega, eq⟩
  · exact ⟨c, hc, d, hd, a, ha, b, hb, by omega, by omega, by omega, by omega, eq.symm⟩

/-- Choose a maximal pairwise disjoint family and delete its union. -/
theorem prune {S : Finset ℕ} {k : ℕ}
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → c < d →
      b-a = d-c → a%2 = b%2 → a = c)
    (bound : ∀ F : Finset (Finset ℕ),
      (∀ E ∈ F, E ⊆ S ∧ ∃ x y z w : ℕ, E = {x,y,z,w} ∧
        x%2=0 ∧ y%2=0 ∧ z%2=1 ∧ w%2=1 ∧ x+y=z+w) →
      (∀ E ∈ F, ∀ D ∈ F, E ≠ D → Disjoint E D) → F.card ≤ k) :
    ∃ T ⊆ S, IsSidon (T : Set ℕ) ∧ S.card ≤ T.card + 4*k := by
  classical
  let bad := fun E : Finset ℕ => E ⊆ S ∧ ∃ x y z w : ℕ, E = {x,y,z,w} ∧
    x%2=0 ∧ y%2=0 ∧ z%2=1 ∧ w%2=1 ∧ x+y=z+w
  let ok := fun F : Finset (Finset ℕ) =>
    (∀ E ∈ F, bad E) ∧ (∀ E ∈ F, ∀ D ∈ F, E ≠ D → Disjoint E D)
  let pool := S.powerset.powerset.filter ok
  have valid (F : Finset (Finset ℕ)) (hf : ok F) : F ∈ pool :=
    mem_filter.mpr ⟨mem_powerset.mpr (fun E he => mem_powerset.mpr (hf.1 E he).1),hf⟩
  obtain ⟨F,hF,mx⟩ := exists_max_image pool card ⟨∅,valid ∅ (by simp [ok])⟩
  have good : ok F := (mem_filter.mp hF).2
  let D := F.biUnion id
  have DS : D ⊆ S := by
    intro x hx
    obtain ⟨E,he,hxE⟩ := mem_biUnion.mp hx
    exact (good.1 E he).1 hxE
  have dc : D.card ≤ 4*k := by
    have sizes : ∀ E ∈ F, E.card ≤ 4 := by
      intro E he
      obtain ⟨_,x,y,z,w,rfl,_⟩ := good.1 E he
      have := card_insert_le x ({y,z,w} : Finset ℕ)
      have := card_insert_le y ({z,w} : Finset ℕ)
      have := card_insert_le z ({w} : Finset ℕ)
      have := card_singleton w
      omega
    calc
      D.card ≤ ∑ E ∈ F, (id E).card := card_biUnion_le
      _ ≤ ∑ _E ∈ F, 4 := sum_le_sum sizes
      _ = 4*F.card := by simp [mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (bound F good.1 good.2)
  let T := S \ D
  have small : T ⊆ S := sdiff_subset
  refine ⟨T,small,?_,?_⟩
  · by_contra no
    have he := fun a (ha : a ∈ T) b (hb : b ∈ T) c (hc : c ∈ T) d (hd : d ∈ T) =>
      h a (small ha) b (small hb) c (small hc) d (small hd)
    obtain ⟨x,hx,y,hy,z,hz,w,hw,par⟩ := conflict he no
    let E : Finset ℕ := {x,y,z,w}
    have et : E ⊆ T := by
      intro u hu
      simp only [E,mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl|rfl|rfl <;> assumption
    have dis (G : Finset ℕ) (hg : G ∈ F) : Disjoint E G :=
      disjoint_left.mpr fun _ hu hv => (mem_sdiff.mp (et hu)).2 (mem_biUnion.mpr ⟨G,hg,hv⟩)
    have fresh : E ∉ F := fun hf => disjoint_left.mp (dis E hf)
      (show x ∈ E by simp [E]) (by simp [E])
    have big : ok (insert E F) := by
      constructor
      · intro G hg
        rcases mem_insert.mp hg with rfl|hg
        · exact ⟨et.trans small,x,y,z,w,rfl,par⟩
        · exact good.1 G hg
      · intro G hg H hh neq
        rcases mem_insert.mp hg with rfl|hg <;> rcases mem_insert.mp hh with rfl|hh
        · exact (neq rfl).elim
        · exact dis H hh
        · exact (dis G hg).symm
        · exact good.2 G hg H hh neq
    have le := mx _ (valid _ big)
    rw [card_insert_of_notMem fresh] at le
    omega
  · unfold T
    have := card_sdiff_add_card_eq_card DS
    omega

/-- Two distinct even translates meet at most once. -/
lemma unique_overlap {S : Finset ℕ}
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → c < d →
      b-a = d-c → a%2 = b%2 → a = c)
    {i j : ℕ} (hij : i ≠ j) :
    ((S.image (fun a => a+2*i)) ∩ (S.image (fun a => a+2*j))).card ≤ 1 := by
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨a,ha,au⟩ := mem_image.mp (mem_inter.mp hu).1
  obtain ⟨b,hb,bu⟩ := mem_image.mp (mem_inter.mp hu).2
  obtain ⟨c,hc,cv⟩ := mem_image.mp (mem_inter.mp hv).1
  obtain ⟨d,hd,dv⟩ := mem_image.mp (mem_inter.mp hv).2
  rcases lt_or_gt_of_ne hij with lt|lt
  · have := h b hb a ha d hd c hc (by omega) (by omega) (by omega) (by omega)
    omega
  · have := h a ha b hb c hc d hd (by omega) (by omega) (by omega) (by omega)
    omega

/-- For every missing gap 2k, at least one of the two translations at
distance k from i is available and contributes zero in this row. -/
lemma row_bound {S D : Finset ℕ} {L i : ℕ}
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → c < d →
      b-a = d-c → a%2 = b%2 → a = c)
    (miss : ∀ k ∈ D, 1 ≤ k ∧ k ≤ L/2 ∧ ∀ x ∈ S, x+2*k ∉ S)
    (hi : i ∈ range L) :
    let T := fun i : ℕ => S.image (fun a => a+2*i)
    (∑ j ∈ range L, (T i ∩ T j).card) + D.card ≤ L+S.card := by
  intro T
  have il := mem_range.mp hi
  let f := fun k : ℕ => if i < L/2 then i+k else i-k
  have inj : Set.InjOn f D := by
    intro k hk q hq eq
    have := (miss k hk).2.1
    have := (miss q hq).2.1
    unfold f at eq
    split at eq <;> omega
  let J := D.image f
  have JR : J ⊆ range L := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    have := (miss k hk).2.1
    apply mem_range.mpr
    unfold f
    split <;> omega
  have null (j : ℕ) (hj : j ∈ J) : (T i ∩ T j).card = 0 := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    obtain ⟨_,cap,none⟩ := miss k hk
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro u hu
    obtain ⟨a,ha,au⟩ := mem_image.mp (mem_inter.mp hu).1
    obtain ⟨b,hb,bu⟩ := mem_image.mp (mem_inter.mp hu).2
    unfold f at bu
    split at bu
    · exact none b hb (by rwa [show b+2*k = a by omega])
    · exact none a ha (by rwa [show a+2*k = b by omega])
  have row (j : ℕ) (_hj : j ∈ range L) :
      (T i ∩ T j).card + (if j ∈ J then 1 else 0) ≤
        1 + (if j = i then S.card else 0) := by
    by_cases inJ : j ∈ J
    · rw [null j inJ,if_pos inJ]
      omega
    rw [if_neg inJ,add_zero]
    by_cases eq : j = i
    · subst j
      rw [if_pos rfl,inter_self]
      exact card_image_le.trans (by omega)
    · exact (unique_overlap h (Ne.symm eq)).trans (Nat.le_add_right ..)
  have hc : ((range L).filter (· ∈ J)).card = D.card := by
    rw [show (range L).filter (· ∈ J) = J by
      ext k
      simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨JR h,h⟩⟩]
    exact card_image_of_injOn inj
  have total := sum_le_sum row
  rw [sum_add_distrib,sum_add_distrib,sum_boole,hc] at total
  simpa [hi] using total

lemma sum_hits (X Y : Finset ℕ) (h : Y ⊆ X) :
    (∑ x ∈ X, if x ∈ Y then 1 else 0 : ℕ) = Y.card := by
  rw [sum_boole,show X.filter (· ∈ Y) = Y by
    ext x
    simp only [mem_filter]
    exact ⟨fun hx => hx.2, fun hx => ⟨h hx,hx⟩⟩]
  rfl

/-- Count shift incidences twice. The unused short even distances
contribute to the same budget as the variance of the multiplicities. -/
theorem incidence {S D : Finset ℕ} {N L : ℕ}
    (sub : S ⊆ Icc 1 N)
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → c < d →
      b-a = d-c → a%2 = b%2 → a = c)
    (miss : ∀ k ∈ D, 1 ≤ k ∧ k ≤ L/2 ∧ ∀ x ∈ S, x+2*k ∉ S) (t : ℕ) :
    2*t*(L*S.card) + L*D.card ≤ L*(L+S.card)+(N+2*L)*(t*t) := by
  let T := fun i : ℕ => S.image (fun a => a+2*i)
  let X := Icc 1 (N+2*L)
  have size : X.card = N+2*L := by unfold X; rw [Nat.card_Icc]; omega
  have inside (i : ℕ) (hi : i ∈ range L) : T i ⊆ X := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    have := mem_Icc.mp (sub ha)
    have := mem_range.mp hi
    apply mem_Icc.mpr
    omega
  let r := fun x => ∑ i ∈ range L, if x ∈ T i then 1 else 0
  have first : ∑ x ∈ X, r x = L*S.card := by
    unfold r
    rw [sum_comm]
    trans ∑ _i ∈ range L, S.card
    · refine sum_congr rfl fun i hi => ?_
      rw [sum_hits X (T i) (inside i hi)]
      exact card_image_of_injOn (by intro a _ b _ he; exact Nat.add_right_cancel he)
    · simp
  have second : (∑ x ∈ X, r x * r x) =
      ∑ i ∈ range L, ∑ j ∈ range L, (T i ∩ T j).card := by
    unfold r
    simp only [sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    have hj : T i ∩ T j ⊆ X := inter_subset_left.trans (inside i hi)
    rw [← sum_hits X _ hj]
    refine sum_congr rfl fun x _ => ?_
    simp only [mem_inter]
    by_cases hxi : x ∈ T i <;> by_cases hxj : x ∈ T j <;> simp [hxi,hxj]
  have upper : (∑ x ∈ X, r x * r x) + L*D.card ≤ L*(L+S.card) := by
    rw [second]
    have rows := sum_le_sum (s:=range L) (fun i hi => row_bound h miss hi)
    rw [sum_add_distrib] at rows
    simpa [T] using rows
  have lower (x : ℕ) (_hx : x ∈ X) :
      2*t*r x ≤ r x * r x + t*t := by
    zify
    nlinarith [sq_nonneg ((r x:ℤ)-t)]
  have sumlo := sum_le_sum lower
  rw [← mul_sum,first,sum_add_distrib,sum_const,size,nsmul_eq_mul,Nat.cast_id] at sumlo
  omega

theorem unused {S D : Finset ℕ} {n t : ℕ}
    (pos : 0 < n) (cap : n ≤ t*t) (sub : S ⊆ Icc 1 (n^2))
    (near : n ≤ S.card+t) (small : S.card ≤ n)
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → c < d →
      b-a = d-c → a%2 = b%2 → a = c)
    (miss : ∀ k ∈ D, 1 ≤ k ∧ k ≤ n*t/2 ∧ ∀ x ∈ S, x+2*k ∉ S) :
    D.card ≤ 5*t^2 := by
  have law := incidence sub h miss t
  have pt : 0 < t := by
    by_contra! h0
    have : t = 0 := by omega
    subst t
    simp at cap
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n*t by positivity)
  have h₁ := Nat.mul_le_mul_left (2*t*(n*t)) near
  have h₂ := Nat.mul_le_mul_left (n*t) (small.trans cap)
  nlinarith only [law,h₁,h₂]

/-- Even ignoring the odd differences entirely cannot improve the leading
coefficient of the square-root bound. -/
theorem relaxed_upper {S : Finset ℕ} {n t : ℕ}
    (pos : 0 < n) (cap : n ≤ t*t) (sub : S ⊆ Icc 1 (n^2))
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → c < d →
      b-a = d-c → a%2 = b%2 → a = c) : S.card ≤ n+3*t := by
  have law := incidence (L:=n*t) (D:=∅) sub h (by simp) t
  rw [card_empty,mul_zero,add_zero] at law
  have pt : 0 < t := Nat.pos_of_ne_zero (fun e => by rw [e,zero_mul] at cap; omega)
  have short : 2*t*S.card ≤ S.card+2*n*t+2*t^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n*t by positivity)
    nlinarith only [law]
  by_contra! gt
  have w : 1 ≤ 2*t-1 := by omega
  have comp := Nat.mul_lt_mul_of_pos_left gt (by omega : 0 < 2*t-1)
  have tm : 2*t-1+1 = 2*t := by omega
  have aux : 2*t*(n+3*t)+S.card < 2*t*S.card+(n+3*t) := by
    conv => lhs; lhs; lhs; rw [← tm]
    conv => rhs; lhs; lhs; rw [← tm]
    nlinarith only [comp]
  nlinarith [Nat.mul_le_mul_right t pt]

/-- Only the positive even differences have to be distinct. -/
def H1 : Prop :=
  ∃ a : ℕ, ∀ n : ℕ, a+2 ≤ n →
    (∀ q : ℕ, n ≤ q+a → q ≤ n+a → ¬ IsPrimePow q) →
    ∃ S : Finset ℕ, S ⊆ Icc 1 (n^2) ∧ S.card ≤ n ∧ n ≤ S.card+a ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S,
        x < y → z < w → y-x = w-z → x%2 = y%2 → x = z

/-- Bounded loss for controlling disjoint conflicts. This compares two
relaxed capacities at the same square, restricted to inputs that realize
nearly all short even gaps. The new ruler may rearrange the marks. -/
def H2 : Prop :=
  ∃ b : ℕ, ∀ n : ℕ, b+2 ≤ n →
    (∀ q : ℕ, n ≤ q+b → q ≤ n+b → ¬ IsPrimePow q) →
    let t := n.sqrt+1
    ∀ S : Finset ℕ, S ⊆ Icc 1 (n^2) → S.card ≤ n →
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S,
      x < y → z < w → y-x = w-z → x%2 = y%2 → x = z) →
    ((Icc 1 (n*t/2)).filter (fun k => ∀ x ∈ S, x+2*k ∉ S)).card ≤ 5*t^2 →
    ∃ B : Finset ℕ, B ⊆ Icc 1 (n^2) ∧ S.card ≤ B.card+b ∧
      (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ w ∈ B,
        x < y → z < w → y-x = w-z → x%2 = y%2 → x = z) ∧
      ∀ F : Finset (Finset ℕ),
      (∀ E ∈ F, E ⊆ B ∧ ∃ x y z w : ℕ, E = {x,y,z,w} ∧
        x%2=0 ∧ y%2=0 ∧ z%2=1 ∧ w%2=1 ∧ x+y=z+w) →
      (∀ E ∈ F, ∀ D ∈ F, E ≠ D → Disjoint E D) → F.card ≤ b

lemma restrict_sidon {S : Finset ℕ} (h : IsSidon (S : Set ℕ)) {m : ℕ}
    (hm : m ≤ S.card) : ∃ T ⊆ S, IsSidon (T : Set ℕ) ∧ T.card = m := by
  obtain ⟨T,ts,tm⟩ := exists_subset_card_eq hm
  exact ⟨T,ts,fun _ ha _ hb _ hc _ hd => h _ (ts ha) _ (ts hb) _ (ts hc) _ (ts hd),tm⟩

/-- Necessity of both estimates. Move the requested size back by c to
absorb linear excess into an exact square. -/
theorem necessary (h : OMA.R_Erdos30_erdos_30_variants_O_one_R3_H2_R1.H1) :
    H1 ∧ H2 := by
  obtain ⟨d,c,pack⟩ := h
  let a := c+d+1
  have tight (n : ℕ) (hn : a+2 ≤ n)
      (avoid : ∀ q : ℕ, n ≤ q+a → q ≤ n+a → ¬ IsPrimePow q) :
      ∃ S : Finset ℕ, S ⊆ Icc 1 (n^2) ∧ IsSidon (S : Set ℕ) ∧ S.card = n-c := by
    unfold a at *
    obtain ⟨S,sub,hs,sz⟩ := pack (n-c) (by omega)
      (fun q lo hi => avoid q (by omega) (by omega))
      (fun q lo hi prime => avoid (q+1) (by omega) (by omega) prime.isPrimePow)
    refine ⟨S,sub.trans (Icc_subset_Icc le_rfl ?_),hs,sz⟩
    rw [sq,← add_mul,show n-c+c=n by omega,sq]
    exact Nat.mul_le_mul_left _ (Nat.sub_le ..)
  constructor
  · refine ⟨a,?_⟩
    intro n hn ha
    obtain ⟨S,sub,hs,sz⟩ := tight n hn ha
    exact ⟨S,sub,by omega,by unfold a; omega,to_even hs⟩
  · refine ⟨a,?_⟩
    intro n hn ha t S _ small _ _
    obtain ⟨B,sub,hs,sz⟩ := tight n hn ha
    refine ⟨B,sub,by unfold a; omega,to_even hs,?_⟩
    intro F blocks _
    have empty : F = ∅ := by
      apply eq_empty_of_forall_notMem
      intro E he
      obtain ⟨eb,x,y,z,w,rfl,hx,hy,hz,hw,eq⟩ := blocks E he
      have ex : x ∈ B := eb (by simp)
      have ey : y ∈ B := eb (by simp)
      have ez : z ∈ B := eb (by simp)
      have ew : w ∈ B := eb (by simp)
      rcases hs x ex z ez y ey w ew eq with h|h <;> omega
    rw [empty,card_empty]
    exact Nat.zero_le _

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_variants_O_one_R3_H2_R1.H1 := by
  rintro ⟨a,pack⟩ ⟨b,bridge⟩
  let u := a*a+a+5*b
  refine ⟨2*u,2*u+u^2,?_⟩
  intro m hm avoid _
  let n := m+u
  let t := n.sqrt+1
  have ua : a ≤ u := by unfold u; omega
  have ub : b ≤ u := by unfold u; omega
  have ta : a ≤ t := (Nat.le_sqrt.mpr (by unfold n u; omega : a*a ≤ n)).trans (Nat.le_succ _)
  have size : n ≤ t*t := (Nat.lt_succ_sqrt n).le
  have no (v : ℕ) (hv : v ≤ u) (q : ℕ) (lo : n ≤ q+v) (hi : q ≤ n+v) :
      ¬ IsPrimePow q := avoid q (by unfold n at *; omega) (by unfold n at *; omega)
  obtain ⟨S,sub,small,near,even⟩ := pack n (by unfold n; omega) (no a ua)
  let D := (Icc 1 (n*t/2)).filter (fun k => ∀ x ∈ S, x+2*k ∉ S)
  have missing : D.card ≤ 5*t^2 := by
    apply unused (by unfold n; omega) size sub (by omega) small even
    intro k hk
    obtain ⟨inK,bad⟩ := mem_filter.mp hk
    exact ⟨(mem_Icc.mp inK).1,(mem_Icc.mp inK).2,bad⟩
  obtain ⟨B,bs,close,dist,ok⟩ := bridge n (by unfold n; omega) (no b ub) S sub small even missing
  obtain ⟨T,tb,good,loss⟩ := prune dist ok
  have large : m ≤ T.card := by unfold n u at near; omega
  obtain ⟨A,at',sidon,count⟩ := restrict_sidon good large
  refine ⟨A,at'.trans (tb.trans (bs.trans (Icc_subset_Icc le_rfl ?_))),sidon,count⟩
  unfold n
  nlinarith only [Nat.mul_le_mul_left (u^2) (show 1 ≤ m by omega)]

end OMA.R_Erdos30_erdos_30_variants_O_one_R3_H2_R1_H1_R1
