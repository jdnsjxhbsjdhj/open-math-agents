import OMAReductions.R_Arxiv_2607_08366_min_modulus_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- The multiset and difference lemmas come from OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2.
-- For a set containing zero, the subsets of its nonzero elements have distinct sums.
-- Repeated sums outside the shorter subset sums give additional residues.
-- Reflecting one of two such sets preserves disjointness when their lengths add to at most the set size.

namespace OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R1_H1_R1
open Finset Arxiv.«2607.08366»

private lemma mul_two_inj {N : ℕ} (hodd : N % 2 = 1) :
    Function.Injective (fun x : ZMod N => (2 : ZMod N) * x) := by
  have hcop : Nat.Coprime 2 N := by
    rw [Nat.coprime_comm]
    exact Nat.Coprime.symm (by rw [Nat.coprime_two_left]; exact Nat.odd_iff.2 hodd)
  have hu : IsUnit (2 : ZMod N) := (ZMod.isUnit_iff_coprime 2 N).2 hcop
  intro x y hxy
  exact hu.mul_left_cancel hxy

private lemma mul_two_cancel {N : ℕ} (hodd : N % 2 = 1) {x y : ZMod N}
    (h : 2 * x = 2 * y) : x = y :=
  mul_two_inj hodd h

private lemma add_self_cancel {N : ℕ} (hodd : N % 2 = 1) {x y : ZMod N}
    (h : x + x = y + y) : x = y :=
  mul_two_cancel hodd (by linear_combination h)

private lemma finset_val_sum {α : Type*} [AddCommMonoid α] (s : Finset α) :
    s.val.sum = ∑ x ∈ s, x :=
  Finset.sum_val s

/-- Master forbidden-relation lemma: if a multiset `P` supported on `A` and a finset `Q ⊆ A`
have the same cardinality and the same sum in `ZMod N`, then `P = Q.val`. -/
private lemma multiset_eq_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (P : Multiset (ZMod N)) (hP : ∀ x ∈ P, x ∈ A)
    (Q : Finset (ZMod N)) (hQ : Q ⊆ A)
    (hcard : P.card = #Q) (hsum : P.sum = ∑ x ∈ Q, x) :
    P = Q.val := by
  classical
  let m : ZMod N → ℕ := fun x => 1 + P.count x - (if x ∈ Q then 1 else 0)
  have hle : ∀ x, (if x ∈ Q then 1 else 0) ≤ 1 + P.count x := fun x => by split_ifs <;> omega
  have hsum_count : ∑ x ∈ A, P.count x = P.card := by
    rw [← Multiset.toFinset_sum_count_eq P]
    symm
    apply Finset.sum_subset
    · intro x hx
      exact hP x (Multiset.mem_toFinset.1 hx)
    · intro x _ hx
      exact Multiset.count_eq_zero.2 (fun h => hx (Multiset.mem_toFinset.2 h))
  have hsum_ind : ∑ x ∈ A, (if x ∈ Q then (1 : ℕ) else 0) = #Q := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hQ]
    simp
  have hm_card : ∑ x ∈ A, m x = #A := by
    have h1 : ∑ x ∈ A, (m x + (if x ∈ Q then 1 else 0)) = ∑ x ∈ A, (1 + P.count x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [m]
      have := hle x
      omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_ind, hsum_count,
      Finset.sum_const, smul_eq_mul, mul_one] at h1
    omega
  have hsum_P_mul : ∑ x ∈ A, (P.count x : ZMod N) * x = P.sum := by
    have h1 : ∑ x ∈ P.toFinset, (P.count x : ZMod N) * x = P.sum := by
      simpa [nsmul_eq_mul] using (Finset.sum_multiset_count P).symm
    rw [← h1]
    symm
    apply Finset.sum_subset
    · intro x hx; exact hP x (Multiset.mem_toFinset.1 hx)
    · intro x _ hx
      rw [Multiset.count_eq_zero.2 (fun h => hx (Multiset.mem_toFinset.2 h))]
      simp
  have hsum_Q_mul : ∑ x ∈ A, ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N) * x = ∑ x ∈ Q, x := by
    have : ∀ x ∈ A, ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N) * x =
        if x ∈ Q then x else 0 := fun x _ => by split_ifs <;> simp
    rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.2 hQ]
  have hm_sum : ∑ x ∈ A, (m x : ZMod N) * x = ∑ x ∈ A, x := by
    have h1 : ∀ x ∈ A, (m x : ZMod N) * x + ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N) * x =
        x + (P.count x : ZMod N) * x := by
      intro x _
      have hx : m x + (if x ∈ Q then 1 else 0) = 1 + P.count x := by
        dsimp only [m]; have := hle x; omega
      have hx' : ((m x : ZMod N) + ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N)) =
          1 + (P.count x : ZMod N) := by
        have hcast := congrArg (Nat.cast (R := ZMod N)) hx
        simpa using hcast
      linear_combination x * hx'
    have h2 : ∑ x ∈ A, (m x : ZMod N) * x +
        ∑ x ∈ A, ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N) * x =
        ∑ x ∈ A, x + ∑ x ∈ A, (P.count x : ZMod N) * x := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl h1
    rw [hsum_Q_mul, hsum_P_mul, hsum] at h2
    linear_combination h2
  have hm1 := hv m hm_card hm_sum
  ext x
  by_cases hxA : x ∈ A
  · have hmx := hm1 x hxA
    dsimp only [m] at hmx
    by_cases hxQ : x ∈ Q
    · rw [if_pos hxQ] at hmx
      rw [Multiset.count_eq_one_of_mem Q.nodup hxQ]
      omega
    · rw [if_neg hxQ] at hmx
      rw [Multiset.count_eq_zero.2 hxQ]
      omega
  · have h1 : P.count x = 0 := Multiset.count_eq_zero.2 (fun h => hxA (hP x h))
    have h2 : Q.val.count x = 0 := Multiset.count_eq_zero.2 (fun h => hxA (hQ h))
    rw [h1, h2]

/-- Sidon + No-3-AP combined: if `a + b = c + d` in `A` with `c ≠ d`, then `{a, b} = {c, d}`. -/
private lemma sidon_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    {a b c d : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hcd : c ≠ d) (heq : a + b = c + d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  classical
  have hP : ∀ x ∈ ({a, b} : Multiset (ZMod N)), x ∈ A := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  have hQ : ({c, d} : Finset (ZMod N)) ⊆ A := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  have hcard : ({a, b} : Multiset (ZMod N)).card = #({c, d} : Finset (ZMod N)) := by
    rw [Finset.card_pair hcd]; simp
  have hsum : ({a, b} : Multiset (ZMod N)).sum = ∑ x ∈ ({c, d} : Finset (ZMod N)), x := by
    rw [Finset.sum_pair hcd]; simp [heq]
  have hmeq := multiset_eq_of_valid hv {a, b} hP {c, d} hQ hcard hsum
  have hmem_a : a ∈ ({c, d} : Finset (ZMod N)).val := by
    rw [← hmeq]; simp
  have hmem_b : b ∈ ({c, d} : Finset (ZMod N)).val := by
    rw [← hmeq]; simp
  have hca : a = c ∨ a = d := by simpa using hmem_a
  have hcb : b = c ∨ b = d := by simpa using hmem_b
  rcases hca with rfl | rfl
  · left; exact ⟨rfl, by linear_combination heq⟩
  · right; exact ⟨rfl, by linear_combination heq⟩

/-- No 3-AP: `a + b = 2 * c` with `a, b, c ∈ A` forces `a = c ∧ b = c`. -/
private lemma no_3ap_of_valid_odd {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {a b c : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (heq : a + b = 2 * c) : a = c ∧ b = c := by
  by_cases hab : a = b
  · subst hab
    have h : a = c := mul_two_cancel hodd (by linear_combination heq)
    exact ⟨h, h⟩
  · exfalso
    have h := sidon_of_valid hv hc hc ha hb hab (by linear_combination -heq)
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hab (by rw [← h1, ← h2])

/-- Distinctness of pair differences in a valid odd set. -/
private lemma diff_inj_of_valid {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {a b c d : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a ≠ b) (heq : a - b = c - d) : a = c ∧ b = d := by
  have hsum : a + d = c + b := by linear_combination heq
  by_cases hcb : c = b
  · subst hcb
    have h3 := no_3ap_of_valid_odd hodd hv ha hd hc (by linear_combination hsum)
    exact absurd h3.1 hab
  · rcases sidon_of_valid hv ha hd hc hb hcb hsum with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact ⟨h1, h2.symm⟩
    · exact absurd h1 hab

/-- No `2 * x + y = u + v + w` when `u, v, w` are distinct elements of `A`. -/
-- Anchored subset-sum injection from @kyka776, project note 56429.
private lemma anchored_subset_sums {N : ℕ} {A : Finset (ZMod N)} {z : ZMod N}
    (hz : z ∈ A) (hA : IsValidMod A) :
    Set.InjOn (fun B : Finset (ZMod N) => ∑ a ∈ B, (a - z))
      (↑(A.erase z).powerset : Set (Finset (ZMod N))) := by
  classical
  intro B hB C hC heq
  wlog hcard : #B ≤ #C generalizing B C
  · exact (this hC hB heq.symm (by omega)).symm
  have hB : B ⊆ A.erase z := mem_powerset.mp hB
  have hC : C ⊆ A.erase z := mem_powerset.mp hC
  change ∑ a ∈ B, (a - z) = ∑ a ∈ C, (a - z) at heq
  let q (T : Finset (ZMod N)) (a : ZMod N) : ℕ := if a ∈ T then 1 else 0
  let e (a : ZMod N) : ℕ := if a = z then #C - #B else 0
  let m (a : ZMod N) : ℕ := (1 - q C a) + q B a + e a
  have hp (a) : m a + q C a = 1 + q B a + e a := by
    by_cases ha : a ∈ C <;> simp [m, q, ha, add_left_comm, add_comm]
  have hq (T : Finset (ZMod N)) (hTA : T ⊆ A) : ∑ a ∈ A, q T a = #T := by
    calc
      _ = ∑ a ∈ T, q T a := (sum_subset hTA (fun a _ h => by simp [q, h])).symm
      _ = #T := by simp [q]
  have he : ∑ a ∈ A, e a = #C - #B := by
    rw [sum_eq_single_of_mem z hz (fun a _ h => by simp [e, h])]
    simp [e]
  have hn : ∑ a ∈ A, m a = #A := by
    have h := sum_congr (s₁ := A) rfl (fun a _ => hp a)
    simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h
    rw [hq C (hC.trans (erase_subset _ _)), hq B (hB.trans (erase_subset _ _)), he] at h
    omega
  have hweight (T : Finset (ZMod N)) (hTA : T ⊆ A) :
      ∑ a ∈ A, (q T a : ZMod N) * (a - z) = ∑ a ∈ T, (a - z) := by
    calc
      _ = ∑ a ∈ T, (q T a : ZMod N) * (a - z) :=
        (sum_subset hTA (fun a _ h => by simp [q, h])).symm
      _ = _ := sum_congr rfl (fun a h => by simp [q, h])
  have hew : ∑ a ∈ A, (e a : ZMod N) * (a - z) = 0 := by
    apply sum_eq_zero
    intro a _
    by_cases h : a = z <;> simp [e, h]
  have hshift : ∑ a ∈ A, (m a : ZMod N) * (a - z) = ∑ a ∈ A, (a - z) := by
    have h := sum_congr (s₁ := A) rfl
      (fun a _ => congrArg (fun k : ℕ => (k : ZMod N) * (a - z)) (hp a))
    push_cast at h
    simp only [add_mul, sum_add_distrib, one_mul] at h
    rw [hweight C (hC.trans (erase_subset _ _)), hweight B (hB.trans (erase_subset _ _)),
      hew, add_zero, heq] at h
    exact add_right_cancel h
  have hw : ∑ a ∈ A, (m a : ZMod N) * a = ∑ a ∈ A, a := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← Nat.cast_sum, hn, sum_const,
      nsmul_eq_mul] at hshift
    exact sub_left_inj.mp hshift
  have hall := hA m hn hw
  ext a
  by_cases hb : a ∈ B <;> by_cases hc : a ∈ C
  · simp [hb, hc]
  · have hA' := mem_of_mem_erase (hB hb)
    have hne := ne_of_mem_erase (hB hb)
    have hh := hall a hA'
    simp [m, q, e, hb, hc, hne] at hh
  · have hA' := mem_of_mem_erase (hC hc)
    have hne := ne_of_mem_erase (hC hc)
    have hh := hall a hA'
    simp [m, q, e, hb, hc, hne] at hh
  · simp [hb, hc]



private theorem countUnion {ι β : Type*} [DecidableEq ι] [DecidableEq β]
    (F : ι → Finset β) (s : Finset ι) (m : ℕ)
    (sizes : ∀ i ∈ s, #(F i) = m)
    (overlap : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → #(F i ∩ F j) ≤ 1) :
    #s * m ≤ #(s.biUnion F) + (#s).choose 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have old := ih (fun i hi => sizes i (mem_insert_of_mem hi))
      (fun i hi j hj hne => overlap i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hne)
    have interSub : F a ∩ s.biUnion F ⊆ s.biUnion (fun j => F a ∩ F j) := by
      intro x hx
      obtain ⟨hx, hold⟩ := mem_inter.mp hx
      obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hold
      exact mem_biUnion.mpr ⟨j, hj, mem_inter.mpr ⟨hx, hxj⟩⟩
    have interBound : #(F a ∩ s.biUnion F) ≤ #s := calc
      _ ≤ #(s.biUnion (fun j => F a ∩ F j)) := card_le_card interSub
      _ ≤ ∑ j ∈ s, #(F a ∩ F j) := card_biUnion_le
      _ ≤ ∑ _j ∈ s, (1 : ℕ) := sum_le_sum fun j hj =>
          overlap a (mem_insert_self _ _) j (mem_insert_of_mem hj) (by
            intro e
            exact ha (e ▸ hj))
      _ = #s := by simp
    have merge := card_union_add_card_inter (F a) (s.biUnion F)
    rw [sizes a (mem_insert_self _ _)] at merge
    rw [card_insert_of_notMem ha, biUnion_insert, Nat.add_mul, one_mul,
      Nat.choose_succ_succ, Nat.choose_one_right]
    change #s * m + m ≤ #(F a ∪ s.biUnion F) + (#s + (#s).choose 2)
    omega

private theorem repeated_forbidden {N : ℕ} {A Q : Finset (ZMod N)} (valid : IsValidMod A)
    (zero : 0 ∈ A) (sub : Q ⊆ A) (P : Multiset (ZMod N))
    (inside : ∀ a ∈ P, a ∈ A) (repeated : ¬ P.Nodup)
    (short : P.card ≤ #Q) (same : P.sum = ∑ a ∈ Q, a) : False := by
  classical
  let pad := Multiset.replicate (#Q - P.card) (0 : ZMod N)
  have h := multiset_eq_of_valid valid (P + pad) (by
    intro a ha
    rcases Multiset.mem_add.mp ha with ha | ha
    · exact inside _ ha
    · have e := (Multiset.mem_replicate.mp ha).2
      simpa [e] using zero) Q sub (by
      simp [pad, Nat.add_sub_of_le short]) (by
      simpa [pad, Multiset.sum_replicate] using same)
  exact repeated (Multiset.nodup_add.mp (h.symm ▸ Q.nodup)).1

private def triple {N : ℕ} (x y : ZMod N) : Multiset (ZMod N) :=
  {x, x, y}

private theorem triple_inside {N : ℕ} {A : Finset (ZMod N)} {x y : ZMod N}
    (hx : x ∈ A) (hy : y ∈ A) : ∀ a ∈ triple x y, a ∈ A := by
  intro a ha
  simp [triple] at ha
  rcases ha with rfl | rfl <;> assumption

private theorem triple_repeated {N : ℕ} (x y : ZMod N) : ¬ (triple x y).Nodup := by
  simp [triple]

private theorem triple_card {N : ℕ} (x y : ZMod N) : (triple x y).card = 3 := by
  simp [triple]

private theorem triple_sum {N : ℕ} (x y : ZMod N) : (triple x y).sum = 2 * x + y := by
  simp [triple, two_mul, add_assoc]

/-- Sums of subsets of at most t nonzero elements. -/
private def lowSubsetSums {N : ℕ} (A : Finset (ZMod N)) (t : ℕ) : Finset (ZMod N) :=
  ((A.erase 0).powerset.filter fun S => #S ≤ t).image (fun S => ∑ a ∈ S, a)

private def RepeatedReps {N : ℕ} (A R : Finset (ZMod N)) (k : ℕ) : Prop :=
  ∀ r ∈ R, ∃ P : Multiset (ZMod N),
    (∀ a ∈ P, a ∈ A) ∧ ¬ P.Nodup ∧ P.card = k ∧ P.sum = r

private theorem pairedPacking {N k l : ℕ} (odd : N % 2 = 1)
    (A R T : Finset (ZMod N)) (hk : 2 ≤ k) (hl : 2 ≤ l) (large : k + l ≤ #A)
    (zero : 0 ∈ A) (valid : IsValidMod A)
    (repsR : RepeatedReps A R k) (repsT : RepeatedReps A T l) :
    2 ^ (#A - 1) + #(R \ lowSubsetSums A (k - 2)) + #(T \ lowSubsetSums A (l - 2)) +
      (if k = l then 1 else 0) ≤ N := by
  classical
  have : NeZero N := ⟨by omega⟩
  let E := A.erase 0
  let C := E.powerset.image (fun S => ∑ a ∈ S, a)
  let D := R \ lowSubsetSums A (k - 2)
  let F := T \ lowSubsetSums A (l - 2)
  let total := ∑ a ∈ A, a
  let reflect := fun t : ZMod N => total - t
  let F' := F.image reflect
  have inj : Set.InjOn (fun S : Finset (ZMod N) => ∑ a ∈ S, a)
      (E.powerset : Set (Finset (ZMod N))) := by
    simpa only [sub_zero] using anchored_subset_sums zero valid
  have cC : #C = 2 ^ (#A - 1) := by
    change #(E.powerset.image (fun S => ∑ a ∈ S, a)) = _
    rw [card_image_of_injOn inj, card_powerset, card_erase_of_mem zero]
  have cF' : #F' = #F := card_image_of_injective _ (fun _ _ h => sub_right_inj.mp h)
  have apart {j : ℕ} (hj : 2 ≤ j) {B : Finset (ZMod N)} (reps : RepeatedReps A B j) :
      Disjoint C (B \ lowSubsetSums A (j - 2)) := by
    apply disjoint_left.mpr
    intro r hr hd
    obtain ⟨S, hs, hsum⟩ := mem_image.mp hr
    have hsub := mem_powerset.mp hs
    have hSA := hsub.trans (erase_subset _ _)
    have hsize : j - 1 ≤ #S := by
      by_contra! small
      exact (mem_sdiff.mp hd).2 (mem_image.mpr
        ⟨S, mem_filter.mpr ⟨hs, by omega⟩, hsum⟩)
    have hzero : 0 ∉ S := fun h => (notMem_erase 0 A) (hsub h)
    obtain ⟨P, hP, repeatP, cardP, sumP⟩ := reps r (mem_sdiff.mp hd).1
    refine repeated_forbidden valid zero (insert_subset zero hSA) P hP repeatP ?_ ?_
    · rw [cardP, card_insert_of_notMem hzero]; omega
    · rw [sum_insert hzero, zero_add, hsum, sumP]
  have sumE : ∑ a ∈ E, a = total := by simpa [E, total] using sum_erase_add A id zero
  have reflectC {r : ZMod N} (hr : r ∈ C) : reflect r ∈ C := by
    obtain ⟨S, hs, rfl⟩ := mem_image.mp hr
    refine mem_image.mpr ⟨E \ S, mem_powerset.mpr sdiff_subset, ?_⟩
    have h := sum_sdiff (f := fun a : ZMod N => a) (mem_powerset.mp hs)
    rw [sumE] at h
    dsimp [reflect]
    linear_combination h
  have apart' : Disjoint C F' := by
    apply disjoint_left.mpr
    intro r hr hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    have hh := reflectC hr
    have inv : reflect (reflect x) = x := by dsimp [reflect]; ring
    rw [inv] at hh
    exact disjoint_left.mp (apart hl repsT) hh hx
  have noPair {i j : ℕ} {B B' : Finset (ZMod N)} (hij : i + j ≤ #A)
      (hB : RepeatedReps A B i) (hB' : RepeatedReps A B' j)
      {r s : ZMod N} (hr : r ∈ B) (hs : s ∈ B') (sumRS : r + s = total) : False := by
    obtain ⟨P, hP, repeatP, cardP, sumP⟩ := hB r hr
    obtain ⟨Q, hQ, _, cardQ, sumQ⟩ := hB' s hs
    refine repeated_forbidden valid zero (Subset.refl A) (P + Q)
      (fun x hx => ?_) (fun h => repeatP (Multiset.nodup_add.mp h).1) ?_ ?_
    · rcases Multiset.mem_add.mp hx with h | h
      · exact hP _ h
      · exact hQ _ h
    · rw [Multiset.card_add, cardP, cardQ]; omega
    · rwa [Multiset.sum_add, sumP, sumQ]
  have apartDD : Disjoint D F' := by
    apply disjoint_left.mpr
    intro r hr hs
    obtain ⟨s, hs', rfl⟩ := mem_image.mp hs
    exact noPair large repsR repsT (mem_sdiff.mp hr).1 (mem_sdiff.mp hs').1 (by dsimp [reflect]; ring)
  have cardPacked : #(C ∪ D ∪ F') = 2 ^ (#A - 1) + #D + #F := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨apart', apartDD⟩),
      card_union_of_disjoint (apart hk repsR), cC, cF']
  change 2 ^ (#A - 1) + #D + #F + (if k = l then 1 else 0) ≤ N
  by_cases eq : k = l
  · rw [if_pos eq]
    obtain ⟨m, hm⟩ := Finite.surjective_of_injective (mul_two_inj odd) total
    have mD : m ∉ D := fun h =>
      noPair (by omega) repsR repsR (mem_sdiff.mp h).1 (mem_sdiff.mp h).1 (by
        linear_combination hm)
    have mF : m ∉ F := fun h =>
      noPair (by omega) repsT repsT (mem_sdiff.mp h).1 (mem_sdiff.mp h).1 (by
        linear_combination hm)
    have mF' : m ∉ F' := by
      intro hr
      obtain ⟨x, hx, eqn⟩ := mem_image.mp hr
      have e : x = m := by dsimp [reflect] at eqn; linear_combination -eqn - hm
      exact mF (e ▸ hx)
    have mC : m ∉ C := by
      intro hr
      obtain ⟨S, hs, eqS⟩ := mem_image.mp hr
      have hs' : E \ S ∈ E.powerset := mem_powerset.mpr sdiff_subset
      have sums : (∑ a ∈ E \ S, a) = ∑ a ∈ S, a := by
        have h := sum_sdiff (f := fun a : ZMod N => a) (mem_powerset.mp hs)
        rw [sumE, eqS] at h
        rw [eqS]
        linear_combination h - hm
      have eq := inj hs' hs sums
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < #E by
        rw [card_erase_of_mem zero]; omega)
      have equiv : x ∈ E \ S ↔ x ∈ S := by rw [eq]
      simp only [mem_sdiff, hx, true_and] at equiv
      tauto
    have univBound := (insert m (C ∪ D ∪ F')).card_le_univ
    have mnot : m ∉ C ∪ D ∪ F' := by simp [mC, mD, mF']
    rwa [card_insert_of_notMem mnot, cardPacked, ZMod.card] at univBound
  · rw [if_neg eq, add_zero, ← cardPacked]
    simpa only [ZMod.card] using (C ∪ D ∪ F').card_le_univ

private theorem repeatedPacking {N k : ℕ} (odd : N % 2 = 1)
    (A R : Finset (ZMod N)) (hk : 2 ≤ k) (large : 2 * k ≤ #A)
    (zero : 0 ∈ A) (valid : IsValidMod A) (reps : RepeatedReps A R k) :
    2 ^ (#A - 1) + 2 * #(R \ lowSubsetSums A (k - 2)) + 1 ≤ N := by
  have bound := pairedPacking odd A R R hk hk (by omega) zero valid reps reps
  simp only [if_true] at bound
  omega

private theorem repeatedTripleBound {N : ℕ} (odd : N % 2 = 1)
    (A : Finset (ZMod N)) (large : 6 ≤ #A) (zero : 0 ∈ A) (valid : IsValidMod A) :
    2 ^ (#A - 1) + #A * (#A - 1) + 1 ≤ N := by
  classical
  let V := fun x : ZMod N => A.image (fun y => 2 * x + y)
  let R := A.biUnion V
  let D := R \ A
  have cardV (x : ZMod N) : #(V x) = #A :=
    card_image_of_injective _ (fun _ _ h => add_left_cancel h)
  have ov (a : ZMod N) (ha : a ∈ A) (b : ZMod N) (hb : b ∈ A) (hne : a ≠ b) :
      #(V a ∩ V b) ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    obtain ⟨hu1, hu2⟩ := mem_inter.mp hu
    obtain ⟨hv1, hv2⟩ := mem_inter.mp hv
    obtain ⟨i, hi, ei⟩ := mem_image.mp hu1
    obtain ⟨j, hj, ej⟩ := mem_image.mp hu2
    obtain ⟨k, hk, ek⟩ := mem_image.mp hv1
    obtain ⟨l, hl, el⟩ := mem_image.mp hv2
    have hji : j ≠ i := by
      intro e
      subst j
      exact hne (mul_two_cancel odd (by linear_combination ei - ej))
    have same : j - i = l - k := by linear_combination -ei + ej + ek - el
    obtain ⟨_, e⟩ := diff_inj_of_valid odd valid hj hi hl hk hji same
    rw [← ei, ← ek, e]
  have packing := countUnion V A #A (fun x _ => cardV x) ov
  change #A * #A ≤ #R + (#A).choose 2 at packing
  have subAR : A ⊆ R := fun a ha =>
    mem_biUnion.mpr ⟨0, zero, mem_image.mpr ⟨a, ha, by ring⟩⟩
  have cD := card_sdiff_add_card_eq_card subAR
  change #D + #A = #R at cD
  have squares : #A * #A = #A * (#A - 1) + #A := by
    calc
      #A * #A = #A * ((#A - 1) + 1) := by congr 1; omega
      _ = _ := by rw [Nat.mul_add, Nat.mul_one]
  have cchoose := Nat.choose_two_right #A
  have cDlow : #A * (#A - 1) ≤ 2 * #D := by omega
  have low : lowSubsetSums A 1 = A := by
    ext a
    constructor
    · intro ha
      obtain ⟨S, hs, hsum⟩ := mem_image.mp ha
      obtain ⟨hsub, hsize⟩ := mem_filter.mp hs
      rcases (show #S = 0 ∨ #S = 1 by omega) with h | h
      · rw [← hsum, card_eq_zero.mp h, sum_empty]
        exact zero
      · obtain ⟨x, rfl⟩ := card_eq_one.mp h
        rw [← hsum, sum_singleton]
        exact mem_of_mem_erase (mem_powerset.mp hsub (mem_singleton_self _))
    · intro ha
      by_cases eq : a = 0
      · subst a
        exact mem_image.mpr ⟨∅, by simp, by simp⟩
      · refine mem_image.mpr ⟨{a}, ?_, by simp⟩
        simp [eq, ha]
  have packed := repeatedPacking (k := 3) odd A R (by decide) (by omega) zero valid
    (by
      intro r hr
      obtain ⟨x, hx, h⟩ := mem_biUnion.mp hr
      obtain ⟨y, hy, hxy⟩ := mem_image.mp h
      exact ⟨triple x y, triple_inside hx hy, triple_repeated x y, triple_card x y,
        (triple_sum x y).trans hxy⟩)
  change 2 ^ (#A - 1) + 2 * #(R \ lowSubsetSums A 1) + 1 ≤ N at packed
  rw [low] at packed
  change 2 ^ (#A - 1) + 2 * #D + 1 ≤ N at packed
  omega

open scoped Pointwise

/-- The sums of j elements of A, with repetitions allowed. -/
private def foldSums {N : ℕ} (A : Finset (ZMod N)) : ℕ → Finset (ZMod N)
  | 0 => {0}
  | j + 1 => A + foldSums A j

/-- Sums of j + 2 elements of A with a repeated element. -/
private def repeatedSums {N : ℕ} (A : Finset (ZMod N)) (j : ℕ) : Finset (ZMod N) :=
  A.image (fun a => 2 * a) + foldSums A j

private theorem foldReps {N : ℕ} (A : Finset (ZMod N)) (j : ℕ) :
    ∀ r ∈ foldSums A j, ∃ P : Multiset (ZMod N),
      (∀ a ∈ P, a ∈ A) ∧ P.card = j ∧ P.sum = r := by
  classical
  induction j with
  | zero =>
    intro r hr
    have e : r = 0 := mem_singleton.mp hr
    exact ⟨0, by simp, by simp, by simp [e]⟩
  | succ j ih =>
    intro r hr
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hr
    obtain ⟨P, hP, hpCard, hpSum⟩ := ih y hy
    refine ⟨{x} + P, ?_, ?_, ?_⟩
    · intro a ha
      rcases Multiset.mem_add.mp ha with h | h
      · rwa [Multiset.mem_singleton.mp h]
      · exact hP _ h
    · simp [hpCard]
    · simp [hpSum]

private theorem repeatedSumsReps {N : ℕ} (A : Finset (ZMod N)) (j : ℕ) :
    RepeatedReps A (repeatedSums A j) (j + 2) := by
  classical
  intro r hr
  obtain ⟨t, ht, y, hy, rfl⟩ := mem_add.mp hr
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
  obtain ⟨P, hP, hpCard, hpSum⟩ := foldReps A j y hy
  refine ⟨({x, x} : Multiset (ZMod N)) + P, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rcases Multiset.mem_add.mp ha with h | h
    · simpa using (show a ∈ A by
        have e : a = x := by simpa using h
        rwa [e])
    · exact hP _ h
  · intro h
    simpa using (Multiset.nodup_add.mp h).1
  · simp [hpCard]
  · simp [hpSum, two_mul, add_assoc]

/-- A repeated sum and a reflected repeated sum occupy distinct positions outside the subset sums
if the two lengths add to at most the size of the original set. -/
theorem pairedRepeatedBound {N : ℕ} (odd : N % 2 = 1) (A : Finset (ZMod N)) (i j : ℕ)
    (large : i + j + 4 ≤ #A) (zero : 0 ∈ A) (valid : IsValidMod A) :
    2 ^ (#A - 1) + #(repeatedSums A i \ lowSubsetSums A i) +
      #(repeatedSums A j \ lowSubsetSums A j) + (if i = j then 1 else 0) ≤ N := by
  have h := pairedPacking odd A (repeatedSums A i) (repeatedSums A j)
    (by omega) (by omega) (show (i + 2) + (j + 2) ≤ #A by omega) zero valid
    (repeatedSumsReps A i) (repeatedSumsReps A j)
  simpa only [Nat.add_sub_cancel, Nat.add_right_cancel_iff] using h


/-- The packing constraints from all pairs of lengths. -/
private def FitsRepeatedPacking {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  ∀ i j : ℕ, i + j + 4 ≤ #A →
    2 ^ (#A - 1) + #(repeatedSums A i \ lowSubsetSums A i) +
      #(repeatedSums A j \ lowSubsetSums A j) + (if i = j then 1 else 0) ≤ N

/-- Prime moduli at sizes seven and eight, above the repeated-triple bound. -/
def H1 : Prop :=
  ∀ (N : ℕ), N.Prime → ∀ A : Finset (ZMod N),
    (#A = 7 ∨ #A = 8) → 0 ∈ A → 1 ∈ A →
    2 ^ (#A - 1) + #A * (#A - 1) + 1 ≤ N →
    N + 1 < 2 ^ #A → ¬ IsValidMod A

/-- Prime moduli at sizes nine and ten, subject to the packing constraints. -/
def H2 : Prop :=
  ∀ (N : ℕ), N.Prime → ∀ A : Finset (ZMod N),
    (#A = 9 ∨ #A = 10) → 0 ∈ A → 1 ∈ A →
    2 ^ (#A - 1) + #A * (#A - 1) + 1 ≤ N →
    FitsRepeatedPacking A → N + 1 < 2 ^ #A → ¬ IsValidMod A

/-- Prime moduli at size eleven and above, subject to the packing constraints. -/
def H3 : Prop :=
  ∀ (N : ℕ), N.Prime → ∀ A : Finset (ZMod N),
    11 ≤ #A → 0 ∈ A → 1 ∈ A →
    2 ^ (#A - 1) + #A * (#A - 1) + 1 ≤ N →
    FitsRepeatedPacking A → N + 1 < 2 ^ #A → ¬ IsValidMod A

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R1.H1 := by
  intro small middle large N prime A hn zero one lower valid
  have odd : N % 2 = 1 := prime.eq_two_or_odd.resolve_left (by
    intro eq
    subst N
    have cap : #A ≤ 2 := by simpa only [ZMod.card] using A.card_le_univ
    omega)
  have bound := repeatedTripleBound odd A hn zero valid
  have packing : FitsRepeatedPacking A :=
    fun i j h => pairedRepeatedBound odd A i j h zero valid
  by_contra! below
  rcases (show #A = 6 ∨ (#A = 7 ∨ #A = 8) ∨ (#A = 9 ∨ #A = 10) ∨ 11 ≤ #A by omega)
    with h6 | h78 | h910 | h11
  · rw [h6] at bound below
    norm_num at bound below
    omega
  · exact small N prime A h78 zero one bound below valid
  · exact middle N prime A h910 zero one bound packing below valid
  · exact large N prime A h11 zero one bound packing below valid

end OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R1_H1_R1
