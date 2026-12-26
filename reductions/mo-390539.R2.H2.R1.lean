import OMAReductions.R_mo_390539_R2

-- Reduction mo-390539.R2.H2.R1 of step mo-390539.R2.H2
-- Credit: @snowmanonice
-- SPDX-License-Identifier: Apache-2.0

/-!
# Three levels of a modular Baranyai coloring

Source: https://mathoverflow.net/questions/390539 (Ronald Watro).
The parent reduction is by @bigdegenenergy. We use the old-edge capacity
observation in @yuka30240's note 2740019. The new obstruction compares the
three residue intervals pointwise and sums over their starting positions.
-/

namespace OMA.R_mo_390539_R2_H2_R1
open OMA.S_mo_390539 Finset

variable {k m h A B D d r : ℕ}

private theorem palette (hk : 2 < k) (hm : 0 < m) :
    M k (k*m) = (k*m-1).choose (k-1) ∧
    (k*m).choose k = M k (k*m) * m := by
  have hn : 0 < k*m := by positivity
  have e := Nat.add_one_mul_choose_eq (k*m-1) (k-1)
  rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel (show 1 ≤ k by omega)] at e
  have a : M k (k*m) = (k*m-1).choose (k-1) := by
    unfold M
    apply Nat.div_eq_of_eq_mul_right hn
    exact (mul_comm _ _).trans e.symm
  refine ⟨a,?_⟩
  rw [a]
  apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < k)
  rw [← e]
  ring

private theorem pack (E : Finset (Finset ℕ)) (N : ℕ)
    (sub : ∀ e ∈ E, e ⊆ range N ∧ #e = k)
    (sep : ∀ e ∈ E, ∀ t ∈ E, e ≠ t → Disjoint e t) :
    #E * k ≤ N := by
  have h : (↑E : Set (Finset ℕ)).PairwiseDisjoint id := by
    intro e he t ht ne
    exact sep e he t ht ne
  have u : E.biUnion id ⊆ range N := by
    intro v hv
    obtain ⟨e,he,ev⟩ := mem_biUnion.mp hv
    exact (sub e he).1 ev
  have l := card_le_card u
  rw [card_biUnion h,card_range] at l
  have c : ∑ e ∈ E, #(id e) = #E * k := by
    calc
      _ = ∑ _e ∈ E, k := sum_congr rfl fun e he => (sub e he).2
      _ = _ := by simp
  exact c ▸ l

private theorem balanced {g : Finset ℕ → ℕ} {L n : ℕ} (hk : 2 < k)
    (E : Finset (Finset ℕ)) (size : #E = L*n)
    (sub : ∀ e ∈ E, e ⊆ range (k*n) ∧ #e = k)
    (bound : ∀ e ∈ E, g e < L)
    (proper : ∀ e ∈ E, ∀ t ∈ E, g e = g t → e ≠ t → Disjoint e t)
    (x : ℕ) (hx : x < L) : #{e ∈ E | g e = x} = n := by
  let w := fun y => #{e ∈ E | g e = y}
  have cap (y : ℕ) : w y ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < k)
    rw [mul_comm n k]
    apply pack
    · intro t ht
      exact sub t (mem_filter.mp ht).1
    · intro e he t ht
      obtain ⟨he,eq⟩ := mem_filter.mp he
      obtain ⟨ht,et⟩ := mem_filter.mp ht
      exact proper e he t ht (eq.trans et.symm)
  have maps : Set.MapsTo g E (range L : Finset ℕ) := fun e he => mem_range.mpr (bound e he)
  have total : ∑ y ∈ range L, w y = L*n := (card_eq_sum_card_fiberwise maps).symm.trans size
  change w x = n
  by_contra ne
  have strict : (∑ y ∈ range L, w y) < ∑ _y ∈ range L, n :=
    sum_lt_sum (fun i _ => cap i) ⟨x,mem_range.mpr hx,lt_of_le_of_ne (cap x) ne⟩
  simp [total] at strict

private theorem old_count {g : Finset ℕ → ℕ} {L : ℕ} (hk : 2 < k) (hm : 0 < m)
    (modulus : M k (k*(m+h)) = L)
    (bound : ∀ e, g e < L)
    (proper : let E := powersetCard k (range (k*(m+h)))
              ∀ e ∈ E, ∀ t ∈ E, g e = g t → e ≠ t → Disjoint e t)
    (x : ℕ) (hx : x < L) :
    m ≤ #{e ∈ powersetCard k (range (k*m)) | g e = x} + (k-1)*h := by
  let E := powersetCard k (range (k*(m+h)))
  have size : #E = L*(m+h) := by
    rw [← modulus]
    simpa [E] using (palette hk (by omega : 0 < m+h)).2
  have full := balanced (g := g) hk E size (fun _ he => mem_powersetCard.mp he)
    (fun e _ => bound e) proper x hx
  let F := {e ∈ E | g e = x}
  let S := {e ∈ F | e ⊆ range (k*m)}
  let T := {e ∈ F | ¬e ⊆ range (k*m)}
  have sl : S ⊆ {e ∈ powersetCard k (range (k*m)) | g e = x} := by
    intro e he
    obtain ⟨he,sub⟩ := mem_filter.mp he
    obtain ⟨he,eq⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,(mem_powersetCard.mp he).2⟩,eq⟩
  have pick (e : Finset ℕ) (he : e ∈ T) :
      ∃ v, v ∈ e ∧ v ∈ Ico (k*m) (k*(m+h)) := by
    obtain ⟨he,ne⟩ := mem_filter.mp he
    obtain ⟨v,hv,nv⟩ := not_subset.mp ne
    have ub := (mem_powersetCard.mp (mem_filter.mp he).1).1 hv
    exact ⟨v,hv,mem_Ico.mpr ⟨le_of_not_gt (mt mem_range.mpr nv),mem_range.mp ub⟩⟩
  choose! a ha hb using pick
  have tl : #T ≤ #(Ico (k*m) (k*(m+h))) := by
    apply card_le_card_of_injOn a (fun e he => hb e he)
    intro e he t ht eq
    by_contra ne
    obtain ⟨u,eu⟩ := mem_filter.mp (mem_filter.mp he).1
    obtain ⟨v,ev⟩ := mem_filter.mp (mem_filter.mp ht).1
    exact disjoint_left.mp (proper e u t v (eu.trans ev.symm) ne)
      (ha e he) (eq.symm ▸ ha t ht)
  rw [Nat.card_Ico,Nat.mul_add,Nat.add_sub_cancel_left] at tl
  have part : #S + #T = m+h :=
    (card_filter_add_card_filter_not (s := F) (fun e => e ⊆ range (k*m))).trans full
  have small := card_le_card sl
  have ar : k*h = (k-1)*h + h := by
    conv_lhs => lhs; rw [show k=k-1+1 by omega]
    ring
  omega

private theorem segment_cap (u : ℕ → ℕ) (q : ℕ)
    (fit : r+D ≤ A+d)
    (lower : ∀ i < A+d, m ≤ u i + q)
    (total : ∑ i ∈ range (A+d), u i = A*m) :
    (∑ i ∈ range D, u (r+i)) + (A+d)*m ≤ A*m + D*m + (A+d-D)*q := by
  let t := A+d-(r+D)
  have first : r*m ≤ ∑ i ∈ range r, (u i + q) := by
    simpa using (sum_le_sum (s := range r) (f := fun _ => m)
      (g := fun i => u i + q) (fun i hi => lower i ((mem_range.mp hi).trans_le (by omega))))
  have last : t*m ≤ ∑ i ∈ range t, (u (r+D+i) + q) := by
    apply le_trans (b := ∑ _i ∈ range t, m) (by simp)
    apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    dsimp [t] at this
    exact lower _ (by omega)
  have eq : ∑ i ∈ range (r+D+t), u i = A*m := by
    rwa [show r+D+t=A+d by dsimp [t]; omega]
  rw [sum_range_add,sum_range_add] at eq
  simp only [sum_add_distrib,sum_const,card_range,smul_eq_mul] at first last
  have ar : (A+d)*m = r*m + D*m + t*m := by
    rw [← Nat.add_mul,← Nat.add_mul,show r+D+t=A+d by dsimp [t]; omega]
  have ar' : (A+d-D)*q = r*q+t*q := by
    rw [← Nat.add_mul, show A+d-D=r+t by dsimp [t]; omega]
  omega

private theorem in_strip {y : ℤ} {x L : ℕ} (lx : x < L)
    (ny : 0 ≤ y) (uy : y < ↑x + 2*(L:ℤ)) :
    (y % (L:ℤ)).toNat = x ↔ y = (x:ℤ) ∨ y = ↑x + (L:ℤ) := by
  have pl : 0 < (L:ℤ) := by omega
  constructor
  · intro eq
    have h := Int.emod_nonneg y pl.ne'
    have a : y % L = ↑x := by omega
    have b := Int.emod_add_mul_ediv y L
    rcases lt_trichotomy (y / (L:ℤ)) 0 with t|t|t
    · have c := mul_le_mul_of_nonneg_left (show y / (L:ℤ) ≤ -1 by omega) pl.le
      omega
    · rw [t,mul_zero] at b
      omega
    · by_cases u : y / (L:ℤ) = 1
      · rw [u,mul_one] at b
        omega
      have c := mul_le_mul_of_nonneg_left (show (2:ℤ) ≤ y / (L:ℤ) by omega) pl.le
      omega
  · rintro (rfl|rfl)
    · rw [Int.emod_eq_of_lt (by omega) (by omega),Int.toNat_natCast]
    · rw [Int.add_emod_right,Int.emod_eq_of_lt (by omega) (by omega),Int.toNat_natCast]

variable {α : Type}

private theorem arc_iff {a b L : ℕ} (_ab : a ≤ b) (bL : b ≤ L) (pos : 0 < L)
    {x : ℤ} (lx : 0 ≤ x) (hx : x < (a:ℤ)+2*L) :
    (x % (L:ℤ)).toNat ∈ Ico a b ↔
    ((a:ℤ) ≤ x ∧ x < b) ∨ (↑a + (L:ℤ) ≤ x ∧ x < ↑b + (L:ℤ)) := by
  let y := (x % (L:ℤ)).toNat
  have u := Int.emod_lt_of_pos x (by omega : 0 < (L:ℤ))
  rw [mem_Ico]
  constructor
  · intro h
    have c := (in_strip (L := L) (x := y) (y := x) (by unfold y;omega) lx
      (by unfold y;omega)).mp rfl
    unfold y at c
    omega
  · intro h
    by_cases f : x < (L:ℤ)
    · rw [Int.emod_eq_of_lt lx f]
      omega
    · have e : x % (L:ℤ) = x-L := by
        rw [← Int.sub_emod_right,Int.emod_eq_of_lt (by omega) (by omega)]
      rw [e]
      omega

/-- For an interior label the two positive contributions partition the
negative one. This holds both before and after one shift by the moduli. -/
private theorem clean_arcs (J : Finset ℕ) (pos : 0 < A) (le : d ≤ D)
    (fit : ∀ j ∈ J, r ≤ j ∧ j+D+d ≤ A)
    (x : ℤ) (lx : 0 ≤ x) (hx : x < (r:ℤ)+2*A) :
    #{j ∈ J | (x % (A:ℤ)).toNat ∈ Ico (j+d) (j+D)} +
    #{j ∈ J | (x % ((A+D:ℕ):ℤ)).toNat ∈ Ico j (j+d)} =
    #{j ∈ J | (x % ((A+d:ℕ):ℤ)).toNat ∈ Ico j (j+D)} := by
  simp only [card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  obtain ⟨lo,hi⟩ := fit j hj
  have a := arc_iff (a := j+d) (b := j+D) (by omega) (by omega) pos lx (by omega)
  have b := arc_iff (a := j) (b := j+d) (by omega) (by omega)
    (show 0 < A+D by omega) lx (by omega)
  have c := arc_iff (a := j) (b := j+D) (by omega) (by omega)
    (show 0 < A+d by omega) lx (by omega)
  simp only [a,b,c]
  split_ifs <;> omega

/-- A label x = a+nA has B-residue represented by a-nd. If the A arc
contributes and the B arc misses, the start lies in a strip of length |n|d. -/
private theorem lost (J : Finset ℕ) (pos : 0 < A)
    (fit : ∀ j ∈ J, r ≤ j ∧ j+D+d ≤ A)
    (x : ℤ) :
    #{j ∈ J | (x % (A:ℤ)).toNat ∈ Ico (j+d) (j+D) ∧
        (x % ((A+d:ℕ):ℤ)).toNat ∉ Ico j (j+D)} ≤ (x/(A:ℤ)).natAbs*d := by
  let a := (x % (A:ℤ)).toNat
  let n := x/(A:ℤ)
  let y := (a:ℤ) - n*d
  have eq : x % ((A+d:ℕ):ℤ) = y % ((A+d:ℕ):ℤ) := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    have e : (a:ℤ) = x % (A:ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have t : x-y = ((A+d:ℕ):ℤ)*n := by
      dsimp [y,n]
      rw [e]
      linarith [Int.emod_add_mul_ediv x (A:ℤ)]
    rw [t,Int.mul_emod_right]
  have skip (j : ℕ) (hj : j ∈ J)
      (ne : (x % ((A+d:ℕ):ℤ)).toNat ∉ Ico j (j+D)) :
      y < j ∨ (j:ℤ)+D ≤ y := by
    obtain ⟨_,cap⟩ := fit j hj
    rw [eq,mem_Ico] at ne
    by_contra! h
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at ne
    omega
  let g := n.natAbs*d
  have len (u : ℕ) : #(Ico u (u+g)) = g := by simp [Nat.card_Ico]
  change _ ≤ g
  by_cases hn : 0 ≤ n
  · have e : y = (a:ℤ) - g := by
      have hn' : (n.natAbs:ℤ) = n := by omega
      simp only [y,g,Nat.cast_mul,hn']
    rw [← len (a+1-g)]
    apply card_le_card
    intro j hj
    obtain ⟨hj,hj',miss⟩ := mem_filter.mp hj
    have u : a ∈ Ico (j+d) (j+D) := hj'
    have := skip j hj miss
    rw [mem_Ico] at u ⊢
    omega
  · have e : y = (a:ℤ) + g := by
      have hn' : (n.natAbs:ℤ) = -n := by omega
      simp only [y,g,Nat.cast_mul,hn',neg_mul,sub_eq_add_neg]
    rw [← len (a+1-D)]
    apply card_le_card
    intro j hj
    obtain ⟨hj,hj',miss⟩ := mem_filter.mp hj
    have u : a ∈ Ico (j+d) (j+D) := hj'
    have := skip j hj miss
    rw [mem_Ico] at u ⊢
    omega

private theorem local_cost (J : Finset ℕ) (pos : 0 < A) (le : d ≤ D)
    (fit : ∀ j ∈ J, r ≤ j ∧ j+D+d ≤ A) (x : ℤ) :
    #{j ∈ J | (x % (A:ℤ)).toNat ∈ Ico (j+d) (j+D)} +
    #{j ∈ J | (x % ((A+D:ℕ):ℤ)).toNat ∈ Ico j (j+d)} ≤
    #{j ∈ J | (x % ((A+d:ℕ):ℤ)).toNat ∈ Ico j (j+D)} +
      if x < 0 ∨ (r:ℤ)+2*A ≤ x then min (2*#J) (((x/(A:ℤ)).natAbs+1)*d) else 0 := by
  split
  · rw [← min_add_add_left]
    apply le_min
    · have a := card_filter_le J (fun j => (x % (A:ℤ)).toNat ∈ Ico (j+d) (j+D))
      have b := card_filter_le J (fun j => (x % ((A+D:ℕ):ℤ)).toNat ∈ Ico j (j+d))
      omega
    let F := {j ∈ J | (x % (A:ℤ)).toNat ∈ Ico (j+d) (j+D)}
    let U := {j ∈ J | (x % ((A+d:ℕ):ℤ)).toNat ∈ Ico j (j+D)}
    have h : #(F \ U) ≤ (x/(A:ℤ)).natAbs*d := by
      apply le_trans _ (lost J pos fit x)
      apply card_le_card
      intro j hj
      obtain ⟨a,b⟩ := mem_sdiff.mp hj
      obtain ⟨u,v⟩ := mem_filter.mp a
      exact mem_filter.mpr ⟨u,v,fun t => b (mem_filter.mpr ⟨u,t⟩)⟩
    have m : #F ≤ #(F \ U) + #U := by
      exact (card_le_card (show F ⊆ F \ U ∪ U from fun j hj =>
        mem_union.mpr (or_iff_not_imp_right.mpr fun ht => mem_sdiff.mpr ⟨hj,ht⟩))).trans
        (card_union_le _ _)
    let y := (x % ((A+D:ℕ):ℤ)).toNat
    have q : #{j ∈ J | y ∈ Ico j (j+d)} ≤ d := by
      apply le_trans (b := #(Ico (y+1-d) (y+1)))
      · apply card_le_card
        intro j hj
        have := mem_Ico.mp (mem_filter.mp hj).2
        exact mem_Ico.mpr ⟨by omega,by omega⟩
      · rw [Nat.card_Ico]; omega
    change #F + #{j ∈ J | y ∈ Ico j (j+d)} ≤ #U + _
    rw [Nat.add_mul,one_mul]
    omega
  · rw [clean_arcs J pos le fit x (by omega) (by omega),add_zero]

private theorem arc_count (S : Finset α) (g : α → ℕ) (j l : ℕ) :
    #{x ∈ S | g x ∈ Ico j (j+l)} =
      ∑ i ∈ range l, #{x ∈ S | g x = j+i} := by
  simp only [card_filter]
  rw [sum_comm (s := range l)]
  apply sum_congr rfl
  intro x _
  by_cases u : g x ∈ Ico j (j+l)
  · rw [if_pos u, sum_eq_single (g x-j)]
    · have := mem_Ico.mp u
      rw [if_pos (show g x = j+(g x-j) by omega)]
    · intro i _ hi
      rw [if_neg (by omega)]
    · intro h
      rw [mem_range] at h
      have := mem_Ico.mp u
      omega
  · rw [if_neg u, sum_eq_zero]
    intro i hi
    rw [mem_range] at hi
    rw [mem_Ico] at u
    rw [if_neg (by omega)]

private theorem interchange (S : Finset α) (J : Finset ℕ) (p : α → ℕ → Prop)
    [∀ x j, Decidable (p x j)] :
    ∑ x ∈ S, #{j ∈ J | p x j} = ∑ j ∈ J, #{x ∈ S | p x j} := by
  simp only [card_filter]
  rw [sum_comm]

/-- One starting position costs at least dm - (A+d-D)q - dqh. -/
private theorem mass (S : Finset α) (g : α → ℤ) (q j : ℕ)
    (size : #S = A*m) (fit : j + D + d ≤ A) (le : d ≤ D)
    (hc : ∀ i < A, #{t ∈ S | (g t % (A:ℤ)).toNat = i} = m)
    (hb : ∀ i < A+d, m ≤ #{t ∈ S | (g t % ((A+d:ℕ):ℤ)).toNat = i} + q)
    (hl : ∀ i < A+D, m ≤ #{t ∈ S | (g t % ((A+D:ℕ):ℤ)).toNat = i} + q*h)
    (pos : 0 < A) :
    d*m + #{x ∈ S | (g x % ((A+d:ℕ):ℤ)).toNat ∈ Ico j (j+D)} ≤
    ((A+d-D)*q + d*(q*h)) + (#{x ∈ S | (g x % (A:ℤ)).toNat ∈ Ico (j+d) (j+D)} +
    #{x ∈ S | (g x % ((A+D:ℕ):ℤ)).toNat ∈ Ico j (j+d)}) := by
  let c := fun L x : ℕ => #{t ∈ S | (g t % (L:ℤ)).toNat = x}
  have total : ∑ i ∈ range (A+d), c (A+d) i = A*m := by
    apply Eq.trans _ size
    symm
    apply card_eq_sum_card_fiberwise
    intro t _
    apply mem_range.mpr
    dsimp only
    have := Int.emod_lt_of_pos (g t) (by omega : 0 < ((A+d:ℕ):ℤ))
    omega
  have a : #{x ∈ S | (g x % (A:ℤ)).toNat ∈ Ico (j+d) (j+D)} + d*m = D*m := by
    rw [show j+D=j+d+(D-d) by omega,arc_count S (fun t => (g t % (A:ℤ)).toNat)]
    have t : ∑ i ∈ range (D-d), c A (j+d+i) = ∑ _i ∈ range (D-d), m := by
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      exact hc _ (by omega)
    change (∑ i ∈ range (D-d), c A (j+d+i)) + _ = _
    rw [t,sum_const,card_range,smul_eq_mul,← Nat.add_mul,Nat.sub_add_cancel le]
  have b := segment_cap (c (A+d)) q (r := j) (D := D) (by omega) hb total
  have u : ∑ _i ∈ range d, m ≤ ∑ i ∈ range d, (c (A+D) (j+i)+q*h) := by
    apply sum_le_sum
    intro i hi
    rw [mem_range] at hi
    exact hl _ (by omega)
  rw [sum_const,card_range,smul_eq_mul,sum_add_distrib,sum_const,card_range,smul_eq_mul] at u
  rw [Nat.add_mul] at b
  rw [arc_count S (fun t => (g t % ((A+d:ℕ):ℤ)).toNat),
    arc_count S (fun t => (g t % ((A+D:ℕ):ℤ)).toNat)]
  unfold c at b u
  omega

/-- Sum first over starts, then over old edges. -/
private theorem aggregate (S : Finset α) (g : α → ℤ) (q : ℕ) (J : Finset ℕ)
    (size : #S = A*m) (fit : ∀ j ∈ J, r ≤ j ∧ j+D+d ≤ A) (le : d ≤ D)
    (hc : ∀ i < A, #{t ∈ S | (g t % (A:ℤ)).toNat = i} = m)
    (hb : ∀ i < A+d, m ≤ #{t ∈ S | (g t % ((A+d:ℕ):ℤ)).toNat = i} + q)
    (hl : ∀ i < A+D, m ≤ #{t ∈ S | (g t % ((A+D:ℕ):ℤ)).toNat = i} + q*h)
    (pos : 0 < A) :
    #J*(d*m) ≤ #J*((A+d-D)*q + d*(q*h)) +
    ∑ t ∈ S with g t < 0 ∨ (r:ℤ)+2*A ≤ g t,
      min (2*#J) (((g t/(A:ℤ)).natAbs+1)*d) := by
  have u := sum_le_sum (s := J) fun j hj => mass (h := h) S g q j size (fit j hj).2 le hc hb hl pos
  have v := sum_le_sum (s := S) fun x _ => local_cost J pos le fit (g x)
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at u v
  rw [interchange,interchange,interchange] at v
  rw [sum_filter,Nat.mul_add (#J)]
  have w := u.trans (Nat.add_le_add_left v _)
  omega

private theorem lift_proper {f : (Fin k → ℕ) → ℤ}
    {N L P : ℕ} (hf : IsColoring k N f) (hc : M k N = L)
    (pos : 0 < L) (dvd : L ∣ P) (z : ℤ)
    (a : Finset ℕ → Fin k → ℕ)
    (enum : ∀ t : Finset ℕ, #t = k → StrictMono (a t) ∧ Set.range (a t) = ↑t) :
    let g := fun t => (f (a t) - z) % (P:ℤ)
    let S := powersetCard k (range N)
    ∀ e ∈ S, ∀ t ∈ S, (g e % (L:ℤ)).toNat = (g t % (L:ℤ)).toNat →
      e ≠ t → Disjoint e t := by
  intro g S e he t ht eq ne
  obtain ⟨ue,se⟩ := mem_powersetCard.mp he
  obtain ⟨ut,st⟩ := mem_powersetCard.mp ht
  obtain ⟨me,re⟩ := enum e se
  obtain ⟨mt,rt⟩ := enum t st
  have ed : ∀ i, a e i < N := fun i => mem_range.mp (ue (show a e i ∈ (↑e : Set ℕ)
    from re ▸ (show a e i ∈ Set.range (a e) from ⟨i,rfl⟩)))
  have td : ∀ i, a t i < N := fun i => mem_range.mp (ut (show a t i ∈ (↑t : Set ℕ)
    from rt ▸ (show a t i ∈ Set.range (a t) from ⟨i,rfl⟩)))
  have ep : (L:ℤ) ≠ 0 := by omega
  have y : g e % (L:ℤ) = g t % (L:ℤ) := by
    have := Int.emod_nonneg (g e) ep
    have := Int.emod_nonneg (g t) ep
    omega
  have dd : (L:ℤ) ∣ (P:ℤ) := by exact_mod_cast dvd
  dsimp [g] at y
  rw [Int.emod_emod_of_dvd _ dd,Int.emod_emod_of_dvd _ dd,
    Int.emod_eq_emod_iff_emod_sub_eq_zero,sub_sub_sub_cancel_right] at y
  have same : f (a e) % (M k N:ℤ) = f (a t) % (M k N:ℤ) := by
    rw [hc,Int.emod_eq_emod_iff_emod_sub_eq_zero]
    exact y
  rcases hf _ _ me mt ed td same with eq'|dis
  · exact (ne (Finset.coe_injective (re.symm.trans ((congrArg Set.range eq').trans rt)))).elim
  · rw [re,rt] at dis
    exact Finset.disjoint_coe.mp dis

/-- The charge bound at three levels. The same estimate works for signed
integer labels (P = 0) and cyclic labels (P any positive common multiple).
J is any collection of starting positions satisfying the indicated constraints. -/
theorem three_levels {f : (Fin k → ℕ) → ℤ} (hk : 2 < k) (hm : 0 < m)
    (fa : IsColoring k (k*m) f) (fb : IsColoring k (k*(m+1)) f)
    (fc : IsColoring k (k*(m+h)) f)
    (ma : M k (k*m) = A) (mb : M k (k*(m+1)) = A+d)
    (mc : M k (k*(m+h)) = A+D)
    (J : Finset ℕ) (fit : ∀ j ∈ J, r ≤ j ∧ j+D+d ≤ A) (le : d ≤ D)
    (P : ℕ) (da : A ∣ P) (db : A+d ∣ P) (dc : A+D ∣ P) (z : ℤ) :
    ∃ T : Finset (Fin k → ℕ),
      (∀ a ∈ T, StrictMono a ∧ (∀ i, a i < k*m) ∧
        ((f a-z) % (P:ℤ) < 0 ∨ (r:ℤ)+2*A ≤ (f a-z) % (P:ℤ))) ∧
      #J*(d*m) ≤ #J*((A+d-D)*(k-1) + d*((k-1)*h)) +
      ∑ a ∈ T, min (2*#J) (((((f a-z) % (P:ℤ))/(A:ℤ)).natAbs+1)*d) := by
  classical
  let a : Finset ℕ → Fin k → ℕ :=
    fun t => if h : #t = k then (t.orderEmbOfFin h : Fin k → ℕ) else fun _ => 0
  have enum (t : Finset ℕ) (et : #t=k) :
      StrictMono (a t) ∧ Set.range (a t) = ↑t := by
    dsimp [a]
    rw [dif_pos et]
    exact ⟨(t.orderEmbOfFin et).strictMono,range_orderEmbOfFin t et⟩
  let S := powersetCard k (range (k*m))
  let g := fun t => (f (a t) - z) % (P:ℤ)
  let F := {t ∈ S | g t < 0 ∨ (r:ℤ)+2*A ≤ g t}
  have size : #S = A*m := by
    rw [← ma]
    simpa [S] using (palette hk hm).2
  have pos : 0 < A := by
    rw [← ma,(palette hk hm).1]
    have := Nat.le_mul_of_pos_right k hm
    exact Nat.choose_pos (by omega)
  have bound (L : ℕ) (l : 0 < L) (e : Finset ℕ) : (g e % (L:ℤ)).toNat < L := by
    have := Int.emod_lt_of_pos (g e) (by omega : 0 < (L:ℤ))
    omega
  have hA := balanced (g := fun t => (g t % (A:ℤ)).toNat) hk S size
    (fun _ he => mem_powersetCard.mp he) (fun t _ => bound A pos t)
    (lift_proper fa ma pos da z a enum)
  have hB := old_count (g := fun t => (g t % ((A+d:ℕ):ℤ)).toNat) hk hm mb
    (bound _ (by omega)) (lift_proper fb mb (by omega) db z a enum)
  have hC := old_count (g := fun t => (g t % ((A+D:ℕ):ℤ)).toNat) hk hm mc
    (bound _ (by omega)) (lift_proper fc mc (by omega) dc z a enum)
  have inj : Set.InjOn a ↑F := by
    intro t ht u hu e
    have ht' := (enum t (mem_powersetCard.mp (mem_filter.mp ht).1).2).2
    have hu' := (enum u (mem_powersetCard.mp (mem_filter.mp hu).1).2).2
    exact Finset.coe_injective (ht'.symm.trans ((congrArg Set.range e).trans hu'))
  refine ⟨F.image a,?_,?_⟩
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨mem,le⟩ := mem_filter.mp ht
    obtain ⟨sub,eq⟩ := mem_powersetCard.mp mem
    obtain ⟨mono,ran⟩ := enum t eq
    refine ⟨mono,?_,le⟩
    intro i
    apply mem_range.mp
    apply sub
    exact (show a t i ∈ (↑t : Set ℕ) from ran ▸ (show a t i ∈ Set.range (a t) from ⟨i,rfl⟩))
  · rw [sum_image inj]
    simp only [Nat.mul_one] at hB
    exact aggregate S g (k-1) J size fit le hA hB hC pos

/-! ## Growth of the binomial palette -/

private theorem change_size (q n u : ℕ) :
    n.choose (q+1) + ∑ j ∈ range u, (n+j).choose q = (n+u).choose (q+1) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [sum_range_succ,← add_assoc,ih,← add_assoc,Nat.choose_succ_succ,add_comm]

private theorem expansion (hk : 2 < k) (hm : 0 < m) (h : ℕ) :
    M k (k*m) + ∑ j ∈ range (k*h), (k*m-1+j).choose (k-2) = M k (k*(m+h)) := by
  rw [(palette hk hm).1,(palette hk (by omega : 0 < m+h)).1,
    show k-1=k-2+1 by omega]
  have pos : 0 < k*m := by positivity
  rw [show k*(m+h)-1=k*m-1+k*h by rw [Nat.mul_add]; omega]
  exact change_size _ _ _

private theorem step_lower (hk : 2 < k) (hm : 0 < m)
    (ma : M k (k*m) = A) (mb : M k (k*(m+1)) = A+d) :
    (k-1)*A < m*d := by
  let n := k*m-1
  let b := n.choose (k-2)
  have ge := Nat.le_mul_of_pos_right k hm
  have pb : 0 < b := Nat.choose_pos (by dsimp [n]; omega)
  have e := expansion hk hm 1
  rw [ma,mb,Nat.mul_one] at e
  have kd : k*b ≤ d := by
    rw [← Nat.add_left_cancel e]
    apply le_trans (b := ∑ _j ∈ range k, b) (by simp)
    exact sum_le_sum fun j _ => Nat.choose_le_choose _ (Nat.le_add_right n j)
  have c := Nat.choose_succ_right_eq n (k-2)
  have aa : n.choose (k-1) = A := (palette hk hm).1.symm.trans ma
  rw [show k-2+1=k-1 by omega,aa,mul_comm A] at c
  calc
    (k-1)*A = b*(n-(k-2)) := c
    _ < b*(k*m) := Nat.mul_lt_mul_of_pos_left (by dsimp [n]; omega) pb
    _ = m*(k*b) := by ring
    _ ≤ _ := Nat.mul_le_mul_left m kd

private theorem step_upper (hk : 2 < k) (hm : 0 < m) (ph : 0 < h)
    (ma : M k (k*m) = A) (mc : M k (k*(m+h)) = A+D) :
    m*D ≤ h*((k-1)*(A+D)) := by
  let n := k*(m+h)-1
  let b := n.choose (k-2)
  have e := expansion hk hm h
  rw [ma,mc] at e
  have pm : 0 < k*m := by positivity
  have dn : D ≤ k*h*b := by
    rw [← Nat.add_left_cancel e]
    apply le_trans (b := ∑ _j ∈ range (k*h), b) _ (by simp)
    apply sum_le_sum
    intro j hj
    have jl := mem_range.mp hj
    apply Nat.choose_le_choose
    dsimp [n]
    rw [Nat.mul_add]
    omega
  have c := Nat.choose_succ_right_eq n (k-2)
  have aa : n.choose (k-1) = A+D := (palette hk (by omega : 0 < m+h)).1.symm.trans mc
  rw [show k-2+1=k-1 by omega,aa,mul_comm (A+D)] at c
  have dn' : k*m ≤ n-(k-2) := by
    have := Nat.le_mul_of_pos_right k ph
    dsimp [n]
    rw [Nat.mul_add]
    omega
  calc
    m*D ≤ m*(k*h*b) := Nat.mul_le_mul_left _ dn
    _ = h*(b*(k*m)) := by ring
    _ ≤ h*(b*(n-(k-2))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ dn')
    _ = _ := by rw [← c]

private theorem choose_ratio (n m i u : ℕ) (pn : 0 < n)
    (small : n ≤ k*(m+1)) :
    (m+i+1) * n.choose (u+1) ≤ (m+1) * (n+k*i).choose (u+1) := by
  have a := Nat.add_one_mul_choose_eq (n-1) u
  have b := Nat.add_one_mul_choose_eq (n+k*i-1) u
  rw [Nat.sub_add_cancel pn] at a
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n+k*i)] at b
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < u+1)
  rw [mul_assoc,mul_assoc (m+1),← a,← b,← mul_assoc,← mul_assoc]
  apply Nat.mul_le_mul _ (Nat.choose_le_choose _ (by omega))
  nlinarith [Nat.mul_le_mul_right i small]

private theorem faster (hk : 2 < k) (hm : 0 < m)
    (ma : M k (k*m) = A) (mb : M k (k*(m+1)) = A+d)
    (mc : M k (k*(m+h)) = A+D) :
    h*h*d + 2*(m+1)*h*d ≤ 2*(m+1)*D + h*d := by
  have e := expansion hk hm 1
  rw [ma,mb,Nat.mul_one] at e
  have pm : k ≤ k*m := Nat.le_mul_of_pos_right k hm
  have gain (i : ℕ) :
      (m+i+1)*d + (m+1)*M k (k*(m+i)) ≤ (m+1)*M k (k*(m+(i+1))) := by
    have b := expansion hk (by omega : 0 < m+i) 1
    rw [Nat.mul_one,add_assoc m i 1] at b
    rw [← b,Nat.mul_add (m+1),add_comm ((m+1)*M k (k*(m+i)))]
    apply Nat.add_le_add_right
    rw [← Nat.add_left_cancel e,Finset.mul_sum,Finset.mul_sum]
    apply sum_le_sum
    intro j hj
    have uj := mem_range.mp hj
    rw [show k-2=k-3+1 by omega]
    have eq : k*(m+i)-1+j=k*m-1+j+k*i := by rw [Nat.mul_add]; omega
    rw [eq]
    exact choose_ratio _ _ _ _ (by omega) (by rw [Nat.mul_add]; omega)
  have seq (i : ℕ) : i*i*d + 2*(m+1)*i*d + 2*(m+1)*A ≤
      2*(m+1)*M k (k*(m+i)) + i*d := by
    induction i with
    | zero => simp [ma]
    | succ i ih =>
      have g := gain i
      linarith
  have t := seq h
  rw [mc] at t
  linarith

private theorem scale_bounds (m t s h : ℕ) (ht : 1 ≤ t) (hk : 2 < k)
    (es : s = 4*k*t) (hm : 64*s^2 ≤ m) (eh : h = m/s) :
    0 < m ∧ 1 ≤ h ∧ s*h ≤ m ∧ m ≤ 2*s*h ∧ 8*m ≤ h*h := by
  have sp : 0 < s := by rw [es]; positivity
  have sm : s ≤ m := by nlinarith
  have ph : 1 ≤ h := by rw [eh]; exact (Nat.le_div_iff_mul_le sp).mpr (by omega)
  have hi : m < (h+1)*s := (Nat.div_lt_iff_lt_mul sp).mp (by omega)
  have lo : s*h ≤ m := by rw [eh]; exact Nat.mul_div_le _ _
  have high : m ≤ 2*s*h := by nlinarith
  have hh : 16*s ≤ h := by
    apply Nat.le_of_mul_le_mul_left _ sp
    nlinarith
  exact ⟨by omega,ph,lo,high,by nlinarith [Nat.mul_le_mul_right h hh]⟩

private theorem near {t : ℕ} (hk : 2 < k) (ht : 1 ≤ t) (hm : 0 < m) (ph : 1 ≤ h)
    (low : 4*k*t*h ≤ m)
    (ma : M k (k*m) = A) (mc : M k (k*(m+h)) = A+D) :
    3*t*D ≤ A := by
  have u := step_upper hk hm ph ma mc
  have l : h*(k*(4*t*D)) ≤ h*(k*(A+D)) := by
    calc
      _ = 4*k*t*h*D := by ring
      _ ≤ m*D := Nat.mul_le_mul_right _ low
      _ ≤ _ := u.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))
  have s := Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left l ph) (by omega : 0 < k)
  nlinarith

private theorem obstruction (m q h d D A s E : ℕ) (pm : 0 < m) (pq : 1 ≤ q)
    (upper : m ≤ 2*s*h) (large : 8*m ≤ h*h) (hm : h ≤ m)
    (fit : D ≤ A) (front : q*A < m*d)
    (gain : h*h*d + 2*(m+1)*h*d ≤ 2*(m+1)*D + h*d)
    (bound : d*m ≤ (A+d-D)*q + d*(q*h) + E) :
    A ≤ 32*s^2*E := by
  have e : D ≤ (h+1)*d+E := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < q from pq)
    have b : (A+d-D)*q + D*q = (A+d)*q := by
      rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
    linarith [Nat.le_mul_of_pos_left E pq]
  have c : h*h*d ≤ 8*m*E := by
    have pm2 : 2 ≤ m := by
      by_contra! e
      nlinarith
    have y : 2*(2*(m+1)+h) ≤ h*h := by omega
    linarith [Nat.mul_le_mul_right d y, Nat.mul_le_mul_left (2*(m+1)) e,
      Nat.le_mul_of_pos_left E pm]
  have z : m*m*d ≤ (2*s*h)*(2*s*h)*d := Nat.mul_le_mul_right _ (Nat.mul_le_mul upper upper)
  apply Nat.le_of_mul_le_mul_left _ pm
  calc
    m*A ≤ m*m*d := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left A pq).trans front.le)
    _ ≤ _ := z
    _ = 4*s^2*(h*h*d) := by ring
    _ ≤ 4*s^2*(8*m*E) := Nat.mul_le_mul_left _ c
    _ = _ := by ring

private theorem tails (T : Finset α) (w : α → ℕ) (s K : ℕ)
    (pd : 0 < d) (nd : d ≤ D) (scale : m*d ≤ 2*s*D)
    (cost : D*K ≤ ∑ a ∈ T, min (2*D) (w a*d))
    (need : A ≤ 32*s^2*K) :
    A ≤ 64*s^2*#T ∧ m*A ≤ 64*s^3*(∑ a ∈ T, w a) := by
  have pd' := pd.trans_le nd
  have thin : D*K ≤ D*(2*#T) := by
    apply le_trans cost
    apply le_trans (b := ∑ _a ∈ T, 2*D)
    · exact sum_le_sum fun i _ => min_le_left _ _
    rw [sum_const,smul_eq_mul]
    exact le_of_eq (by ring)
  have thick : D*K ≤ (∑ a ∈ T, w a)*d := by
    apply le_trans cost
    rw [sum_mul]
    exact sum_le_sum fun i _ => min_le_right _ _
  constructor
  · apply le_trans need
    apply le_trans (Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_left thin pd'))
    exact le_of_eq (by ring)
  · apply Nat.le_of_mul_le_mul_right _ pd
    calc
      m*A*d ≤ m*(32*s^2*K)*d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ need)
      _ = 32*s^2*K*(m*d) := by ring
      _ ≤ 32*s^2*K*(2*s*D) := Nat.mul_le_mul_left _ scale
      _ = 64*s^3*(D*K) := by ring
      _ ≤ 64*s^3*((∑ a ∈ T, w a)*d) := Nat.mul_le_mul_left _ thick
      _ = _ := by ring

/-- At all sufficiently large scales, many old edges escape every interval
of relative width 3 - 1/t, with a lower bound on their total weight.
This also holds on the circle of any modulus P
divisible by the three indicated palette sizes, including signed lifts at P = 0. -/
theorem dispersion {f : (Fin k → ℕ) → ℤ} (hk : 2 < k) {t : ℕ} (ht : 1 ≤ t)
    (hm : 64*(4*k*t)^2 ≤ m) (eh : h = m/(4*k*t))
    (fa : IsColoring k (k*m) f) (fb : IsColoring k (k*(m+1)) f)
    (fc : IsColoring k (k*(m+h)) f)
    (P : ℕ) (da : M k (k*m) ∣ P) (db : M k (k*(m+1)) ∣ P)
    (dc : M k (k*(m+h)) ∣ P) (z : ℤ) :
    ∃ T : Finset (Fin k → ℕ), M k (k*m) ≤ 64*(4*k*t)^2*#T ∧
      m*M k (k*m) ≤ 64*(4*k*t)^3*
        (∑ a ∈ T, ((((f a-z) % (P:ℤ))/(M k (k*m):ℤ)).natAbs+1)) ∧
      ∀ a ∈ T, StrictMono a ∧ (∀ i, a i < k*m) ∧
        ((f a-z) % (P:ℤ) < 0 ∨
          ((3*t-1:ℕ):ℤ) * M k (k*m) ≤ (t:ℤ) * ((f a-z) % (P:ℤ))) := by
  obtain ⟨pm,ph,low,upper,large⟩ := scale_bounds m t (4*k*t) h ht hk rfl hm eh
  let A := M k (k*m)
  have ma : M k (k*m) = A := rfl
  obtain ⟨d,mb⟩ := Nat.exists_eq_add_of_le (show A ≤ M k (k*(m+1)) from
    (Nat.le_add_right _ _).trans_eq (expansion hk pm 1))
  obtain ⟨D,mc⟩ := Nat.exists_eq_add_of_le (show A ≤ M k (k*(m+h)) from
    (Nat.le_add_right _ _).trans_eq (expansion hk pm h))
  have nd : d ≤ D := by
    have x : A+d ≤ A+D := by
      rw [← mb,← mc,(palette hk (by omega : 0 < m+1)).1,
        (palette hk (by omega : 0 < m+h)).1]
      exact Nat.choose_le_choose _ (Nat.sub_le_sub_right
        (Nat.mul_le_mul_left _ (by omega)) _)
    omega
  have vr := near hk ht pm ph low ma mc
  have sq : t*(2*D+d) ≤ A := by nlinarith [Nat.mul_le_mul_left t nd]
  have cap := (Nat.le_mul_of_pos_left _ ht).trans sq
  let r := A-(2*D+d)
  have fit : r+2*D+d=A := by dsimp [r]; omega
  let J := Ico r (r+D)
  have jsize : #J = D := by simp [J,Nat.card_Ico]
  have jf : ∀ j ∈ J, r ≤ j ∧ j+D+d ≤ A := by
    intro j hj
    have := mem_Ico.mp hj
    omega
  rw [ma] at da
  rw [mb] at db
  rw [mc] at dc
  obtain ⟨T,spec,tail⟩ := three_levels hk pm fa fb fc ma mb mc J jf nd P da db dc z
  have hm' : h ≤ m := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 4*k*t)).trans low
  rw [jsize] at tail
  let U := (A+d-D)*(k-1) + d*((k-1)*h)
  let K := d*m-U
  have cost : D*K ≤ ∑ a ∈ T, min (2*D) (((((f a-z) % (P:ℤ))/(A:ℤ)).natAbs+1)*d) := by
    rw [show K=d*m-U from rfl,Nat.mul_sub]
    exact Nat.sub_le_iff_le_add'.mpr tail
  have gain := faster hk pm ma mb mc
  have front := step_lower hk pm ma mb
  have pd : 0 < d := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at front; omega)
  have need := obstruction m (k-1) h d D A (4*k*t) K pm (by omega) upper large hm'
    (by omega) front gain (show d*m ≤ U + K by unfold K; omega)
  have scale : m*d ≤ 2*(4*k*t)*D := by
    have g : h*d ≤ D := by
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*(m+1))
      linarith [Nat.mul_le_mul_right d (Nat.le_mul_of_pos_left h ph)]
    apply le_trans (Nat.mul_le_mul_right d upper)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ g
  have both := tails T (fun a => (((f a-z) % (P:ℤ))/(A:ℤ)).natAbs+1)
    (4*k*t) K pd nd scale cost need
  refine ⟨T,both.1,both.2,?_⟩
  intro a ha
  obtain ⟨mono,ub,l⟩ := spec a ha
  refine ⟨mono,ub,l.imp_right ?_⟩
  intro big
  have point : (3*t-1)*A ≤ t*(r+2*A) := by
    have y := congrArg (fun x => t*x) fit
    have rel : (3*t-1)*A + A = 3*t*A := by
      rw [← Nat.succ_mul,show (3*t-1).succ=3*t by omega]
    linarith
  change ((3*t-1:ℕ):ℤ) * A ≤ _
  apply le_trans _ (mul_le_mul_of_nonneg_left big (by omega : 0 ≤ (t:ℤ)))
  exact_mod_cast point

private theorem weight_cap {C : ℕ} {x z : ℤ} (pa : 0 < A)
    (lx : x.natAbs ≤ C*A) (lz : z.natAbs ≤ (C+3)*A) :
    ((x-z)/(A:ℤ)).natAbs+1 ≤ 2*C+5 := by
  have a : 0 < (A:ℤ) := by omega
  have h : (A:ℤ) * ((x-z)/(A:ℤ)) = x-z - (x-z)%(A:ℤ) := by
    linarith [Int.emod_add_mul_ediv (x-z) (A:ℤ)]
  have e := Int.emod_lt_of_pos (x-z) a
  have f := Int.emod_nonneg (x-z) a.ne'
  have x' : |x| ≤ (C:ℤ)*A := by
    rw [← Int.natCast_natAbs,← Nat.cast_mul]
    exact_mod_cast lx
  have z' : |z| ≤ ((C:ℤ)+3)*A := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast lz
  obtain ⟨xl,xu⟩ := abs_le.mp x'
  obtain ⟨zl,zu⟩ := abs_le.mp z'
  have p : -(2*(C:ℤ)+4) ≤ (x-z)/(A:ℤ) := by
    apply le_of_mul_le_mul_left _ a
    linarith
  have q : (x-z)/(A:ℤ) ≤ 2*(C:ℤ)+4 := by
    apply le_of_mul_le_mul_left _ a
    linarith
  omega

/-- The bounded-growth branch. On the old edges the absolute value is at most
a fixed multiple of the palette size, yet a positive fraction must escape each short
interval of relative width strictly below three. It suffices to test starts
with absolute value at most (C+3) palettes since others cover no labels. -/
def H1 : Prop :=
  ∀ (k : ℕ) (f : (Fin k → ℕ) → ℤ), 2 < k →
    (¬ ∃ g : ℕ → ℤ, ∀ a : Fin k → ℕ, StrictMono a → f a = g (∑ i, a i)) →
    ∀ C : ℕ, (∀ m : ℕ, 0 < m → ∀ a : Fin k → ℕ, StrictMono a →
      (∀ i, a i < k*m) → (f a).natAbs ≤ C*M k (k*m)) →
    (∀ t m : ℕ, 1 ≤ t → 64*(4*k*t)^2 ≤ m → ∀ z : ℤ,
      z.natAbs ≤ (C+3)*M k (k*m) →
      ∃ T : Finset (Fin k → ℕ), m*M k (k*m) ≤ 64*(4*k*t)^3*((2*C+5)*#T) ∧
        ∀ a ∈ T, StrictMono a ∧ (∀ i, a i < k*m) ∧
          (f a-z < 0 ∨ ((3*t-1:ℕ):ℤ)*M k (k*m) ≤ (t:ℤ)*(f a-z))) →
    ¬ (∀ N : ℕ, 0 < N → k ∣ N → IsColoring k N f)

/-- Unbounded growth. Here the restriction is on residues for every common
positive modulus, so moving the labels by multiples of that modulus cannot
be used to satisfy the dispersion test. -/
def H2 : Prop :=
  ∀ (k : ℕ) (f : (Fin k → ℕ) → ℤ), 2 < k →
    (¬ ∃ g : ℕ → ℤ, ∀ a : Fin k → ℕ, StrictMono a → f a = g (∑ i, a i)) →
    (∀ C : ℕ, ∃ m : ℕ, 0 < m ∧ ∃ a : Fin k → ℕ, StrictMono a ∧
      (∀ i, a i < k*m) ∧ C*M k (k*m) < (f a).natAbs) →
    (∀ t m : ℕ, 1 ≤ t → 64*(4*k*t)^2 ≤ m → ∀ P : ℕ, 0 < P →
      M k (k*m) ∣ P → M k (k*(m+1)) ∣ P → M k (k*(m+m/(4*k*t))) ∣ P →
      ∀ z : ℤ, ∃ T : Finset (Fin k → ℕ), M k (k*m) ≤ 64*(4*k*t)^2*#T ∧
        ∀ a ∈ T, StrictMono a ∧ (∀ i, a i < k*m) ∧
          ((3*t-1:ℕ):ℤ)*M k (k*m) ≤ (t:ℤ)*((f a-z) % (P:ℤ))) →
    ¬ (∀ N : ℕ, 0 < N → k ∣ N → IsColoring k N f)

theorem main : H1 → H2 → OMA.R_mo_390539_R2.H2 := by
  intro bounded unbounded k f hk nsum hf
  have test (t m : ℕ) (ht : 1 ≤ t) (hm : 64*(4*k*t)^2 ≤ m) :=
    let h := m/(4*k*t)
    have pm : 0 < m := (scale_bounds m t (4*k*t) h ht hk rfl hm rfl).1
    dispersion hk ht hm (show h = m/(4*k*t) from rfl)
      (hf (k*m) (by positivity) (dvd_mul_right _ _))
      (hf (k*(m+1)) (by positivity) (dvd_mul_right _ _))
      (hf (k*(m+h)) (by positivity) (dvd_mul_right _ _))
  by_cases small : ∃ C : ℕ, ∀ m : ℕ, 0 < m → ∀ a : Fin k → ℕ, StrictMono a →
      (∀ i, a i < k*m) → (f a).natAbs ≤ C*M k (k*m)
  · obtain ⟨C,bnd⟩ := small
    refine bounded k f hk nsum C bnd ?_ hf
    intro t m ht hm z hz
    have pm := (scale_bounds m t (4*k*t) (m/(4*k*t)) ht hk rfl hm rfl).1
    have pa : 0 < M k (k*m) := by
      rw [(palette hk pm).1]
      have := Nat.le_mul_of_pos_right k pm
      exact Nat.choose_pos (by omega)
    obtain ⟨T,_,weight,spec⟩ := test t m ht hm 0 (dvd_zero _) (dvd_zero _) (dvd_zero _) z
    simp only [Nat.cast_zero,Int.emod_zero] at weight spec
    refine ⟨T,weight.trans (Nat.mul_le_mul_left _ ?_),spec⟩
    apply le_trans (b := ∑ _a ∈ T, (2*C+5))
    · apply sum_le_sum
      intro a ha
      obtain ⟨mono,ub,_⟩ := spec a ha
      exact weight_cap pa (bnd m pm a mono ub) hz
    rw [sum_const,smul_eq_mul,mul_comm]
  · push Not at small
    refine unbounded k f hk nsum small ?_ hf
    intro t m ht hm P hp pa pb pc z
    obtain ⟨T,spec,_,esc⟩ := test t m ht hm P pa pb pc z
    refine ⟨T,spec,?_⟩
    intro a ha
    obtain ⟨mono,ub,or⟩ := esc a ha
    exact ⟨mono,ub,or.resolve_left (not_lt_of_ge
      (Int.emod_nonneg _ (by omega : (P:ℤ) ≠ 0)))⟩

end OMA.R_mo_390539_R2_H2_R1
