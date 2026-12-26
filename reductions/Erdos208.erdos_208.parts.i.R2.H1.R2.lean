import OMAReductions.R_Erdos208_erdos_208_parts_i_R2

namespace OMA.R_Erdos208_erdos_208_parts_i_R2_H1_R2

open Finset Filter Classical

/-- A weak consequence of zero density of primes. -/
def H1 : Prop :=
  ∀ᶠ L : ℕ in atTop, ((Ioc (4*L) (32*L)).filter Nat.Prime).card ≤ L / 4


/-- Only fixed positive shifts are needed for the two-point estimate. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ h ∈ Icc (1 : ℕ) 63, ∀ᶠ x : ℕ in atTop,
    let L := ⌈(x : ℝ) ^ ε⌉₊
    let hit := fun L y : ℕ => ∃ p k : ℕ, p.Prime ∧ 32*L < p ∧ p ≤ k ∧ y = k*(p*p)
    ((Ioc x (x+32*L-h)).filter (fun y => hit L y ∧ hit L (y+h))).card ≤ L / 252

lemma unique_multiple (x L p a b : ℕ) (hl : 3 ≤ L) (hp : 4*L < p)
    (ha : a ∈ Ioc x (x+32*L)) (hb : b ∈ Ioc x (x+32*L))
    (da : p*p ∣ a) (db : p*p ∣ b) : a = b := by
  have hs : 32*L < p*p := by nlinarith
  have aux : ∀ u v, u ∈ Ioc x (x+32*L) → v ∈ Ioc x (x+32*L) → p*p ∣ u → p*p ∣ v → v ≤ u := by
    intro u v hu hv du dv
    by_contra! lt
    have ht := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub dv du)
    rw [mem_Ioc] at hu hv
    omega
  exact le_antisymm (aux b a hb ha db da) (aux a b ha hb da db)

set_option maxRecDepth 8192 in
lemma split_hits (x L : ℕ) (f : ℕ → Prop) (y : ℕ)
    (iy : y ∈ Ioc x (x+32*L)) (u : f y) :
    y ∈ ((Icc (1 : ℕ) 63).biUnion (fun h =>
      (Ioc x (x+32*L-h)).filter (fun a => f a ∧ f (a+h)))) ∪
      ((Ioc x (x+32*L)).filter (fun a => f a ∧
        ∀ z : ℕ, f z → z ∈ Ioc x (x+32*L) → a < z → a+64 ≤ z)) := by
    let I := Ioc x (x+32*L)
    rcases Classical.em (∀ z : ℕ, f z → z ∈ I → y < z → y+64 ≤ z) with sep | sep
    · exact mem_union_right _ (mem_filter.mpr ⟨iy,u,sep⟩)
    push Not at sep
    obtain ⟨z,v,iz,yz,gap⟩ := sep
    have zy := mem_Ioc.mp iz
    have yy : y ∈ I := iy
    have xy := (mem_Ioc.mp yy).1
    refine mem_union_left _ (mem_biUnion.mpr ⟨z-y,mem_Icc.mpr ⟨by omega,by omega⟩,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨xy,by omega⟩,u,?_⟩⟩)
    rwa [Nat.add_sub_of_le yz.le]

set_option maxRecDepth 8192 in
theorem main : H1 → H2 → OMA.R_Erdos208_erdos_208_parts_i_R2.H1 := by
  intro h1 h2 ε he
  have ht : Tendsto (fun x : ℕ => ⌈(x : ℝ) ^ ε⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually h1, ht.eventually_ge_atTop 3,
    (eventually_all_finset (Icc (1 : ℕ) 63)).mpr (h2 ε he)] with x hp hl hh
  let L := ⌈(x : ℝ) ^ ε⌉₊
  let hit := fun L y : ℕ => ∃ p k : ℕ, p.Prime ∧ 32*L < p ∧ p ≤ k ∧ y = k*(p*p)
  let I := Ioc x (x+32*L)
  let P := (Ioc (4*L) (32*L)).filter Nat.Prime
  let F := fun p : ℕ => I.filter (fun y => p*p ∣ y)
  let D := Icc (1 : ℕ) 63
  let G := fun h : ℕ => (Ioc x (x+32*L-h)).filter (fun y => hit L y ∧ hit L (y+h))
  let S := I.filter (fun y => hit L y ∧ ∀ z : ℕ, hit L z → z ∈ I → y < z → y+64 ≤ z)
  change P.card ≤ L / 4 at hp
  change 3 ≤ L at hl
  have hP : (P.biUnion F).card ≤ L / 4 := by
    refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => 1) ?_).trans ?_)
    · intro p h
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨ia,da⟩ := mem_filter.mp ha
      obtain ⟨ib,db⟩ := mem_filter.mp hb
      exact unique_multiple x L p a b hl (mem_Ioc.mp (mem_filter.mp h).1).1 ia ib da db
    · simpa using hp
  have hD : (D.biUnion G).card ≤ 63 * (L / 252) := by
    refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => L / 252) hh).trans ?_)
    simp [D]
  have hS : S.card ≤ (L+1) / 2 := by
    rw [← card_range ((L+1) / 2)]
    apply card_le_card_of_injOn (fun y => (y-x-1)/64)
    · intro y hy
      have hi := mem_Ioc.mp (mem_filter.mp hy).1
      apply mem_range.mpr
      change (y-x-1)/64 < (L+1)/2
      omega
    · intro a ha b hb eq
      obtain ⟨ia,ua,va⟩ := mem_filter.mp ha
      obtain ⟨ib,ub,vb⟩ := mem_filter.mp hb
      have ab := va b ub ib
      have ba := vb a ua ia
      have ax := (mem_Ioc.mp ia).1
      have bx := (mem_Ioc.mp ib).1
      change (a-x-1)/64 = (b-x-1)/64 at eq
      omega
  refine le_trans (card_le_card (t := P.biUnion F ∪ (D.biUnion G ∪ S)) ?_) ?_
  · intro y hy
    obtain ⟨iy,p,pm,k,_,e,lo,hi⟩ := mem_filter.mp hy
    have pr := (Nat.mem_primeFactors.mp pm).1
    by_cases sm : p ≤ 32*L
    · exact mem_union_left _ (mem_biUnion.mpr ⟨p,mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨lo,sm⟩,pr⟩,mem_filter.mpr ⟨iy,⟨k,e.trans (Nat.mul_comm _ _)⟩⟩⟩)
    change p ≤ max (32*L) k at hi
    have u : hit L y := ⟨p,k,pr,by omega,by omega,e⟩
    exact mem_union_right _ (split_hits x L (hit L) y iy u)
  · have a := card_union_le (P.biUnion F) (D.biUnion G ∪ S)
    have b := card_union_le (D.biUnion G) S
    change _ ≤ L
    omega

end OMA.R_Erdos208_erdos_208_parts_i_R2_H1_R2
