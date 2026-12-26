import OMAReductions.R_mo_455518_R1

/-!
# Lower shadows of divisor ideals above a peak

Credit: @para1lel. The peak and saturation hypotheses come from @gearashi's
reduction (#187464). Divisors in the top half of the interval are maximal,
so counting their deletions proves Hall directly in the upper rank band.
In the remaining band, a small shadow yields a minimal deficient family.
Two rows have at most one common deletion, which bounds its size from below.
A large shadow instead yields a small family on the opposite side with at
least two neighbors at every incident upper vertex.
-/

namespace OMA.R_mo_455518_R1_H1_R1
open Finset OMA.S_mo_455518
open scoped Classical

private theorem erase_large {n x : ℕ} {a : Finset ℕ} (ha : a ∈ ideals n)
    (hx : x ∈ a) (large : x ∉ Icc 1 (n / 2)) : a.erase x ∈ ideals n := by
  obtain ⟨_,bound,closed⟩ := mem_filter.mp ha
  have sub := (erase_subset x a).trans bound
  refine mem_filter.mpr ⟨mem_powerset.mpr sub,sub,?_⟩
  intro y hy d hdy
  obtain ⟨ne,ya⟩ := mem_erase.mp hy
  refine mem_erase.mpr ⟨?_,closed y ya d hdy⟩
  rintro rfl
  obtain ⟨k,rfl⟩ := hdy
  have dx := mem_Icc.mp (bound hx)
  have dy := mem_Icc.mp (bound ya)
  have two : 2 ≤ k := by
    by_contra! lt
    interval_cases k <;> simp_all
  have := Nat.mul_le_mul_left d two
  exact large (mem_Icc.mpr ⟨dx.1,by omega⟩)

private theorem row_bound {n r : ℕ} {a : Finset ℕ}
    (ha : a ∈ (ideals n).filter (fun D => D.card = r+1))
    (T : Finset (Finset ℕ))
    (cover : ∀ b ∈ (ideals n).filter (fun D => D.card = r), b ⊆ a → b ∈ T) :
    r+1 - n/2 ≤ (T.filter (fun b => b ⊆ a)).card := by
  obtain ⟨ideal,sz⟩ := mem_filter.mp ha
  have lo : r+1 - n/2 ≤ (a \ Icc 1 (n/2)).card := by
    simpa [sz] using le_card_sdiff (Icc 1 (n/2)) a
  apply lo.trans
  apply card_le_card_of_injOn a.erase _ (a.erase_injOn.mono (sdiff_subset : a \ Icc 1 (n/2) ⊆ a))
  intro x hx
  obtain ⟨xa,large⟩ := mem_sdiff.mp hx
  have h : a.erase x ∈ (ideals n).filter (fun D => D.card = r) :=
    mem_filter.mpr ⟨erase_large ideal xa large,by rw [card_erase_of_mem xa,sz,Nat.add_sub_cancel]⟩
  exact mem_filter.mpr ⟨cover _ h (erase_subset _ _),erase_subset _ _⟩

private theorem column_bound {n r : ℕ} {b : Finset ℕ} {X : Finset (Finset ℕ)}
    (hb : b ∈ (ideals n).filter (fun D => D.card = r))
    (sub : X ⊆ (ideals n).filter (fun D => D.card = r+1)) :
    (X.filter (fun a => b ⊆ a)).card ≤ n-r := by
  obtain ⟨ideal,sz⟩ := mem_filter.mp hb
  have bound : b ⊆ Icc 1 n := mem_powerset.mp (mem_filter.mp ideal).1
  let E := Icc 1 n \ b
  have cover : X.filter (fun a => b ⊆ a) ⊆ E.image (fun x => insert x b) := by
    intro a ha
    obtain ⟨xa,ba⟩ := mem_filter.mp ha
    obtain ⟨ia,sa⟩ := mem_filter.mp (sub xa)
    obtain ⟨x,xb,eq⟩ := exists_eq_insert_iff.mpr ⟨ba,by rw [sz,sa]⟩
    have xa' : x ∈ a := eq ▸ mem_insert_self _ _
    exact mem_image.mpr ⟨x,mem_sdiff.mpr ⟨(mem_filter.mp ia).2.1 xa',xb⟩,eq⟩
  apply (card_le_card cover).trans
  apply card_image_le.trans
  simp [E,card_sdiff_of_subset bound,sz]

/-- Distinct upper ideals cannot share two different lower neighbors. -/
private theorem two_rows {r : ℕ} {a c : Finset ℕ} (sa : a.card = r+1)
    (sc : c.card = r+1) (ne : a ≠ c) (T : Finset (Finset ℕ))
    (ht : ∀ b ∈ T, b.card = r) :
    (T.filter (fun b => b ⊆ a)).card + (T.filter (fun b => b ⊆ c)).card ≤ T.card+1 := by
  have cap : (a ∩ c).card ≤ r := by
    by_contra! h
    exact ne ((eq_of_subset_of_card_le inter_subset_left (show a.card ≤ (a ∩ c).card by omega)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (by omega)))
  let A := T.filter (fun b => b ⊆ a)
  let C := T.filter (fun b => b ⊆ c)
  have unique (b) (hb : b ∈ A ∩ C) : b = a ∩ c := by
    obtain ⟨left,right⟩ := mem_inter.mp hb
    exact eq_of_subset_of_card_le (subset_inter (mem_filter.mp left).2 (mem_filter.mp right).2)
      (by rw [ht b (mem_filter.mp left).1]; exact cap)
  have one : (A ∩ C).card ≤ 1 := card_le_one.mpr (fun b hb d hd => (unique b hb).trans (unique d hd).symm)
  have both : A ∪ C ⊆ T := union_subset (filter_subset _ _) (filter_subset _ _)
  rw [← card_union_add_card_inter A C]
  exact Nat.add_le_add (card_le_card both) one

/-- Rank counts alone must decrease on the remaining band. -/
def H1 : Prop := ∀ n p : ℕ, p ≤ n →
    (∀ j ≤ n, ((ideals n).filter (fun D => D.card = j)).card ≤
      ((ideals n).filter (fun D => D.card = p)).card) →
    ∀ r : ℕ, p ≤ r → r < n → r+1 - n/2 < n-r →
    ((ideals n).filter (fun D => D.card = r+1)).card ≤
      ((ideals n).filter (fun D => D.card = r)).card

/-- Test only small families without a private deletion, starting at twice the row bound. -/
def H2 : Prop := ∀ n p : ℕ, p ≤ n →
    (∀ j ≤ n, ((ideals n).filter (fun D => D.card = j)).card ≤
      ((ideals n).filter (fun D => D.card = p)).card) →
    ∀ r : ℕ, p ≤ r → r < n → r+1 - n/2 < n-r →
    let L := (ideals n).filter (fun D => D.card = r+1)
    let M := (ideals n).filter (fun D => D.card = r)
    let N := fun (Y : Finset (Finset ℕ)) => M.filter (fun b => ∃ a ∈ Y, b ⊆ a)
    ∀ X ⊆ L, 2 * (r+1 - n/2) ≤ X.card → 2 * X.card ≤ M.card+1 →
      (∀ a ∈ X, N (X.erase a) = N X) → X.card ≤ (N X).card

/-- Dual expansion with the rank difference as slack. Each upper neighbor must
have at least two deletions in the test family. -/
def H3 : Prop := ∀ n p : ℕ, p ≤ n →
    (∀ j ≤ n, ((ideals n).filter (fun D => D.card = j)).card ≤
      ((ideals n).filter (fun D => D.card = p)).card) →
    ∀ r : ℕ, p ≤ r → r < n → r+1 - n/2 < n-r →
    let L := (ideals n).filter (fun D => D.card = r+1)
    let M := (ideals n).filter (fun D => D.card = r)
    ∀ Y ⊆ M, Y.Nonempty → 2 * Y.card ≤ M.card →
      let A := L.filter (fun a => ∃ b ∈ Y, b ⊆ a)
      (∀ a ∈ A, 2 ≤ (Y.filter (fun b => b ⊆ a)).card) →
      Y.card + L.card ≤ A.card + M.card

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_mo_455518_R1.H1 := by
  intro rank small dual n p pn peak r pr rn L M q N X sub _ sat
  have monoN {U V : Finset (Finset ℕ)} (uv : U ⊆ V) : N U ⊆ N V := by
    intro b hb
    obtain ⟨bm,a,au,ba⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨bm,a,uv au,ba⟩
  have rows {U : Finset (Finset ℕ)} (us : U ⊆ L) (a) (ha : a ∈ U) :
      r+1 - n/2 ≤ ((N U).filter (fun b => b ⊆ a)).card :=
    row_bound (us ha) (N U) (fun _ bm ba => mem_filter.mpr ⟨bm,a,ha,ba⟩)
  by_cases band : r+1 - n/2 < n-r
  case neg =>
    apply Nat.le_of_mul_le_mul_right _ (Nat.sub_pos_of_lt rn)
    apply card_mul_le_card_mul q
    · exact fun a ha => (le_of_not_gt band).trans (rows sub a ha)
    · exact fun _ hb => column_bound (mem_filter.mp hb).1 sub
  by_contra! deficient
  have shadow : N X ⊆ M := filter_subset _ _
  by_cases half : 2 * (N X).card < M.card
  · let bad := X.powerset.filter (fun U => (N U).card < U.card)
    obtain ⟨U,hu,least⟩ := exists_min_image bad card
      ⟨X,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,deficient⟩⟩
    obtain ⟨ux,fail⟩ := mem_filter.mp hu
    have us := (mem_powerset.mp ux).trans sub
    have tight (a) (ha : a ∈ U) : (U.erase a).card ≤ (N (U.erase a)).card := by
      by_contra! smaller
      have h := least (U.erase a) (mem_filter.mpr
        ⟨mem_powerset.mpr ((erase_subset a U).trans (mem_powerset.mp ux)),smaller⟩)
      rw [card_erase_of_mem ha] at h
      omega
    have invariant (a) (ha : a ∈ U) : N (U.erase a) = N U := by
      apply eq_of_subset_of_card_le (monoN (erase_subset a U))
      have h := tight a ha
      rw [card_erase_of_mem ha] at h
      omega
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < U.card by omega)
    have bound : 2 * (r+1 - n/2) ≤ U.card := by
      by_cases size : 1 < U.card
      · obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp size
        have pair := two_rows (mem_filter.mp (us hx)).2 (mem_filter.mp (us hy)).2 ne (N U)
          (fun _ hb => (mem_filter.mp (mem_filter.mp hb).1).2)
        have rx := rows us x hx
        have ry := rows us y hy
        omega
      · have h := (rows us a ha).trans (card_filter_le _ _)
        omega
    have sz := tight a ha
    rw [card_erase_of_mem ha,invariant a ha] at sz
    have incl := card_le_card (monoN (mem_powerset.mp ux))
    have few : 2 * U.card ≤ M.card + 1 := by omega
    exact fail.not_ge (small n p pn peak r pr rn band U us bound few invariant)
  · let Y := M \ N X
    have sum : Y.card + (N X).card = M.card := card_sdiff_add_card_eq_card shadow
    have total : L.card ≤ M.card := rank n p pn peak r pr rn band
    have sx := card_le_card sub
    have pos : Y.Nonempty := card_pos.mp (by omega)
    let A := L.filter (fun a => ∃ b ∈ Y, b ⊆ a)
    have outside : A ⊆ L \ X := by
      intro a ha
      obtain ⟨al,b,hb,ba⟩ := mem_filter.mp ha
      exact mem_sdiff.mpr ⟨al,fun ax => (mem_sdiff.mp hb).2
        (mem_filter.mpr ⟨(mem_sdiff.mp hb).1,a,ax,ba⟩)⟩
    have many (a) (ha : a ∈ A) : 2 ≤ (Y.filter (fun b => b ⊆ a)).card := by
      obtain ⟨al,ax⟩ := mem_sdiff.mp (outside ha)
      have inc : N (insert a X) ⊆ N X ∪ Y.filter (fun b => b ⊆ a) := by
        intro b hb
        obtain ⟨bm,c,hc,bc⟩ := mem_filter.mp hb
        by_cases old : b ∈ N X
        · exact mem_union_left _ old
        rcases mem_insert.mp hc with rfl | cx
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨bm,old⟩,bc⟩)
        · exact (old (mem_filter.mpr ⟨bm,c,cx,bc⟩)).elim
      have h := (sat.1 a al ax).trans ((card_le_card inc).trans (card_union_le _ _))
      exact Nat.le_of_add_le_add_left h
    have few : 2 * Y.card ≤ M.card := by omega
    have h : Y.card + L.card ≤ A.card + M.card :=
      dual n p pn peak r pr rn band Y sdiff_subset pos few many
    have cap := card_le_card outside
    rw [card_sdiff_of_subset sub] at cap
    omega

end OMA.R_mo_455518_R1_H1_R1
