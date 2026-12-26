import OMAReductions.R_oeis_a329423_R2

/-!
# Prime roots in A329423 via the spatial distribution of visited positions

-- Credit: @AvPrince26
-- Source: https://oeis.org/A329423
-- Parent: https://github.com/lefttosolve2/open-math-agents/pull/329467

For a prefix set V of positions let B(d) count elements of V outside V+d.
In particular B(1) counts the consecutive runs in V. Both hypotheses
concern the geometry of the prefix sets alone.

An absent prime P forces B(P) to be at most P+1 plus the number of left
moves. A missing composite also gives a small boundary, using the other
direction and excluding the finitely many smaller labels. The bound
propagates to all fixed multiples of the absent label. At suitable
arbitrarily late prefixes with many runs, B has a large increase just
after any prescribed such multiple. We only need arbitrarily long
fixed intervals with small increases to rule this out.
-/

namespace OMA.R_oeis_a329423_R2_H3_R1
open OMA.S_oeis_a329423 OMA.R_oeis_a329423_R2 Finset

/-- Eventually a positive fraction of the visited sites start a run. -/
def H1 : Prop :=
  ∀ x l : ℕ → ℕ, x 0 = 1 → l 0 = 1 →
    (∀ i, x (i+1) = nextPosition (x i) (l i)) →
    (∀ i, greedyChoice x l (i+1)) → (∀ a : ℕ, 0 < a → ∃ i, x i = a) →
    ∃ K N : ℕ, 0 < K ∧ ∀ n : ℕ, N ≤ n →
      let V := (range n).image x
      n < K * (V \ V.image (fun z => z+1)).card

/-- For any tolerance and any length there is an interval of shifts
on which every upward change of the boundary is eventually small. -/
def H2 : Prop :=
  ∀ x l : ℕ → ℕ, x 0 = 1 → l 0 = 1 →
    (∀ i, x (i+1) = nextPosition (x i) (l i)) →
    (∀ i, greedyChoice x l (i+1)) → (∀ a : ℕ, 0 < a → ∃ i, x i = a) →
    ∀ K W : ℕ, 0 < K → 0 < W → ∃ b N : ℕ, ∀ n : ℕ, N ≤ n →
      let V := (range n).image x
      let B := fun d : ℕ => (V \ V.image (fun z => z+d)).card
      ∀ d : ℕ, b ≤ d → d < b+W → K * B (d+1) ≤ K * B d + n

lemma cross (U V W : Finset ℕ) :
    (U \ W).card ≤ (U \ V).card + (V \ W).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro y h
  obtain ⟨hu,hw⟩ := mem_sdiff.mp h
  by_cases hv : y ∈ V
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hv,hw⟩)
  · exact mem_union_left _ (mem_sdiff.mpr ⟨hu,hv⟩)

lemma translate (U V : Finset ℕ) (d : ℕ) :
    (U.image (fun z => z+d) \ V.image (fun z => z+d)).card ≤
    (U \ V).card := by
  apply le_trans _ (card_image_le (s := U \ V) (f := fun z => z+d))
  apply card_le_card
  intro y hy
  obtain ⟨h,n⟩ := mem_sdiff.mp hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  exact mem_image.mpr ⟨z,mem_sdiff.mpr ⟨hz,fun hv => n (mem_image.mpr ⟨z,hv,rfl⟩)⟩,rfl⟩

lemma swap_cost (V : Finset ℕ) (d : ℕ) :
    (V.image (fun z => z+d) \ V).card = (V \ V.image (fun z => z+d)).card := by
  have eq := card_image_of_injective V (show Function.Injective (fun z : ℕ => z+d)
    from fun _ _ e => Nat.add_right_cancel e)
  rw [card_sdiff,card_sdiff,inter_comm,eq]

lemma compose_shift (V : Finset ℕ) (a b : ℕ) :
    V.image (fun z => z+(a+b)) =
      (V.image (fun z => z+a)).image (fun z => z+b) := by
  simp only [image_image,Function.comp_def,add_assoc]

lemma repeated (V : Finset ℕ) (d k : ℕ) :
    (V \ V.image (fun z => z+k*d)).card ≤
      k * (V \ V.image (fun z => z+d)).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,compose_shift,Nat.succ_mul,add_comm (k * (V \ _).card)]
    exact (cross _ (V.image (fun z => z+d)) _).trans
      (Nat.add_le_add_left ((translate V (V.image (fun z => z+k*d)) d).trans ih) _)

lemma adjacent (V : Finset ℕ) (d : ℕ) :
    (V \ V.image (fun z => z+1)).card ≤
      (V \ V.image (fun z => z+(d+1))).card + (V \ V.image (fun z => z+d)).card := by
  rw [compose_shift V d 1]
  apply le_trans (cross _ ((V.image (fun z => z+d)).image (fun z => z+1)) _)
  apply Nat.add_le_add_left
  exact (translate (V.image (fun z => z+d)) V 1).trans_eq (swap_cost V d)

section
variable {x l : ℕ → ℕ} (x0 : x 0 = 1) (l0 : l 0 = 1)
  (step : ∀ i, x (i+1) = nextPosition (x i) (l i))
  (rule : ∀ i, greedyChoice x l (i+1))

include x0 l0 rule in
lemma boundary (p n : ℕ) (hgt : 1 < p) (miss : ∀ i < n, l i ≠ p) :
    let V := (range n).image x
    (V \ V.image (fun z => z+p)).card ≤
      p+1 + ((range n).filter (fun i => (l i).Prime ∨ l i ≤ p)).card := by
  intro V
  let A := (range n).filter fun i => (l i).Prime ∨ l i ≤ p
  by_cases hp : p.Prime
  case neg =>
    rw [← swap_cost V p]
    have sub : V.image (fun z => z+p) \ V ⊆ A.image (fun i => x i+p) := by
      intro y hy
      obtain ⟨hit,notMem⟩ := mem_sdiff.mp hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hit
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      have ht := mem_range.mp hi
      have av : available x l i p := by
        refine ⟨hgt,fun s hs => miss s (by omega),?_,?_⟩
        · rw [nextPosition,if_neg hp]
          omega
        · intro s hs he
          rw [nextPosition,if_neg hp] at he
          exact notMem (mem_image.mpr ⟨s,mem_range.mpr (by omega),he⟩)
      have good : (l i).Prime ∨ l i ≤ p := by
        cases i with
        | zero => exact Or.inr (l0.trans_le hgt.le)
        | succ k =>
          by_cases h : (l (k+1)).Prime
          · exact Or.inl h
          · have m := (rule k).2
            rw [if_neg h] at m
            exact Or.inr (m.2 p av)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,good⟩,rfl⟩
    exact ((card_le_card sub).trans card_image_le).trans (Nat.le_add_left _ _)
  have sub : V \ V.image (fun z => z+p) ⊆ range (p+1) ∪ A.image x := by
    intro y hy
    obtain ⟨mem,notMem⟩ := mem_sdiff.mp hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp mem
    by_cases small : x i ≤ p
    · exact mem_union_left _ (mem_range.mpr (by omega))
    have ht := mem_range.mp hi
    have av : available x l i p := by
      refine ⟨hp.one_lt,fun s hs => miss s (by omega),?_,?_⟩
      · rw [nextPosition,if_pos hp]
        omega
      · intro s hs he
        rw [nextPosition,if_pos hp] at he
        exact notMem (mem_image.mpr
          ⟨x s,mem_image.mpr ⟨s,mem_range.mpr (by omega),rfl⟩,by omega⟩)
    have pr : (l i).Prime := by
      cases i with
      | zero => rw [x0] at small; have := hp.one_lt; omega
      | succ k =>
        by_contra hn
        have h := (rule k).2
        rw [if_neg hn] at h
        exact h.1 p av hp
    exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,Or.inl pr⟩,rfl⟩)
  have hc := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at hc
  exact hc.trans (Nat.add_le_add_left card_image_le _)

include x0 l0 step rule in
lemma multiple (p k K N : ℕ) (hgt : 1 < p) (miss : ∀ i, l i ≠ p) :
    ∃ n : ℕ, N ≤ n ∧
      let V := (range n).image x
      K * (V \ V.image (fun z => z+k*p)).card < n := by
  let L := 2*K*k+1
  obtain ⟨n,big,few⟩ := sparse (4*L) (32*L) (N + 4*L*(p+1))
    (by unfold L; omega)
  have a : 4*L*(p+1) < n := by omega
  have r := rare x0 l0 step rule p L n a few
  refine ⟨n,by omega,?_⟩
  let V := (range n).image x
  let c := ((range n).filter (fun i => (l i).Prime ∨ l i ≤ p)).card
  have b := boundary x0 l0 rule p n hgt (fun i _ => miss i)
  have h : (V \ V.image (fun z => z+k*p)).card ≤ k * (p+1+c) :=
    (repeated V p k).trans (Nat.mul_le_mul_left k b)
  refine lt_of_le_of_lt (Nat.mul_le_mul_left K h) ?_
  change L*c < n at r
  have b1 : L*(p+1) < n := by nlinarith
  have b2 := Nat.add_lt_add b1 r
  unfold L at b2
  nlinarith only [b2, Nat.zero_le p, Nat.zero_le c]

end

/-- The spatial hypotheses in fact recover every label greater than one. -/
theorem recover (h : H1) (g : H2) (x l : ℕ → ℕ) (x0 : x 0 = 1) (l0 : l 0 = 1)
    (step : ∀ i, x (i+1) = nextPosition (x i) (l i))
    (rule : ∀ i, greedyChoice x l (i+1))
    (cover : ∀ a : ℕ, 0 < a → ∃ i, x i = a) (p : ℕ) (hgt : 1 < p) :
    ∃ t, l t = p := by
  by_contra! miss
  obtain ⟨K,N,hK,rich⟩ := h x l x0 l0 step rule cover
  obtain ⟨b,M,flat⟩ := g x l x0 l0 step rule cover (2*K) (p+1) (by omega) (by omega)
  let k := b/p+1
  have hlow : b < k*p := by
    have eqdiv := Nat.mod_add_div b p
    have ltmod := Nat.mod_lt b (by omega : 0 < p)
    unfold k
    rw [add_mul,one_mul,mul_comm (b/p)]
    omega
  have hhigh : k*p ≤ b+p := by
    unfold k
    rw [add_mul,one_mul,mul_comm (b/p)]
    exact Nat.add_le_add_right (Nat.mul_div_le b p) p
  obtain ⟨n,hn,thin⟩ := multiple x0 l0 step rule p k (4*K) (M+N) hgt miss
  let V := (range n).image x
  let B := fun d : ℕ => (V \ V.image (fun z => z+d)).card
  have r : n < K * B 1 := rich n (by omega)
  have f : 2*K*B (k*p+1) ≤ 2*K*B (k*p) + n :=
    flat n (by omega) (k*p) hlow.le (Nat.lt_succ_of_le hhigh)
  have a : B 1 ≤ B (k*p+1) + B (k*p) := adjacent V (k*p)
  change 4*K * B (k*p) < n at thin
  nlinarith only [r,f,thin,Nat.mul_le_mul_left K a]

theorem main : H1 → H2 → OMA.R_oeis_a329423_R2.H3 := by
  intro h g x l x0 l0 step rule cover i p hp _
  exact recover h g x l x0 l0 step rule cover p hp.one_lt

end OMA.R_oeis_a329423_R2_H3_R1
