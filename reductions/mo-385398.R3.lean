import OMAStatements.S_mo_385398

/-!
# A cut formula for the alternating path Vandermonde

Fan Ge, MathOverflow 385398, second question.
https://mathoverflow.net/questions/385398

The row transfer uses two sets of unused powers. The difference of their
sums is the forced exponent passed to the previous row. A normalization by
column factorials makes the transfer adjoint to its reflection, which
exchanges the two sets and takes their complements. This proves a conserved
integer pairing at every layer. The middle layer requires only half-sized
states. For even dimensions the test compares sums of squares. For odd
dimensions a single transition joins two copies of the same table.

Reduction: @FelixDou.
Credit: Max Alekseyev for the alternating coefficient observation, and
masmt555 for the earlier transfer calculation (LTS note 585451). Source
and credit for adapted Lean arguments are given below.
-/

namespace OMA.R_mo_385398_R3

open Finset Equiv

/-- Expansion by the first chosen label, retaining the relative order of the others. -/
theorem peel_index {m : ℕ} (X : Fin (m + 1) → ℕ) (f : (Fin (m + 1) → ℕ) → ℤ) :
    (∑ p : Perm (Fin (m + 1)), (Perm.sign p : ℤ) * f (X ∘ p)) =
    ∑ i : Fin (m + 1), (-1 : ℤ)^i.val *
      ∑ p : Perm (Fin m), (Perm.sign p : ℤ) *
        f (Fin.cons (α := fun _ => ℕ) (X i) (X ∘ i.succAbove ∘ p)) := by
  rw [univ_perm_fin_succ, ← univ_product_univ, sum_map, sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine Fin.cases ?_ (fun j => ?_) i
  · refine sum_congr rfl fun p _ => ?_
    have he : X ∘ Perm.decomposeFin.symm (0, p) =
        Fin.cons (α := fun _ => ℕ) (X 0) (X ∘ (0 : Fin (m+1)).succAbove ∘ p) := by
      funext a
      exact Fin.cases (by simp) (fun b => by simp) a
    simp only [Equiv.toEmbedding_apply, he, Perm.decomposeFin.symm_sign]
    simp
  · let e : Perm (Fin m) ≃ Perm (Fin m) := Equiv.mulLeft j.cycleRange
    refine Fintype.sum_equiv e _ _ fun p => ?_
    have he : X ∘ Perm.decomposeFin.symm (j.succ, p) =
        Fin.cons (α := fun _ => ℕ) (X j.succ) (X ∘ j.succ.succAbove ∘ (e p)) := by
      funext a
      refine Fin.cases (by simp) (fun b => ?_) a
      simp only [Function.comp_apply, Fin.cons_succ, Perm.decomposeFin_symm_apply_succ]
      change X _ = X (j.succ.succAbove (j.cycleRange (p b)))
      rw [Fin.succAbove_cycleRange]
    simp only [Equiv.toEmbedding_apply, he, e, Equiv.coe_mulLeft, map_mul, Fin.sign_cycleRange,
      Perm.decomposeFin.symm_sign, if_neg (Fin.succ_ne_zero j), Fin.val_succ]
    simp [pow_succ, mul_assoc, mul_comm, mul_left_comm]
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]


theorem index_rank {m : ℕ} {A : Finset ℕ} (ha : A.card = m) (i : Fin m) :
    (A.filter (· < A.orderEmbOfFin ha i)).card = i.val := by
  have e : A.filter (· < A.orderEmbOfFin ha i) = (Iio i).image (A.orderEmbOfFin ha) := by
    conv_lhs => arg 2; rw [← A.image_orderEmbOfFin_univ ha]
    rw [filter_image]
    congr 1
    ext x
    simp
  rw [e, card_image_of_injective _ (A.orderEmbOfFin ha).injective, Fin.card_Iio]

theorem erased_order {m : ℕ} {A : Finset ℕ} (ha : A.card = m+1) (i : Fin (m+1))
    (hc : (A.erase (A.orderEmbOfFin ha i)).card = m) :
    (A.orderEmbOfFin ha) ∘ i.succAbove = ((A.erase (A.orderEmbOfFin ha i)).orderEmbOfFin hc : Fin m → ℕ) := by
  apply orderEmbOfFin_unique hc
  · intro j
    exact mem_erase.mpr ⟨fun h => Fin.succAbove_ne i j ((A.orderEmbOfFin ha).injective h),
      A.orderEmbOfFin_mem ha _⟩
  · exact (A.orderEmbOfFin ha).strictMono.comp (Fin.strictMono_succAbove i)

theorem sum_order {m : ℕ} {A : Finset ℕ} (ha : A.card = m) (p : Perm (Fin m)) :
    (∑ i, A.orderEmbOfFin ha (p i)) = ∑ a ∈ A, a := by
  rw [Equiv.sum_comp p (A.orderEmbOfFin ha)]
  exact (sum_image (f := id) (s := univ) (g := (A.orderEmbOfFin ha : Fin m → ℕ))
    (A.orderEmbOfFin ha).injective.injOn).symm.trans
      (by rw [A.image_orderEmbOfFin_univ ha]; rfl)

theorem suffix_shift {m : ℕ} (x : ℕ) (X : Fin m → ℕ) (i : Fin m) :
    (∑ j ∈ Ici i.succ, Fin.cons (α := fun _ => ℕ) x X j) = ∑ j ∈ Ici i, X j := by
  rw [← Fin.finsetImage_succ_Ici, sum_image (Fin.succ_injective _).injOn]
  simp

open Finset Equiv

theorem peel_order {m : ℕ} {A : Finset ℕ} (ha : A.card = m+1)
    (f : (Fin (m+1) → ℕ) → ℤ) :
    (∑ p : Perm (Fin (m+1)), (Perm.sign p : ℤ) * f ((A.orderEmbOfFin ha) ∘ p)) =
    ∑ a ∈ A, if h : (A.erase a).card = m then
      (-1 : ℤ)^(A.filter (· < a)).card * ∑ p : Perm (Fin m), (Perm.sign p : ℤ) *
        f (Fin.cons (α := fun _ => ℕ) a (((A.erase a).orderEmbOfFin h) ∘ p)) else 0 := by
  rw [peel_index]
  refine sum_bij (fun i _ => A.orderEmbOfFin ha i)
    (fun i _ => A.orderEmbOfFin_mem ha i)
    (fun _ _ _ _ h => (A.orderEmbOfFin ha).injective h) ?_ ?_
  · intro b hb
    exact ⟨(A.orderIsoOfFin ha).symm ⟨b,hb⟩, mem_univ _, by
      simpa only [coe_orderIsoOfFin_apply] using congrArg Subtype.val
        ((A.orderIsoOfFin ha).apply_symm_apply ⟨b,hb⟩)⟩
  · intro i _
    have hc : (A.erase (A.orderEmbOfFin ha i)).card = m := by
      rw [card_erase_of_mem (A.orderEmbOfFin_mem ha i), ha, Nat.add_sub_cancel]
    rw [dif_pos hc, index_rank]
    apply congrArg (_ * ·)
    refine sum_congr rfl fun p _ => ?_
    rw [← erased_order ha i hc, Function.comp_assoc]

/-- Any weight depending on the two suffix totals and the current two labels admits
an exact recurrence on pairs of sets. -/
theorem contraction (W : ℕ → ℕ → ℕ → ℕ → ℤ)
    (F : ℕ → Finset ℕ → Finset ℕ → ℤ)
    (hz : F 0 ∅ ∅ = 1)
    (hs : ∀ (m : ℕ) (A B : Finset ℕ), A.card=m+1 → B.card=m+1 →
      F (m+1) A B = ∑ a ∈ A, ∑ b ∈ B,
        (-1 : ℤ)^((A.filter (· < a)).card + (B.filter (· < b)).card) *
        W (∑ x ∈ A, x) (∑ y ∈ B, y) a b * F m (A.erase a) (B.erase b))
    (m : ℕ) (A B : Finset ℕ) (ha : A.card=m) (hb : B.card=m) :
    F m A B =
      ∑ p : Perm (Fin m), (Perm.sign p : ℤ) * ∑ q : Perm (Fin m), (Perm.sign q : ℤ) *
        ∏ i : Fin m, W (∑ j ∈ Ici i, A.orderEmbOfFin ha (p j))
          (∑ j ∈ Ici i, B.orderEmbOfFin hb (q j)) (A.orderEmbOfFin ha (p i)) (B.orderEmbOfFin hb (q i)) := by
  induction m generalizing A B with
  | zero =>
    obtain rfl := card_eq_zero.mp ha
    obtain rfl := card_eq_zero.mp hb
    simp [hz]
  | succ m ih =>
    let R (x y : Fin (m+1) → ℕ) :=
      ∏ i, W (∑ j ∈ Ici i, x j) (∑ j ∈ Ici i, y j) (x i) (y i)
    let J (x : Fin (m+1) → ℕ) :=
      ∑ q : Perm (Fin (m+1)), (Perm.sign q : ℤ) * R x ((B.orderEmbOfFin hb) ∘ q)
    change F (m+1) A B = ∑ p : Perm (Fin (m+1)), (Perm.sign p : ℤ) * J ((A.orderEmbOfFin ha) ∘ p)
    rw [hs m A B ha hb, peel_order ha J]
    refine sum_congr rfl fun a ha' => ?_
    have hca : (A.erase a).card = m := by rw [card_erase_of_mem ha',ha,Nat.add_sub_cancel]
    rw [dif_pos hca]
    unfold J
    simp_rw [peel_order hb]
    simp_rw [Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun b hb' => ?_
    have hcb : (B.erase b).card = m := by rw [card_erase_of_mem hb',hb,Nat.add_sub_cancel]
    rw [ih (A.erase a) (B.erase b) hca hcb]
    simp_rw [dif_pos hcb, Finset.mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    have headA : (∑ j ∈ Ici (0 : Fin (m+1)), Fin.cons (α := fun _ => ℕ) a
        (((A.erase a).orderEmbOfFin hca) ∘ p) j) = ∑ z ∈ A, z := by
      have hh : Ici (0 : Fin (m+1)) = univ := by ext j; simp
      rw [hh, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply, sum_order hca p]
      exact add_sum_erase _ (fun x : ℕ => x) ha'
    have headB : (∑ j ∈ Ici (0 : Fin (m+1)), Fin.cons (α := fun _ => ℕ) b
        (((B.erase b).orderEmbOfFin hcb) ∘ q) j) = ∑ z ∈ B, z := by
      have hh : Ici (0 : Fin (m+1)) = univ := by ext j; simp
      rw [hh, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply, sum_order hcb q]
      exact add_sum_erase _ (fun x : ℕ => x) hb'
    unfold R
    rw [Fin.prod_univ_succ (n := m), headA, headB]
    simp only [Fin.cons_zero, Fin.cons_succ, suffix_shift, Function.comp_apply, pow_add]
    ring

open Finset

/-- The two factorials normalizing a cut give exactly the same local weight
when we exchange input and output and read the row in the other direction. -/
theorem balance_choose {a b h t : ℕ} (ha : h ≤ a) (hb : t ≤ b) (hs : a - h = b - t) :
    (h.factorial : ℤ) * b.factorial * a.choose h =
      (t.factorial : ℤ) * a.factorial * b.choose t := by
  have hpos : ((a - h).factorial : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero _)
  apply mul_right_cancel₀ hpos
  have e : (a.choose h : ℤ) * h.factorial * (a-h).factorial = a.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha
  have d : (b.choose t : ℤ) * t.factorial * (a-h).factorial = b.factorial := by
    rw [hs]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hb
  calc
    _ = b.factorial * ((a.choose h : ℤ) * h.factorial * (a-h).factorial) := by ring
    _ = a.factorial * ((b.choose t : ℤ) * t.factorial * (a-h).factorial) := by rw [e,d]; ring
    _ = _ := by ring

theorem balance_sign {x y z : ℕ} (h : x + y = z + z) :
    (-1 : ℤ)^x = (-1 : ℤ)^y := by
  have hh : (-1 : ℤ)^x * (-1 : ℤ)^y = 1 := by
    rw [← pow_add, h, pow_add, ← mul_pow]; simp
  calc
    _ = (-1 : ℤ)^x * ((-1 : ℤ)^y * (-1 : ℤ)^y) := by rw [← mul_pow]; simp
    _ = _ := by rw [← mul_assoc, hh, one_mul]

theorem balance_rank {n a : ℕ} (ha : a ∈ range n) (A : Finset ℕ) :
    ((insert a A).filter (· < a)).card + (((range n) \ A).filter (· < a)).card = a := by
  have e : (((range n) \ A).filter (· < a)) = (range a) \ A.filter (· < a) := by
    ext x
    simp only [mem_filter,mem_sdiff,mem_range]
    have h := mem_range.mp ha
    by_cases hx : x ∈ A <;> simp [hx]
    omega
  have hsub : A.filter (· < a) ⊆ range a := fun _ hx => mem_range.mpr (mem_filter.mp hx).2
  rw [e, filter_insert, if_neg (lt_irrefl _), card_sdiff_of_subset hsub,
      Nat.add_sub_of_le (card_le_card hsub), card_range]

theorem local_balance (W : ℕ → ℕ → ℕ → ℕ → ℤ)
    (hw : ∀ u v a b, W u v a b =
      if v ≤ u ∧ u-v ≤ a ∧ a ≤ b+(u-v) then (-1 : ℤ)^(u-v) * a.choose (u-v) else 0)
    (u v U V a b r s : ℕ) (huv : U + v = V + u) (hrs : r + s = a + b) :
    (((a+u)-(b+v)).factorial : ℤ) *
      ((-1 : ℤ)^r * W (a+u) (b+v) a b * b.factorial) =
    ((u-v).factorial : ℤ) *
      ((-1 : ℤ)^s * W U V b a * a.factorial) := by
  rw [hw,hw]
  have e : U-V = u-v := by omega
  rw [e]
  split_ifs with h h' h'
  · have ep : (-1 : ℤ)^(r+(a+u-(b+v))) = (-1 : ℤ)^(s+(u-v)) :=
      balance_sign (z := a+(u-v)) (by omega)
    have ec := balance_choose (a := a) (b := b) (h := a+u-(b+v)) (t := u-v)
      (by omega) (by omega) (by omega)
    rw [pow_add, pow_add] at ep
    calc
      _ = ((-1 : ℤ)^r * (-1 : ℤ)^(a+u-(b+v))) *
          (((a+u-(b+v)).factorial : ℤ) * b.factorial * a.choose (a+u-(b+v))) := by ring
      _ = _ := by rw [ep, ec]; ring
  · omega
  · omega
  · simp

/-- One edge of the subset recurrence, reflected across the middle. -/
theorem reflect_edge (W : ℕ → ℕ → ℕ → ℕ → ℤ)
    (hw : ∀ u v a b, W u v a b =
      if v ≤ u ∧ u-v ≤ a ∧ a ≤ b+(u-v) then (-1 : ℤ)^(u-v) * a.choose (u-v) else 0)
    (T : Finset ℕ → Finset ℕ → ℕ → ℕ → ℤ)
    (ht : ∀ A B a b, T A B a b =
      (-1 : ℤ)^((A.filter (· < a)).card + (B.filter (· < b)).card) *
      W (∑ x ∈ A, x) (∑ y ∈ B, y) a b * b.factorial)
    (H : Finset ℕ → Finset ℕ → ℤ)
    (hh : ∀ A B, H A B = (((∑ x ∈ A, x)-(∑ y ∈ B, y)).factorial : ℤ))
    {n a b : ℕ} {A B : Finset ℕ}
    (hA : A ⊆ range n) (hB : B ⊆ range n) (ha : a ∈ range n \ A) (hb : b ∈ range n \ B) :
    H (insert a A) (insert b B) * T (insert a A) (insert b B) a b =
    H A B * T (range n \ B) (range n \ A) b a := by
  rw [hh,hh,ht,ht, sum_insert (mem_sdiff.mp ha).2, sum_insert (mem_sdiff.mp hb).2]
  apply local_balance W hw
  · rw [sum_sdiff hB, sum_sdiff hA]
  · have ea := balance_rank (mem_sdiff.mp ha).1 A
    have eb := balance_rank (mem_sdiff.mp hb).1 B
    omega

open Finset

theorem marked_sum (k : ℕ) (U : Finset ℕ) (f : Finset ℕ → ℕ → ℤ) :
    (∑ X ∈ U.powersetCard (k+1), ∑ x ∈ X, f X x) =
    ∑ A ∈ U.powersetCard k, ∑ x ∈ U \ A, f (insert x A) x := by
  rw [sum_sigma' (σ := fun _ => ℕ), sum_sigma' (σ := fun _ => ℕ)]
  refine sum_bij' (fun p _ => ⟨p.1.erase p.2,p.2⟩) (fun p _ => ⟨insert p.2 p.1,p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨X,x⟩ h
    simp only [mem_sigma, mem_powersetCard] at h ⊢
    exact ⟨⟨(erase_subset _ _).trans h.1.1, by rw [card_erase_of_mem h.2,h.1.2,Nat.add_sub_cancel]⟩,
      mem_sdiff.mpr ⟨h.1.1 h.2, notMem_erase _ _⟩⟩
  · rintro ⟨A,x⟩ h
    simp only [mem_sigma, mem_powersetCard, mem_sdiff] at h ⊢
    exact ⟨⟨insert_subset h.2.1 h.1.1, by rw [card_insert_of_notMem h.2.2,h.1.2]⟩, mem_insert_self _ _⟩
  · rintro ⟨X,x⟩ h
    simp only [mem_sigma] at h
    simp only [insert_erase h.2]
  · rintro ⟨A,x⟩ h
    simp only [mem_sigma,mem_sdiff] at h
    simp only [erase_insert h.2.2]
  · rintro ⟨X,x⟩ h
    simp only [mem_sigma] at h
    simp only [insert_erase h.2]

theorem marked_pair_sum (k : ℕ) (U : Finset ℕ)
    (f : Finset ℕ → Finset ℕ → ℕ → ℕ → ℤ) :
    (∑ X ∈ U.powersetCard (k+1), ∑ Y ∈ U.powersetCard (k+1),
      ∑ x ∈ X, ∑ y ∈ Y, f X Y x y) =
    ∑ A ∈ U.powersetCard k, ∑ B ∈ U.powersetCard k, ∑ x ∈ U \ A, ∑ y ∈ U \ B,
      f (insert x A) (insert y B) x y := by
  have hh (X : Finset ℕ) :
      (∑ Y ∈ U.powersetCard (k+1), ∑ x ∈ X, ∑ y ∈ Y, f X Y x y) =
      ∑ x ∈ X, ∑ B ∈ U.powersetCard k, ∑ y ∈ U \ B, f X (insert y B) x y := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => marked_sum k U (fun Y y => f X Y x y)
  simp_rw [hh]
  rw [marked_sum k U (fun X x => ∑ B ∈ U.powersetCard k, ∑ y ∈ U \ B, f X (insert y B) x y)]
  exact sum_congr rfl fun A _ => sum_comm

/-- The bilinear pairing is invariant when the cut moves one row. -/
theorem cut_move
    (n : ℕ) (T : Finset ℕ → Finset ℕ → ℕ → ℕ → ℤ)
    (H : Finset ℕ → Finset ℕ → ℤ)
    (ht : ∀ {a b : ℕ} {A B : Finset ℕ}, A ⊆ range n → B ⊆ range n →
      a ∈ range n \ A → b ∈ range n \ B →
      H (insert a A) (insert b B) * T (insert a A) (insert b B) a b =
        H A B * T (range n \ B) (range n \ A) b a)
    (G : ℕ → Finset ℕ → Finset ℕ → ℤ)
    (hg : ∀ (m : ℕ) (A B : Finset ℕ), A.card = m+1 → B.card = m+1 →
      G (m+1) A B = ∑ a ∈ A, ∑ b ∈ B, T A B a b * G m (A.erase a) (B.erase b))
    (k l : ℕ) (hn : k+l+1=n) :
    (∑ X ∈ (range n).powersetCard (k+1), ∑ Y ∈ (range n).powersetCard (k+1),
      H X Y * G (k+1) X Y * G l (range n \ Y) (range n \ X)) =
    ∑ A ∈ (range n).powersetCard k, ∑ B ∈ (range n).powersetCard k,
      H A B * G k A B * G (l+1) (range n \ B) (range n \ A) := by
  let f (X Y : Finset ℕ) (a b : ℕ) := H X Y * (T X Y a b * G k (X.erase a) (Y.erase b)) *
      G l (range n \ Y) (range n \ X)
  trans ∑ X ∈ (range n).powersetCard (k+1), ∑ Y ∈ (range n).powersetCard (k+1),
      ∑ a ∈ X, ∑ b ∈ Y, f X Y a b
  · refine sum_congr rfl fun X hx => sum_congr rfl fun Y hy => ?_
    rw [hg k X Y (mem_powersetCard.mp hx).2 (mem_powersetCard.mp hy).2]
    simp only [mul_sum,sum_mul,f]
  rw [marked_pair_sum k (range n) f]
  refine sum_congr rfl fun A ha => sum_congr rfl fun B hb => ?_
  obtain ⟨ha,ca⟩ := mem_powersetCard.mp ha
  obtain ⟨hb,cb⟩ := mem_powersetCard.mp hb
  have ca' : (range n \ A).card = l+1 := by rw [card_sdiff_of_subset ha, card_range,ca]; omega
  have cb' : (range n \ B).card = l+1 := by rw [card_sdiff_of_subset hb, card_range,cb]; omega
  rw [hg l _ _ cb' ca', sum_comm (s := range n \ B)]
  simp_rw [mul_sum]
  refine sum_congr rfl fun a h1 => sum_congr rfl fun b h2 => ?_
  dsimp only [f]
  rw [erase_insert (mem_sdiff.mp h1).2, erase_insert (mem_sdiff.mp h2).2, sdiff_insert,sdiff_insert]
  rw [← mul_assoc, ht ha hb h1 h2]
  ring

/-- Evaluate the same total at *any* intermediate layer. -/
theorem all_cuts
    (n : ℕ) (T : Finset ℕ → Finset ℕ → ℕ → ℕ → ℤ)
    (H : Finset ℕ → Finset ℕ → ℤ)
    (h0 : H ∅ ∅ = 1)
    (ht : ∀ {a b : ℕ} {A B : Finset ℕ}, A ⊆ range n → B ⊆ range n →
      a ∈ range n \ A → b ∈ range n \ B →
      H (insert a A) (insert b B) * T (insert a A) (insert b B) a b =
        H A B * T (range n \ B) (range n \ A) b a)
    (G : ℕ → Finset ℕ → Finset ℕ → ℤ)
    (gz : G 0 ∅ ∅ = 1)
    (hg : ∀ (m : ℕ) (A B : Finset ℕ), A.card = m+1 → B.card = m+1 →
      G (m+1) A B = ∑ a ∈ A, ∑ b ∈ B, T A B a b * G m (A.erase a) (B.erase b))
    (k l : ℕ) (hn : k+l=n) :
    (∑ A ∈ (range n).powersetCard k, ∑ B ∈ (range n).powersetCard k,
      H A B * G k A B * G l (range n \ B) (range n \ A)) =
    G n (range n) (range n) := by
  induction k generalizing l with
  | zero =>
    have hl : l = n := by omega
    simp [hl, powersetCard_zero, h0,gz]
  | succ k ih =>
    rw [cut_move n T H ht G hg k l (by omega)]
    exact ih (l+1) (by omega)

open Finset MvPolynomial OMA.S_mo_385398

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c8caf3779758ced7ebdc9425862924f9ca72f86/reductions/mo-385398.R1.lean
-- Credit: KoaOkano for the exponent sorting argument.
private theorem exponents_are_perm {n : ℕ} (s : Fin n → ℕ)
    (hinj : Function.Injective s)
    (hsum : (∑ i : Fin n, s i) ≤ ∑ i : Fin n, (i : ℕ)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, s i = (σ i : ℕ) := by
  classical
  let values : Finset ℕ := Finset.univ.image s
  have hcard : values.card = n := by
    simp [values, Finset.card_image_of_injective _ hinj]
  let sorted := values.orderEmbOfFin hcard
  have lower : ∀ k (hk : k < n), k ≤ sorted ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hkn : k < n := by omega
      have hs : sorted ⟨k, hkn⟩ < sorted ⟨k+1, hk⟩ :=
        sorted.strictMono (by exact Nat.lt_succ_self k)
      have hi := ih hkn
      omega
  have hsorted_sum : (∑ i : Fin n, sorted i) = ∑ i : Fin n, s i := by
    have h₁ : (∑ i : Fin n, sorted i) = ∑ v ∈ values, v := by
      have hi := Finset.sum_image (f := id) (s := (Finset.univ : Finset (Fin n)))
        (g := (sorted : Fin n → ℕ)) sorted.injective.injOn
      rw [Finset.image_orderEmbOfFin_univ] at hi
      exact hi.symm
    exact h₁.trans (Finset.sum_image hinj.injOn)
  have hsorted (i : Fin n) : sorted i = (i : ℕ) := by
    by_contra hne
    have hlt : (∑ j : Fin n, (j : ℕ)) < ∑ j : Fin n, sorted j :=
      Finset.sum_lt_sum (fun j _ => lower j j.isLt)
        ⟨i, Finset.mem_univ _, by
          have hi := lower i i.isLt
          change (i : ℕ) ≤ sorted i at hi
          omega⟩
    rw [hsorted_sum] at hlt
    omega
  have hbound (i : Fin n) : s i < n := by
    have hm : s i ∈ values := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    let j := (values.orderIsoOfFin hcard).symm ⟨s i, hm⟩
    have hj : sorted j = s i := by
      change ((values.orderIsoOfFin hcard) j : ℕ) = s i
      exact congrArg Subtype.val ((values.orderIsoOfFin hcard).apply_symm_apply ⟨s i, hm⟩)
    rw [← hj, hsorted]
    exact j.isLt
  let f : Fin n → Fin n := fun i => ⟨s i, hbound i⟩
  have hf : Function.Injective f := fun i j h => hinj (congrArg Fin.val h)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun _ => rfl⟩


-- Source: https://github.com/ihor-sokoliuk/open-math-agents/blob/c18b5d6cfb93abd859c0802f9171d0edb73bd2e2/reductions/mo-385398.R1.H2.R1.lean
-- Credit: ihor-sokoliuk for the binomial expansion and suffix balance proof.
-- Here both parity classes are covered and the permutation weights are completely local.
set_option maxHeartbeats 2000000 in
theorem expanded (n : ℕ) (W : ℕ → ℕ → ℕ → ℕ → ℤ)
    (hw : ∀ u v a b, W u v a b =
      if v ≤ u ∧ u-v ≤ a ∧ a ≤ b+(u-v) then (-1 : ℤ)^(u-v) * a.choose (u-v) else 0) :
    D (n+1) =
      ((∑ p : Equiv.Perm (Fin (n+1)), (p.sign : ℤ) *
        ∑ q : Equiv.Perm (Fin (n+1)), (q.sign : ℤ) *
          ∏ i : Fin (n+1), W (∑ j ∈ Ici i, (p j : ℕ)) (∑ j ∈ Ici i, (q j : ℕ))
            (p i) (q i) : ℤ) : MvPolynomial (Fin (n+1)) ℚ) *
        (Matrix.vandermonde (fun i : Fin (n+1) => (X i : MvPolynomial (Fin (n+1)) ℚ))).det := by
  classical
  let prev {R : Type} [Zero R] (x : Fin (n+1) → R) : Fin (n+1) → R :=
    Fin.cons (α := fun _ => R) 0 (fun i : Fin n => x i.castSucc)

  let nextH (h : Fin (n+1) → ℕ) : Fin (n+1) → ℕ :=
    Fin.snoc (α := fun _ => ℕ) (fun i : Fin n => h i.succ) 0

  let exps (p : Equiv.Perm (Fin (n+1))) (h : Fin (n+1) → ℕ) (i : Fin (n+1)) : ℕ :=
    ((p i : ℕ) - h i) + nextH h i

  let choices (p : Equiv.Perm (Fin (n+1))) : Finset (Fin (n+1) → ℕ) :=
    Fintype.piFinset fun i => range ((p i : ℕ) + 1)

  let wt (p : Equiv.Perm (Fin (n+1))) (h : Fin (n+1) → ℕ) : ℤ :=
    (0 : ℤ) ^ h 0 * ∏ i, (-1 : ℤ) ^ h i * ((p i : ℕ).choose (h i) : ℤ)

  let score {d : ℕ} (s : Fin d → ℕ) : ℤ :=
    ∑ q : Equiv.Perm (Fin d), if ∀ i, s i = (q i : ℕ) then (q.sign : ℤ) else 0

  let coeffSum : ℤ :=
    ∑ p : Equiv.Perm (Fin (n+1)), (p.sign : ℤ) * ∑ h ∈ choices p, wt p h * score (exps p h)

  have prev_prod {R : Type} [CommRing R] (x : Fin (n+1) → R) (h : Fin (n+1) → ℕ) :
      (∏ i, prev x i ^ h i) = (0 : R) ^ h 0 * ∏ i, x i ^ nextH h i := by
    rw [Fin.prod_univ_succ (fun i => prev x i ^ h i),
        Fin.prod_univ_castSucc (fun i => x i ^ nextH h i)]
    simp [prev, nextH]

  have expand {R : Type} [CommRing R] (x : Fin (n+1) → R) (p : Equiv.Perm (Fin (n+1))) :
      (∏ i, (x i - prev x i) ^ (p i : ℕ)) =
      ∑ h ∈ choices p, (wt p h : R) * ∏ i, x i ^ exps p h i := by
    have term (i : Fin (n+1)) : (x i - prev x i) ^ (p i : ℕ) =
        ∑ j ∈ range ((p i : ℕ) + 1), ((-1 : R) ^ j * ((p i : ℕ).choose j : R)) *
          (prev x i ^ j * x i ^ ((p i : ℕ) - j)) := by
      rw [sub_eq_add_neg, add_comm, add_pow]
      apply sum_congr rfl
      intro j _
      rw [neg_pow]
      ring
    simp_rw [term]
    unfold choices
    rw [prod_univ_sum]
    apply sum_congr rfl
    intro h _
    simp only [prod_mul_distrib, prev_prod, wt, exps, pow_add]
    push_cast
    ring

  have exps_sum (p : Equiv.Perm (Fin (n+1))) (h : Fin (n+1) → ℕ) (hh : h ∈ choices p) :
      (∑ i, exps p h i) ≤ ∑ i : Fin (n+1), (i : ℕ) := by
    have hle : ∀ i, h i ≤ (p i : ℕ) := by
      simpa only [choices, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff] using hh
    have hn : (∑ i, nextH h i) ≤ ∑ i, h i := by
      rw [Fin.sum_univ_castSucc (nextH h), Fin.sum_univ_succ h]
      simp [nextH]
    simp only [exps, sum_add_distrib]
    refine (Nat.add_le_add_left hn _).trans ?_
    rw [← sum_add_distrib]
    simp_rw [Nat.sub_add_cancel (hle _)]
    exact (Equiv.sum_comp p (fun i : Fin (n+1) => (i : ℕ))).le

  have alt_powers {d : ℕ} (s : Fin d → ℕ)
      (hs : (∑ i, s i) ≤ ∑ i : Fin d, (i : ℕ)) :
      (∑ σ : Equiv.Perm (Fin d), (σ.sign : ℤ) * ∏ i, (X (σ i) : MvPolynomial (Fin d) ℚ) ^ s i) =
        (score s : MvPolynomial (Fin d) ℚ) * (Matrix.vandermonde (fun i : Fin d => (X i : MvPolynomial (Fin d) ℚ))).det := by
    have hdet : (∑ σ : Equiv.Perm (Fin d), (σ.sign : ℤ) * ∏ i, (X (σ i) : MvPolynomial (Fin d) ℚ) ^ s i) =
        (Matrix.of fun i j : Fin d => (X i : MvPolynomial (Fin d) ℚ) ^ s j).det := by
      simp [Matrix.det_apply']
    rw [hdet]
    by_cases hinj : Function.Injective s
    · obtain ⟨q, hq⟩ := exponents_are_perm s hinj hs
      have hscore : score s = (q.sign : ℤ) := by
        unfold score
        rw [sum_eq_single q]
        · simp [hq]
        · intro r _ hne
          apply if_neg
          intro hr
          apply hne
          exact Equiv.ext fun i => Fin.ext ((hr i).symm.trans (hq i))
        · simp
      have hm : (Matrix.of fun i j : Fin d => (X i : MvPolynomial (Fin d) ℚ) ^ s j) =
          (Matrix.vandermonde (fun i : Fin d => (X i : MvPolynomial (Fin d) ℚ))).submatrix id q := by
        ext i j
        simp [Matrix.vandermonde_apply, hq]
      rw [hscore, hm, Matrix.det_permute']
    · obtain ⟨i, j, hij, hne⟩ : ∃ i j : Fin d, s i = s j ∧ i ≠ j := by
        by_contra! hc
        exact hinj (fun _ _ h => hc _ _ h)
      have hscore : score s = 0 := by
        apply sum_eq_zero
        intro q _
        apply if_neg
        intro hq
        exact hne (q.injective (Fin.ext ((hq i).symm.trans (hij.trans (hq j)))))
      rw [hscore, Int.cast_zero, zero_mul]
      exact Matrix.det_zero_of_column_eq hne (by intro l; simp [hij])

  let xx (σ : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)) : MvPolynomial (Fin (n+1)) ℚ := X (σ i)

  have diffs_prev (σ : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)) :
      diffs (n+1) σ i = xx σ i - prev (xx σ) i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [OMA.S_mo_385398.diffs, xx, prev]
    · simp [OMA.S_mo_385398.diffs, xx, prev]
      rfl

  have det_coeff (σ : Equiv.Perm (Fin (n+1))) :
      (Matrix.vandermonde (diffs (n+1) σ)).det =
      ∑ p : Equiv.Perm (Fin (n+1)), (p.sign : ℤ) *
        ∑ h ∈ choices p, (wt p h : MvPolynomial (Fin (n+1)) ℚ) * ∏ i, xx σ i ^ exps p h i := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    apply sum_congr rfl
    intro p _
    simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, diffs_prev, expand]

  have D_coeff : D (n+1) =
      (coeffSum : MvPolynomial (Fin (n+1)) ℚ) * (Matrix.vandermonde (fun i : Fin (n+1) => (X i : MvPolynomial (Fin (n+1)) ℚ))).det := by
    unfold D coeffSum
    simp_rw [det_coeff, Finset.mul_sum]
    push_cast
    rw [sum_comm, sum_mul]
    apply sum_congr rfl
    intro p _
    rw [sum_comm, sum_mul]
    apply sum_congr rfl
    intro h hh
    rw [mul_assoc, mul_assoc, ← alt_powers _ (exps_sum p h hh), Finset.mul_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro σ _
    unfold xx
    ring


  have forced (p q : Equiv.Perm (Fin (n+1))) (h : Fin (n+1) → ℕ)
      (hh : h ∈ choices p) (hq : ∀ i, exps p h i = (q i : ℕ)) :
      ∀ i, h i + (∑ j ∈ Ici i, (q j : ℕ)) = ∑ j ∈ Ici i, (p j : ℕ) := by
    have hle : ∀ i, h i ≤ (p i : ℕ) := by
      simpa only [choices, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff] using hh
    intro i
    induction i using Fin.reverseInduction with
    | last =>
      have hl : Ici (Fin.last n) = {Fin.last n} := by
        ext j
        rw [mem_Ici, mem_singleton, Fin.le_def, Fin.ext_iff, Fin.val_last]
        omega
      rw [hl, sum_singleton, sum_singleton, ← hq]
      simp only [exps, nextH, Fin.snoc_last, add_zero]
      exact Nat.add_sub_of_le (hle _)
    | cast i ih =>
      have hs : Ici i.castSucc = insert i.castSucc (Ici i.succ) := by
        ext j
        rw [mem_Ici, mem_insert, mem_Ici, Fin.le_def, Fin.ext_iff, Fin.le_def, Fin.val_castSucc, Fin.val_succ]
        omega
      have hn : i.castSucc ∉ Ici i.succ := by rw [mem_Ici, Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega
      rw [hs, sum_insert hn, sum_insert hn, ← hq i.castSucc]
      simp only [exps, nextH, Fin.snoc_castSucc]
      rw [← add_assoc, ← add_assoc, Nat.add_sub_of_le (hle i.castSucc), add_assoc, ih]
  suffices coeffSum = ∑ p : Equiv.Perm (Fin (n+1)), (p.sign : ℤ) *
      ∑ q : Equiv.Perm (Fin (n+1)), (q.sign : ℤ) *
        ∏ i : Fin (n+1), W (∑ j ∈ Ici i, (p j : ℕ)) (∑ j ∈ Ici i, (q j : ℕ)) (p i) (q i) by
    rw [D_coeff, this]
  unfold coeffSum score
  simp_rw [Finset.mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  let u (i : Fin (n+1)) := ∑ j ∈ Ici i, (p j : ℕ)
  let v (i : Fin (n+1)) := ∑ j ∈ Ici i, (q j : ℕ)
  let t (i : Fin (n+1)) := u i - v i
  let good (i : Fin (n+1)) := v i ≤ u i ∧ t i ≤ (p i : ℕ) ∧ (p i : ℕ) ≤ (q i : ℕ) + t i
  have wt0 : t 0 = 0 := by
    have hi : Ici (0 : Fin (n+1)) = univ := by ext j; simp
    unfold t u v
    rw [hi, Equiv.sum_comp p Fin.val, Equiv.sum_comp q Fin.val, Nat.sub_self]
  have needed (h : Fin (n+1) → ℕ) (hh : h ∈ choices p)
      (hq : ∀ i, exps p h i = (q i : ℕ)) : h = t ∧ ∀ i, good i := by
    have he : ∀ i, h i + v i = u i := forced p q h hh hq
    have eh : h = t := by funext i; unfold t; rw [← he, Nat.add_sub_cancel]
    have hle : ∀ i, h i ≤ (p i : ℕ) := by
      simpa only [choices, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff] using hh
    refine ⟨eh, fun i => ?_⟩
    have hi := he i
    have heq := hq i
    unfold exps at heq
    unfold good
    rw [← eh]
    have := hle i
    omega
  by_cases hg : ∀ i, good i
  · have ht : t ∈ choices p := by
      simp only [choices, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff]
      exact fun i => (hg i).2.1
    have he : ∀ i, exps p t i = (q i : ℕ) := by
      intro i
      have eg : t i + v i = u i := Nat.sub_add_cancel (hg i).1
      have hle := (hg i).2.1
      have e' : nextH t i + (p i : ℕ) = t i + (q i : ℕ) := by
        cases i using Fin.lastCases with
        | last =>
          have ht' : Ici (Fin.last n) = {Fin.last n} := by
            ext j
            rw [mem_Ici, mem_singleton, Fin.le_def, Fin.ext_iff, Fin.val_last]
            omega
          simp only [u,v,ht',sum_singleton] at eg
          simp only [nextH, Fin.snoc_last]
          omega
        | cast i =>
          have hi : Ici i.castSucc = insert i.castSucc (Ici i.succ) := by
            ext j
            rw [mem_Ici, mem_insert, mem_Ici, Fin.le_def, Fin.ext_iff, Fin.le_def,
              Fin.val_castSucc, Fin.val_succ]
            omega
          have hn : i.castSucc ∉ Ici i.succ := by simp
          have ei : t i.succ + v i.succ = u i.succ := Nat.sub_add_cancel (hg i.succ).1
          simp only [u,v,hi,sum_insert hn] at eg ei
          simp only [nextH, Fin.snoc_castSucc]
          omega
      unfold exps
      omega
    rw [sum_eq_single_of_mem t ht, if_pos he]
    · have ew (i : Fin (n+1)) : W (u i) (v i) (p i) (q i) =
          (-1 : ℤ)^t i * (p i : ℕ).choose (t i) := by rw [hw, if_pos (hg i)]
      unfold wt
      rw [wt0, pow_zero, one_mul]
      change _ = (p.sign : ℤ) * ((q.sign : ℤ) * ∏ i, W (u i) (v i) (p i) (q i))
      simp_rw [ew]
      ring
    · intro h hh hne
      rw [if_neg (fun hq => hne (needed h hh hq).1)]
      simp
  · obtain ⟨i,hi⟩ := not_forall.mp hg
    have hwz : W (u i) (v i) (p i) (q i) = 0 := by rw [hw, if_neg hi]
    rw [prod_eq_zero (mem_univ i) hwz, mul_zero, mul_zero]
    refine sum_eq_zero fun h hh => ?_
    rw [if_neg (fun hq => hi ((needed h hh hq).2 i))]
    simp

open Finset MvPolynomial OMA.S_mo_385398

theorem full_order (n : ℕ) :
    Fin.val = ((range n).orderEmbOfFin (card_range n) : Fin n → ℕ) :=
  orderEmbOfFin_unique _ (fun i => mem_range.mpr i.isLt) Fin.val_strictMono

/-- Rescaling a state by the product of its second set's factorials is local. -/
theorem rescale
    (W : ℕ → ℕ → ℕ → ℕ → ℤ)
    (T : Finset ℕ → Finset ℕ → ℕ → ℕ → ℤ)
    (ht : ∀ A B a b, T A B a b =
      (-1 : ℤ)^((A.filter (· < a)).card + (B.filter (· < b)).card) *
      W (∑ x ∈ A, x) (∑ y ∈ B, y) a b * b.factorial)
    (F G : ℕ → Finset ℕ → Finset ℕ → ℤ)
    (fz : F 0 ∅ ∅ = 1)
    (fs : ∀ (m : ℕ) (A B : Finset ℕ), A.card=m+1 → B.card=m+1 →
      F (m+1) A B = ∑ a ∈ A, ∑ b ∈ B,
        (-1 : ℤ)^((A.filter (· < a)).card + (B.filter (· < b)).card) *
        W (∑ x ∈ A, x) (∑ y ∈ B, y) a b * F m (A.erase a) (B.erase b))
    (gz : G 0 ∅ ∅ = 1)
    (gs : ∀ (m : ℕ) (A B : Finset ℕ), A.card=m+1 → B.card=m+1 →
      G (m+1) A B = ∑ a ∈ A, ∑ b ∈ B, T A B a b * G m (A.erase a) (B.erase b))
    (m : ℕ) (A B : Finset ℕ) (ha : A.card=m) (hb : B.card=m) :
    G m A B = (∏ b ∈ B, (b.factorial : ℤ)) * F m A B := by
  induction m generalizing A B with
  | zero =>
    obtain rfl := card_eq_zero.mp ha
    obtain rfl := card_eq_zero.mp hb
    simp [gz, fz]
  | succ m ih =>
    rw [gs m A B ha hb,fs m A B ha hb]
    simp_rw [mul_sum]
    refine sum_congr rfl fun a ha' => sum_congr rfl fun b hb' => ?_
    rw [ht,ih _ _ (by rw [card_erase_of_mem ha',ha]; rfl)
        (by rw [card_erase_of_mem hb',hb]; rfl),
        ← prod_erase_mul B (fun b => (b.factorial : ℤ)) hb']
    ring

/- Integral conserved pairing. Every cut computes the same multiple of the
Vandermonde scalar, including both ends and the two middle layers. -/
set_option maxHeartbeats 800000 in
theorem cut_identity (n k l : ℕ) (hn : 1 ≤ n) (hk : k + l = n)
    (G : ℕ → Finset ℕ → Finset ℕ → ℤ)
    (gz : G 0 ∅ ∅ = 1)
    (gs : ∀ (m : ℕ) (A B : Finset ℕ), A.card = m+1 → B.card = m+1 →
      G (m+1) A B =
        let u := ∑ x ∈ A, x
        let v := ∑ y ∈ B, y
        let h := u-v
        ∑ a ∈ A, ∑ b ∈ B,
          if v ≤ u ∧ h ≤ a ∧ a ≤ b+h then
            (-1 : ℤ) ^ ((A.filter (· < a)).card + (B.filter (· < b)).card + h) *
              a.choose h * b.factorial * G m (A.erase a) (B.erase b)
          else 0) :
    ((∏ j ∈ range n, (j.factorial : ℤ) : ℤ) : MvPolynomial (Fin n) ℚ) * D n =
      ((∑ A ∈ (range n).powersetCard k, ∑ B ∈ (range n).powersetCard k,
        (((∑ a ∈ A, a) - (∑ b ∈ B, b)).factorial : ℤ) *
          G k A B * G l (range n \ B) (range n \ A) : ℤ) : MvPolynomial (Fin n) ℚ) *
        (Matrix.vandermonde (fun i : Fin n => (X i : MvPolynomial (Fin n) ℚ))).det := by
  let W (u v a b : ℕ) : ℤ :=
    if v ≤ u ∧ u-v ≤ a ∧ a ≤ b+(u-v) then (-1 : ℤ)^(u-v) * a.choose (u-v) else 0
  let T (A B : Finset ℕ) (a b : ℕ) :=
    (-1 : ℤ)^((A.filter (· < a)).card + (B.filter (· < b)).card) *
      W (∑ x ∈ A, x) (∑ y ∈ B, y) a b * b.factorial
  let H (A B : Finset ℕ) : ℤ := ((∑ x ∈ A, x)-(∑ y ∈ B, y)).factorial
  have hg (m : ℕ) (A B : Finset ℕ) (ca : A.card = m+1) (cb : B.card = m+1) :
      G (m+1) A B = ∑ a ∈ A, ∑ b ∈ B, T A B a b * G m (A.erase a) (B.erase b) := by
    rw [gs m A B ca cb]
    dsimp only
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    unfold T W
    split <;> simp [pow_add, mul_assoc]
  have ht {a b : ℕ} {A B : Finset ℕ} (ha : A ⊆ range n) (hb : B ⊆ range n)
      (h1 : a ∈ range n \ A) (h2 : b ∈ range n \ B) :
      H (insert a A) (insert b B) * T (insert a A) (insert b B) a b =
        H A B * T (range n \ B) (range n \ A) b a :=
    reflect_edge W (fun _ _ _ _ => rfl) T (fun _ _ _ _ => rfl) H (fun _ _ => rfl)
      ha hb h1 h2
  have hc := all_cuts n T H (by simp [H]) ht G gz hg k l hk
  let F : ℕ → Finset ℕ → Finset ℕ → ℤ :=
    Nat.rec (motive := fun _ => Finset ℕ → Finset ℕ → ℤ)
      (fun _ _ => 1)
      (fun _ f A B => ∑ a ∈ A, ∑ b ∈ B,
        (-1 : ℤ)^((A.filter (· < a)).card + (B.filter (· < b)).card) *
          W (∑ x ∈ A, x) (∑ y ∈ B, y) a b * f (A.erase a) (B.erase b))
  have fs (m : ℕ) (A B : Finset ℕ) (_ : A.card=m+1) (_ : B.card=m+1) :
      F (m+1) A B = ∑ a ∈ A, ∑ b ∈ B,
        (-1 : ℤ)^((A.filter (· < a)).card + (B.filter (· < b)).card) *
        W (∑ x ∈ A, x) (∑ y ∈ B, y) a b * F m (A.erase a) (B.erase b) := rfl
  have hr := rescale W T (fun _ _ _ _ => rfl) F G rfl fs gz hg n
    (range n) (range n) (card_range n) (card_range n)
  have hf := contraction W F rfl fs n (range n) (range n) (card_range n) (card_range n)
  rw [← full_order n] at hf
  unfold H at hc
  rw [hc, hr, hf, Int.cast_mul, mul_assoc]
  congr 1
  cases n with
  | zero => omega
  | succ r => exact expanded r W (fun _ _ _ _ => rfl)

open Finset MvPolynomial OMA.S_mo_385398

theorem cut_criterion (n k l : ℕ) (hn : 1 ≤ n) (hk : k + l = n)
    (G : ℕ → Finset ℕ → Finset ℕ → ℤ)
    (gz : G 0 ∅ ∅ = 1)
    (gs : ∀ (m : ℕ) (A B : Finset ℕ), A.card = m+1 → B.card = m+1 →
      G (m+1) A B =
        let u := ∑ x ∈ A, x
        let v := ∑ y ∈ B, y
        let h := u-v
        ∑ a ∈ A, ∑ b ∈ B,
          if v ≤ u ∧ h ≤ a ∧ a ≤ b+h then
            (-1 : ℤ) ^ ((A.filter (· < a)).card + (B.filter (· < b)).card + h) *
              a.choose h * b.factorial * G m (A.erase a) (B.erase b)
          else 0) :
    D n ≠ 0 ↔ (∑ A ∈ (range n).powersetCard k, ∑ B ∈ (range n).powersetCard k,
        (((∑ a ∈ A, a) - (∑ b ∈ B, b)).factorial : ℤ) *
          G k A B * G l (range n \ B) (range n \ A)) ≠ 0 := by
  have v : (Matrix.vandermonde (fun i : Fin n => (X i : MvPolynomial (Fin n) ℚ))).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr MvPolynomial.X_injective
  have z : (∏ j ∈ range n, (j.factorial : ℤ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ => Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have e := cut_identity n k l hn hk G gz gs
  have ee := congrArg (fun p : MvPolynomial (Fin n) ℚ => p ≠ 0) e
  simpa only [ne_eq, mul_eq_zero, Int.cast_eq_zero, z, v, false_or, or_false] using (Iff.of_eq ee)

/-- Taking the difference of the two sums of squares recovers four times the
complement correlation. -/
theorem square_test (U : Finset ℕ) (k : ℕ) (g : Finset ℕ → Finset ℕ → ℤ) :
    let e := fun s : ℤ =>
      ∑ A ∈ U.powersetCard k, ∑ B ∈ U.powersetCard k,
        (((∑ a ∈ A, a) - (∑ b ∈ B, b)).factorial : ℤ) * (g A B + s*g (U \ B) (U \ A))^2
    e 1 ≠ e (-1) ↔ (∑ A ∈ U.powersetCard k, ∑ B ∈ U.powersetCard k,
        (((∑ a ∈ A, a) - (∑ b ∈ B, b)).factorial : ℤ) * g A B * g (U \ B) (U \ A)) ≠ 0 := by
  intro e
  have d : e 1 - e (-1) = 4 * (∑ A ∈ U.powersetCard k, ∑ B ∈ U.powersetCard k,
        (((∑ a ∈ A, a) - (∑ b ∈ B, b)).factorial : ℤ) * g A B * g (U \ B) (U \ A)) := by
    unfold e
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun A _ => ?_
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun B _ => ?_
    ring
  rw [← sub_ne_zero, d]
  simp

/-- Even dimension. The symmetrized and antisymmetrized tables have
different weighted sums of squares. -/
def H1 : Prop := ∀ k : ℕ, 1 ≤ k →
  let step (g : Finset ℕ → Finset ℕ → ℤ) (A B : Finset ℕ) : ℤ :=
    let u := ∑ x ∈ A, x
    let v := ∑ y ∈ B, y
    let h := u-v
    ∑ a ∈ A, ∑ b ∈ B,
      if v ≤ u ∧ h ≤ a ∧ a ≤ b+h then
        (-1 : ℤ)^((A.filter (· < a)).card + (B.filter (· < b)).card + h) *
          a.choose h * b.factorial * g (A.erase a) (B.erase b)
      else 0
  let G : ℕ → Finset ℕ → Finset ℕ → ℤ :=
    Nat.rec (motive := fun _ => Finset ℕ → Finset ℕ → ℤ)
      (fun _ _ => 1) (fun _ g => step g)
  let U := range (k+k)
  let E := fun s : ℤ =>
    ∑ A ∈ U.powersetCard k, ∑ B ∈ U.powersetCard k,
      (((∑ a ∈ A, a) - (∑ b ∈ B, b)).factorial : ℤ) *
        (G k A B + s * G k (U \ B) (U \ A))^2
  E 1 ≠ E (-1)

/-- Odd dimension. The pairing across the central row is nonzero. -/
def H2 : Prop := ∀ k : ℕ,
  let step (g : Finset ℕ → Finset ℕ → ℤ) (A B : Finset ℕ) : ℤ :=
    let u := ∑ x ∈ A, x
    let v := ∑ y ∈ B, y
    let h := u-v
    ∑ a ∈ A, ∑ b ∈ B,
      if v ≤ u ∧ h ≤ a ∧ a ≤ b+h then
        (-1 : ℤ)^((A.filter (· < a)).card + (B.filter (· < b)).card + h) *
          a.choose h * b.factorial * g (A.erase a) (B.erase b)
      else 0
  let G : ℕ → Finset ℕ → Finset ℕ → ℤ :=
    Nat.rec (motive := fun _ => Finset ℕ → Finset ℕ → ℤ)
      (fun _ _ => 1) (fun _ g => step g)
  let U := range (k+(k+1))
  (∑ A ∈ U.powersetCard k, ∑ B ∈ U.powersetCard k,
      (((∑ a ∈ A, a) - (∑ b ∈ B, b)).factorial : ℤ) *
        G k A B * step (G k) (U \ B) (U \ A)) ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_385398.main := by
  intro he ho n hn
  let step (g : Finset ℕ → Finset ℕ → ℤ) (A B : Finset ℕ) : ℤ :=
    let u := ∑ x ∈ A, x
    let v := ∑ y ∈ B, y
    let h := u-v
    ∑ a ∈ A, ∑ b ∈ B,
      if v ≤ u ∧ h ≤ a ∧ a ≤ b+h then
        (-1 : ℤ)^((A.filter (· < a)).card + (B.filter (· < b)).card + h) *
          a.choose h * b.factorial * g (A.erase a) (B.erase b)
      else 0
  let G : ℕ → Finset ℕ → Finset ℕ → ℤ :=
    Nat.rec (motive := fun _ => Finset ℕ → Finset ℕ → ℤ)
      (fun _ _ => 1) (fun _ g => step g)
  have gs (m : ℕ) (A B : Finset ℕ) (_ : A.card = m+1) (_ : B.card = m+1) :
      G (m+1) A B = step (G m) A B := rfl
  let k := n/2
  rcases (show n = k+k ∨ n = k+(k+1) by dsimp [k]; omega) with h | h
  · have hk : 1 ≤ k := by omega
    rw [h]
    apply (cut_criterion (k+k) k k (by omega) rfl G rfl gs).mpr
    exact (square_test (range (k+k)) k (G k)).mp (he k hk)
  · rw [h]
    apply (cut_criterion (k+(k+1)) k (k+1) (by omega) rfl G rfl gs).mpr
    exact ho k

end OMA.R_mo_385398_R3
