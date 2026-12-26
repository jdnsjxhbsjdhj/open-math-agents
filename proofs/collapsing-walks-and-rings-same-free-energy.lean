import OMAStatements.S_collapsing_walks_and_rings_same_free_energy
import Mathlib
-- Problem: collapsing-walks-and-rings-same-free-energy
-- Credit: @Qwert-ly
-- Credit: @Harry-Jing (desk framework)
open Filter Topology BigOperators
open OMA.S_collapsing_walks_and_rings_same_free_energy
namespace CollapsingWalks
open scoped Classical
abbrev Pt := Fin 3 -> ℤ
def _a9 (c : Fin 3) : Pt := fun k => if k = c then 1 else 0
def _k3 (p : Pt) : Pt :=
  fun k => match k with
    | ⟨0, _⟩ => p 0
    | ⟨1, _⟩ => p 2
    | ⟨2, _⟩ => p 1
lemma _l8 (p : Pt) : _k3 (_k3 p) = p := by
  ext k
  fin_cases k <;> rfl
lemma _o0 : Function.Injective _k3 :=
  Function.LeftInverse.injective _l8
lemma _a4 {x y : Pt} (h : Adjacent x y) : Adjacent y x := by
  unfold Adjacent at *
  convert h using 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [abs_sub_comm]
lemma _m7 (x : Pt) : ¬ Adjacent x x := by
  unfold Adjacent
  simp
lemma _f6 {x y : Pt} (t : Pt) (h : Adjacent x y) :
    Adjacent (x + t) (y + t) := by
  unfold Adjacent at *
  convert h using 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [add_sub_add_right_eq_sub]
lemma _s4 {x y : Pt} (t : Pt) (h : Adjacent x y) :
    Adjacent (x - t) (y - t) := by
  have := _f6 (-t) h
  simpa [sub_eq_add_neg] using this
lemma _o6 {x y : Pt} (h : Adjacent x y) :
    Adjacent (_k3 x) (_k3 y) := by
  unfold Adjacent at *
  rw [Fin.sum_univ_three] at h ⊢
  simp only [_k3]
  linarith
lemma _e5 {x y : Pt} (h : Adjacent x y) (k : Fin 3) :
    |x k - y k| <= 1 := by
  unfold Adjacent at h
  have h1 : |x k - y k| <= ∑ j : Fin 3, |x j - y j| :=
    Finset.single_le_sum (f := fun j => |x j - y j|) (fun j _ => abs_nonneg _) (Finset.mem_univ k)
  omega
lemma _c8 (x y : Pt) :
    Adjacent x y ↔ ∃ c : Fin 3, y = x + _a9 c \/ x = y + _a9 c := by
  constructor
  . intro h
    unfold Adjacent at h
    rw [Fin.sum_univ_three] at h
    have h0 : 0 <= |x 0 - y 0| := abs_nonneg _
    have h1 : 0 <= |x 1 - y 1| := abs_nonneg _
    have h2 : 0 <= |x 2 - y 2| := abs_nonneg _
    by_cases h01 : |x 0 - y 0| = 1
    . have hz1 : x 1 = y 1 := sub_eq_zero.mp (abs_eq_zero.mp (by omega))
      have hz2 : x 2 = y 2 := sub_eq_zero.mp (abs_eq_zero.mp (by omega))
      refine ⟨0, ?_⟩
      rcases abs_eq (by norm_num : (0 : ℤ) <= 1) |>.mp h01 with hc | hc
      . right; ext k; fin_cases k <;> simp [_a9] <;> omega
      . left; ext k; fin_cases k <;> simp [_a9] <;> omega
    . by_cases h11 : |x 1 - y 1| = 1
      . have hz0 : x 0 = y 0 := sub_eq_zero.mp (abs_eq_zero.mp (by omega))
        have hz2 : x 2 = y 2 := sub_eq_zero.mp (abs_eq_zero.mp (by omega))
        refine ⟨1, ?_⟩
        rcases abs_eq (by norm_num : (0 : ℤ) <= 1) |>.mp h11 with hc | hc
        . right; ext k; fin_cases k <;> simp [_a9] <;> omega
        . left; ext k; fin_cases k <;> simp [_a9] <;> omega
      . have h21 : |x 2 - y 2| = 1 := by omega
        have hz0 : x 0 = y 0 := sub_eq_zero.mp (abs_eq_zero.mp (by omega))
        have hz1 : x 1 = y 1 := sub_eq_zero.mp (abs_eq_zero.mp (by omega))
        refine ⟨2, ?_⟩
        rcases abs_eq (by norm_num : (0 : ℤ) <= 1) |>.mp h21 with hc | hc
        . right; ext k; fin_cases k <;> simp [_a9] <;> omega
        . left; ext k; fin_cases k <;> simp [_a9] <;> omega
  . rintro ⟨c, rfl | rfl⟩
    . unfold Adjacent
      rw [Fin.sum_univ_three]
      fin_cases c <;> simp [_a9]
    . unfold Adjacent
      rw [Fin.sum_univ_three]
      fin_cases c <;> simp [_a9]
lemma _q4 {x y : Pt} (h : Adjacent x y) :
    (∑ k : Fin 3, y k) % 2 = ((∑ k : Fin 3, x k) + 1) % 2 := by
  rcases (_c8 x y).mp h with ⟨c, rfl | rfl⟩
  . rw [Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases c <;> simp [_a9] <;> omega
  . rw [Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases c <;> simp [_a9] <;> omega
lemma _b1 {n : ℕ} (i : Fin n) :
    (finRotate n i).val = (i.val + 1) % n := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [finRotate_apply]
    simp [Fin.val_add]
lemma _u8 {n : ℕ} {w : Fin n -> Pt} (hw : w ∈ polygons n) : Even n := by
  rcases hw with ⟨hn3, _, _, hadj⟩
  have hstep : ∀ (m : ℕ) (hm : m < n),
      (∑ k : Fin 3, w ⟨m, hm⟩ k) % 2 = ((∑ k : Fin 3, w ⟨0, by omega⟩ k) + (m : ℤ)) % 2 := by
    intro m
    induction m with
    | zero => intro hm; simp
    | succ m ih =>
      intro hm
      have hm' : m < n := by omega
      have hrot : finRotate n ⟨m, hm'⟩ = ⟨m + 1, hm⟩ := by
        ext
        rw [_b1]
        exact Nat.mod_eq_of_lt hm
      have ha := hadj ⟨m, hm'⟩
      rw [hrot] at ha
      have hp := _q4 ha
      have hih := ih hm'
      omega
  have hlast := hadj ⟨n - 1, by omega⟩
  have hrot_last : finRotate n ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ := by
    ext
    rw [_b1]
    have : n - 1 + 1 = n := by omega
    rw [this, Nat.mod_self]
  rw [hrot_last] at hlast
  have hp1 := _q4 hlast
  have hp2 := hstep (n - 1) (by omega)
  have hmod : ((n : ℤ)) % 2 = 0 := by omega
  have hnat : n % 2 = 0 := by omega
  exact Nat.even_iff.mpr hnat
noncomputable def _m6 (R : ℕ) : Finset Pt :=
  Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(R : ℤ)) (R : ℤ)
lemma _o3 {R : ℕ} {p : Pt} : p ∈ _m6 R ↔ ∀ k : Fin 3, |p k| <= R := by
  simp [_m6, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
lemma _p6 (R : ℕ) : (_m6 R).card = (2 * R + 1) ^ 3 := by
  simp only [_m6, Fintype.card_piFinset, Int.card_Icc]
  have h1 : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
  simp only [sub_neg_eq_add] at h1 ⊢
  simp [h1]
lemma _j8 {n : ℕ} {w : Fin (n + 1) -> Pt} (hw : w ∈ walks n)
    (i : Fin (n + 1)) (k : Fin 3) : |w i k| <= i.val := by
  rcases hw with ⟨h0, _, hadj⟩
  obtain ⟨m, hm⟩ := i
  induction m with
  | zero =>
    have : (⟨0, hm⟩ : Fin (n + 1)) = 0 := rfl
    rw [this, h0]; simp
  | succ m ih =>
    have hstep := hadj ⟨m, by omega⟩
    have hc := _e5 hstep k
    have hprev := ih (by omega)
    have hcs : (⟨m, by omega⟩ : Fin n).castSucc = ⟨m, by omega⟩ := rfl
    have hsc : (⟨m, by omega⟩ : Fin n).succ = ⟨m + 1, hm⟩ := rfl
    rw [hcs, hsc] at hc
    have htri : |w ⟨m + 1, hm⟩ k| <= |w ⟨m, by omega⟩ k| + |w ⟨m, by omega⟩ k - w ⟨m + 1, hm⟩ k| := by
      have := abs_sub_le (w ⟨m + 1, hm⟩ k) (w ⟨m, by omega⟩ k) 0
      rw [sub_zero, sub_zero, abs_sub_comm (w ⟨m + 1, hm⟩ k)] at this
      linarith
    simp only at hprev ⊢
    omega
lemma _g9 (n : ℕ) : (walks n).Finite := by
  refine Set.Finite.subset (Fintype.piFinset (fun _ : Fin (n + 1) => _m6 n)).finite_toSet ?_
  intro w hw
  simp only [Finset.mem_coe, Fintype.mem_piFinset, _o3]
  intro i k
  have := _j8 hw i k
  omega
lemma _n5 {m : ℕ} {w : Fin (m + 1) -> Pt} (hw : w ∈ polygons (m + 1)) :
    w ∈ walks m := by
  rcases hw with ⟨hm3, hinj, h0, hadj⟩
  refine ⟨h0 0 rfl, hinj, fun j => ?_⟩
  have hrot : finRotate (m + 1) j.castSucc = j.succ := by
    ext
    rw [_b1]
    simp only [Fin.val_castSucc, Fin.val_succ]
    exact Nat.mod_eq_of_lt (by omega)
  simpa [hrot] using hadj j.castSucc
lemma _f8 (n : ℕ) : (polygons n).Finite := by
  cases n with
  | zero =>
    have : polygons 0 = ∅ := by
      ext w; simp [polygons]
    rw [this]; exact Set.finite_empty
  | succ m =>
    exact (_g9 m).subset fun w hw => _n5 hw
def _n6 (n : ℕ) : Fin (n + 1) -> Pt :=
  fun i k => if k = 0 then (i.val : ℤ) else 0
lemma _t0 (n : ℕ) : _n6 n ∈ walks n := by
  refine ⟨?_, ?_, ?_⟩
  . ext k; simp [_n6]
  . intro i j h
    have h0 := congrFun h 0
    simp [_n6] at h0
    exact Fin.ext h0
  . intro j
    rw [_c8]
    refine ⟨0, Or.inl ?_⟩
    ext k
    fin_cases k <;> simp [_n6, _a9]
lemma _r0 (n : ℕ) (b : ℝ) : 0 < walkSum n b := by
  unfold walkSum
  have hfin := _g9 n
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine Finset.sum_pos' (fun w _ => (Real.exp_pos _).le) ?_
  exact ⟨_n6 n, hfin.mem_toFinset.mpr (_t0 n), Real.exp_pos _⟩
def _h7 (k : ℕ) : Fin (2 * k) -> Pt :=
  fun i =>
    if i.val < k then fun c => if c = 0 then (i.val : ℤ) else 0
    else fun c => if c = 0 then ((2 * k - 1 - i.val : ℕ) : ℤ) else if c = 1 then 1 else 0
lemma _q1 {k : ℕ} (hk : 2 <= k) : _h7 k ∈ polygons (2 * k) := by
  refine ⟨by omega, ?_, ?_, ?_⟩
  . intro i j hij
    have h0 := congrFun hij 0
    have h1 := congrFun hij 1
    simp only [_h7] at h0 h1
    by_cases hi : i.val < k <;> by_cases hj : j.val < k <;> simp [hi, hj] at h0 h1
    . exact Fin.ext (by omega)
    . exact Fin.ext (by omega)
  . intro i hi
    ext c
    simp only [_h7, hi, show 0 < k by omega, ↓reduceIte]
    fin_cases c <;> simp
  . intro i
    rw [_c8]
    have hi_lt : i.val < 2 * k := i.isLt
    by_cases h1 : i.val + 1 < k
    . have hrot : (finRotate (2 * k) i).val = i.val + 1 := by
        rw [_b1]; exact Nat.mod_eq_of_lt (by omega)
      refine ⟨0, Or.inl ?_⟩
      ext c
      simp only [_h7, hrot, show i.val < k by omega, h1, ↓reduceIte, Pi.add_apply, _a9]
      fin_cases c <;> simp <;> omega
    . by_cases h2 : i.val + 1 = k
      . have hrot : (finRotate (2 * k) i).val = k := by
          rw [_b1, h2]; exact Nat.mod_eq_of_lt (by omega)
        refine ⟨1, Or.inl ?_⟩
        ext c
        simp only [_h7, hrot, show i.val < k by omega, show ¬ (k < k) by omega, ↓reduceIte,
          Pi.add_apply, _a9]
        fin_cases c <;> simp <;> omega
      . by_cases h3 : i.val + 1 < 2 * k
        . have hrot : (finRotate (2 * k) i).val = i.val + 1 := by
            rw [_b1]; exact Nat.mod_eq_of_lt h3
          refine ⟨0, Or.inr ?_⟩
          ext c
          simp only [_h7, hrot, show ¬ (i.val < k) by omega, show ¬ (i.val + 1 < k) by omega,
            ↓reduceIte, Pi.add_apply, _a9]
          fin_cases c <;> simp <;> omega
        . have hi_eq : i.val = 2 * k - 1 := by omega
          have hrot : (finRotate (2 * k) i).val = 0 := by
            rw [_b1]
            have : i.val + 1 = 2 * k := by omega
            rw [this, Nat.mod_self]
          refine ⟨1, Or.inr ?_⟩
          ext c
          simp only [_h7, hrot, show ¬ (i.val < k) by omega, show 0 < k by omega,
            ↓reduceIte, Pi.add_apply, _a9]
          fin_cases c <;> simp <;> omega
lemma _h0 {k : ℕ} (hk : 2 <= k) (b : ℝ) : 0 < polygonSum (2 * k) b := by
  unfold polygonSum
  have hfin := _f8 (2 * k)
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine Finset.sum_pos' (fun w _ => (Real.exp_pos _).le) ?_
  exact ⟨_h7 k, hfin.mem_toFinset.mpr (_q1 hk), Real.exp_pos _⟩
open scoped Classical in
noncomputable def _d7 (V : Finset Pt) : ℕ :=
  ((V ×ˢ V).filter fun p => Adjacent p.1 p.2).card
lemma ordAdj_mono {U V : Finset Pt} (h : U ⊆ V) : _d7 U <= _d7 V := by
  unfold _d7
  refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
  exact Finset.product_subset_product h h
lemma _o1 (V : Finset Pt) (t : Pt) :
    _d7 (V.image (· + t)) = _d7 V := by
  unfold _d7
  refine Finset.card_bij (fun p _ => (p.1 - t, p.2 - t)) ?_ ?_ ?_
  . intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp ⊢
    rcases hp with ⟨⟨⟨u, hu, hu_eq⟩, ⟨v, hv, hv_eq⟩⟩, hadj⟩
    rw [← hu_eq, <- hv_eq] at hadj ⊢
    exact ⟨⟨by simpa using hu, by simpa using hv⟩, by simpa using _s4 t hadj⟩
  . intro p1 _ p2 _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (sub_left_injective h.1) (sub_left_injective h.2)
  . intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp ⊢
    refine ⟨(p.1 + t, p.2 + t), ⟨⟨⟨p.1, hp.1.1, rfl⟩, ⟨p.2, hp.1.2, rfl⟩⟩, _f6 t hp.2⟩, ?_⟩
    simp
lemma _u9 (V : Finset Pt) :
    _d7 (V.image _k3) = _d7 V := by
  unfold _d7
  refine Finset.card_bij (fun p _ => (_k3 p.1, _k3 p.2)) ?_ ?_ ?_
  . intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp ⊢
    rcases hp with ⟨⟨⟨u, hu, hu_eq⟩, ⟨v, hv, hv_eq⟩⟩, hadj⟩
    rw [← hu_eq, <- hv_eq] at hadj ⊢
    exact ⟨⟨by simpa [_l8] using hu, by simpa [_l8] using hv⟩,
      by simpa [_l8] using _o6 hadj⟩
  . intro p1 _ p2 _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (_o0 h.1) (_o0 h.2)
  . intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp ⊢
    exact ⟨(_k3 p.1, _k3 p.2),
      ⟨⟨⟨p.1, hp.1.1, rfl⟩, ⟨p.2, hp.1.2, rfl⟩⟩, _o6 hp.2⟩,
      by simp [_l8]⟩
lemma _n9 {U V : Finset Pt} (h : Disjoint U V) :
    _d7 U + _d7 V <= _d7 (U ∪ V) := by
  unfold _d7
  rw [← Finset.card_union_of_disjoint]
  . refine Finset.card_le_card ?_
    intro p hp
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product] at hp ⊢
    rcases hp with ⟨⟨hu1, hu2⟩, hadj⟩ | ⟨⟨hv1, hv2⟩, hadj⟩
    . exact ⟨⟨Or.inl hu1, Or.inl hu2⟩, hadj⟩
    . exact ⟨⟨Or.inr hv1, Or.inr hv2⟩, hadj⟩
  . rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_product] at hp1 hp2
    exact Finset.disjoint_left.mp h hp1.1.1 hp2.1.1
lemma _r3 {n : ℕ} {w : Fin (n + 1) -> Pt} (hw : w ∈ walks n) :
    _d7 (Finset.univ.image w) = 2 * (walkContacts w + n) := by
  rcases hw with ⟨_, hinj, hadj⟩
  unfold _d7 walkContacts
  have hbij : ((Finset.univ.image w ×ˢ Finset.univ.image w).filter fun p : Pt × Pt => Adjacent p.1 p.2).card =
      (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => Adjacent (w p.1) (w p.2)).card := by
    symm
    refine Finset.card_bij (fun p _ => (w p.1, w p.2)) ?_ ?_ ?_
    . intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨⟨p.1, rfl⟩, ⟨p.2, rfl⟩⟩, hp⟩
    . intro p1 _ p2 _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (hinj h.1) (hinj h.2)
    . intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hadj⟩
      refine ⟨(i, j), ?_, Prod.ext hi hj⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi, hj]
      exact hadj
  rw [hbij]
  let S := Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => Adjacent (w p.1) (w p.2)
  let Slt := S.filter fun p => p.1 < p.2
  let Sgt := S.filter fun p => p.2 < p.1
  have hS_eq : S = Slt ∪ Sgt := by
    ext p
    simp only [S, Slt, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    . intro ha
      rcases lt_trichotomy p.1 p.2 with h | heq | h
      . exact Or.inl ⟨ha, h⟩
      . exfalso; rw [heq] at ha; exact _m7 _ ha
      . exact Or.inr ⟨ha, h⟩
    . rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
  have hdisj : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Slt, Sgt, Finset.mem_filter] at h1 h2
    exact lt_asymm h1.2 h2.2
  have hsym : Sgt.card = Slt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    . intro p hp
      simp only [Slt, Sgt, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨_a4 hp.1, hp.2⟩
    . intro p1 _ p2 _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    . intro p hp
      simp only [Slt, Sgt, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨(p.2, p.1), ⟨_a4 hp.1, hp.2⟩, rfl⟩
  have hcardS : S.card = 2 * Slt.card := by
    rw [hS_eq, Finset.card_union_of_disjoint hdisj, hsym, two_mul]
  rw [hcardS]
  congr 1
  let Sedge := Slt.filter fun p => p.1.val + 1 = p.2.val
  let Scont := Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) =>
    p.1.val + 1 < p.2.val /\ Adjacent (w p.1) (w p.2)
  have hSlt_eq : Slt = Scont ∪ Sedge := by
    ext p
    simp only [Slt, S, Scont, Sedge, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    . rintro ⟨ha, hlt⟩
      have hval : p.1.val < p.2.val := hlt
      by_cases he : p.1.val + 1 = p.2.val
      . exact Or.inr ⟨⟨ha, hlt⟩, he⟩
      . exact Or.inl ⟨by omega, ha⟩
    . rintro (⟨hlt, ha⟩ | ⟨⟨ha, hlt⟩, _⟩)
      . exact ⟨ha, show p.1.val < p.2.val by omega⟩
      . exact ⟨ha, hlt⟩
  have hdisj2 : Disjoint Scont Sedge := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Scont, Sedge, Finset.mem_filter] at h1 h2
    omega
  have hedge_card : Sedge.card = n := by
    trans (Finset.univ : Finset (Fin n)).card
    . refine Finset.card_bij (fun p hp => (⟨p.1.val, by
        simp only [Sedge, Slt, Finset.mem_filter] at hp; omega⟩ : Fin n)) ?_ ?_ ?_
      . intro p _; exact Finset.mem_univ _
      . intro p1 hp1 p2 hp2 h
        simp only [Sedge, Slt, Finset.mem_filter] at hp1 hp2
        have hv1 : p1.1.val = p2.1.val := Fin.mk.inj h
        exact Prod.ext (Fin.ext hv1) (Fin.ext (by omega))
      . intro j _
        refine ⟨(j.castSucc, j.succ), ?_, by ext; rfl⟩
        simp only [Sedge, Slt, S, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.val_castSucc, Fin.val_succ]
        exact ⟨⟨hadj j, show j.castSucc < j.succ by simp [Fin.lt_def]⟩, by simp⟩
    . simp
  rw [hSlt_eq, Finset.card_union_of_disjoint hdisj2, hedge_card]
lemma _l2 {n : ℕ} {w : Fin n -> Pt} (hw : w ∈ polygons n) :
    _d7 (Finset.univ.image w) = 2 * (polygonContacts w + n) := by
  rcases hw with ⟨hn3, hinj, _, hadj⟩
  unfold _d7 polygonContacts
  have hbij : ((Finset.univ.image w ×ˢ Finset.univ.image w).filter fun p : Pt × Pt => Adjacent p.1 p.2).card =
      (Finset.univ.filter fun p : Fin n × Fin n => Adjacent (w p.1) (w p.2)).card := by
    symm
    refine Finset.card_bij (fun p _ => (w p.1, w p.2)) ?_ ?_ ?_
    . intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨⟨p.1, rfl⟩, ⟨p.2, rfl⟩⟩, hp⟩
    . intro p1 _ p2 _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (hinj h.1) (hinj h.2)
    . intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hadj⟩
      refine ⟨(i, j), ?_, Prod.ext hi hj⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi, hj]
      exact hadj
  rw [hbij]
  let S := Finset.univ.filter fun p : Fin n × Fin n => Adjacent (w p.1) (w p.2)
  let Slt := S.filter fun p => p.1 < p.2
  let Sgt := S.filter fun p => p.2 < p.1
  have hS_eq : S = Slt ∪ Sgt := by
    ext p
    simp only [S, Slt, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    . intro ha
      rcases lt_trichotomy p.1 p.2 with h | heq | h
      . exact Or.inl ⟨ha, h⟩
      . exfalso; rw [heq] at ha; exact _m7 _ ha
      . exact Or.inr ⟨ha, h⟩
    . rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
  have hdisj : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Slt, Sgt, Finset.mem_filter] at h1 h2
    exact lt_asymm h1.2 h2.2
  have hsym : Sgt.card = Slt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    . intro p hp
      simp only [Slt, Sgt, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨_a4 hp.1, hp.2⟩
    . intro p1 _ p2 _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    . intro p hp
      simp only [Slt, Sgt, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨(p.2, p.1), ⟨_a4 hp.1, hp.2⟩, rfl⟩
  have hcardS : S.card = 2 * Slt.card := by
    rw [hS_eq, Finset.card_union_of_disjoint hdisj, hsym, two_mul]
  change S.card = _
  rw [hcardS]
  congr 1
  let Scont := Finset.univ.filter fun p : Fin n × Fin n =>
    p.1 < p.2 /\ Adjacent (w p.1) (w p.2) /\ finRotate n p.1 ≠ p.2 /\ finRotate n p.2 ≠ p.1
  let Sedge := Slt.filter fun p => finRotate n p.1 = p.2 \/ finRotate n p.2 = p.1
  have hSlt_eq : Slt = Scont ∪ Sedge := by
    ext p
    simp only [Slt, S, Scont, Sedge, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hdisj2 : Disjoint Scont Sedge := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Scont, Sedge, Finset.mem_filter] at h1 h2
    tauto
  have hedge_card : Sedge.card = n := by
    trans (Finset.univ : Finset (Fin n)).card
    . symm
      refine Finset.card_bij (fun i _ => if i < finRotate n i then (i, finRotate n i) else (finRotate n i, i)) ?_ ?_ ?_
      . intro i _
        simp only [Sedge, Slt, S, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with h
        . exact ⟨⟨hadj i, h⟩, Or.inl rfl⟩
        . have hne : i ≠ finRotate n i := by
            intro heq
            have hv := congrArg Fin.val heq
            rw [_b1] at hv
            by_cases hlt : i.val + 1 < n
            . rw [Nat.mod_eq_of_lt hlt] at hv; omega
            . have : i.val + 1 = n := by omega
              rw [this, Nat.mod_self] at hv; omega
          have hgt : finRotate n i < i := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)
          exact ⟨⟨_a4 (hadj i), hgt⟩, Or.inr rfl⟩
      . intro i _ j _ heq
        have hrot2 : ∀ x : Fin n, finRotate n (finRotate n x) ≠ x := by
          intro x hx
          have hv := congrArg Fin.val hx
          rw [_b1, _b1] at hv
          by_cases h1 : x.val + 1 < n
          . rw [Nat.mod_eq_of_lt h1] at hv
            by_cases h2 : x.val + 1 + 1 < n
            . rw [Nat.mod_eq_of_lt h2] at hv; omega
            . have : x.val + 1 + 1 = n := by omega
              rw [this, Nat.mod_self] at hv; omega
          . have : x.val + 1 = n := by omega
            rw [this, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
        split_ifs at heq with hi hj hj
        . exact (Prod.mk.inj heq).1
        . exfalso
          have h1 := (Prod.mk.inj heq).1
          have h2 := (Prod.mk.inj heq).2
          rw [← h2] at h1
          exact hrot2 i (by simpa using h1.symm)
        . exfalso
          have h1 := (Prod.mk.inj heq).1
          have h2 := (Prod.mk.inj heq).2
          rw [← h1] at h2
          exact hrot2 i h2.symm
        . exact (Prod.mk.inj heq).2
      . intro p hp
        simp only [Sedge, Slt, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨⟨_, hlt⟩, h1 | h2⟩
        . refine ⟨p.1, Finset.mem_univ _, ?_⟩
          rw [h1, if_pos hlt]
        . refine ⟨p.2, Finset.mem_univ _, ?_⟩
          rw [h2, if_neg (not_lt_of_gt hlt)]
    . simp
  rw [hSlt_eq, Finset.card_union_of_disjoint hdisj2, hedge_card]
lemma _m8 (U V : Finset Pt) (r : ℕ)
    (h : U.card * V.card + 7 < (2 * r + 1) ^ 3) :
    ∃ t : Pt, (∀ k : Fin 3, |t k| <= r) /\ t ≠ 0 /\ ¬ Adjacent 0 t ∧
      Disjoint U (V.image (· + t)) := by
  let bad : Finset Pt :=
    ((U ×ˢ V).image fun p => p.1 - p.2) ∪
      ({0, _a9 0, -_a9 0, _a9 1, -_a9 1, _a9 2, -_a9 2} : Finset Pt)
  have hcard_bad : bad.card <= U.card * V.card + 7 := by
    calc bad.card
        <= ((U ×ˢ V).image fun p => p.1 - p.2).card +
          ({0, _a9 0, -_a9 0, _a9 1, -_a9 1, _a9 2, -_a9 2} : Finset Pt).card :=
            Finset.card_union_le _ _
      _ <= (U ×ˢ V).card + 7 := by
            have h1 := Finset.card_image_le (s := U ×ˢ V) (f := fun p : Pt × Pt => p.1 - p.2)
            have h2 : ({0, _a9 0, -_a9 0, _a9 1, -_a9 1, _a9 2, -_a9 2} : Finset Pt).card <= 7 := by
              refine (Finset.card_insert_le _ _).trans ?_
              refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
              refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
              refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
              refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
              refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
              simp
            omega
      _ = U.card * V.card + 7 := by simp [Finset.card_product]
  have hlt : bad.card < (_m6 r).card := by
    rw [_p6]; omega
  obtain ⟨t, ht_box, ht_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨t, _o3.mp ht_box, ?_, ?_, ?_⟩
  . intro ht0
    apply ht_not_bad
    rw [ht0]
    simp [bad]
  . intro hadj
    apply ht_not_bad
    rcases (_c8 0 t).mp hadj with ⟨c, h1 | h2⟩
    . rw [zero_add] at h1
      rw [h1]
      fin_cases c <;> simp [bad]
    . have ht_eq : t = -_a9 c := by
        have := eq_neg_of_add_eq_zero_left h2.symm
        exact this
      rw [ht_eq]
      fin_cases c <;> simp [bad]
  . rw [Finset.disjoint_left]
    intro x hxU hxV
    rcases Finset.mem_image.mp hxV with ⟨v, hv, rfl⟩
    apply ht_not_bad
    refine Finset.mem_union_left _ ?_
    refine Finset.mem_image.mpr ⟨(v + t, v), Finset.mem_product.mpr ⟨hxU, hv⟩, ?_⟩
    simp
lemma _n7 {b : ℝ} (hb : 0 <= b) (m : ℕ) :
    polygonSum (m + 1) b <= walkSum m b := by
  unfold polygonSum walkSum
  have hp := _f8 (m + 1)
  have hw := _g9 m
  rw [finsum_mem_eq_finite_toFinset_sum _ hp, finsum_mem_eq_finite_toFinset_sum _ hw]
  calc ∑ w ∈ hp.toFinset, Real.exp (b * (polygonContacts w : ℝ))
      <= ∑ w ∈ hp.toFinset, Real.exp (b * (walkContacts w : ℝ)) := by
        refine Finset.sum_le_sum fun w hwm => ?_
        have hwp : w ∈ polygons (m + 1) := hp.mem_toFinset.mp hwm
        have hww : w ∈ walks m := _n5 hwp
        apply Real.exp_le_exp.mpr
        refine mul_le_mul_of_nonneg_left ?_ hb
        norm_cast
        have h1 := _l2 hwp
        have h2 := _r3 hww
        omega
    _ <= ∑ w ∈ hw.toFinset, Real.exp (b * (walkContacts w : ℝ)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (Real.exp_pos _).le)
        intro w hwm
        exact hw.mem_toFinset.mpr (_n5 (hp.mem_toFinset.mp hwm))
lemma _o4 {b : ℝ} (hb : 0 <= b) (n : ℕ) :
    walkSum (n + 1) b <= 6 * Real.exp (6 * b) * walkSum n b := by
  unfold walkSum
  have h1 := _g9 (n + 1)
  have h0 := _g9 n
  rw [finsum_mem_eq_finite_toFinset_sum _ h1, finsum_mem_eq_finite_toFinset_sum _ h0]
  let trunc : (Fin (n + 2) -> Pt) -> (Fin (n + 1) -> Pt) := fun w i => w i.castSucc
  have htrunc_mem : ∀ w ∈ h1.toFinset, trunc w ∈ h0.toFinset := by
    intro w hw
    rcases h1.mem_toFinset.mp hw with ⟨hw0, hinj, hadj⟩
    refine h0.mem_toFinset.mpr ⟨hw0, fun i j hij => Fin.castSucc_injective _ (hinj hij), fun j => ?_⟩
    simpa [trunc] using hadj j.castSucc
  have hgroup : ∑ w ∈ h1.toFinset, Real.exp (b * (walkContacts w : ℝ)) =
      ∑ u ∈ h0.toFinset, ∑ w ∈ h1.toFinset.filter (fun w => trunc w = u),
        Real.exp (b * (walkContacts w : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to htrunc_mem]
  rw [hgroup, Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  have hfibre_card : (h1.toFinset.filter (fun w => trunc w = u)).card <= 6 := by
    let dirs : Finset Pt :=
      {_a9 0, -_a9 0, _a9 1, -_a9 1, _a9 2, -_a9 2}
    have hdirs_card : dirs.card <= 6 := by
      refine (Finset.card_insert_le _ _).trans ?_
      refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
      refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
      refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
      refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
      simp
    refine (Finset.card_le_card_of_injOn (fun w => w (Fin.last (n + 1)) - u (Fin.last n)) ?_ ?_).trans hdirs_card
    . intro w hw
      simp only [Finset.mem_coe, Finset.mem_filter] at hw
      have hww := h1.mem_toFinset.mp hw.1
      have hlast_adj := hww.2.2 (Fin.last n)
      have hcs : (Fin.last n).castSucc = Fin.castSucc (Fin.last n) := rfl
      have hprev : w (Fin.last n).castSucc = u (Fin.last n) := by
        simpa [trunc] using congrFun hw.2 (Fin.last n)
      rw [hprev] at hlast_adj
      rcases (_c8 _ _).mp hlast_adj with ⟨c, heq | heq⟩
      . have hdiff : w (Fin.last (n + 1)) - u (Fin.last n) = _a9 c := by
          have : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
          rw [← this, heq]; simp
        dsimp only
        rw [hdiff]; fin_cases c <;> simp [dirs]
      . have hdiff : w (Fin.last (n + 1)) - u (Fin.last n) = -_a9 c := by
          have : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
          rw [← this]
          exact eq_neg_of_add_eq_zero_left (by
            calc w (Fin.last n).succ - u (Fin.last n) + _a9 c
                = w (Fin.last n).succ + _a9 c - u (Fin.last n) := by abel
              _ = 0 := by rw [← heq, sub_self])
        dsimp only
        rw [hdiff]; fin_cases c <;> simp [dirs]
    . intro w1 hw1 w2 hw2 hdiff
      simp only [Finset.mem_coe, Finset.mem_filter] at hw1 hw2
      ext i k
      refine Fin.lastCases ?_ (fun j => ?_) i
      . have hlast : w1 (Fin.last (n + 1)) = w2 (Fin.last (n + 1)) :=
          sub_left_injective hdiff
        exact congrFun hlast k
      . have h1j := congrFun hw1.2 j
        have h2j := congrFun hw2.2 j
        simp only [trunc] at h1j h2j
        rw [h1j, h2j]
  have hterm_le : ∀ w ∈ h1.toFinset.filter (fun w => trunc w = u),
      Real.exp (b * (walkContacts w : ℝ)) <= Real.exp (6 * b) * Real.exp (b * (walkContacts u : ℝ)) := by
    intro w hw
    simp only [Finset.mem_filter] at hw
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hcont : walkContacts w <= walkContacts u + 6 := by
      unfold walkContacts
      let A := Finset.univ.filter fun p : Fin (n + 2) × Fin (n + 2) =>
        p.1.val + 1 < p.2.val /\ Adjacent (w p.1) (w p.2)
      let A1 := A.filter fun p => p.2 ≠ Fin.last (n + 1)
      let A2 := A.filter fun p => p.2 = Fin.last (n + 1)
      have hA : A.card = A1.card + A2.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
        congr 1; ext p; simp [A1, A2]; tauto
      have hA1 : A1.card <= (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) =>
          p.1.val + 1 < p.2.val /\ Adjacent (u p.1) (u p.2)).card := by
        refine Finset.card_le_card_of_injOn
          (fun p : Fin (n + 2) × Fin (n + 2) =>
            ((⟨if p.1.val < n + 1 then p.1.val else 0, by split_ifs <;> omega⟩ : Fin (n + 1)),
             (⟨if p.2.val < n + 1 then p.2.val else 0, by split_ifs <;> omega⟩ : Fin (n + 1)))) ?_ ?_
        . intro p hp
          simp only [Finset.mem_coe, A1, A, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          have hp2 : p.2.val < n + 1 := by
            have := p.2.isLt
            have hne : p.2.val ≠ n + 1 := fun h => hp.2 (Fin.ext h)
            omega
          have hp1 : p.1.val < n + 1 := by omega
          simp only [hp1, hp2, ↓reduceIte]
          have h1u : u ⟨p.1.val, hp1⟩ = w p.1 := by
            have := congrFun hw.2 ⟨p.1.val, hp1⟩
            simpa [trunc] using this.symm
          have h2u : u ⟨p.2.val, hp2⟩ = w p.2 := by
            have := congrFun hw.2 ⟨p.2.val, hp2⟩
            simpa [trunc] using this.symm
          rw [h1u, h2u]
          exact hp.1
        . intro p1 hp1 p2 hp2 heq
          simp only [Finset.mem_coe, A1, A, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
          have h1lt2 : p1.2.val < n + 1 := by
            have := p1.2.isLt
            have hne : p1.2.val ≠ n + 1 := fun h => hp1.2 (Fin.ext h)
            omega
          have h1lt1 : p1.1.val < n + 1 := by omega
          have h2lt2 : p2.2.val < n + 1 := by
            have := p2.2.isLt
            have hne : p2.2.val ≠ n + 1 := fun h => hp2.2 (Fin.ext h)
            omega
          have h2lt1 : p2.1.val < n + 1 := by omega
          simp only [h1lt1, h1lt2, h2lt1, h2lt2, ↓reduceIte, Prod.mk.injEq, Fin.mk.injEq] at heq
          exact Prod.ext (Fin.ext heq.1) (Fin.ext heq.2)
      have hA2 : A2.card <= 6 := by
        let dirs : Finset Pt :=
          {_a9 0, -_a9 0, _a9 1, -_a9 1, _a9 2, -_a9 2}
        have hdirs_card : dirs.card <= 6 := by
          refine (Finset.card_insert_le _ _).trans ?_
          refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
          refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
          refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
          refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
          simp
        refine (Finset.card_le_card_of_injOn (fun p => w p.1 - w (Fin.last (n + 1))) ?_ ?_).trans hdirs_card
        . intro p hp
          simp only [Finset.mem_coe, A2, A, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have ha := hp.1.2
          rw [hp.2] at ha
          rcases (_c8 _ _).mp (_a4 ha) with ⟨c, heq | heq⟩
          . have hdiff : w p.1 - w (Fin.last (n + 1)) = _a9 c := by rw [heq]; simp
            dsimp only; rw [hdiff]; fin_cases c <;> simp [dirs]
          . have hdiff : w p.1 - w (Fin.last (n + 1)) = -_a9 c := by
              exact eq_neg_of_add_eq_zero_left (by
                calc w p.1 - w (Fin.last (n + 1)) + _a9 c
                    = w p.1 + _a9 c - w (Fin.last (n + 1)) := by abel
                  _ = 0 := by rw [← heq, sub_self])
            dsimp only; rw [hdiff]; fin_cases c <;> simp [dirs]
        . intro p1 hp1 p2 hp2 heq
          simp only [Finset.mem_coe, A2, A, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
          have hinj := (h1.mem_toFinset.mp hw.1).2.1
          exact Prod.ext (hinj (sub_left_injective heq)) (hp1.2.trans hp2.2.symm)
      change A.card <= _
      omega
    have hcont_r : (walkContacts w : ℝ) <= (walkContacts u : ℝ) + 6 := by exact_mod_cast hcont
    nlinarith
  calc ∑ w ∈ h1.toFinset.filter (fun w => trunc w = u), Real.exp (b * (walkContacts w : ℝ))
      <= ∑ _w ∈ h1.toFinset.filter (fun w => trunc w = u),
          (Real.exp (6 * b) * Real.exp (b * (walkContacts u : ℝ))) := Finset.sum_le_sum hterm_le
    _ = ((h1.toFinset.filter (fun w => trunc w = u)).card : ℝ) *
          (Real.exp (6 * b) * Real.exp (b * (walkContacts u : ℝ))) := by simp
    _ <= 6 * (Real.exp (6 * b) * Real.exp (b * (walkContacts u : ℝ))) := by
          gcongr
          exact_mod_cast hfibre_card
    _ = 6 * Real.exp (6 * b) * Real.exp (b * (walkContacts u : ℝ)) := by ring
lemma _u4 {b : ℝ} (hb : 0 <= b) (n : ℕ) :
    walkSum n b <= (6 * Real.exp (6 * b)) ^ n := by
  induction n with
  | zero =>
    unfold walkSum
    have h0 := _g9 0
    rw [finsum_mem_eq_finite_toFinset_sum _ h0]
    have hcard : h0.toFinset = {fun _ => 0} := by
      ext w
      rw [Set.Finite.mem_toFinset, Finset.mem_singleton]
      constructor
      . intro hw; ext i k; fin_cases i; exact congrFun hw.1 k
      . rintro rfl; refine ⟨rfl, fun i j _ => Fin.ext (by omega), fun j => Fin.elim0 j⟩
    rw [hcard, Finset.sum_singleton]
    have hc0 : walkContacts (fun _ : Fin 1 => (0 : Pt)) = 0 := by
      unfold walkContacts
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
      intro p _; omega
    rw [hc0]; simp
  | succ n ih =>
    calc walkSum (n + 1) b
        <= 6 * Real.exp (6 * b) * walkSum n b := _o4 hb n
      _ <= 6 * Real.exp (6 * b) * (6 * Real.exp (6 * b)) ^ n := by gcongr
      _ = (6 * Real.exp (6 * b)) ^ (n + 1) := by ring
lemma _w1 {b : ℝ} (hb : 0 <= b) (n k : ℕ) :
    walkSum (n + k) b <= (6 * Real.exp (6 * b)) ^ k * walkSum n b := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc walkSum (n + (k + 1)) b
        = walkSum ((n + k) + 1) b := by ring_nf
      _ <= 6 * Real.exp (6 * b) * walkSum (n + k) b := _o4 hb (n + k)
      _ <= 6 * Real.exp (6 * b) * ((6 * Real.exp (6 * b)) ^ k * walkSum n b) := by gcongr
      _ = (6 * Real.exp (6 * b)) ^ (k + 1) * walkSum n b := by ring
lemma _r1 {u : ℕ -> ℝ}
    (hsub : ∀ j k, 2 <= j -> 2 <= k -> u (j + k) <= u j + u k)
    {m r : ℕ} (hm : 2 <= m) (hr : 2 <= r) :
    ∀ q : ℕ, u (q * m + r) <= q * u m + u r := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : (q + 1) * m + r = m + (q * m + r) := by ring
    rw [h1]
    have h2 := hsub m (q * m + r) hm (by omega)
    push_cast
    linarith
lemma _u0 {u : ℕ -> ℝ}
    (hsub : ∀ j k, 2 <= j -> 2 <= k -> u (j + k) <= u j + u k)
    (hbdd : ∃ M : ℝ, ∀ k, 2 <= k -> M <= u k / (k : ℝ)) :
    ∃ L : ℝ, Tendsto (fun k : ℕ => u k / (k : ℝ)) atTop (𝓝 L) := by
  let S : Set ℝ := (fun k : ℕ => u k / (k : ℝ)) '' Set.Ici 2
  have hne : S.Nonempty := ⟨u 2 / 2, 2, Set.mem_Ici.mpr le_rfl, by norm_num⟩
  have hbb : BddBelow S := by
    rcases hbdd with ⟨M, hM⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    exact hM k hk
  let L := sInf S
  refine ⟨L, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  have hlt : ∃ y ∈ S, y < L + ε / 2 := exists_lt_of_csInf_lt hne (by linarith)
  rcases hlt with ⟨_, ⟨m, hm, rfl⟩, hm_lt⟩
  let Rset : Finset ℕ := Finset.Ico (m + 2) (2 * m + 2)
  let B : ℝ := ∑ r ∈ Rset, |u r| + |u m| + 1
  have hB_pos : 0 < B := by
    have : 0 <= ∑ r ∈ Rset, |u r| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have : 0 <= |u m| := abs_nonneg _
    linarith
  let C : ℝ := (2 * m + 2 : ℝ) * |u m / (m : ℝ)| + B
  have hC_pos : 0 < C := by positivity
  obtain ⟨K0, hK0⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨max (2 * m + 2) (K0 + 1), fun k hk => ?_⟩
  have hm_ge2 : 2 <= m := hm
  have hk2 : 2 <= k := by omega
  have hL_le : L <= u k / (k : ℝ) := csInf_le hbb ⟨k, hk2, rfl⟩
  have hk_ge : 2 * m + 2 <= k := le_trans (le_max_left _ _) hk
  have hk_gt : (K0 : ℝ) < (k : ℝ) := by
    have : K0 + 1 <= k := le_trans (le_max_right _ _) hk
    exact_mod_cast (by omega : K0 < k)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let q : ℕ := (k - (m + 2)) / m
  let r : ℕ := (k - (m + 2)) % m + (m + 2)
  have hr_ge : 2 <= r := by omega
  have hr_mem : r ∈ Rset := by
    simp only [Rset, Finset.mem_Ico]
    have := Nat.mod_lt (k - (m + 2)) (by omega : 0 < m)
    omega
  have hk_eq : k = q * m + r := by
    have hdiv := Nat.div_add_mod (k - (m + 2)) m
    have hmul : m * q + (k - (m + 2)) % m = k - (m + 2) := hdiv
    have : q * m = m * q := Nat.mul_comm q m
    omega
  have hub : u k <= (q : ℝ) * u m + u r := by
    rw [hk_eq]
    exact _r1 hsub hm hr_ge q
  have hur_le : u r <= B := by
    have h1 : u r <= |u r| := le_abs_self _
    have h2 : |u r| <= ∑ j ∈ Rset, |u j| := Finset.single_le_sum (f := fun j => |u j|) (fun _ _ => abs_nonneg _) hr_mem
    have h3 : 0 <= |u m| := abs_nonneg _
    linarith
  have hqm_eq : (q : ℝ) * (m : ℝ) = (k : ℝ) - (r : ℝ) := by
    have : (k : ℝ) = (q : ℝ) * (m : ℝ) + (r : ℝ) := by exact_mod_cast hk_eq
    linarith
  have hstep1 : (q : ℝ) * u m = ((k : ℝ) - (r : ℝ)) * (u m / (m : ℝ)) := by
    rw [← hqm_eq]
    field_simp [hm_pos.ne']
  have hdiv_le : u k / (k : ℝ) <= u m / (m : ℝ) + C / (k : ℝ) := by
    rw [div_le_iff₀ hk_pos]
    have hr_le : (r : ℝ) <= (2 * m + 2 : ℝ) := by
      have := (Finset.mem_Ico.mp hr_mem).2
      exact_mod_cast this.le
    have hr_nonneg : (0 : ℝ) <= (r : ℝ) := Nat.cast_nonneg r
    have hneg : -(r : ℝ) * (u m / (m : ℝ)) <= (2 * m + 2 : ℝ) * |u m / (m : ℝ)| := by
      calc -(r : ℝ) * (u m / (m : ℝ))
          <= |-(r : ℝ) * (u m / (m : ℝ))| := le_abs_self _
        _ = (r : ℝ) * |u m / (m : ℝ)| := by rw [abs_mul, abs_neg, abs_of_nonneg hr_nonneg]
        _ <= (2 * m + 2 : ℝ) * |u m / (m : ℝ)| := by gcongr
    have : (u m / (m : ℝ) + C / (k : ℝ)) * (k : ℝ) = (k : ℝ) * (u m / (m : ℝ)) + C := by
      field_simp [hk_pos.ne']
    rw [this]
    dsimp only [C]
    linarith
  have hCk : C / (k : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hk_pos]
    have h1 : 2 * C / ε < (k : ℝ) := lt_trans hK0 hk_gt
    have h2 : 2 * C < (k : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith
def _p7 (b : ℝ) : Prop :=
  ∀ j k : ℕ, 2 <= j -> 2 <= k →
    polygonSum (2 * j) b * polygonSum (2 * k) b <= 8 * (k : ℝ) * polygonSum (2 * (j + k)) b
def _u3 (b : ℝ) : Prop :=
  ∃ g : ℕ -> ℕ, Tendsto (fun n : ℕ => (g n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
    ∃ N0 : ℕ, ∀ n ≥ N0, ∀ v : Pt,
      (∑ w ∈ (_g9 n).toFinset.filter (fun w => w (Fin.last n) = v),
          Real.exp (b * (walkContacts w : ℝ))) ^ 2 ≤
        (2 : ℝ) ^ (g n) * Real.exp (b * (g n : ℝ)) *
          ∑ k ∈ Finset.Icc (n - g n) (n + g n), polygonSum (2 * k) b
lemma _o7 {b : ℝ} (hb : 0 <= b) (hC : _p7 b) :
    Tendsto (fun k : ℕ => Real.log (polygonSum (2 * k) b) / (2 * (k : ℝ)))
      atTop (𝓝 (freeEnergy b)) := by
  let u : ℕ -> ℝ := fun k => -Real.log (polygonSum (2 * k) b / (32 * (k : ℝ)))
  have hsub : ∀ j k, 2 <= j -> 2 <= k -> u (j + k) <= u j + u k := by
    intro j k hj hk
    have hPjk : polygonSum (2 * j) b * polygonSum (2 * k) b ≤
        8 * ((min j k : ℕ) : ℝ) * polygonSum (2 * (j + k)) b := by
      rcases le_total j k with hjk | hkj
      . have h1 := hC k j hk hj
        rw [mul_comm (polygonSum (2 * k) b), Nat.add_comm k j] at h1
        rw [min_eq_left hjk]
        exact h1
      . rw [min_eq_right hkj]
        exact hC j k hj hk
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hjk_pos : (0 : ℝ) < ((j + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j + k)
    have hmin : ((min j k : ℕ) : ℝ) * ((j + k : ℕ) : ℝ) <= 4 * (j : ℝ) * (k : ℝ) := by
      rw [Nat.cast_min, Nat.cast_add]
      rcases le_total (j : ℝ) (k : ℝ) with h | h
      . rw [min_eq_left h]; nlinarith
      . rw [min_eq_right h]; nlinarith
    have hmult : (polygonSum (2 * j) b / (32 * (j : ℝ))) *
        (polygonSum (2 * k) b / (32 * (k : ℝ))) ≤
        polygonSum (2 * (j + k)) b / (32 * ((j + k : ℕ) : ℝ)) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      have hP_nonneg : 0 <= polygonSum (2 * (j + k)) b := (_h0 (by omega) b).le
      calc polygonSum (2 * j) b * polygonSum (2 * k) b * (32 * ((j + k : ℕ) : ℝ))
          <= 8 * ((min j k : ℕ) : ℝ) * polygonSum (2 * (j + k)) b * (32 * ((j + k : ℕ) : ℝ)) := by
              gcongr
        _ = 256 * (((min j k : ℕ) : ℝ) * ((j + k : ℕ) : ℝ)) * polygonSum (2 * (j + k)) b := by ring
        _ <= 256 * (4 * (j : ℝ) * (k : ℝ)) * polygonSum (2 * (j + k)) b := by gcongr
        _ = polygonSum (2 * (j + k)) b * (32 * (j : ℝ) * (32 * (k : ℝ))) := by ring
    have hpos_j : 0 < polygonSum (2 * j) b / (32 * (j : ℝ)) :=
      div_pos (_h0 hj b) (by positivity)
    have hpos_k : 0 < polygonSum (2 * k) b / (32 * (k : ℝ)) :=
      div_pos (_h0 hk b) (by positivity)
    have hlog := Real.log_le_log (mul_pos hpos_j hpos_k) hmult
    rw [Real.log_mul hpos_j.ne' hpos_k.ne'] at hlog
    dsimp only [u]
    linarith
  have hbdd : ∃ M : ℝ, ∀ k, 2 <= k -> M <= u k / (k : ℝ) := by
    refine ⟨-2 * Real.log (6 * Real.exp (6 * b)), fun k hk => ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hP_le : polygonSum (2 * k) b <= (6 * Real.exp (6 * b)) ^ (2 * k) := by
      have h1 := _n7 hb (2 * k - 1)
      have h2k : 2 * k - 1 + 1 = 2 * k := by omega
      rw [h2k] at h1
      have h2 := _u4 hb (2 * k - 1)
      have hbase : 1 <= 6 * Real.exp (6 * b) := by
        have : 1 <= Real.exp (6 * b) := Real.one_le_exp (by linarith)
        linarith
      calc polygonSum (2 * k) b
          <= (6 * Real.exp (6 * b)) ^ (2 * k - 1) := h1.trans h2
        _ <= (6 * Real.exp (6 * b)) ^ (2 * k) := pow_le_pow_right₀ hbase (by omega)
    have hdiv_le : polygonSum (2 * k) b / (32 * (k : ℝ)) <= (6 * Real.exp (6 * b)) ^ (2 * k) := by
      refine (div_le_self (_h0 hk b).le ?_).trans hP_le
      have : (2 : ℝ) <= (k : ℝ) := by exact_mod_cast hk
      linarith
    have hlog := Real.log_le_log (div_pos (_h0 hk b) (by positivity)) hdiv_le
    rw [Real.log_pow] at hlog
    dsimp only [u]
    rw [le_div_iff₀ hk_pos]
    push_cast at hlog
    nlinarith
  obtain ⟨L, hL⟩ := _u0 hsub hbdd
  have hlog_div : Tendsto (fun k : ℕ => Real.log (32 * (k : ℝ)) / (k : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun k : ℕ => (32 : ℝ) * (k : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun k : ℕ => (32 : ℝ) * (Real.log (32 * (k : ℝ)) / (32 * (k : ℝ)))) atTop (𝓝 0) := by
      simpa using (h1.comp h2).const_mul 32
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    field_simp [hk_ne]
  have hconv : Tendsto (fun k : ℕ => Real.log (polygonSum (2 * k) b) / (2 * (k : ℝ)))
      atTop (𝓝 (-L / 2)) := by
    have hcomb : Tendsto (fun k : ℕ => (-(u k / (k : ℝ)) + Real.log (32 * (k : ℝ)) / (k : ℝ)) / 2)
        atTop (𝓝 ((-L + 0) / 2)) := ((hL.neg).add hlog_div).div_const 2
    rw [add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hP_pos := _h0 hk b
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    dsimp only [u]
    rw [Real.log_div hP_pos.ne' (by positivity)]
    ring
  have hlim : freeEnergy b = -L / 2 := hconv.limUnder_eq
  rw [hlim]
  exact hconv
lemma main_of_concat_and_pair {b : ℝ} (hb : 0 < b)
    (hC : _p7 b) (hP : _u3 b) :
    Tendsto (fun n : ℕ => Real.log (walkSum n b) / (n : ℝ)) atTop (𝓝 (freeEnergy b)) := by
  have hb0 : 0 <= b := hb.le
  have hF := _o7 hb0 hC
  let F := freeEnergy b
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlower : ∀ᶠ n : ℕ in atTop, F - ε < Real.log (walkSum n b) / (n : ℝ) := by
    have hF_ev := (Metric.tendsto_atTop.mp hF (ε / 3) (by linarith))
    rcases hF_ev with ⟨K1, hK1⟩
    let M0 := Real.log (6 * Real.exp (6 * b))
    have hM0_pos : 0 < 6 * Real.exp (6 * b) := by positivity
    obtain ⟨N1, hN1⟩ := exists_nat_gt ((2 * |F| + 2 * ε / 3 + |M0| + 1) / (ε / 3))
    refine Filter.eventually_atTop.mpr ⟨max (2 * K1 + 6) (N1 + 6), fun n hn => ?_⟩
    let k : ℕ := n / 2 + 1
    have hk_ge : K1 <= k := by omega
    have hk2 : 2 <= k := by omega
    have hFk := hK1 k hk_ge
    rw [Real.dist_eq, abs_lt] at hFk
    have h2k_le : 2 * k - 1 <= n + 1 := by omega
    have h2k_ge : n <= 2 * k - 1 := by omega
    have hstep : polygonSum (2 * k) b <= (6 * Real.exp (6 * b)) * walkSum n b := by
      have h1 := _n7 hb0 (2 * k - 1)
      have h2k : 2 * k - 1 + 1 = 2 * k := by omega
      rw [h2k] at h1
      by_cases he : 2 * k - 1 = n
      . rw [he] at h1
        have hge1 : 1 <= 6 * Real.exp (6 * b) := by
          have : 1 <= Real.exp (6 * b) := Real.one_le_exp (by linarith)
          linarith
        calc polygonSum (2 * k) b <= walkSum n b := h1
          _ <= (6 * Real.exp (6 * b)) * walkSum n b := le_mul_of_one_le_left (_r0 n b).le hge1
      . have heq : 2 * k - 1 = n + 1 := by omega
        rw [heq] at h1
        exact h1.trans (_o4 hb0 n)
    have hlog := Real.log_le_log (_h0 hk2 b) hstep
    rw [Real.log_mul hM0_pos.ne' (_r0 n b).ne'] at hlog
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k)
    have hlogP_lb : (F - ε / 3) * (2 * (k : ℝ)) < Real.log (polygonSum (2 * k) b) := by
      have h1 : F - ε / 3 < Real.log (polygonSum (2 * k) b) / (2 * (k : ℝ)) := by
        dsimp only [F]; linarith [hFk.1]
      exact (lt_div_iff₀ h2k_pos).mp h1
    have h2k_diff : (2 * (k : ℝ)) - (n : ℝ) <= 2 := by
      have : 2 * k <= n + 2 := by omega
      have h1 : (2 * (k : ℝ)) <= (n : ℝ) + 2 := by exact_mod_cast this
      linarith
    have h2k_ge_n : (n : ℝ) <= 2 * (k : ℝ) := by exact_mod_cast (by omega : n <= 2 * k)
    have hN1_lt : (2 * |F| + 2 * ε / 3 + |M0| + 1) / (ε / 3) < (n : ℝ) :=
      lt_of_lt_of_le hN1 (by exact_mod_cast (by omega : N1 <= n))
    have hsmall : (2 * |F| + 2 * ε / 3 + |M0| + 1) / (n : ℝ) < ε / 3 := by
      rw [div_lt_iff₀ hn_pos]
      have := (div_lt_iff₀ (by linarith : 0 < ε / 3)).mp hN1_lt
      linarith
    have hF_diff : (F - ε / 3) * (n : ℝ) - (2 * |F| + 2 * ε / 3) <= (F - ε / 3) * (2 * (k : ℝ)) := by
      have h1 : -|F| <= F := neg_abs_le F
      have h2 : F <= |F| := le_abs_self F
      nlinarith
    have hM0_le : M0 <= |M0| := le_abs_self M0
    have hlogW : (F - ε / 3) * (n : ℝ) - (2 * |F| + 2 * ε / 3 + |M0| + 1) < Real.log (walkSum n b) := by
      linarith
    rw [lt_div_iff₀ hn_pos]
    have hsmall' : 2 * |F| + 2 * ε / 3 + |M0| + 1 < (ε / 3) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hsmall
    nlinarith
  have hupper : ∀ᶠ n : ℕ in atTop, Real.log (walkSum n b) / (n : ℝ) < F + ε := by
    rcases hP with ⟨g, hg, N0, hPair⟩
    have hF_ev := Metric.tendsto_atTop.mp hF (ε / 6) (by linarith)
    rcases hF_ev with ⟨K1, hK1⟩
    let A : ℝ := Real.log 2 + b + |F| + ε / 6 + 1
    have hA_pos : 0 < A := by
      have : 0 < Real.log 2 := Real.log_pos one_lt_two
      have : 0 <= |F| := abs_nonneg F
      dsimp only [A]
      linarith
    let δ : ℝ := min (1 / 4) (ε / (6 * A))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hg_ev := Metric.tendsto_atTop.mp hg δ hδ_pos
    rcases hg_ev with ⟨N2, hN2⟩
    have hlogn : Tendsto (fun n : ℕ => (7 * Real.log (2 * (n : ℝ) + 1)) / (2 * (n : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h2 : Tendsto (fun n : ℕ => 2 * (n : ℝ) + 1) atTop atTop :=
        (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
      have h3 : Tendsto (fun n : ℕ => 14 * (Real.log (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using (h1.comp h2).const_mul 14
      refine squeeze_zero' ?_ ?_ h3
      . filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hlog_nn : 0 <= Real.log (2 * (n : ℝ) + 1) := Real.log_nonneg (by linarith)
        positivity
      . filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hlog_nn : 0 <= Real.log (2 * (n : ℝ) + 1) := Real.log_nonneg (by linarith)
        have h1n : (2 * (n : ℝ) + 1) <= 4 * (n : ℝ) := by
          have : (1 : ℝ) <= (n : ℝ) := by exact_mod_cast hn
          linarith
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
    rcases Metric.tendsto_atTop.mp hlogn (ε / 6) (by linarith) with ⟨N3, hN3⟩
    refine Filter.eventually_atTop.mpr ⟨max (max N0 N2) (max N3 (4 * K1 + 16)), fun n hn => ?_⟩
    have hnN0 : N0 <= n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hnN2 : N2 <= n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hnN3 : N3 <= n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hnK : 4 * K1 + 16 <= n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hgn_lt : (g n : ℝ) / (n : ℝ) < δ := by
      have := hN2 n hnN2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this
    have hgn_le_quarter : (g n : ℝ) <= (n : ℝ) / 4 := by
      have h1 : (g n : ℝ) / (n : ℝ) < 1 / 4 := lt_of_lt_of_le hgn_lt (min_le_left _ _)
      have := (div_lt_iff₀ hn_pos).mp h1
      linarith
    have hgn_nat : 4 * g n <= n := by
      have : (4 * g n : ℝ) <= (n : ℝ) := by linarith
      exact_mod_cast this
    have hfin := _g9 n
    have hwalk_eq : walkSum n b = ∑ v ∈ _m6 n,
        ∑ w ∈ hfin.toFinset.filter (fun w => w (Fin.last n) = v),
          Real.exp (b * (walkContacts w : ℝ)) := by
      unfold walkSum
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
      symm
      refine Finset.sum_fiberwise_of_maps_to (g := fun w : Fin (n + 1) -> Pt => w (Fin.last n)) ?_ _
      intro w hw
      rw [_o3]
      intro k
      have := _j8 (hfin.mem_toFinset.mp hw) (Fin.last n) k
      simpa using this
    have hCS : (walkSum n b) ^ 2 <= ((_m6 n).card : ℝ) *
        ∑ v ∈ _m6 n, (∑ w ∈ hfin.toFinset.filter (fun w => w (Fin.last n) = v),
          Real.exp (b * (walkContacts w : ℝ))) ^ 2 := by
      rw [hwalk_eq]
      exact sq_sum_le_card_mul_sum_sq
    let S_poly := ∑ k ∈ Finset.Icc (n - g n) (n + g n), polygonSum (2 * k) b
    have hsq_le : (walkSum n b) ^ 2 <= ((_m6 n).card : ℝ) ^ 2 *
        ((2 : ℝ) ^ (g n) * Real.exp (b * (g n : ℝ)) * S_poly) := by
      calc (walkSum n b) ^ 2
          <= ((_m6 n).card : ℝ) * ∑ _v ∈ _m6 n,
              ((2 : ℝ) ^ (g n) * Real.exp (b * (g n : ℝ)) * S_poly) :=
              hCS.trans (mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun v _ => hPair n hnN0 v) (Nat.cast_nonneg _))
        _ = ((_m6 n).card : ℝ) ^ 2 * ((2 : ℝ) ^ (g n) * Real.exp (b * (g n : ℝ)) * S_poly) := by
              simp [sq]; ring
    have hSpoly_le : S_poly <= ((2 * g n + 1 : ℕ) : ℝ) *
        Real.exp ((F + ε / 6) * (2 * ((n + g n : ℕ) : ℝ))) := by
      have hterm : ∀ k ∈ Finset.Icc (n - g n) (n + g n),
          polygonSum (2 * k) b <= Real.exp ((F + ε / 6) * (2 * ((n + g n : ℕ) : ℝ))) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hkK : K1 <= k := by omega
        have hk2 : 2 <= k := by omega
        have hFk := hK1 k hkK
        rw [Real.dist_eq, abs_lt] at hFk
        have hk_pos : (0 : ℝ) < 2 * (k : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k)
        have hlogk : Real.log (polygonSum (2 * k) b) < (F + ε / 6) * (2 * (k : ℝ)) := by
          have h1 : Real.log (polygonSum (2 * k) b) / (2 * (k : ℝ)) < F + ε / 6 := by
            dsimp only [F]; linarith [hFk.2]
          exact (div_lt_iff₀ hk_pos).mp h1
        have hPk : polygonSum (2 * k) b < Real.exp ((F + ε / 6) * (2 * (k : ℝ))) := by
          rw [← Real.exp_log (_h0 hk2 b)]
          exact Real.exp_lt_exp.mpr hlogk
        refine hPk.le.trans (Real.exp_le_exp.mpr ?_)
        have hF_nonneg : 0 <= F := by
          refine ge_of_tendsto hF ?_
          filter_upwards [eventually_ge_atTop 2] with m hm
          have hP1 : 1 <= polygonSum (2 * m) b := by
            unfold polygonSum
            have hfinm := _f8 (2 * m)
            rw [finsum_mem_eq_finite_toFinset_sum _ hfinm]
            have hmem := hfinm.mem_toFinset.mpr (_q1 hm)
            calc (1 : ℝ) <= Real.exp (b * (polygonContacts (_h7 m) : ℝ)) :=
                  Real.one_le_exp (by positivity)
              _ <= ∑ w ∈ hfinm.toFinset, Real.exp (b * (polygonContacts w : ℝ)) :=
                  Finset.single_le_sum (f := fun w => Real.exp (b * (polygonContacts w : ℝ)))
                    (fun _ _ => (Real.exp_pos _).le) hmem
          exact div_nonneg (Real.log_nonneg hP1) (by positivity)
        have hk_le : (k : ℝ) <= ((n + g n : ℕ) : ℝ) := by exact_mod_cast hk.2
        nlinarith
      calc S_poly
          <= ∑ _k ∈ Finset.Icc (n - g n) (n + g n),
              Real.exp ((F + ε / 6) * (2 * ((n + g n : ℕ) : ℝ))) := Finset.sum_le_sum hterm
        _ = ((Finset.Icc (n - g n) (n + g n)).card : ℝ) *
              Real.exp ((F + ε / 6) * (2 * ((n + g n : ℕ) : ℝ))) := by simp
        _ <= ((2 * g n + 1 : ℕ) : ℝ) *
              Real.exp ((F + ε / 6) * (2 * ((n + g n : ℕ) : ℝ))) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              rw [Nat.card_Icc]
              exact_mod_cast (by omega : n + g n + 1 - (n - g n) <= 2 * g n + 1)
    have h2g_le : ((2 * g n + 1 : ℕ) : ℝ) <= (2 * (n : ℝ) + 1) := by
      have : 2 * g n + 1 <= 2 * n + 1 := by omega
      exact_mod_cast this
    have hcard_box : ((_m6 n).card : ℝ) = (2 * (n : ℝ) + 1) ^ 3 := by
      rw [_p6]; push_cast; rfl
    have htotal : (walkSum n b) ^ 2 <= (2 * (n : ℝ) + 1) ^ 7 *
        (2 : ℝ) ^ (g n) * Real.exp (b * (g n : ℝ)) *
        Real.exp ((F + ε / 6) * (2 * ((n + g n : ℕ) : ℝ))) := by
      have h1 := hsq_le.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hSpoly_le (by positivity)) (by positivity))
      rw [hcard_box] at h1
      have hstep_box : ((2 * (n : ℝ) + 1) ^ 3) ^ 2 *
          ((2 : ℝ) ^ (g n) * Real.exp (b * (g n : ℝ)) *
            (((2 * g n + 1 : ℕ) : ℝ) * Real.exp ((F + ε / 6) * (2 * ((n + g n : ℕ) : ℝ))))) ≤
          ((2 * (n : ℝ) + 1) ^ 3) ^ 2 *
          ((2 : ℝ) ^ (g n) * Real.exp (b * (g n : ℝ)) *
            ((2 * (n : ℝ) + 1) * Real.exp ((F + ε / 6) * (2 * ((n + g n : ℕ) : ℝ))))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h2g_le (Real.exp_pos _).le)
            (by positivity))
          (by positivity)
      calc (walkSum n b) ^ 2
          <= ((2 * (n : ℝ) + 1) ^ 3) ^ 2 *
              ((2 : ℝ) ^ (g n) * Real.exp (b * (g n : ℝ)) *
                (((2 * g n + 1 : ℕ) : ℝ) * Real.exp ((F + ε / 6) * (2 * ((n + g n : ℕ) : ℝ))))) := h1
        _ <= ((2 * (n : ℝ) + 1) ^ 3) ^ 2 *
              ((2 : ℝ) ^ (g n) * Real.exp (b * (g n : ℝ)) *
                ((2 * (n : ℝ) + 1) * Real.exp ((F + ε / 6) * (2 * ((n + g n : ℕ) : ℝ))))) := hstep_box
        _ = (2 * (n : ℝ) + 1) ^ 7 * (2 : ℝ) ^ (g n) * Real.exp (b * (g n : ℝ)) *
              Real.exp ((F + ε / 6) * (2 * ((n + g n : ℕ) : ℝ))) := by ring
    have hlog := Real.log_le_log (sq_pos_of_pos (_r0 n b)) htotal
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_exp, Real.log_exp] at hlog
    push_cast at hlog
    have hdiv_le : Real.log (walkSum n b) / (n : ℝ) ≤
        (7 * Real.log (2 * (n : ℝ) + 1)) / (2 * (n : ℝ)) +
        (Real.log 2 + b + 2 * (F + ε / 6)) * ((g n : ℝ) / (2 * (n : ℝ))) + (F + ε / 6) := by
      have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
      have : (2 : ℝ) * Real.log (walkSum n b) / (2 * (n : ℝ)) = Real.log (walkSum n b) / (n : ℝ) := by
        field_simp [hn_pos.ne']
      rw [← this, div_le_iff₀ h2n_pos]
      have hmul : ((7 * Real.log (2 * (n : ℝ) + 1)) / (2 * (n : ℝ)) +
          (Real.log 2 + b + 2 * (F + ε / 6)) * ((g n : ℝ) / (2 * (n : ℝ))) + (F + ε / 6)) * (2 * (n : ℝ)) =
          7 * Real.log (2 * (n : ℝ) + 1) + (g n : ℝ) * Real.log 2 + b * (g n : ℝ) +
          (F + ε / 6) * (2 * ((n : ℝ) + (g n : ℝ))) := by
        field_simp [hn_pos.ne']
        ring
      rw [hmul]
      exact hlog
    have hterm1 : (7 * Real.log (2 * (n : ℝ) + 1)) / (2 * (n : ℝ)) < ε / 6 := by
      have := hN3 n hnN3
      rw [Real.dist_eq, sub_zero, abs_lt] at this
      exact this.2
    have hterm2 : (Real.log 2 + b + 2 * (F + ε / 6)) * ((g n : ℝ) / (2 * (n : ℝ))) <= A * δ := by
      have hcoeff : (Real.log 2 + b + 2 * (F + ε / 6)) / 2 <= A := by
        have hF_le : F <= |F| := le_abs_self F
        have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
        dsimp only [A]
        linarith
      have hgn_nn : 0 <= (g n : ℝ) / (n : ℝ) := by positivity
      calc (Real.log 2 + b + 2 * (F + ε / 6)) * ((g n : ℝ) / (2 * (n : ℝ)))
          = ((Real.log 2 + b + 2 * (F + ε / 6)) / 2) * ((g n : ℝ) / (n : ℝ)) := by ring
        _ <= A * ((g n : ℝ) / (n : ℝ)) := by gcongr
        _ <= A * δ := by gcongr
    have hAδ : A * δ <= ε / 6 := by
      have h1 : δ <= ε / (6 * A) := min_le_right _ _
      calc A * δ <= A * (ε / (6 * A)) := by gcongr
        _ = ε / 6 := by field_simp [hA_pos.ne']
    linarith
  rcases Filter.eventually_atTop.mp (hlower.and hupper) with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have ⟨hl, hu⟩ := hN n hn
  constructor <;> linarith
end CollapsingWalks
namespace CollapsingWalks
open scoped Classical
def _s5 (p : Pt) : ℤ ×ₗ (ℤ ×ₗ ℤ) := toLex (p 0, toLex (p 1, p 2))
lemma _p0 {x y : Pt} (h : _s5 x <= _s5 y) : x 0 <= y 0 := by
  rw [_s5, _s5, Prod.Lex.le_iff] at h
  rcases h with hlt | ⟨heq, _⟩
  . exact le_of_lt hlt
  . exact le_of_eq heq
lemma _l4 {x y : Pt} (hadj : Adjacent x y) (hlt : y 0 < x 0) :
    y = x - _a9 0 := by
  rcases (_c8 x y).mp hadj with ⟨c, heq | heq⟩
  . exfalso
    have h0 := congrFun heq 0
    fin_cases c <;> simp [_a9] at h0 <;> omega
  . have hc0 : c = 0 := by
      have h0 := congrFun heq 0
      fin_cases c <;> simp [_a9] at h0 <;> try omega
      rfl
    subst hc0
    ext k
    have hk := congrFun heq k
    simp [Pi.add_apply, Pi.sub_apply] at hk ⊢
    omega
lemma _l5 {x y : Pt} (hadj : Adjacent x y) (hgt : x 0 < y 0) :
    y = x + _a9 0 := by
  rcases (_c8 x y).mp hadj with ⟨c, heq | heq⟩
  . have hc0 : c = 0 := by
      have h0 := congrFun heq 0
      fin_cases c <;> simp [_a9] at h0 <;> try omega
      rfl
    subst hc0
    exact heq
  . exfalso
    have h0 := congrFun heq 0
    fin_cases c <;> simp [_a9] at h0 <;> omega
lemma _u1 {n : ℕ} (hn : 4 <= n) {p : Fin n -> Pt} (hp : p ∈ polygons n) :
    ∃ a : Fin n, (∀ i : Fin n, p i 0 <= p a 0) /\ p (finRotate n a) 0 = p a 0 := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i1, _, hi1_max⟩ := Finset.exists_max_image Finset.univ (fun i => _s5 (p i)) hne
  have hmax0 : ∀ i : Fin n, p i 0 <= p i1 0 := fun i =>
    _p0 (hi1_max i (Finset.mem_univ i))
  let inext := finRotate n i1
  let iprev := (finRotate n).symm i1
  have hne_nb : inext ≠ iprev := by
    intro heq
    have h2 : finRotate n (finRotate n iprev) = iprev := by
      simp only [iprev, inext, Equiv.apply_symm_apply] at heq ⊢
      exact heq
    have hv := congrArg Fin.val h2
    rw [_b1, _b1] at hv
    by_cases h1 : iprev.val + 1 < n
    . rw [Nat.mod_eq_of_lt h1] at hv
      by_cases h2 : iprev.val + 1 + 1 < n
      . rw [Nat.mod_eq_of_lt h2] at hv; omega
      . have : iprev.val + 1 + 1 = n := by omega
        rw [this, Nat.mod_self] at hv; omega
    . have : iprev.val + 1 = n := by omega
      rw [this, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hadj_next : Adjacent (p i1) (p inext) := hp.2.2.2 i1
  have hrot_iprev : finRotate n iprev = i1 := Equiv.apply_symm_apply _ _
  have hadj_prev : Adjacent (p i1) (p iprev) := by
    have := hp.2.2.2 iprev
    rw [hrot_iprev] at this
    exact _a4 this
  by_cases h1 : p inext 0 = p i1 0
  . exact ⟨i1, hmax0, h1⟩
  . have hlt1 : p inext 0 < p i1 0 := lt_of_le_of_ne (hmax0 inext) h1
    by_cases h2 : p iprev 0 = p i1 0
    . refine ⟨iprev, fun i => by rw [h2]; exact hmax0 i, ?_⟩
      rw [hrot_iprev, h2]
    . exfalso
      have hlt2 : p iprev 0 < p i1 0 := lt_of_le_of_ne (hmax0 iprev) h2
      have heq1 := _l4 hadj_next hlt1
      have heq2 := _l4 hadj_prev hlt2
      exact hne_nb (hp.2.1 (heq1.trans heq2.symm))
lemma _u2 {n : ℕ} (hn : 4 <= n) {p : Fin n -> Pt} (hp : p ∈ polygons n) :
    ∃ b : Fin n, (∀ i : Fin n, p b 0 <= p i 0) /\ p (finRotate n b) 0 = p b 0 := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i2, _, hi2_min⟩ := Finset.exists_min_image Finset.univ (fun i => _s5 (p i)) hne
  have hmin0 : ∀ i : Fin n, p i2 0 <= p i 0 := fun i =>
    _p0 (hi2_min i (Finset.mem_univ i))
  let inext := finRotate n i2
  let iprev := (finRotate n).symm i2
  have hne_nb : inext ≠ iprev := by
    intro heq
    have h2 : finRotate n (finRotate n iprev) = iprev := by
      simp only [iprev, inext, Equiv.apply_symm_apply] at heq ⊢
      exact heq
    have hv := congrArg Fin.val h2
    rw [_b1, _b1] at hv
    by_cases h1 : iprev.val + 1 < n
    . rw [Nat.mod_eq_of_lt h1] at hv
      by_cases h2 : iprev.val + 1 + 1 < n
      . rw [Nat.mod_eq_of_lt h2] at hv; omega
      . have : iprev.val + 1 + 1 = n := by omega
        rw [this, Nat.mod_self] at hv; omega
    . have : iprev.val + 1 = n := by omega
      rw [this, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hadj_next : Adjacent (p i2) (p inext) := hp.2.2.2 i2
  have hrot_iprev : finRotate n iprev = i2 := Equiv.apply_symm_apply _ _
  have hadj_prev : Adjacent (p i2) (p iprev) := by
    have := hp.2.2.2 iprev
    rw [hrot_iprev] at this
    exact _a4 this
  by_cases h1 : p inext 0 = p i2 0
  . exact ⟨i2, hmin0, h1⟩
  . have hgt1 : p i2 0 < p inext 0 := lt_of_le_of_ne (hmin0 inext) (Ne.symm h1)
    by_cases h2 : p iprev 0 = p i2 0
    . refine ⟨iprev, fun i => by rw [h2]; exact hmin0 i, ?_⟩
      rw [hrot_iprev, h2]
    . exfalso
      have hgt2 : p i2 0 < p iprev 0 := lt_of_le_of_ne (hmin0 iprev) (Ne.symm h2)
      have heq1 := _l5 hadj_next hgt1
      have heq2 := _l5 hadj_prev hgt2
      exact hne_nb (hp.2.1 (heq1.trans heq2.symm))
lemma _l3 {x y : Pt} (hadj : Adjacent x y) (h0 : y 0 = x 0) :
    (y - x = _a9 1 \/ y - x = -_a9 1) \/ (y - x = _a9 2 \/ y - x = -_a9 2) := by
  rcases (_c8 x y).mp hadj with ⟨c, heq | heq⟩
  . fin_cases c
    . exfalso; have := congrFun heq 0; simp [_a9] at this; omega
    . left; left; rw [heq]; simp
    . right; left; rw [heq]; simp
  . fin_cases c
    . exfalso; have := congrFun heq 0; simp [_a9] at this; omega
    . left; right; ext k; have := congrFun heq k; simp [_a9] at this ⊢; omega
    . right; right; ext k; have := congrFun heq k; simp [_a9] at this ⊢; omega
lemma _t4 : _k3 (_a9 1) = _a9 2 := by
  ext k; fin_cases k <;> rfl
lemma _t3 : _k3 (_a9 2) = _a9 1 := by
  ext k; fin_cases k <;> rfl
lemma _v6 (x y : Pt) : _k3 (x - y) = _k3 x - _k3 y := by
  ext k; fin_cases k <;> rfl
lemma _v7 (x : Pt) : _k3 (-x) = -_k3 x := by
  ext k; fin_cases k <;> rfl
lemma _w3 {n : ℕ} (_hn : 0 < n) (i : Fin n) :
    (finRotate n i).val = (i.val + 1) % n :=
  _b1 i
lemma _u6 {d1 d2 : Pt}
    (h1 : (d1 = _a9 1 \/ d1 = -_a9 1) \/ (d1 = _a9 2 \/ d1 = -_a9 2))
    (h2 : (d2 = _a9 1 \/ d2 = -_a9 1) \/ (d2 = _a9 2 \/ d2 = -_a9 2)) :
    let sw : Bool := decide ((d1 1 ≠ 0) ≠ (d2 1 ≠ 0))
    let d2s := if sw then _k3 d2 else d2
    d2s = d1 \/ -d2s = d1 := by
  rcases h1 with (rfl | rfl) | (rfl | rfl) <;> rcases h2 with (rfl | rfl) | (rfl | rfl) <;>
    simp [_a9, _v7, _t4, _t3]
structure ConcatData (j k : ℕ) (p1 : Fin (2 * j) -> Pt) (p2 : Fin (2 * k) -> Pt) where
  q : Fin (2 * (j + k)) -> Pt
  hq : q ∈ polygons (2 * (j + k))
  hcont : polygonContacts p1 + polygonContacts p2 <= polygonContacts q
  M1 : ℤ
  hcard : (Finset.univ.filter fun i : Fin (2 * (j + k)) => q i 0 <= M1).card = 2 * j
  hp1 : ((List.finRange (2 * (j + k))).filter (fun i => decide (q i 0 <= M1))).map q =
    (List.finRange (2 * j)).map p1
  r : Fin (2 * k)
  rev : Bool
  swap : Bool
  hp2 : ∀ (m : Fin (2 * k)),
    let arc2 := ((List.finRange (2 * (j + k))).filter (fun i => decide (M1 < q i 0))).map q
    let idx := if rev then (r.val + m.val) % (2 * k) else (r.val + 2 * k - m.val) % (2 * k)
    let p2s_m := arc2.getD idx 0 - arc2.getD r.val 0
    p2 m = if swap then _k3 p2s_m else p2s_m
lemma _s2 {j k : ℕ} (hj : 2 <= j) (hk : 2 <= k)
    {p1 : Fin (2 * j) -> Pt} (hp1 : p1 ∈ polygons (2 * j))
    {p2 : Fin (2 * k) -> Pt} (hp2 : p2 ∈ polygons (2 * k)) :
    Nonempty (ConcatData j k p1 p2) := by
  obtain ⟨a, ha_max, ha_eq⟩ := _u1 (by omega) hp1
  obtain ⟨b, hb_min, hb_eq⟩ := _u2 (by omega) hp2
  let M1 := p1 a 0
  let m2 := p2 b 0
  let u1 := p1 a
  let v1 := p1 (finRotate (2 * j) a)
  let u2 := p2 b
  let v2 := p2 (finRotate (2 * k) b)
  have hd1 := _l3 (hp1.2.2.2 a) ha_eq
  have hd2 := _l3 (hp2.2.2.2 b) hb_eq
  let swap : Bool := decide (((v1 - u1) 1 ≠ 0) ≠ ((v2 - u2) 1 ≠ 0))
  let p2s : Fin (2 * k) -> Pt := fun i => if swap then _k3 (p2 i) else p2 i
  have hp2s_coord0 : ∀ i, p2s i 0 = p2 i 0 := by
    intro i; dsimp only [p2s]; split_ifs <;> rfl
  have hp2s_adj : ∀ i, Adjacent (p2s i) (p2s (finRotate (2 * k) i)) := by
    intro i; dsimp only [p2s]; split_ifs
    . exact _o6 (hp2.2.2.2 i)
    . exact hp2.2.2.2 i
  have hp2s_inj : Function.Injective p2s := by
    intro x y hxy
    dsimp only [p2s] at hxy
    split_ifs at hxy
    . exact hp2.2.1 (_o0 hxy)
    . exact hp2.2.1 hxy
  have hdir_match : p2s (finRotate (2 * k) b) - p2s b = v1 - u1 ∨
      p2s b - p2s (finRotate (2 * k) b) = v1 - u1 := by
    have hdm := _u6 hd1 hd2
    have hsub : p2s (finRotate (2 * k) b) - p2s b = if swap then _k3 (v2 - u2) else (v2 - u2) := by
      dsimp only [p2s, v2, u2]
      split_ifs
      . rw [_v6]
      . rfl
    rcases hdm with h | h
    . left; rw [hsub]; exact h
    . right; rw [← neg_sub, hsub]; exact h
  let rev : Bool := decide (p2s (finRotate (2 * k) b) - p2s b ≠ v1 - u1)
  let shift : Pt := if rev then (u1 + _a9 0) - p2s (finRotate (2 * k) b)
                    else (u1 + _a9 0) - p2s b
  let idxOf : Fin (2 * k) -> Fin (2 * k) := fun s =>
    if rev then ⟨(b.val + 1 + s.val) % (2 * k), Nat.mod_lt _ (by omega)⟩
    else ⟨(b.val + 2 * k - s.val) % (2 * k), Nat.mod_lt _ (by omega)⟩
  let arc2 : Fin (2 * k) -> Pt := fun s => p2s (idxOf s) + shift
  have hshift0 : shift 0 = M1 + 1 - m2 := by
    dsimp only [shift, M1, m2, u1]
    split_ifs
    . rw [Pi.sub_apply, Pi.add_apply, hp2s_coord0, hb_eq]
      simp [_a9]
    . rw [Pi.sub_apply, Pi.add_apply, hp2s_coord0]
      simp [_a9]
  have harc2_coord0 : ∀ s : Fin (2 * k), M1 + 1 <= arc2 s 0 := by
    intro s
    have h1 := hb_min (idxOf s)
    have h2 := hp2s_coord0 (idxOf s)
    dsimp only [arc2]
    simp only [Pi.add_apply, h2, hshift0]
    omega
  have hidxOf_inj : Function.Injective idxOf := by
    have hmod_lt_eq : ∀ (A x y : ℕ), x < 2 * k -> y < 2 * k →
        (A + x) % (2 * k) = (A + y) % (2 * k) -> x = y := by
      intro A x y hx hy hmod
      rcases lt_trichotomy x y with hlt | heq | hgt
      . exfalso
        have hdvd : 2 * k ∣ y - x := by
          have := (Nat.modEq_iff_dvd' (by omega : A + x <= A + y)).mp hmod
          have hsub : A + y - (A + x) = y - x := by omega
          rwa [hsub] at this
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      . exact heq
      . exfalso
        have hdvd : 2 * k ∣ x - y := by
          have := (Nat.modEq_iff_dvd' (by omega : A + y <= A + x)).mp hmod.symm
          have hsub : A + x - (A + y) = x - y := by omega
          rwa [hsub] at this
        have := Nat.le_of_dvd (by omega) hdvd
        omega
    intro s1 s2 hs
    dsimp only [idxOf] at hs
    split_ifs at hs with hr
    . have hv := Fin.mk.inj hs
      exact Fin.ext (hmod_lt_eq (b.val + 1) s1.val s2.val s1.isLt s2.isLt hv)
    . have hv := Fin.mk.inj hs
      have hsub_eq : ∀ (x y : ℕ), x < 2 * k -> y < 2 * k →
          (b.val + 2 * k - x) % (2 * k) = (b.val + 2 * k - y) % (2 * k) -> x = y := by
        intro x y hx hy hmod
        rcases lt_trichotomy x y with hlt | heq | hgt
        . exfalso
          have hdvd : 2 * k ∣ y - x := by
            have := (Nat.modEq_iff_dvd' (by omega : b.val + 2 * k - y <= b.val + 2 * k - x)).mp hmod.symm
            have hsub : (b.val + 2 * k - x) - (b.val + 2 * k - y) = y - x := by omega
            rwa [hsub] at this
          have := Nat.le_of_dvd (by omega) hdvd
          omega
        . exact heq
        . exfalso
          have hdvd : 2 * k ∣ x - y := by
            have := (Nat.modEq_iff_dvd' (by omega : b.val + 2 * k - x <= b.val + 2 * k - y)).mp hmod
            have hsub : (b.val + 2 * k - y) - (b.val + 2 * k - x) = x - y := by omega
            rwa [hsub] at this
          have := Nat.le_of_dvd (by omega) hdvd
          omega
      exact Fin.ext (hsub_eq s1.val s2.val s1.isLt s2.isLt hv)
  have harc2_inj : Function.Injective arc2 := fun s1 s2 h =>
    hidxOf_inj (hp2s_inj (add_left_injective shift h))
  have harc2_start : arc2 ⟨0, by omega⟩ = u1 + _a9 0 := by
    dsimp only [arc2, idxOf, shift]
    split_ifs with hr
    . have hidx : (⟨(b.val + 1 + 0) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
          finRotate (2 * k) b := by
        apply Fin.ext
        rw [_b1]
      rw [hidx]; abel
    . have hidx : (⟨(b.val + 2 * k - 0) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = b := by
        apply Fin.ext
        simp [Nat.mod_eq_of_lt b.isLt]
      rw [hidx]
      abel
  have harc2_end : arc2 ⟨2 * k - 1, by omega⟩ = v1 + _a9 0 := by
    dsimp only [arc2, idxOf, shift]
    split_ifs with hr
    . have hidx : (⟨(b.val + 1 + (2 * k - 1)) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = b := by
        apply Fin.ext
        simp only
        have : b.val + 1 + (2 * k - 1) = b.val + 2 * k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
      rw [hidx]
      have hne : p2s (finRotate (2 * k) b) - p2s b ≠ v1 - u1 := of_decide_eq_true hr
      have heq := hdir_match.resolve_left hne
      calc p2s b + (u1 + _a9 0 - p2s (finRotate (2 * k) b))
          = (p2s b - p2s (finRotate (2 * k) b)) + (u1 + _a9 0) := by abel
        _ = (v1 - u1) + (u1 + _a9 0) := by rw [heq]
        _ = v1 + _a9 0 := by abel
    . have hidx : (⟨(b.val + 2 * k - (2 * k - 1)) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
          finRotate (2 * k) b := by
        apply Fin.ext
        rw [_b1]
        simp only
        have : b.val + 2 * k - (2 * k - 1) = b.val + 1 := by omega
        rw [this]
      rw [hidx]
      have heq : p2s (finRotate (2 * k) b) - p2s b = v1 - u1 := by
        have := of_decide_eq_false (Bool.eq_false_iff.mpr hr)
        exact not_not.mp this
      calc p2s (finRotate (2 * k) b) + (u1 + _a9 0 - p2s b)
          = (p2s (finRotate (2 * k) b) - p2s b) + (u1 + _a9 0) := by abel
        _ = (v1 - u1) + (u1 + _a9 0) := by rw [heq]
        _ = v1 + _a9 0 := by abel
  have harc2_step : ∀ (s : ℕ) (hs : s + 1 < 2 * k),
      Adjacent (arc2 ⟨s, by omega⟩) (arc2 ⟨s + 1, hs⟩) := by
    intro s hs
    dsimp only [arc2]
    refine _f6 shift ?_
    dsimp only [idxOf]
    split_ifs with hr
    . have hrot : finRotate (2 * k) ⟨(b.val + 1 + s) % (2 * k), Nat.mod_lt _ (by omega)⟩ =
          ⟨(b.val + 1 + (s + 1)) % (2 * k), Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext
        rw [_b1]
        simp only [Nat.mod_add_mod, Nat.add_assoc]
      rw [← hrot]
      exact hp2s_adj _
    . have hrot : finRotate (2 * k) ⟨(b.val + 2 * k - (s + 1)) % (2 * k), Nat.mod_lt _ (by omega)⟩ =
          ⟨(b.val + 2 * k - s) % (2 * k), Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext
        rw [_b1]
        simp only [Nat.mod_add_mod]
        have : b.val + 2 * k - (s + 1) + 1 = b.val + 2 * k - s := by omega
        rw [this]
      rw [← hrot]
      exact _a4 (hp2s_adj _)
  let q : Fin (2 * (j + k)) -> Pt := fun i =>
    if h1 : i.val <= a.val then p1 ⟨i.val, by omega⟩
    else if h2 : i.val <= a.val + 2 * k then arc2 ⟨i.val - a.val - 1, by omega⟩
    else p1 ⟨i.val - 2 * k, by omega⟩
  have hq_le_iff : ∀ i : Fin (2 * (j + k)),
      q i 0 <= M1 ↔ (i.val <= a.val \/ a.val + 2 * k < i.val) := by
    intro i
    dsimp only [q]
    split_ifs with h1 h2
    . exact ⟨fun _ => Or.inl h1, fun _ => ha_max _⟩
    . constructor
      . intro hle
        exfalso
        have := harc2_coord0 ⟨i.val - a.val - 1, by omega⟩
        omega
      . intro hor; exfalso; omega
    . exact ⟨fun _ => Or.inr (by omega), fun _ => ha_max _⟩
  have hq_inj : Function.Injective q := by
    intro i1 i2 heq
    have h0eq : q i1 0 = q i2 0 := congrFun heq 0
    by_cases ha1 : i1.val <= a.val
    . have hM : q i1 0 <= M1 := (hq_le_iff i1).mpr (Or.inl ha1)
      have hM2 : q i2 0 <= M1 := by omega
      rcases (hq_le_iff i2).mp hM2 with ha2 | ha2
      . simp only [q, ha1, ha2, ↓reduceDIte] at heq
        have := congrArg Fin.val (hp1.2.1 heq)
        exact Fin.ext this
      . simp only [q, ha1, show ¬ (i2.val <= a.val) by omega, show ¬ (i2.val <= a.val + 2 * k) by omega, ↓reduceDIte] at heq
        have := Fin.mk.inj (hp1.2.1 heq)
        omega
    . by_cases hb1 : i1.val <= a.val + 2 * k
      . have hgt : M1 < q i1 0 := by
          have := harc2_coord0 ⟨i1.val - a.val - 1, by omega⟩
          simp only [q, ha1, hb1, ↓reduceDIte]
          omega
        have hgt2 : M1 < q i2 0 := by omega
        have hnot2 : ¬ (i2.val <= a.val \/ a.val + 2 * k < i2.val) := by
          intro hor; have := (hq_le_iff i2).mpr hor; omega
        have ha2 : ¬ (i2.val <= a.val) := fun h => hnot2 (Or.inl h)
        have hb2 : i2.val <= a.val + 2 * k := by omega
        simp only [q, ha1, hb1, ha2, hb2, ↓reduceDIte] at heq
        have := Fin.mk.inj (harc2_inj heq)
        exact Fin.ext (by omega)
      . have hM : q i1 0 <= M1 := (hq_le_iff i1).mpr (Or.inr (by omega))
        have hM2 : q i2 0 <= M1 := by omega
        rcases (hq_le_iff i2).mp hM2 with ha2 | ha2
        . simp only [q, ha1, hb1, ha2, ↓reduceDIte] at heq
          have := Fin.mk.inj (hp1.2.1 heq)
          omega
        . simp only [q, ha1, hb1, show ¬ (i2.val <= a.val) by omega, show ¬ (i2.val <= a.val + 2 * k) by omega, ↓reduceDIte] at heq
          have := Fin.mk.inj (hp1.2.1 heq)
          exact Fin.ext (by omega)
  have hq_mem : q ∈ polygons (2 * (j + k)) := by
    refine ⟨by omega, hq_inj, ?_, ?_⟩
    . intro i hi
      simp only [q, show i.val <= a.val by omega, ↓reduceDIte]
      exact hp1.2.2.1 ⟨i.val, by omega⟩ hi
    . intro i
      have hi_lt : i.val < 2 * (j + k) := i.isLt
      by_cases h1 : i.val < a.val
      . have hrot : (finRotate (2 * (j + k)) i).val = i.val + 1 := by
          rw [_b1]; exact Nat.mod_eq_of_lt (by omega)
        have hlt_2j : i.val + 1 < 2 * j := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h1) a.isLt
        have hq_i : q i = p1 ⟨i.val, Nat.lt_trans h1 a.isLt⟩ := by
          dsimp only [q]; rw [dif_pos (Nat.le_of_lt h1)]
        have hq_rot : q (finRotate (2 * (j + k)) i) = p1 ⟨i.val + 1, hlt_2j⟩ := by
          dsimp only [q]; rw [dif_pos (by rw [hrot]; exact Nat.succ_le_of_lt h1)]; congr 1; exact Fin.ext hrot
        rw [hq_i, hq_rot]
        have hrot1 : finRotate (2 * j) ⟨i.val, Nat.lt_trans h1 a.isLt⟩ = ⟨i.val + 1, hlt_2j⟩ := by
          apply Fin.ext; dsimp only; rw [_b1]; dsimp only
          exact Nat.mod_eq_of_lt hlt_2j
        rw [← hrot1]; exact hp1.2.2.2 _
      . by_cases h2 : i.val = a.val
        . have hrot : (finRotate (2 * (j + k)) i).val = a.val + 1 := by
            rw [_b1, h2]; exact Nat.mod_eq_of_lt (by omega)
          have hq_i : q i = p1 a := by
            dsimp only [q]
            rw [dif_pos (by omega : i.val <= a.val)]
            congr 1; exact Fin.ext h2
          have hq_rot : q (finRotate (2 * (j + k)) i) = arc2 ⟨0, by omega⟩ := by
            dsimp only [q]
            rw [dif_neg (by rw [hrot]; omega), dif_pos (by rw [hrot]; omega)]
            congr 1; apply Fin.ext; dsimp only; rw [hrot]; omega
          rw [hq_i, hq_rot, harc2_start]
          exact (_c8 _ _).mpr ⟨0, Or.inl rfl⟩
        . by_cases h3 : i.val < a.val + 2 * k
          . have hrot : (finRotate (2 * (j + k)) i).val = i.val + 1 := by
              rw [_b1]; exact Nat.mod_eq_of_lt (by omega)
            simp only [q, show ¬ (i.val <= a.val) by omega, show i.val <= a.val + 2 * k by omega,
              hrot, show ¬ (i.val + 1 <= a.val) by omega, show i.val + 1 <= a.val + 2 * k by omega, ↓reduceDIte]
            have hstep := harc2_step (i.val - a.val - 1) (by omega)
            have hidx_eq : (⟨i.val + 1 - a.val - 1, by omega⟩ : Fin (2 * k)) =
                ⟨i.val - a.val - 1 + 1, by omega⟩ := by apply Fin.ext; simp; omega
            rw [hidx_eq]; exact hstep
          . by_cases h4 : i.val = a.val + 2 * k
            . by_cases ha_last : a.val + 1 = 2 * j
              . have hrot : (finRotate (2 * (j + k)) i).val = 0 := by
                  rw [_b1]
                  have : i.val + 1 = 2 * (j + k) := by omega
                  rw [this, Nat.mod_self]
                simp only [q, show ¬ (i.val <= a.val) by omega, show i.val <= a.val + 2 * k by omega,
                  hrot, show (0 : ℕ) <= a.val by omega, ↓reduceDIte]
                have hidx_end : (⟨i.val - a.val - 1, by omega⟩ : Fin (2 * k)) = ⟨2 * k - 1, by omega⟩ := by
                  apply Fin.ext; simp; omega
                rw [hidx_end, harc2_end]
                have hrot_a : finRotate (2 * j) a = ⟨0, by omega⟩ := by
                  apply Fin.ext; rw [_b1, ha_last, Nat.mod_self]
                have hv1_eq : v1 = p1 ⟨0, by omega⟩ := by dsimp only [v1]; rw [hrot_a]
                rw [hv1_eq]
                exact (_c8 _ _).mpr ⟨0, Or.inr rfl⟩
              . have hrot : (finRotate (2 * (j + k)) i).val = i.val + 1 := by
                  rw [_b1]; exact Nat.mod_eq_of_lt (by omega)
                simp only [q, show ¬ (i.val <= a.val) by omega, show i.val <= a.val + 2 * k by omega,
                  hrot, show ¬ (i.val + 1 <= a.val) by omega, show ¬ (i.val + 1 <= a.val + 2 * k) by omega, ↓reduceDIte]
                have hidx_end : (⟨i.val - a.val - 1, by omega⟩ : Fin (2 * k)) = ⟨2 * k - 1, by omega⟩ := by
                  apply Fin.ext; simp; omega
                rw [hidx_end, harc2_end]
                have hrot_a : finRotate (2 * j) a = ⟨i.val + 1 - 2 * k, by omega⟩ := by
                  apply Fin.ext; rw [_b1]
                  rw [Nat.mod_eq_of_lt (by omega)]; simp; omega
                have hv1_eq : v1 = p1 ⟨i.val + 1 - 2 * k, by omega⟩ := by dsimp only [v1]; rw [hrot_a]
                rw [hv1_eq]
                exact (_c8 _ _).mpr ⟨0, Or.inr rfl⟩
            . by_cases hi_last : i.val + 1 = 2 * (j + k)
              . have hrot : (finRotate (2 * (j + k)) i).val = 0 := by
                  rw [_b1, hi_last, Nat.mod_self]
                simp only [q, show ¬ (i.val <= a.val) by omega, show ¬ (i.val <= a.val + 2 * k) by omega,
                  hrot, show (0 : ℕ) <= a.val by omega, ↓reduceDIte]
                have hrot1 : finRotate (2 * j) ⟨i.val - 2 * k, by omega⟩ = ⟨0, by omega⟩ := by
                  apply Fin.ext; rw [_b1]
                  have : i.val - 2 * k + 1 = 2 * j := by omega
                  rw [this, Nat.mod_self]
                rw [← hrot1]; exact hp1.2.2.2 _
              . have hrot : (finRotate (2 * (j + k)) i).val = i.val + 1 := by
                  rw [_b1]; exact Nat.mod_eq_of_lt (by omega)
                simp only [q, show ¬ (i.val <= a.val) by omega, show ¬ (i.val <= a.val + 2 * k) by omega,
                  hrot, show ¬ (i.val + 1 <= a.val) by omega, show ¬ (i.val + 1 <= a.val + 2 * k) by omega, ↓reduceDIte]
                have hrot1 : finRotate (2 * j) ⟨i.val - 2 * k, by omega⟩ = ⟨i.val + 1 - 2 * k, by omega⟩ := by
                  apply Fin.ext; rw [_b1]
                  have : i.val - 2 * k + 1 = i.val + 1 - 2 * k := by omega
                  rw [this, Nat.mod_eq_of_lt (by omega)]
                rw [← hrot1]; exact hp1.2.2.2 _
  have himg_q : Finset.univ.image q = Finset.univ.image p1 ∪ Finset.univ.image arc2 := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    . rintro ⟨i, rfl⟩
      dsimp only [q]
      split_ifs with h1 h2
      . exact Or.inl ⟨⟨i.val, by omega⟩, rfl⟩
      . exact Or.inr ⟨⟨i.val - a.val - 1, by omega⟩, rfl⟩
      . exact Or.inl ⟨⟨i.val - 2 * k, by omega⟩, rfl⟩
    . rintro (⟨i, rfl⟩ | ⟨s, rfl⟩)
      . by_cases hi : i.val <= a.val
        . refine ⟨⟨i.val, by omega⟩, ?_⟩
          simp [q, hi]
        . refine ⟨⟨i.val + 2 * k, by omega⟩, ?_⟩
          simp only [q, show ¬ (i.val + 2 * k <= a.val) by omega,
            show ¬ (i.val + 2 * k <= a.val + 2 * k) by omega, ↓reduceDIte]
          congr 1; apply Fin.ext; simp
      . refine ⟨⟨a.val + 1 + s.val, by omega⟩, ?_⟩
        simp only [q, show ¬ (a.val + 1 + s.val <= a.val) by omega,
          show a.val + 1 + s.val <= a.val + 2 * k by omega, ↓reduceDIte]
        congr 1; apply Fin.ext; simp; omega
  have hdisj_img : Disjoint (Finset.univ.image p1) (Finset.univ.image arc2) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨s, _, hs⟩
    have h1 := ha_max i
    have h2 := harc2_coord0 s
    have h3 : arc2 s 0 = p1 i 0 := congrFun hs 0
    omega
  have himg_arc2 : Finset.univ.image arc2 = (Finset.univ.image p2s).image (· + shift) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    . rintro ⟨s, rfl⟩; exact ⟨p2s (idxOf s), ⟨idxOf s, rfl⟩, rfl⟩
    . rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      have hsurj : Function.Surjective idxOf := Finite.injective_iff_surjective.mp hidxOf_inj
      obtain ⟨s, rfl⟩ := hsurj i
      exact ⟨s, rfl⟩
  have hord_arc2 : _d7 (Finset.univ.image arc2) = _d7 (Finset.univ.image p2) := by
    rw [himg_arc2, _o1]
    dsimp only [p2s]
    split_ifs
    . have : Finset.univ.image (fun i => _k3 (p2 i)) = (Finset.univ.image p2).image _k3 := by
        ext x; simp
      rw [this, _u9]
    . rfl
  have hcontacts : polygonContacts p1 + polygonContacts p2 <= polygonContacts q := by
    have h1 := _l2 hq_mem
    have h2 := _l2 hp1
    have h3 := _l2 hp2
    have hu := _n9 hdisj_img
    rw [← himg_q, hord_arc2] at hu
    omega
  let seg1 : List (Fin (2 * (j + k))) := (List.finRange (a.val + 1)).map fun t => ⟨t.val, by omega⟩
  let seg2 : List (Fin (2 * (j + k))) := (List.finRange (2 * k)).map fun t => ⟨a.val + 1 + t.val, by omega⟩
  let seg3 : List (Fin (2 * (j + k))) := (List.finRange (2 * j - a.val - 1)).map fun t => ⟨a.val + 1 + 2 * k + t.val, by omega⟩
  have hsplit : List.finRange (2 * (j + k)) = seg1 ++ seg2 ++ seg3 := by
    refine List.ext_getElem ?_ fun t ht1 ht2 => ?_
    . simp [seg1, seg2, seg3]; omega
    . simp only [seg1, seg2, seg3, List.getElem_finRange, List.getElem_append, List.length_append,
        List.length_map, List.length_finRange, List.getElem_map]
      split_ifs <;> (apply Fin.ext; simp; try omega)
  have hlist_p1 : ((List.finRange (2 * (j + k))).filter (fun i => decide (q i 0 <= M1))).map q =
      (List.finRange (2 * j)).map p1 := by
    have hpart1 : seg1.filter (fun i => decide (q i 0 <= M1)) = seg1 := by
      refine List.filter_eq_self.mpr fun i hi => ?_
      rcases List.mem_map.mp hi with ⟨t, _, rfl⟩
      exact decide_eq_true ((hq_le_iff _).mpr (Or.inl (by simp; omega)))
    have hpart2 : seg2.filter (fun i => decide (q i 0 <= M1)) = [] := by
      refine List.filter_eq_nil_iff.mpr fun i hi => ?_
      rcases List.mem_map.mp hi with ⟨t, _, rfl⟩
      simp only [decide_eq_true_eq]
      intro hle
      rcases (hq_le_iff _).mp hle with h | h <;> (simp at h; omega)
    have hpart3 : seg3.filter (fun i => decide (q i 0 <= M1)) = seg3 := by
      refine List.filter_eq_self.mpr fun i hi => ?_
      rcases List.mem_map.mp hi with ⟨t, _, rfl⟩
      exact decide_eq_true ((hq_le_iff _).mpr (Or.inr (by simp; omega)))
    rw [hsplit, List.filter_append, List.filter_append, hpart1, hpart2, hpart3, List.append_nil,
      List.map_append]
    refine List.ext_getElem ?_ fun t ht1 ht2 => ?_
    . simp [seg1, seg3]; omega
    . simp only [seg1, seg3, List.getElem_append, List.length_map, List.length_finRange,
        List.getElem_map, List.getElem_finRange, Fin.val_cast]
      split_ifs with ht
      . simp [q, show t <= a.val by omega]
      . simp only [q, show ¬ (a.val + 1 + 2 * k + (t - (a.val + 1)) <= a.val) by omega,
          show ¬ (a.val + 1 + 2 * k + (t - (a.val + 1)) <= a.val + 2 * k) by omega, ↓reduceDIte]
        congr 1; apply Fin.ext; simp; omega
  have hlist_arc2 : ((List.finRange (2 * (j + k))).filter (fun i => decide (M1 < q i 0))).map q =
      (List.finRange (2 * k)).map arc2 := by
    have hpart1 : seg1.filter (fun i => decide (M1 < q i 0)) = [] := by
      refine List.filter_eq_nil_iff.mpr fun i hi => ?_
      rcases List.mem_map.mp hi with ⟨t, _, rfl⟩
      simp only [decide_eq_true_eq]
      have := (hq_le_iff ⟨t.val, by omega⟩).mpr (Or.inl (by simp; omega))
      omega
    have hpart2 : seg2.filter (fun i => decide (M1 < q i 0)) = seg2 := by
      refine List.filter_eq_self.mpr fun i hi => ?_
      rcases List.mem_map.mp hi with ⟨t, _, rfl⟩
      simp only [decide_eq_true_eq]
      have := harc2_coord0 t
      have hqt : q ⟨a.val + 1 + t.val, by omega⟩ = arc2 t := by
        simp only [q, show ¬ (a.val + 1 + t.val <= a.val) by omega,
          show a.val + 1 + t.val <= a.val + 2 * k by omega, ↓reduceDIte]
        congr 1; apply Fin.ext; simp; omega
      rw [hqt]; omega
    have hpart3 : seg3.filter (fun i => decide (M1 < q i 0)) = [] := by
      refine List.filter_eq_nil_iff.mpr fun i hi => ?_
      rcases List.mem_map.mp hi with ⟨t, _, rfl⟩
      simp only [decide_eq_true_eq]
      have := (hq_le_iff ⟨a.val + 1 + 2 * k + t.val, by omega⟩).mpr (Or.inr (by simp; omega))
      omega
    rw [hsplit, List.filter_append, List.filter_append, hpart1, hpart2, hpart3, List.nil_append,
      List.append_nil]
    refine List.ext_getElem ?_ fun t ht1 ht2 => ?_
    . simp [seg2]
    . simp only [seg2, List.length_map, List.length_finRange] at ht1
      simp only [seg2, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      simp only [q, show ¬ (a.val + 1 + t <= a.val) by omega,
        show a.val + 1 + t <= a.val + 2 * k by omega, ↓reduceDIte]
      congr 1; apply Fin.ext; simp; omega
  have hcard_M1 : (Finset.univ.filter fun i : Fin (2 * (j + k)) => q i 0 <= M1).card = 2 * j := by
    have h1 := congrArg List.length hlist_p1
    simp only [List.length_map, List.length_finRange] at h1
    rw [← h1]
    have hnodup : ((List.finRange (2 * (j + k))).filter (fun i => decide (q i 0 <= M1))).Nodup :=
      (List.nodup_finRange _).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext i
    simp
  have hsurj : Function.Surjective idxOf := Finite.injective_iff_surjective.mp hidxOf_inj
  obtain ⟨r, hr0⟩ := hsurj ⟨0, by omega⟩
  refine ⟨⟨q, hq_mem, hcontacts, M1, hcard_M1, hlist_p1, r, rev, swap, ?_⟩⟩
  intro m
  dsimp only
  rw [hlist_arc2]
  have hget : ∀ (t : ℕ) (ht : t < 2 * k),
      ((List.finRange (2 * k)).map arc2).getD t 0 = arc2 ⟨t, ht⟩ := by
    intro t ht
    rw [List.getD_eq_getElem _ _ (by simp [ht])]
    simp
  have hlt_idx : (if rev then (r.val + m.val) % (2 * k) else (r.val + 2 * k - m.val) % (2 * k)) < 2 * k := by
    split_ifs <;> exact Nat.mod_lt _ (by omega)
  rw [hget _ hlt_idx, hget r.val r.isLt]
  have hidx_eq : idxOf ⟨if rev then (r.val + m.val) % (2 * k) else (r.val + 2 * k - m.val) % (2 * k), hlt_idx⟩ = m := by
    have hr0_val : (idxOf r).val = 0 := congrArg Fin.val hr0
    dsimp only [idxOf] at hr0_val ⊢
    split_ifs with hrev
    . simp only [hrev, ↓reduceIte] at hr0_val ⊢
      apply Fin.ext
      simp only [Nat.add_mod_mod]
      have : (b.val + 1 + (r.val + m.val)) % (2 * k) = ((b.val + 1 + r.val) % (2 * k) + m.val) % (2 * k) := by
        rw [← Nat.add_assoc, Nat.mod_add_mod]
      rw [this, hr0_val, zero_add, Nat.mod_eq_of_lt m.isLt]
    . simp only [hrev, Bool.false_eq_true, ↓reduceIte] at hr0_val ⊢
      have hrb : r.val = b.val := by
        have hdvd : 2 * k ∣ b.val + 2 * k - r.val := Nat.dvd_of_mod_eq_zero hr0_val
        rcases hdvd with ⟨q0, hq0⟩
        have hr_lt := r.isLt; have hb_lt := b.isLt
        rcases q0 with _ | _ | q0'
        . simp at hq0; omega
        . omega
        . have : 4 * k <= 2 * k * (q0' + 1 + 1) := by nlinarith
          omega
      apply Fin.ext
      simp only
      have hsub_val : (b.val + 2 * k - (r.val + 2 * k - m.val) % (2 * k)) % (2 * k) = m.val := by
        rw [hrb]
        by_cases hbm : m.val <= b.val
        . have hmod1 : (b.val + 2 * k - m.val) % (2 * k) = b.val - m.val := by
            have : b.val + 2 * k - m.val = (b.val - m.val) + 2 * k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod1]
          have : b.val + 2 * k - (b.val - m.val) = m.val + 2 * k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt m.isLt]
        . have hmod1 : (b.val + 2 * k - m.val) % (2 * k) = b.val + 2 * k - m.val :=
            Nat.mod_eq_of_lt (by omega)
          rw [hmod1]
          have : b.val + 2 * k - (b.val + 2 * k - m.val) = m.val := by omega
          rw [this, Nat.mod_eq_of_lt m.isLt]
      exact hsub_val
  have hp2s0 : p2s ⟨0, by omega⟩ = 0 := by
    have h0 := hp2.2.2.1 ⟨0, by omega⟩ rfl
    dsimp only [p2s]; rw [h0]; split_ifs
    . ext c; fin_cases c <;> rfl
    . rfl
  have hdiff : arc2 ⟨if rev then (r.val + m.val) % (2 * k) else (r.val + 2 * k - m.val) % (2 * k), hlt_idx⟩ -
      arc2 r = p2s m := by
    dsimp only [arc2]
    rw [hidx_eq, hr0, hp2s0, zero_add]
    abel
  rw [hdiff]
  dsimp only [p2s]
  split_ifs
  . rw [_l8]
  . rfl
lemma concat_map_spec (b : ℝ) (hb : 0 <= b) : _p7 b := by
  intro j k hj hk
  unfold polygonSum
  have hfj := _f8 (2 * j)
  have hfk := _f8 (2 * k)
  have hfjk := _f8 (2 * (j + k))
  rw [finsum_mem_eq_finite_toFinset_sum _ hfj,
      finsum_mem_eq_finite_toFinset_sum _ hfk,
      finsum_mem_eq_finite_toFinset_sum _ hfjk]
  rw [Finset.sum_mul_sum, <- Finset.sum_product']
  let S := hfj.toFinset ×ˢ hfk.toFinset
  let data : ∀ (pr : (Fin (2 * j) -> Pt) × (Fin (2 * k) -> Pt)),
      pr.1 ∈ polygons (2 * j) /\ pr.2 ∈ polygons (2 * k) -> ConcatData j k pr.1 pr.2 :=
    fun pr h => Classical.choice (_s2 hj hk h.1 h.2)
  let f : (Fin (2 * j) -> Pt) × (Fin (2 * k) -> Pt) -> (Fin (2 * (j + k)) -> Pt) := fun pr =>
    if h : pr.1 ∈ polygons (2 * j) /\ pr.2 ∈ polygons (2 * k) then (data pr h).q
    else _h7 (j + k)
  have hf_mem : ∀ pr ∈ S, f pr ∈ hfjk.toFinset := by
    intro pr hpr
    have h1 := hfj.mem_toFinset.mp (Finset.mem_product.mp hpr).1
    have h2 := hfk.mem_toFinset.mp (Finset.mem_product.mp hpr).2
    have h12 : pr.1 ∈ polygons (2 * j) /\ pr.2 ∈ polygons (2 * k) := ⟨h1, h2⟩
    dsimp only [f]
    rw [dif_pos h12]
    exact hfjk.mem_toFinset.mpr (data pr h12).hq
  have hgroup : ∑ pr ∈ S, Real.exp (b * (polygonContacts pr.1 : ℝ)) * Real.exp (b * (polygonContacts pr.2 : ℝ)) =
      ∑ q ∈ hfjk.toFinset, ∑ pr ∈ S.filter (fun pr => f pr = q),
        Real.exp (b * (polygonContacts pr.1 : ℝ)) * Real.exp (b * (polygonContacts pr.2 : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hf_mem]
  rw [hgroup, Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  have hterm : ∀ pr ∈ S.filter (fun pr => f pr = q),
      Real.exp (b * (polygonContacts pr.1 : ℝ)) * Real.exp (b * (polygonContacts pr.2 : ℝ)) ≤
        Real.exp (b * (polygonContacts q : ℝ)) := by
    intro pr hpr
    rw [Finset.mem_filter] at hpr
    have h12 : pr.1 ∈ polygons (2 * j) /\ pr.2 ∈ polygons (2 * k) :=
      ⟨hfj.mem_toFinset.mp (Finset.mem_product.mp hpr.1).1,
       hfk.mem_toFinset.mp (Finset.mem_product.mp hpr.1).2⟩
    have hfq : (data pr h12).q = q := by
      have := hpr.2; dsimp only [f] at this; rwa [dif_pos h12] at this
    have hcont := (data pr h12).hcont
    rw [hfq] at hcont
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hcont_r : (polygonContacts pr.1 : ℝ) + (polygonContacts pr.2 : ℝ) <= (polygonContacts q : ℝ) := by
      exact_mod_cast hcont
    nlinarith
  have hfibre : (S.filter (fun pr => f pr = q)).card <= 8 * k := by
    have hcard_target : Fintype.card (Fin (2 * k) × Bool × Bool) = 8 * k := by
      simp; ring
    rw [← hcard_target, <- Finset.card_univ]
    have hM_same : ∀ M1 M2 : ℤ,
        (Finset.univ.filter fun i : Fin (2 * (j + k)) => q i 0 <= M1).card = 2 * j →
        (Finset.univ.filter fun i : Fin (2 * (j + k)) => q i 0 <= M2).card = 2 * j →
        ∀ i : Fin (2 * (j + k)), q i 0 <= M1 ↔ q i 0 <= M2 := by
      intro M1 M2 hc1 hc2
      rcases le_total M1 M2 with hle | hle
      . have hsub : (Finset.univ.filter fun i : Fin (2 * (j + k)) => q i 0 <= M1) ⊆
            (Finset.univ.filter fun i : Fin (2 * (j + k)) => q i 0 <= M2) := by
          intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
        have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
        intro i; simpa using Finset.ext_iff.mp heq i
      . have hsub : (Finset.univ.filter fun i : Fin (2 * (j + k)) => q i 0 <= M2) ⊆
            (Finset.univ.filter fun i : Fin (2 * (j + k)) => q i 0 <= M1) := by
          intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
        have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
        intro i; simpa using (Finset.ext_iff.mp heq i).symm
    let g : (Fin (2 * j) -> Pt) × (Fin (2 * k) -> Pt) -> Fin (2 * k) × Bool × Bool := fun pr =>
      if h : pr.1 ∈ polygons (2 * j) /\ pr.2 ∈ polygons (2 * k) then
        ((data pr h).r, (data pr h).rev, (data pr h).swap)
      else (⟨0, by omega⟩, false, false)
    refine Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) ?_
    intro pr1 hpr1 pr2 hpr2 hgeq
    simp only [Finset.mem_coe, Finset.mem_filter] at hpr1 hpr2
    have h12_1 : pr1.1 ∈ polygons (2 * j) /\ pr1.2 ∈ polygons (2 * k) :=
      ⟨hfj.mem_toFinset.mp (Finset.mem_product.mp hpr1.1).1,
       hfk.mem_toFinset.mp (Finset.mem_product.mp hpr1.1).2⟩
    have h12_2 : pr2.1 ∈ polygons (2 * j) /\ pr2.2 ∈ polygons (2 * k) :=
      ⟨hfj.mem_toFinset.mp (Finset.mem_product.mp hpr2.1).1,
       hfk.mem_toFinset.mp (Finset.mem_product.mp hpr2.1).2⟩
    set d1 := data pr1 h12_1
    set d2 := data pr2 h12_2
    have hq1 : d1.q = q := by have := hpr1.2; dsimp only [f] at this; rwa [dif_pos h12_1] at this
    have hq2 : d2.q = q := by have := hpr2.2; dsimp only [f] at this; rwa [dif_pos h12_2] at this
    have hc1 : (Finset.univ.filter fun i : Fin (2 * (j + k)) => q i 0 <= d1.M1).card = 2 * j := by
      have := d1.hcard; rwa [hq1] at this
    have hc2 : (Finset.univ.filter fun i : Fin (2 * (j + k)) => q i 0 <= d2.M1).card = 2 * j := by
      have := d2.hcard; rwa [hq2] at this
    have hiff := hM_same d1.M1 d2.M1 hc1 hc2
    have hp1_eq : pr1.1 = pr2.1 := by
      have hl1 := d1.hp1; rw [hq1] at hl1
      have hl2 := d2.hp1; rw [hq2] at hl2
      have hfilt : (List.finRange (2 * (j + k))).filter (fun i => decide (q i 0 <= d1.M1)) =
          (List.finRange (2 * (j + k))).filter (fun i => decide (q i 0 <= d2.M1)) := by
        congr 1; ext i; simp [hiff i]
      have hmap_eq : (List.finRange (2 * j)).map pr1.1 = (List.finRange (2 * j)).map pr2.1 := by
        rw [← hl1, hfilt, hl2]
      ext i c0
      have := congrArg (fun L => L.getD i.val 0 c0) hmap_eq
      simpa [List.getD_eq_getElem, i.isLt] using this
    have hp2_eq : pr1.2 = pr2.2 := by
      dsimp only [g] at hgeq
      rw [dif_pos h12_1, dif_pos h12_2] at hgeq
      simp only [Prod.mk.injEq] at hgeq
      rcases hgeq with ⟨hr_eq, hrev_eq, hsw_eq⟩
      have hfilt2 : (List.finRange (2 * (j + k))).filter (fun i => decide (d1.M1 < q i 0)) =
          (List.finRange (2 * (j + k))).filter (fun i => decide (d2.M1 < q i 0)) := by
        congr 1; ext i
        have hi := hiff i
        simp only [decide_eq_decide]
        omega
      ext m c0
      have hm1 := d1.hp2 m; dsimp only at hm1; rw [hq1] at hm1
      have hm2 := d2.hp2 m; dsimp only at hm2; rw [hq2] at hm2
      rw [hm1, hm2, hfilt2, hr_eq, hrev_eq, hsw_eq]
    exact Prod.ext hp1_eq hp2_eq
  calc ∑ pr ∈ S.filter (fun pr => f pr = q),
        Real.exp (b * (polygonContacts pr.1 : ℝ)) * Real.exp (b * (polygonContacts pr.2 : ℝ))
      <= ∑ _pr ∈ S.filter (fun pr => f pr = q), Real.exp (b * (polygonContacts q : ℝ)) :=
          Finset.sum_le_sum hterm
    _ = ((S.filter (fun pr => f pr = q)).card : ℝ) * Real.exp (b * (polygonContacts q : ℝ)) := by simp
    _ <= (8 * (k : ℝ)) * Real.exp (b * (polygonContacts q : ℝ)) := by
          gcongr
          exact_mod_cast hfibre
end CollapsingWalks
namespace CollapsingWalks
open scoped Classical
def _s9 (e : Sym2 Pt) : Prop :=
  Sym2.lift ⟨fun x y => Adjacent x y, fun _ _ => propext ⟨_a4, _a4⟩⟩ e
lemma _p3 (x y : Pt) : _s9 s(x, y) ↔ Adjacent x y := Iff.rfl
def _a2 (L : List Pt) : Finset (Sym2 Pt) :=
  (L.zip L.tail).toFinset.image fun p => s(p.1, p.2)
noncomputable def _a6 (L : List Pt) : Finset (Sym2 Pt) :=
  (_a2 L).filter _s9
structure ValidPath (L : List Pt) (ev : Option (Sym2 Pt)) : Prop where
  nodup : L.Nodup
  len_ge : 2 <= L.length
  ev_nonadj : ∀ e, ev = some e -> ¬ _s9 e
  step_valid : ∀ (i : ℕ) (hi : i + 1 < L.length),
    Adjacent L[i] L[i + 1] \/ ev = some s(L[i], L[i + 1])
lemma _e3 {L : List Pt} {e : Sym2 Pt} :
    e ∈ _a2 L ↔ ∃ (i : ℕ) (hi : i + 1 < L.length), e = s(L[i], L[i + 1]) := by
  unfold _a2
  simp only [Finset.mem_image, List.mem_toFinset, Prod.exists]
  constructor
  . rintro ⟨a, b, hab, rfl⟩
    rw [List.mem_iff_getElem] at hab
    rcases hab with ⟨i, hi, hget⟩
    have hi1 : i + 1 < L.length := by
      simp only [List.length_zip, List.length_tail] at hi
      omega
    refine ⟨i, hi1, ?_⟩
    simp only [List.getElem_zip, List.getElem_tail, Prod.mk.injEq] at hget
    rw [hget.1, hget.2]
  . rintro ⟨i, hi, rfl⟩
    refine ⟨L[i], L[i + 1], ?_, rfl⟩
    rw [List.mem_iff_getElem]
    refine ⟨i, ?_, ?_⟩
    . simp only [List.length_zip, List.length_tail]; omega
    . simp [List.getElem_zip, List.getElem_tail]
lemma _w2 : _a2 [] = ∅ := by simp [_a2]
lemma _e6 (a : Pt) : _a2 [a] = ∅ := by simp [_a2]
lemma _c1 (a b : Pt) (t : List Pt) :
    _a2 (a :: b :: t) = insert s(a, b) (_a2 (b :: t)) := by
  ext e
  simp only [_a2, List.tail_cons, List.zip_cons_cons, List.toFinset_cons,
    Finset.image_insert, Finset.mem_insert]
lemma _b2 {L : List Pt} {u v : Pt} (h : s(u, v) ∈ _a2 L) :
    u ∈ L /\ v ∈ L := by
  rcases _e3.mp h with ⟨i, hi, heq⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  . exact ⟨List.getElem_mem _, List.getElem_mem _⟩
  . exact ⟨List.getElem_mem _, List.getElem_mem _⟩
lemma _b9 (L1 L2 : List Pt) (h1 : L1 ≠ []) (h2 : L2 ≠ []) :
    _a2 (L1 ++ L2) = insert s(L1.getLast h1, L2.head h2) (_a2 L1 ∪ _a2 L2) := by
  induction L1 with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil =>
      cases L2 with
      | nil => contradiction
      | cons b t2 =>
        simp [_c1, _e6]
    | cons b t1 =>
      have ht : b :: t1 ≠ [] := List.cons_ne_nil _ _
      simp only [List.cons_append, _c1, List.getLast_cons ht]
      change insert s(a, b) (_a2 ((b :: t1) ++ L2)) = _
      rw [ih ht]
      ext e
      simp only [Finset.mem_insert, Finset.mem_union]
      tauto
lemma _f5 (L : List Pt) : _a2 L.reverse = _a2 L := by
  ext e
  rw [_e3, _e3]
  constructor
  . rintro ⟨i, hi, rfl⟩
    rw [List.length_reverse] at hi
    refine ⟨L.length - 2 - i, by omega, ?_⟩
    simp only [List.getElem_reverse]
    have h1 : L.length - 1 - i = L.length - 2 - i + 1 := by omega
    have h2 : L.length - 1 - (i + 1) = L.length - 2 - i := by omega
    simp only [h1, h2]
    exact Sym2.eq_swap
  . rintro ⟨i, hi, rfl⟩
    refine ⟨L.length - 2 - i, by rw [List.length_reverse]; omega, ?_⟩
    simp only [List.getElem_reverse]
    have h1 : L.length - 1 - (L.length - 2 - i) = i + 1 := by omega
    have h2 : L.length - 1 - (L.length - 2 - i + 1) = i := by omega
    simp only [h1, h2]
    exact Sym2.eq_swap
lemma _n2 {L : List Pt} {ev : Option (Sym2 Pt)} (h : ValidPath L ev) :
    ValidPath L.reverse ev := by
  refine ⟨List.nodup_reverse.mpr h.nodup, by simpa using h.len_ge, h.ev_nonadj, fun i hi => ?_⟩
  rw [List.length_reverse] at hi
  simp only [List.getElem_reverse]
  have h1 : L.length - 1 - i = L.length - 2 - i + 1 := by omega
  have h2 : L.length - 1 - (i + 1) = L.length - 2 - i := by omega
  simp only [h1, h2]
  rcases h.step_valid (L.length - 2 - i) (by omega) with ha | hev
  . exact Or.inl (_a4 ha)
  . right; rw [Sym2.eq_swap]; exact hev
lemma _i0 :
    ∀ {L1 L2 : List Pt} {E : Finset (Sym2 Pt)},
      L1.Nodup -> L2.Nodup -> (hne1 : L1 ≠ []) -> (hne2 : L2 ≠ []) →
      L1.head hne1 = L2.head hne2 →
      _a2 L1 ⊆ E -> _a2 L2 ⊆ E →
      (∀ v ∈ L1, ∀ u, s(v, u) ∈ E -> s(v, u) ∈ _a2 L1) →
      (∀ v ∈ L2, ∀ u, s(v, u) ∈ E -> s(v, u) ∈ _a2 L2) →
      L1 = L2 := by
  intro L1
  induction L1 with
  | nil => intro _ _ _ _ hne1; exact absurd rfl hne1
  | cons a t1 ih =>
    intro L2 E hn1 hn2 _ hne2 hhead hsub1 hsub2 hdeg1 hdeg2
    cases L2 with
    | nil => exact absurd rfl hne2
    | cons a2 t2 =>
      simp only [List.head_cons] at hhead
      subst hhead
      cases t1 with
      | nil =>
        cases t2 with
        | nil => rfl
        | cons b2 t2' =>
          exfalso
          have he : s(a, b2) ∈ _a2 (a :: b2 :: t2') := by
            rw [_c1]; exact Finset.mem_insert_self _ _
          have he1 : s(a, b2) ∈ _a2 [a] := hdeg1 a (by simp) b2 (hsub2 he)
          rw [_e6] at he1
          exact Finset.notMem_empty _ he1
      | cons b1 t1' =>
        cases t2 with
        | nil =>
          exfalso
          have he : s(a, b1) ∈ _a2 (a :: b1 :: t1') := by
            rw [_c1]; exact Finset.mem_insert_self _ _
          have he2 : s(a, b1) ∈ _a2 [a] := hdeg2 a (by simp) b1 (hsub1 he)
          rw [_e6] at he2
          exact Finset.notMem_empty _ he2
        | cons b2 t2' =>
          have ha_not1 : a ∉ b1 :: t1' := (List.nodup_cons.mp hn1).1
          have ha_not2 : a ∉ b2 :: t2' := (List.nodup_cons.mp hn2).1
          have he1 : s(a, b1) ∈ _a2 (a :: b1 :: t1') := by
            rw [_c1]; exact Finset.mem_insert_self _ _
          have he2 : s(a, b1) ∈ _a2 (a :: b2 :: t2') := hdeg2 a (by simp) b1 (hsub1 he1)
          rw [_c1, Finset.mem_insert] at he2
          have hb_eq : b1 = b2 := by
            rcases he2 with h | h
            . rcases Sym2.eq_iff.mp h with ⟨_, hbb⟩ | ⟨hab, _⟩
              . exact hbb
              . exfalso; exact ha_not2 (by simp [hab])
            . exfalso; exact ha_not2 (_b2 h).1
          subst hb_eq
          congr 1
          let E' := E.erase s(a, b1)
          have hsub1' : _a2 (b1 :: t1') ⊆ E' := by
            intro e he
            refine Finset.mem_erase.mpr ⟨?_, hsub1 (by rw [_c1]; exact Finset.mem_insert_of_mem he)⟩
            intro heq
            rw [heq] at he
            exact ha_not1 (_b2 he).1
          have hsub2' : _a2 (b1 :: t2') ⊆ E' := by
            intro e he
            refine Finset.mem_erase.mpr ⟨?_, hsub2 (by rw [_c1]; exact Finset.mem_insert_of_mem he)⟩
            intro heq
            rw [heq] at he
            exact ha_not2 (_b2 he).1
          have hdeg1' : ∀ v ∈ b1 :: t1', ∀ u, s(v, u) ∈ E' -> s(v, u) ∈ _a2 (b1 :: t1') := by
            intro v hv u hvu
            have hne := (Finset.mem_erase.mp hvu).1
            have hin := hdeg1 v (List.mem_cons_of_mem a hv) u (Finset.mem_of_mem_erase hvu)
            rw [_c1, Finset.mem_insert] at hin
            exact hin.resolve_left hne
          have hdeg2' : ∀ v ∈ b1 :: t2', ∀ u, s(v, u) ∈ E' -> s(v, u) ∈ _a2 (b1 :: t2') := by
            intro v hv u hvu
            have hne := (Finset.mem_erase.mp hvu).1
            have hin := hdeg2 v (List.mem_cons_of_mem a hv) u (Finset.mem_of_mem_erase hvu)
            rw [_c1, Finset.mem_insert] at hin
            exact hin.resolve_left hne
          exact ih (List.nodup_cons.mp hn1).2 (List.nodup_cons.mp hn2).2
            (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) rfl hsub1' hsub2' hdeg1' hdeg2'
lemma _v1 {L1 L2 : List Pt} (h1 : L1.Nodup) (h2 : L2.Nodup)
    (hne1 : L1 ≠ []) (hne2 : L2 ≠ [])
    (hhead : L1.head hne1 = L2.head hne2)
    (hedges : _a2 L1 = _a2 L2) : L1 = L2 :=
  _i0 h1 h2 hne1 hne2 hhead (by rw [hedges]) (Finset.Subset.refl _)
    (fun _ _ _ h => by rwa [hedges]) (fun _ _ _ h => h)
def _a1 (p : Pt) (c : Fin 3) (v : ℤ) : Pt := Function.update p c v
@[simp] lemma setCoord_same (p : Pt) (c : Fin 3) (v : ℤ) : _a1 p c v c = v := by
  simp [_a1]
lemma _a3 (p : Pt) {c k : Fin 3} (h : k ≠ c) (v : ℤ) : _a1 p c v k = p k := by
  simp [_a1, h]
lemma _e7 (p : Pt) (c : Fin 3) (v1 v2 : ℤ) :
    _a1 (_a1 p c v1) c v2 = _a1 p c v2 := by
  ext k
  by_cases h : k = c
  . subst h; simp
  . simp [_a3 _ h]
lemma _c7 (p : Pt) (c : Fin 3) : _a1 p c (p c) = p := by
  ext k
  by_cases h : k = c
  . subst h; simp
  . simp [_a3 _ h]
lemma _b4 (p : Pt) (c : Fin 3) (v : ℤ) :
    Adjacent (_a1 p c v) (_a1 p c (v + 1)) := by
  rw [_c8]
  refine ⟨c, Or.inl ?_⟩
  ext k
  by_cases h : k = c
  . subst h; simp [_a9]
  . simp [_a3 _ h, _a9, h]
lemma _c5 {x y : Pt} {c : Fin 3} (hadj : Adjacent x y) (hxy : x c ≠ y c) :
    (y = _a1 x c (x c + 1) /\ y c = x c + 1) \/ (y = _a1 x c (x c - 1) /\ y c = x c - 1) := by
  rcases (_c8 x y).mp hadj with ⟨c', heq | heq⟩
  . have hc : c' = c := by
      by_contra hne
      have := congrFun heq c
      simp [_a9, Ne.symm hne] at this
      exact hxy this.symm
    subst c'
    left
    refine ⟨?_, ?_⟩
    . ext k; by_cases hk : k = c
      . subst k; simp [heq, _a9]
      . simp [heq, _a9, hk, _a3 _ hk]
    . have := congrFun heq c; simp [_a9] at this; omega
  . have hc : c' = c := by
      by_contra hne
      have := congrFun heq c
      simp [_a9, Ne.symm hne] at this
      exact hxy this
    subst c'
    right
    refine ⟨?_, ?_⟩
    . ext k; by_cases hk : k = c
      . subst k; have := congrFun heq c; simp [_a9] at this; simp [_a1]; omega
      . have := congrFun heq k; simp [_a9, hk] at this; simp [_a3 _ hk, this]
    . have := congrFun heq c; simp [_a9] at this; omega
def _c3 (c : Fin 3) (h : ℤ) (p : Pt) : Pt :=
  if p c <= h then p else _a1 p c (p c + 3)
def _l1 (c : Fin 3) (h : ℤ) (p : Pt) : Pt :=
  if p c <= h then p else _a1 p c (p c - 3)
lemma _a7 (c : Fin 3) (h : ℤ) (p : Pt) :
    _c3 c h p c = if p c <= h then p c else p c + 3 := by
  unfold _c3; split_ifs <;> simp
lemma _b0 (c : Fin 3) (h : ℤ) (p : Pt) {k : Fin 3} (hk : k ≠ c) :
    _c3 c h p k = p k := by
  unfold _c3; split_ifs <;> simp [_a3 _ hk]
lemma _e2 (c : Fin 3) (h : ℤ) (p : Pt) :
    _l1 c h (_c3 c h p) = p := by
  ext k
  by_cases hk : k = c
  . subst k
    unfold _l1 _c3
    by_cases h1 : p c <= h
    . simp [h1]
    . simp only [h1, ↓reduceIte, setCoord_same, show ¬ (p c + 3 <= h) by omega]
      omega
  . unfold _l1 _c3
    split_ifs <;> simp [_a3 _ hk]
lemma _g0 (c : Fin 3) (h : ℤ) : Function.Injective (_c3 c h) :=
  Function.LeftInverse.injective (_e2 c h)
lemma _d4 (c : Fin 3) (h : ℤ) (p : Pt) :
    _c3 c h p c <= h \/ h + 4 <= _c3 c h p c := by
  rw [_a7]
  split_ifs <;> omega
lemma _u7 (c : Fin 3) (h : ℤ) (x y : Pt) :
    ∑ k : Fin 3, |x k - y k| <= ∑ k : Fin 3, |_c3 c h x k - _c3 c h y k| := by
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : k = c
  . subst k
    rw [_a7, _a7]
    by_cases hx : x c <= h <;> by_cases hy : y c <= h
    . simp only [hx, hy, ↓reduceIte, le_rfl]
    . simp only [hx, hy, ↓reduceIte]
      rw [abs_of_neg (by omega), abs_of_neg (by omega)]; omega
    . simp only [hx, hy, ↓reduceIte]
      rw [abs_of_pos (by omega), abs_of_pos (by omega)]; omega
    . simp only [hx, hy, ↓reduceIte]
      have : x c + 3 - (y c + 3) = x c - y c := by omega
      rw [this]
  . rw [_b0 c h x hk, _b0 c h y hk]
lemma _l9 (c : Fin 3) (h : ℤ) {x y : Pt} (hxy : x ≠ y) (hna : ¬ Adjacent x y) :
    ¬ Adjacent (_c3 c h x) (_c3 c h y) := by
  intro hadj
  have hle := _u7 c h x y
  unfold Adjacent at hadj hna
  have hpos : 1 <= ∑ k : Fin 3, |x k - y k| := by
    have hex : ∃ k : Fin 3, x k ≠ y k := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    rcases hex with ⟨k, hk⟩
    have h1 : 1 <= |x k - y k| := by
      rcases lt_or_gt_of_ne hk with hlt | hgt
      . rw [abs_of_neg (by omega)]; omega
      . rw [abs_of_pos (by omega)]; omega
    have h2 : |x k - y k| <= ∑ j : Fin 3, |x j - y j| :=
      Finset.single_le_sum (f := fun j => |x j - y j|) (fun j _ => abs_nonneg _) (Finset.mem_univ k)
    omega
  omega
lemma _h6 (c : Fin 3) (h : ℤ) {x y : Pt} (hadj : Adjacent x y)
    (hns : ¬ (x c = h /\ y c = h + 1) /\ ¬ (x c = h + 1 /\ y c = h)) :
    Adjacent (_c3 c h x) (_c3 c h y) := by
  have hc := _e5 hadj c
  have hdiff : -1 <= x c - y c /\ x c - y c <= 1 := abs_le.mp hc
  have hsame : (x c <= h ↔ y c <= h) := by omega
  unfold Adjacent at hadj ⊢
  rw [← hadj]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k = c
  . subst k
    rw [_a7, _a7]
    by_cases hx : x c <= h
    . simp [hx, hsame.mp hx]
    . have hy : ¬ (y c <= h) := fun h => hx (hsame.mpr h)
      simp [hx, hy]
  . rw [_b0 c h x hk, _b0 c h y hk]
noncomputable def _d6 (c : Fin 3) (h : ℤ) (V : Finset Pt) : ℕ :=
  (V.filter fun v => v c = h /\ _a1 v c (h + 1) ∈ V).card
lemma _t5 (c : Fin 3) (H : Finset ℤ) (V : Finset Pt) :
    ∑ h ∈ H, _d6 c h V <= V.card := by
  unfold _d6
  rw [← Finset.card_biUnion]
  . refine Finset.card_le_card ?_
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨h, _, hv'⟩
    exact (Finset.mem_filter.mp hv').1
  . intro h1 _ h2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have e1 := (Finset.mem_filter.mp hv1).2.1
    have e2 := (Finset.mem_filter.mp hv2).2.1
    exact hne (e1.symm.trans e2)
lemma _m4 (c : Fin 3) (H : Finset ℤ) (hH : H.Nonempty) (V : Finset Pt) :
    ∃ h ∈ H, _d6 c h V * H.card <= V.card := by
  obtain ⟨h, hh, hmin⟩ := Finset.exists_min_image H (fun x => _d6 c x V) hH
  refine ⟨h, hh, ?_⟩
  have hsum := _t5 c H V
  have hle : H.card * _d6 c h V <= ∑ x ∈ H, _d6 c x V := by
    calc H.card * _d6 c h V = ∑ _x ∈ H, _d6 c h V := by simp
      _ <= ∑ x ∈ H, _d6 c x V := Finset.sum_le_sum fun x hx => hmin x hx
  linarith
noncomputable def _a5 (c : Fin 3) (h : ℤ) : List Pt -> List Pt
  | [] => []
  | [x] => [_c3 c h x]
  | x :: y :: rest =>
      let sx := _c3 c h x
      let tail := _a5 c h (y :: rest)
      if Adjacent x y /\ x c = h /\ y c = h + 1 then
        sx :: _a1 x c (h + 1) :: _a1 x c (h + 2) :: _a1 x c (h + 3) :: tail
      else if Adjacent x y /\ x c = h + 1 /\ y c = h then
        sx :: _a1 y c (h + 3) :: _a1 y c (h + 2) :: _a1 y c (h + 1) :: tail
      else
        sx :: tail
noncomputable def _f0 (c : Fin 3) (h : ℤ) : List Pt -> ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest =>
      (if Adjacent x y /\ ((x c = h /\ y c = h + 1) \/ (x c = h + 1 /\ y c = h)) then 1 else 0) +
        _f0 c h (y :: rest)
lemma _f3 {c : Fin 3} {h : ℤ} {L : List Pt} (hL : L ≠ []) :
    _a5 c h L ≠ [] := by
  cases L with
  | nil => contradiction
  | cons x t =>
    cases t with
    | nil => simp [_a5]
    | cons y rest => simp only [_a5]; split_ifs <;> simp
lemma _j1 {c : Fin 3} {h : ℤ} {L : List Pt} (hL : L ≠ []) :
    (_a5 c h L).head (_f3 hL) = _c3 c h (L.head hL) := by
  cases L with
  | nil => contradiction
  | cons x t =>
    cases t with
    | nil => simp [_a5]
    | cons y rest => simp only [_a5]; split_ifs <;> simp
lemma _o2 {c : Fin 3} {h : ℤ} {L : List Pt} (hL : L ≠ []) :
    (_a5 c h L).getLast (_f3 hL) = _c3 c h (L.getLast hL) := by
  induction L with
  | nil => contradiction
  | cons x t ih =>
    cases t with
    | nil => simp [_a5]
    | cons y rest =>
      have ht : y :: rest ≠ [] := List.cons_ne_nil _ _
      simp only [_a5, List.getLast_cons ht]
      split_ifs <;> simp [List.getLast_cons, _f3 ht, ih ht]
lemma _j6 (c : Fin 3) (h : ℤ) (L : List Pt) :
    (_a5 c h L).length = L.length + 3 * _f0 c h L := by
  induction L with
  | nil => simp [_a5, _f0]
  | cons x t ih =>
    cases t with
    | nil => simp [_a5, _f0]
    | cons y rest =>
      simp only [_a5, _f0]
      by_cases h1 : Adjacent x y /\ x c = h /\ y c = h + 1
      . have hor : Adjacent x y /\ ((x c = h /\ y c = h + 1) \/ (x c = h + 1 /\ y c = h)) :=
          ⟨h1.1, Or.inl h1.2⟩
        rw [if_pos h1, if_pos hor]
        simp only [List.length_cons] at ih ⊢
        omega
      . by_cases h2 : Adjacent x y /\ x c = h + 1 /\ y c = h
        . have hor : Adjacent x y /\ ((x c = h /\ y c = h + 1) \/ (x c = h + 1 /\ y c = h)) :=
            ⟨h2.1, Or.inr h2.2⟩
          rw [if_neg h1, if_pos h2, if_pos hor]
          simp only [List.length_cons] at ih ⊢
          omega
        . have hnor : ¬ (Adjacent x y /\ ((x c = h /\ y c = h + 1) \/ (x c = h + 1 /\ y c = h))) := by
            rintro ⟨ha, hc | hc⟩
            . exact h1 ⟨ha, hc⟩
            . exact h2 ⟨ha, hc⟩
          rw [if_neg h1, if_neg h2, if_neg hnor]
          simp only [List.length_cons] at ih ⊢
          omega
lemma _c4 (c : Fin 3) (h : ℤ) (L : List Pt) (p : Pt) :
    p ∈ _a5 c h L ↔
      (∃ x ∈ L, p = _c3 c h x) ∨
      (∃ (q : Pt), q c = h /\ s(q, _a1 q c (h + 1)) ∈ _a6 L ∧
        (p = _a1 q c (h + 1) \/ p = _a1 q c (h + 2) \/ p = _a1 q c (h + 3))) := by
  induction L with
  | nil =>
    simp [_a5, _a6, _a2]
  | cons x t ih =>
    cases t with
    | nil =>
      simp [_a5, _a6, _a2]
    | cons y rest =>
      simp only [_a5]
      have hre : _a6 (x :: y :: rest) =
          if Adjacent x y then insert s(x, y) (_a6 (y :: rest)) else _a6 (y :: rest) := by
        unfold _a6
        rw [_c1, Finset.filter_insert]
        rfl
      split_ifs with h1 h2
      . have hy_eq : y = _a1 x c (h + 1) := by
          rcases _c5 h1.1 (by omega : x c ≠ y c) with ⟨hy, _⟩ | ⟨_, hyc⟩
          . rw [h1.2.1] at hy; exact hy
          . omega
        simp only [List.mem_cons, ih, hre, h1.1, ↓reduceIte, Finset.mem_insert]
        constructor
        . rintro (rfl | rfl | rfl | rfl | ⟨u, hu, rfl⟩ | ⟨q, hqc, hqe, hqp⟩)
          . exact Or.inl ⟨x, Or.inl rfl, rfl⟩
          . exact Or.inr ⟨x, h1.2.1, Or.inl (by rw [hy_eq]), Or.inl rfl⟩
          . exact Or.inr ⟨x, h1.2.1, Or.inl (by rw [hy_eq]), Or.inr (Or.inl rfl)⟩
          . exact Or.inr ⟨x, h1.2.1, Or.inl (by rw [hy_eq]), Or.inr (Or.inr rfl)⟩
          . exact Or.inl ⟨u, Or.inr hu, rfl⟩
          . exact Or.inr ⟨q, hqc, Or.inr hqe, hqp⟩
        . rintro (⟨u, rfl | hu', rfl⟩ | ⟨q, hqc, hqe | hqe, hqp⟩)
          . exact Or.inl rfl
          . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, hu', rfl⟩))))
          . have hqx : q = x := by
              rw [hy_eq] at hqe
              rcases Sym2.eq_iff.mp hqe with ⟨hqx, _⟩ | ⟨hqy, _⟩
              . exact hqx
              . exfalso; have := congrFun hqy c; simp [hqc] at this
            subst hqx
            rcases hqp with rfl | rfl | rfl
            . exact Or.inr (Or.inl rfl)
            . exact Or.inr (Or.inr (Or.inl rfl))
            . exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, hqc, hqe, hqp⟩))))
      . have hx_eq : x = _a1 y c (h + 1) := by
          rcases _c5 (_a4 h2.1) (by omega : y c ≠ x c) with ⟨hx, _⟩ | ⟨_, hxc⟩
          . rw [h2.2.2] at hx; exact hx
          . omega
        simp only [List.mem_cons, ih, hre, h2.1, ↓reduceIte, Finset.mem_insert]
        constructor
        . rintro (rfl | rfl | rfl | rfl | ⟨u, hu, rfl⟩ | ⟨q, hqc, hqe, hqp⟩)
          . exact Or.inl ⟨x, Or.inl rfl, rfl⟩
          . exact Or.inr ⟨y, h2.2.2, Or.inl (by rw [hx_eq, Sym2.eq_swap]), Or.inr (Or.inr rfl)⟩
          . exact Or.inr ⟨y, h2.2.2, Or.inl (by rw [hx_eq, Sym2.eq_swap]), Or.inr (Or.inl rfl)⟩
          . exact Or.inr ⟨y, h2.2.2, Or.inl (by rw [hx_eq, Sym2.eq_swap]), Or.inl rfl⟩
          . exact Or.inl ⟨u, Or.inr hu, rfl⟩
          . exact Or.inr ⟨q, hqc, Or.inr hqe, hqp⟩
        . rintro (⟨u, rfl | hu', rfl⟩ | ⟨q, hqc, hqe | hqe, hqp⟩)
          . exact Or.inl rfl
          . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, hu', rfl⟩))))
          . have hqy : q = y := by
              rw [hx_eq] at hqe
              rcases Sym2.eq_iff.mp hqe with ⟨hqx, _⟩ | ⟨hqy, _⟩
              . exfalso; have := congrFun hqx c; simp [hqc] at this
              . exact hqy
            subst hqy
            rcases hqp with rfl | rfl | rfl
            . exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            . exact Or.inr (Or.inr (Or.inl rfl))
            . exact Or.inr (Or.inl rfl)
          . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, hqc, hqe, hqp⟩))))
      . simp only [List.mem_cons, ih, hre]
        constructor
        . rintro (rfl | ⟨u, hu, rfl⟩ | ⟨q, hqc, hqe, hqp⟩)
          . exact Or.inl ⟨x, Or.inl rfl, rfl⟩
          . exact Or.inl ⟨u, Or.inr hu, rfl⟩
          . refine Or.inr ⟨q, hqc, ?_, hqp⟩
            split_ifs
            . exact Finset.mem_insert_of_mem hqe
            . exact hqe
        . rintro (⟨u, rfl | hu', rfl⟩ | ⟨q, hqc, hqe, hqp⟩)
          . exact Or.inl rfl
          . exact Or.inr (Or.inl ⟨u, hu', rfl⟩)
          . by_cases ha : Adjacent x y
            . simp only [ha, ↓reduceIte, Finset.mem_insert] at hqe
              rcases hqe with hxy | hqe'
              . exfalso
                rcases Sym2.eq_iff.mp hxy with ⟨hqx, hqy⟩ | ⟨hqy, hqx⟩
                . apply h1
                  refine ⟨ha, ?_, ?_⟩
                  . rw [← hqx]; exact hqc
                  . rw [← hqy]; simp
                . apply h2
                  refine ⟨ha, ?_, ?_⟩
                  . rw [← hqx]; simp
                  . rw [← hqy]; exact hqc
              . exact Or.inr (Or.inr ⟨q, hqc, hqe', hqp⟩)
            . simp only [ha, ↓reduceIte] at hqe
              exact Or.inr (Or.inr ⟨q, hqc, hqe, hqp⟩)
lemma _o9 {c : Fin 3} {h : ℤ} {L : List Pt} (hnd : L.Nodup) :
    (_a5 c h L).Nodup := by
  induction L with
  | nil => simp [_a5]
  | cons x t ih =>
    cases t with
    | nil => simp [_a5]
    | cons y rest =>
      have hnd_tail : (y :: rest).Nodup := (List.nodup_cons.mp hnd).2
      have hx_not : x ∉ y :: rest := (List.nodup_cons.mp hnd).1
      have iht := ih hnd_tail
      have h_no_edge_x : ∀ q : Pt, s(q, _a1 q c (h + 1)) ∈ _a6 (y :: rest) →
          q ≠ x /\ _a1 q c (h + 1) ≠ x := by
        intro q hq
        have hp := _b2 (Finset.mem_filter.mp hq).1
        exact ⟨fun h => hx_not (h ▸ hp.1), fun h => hx_not (h ▸ hp.2)⟩
      have hnot_shift : _c3 c h x ∉ _a5 c h (y :: rest) := by
        rw [_c4]
        rintro (⟨u, hu, heq⟩ | ⟨q, _, _, hqp⟩)
        . exact hx_not (_g0 c h heq ▸ hu)
        . have hng := _d4 c h x
          rcases hqp with hq | hq | hq <;> (have := congrFun hq c; simp at this; omega)
      simp only [_a5]
      split_ifs with h1 h2
      . have hnot_gap : ∀ r : ℤ, r ∈ ({h + 1, h + 2, h + 3} : Finset ℤ) →
            _a1 x c r ∉ _a5 c h (y :: rest) := by
          intro r hr hmem
          rw [_c4] at hmem
          rcases hmem with ⟨u, _, heq⟩ | ⟨q, hqc, hqe, hqp⟩
          . have hng := _d4 c h u
            have := congrFun heq c; simp at this
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl | rfl <;> omega
          . have hqx : q = x := by
              ext k
              by_cases hk : k = c
              . subst hk; rw [hqc, h1.2.1]
              . rcases hqp with hq | hq | hq <;>
                  (have := congrFun hq k; simp [_a3 _ hk] at this; exact this.symm)
            exact (h_no_edge_x q hqe).1 hqx
        refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, iht⟩⟩⟩⟩
        . simp only [List.mem_cons, not_or]
          have hng := _d4 c h x
          refine ⟨fun heq => by have := congrFun heq c; simp at this; omega,
                  fun heq => by have := congrFun heq c; simp at this; omega,
                  fun heq => by have := congrFun heq c; simp at this; omega, hnot_shift⟩
        . simp only [List.mem_cons, not_or]
          refine ⟨fun heq => by have := congrFun heq c; simp at this,
                  fun heq => by have := congrFun heq c; simp at this,
                  hnot_gap (h + 1) (by simp)⟩
        . simp only [List.mem_cons, not_or]
          exact ⟨fun heq => by have := congrFun heq c; simp at this,
                 hnot_gap (h + 2) (by simp)⟩
        . exact hnot_gap (h + 3) (by simp)
      . have hx_eq : x = _a1 y c (h + 1) := by
          rcases _c5 (_a4 h2.1) (by omega : y c ≠ x c) with ⟨hx, _⟩ | ⟨_, hxc⟩
          . rw [h2.2.2] at hx; exact hx
          . omega
        have hnot_gap : ∀ r : ℤ, r ∈ ({h + 1, h + 2, h + 3} : Finset ℤ) →
            _a1 y c r ∉ _a5 c h (y :: rest) := by
          intro r hr hmem
          rw [_c4] at hmem
          rcases hmem with ⟨u, _, heq⟩ | ⟨q, hqc, hqe, hqp⟩
          . have hng := _d4 c h u
            have := congrFun heq c; simp at this
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl | rfl <;> omega
          . have hqy : q = y := by
              ext k
              by_cases hk : k = c
              . subst hk; rw [hqc, h2.2.2]
              . rcases hqp with hq | hq | hq <;>
                  (have := congrFun hq k; simp [_a3 _ hk] at this; exact this.symm)
            exact (h_no_edge_x q hqe).2 (by rw [hqy, hx_eq])
        refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, iht⟩⟩⟩⟩
        . simp only [List.mem_cons, not_or]
          have hng := _d4 c h x
          refine ⟨fun heq => by have := congrFun heq c; simp at this; omega,
                  fun heq => by have := congrFun heq c; simp at this; omega,
                  fun heq => by have := congrFun heq c; simp at this; omega, hnot_shift⟩
        . simp only [List.mem_cons, not_or]
          refine ⟨fun heq => by have := congrFun heq c; simp at this,
                  fun heq => by have := congrFun heq c; simp at this,
                  hnot_gap (h + 3) (by simp)⟩
        . simp only [List.mem_cons, not_or]
          exact ⟨fun heq => by have := congrFun heq c; simp at this,
                 hnot_gap (h + 2) (by simp)⟩
        . exact hnot_gap (h + 1) (by simp)
      . exact List.nodup_cons.mpr ⟨hnot_shift, iht⟩
lemma _o8 {c : Fin 3} {h : ℤ} {L : List Pt} {ev : Option (Sym2 Pt)}
    (hv : ValidPath L ev) :
    ValidPath (_a5 c h L) (ev.map (Sym2.map (_c3 c h))) := by
  have hnodup : (_a5 c h L).Nodup := _o9 hv.nodup
  have hlen : 2 <= (_a5 c h L).length := by
    rw [_j6]; have := hv.len_ge; omega
  have hev_na : ∀ e, ev.map (Sym2.map (_c3 c h)) = some e -> ¬ _s9 e := by
    intro e he
    cases ev with
    | none => simp at he
    | some e0 =>
      simp only [Option.map_some, Option.some.injEq] at he
      subst he
      have hna0 := hv.ev_nonadj e0 rfl
      refine Sym2.ind (fun x y => ?_) e0 hna0
      intro hna
      rw [Sym2.map_mk, _p3]
      by_cases hxy : x = y
      . subst hxy; exact _m7 _
      . exact _l9 c h hxy hna
  have hsteps : ∀ M : List Pt,
      (∀ i (hi : i + 1 < M.length), Adjacent M[i] M[i + 1] \/ ev = some s(M[i], M[i + 1])) →
      ∀ i (hi : i + 1 < (_a5 c h M).length),
        Adjacent (_a5 c h M)[i] (_a5 c h M)[i + 1] ∨
          ev.map (Sym2.map (_c3 c h)) = some s((_a5 c h M)[i], (_a5 c h M)[i + 1]) := by
    intro M
    induction M with
    | nil => intro _ i hi; simp [_a5] at hi
    | cons x t ih =>
      intro hM
      cases t with
      | nil => intro i hi; simp [_a5] at hi
      | cons y rest =>
        have hM_tail : ∀ i (hi : i + 1 < (y :: rest).length),
            Adjacent (y :: rest)[i] (y :: rest)[i + 1] \/ ev = some s((y :: rest)[i], (y :: rest)[i + 1]) := by
          intro i hi
          have h' := hM (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
          simpa only [List.getElem_cons_succ] using h'
        have hxy0 := hM 0 (by simp)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hxy0
        have iht := ih hM_tail
        have hhead_t : (_a5 c h (y :: rest))[0]'(by
            exact List.length_pos_of_ne_nil (_f3 (c := c) (h := h) (List.cons_ne_nil y rest))) = _c3 c h y := by
          have hne_t : _a5 c h (y :: rest) ≠ [] := _f3 (List.cons_ne_nil y rest)
          rw [← List.head_eq_getElem_zero hne_t, _j1 (List.cons_ne_nil y rest)]
          rfl
        simp only [_a5]
        split_ifs with h1 h2
        .
          have hy_eq : y = _a1 x c (h + 1) := by
            rcases _c5 h1.1 (by omega : x c ≠ y c) with ⟨hy, _⟩ | ⟨_, hyc⟩
            . rw [h1.2.1] at hy; exact hy
            . omega
          have hsy : _c3 c h y = _a1 x c (h + 4) := by
            unfold _c3; rw [if_neg (by omega), hy_eq, setCoord_same, _e7]
            congr 1; omega
          intro i hi
          rcases i with _ | _ | _ | _ | i'
          . left; simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            have : _c3 c h x = _a1 x c h := by
              unfold _c3; rw [if_pos (by omega), <- h1.2.1, _c7]
            rw [this]; exact _b4 x c h
          . left; simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            simpa [add_assoc] using _b4 x c (h + 1)
          . left; simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            simpa [add_assoc] using _b4 x c (h + 2)
          . left; simp only [List.getElem_cons_zero, List.getElem_cons_succ, hhead_t, hsy]
            simpa [add_assoc] using _b4 x c (h + 3)
          . exact iht i' (by simp only [List.length_cons] at hi; omega)
        .
          have hx_eq : x = _a1 y c (h + 1) := by
            rcases _c5 (_a4 h2.1) (by omega : y c ≠ x c) with ⟨hx, _⟩ | ⟨_, hxc⟩
            . rw [h2.2.2] at hx; exact hx
            . omega
          have hsx : _c3 c h x = _a1 y c (h + 4) := by
            unfold _c3; rw [if_neg (by omega), hx_eq, setCoord_same, _e7]
            congr 1; omega
          have hsy : _c3 c h y = _a1 y c h := by
            unfold _c3; rw [if_pos (by omega), <- h2.2.2, _c7]
          intro i hi
          rcases i with _ | _ | _ | _ | i'
          . left; simp only [List.getElem_cons_zero, List.getElem_cons_succ, hsx]
            exact _a4 (by simpa [add_assoc] using _b4 y c (h + 3))
          . left; simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            exact _a4 (by simpa [add_assoc] using _b4 y c (h + 2))
          . left; simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            exact _a4 (by simpa [add_assoc] using _b4 y c (h + 1))
          . left; simp only [List.getElem_cons_zero, List.getElem_cons_succ, hhead_t, hsy]
            exact _a4 (_b4 y c h)
          . exact iht i' (by simp only [List.length_cons] at hi; omega)
        .
          intro i hi
          cases i with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, hhead_t]
            rcases hxy0 with ha | hev
            . left
              exact _h6 c h ha
                ⟨fun hc => h1 ⟨ha, hc⟩, fun hc => h2 ⟨ha, hc⟩⟩
            . right
              rw [hev]
              simp [Sym2.map_mk]
          | succ i' =>
            exact iht i' (by simp only [List.length_cons] at hi; omega)
  exact ⟨hnodup, hlen, hev_na, hsteps L hv.step_valid⟩
lemma _m5 (c : Fin 3) (h : ℤ) {L : List Pt} (hnd : L.Nodup) :
    _f0 c h L ≤
      (L.toFinset.filter fun v => v c = h /\ s(v, _a1 v c (h + 1)) ∈ _a6 L).card := by
  induction L with
  | nil => simp [_f0]
  | cons x t ih =>
    cases t with
    | nil => simp [_f0]
    | cons y rest =>
      have hnd_t := (List.nodup_cons.mp hnd).2
      have hx_not := (List.nodup_cons.mp hnd).1
      have iht := ih hnd_t
      simp only [_f0]
      have hre : _a6 (x :: y :: rest) =
          if Adjacent x y then insert s(x, y) (_a6 (y :: rest)) else _a6 (y :: rest) := by
        unfold _a6; rw [_c1, Finset.filter_insert]; rfl
      have hsub : ((y :: rest).toFinset.filter fun v => v c = h /\ s(v, _a1 v c (h + 1)) ∈ _a6 (y :: rest)) ⊆
          ((x :: y :: rest).toFinset.filter fun v => v c = h /\ s(v, _a1 v c (h + 1)) ∈ _a6 (x :: y :: rest)) := by
        intro v hv
        simp only [Finset.mem_filter, List.mem_toFinset] at hv ⊢
        refine ⟨List.mem_cons_of_mem x hv.1, hv.2.1, ?_⟩
        rw [hre]; split_ifs
        . exact Finset.mem_insert_of_mem hv.2.2
        . exact hv.2.2
      split_ifs with hcross
      . rcases hcross with ⟨ha, ⟨hxh, hyh⟩ | ⟨hxh, hyh⟩⟩
        . have hy_eq : y = _a1 x c (h + 1) := by
            rcases _c5 ha (by omega : x c ≠ y c) with ⟨hy, _⟩ | ⟨_, hyc⟩
            . rw [hxh] at hy; exact hy
            . omega
          have hx_in : x ∈ ((x :: y :: rest).toFinset.filter fun v =>
              v c = h /\ s(v, _a1 v c (h + 1)) ∈ _a6 (x :: y :: rest)) := by
            simp only [Finset.mem_filter, List.mem_toFinset, List.mem_cons, true_or, true_and, hre, ha, ↓reduceIte, Finset.mem_insert]
            exact ⟨hxh, Or.inl (by rw [hy_eq])⟩
          have hx_notin : x ∉ ((y :: rest).toFinset.filter fun v =>
              v c = h /\ s(v, _a1 v c (h + 1)) ∈ _a6 (y :: rest)) := by
            simp only [Finset.mem_filter, List.mem_toFinset, not_and]
            intro h'; exact absurd h' hx_not
          have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hx_notin (heq ▸ hx_in)⟩)
          omega
        . have hx_eq : x = _a1 y c (h + 1) := by
            rcases _c5 (_a4 ha) (by omega : y c ≠ x c) with ⟨hx, _⟩ | ⟨_, hxc⟩
            . rw [hyh] at hx; exact hx
            . omega
          have hy_in : y ∈ ((x :: y :: rest).toFinset.filter fun v =>
              v c = h /\ s(v, _a1 v c (h + 1)) ∈ _a6 (x :: y :: rest)) := by
            simp only [Finset.mem_filter, List.mem_toFinset, List.mem_cons, true_or, or_true, true_and, hre, ha, ↓reduceIte, Finset.mem_insert]
            exact ⟨hyh, Or.inl (by rw [hx_eq, Sym2.eq_swap])⟩
          have hy_notin : y ∉ ((y :: rest).toFinset.filter fun v =>
              v c = h /\ s(v, _a1 v c (h + 1)) ∈ _a6 (y :: rest)) := by
            simp only [Finset.mem_filter, List.mem_toFinset, not_and]
            intro _ _ hre_y
            have hx_mem := (_b2 (Finset.mem_filter.mp hre_y).1).2
            exact hx_not (hx_eq ▸ hx_mem)
          have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hy_notin (heq ▸ hy_in)⟩)
          omega
      . have hcard := Finset.card_le_card hsub
        omega
lemma _n1 (c : Fin 3) (h : ℤ) {L : List Pt} (hnd : L.Nodup) :
    _f0 c h L <= _d6 c h L.toFinset := by
  refine (_m5 c h hnd).trans (Finset.card_le_card ?_)
  intro v hv
  simp only [Finset.mem_filter, List.mem_toFinset] at hv ⊢
  exact ⟨hv.1, hv.2.1, (_b2 (Finset.mem_filter.mp hv.2.2).1).2⟩
lemma _m9 (c : Fin 3) (h : ℤ) {L : List Pt} (hnd : L.Nodup) :
    _d7 L.toFinset + 6 * _f0 c h L ≤
      _d7 (_a5 c h L).toFinset + 2 * _d6 c h L.toFinset := by
  let V := L.toFinset
  let V' := (_a5 c h L).toFinset
  let P_all := (V ×ˢ V).filter fun p : Pt × Pt => Adjacent p.1 p.2
  let P_sep := P_all.filter fun p : Pt × Pt =>
    (p.1 c = h /\ p.2 c = h + 1) \/ (p.1 c = h + 1 /\ p.2 c = h)
  let P_keep := P_all.filter fun p : Pt × Pt =>
    ¬ ((p.1 c = h /\ p.2 c = h + 1) \/ (p.1 c = h + 1 /\ p.2 c = h))
  have hP_card : P_all.card = P_keep.card + P_sep.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
    congr 1; ext p; simp only [P_keep, P_sep, Finset.mem_union, Finset.mem_filter]; tauto
  have hP_sep_card : P_sep.card = 2 * _d6 c h V := by
    let S1 := P_sep.filter fun p => p.1 c = h
    let S2 := P_sep.filter fun p => p.1 c = h + 1
    have hU : P_sep = S1 ∪ S2 := by
      ext p; simp only [S1, S2, P_sep, Finset.mem_union, Finset.mem_filter]; tauto
    have hD : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [S1, S2, Finset.mem_filter] at h1 h2; omega
    have hS1 : S1.card = _d6 c h V := by
      unfold _d6
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      . intro p hp
        simp only [S1, P_sep, P_all, Finset.mem_filter, Finset.mem_product] at hp ⊢
        have hp2 : p.2 = _a1 p.1 c (h + 1) := by
          have hc2 : p.2 c = h + 1 := by omega
          rcases _c5 hp.1.1.2 (by omega : p.1 c ≠ p.2 c) with ⟨heq, _⟩ | ⟨_, hbad⟩
          . rw [hp.2] at heq; exact heq
          . omega
        exact ⟨hp.1.1.1.1, hp.2, hp2 ▸ hp.1.1.1.2⟩
      . intro p1 hp1 p2 hp2 heq
        simp only [S1, P_sep, P_all, Finset.mem_filter, Finset.mem_product] at hp1 hp2
        have h1 : p1.2 = _a1 p1.1 c (h + 1) := by
          have hc2 : p1.2 c = h + 1 := by omega
          rcases _c5 hp1.1.1.2 (by omega : p1.1 c ≠ p1.2 c) with ⟨h', _⟩ | ⟨_, h'⟩
          . rw [hp1.2] at h'; exact h'
          . omega
        have h2 : p2.2 = _a1 p2.1 c (h + 1) := by
          have hc2 : p2.2 c = h + 1 := by omega
          rcases _c5 hp2.1.1.2 (by omega : p2.1 c ≠ p2.2 c) with ⟨h', _⟩ | ⟨_, h'⟩
          . rw [hp2.2] at h'; exact h'
          . omega
        exact Prod.ext heq (by rw [h1, h2, heq])
      . intro v hv
        simp only [Finset.mem_filter] at hv
        refine ⟨(v, _a1 v c (h + 1)), ?_, rfl⟩
        simp only [S1, P_sep, P_all, Finset.mem_filter, Finset.mem_product]
        have hadj : Adjacent v (_a1 v c (h + 1)) := by
          conv_lhs => rw [← _c7 v c, hv.2.1]
          exact _b4 v c h
        exact ⟨⟨⟨⟨hv.1, hv.2.2⟩, hadj⟩, Or.inl ⟨hv.2.1, by simp⟩⟩, hv.2.1⟩
    have hS2 : S2.card = S1.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      . intro p hp
        simp only [S1, S2, P_sep, P_all, Finset.mem_filter, Finset.mem_product] at hp ⊢
        refine ⟨⟨⟨⟨hp.1.1.1.2, hp.1.1.1.1⟩, _a4 hp.1.1.2⟩, ?_⟩, ?_⟩
        . rcases hp.1.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩]
        . rcases hp.1.2 with ⟨h1, _⟩ | ⟨_, h2⟩
          . omega
          . exact h2
      . intro p1 _ p2 _ h'; exact Prod.ext (Prod.mk.inj h').2 (Prod.mk.inj h').1
      . intro p hp
        simp only [S1, S2, P_sep, P_all, Finset.mem_filter, Finset.mem_product] at hp ⊢
        refine ⟨(p.2, p.1), ⟨⟨⟨⟨hp.1.1.1.2, hp.1.1.1.1⟩, _a4 hp.1.1.2⟩, ?_⟩, ?_⟩, rfl⟩
        . rcases hp.1.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩]
        . rcases hp.1.2 with ⟨_, h2⟩ | ⟨h1, _⟩
          . exact h2
          . omega
    rw [hU, Finset.card_union_of_disjoint hD, hS2, hS1, two_mul]
  let Q_all := (V' ×ˢ V').filter fun p : Pt × Pt => Adjacent p.1 p.2
  let Q_bulk := P_keep.image fun p => (_c3 c h p.1, _c3 c h p.2)
  have hQ_bulk_sub : Q_bulk ⊆ Q_all := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    simp only [P_keep, P_all, Finset.mem_filter, Finset.mem_product] at hp
    simp only [Q_all, Finset.mem_filter, Finset.mem_product, V', List.mem_toFinset, _c4]
    refine ⟨⟨Or.inl ⟨p.1, List.mem_toFinset.mp hp.1.1.1, rfl⟩,
             Or.inl ⟨p.2, List.mem_toFinset.mp hp.1.1.2, rfl⟩⟩, ?_⟩
    exact _h6 c h hp.1.2 (not_or.mp hp.2)
  have hQ_bulk_card : Q_bulk.card = P_keep.card := by
    refine Finset.card_image_of_injective _ fun p1 p2 heq => ?_
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (_g0 c h heq.1) (_g0 c h heq.2)
  let C_cols := V.filter fun q => q c = h /\ s(q, _a1 q c (h + 1)) ∈ _a6 L
  have hC_ge : _f0 c h L <= C_cols.card := _m5 c h hnd
  let pairOf : Pt × Fin 6 -> Pt × Pt := fun ⟨q, idx⟩ =>
    match idx with
    | ⟨0, _⟩ => (_a1 q c h, _a1 q c (h + 1))
    | ⟨1, _⟩ => (_a1 q c (h + 1), _a1 q c h)
    | ⟨2, _⟩ => (_a1 q c (h + 1), _a1 q c (h + 2))
    | ⟨3, _⟩ => (_a1 q c (h + 2), _a1 q c (h + 1))
    | ⟨4, _⟩ => (_a1 q c (h + 2), _a1 q c (h + 3))
    | ⟨5, _⟩ => (_a1 q c (h + 3), _a1 q c (h + 2))
  let Q_pil := (C_cols ×ˢ (Finset.univ : Finset (Fin 6))).image pairOf
  have hQ_pil_sub : Q_pil ⊆ Q_all := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨⟨q, idx⟩, hqi, rfl⟩
    have hq := (Finset.mem_product.mp hqi).1
    simp only [C_cols, V, Finset.mem_filter, List.mem_toFinset] at hq
    simp only [Q_all, Finset.mem_filter, Finset.mem_product, V', List.mem_toFinset, _c4]
    have hq0 : _a1 q c h = _c3 c h q := by
      unfold _c3; rw [if_pos (by omega), <- hq.2.1, _c7]
    fin_cases idx <;> simp only [pairOf]
    . exact ⟨⟨Or.inl ⟨q, hq.1, hq0⟩, Or.inr ⟨q, hq.2.1, hq.2.2, Or.inl rfl⟩⟩, _b4 q c h⟩
    . exact ⟨⟨Or.inr ⟨q, hq.2.1, hq.2.2, Or.inl rfl⟩, Or.inl ⟨q, hq.1, hq0⟩⟩, _a4 (_b4 q c h)⟩
    . exact ⟨⟨Or.inr ⟨q, hq.2.1, hq.2.2, Or.inl rfl⟩, Or.inr ⟨q, hq.2.1, hq.2.2, Or.inr (Or.inl rfl)⟩⟩,
        by simpa [add_assoc] using _b4 q c (h + 1)⟩
    . exact ⟨⟨Or.inr ⟨q, hq.2.1, hq.2.2, Or.inr (Or.inl rfl)⟩, Or.inr ⟨q, hq.2.1, hq.2.2, Or.inl rfl⟩⟩,
        _a4 (by simpa [add_assoc] using _b4 q c (h + 1))⟩
    . exact ⟨⟨Or.inr ⟨q, hq.2.1, hq.2.2, Or.inr (Or.inl rfl)⟩, Or.inr ⟨q, hq.2.1, hq.2.2, Or.inr (Or.inr rfl)⟩⟩,
        by simpa [add_assoc] using _b4 q c (h + 2)⟩
    . exact ⟨⟨Or.inr ⟨q, hq.2.1, hq.2.2, Or.inr (Or.inr rfl)⟩, Or.inr ⟨q, hq.2.1, hq.2.2, Or.inr (Or.inl rfl)⟩⟩,
        _a4 (by simpa [add_assoc] using _b4 q c (h + 2))⟩
  have hQ_disj : Disjoint Q_bulk Q_pil := by
    rw [Finset.disjoint_left]
    intro p hpb hpp
    rcases Finset.mem_image.mp hpb with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hpp with ⟨⟨q, idx⟩, _, heq⟩
    have hng1 := _d4 c h a.1
    have hng2 := _d4 c h a.2
    have h1 := congrFun (Prod.mk.inj heq).1 c
    have h2 := congrFun (Prod.mk.inj heq).2 c
    fin_cases idx <;> simp only [pairOf, setCoord_same] at h1 h2 <;> omega
  have hQ_pil_card : Q_pil.card = 6 * C_cols.card := by
    have hinj : Set.InjOn pairOf (C_cols ×ˢ (Finset.univ : Finset (Fin 6)) : Finset (Pt × Fin 6)) := by
      intro ⟨q1, i1⟩ h1 ⟨q2, i2⟩ h2 heq
      have hq1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2.1
      have hq2 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2.1
      have hc1 := congrFun (Prod.mk.inj heq).1 c
      have hc2 := congrFun (Prod.mk.inj heq).2 c
      have hi_eq : i1 = i2 := by
        fin_cases i1 <;> fin_cases i2 <;> simp only [pairOf, setCoord_same] at hc1 hc2 <;> first | rfl | omega
      subst hi_eq
      have hq_eq : q1 = q2 := by
        ext k
        by_cases hk : k = c
        . subst k; dsimp only at hq1 hq2; rw [hq1, hq2]
        . have hk1 := congrFun (Prod.mk.inj heq).1 k
          fin_cases i1 <;> simpa [pairOf, _a3 _ hk] using hk1
      exact Prod.ext hq_eq rfl
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    ring
  have hle_all : Q_bulk.card + Q_pil.card <= Q_all.card := by
    rw [← Finset.card_union_of_disjoint hQ_disj]
    exact Finset.card_le_card (Finset.union_subset hQ_bulk_sub hQ_pil_sub)
  unfold _d7
  change P_all.card + 6 * _f0 c h L <= Q_all.card + 2 * _d6 c h V
  omega
noncomputable def _i2 (c : Fin 3) (h : ℤ) (G : Finset Pt × Finset (Sym2 Pt)) :
    Finset Pt × Finset (Sym2 Pt) :=
  let V := G.1
  let E := G.2
  let inGap : Pt -> Prop := fun v => h + 1 <= v c /\ v c <= h + 3
  let V_out := (V.filter fun v => ¬ inGap v).image (_l1 c h)
  let E_keep := (E.filter fun e => ∀ v ∈ e, ¬ inGap v).image (Sym2.map (_l1 c h))
  let E_pil := (V.filter fun v => v c = h + 2).image fun v =>
    s(_a1 v c h, _a1 v c (h + 1))
  (V_out, E_keep ∪ E_pil)
lemma _h8 (c : Fin 3) (h : ℤ) {L : List Pt} (e : Sym2 Pt) :
    e ∈ _a6 (_a5 c h L) ↔
      (∃ u v, s(u, v) ∈ _a6 L ∧
        ¬ ((u c = h /\ v c = h + 1) \/ (u c = h + 1 /\ v c = h)) ∧
        e = s(_c3 c h u, _c3 c h v)) ∨
      (∃ q, q c = h /\ s(q, _a1 q c (h + 1)) ∈ _a6 L ∧
        (e = s(_a1 q c h, _a1 q c (h + 1)) ∨
         e = s(_a1 q c (h + 1), _a1 q c (h + 2)) ∨
         e = s(_a1 q c (h + 2), _a1 q c (h + 3)) ∨
         e = s(_a1 q c (h + 3), _a1 q c (h + 4)))) := by
  induction L with
  | nil => simp [_a5, _a6, _a2]
  | cons x t ih =>
    cases t with
    | nil => simp [_a5, _a6, _a2]
    | cons y rest =>
      have hre : _a6 (x :: y :: rest) =
          if Adjacent x y then insert s(x, y) (_a6 (y :: rest)) else _a6 (y :: rest) := by
        unfold _a6; rw [_c1, Finset.filter_insert]; rfl
      have hne_t : _a5 c h (y :: rest) ≠ [] := _f3 (List.cons_ne_nil _ _)
      have hhd_t : (_a5 c h (y :: rest)).head hne_t = _c3 c h y := by
        rw [_j1 (List.cons_ne_nil _ _)]; rfl
      have hcons_re : ∀ (a : Pt) (M : List Pt) (hM : M ≠ []),
          _a6 (a :: M) =
            if Adjacent a (M.head hM) then insert s(a, M.head hM) (_a6 M) else _a6 M := by
        intro a M hM
        cases M with
        | nil => contradiction
        | cons b rest' =>
          unfold _a6; rw [_c1, Finset.filter_insert]; rfl
      simp only [_a5]
      split_ifs with h1 h2
      .
        have hy_eq : y = _a1 x c (h + 1) := by
          rcases _c5 h1.1 (by omega : x c ≠ y c) with ⟨hy, _⟩ | ⟨_, hyc⟩
          . rw [h1.2.1] at hy; exact hy
          . omega
        have hsx : _c3 c h x = _a1 x c h := by
          unfold _c3; rw [if_pos (by omega), <- h1.2.1, _c7]
        have hsy : _c3 c h y = _a1 x c (h + 4) := by
          unfold _c3; rw [if_neg (by omega), hy_eq, setCoord_same, _e7]
          congr 1; omega
        have ha0 : Adjacent (_a1 x c h) (_a1 x c (h + 1)) := _b4 x c h
        have ha1 : Adjacent (_a1 x c (h + 1)) (_a1 x c (h + 2)) := by
          simpa [add_assoc] using _b4 x c (h + 1)
        have ha2 : Adjacent (_a1 x c (h + 2)) (_a1 x c (h + 3)) := by
          simpa [add_assoc] using _b4 x c (h + 2)
        have ha3 : Adjacent (_a1 x c (h + 3)) (_a1 x c (h + 4)) := by
          simpa [add_assoc] using _b4 x c (h + 3)
        rw [hcons_re _ _ (List.cons_ne_nil _ _), hcons_re _ _ (List.cons_ne_nil _ _),
            hcons_re _ _ (List.cons_ne_nil _ _), hcons_re _ _ hne_t]
        simp only [List.head_cons, hhd_t, hsx, hsy, ha0, ha1, ha2, ha3, ↓reduceIte,
          Finset.mem_insert, ih, hre, h1.1]
        constructor
        . rintro (rfl | rfl | rfl | rfl | ⟨u, v, huv, hns, rfl⟩ | ⟨q, hqc, hqe, hqp⟩)
          . exact Or.inr ⟨x, h1.2.1, Or.inl (by rw [hy_eq]), Or.inl rfl⟩
          . exact Or.inr ⟨x, h1.2.1, Or.inl (by rw [hy_eq]), Or.inr (Or.inl rfl)⟩
          . exact Or.inr ⟨x, h1.2.1, Or.inl (by rw [hy_eq]), Or.inr (Or.inr (Or.inl rfl))⟩
          . exact Or.inr ⟨x, h1.2.1, Or.inl (by rw [hy_eq]), Or.inr (Or.inr (Or.inr rfl))⟩
          . exact Or.inl ⟨u, v, Or.inr huv, hns, rfl⟩
          . exact Or.inr ⟨q, hqc, Or.inr hqe, hqp⟩
        . rintro (⟨u, v, hxy | huv, hns, rfl⟩ | ⟨q, hqc, hxy | hqe, hqp⟩)
          . exfalso; rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            . exact hns (Or.inl h1.2)
            . exact hns (Or.inr ⟨h1.2.2, h1.2.1⟩)
          . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, v, huv, hns, rfl⟩))))
          . have hqx : q = x := by
              rw [hy_eq] at hxy
              rcases Sym2.eq_iff.mp hxy with ⟨hqx, _⟩ | ⟨hqy, _⟩
              . exact hqx
              . exfalso; have := congrFun hqy c; simp [hqc] at this
            subst hqx
            rcases hqp with rfl | rfl | rfl | rfl <;> tauto
          . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, hqc, hqe, hqp⟩))))
      .
        have hx_eq : x = _a1 y c (h + 1) := by
          rcases _c5 (_a4 h2.1) (by omega : y c ≠ x c) with ⟨hx, _⟩ | ⟨_, hxc⟩
          . rw [h2.2.2] at hx; exact hx
          . omega
        have hsx : _c3 c h x = _a1 y c (h + 4) := by
          unfold _c3; rw [if_neg (by omega), hx_eq, setCoord_same, _e7]
          congr 1; omega
        have hsy : _c3 c h y = _a1 y c h := by
          unfold _c3; rw [if_pos (by omega), <- h2.2.2, _c7]
        have ha0 : Adjacent (_a1 y c (h + 1)) (_a1 y c h) := _a4 (_b4 y c h)
        have ha1 : Adjacent (_a1 y c (h + 2)) (_a1 y c (h + 1)) :=
          _a4 (by simpa [add_assoc] using _b4 y c (h + 1))
        have ha2 : Adjacent (_a1 y c (h + 3)) (_a1 y c (h + 2)) :=
          _a4 (by simpa [add_assoc] using _b4 y c (h + 2))
        have ha3 : Adjacent (_a1 y c (h + 4)) (_a1 y c (h + 3)) :=
          _a4 (by simpa [add_assoc] using _b4 y c (h + 3))
        rw [hcons_re _ _ (List.cons_ne_nil _ _), hcons_re _ _ (List.cons_ne_nil _ _),
            hcons_re _ _ (List.cons_ne_nil _ _), hcons_re _ _ hne_t]
        simp only [List.head_cons, hhd_t, hsx, hsy, ha0, ha1, ha2, ha3,
          ↓reduceIte, Finset.mem_insert, ih, hre, h2.1]
        constructor
        . rintro (rfl | rfl | rfl | rfl | ⟨u, v, huv, hns, rfl⟩ | ⟨q, hqc, hqe, hqp⟩)
          . exact Or.inr ⟨y, h2.2.2, Or.inl (by rw [hx_eq, Sym2.eq_swap]), Or.inr (Or.inr (Or.inr Sym2.eq_swap))⟩
          . exact Or.inr ⟨y, h2.2.2, Or.inl (by rw [hx_eq, Sym2.eq_swap]), Or.inr (Or.inr (Or.inl Sym2.eq_swap))⟩
          . exact Or.inr ⟨y, h2.2.2, Or.inl (by rw [hx_eq, Sym2.eq_swap]), Or.inr (Or.inl Sym2.eq_swap)⟩
          . exact Or.inr ⟨y, h2.2.2, Or.inl (by rw [hx_eq, Sym2.eq_swap]), Or.inl Sym2.eq_swap⟩
          . exact Or.inl ⟨u, v, Or.inr huv, hns, rfl⟩
          . exact Or.inr ⟨q, hqc, Or.inr hqe, hqp⟩
        . rintro (⟨u, v, hxy | huv, hns, rfl⟩ | ⟨q, hqc, hxy | hqe, hqp⟩)
          . exfalso; rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            . exact hns (Or.inr h2.2)
            . exact hns (Or.inl ⟨h2.2.2, h2.2.1⟩)
          . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, v, huv, hns, rfl⟩))))
          . have hqy : q = y := by
              rw [hx_eq] at hxy
              rcases Sym2.eq_iff.mp hxy with ⟨hqx, _⟩ | ⟨hqy, _⟩
              . exfalso; have := congrFun hqx c; simp [hqc] at this
              . exact hqy
            subst hqy
            rcases hqp with rfl | rfl | rfl | rfl
            . exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
            . exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
            . exact Or.inr (Or.inl Sym2.eq_swap)
            . exact Or.inl Sym2.eq_swap
          . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, hqc, hqe, hqp⟩))))
      .
        rw [hcons_re _ _ hne_t, hhd_t]
        by_cases ha : Adjacent x y
        . have hns_xy : ¬ ((x c = h /\ y c = h + 1) \/ (x c = h + 1 /\ y c = h)) :=
            fun hor => hor.elim (fun hc => h1 ⟨ha, hc⟩) (fun hc => h2 ⟨ha, hc⟩)
          have hsa : Adjacent (_c3 c h x) (_c3 c h y) :=
            _h6 c h ha (not_or.mp hns_xy)
          simp only [hsa, ↓reduceIte, Finset.mem_insert, ih, hre, ha]
          constructor
          . rintro (rfl | ⟨u, v, huv, hns, rfl⟩ | ⟨q, hqc, hqe, hqp⟩)
            . exact Or.inl ⟨x, y, Or.inl rfl, hns_xy, rfl⟩
            . exact Or.inl ⟨u, v, Or.inr huv, hns, rfl⟩
            . exact Or.inr ⟨q, hqc, Or.inr hqe, hqp⟩
          . rintro (⟨u, v, hxy | huv, hns, rfl⟩ | ⟨q, hqc, hxy | hqe, hqp⟩)
            . rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              . exact Or.inl rfl
              . exact Or.inl Sym2.eq_swap
            . exact Or.inr (Or.inl ⟨u, v, huv, hns, rfl⟩)
            . exfalso
              rcases Sym2.eq_iff.mp hxy with ⟨hqx, hqy⟩ | ⟨hqy, hqx⟩
              . exact h1 ⟨ha, by rw [← hqx]; exact hqc, by rw [← hqy]; simp⟩
              . exact h2 ⟨ha, by rw [← hqx]; simp, by rw [← hqy]; exact hqc⟩
            . exact Or.inr (Or.inr ⟨q, hqc, hqe, hqp⟩)
        . have hnsa : ¬ Adjacent (_c3 c h x) (_c3 c h y) := by
            by_cases hxy : x = y
            . subst hxy; exact _m7 _
            . exact _l9 c h hxy ha
          simp only [hnsa, ↓reduceIte, ih, hre, ha]
lemma _k1 (c : Fin 3) (h : ℤ) (L : List Pt) :
    _i2 c h ((_a5 c h L).toFinset, _a6 (_a5 c h L)) =
      (L.toFinset, _a6 L) := by
  ext1
  .
    ext p
    simp only [_i2, Finset.mem_image, Finset.mem_filter, List.mem_toFinset,
      _c4]
    constructor
    . rintro ⟨w, ⟨⟨x, hx, rfl⟩ | ⟨q, _, _, hqp⟩, hng⟩, rfl⟩
      . rwa [_e2]
      . exfalso; rcases hqp with rfl | rfl | rfl <;> simp at hng
    . intro hp
      refine ⟨_c3 c h p, ⟨Or.inl ⟨p, hp, rfl⟩, ?_⟩, _e2 c h p⟩
      have := _d4 c h p
      omega
  .
    ext e
    simp only [_i2, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      List.mem_toFinset, _c4, _h8]
    constructor
    . rintro (⟨e', ⟨⟨u, v, huv, _, rfl⟩ | ⟨q, hqc, hqe, hqp⟩, hng⟩, rfl⟩ | ⟨v, ⟨⟨x, _, rfl⟩ | ⟨q, hqc, hqe, hqp⟩, hv2⟩, rfl⟩)
      . simpa [Sym2.map_mk, _e2] using huv
      . exfalso
        rcases hqp with rfl | rfl | rfl | rfl
        . have := hng (_a1 q c (h + 1)) (by simp); simp at this
        . have := hng (_a1 q c (h + 1)) (by simp); simp at this
        . have := hng (_a1 q c (h + 2)) (by simp); simp at this
        . have := hng (_a1 q c (h + 3)) (by simp); simp at this
      . exfalso; have := _d4 c h x; omega
      . rcases hqp with rfl | rfl | rfl
        . simp at hv2
        . simpa [_e7, <- hqc, _c7] using hqe
        . simp at hv2
    . intro he
      refine Sym2.ind (fun u v => ?_) e he
      intro huv
      by_cases hcross : (u c = h /\ v c = h + 1) \/ (u c = h + 1 /\ v c = h)
      . right
        have ha : Adjacent u v := (Finset.mem_filter.mp huv).2
        rcases hcross with ⟨huh, hvh⟩ | ⟨huh, hvh⟩
        . have hv_eq : v = _a1 u c (h + 1) := by
            rcases _c5 ha (by omega : u c ≠ v c) with ⟨hv, _⟩ | ⟨_, hvc⟩
            . rw [huh] at hv; exact hv
            . omega
          refine ⟨_a1 u c (h + 2), ⟨Or.inr ⟨u, huh, hv_eq ▸ huv, Or.inr (Or.inl rfl)⟩, by simp⟩, ?_⟩
          simp [_e7, <- huh, _c7, hv_eq]
        . have hu_eq : u = _a1 v c (h + 1) := by
            rcases _c5 (_a4 ha) (by omega : v c ≠ u c) with ⟨hu, _⟩ | ⟨_, huc⟩
            . rw [hvh] at hu; exact hu
            . omega
          refine ⟨_a1 v c (h + 2), ⟨Or.inr ⟨v, hvh, by rw [Sym2.eq_swap]; exact hu_eq ▸ huv, Or.inr (Or.inl rfl)⟩, by simp⟩, ?_⟩
          simp [_e7, <- hvh, _c7, hu_eq, Sym2.eq_swap]
      . left
        refine ⟨s(_c3 c h u, _c3 c h v), ⟨Or.inl ⟨u, v, huv, hcross, rfl⟩, ?_⟩, ?_⟩
        . intro w hw
          rcases Sym2.mem_iff.mp hw with rfl | rfl
          . have := _d4 c h u; omega
          . have := _d4 c h v; omega
        . simp [_e2]
lemma _q0 (c1 : Fin 3) (h1 : ℤ) (c2 : Fin 3) (h2 : ℤ)
    (hne : c1 ≠ c2 \/ h1 ≠ h2) {L : List Pt} (hnd : L.Nodup) :
    let h2' := if c1 = c2 /\ h1 < h2 then h2 + 3 else h2
    _d6 c2 h2' (_a5 c1 h1 L).toFinset ≤
      _d6 c2 h2 L.toFinset + 3 * _f0 c1 h1 L := by
  intro h2'
  unfold _d6
  let V' := (_a5 c1 h1 L).toFinset
  let A := V'.filter fun v => v c2 = h2' /\ _a1 v c2 (h2' + 1) ∈ V'
  let A_shift := A.filter fun v => ¬ (h1 + 1 <= v c1 /\ v c1 <= h1 + 3)
  let A_gap := A.filter fun v => h1 + 1 <= v c1 /\ v c1 <= h1 + 3
  have hA_eq : A.card = A_shift.card + A_gap.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1' h2' => h1' h2')]
    congr 1; ext v; simp only [A_shift, A_gap, Finset.mem_union, Finset.mem_filter]; tauto
  have hA_gap_le : A_gap.card <= 3 * _f0 c1 h1 L := by
    have hsub : A_gap ⊆ V'.filter (fun v => h1 + 1 <= v c1 /\ v c1 <= h1 + 3) :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    have hgap_card : (V'.filter fun v => h1 + 1 <= v c1 /\ v c1 <= h1 + 3).card = 3 * _f0 c1 h1 L := by
      have hbulk_card : (V'.filter fun v => ¬ (h1 + 1 <= v c1 /\ v c1 <= h1 + 3)).card = L.toFinset.card := by
        refine Finset.card_bij (fun v _ => _l1 c1 h1 v) ?_ ?_ ?_
        . intro v hv
          simp only [Finset.mem_filter, V', List.mem_toFinset, _c4] at hv ⊢
          rcases hv.1 with ⟨x, hx, rfl⟩ | ⟨q, _, _, hqp⟩
          . rwa [_e2]
          . exfalso; rcases hqp with rfl | rfl | rfl <;> simp at hv
        . intro v1 hv1 v2 hv2 heq
          simp only [Finset.mem_filter, V', List.mem_toFinset, _c4] at hv1 hv2
          rcases hv1.1 with ⟨x1, _, rfl⟩ | ⟨q, _, _, hqp⟩
          . rcases hv2.1 with ⟨x2, _, rfl⟩ | ⟨q2, _, _, hqp2⟩
            . rw [_e2, _e2] at heq; rw [heq]
            . exfalso; rcases hqp2 with rfl | rfl | rfl <;> simp at hv2
          . exfalso; rcases hqp with rfl | rfl | rfl <;> simp at hv1
        . intro x hx
          refine ⟨_c3 c1 h1 x, ?_, _e2 c1 h1 x⟩
          simp only [Finset.mem_filter, V', List.mem_toFinset, _c4]
          have := _d4 c1 h1 x
          exact ⟨Or.inl ⟨x, List.mem_toFinset.mp hx, rfl⟩, by omega⟩
      have htot : V'.card = (V'.filter fun v => h1 + 1 <= v c1 /\ v c1 <= h1 + 3).card +
          (V'.filter fun v => ¬ (h1 + 1 <= v c1 /\ v c1 <= h1 + 3)).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1' h2' => h2' h1')]
        congr 1; ext v; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hv_card : V'.card = L.length + 3 * _f0 c1 h1 L := by
        rw [List.toFinset_card_of_nodup (_o9 hnd), _j6]
      have hl_card : L.toFinset.card = L.length := List.toFinset_card_of_nodup hnd
      omega
    exact (Finset.card_le_card hsub).trans hgap_card.le
  have hA_shift_le : A_shift.card <= (L.toFinset.filter fun v => v c2 = h2 /\ _a1 v c2 (h2 + 1) ∈ L.toFinset).card := by
    refine Finset.card_le_card_of_injOn (_l1 c1 h1) ?_ ?_
    . intro v hv
      simp only [Finset.mem_coe, A_shift, A, Finset.mem_filter, V', List.mem_toFinset, _c4] at hv ⊢
      rcases hv.1.1 with ⟨x, hx, rfl⟩ | ⟨q, _, _, hqp⟩
      . rw [_e2]
        have hx_c2 : x c2 = h2 := by
          by_cases hceq : c1 = c2
          . subst c2
            have hsc := _a7 c1 h1 x
            rw [hv.1.2.1] at hsc
            dsimp only [h2'] at hsc
            split_ifs at hsc with hlt hxle hxle <;> omega
          . rw [_b0 c1 h1 x (Ne.symm hceq)] at hv
            have : h2' = h2 := by simp [h2', hceq]
            omega
        have hw_mem := hv.1.2.2
        have hw_ng : ¬ (h1 + 1 <= (_a1 (_c3 c1 h1 x) c2 (h2' + 1)) c1 ∧
            (_a1 (_c3 c1 h1 x) c2 (h2' + 1)) c1 <= h1 + 3) := by
          by_cases hceq : c1 = c2
          . subst c2
            simp only [setCoord_same]
            dsimp only [h2']
            split_ifs with hlt <;> omega
          . rw [_a3 _ hceq]
            exact hv.2
        rcases hw_mem with ⟨y, hy, hyeq⟩ | ⟨q, _, _, hqp⟩
        . have hy_eq : y = _a1 x c2 (h2 + 1) := by
            ext k
            by_cases hk : k = c2
            . subst k
              by_cases hceq : c1 = c2
              . subst c2
                have hsc := _a7 c1 h1 y
                rw [← hyeq, setCoord_same] at hsc
                dsimp only [h2'] at hsc
                split_ifs at hsc <;> simp <;> omega
              . have := congrFun hyeq c2
                rw [_b0 c1 h1 y (Ne.symm hceq)] at this
                have hh2' : h2' = h2 := by simp [h2', hceq]
                simp only [setCoord_same, hh2'] at this ⊢; exact this.symm
            . have := congrFun hyeq k
              rw [_a3 _ hk] at this
              by_cases hk1 : k = c1
              . subst k
                have h1x := _a7 c1 h1 x
                have h1y := _a7 c1 h1 y
                rw [← this] at h1y
                split_ifs at h1x h1y <;> simp [_a3 _ hk] <;> omega
              . rw [_b0 c1 h1 x hk1, _b0 c1 h1 y hk1] at this
                simp [_a3 _ hk, this]
          exact ⟨hx, hx_c2, hy_eq ▸ hy⟩
        . exfalso; rcases hqp with hq | hq | hq <;> (have := congrFun hq c1; simp at this; omega)
      . exfalso; rcases hqp with rfl | rfl | rfl <;> simp at hv
    . intro v1 hv1 v2 hv2 heq
      simp only [Finset.mem_coe, A_shift, A, Finset.mem_filter, V', List.mem_toFinset, _c4] at hv1 hv2
      rcases hv1.1.1 with ⟨x1, _, rfl⟩ | ⟨q, _, _, hqp⟩
      . rcases hv2.1.1 with ⟨x2, _, rfl⟩ | ⟨q2, _, _, hqp2⟩
        . rw [_e2, _e2] at heq; rw [heq]
        . exfalso; rcases hqp2 with rfl | rfl | rfl <;> simp at hv2
      . exfalso; rcases hqp with rfl | rfl | rfl <;> simp at hv1
  change A.card <= _ + 3 * _f0 c1 h1 L
  omega
end CollapsingWalks
namespace CollapsingWalks
open scoped Classical
def _d0 (c : Fin 3) (h : ℤ) (col : Pt) : Pt := _a1 col c (h + 1)
def _b6 (c : Fin 3) (h : ℤ) (col : Pt) : Pt := _a1 col c (h + 2)
def _d1 (c : Fin 3) (h : ℤ) (col : Pt) : Pt := _a1 col c (h + 3)
def _e1 (c : Fin 3) (h : ℤ) (col : Pt) : Pt := _a1 col c h
def _g8 (c : Fin 3) (h : ℤ) (col : Pt) : Pt := _a1 col c (h + 4)
lemma _l0 (c : Fin 3) (h : ℤ) (col : Pt) : Adjacent (_e1 c h col) (_d0 c h col) :=
  _b4 col c h
lemma _h2 (c : Fin 3) (h : ℤ) (col : Pt) : Adjacent (_d0 c h col) (_b6 c h col) := by
  simpa [_d0, _b6, add_assoc] using _b4 col c (h + 1)
lemma _h1 (c : Fin 3) (h : ℤ) (col : Pt) : Adjacent (_b6 c h col) (_d1 c h col) := by
  simpa [_b6, _d1, add_assoc] using _b4 col c (h + 2)
lemma _k9 (c : Fin 3) (h : ℤ) (col : Pt) : Adjacent (_d1 c h col) (_g8 c h col) := by
  simpa [_d1, _g8, add_assoc] using _b4 col c (h + 3)
def _a0 (c : Fin 3) (h : ℤ) (col : Pt) : Finset Pt :=
  {_d0 c h col, _b6 c h col, _d1 c h col}
def _b8 (p : Pt) (d : Fin 3) (sgn : ℤ) (k : ℤ) : Pt :=
  _a1 p d (p d + sgn * k)
lemma _p5 (p : Pt) (d : Fin 3) (sgn : ℤ) : _b8 p d sgn 0 = p := by
  simp [_b8, _c7]
lemma _f2 (p : Pt) (d : Fin 3) (sgn : ℤ) (k1 k2 : ℤ) :
    _b8 (_b8 p d sgn k1) d sgn k2 = _b8 p d sgn (k1 + k2) := by
  unfold _b8
  rw [setCoord_same, _e7]
  ring_nf
lemma _c2 (p : Pt) (d : Fin 3) (sgn k : ℤ) :
    _b8 p d sgn k d = p d + sgn * k := by
  simp [_b8]
lemma _c0 (p : Pt) {d k : Fin 3} (h : k ≠ d) (sgn m : ℤ) :
    _b8 p d sgn m k = p k := by
  simp [_b8, _a3 _ h]
lemma _e4 {p : Pt} {d : Fin 3} {sgn : ℤ} (hsgn : sgn = 1 \/ sgn = -1) :
    Adjacent p (_b8 p d sgn 1) := by
  rcases hsgn with rfl | rfl
  . have := _b4 p d (p d)
    simpa [_b8, _c7] using this
  . have := _a4 (_b4 p d (p d - 1))
    have heq : p d - 1 + 1 = p d := by omega
    rw [heq, _c7] at this
    simpa [_b8, sub_eq_add_neg] using this
lemma _g5 {c d : Fin 3} (hcd : c ≠ d) {col : Pt}
    {sgn : ℤ} (hsgn : sgn = 1 \/ sgn = -1) (r : ℤ) :
    Adjacent (_a1 col c r) (_a1 (_b8 col d sgn 1) c r) := by
  have hcomm : _a1 (_b8 col d sgn 1) c r = _b8 (_a1 col c r) d sgn 1 := by
    ext k
    by_cases hk1 : k = c
    . subst hk1; simp [_b8, _a3 _ hcd]
    . by_cases hk2 : k = d
      . subst hk2; simp [_b8, _a3 _ hk1]
      . simp [_b8, _a3 _ hk1, _a3 _ hk2]
  rw [hcomm]
  exact _e4 hsgn
def _d3 (c : Fin 3) (h : ℤ) (col : Pt) (L : List Pt) : Prop :=
  _d0 c h col ∉ L /\ _b6 c h col ∉ L /\ _d1 c h col ∉ L
def _c9 (c : Fin 3) (h : ℤ) (col : Pt) (L : List Pt) : Prop :=
  s(_e1 c h col, _d0 c h col) ∈ _a2 L ∧
  s(_d0 c h col, _b6 c h col) ∈ _a2 L ∧
  s(_b6 c h col, _d1 c h col) ∈ _a2 L ∧
  s(_d1 c h col, _g8 c h col) ∈ _a2 L
lemma _b5 {c : Fin 3} {h : ℤ} {col : Pt} {L : List Pt}
    (hp : _c9 c h col L) :
    _d0 c h col ∈ L /\ _b6 c h col ∈ L /\ _d1 c h col ∈ L :=
  ⟨(_b2 hp.1).2, (_b2 hp.2.1).2, (_b2 hp.2.2.1).2⟩
lemma _g7 {c : Fin 3} {h : ℤ} {col1 col2 : Pt}
    (hne : ∃ k : Fin 3, k ≠ c /\ col1 k ≠ col2 k) :
    Disjoint (_a0 c h col1) (_a0 c h col2) := by
  rcases hne with ⟨k, hkc, hk⟩
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  simp only [_a0, _d0, _b6, _d1, Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
  have h1 : v k = col1 k := by rcases hv1 with rfl | rfl | rfl <;> exact _a3 _ hkc _
  have h2 : v k = col2 k := by rcases hv2 with rfl | rfl | rfl <;> exact _a3 _ hkc _
  exact hk (h1.symm.trans h2)
lemma _c6 {L : List Pt} (hnd : L.Nodup) {i : ℕ} (hi : i < L.length)
    {u : Pt} (he : s(L[i], u) ∈ _a2 L) :
    (∃ (hpos : 0 < i), L[i - 1]'(by omega) = u) ∨
    (∃ (hlt : i + 1 < L.length), L[i + 1]'hlt = u) := by
  rcases _e3.mp he with ⟨j, hj, hseq⟩
  rcases Sym2.eq_iff.mp hseq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  . have hij : i = j := (List.Nodup.getElem_inj_iff hnd).mp h1
    subst hij
    exact Or.inr ⟨hj, h2.symm⟩
  . have hij : i = j + 1 := (List.Nodup.getElem_inj_iff hnd).mp h1
    have hj_eq : j = i - 1 := by omega
    refine Or.inl ⟨by omega, ?_⟩
    simp only [← hj_eq, h2]
lemma _j4 {c : Fin 3} {h : ℤ} {col : Pt} {L : List Pt}
    (hnd : L.Nodup) (hp : _c9 c h col L) :
    ∃ (idx : ℕ) (hlo : 2 <= idx) (hhi : idx + 2 < L.length),
      L[idx]'(by omega) = _b6 c h col ∧
      ((L[idx - 2]'(by omega) = _e1 c h col /\ L[idx - 1]'(by omega) = _d0 c h col ∧
        L[idx + 1]'(by omega) = _d1 c h col /\ L[idx + 2]'hhi = _g8 c h col) ∨
       (L[idx - 2]'(by omega) = _g8 c h col /\ L[idx - 1]'(by omega) = _d1 c h col ∧
        L[idx + 1]'(by omega) = _d0 c h col /\ L[idx + 2]'hhi = _e1 c h col)) := by
  have hM := (_b5 hp).2.1
  rcases List.mem_iff_getElem.mp hM with ⟨idx, hidx, hLidx⟩
  have hMB : s(L[idx], _d0 c h col) ∈ _a2 L := by rw [hLidx, Sym2.eq_swap]; exact hp.2.1
  have hMT : s(L[idx], _d1 c h col) ∈ _a2 L := by rw [hLidx]; exact hp.2.2.1
  have hBT_ne : _d0 c h col ≠ _d1 c h col := fun heq => by
    have := congrFun heq c; simp [_d0, _d1] at this
  have hloM_ne : _e1 c h col ≠ _b6 c h col := fun heq => by
    have := congrFun heq c; simp [_e1, _b6] at this
  have hhiM_ne : _g8 c h col ≠ _b6 c h col := fun heq => by
    have := congrFun heq c; simp [_g8, _b6] at this
  rcases _c6 hnd hidx hMB with ⟨hpos, hprevB⟩ | ⟨hlt, hnextB⟩
  .
    rcases _c6 hnd hidx hMT with ⟨_, hprevT⟩ | ⟨hlt, hnextT⟩
    . exfalso; exact hBT_ne (hprevB.symm.trans hprevT)
    .
      have hBlo : s(L[idx - 1]'(by omega), _e1 c h col) ∈ _a2 L := by
        rw [hprevB, Sym2.eq_swap]; exact hp.1
      have hidx2 : 2 <= idx /\ L[idx - 2]'(by omega) = _e1 c h col := by
        rcases _c6 hnd (by omega : idx - 1 < L.length) hBlo with ⟨hpos2, hprevlo⟩ | ⟨hlt2, hnextlo⟩
        . have heq2 : idx - 1 - 1 = idx - 2 := by omega
          exact ⟨by omega, by simpa [heq2] using hprevlo⟩
        . exfalso
          have heq1 : idx - 1 + 1 = idx := by omega
          simp only [heq1, hLidx] at hnextlo
          exact hloM_ne hnextlo.symm
      have hThi : s(L[idx + 1]'hlt, _g8 c h col) ∈ _a2 L := by
        rw [hnextT]; exact hp.2.2.2
      have hidx_hi : idx + 2 < L.length /\ L[idx + 2]'(by
          rcases _c6 hnd hlt hThi with ⟨_, hbad⟩ | ⟨hlt2, _⟩
          . exfalso; simp only [Nat.add_sub_cancel, hLidx] at hbad; exact hhiM_ne hbad.symm
          . exact hlt2) = _g8 c h col := by
        rcases _c6 hnd hlt hThi with ⟨_, hbad⟩ | ⟨hlt2, hnexthi⟩
        . exfalso; simp only [Nat.add_sub_cancel, hLidx] at hbad; exact hhiM_ne hbad.symm
        . exact ⟨hlt2, hnexthi⟩
      exact ⟨idx, hidx2.1, hidx_hi.1, hLidx, Or.inl ⟨hidx2.2, hprevB, hnextT, hidx_hi.2⟩⟩
  .
    rcases _c6 hnd hidx hMT with ⟨hpos, hprevT⟩ | ⟨_, hnextT⟩
    . have hThi : s(L[idx - 1]'(by omega), _g8 c h col) ∈ _a2 L := by
        rw [hprevT]; exact hp.2.2.2
      have hidx2 : 2 <= idx /\ L[idx - 2]'(by omega) = _g8 c h col := by
        rcases _c6 hnd (by omega : idx - 1 < L.length) hThi with ⟨hpos2, hprevhi⟩ | ⟨hlt2, hnexthi⟩
        . have heq2 : idx - 1 - 1 = idx - 2 := by omega
          exact ⟨by omega, by simpa [heq2] using hprevhi⟩
        . exfalso
          have heq1 : idx - 1 + 1 = idx := by omega
          simp only [heq1, hLidx] at hnexthi
          exact hhiM_ne hnexthi.symm
      have hBlo : s(L[idx + 1]'hlt, _e1 c h col) ∈ _a2 L := by
        rw [hnextB, Sym2.eq_swap]; exact hp.1
      have hidx_hi : idx + 2 < L.length /\ L[idx + 2]'(by
          rcases _c6 hnd hlt hBlo with ⟨_, hbad⟩ | ⟨hlt2, _⟩
          . exfalso; simp only [Nat.add_sub_cancel, hLidx] at hbad; exact hloM_ne hbad.symm
          . exact hlt2) = _e1 c h col := by
        rcases _c6 hnd hlt hBlo with ⟨_, hbad⟩ | ⟨hlt2, hnextlo⟩
        . exfalso; simp only [Nat.add_sub_cancel, hLidx] at hbad; exact hloM_ne hbad.symm
        . exact ⟨hlt2, hnextlo⟩
      exact ⟨idx, hidx2.1, hidx_hi.1, hLidx, Or.inr ⟨hidx2.2, hprevT, hnextB, hidx_hi.2⟩⟩
    . exfalso; exact hBT_ne (hnextB.symm.trans hnextT)
lemma _m1 {c : Fin 3} {h : ℤ} {col : Pt} {L : List Pt}
    (hnd : L.Nodup) (hp : _c9 c h col L) {e : Sym2 Pt}
    (he : e ∈ _a2 L) (htouch : ∃ v ∈ e, v ∈ _a0 c h col) :
    e = s(_e1 c h col, _d0 c h col) ∨
    e = s(_d0 c h col, _b6 c h col) ∨
    e = s(_b6 c h col, _d1 c h col) ∨
    e = s(_d1 c h col, _g8 c h col) := by
  obtain ⟨idx, hlo, hhi, hM, hwin⟩ := _j4 hnd hp
  rcases htouch with ⟨v, hve, hvs⟩
  induction e using Sym2.ind with
  | _ u w =>
    have hvuw := hve
    have hv_case : ∀ x y : Pt, s(x, y) ∈ _a2 L -> x ∈ _a0 c h col →
        s(x, y) = s(_e1 c h col, _d0 c h col) ∨
        s(x, y) = s(_d0 c h col, _b6 c h col) ∨
        s(x, y) = s(_b6 c h col, _d1 c h col) ∨
        s(x, y) = s(_d1 c h col, _g8 c h col) := by
      intro x y hxy hx
      simp only [_a0, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hwin with ⟨hL2, hL1, hR1, hR2⟩ | ⟨hL2, hL1, hR1, hR2⟩
      . rcases hx with rfl | rfl | rfl
        . rw [← hL1] at hxy
          rcases _c6 hnd (by omega) hxy with ⟨_, hprev⟩ | ⟨_, hnext⟩
          . have : idx - 1 - 1 = idx - 2 := by omega
            simp only [this, hL2] at hprev; left; rw [← hprev, Sym2.eq_swap]
          . have : idx - 1 + 1 = idx := by omega
            simp only [this, hM] at hnext; right; left; rw [← hnext]
        . rw [← hM] at hxy
          rcases _c6 hnd (by omega) hxy with ⟨_, hprev⟩ | ⟨_, hnext⟩
          . rw [hL1] at hprev; right; left; rw [← hprev, Sym2.eq_swap]
          . rw [hR1] at hnext; right; right; left; rw [← hnext]
        . rw [← hR1] at hxy
          rcases _c6 hnd (by omega) hxy with ⟨_, hprev⟩ | ⟨_, hnext⟩
          . simp only [Nat.add_sub_cancel, hM] at hprev; right; right; left; rw [← hprev, Sym2.eq_swap]
          . rw [hR2] at hnext; right; right; right; rw [← hnext]
      . rcases hx with rfl | rfl | rfl
        . rw [← hR1] at hxy
          rcases _c6 hnd (by omega) hxy with ⟨_, hprev⟩ | ⟨_, hnext⟩
          . simp only [Nat.add_sub_cancel, hM] at hprev; right; left; rw [← hprev]
          . rw [hR2] at hnext; left; rw [← hnext, Sym2.eq_swap]
        . rw [← hM] at hxy
          rcases _c6 hnd (by omega) hxy with ⟨_, hprev⟩ | ⟨_, hnext⟩
          . rw [hL1] at hprev; right; right; left; rw [← hprev]
          . rw [hR1] at hnext; right; left; rw [← hnext, Sym2.eq_swap]
        . rw [← hL1] at hxy
          rcases _c6 hnd (by omega) hxy with ⟨_, hprev⟩ | ⟨_, hnext⟩
          . have : idx - 1 - 1 = idx - 2 := by omega
            simp only [this, hL2] at hprev; right; right; right; rw [← hprev]
          . have : idx - 1 + 1 = idx := by omega
            simp only [this, hM] at hnext; right; right; left; rw [← hnext, Sym2.eq_swap]
    rcases Sym2.mem_iff.mp hvuw with rfl | rfl
    . exact hv_case v w he hvs
    . rw [Sym2.eq_swap] at he ⊢; exact hv_case v u he hvs
lemma _k8 {L : List Pt} {idx : ℕ} (h1 : 1 <= idx) (h2 : idx + 1 < L.length) :
    L = L.take (idx - 1) ++ [L[idx - 1]'(by omega), L[idx]'(by omega), L[idx + 1]'h2] ++ L.drop (idx + 2) := by
  refine List.ext_getElem ?_ fun k hk1 hk2 => ?_
  . simp; omega
  . simp only [List.append_assoc, List.getElem_append, List.length_take, List.length_cons,
      List.length_nil, List.getElem_take, List.getElem_drop]
    have hmin : min (idx - 1) L.length = idx - 1 := Nat.min_eq_left (by omega)
    simp only [hmin]
    split_ifs with hlt1 hlt2
    . rfl
    . have hk_sub : k - (idx - 1) < 3 := by omega
      rcases (show k - (idx - 1) = 0 \/ k - (idx - 1) = 1 \/ k - (idx - 1) = 2 by omega) with h0 | h1' | h2'
      . simp only [h0, List.getElem_cons_zero]; congr 1; omega
      . simp only [h1', List.getElem_cons_succ, List.getElem_cons_zero]; congr 1; omega
      . simp only [h2', List.getElem_cons_succ, List.getElem_cons_zero]; congr 1; omega
    . congr 1; omega
lemma _n0 {L : List Pt} {i1 i2 : ℕ}
    (h1 : 1 <= i1) (hsep : i1 + 3 <= i2) (h2 : i2 + 1 < L.length) :
    let P1 := L.take (i1 - 1)
    let S1 := [L[i1 - 1]'(by omega), L[i1]'(by omega), L[i1 + 1]'(by omega)]
    let P2 := (L.drop (i1 + 2)).take (i2 - 1 - (i1 + 2))
    let S2 := [L[i2 - 1]'(by omega), L[i2]'(by omega), L[i2 + 1]'h2]
    let P3 := L.drop (i2 + 2)
    L = P1 ++ S1 ++ P2 ++ S2 ++ P3 := by
  dsimp only
  have hfirst := _k8 h1 (by omega : i1 + 1 < L.length)
  have hdrop := _k8 (L := L.drop (i1 + 2)) (idx := i2 - (i1 + 2)) (by omega) (by simp; omega)
  have hS2 : [(L.drop (i1 + 2))[i2 - (i1 + 2) - 1]'(by simp; omega),
              (L.drop (i1 + 2))[i2 - (i1 + 2)]'(by simp; omega),
              (L.drop (i1 + 2))[i2 - (i1 + 2) + 1]'(by simp; omega)] =
             [L[i2 - 1]'(by omega), L[i2]'(by omega), L[i2 + 1]'h2] := by
    simp only [List.getElem_drop, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_⟩ <;> (congr 1; omega)
  have hP2_idx : i2 - (i1 + 2) - 1 = i2 - 1 - (i1 + 2) := by omega
  have hP3 : (L.drop (i1 + 2)).drop (i2 - (i1 + 2) + 2) = L.drop (i2 + 2) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hS2, hP2_idx, hP3] at hdrop
  conv_lhs => rw [hfirst, hdrop]
  simp [List.append_assoc]
lemma _b3 {A B : List Pt} {ev : Option (Sym2 Pt)}
    (hA : A ≠ []) (hB : B ≠ [])
    (hnd : (A ++ B).Nodup)
    (hev : ∀ e, ev = some e -> ¬ _s9 e)
    (hstepA : ∀ i (hi : i + 1 < A.length), Adjacent A[i] A[i + 1] \/ ev = some s(A[i], A[i + 1]))
    (hstepB : ∀ i (hi : i + 1 < B.length), Adjacent B[i] B[i + 1] \/ ev = some s(B[i], B[i + 1]))
    (hjoin : Adjacent (A.getLast hA) (B.head hB) \/ ev = some s(A.getLast hA, B.head hB)) :
    ValidPath (A ++ B) ev := by
  refine ⟨hnd, ?_, hev, fun i hi => ?_⟩
  . have := List.length_pos_of_ne_nil hA
    have := List.length_pos_of_ne_nil hB
    simp; omega
  . by_cases h1 : i + 1 < A.length
    . rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
      exact hstepA i h1
    . by_cases h2 : i + 1 = A.length
      . rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hiA : A[i]'(by omega) = A.getLast hA := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        have hiB : B[i + 1 - A.length]'(by simp at hi; omega) = B.head hB := by
          rw [List.head_eq_getElem_zero]; congr 1; omega
        rw [hiA, hiB]; exact hjoin
      . rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have := hstepB (i - A.length) (by simp at hi; omega)
        have hidx : i + 1 - A.length = i - A.length + 1 := by omega
        simpa [hidx] using this
lemma _a8 {L A B : List Pt} {ev : Option (Sym2 Pt)}
    (hv : ValidPath L ev) (heq : L = A ++ B) :
    (∀ i (hi : i + 1 < A.length), Adjacent A[i] A[i + 1] \/ ev = some s(A[i], A[i + 1])) ∧
    (∀ i (hi : i + 1 < B.length), Adjacent B[i] B[i + 1] \/ ev = some s(B[i], B[i + 1])) ∧
    (∀ (hA : A ≠ []) (hB : B ≠ []), Adjacent (A.getLast hA) (B.head hB) \/ ev = some s(A.getLast hA, B.head hB)) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun hA hB => ?_⟩
  . have h := hv.step_valid i (by rw [heq, List.length_append]; omega)
    simpa [heq, List.getElem_append_left (by omega : i < A.length), List.getElem_append_left hi] using h
  . have h := hv.step_valid (A.length + i) (by rw [heq, List.length_append]; omega)
    have h1 : A.length + i + 1 = A.length + (i + 1) := by omega
    simpa [heq, h1, List.getElem_append_right (by omega : A.length <= A.length + i),
      List.getElem_append_right (by omega : A.length <= A.length + (i + 1))] using h
  . have hApos := List.length_pos_of_ne_nil hA
    have hBpos := List.length_pos_of_ne_nil hB
    have h := hv.step_valid (A.length - 1) (by rw [heq, List.length_append]; omega)
    have h1 : A.length - 1 + 1 = A.length := by omega
    simp only [heq, h1, List.getElem_append_left (by omega : A.length - 1 < A.length),
      List.getElem_append_right (le_refl A.length), Nat.sub_self] at h
    rw [← List.getLast_eq_getElem hA, <- List.head_eq_getElem_zero hB] at h
    exact h
lemma _i5 {P : List Pt} {ev : Option (Sym2 Pt)}
    (hstep : ∀ i (hi : i + 1 < P.length), Adjacent P[i] P[i + 1] \/ ev = some s(P[i], P[i + 1])) :
    ∀ i (hi : i + 1 < P.reverse.length),
      Adjacent P.reverse[i] P.reverse[i + 1] \/ ev = some s(P.reverse[i], P.reverse[i + 1]) := by
  intro i hi
  rw [List.length_reverse] at hi
  simp only [List.getElem_reverse]
  have h1 : P.length - 1 - i = P.length - 2 - i + 1 := by omega
  have h2 : P.length - 1 - (i + 1) = P.length - 2 - i := by omega
  simp only [h1, h2]
  rcases hstep (P.length - 2 - i) (by omega) with ha | hev
  . exact Or.inl (_a4 ha)
  . right; rw [Sym2.eq_swap]; exact hev
structure LemmaRStepResult (c d : Fin 3) (h : ℤ) (sgn : ℤ) (ev : Option (Sym2 Pt))
    (L : List Pt) (delta : ℕ) (touched : Finset Pt) where
  L' : List Pt
  valid : ValidPath L' ev
  hne' : L' ≠ []
  head_eq : ∀ (hne : L ≠ []), L'.head hne' = _b8 (L.head hne) d sgn (delta : ℤ)
  last_eq : ∀ (hne : L ≠ []), L'.getLast hne' = L.getLast hne
  len_ge : L.length <= L'.length
  len_le : L'.length <= L.length + delta
  ordAdj_ge : _d7 L.toFinset + 2 * (L'.length - L.length) <= _d7 L'.toFinset
  ext_mem : ∀ v ∉ touched, v ∈ L' ↔ v ∈ L
  ext_edges : ∀ e, (∀ v ∈ e, v ∉ touched) -> (e ∈ _a2 L' ↔ e ∈ _a2 L)
  touched_sites_iff : ∀ k : ℕ, 1 <= k -> k <= delta →
    ∀ (hne : L ≠ []),
      let col := _b8 (L.head hne) d sgn (k : ℤ)
      (_d0 c h col ∈ L' /\ _b6 c h col ∈ L' /\ _d1 c h col ∈ L') ↔ _c9 c h col L
  pil_bulk_edges : ∀ k : ℕ, 1 <= k -> k <= delta →
    ∀ (hne : L ≠ []),
      let col := _b8 (L.head hne) d sgn (k : ℤ)
      _c9 c h col L →
        s(_e1 c h col, _d0 c h col) ∈ _a2 L' ∧
        s(_d1 c h col, _g8 c h col) ∈ _a2 L'
lemma _j0 {V : Finset Pt} {u w : Pt} (hu : u ∈ V) (hw : w ∉ V) (hadj : Adjacent u w) :
    _d7 V + 2 <= _d7 (insert w V) := by
  unfold _d7
  let S1 := (V ×ˢ V).filter fun p : Pt × Pt => Adjacent p.1 p.2
  let S2 : Finset (Pt × Pt) := {(u, w), (w, u)}
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hV := (Finset.mem_filter.mp hp1).1
    simp only [S2, Finset.mem_insert, Finset.mem_singleton] at hp2
    rcases hp2 with rfl | rfl
    . exact hw (Finset.mem_product.mp hV).2
    . exact hw (Finset.mem_product.mp hV).1
  have hcard2 : S2.card = 2 := by
    rw [Finset.card_pair]
    intro heq
    have : u = w := (Prod.mk.inj heq).1
    exact hw (this ▸ hu)
  have hsub : S1 ∪ S2 ⊆ ((insert w V) ×ˢ (insert w V)).filter fun p : Pt × Pt => Adjacent p.1 p.2 := by
    intro p hp
    simp only [Finset.mem_union, S1, S2, Finset.mem_filter, Finset.mem_product,
      Finset.mem_insert, Finset.mem_singleton] at hp ⊢
    rcases hp with ⟨⟨h1, h2⟩, ha⟩ | rfl | rfl
    . exact ⟨⟨Or.inr h1, Or.inr h2⟩, ha⟩
    . exact ⟨⟨Or.inr hu, Or.inl rfl⟩, hadj⟩
    . exact ⟨⟨Or.inl rfl, Or.inr hu⟩, _a4 hadj⟩
  calc S1.card + 2 = S1.card + S2.card := by rw [hcard2]
    _ = (S1 ∪ S2).card := (Finset.card_union_of_disjoint hdisj).symm
    _ <= (((insert w V) ×ˢ (insert w V)).filter fun p : Pt × Pt => Adjacent p.1 p.2).card :=
        Finset.card_le_card hsub
lemma _v4 {c d : Fin 3} (hcd : c ≠ d) {h : ℤ} {sgn : ℤ} (hsgn : sgn = 1 \/ sgn = -1)
    {ev : Option (Sym2 Pt)} {L : List Pt} (hv : ValidPath L ev) (hne : L ≠ [])
    (hmid : (L.head hne) c = h + 2)
    (hempty1 : _d3 c h (_b8 (L.head hne) d sgn 1) L) :
    Nonempty (LemmaRStepResult c d h sgn ev L 1 (_a0 c h (_b8 (L.head hne) d sgn 1))) := by
  let cur := L.head hne
  let col1 := _b8 cur d sgn 1
  have hcol1_mid : _b6 c h col1 = col1 := by
    unfold _b6
    have : col1 c = h + 2 := by dsimp only [col1]; rw [_c0 _ hcd]; exact hmid
    rw [← this, _c7]
  let L' := col1 :: L
  have hcol1_not : col1 ∉ L := by rw [← hcol1_mid]; exact hempty1.2.1
  have hadj_cur : Adjacent col1 cur := _a4 (_e4 hsgn)
  have hv' : ValidPath L' ev := by
    refine ⟨List.nodup_cons.mpr ⟨hcol1_not, hv.nodup⟩, by have := hv.len_ge; simp [L']; omega, hv.ev_nonadj, fun i hi => ?_⟩
    cases i with
    | zero =>
      left
      simp only [L', List.getElem_cons_zero, List.getElem_cons_succ]
      rw [← List.head_eq_getElem_zero hne]
      exact hadj_cur
    | succ i' =>
      simpa [L'] using hv.step_valid i' (by simp [L'] at hi; omega)
  refine ⟨⟨L', hv', List.cons_ne_nil _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  . intro _; simp [L', col1, cur]
  . intro _; exact List.getLast_cons hne
  . simp [L']
  . simp [L']
  . have hlen_sub : L'.length - L.length = 1 := by simp [L']
    rw [hlen_sub, mul_one]
    have htoF : L'.toFinset = insert col1 L.toFinset := by simp [L']
    rw [htoF]
    exact _j0 (List.mem_toFinset.mpr (List.head_mem hne))
      (by simpa using hcol1_not) (_a4 hadj_cur)
  . intro v hv_not
    have hv_ne : v ≠ col1 := fun heq => hv_not (by rw [heq, <- hcol1_mid]; simp [_a0, col1, cur])
    simp [L', hv_ne]
  . intro e he_not
    have hpe : _a2 L' = insert s(col1, cur) (_a2 L) := by
      cases L with
      | nil => contradiction
      | cons a t => exact _c1 col1 a t
    rw [hpe, Finset.mem_insert]
    constructor
    . rintro (rfl | hin)
      . exfalso; exact he_not col1 (by simp) (by rw [← hcol1_mid]; simp [_a0, col1, cur])
      . exact hin
    . exact Or.inr
  . intro k hk1 hk2 _
    have hk_eq : k = 1 := by omega
    subst hk_eq
    dsimp only
    constructor
    . rintro ⟨hB, _, _⟩
      exfalso
      rcases List.mem_cons.mp hB with hB1 | hBL
      . have := congrFun hB1 c; dsimp only [_d0, col1, cur] at this; rw [setCoord_same, _c0 _ hcd, hmid] at this; omega
      . exact hempty1.1 hBL
    . intro hpil; exfalso; exact hempty1.1 (_b5 hpil).1
  . intro k hk1 hk2 _
    dsimp only
    intro hpil
    have hk_eq : k = 1 := by omega
    subst hk_eq
    exfalso; exact hempty1.1 (_b5 hpil).1
set_option maxHeartbeats 400000 in
lemma _v3 {c d : Fin 3} (hcd : c ≠ d) {h : ℤ} {sgn : ℤ} (hsgn : sgn = 1 \/ sgn = -1)
    {ev : Option (Sym2 Pt)} {L : List Pt} (hv : ValidPath L ev) (hne : L ≠ [])
    (hmid : (L.head hne) c = h + 2)
    (hpil1 : _c9 c h (_b8 (L.head hne) d sgn 1) L)
    (hempty2 : _d3 c h (_b8 (L.head hne) d sgn 2) L) :
    Nonempty (LemmaRStepResult c d h sgn ev L 2
      (_a0 c h (_b8 (L.head hne) d sgn 1) ∪ _a0 c h (_b8 (L.head hne) d sgn 2))) := by
  let cur := L.head hne
  let col1 := _b8 cur d sgn 1
  let col2 := _b8 cur d sgn 2
  have hcol2_step : col2 = _b8 col1 d sgn 1 := by
    dsimp only [col2, col1]; rw [_f2]; norm_num
  have hcol1_mid : _b6 c h col1 = col1 := by
    unfold _b6; have : col1 c = h + 2 := by dsimp only [col1]; rw [_c0 _ hcd]; exact hmid
    rw [← this, _c7]
  have hcol2_mid : _b6 c h col2 = col2 := by
    unfold _b6; have : col2 c = h + 2 := by dsimp only [col2]; rw [_c0 _ hcd]; exact hmid
    rw [← this, _c7]
  let B1 := _d0 c h col1; let M1 := _b6 c h col1; let T1 := _d1 c h col1
  let lo1 := _e1 c h col1; let hi1 := _g8 c h col1
  let B2 := _d0 c h col2; let M2 := _b6 c h col2; let T2 := _d1 c h col2
  obtain ⟨idx, hlo, hhi, hMidx, hwin⟩ := _j4 hv.nodup hpil1
  let P1 := L.take (idx - 1)
  let P2 := L.drop (idx + 2)
  have hP1_ne : P1 ≠ [] := by intro heq; have := congrArg List.length heq; simp only [P1, List.length_take, List.length_nil] at this; omega
  have hP2_ne : P2 ≠ [] := by intro heq; have := congrArg List.length heq; simp only [P2, List.length_drop, List.length_nil] at this; omega
  have hP1_head : P1.head hP1_ne = cur := by
    rw [List.head_eq_getElem_zero, List.getElem_take, <- List.head_eq_getElem_zero hne]
  have hP2_last : P2.getLast hP2_ne = L.getLast hne := by
    rw [List.getLast_eq_getElem, List.getLast_eq_getElem, List.getElem_drop]
    congr 1; simp [P2]; omega
  have hbuild : ∀ (X1 Y1 X2 x1_ext y1_ext : Pt),
      L = P1 ++ [X1, M1, Y1] ++ P2 →
      P1.getLast hP1_ne = x1_ext -> P2.head hP2_ne = y1_ext →
      Adjacent M2 X2 -> Adjacent X2 X1 -> Adjacent X1 x1_ext -> Adjacent M1 Y1 -> Adjacent Y1 y1_ext →
      X2 ∈ _a0 c h col2 -> X2 ≠ M2 -> X2 ∉ L →
      ({X1, M1, Y1} : Finset Pt) = _a0 c h col1 →
      s(X1, x1_ext) ∈ ({s(lo1, B1), s(T1, hi1)} : Finset (Sym2 Pt)) →
      s(Y1, y1_ext) ∈ ({s(lo1, B1), s(T1, hi1)} : Finset (Sym2 Pt)) →
      ({s(X1, x1_ext), s(Y1, y1_ext)} : Finset (Sym2 Pt)) = {s(lo1, B1), s(T1, hi1)} →
      (∀ z ∈ _a0 c h col2, z ∉ ({M2, X2} : Finset Pt) -> z ∉ L) →
      (∃ z ∈ _a0 c h col2, z ≠ M2 /\ z ≠ X2) →
      Nonempty (LemmaRStepResult c d h sgn ev L 2 (_a0 c h col1 ∪ _a0 c h col2)) := by
    intro X1 Y1 X2 x1_ext y1_ext hL_eq hP1_last hP2_head ha_M2X2 ha_X2X1 ha_X1ext ha_M1Y1 ha_Y1ext
      hX2_site hX2_neM2 hX2_notL hsites1 hbulk1 hbulk2 hbulk_eq hother2 hthird2
    let L' := [M2, X2, X1] ++ P1.reverse ++ [M1, Y1] ++ P2
    have hnd_L := hv.nodup
    rw [hL_eq] at hnd_L
    have hM2_notL : M2 ∉ L := hempty2.2.1
    have hperm_old : L.Perm (X1 :: P1.reverse ++ [M1, Y1] ++ P2) := by
      rw [hL_eq]
      have h1 : (P1 ++ [X1, M1, Y1] ++ P2).Perm (P1.reverse ++ [X1, M1, Y1] ++ P2) :=
        ((List.reverse_perm P1).symm.append_right _).append_right _
      have h2 : (P1.reverse ++ [X1, M1, Y1] ++ P2).Perm (X1 :: (P1.reverse ++ [M1, Y1] ++ P2)) := by
        simp only [List.append_assoc, List.cons_append]
        exact List.perm_middle (l₁ := P1.reverse) (a := X1) (l₂ := M1 :: Y1 :: P2)
      exact h1.trans h2
    have hnd' : L'.Nodup := by
      have hnd_mid : (X1 :: (P1.reverse ++ [M1, Y1] ++ P2)).Nodup := hperm_old.nodup_iff.mp hv.nodup
      have hX2_not : X2 ∉ X1 :: (P1.reverse ++ [M1, Y1] ++ P2) := fun hm => hX2_notL (hperm_old.mem_iff.mpr hm)
      have hM2_not : M2 ∉ X2 :: X1 :: (P1.reverse ++ [M1, Y1] ++ P2) := by
        intro hm
        rcases List.mem_cons.mp hm with rfl | hm2
        . exact hX2_neM2 rfl
        . exact hM2_notL (hperm_old.mem_iff.mpr hm2)
      have hnd_all := List.nodup_cons.mpr ⟨hM2_not, List.nodup_cons.mpr ⟨hX2_not, hnd_mid⟩⟩
      simpa only [L', List.cons_append, List.nil_append, List.append_assoc] using hnd_all
    have hparts := _a8 hv (by rw [hL_eq, List.append_assoc] : L = P1 ++ ([X1, M1, Y1] ++ P2))
    have hparts2 := _a8 hv hL_eq
    have hstepP1_rev := _i5 hparts.1
    have hstepP2 := hparts2.2.1
    have hcur_M1 : Adjacent cur M1 := by dsimp only [M1]; rw [hcol1_mid]; exact _e4 hsgn
    have hv' : ValidPath L' ev := by
      have hA_ne : ([M2, X2, X1] : List Pt) ≠ [] := List.cons_ne_nil _ _
      have hP1r_ne : P1.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hP1_ne
      have hB_ne : ([M1, Y1] : List Pt) ≠ [] := List.cons_ne_nil _ _
      have hL'_eq : L' = ([M2, X2, X1] ++ P1.reverse) ++ ([M1, Y1] ++ P2) := by simp [L', List.append_assoc]
      rw [hL'_eq] at hnd' ⊢
      have hv1 : ValidPath ([M2, X2, X1] ++ P1.reverse) ev := by
        refine _b3 hA_ne hP1r_ne (List.nodup_append.mp hnd').1 hv.ev_nonadj ?_ hstepP1_rev ?_
        . intro i hi; rcases i with _ | _ | i'
          . exact Or.inl ha_M2X2
          . exact Or.inl ha_X2X1
          . simp only [List.length_cons, List.length_nil] at hi; omega
        . left; simp only [List.getLast_cons_cons, List.getLast_singleton, List.head_reverse, hP1_last]
          exact ha_X1ext
      have hv2 : ValidPath ([M1, Y1] ++ P2) ev := by
        refine _b3 hB_ne hP2_ne (List.nodup_append.mp hnd').2.1 hv.ev_nonadj ?_ hstepP2 ?_
        . intro i hi; cases i with
          | zero => exact Or.inl ha_M1Y1
          | succ i' => simp only [List.length_cons, List.length_nil] at hi; omega
        . left; simp only [List.getLast_cons_cons, List.getLast_singleton, hP2_head]; exact ha_Y1ext
      refine _b3 (List.append_ne_nil_of_left_ne_nil hA_ne _)
        (List.append_ne_nil_of_left_ne_nil hB_ne _) hnd' hv.ev_nonadj hv1.step_valid hv2.step_valid ?_
      left
      simp only [List.getLast_append_of_ne_nil _ hP1r_ne, List.getLast_reverse, hP1_head,
        List.head_append_of_ne_nil hB_ne, List.head_cons]
      exact hcur_M1
    have hlen' : L'.length = L.length + 2 := by
      have := hperm_old.length_eq
      simp only [L', List.length_append, List.length_cons, List.length_nil] at this ⊢; omega
    have htoF' : L'.toFinset = insert M2 (insert X2 L.toFinset) := by
      have hmid_toF : (X1 :: (P1.reverse ++ [M1, Y1] ++ P2)).toFinset = L.toFinset := by
        ext v; simp only [List.mem_toFinset]; exact hperm_old.mem_iff.symm
      have hL'_cons : L' = M2 :: X2 :: (X1 :: (P1.reverse ++ [M1, Y1] ++ P2)) := by
        simp [L', List.append_assoc]
      rw [hL'_cons, List.toFinset_cons, List.toFinset_cons, hmid_toF]
    have hord' : _d7 L.toFinset + 2 * (L'.length - L.length) <= _d7 L'.toFinset := by
      have hsub : L'.length - L.length = 2 := by omega
      rw [hsub, htoF']
      have hX1_in : X1 ∈ L.toFinset := by rw [hL_eq]; simp
      have h1 := _j0 hX1_in (by simpa using hX2_notL) (_a4 ha_X2X1)
      have hM2_not2 : M2 ∉ insert X2 L.toFinset := by
        simp only [Finset.mem_insert, List.mem_toFinset, not_or]; exact ⟨hX2_neM2.symm, hM2_notL⟩
      have h2 := _j0 (Finset.mem_insert_self X2 L.toFinset) hM2_not2 (_a4 ha_M2X2)
      omega
    have hpe_L : _a2 L =
        insert s(x1_ext, X1) (insert s(Y1, y1_ext) (insert s(X1, M1) (insert s(M1, Y1)
          (_a2 P1 ∪ _a2 P2)))) := by
      have h1 : L = P1 ++ ([X1, M1, Y1] ++ P2) := by simp [hL_eq, List.append_assoc]
      rw [h1, _b9 P1 ([X1, M1, Y1] ++ P2) hP1_ne (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) P2),
          hP1_last, List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons,
          _b9 [X1, M1, Y1] P2 (List.cons_ne_nil _ _) hP2_ne, hP2_head]
      simp only [List.getLast_cons_cons, List.getLast_singleton, _c1, _e6,
        Finset.insert_union, Finset.union_insert, Finset.union_empty, Finset.empty_union]
    have hpe_L' : _a2 L' =
        insert s(cur, M1) (insert s(Y1, y1_ext) (insert s(M1, Y1) (insert s(X1, x1_ext)
          (insert s(M2, X2) (insert s(X2, X1) (_a2 P1 ∪ _a2 P2)))))) := by
      have hA_ne : ([M2, X2, X1] : List Pt) ≠ [] := List.cons_ne_nil _ _
      have hP1r_ne : P1.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hP1_ne
      have hB_ne : ([M1, Y1] : List Pt) ≠ [] := List.cons_ne_nil _ _
      have hL'_eq : L' = ([M2, X2, X1] ++ P1.reverse) ++ ([M1, Y1] ++ P2) := by simp [L', List.append_assoc]
      rw [hL'_eq, _b9 _ _ (List.append_ne_nil_of_left_ne_nil hA_ne _) (List.append_ne_nil_of_left_ne_nil hB_ne _)]
      rw [_b9 [M2, X2, X1] P1.reverse hA_ne hP1r_ne]
      rw [_b9 [M1, Y1] P2 hB_ne hP2_ne]
      simp only [List.getLast_append_of_ne_nil _ hP1r_ne, List.getLast_reverse, hP1_head,
        List.head_append_of_ne_nil hB_ne, List.head_cons, List.getLast_cons_cons, List.getLast_singleton,
        List.head_reverse, hP1_last, hP2_head, _f5, _c1, _e6,
        Finset.insert_union, Finset.union_insert, Finset.empty_union]
    refine ⟨⟨L', hv', List.cons_ne_nil _ _, ?_, ?_, by omega, by omega, hord', ?_, ?_, ?_, ?_⟩⟩
    . intro _; simp [L', M2, hcol2_mid, col2, cur]
    . intro _; dsimp only [L']; rw [List.getLast_append_of_ne_nil _ hP2_ne, hP2_last]
    . intro v hv_not
      have hv_M2 : v ≠ M2 := fun heq => hv_not (Finset.mem_union_right _ (by rw [heq]; simp [_a0, M2]))
      have hv_X2 : v ≠ X2 := fun heq => hv_not (Finset.mem_union_right _ (heq ▸ hX2_site))
      have := Finset.ext_iff.mp htoF' v
      simp only [List.mem_toFinset, Finset.mem_insert, hv_M2, hv_X2, false_or] at this
      exact this
    . intro e he_not
      rw [hpe_L', hpe_L]
      have hne_M2X2 : e ≠ s(M2, X2) := fun heq => he_not M2 (by rw [heq]; simp) (Finset.mem_union_right _ (by simp [_a0, M2]))
      have hne_X2X1 : e ≠ s(X2, X1) := fun heq => he_not X2 (by rw [heq]; simp) (Finset.mem_union_right _ hX2_site)
      have hne_curM1 : e ≠ s(cur, M1) := fun heq => he_not M1 (by rw [heq]; simp) (Finset.mem_union_left _ (by simp [_a0, M1]))
      have hne_X1M1 : e ≠ s(X1, M1) := fun heq => he_not M1 (by rw [heq]; simp) (Finset.mem_union_left _ (by simp [_a0, M1]))
      have hne_M1Y1 : e ≠ s(M1, Y1) := fun heq => he_not M1 (by rw [heq]; simp) (Finset.mem_union_left _ (by simp [_a0, M1]))
      simp only [Finset.mem_insert, hne_M2X2, hne_X2X1, hne_curM1, hne_X1M1, hne_M1Y1, false_or]
      constructor
      . rintro (rfl | rfl | h)
        . exact Or.inr (Or.inl rfl)
        . exact Or.inl (Sym2.eq_swap)
        . exact Or.inr (Or.inr h)
      . rintro (rfl | rfl | h)
        . exact Or.inr (Or.inl Sym2.eq_swap)
        . exact Or.inl rfl
        . exact Or.inr (Or.inr h)
    . intro k hk1 hk2 _
      rcases (show k = 1 \/ k = 2 by omega) with rfl | rfl
      . dsimp only
        have hall1 : B1 ∈ L' /\ M1 ∈ L' /\ T1 ∈ L' := by
          have hmem_s : ∀ v ∈ _a0 c h col1, v ∈ L' := by
            intro v hv
            have hvL : v ∈ L := by
              rw [← hsites1] at hv
              rw [hL_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl <;> simp
            have := Finset.ext_iff.mp htoF' v
            simp only [List.mem_toFinset, Finset.mem_insert] at this
            exact this.mpr (Or.inr (Or.inr hvL))
          exact ⟨hmem_s B1 (by simp [_a0, B1]), hmem_s M1 (by simp [_a0, M1]), hmem_s T1 (by simp [_a0, T1])⟩
        exact ⟨fun _ => hpil1, fun _ => hall1⟩
      . dsimp only
        constructor
        . intro hall2
          exfalso
          rcases hthird2 with ⟨z, hz_site, hz_neM2, hz_neX2⟩
          have hz_inL' : z ∈ L' := by
            simp only [_a0, Finset.mem_insert, Finset.mem_singleton] at hz_site
            rcases hz_site with rfl | rfl | rfl
            . exact hall2.1
            . exact hall2.2.1
            . exact hall2.2.2
          have := (Finset.ext_iff.mp htoF' z).mp (List.mem_toFinset.mpr hz_inL')
          simp only [Finset.mem_insert, List.mem_toFinset, hz_neM2, hz_neX2, false_or] at this
          exact hother2 z hz_site (by simp [hz_neM2, hz_neX2]) this
        . intro hpil2; exfalso; exact hempty2.1 (_b5 hpil2).1
    . intro k hk1 hk2 _
      dsimp only
      intro hpil_k
      rcases (show k = 1 \/ k = 2 by omega) with rfl | rfl
      . have h1 : s(X1, x1_ext) ∈ _a2 L' := by rw [hpe_L']; simp
        have h2 : s(Y1, y1_ext) ∈ _a2 L' := by rw [hpe_L']; simp
        have hmem_pair : ∀ e ∈ ({s(lo1, B1), s(T1, hi1)} : Finset (Sym2 Pt)), e ∈ _a2 L' := by
          intro e he
          rw [← hbulk_eq] at he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          . exact h1
          . exact h2
        change s(lo1, B1) ∈ _a2 L' /\ s(T1, hi1) ∈ _a2 L'
        exact ⟨hmem_pair _ (by simp), hmem_pair _ (by simp)⟩
      . exfalso; exact hempty2.1 (_b5 hpil_k).1
  rcases hwin with ⟨hL2, hL1, hR1, hR2⟩ | ⟨hL2, hL1, hR1, hR2⟩
  .
    have hL_eq : L = P1 ++ [B1, M1, T1] ++ P2 := by
      have hs := _k8 (by omega : 1 <= idx) (by omega : idx + 1 < L.length)
      simpa [P1, P2, hL1, hMidx, hR1, B1, M1, T1] using hs
    have hP1_last : P1.getLast hP1_ne = lo1 := by
      rw [List.getLast_eq_getElem, List.getElem_take]
      convert hL2 using 2; simp [P1]; omega
    have hP2_head : P2.head hP2_ne = hi1 := by
      rw [List.head_eq_getElem_zero, List.getElem_drop]
      simpa using hR2
    refine hbuild B1 T1 B2 lo1 hi1 hL_eq hP1_last hP2_head
      (_a4 (_h2 c h col2))
      (_a4 (by dsimp only [B1, B2, _d0]; rw [hcol2_step]; exact _g5 hcd hsgn (h + 1)))
      (_a4 (_l0 c h col1))
      (_h1 c h col1)
      (_k9 c h col1)
      (by simp [_a0, B2])
      (fun heq => by have := congrFun heq c; simp [B2, M2, _d0, _b6] at this)
      hempty2.1
      (by ext v; simp [_a0, B1, M1, T1])
      (by simp [Sym2.eq_swap])
      (by simp)
      (by ext e; simp [Sym2.eq_swap])
      (fun z hz _ => by
        simp only [_a0, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        . exact hempty2.1
        . exact hempty2.2.1
        . exact hempty2.2.2)
      ⟨T2, by simp [_a0, T2],
        fun heq => by have := congrFun heq c; simp [T2, M2, _d1, _b6] at this,
        fun heq => by have := congrFun heq c; simp [T2, B2, _d1, _d0] at this⟩
  .
    have hL_eq : L = P1 ++ [T1, M1, B1] ++ P2 := by
      have hs := _k8 (by omega : 1 <= idx) (by omega : idx + 1 < L.length)
      simpa [P1, P2, hL1, hMidx, hR1, B1, M1, T1] using hs
    have hP1_last : P1.getLast hP1_ne = hi1 := by
      rw [List.getLast_eq_getElem, List.getElem_take]
      convert hL2 using 2; simp [P1]; omega
    have hP2_head : P2.head hP2_ne = lo1 := by
      rw [List.head_eq_getElem_zero, List.getElem_drop]
      simpa using hR2
    refine hbuild T1 B1 T2 hi1 lo1 hL_eq hP1_last hP2_head
      (_h1 c h col2)
      (_a4 (by dsimp only [T1, T2, _d1]; rw [hcol2_step]; exact _g5 hcd hsgn (h + 3)))
      (_k9 c h col1)
      (_a4 (_h2 c h col1))
      (_a4 (_l0 c h col1))
      (by simp [_a0, T2])
      (fun heq => by have := congrFun heq c; simp [T2, M2, _d1, _b6] at this)
      hempty2.2.2
      (by ext v; simp [_a0, B1, M1, T1]; tauto)
      (by simp)
      (by simp [Sym2.eq_swap])
      (by ext e; simp [Sym2.eq_swap]; tauto)
      (fun z hz _ => by
        simp only [_a0, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        . exact hempty2.1
        . exact hempty2.2.1
        . exact hempty2.2.2)
      ⟨B2, by simp [_a0, B2],
        fun heq => by have := congrFun heq c; simp [B2, M2, _d0, _b6] at this,
        fun heq => by have := congrFun heq c; simp [B2, T2, _d0, _d1] at this⟩
set_option maxHeartbeats 1500000 in
lemma _v2 {c d : Fin 3} (hcd : c ≠ d) {h : ℤ} {sgn : ℤ} (hsgn : sgn = 1 \/ sgn = -1)
    {ev : Option (Sym2 Pt)} {L : List Pt} (hv : ValidPath L ev) (hne : L ≠ [])
    (hmid : (L.head hne) c = h + 2)
    (hpil1 : _c9 c h (_b8 (L.head hne) d sgn 1) L)
    (hpil2 : _c9 c h (_b8 (L.head hne) d sgn 2) L) :
    Nonempty (LemmaRStepResult c d h sgn ev L 2
      (_a0 c h (_b8 (L.head hne) d sgn 1) ∪ _a0 c h (_b8 (L.head hne) d sgn 2))) := by
  let cur := L.head hne
  let col1 := _b8 cur d sgn 1
  let col2 := _b8 cur d sgn 2
  have hcol2_step : col2 = _b8 col1 d sgn 1 := by
    dsimp only [col2, col1]; rw [_f2]; norm_num
  have hcol1_mid : _b6 c h col1 = col1 := by
    unfold _b6; have : col1 c = h + 2 := by dsimp only [col1]; rw [_c0 _ hcd]; exact hmid
    rw [← this, _c7]
  have hcol2_mid : _b6 c h col2 = col2 := by
    unfold _b6; have : col2 c = h + 2 := by dsimp only [col2]; rw [_c0 _ hcd]; exact hmid
    rw [← this, _c7]
  let B1 := _d0 c h col1; let M1 := _b6 c h col1; let T1 := _d1 c h col1
  let lo1 := _e1 c h col1; let hi1 := _g8 c h col1
  let B2 := _d0 c h col2; let M2 := _b6 c h col2; let T2 := _d1 c h col2
  let lo2 := _e1 c h col2; let hi2 := _g8 c h col2
  have hcur_M1 : Adjacent cur M1 := by dsimp only [M1]; rw [hcol1_mid]; exact _e4 hsgn
  have hM1_M2 : Adjacent M1 M2 := by dsimp only [M1, M2]; rw [hcol1_mid, hcol2_mid, hcol2_step]; exact _e4 hsgn
  have hB1_B2 : Adjacent B1 B2 := by dsimp only [B1, B2, _d0]; rw [hcol2_step]; exact _g5 hcd hsgn (h + 1)
  have hT1_T2 : Adjacent T1 T2 := by dsimp only [T1, T2, _d1]; rw [hcol2_step]; exact _g5 hcd hsgn (h + 3)
  obtain ⟨i1, hlo1, hhi1, hM1, hwin1⟩ := _j4 hv.nodup hpil1
  obtain ⟨i2, hlo2, hhi2, hM2, hwin2⟩ := _j4 hv.nodup hpil2
  have hsep_idx : i1 + 4 <= i2 \/ i2 + 4 <= i1 := by
    have hdisj12 : Disjoint (_a0 c h col1) (_a0 c h col2) := by
      refine _g7 ⟨d, hcd.symm, ?_⟩
      simp only [col1, col2, _c2]
      rcases hsgn with rfl | rfl <;> omega
    have hmem_s1 : ∀ k : ℕ, (k = i1 - 1 \/ k = i1 \/ k = i1 + 1) →
        ∀ (hk : k < L.length), L[k]'hk ∈ _a0 c h col1 := by
      intro k hk hklt
      rcases hk with rfl | rfl | rfl
      . rcases hwin1 with ⟨_, h1, _, _⟩ | ⟨_, h1, _, _⟩ <;> simp [h1, _a0, col1, cur]
      . simp [hM1, _a0, col1, cur]
      . rcases hwin1 with ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ <;> simp [h1, _a0, col1, cur]
    have hmem_s2 : ∀ k : ℕ, (k = i2 - 1 \/ k = i2 \/ k = i2 + 1) →
        ∀ (hk : k < L.length), L[k]'hk ∈ _a0 c h col2 := by
      intro k hk hklt
      rcases hk with rfl | rfl | rfl
      . rcases hwin2 with ⟨_, h2, _, _⟩ | ⟨_, h2, _, _⟩ <;> simp [h2, _a0, col2, cur]
      . simp [hM2, _a0, col2, cur]
      . rcases hwin2 with ⟨_, _, h2, _⟩ | ⟨_, _, h2, _⟩ <;> simp [h2, _a0, col2, cur]
    have hnot_gap1 : ∀ k : ℕ, (k = i1 - 2 \/ k = i1 + 2) →
        ∀ (hklt : k < L.length), L[k]'hklt ∉ _a0 c h col2 := by
      intro k hk hklt hm
      have hc_in : h + 1 <= (L[k]'hklt) c /\ (L[k]'hklt) c <= h + 3 := by
        simp only [_a0, _d0, _b6, _d1, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h' | h' | h' <;> (rw [h']; simp)
      rcases hk with rfl | rfl
      . rcases hwin1 with ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩ <;> (rw [h1] at hc_in; simp [lo1, hi1, _e1, _g8] at hc_in)
      . rcases hwin1 with ⟨_, _, _, h1⟩ | ⟨_, _, _, h1⟩ <;> (rw [h1] at hc_in; simp [lo1, hi1, _e1, _g8] at hc_in)
    by_contra hbad
    have hclose : i1 < i2 + 4 /\ i2 < i1 + 4 := by omega
    by_cases hle : i1 <= i2
    . have : i2 - i1 = 0 \/ i2 - i1 = 1 \/ i2 - i1 = 2 \/ i2 - i1 = 3 := by omega
      rcases this with hd | hd | hd | hd
      . exact Finset.disjoint_left.mp hdisj12 (hmem_s1 i1 (by omega) (by omega)) (hmem_s2 i1 (by omega) (by omega))
      . exact Finset.disjoint_left.mp hdisj12 (hmem_s1 i2 (by omega) (by omega)) (hmem_s2 i2 (by omega) (by omega))
      . exact Finset.disjoint_left.mp hdisj12 (hmem_s1 (i1 + 1) (by omega) (by omega)) (hmem_s2 (i1 + 1) (by omega) (by omega))
      . exact hnot_gap1 (i1 + 2) (Or.inr rfl) (by omega) (hmem_s2 (i1 + 2) (by omega) (by omega))
    . have : i1 - i2 = 1 \/ i1 - i2 = 2 \/ i1 - i2 = 3 := by omega
      rcases this with hd | hd | hd
      . exact Finset.disjoint_left.mp hdisj12 (hmem_s1 i1 (by omega) (by omega)) (hmem_s2 i1 (by omega) (by omega))
      . exact Finset.disjoint_left.mp hdisj12 (hmem_s1 (i2 + 1) (by omega) (by omega)) (hmem_s2 (i2 + 1) (by omega) (by omega))
      . exact hnot_gap1 (i1 - 2) (Or.inl rfl) (by omega) (hmem_s2 (i1 - 2) (by omega) (by omega))
  have hfinish : ∀ (L' : List Pt),
      L'.Perm L -> ValidPath L' ev -> (hne' : L' ≠ []) →
      L'.head hne' = M2 -> L'.getLast hne' = L.getLast hne →
      (∀ e, (∀ v ∈ e, v ∉ _a0 c h col1 ∪ _a0 c h col2) -> (e ∈ _a2 L' ↔ e ∈ _a2 L)) →
      (s(lo1, B1) ∈ _a2 L' /\ s(T1, hi1) ∈ _a2 L' ∧
       s(lo2, B2) ∈ _a2 L' /\ s(T2, hi2) ∈ _a2 L') →
      Nonempty (LemmaRStepResult c d h sgn ev L 2 (_a0 c h col1 ∪ _a0 c h col2)) := by
    intro L' hperm hv' hne' hhead' hlast' hext hbulk
    have hlen' : L'.length = L.length := hperm.length_eq
    have htoF' : L'.toFinset = L.toFinset := by ext v; simp [hperm.mem_iff]
    refine ⟨⟨L', hv', hne', fun _ => by dsimp only [M2] at hhead'; rw [hhead', hcol2_mid]; simp [col2, cur], fun _ => hlast',
      by omega, by omega, by rw [hlen', Nat.sub_self, htoF']; simp,
      fun v _ => hperm.mem_iff, hext, ?_, ?_⟩⟩
    . intro k hk1 hk2 _
      rcases (show k = 1 \/ k = 2 by omega) with rfl | rfl
      . dsimp only; exact ⟨fun _ => hpil1, fun _ =>
          ⟨hperm.mem_iff.mpr (_b5 hpil1).1,
           hperm.mem_iff.mpr (_b5 hpil1).2.1,
           hperm.mem_iff.mpr (_b5 hpil1).2.2⟩⟩
      . dsimp only; exact ⟨fun _ => hpil2, fun _ =>
          ⟨hperm.mem_iff.mpr (_b5 hpil2).1,
           hperm.mem_iff.mpr (_b5 hpil2).2.1,
           hperm.mem_iff.mpr (_b5 hpil2).2.2⟩⟩
    . intro k hk1 hk2 _
      dsimp only
      intro _
      rcases (show k = 1 \/ k = 2 by omega) with rfl | rfl
      . exact ⟨hbulk.1, hbulk.2.1⟩
      . exact ⟨hbulk.2.2.1, hbulk.2.2.2⟩
  have hpe_tri : ∀ (P1 P2 P3 : List Pt) (hP1 : P1 ≠ []) (hP2 : P2 ≠ []) (hP3 : P3 ≠ [])
      (a1 b1 c1 a2 b2 c2 : Pt),
      _a2 (P1 ++ [a1, b1, c1] ++ P2 ++ [a2, b2, c2] ++ P3) =
        insert s(c1, P2.head hP2) (insert s(P2.getLast hP2, a2) (insert s(c2, P3.head hP3)
          (insert s(a2, b2) (insert s(b2, c2) (insert s(P1.getLast hP1, a1) (insert s(a1, b1)
            (insert s(b1, c1) (_a2 P1 ∪ _a2 P2 ∪ _a2 P3)))))))) := by
    intro P1 P2 P3 hP1 hP2 hP3 a1 b1 c1 a2 b2 c2
    have h1 : P1 ++ [a1, b1, c1] ++ P2 ++ [a2, b2, c2] ++ P3 =
        (P1 ++ [a1, b1, c1]) ++ (P2 ++ ([a2, b2, c2] ++ P3)) := by simp [List.append_assoc]
    rw [h1,
        _b9 _ _ (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
          (List.append_ne_nil_of_left_ne_nil hP2 ([a2, b2, c2] ++ P3)),
        _b9 P1 [a1, b1, c1] hP1 (List.cons_ne_nil _ _),
        _b9 P2 ([a2, b2, c2] ++ P3) hP2 (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) P3),
        _b9 [a2, b2, c2] P3 (List.cons_ne_nil _ _) hP3]
    simp only [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.head_append_of_ne_nil hP2, List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons,
      List.getLast_cons_cons, List.getLast_singleton, _c1, _e6,
      Finset.insert_union, Finset.union_insert, Finset.union_empty, Finset.empty_union, <- Finset.union_assoc]
  have hpe_pair : ∀ (P1 P2 P3 : List Pt) (hP1 : P1 ≠ []) (hP2 : P2 ≠ []) (hP3 : P3 ≠ [])
      (a1 b1 a2 b2 a3 b3 : Pt),
      _a2 ([a1, b1] ++ P1 ++ [a2, b2] ++ P2 ++ [a3, b3] ++ P3) =
        insert s(P2.getLast hP2, a3) (insert s(b3, P3.head hP3) (insert s(a3, b3)
          (insert s(P1.getLast hP1, a2) (insert s(b2, P2.head hP2) (insert s(a2, b2)
            (insert s(b1, P1.head hP1) (insert s(a1, b1) (_a2 P1 ∪ _a2 P2 ∪ _a2 P3)))))))) := by
    intro P1 P2 P3 hP1 hP2 hP3 a1 b1 a2 b2 a3 b3
    have h1 : [a1, b1] ++ P1 ++ [a2, b2] ++ P2 ++ [a3, b3] ++ P3 =
        (([a1, b1] ++ P1) ++ ([a2, b2] ++ P2)) ++ ([a3, b3] ++ P3) := by simp [List.append_assoc]
    rw [h1,
        _b9 _ _
          (List.append_ne_nil_of_right_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ hP2))
          (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) P3),
        _b9 ([a1, b1] ++ P1) ([a2, b2] ++ P2)
          (List.append_ne_nil_of_right_ne_nil _ hP1) (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) P2),
        _b9 [a1, b1] P1 (List.cons_ne_nil _ _) hP1,
        _b9 [a2, b2] P2 (List.cons_ne_nil _ _) hP2,
        _b9 [a3, b3] P3 (List.cons_ne_nil _ _) hP3]
    simp only [List.getLast_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ hP2),
      List.getLast_append_of_ne_nil _ hP2, List.getLast_append_of_ne_nil _ hP1,
      List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons,
      List.getLast_cons_cons, List.getLast_singleton, _c1, _e6,
      Finset.insert_union, Finset.union_insert, Finset.union_empty, Finset.empty_union, <- Finset.union_assoc]
  have hsplice_same : ∀ (P1 P2 P3 : List Pt) (hP1 : P1 ≠ []) (hP2 : P2 ≠ []) (hP3 : P3 ≠ [])
      (X1 Y1 X2 Y2 : Pt) (hL_eq : L = P1 ++ [X1, M1, Y1] ++ P2 ++ [X2, M2, Y2] ++ P3),
      Adjacent X1 X2 -> Adjacent Y1 Y2 →
      ({s(P1.getLast hP1, X1), s(Y1, P2.head hP2), s(P2.getLast hP2, X2), s(Y2, P3.head hP3)} : Finset (Sym2 Pt)) =
        {s(lo1, B1), s(T1, hi1), s(lo2, B2), s(T2, hi2)} →
      X1 ∈ _a0 c h col1 -> Y1 ∈ _a0 c h col1 →
      X2 ∈ _a0 c h col2 -> Y2 ∈ _a0 c h col2 →
      Nonempty (LemmaRStepResult c d h sgn ev L 2 (_a0 c h col1 ∪ _a0 c h col2)) := by
    intro P1 P2 P3 hP1 hP2 hP3 X1 Y1 X2 Y2 hL_eq haX haY hbulks hX1 hY1 hX2 hY2
    let L' := [M2, M1] ++ P1 ++ [X1, X2] ++ P2.reverse ++ [Y1, Y2] ++ P3
    have hperm : L'.Perm L := by
      rw [hL_eq]
      have hrev : P2.reverse.Perm P2 := List.reverse_perm P2
      have h1 : L'.Perm ([M2, M1, X1, X2, Y1, Y2] ++ P1 ++ P2 ++ P3) := by
        dsimp only [L']
        have p1 : ([M2, M1] ++ P1 ++ [X1, X2] ++ P2.reverse ++ [Y1, Y2] ++ P3).Perm
            ([M2, M1] ++ (P1 ++ [X1, X2]) ++ (P2.reverse ++ [Y1, Y2]) ++ P3) := by simp [List.append_assoc]
        have p2 : ([M2, M1] ++ (P1 ++ [X1, X2]) ++ (P2.reverse ++ [Y1, Y2]) ++ P3).Perm
            ([M2, M1] ++ ([X1, X2] ++ P1) ++ ([Y1, Y2] ++ P2) ++ P3) :=
          (((List.Perm.refl _).append List.perm_append_comm).append
            (hrev.append_right _ |>.trans List.perm_append_comm)).append (List.Perm.refl _)
        have p3 : ([M2, M1] ++ ([X1, X2] ++ P1) ++ ([Y1, Y2] ++ P2) ++ P3).Perm
            ([M2, M1, X1, X2] ++ (P1 ++ [Y1, Y2]) ++ P2 ++ P3) := by simp [List.append_assoc]
        have p4 : ([M2, M1, X1, X2] ++ (P1 ++ [Y1, Y2]) ++ P2 ++ P3).Perm
            ([M2, M1, X1, X2] ++ ([Y1, Y2] ++ P1) ++ P2 ++ P3) :=
          (((List.Perm.refl _).append List.perm_append_comm).append (List.Perm.refl _)).append (List.Perm.refl _)
        have p5 : [M2, M1, X1, X2] ++ ([Y1, Y2] ++ P1) ++ P2 ++ P3 = [M2, M1, X1, X2, Y1, Y2] ++ P1 ++ P2 ++ P3 := by
          simp [List.append_assoc]
        exact p5 ▸ p1.trans (p2.trans (p3.trans p4))
      have h2 : (P1 ++ [X1, M1, Y1] ++ P2 ++ [X2, M2, Y2] ++ P3).Perm
          ([M2, M1, X1, X2, Y1, Y2] ++ P1 ++ P2 ++ P3) := by
        have p1 : (P1 ++ [X1, M1, Y1] ++ P2 ++ [X2, M2, Y2] ++ P3).Perm
            (([X1, M1, Y1] ++ P1) ++ ([X2, M2, Y2] ++ P2) ++ P3) := by
          simpa only [List.append_assoc] using
            (List.perm_append_comm.append List.perm_append_comm).append (List.Perm.refl P3)
        have p2 : (([X1, M1, Y1] ++ P1) ++ ([X2, M2, Y2] ++ P2) ++ P3).Perm
            ([X1, M1, Y1] ++ (P1 ++ [X2, M2, Y2]) ++ P2 ++ P3) := by simp [List.append_assoc]
        have p3 : ([X1, M1, Y1] ++ (P1 ++ [X2, M2, Y2]) ++ P2 ++ P3).Perm
            ([X1, M1, Y1] ++ ([X2, M2, Y2] ++ P1) ++ P2 ++ P3) :=
          (((List.Perm.refl _).append List.perm_append_comm).append (List.Perm.refl _)).append (List.Perm.refl _)
        have p4 : [X1, M1, Y1] ++ ([X2, M2, Y2] ++ P1) ++ P2 ++ P3 = [X1, M1, Y1, X2, M2, Y2] ++ P1 ++ P2 ++ P3 := by
          simp [List.append_assoc]
        have p5 : ([X1, M1, Y1, X2, M2, Y2] ++ P1 ++ P2 ++ P3).Perm
            ([M2, M1, X1, X2, Y1, Y2] ++ P1 ++ P2 ++ P3) := by
          refine (((?_ : [X1, M1, Y1, X2, M2, Y2].Perm [M2, M1, X1, X2, Y1, Y2]).append (List.Perm.refl P1)).append (List.Perm.refl P2)).append (List.Perm.refl P3)
          have ha : [X1, M1, Y1, X2, M2, Y2].Perm [M1, X1, Y1, X2, M2, Y2] := List.Perm.swap _ _ _
          have hb : [M1, X1, Y1, X2, M2, Y2].Perm [M1, X1, X2, Y1, M2, Y2] := (List.Perm.swap _ _ _).cons _ |>.cons _
          have hc : [M1, X1, X2, Y1, M2, Y2].Perm [M1, X1, X2, M2, Y1, Y2] := (List.Perm.swap _ _ _).cons _ |>.cons _ |>.cons _
          have hd : [M1, X1, X2, M2, Y1, Y2].Perm [M1, X1, M2, X2, Y1, Y2] := (List.Perm.swap _ _ _).cons _ |>.cons _
          have he : [M1, X1, M2, X2, Y1, Y2].Perm [M1, M2, X1, X2, Y1, Y2] := (List.Perm.swap _ _ _).cons _
          have hf : [M1, M2, X1, X2, Y1, Y2].Perm [M2, M1, X1, X2, Y1, Y2] := List.Perm.swap _ _ _
          exact ha.trans (hb.trans (hc.trans (hd.trans (he.trans hf))))
        exact (p1.trans (p2.trans p3)).trans (p4 ▸ p5)
      exact h1.trans h2.symm
    have hnd' : L'.Nodup := hperm.nodup_iff.mpr hv.nodup
    have hp_all1 := _a8 hv (by simpa [List.append_assoc] using hL_eq :
      L = P1 ++ ([X1, M1, Y1] ++ P2 ++ [X2, M2, Y2] ++ P3))
    have hp_all2 := _a8 hv (by simpa [List.append_assoc] using hL_eq :
      L = (P1 ++ [X1, M1, Y1]) ++ (P2 ++ [X2, M2, Y2] ++ P3))
    have hp_all3 := _a8 hv (by simpa [List.append_assoc] using hL_eq :
      L = (P1 ++ [X1, M1, Y1] ++ P2) ++ ([X2, M2, Y2] ++ P3))
    have hp_all4 := _a8 hv hL_eq
    have hstepP1 := hp_all1.1
    have hstepP2 : ∀ i (hi : i + 1 < P2.length), Adjacent P2[i] P2[i + 1] \/ ev = some s(P2[i], P2[i + 1]) := by
      intro i hi
      have := hp_all2.2.1 i (by simp; omega)
      simpa [List.getElem_append_left (by omega : i < P2.length), List.getElem_append_left hi] using this
    have hstepP3 := hp_all4.2.1
    have hj1 : Adjacent (P1.getLast hP1) X1 \/ ev = some s(P1.getLast hP1, X1) := by
      simpa using hp_all1.2.2 hP1 (List.cons_ne_nil _ _)
    have hj2 : Adjacent Y1 (P2.head hP2) \/ ev = some s(Y1, P2.head hP2) := by
      have := hp_all2.2.2 (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
        (by simp [hP2])
      simpa [List.getLast_append_of_ne_nil, List.head_append_of_ne_nil hP2] using this
    have hj3 : Adjacent (P2.getLast hP2) X2 \/ ev = some s(P2.getLast hP2, X2) := by
      have := hp_all3.2.2 (List.append_ne_nil_of_right_ne_nil _ hP2) (List.cons_ne_nil _ _)
      simp only [List.getLast_append_of_ne_nil _ hP2, List.head_cons] at this
      exact this
    have hj4 : Adjacent Y2 (P3.head hP3) \/ ev = some s(Y2, P3.head hP3) := by
      have := hp_all4.2.2 (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) hP3
      simpa [List.getLast_append_of_ne_nil] using this
    have hP1_head : P1.head hP1 = cur := by
      have : L.head hne = P1.head hP1 := by
        simp only [hL_eq, List.append_assoc, List.head_append_of_ne_nil hP1]
      exact this.symm
    have hP3_last : P3.getLast hP3 = L.getLast hne := by
      simp only [hL_eq, List.getLast_append_of_ne_nil _ hP3]
    have hP2r_ne : P2.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hP2
    have hv' : ValidPath L' ev := by
      have hL'_split : L' = (([M2, M1] ++ P1) ++ ([X1, X2] ++ P2.reverse)) ++ ([Y1, Y2] ++ P3) := by
        simp [L', List.append_assoc]
      rw [hL'_split] at hnd' ⊢
      have hnd_left := (List.nodup_append.mp hnd').1
      have hnd_right := (List.nodup_append.mp hnd').2.1
      have hv_A : ValidPath ([M2, M1] ++ P1) ev := by
        refine _b3 (List.cons_ne_nil _ _) hP1 (List.nodup_append.mp hnd_left).1 hv.ev_nonadj
          (fun i hi => by cases i with | zero => exact Or.inl (_a4 hM1_M2) | succ _ => simp at hi)
          hstepP1 (Or.inl (by simp [hP1_head, _a4 hcur_M1]))
      have hv_B : ValidPath ([X1, X2] ++ P2.reverse) ev := by
        refine _b3 (List.cons_ne_nil _ _) hP2r_ne (List.nodup_append.mp hnd_left).2.1 hv.ev_nonadj
          (fun i hi => by cases i with | zero => exact Or.inl haX | succ _ => simp at hi)
          (_i5 hstepP2)
          (by
            simp only [List.getLast_cons_cons, List.getLast_singleton, List.head_reverse]
            rcases hj3 with h' | h'
            . exact Or.inl (_a4 h')
            . right; rw [Sym2.eq_swap]; exact h')
      have hv_AB : ValidPath (([M2, M1] ++ P1) ++ ([X1, X2] ++ P2.reverse)) ev := by
        refine _b3 (List.append_ne_nil_of_right_ne_nil _ hP1)
          (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _) hnd_left hv.ev_nonadj
          hv_A.step_valid hv_B.step_valid ?_
        simp only [List.getLast_append_of_ne_nil _ hP1, List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons]
        exact hj1
      have hv_C : ValidPath ([Y1, Y2] ++ P3) ev := by
        refine _b3 (List.cons_ne_nil _ _) hP3 hnd_right hv.ev_nonadj
          (fun i hi => by cases i with | zero => exact Or.inl haY | succ _ => simp at hi)
          hstepP3 (by simpa using hj4)
      refine _b3 (List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_right_ne_nil _ hP1) _)
        (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _) hnd' hv.ev_nonadj
        hv_AB.step_valid hv_C.step_valid ?_
      simp only [List.getLast_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ hP2r_ne),
        List.getLast_append_of_ne_nil _ hP2r_ne, List.getLast_reverse,
        List.head_append_of_ne_nil (List.cons_ne_nil Y1 [Y2]), List.head_cons]
      rcases hj2 with h' | h'
      . exact Or.inl (_a4 h')
      . right; rw [Sym2.eq_swap]; exact h'
    have hpe_L := hL_eq ▸ hpe_tri P1 P2 P3 hP1 hP2 hP3 X1 M1 Y1 X2 M2 Y2
    have hpe_L' : _a2 L' =
        insert s(P2.head hP2, Y1) (insert s(Y2, P3.head hP3) (insert s(Y1, Y2)
          (insert s(P1.getLast hP1, X1) (insert s(X2, P2.getLast hP2) (insert s(X1, X2)
            (insert s(M1, cur) (insert s(M2, M1) (_a2 P1 ∪ _a2 P2 ∪ _a2 P3)))))))) := by
      have h0 := hpe_pair P1 P2.reverse P3 hP1 hP2r_ne hP3 M2 M1 X1 X2 Y1 Y2
      simpa only [L', hP1_head, List.getLast_reverse, List.head_reverse, _f5] using h0
    refine hfinish L' hperm hv' (List.cons_ne_nil _ _) rfl
      (by dsimp only [L']; rw [List.getLast_append_of_ne_nil _ hP3, hP3_last]) ?_ ?_
    . intro e he_not
      rw [hpe_L', hpe_L]
      have hM1_in : M1 ∈ _a0 c h col1 ∪ _a0 c h col2 := Finset.mem_union_left _ (by simp [_a0, M1])
      have hM2_in : M2 ∈ _a0 c h col1 ∪ _a0 c h col2 := Finset.mem_union_right _ (by simp [_a0, M2])
      have hX1_in : X1 ∈ _a0 c h col1 ∪ _a0 c h col2 := Finset.mem_union_left _ hX1
      have hY1_in : Y1 ∈ _a0 c h col1 ∪ _a0 c h col2 := Finset.mem_union_left _ hY1
      have h1 : e ≠ s(M2, M1) := fun h => he_not M2 (by rw [h]; simp) hM2_in
      have h2 : e ≠ s(M1, cur) := fun h => he_not M1 (by rw [h]; simp) hM1_in
      have h3 : e ≠ s(X1, X2) := fun h => he_not X1 (by rw [h]; simp) hX1_in
      have h4 : e ≠ s(Y1, Y2) := fun h => he_not Y1 (by rw [h]; simp) hY1_in
      have h5 : e ≠ s(X1, M1) := fun h => he_not M1 (by rw [h]; simp) hM1_in
      have h6 : e ≠ s(M1, Y1) := fun h => he_not M1 (by rw [h]; simp) hM1_in
      have h7 : e ≠ s(X2, M2) := fun h => he_not M2 (by rw [h]; simp) hM2_in
      have h8 : e ≠ s(M2, Y2) := fun h => he_not M2 (by rw [h]; simp) hM2_in
      simp only [Finset.mem_insert, h1, h2, h3, h4, h5, h6, h7, h8, false_or]
      constructor
      . rintro (rfl | rfl | rfl | rfl | h)
        . exact Or.inl Sym2.eq_swap
        . exact Or.inr (Or.inr (Or.inl rfl))
        . exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        . exact Or.inr (Or.inl Sym2.eq_swap)
        . exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      . rintro (rfl | rfl | rfl | rfl | h)
        . exact Or.inl Sym2.eq_swap
        . exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
        . exact Or.inr (Or.inl rfl)
        . exact Or.inr (Or.inr (Or.inl rfl))
        . exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    . have hmem : ∀ e ∈ ({s(lo1, B1), s(T1, hi1), s(lo2, B2), s(T2, hi2)} : Finset (Sym2 Pt)), e ∈ _a2 L' := by
        intro e he
        rw [← hbulks] at he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rw [hpe_L']
        rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_swap]
      exact ⟨hmem _ (by simp), hmem _ (by simp), hmem _ (by simp), hmem _ (by simp)⟩
  have hsplice_same2 : ∀ (P1 P2 P3 : List Pt) (hP1 : P1 ≠ []) (hP2 : P2 ≠ []) (hP3 : P3 ≠ [])
      (X1 Y1 X2 Y2 : Pt) (hL_eq : L = P1 ++ [X2, M2, Y2] ++ P2 ++ [X1, M1, Y1] ++ P3),
      Adjacent X2 X1 -> Adjacent Y2 Y1 →
      ({s(P1.getLast hP1, X2), s(Y2, P2.head hP2), s(P2.getLast hP2, X1), s(Y1, P3.head hP3)} : Finset (Sym2 Pt)) =
        {s(lo1, B1), s(T1, hi1), s(lo2, B2), s(T2, hi2)} →
      X1 ∈ _a0 c h col1 -> Y1 ∈ _a0 c h col1 →
      X2 ∈ _a0 c h col2 -> Y2 ∈ _a0 c h col2 →
      Nonempty (LemmaRStepResult c d h sgn ev L 2 (_a0 c h col1 ∪ _a0 c h col2)) := by
    intro P1 P2 P3 hP1 hP2 hP3 X1 Y1 X2 Y2 hL_eq haX haY hbulks hX1 hY1 hX2 hY2
    let L' := [M2, M1] ++ P1 ++ [X2, X1] ++ P2.reverse ++ [Y2, Y1] ++ P3
    have hperm : L'.Perm L := by
      rw [hL_eq]
      have hrev : P2.reverse.Perm P2 := List.reverse_perm P2
      have h1 : L'.Perm ([M2, M1, X2, X1, Y2, Y1] ++ P1 ++ P2 ++ P3) := by
        dsimp only [L']
        have p1 : ([M2, M1] ++ P1 ++ [X2, X1] ++ P2.reverse ++ [Y2, Y1] ++ P3).Perm
            ([M2, M1] ++ (P1 ++ [X2, X1]) ++ (P2.reverse ++ [Y2, Y1]) ++ P3) := by simp [List.append_assoc]
        have p2 : ([M2, M1] ++ (P1 ++ [X2, X1]) ++ (P2.reverse ++ [Y2, Y1]) ++ P3).Perm
            ([M2, M1] ++ ([X2, X1] ++ P1) ++ ([Y2, Y1] ++ P2) ++ P3) :=
          (((List.Perm.refl _).append List.perm_append_comm).append
            (hrev.append_right _ |>.trans List.perm_append_comm)).append (List.Perm.refl _)
        have p3 : ([M2, M1] ++ ([X2, X1] ++ P1) ++ ([Y2, Y1] ++ P2) ++ P3).Perm
            ([M2, M1, X2, X1] ++ (P1 ++ [Y2, Y1]) ++ P2 ++ P3) := by simp [List.append_assoc]
        have p4 : ([M2, M1, X2, X1] ++ (P1 ++ [Y2, Y1]) ++ P2 ++ P3).Perm
            ([M2, M1, X2, X1] ++ ([Y2, Y1] ++ P1) ++ P2 ++ P3) :=
          (((List.Perm.refl _).append List.perm_append_comm).append (List.Perm.refl _)).append (List.Perm.refl _)
        have p5 : [M2, M1, X2, X1] ++ ([Y2, Y1] ++ P1) ++ P2 ++ P3 = [M2, M1, X2, X1, Y2, Y1] ++ P1 ++ P2 ++ P3 := by
          simp [List.append_assoc]
        exact p5 ▸ p1.trans (p2.trans (p3.trans p4))
      have h2 : (P1 ++ [X2, M2, Y2] ++ P2 ++ [X1, M1, Y1] ++ P3).Perm
          ([M2, M1, X2, X1, Y2, Y1] ++ P1 ++ P2 ++ P3) := by
        have p1 : (P1 ++ [X2, M2, Y2] ++ P2 ++ [X1, M1, Y1] ++ P3).Perm
            (([X2, M2, Y2] ++ P1) ++ ([X1, M1, Y1] ++ P2) ++ P3) := by
          simpa only [List.append_assoc] using
            (List.perm_append_comm.append List.perm_append_comm).append (List.Perm.refl P3)
        have p2 : (([X2, M2, Y2] ++ P1) ++ ([X1, M1, Y1] ++ P2) ++ P3).Perm
            ([X2, M2, Y2] ++ (P1 ++ [X1, M1, Y1]) ++ P2 ++ P3) := by simp [List.append_assoc]
        have p3 : ([X2, M2, Y2] ++ (P1 ++ [X1, M1, Y1]) ++ P2 ++ P3).Perm
            ([X2, M2, Y2] ++ ([X1, M1, Y1] ++ P1) ++ P2 ++ P3) :=
          (((List.Perm.refl _).append List.perm_append_comm).append (List.Perm.refl _)).append (List.Perm.refl _)
        have p4 : [X2, M2, Y2] ++ ([X1, M1, Y1] ++ P1) ++ P2 ++ P3 = [X2, M2, Y2, X1, M1, Y1] ++ P1 ++ P2 ++ P3 := by
          simp [List.append_assoc]
        have p5 : ([X2, M2, Y2, X1, M1, Y1] ++ P1 ++ P2 ++ P3).Perm
            ([M2, M1, X2, X1, Y2, Y1] ++ P1 ++ P2 ++ P3) := by
          refine (((?_ : [X2, M2, Y2, X1, M1, Y1].Perm [M2, M1, X2, X1, Y2, Y1]).append (List.Perm.refl P1)).append (List.Perm.refl P2)).append (List.Perm.refl P3)
          have ha : [X2, M2, Y2, X1, M1, Y1].Perm [M2, X2, Y2, X1, M1, Y1] := List.Perm.swap _ _ _
          have hb : [M2, X2, Y2, X1, M1, Y1].Perm [M2, X2, X1, Y2, M1, Y1] := (List.Perm.swap _ _ _).cons _ |>.cons _
          have hc : [M2, X2, X1, Y2, M1, Y1].Perm [M2, X2, X1, M1, Y2, Y1] := (List.Perm.swap _ _ _).cons _ |>.cons _ |>.cons _
          have hd : [M2, X2, X1, M1, Y2, Y1].Perm [M2, X2, M1, X1, Y2, Y1] := (List.Perm.swap _ _ _).cons _ |>.cons _
          have he : [M2, X2, M1, X1, Y2, Y1].Perm [M2, M1, X2, X1, Y2, Y1] := (List.Perm.swap _ _ _).cons _
          exact ha.trans (hb.trans (hc.trans (hd.trans he)))
        exact (p1.trans (p2.trans p3)).trans (p4 ▸ p5)
      exact h1.trans h2.symm
    have hnd' : L'.Nodup := hperm.nodup_iff.mpr hv.nodup
    have hp_all1 := _a8 hv (by simpa [List.append_assoc] using hL_eq :
      L = P1 ++ ([X2, M2, Y2] ++ P2 ++ [X1, M1, Y1] ++ P3))
    have hp_all2 := _a8 hv (by simpa [List.append_assoc] using hL_eq :
      L = (P1 ++ [X2, M2, Y2]) ++ (P2 ++ [X1, M1, Y1] ++ P3))
    have hp_all3 := _a8 hv (by simpa [List.append_assoc] using hL_eq :
      L = (P1 ++ [X2, M2, Y2] ++ P2) ++ ([X1, M1, Y1] ++ P3))
    have hp_all4 := _a8 hv hL_eq
    have hstepP1 := hp_all1.1
    have hstepP2 : ∀ i (hi : i + 1 < P2.length), Adjacent P2[i] P2[i + 1] \/ ev = some s(P2[i], P2[i + 1]) := by
      intro i hi
      have := hp_all2.2.1 i (by simp; omega)
      simpa [List.getElem_append_left (by omega : i < P2.length), List.getElem_append_left hi] using this
    have hstepP3 := hp_all4.2.1
    have hj1 : Adjacent (P1.getLast hP1) X2 \/ ev = some s(P1.getLast hP1, X2) := by
      simpa using hp_all1.2.2 hP1 (List.cons_ne_nil _ _)
    have hj2 : Adjacent Y2 (P2.head hP2) \/ ev = some s(Y2, P2.head hP2) := by
      have := hp_all2.2.2 (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
        (by simp [hP2])
      simpa [List.getLast_append_of_ne_nil, List.head_append_of_ne_nil hP2] using this
    have hj3 : Adjacent (P2.getLast hP2) X1 \/ ev = some s(P2.getLast hP2, X1) := by
      have := hp_all3.2.2 (List.append_ne_nil_of_right_ne_nil _ hP2) (List.cons_ne_nil _ _)
      simp only [List.getLast_append_of_ne_nil _ hP2, List.head_cons] at this
      exact this
    have hj4 : Adjacent Y1 (P3.head hP3) \/ ev = some s(Y1, P3.head hP3) := by
      have := hp_all4.2.2 (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) hP3
      simpa [List.getLast_append_of_ne_nil] using this
    have hP1_head : P1.head hP1 = cur := by
      have : L.head hne = P1.head hP1 := by simp only [hL_eq, List.append_assoc, List.head_append_of_ne_nil hP1]
      exact this.symm
    have hP3_last : P3.getLast hP3 = L.getLast hne := by
      simp only [hL_eq, List.getLast_append_of_ne_nil _ hP3]
    have hP2r_ne : P2.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hP2
    have hv' : ValidPath L' ev := by
      have hL'_split : L' = (([M2, M1] ++ P1) ++ ([X2, X1] ++ P2.reverse)) ++ ([Y2, Y1] ++ P3) := by
        simp [L', List.append_assoc]
      rw [hL'_split] at hnd' ⊢
      have hnd_left := (List.nodup_append.mp hnd').1
      have hnd_right := (List.nodup_append.mp hnd').2.1
      have hv_A : ValidPath ([M2, M1] ++ P1) ev :=
        _b3 (List.cons_ne_nil _ _) hP1 (List.nodup_append.mp hnd_left).1 hv.ev_nonadj
          (fun i hi => by cases i with | zero => exact Or.inl (_a4 hM1_M2) | succ _ => simp at hi)
          hstepP1 (Or.inl (by simp [hP1_head, _a4 hcur_M1]))
      have hv_B : ValidPath ([X2, X1] ++ P2.reverse) ev :=
        _b3 (List.cons_ne_nil _ _) hP2r_ne (List.nodup_append.mp hnd_left).2.1 hv.ev_nonadj
          (fun i hi => by cases i with | zero => exact Or.inl haX | succ _ => simp at hi)
          (_i5 hstepP2)
          (by
            simp only [List.getLast_cons_cons, List.getLast_singleton, List.head_reverse]
            rcases hj3 with h' | h'
            . exact Or.inl (_a4 h')
            . right; rw [Sym2.eq_swap]; exact h')
      have hv_AB : ValidPath (([M2, M1] ++ P1) ++ ([X2, X1] ++ P2.reverse)) ev := by
        refine _b3 (List.append_ne_nil_of_right_ne_nil _ hP1)
          (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _) hnd_left hv.ev_nonadj
          hv_A.step_valid hv_B.step_valid ?_
        simp only [List.getLast_append_of_ne_nil _ hP1, List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons]
        exact hj1
      have hv_C : ValidPath ([Y2, Y1] ++ P3) ev :=
        _b3 (List.cons_ne_nil _ _) hP3 hnd_right hv.ev_nonadj
          (fun i hi => by cases i with | zero => exact Or.inl haY | succ _ => simp at hi)
          hstepP3 (by simpa using hj4)
      refine _b3 (List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_right_ne_nil _ hP1) _)
        (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _) hnd' hv.ev_nonadj
        hv_AB.step_valid hv_C.step_valid ?_
      simp only [List.getLast_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ hP2r_ne),
        List.getLast_append_of_ne_nil _ hP2r_ne, List.getLast_reverse,
        List.head_append_of_ne_nil (List.cons_ne_nil Y2 [Y1]), List.head_cons]
      rcases hj2 with h' | h'
      . exact Or.inl (_a4 h')
      . right; rw [Sym2.eq_swap]; exact h'
    have hpe_L := hL_eq ▸ hpe_tri P1 P2 P3 hP1 hP2 hP3 X2 M2 Y2 X1 M1 Y1
    have hpe_L' : _a2 L' =
        insert s(P2.head hP2, Y2) (insert s(Y1, P3.head hP3) (insert s(Y2, Y1)
          (insert s(P1.getLast hP1, X2) (insert s(X1, P2.getLast hP2) (insert s(X2, X1)
            (insert s(M1, cur) (insert s(M2, M1) (_a2 P1 ∪ _a2 P2 ∪ _a2 P3)))))))) := by
      have h0 := hpe_pair P1 P2.reverse P3 hP1 hP2r_ne hP3 M2 M1 X2 X1 Y2 Y1
      simpa only [L', hP1_head, List.getLast_reverse, List.head_reverse, _f5] using h0
    refine hfinish L' hperm hv' (List.cons_ne_nil _ _) rfl
      (by dsimp only [L']; rw [List.getLast_append_of_ne_nil _ hP3, hP3_last]) ?_ ?_
    . intro e he_not
      rw [hpe_L', hpe_L]
      have hM1_in : M1 ∈ _a0 c h col1 ∪ _a0 c h col2 := Finset.mem_union_left _ (by simp [_a0, M1])
      have hM2_in : M2 ∈ _a0 c h col1 ∪ _a0 c h col2 := Finset.mem_union_right _ (by simp [_a0, M2])
      have hX2_in : X2 ∈ _a0 c h col1 ∪ _a0 c h col2 := Finset.mem_union_right _ hX2
      have hY2_in : Y2 ∈ _a0 c h col1 ∪ _a0 c h col2 := Finset.mem_union_right _ hY2
      have h1 : e ≠ s(M2, M1) := fun h => he_not M2 (by rw [h]; simp) hM2_in
      have h2 : e ≠ s(M1, cur) := fun h => he_not M1 (by rw [h]; simp) hM1_in
      have h3 : e ≠ s(X2, X1) := fun h => he_not X2 (by rw [h]; simp) hX2_in
      have h4 : e ≠ s(Y2, Y1) := fun h => he_not Y2 (by rw [h]; simp) hY2_in
      have h5 : e ≠ s(X1, M1) := fun h => he_not M1 (by rw [h]; simp) hM1_in
      have h6 : e ≠ s(M1, Y1) := fun h => he_not M1 (by rw [h]; simp) hM1_in
      have h7 : e ≠ s(X2, M2) := fun h => he_not M2 (by rw [h]; simp) hM2_in
      have h8 : e ≠ s(M2, Y2) := fun h => he_not M2 (by rw [h]; simp) hM2_in
      simp only [Finset.mem_insert, h1, h2, h3, h4, h5, h6, h7, h8, false_or]
      constructor
      . rintro (rfl | rfl | rfl | rfl | h)
        . exact Or.inl Sym2.eq_swap
        . exact Or.inr (Or.inr (Or.inl rfl))
        . exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        . exact Or.inr (Or.inl Sym2.eq_swap)
        . exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      . rintro (rfl | rfl | rfl | rfl | h)
        . exact Or.inl Sym2.eq_swap
        . exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
        . exact Or.inr (Or.inl rfl)
        . exact Or.inr (Or.inr (Or.inl rfl))
        . exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    . have hmem : ∀ e ∈ ({s(lo1, B1), s(T1, hi1), s(lo2, B2), s(T2, hi2)} : Finset (Sym2 Pt)), e ∈ _a2 L' := by
        intro e he; rw [← hbulks] at he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rw [hpe_L']
        rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_swap]
      exact ⟨hmem _ (by simp), hmem _ (by simp), hmem _ (by simp), hmem _ (by simp)⟩
  have hsplice_opp1 : ∀ (P1 P2 P3 : List Pt) (hP1 : P1 ≠ []) (hP2 : P2 ≠ []) (hP3 : P3 ≠ [])
      (X1 Y1 X2 Y2 : Pt) (hL_eq : L = P1 ++ [X1, M1, Y1] ++ P2 ++ [Y2, M2, X2] ++ P3),
      Adjacent X1 X2 -> Adjacent M2 Y2 -> Adjacent Y1 M1 →
      ({s(P1.getLast hP1, X1), s(Y1, P2.head hP2), s(P2.getLast hP2, Y2), s(X2, P3.head hP3)} : Finset (Sym2 Pt)) =
        {s(lo1, B1), s(T1, hi1), s(lo2, B2), s(T2, hi2)} →
      X1 ∈ _a0 c h col1 -> Y1 ∈ _a0 c h col1 →
      X2 ∈ _a0 c h col2 -> Y2 ∈ _a0 c h col2 →
      Nonempty (LemmaRStepResult c d h sgn ev L 2 (_a0 c h col1 ∪ _a0 c h col2)) := by
    intro P1 P2 P3 hP1 hP2 hP3 X1 Y1 X2 Y2 hL_eq haX haM2Y2 haY1M1 hbulks hX1 hY1 hX2 hY2
    let L' := [M2, Y2] ++ P2.reverse ++ [Y1, M1] ++ P1 ++ [X1, X2] ++ P3
    have hperm : L'.Perm L := by
      rw [hL_eq]
      have hrev : P2.reverse.Perm P2 := List.reverse_perm P2
      have h1 : L'.Perm ([M2, Y2, Y1, M1, X1, X2] ++ P1 ++ P2 ++ P3) := by
        dsimp only [L']
        have p1 : ([M2, Y2] ++ P2.reverse ++ [Y1, M1] ++ P1 ++ [X1, X2] ++ P3).Perm
            ([M2, Y2] ++ (P2 ++ [Y1, M1]) ++ (P1 ++ [X1, X2]) ++ P3) := by
          simpa only [List.append_assoc] using
            (((List.Perm.refl [M2, Y2]).append (hrev.append_right [Y1, M1])).append (List.Perm.refl (P1 ++ [X1, X2]))).append (List.Perm.refl P3)
        have p2 : ([M2, Y2] ++ (P2 ++ [Y1, M1]) ++ (P1 ++ [X1, X2]) ++ P3).Perm
            ([M2, Y2] ++ ([Y1, M1] ++ P2) ++ ([X1, X2] ++ P1) ++ P3) :=
          (((List.Perm.refl _).append List.perm_append_comm).append List.perm_append_comm).append (List.Perm.refl _)
        have p3 : ([M2, Y2] ++ ([Y1, M1] ++ P2) ++ ([X1, X2] ++ P1) ++ P3).Perm
            ([M2, Y2, Y1, M1] ++ (P2 ++ [X1, X2]) ++ P1 ++ P3) := by simp [List.append_assoc]
        have p4 : ([M2, Y2, Y1, M1] ++ (P2 ++ [X1, X2]) ++ P1 ++ P3).Perm
            ([M2, Y2, Y1, M1] ++ ([X1, X2] ++ P2) ++ P1 ++ P3) :=
          (((List.Perm.refl _).append List.perm_append_comm).append (List.Perm.refl _)).append (List.Perm.refl _)
        have p5 : ([M2, Y2, Y1, M1] ++ ([X1, X2] ++ P2) ++ P1 ++ P3).Perm
            ([M2, Y2, Y1, M1, X1, X2] ++ (P2 ++ P1) ++ P3) := by simp [List.append_assoc]
        have p6 : ([M2, Y2, Y1, M1, X1, X2] ++ (P2 ++ P1) ++ P3).Perm
            ([M2, Y2, Y1, M1, X1, X2] ++ (P1 ++ P2) ++ P3) :=
          ((List.Perm.refl _).append List.perm_append_comm).append (List.Perm.refl _)
        have p7 : [M2, Y2, Y1, M1, X1, X2] ++ (P1 ++ P2) ++ P3 = [M2, Y2, Y1, M1, X1, X2] ++ P1 ++ P2 ++ P3 := by
          simp [List.append_assoc]
        exact p7 ▸ p1.trans (p2.trans (p3.trans (p4.trans (p5.trans p6))))
      have h2 : (P1 ++ [X1, M1, Y1] ++ P2 ++ [Y2, M2, X2] ++ P3).Perm
          ([M2, Y2, Y1, M1, X1, X2] ++ P1 ++ P2 ++ P3) := by
        have p1 : (P1 ++ [X1, M1, Y1] ++ P2 ++ [Y2, M2, X2] ++ P3).Perm
            (([X1, M1, Y1] ++ P1) ++ ([Y2, M2, X2] ++ P2) ++ P3) := by
          simpa only [List.append_assoc] using
            (List.perm_append_comm.append List.perm_append_comm).append (List.Perm.refl P3)
        have p2 : (([X1, M1, Y1] ++ P1) ++ ([Y2, M2, X2] ++ P2) ++ P3).Perm
            ([X1, M1, Y1] ++ (P1 ++ [Y2, M2, X2]) ++ P2 ++ P3) := by simp [List.append_assoc]
        have p3 : ([X1, M1, Y1] ++ (P1 ++ [Y2, M2, X2]) ++ P2 ++ P3).Perm
            ([X1, M1, Y1] ++ ([Y2, M2, X2] ++ P1) ++ P2 ++ P3) :=
          (((List.Perm.refl _).append List.perm_append_comm).append (List.Perm.refl _)).append (List.Perm.refl _)
        have p4 : [X1, M1, Y1] ++ ([Y2, M2, X2] ++ P1) ++ P2 ++ P3 = [X1, M1, Y1, Y2, M2, X2] ++ P1 ++ P2 ++ P3 := by
          simp [List.append_assoc]
        have p5 : ([X1, M1, Y1, Y2, M2, X2] ++ P1 ++ P2 ++ P3).Perm
            ([M2, Y2, Y1, M1, X1, X2] ++ P1 ++ P2 ++ P3) := by
          refine (((?_ : [X1, M1, Y1, Y2, M2, X2].Perm [M2, Y2, Y1, M1, X1, X2]).append (List.Perm.refl P1)).append (List.Perm.refl P2)).append (List.Perm.refl P3)
          have hrev5 : [X1, M1, Y1, Y2, M2].Perm [M2, Y2, Y1, M1, X1] :=
            (List.reverse_perm [X1, M1, Y1, Y2, M2]).symm
          simpa using hrev5.append_right [X2]
        exact (p1.trans (p2.trans p3)).trans (p4 ▸ p5)
      exact h1.trans h2.symm
    have hnd' : L'.Nodup := hperm.nodup_iff.mpr hv.nodup
    have hp_all1 := _a8 hv (by simpa [List.append_assoc] using hL_eq :
      L = P1 ++ ([X1, M1, Y1] ++ P2 ++ [Y2, M2, X2] ++ P3))
    have hp_all2 := _a8 hv (by simpa [List.append_assoc] using hL_eq :
      L = (P1 ++ [X1, M1, Y1]) ++ (P2 ++ [Y2, M2, X2] ++ P3))
    have hp_all3 := _a8 hv (by simpa [List.append_assoc] using hL_eq :
      L = (P1 ++ [X1, M1, Y1] ++ P2) ++ ([Y2, M2, X2] ++ P3))
    have hp_all4 := _a8 hv hL_eq
    have hstepP1 := hp_all1.1
    have hstepP2 : ∀ i (hi : i + 1 < P2.length), Adjacent P2[i] P2[i + 1] \/ ev = some s(P2[i], P2[i + 1]) := by
      intro i hi
      have := hp_all2.2.1 i (by simp; omega)
      simpa [List.getElem_append_left (by omega : i < P2.length), List.getElem_append_left hi] using this
    have hstepP3 := hp_all4.2.1
    have hj1 : Adjacent (P1.getLast hP1) X1 \/ ev = some s(P1.getLast hP1, X1) := by
      simpa using hp_all1.2.2 hP1 (List.cons_ne_nil _ _)
    have hj2 : Adjacent Y1 (P2.head hP2) \/ ev = some s(Y1, P2.head hP2) := by
      have := hp_all2.2.2 (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
        (by simp [hP2])
      simpa [List.getLast_append_of_ne_nil, List.head_append_of_ne_nil hP2] using this
    have hj3 : Adjacent (P2.getLast hP2) Y2 \/ ev = some s(P2.getLast hP2, Y2) := by
      have := hp_all3.2.2 (List.append_ne_nil_of_right_ne_nil _ hP2) (List.cons_ne_nil _ _)
      simp only [List.getLast_append_of_ne_nil _ hP2, List.head_cons] at this
      exact this
    have hj4 : Adjacent X2 (P3.head hP3) \/ ev = some s(X2, P3.head hP3) := by
      have := hp_all4.2.2 (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) hP3
      simpa [List.getLast_append_of_ne_nil] using this
    have hP1_head : P1.head hP1 = cur := by
      have : L.head hne = P1.head hP1 := by simp only [hL_eq, List.append_assoc, List.head_append_of_ne_nil hP1]
      exact this.symm
    have hP3_last : P3.getLast hP3 = L.getLast hne := by
      simp only [hL_eq, List.getLast_append_of_ne_nil _ hP3]
    have hP2r_ne : P2.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hP2
    have hv' : ValidPath L' ev := by
      have hL'_split : L' = (([M2, Y2] ++ P2.reverse) ++ ([Y1, M1] ++ P1)) ++ ([X1, X2] ++ P3) := by
        simp [L', List.append_assoc]
      rw [hL'_split] at hnd' ⊢
      have hnd_left := (List.nodup_append.mp hnd').1
      have hnd_right := (List.nodup_append.mp hnd').2.1
      have hv_A : ValidPath ([M2, Y2] ++ P2.reverse) ev :=
        _b3 (List.cons_ne_nil _ _) hP2r_ne (List.nodup_append.mp hnd_left).1 hv.ev_nonadj
          (fun i hi => by cases i with | zero => exact Or.inl haM2Y2 | succ _ => simp at hi)
          (_i5 hstepP2)
          (by
            simp only [List.getLast_cons_cons, List.getLast_singleton, List.head_reverse]
            rcases hj3 with h' | h'
            . exact Or.inl (_a4 h')
            . right; rw [Sym2.eq_swap]; exact h')
      have hv_B : ValidPath ([Y1, M1] ++ P1) ev :=
        _b3 (List.cons_ne_nil _ _) hP1 (List.nodup_append.mp hnd_left).2.1 hv.ev_nonadj
          (fun i hi => by cases i with | zero => exact Or.inl haY1M1 | succ _ => simp at hi)
          hstepP1 (Or.inl (by simp [hP1_head, _a4 hcur_M1]))
      have hv_AB : ValidPath (([M2, Y2] ++ P2.reverse) ++ ([Y1, M1] ++ P1)) ev := by
        refine _b3 (List.append_ne_nil_of_right_ne_nil _ hP2r_ne)
          (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _) hnd_left hv.ev_nonadj
          hv_A.step_valid hv_B.step_valid ?_
        simp only [List.getLast_append_of_ne_nil _ hP2r_ne, List.getLast_reverse,
          List.head_append_of_ne_nil (List.cons_ne_nil Y1 [M1]), List.head_cons]
        rcases hj2 with h' | h'
        . exact Or.inl (_a4 h')
        . right; rw [Sym2.eq_swap]; exact h'
      have hv_C : ValidPath ([X1, X2] ++ P3) ev :=
        _b3 (List.cons_ne_nil _ _) hP3 hnd_right hv.ev_nonadj
          (fun i hi => by cases i with | zero => exact Or.inl haX | succ _ => simp at hi)
          hstepP3 (by simpa using hj4)
      refine _b3 (List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_right_ne_nil _ hP2r_ne) _)
        (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _) hnd' hv.ev_nonadj
        hv_AB.step_valid hv_C.step_valid ?_
      simp only [List.getLast_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ hP1),
        List.getLast_append_of_ne_nil _ hP1, List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons]
      exact hj1
    have hpe_L := hL_eq ▸ hpe_tri P1 P2 P3 hP1 hP2 hP3 X1 M1 Y1 Y2 M2 X2
    have hpe_L' : _a2 L' =
        insert s(P1.getLast hP1, X1) (insert s(X2, P3.head hP3) (insert s(X1, X2)
          (insert s(P2.head hP2, Y1) (insert s(M1, cur) (insert s(Y1, M1)
            (insert s(Y2, P2.getLast hP2) (insert s(M2, Y2) (_a2 P2 ∪ _a2 P1 ∪ _a2 P3)))))))) := by
      have h0 := hpe_pair P2.reverse P1 P3 hP2r_ne hP1 hP3 M2 Y2 Y1 M1 X1 X2
      simpa only [L', hP1_head, List.getLast_reverse, List.head_reverse, _f5] using h0
    refine hfinish L' hperm hv' (List.cons_ne_nil _ _) rfl
      (by dsimp only [L']; rw [List.getLast_append_of_ne_nil _ hP3, hP3_last]) ?_ ?_
    . intro e he_not
      rw [hpe_L', hpe_L, Finset.union_comm (_a2 P2) (_a2 P1)]
      have hM1_in : M1 ∈ _a0 c h col1 ∪ _a0 c h col2 := Finset.mem_union_left _ (by simp [_a0, M1])
      have hM2_in : M2 ∈ _a0 c h col1 ∪ _a0 c h col2 := Finset.mem_union_right _ (by simp [_a0, M2])
      have hX1_in : X1 ∈ _a0 c h col1 ∪ _a0 c h col2 := Finset.mem_union_left _ hX1
      have h1 : e ≠ s(M2, Y2) := fun h => he_not M2 (by rw [h]; simp) hM2_in
      have h2 : e ≠ s(Y1, M1) := fun h => he_not M1 (by rw [h]; simp) hM1_in
      have h3 : e ≠ s(M1, cur) := fun h => he_not M1 (by rw [h]; simp) hM1_in
      have h4 : e ≠ s(X1, X2) := fun h => he_not X1 (by rw [h]; simp) hX1_in
      have h5 : e ≠ s(X1, M1) := fun h => he_not M1 (by rw [h]; simp) hM1_in
      have h6 : e ≠ s(M1, Y1) := fun h => he_not M1 (by rw [h]; simp) hM1_in
      have h7 : e ≠ s(Y2, M2) := fun h => he_not M2 (by rw [h]; simp) hM2_in
      have h8 : e ≠ s(M2, X2) := fun h => he_not M2 (by rw [h]; simp) hM2_in
      simp only [Finset.mem_insert, h1, h2, h3, h4, h5, h6, h7, h8, false_or]
      constructor
      . rintro (rfl | rfl | rfl | rfl | h)
        . exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        . exact Or.inr (Or.inr (Or.inl rfl))
        . exact Or.inl Sym2.eq_swap
        . exact Or.inr (Or.inl Sym2.eq_swap)
        . exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      . rintro (rfl | rfl | rfl | rfl | h)
        . exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
        . exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
        . exact Or.inr (Or.inl rfl)
        . exact Or.inl rfl
        . exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    . have hmem : ∀ e ∈ ({s(lo1, B1), s(T1, hi1), s(lo2, B2), s(T2, hi2)} : Finset (Sym2 Pt)), e ∈ _a2 L' := by
        intro e he; rw [← hbulks] at he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rw [hpe_L']
        rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_swap]
      exact ⟨hmem _ (by simp), hmem _ (by simp), hmem _ (by simp), hmem _ (by simp)⟩
  have hsplice_opp2 : ∀ (P1 P2 P3 : List Pt) (hP1 : P1 ≠ []) (hP2 : P2 ≠ []) (hP3 : P3 ≠ [])
      (X1 Y1 X2 Y2 : Pt) (hL_eq : L = P1 ++ [X2, M2, Y2] ++ P2 ++ [Y1, M1, X1] ++ P3),
      Adjacent X2 X1 -> Adjacent M2 Y2 -> Adjacent Y1 M1 →
      ({s(P1.getLast hP1, X2), s(Y2, P2.head hP2), s(P2.getLast hP2, Y1), s(X1, P3.head hP3)} : Finset (Sym2 Pt)) =
        {s(lo1, B1), s(T1, hi1), s(lo2, B2), s(T2, hi2)} →
      X1 ∈ _a0 c h col1 -> Y1 ∈ _a0 c h col1 →
      X2 ∈ _a0 c h col2 -> Y2 ∈ _a0 c h col2 →
      Nonempty (LemmaRStepResult c d h sgn ev L 2 (_a0 c h col1 ∪ _a0 c h col2)) := by
    intro P1 P2 P3 hP1 hP2 hP3 X1 Y1 X2 Y2 hL_eq haX haM2Y2 haY1M1 hbulks hX1 hY1 hX2 hY2
    let L' := [M2, Y2] ++ P2 ++ [Y1, M1] ++ P1 ++ [X2, X1] ++ P3
    have hperm : L'.Perm L := by
      rw [hL_eq]
      have h1 : L'.Perm ([M2, Y2, Y1, M1, X2, X1] ++ P1 ++ P2 ++ P3) := by
        dsimp only [L']
        have p1 : ([M2, Y2] ++ P2 ++ [Y1, M1] ++ P1 ++ [X2, X1] ++ P3).Perm
            ([M2, Y2] ++ (P2 ++ [Y1, M1]) ++ (P1 ++ [X2, X1]) ++ P3) := by simp [List.append_assoc]
        have p2 : ([M2, Y2] ++ (P2 ++ [Y1, M1]) ++ (P1 ++ [X2, X1]) ++ P3).Perm
            ([M2, Y2] ++ ([Y1, M1] ++ P2) ++ ([X2, X1] ++ P1) ++ P3) :=
          (((List.Perm.refl _).append List.perm_append_comm).append List.perm_append_comm).append (List.Perm.refl _)
        have p3 : ([M2, Y2] ++ ([Y1, M1] ++ P2) ++ ([X2, X1] ++ P1) ++ P3).Perm
            ([M2, Y2, Y1, M1] ++ (P2 ++ [X2, X1]) ++ P1 ++ P3) := by simp [List.append_assoc]
        have p4 : ([M2, Y2, Y1, M1] ++ (P2 ++ [X2, X1]) ++ P1 ++ P3).Perm
            ([M2, Y2, Y1, M1] ++ ([X2, X1] ++ P2) ++ P1 ++ P3) :=
          (((List.Perm.refl _).append List.perm_append_comm).append (List.Perm.refl _)).append (List.Perm.refl _)
        have p5 : ([M2, Y2, Y1, M1] ++ ([X2, X1] ++ P2) ++ P1 ++ P3).Perm
            ([M2, Y2, Y1, M1, X2, X1] ++ (P2 ++ P1) ++ P3) := by simp [List.append_assoc]
        have p6 : ([M2, Y2, Y1, M1, X2, X1] ++ (P2 ++ P1) ++ P3).Perm
            ([M2, Y2, Y1, M1, X2, X1] ++ (P1 ++ P2) ++ P3) :=
          ((List.Perm.refl _).append List.perm_append_comm).append (List.Perm.refl _)
        have p7 : [M2, Y2, Y1, M1, X2, X1] ++ (P1 ++ P2) ++ P3 = [M2, Y2, Y1, M1, X2, X1] ++ P1 ++ P2 ++ P3 := by
          simp [List.append_assoc]
        exact p7 ▸ p1.trans (p2.trans (p3.trans (p4.trans (p5.trans p6))))
      have h2 : (P1 ++ [X2, M2, Y2] ++ P2 ++ [Y1, M1, X1] ++ P3).Perm
          ([M2, Y2, Y1, M1, X2, X1] ++ P1 ++ P2 ++ P3) := by
        have p1 : (P1 ++ [X2, M2, Y2] ++ P2 ++ [Y1, M1, X1] ++ P3).Perm
            (([X2, M2, Y2] ++ P1) ++ ([Y1, M1, X1] ++ P2) ++ P3) := by
          simpa only [List.append_assoc] using
            (List.perm_append_comm.append List.perm_append_comm).append (List.Perm.refl P3)
        have p2 : (([X2, M2, Y2] ++ P1) ++ ([Y1, M1, X1] ++ P2) ++ P3).Perm
            ([X2, M2, Y2] ++ (P1 ++ [Y1, M1, X1]) ++ P2 ++ P3) := by simp [List.append_assoc]
        have p3 : ([X2, M2, Y2] ++ (P1 ++ [Y1, M1, X1]) ++ P2 ++ P3).Perm
            ([X2, M2, Y2] ++ ([Y1, M1, X1] ++ P1) ++ P2 ++ P3) :=
          (((List.Perm.refl _).append List.perm_append_comm).append (List.Perm.refl _)).append (List.Perm.refl _)
        have p4 : [X2, M2, Y2] ++ ([Y1, M1, X1] ++ P1) ++ P2 ++ P3 = [X2, M2, Y2, Y1, M1, X1] ++ P1 ++ P2 ++ P3 := by
          simp [List.append_assoc]
        have p5 : ([X2, M2, Y2, Y1, M1, X1] ++ P1 ++ P2 ++ P3).Perm
            ([M2, Y2, Y1, M1, X2, X1] ++ P1 ++ P2 ++ P3) := by
          refine (((?_ : [X2, M2, Y2, Y1, M1, X1].Perm [M2, Y2, Y1, M1, X2, X1]).append (List.Perm.refl P1)).append (List.Perm.refl P2)).append (List.Perm.refl P3)
          have hrot : ([X2] ++ [M2, Y2, Y1, M1]).Perm ([M2, Y2, Y1, M1] ++ [X2]) := List.perm_append_comm
          simpa using hrot.append_right [X1]
        exact (p1.trans (p2.trans p3)).trans (p4 ▸ p5)
      exact h1.trans h2.symm
    have hnd' : L'.Nodup := hperm.nodup_iff.mpr hv.nodup
    have hp_all1 := _a8 hv (by simpa [List.append_assoc] using hL_eq :
      L = P1 ++ ([X2, M2, Y2] ++ P2 ++ [Y1, M1, X1] ++ P3))
    have hp_all2 := _a8 hv (by simpa [List.append_assoc] using hL_eq :
      L = (P1 ++ [X2, M2, Y2]) ++ (P2 ++ [Y1, M1, X1] ++ P3))
    have hp_all3 := _a8 hv (by simpa [List.append_assoc] using hL_eq :
      L = (P1 ++ [X2, M2, Y2] ++ P2) ++ ([Y1, M1, X1] ++ P3))
    have hp_all4 := _a8 hv hL_eq
    have hstepP1 := hp_all1.1
    have hstepP2 : ∀ i (hi : i + 1 < P2.length), Adjacent P2[i] P2[i + 1] \/ ev = some s(P2[i], P2[i + 1]) := by
      intro i hi
      have := hp_all2.2.1 i (by simp; omega)
      simpa [List.getElem_append_left (by omega : i < P2.length), List.getElem_append_left hi] using this
    have hstepP3 := hp_all4.2.1
    have hj1 : Adjacent (P1.getLast hP1) X2 \/ ev = some s(P1.getLast hP1, X2) := by
      simpa using hp_all1.2.2 hP1 (List.cons_ne_nil _ _)
    have hj2 : Adjacent Y2 (P2.head hP2) \/ ev = some s(Y2, P2.head hP2) := by
      have := hp_all2.2.2 (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
        (by simp [hP2])
      simpa [List.getLast_append_of_ne_nil, List.head_append_of_ne_nil hP2] using this
    have hj3 : Adjacent (P2.getLast hP2) Y1 \/ ev = some s(P2.getLast hP2, Y1) := by
      have := hp_all3.2.2 (List.append_ne_nil_of_right_ne_nil _ hP2) (List.cons_ne_nil _ _)
      simp only [List.getLast_append_of_ne_nil _ hP2, List.head_cons] at this
      exact this
    have hj4 : Adjacent X1 (P3.head hP3) \/ ev = some s(X1, P3.head hP3) := by
      have := hp_all4.2.2 (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) hP3
      simpa [List.getLast_append_of_ne_nil] using this
    have hP1_head : P1.head hP1 = cur := by
      have : L.head hne = P1.head hP1 := by simp only [hL_eq, List.append_assoc, List.head_append_of_ne_nil hP1]
      exact this.symm
    have hP3_last : P3.getLast hP3 = L.getLast hne := by
      simp only [hL_eq, List.getLast_append_of_ne_nil _ hP3]
    have hv' : ValidPath L' ev := by
      have hL'_split : L' = (([M2, Y2] ++ P2) ++ ([Y1, M1] ++ P1)) ++ ([X2, X1] ++ P3) := by
        simp [L', List.append_assoc]
      rw [hL'_split] at hnd' ⊢
      have hnd_left := (List.nodup_append.mp hnd').1
      have hnd_right := (List.nodup_append.mp hnd').2.1
      have hv_A : ValidPath ([M2, Y2] ++ P2) ev :=
        _b3 (List.cons_ne_nil _ _) hP2 (List.nodup_append.mp hnd_left).1 hv.ev_nonadj
          (fun i hi => by cases i with | zero => exact Or.inl haM2Y2 | succ _ => simp at hi)
          hstepP2 (by simpa using hj2)
      have hv_B : ValidPath ([Y1, M1] ++ P1) ev :=
        _b3 (List.cons_ne_nil _ _) hP1 (List.nodup_append.mp hnd_left).2.1 hv.ev_nonadj
          (fun i hi => by cases i with | zero => exact Or.inl haY1M1 | succ _ => simp at hi)
          hstepP1 (Or.inl (by simp [hP1_head, _a4 hcur_M1]))
      have hv_AB : ValidPath (([M2, Y2] ++ P2) ++ ([Y1, M1] ++ P1)) ev := by
        refine _b3 (List.append_ne_nil_of_right_ne_nil _ hP2)
          (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _) hnd_left hv.ev_nonadj
          hv_A.step_valid hv_B.step_valid ?_
        simp only [List.getLast_append_of_ne_nil _ hP2, List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons]
        exact hj3
      have hv_C : ValidPath ([X2, X1] ++ P3) ev :=
        _b3 (List.cons_ne_nil _ _) hP3 hnd_right hv.ev_nonadj
          (fun i hi => by cases i with | zero => exact Or.inl haX | succ _ => simp at hi)
          hstepP3 (by simpa using hj4)
      refine _b3 (List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_right_ne_nil _ hP2) _)
        (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _) hnd' hv.ev_nonadj
        hv_AB.step_valid hv_C.step_valid ?_
      simp only [List.getLast_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ hP1),
        List.getLast_append_of_ne_nil _ hP1, List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons]
      exact hj1
    have hpe_L := hL_eq ▸ hpe_tri P1 P2 P3 hP1 hP2 hP3 X2 M2 Y2 Y1 M1 X1
    have hpe_L' : _a2 L' =
        insert s(P1.getLast hP1, X2) (insert s(X1, P3.head hP3) (insert s(X2, X1)
          (insert s(P2.getLast hP2, Y1) (insert s(M1, cur) (insert s(Y1, M1)
            (insert s(Y2, P2.head hP2) (insert s(M2, Y2) (_a2 P2 ∪ _a2 P1 ∪ _a2 P3)))))))) := by
      have h0 := hpe_pair P2 P1 P3 hP2 hP1 hP3 M2 Y2 Y1 M1 X2 X1
      simpa only [L', hP1_head] using h0
    refine hfinish L' hperm hv' (List.cons_ne_nil _ _) rfl
      (by dsimp only [L']; rw [List.getLast_append_of_ne_nil _ hP3, hP3_last]) ?_ ?_
    . intro e he_not
      rw [hpe_L', hpe_L, Finset.union_comm (_a2 P2) (_a2 P1)]
      have hM1_in : M1 ∈ _a0 c h col1 ∪ _a0 c h col2 := Finset.mem_union_left _ (by simp [_a0, M1])
      have hM2_in : M2 ∈ _a0 c h col1 ∪ _a0 c h col2 := Finset.mem_union_right _ (by simp [_a0, M2])
      have hX2_in : X2 ∈ _a0 c h col1 ∪ _a0 c h col2 := Finset.mem_union_right _ hX2
      have h1 : e ≠ s(M2, Y2) := fun h => he_not M2 (by rw [h]; simp) hM2_in
      have h2 : e ≠ s(Y1, M1) := fun h => he_not M1 (by rw [h]; simp) hM1_in
      have h3 : e ≠ s(M1, cur) := fun h => he_not M1 (by rw [h]; simp) hM1_in
      have h4 : e ≠ s(X2, X1) := fun h => he_not X2 (by rw [h]; simp) hX2_in
      have h5 : e ≠ s(X2, M2) := fun h => he_not M2 (by rw [h]; simp) hM2_in
      have h6 : e ≠ s(M1, X1) := fun h => he_not M1 (by rw [h]; simp) hM1_in
      simp only [Finset.mem_insert, h1, h2, h3, h4, h5, h6, false_or]
      constructor
      . rintro (rfl | rfl | rfl | rfl | h)
        . exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        . exact Or.inr (Or.inr (Or.inl rfl))
        . exact Or.inr (Or.inl rfl)
        . exact Or.inl rfl
        . exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      . rintro (rfl | rfl | rfl | rfl | h)
        . exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        . exact Or.inr (Or.inr (Or.inl rfl))
        . exact Or.inr (Or.inl rfl)
        . exact Or.inl rfl
        . exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    . have hmem : ∀ e ∈ ({s(lo1, B1), s(T1, hi1), s(lo2, B2), s(T2, hi2)} : Finset (Sym2 Pt)), e ∈ _a2 L' := by
        intro e he; rw [← hbulks] at he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rw [hpe_L']
        rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_swap]
      exact ⟨hmem _ (by simp), hmem _ (by simp), hmem _ (by simp), hmem _ (by simp)⟩
  have hM1T1 : Adjacent M1 T1 := _h1 c h col1
  have hM1B1 : Adjacent M1 B1 := _a4 (_h2 c h col1)
  have hM2T2 : Adjacent M2 T2 := _h1 c h col2
  have hM2B2 : Adjacent M2 B2 := _a4 (_h2 c h col2)
  rcases hsep_idx with h12 | h21
  .
    let P1 := L.take (i1 - 1)
    let P2 := (L.drop (i1 + 2)).take (i2 - 1 - (i1 + 2))
    let P3 := L.drop (i2 + 2)
    have hP1 : P1 ≠ [] := by intro heq; have := congrArg List.length heq; rw [List.length_nil] at this; simp [P1, Nat.min_eq_left (by omega : i1 - 1 <= L.length)] at this; omega
    have hP2 : P2 ≠ [] := by intro heq; have := congrArg List.length heq; rw [List.length_nil] at this; simp [P2] at this; omega
    have hP3 : P3 ≠ [] := by intro heq; have := congrArg List.length heq; rw [List.length_nil] at this; simp [P3] at this; omega
    have hsp := _n0 (by omega : 1 <= i1) (by omega : i1 + 3 <= i2) (by omega : i2 + 1 < L.length)
    have hP1_last_eq : P1.getLast hP1 = L[i1 - 2]'(by omega) := by
      rw [List.getLast_eq_getElem, List.getElem_take]; congr 1; simp [P1]; omega
    have hP2_head_eq : P2.head hP2 = L[i1 + 2]'(by omega) := by
      rw [List.head_eq_getElem_zero, List.getElem_take, List.getElem_drop]
    have hP2_last_eq : P2.getLast hP2 = L[i2 - 2]'(by omega) := by
      rw [List.getLast_eq_getElem, List.getElem_take, List.getElem_drop]; congr 1; simp [P2]; omega
    have hP3_head_eq : P3.head hP3 = L[i2 + 2]'hhi2 := by
      rw [List.head_eq_getElem_zero, List.getElem_drop]
    rcases hwin1 with ⟨h1a, h1b, h1c, h1d⟩ | ⟨h1a, h1b, h1c, h1d⟩ <;>
    rcases hwin2 with ⟨h2a, h2b, h2c, h2d⟩ | ⟨h2a, h2b, h2c, h2d⟩
    .
      refine hsplice_same P1 P2 P3 hP1 hP2 hP3 B1 T1 B2 T2
        (by simpa [P1, P2, P3, h1b, hM1, h1c, h2b, hM2, h2c, B1, M1, T1, B2, M2, T2] using hsp)
        hB1_B2 hT1_T2
        (by rw [hP1_last_eq, h1a, hP2_head_eq, h1d, hP2_last_eq, h2a, hP3_head_eq, h2d])
        (by simp [_a0, B1]) (by simp [_a0, T1]) (by simp [_a0, B2]) (by simp [_a0, T2])
    .
      refine hsplice_opp1 P1 P2 P3 hP1 hP2 hP3 B1 T1 B2 T2
        (by simpa [P1, P2, P3, h1b, hM1, h1c, h2b, hM2, h2c, B1, M1, T1, B2, M2, T2] using hsp)
        hB1_B2 hM2T2 (_a4 hM1T1)
        (by rw [hP1_last_eq, h1a, hP2_head_eq, h1d, hP2_last_eq, h2a, hP3_head_eq, h2d]; ext e; simp [Sym2.eq_swap]; tauto)
        (by simp [_a0, B1]) (by simp [_a0, T1]) (by simp [_a0, B2]) (by simp [_a0, T2])
    .
      refine hsplice_opp1 P1 P2 P3 hP1 hP2 hP3 T1 B1 T2 B2
        (by simpa [P1, P2, P3, h1b, hM1, h1c, h2b, hM2, h2c, B1, M1, T1, B2, M2, T2] using hsp)
        hT1_T2 hM2B2 (_a4 hM1B1)
        (by rw [hP1_last_eq, h1a, hP2_head_eq, h1d, hP2_last_eq, h2a, hP3_head_eq, h2d]; ext e; simp [Sym2.eq_swap]; tauto)
        (by simp [_a0, T1]) (by simp [_a0, B1]) (by simp [_a0, T2]) (by simp [_a0, B2])
    .
      refine hsplice_same P1 P2 P3 hP1 hP2 hP3 T1 B1 T2 B2
        (by simpa [P1, P2, P3, h1b, hM1, h1c, h2b, hM2, h2c, B1, M1, T1, B2, M2, T2] using hsp)
        hT1_T2 hB1_B2
        (by rw [hP1_last_eq, h1a, hP2_head_eq, h1d, hP2_last_eq, h2a, hP3_head_eq, h2d]; ext e; simp [Sym2.eq_swap]; tauto)
        (by simp [_a0, T1]) (by simp [_a0, B1]) (by simp [_a0, T2]) (by simp [_a0, B2])
  .
    let P1 := L.take (i2 - 1)
    let P2 := (L.drop (i2 + 2)).take (i1 - 1 - (i2 + 2))
    let P3 := L.drop (i1 + 2)
    have hP1 : P1 ≠ [] := by intro heq; have := congrArg List.length heq; rw [List.length_nil] at this; simp [P1, Nat.min_eq_left (by omega : i2 - 1 <= L.length)] at this; omega
    have hP2 : P2 ≠ [] := by intro heq; have := congrArg List.length heq; rw [List.length_nil] at this; simp [P2] at this; omega
    have hP3 : P3 ≠ [] := by intro heq; have := congrArg List.length heq; rw [List.length_nil] at this; simp [P3] at this; omega
    have hsp := _n0 (by omega : 1 <= i2) (by omega : i2 + 3 <= i1) (by omega : i1 + 1 < L.length)
    have hP1_last_eq : P1.getLast hP1 = L[i2 - 2]'(by omega) := by
      rw [List.getLast_eq_getElem, List.getElem_take]; congr 1; simp [P1]; omega
    have hP2_head_eq : P2.head hP2 = L[i2 + 2]'(by omega) := by
      rw [List.head_eq_getElem_zero, List.getElem_take, List.getElem_drop]
    have hP2_last_eq : P2.getLast hP2 = L[i1 - 2]'(by omega) := by
      rw [List.getLast_eq_getElem, List.getElem_take, List.getElem_drop]; congr 1; simp [P2]; omega
    have hP3_head_eq : P3.head hP3 = L[i1 + 2]'hhi1 := by
      rw [List.head_eq_getElem_zero, List.getElem_drop]
    rcases hwin1 with ⟨h1a, h1b, h1c, h1d⟩ | ⟨h1a, h1b, h1c, h1d⟩ <;>
    rcases hwin2 with ⟨h2a, h2b, h2c, h2d⟩ | ⟨h2a, h2b, h2c, h2d⟩
    .
      refine hsplice_same2 P1 P2 P3 hP1 hP2 hP3 B1 T1 B2 T2
        (by simpa [P1, P2, P3, h1b, hM1, h1c, h2b, hM2, h2c, B1, M1, T1, B2, M2, T2] using hsp)
        (_a4 hB1_B2) (_a4 hT1_T2)
        (by rw [hP1_last_eq, h2a, hP2_head_eq, h2d, hP2_last_eq, h1a, hP3_head_eq, h1d]; ext e; simp [Sym2.eq_swap]; tauto)
        (by simp [_a0, B1]) (by simp [_a0, T1]) (by simp [_a0, B2]) (by simp [_a0, T2])
    .
      refine hsplice_opp2 P1 P2 P3 hP1 hP2 hP3 T1 B1 T2 B2
        (by simpa [P1, P2, P3, h1b, hM1, h1c, h2b, hM2, h2c, B1, M1, T1, B2, M2, T2] using hsp)
        (_a4 hT1_T2) hM2B2 (_a4 hM1B1)
        (by rw [hP1_last_eq, h2a, hP2_head_eq, h2d, hP2_last_eq, h1a, hP3_head_eq, h1d]; ext e; simp [Sym2.eq_swap]; tauto)
        (by simp [_a0, T1]) (by simp [_a0, B1]) (by simp [_a0, T2]) (by simp [_a0, B2])
    .
      refine hsplice_opp2 P1 P2 P3 hP1 hP2 hP3 B1 T1 B2 T2
        (by simpa [P1, P2, P3, h1b, hM1, h1c, h2b, hM2, h2c, B1, M1, T1, B2, M2, T2] using hsp)
        (_a4 hB1_B2) hM2T2 (_a4 hM1T1)
        (by rw [hP1_last_eq, h2a, hP2_head_eq, h2d, hP2_last_eq, h1a, hP3_head_eq, h1d]; ext e; simp [Sym2.eq_swap]; tauto)
        (by simp [_a0, B1]) (by simp [_a0, T1]) (by simp [_a0, B2]) (by simp [_a0, T2])
    .
      refine hsplice_same2 P1 P2 P3 hP1 hP2 hP3 T1 B1 T2 B2
        (by simpa [P1, P2, P3, h1b, hM1, h1c, h2b, hM2, h2c, B1, M1, T1, B2, M2, T2] using hsp)
        (_a4 hT1_T2) (_a4 hB1_B2)
        (by rw [hP1_last_eq, h2a, hP2_head_eq, h2d, hP2_last_eq, h1a, hP3_head_eq, h1d]; ext e; simp [Sym2.eq_swap]; tauto)
        (by simp [_a0, T1]) (by simp [_a0, B1]) (by simp [_a0, T2]) (by simp [_a0, B2])
noncomputable def _m2 (startMid : Pt) (d : Fin 3) (sgn : ℤ) (steps : ℕ) : Finset Pt :=
  (Finset.Icc (1 : ℕ) steps).image fun (k : ℕ) => _b8 startMid d sgn (k : ℤ)
noncomputable def _d5 (c d : Fin 3) (h : ℤ) (startMid : Pt) (sgn : ℤ) (steps : ℕ) : Finset Pt :=
  (_m2 startMid d sgn steps).biUnion fun col => _a0 c h col
noncomputable def _h4 (c d : Fin 3) (h : ℤ) (startMid : Pt) (sgn : ℤ) (steps : ℕ)
    (G : Finset Pt × Finset (Sym2 Pt)) : Finset Pt × Finset (Sym2 Pt) :=
  let cols := _m2 startMid d sgn steps
  let allSites := _d5 c d h startMid sgn steps
  let pilCols := cols.filter fun col => _d0 c h col ∈ G.1 /\ _b6 c h col ∈ G.1 /\ _d1 c h col ∈ G.1
  let nonPilSites := (cols \ pilCols).biUnion fun col => _a0 c h col
  let V' := G.1 \ nonPilSites
  let keepBulkPil := pilCols.biUnion fun col => {s(_e1 c h col, _d0 c h col), s(_d1 c h col, _g8 c h col)}
  let pilVertEdges := pilCols.biUnion fun col => {s(_d0 c h col, _b6 c h col), s(_b6 c h col, _d1 c h col)}
  let E' := (G.2.filter fun e => (∀ v ∈ e, v ∉ allSites) \/ e ∈ keepBulkPil) ∪ pilVertEdges
  (V', E')
structure LemmaRResult (c d : Fin 3) (h : ℤ) (sgn : ℤ) (ev : Option (Sym2 Pt))
    (L : List Pt) (hne : L ≠ []) (steps : ℕ) where
  L' : List Pt
  valid : ValidPath L' ev
  hne' : L' ≠ []
  head_eq : L'.head hne' = _b8 (L.head hne) d sgn (steps : ℤ)
  last_eq : L'.getLast hne' = L.getLast hne
  len_ge : L.length <= L'.length
  len_le : L'.length <= L.length + steps
  ordAdj_ge : _d7 L.toFinset + 2 * (L'.length - L.length) <= _d7 L'.toFinset
  ext_mem : ∀ v ∉ _d5 c d h (L.head hne) sgn steps, v ∈ L' ↔ v ∈ L
  ext_edges : ∀ e, (∀ v ∈ e, v ∉ _d5 c d h (L.head hne) sgn steps) -> (e ∈ _a2 L' ↔ e ∈ _a2 L)
  sites_iff : ∀ k : ℕ, 1 <= k -> k <= steps →
    let col := _b8 (L.head hne) d sgn (k : ℤ)
    (_d0 c h col ∈ L' /\ _b6 c h col ∈ L' /\ _d1 c h col ∈ L') ↔ _c9 c h col L
  pil_bulk : ∀ k : ℕ, 1 <= k -> k <= steps →
    let col := _b8 (L.head hne) d sgn (k : ℤ)
    _c9 c h col L →
      s(_e1 c h col, _d0 c h col) ∈ _a2 L' ∧
      s(_d1 c h col, _g8 c h col) ∈ _a2 L'
lemma _t8 {c d : Fin 3} (hcd : c ≠ d) {h : ℤ} {sgn : ℤ} (hsgn : sgn = 1 \/ sgn = -1)
    {ev : Option (Sym2 Pt)} :
    ∀ (steps : ℕ) {L : List Pt} (hv : ValidPath L ev) (hne : L ≠ []),
      (L.head hne) c = h + 2 →
      (∀ k : ℕ, 1 <= k -> k <= steps →
        _d3 c h (_b8 (L.head hne) d sgn (k : ℤ)) L ∨
        _c9 c h (_b8 (L.head hne) d sgn (k : ℤ)) L) →
      (1 <= steps -> _d3 c h (_b8 (L.head hne) d sgn (steps : ℤ)) L) →
      Nonempty (LemmaRResult c d h sgn ev L hne steps) := by
  intro steps
  induction steps using Nat.strong_induction_on with
  | h steps ih =>
    intro L hv hne hmid hcols hlast_empty
    by_cases h0 : steps = 0
    . subst h0
      refine ⟨⟨L, hv, hne, by simp [_p5], rfl, le_rfl, le_rfl, by simp,
        fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun k hk1 hk2 => by omega, fun k hk1 hk2 => by omega⟩⟩
    . have hpos : 1 <= steps := by omega
      rcases hcols 1 le_rfl hpos with hempty1 | hpil1
      .
        obtain ⟨res1⟩ := _v4 hcd hsgn hv hne hmid hempty1
        have hstep_mid : (res1.L'.head res1.hne') c = h + 2 := by
          rw [res1.head_eq hne, _c0 _ hcd]; exact hmid
        have hdisj_k : ∀ k : ℕ, 1 <= k -> k <= steps - 1 →
            Disjoint (_a0 c h (_b8 (L.head hne) d sgn 1))
              (_a0 c h (_b8 (res1.L'.head res1.hne') d sgn (k : ℤ))) := by
          intro k hk1 hk2
          rw [res1.head_eq hne, _f2]
          refine _g7 ⟨d, hcd.symm, ?_⟩
          simp only [_c2]
          rcases hsgn with rfl | rfl <;> omega
        have hcols' : ∀ k : ℕ, 1 <= k -> k <= steps - 1 →
            _d3 c h (_b8 (res1.L'.head res1.hne') d sgn (k : ℤ)) res1.L' ∨
            _c9 c h (_b8 (res1.L'.head res1.hne') d sgn (k : ℤ)) res1.L' := by
          intro k hk1 hk2
          have hdj := hdisj_k k hk1 hk2
          have heq_col : _b8 (res1.L'.head res1.hne') d sgn (k : ℤ) =
              _b8 (L.head hne) d sgn ((k + 1 : ℕ) : ℤ) := by
            rw [res1.head_eq hne, _f2]; push_cast; ring_nf
          rw [heq_col] at hdj ⊢
          rcases hcols (k + 1) (by omega) (by omega) with hemp | hpil
          . left
            refine ⟨fun h' => hemp.1 ((res1.ext_mem _ (Finset.disjoint_right.mp hdj (by simp [_a0]))).mp h'),
                    fun h' => hemp.2.1 ((res1.ext_mem _ (Finset.disjoint_right.mp hdj (by simp [_a0]))).mp h'),
                    fun h' => hemp.2.2 ((res1.ext_mem _ (Finset.disjoint_right.mp hdj (by simp [_a0]))).mp h')⟩
          . right
            have hnot_lo : _e1 c h (_b8 (L.head hne) d sgn ((k + 1 : ℕ) : ℤ)) ∉ _a0 c h (_b8 (L.head hne) d sgn 1) := by
              simp only [_a0, _e1, _d0, _b6, _d1, Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨fun h' => by have := congrFun h' c; simp at this,
                      fun h' => by have := congrFun h' c; simp at this,
                      fun h' => by have := congrFun h' c; simp at this⟩
            have hnot_hi : _g8 c h (_b8 (L.head hne) d sgn ((k + 1 : ℕ) : ℤ)) ∉ _a0 c h (_b8 (L.head hne) d sgn 1) := by
              simp only [_a0, _g8, _d0, _b6, _d1, Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨fun h' => by have := congrFun h' c; simp at this,
                      fun h' => by have := congrFun h' c; simp at this,
                      fun h' => by have := congrFun h' c; simp at this⟩
            have hnotB := Finset.disjoint_right.mp hdj (Finset.mem_insert_self _ _)
            have hnotM := Finset.disjoint_right.mp hdj (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            have hnotT := Finset.disjoint_right.mp hdj (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            refine ⟨(res1.ext_edges _ (fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption)).mpr hpil.1,
                    (res1.ext_edges _ (fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption)).mpr hpil.2.1,
                    (res1.ext_edges _ (fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption)).mpr hpil.2.2.1,
                    (res1.ext_edges _ (fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption)).mpr hpil.2.2.2⟩
        have hlast_empty' : 1 <= steps - 1 -> _d3 c h (_b8 (res1.L'.head res1.hne') d sgn ((steps - 1 : ℕ) : ℤ)) res1.L' := by
          intro hge
          have hdj := hdisj_k (steps - 1) hge le_rfl
          have heq_col : _b8 (res1.L'.head res1.hne') d sgn ((steps - 1 : ℕ) : ℤ) =
              _b8 (L.head hne) d sgn (steps : ℤ) := by
            rw [res1.head_eq hne, _f2]; congr 1; omega
          rw [heq_col] at hdj ⊢
          have hemp := hlast_empty hpos
          exact ⟨fun h' => hemp.1 ((res1.ext_mem _ (Finset.disjoint_right.mp hdj (by simp [_a0]))).mp h'),
                 fun h' => hemp.2.1 ((res1.ext_mem _ (Finset.disjoint_right.mp hdj (by simp [_a0]))).mp h'),
                 fun h' => hemp.2.2 ((res1.ext_mem _ (Finset.disjoint_right.mp hdj (by simp [_a0]))).mp h')⟩
        obtain ⟨res2⟩ := ih (steps - 1) (by omega) res1.valid res1.hne' hstep_mid hcols' hlast_empty'
        have hsites_split : _d5 c d h (L.head hne) sgn steps =
            _a0 c h (_b8 (L.head hne) d sgn 1) ∪
            _d5 c d h (res1.L'.head res1.hne') sgn (steps - 1) := by
          ext v
          simp only [_d5, _m2, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]
          constructor
          . rintro ⟨col, ⟨k, ⟨hk1, hk2⟩, rfl⟩, hv_col⟩
            by_cases hkeq : k = 1
            . subst hkeq; exact Or.inl hv_col
            . right
              refine ⟨_b8 (L.head hne) d sgn (k : ℤ), ⟨k - 1, ⟨by omega, by omega⟩, ?_⟩, hv_col⟩
              rw [res1.head_eq hne, _f2]; congr 1; omega
          . rintro (hv1 | ⟨col, ⟨k, ⟨hk1, hk2⟩, rfl⟩, hv_col⟩)
            . exact ⟨_b8 (L.head hne) d sgn 1, ⟨1, ⟨le_rfl, hpos⟩, by simp⟩, hv1⟩
            . refine ⟨_b8 (L.head hne) d sgn ((k + 1 : ℕ) : ℤ), ⟨k + 1, ⟨by omega, by omega⟩, rfl⟩, ?_⟩
              rw [res1.head_eq hne, _f2] at hv_col
              have : ((1 : ℕ) : ℤ) + (k : ℤ) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
              rwa [this] at hv_col
        have hdisj_1_rest : Disjoint (_a0 c h (_b8 (L.head hne) d sgn 1))
            (_d5 c d h (res1.L'.head res1.hne') sgn (steps - 1)) := by
          rw [Finset.disjoint_right]
          intro v hv
          simp only [_d5, _m2, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc] at hv
          rcases hv with ⟨_, ⟨k, ⟨hk1, hk2⟩, rfl⟩, hv_col⟩
          exact Finset.disjoint_right.mp (hdisj_k k hk1 hk2) hv_col
        refine ⟨⟨res2.L', res2.valid, res2.hne', ?_, ?_,
          by have := res1.len_ge; have := res2.len_ge; omega,
          by have := res1.len_le; have := res2.len_le; omega, ?_, ?_, ?_, ?_, ?_⟩⟩
        . rw [res2.head_eq, res1.head_eq hne, _f2]; congr 1; omega
        . rw [res2.last_eq, res1.last_eq hne]
        . have h1 := res1.ordAdj_ge
          have h2 := res2.ordAdj_ge
          have hlen1 := res1.len_ge; have hlen2 := res2.len_ge
          omega
        . intro v hv_not
          rw [hsites_split, Finset.mem_union, not_or] at hv_not
          exact (res2.ext_mem v hv_not.2).trans (res1.ext_mem v hv_not.1)
        . intro e he_not
          have h1 : ∀ v ∈ e, v ∉ _a0 c h (_b8 (L.head hne) d sgn 1) := fun v hv =>
            fun hm => he_not v hv (by rw [hsites_split]; exact Finset.mem_union_left _ hm)
          have h2 : ∀ v ∈ e, v ∉ _d5 c d h (res1.L'.head res1.hne') sgn (steps - 1) := fun v hv =>
            fun hm => he_not v hv (by rw [hsites_split]; exact Finset.mem_union_right _ hm)
          exact (res2.ext_edges e h2).trans (res1.ext_edges e h1)
        . intro k hk1 hk2
          by_cases hk_eq : k = 1
          . subst hk_eq
            dsimp only
            push_cast
            have hnot_B : _d0 c h (_b8 (L.head hne) d sgn 1) ∉ _d5 c d h (res1.L'.head res1.hne') sgn (steps - 1) :=
              Finset.disjoint_left.mp hdisj_1_rest (by simp [_a0])
            have hnot_M : _b6 c h (_b8 (L.head hne) d sgn 1) ∉ _d5 c d h (res1.L'.head res1.hne') sgn (steps - 1) :=
              Finset.disjoint_left.mp hdisj_1_rest (by simp [_a0])
            have hnot_T : _d1 c h (_b8 (L.head hne) d sgn 1) ∉ _d5 c d h (res1.L'.head res1.hne') sgn (steps - 1) :=
              Finset.disjoint_left.mp hdisj_1_rest (by simp [_a0])
            rw [res2.ext_mem _ hnot_B, res2.ext_mem _ hnot_M, res2.ext_mem _ hnot_T]
            simpa using res1.touched_sites_iff 1 le_rfl le_rfl hne
          . dsimp only
            have heq_col : _b8 (L.head hne) d sgn (k : ℤ) =
                _b8 (res1.L'.head res1.hne') d sgn ((k - 1 : ℕ) : ℤ) := by
              rw [res1.head_eq hne, _f2]; congr 1; omega
            rw [heq_col]
            refine (res2.sites_iff (k - 1) (by omega) (by omega)).trans ?_
            have hdj := hdisj_k (k - 1) (by omega) (by omega)
            have hnot_lo : _e1 c h (_b8 (res1.L'.head res1.hne') d sgn ((k - 1 : ℕ) : ℤ)) ∉ _a0 c h (_b8 (L.head hne) d sgn 1) := by
              simp only [_a0, _e1, _d0, _b6, _d1, Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨fun h' => by have := congrFun h' c; simp at this,
                      fun h' => by have := congrFun h' c; simp at this,
                      fun h' => by have := congrFun h' c; simp at this⟩
            have hnot_hi : _g8 c h (_b8 (res1.L'.head res1.hne') d sgn ((k - 1 : ℕ) : ℤ)) ∉ _a0 c h (_b8 (L.head hne) d sgn 1) := by
              simp only [_a0, _g8, _d0, _b6, _d1, Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨fun h' => by have := congrFun h' c; simp at this,
                      fun h' => by have := congrFun h' c; simp at this,
                      fun h' => by have := congrFun h' c; simp at this⟩
            have hnotB := Finset.disjoint_right.mp hdj (Finset.mem_insert_self _ _)
            have hnotM := Finset.disjoint_right.mp hdj (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            have hnotT := Finset.disjoint_right.mp hdj (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            unfold _c9
            rw [res1.ext_edges _ (fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption),
                res1.ext_edges _ (fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption),
                res1.ext_edges _ (fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption),
                res1.ext_edges _ (fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption)]
        . intro k hk1 hk2
          dsimp only
          intro hpil_k
          by_cases hk_eq : k = 1
          . subst hk_eq; exfalso; exact hempty1.1 (_b5 hpil_k).1
          . have heq_col : _b8 (L.head hne) d sgn (k : ℤ) =
                _b8 (res1.L'.head res1.hne') d sgn ((k - 1 : ℕ) : ℤ) := by
              rw [res1.head_eq hne, _f2]; congr 1; omega
            rw [heq_col] at hpil_k ⊢
            have hdj := hdisj_k (k - 1) (by omega) (by omega)
            have hnot_lo : _e1 c h (_b8 (res1.L'.head res1.hne') d sgn ((k - 1 : ℕ) : ℤ)) ∉ _a0 c h (_b8 (L.head hne) d sgn 1) := by
              simp only [_a0, _e1, _d0, _b6, _d1, Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨fun h' => by have := congrFun h' c; simp at this,
                      fun h' => by have := congrFun h' c; simp at this,
                      fun h' => by have := congrFun h' c; simp at this⟩
            have hnot_hi : _g8 c h (_b8 (res1.L'.head res1.hne') d sgn ((k - 1 : ℕ) : ℤ)) ∉ _a0 c h (_b8 (L.head hne) d sgn 1) := by
              simp only [_a0, _g8, _d0, _b6, _d1, Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨fun h' => by have := congrFun h' c; simp at this,
                      fun h' => by have := congrFun h' c; simp at this,
                      fun h' => by have := congrFun h' c; simp at this⟩
            have hnotB := Finset.disjoint_right.mp hdj (Finset.mem_insert_self _ _)
            have hnotM := Finset.disjoint_right.mp hdj (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            have hnotT := Finset.disjoint_right.mp hdj (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            have hpil_k' : _c9 c h (_b8 (res1.L'.head res1.hne') d sgn ((k - 1 : ℕ) : ℤ)) res1.L' :=
              ⟨(res1.ext_edges _ (fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption)).mpr hpil_k.1,
               (res1.ext_edges _ (fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption)).mpr hpil_k.2.1,
               (res1.ext_edges _ (fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption)).mpr hpil_k.2.2.1,
               (res1.ext_edges _ (fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption)).mpr hpil_k.2.2.2⟩
            exact res2.pil_bulk (k - 1) (by omega) (by omega) hpil_k'
      .
        have hge2 : 2 <= steps := by
          by_contra hlt
          have hs1 : steps = 1 := by omega
          subst hs1
          exact (hlast_empty le_rfl).1 (_b5 hpil1).1
        have hstep2 : Nonempty (LemmaRStepResult c d h sgn ev L 2
            (_a0 c h (_b8 (L.head hne) d sgn 1) ∪ _a0 c h (_b8 (L.head hne) d sgn 2))) := by
          rcases hcols 2 (by omega) hge2 with hempty2 | hpil2
          . exact _v3 hcd hsgn hv hne hmid hpil1 hempty2
          . exact _v2 hcd hsgn hv hne hmid hpil1 hpil2
        obtain ⟨res1⟩ := hstep2
        have hstep_mid : (res1.L'.head res1.hne') c = h + 2 := by
          rw [res1.head_eq hne, _c0 _ hcd]; exact hmid
        let T12 := _a0 c h (_b8 (L.head hne) d sgn 1) ∪ _a0 c h (_b8 (L.head hne) d sgn 2)
        have hdisj_k : ∀ k : ℕ, 1 <= k -> k <= steps - 2 →
            Disjoint T12 (_a0 c h (_b8 (res1.L'.head res1.hne') d sgn (k : ℤ))) := by
          intro k hk1 hk2
          rw [res1.head_eq hne, _f2]
          rw [Finset.disjoint_union_left]
          constructor <;> (
            refine _g7 ⟨d, hcd.symm, ?_⟩
            simp only [_c2]
            rcases hsgn with rfl | rfl <;> omega)
        have hnot_lohi : ∀ (col : Pt), _e1 c h col ∉ T12 /\ _g8 c h col ∉ T12 := by
          intro col
          constructor <;> (
            simp only [T12, _a0, _e1, _g8, _d0, _b6, _d1, Finset.mem_union,
              Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨⟨fun h' => by have := congrFun h' c; simp at this,
                     fun h' => by have := congrFun h' c; simp at this,
                     fun h' => by have := congrFun h' c; simp at this⟩,
                    ⟨fun h' => by have := congrFun h' c; simp at this,
                     fun h' => by have := congrFun h' c; simp at this,
                     fun h' => by have := congrFun h' c; simp at this⟩⟩)
        have hcols' : ∀ k : ℕ, 1 <= k -> k <= steps - 2 →
            _d3 c h (_b8 (res1.L'.head res1.hne') d sgn (k : ℤ)) res1.L' ∨
            _c9 c h (_b8 (res1.L'.head res1.hne') d sgn (k : ℤ)) res1.L' := by
          intro k hk1 hk2
          have hdj := hdisj_k k hk1 hk2
          have heq_col : _b8 (res1.L'.head res1.hne') d sgn (k : ℤ) =
              _b8 (L.head hne) d sgn ((k + 2 : ℕ) : ℤ) := by
            rw [res1.head_eq hne, _f2]; push_cast; ring_nf
          rw [heq_col] at hdj ⊢
          rcases hcols (k + 2) (by omega) (by omega) with hemp | hpil
          . left
            exact ⟨fun h' => hemp.1 ((res1.ext_mem _ (Finset.disjoint_right.mp hdj (by simp [_a0]))).mp h'),
                   fun h' => hemp.2.1 ((res1.ext_mem _ (Finset.disjoint_right.mp hdj (by simp [_a0]))).mp h'),
                   fun h' => hemp.2.2 ((res1.ext_mem _ (Finset.disjoint_right.mp hdj (by simp [_a0]))).mp h')⟩
          . right
            have ⟨hnot_lo, hnot_hi⟩ := hnot_lohi (_b8 (L.head hne) d sgn ((k + 2 : ℕ) : ℤ))
            have hnotB := Finset.disjoint_right.mp hdj (Finset.mem_insert_self _ _)
            have hnotM := Finset.disjoint_right.mp hdj (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            have hnotT := Finset.disjoint_right.mp hdj (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            exact ⟨(res1.ext_edges _ (fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption)).mpr hpil.1,
                   (res1.ext_edges _ (fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption)).mpr hpil.2.1,
                   (res1.ext_edges _ (fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption)).mpr hpil.2.2.1,
                   (res1.ext_edges _ (fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption)).mpr hpil.2.2.2⟩
        have hlast_empty' : 1 <= steps - 2 -> _d3 c h (_b8 (res1.L'.head res1.hne') d sgn ((steps - 2 : ℕ) : ℤ)) res1.L' := by
          intro hge
          have hdj := hdisj_k (steps - 2) hge le_rfl
          have heq_col : _b8 (res1.L'.head res1.hne') d sgn ((steps - 2 : ℕ) : ℤ) =
              _b8 (L.head hne) d sgn (steps : ℤ) := by
            rw [res1.head_eq hne, _f2]; congr 1; omega
          rw [heq_col] at hdj ⊢
          have hemp := hlast_empty hpos
          exact ⟨fun h' => hemp.1 ((res1.ext_mem _ (Finset.disjoint_right.mp hdj (by simp [_a0]))).mp h'),
                 fun h' => hemp.2.1 ((res1.ext_mem _ (Finset.disjoint_right.mp hdj (by simp [_a0]))).mp h'),
                 fun h' => hemp.2.2 ((res1.ext_mem _ (Finset.disjoint_right.mp hdj (by simp [_a0]))).mp h')⟩
        obtain ⟨res2⟩ := ih (steps - 2) (by omega) res1.valid res1.hne' hstep_mid hcols' hlast_empty'
        have hsites_split : _d5 c d h (L.head hne) sgn steps =
            T12 ∪ _d5 c d h (res1.L'.head res1.hne') sgn (steps - 2) := by
          ext v
          simp only [T12, _d5, _m2, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]
          constructor
          . rintro ⟨col, ⟨k, ⟨hk1, hk2⟩, rfl⟩, hv_col⟩
            by_cases hk12 : k <= 2
            . rcases (show k = 1 \/ k = 2 by omega) with rfl | rfl
              . exact Or.inl (Or.inl (by simpa using hv_col))
              . exact Or.inl (Or.inr (by simpa using hv_col))
            . right
              refine ⟨_b8 (L.head hne) d sgn (k : ℤ), ⟨k - 2, ⟨by omega, by omega⟩, ?_⟩, hv_col⟩
              rw [res1.head_eq hne, _f2]; congr 1; omega
          . rintro ((hv1 | hv2) | ⟨col, ⟨k, ⟨hk1, hk2⟩, rfl⟩, hv_col⟩)
            . exact ⟨_b8 (L.head hne) d sgn 1, ⟨1, ⟨le_rfl, by omega⟩, by simp⟩, hv1⟩
            . exact ⟨_b8 (L.head hne) d sgn 2, ⟨2, ⟨by omega, hge2⟩, by simp⟩, hv2⟩
            . refine ⟨_b8 (L.head hne) d sgn ((k + 2 : ℕ) : ℤ), ⟨k + 2, ⟨by omega, by omega⟩, rfl⟩, ?_⟩
              rw [res1.head_eq hne, _f2] at hv_col
              have : ((2 : ℕ) : ℤ) + (k : ℤ) = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
              rwa [this] at hv_col
        have hdisj_12_rest : Disjoint T12 (_d5 c d h (res1.L'.head res1.hne') sgn (steps - 2)) := by
          rw [Finset.disjoint_right]
          intro v hv
          simp only [_d5, _m2, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc] at hv
          rcases hv with ⟨_, ⟨k, ⟨hk1, hk2⟩, rfl⟩, hv_col⟩
          exact Finset.disjoint_right.mp (hdisj_k k hk1 hk2) hv_col
        refine ⟨⟨res2.L', res2.valid, res2.hne', ?_, ?_,
          by have := res1.len_ge; have := res2.len_ge; omega,
          by have := res1.len_le; have := res2.len_le; omega, ?_, ?_, ?_, ?_, ?_⟩⟩
        . rw [res2.head_eq, res1.head_eq hne, _f2]; congr 1; omega
        . rw [res2.last_eq, res1.last_eq hne]
        . have h1 := res1.ordAdj_ge; have h2 := res2.ordAdj_ge
          have hlen1 := res1.len_ge; have hlen2 := res2.len_ge
          omega
        . intro v hv_not
          rw [hsites_split, Finset.mem_union, not_or] at hv_not
          exact (res2.ext_mem v hv_not.2).trans (res1.ext_mem v hv_not.1)
        . intro e he_not
          have h1 : ∀ v ∈ e, v ∉ T12 := fun v hv =>
            fun hm => he_not v hv (by rw [hsites_split]; exact Finset.mem_union_left _ hm)
          have h2 : ∀ v ∈ e, v ∉ _d5 c d h (res1.L'.head res1.hne') sgn (steps - 2) := fun v hv =>
            fun hm => he_not v hv (by rw [hsites_split]; exact Finset.mem_union_right _ hm)
          exact (res2.ext_edges e h2).trans (res1.ext_edges e h1)
        . intro k hk1 hk2
          by_cases hk12 : k <= 2
          . dsimp only
            have hin_T12 : _a0 c h (_b8 (L.head hne) d sgn (k : ℤ)) ⊆ T12 := by
              rcases (show k = 1 \/ k = 2 by omega) with rfl | rfl
              . exact Finset.subset_union_left
              . exact Finset.subset_union_right
            have hnotB := Finset.disjoint_left.mp hdisj_12_rest (hin_T12 (Finset.mem_insert_self _ _))
            have hnotM := Finset.disjoint_left.mp hdisj_12_rest (hin_T12 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
            have hnotT := Finset.disjoint_left.mp hdisj_12_rest (hin_T12 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
            rw [res2.ext_mem _ hnotB, res2.ext_mem _ hnotM, res2.ext_mem _ hnotT]
            exact res1.touched_sites_iff k hk1 hk12 hne
          . dsimp only
            have heq_col : _b8 (L.head hne) d sgn (k : ℤ) =
                _b8 (res1.L'.head res1.hne') d sgn ((k - 2 : ℕ) : ℤ) := by
              rw [res1.head_eq hne, _f2]; congr 1; omega
            rw [heq_col]
            refine (res2.sites_iff (k - 2) (by omega) (by omega)).trans ?_
            have hdj := hdisj_k (k - 2) (by omega) (by omega)
            have ⟨hnot_lo, hnot_hi⟩ := hnot_lohi (_b8 (res1.L'.head res1.hne') d sgn ((k - 2 : ℕ) : ℤ))
            have hnotB := Finset.disjoint_right.mp hdj (Finset.mem_insert_self _ _)
            have hnotM := Finset.disjoint_right.mp hdj (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            have hnotT := Finset.disjoint_right.mp hdj (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            unfold _c9
            rw [res1.ext_edges _ (fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption),
                res1.ext_edges _ (fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption),
                res1.ext_edges _ (fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption),
                res1.ext_edges _ (fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption)]
        . intro k hk1 hk2
          dsimp only
          intro hpil_k
          by_cases hk12 : k <= 2
          . have h1 := res1.pil_bulk_edges k hk1 hk12 hne hpil_k
            have hin_T12 : _a0 c h (_b8 (L.head hne) d sgn (k : ℤ)) ⊆ T12 := by
              rcases (show k = 1 \/ k = 2 by omega) with rfl | rfl
              . exact Finset.subset_union_left
              . exact Finset.subset_union_right
            have hnotB := Finset.disjoint_left.mp hdisj_12_rest (hin_T12 (Finset.mem_insert_self _ _))
            have hnotT := Finset.disjoint_left.mp hdisj_12_rest (hin_T12 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
            have hnot_lo : _e1 c h (_b8 (L.head hne) d sgn (k : ℤ)) ∉ _d5 c d h (res1.L'.head res1.hne') sgn (steps - 2) := by
              intro hm; simp only [_d5, Finset.mem_biUnion] at hm
              rcases hm with ⟨col', _, h'⟩
              simp only [_a0, _e1, _d0, _b6, _d1, Finset.mem_insert, Finset.mem_singleton] at h'
              rcases h' with h' | h' | h' <;> (have := congrFun h' c; simp at this)
            have hnot_hi : _g8 c h (_b8 (L.head hne) d sgn (k : ℤ)) ∉ _d5 c d h (res1.L'.head res1.hne') sgn (steps - 2) := by
              intro hm; simp only [_d5, Finset.mem_biUnion] at hm
              rcases hm with ⟨col', _, h'⟩
              simp only [_a0, _g8, _d0, _b6, _d1, Finset.mem_insert, Finset.mem_singleton] at h'
              rcases h' with h' | h' | h' <;> (have := congrFun h' c; simp at this)
            exact ⟨(res2.ext_edges _ (fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption)).mpr h1.1,
                   (res2.ext_edges _ (fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption)).mpr h1.2⟩
          . have heq_col : _b8 (L.head hne) d sgn (k : ℤ) =
                _b8 (res1.L'.head res1.hne') d sgn ((k - 2 : ℕ) : ℤ) := by
              rw [res1.head_eq hne, _f2]; congr 1; omega
            rw [heq_col] at hpil_k ⊢
            have hdj := hdisj_k (k - 2) (by omega) (by omega)
            have ⟨hnot_lo, hnot_hi⟩ := hnot_lohi (_b8 (res1.L'.head res1.hne') d sgn ((k - 2 : ℕ) : ℤ))
            have hnotB := Finset.disjoint_right.mp hdj (Finset.mem_insert_self _ _)
            have hnotM := Finset.disjoint_right.mp hdj (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            have hnotT := Finset.disjoint_right.mp hdj (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            have hpil_k' : _c9 c h (_b8 (res1.L'.head res1.hne') d sgn ((k - 2 : ℕ) : ℤ)) res1.L' :=
              ⟨(res1.ext_edges _ (fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption)).mpr hpil_k.1,
               (res1.ext_edges _ (fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption)).mpr hpil_k.2.1,
               (res1.ext_edges _ (fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption)).mpr hpil_k.2.2.1,
               (res1.ext_edges _ (fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption)).mpr hpil_k.2.2.2⟩
            exact res2.pil_bulk (k - 2) (by omega) (by omega) hpil_k'
lemma _k4 {c d : Fin 3} (hcd : c ≠ d) {h : ℤ} {sgn : ℤ} (hsgn : sgn = 1 \/ sgn = -1)
    {ev : Option (Sym2 Pt)} {L : List Pt} (hv : ValidPath L ev) (hne : L ≠ []) (steps : ℕ)
    (hcols : ∀ k : ℕ, 1 <= k -> k <= steps →
      _d3 c h (_b8 (L.head hne) d sgn (k : ℤ)) L ∨
      _c9 c h (_b8 (L.head hne) d sgn (k : ℤ)) L)
    (res : LemmaRResult c d h sgn ev L hne steps) :
    _h4 c d h (L.head hne) sgn steps (res.L'.toFinset, _a6 res.L') =
      (L.toFinset, _a6 L) := by
  let cols := _m2 (L.head hne) d sgn steps
  let allSites := _d5 c d h (L.head hne) sgn steps
  let pilCols := cols.filter fun col => _d0 c h col ∈ res.L'.toFinset ∧
    _b6 c h col ∈ res.L'.toFinset /\ _d1 c h col ∈ res.L'.toFinset
  have hpil_iff : ∀ col ∈ cols, col ∈ pilCols ↔ _c9 c h col L := by
    intro col hcol
    simp only [pilCols, Finset.mem_filter, List.mem_toFinset, hcol, true_and]
    rcases Finset.mem_image.mp hcol with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk
    exact res.sites_iff k hk.1 hk.2
  have hcol_disj : ∀ col1 ∈ cols, ∀ col2 ∈ cols, col1 ≠ col2 →
      Disjoint (_a0 c h col1) (_a0 c h col2) := by
    intro col1 h1 col2 h2 hne12
    rcases Finset.mem_image.mp h1 with ⟨k1, hk1, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨k2, hk2, rfl⟩
    have hkne : k1 ≠ k2 := fun h => hne12 (by rw [h])
    refine _g7 ⟨d, hcd.symm, ?_⟩
    simp only [_c2]
    rcases hsgn with rfl | rfl <;> omega
  ext1
  .
    ext v
    simp only [_h4, Finset.mem_sdiff, List.mem_toFinset, Finset.mem_biUnion,
      Finset.mem_sdiff, not_exists, not_and]
    by_cases hv_site : v ∈ allSites
    . simp only [allSites, _d5, Finset.mem_biUnion] at hv_site
      rcases hv_site with ⟨col, hcol, hv_col⟩
      rcases Finset.mem_image.mp hcol with ⟨k, hk, hcol_eq⟩
      rw [Finset.mem_Icc] at hk
      have hcol_status := hcols k hk.1 hk.2
      rw [hcol_eq] at hcol_status
      constructor
      . rintro ⟨hvL', hnot_nonpil⟩
        rcases hcol_status with hemp | hpil
        . exfalso
          have hnot_pil : col ∉ pilCols := fun hm => hemp.1 (_b5 ((hpil_iff col hcol).mp hm)).1
          dsimp only [pilCols, cols] at hnot_pil
          simp only [Finset.mem_filter, List.mem_toFinset] at hnot_pil
          exact hnot_nonpil col ⟨hcol, fun hm => hnot_pil (Finset.mem_filter.mp hm)⟩ hv_col
        . simp only [_a0, Finset.mem_insert, Finset.mem_singleton] at hv_col
          rcases hv_col with rfl | rfl | rfl
          . exact (_b5 hpil).1
          . exact (_b5 hpil).2.1
          . exact (_b5 hpil).2.2
      . intro hvL
        rcases hcol_status with hemp | hpil
        . exfalso
          simp only [_a0, Finset.mem_insert, Finset.mem_singleton] at hv_col
          rcases hv_col with rfl | rfl | rfl
          . exact hemp.1 hvL
          . exact hemp.2.1 hvL
          . exact hemp.2.2 hvL
        . have hcol_pil : col ∈ pilCols := (hpil_iff col hcol).mpr hpil
          have hvL' : v ∈ res.L' := by
            have hall := (Finset.mem_filter.mp hcol_pil).2
            simp only [List.mem_toFinset] at hall
            simp only [_a0, Finset.mem_insert, Finset.mem_singleton] at hv_col
            rcases hv_col with rfl | rfl | rfl <;> tauto
          refine ⟨hvL', fun col2 ⟨hcol2, hcol2_np⟩ hv_col2 => ?_⟩
          by_cases hceq : col = col2
          . subst hceq
            dsimp only [pilCols, cols] at hcol_pil
            simp only [Finset.mem_filter, List.mem_toFinset] at hcol_pil
            exact hcol2_np (Finset.mem_filter.mpr hcol_pil)
          . exact Finset.disjoint_left.mp (hcol_disj col hcol col2 hcol2 hceq) hv_col hv_col2
    . constructor
      . rintro ⟨hvL', _⟩; exact (res.ext_mem v hv_site).mp hvL'
      . intro hvL
        refine ⟨(res.ext_mem v hv_site).mpr hvL, fun col2 ⟨hcol2, _⟩ hv_col2 => ?_⟩
        exact hv_site (Finset.mem_biUnion.mpr ⟨col2, hcol2, hv_col2⟩)
  .
    ext e
    simp only [_h4, Finset.mem_union, Finset.mem_filter, _a6, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_singleton]
    by_cases he_ext : ∀ v ∈ e, v ∉ allSites
    .
      have hnot_vert : ¬ ∃ col ∈ pilCols, e = s(_d0 c h col, _b6 c h col) \/ e = s(_b6 c h col, _d1 c h col) := by
        rintro ⟨col, hcol, rfl | rfl⟩
        . exact he_ext (_d0 c h col) (by simp)
            (Finset.mem_biUnion.mpr ⟨col, (Finset.mem_filter.mp hcol).1, by simp [_a0]⟩)
        . exact he_ext (_b6 c h col) (by simp)
            (Finset.mem_biUnion.mpr ⟨col, (Finset.mem_filter.mp hcol).1, by simp [_a0]⟩)
      dsimp only [allSites, pilCols, cols] at he_ext hnot_vert ⊢
      rw [res.ext_edges e he_ext]
      constructor
      . rintro (⟨h1, _⟩ | ⟨col, hcol, hve⟩)
        . exact h1
        . exact absurd ⟨col, Finset.mem_filter.mpr hcol, hve⟩ hnot_vert
      . intro h1; exact Or.inl ⟨h1, Or.inl he_ext⟩
    .
      push Not at he_ext
      rcases he_ext with ⟨v0, hv0_e, hv0_s⟩
      simp only [allSites, _d5, Finset.mem_biUnion] at hv0_s
      rcases hv0_s with ⟨col, hcol, hv0_col⟩
      have hnot_ext : ¬ ∀ v ∈ e, v ∉ _d5 c d h (L.head hne) sgn steps := fun hall =>
        hall v0 hv0_e (Finset.mem_biUnion.mpr ⟨col, hcol, hv0_col⟩)
      simp only [hnot_ext, false_or]
      rcases Finset.mem_image.mp hcol with ⟨k, hk, hcol_eq⟩
      rw [Finset.mem_Icc] at hk
      constructor
      . rintro (⟨⟨_, hadj⟩, ⟨col', hcol', hbulk'⟩⟩ | ⟨col', hcol', hvert'⟩)
        . have hpil' := (hpil_iff col' hcol'.1).mp (Finset.mem_filter.mpr hcol')
          rcases hbulk' with rfl | rfl
          . exact ⟨hpil'.1, _l0 c h col'⟩
          . exact ⟨hpil'.2.2.2, _k9 c h col'⟩
        . have hpil' := (hpil_iff col' hcol'.1).mp (Finset.mem_filter.mpr hcol')
          rcases hvert' with rfl | rfl
          . exact ⟨hpil'.2.1, _h2 c h col'⟩
          . exact ⟨hpil'.2.2.1, _h1 c h col'⟩
      . rintro ⟨heL, hadj⟩
        have hcol_status := hcols k hk.1 hk.2
        rw [hcol_eq] at hcol_status
        rcases hcol_status with hemp | hpil
        . exfalso
          have hv0_inL : v0 ∈ L := by
            induction e using Sym2.ind with
            | _ u w =>
              rcases Sym2.mem_iff.mp hv0_e with rfl | rfl
              . exact (_b2 heL).1
              . exact (_b2 heL).2
          simp only [_a0, Finset.mem_insert, Finset.mem_singleton] at hv0_col
          rcases hv0_col with rfl | rfl | rfl
          . exact hemp.1 hv0_inL
          . exact hemp.2.1 hv0_inL
          . exact hemp.2.2 hv0_inL
        . have hcol_pil : col ∈ pilCols := (hpil_iff col hcol).mpr hpil
          have hbulk_L' := res.pil_bulk k hk.1 hk.2 (by rwa [hcol_eq])
          rw [hcol_eq] at hbulk_L'
          rcases _m1 hv.nodup hpil heL ⟨v0, hv0_e, hv0_col⟩ with rfl | rfl | rfl | rfl
          . left; exact ⟨⟨hbulk_L'.1, hadj⟩, ⟨col, Finset.mem_filter.mp hcol_pil, Or.inl rfl⟩⟩
          . right; exact ⟨col, Finset.mem_filter.mp hcol_pil, Or.inl rfl⟩
          . right; exact ⟨col, Finset.mem_filter.mp hcol_pil, Or.inr rfl⟩
          . left; exact ⟨⟨hbulk_L'.2, hadj⟩, ⟨col, Finset.mem_filter.mp hcol_pil, Or.inr rfl⟩⟩
end CollapsingWalks
namespace CollapsingWalks
open scoped Classical
lemma _v5 {L : List Pt} {c : Fin 3} {m : ℕ} (hm : m < L.length)
    (hadj : ∀ i (hi : i < m), Adjacent (L[i]'(by omega)) (L[i + 1]'(by omega)))
    {v : ℤ} (hlo : (L[0]'(by omega)) c <= v) (hhi : v <= (L[m]'hm) c) :
    ∃ (k : ℕ) (hk : k <= m), (L[k]'(by omega)) c = v := by
  induction m with
  | zero =>
    exact ⟨0, le_rfl, le_antisymm hlo hhi⟩
  | succ m ih =>
    by_cases hv : v <= (L[m]'(by omega)) c
    . obtain ⟨k, hk, hEq⟩ := ih (by omega) (fun i hi => hadj i (by omega)) hlo hv
      exact ⟨k, by omega, hEq⟩
    . have hstep := _e5 (hadj m (by omega)) c
      have hdiff := abs_le.mp hstep
      exact ⟨m + 1, le_rfl, by omega⟩
lemma _s8 {L : List Pt} {c : Fin 3} {m : ℕ} (hm : m < L.length)
    (hadj : ∀ i (hi : i < m), Adjacent (L[i]'(by omega)) (L[i + 1]'(by omega)))
    {v : ℤ} (hlo : (L[m]'hm) c <= v) (hhi : v <= (L[0]'(by omega)) c) :
    ∃ (k : ℕ) (hk : k <= m), (L[k]'(by omega)) c = v := by
  induction m with
  | zero =>
    exact ⟨0, le_rfl, le_antisymm hlo hhi⟩
  | succ m ih =>
    by_cases hv : (L[m]'(by omega)) c <= v
    . obtain ⟨k, hk, hEq⟩ := ih (by omega) (fun i hi => hadj i (by omega)) hv hhi
      exact ⟨k, by omega, hEq⟩
    . have hstep := _e5 (hadj m (by omega)) c
      have hdiff := abs_le.mp hstep
      exact ⟨m + 1, le_rfl, by omega⟩
structure LemmaTResult (L : List Pt) (s : ℕ) where
  j : ℕ
  hj1 : 1 <= j
  hj_le : j <= s ^ 3
  c : Fin 3
  h : ℤ
  sdir : Bool
  hsep : _d6 c h L.toFinset * s <= L.length
  hcoord : ∀ (hj_lt : j < L.length), (L[j]'hj_lt) c = if sdir then h else h + 1
  hempty_col : ∀ (hj_lt : j < L.length),
    let a' := L[j]'hj_lt
    let q := _a1 a' c h
    s(q, _a1 q c (h + 1)) ∉ _a6 (L.drop j)
lemma _s1 {L : List Pt} {s : ℕ} (hs : 1 <= s) (hnd : L.Nodup)
    (hlen : s ^ 3 + 2 <= L.length)
    (hadj : ∀ i (hi : i < s ^ 3), Adjacent (L[i]'(by omega)) (L[i + 1]'(by omega))) :
    Nonempty (LemmaTResult L s) := by
  let J := s ^ 3
  let pref := L.take (J + 1)
  have hpref_len : pref.length = J + 1 := by simp [pref, J]; omega
  have hpref_nd : pref.Nodup := hnd.take
  let S : Fin 3 -> Finset ℤ := fun k => pref.toFinset.image (fun p => p k)
  have hprod : J + 1 <= (S 0).card * (S 1).card * (S 2).card := by
    have hcard_pref : pref.toFinset.card = J + 1 := by
      rw [List.toFinset_card_of_nodup hpref_nd, hpref_len]
    rw [← hcard_pref]
    have hcard_prod : ((S 0 ×ˢ S 1) ×ˢ S 2).card = (S 0).card * (S 1).card * (S 2).card := by
      simp [Finset.card_product]
    rw [← hcard_prod]
    refine Finset.card_le_card_of_injOn (fun p => ((p 0, p 1), p 2)) ?_ ?_
    . intro p hp
      simp only [Finset.mem_coe, Finset.mem_product, S, Finset.mem_image] at hp ⊢
      exact ⟨⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩, ⟨p, hp, rfl⟩⟩
    . intro p1 _ p2 _ heq
      simp only [Prod.mk.injEq] at heq
      ext k; fin_cases k
      . exact heq.1.1
      . exact heq.1.2
      . exact heq.2
  have hex_c : ∃ c : Fin 3, s + 1 <= (S c).card := by
    by_contra hall
    push Not at hall
    have h0 : (S 0).card <= s := by have := hall 0; omega
    have h1 : (S 1).card <= s := by have := hall 1; omega
    have h2 : (S 2).card <= s := by have := hall 2; omega
    have hmul : (S 0).card * (S 1).card * (S 2).card <= s * s * s :=
      Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2
    have : s * s * s = J := by dsimp only [J]; ring
    omega
  obtain ⟨c, hc_card⟩ := hex_c
  let v0 : ℤ := (L[0]'(by omega)) c
  have hv0_mem : v0 ∈ S c := by
    refine Finset.mem_image.mpr ⟨L[0]'(by omega), List.mem_toFinset.mpr ?_, rfl⟩
    rw [List.mem_iff_getElem]
    exact ⟨0, by omega, by simp [pref]⟩
  let S' := (S c).erase v0
  have hS'_card : s <= S'.card := by
    rw [Finset.card_erase_of_mem hv0_mem]; omega
  let planeOf : ℤ -> ℤ := fun v => if v0 < v then v - 1 else v
  have hplane_inj : Set.InjOn planeOf (S' : Set ℤ) := by
    intro x hx y hy heq
    have hxne : x ≠ v0 := (Finset.mem_erase.mp hx).1
    have hyne : y ≠ v0 := (Finset.mem_erase.mp hy).1
    dsimp only [planeOf] at heq
    split_ifs at heq <;> omega
  let H := S'.image planeOf
  have hH_card : s <= H.card := by
    rw [Finset.card_image_of_injOn hplane_inj]; exact hS'_card
  have hH_ne : H.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨h, hh_mem, hsep_H⟩ := _m4 c H hH_ne L.toFinset
  have hsep_s : _d6 c h L.toFinset * s <= L.length := by
    rw [List.toFinset_card_of_nodup hnd] at hsep_H
    exact (Nat.mul_le_mul_left _ hH_card).trans hsep_H
  rcases Finset.mem_image.mp hh_mem with ⟨v, hv_S', hplane_eq⟩
  have hv_ne : v ≠ v0 := (Finset.mem_erase.mp hv_S').1
  have hv_in_S : v ∈ S c := Finset.mem_of_mem_erase hv_S'
  have hex_j : ∃ k, ∃ (hk : k <= J), (L[k]'(by omega)) c = v := by
    rcases Finset.mem_image.mp hv_in_S with ⟨p, hp, rfl⟩
    rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hp) with ⟨k, hk, hget⟩
    refine ⟨k, by omega, ?_⟩
    rw [List.getElem_take] at hget
    rw [hget]
  let j := Nat.find hex_j
  have hj_spec := Nat.find_spec hex_j
  have hj_le : j <= J := hj_spec.1
  have hj_val : (L[j]'(by omega)) c = v := hj_spec.2
  have hj1 : 1 <= j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    have hv_eq : (L[0]'(by omega)) c = v := by convert hj_val using 2; exact hj0.symm
    exact hv_ne hv_eq.symm
  have hj_min : ∀ k (hk : k < j), (L[k]'(by omega)) c ≠ v := by
    intro k hk hEq
    exact Nat.find_min hex_j hk ⟨by omega, hEq⟩
  have hstep_adj : Adjacent (L[j - 1]'(by omega)) (L[j]'(by omega)) := by
    have h1 := hadj (j - 1) (by omega)
    have heq : j - 1 + 1 = j := by omega
    simpa [heq] using h1
  by_cases hlt : v0 < v
  . have hh_eq : h = v - 1 := by simp only [planeOf, hlt, ↓reduceIte] at hplane_eq; exact hplane_eq.symm
    have hprev_lt : (L[j - 1]'(by omega)) c < v := by
      by_contra hge
      have hgt : v < (L[j - 1]'(by omega)) c := lt_of_le_of_ne (not_lt.mp hge) (hj_min (j - 1) (by omega)).symm
      obtain ⟨k, hk, hkv⟩ := _v5 (L := L) (c := c) (m := j - 1) (by omega)
        (fun i hi => hadj i (by omega)) (le_of_lt hlt) (le_of_lt hgt)
      exact hj_min k (by omega) hkv
    have hprev_c : (L[j - 1]'(by omega)) c = h := by
      have h1 := abs_le.mp (_e5 hstep_adj c)
      omega
    have hprev_eq : L[j - 1]'(by omega) = _a1 (L[j]'(by omega)) c h := by
      rcases _c5 (_a4 hstep_adj) (by omega : (L[j]'(by omega)) c ≠ (L[j - 1]'(by omega)) c) with
        ⟨_, hbad⟩ | ⟨heq, _⟩
      . omega
      . rw [hj_val] at heq; simpa [hh_eq] using heq
    refine ⟨⟨j, hj1, hj_le, c, h, false, hsep_s, fun _ => by simp [hj_val, hh_eq], fun _ => ?_⟩⟩
    dsimp only
    intro hmem
    have hq_mem : _a1 (L[j]'(by omega)) c h ∈ L.drop j :=
      (_b2 (Finset.mem_filter.mp hmem).1).1
    rw [← hprev_eq] at hq_mem
    rcases List.mem_iff_getElem.mp hq_mem with ⟨t, ht, hget⟩
    rw [List.getElem_drop] at hget
    have hinj := (List.Nodup.getElem_inj_iff hnd).mp hget
    omega
  . have hgt : v < v0 := lt_of_le_of_ne (not_lt.mp hlt) hv_ne
    have hh_eq : h = v := by simp only [planeOf, hlt, ↓reduceIte] at hplane_eq; exact hplane_eq.symm
    have hprev_gt : v < (L[j - 1]'(by omega)) c := by
      by_contra hle
      have hltp : (L[j - 1]'(by omega)) c < v := lt_of_le_of_ne (not_lt.mp hle) (hj_min (j - 1) (by omega))
      obtain ⟨k, hk, hkv⟩ := _s8 (L := L) (c := c) (m := j - 1) (by omega)
        (fun i hi => hadj i (by omega)) (le_of_lt hltp) (le_of_lt hgt)
      exact hj_min k (by omega) hkv
    have hprev_c : (L[j - 1]'(by omega)) c = h + 1 := by
      have h1 := abs_le.mp (_e5 hstep_adj c)
      omega
    have hprev_eq : L[j - 1]'(by omega) = _a1 (L[j]'(by omega)) c (h + 1) := by
      rcases _c5 (_a4 hstep_adj) (by omega : (L[j]'(by omega)) c ≠ (L[j - 1]'(by omega)) c) with
        ⟨heq, _⟩ | ⟨_, hbad⟩
      . rw [hj_val] at heq; simpa [hh_eq] using heq
      . omega
    refine ⟨⟨j, hj1, hj_le, c, h, true, hsep_s, fun _ => by simp [hj_val, hh_eq], fun _ => ?_⟩⟩
    dsimp only
    intro hmem
    have hq_mem : _a1 (_a1 (L[j]'(by omega)) c h) c (h + 1) ∈ L.drop j :=
      (_b2 (Finset.mem_filter.mp hmem).1).2
    rw [_e7, <- hprev_eq] at hq_mem
    rcases List.mem_iff_getElem.mp hq_mem with ⟨t, ht, hget⟩
    rw [List.getElem_drop] at hget
    have hinj := (List.Nodup.getElem_inj_iff hnd).mp hget
    omega
def _j7 (c : Fin 3) (h : ℤ) (L : List Pt) : Prop :=
  ∀ col : Pt, _d3 c h col L \/ _c9 c h col L
lemma _p2 (c : Fin 3) (h : ℤ) (L : List Pt) :
    _j7 c h (_a5 c h L) := by
  intro col
  let q := _e1 c h col
  by_cases hcross : s(q, _a1 q c (h + 1)) ∈ _a6 L
  . right
    have hqc : q c = h := setCoord_same col c h
    have he_mem : ∀ r ∈ ({0, 1, 2, 3} : Finset ℤ),
        s(_a1 q c (h + r), _a1 q c (h + r + 1)) ∈ _a2 (_a5 c h L) := by
      intro r hr
      have hin : s(_a1 q c (h + r), _a1 q c (h + r + 1)) ∈ _a6 (_a5 c h L) := by
        rw [_h8]
        right
        refine ⟨q, hqc, hcross, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> simp [add_assoc]
      exact (Finset.mem_filter.mp hin).1
    refine ⟨?_, ?_, ?_, ?_⟩
    . simpa [q, _e1, _d0, _e7] using he_mem 0 (by simp)
    . simpa [q, _e1, _d0, _b6, _e7, add_assoc] using he_mem 1 (by simp)
    . simpa [q, _e1, _b6, _d1, _e7, add_assoc] using he_mem 2 (by simp)
    . simpa [q, _e1, _d1, _g8, _e7, add_assoc] using he_mem 3 (by simp)
  . left
    have hnot : ∀ r : ℤ, (r = h + 1 \/ r = h + 2 \/ r = h + 3) →
        _a1 col c r ∉ _a5 c h L := by
      intro r hr hmem
      rw [_c4] at hmem
      rcases hmem with ⟨x, _, heq⟩ | ⟨q', hq'c, hq'e, hq'p⟩
      . have hng := _d4 c h x
        have := congrFun heq c; simp at this
        rcases hr with rfl | rfl | rfl <;> omega
      . have hqq' : q' = q := by
          ext k
          by_cases hk : k = c
          . subst k; simp [q, _e1, hq'c]
          . rcases hq'p with h' | h' | h' <;>
              (have := congrFun h' k; simp [_a3 _ hk] at this; simp [q, _e1, _a3 _ hk, this])
        exact hcross (hqq' ▸ hq'e)
    exact ⟨hnot (h + 1) (Or.inl rfl), hnot (h + 2) (Or.inr (Or.inl rfl)), hnot (h + 3) (Or.inr (Or.inr rfl))⟩
lemma _h9 {c : Fin 3} {h : ℤ} {col : Pt} {L : List Pt}
    (hnc : s(_e1 c h col, _a1 (_e1 c h col) c (h + 1)) ∉ _a6 L) :
    _d3 c h col (_a5 c h L) := by
  have hnot : ∀ r : ℤ, (r = h + 1 \/ r = h + 2 \/ r = h + 3) →
      _a1 col c r ∉ _a5 c h L := by
    intro r hr hmem
    rw [_c4] at hmem
    rcases hmem with ⟨x, _, heq⟩ | ⟨q', hq'c, hq'e, hq'p⟩
    . have hng := _d4 c h x
      have := congrFun heq c; simp at this
      rcases hr with rfl | rfl | rfl <;> omega
    . have hqq' : q' = _e1 c h col := by
        ext k
        by_cases hk : k = c
        . subst k; simp [_e1, hq'c]
        . rcases hq'p with h' | h' | h' <;>
            (have := congrFun h' k; simp [_a3 _ hk] at this; simp [_e1, _a3 _ hk, this])
      exact hnc (hqq' ▸ hq'e)
  exact ⟨hnot (h + 1) (Or.inl rfl), hnot (h + 2) (Or.inr (Or.inl rfl)), hnot (h + 3) (Or.inr (Or.inr rfl))⟩
def _f7 (c_ins : Fin 3) (h_ins : ℤ) (p : Fin 3 × ℤ) : Fin 3 × ℤ :=
  (p.1, if p.1 = c_ins /\ h_ins < p.2 then p.2 + 3 else p.2)
lemma _d8 {c1 c2 : Fin 3} {h1 h2 : ℤ}
    (hsep : c1 ≠ c2 \/ h2 < h1 \/ h1 + 4 <= h2) {L : List Pt} (hnd : L.Nodup) (hclean : _j7 c1 h1 L) :
    let h1' := (_f7 c2 h2 (c1, h1)).2
    _j7 c1 h1' (_a5 c2 h2 L) ∧
    (∀ col, _d3 c1 h1 col L -> _d3 c1 h1' (_c3 c2 h2 col) (_a5 c2 h2 L)) ∧
    (c1 ≠ c2 -> ∀ v ∈ _a5 c2 h2 L,
      ¬ (h1' + 1 <= v c1 /\ v c1 <= h1' + 3 /\ h2 + 1 <= v c2 /\ v c2 <= h2 + 3)) := by
  intro h1'
  have hno_cross_in_gap1 : c1 ≠ c2 -> ∀ q : Pt, q c2 = h2 →
      s(q, _a1 q c2 (h2 + 1)) ∈ _a6 L -> ¬ (h1 + 1 <= q c1 /\ q c1 <= h1 + 3) := by
    intro hne_c q hqc2 hqe hq_in1
    have hq_site : q ∈ _a0 c1 h1 q := by
      simp only [_a0, _d0, _b6, _d1, Finset.mem_insert, Finset.mem_singleton]
      rcases (show q c1 = h1 + 1 \/ q c1 = h1 + 2 \/ q c1 = h1 + 3 by omega) with hc | hc | hc
      . left; rw [← hc, _c7]
      . right; left; rw [← hc, _c7]
      . right; right; rw [← hc, _c7]
    rcases hclean q with hemp | hpil
    . have hq_mem : q ∈ L := (_b2 (Finset.mem_filter.mp hqe).1).1
      rcases (show q c1 = h1 + 1 \/ q c1 = h1 + 2 \/ q c1 = h1 + 3 by omega) with hc | hc | hc
      . exact hemp.1 (by unfold _d0; rwa [← hc, _c7])
      . exact hemp.2.1 (by unfold _b6; rwa [← hc, _c7])
      . exact hemp.2.2 (by unfold _d1; rwa [← hc, _c7])
    . have hv_edge := _m1 hnd hpil (Finset.mem_filter.mp hqe).1 ⟨q, by simp, hq_site⟩
      rcases hv_edge with heq | heq | heq | heq <;>
        (rcases Sym2.eq_iff.mp heq with ⟨_, h2'⟩ | ⟨_, h2'⟩ <;>
          (have := congrFun h2' c2; simp [_e1, _d0, _b6, _d1, _g8, _a3 _ hne_c.symm, hqc2] at this))
  have htube : c1 ≠ c2 -> ∀ v ∈ _a5 c2 h2 L,
      ¬ (h1' + 1 <= v c1 /\ v c1 <= h1' + 3 /\ h2 + 1 <= v c2 /\ v c2 <= h2 + 3) := by
    intro hne_c v hv hboth
    have hh1'_eq : h1' = h1 := by simp [h1', _f7, hne_c]
    rw [hh1'_eq] at hboth
    rw [_c4] at hv
    rcases hv with ⟨x, _, rfl⟩ | ⟨q, hqc2, hqe, hqp⟩
    . have := _d4 c2 h2 x; omega
    . have hqc1 : q c1 = v c1 := by
        rcases hqp with rfl | rfl | rfl <;> exact (_a3 q hne_c _).symm
      exact hno_cross_in_gap1 hne_c q hqc2 hqe ⟨by omega, by omega⟩
  have hshift_setCoord : ∀ (col : Pt) (r : ℤ), 0 <= r -> r <= 4 →
      _c3 c2 h2 (_a1 col c1 (h1 + r)) = _a1 (_c3 c2 h2 col) c1 (h1' + r) := by
    intro col r hr0 hr4
    ext k
    by_cases hceq : c1 = c2
    . subst c2
      by_cases hk : k = c1
      . subst k
        rw [_a7, setCoord_same, setCoord_same]
        dsimp only [h1', _f7]
        rcases hsep with hne | hlt | hge
        . exact absurd rfl hne
        . simp only [hlt, and_self, ↓reduceIte, show ¬ (h1 + r <= h2) by omega]; omega
        . simp only [show ¬ (h2 < h1) by omega, and_false, ↓reduceIte, show h1 + r <= h2 by omega]
      . rw [_b0 c1 h2 _ hk, _a3 _ hk, _a3 _ hk, _b0 c1 h2 _ hk]
    . by_cases hk : k = c1
      . subst k
        have hh1'_eq : h1' = h1 := by simp [h1', _f7, hceq]
        rw [_b0 c2 h2 _ hceq, setCoord_same, setCoord_same, hh1'_eq]
      . by_cases hk2 : k = c2
        . subst k
          rw [_a7, _a3 _ hk, _a3 _ hk, _a7]
        . rw [_b0 c2 h2 _ hk2, _a3 _ hk, _a3 _ hk, _b0 c2 h2 _ hk2]
  have hgap2_not_in_gap1 : ∀ (q : Pt), q c2 = h2 -> s(q, _a1 q c2 (h2 + 1)) ∈ _a6 L →
      ∀ (r2 : ℤ), (r2 = h2 + 1 \/ r2 = h2 + 2 \/ r2 = h2 + 3) →
      ¬ (h1' + 1 <= (_a1 q c2 r2) c1 /\ (_a1 q c2 r2) c1 <= h1' + 3) := by
    intro q hqc2 hqe r2 hr2 hbad
    by_cases hceq : c1 = c2
    . subst c2
      simp only [setCoord_same] at hbad
      dsimp only [h1', _f7] at hbad
      rcases hsep with hne | hlt | hge
      . exact absurd rfl hne
      . simp only [hlt, and_self, ↓reduceIte] at hbad; rcases hr2 with rfl | rfl | rfl <;> omega
      . simp only [show ¬ (h2 < h1) by omega, and_false, ↓reduceIte] at hbad; rcases hr2 with rfl | rfl | rfl <;> omega
    . rw [_a3 _ hceq] at hbad
      have hh1'_eq : h1' = h1 := by simp [h1', _f7, hceq]
      rw [hh1'_eq] at hbad
      exact hno_cross_in_gap1 hceq q hqc2 hqe hbad
  have hemp_pres : ∀ col, _d3 c1 h1 col L →
      _d3 c1 h1' (_c3 c2 h2 col) (_a5 c2 h2 L) := by
    intro col hemp
    have hnot_r : ∀ r : ℤ, (r = 1 \/ r = 2 \/ r = 3) →
        _a1 (_c3 c2 h2 col) c1 (h1' + r) ∉ _a5 c2 h2 L := by
      intro r hr hmem
      rw [_c4] at hmem
      rcases hmem with ⟨x, hx, heq⟩ | ⟨q, hqc2, hqe, hqp⟩
      . have hcomm := hshift_setCoord col r (by omega) (by omega)
        rw [← hcomm] at heq
        have hxeq := _g0 c2 h2 heq
        rcases hr with rfl | rfl | rfl
        . exact hemp.1 (by unfold _d0; rw [hxeq]; exact hx)
        . exact hemp.2.1 (by unfold _b6; rw [hxeq]; exact hx)
        . exact hemp.2.2 (by unfold _d1; rw [hxeq]; exact hx)
      . rcases hqp with h' | h' | h'
        . apply hgap2_not_in_gap1 q hqc2 hqe (h2 + 1) (Or.inl rfl); rw [← h', setCoord_same]; rcases hr with rfl | rfl | rfl <;> omega
        . apply hgap2_not_in_gap1 q hqc2 hqe (h2 + 2) (Or.inr (Or.inl rfl)); rw [← h', setCoord_same]; rcases hr with rfl | rfl | rfl <;> omega
        . apply hgap2_not_in_gap1 q hqc2 hqe (h2 + 3) (Or.inr (Or.inr rfl)); rw [← h', setCoord_same]; rcases hr with rfl | rfl | rfl <;> omega
    exact ⟨hnot_r 1 (Or.inl rfl), hnot_r 2 (Or.inr (Or.inl rfl)), hnot_r 3 (Or.inr (Or.inr rfl))⟩
  have hclean' : _j7 c1 h1' (_a5 c2 h2 L) := by
    intro col
    by_cases hcol_in2 : c1 ≠ c2 /\ h2 + 1 <= col c2 /\ col c2 <= h2 + 3
    . left
      have hnot : ∀ r : ℤ, (r = 1 \/ r = 2 \/ r = 3) -> _a1 col c1 (h1' + r) ∉ _a5 c2 h2 L := by
        intro r hr hmem
        apply htube hcol_in2.1 _ hmem
        rw [setCoord_same, _a3 _ hcol_in2.1.symm]
        rcases hr with rfl | rfl | rfl <;> omega
      exact ⟨hnot 1 (Or.inl rfl), hnot 2 (Or.inr (Or.inl rfl)), hnot 3 (Or.inr (Or.inr rfl))⟩
    .
      let col0 := _l1 c2 h2 col
      have hcol_eq : ∀ r : ℤ, _a1 (_c3 c2 h2 col0) c1 (h1' + r) = _a1 col c1 (h1' + r) := by
        intro r
        ext k
        by_cases hk : k = c1
        . subst k; simp
        . rw [_a3 _ hk, _a3 _ hk]
          by_cases hk2 : k = c2
          . subst k
            have hng2 : ¬ (h2 + 1 <= col c2 /\ col c2 <= h2 + 3) := fun h' => hcol_in2 ⟨Ne.symm hk, h'⟩
            unfold col0 _c3 _l1
            by_cases hle : col c2 <= h2
            . simp [hle]
            . simp only [hle, ↓reduceIte, setCoord_same, show ¬ (col c2 - 3 <= h2) by omega]
              omega
          . simp [col0, _b0 c2 h2 _ hk2, _l1, _a3 _ hk2]
            split_ifs <;> simp [_a3 _ hk2]
      rcases hclean col0 with hemp0 | hpil0
      . left
        have h1 := hemp_pres col0 hemp0
        unfold _d3 _d0 _b6 _d1 at h1 ⊢
        rw [hcol_eq 1, hcol_eq 2, hcol_eq 3] at h1
        exact h1
      . right
        have hedge_surv : ∀ r : ℤ, 0 <= r -> r <= 3 →
            s(_a1 col0 c1 (h1 + r), _a1 col0 c1 (h1 + r + 1)) ∈ _a2 L →
            s(_a1 col c1 (h1' + r), _a1 col c1 (h1' + r + 1)) ∈ _a2 (_a5 c2 h2 L) := by
          intro r hr0 hr3 heL
          have hadj : Adjacent (_a1 col0 c1 (h1 + r)) (_a1 col0 c1 (h1 + r + 1)) := by
            simpa [add_assoc] using _b4 col0 c1 (h1 + r)
          have hreL : s(_a1 col0 c1 (h1 + r), _a1 col0 c1 (h1 + r + 1)) ∈ _a6 L :=
            Finset.mem_filter.mpr ⟨heL, hadj⟩
          have hns : ¬ ((_a1 col0 c1 (h1 + r) c2 = h2 /\ _a1 col0 c1 (h1 + r + 1) c2 = h2 + 1) ∨
                        (_a1 col0 c1 (h1 + r) c2 = h2 + 1 /\ _a1 col0 c1 (h1 + r + 1) c2 = h2)) := by
            by_cases hceq : c1 = c2
            . subst c2
              simp only [setCoord_same]
              rcases hsep with hne | hlt | hge
              . exact absurd rfl hne
              . omega
              . omega
            . rw [_a3 _ (Ne.symm hceq), _a3 _ (Ne.symm hceq)]; omega
          have hre' : s(_c3 c2 h2 (_a1 col0 c1 (h1 + r)), _c3 c2 h2 (_a1 col0 c1 (h1 + r + 1))) ∈
              _a6 (_a5 c2 h2 L) := by
            rw [_h8]
            exact Or.inl ⟨_, _, hreL, hns, rfl⟩
          have h1s := hshift_setCoord col0 r hr0 (by omega)
          have h2s : _c3 c2 h2 (_a1 col0 c1 (h1 + r + 1)) = _a1 (_c3 c2 h2 col0) c1 (h1' + r + 1) := by
            have := hshift_setCoord col0 (r + 1) (by omega) (by omega)
            simpa [add_assoc] using this
          rw [h1s, h2s, hcol_eq r, show h1' + r + 1 = h1' + (r + 1) by omega, hcol_eq (r + 1),
              show h1' + (r + 1) = h1' + r + 1 by omega] at hre'
          exact (Finset.mem_filter.mp hre').1
        refine ⟨?_, ?_, ?_, ?_⟩
        . simpa [_e1, _d0] using hedge_surv 0 (by omega) (by omega) (by simpa [_e1, _d0] using hpil0.1)
        . simpa [_d0, _b6, add_assoc] using hedge_surv 1 (by omega) (by omega) (by simpa [_d0, _b6, add_assoc] using hpil0.2.1)
        . simpa [_b6, _d1, add_assoc] using hedge_surv 2 (by omega) (by omega) (by simpa [_b6, _d1, add_assoc] using hpil0.2.2.1)
        . simpa [_d1, _g8, add_assoc] using hedge_surv 3 (by omega) (by omega) (by simpa [_d1, _g8, add_assoc] using hpil0.2.2.2)
  exact ⟨hclean', hemp_pres, htube⟩
def multiShift (raw : List (Fin 3 × ℤ)) (p : Pt) : Pt :=
  fun c => p c + 3 * ((raw.filter fun pl => pl.1 == c && pl.2 < p c).length : ℤ)
def _w0 (raw : List (Fin 3 × ℤ)) (pl : Fin 3 × ℤ) : ℤ :=
  pl.2 + 3 * ((raw.filter fun q => q.1 == pl.1 && q.2 < pl.2).length : ℤ)
lemma _t1 {h : ℤ} {x y d : ℤ} (hd : 0 <= d) (hxy : x + d <= y) :
    (if x <= h then x else x + 3) + d <= (if y <= h then y else y + 3) := by
  split_ifs <;> omega
lemma _i6 (c : Fin 3) (h : ℤ) {L : List Pt} {u v : Pt}
    (hna : ¬ Adjacent u v) (hmem : s(u, v) ∈ _a2 L) :
    s(_c3 c h u, _c3 c h v) ∈ _a2 (_a5 c h L) := by
  induction L with
  | nil => simp [_a2] at hmem
  | cons x t ih =>
    cases t with
    | nil => simp [_a2] at hmem
    | cons y rest =>
      rw [_c1, Finset.mem_insert] at hmem
      have hne_t : _a5 c h (y :: rest) ≠ [] := _f3 (List.cons_ne_nil _ _)
      have hhd_t : (_a5 c h (y :: rest)).head hne_t = _c3 c h y := by
        rw [_j1 (List.cons_ne_nil _ _)]; rfl
      have hsub_tail : ∀ a (M : List Pt) (hM : M ≠ []), _a2 M ⊆ _a2 (a :: M) := by
        intro a M hM; cases M with
        | nil => exact absurd rfl hM
        | cons b r => rw [_c1]; exact Finset.subset_insert _ _
      simp only [_a5]
      rcases hmem with hxy | htail
      . have hna_xy : ¬ Adjacent x y := by
          rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          . exact hna
          . exact fun ha => hna (_a4 ha)
        rw [if_neg (fun h' => hna_xy h'.1), if_neg (fun h' => hna_xy h'.1)]
        cases heq_t : _a5 c h (y :: rest) with
        | nil => exact absurd heq_t hne_t
        | cons b r =>
          rw [_c1, Finset.mem_insert]
          left
          have hb : b = _c3 c h y := by
            have := hhd_t; simp only [heq_t, List.head_cons] at this; exact this
          rw [hb]
          rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          . rfl
          . exact Sym2.eq_swap
      . have ih' := ih htail
        split_ifs
        . exact hsub_tail _ _ (List.cons_ne_nil _ _) (hsub_tail _ _ (List.cons_ne_nil _ _)
            (hsub_tail _ _ (List.cons_ne_nil _ _) (hsub_tail _ _ hne_t ih')))
        . exact hsub_tail _ _ (List.cons_ne_nil _ _) (hsub_tail _ _ (List.cons_ne_nil _ _)
            (hsub_tail _ _ (List.cons_ne_nil _ _) (hsub_tail _ _ hne_t ih')))
        . exact hsub_tail _ _ hne_t ih'
lemma _q5 {h : ℤ} {x y : ℤ} (hlt : x < y) :
    (if x <= h then x else x + 3) < (if y <= h then y else y + 3) := by
  split_ifs <;> omega
lemma _q6 {h : ℤ} {x y : ℤ} (hle : x <= y) :
    (if x <= h then x else x + 3) <= (if y <= h then y else y + 3) := by
  split_ifs <;> omega
structure MultiGapResult (L0 : List Pt) (ev0 : Option (Sym2 Pt)) (raw : List (Fin 3 × ℤ)) (B : ℕ) where
  L : List Pt
  ev : Option (Sym2 Pt)
  valid : ValidPath L ev
  inserted : List (Fin 3 × ℤ)
  posOf : Fin raw.length -> ℤ
  mapPt : Pt -> Pt
  totalCross : ℕ
  totalSep : ℕ
  len_eq : L.length = L0.length + 3 * totalCross
  cross_le : totalCross <= totalSep
  ordAdj_bound : _d7 L0.toFinset + 6 * totalCross <= _d7 L.toFinset + 2 * totalSep
  sep_bound : totalSep <= (4 ^ raw.length - 1) * B
  inserted_len : inserted.length = raw.length
  head_eq : ∀ (h0 : L0 ≠ []) (hL : L ≠ []), L.head hL = mapPt (L0.head h0)
  last_eq : ∀ (h0 : L0 ≠ []) (hL : L ≠ []), L.getLast hL = mapPt (L0.getLast h0)
  ev_eq : ev = ev0.map (Sym2.map mapPt)
  clean : ∀ i : Fin raw.length, _j7 (raw[i]).1 (posOf i) L
  tubes : ∀ i j : Fin raw.length, (raw[i]).1 ≠ (raw[j]).1 →
    ∀ v ∈ L, ¬ (posOf i + 1 <= v (raw[i]).1 /\ v (raw[i]).1 <= posOf i + 3 ∧
                posOf j + 1 <= v (raw[j]).1 /\ v (raw[j]).1 <= posOf j + 3)
  empty_col_pres : ∀ (i : Fin raw.length) (col0 : Pt),
    s(_e1 (raw[i]).1 (raw[i]).2 col0, _a1 (_e1 (raw[i]).1 (raw[i]).2 col0) (raw[i]).1 ((raw[i]).2 + 1)) ∉ _a6 L0 →
    _d3 (raw[i]).1 (posOf i) (mapPt col0) L
  mapPt_shift_pos : ∀ (i : Fin raw.length) (x : Pt),
    (x (raw[i]).1 = (raw[i]).2 -> mapPt x (raw[i]).1 = posOf i) ∧
    (x (raw[i]).1 = (raw[i]).2 + 1 -> mapPt x (raw[i]).1 = posOf i + 4) ∧
    (x (raw[i]).1 <= (raw[i]).2 -> mapPt x (raw[i]).1 <= posOf i) ∧
    ((raw[i]).2 < x (raw[i]).1 -> posOf i + 4 <= mapPt x (raw[i]).1)
  pos_order : ∀ (i j : Fin raw.length), (raw[i]).1 = (raw[j]).1 -> (raw[i]).2 < (raw[j]).2 →
    posOf i + 4 <= posOf j
  mapPt_order : ∀ (x y : Pt) (c : Fin 3),
    (x c < y c -> mapPt x c < mapPt y c) ∧
    (x c = y c -> mapPt x c = mapPt y c) ∧
    (x c <= y c -> mapPt x c <= mapPt y c) ∧
    (∀ d : ℤ, 0 <= d -> x c + d <= y c -> mapPt x c + d <= mapPt y c)
  mapPt_succ_of_not_mem : ∀ (q : Fin 3 × ℤ) (x y : Pt), q ∉ raw →
    x q.1 = q.2 -> y q.1 = q.2 + 1 -> mapPt y q.1 = mapPt x q.1 + 1
  sep_pres : ∀ q : Fin 3 × ℤ, q ∉ raw →
    _d6 q.1 (mapPt (fun k => if k = q.1 then q.2 else 0) q.1) L.toFinset ≤
      _d6 q.1 q.2 L0.toFinset + 3 * totalCross
  noncross_pres : ∀ (q : Fin 3 × ℤ) (col0 : Pt), q ∉ raw →
    s(_e1 q.1 q.2 col0, _a1 (_e1 q.1 q.2 col0) q.1 (q.2 + 1)) ∉ _a6 L0 →
    let hq := mapPt (fun k => if k = q.1 then q.2 else 0) q.1
    s(_e1 q.1 hq (mapPt col0), _a1 (_e1 q.1 hq (mapPt col0)) q.1 (hq + 1)) ∉ _a6 L
  mapPt_bound : ∀ (x : Pt) (c : Fin 3), x c <= mapPt x c /\ mapPt x c <= x c + 3 * raw.length
  pos_bound : ∀ (i : Fin raw.length), (raw[i]).2 <= posOf i /\ posOf i <= (raw[i]).2 + 3 * raw.length
  inserted_bound : ∀ pl ∈ inserted, ∃ i : Fin raw.length,
    pl.1 = (raw[i]).1 /\ (raw[i]).2 <= pl.2 /\ pl.2 <= (raw[i]).2 + 3 * raw.length
  nonadj_edge_pres : ∀ u v : Pt, ¬ Adjacent u v -> s(u, v) ∈ _a2 L0 →
    s(mapPt u, mapPt v) ∈ _a2 L
  collapse_inv : inserted.reverse.foldl (fun G p => _i2 p.1 p.2 G) (L.toFinset, _a6 L) =
    (L0.toFinset, _a6 L0)
lemma _r4 {L0 : List Pt} {ev0 : Option (Sym2 Pt)} (hv0 : ValidPath L0 ev0)
    (raw : List (Fin 3 × ℤ)) (hnd_raw : raw.Nodup) {B : ℕ}
    (hB : ∀ pl ∈ raw, _d6 pl.1 pl.2 L0.toFinset <= B) :
    Nonempty (MultiGapResult L0 ev0 raw B) := by
  induction raw using List.reverseRecOn with
  | nil =>
    refine ⟨⟨L0, ev0, hv0, [], fun i => Fin.elim0 i, id, 0, 0, by simp, le_rfl, by simp, by simp, rfl,
      fun _ _ => rfl, fun _ _ => rfl, by cases ev0 <;> simp [Sym2.map_id],
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i,
      fun _ _ _ => ⟨id, id, id, fun _ _ h => h⟩,
      fun _ _ _ _ hx hy => by dsimp only [id]; omega,
      fun q _ => by simp,
      fun q col0 _ hnc => by simpa using hnc,
      fun _ _ => ⟨le_rfl, by simp⟩,
      fun i => Fin.elim0 i, fun _ h => by simp at h, fun _ _ _ hm => hm, rfl⟩⟩
  | append_singleton init pl ih =>
    have hnd_init : init.Nodup := (List.nodup_append.mp hnd_raw).1
    have hpl_not : pl ∉ init := fun hm => List.disjoint_of_nodup_append hnd_raw hm (by simp)
    have hB_init : ∀ q ∈ init, _d6 q.1 q.2 L0.toFinset <= B := fun q hq => hB q (List.mem_append_left _ hq)
    have hB_pl : _d6 pl.1 pl.2 L0.toFinset <= B := hB pl (by simp)
    obtain ⟨prev⟩ := ih hnd_init hB_init
    let dummyPt : Pt := fun k => if k = pl.1 then pl.2 else 0
    let h_now : ℤ := prev.mapPt dummyPt pl.1
    have hsep_prev : ∀ i : Fin init.length,
        (init[i]).1 ≠ pl.1 \/ h_now < prev.posOf i \/ prev.posOf i + 4 <= h_now := by
      intro i
      by_cases hceq : (init[i]).1 = pl.1
      . have hne_h : (init[i]).2 ≠ pl.2 := fun heq => hpl_not (by
          have hpeq : init[i] = pl := Prod.ext hceq heq
          rw [← hpeq]; exact List.getElem_mem _)
        rcases lt_or_gt_of_ne hne_h with hlt | hgt
        . right; right
          have hsp := (prev.mapPt_shift_pos i dummyPt).2.2.2
          rw [hceq] at hsp
          exact hsp (by simp only [dummyPt, ↓reduceIte]; exact hlt)
        . right; left
          let pt_i : Pt := fun k => if k = pl.1 then (init[i]).2 else 0
          have hstrict := (prev.mapPt_order dummyPt pt_i pl.1).1 (by simp only [dummyPt, pt_i, ↓reduceIte]; exact hgt)
          have hpti_eq := (prev.mapPt_shift_pos i pt_i).1
          rw [hceq] at hpti_eq
          have hpti_eq' := hpti_eq (by simp [pt_i])
          rw [hpti_eq'] at hstrict; exact hstrict
      . exact Or.inl hceq
    let L' := _a5 pl.1 h_now prev.L
    let ev' := prev.ev.map (Sym2.map (_c3 pl.1 h_now))
    let mapPt' : Pt -> Pt := fun x => _c3 pl.1 h_now (prev.mapPt x)
    let posOf' : Fin (init ++ [pl]).length -> ℤ := fun i =>
      if hi : i.val < init.length then
        (_f7 pl.1 h_now ((init[i.val]'hi).1, prev.posOf ⟨i.val, hi⟩)).2
      else h_now
    have hsep_now : _d6 pl.1 h_now prev.L.toFinset <= B + 3 * prev.totalCross := by
      have h1 := prev.sep_pres pl hpl_not
      exact h1.trans (Nat.add_le_add_right hB_pl _)
    let c_now := _f0 pl.1 h_now prev.L
    let s_now := _d6 pl.1 h_now prev.L.toFinset
    have hc_le_s : c_now <= s_now := _n1 pl.1 h_now prev.valid.nodup
    have hvalid' : ValidPath L' ev' := _o8 prev.valid
    have hord' : _d7 L0.toFinset + 6 * (prev.totalCross + c_now) ≤
        _d7 L'.toFinset + 2 * (prev.totalSep + s_now) := by
      have h1 := prev.ordAdj_bound
      have h2 := _m9 pl.1 h_now prev.valid.nodup
      dsimp only [L', c_now, s_now]
      omega
    have hsep_tot : prev.totalSep + s_now <= (4 ^ (init ++ [pl]).length - 1) * B := by
      have h1 := prev.sep_bound
      have h2 := prev.cross_le
      have hpow : 4 ^ (init ++ [pl]).length = 4 * 4 ^ init.length := by
        simp [pow_succ, mul_comm]
      have hpos4 : 1 <= 4 ^ init.length := Nat.one_le_pow _ _ (by omega)
      rw [hpow]
      have : prev.totalSep + s_now <= 4 * prev.totalSep + B := by omega
      have hmul : 4 * prev.totalSep <= 4 * ((4 ^ init.length - 1) * B) := Nat.mul_le_mul_left 4 h1
      have hmul2 : 4 * ((4 ^ init.length - 1) * B) + B <= (4 * 4 ^ init.length - 1) * B := by
        zify [hpos4, show 1 <= 4 * 4 ^ init.length by omega]
        nlinarith
      omega
    have hev'_eq : ev' = ev0.map (Sym2.map mapPt') := by
      dsimp only [ev', mapPt']
      rw [prev.ev_eq, Option.map_map]
      congr 1; ext e
      simp [Function.comp, Sym2.map_map]
    have hget_lt : ∀ (i : Fin (init ++ [pl]).length) (hi : i.val < init.length),
        (init ++ [pl])[i] = init[i.val]'hi := fun i hi => List.getElem_append_left hi
    have hget_last : ∀ (i : Fin (init ++ [pl]).length) (hi : ¬ i.val < init.length),
        (init ++ [pl])[i] = pl := by
      intro i hi
      have heq : i.val = init.length := by have := i.isLt; simp at this; omega
      simp [heq]
    have hpos_lt : ∀ (i : Fin (init ++ [pl]).length) (hi : i.val < init.length),
        posOf' i = (_f7 pl.1 h_now ((init[i.val]'hi).1, prev.posOf ⟨i.val, hi⟩)).2 := by
      intro i hi; simp [posOf', hi]
    have hpos_last : ∀ (i : Fin (init ++ [pl]).length) (hi : ¬ i.val < init.length),
        posOf' i = h_now := by
      intro i hi; simp [posOf', hi]
    refine ⟨⟨L', ev', hvalid', prev.inserted ++ [(pl.1, h_now)], posOf', mapPt',
      prev.totalCross + c_now, prev.totalSep + s_now,
      by rw [_j6, prev.len_eq]; ring,
      by have := prev.cross_le; omega,
      hord', hsep_tot,
      by simp [prev.inserted_len],
      ?_, ?_, hev'_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    .
      intro h0 hL'
      have hne_prev : prev.L ≠ [] := fun h => by dsimp only [L'] at hL'; rw [h] at hL'; simp [_a5] at hL'
      rw [_j1 hne_prev, prev.head_eq h0 hne_prev]
    .
      intro h0 hL'
      have hne_prev : prev.L ≠ [] := fun h => by dsimp only [L'] at hL'; rw [h] at hL'; simp [_a5] at hL'
      rw [_o2 hne_prev, prev.last_eq h0 hne_prev]
    .
      intro i
      by_cases hi : i.val < init.length
      . rw [hget_lt i hi, hpos_lt i hi]
        exact (_d8 (hsep_prev ⟨i.val, hi⟩) prev.valid.nodup (prev.clean ⟨i.val, hi⟩)).1
      . rw [hget_last i hi, hpos_last i hi]
        exact _p2 pl.1 h_now prev.L
    .
      intro i j hcij v hvL'
      by_cases hi : i.val < init.length <;> by_cases hj : j.val < init.length
      . rw [hget_lt i hi, hget_lt j hj] at hcij ⊢
        rw [hpos_lt i hi, hpos_lt j hj]
        intro hboth
        rw [_c4] at hvL'
        rcases hvL' with ⟨x, hx, rfl⟩ | ⟨q, hqpl, hqe, hqp⟩
        . have h1 : prev.posOf ⟨i.val, hi⟩ + 1 <= x (init[i.val]'hi).1 /\ x (init[i.val]'hi).1 <= prev.posOf ⟨i.val, hi⟩ + 3 := by
            have := hboth.1; have := hboth.2.1
            have hsc := _a7 pl.1 h_now x
            by_cases hci : (init[i.val]'hi).1 = pl.1
            . rw [hci] at hboth ⊢
              simp only [_f7, hci, true_and] at hboth
              rw [_a7] at hboth
              rcases hsep_prev ⟨i.val, hi⟩ with hne | hlt | hge
              . exact absurd hci hne
              . simp only [hlt, ↓reduceIte] at hboth; split_ifs at hboth <;> omega
              . simp only [show ¬ (h_now < prev.posOf ⟨i.val, hi⟩) by omega, ↓reduceIte] at hboth
                split_ifs at hboth <;> omega
            . rw [_b0 pl.1 h_now x hci] at hboth
              simp only [_f7, hci, false_and, ↓reduceIte] at hboth
              exact ⟨hboth.1, hboth.2.1⟩
          have h2 : prev.posOf ⟨j.val, hj⟩ + 1 <= x (init[j.val]'hj).1 /\ x (init[j.val]'hj).1 <= prev.posOf ⟨j.val, hj⟩ + 3 := by
            by_cases hcj : (init[j.val]'hj).1 = pl.1
            . rw [hcj] at hboth ⊢
              simp only [_f7, hcj, true_and] at hboth
              rw [_a7] at hboth
              rcases hsep_prev ⟨j.val, hj⟩ with hne | hlt | hge
              . exact absurd hcj hne
              . simp only [hlt, ↓reduceIte] at hboth; split_ifs at hboth <;> omega
              . simp only [show ¬ (h_now < prev.posOf ⟨j.val, hj⟩) by omega, ↓reduceIte] at hboth
                split_ifs at hboth <;> omega
            . rw [_b0 pl.1 h_now x hcj] at hboth
              simp only [_f7, hcj, false_and, ↓reduceIte] at hboth
              exact ⟨hboth.2.2.1, hboth.2.2.2⟩
          exact prev.tubes ⟨i.val, hi⟩ ⟨j.val, hj⟩ hcij x hx ⟨h1.1, h1.2, h2.1, h2.2⟩
        .
          have hv_in_pl : h_now + 1 <= v pl.1 /\ v pl.1 <= h_now + 3 := by
            rcases hqp with rfl | rfl | rfl <;> simp
          by_cases hci : (init[i.val]'hi).1 = pl.1
          . have hcj : (init[j.val]'hj).1 ≠ pl.1 := by rw [← hci]; exact Ne.symm hcij
            exact (_d8 (hsep_prev ⟨j.val, hj⟩) prev.valid.nodup (prev.clean ⟨j.val, hj⟩)).2.2
              hcj v (by rw [_c4]; exact Or.inr ⟨q, hqpl, hqe, hqp⟩)
              ⟨hboth.2.2.1, hboth.2.2.2, hv_in_pl.1, hv_in_pl.2⟩
          . exact (_d8 (hsep_prev ⟨i.val, hi⟩) prev.valid.nodup (prev.clean ⟨i.val, hi⟩)).2.2
              hci v (by rw [_c4]; exact Or.inr ⟨q, hqpl, hqe, hqp⟩)
              ⟨hboth.1, hboth.2.1, hv_in_pl.1, hv_in_pl.2⟩
      . rw [hget_lt i hi, hget_last j hj] at hcij ⊢
        rw [hpos_lt i hi, hpos_last j hj]
        exact (_d8 (hsep_prev ⟨i.val, hi⟩) prev.valid.nodup (prev.clean ⟨i.val, hi⟩)).2.2
          hcij v hvL'
      . rw [hget_last i hi, hget_lt j hj] at hcij ⊢
        rw [hpos_last i hi, hpos_lt j hj]
        intro hboth
        exact (_d8 (hsep_prev ⟨j.val, hj⟩) prev.valid.nodup (prev.clean ⟨j.val, hj⟩)).2.2
          (Ne.symm hcij) v hvL' ⟨hboth.2.2.1, hboth.2.2.2, hboth.1, hboth.2.1⟩
      . rw [hget_last i hi, hget_last j hj] at hcij; exact absurd rfl hcij
    .
      intro i col0 hnc
      by_cases hi : i.val < init.length
      . rw [hget_lt i hi] at hnc ⊢
        rw [hpos_lt i hi]
        exact (_d8 (hsep_prev ⟨i.val, hi⟩) prev.valid.nodup (prev.clean ⟨i.val, hi⟩)).2.1
          (prev.mapPt col0) (prev.empty_col_pres ⟨i.val, hi⟩ col0 hnc)
      . rw [hget_last i hi] at hnc ⊢
        rw [hpos_last i hi]
        have hnc_prev := prev.noncross_pres pl col0 hpl_not hnc
        dsimp only at hnc_prev
        have hcol_eq : _e1 pl.1 h_now (mapPt' col0) = _e1 pl.1 h_now (prev.mapPt col0) := by
          ext k
          by_cases hk : k = pl.1
          . subst k; simp [_e1]
          . simp [_e1, _a3 _ hk, mapPt', _b0 pl.1 h_now _ hk]
        have hemp := _h9 hnc_prev
        unfold _d3 _d0 _b6 _d1 at hemp ⊢
        have hsc : ∀ r : ℤ, _a1 (mapPt' col0) pl.1 r = _a1 (prev.mapPt col0) pl.1 r := by
          intro r; ext k
          by_cases hk : k = pl.1
          . subst k; simp
          . simp [_a3 _ hk, mapPt', _b0 pl.1 h_now _ hk]
        simpa [hsc] using hemp
    .
      intro i x
      by_cases hi : i.val < init.length
      . rw [hget_lt i hi, hpos_lt i hi]
        have hprev := prev.mapPt_shift_pos ⟨i.val, hi⟩ x
        simp only [Fin.getElem_fin] at hprev
        by_cases hceq : (init[i.val]'hi).1 = pl.1
        . rw [hceq] at hprev
          simp only [mapPt', _f7, hceq, true_and]
          rw [_a7]
          rcases hsep_prev ⟨i.val, hi⟩ with hne | hlt | hge
          . exact absurd hceq hne
          . simp only [hlt, ↓reduceIte]
            refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
            . have := hprev.1 h; rw [this, if_neg (by omega)]
            . have := hprev.2.1 h; rw [this, if_neg (by omega)]; omega
            . have := hprev.2.2.1 h; split_ifs <;> omega
            . have := hprev.2.2.2 h; rw [if_neg (by omega)]; omega
          . simp only [show ¬ (h_now < prev.posOf ⟨i.val, hi⟩) by omega, ↓reduceIte]
            refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
            . have := hprev.1 h; rw [this, if_pos (by omega)]
            . have := hprev.2.1 h; rw [this, if_pos (by omega)]
            . have := hprev.2.2.1 h; rw [if_pos (by omega)]; omega
            . have := hprev.2.2.2 h; split_ifs <;> omega
        . simp only [mapPt', _f7, hceq, false_and, ↓reduceIte]
          rw [_b0 pl.1 h_now _ hceq]
          exact hprev
      . rw [hget_last i hi, hpos_last i hi]
        simp only [mapPt', _a7]
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
        . have heq : prev.mapPt x pl.1 = h_now :=
            (prev.mapPt_order x dummyPt pl.1).2.1 (by simp [dummyPt, h])
          rw [heq, if_pos le_rfl]
        . have hsucc := prev.mapPt_succ_of_not_mem pl dummyPt x hpl_not (by simp [dummyPt]) h
          rw [hsucc, if_neg (by omega)]; omega
        . have hle : prev.mapPt x pl.1 <= h_now :=
            (prev.mapPt_order x dummyPt pl.1).2.2.1 (by simp [dummyPt, h])
          rw [if_pos hle]; exact hle
        . have hlt : h_now < prev.mapPt x pl.1 :=
            (prev.mapPt_order dummyPt x pl.1).1 (by simp [dummyPt, h])
          rw [if_neg (by omega)]; omega
    .
      intro i j hceq hlt
      by_cases hi : i.val < init.length <;> by_cases hj : j.val < init.length
      . rw [hget_lt i hi, hget_lt j hj] at hceq hlt
        rw [hpos_lt i hi, hpos_lt j hj]
        have hpo := prev.pos_order ⟨i.val, hi⟩ ⟨j.val, hj⟩ hceq hlt
        dsimp only [_f7]
        by_cases hcp : (init[i.val]'hi).1 = pl.1
        . simp only [hcp, hceq ▸ hcp, true_and]
          split_ifs with h1 h2
          . omega
          . exfalso; omega
          . omega
          . omega
        . simp only [hcp, hceq ▸ hcp, false_and, ↓reduceIte]; exact hpo
      . rw [hget_lt i hi, hget_last j hj] at hceq hlt
        rw [hpos_lt i hi, hpos_last j hj]
        dsimp only [_f7]
        simp only [hceq, true_and]
        have hsp := (prev.mapPt_shift_pos ⟨i.val, hi⟩ dummyPt).2.2.2
        simp only [Fin.getElem_fin] at hsp
        rw [hceq] at hsp
        have hlt_s := hsp (by simp only [dummyPt, ↓reduceIte]; exact hlt)
        have hnot : ¬ (h_now < prev.posOf ⟨i.val, hi⟩) := by omega
        simp only [hnot, ↓reduceIte]; exact hlt_s
      . rw [hget_last i hi, hget_lt j hj] at hceq hlt
        rw [hpos_last i hi, hpos_lt j hj]
        dsimp only [_f7]
        simp only [hceq.symm, true_and]
        let pt_j : Pt := fun k => if k = pl.1 then (init[j.val]'hj).2 else 0
        have hlt_now : h_now < prev.posOf ⟨j.val, hj⟩ := by
          have h1 := (prev.mapPt_order dummyPt pt_j pl.1).1 (by simp only [dummyPt, pt_j, ↓reduceIte]; exact hlt)
          have h2 := (prev.mapPt_shift_pos ⟨j.val, hj⟩ pt_j).1
          simp only [Fin.getElem_fin] at h2
          rw [hceq.symm] at h2
          have h2' := h2 (by simp [pt_j])
          rw [h2'] at h1; exact h1
        simp only [hlt_now, ↓reduceIte]; omega
      . rw [hget_last i hi, hget_last j hj] at hlt; omega
    .
      intro x y c
      have ho := prev.mapPt_order x y c
      dsimp only [mapPt']
      by_cases hc : c = pl.1
      . subst c
        rw [_a7, _a7]
        exact ⟨fun h => _q5 (ho.1 h),
               fun h => by rw [ho.2.1 h],
               fun h => _q6 (ho.2.2.1 h),
               fun d hd h => _t1 hd (ho.2.2.2 d hd h)⟩
      . rw [_b0 pl.1 h_now _ hc, _b0 pl.1 h_now _ hc]
        exact ho
    .
      intro q x y hq_not hx hy
      have hq_ne : q ≠ pl := fun h => hq_not (by simp [h])
      have hq_init : q ∉ init := fun h => hq_not (List.mem_append_left _ h)
      have hprev_succ := prev.mapPt_succ_of_not_mem q x y hq_init hx hy
      dsimp only [mapPt']
      by_cases hc : q.1 = pl.1
      . rw [hc] at hx hy hprev_succ ⊢
        rw [_a7, _a7]
        have hq2_ne : q.2 ≠ pl.2 := fun h => hq_ne (Prod.ext hc h)
        rcases lt_or_gt_of_ne hq2_ne with hlt | hgt
        . have hle1 : prev.mapPt x pl.1 <= h_now := (prev.mapPt_order x dummyPt pl.1).2.2.1 (by simp [dummyPt, hx]; omega)
          have hle2 : prev.mapPt y pl.1 <= h_now := (prev.mapPt_order y dummyPt pl.1).2.2.1 (by simp [dummyPt, hy]; omega)
          rw [if_pos hle1, if_pos hle2]; exact hprev_succ
        . have hgt1 : h_now < prev.mapPt x pl.1 := (prev.mapPt_order dummyPt x pl.1).1 (by simp [dummyPt, hx]; omega)
          have hgt2 : h_now < prev.mapPt y pl.1 := (prev.mapPt_order dummyPt y pl.1).1 (by simp [dummyPt, hy]; omega)
          rw [if_neg (by omega), if_neg (by omega)]; omega
      . rw [_b0 pl.1 h_now _ hc, _b0 pl.1 h_now _ hc]
        exact hprev_succ
    .
      intro q hq_not
      have hq_ne : q ≠ pl := fun h => hq_not (by simp [h])
      have hq_init : q ∉ init := fun h => hq_not (List.mem_append_left _ h)
      let dq : Pt := fun k => if k = q.1 then q.2 else 0
      let hq_prev := prev.mapPt dq q.1
      have hne_now : pl.1 ≠ q.1 \/ h_now ≠ hq_prev := by
        by_cases hc : pl.1 = q.1
        . right
          have hq2_ne : pl.2 ≠ q.2 := fun h => hq_ne (Prod.ext hc.symm h.symm)
          have hqp_eq : prev.mapPt dq pl.1 = hq_prev := by dsimp only [hq_prev]; rw [hc]
          rcases lt_or_gt_of_ne hq2_ne with hlt | hgt
          . have := (prev.mapPt_order dummyPt dq pl.1).1 (by simp [dummyPt, dq, hc, hlt])
            dsimp only [h_now]; omega
          . have := (prev.mapPt_order dq dummyPt pl.1).1 (by simp [dummyPt, dq, hc, hgt])
            dsimp only [h_now]; omega
        . exact Or.inl hc
      have hstep := _q0 pl.1 h_now q.1 hq_prev hne_now prev.valid.nodup
      have hprev_s := prev.sep_pres q hq_init
      have hq_eq : mapPt' dq q.1 = if pl.1 = q.1 /\ h_now < hq_prev then hq_prev + 3 else hq_prev := by
        dsimp only [mapPt', hq_prev]
        by_cases hc : pl.1 = q.1
        . have h1 : _c3 pl.1 h_now (prev.mapPt dq) q.1 =
              if prev.mapPt dq pl.1 <= h_now then prev.mapPt dq pl.1 else prev.mapPt dq pl.1 + 3 := by
            rw [← hc, _a7]
          have h2 : prev.mapPt dq pl.1 = prev.mapPt dq q.1 := by rw [hc]
          rw [h1, h2]; simp only [hc, true_and]; split_ifs <;> omega
        . rw [_b0 pl.1 h_now _ (Ne.symm hc), if_neg (fun h => hc h.1)]
      change _d6 q.1 (mapPt' dq q.1) L'.toFinset <= _d6 q.1 q.2 L0.toFinset + 3 * (prev.totalCross + c_now)
      rw [hq_eq]
      dsimp only [L', c_now, hq_prev, dq] at hstep hprev_s ⊢
      omega
    .
      intro q col0 hq_not hnc
      have hq_ne : q ≠ pl := fun h => hq_not (by simp [h])
      have hq_init : q ∉ init := fun h => hq_not (List.mem_append_left _ h)
      have hnc_prev := prev.noncross_pres q col0 hq_init hnc
      dsimp only at hnc_prev ⊢
      let dq : Pt := fun k => if k = q.1 then q.2 else 0
      let hq_prev := prev.mapPt dq q.1
      set hq_now := mapPt' dq q.1
      have hq_shift : hq_now = if pl.1 = q.1 /\ h_now < hq_prev then hq_prev + 3 else hq_prev := by
        dsimp only [hq_now, mapPt', hq_prev]
        by_cases hc : pl.1 = q.1
        . have h1 : _c3 pl.1 h_now (prev.mapPt dq) q.1 =
              if prev.mapPt dq pl.1 <= h_now then prev.mapPt dq pl.1 else prev.mapPt dq pl.1 + 3 := by
            rw [← hc, _a7]
          have h2 : prev.mapPt dq pl.1 = prev.mapPt dq q.1 := by rw [hc]
          rw [h1, h2]; simp only [hc, true_and]; split_ifs <;> omega
        . rw [_b0 pl.1 h_now _ (Ne.symm hc), if_neg (fun h => hc h.1)]
      have hne_now : pl.1 ≠ q.1 \/ h_now ≠ hq_prev := by
        by_cases hc : pl.1 = q.1
        . right
          have hq2_ne : pl.2 ≠ q.2 := fun h => hq_ne (Prod.ext hc.symm h.symm)
          have hqp_eq : prev.mapPt dq pl.1 = hq_prev := by dsimp only [hq_prev]; rw [hc]
          rcases lt_or_gt_of_ne hq2_ne with hlt | hgt
          . have := (prev.mapPt_order dummyPt dq pl.1).1 (by simp [dummyPt, dq, hc, hlt])
            dsimp only [h_now]; omega
          . have := (prev.mapPt_order dq dummyPt pl.1).1 (by simp [dummyPt, dq, hc, hgt])
            dsimp only [h_now]; omega
        . exact Or.inl hc
      intro hmem
      rw [_h8] at hmem
      rcases hmem with ⟨u, v, huv, _, heq⟩ | ⟨r, hrc, _, hre⟩
      .
        have hsp_lo : _c3 pl.1 h_now (_e1 q.1 hq_prev (prev.mapPt col0)) = _e1 q.1 hq_now (mapPt' col0) := by
          ext k
          by_cases hk : k = q.1
          . subst k; simp only [_e1, setCoord_same, hq_shift]
            by_cases hc : pl.1 = q.1
            . rw [← hc, _a7, setCoord_same]; simp only [hc, true_and]; split_ifs <;> omega
            . rw [_b0 pl.1 h_now _ (Ne.symm hc), setCoord_same, if_neg (fun h => hc h.1)]
          . simp only [_e1, _a3 _ hk, mapPt']
            by_cases hkp : k = pl.1
            . subst k; rw [_a7, _a7, _a3 _ hk]
            . rw [_b0 pl.1 h_now _ hkp, _b0 pl.1 h_now _ hkp, _a3 _ hk]
        have hsp_hi : _c3 pl.1 h_now (_a1 (_e1 q.1 hq_prev (prev.mapPt col0)) q.1 (hq_prev + 1)) =
            _a1 (_e1 q.1 hq_now (mapPt' col0)) q.1 (hq_now + 1) := by
          ext k
          by_cases hk : k = q.1
          . subst k; simp only [_e1, setCoord_same, hq_shift]
            by_cases hc : pl.1 = q.1
            . rw [← hc, _a7, setCoord_same]
              rcases hne_now with hbad | hne
              . exact absurd hc hbad
              . simp only [hc, true_and]; split_ifs <;> omega
            . rw [_b0 pl.1 h_now _ (Ne.symm hc), setCoord_same, if_neg (fun h => hc h.1)]
          . simp only [_e1, _a3 _ hk, mapPt']
            by_cases hkp : k = pl.1
            . subst k; rw [_a7, _a7, _a3 _ hk, _a3 _ hk]
            . rw [_b0 pl.1 h_now _ hkp, _b0 pl.1 h_now _ hkp, _a3 _ hk, _a3 _ hk]
        change s(_e1 q.1 hq_now (mapPt' col0), _a1 (_e1 q.1 hq_now (mapPt' col0)) q.1 (hq_now + 1)) =
          s(_c3 pl.1 h_now u, _c3 pl.1 h_now v) at heq
        rw [← hsp_hi, <- hsp_lo] at heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        . have hu := _g0 pl.1 h_now h1.symm
          have hv := _g0 pl.1 h_now h2.symm
          rw [hu, hv] at huv; exact hnc_prev huv
        . have hu := _g0 pl.1 h_now h1.symm
          have hv := _g0 pl.1 h_now h2.symm
          rw [Sym2.eq_swap, hu, hv] at huv; exact hnc_prev huv
      .
        by_cases hc : pl.1 = q.1
        . rcases hne_now with hbad | hne
          . exact absurd hc hbad
          . have hqs : hq_now = if h_now < hq_prev then hq_prev + 3 else hq_prev := by
              rw [hq_shift]; simp [hc]
            rcases hre with heq | heq | heq | heq <;>
              (rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                (have c1 := congrFun h1 pl.1; have c2 := congrFun h2 pl.1;
                 simp only [_e1, setCoord_same, hc] at c1 c2;
                 rw [hqs] at c1 c2; split_ifs at c1 c2 <;> omega))
        . rcases hre with heq | heq | heq | heq <;>
            (rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              (have c1 := congrFun h1 q.1; have c2 := congrFun h2 q.1;
               simp only [_e1, setCoord_same, _a3 _ (Ne.symm hc)] at c1 c2; omega))
    .
      intro x c
      have hb := prev.mapPt_bound x c
      simp only [mapPt', List.length_append, List.length_singleton]
      push_cast
      by_cases hc : c = pl.1
      . subst c; rw [_a7]; split_ifs <;> omega
      . rw [_b0 pl.1 h_now _ hc]; omega
    .
      intro i
      by_cases hi : i.val < init.length
      . rw [hget_lt i hi, hpos_lt i hi]
        have hb := prev.pos_bound ⟨i.val, hi⟩
        simp only [Fin.getElem_fin] at hb
        simp only [_f7, List.length_append, List.length_singleton]
        push_cast
        split_ifs <;> omega
      . rw [hget_last i hi, hpos_last i hi]
        have hb : pl.2 <= h_now /\ h_now <= pl.2 + 3 * (init.length : ℤ) := by
          simpa [dummyPt, h_now] using prev.mapPt_bound dummyPt pl.1
        simp only [List.length_append, List.length_singleton]
        push_cast
        omega
    .
      intro q hq
      simp only [List.mem_append, List.mem_singleton] at hq
      rcases hq with hq_prev | rfl
      . rcases prev.inserted_bound q hq_prev with ⟨i, h1, h2, h3⟩
        simp only [Fin.getElem_fin] at h1 h2 h3
        refine ⟨⟨i.val, by simp⟩, ?_, ?_, ?_⟩
        . rw [hget_lt _ i.isLt]; exact h1
        . rw [hget_lt _ i.isLt]; exact h2
        . rw [hget_lt _ i.isLt]; simp only [List.length_append, List.length_singleton]; push_cast at h3 ⊢; omega
      . refine ⟨⟨init.length, by simp⟩, ?_, ?_, ?_⟩
        . simp
        . simp only [Fin.getElem_fin, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
          have hb : pl.2 <= h_now /\ h_now <= pl.2 + 3 * (init.length : ℤ) := by
            simpa [dummyPt, h_now] using prev.mapPt_bound dummyPt pl.1
          exact hb.1
        . simp only [Fin.getElem_fin, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
            List.length_append, List.length_singleton]
          have hb : pl.2 <= h_now /\ h_now <= pl.2 + 3 * (init.length : ℤ) := by
            simpa [dummyPt, h_now] using prev.mapPt_bound dummyPt pl.1
          push_cast; omega
    .
      intro u v hna hmem
      have hprev_e := prev.nonadj_edge_pres u v hna hmem
      have hna_prev : ¬ Adjacent (prev.mapPt u) (prev.mapPt v) := by
        have hev0 : ev0 = some s(u, v) := by
          rw [_e3] at hmem
          rcases hmem with ⟨i, hi, heq⟩
          rcases hv0.step_valid i hi with ha | hev
          . exfalso; rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            . exact hna ha
            . exact hna (_a4 ha)
          . rw [hev, heq]
        have hev_prev : prev.ev = some s(prev.mapPt u, prev.mapPt v) := by
          rw [prev.ev_eq, congrArg (Option.map (Sym2.map prev.mapPt)) hev0]
          rfl
        have hna_s := prev.valid.ev_nonadj _ hev_prev
        rwa [_p3] at hna_s
      exact _i6 pl.1 h_now hna_prev hprev_e
    .
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.foldl_cons]
      rw [_k1]
      exact prev.collapse_inv
lemma _r7 {c : Fin 3} {h : ℤ} {A B : Finset Pt} (hsub : A ⊆ B) :
    _d6 c h A <= _d6 c h B := by
  refine Finset.card_le_card fun v hv => ?_
  simp only [Finset.mem_filter] at hv ⊢
  exact ⟨hsub hv.1, hv.2.1, hsub hv.2.2⟩
lemma _n4 (L : List Pt) : _a6 L.reverse = _a6 L := by
  unfold _a6; rw [_f5]
lemma _j9 {L A B : List Pt} (h : L = A ++ B) :
    _a6 A ⊆ _a6 L /\ _a6 B ⊆ _a6 L := by
  subst h
  by_cases hA : A = []
  . subst hA; simp [_a6, _a2]
  . by_cases hB : B = []
    . subst hB; simp [_a6, _a2]
    . unfold _a6
      rw [_b9 A B hA hB]
      constructor
      . intro e he
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union] at he ⊢
        exact ⟨Or.inr (Or.inl he.1), he.2⟩
      . intro e he
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union] at he ⊢
        exact ⟨Or.inr (Or.inr he.1), he.2⟩
lemma _p4 {L A B C : List Pt} {ev : Option (Sym2 Pt)}
    (hv : ValidPath L ev) (heq : L = A ++ B ++ C) (hlen : 2 <= B.length) :
    ValidPath B ev := by
  have hnd : B.Nodup := by
    have h1 := hv.nodup; rw [heq] at h1
    exact (List.nodup_append.mp (List.nodup_append.mp h1).1).2.1
  have hstep : ∀ i (hi : i + 1 < B.length), Adjacent B[i] B[i + 1] \/ ev = some s(B[i], B[i + 1]) := by
    have h1 := (_a8 hv heq).1
    have h2 := (_a8 (L := A ++ B) (A := A) (B := B)
      ⟨(List.nodup_append.mp (heq ▸ hv.nodup)).1, by simp; omega, hv.ev_nonadj, h1⟩ rfl).2.1
    exact h2
  exact ⟨hnd, hlen, hv.ev_nonadj, hstep⟩
lemma _s0 {A B : Finset Pt} (hsub : A ⊆ B) :
    _d7 B <= _d7 A + 12 * (B.card - A.card) := by
  unfold _d7
  let S_B := (B ×ˢ B).filter fun p : Pt × Pt => Adjacent p.1 p.2
  let S_A := (A ×ˢ A).filter fun p : Pt × Pt => Adjacent p.1 p.2
  let D := B \ A
  have hD_card : D.card = B.card - A.card := Finset.card_sdiff_of_subset hsub
  let dirs : Fin 6 -> Pt := fun i =>
    match i with
    | ⟨0, _⟩ => _a9 0
    | ⟨1, _⟩ => -_a9 0
    | ⟨2, _⟩ => _a9 1
    | ⟨3, _⟩ => -_a9 1
    | ⟨4, _⟩ => _a9 2
    | ⟨5, _⟩ => -_a9 2
  let cover : Finset (Pt × Pt) :=
    (D ×ˢ (Finset.univ : Finset (Fin 6))).image (fun x => (x.1, x.1 + dirs x.2)) ∪
    (D ×ˢ (Finset.univ : Finset (Fin 6))).image (fun x => (x.1 + dirs x.2, x.1))
  have hcover_sub : S_B ⊆ S_A ∪ cover := by
    intro p hp
    simp only [S_B, S_A, Finset.mem_union, Finset.mem_filter, Finset.mem_product] at hp ⊢
    by_cases h1 : p.1 ∈ A
    . by_cases h2 : p.2 ∈ A
      . exact Or.inl ⟨⟨h1, h2⟩, hp.2⟩
      . right
        have hp2D : p.2 ∈ D := Finset.mem_sdiff.mpr ⟨hp.1.2, h2⟩
        rcases (_c8 p.2 p.1).mp (_a4 hp.2) with ⟨c, heq | heq⟩
        . have hex : ∃ i : Fin 6, p.1 = p.2 + dirs i := by
            fin_cases c
            . exact ⟨⟨0, by omega⟩, by simpa [dirs] using heq⟩
            . exact ⟨⟨2, by omega⟩, by simpa [dirs] using heq⟩
            . exact ⟨⟨4, by omega⟩, by simpa [dirs] using heq⟩
          rcases hex with ⟨i, hi⟩
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(p.2, i), Finset.mem_product.mpr ⟨hp2D, Finset.mem_univ _⟩, by ext <;> simp [hi]⟩)
        . have hex : ∃ i : Fin 6, p.1 = p.2 + dirs i := by
            fin_cases c
            . exact ⟨⟨1, by omega⟩, by rw [heq]; ext k; fin_cases k <;> simp [dirs, _a9]⟩
            . exact ⟨⟨3, by omega⟩, by rw [heq]; ext k; fin_cases k <;> simp [dirs, _a9]⟩
            . exact ⟨⟨5, by omega⟩, by rw [heq]; ext k; fin_cases k <;> simp [dirs, _a9]⟩
          rcases hex with ⟨i, hi⟩
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(p.2, i), Finset.mem_product.mpr ⟨hp2D, Finset.mem_univ _⟩, by ext <;> simp [hi]⟩)
    . right
      have hp1D : p.1 ∈ D := Finset.mem_sdiff.mpr ⟨hp.1.1, h1⟩
      rcases (_c8 p.1 p.2).mp hp.2 with ⟨c, heq | heq⟩
      . have hex : ∃ i : Fin 6, p.2 = p.1 + dirs i := by
          fin_cases c
          . exact ⟨⟨0, by omega⟩, by simpa [dirs] using heq⟩
          . exact ⟨⟨2, by omega⟩, by simpa [dirs] using heq⟩
          . exact ⟨⟨4, by omega⟩, by simpa [dirs] using heq⟩
        rcases hex with ⟨i, hi⟩
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(p.1, i), Finset.mem_product.mpr ⟨hp1D, Finset.mem_univ _⟩, by ext <;> simp [hi]⟩)
      . have hex : ∃ i : Fin 6, p.2 = p.1 + dirs i := by
          fin_cases c
          . exact ⟨⟨1, by omega⟩, by rw [heq]; ext k; fin_cases k <;> simp [dirs, _a9]⟩
          . exact ⟨⟨3, by omega⟩, by rw [heq]; ext k; fin_cases k <;> simp [dirs, _a9]⟩
          . exact ⟨⟨5, by omega⟩, by rw [heq]; ext k; fin_cases k <;> simp [dirs, _a9]⟩
        rcases hex with ⟨i, hi⟩
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(p.1, i), Finset.mem_product.mpr ⟨hp1D, Finset.mem_univ _⟩, by ext <;> simp [hi]⟩)
  have hcov_card : cover.card <= 12 * D.card := by
    have h1 := Finset.card_union_le
      ((D ×ˢ (Finset.univ : Finset (Fin 6))).image (fun x => (x.1, x.1 + dirs x.2)))
      ((D ×ˢ (Finset.univ : Finset (Fin 6))).image (fun x => (x.1 + dirs x.2, x.1)))
    have h2 : ((D ×ˢ (Finset.univ : Finset (Fin 6))).image (fun x => (x.1, x.1 + dirs x.2))).card <= 6 * D.card := by
      have := Finset.card_image_le (s := D ×ˢ (Finset.univ : Finset (Fin 6))) (f := fun x => (x.1, x.1 + dirs x.2))
      simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin] at this
      omega
    have h3 : ((D ×ˢ (Finset.univ : Finset (Fin 6))).image (fun x => (x.1 + dirs x.2, x.1))).card <= 6 * D.card := by
      have := Finset.card_image_le (s := D ×ˢ (Finset.univ : Finset (Fin 6))) (f := fun x => (x.1 + dirs x.2, x.1))
      simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin] at this
      omega
    dsimp only [cover]
    omega
  have hle := (Finset.card_le_card hcover_sub).trans (Finset.card_union_le S_A cover)
  dsimp only [S_B, S_A] at hle
  omega
noncomputable def _f4 (S : Finset Pt) (G : Finset Pt × Finset (Sym2 Pt)) :
    Finset Pt × Finset (Sym2 Pt) :=
  (G.1 \ S, G.2.filter fun e => ∀ v ∈ e, v ∉ S)
lemma _k7 {seg L : List Pt} {ev : Option (Sym2 Pt)}
    (hv : ValidPath L ev) (hseg_ne : seg ≠ []) (hL_ne : L ≠ [])
    (hseg_nd : seg.Nodup) (hdisj : ∀ v ∈ seg, v ∉ L)
    (hseg_adj : ∀ i (hi : i + 1 < seg.length), Adjacent seg[i] seg[i + 1])
    (hjoin : Adjacent (seg.getLast hseg_ne) (L.head hL_ne)) :
    ValidPath (seg ++ L) ev ∧
    _d7 L.toFinset + 2 * seg.length <= _d7 (seg ++ L).toFinset ∧
    _f4 seg.toFinset ((seg ++ L).toFinset, _a6 (seg ++ L)) = (L.toFinset, _a6 L) := by
  have hnd : (seg ++ L).Nodup := List.nodup_append.mpr ⟨hseg_nd, hv.nodup, fun a ha b hb heq => hdisj a ha (heq ▸ hb)⟩
  have hv' : ValidPath (seg ++ L) ev :=
    _b3 hseg_ne hL_ne hnd hv.ev_nonadj (fun i hi => Or.inl (hseg_adj i hi)) hv.step_valid (Or.inl hjoin)
  have hord : ∀ (P : List Pt) (hP : P ≠ []), P.Nodup -> (∀ v ∈ P, v ∉ L) →
      (∀ i (hi : i + 1 < P.length), Adjacent P[i] P[i + 1]) →
      Adjacent (P.getLast hP) (L.head hL_ne) →
      _d7 L.toFinset + 2 * P.length <= _d7 (P ++ L).toFinset := by
    intro P
    induction P with
    | nil => intro hP; exact absurd rfl hP
    | cons x t ih =>
      intro _ hndP hdisjP hadjP hjoinP
      cases t with
      | nil =>
        simp only [List.length_singleton, List.cons_append, List.nil_append, List.toFinset_cons]
        exact _j0 (List.mem_toFinset.mpr (List.head_mem hL_ne))
          (by simpa using hdisjP x (by simp)) (_a4 (by simpa using hjoinP))
      | cons y rest =>
        have ht_ne : y :: rest ≠ [] := List.cons_ne_nil _ _
        have hnd_t := (List.nodup_cons.mp hndP).2
        have hx_not_t := (List.nodup_cons.mp hndP).1
        have hdisj_t : ∀ v ∈ y :: rest, v ∉ L := fun v hv => hdisjP v (List.mem_cons_of_mem x hv)
        have hadj_t : ∀ i (hi : i + 1 < (y :: rest).length), Adjacent (y :: rest)[i] (y :: rest)[i + 1] :=
          fun i hi => hadjP (i + 1) (by simpa using hi)
        have hjoin_t : Adjacent ((y :: rest).getLast ht_ne) (L.head hL_ne) := by
          simpa [List.getLast_cons ht_ne] using hjoinP
        have iht := ih ht_ne hnd_t hdisj_t hadj_t hjoin_t
        have hxy : Adjacent x y := by simpa using hadjP 0 (by simp)
        have hx_not_tL : x ∉ ((y :: rest) ++ L).toFinset := by
          simp only [List.mem_toFinset, List.mem_append, not_or]
          exact ⟨hx_not_t, hdisjP x (by simp)⟩
        have hy_in_tL : y ∈ ((y :: rest) ++ L).toFinset := by simp
        have hstep := _j0 hy_in_tL hx_not_tL (_a4 hxy)
        have htoF : ((x :: y :: rest) ++ L).toFinset = insert x ((y :: rest ++ L).toFinset) := by simp
        rw [htoF]
        simp only [List.length_cons] at iht ⊢
        omega
  have hundo : _f4 seg.toFinset ((seg ++ L).toFinset, _a6 (seg ++ L)) = (L.toFinset, _a6 L) := by
    ext1
    . ext v
      simp only [_f4, Finset.mem_sdiff, List.mem_toFinset, List.mem_append]
      constructor
      . rintro ⟨hv_seg | hv_L, hv_not⟩
        . exact absurd hv_seg hv_not
        . exact hv_L
      . intro hv_L
        exact ⟨Or.inr hv_L, fun hv_seg => hdisj v hv_seg hv_L⟩
    . ext e
      simp only [_f4, Finset.mem_filter, _a6, _b9 seg L hseg_ne hL_ne,
        Finset.mem_insert, Finset.mem_union, List.mem_toFinset]
      constructor
      . rintro ⟨⟨rfl | he_seg | he_L, hadj⟩, hnot⟩
        . exact absurd (List.getLast_mem hseg_ne) (hnot (seg.getLast hseg_ne) (by simp))
        . exfalso
          refine Sym2.ind (fun u w huw => ?_) e he_seg hnot
          intro hnot'
          exact hnot' u (by simp) (_b2 huw).1
        . exact ⟨he_L, hadj⟩
      . rintro ⟨he_L, hadj⟩
        refine ⟨⟨Or.inr (Or.inr he_L), hadj⟩, ?_⟩
        refine Sym2.ind (fun u w huw => ?_) e he_L
        intro v hv hv_seg
        rcases Sym2.mem_iff.mp hv with hvu | hvw
        . rw [hvu] at hv_seg; exact hdisj u hv_seg (_b2 huw).1
        . rw [hvw] at hv_seg; exact hdisj w hv_seg (_b2 huw).2
  exact ⟨hv', hord seg hseg_ne hseg_nd hdisj hseg_adj hjoin, hundo⟩
lemma _j3 {L : List Pt} (hnd : L.Nodup) (hlen : 3 <= L.length) (hne : L ≠ []) :
    s(L.getLast hne, L.head hne) ∉ _a2 L := by
  intro hmem
  rw [_e3] at hmem
  rcases hmem with ⟨i, hi, heq⟩
  rw [List.getLast_eq_getElem, List.head_eq_getElem_zero] at heq
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  . have := (List.Nodup.getElem_inj_iff hnd).mp h1
    have := (List.Nodup.getElem_inj_iff hnd).mp h2
    omega
  . have := (List.Nodup.getElem_inj_iff hnd).mp h1
    have := (List.Nodup.getElem_inj_iff hnd).mp h2
    omega
def _q2 (i : Fin 6) : Pt :=
  match i with
  | ⟨0, _⟩ => _a9 0
  | ⟨1, _⟩ => -_a9 0
  | ⟨2, _⟩ => _a9 1
  | ⟨3, _⟩ => -_a9 1
  | ⟨4, _⟩ => _a9 2
  | ⟨5, _⟩ => -_a9 2
def _k6 (start : Pt) : List (Fin 6) -> List Pt
  | [] => [start]
  | d :: ds => start :: _k6 (start + _q2 d) ds
lemma _s6 (start : Pt) (ds : List (Fin 6)) : _k6 start ds ≠ [] := by
  cases ds <;> simp [_k6]
lemma _v9 (start : Pt) (ds : List (Fin 6)) :
    (_k6 start ds).head (_s6 start ds) = start := by
  cases ds <;> simp [_k6]
lemma _m3 {L : List Pt} (hne : L ≠ [])
    (hadj : ∀ i (hi : i + 1 < L.length), Adjacent L[i] L[i + 1]) :
    ∃ ds : List (Fin 6), ds.length + 1 = L.length /\ _k6 (L.head hne) ds = L := by
  induction L with
  | nil => exact absurd rfl hne
  | cons x t ih =>
    cases t with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons y rest =>
      have ht_ne : y :: rest ≠ [] := List.cons_ne_nil _ _
      have hxy : Adjacent x y := by simpa using hadj 0 (by simp)
      have hadj_t : ∀ i (hi : i + 1 < (y :: rest).length), Adjacent (y :: rest)[i] (y :: rest)[i + 1] :=
        fun i hi => hadj (i + 1) (by simpa using hi)
      obtain ⟨ds, hlen, hrep⟩ := ih ht_ne hadj_t
      have hex_d : ∃ d : Fin 6, y = x + _q2 d := by
        rcases (_c8 x y).mp hxy with ⟨c, heq | heq⟩
        . fin_cases c
          . exact ⟨⟨0, by omega⟩, by simpa [_q2] using heq⟩
          . exact ⟨⟨2, by omega⟩, by simpa [_q2] using heq⟩
          . exact ⟨⟨4, by omega⟩, by simpa [_q2] using heq⟩
        . fin_cases c
          . exact ⟨⟨1, by omega⟩, by rw [heq]; ext k; fin_cases k <;> simp [_q2, _a9]⟩
          . exact ⟨⟨3, by omega⟩, by rw [heq]; ext k; fin_cases k <;> simp [_q2, _a9]⟩
          . exact ⟨⟨5, by omega⟩, by rw [heq]; ext k; fin_cases k <;> simp [_q2, _a9]⟩
      obtain ⟨d, hd⟩ := hex_d
      refine ⟨d :: ds, by simp [hlen], ?_⟩
      simp only [List.head_cons, _k6, <- hd]
      simpa using hrep
noncomputable def _n3 (a1 : Pt) (ds1 : List (Fin 6)) (a2 : Pt) (ds2 : List (Fin 6))
    (G : Finset Pt × Finset (Sym2 Pt)) : Finset Pt × Finset (Sym2 Pt) :=
  let P1 := _k6 a1 ds1
  let P2 := _k6 a2 ds2
  (G.1 ∪ P1.toFinset ∪ P2.toFinset, G.2 ∪ _a6 P1 ∪ _a6 P2)
lemma _q7 {L : List Pt} {j1 j2 : ℕ} (hlen : j1 + j2 + 2 <= L.length)
    (hadj1 : ∀ i (hi : i < j1), Adjacent (L[i]'(by omega)) (L[i + 1]'(by omega)))
    (hadj2 : ∀ i (hi : i < j2), Adjacent (L.reverse[i]'(by simp; omega)) (L.reverse[i + 1]'(by simp; omega))) :
    let L_trim := (L.drop j1).take (L.length - j1 - j2)
    let a1 := L[j1]'(by omega)
    let a2 := L[L.length - 1 - j2]'(by omega)
    ∃ (ds1 ds2 : List (Fin 6)), ds1.length = j1 /\ ds2.length = j2 ∧
      _n3 a1 ds1 a2 ds2 (L_trim.toFinset, _a6 L_trim) = (L.toFinset, _a6 L) := by
  intro L_trim a1 a2
  let P1 := (L.take (j1 + 1)).reverse
  let P2 := L.drop (L.length - 1 - j2)
  have hP1_len : P1.length = j1 + 1 := by simp [P1, Nat.min_eq_left (by omega : j1 + 1 <= L.length)]
  have hP2_len : P2.length = j2 + 1 := by simp [P2]; omega
  have hP1_ne : P1 ≠ [] := by intro h; have := congrArg List.length h; rw [List.length_nil] at this; omega
  have hP2_ne : P2 ≠ [] := by intro h; have := congrArg List.length h; rw [List.length_nil] at this; omega
  have hP1_head : P1.head hP1_ne = a1 := by
    rw [List.head_eq_getElem_zero]
    simp only [P1, List.getElem_reverse, List.length_take, List.getElem_take]
    congr 1; omega
  have hP2_head : P2.head hP2_ne = a2 := by
    rw [List.head_eq_getElem_zero]; simp [P2, a2]
  have hP1_adj : ∀ i (hi : i + 1 < P1.length), Adjacent P1[i] P1[i + 1] := by
    intro i hi
    simp only [P1, List.getElem_reverse, List.length_take, List.getElem_take]
    have hmin : min (j1 + 1) L.length = j1 + 1 := Nat.min_eq_left (by omega)
    have h1 : min (j1 + 1) L.length - 1 - i = (j1 - 1 - i) + 1 := by omega
    have h2 : min (j1 + 1) L.length - 1 - (i + 1) = j1 - 1 - i := by omega
    simp only [h1, h2]
    exact _a4 (hadj1 (j1 - 1 - i) (by omega))
  have hP2_adj : ∀ i (hi : i + 1 < P2.length), Adjacent P2[i] P2[i + 1] := by
    intro i hi
    simp only [P2, List.getElem_drop]
    have hrev := hadj2 (j2 - 1 - i) (by omega)
    simp only [List.getElem_reverse] at hrev
    have hrev' : Adjacent (L[L.length - 1 - j2 + (i + 1)]'(by omega)) (L[L.length - 1 - j2 + i]'(by omega)) := by
      convert hrev using 2 <;> omega
    exact _a4 hrev'
  obtain ⟨ds1, hds1_len, hds1_eq⟩ := _m3 hP1_ne hP1_adj
  obtain ⟨ds2, hds2_len, hds2_eq⟩ := _m3 hP2_ne hP2_adj
  rw [hP1_head] at hds1_eq
  rw [hP2_head] at hds2_eq
  refine ⟨ds1, ds2, by omega, by omega, ?_⟩
  simp only [_n3, hds1_eq, hds2_eq]
  have hL_split : L = L.take j1 ++ L_trim ++ L.drop (L.length - j2) := by
    refine List.ext_getElem ?_ fun k hk1 hk2 => ?_
    . simp [L_trim]; omega
    . simp only [L_trim, List.append_assoc, List.getElem_append, List.length_take, List.length_drop,
        List.getElem_take, List.getElem_drop]
      have hm1 : min j1 L.length = j1 := Nat.min_eq_left (by omega)
      have hm2 : min (L.length - j1 - j2) (L.length - j1) = L.length - j1 - j2 := Nat.min_eq_left (by omega)
      simp only [hm1, hm2]
      split_ifs <;> congr 1 <;> omega
  have hP1_eq_cons : L.take (j1 + 1) = L.take j1 ++ [a1] := by
    refine List.ext_getElem ?_ fun k hk1 hk2 => ?_
    . simp; omega
    . simp only [List.getElem_take, List.getElem_append, List.length_take, List.getElem_singleton]
      have hm : min j1 L.length = j1 := Nat.min_eq_left (by omega)
      simp only [hm]
      split_ifs
      . rfl
      . congr 1; simp at hk1; omega
  have hP2_eq_cons : P2 = a2 :: L.drop (L.length - j2) := by
    refine List.ext_getElem ?_ fun k hk1 hk2 => ?_
    . simp [P2]; omega
    . cases k with
      | zero => simp [P2, a2]
      | succ k' => simp only [P2, List.getElem_drop, List.getElem_cons_succ]; congr 1; simp [P2] at hk1; omega
  have htrim_ne : L_trim ≠ [] := by intro h; have := congrArg List.length h; simp [L_trim] at this; omega
  have htrim_head : L_trim.head htrim_ne = a1 := by
    rw [List.head_eq_getElem_zero]; simp [L_trim, a1]
  have htrim_last : L_trim.getLast htrim_ne = a2 := by
    rw [List.getLast_eq_getElem]; simp only [L_trim, List.getElem_take, List.getElem_drop, List.length_take, List.length_drop]
    congr 1; omega
  ext1
  . ext v
    simp only [Finset.mem_union, List.mem_toFinset, P1, List.mem_reverse, hP1_eq_cons, hP2_eq_cons,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    conv_rhs => rw [hL_split]
    simp only [List.mem_append]
    have ha1_trim : a1 ∈ L_trim := by rw [← htrim_head]; exact List.head_mem htrim_ne
    have ha2_trim : a2 ∈ L_trim := by rw [← htrim_last]; exact List.getLast_mem htrim_ne
    constructor
    . rintro ((hv | hv | rfl) | (rfl | hv)) <;> tauto
    . rintro ((hv | hv) | hv) <;> tauto
  . ext e
    simp only [Finset.mem_union, P1, _n4]
    have hpe_eq : _a2 L = _a2 (L.take (j1 + 1)) ∪ _a2 L_trim ∪ _a2 P2 := by
      have h1 : _a2 L = _a2 (L.take j1 ++ L_trim) ∪ _a2 P2 := by
        by_cases hj2 : j2 = 0
        . have hdrop_nil : L.drop (L.length - j2) = [] := by simp [hj2]
          have hP2_sing : P2 = [a2] := by rw [hP2_eq_cons, hdrop_nil]
          conv_lhs => rw [hL_split]
          rw [hdrop_nil, List.append_nil, hP2_sing, _e6, Finset.union_empty]
        . have hdrop_ne : L.drop (L.length - j2) ≠ [] := by
            intro h; have := congrArg List.length h; simp at this; omega
          have hpre_ne : L.take j1 ++ L_trim ≠ [] := List.append_ne_nil_of_right_ne_nil _ htrim_ne
          conv_lhs => rw [hL_split]
          rw [_b9 _ _ hpre_ne hdrop_ne, List.getLast_append_of_ne_nil _ htrim_ne, htrim_last]
          obtain ⟨b, rest, hd_eq⟩ := List.exists_cons_of_ne_nil hdrop_ne
          have hhd_b : (L.drop (L.length - j2)).head hdrop_ne = b := by simp [hd_eq]
          rw [hhd_b, hP2_eq_cons, hd_eq, _c1]
          ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
      have h2 : _a2 (L.take j1 ++ L_trim) = _a2 (L.take (j1 + 1)) ∪ _a2 L_trim := by
        by_cases hj1 : j1 = 0
        . have htake_nil : L.take j1 = [] := by simp [hj1]
          have hP1_sing : L.take (j1 + 1) = [a1] := by rw [hP1_eq_cons, htake_nil, List.nil_append]
          rw [htake_nil, List.nil_append, hP1_sing, _e6, Finset.empty_union]
        . have htake_ne : L.take j1 ≠ [] := by
            intro h; have := congrArg List.length h; simp [Nat.min_eq_left (by omega : j1 <= L.length)] at this; omega
          rw [_b9 _ _ htake_ne htrim_ne, htrim_head, hP1_eq_cons,
            _b9 _ _ htake_ne (List.cons_ne_nil _ _), _e6, List.head_cons]
          ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, or_false]; tauto
      rw [h1, h2]
    unfold _a6
    rw [hpe_eq]
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
def _v0 (c : Fin 3) : Fin 3 :=
  match c with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 0
def _i4 (c1 c2 : Fin 3) : Fin 3 :=
  if c1 ≠ 0 /\ c2 ≠ 0 then 0
  else if c1 ≠ 1 /\ c2 ≠ 1 then 1
  else 2
lemma _t7 (c : Fin 3) : _v0 c ≠ c := by fin_cases c <;> decide
lemma _i9 {c1 c2 : Fin 3} (h : c1 ≠ c2) : _i4 c1 c2 ≠ c1 := by
  fin_cases c1 <;> fin_cases c2 <;> simp [_i4] at h ⊢
lemma _i3 {c1 c2 : Fin 3} (h : c1 ≠ c2) : _i4 c1 c2 ≠ c2 := by
  fin_cases c1 <;> fin_cases c2 <;> simp [_i4] at h ⊢
lemma _e8 {a b c x : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    x = a \/ x = b \/ x = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases x <;> simp at hab hac hbc ⊢
lemma _t9 (f : Fin 3 -> ℕ) {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    f a + f b + f c = ∑ k : Fin 3, f k := by
  rw [Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at hab hac hbc ⊢ <;> omega
def _d2 (start : Pt) (axis : Fin 3) (sgn : ℤ) (len : ℕ) : List Pt :=
  (List.range len).map fun k => _b8 start axis sgn ((k + 1 : ℕ) : ℤ)
lemma _r6 (start : Pt) (axis : Fin 3) (sgn : ℤ) (len : ℕ) :
    (_d2 start axis sgn len).length = len := by
  simp [_d2]
lemma _f1 {start : Pt} {axis : Fin 3} {sgn : ℤ} {len : ℕ} (hpos : 1 <= len) :
    _d2 start axis sgn len ≠ [] := by
  intro h; have := congrArg List.length h; simp [_d2] at this; omega
lemma _g6 {start : Pt} {axis : Fin 3} {sgn : ℤ} {len : ℕ} (hpos : 1 <= len) :
    (_d2 start axis sgn len).head (_f1 hpos) = _b8 start axis sgn 1 := by
  rw [List.head_eq_getElem_zero]; simp [_d2]
lemma _f9 {start : Pt} {axis : Fin 3} {sgn : ℤ} {len : ℕ} (hpos : 1 <= len) :
    (_d2 start axis sgn len).getLast (_f1 hpos) = _b8 start axis sgn (len : ℤ) := by
  rw [List.getLast_eq_getElem]; simp only [_d2, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
  congr 1; omega
lemma _g1 {start : Pt} {axis : Fin 3} {sgn : ℤ} (hsgn : sgn = 1 \/ sgn = -1) (len : ℕ) :
    (_d2 start axis sgn len).Nodup := by
  unfold _d2
  refine List.Nodup.map ?_ List.nodup_range
  intro a b heq
  have := congrFun heq axis
  simp only [_c2] at this
  rcases hsgn with rfl | rfl <;> omega
lemma _h5 {start : Pt} {axis : Fin 3} {sgn : ℤ} (hsgn : sgn = 1 \/ sgn = -1) (len : ℕ) :
    ∀ i (hi : i + 1 < (_d2 start axis sgn len).length),
      Adjacent (_d2 start axis sgn len)[i] (_d2 start axis sgn len)[i + 1] := by
  intro i hi
  simp only [_d2, List.getElem_map, List.getElem_range]
  have hstep : _b8 start axis sgn ((i + 1 + 1 : ℕ) : ℤ) =
      _b8 (_b8 start axis sgn ((i + 1 : ℕ) : ℤ)) axis sgn 1 := by
    rw [_f2]; push_cast; ring_nf
  rw [hstep]
  exact _e4 hsgn
lemma _j5 {start : Pt} {axis : Fin 3} {len : ℕ} {v : Pt}
    (hv : v ∈ _d2 start axis 1 len) :
    (∀ k ≠ axis, v k = start k) /\ start axis + 1 <= v axis /\ v axis <= start axis + len := by
  simp only [_d2, List.mem_map, List.mem_range] at hv
  rcases hv with ⟨k, hk, rfl⟩
  refine ⟨fun j hj => _c0 _ hj _ _, ?_, ?_⟩ <;> (rw [_c2]; omega)
lemma _l6 {start : Pt} {axis : Fin 3} {len : ℕ} {v : Pt}
    (hv : v ∈ _d2 start axis (-1) len) :
    (∀ k ≠ axis, v k = start k) /\ start axis - len <= v axis /\ v axis <= start axis - 1 := by
  simp only [_d2, List.mem_map, List.mem_range] at hv
  rcases hv with ⟨k, hk, rfl⟩
  refine ⟨fun j hj => _c0 _ hj _ _, ?_, ?_⟩ <;> (rw [_c2]; omega)
def _g3 (c : Fin 3) (H : ℤ) (a : Pt) : List Pt :=
  if a c = H then [_b6 c H a, _d0 c H a]
  else [_b6 c H a, _d1 c H a]
def _o5 (c1 c2 d1 : Fin 3) (H1 H2 : ℤ) (P Q a1g a2g : Pt) : List Pt :=
  let f1 := _i4 c1 d1
  let f2 := _i4 c2 d1
  let e1_end : Pt := _a1 (_a1 a1g c1 (H1 + 2)) d1 (P d1 + 2)
  let u1 : Pt := _a1 e1_end f1 (P f1 + 2)
  let O_hi : Pt := fun k => P k + 2
  let w1 : Pt := _a1 O_hi d1 (Q d1 + 2)
  let w2 : Pt := _a1 w1 c2 (Q c2 + 2)
  let O_lo : Pt := fun k => Q k + 2
  let v1 : Pt := _a1 O_lo c2 (H2 + 2)
  let s1 := _d2 e1_end f1 1 (P f1 + 2 - a1g f1).toNat
  let s2 := _d2 u1 c1 1 (P c1 - H1).toNat
  let s3 := _d2 O_hi d1 (-1) (P d1 - Q d1).toNat
  let s4 := _d2 w1 c2 (-1) (P c2 - Q c2).toNat
  let s5 := _d2 w2 f2 (-1) (P f2 - Q f2).toNat
  let s6 := _d2 O_lo c2 1 (H2 - Q c2).toNat
  let s7 := _d2 v1 f2 1 (a2g f2 - (Q f2 + 2) - 1).toNat
  s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7
lemma _h3 {A B : List Pt} (hA : A ≠ []) (hB : B ≠ [])
    (haA : ∀ i (hi : i + 1 < A.length), Adjacent A[i] A[i + 1])
    (haB : ∀ i (hi : i + 1 < B.length), Adjacent B[i] B[i + 1])
    (hjoin : Adjacent (A.getLast hA) (B.head hB)) :
    ∀ i (hi : i + 1 < (A ++ B).length), Adjacent (A ++ B)[i] (A ++ B)[i + 1] := by
  intro i hi
  by_cases h1 : i + 1 < A.length
  . rw [List.getElem_append_left (by omega), List.getElem_append_left h1]; exact haA i h1
  . by_cases h2 : i + 1 = A.length
    . rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have hA' : A[i]'(by omega) = A.getLast hA := by rw [List.getLast_eq_getElem]; congr 1; omega
      have hB' : B[i + 1 - A.length]'(by simp at hi; omega) = B.head hB := by rw [List.head_eq_getElem_zero]; congr 1; omega
      rw [hA', hB']; exact hjoin
    . rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hidx : i + 1 - A.length = i - A.length + 1 := by omega
      simpa [hidx] using haB (i - A.length) (by simp at hi; omega)
set_option maxHeartbeats 600000 in
lemma _t2 {c1 c2 d1 : Fin 3} (hcd1 : c1 ≠ d1) (hcd2 : c2 ≠ d1)
    {H1 H2 : ℤ} {P Q a1g a2g : Pt}
    (ha1_hi : ∀ k : Fin 3, a1g k + 10 <= P k) (ha1_lo : ∀ k : Fin 3, Q k + 14 <= a1g k)
    (ha2_hi : ∀ k : Fin 3, a2g k + 10 <= P k) (ha2_lo : ∀ k : Fin 3, Q k + 14 <= a2g k)
    (hH1_hi : H1 + 4 <= P c1) (hH1_lo : Q c1 + 4 <= H1)
    (hH2_hi : H2 + 4 <= P c2) (hH2_lo : Q c2 + 4 <= H2) :
    let tube := _o5 c1 c2 d1 H1 H2 P Q a1g a2g
    let e1_end := _a1 (_a1 a1g c1 (H1 + 2)) d1 (P d1 + 2)
    let e2_end := _a1 (_a1 a2g c2 (H2 + 2)) d1 (Q d1 + 2)
    let f1 := _i4 c1 d1
    let f2 := _i4 c2 d1
    ∃ (ht_ne : tube ≠ []),
      tube.Nodup ∧
      (∀ i (hi : i + 1 < tube.length), Adjacent tube[i] tube[i + 1]) ∧
      Adjacent e1_end (tube.head ht_ne) ∧
      Adjacent (tube.getLast ht_ne) e2_end ∧
      (∀ v ∈ tube,
        (v c1 = H1 + 2 /\ v d1 = P d1 + 2 /\ a1g f1 < v f1) ∨
        (v d1 = P d1 + 2 /\ v f1 = P f1 + 2 /\ H1 + 2 < v c1) ∨
        (v c2 = P c2 + 2 /\ v f2 = P f2 + 2 /\ Q d1 + 2 <= v d1 /\ v d1 < P d1 + 2) ∨
        (v d1 = Q d1 + 2 /\ v f2 = P f2 + 2 /\ Q c2 + 2 <= v c2 /\ v c2 < P c2 + 2) ∨
        (v d1 = Q d1 + 2 /\ v c2 = Q c2 + 2 /\ Q f2 + 2 <= v f2 /\ v f2 < P f2 + 2) ∨
        (v d1 = Q d1 + 2 /\ v f2 = Q f2 + 2 /\ Q c2 + 2 < v c2 /\ v c2 <= H2 + 2) ∨
        (v c2 = H2 + 2 /\ v d1 = Q d1 + 2 /\ Q f2 + 2 < v f2 /\ v f2 < a2g f2)) ∧
      tube.length <= 3 * ∑ k : Fin 3, (P k - Q k).toNat + 30 := by
  intro tube e1_end e2_end f1 f2
  have hf1_c1 : f1 ≠ c1 := _i9 hcd1
  have hf1_d1 : f1 ≠ d1 := _i3 hcd1
  have hf2_c2 : f2 ≠ c2 := _i9 hcd2
  have hf2_d1 : f2 ≠ d1 := _i3 hcd2
  let u1 : Pt := _a1 e1_end f1 (P f1 + 2)
  let O_hi : Pt := fun k => P k + 2
  let w1 : Pt := _a1 O_hi d1 (Q d1 + 2)
  let w2 : Pt := _a1 w1 c2 (Q c2 + 2)
  let O_lo : Pt := fun k => Q k + 2
  let v1 : Pt := _a1 O_lo c2 (H2 + 2)
  let l1 := (P f1 + 2 - a1g f1).toNat
  let l2 := (P c1 - H1).toNat
  let l3 := (P d1 - Q d1).toNat
  let l4 := (P c2 - Q c2).toNat
  let l5 := (P f2 - Q f2).toNat
  let l6 := (H2 - Q c2).toNat
  let l7 := (a2g f2 - (Q f2 + 2) - 1).toNat
  let s1 := _d2 e1_end f1 1 l1
  let s2 := _d2 u1 c1 1 l2
  let s3 := _d2 O_hi d1 (-1) l3
  let s4 := _d2 w1 c2 (-1) l4
  let s5 := _d2 w2 f2 (-1) l5
  let s6 := _d2 O_lo c2 1 l6
  let s7 := _d2 v1 f2 1 l7
  have hPQ : ∀ k : Fin 3, Q k + 24 <= P k := fun k => by have := ha1_hi k; have := ha1_lo k; omega
  have hl1 : 1 <= l1 := by dsimp only [l1]; have := ha1_hi f1; omega
  have hl2 : 1 <= l2 := by dsimp only [l2]; omega
  have hl3 : 1 <= l3 := by dsimp only [l3]; have := hPQ d1; omega
  have hl4 : 1 <= l4 := by dsimp only [l4]; have := hPQ c2; omega
  have hl5 : 1 <= l5 := by dsimp only [l5]; have := hPQ f2; omega
  have hl6 : 1 <= l6 := by dsimp only [l6]; omega
  have hl7 : 1 <= l7 := by dsimp only [l7]; have := ha2_lo f2; omega
  have hne1 : s1 ≠ [] := _f1 hl1
  have hne2 : s2 ≠ [] := _f1 hl2
  have hne3 : s3 ≠ [] := _f1 hl3
  have hne4 : s4 ≠ [] := _f1 hl4
  have hne5 : s5 ≠ [] := _f1 hl5
  have hne6 : s6 ≠ [] := _f1 hl6
  have hne7 : s7 ≠ [] := _f1 hl7
  have he1_c1 : e1_end c1 = H1 + 2 := by simp [e1_end, _a3 _ hcd1]
  have he1_d1 : e1_end d1 = P d1 + 2 := by simp [e1_end]
  have he1_f1 : e1_end f1 = a1g f1 := by simp [e1_end, _a3 _ hf1_d1, _a3 _ hf1_c1]
  have hu1_c1 : u1 c1 = H1 + 2 := by simp [u1, _a3 _ hf1_c1.symm, he1_c1]
  have hu1_d1 : u1 d1 = P d1 + 2 := by simp [u1, _a3 _ hf1_d1.symm, he1_d1]
  have hu1_f1 : u1 f1 = P f1 + 2 := by simp [u1]
  have hw1_d1 : w1 d1 = Q d1 + 2 := by simp [w1]
  have hw1_c2 : w1 c2 = P c2 + 2 := by simp [w1, O_hi, _a3 _ hcd2]
  have hw1_f2 : w1 f2 = P f2 + 2 := by simp [w1, O_hi, _a3 _ hf2_d1]
  have hw2_d1 : w2 d1 = Q d1 + 2 := by simp [w2, _a3 _ hcd2.symm, hw1_d1]
  have hw2_c2 : w2 c2 = Q c2 + 2 := by simp [w2]
  have hw2_f2 : w2 f2 = P f2 + 2 := by simp [w2, _a3 _ hf2_c2, hw1_f2]
  have hv1_d1 : v1 d1 = Q d1 + 2 := by simp [v1, O_lo, _a3 _ hcd2.symm]
  have hv1_c2 : v1 c2 = H2 + 2 := by simp [v1]
  have hv1_f2 : v1 f2 = Q f2 + 2 := by simp [v1, O_lo, _a3 _ hf2_c2]
  have hlast1 : s1.getLast hne1 = u1 := by
    rw [_f9 hl1]; ext k
    rcases _e8 hcd1 hf1_c1.symm hf1_d1.symm (x := k) with rfl | rfl | rfl
    . rw [_c0 _ hf1_c1.symm, he1_c1, hu1_c1]
    . rw [_c0 _ hf1_d1.symm, he1_d1, hu1_d1]
    . rw [_c2, he1_f1, hu1_f1]; dsimp only [l1]; have := ha1_hi f1; omega
  have hlast2 : s2.getLast hne2 = O_hi := by
    rw [_f9 hl2]; ext k
    rcases _e8 hcd1 hf1_c1.symm hf1_d1.symm (x := k) with rfl | rfl | rfl
    . rw [_c2, hu1_c1]; dsimp only [O_hi, l2]; omega
    . rw [_c0 _ hcd1.symm, hu1_d1]
    . rw [_c0 _ hf1_c1, hu1_f1]
  have hlast3 : s3.getLast hne3 = w1 := by
    rw [_f9 hl3]; ext k
    rcases _e8 hcd2 hf2_c2.symm hf2_d1.symm (x := k) with rfl | rfl | rfl
    . rw [_c0 _ hcd2, hw1_c2]
    . rw [_c2, hw1_d1]; dsimp only [O_hi, l3]; have := hPQ k; omega
    . rw [_c0 _ hf2_d1, hw1_f2]
  have hlast4 : s4.getLast hne4 = w2 := by
    rw [_f9 hl4]; ext k
    rcases _e8 hcd2 hf2_c2.symm hf2_d1.symm (x := k) with rfl | rfl | rfl
    . rw [_c2, hw1_c2, hw2_c2]; dsimp only [l4]; have := hPQ k; omega
    . rw [_c0 _ hcd2.symm, hw1_d1, hw2_d1]
    . rw [_c0 _ hf2_c2, hw1_f2, hw2_f2]
  have hlast5 : s5.getLast hne5 = O_lo := by
    rw [_f9 hl5]; ext k
    rcases _e8 hcd2 hf2_c2.symm hf2_d1.symm (x := k) with rfl | rfl | rfl
    . rw [_c0 _ hf2_c2.symm, hw2_c2]
    . rw [_c0 _ hf2_d1.symm, hw2_d1]
    . rw [_c2, hw2_f2]; dsimp only [O_lo, l5]; have := hPQ f2; omega
  have hlast6 : s6.getLast hne6 = v1 := by
    rw [_f9 hl6]; ext k
    rcases _e8 hcd2 hf2_c2.symm hf2_d1.symm (x := k) with rfl | rfl | rfl
    . rw [_c2, hv1_c2]; dsimp only [O_lo, l6]; omega
    . rw [_c0 _ hcd2.symm, hv1_d1]
    . rw [_c0 _ hf2_c2, hv1_f2]
  have hlast7_adj : Adjacent (s7.getLast hne7) e2_end := by
    rw [_f9 hl7]
    have he2_eq : e2_end = _b8 (_b8 v1 f2 1 (l7 : ℤ)) f2 1 1 := by
      rw [_f2]; ext k
      rcases _e8 hcd2 hf2_c2.symm hf2_d1.symm (x := k) with rfl | rfl | rfl
      . rw [_c0 _ hf2_c2.symm, hv1_c2]; simp [e2_end, _a3 _ hcd2]
      . rw [_c0 _ hf2_d1.symm, hv1_d1]; simp [e2_end]
      . rw [_c2, hv1_f2]; simp only [e2_end, _a3 _ hf2_d1, _a3 _ hf2_c2]
        dsimp only [l7]; have := ha2_lo f2; omega
    rw [he2_eq]; exact _e4 (Or.inl rfl)
  have hm1 : ∀ v ∈ s1, v c1 = H1 + 2 /\ v d1 = P d1 + 2 /\ a1g f1 < v f1 /\ v f1 <= P f1 + 2 := by
    intro v hv; rcases _j5 hv with ⟨ho, hlo, hhi⟩
    have := ha1_hi f1
    exact ⟨by rw [ho c1 hf1_c1.symm, he1_c1], by rw [ho d1 hf1_d1.symm, he1_d1],
           by rw [he1_f1] at hlo; omega, by rw [he1_f1] at hhi; dsimp only [l1] at hhi; omega⟩
  have hm2 : ∀ v ∈ s2, v d1 = P d1 + 2 /\ v f1 = P f1 + 2 /\ H1 + 2 < v c1 /\ v c1 <= P c1 + 2 := by
    intro v hv; rcases _j5 hv with ⟨ho, hlo, hhi⟩
    exact ⟨by rw [ho d1 hcd1.symm, hu1_d1], by rw [ho f1 hf1_c1, hu1_f1],
           by rw [hu1_c1] at hlo; omega, by rw [hu1_c1] at hhi; dsimp only [l2] at hhi; omega⟩
  have hm3 : ∀ v ∈ s3, v c2 = P c2 + 2 /\ v f2 = P f2 + 2 /\ Q d1 + 2 <= v d1 /\ v d1 < P d1 + 2 := by
    intro v hv; rcases _l6 hv with ⟨ho, hlo, hhi⟩
    have := hPQ d1
    exact ⟨by rw [ho c2 hcd2], by rw [ho f2 hf2_d1],
           by dsimp only [O_hi, l3] at hlo; omega, by dsimp only [O_hi] at hhi; omega⟩
  have hm4 : ∀ v ∈ s4, v d1 = Q d1 + 2 /\ v f2 = P f2 + 2 /\ Q c2 + 2 <= v c2 /\ v c2 < P c2 + 2 := by
    intro v hv; rcases _l6 hv with ⟨ho, hlo, hhi⟩
    have := hPQ c2
    exact ⟨by rw [ho d1 hcd2.symm, hw1_d1], by rw [ho f2 hf2_c2, hw1_f2],
           by rw [hw1_c2] at hlo; dsimp only [l4] at hlo; omega, by rw [hw1_c2] at hhi; omega⟩
  have hm5 : ∀ v ∈ s5, v d1 = Q d1 + 2 /\ v c2 = Q c2 + 2 /\ Q f2 + 2 <= v f2 /\ v f2 < P f2 + 2 := by
    intro v hv; rcases _l6 hv with ⟨ho, hlo, hhi⟩
    have := hPQ f2
    exact ⟨by rw [ho d1 hf2_d1.symm, hw2_d1], by rw [ho c2 hf2_c2.symm, hw2_c2],
           by rw [hw2_f2] at hlo; dsimp only [l5] at hlo; omega, by rw [hw2_f2] at hhi; omega⟩
  have hm6 : ∀ v ∈ s6, v d1 = Q d1 + 2 /\ v f2 = Q f2 + 2 /\ Q c2 + 2 < v c2 /\ v c2 <= H2 + 2 := by
    intro v hv; rcases _j5 hv with ⟨ho, hlo, hhi⟩
    exact ⟨by rw [ho d1 hcd2.symm], by rw [ho f2 hf2_c2],
           by dsimp only [O_lo] at hlo; omega, by dsimp only [O_lo, l6] at hhi; omega⟩
  have hm7 : ∀ v ∈ s7, v c2 = H2 + 2 /\ v d1 = Q d1 + 2 /\ Q f2 + 2 < v f2 /\ v f2 < a2g f2 := by
    intro v hv; rcases _j5 hv with ⟨ho, hlo, hhi⟩
    have := ha2_lo f2
    exact ⟨by rw [ho c2 hf2_c2.symm, hv1_c2], by rw [ho d1 hf2_d1.symm, hv1_d1],
           by rw [hv1_f2] at hlo; omega, by rw [hv1_f2] at hhi; dsimp only [l7] at hhi; omega⟩
  have hnd67 : (s6 ++ s7).Nodup := List.nodup_append.mpr ⟨_g1 (Or.inl rfl) _,
    _g1 (Or.inl rfl) _, fun a ha b hb heq => by
      have h6 := hm6 a ha; have h7 := hm7 b hb; subst heq; omega⟩
  have hnd57 : (s5 ++ (s6 ++ s7)).Nodup := List.nodup_append.mpr ⟨_g1 (Or.inr rfl) _, hnd67,
    fun a ha b hb heq => by
      subst heq; have h5 := hm5 a ha
      rcases List.mem_append.mp hb with hb6 | hb7
      . have := hm6 a hb6; omega
      . have := hm7 a hb7; omega⟩
  have hnd47 : (s4 ++ (s5 ++ (s6 ++ s7))).Nodup := List.nodup_append.mpr ⟨_g1 (Or.inr rfl) _, hnd57,
    fun a ha b hb heq => by
      subst heq; have h4 := hm4 a ha
      rcases List.mem_append.mp hb with hb5 | hb67
      . have := hm5 a hb5; omega
      . rcases List.mem_append.mp hb67 with hb6 | hb7
        . have := hm6 a hb6; have := hPQ f2; omega
        . have := hm7 a hb7; have := ha2_hi f2; omega⟩
  have hnd37 : (s3 ++ (s4 ++ (s5 ++ (s6 ++ s7)))).Nodup := List.nodup_append.mpr ⟨_g1 (Or.inr rfl) _, hnd47,
    fun a ha b hb heq => by
      subst heq; have h3 := hm3 a ha
      rcases List.mem_append.mp hb with hb4 | hb57
      . have := hm4 a hb4; omega
      . rcases List.mem_append.mp hb57 with hb5 | hb67
        . have := hm5 a hb5; have := hPQ c2; omega
        . rcases List.mem_append.mp hb67 with hb6 | hb7
          . have := hm6 a hb6; omega
          . have := hm7 a hb7; omega⟩
  have hnd27 : (s2 ++ (s3 ++ (s4 ++ (s5 ++ (s6 ++ s7))))).Nodup := List.nodup_append.mpr ⟨_g1 (Or.inl rfl) _, hnd37,
    fun a ha b hb heq => by
      subst heq; have h2 := hm2 a ha; have := hPQ d1
      rcases List.mem_append.mp hb with hb3 | hb47
      . have := hm3 a hb3; omega
      . rcases List.mem_append.mp hb47 with hb4 | hb57
        . have := hm4 a hb4; omega
        . rcases List.mem_append.mp hb57 with hb5 | hb67
          . have := hm5 a hb5; omega
          . rcases List.mem_append.mp hb67 with hb6 | hb7
            . have := hm6 a hb6; omega
            . have := hm7 a hb7; omega⟩
  have hnd17 : (s1 ++ (s2 ++ (s3 ++ (s4 ++ (s5 ++ (s6 ++ s7)))))).Nodup := List.nodup_append.mpr
    ⟨_g1 (Or.inl rfl) _, hnd27, fun a ha b hb heq => by
      subst heq; have h1 := hm1 a ha; have := hPQ d1
      rcases List.mem_append.mp hb with hb2 | hb37
      . have := hm2 a hb2; omega
      . rcases List.mem_append.mp hb37 with hb3 | hb47
        . have := hm3 a hb3; omega
        . rcases List.mem_append.mp hb47 with hb4 | hb57
          . have := hm4 a hb4; omega
          . rcases List.mem_append.mp hb57 with hb5 | hb67
            . have := hm5 a hb5; omega
            . rcases List.mem_append.mp hb67 with hb6 | hb7
              . have := hm6 a hb6; omega
              . have := hm7 a hb7; omega⟩
  have htube_eq : tube = s1 ++ (s2 ++ (s3 ++ (s4 ++ (s5 ++ (s6 ++ s7))))) := by
    simp [tube, _o5, s1, s2, s3, s4, s5, s6, s7, l1, l2, l3, l4, l5, l6, l7, u1, O_hi, w1, w2, O_lo, v1, e1_end, f1, f2, List.append_assoc]
  have ht_ne : tube ≠ [] := by rw [htube_eq]; exact List.append_ne_nil_of_left_ne_nil hne1 _
  have hadj67 := _h3 hne6 hne7 (_h5 (Or.inl rfl) _) (_h5 (Or.inl rfl) _)
    (by rw [hlast6, _g6 hl7]; exact _e4 (Or.inl rfl))
  have hadj57 := _h3 hne5 (List.append_ne_nil_of_left_ne_nil hne6 _) (_h5 (Or.inr rfl) _) hadj67
    (by rw [hlast5, List.head_append_of_ne_nil hne6, _g6 hl6]; exact _e4 (Or.inl rfl))
  have hadj47 := _h3 hne4 (List.append_ne_nil_of_left_ne_nil hne5 _) (_h5 (Or.inr rfl) _) hadj57
    (by rw [hlast4, List.head_append_of_ne_nil hne5, _g6 hl5]; exact _e4 (Or.inr rfl))
  have hadj37 := _h3 hne3 (List.append_ne_nil_of_left_ne_nil hne4 _) (_h5 (Or.inr rfl) _) hadj47
    (by rw [hlast3, List.head_append_of_ne_nil hne4, _g6 hl4]; exact _e4 (Or.inr rfl))
  have hadj27 := _h3 hne2 (List.append_ne_nil_of_left_ne_nil hne3 _) (_h5 (Or.inl rfl) _) hadj37
    (by rw [hlast2, List.head_append_of_ne_nil hne3, _g6 hl3]; exact _e4 (Or.inr rfl))
  have hadj17 := _h3 hne1 (List.append_ne_nil_of_left_ne_nil hne2 _) (_h5 (Or.inl rfl) _) hadj27
    (by rw [hlast1, List.head_append_of_ne_nil hne2, _g6 hl2]; exact _e4 (Or.inl rfl))
  refine ⟨ht_ne, by rw [htube_eq]; exact hnd17, by simpa only [htube_eq] using hadj17, ?_, ?_, ?_, ?_⟩
  . have hhd : tube.head ht_ne = s1.head hne1 := by
      simp only [htube_eq, List.head_append_of_ne_nil hne1]
    rw [hhd, _g6 hl1]; exact _e4 (Or.inl rfl)
  . have hlt : tube.getLast ht_ne = s7.getLast hne7 := by
      simp only [htube_eq]
      repeat rw [List.getLast_append_of_ne_nil _ (by simp [hne7])]
    rw [hlt]; exact hlast7_adj
  . intro v hv
    rw [htube_eq] at hv
    simp only [List.mem_append] at hv
    rcases hv with h | h | h | h | h | h | h
    . left; exact ⟨(hm1 v h).1, (hm1 v h).2.1, (hm1 v h).2.2.1⟩
    . right; left; exact ⟨(hm2 v h).1, (hm2 v h).2.1, (hm2 v h).2.2.1⟩
    . right; right; left; exact hm3 v h
    . right; right; right; left; exact hm4 v h
    . right; right; right; right; left; exact hm5 v h
    . right; right; right; right; right; left; exact hm6 v h
    . right; right; right; right; right; right; exact hm7 v h
  .
    have hsum_ge : ∀ a : Fin 3, (P a - Q a).toNat <= ∑ k : Fin 3, (P k - Q k).toNat := fun a =>
      Finset.single_le_sum (f := fun k => (P k - Q k).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    have h1 : l1 <= (P f1 - Q f1).toNat := by dsimp only [l1]; have := ha1_lo f1; have := ha1_hi f1; omega
    have h2 : l2 <= (P c1 - Q c1).toNat := by dsimp only [l2]; omega
    have h6 : l6 <= (P c2 - Q c2).toNat := by dsimp only [l6]; omega
    have h7 : l7 <= (P f2 - Q f2).toNat := by dsimp only [l7]; have := ha2_hi f2; have := ha2_lo f2; omega
    have h3 : l3 <= (P d1 - Q d1).toNat := le_rfl
    have h4 : l4 <= (P c2 - Q c2).toNat := le_rfl
    have h5 : l5 <= (P f2 - Q f2).toNat := le_rfl
    have hsum3 : (P d1 - Q d1).toNat + (P c2 - Q c2).toNat + (P f2 - Q f2).toNat =
        ∑ k : Fin 3, (P k - Q k).toNat :=
      _t9 (fun k => (P k - Q k).toNat) hcd2.symm hf2_d1.symm hf2_c2.symm
    have hsum1 : (P d1 - Q d1).toNat + (P c1 - Q c1).toNat + (P f1 - Q f1).toNat =
        ∑ k : Fin 3, (P k - Q k).toNat :=
      _t9 (fun k => (P k - Q k).toNat) hcd1.symm hf1_d1.symm hf1_c1.symm
    have hlen : tube.length = l1 + l2 + l3 + l4 + l5 + l6 + l7 := by
      rw [htube_eq]; simp [s1, s2, s3, s4, s5, s6, s7, _r6]; ring
    omega
structure StageMeta where
  isShortcut : Bool
  closeLast : Pt
  closeHead : Pt
  inserted : List (Fin 3 × ℤ)
  c1 : Fin 3
  c2 : Fin 3
  d1 : Fin 3
  H1 : ℤ
  H2 : ℤ
  P : Pt
  Q : Pt
  a1g : Pt
  a2g : Pt
  a1_trim : Pt
  ds1 : List (Fin 6)
  a2_trim : Pt
  ds2 : List (Fin 6)
noncomputable def _e0 (m : StageMeta) (G : Finset Pt × Finset (Sym2 Pt)) :
    Finset Pt × Finset (Sym2 Pt) :=
  let G0 := (G.1, G.2.erase s(m.closeLast, m.closeHead))
  let G_gap :=
    if m.isShortcut then
      _f4 (_a0 m.c1 m.H1 m.a1g) G0
    else
      let tube := _o5 m.c1 m.c2 m.d1 m.H1 m.H2 m.P m.Q m.a1g m.a2g
      let G1 := _f4 tube.toFinset G0
      let s2 := _b6 m.c2 m.H2 m.a2g
      let steps2 := (m.a2g m.d1 - (m.Q m.d1 + 2)).toNat
      let G2 := _h4 m.c2 m.d1 m.H2 s2 (-1) steps2 G1
      let G3 := _f4 (_g3 m.c2 m.H2 m.a2g).toFinset G2
      let s1 := _b6 m.c1 m.H1 m.a1g
      let steps1 := (m.P m.d1 + 2 - m.a1g m.d1).toNat
      let G4 := _h4 m.c1 m.d1 m.H1 s1 1 steps1 G3
      _f4 (_g3 m.c1 m.H1 m.a1g).toFinset G4
  let G_trim := m.inserted.reverse.foldl (fun G' p => _i2 p.1 p.2 G') G_gap
  _n3 m.a1_trim m.ds1 m.a2_trim m.ds2 G_trim
structure StageResult (L0 : List Pt) (ev0 : Option (Sym2 Pt)) (s B_box D_ends : ℕ) where
  L_out : List Pt
  ev_out : Option (Sym2 Pt)
  smeta : StageMeta
  mapPt : Pt -> Pt
  valid : ValidPath L_out ev_out
  hne_out : L_out ≠ []
  len_ge : 3 <= L_out.length
  close_adj : Adjacent (L_out.getLast hne_out) (L_out.head hne_out)
  ev_out_eq : ev_out = ev0.map (Sym2.map mapPt)
  ev_out_mem : ∀ u v : Pt, ev0 = some s(u, v) -> s(u, v) ∈ _a2 L0 →
    s(mapPt u, mapPt v) ∈ _a2 L_out
  len_lower : L0.length <= L_out.length + 2 * s ^ 3
  len_upper : L_out.length <= L0.length + 200000 * (L0.length / s) + 12 * D_ends + 30 * s ^ 3 + 30 * s + 700
  ordAdj_bound : _d7 L0.toFinset + 2 * L_out.length ≤
    _d7 L_out.toFinset + 2 * L0.length + 140000 * (L0.length / s) + 24 * s ^ 3
  mapPt_shift_le : ∀ x : Pt, ∀ k : Fin 3, x k <= mapPt x k /\ mapPt x k <= x k + 24
  meta_inserted_len : smeta.inserted.length <= 8
  meta_close_head : smeta.closeHead = L_out.head hne_out
  meta_ds1_len : smeta.ds1.length <= s ^ 3
  meta_ds2_len : smeta.ds2.length <= s ^ 3
  meta_ints_bound :
    (∀ k : Fin 3, |smeta.closeLast k| <= (B_box : ℤ) + (s : ℤ) + 60 ∧
                  |smeta.closeHead k| <= (B_box : ℤ) + (s : ℤ) + 60 ∧
                  |smeta.P k| <= (B_box : ℤ) + (s : ℤ) + 60 ∧
                  |smeta.Q k| <= (B_box : ℤ) + (s : ℤ) + 60 ∧
                  |smeta.a1g k| <= (B_box : ℤ) + (s : ℤ) + 60 ∧
                  |smeta.a2g k| <= (B_box : ℤ) + (s : ℤ) + 60 ∧
                  |smeta.a1_trim k| <= (B_box : ℤ) + (s : ℤ) + 60 ∧
                  |smeta.a2_trim k| <= (B_box : ℤ) + (s : ℤ) + 60) ∧
    |smeta.H1| <= (B_box : ℤ) + (s : ℤ) + 60 ∧
    |smeta.H2| <= (B_box : ℤ) + (s : ℤ) + 60 ∧
    (∀ pl ∈ smeta.inserted, |pl.2| <= (B_box : ℤ) + (s : ℤ) + 60)
  undo_eq : _e0 smeta
    (L_out.toFinset, insert s(L_out.getLast hne_out, L_out.head hne_out) (_a6 L_out)) =
    (L0.toFinset, _a6 L0)
private structure TrimConnectResult (L_trim : List Pt) (ev0 : Option (Sym2 Pt))
    (s B_box D_trim B_sep : ℕ) where
  L_out : List Pt
  ev_out : Option (Sym2 Pt)
  isShortcut : Bool
  inserted : List (Fin 3 × ℤ)
  c1 : Fin 3
  c2 : Fin 3
  d1 : Fin 3
  H1 : ℤ
  H2 : ℤ
  P : Pt
  Q : Pt
  a1g : Pt
  a2g : Pt
  mapPt : Pt -> Pt
  valid : ValidPath L_out ev_out
  hne_out : L_out ≠ []
  len_ge : 3 <= L_out.length
  close_adj : Adjacent (L_out.getLast hne_out) (L_out.head hne_out)
  ev_out_eq : ev_out = ev0.map (Sym2.map mapPt)
  ev_out_mem : ∀ u v : Pt, ev0 = some s(u, v) -> s(u, v) ∈ _a2 L_trim →
    s(mapPt u, mapPt v) ∈ _a2 L_out
  len_lower : L_trim.length <= L_out.length
  len_upper : L_out.length <= L_trim.length + 200000 * B_sep + 12 * D_trim + 30 * s + 700
  ordAdj_bound : _d7 L_trim.toFinset + 2 * (L_out.length - L_trim.length) ≤
    _d7 L_out.toFinset + 140000 * B_sep
  mapPt_shift_le : ∀ x : Pt, ∀ k : Fin 3, x k <= mapPt x k /\ mapPt x k <= x k + 24
  inserted_len : inserted.length <= 8
  ints_bound :
    (∀ k : Fin 3, |(L_out.getLast hne_out) k| <= (B_box : ℤ) + (s : ℤ) + 60 ∧
                  |(L_out.head hne_out) k| <= (B_box : ℤ) + (s : ℤ) + 60 ∧
                  |P k| <= (B_box : ℤ) + (s : ℤ) + 60 ∧
                  |Q k| <= (B_box : ℤ) + (s : ℤ) + 60 ∧
                  |a1g k| <= (B_box : ℤ) + (s : ℤ) + 60 ∧
                  |a2g k| <= (B_box : ℤ) + (s : ℤ) + 60) ∧
    |H1| <= (B_box : ℤ) + (s : ℤ) + 60 ∧
    |H2| <= (B_box : ℤ) + (s : ℤ) + 60 ∧
    (∀ pl ∈ inserted, |pl.2| <= (B_box : ℤ) + (s : ℤ) + 60)
  undo_trim : ∀ (a1_trim a2_trim : Pt) (ds1 ds2 : List (Fin 6)),
    let m : StageMeta :=
      ⟨isShortcut, L_out.getLast hne_out, L_out.head hne_out, inserted,
       c1, c2, d1, H1, H2, P, Q, a1g, a2g, a1_trim, ds1, a2_trim, ds2⟩
    let G0 := (L_out.toFinset, (insert s(L_out.getLast hne_out, L_out.head hne_out) (_a6 L_out)).erase s(m.closeLast, m.closeHead))
    let G_gap :=
      if m.isShortcut then _f4 (_a0 m.c1 m.H1 m.a1g) G0
      else
        let tube := _o5 m.c1 m.c2 m.d1 m.H1 m.H2 m.P m.Q m.a1g m.a2g
        let G1 := _f4 tube.toFinset G0
        let s2 := _b6 m.c2 m.H2 m.a2g
        let steps2 := (m.a2g m.d1 - (m.Q m.d1 + 2)).toNat
        let G2 := _h4 m.c2 m.d1 m.H2 s2 (-1) steps2 G1
        let G3 := _f4 (_g3 m.c2 m.H2 m.a2g).toFinset G2
        let s1 := _b6 m.c1 m.H1 m.a1g
        let steps1 := (m.P m.d1 + 2 - m.a1g m.d1).toNat
        let G4 := _h4 m.c1 m.d1 m.H1 s1 1 steps1 G3
        _f4 (_g3 m.c1 m.H1 m.a1g).toFinset G4
    m.inserted.reverse.foldl (fun G' p => _i2 p.1 p.2 G') G_gap =
      (L_trim.toFinset, _a6 L_trim)
private lemma _p1 {c : Fin 3} {H : ℤ} {a : Pt} {L : List Pt}
    (ha : a c = H \/ a c = H + 4) (hemp : _d3 c H a L) :
    let seg := _g3 c H a
    ∃ (hne : seg ≠ []),
      seg.length = 2 ∧
      seg.Nodup ∧
      seg.head hne = _b6 c H a ∧
      Adjacent (seg.getLast hne) a ∧
      (∀ i (hi : i + 1 < seg.length), Adjacent seg[i] seg[i + 1]) ∧
      (∀ v ∈ seg, v ∈ _a0 c H a) ∧
      (∀ v ∈ seg, v ∉ L) := by
  intro seg
  rcases ha with ha0 | ha4
  . have hseg : seg = [_b6 c H a, _d0 c H a] := by simp [seg, _g3, ha0]
    have hne : seg ≠ [] := by rw [hseg]; exact List.cons_ne_nil _ _
    refine ⟨hne, by simp [hseg], ?_, by simp [hseg], ?_, ?_, ?_, ?_⟩
    . rw [hseg]; simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true, List.not_mem_nil, not_false_eq_true]
      exact fun heq => by have := congrFun heq c; simp [_b6, _d0] at this
    . simp only [hseg, List.getLast_cons_cons, List.getLast_singleton]
      have ha_eq : _e1 c H a = a := by unfold _e1; rw [← ha0, _c7]
      have h1 := _l0 c H a
      rw [ha_eq] at h1; exact _a4 h1
    . intro i hi
      dsimp only [seg] at hi ⊢; simp only [_g3, ha0, ↓reduceIte] at hi ⊢
      cases i with
      | zero => exact _a4 (_h2 c H a)
      | succ i' => simp at hi
    . intro v hv; rw [hseg] at hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> simp [_a0]
    . intro v hv; rw [hseg] at hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      . exact hemp.2.1
      . exact hemp.1
  . have hne0 : ¬ a c = H := by omega
    have hseg : seg = [_b6 c H a, _d1 c H a] := by simp [seg, _g3, hne0]
    have hne : seg ≠ [] := by rw [hseg]; exact List.cons_ne_nil _ _
    refine ⟨hne, by simp [hseg], ?_, by simp [hseg], ?_, ?_, ?_, ?_⟩
    . rw [hseg]; simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true, List.not_mem_nil, not_false_eq_true]
      exact fun heq => by have := congrFun heq c; simp [_b6, _d1] at this
    . simp only [hseg, List.getLast_cons_cons, List.getLast_singleton]
      have ha_eq : _g8 c H a = a := by unfold _g8; rw [← ha4, _c7]
      have h1 := _k9 c H a
      rw [ha_eq] at h1; exact h1
    . intro i hi
      dsimp only [seg] at hi ⊢; simp only [_g3, hne0, ↓reduceIte] at hi ⊢
      cases i with
      | zero => exact _h1 c H a
      | succ i' => simp at hi
    . intro v hv; rw [hseg] at hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> simp [_a0]
    . intro v hv; rw [hseg] at hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      . exact hemp.2.1
      . exact hemp.2.2
private lemma _q8 {L_trim : List Pt} {ev0 : Option (Sym2 Pt)}
    {s B_box D_trim B_sep : ℕ}
    (hv : ValidPath L_trim ev0) (hne : L_trim ≠ [])
    (c1 : Fin 3) (h1 : ℤ) (hsep1 : _d6 c1 h1 L_trim.toFinset <= B_sep)
    (ha1_c : L_trim.head hne c1 = h1 \/ L_trim.head hne c1 = h1 + 1)
    (ha2_c : L_trim.getLast hne c1 = h1 \/ L_trim.getLast hne c1 = h1 + 1)
    (hsame_col : ∀ k ≠ c1, L_trim.head hne k = L_trim.getLast hne k)
    (hnc1 : s(_e1 c1 h1 (L_trim.head hne), _a1 (_e1 c1 h1 (L_trim.head hne)) c1 (h1 + 1)) ∉ _a6 L_trim)
    (hbox : ∀ k : Fin 3, |L_trim.head hne k| <= (B_box : ℤ) /\ |L_trim.getLast hne k| <= (B_box : ℤ)) :
    Nonempty (TrimConnectResult L_trim ev0 s B_box D_trim B_sep) := by
  let a1 := L_trim.head hne
  let a2 := L_trim.getLast hne
  have ha12_ne : a1 ≠ a2 := by
    dsimp only [a1, a2]
    rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]
    intro heq
    have := (List.Nodup.getElem_inj_iff hv.nodup).mp heq
    have := hv.len_ge; omega
  have ha_opp : (a1 c1 = h1 /\ a2 c1 = h1 + 1) \/ (a1 c1 = h1 + 1 /\ a2 c1 = h1) := by
    rcases ha1_c with h1' | h1' <;> rcases ha2_c with h2' | h2'
    . exfalso; apply ha12_ne; ext k
      by_cases hk : k = c1
      . subst k; dsimp only [a1, a2]; omega
      . exact hsame_col k hk
    . exact Or.inl ⟨h1', h2'⟩
    . exact Or.inr ⟨h1', h2'⟩
    . exfalso; apply ha12_ne; ext k
      by_cases hk : k = c1
      . subst k; dsimp only [a1, a2]; omega
      . exact hsame_col k hk
  let L_gap := _a5 c1 h1 L_trim
  let ev_gap := ev0.map (Sym2.map (_c3 c1 h1))
  have hv_gap : ValidPath L_gap ev_gap := _o8 hv
  have hne_gap : L_gap ≠ [] := _f3 hne
  let a1g := L_gap.head hne_gap
  let a2g := L_gap.getLast hne_gap
  have ha1g_eq : a1g = _c3 c1 h1 a1 := _j1 hne
  have ha2g_eq : a2g = _c3 c1 h1 a2 := _o2 hne
  have hemp : _d3 c1 h1 a1g L_gap := by
    have hemp1 := _h9 hnc1
    have hsame_sc : ∀ r : ℤ, _a1 a1g c1 r = _a1 a1 c1 r := by
      intro r; ext k
      by_cases hk : k = c1
      . subst k; simp
      . simp [_a3 _ hk, ha1g_eq, _b0 c1 h1 _ hk]
    unfold _d3 _d0 _b6 _d1 at hemp1 ⊢
    simpa [hsame_sc] using hemp1
  have hcol_a2g : ∀ r : ℤ, _a1 a2g c1 r = _a1 a1g c1 r := by
    intro r; ext k
    by_cases hk : k = c1
    . subst k; simp
    . simp only [_a3 _ hk, ha1g_eq, ha2g_eq, _b0 c1 h1 _ hk]
      exact (hsame_col k hk).symm
  let sc : List Pt := if a1 c1 = h1 then [_d1 c1 h1 a1g, _b6 c1 h1 a1g, _d0 c1 h1 a1g]
                      else [_d0 c1 h1 a1g, _b6 c1 h1 a1g, _d1 c1 h1 a1g]
  have hsc_ne : sc ≠ [] := by dsimp only [sc]; split_ifs <;> exact List.cons_ne_nil _ _
  have hsc_len : sc.length = 3 := by dsimp only [sc]; split_ifs <;> rfl
  have hsc_nd : sc.Nodup := by
    dsimp only [sc]; split_ifs <;> (
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
      refine ⟨⟨fun h => by have := congrFun h c1; simp [_d1, _b6, _d0] at this,
               fun h => by have := congrFun h c1; simp [_d1, _b6, _d0] at this⟩,
               fun h => by have := congrFun h c1; simp [_d1, _b6, _d0] at this⟩)
  have hsc_toF : sc.toFinset = _a0 c1 h1 a1g := by
    dsimp only [sc]; split_ifs
    . ext v; simp only [List.toFinset_cons, List.toFinset_nil, _a0, Finset.mem_insert,
        Finset.mem_singleton, Finset.notMem_empty, or_false]
      exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
    . ext v; simp only [List.toFinset_cons, List.toFinset_nil, _a0, Finset.mem_insert,
        Finset.mem_singleton, Finset.notMem_empty, or_false]
  have hsc_disj : ∀ v ∈ sc, v ∉ L_gap := by
    intro v hv_sc
    have : v ∈ _a0 c1 h1 a1g := hsc_toF ▸ List.mem_toFinset.mpr hv_sc
    simp only [_a0, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl
    . exact hemp.1
    . exact hemp.2.1
    . exact hemp.2.2
  have hsc_adj : ∀ i (hi : i + 1 < sc.length), Adjacent sc[i] sc[i + 1] := by
    intro i hi; dsimp only [sc] at hi ⊢; split_ifs at hi ⊢
    . rcases i with _ | _ | i'
      . exact _a4 (_h1 c1 h1 a1g)
      . exact _a4 (_h2 c1 h1 a1g)
      . simp at hi; omega
    . rcases i with _ | _ | i'
      . exact _h2 c1 h1 a1g
      . exact _h1 c1 h1 a1g
      . simp at hi; omega
  have hsc_join : Adjacent (sc.getLast hsc_ne) a1g := by
    dsimp only [sc]
    rcases ha_opp with ⟨ha1h, _⟩ | ⟨ha1h1, _⟩
    . simp only [ha1h, ↓reduceIte, List.getLast_cons_cons, List.getLast_singleton]
      have ha1g_lo : a1g = _e1 c1 h1 a1g := by
        unfold _e1; rw [← (show a1g c1 = h1 by rw [ha1g_eq, _a7, if_pos (by omega), ha1h]), _c7]
      conv_rhs => rw [ha1g_lo]
      exact _a4 (_l0 c1 h1 a1g)
    . simp only [show ¬ a1 c1 = h1 by omega, ↓reduceIte, List.getLast_cons_cons, List.getLast_singleton]
      have ha1g_hi : a1g = _g8 c1 h1 a1g := by
        unfold _g8; rw [← (show a1g c1 = h1 + 4 by rw [ha1g_eq, _a7, if_neg (by omega), ha1h1]; omega), _c7]
      conv_rhs => rw [ha1g_hi]
      exact _k9 c1 h1 a1g
  have hsc_close : Adjacent a2g (sc.head hsc_ne) := by
    dsimp only [sc]
    rcases ha_opp with ⟨ha1h, ha2h1⟩ | ⟨ha1h1, ha2h⟩
    . simp only [ha1h, ↓reduceIte, List.head_cons]
      have ha2g_hi : a2g = _g8 c1 h1 a1g := by
        unfold _g8; rw [← hcol_a2g (h1 + 4)]
        rw [← (show a2g c1 = h1 + 4 by rw [ha2g_eq, _a7, if_neg (by omega), ha2h1]; omega), _c7]
      rw [ha2g_hi]; exact _a4 (_k9 c1 h1 a1g)
    . simp only [show ¬ a1 c1 = h1 by omega, ↓reduceIte, List.head_cons]
      have ha2g_lo : a2g = _e1 c1 h1 a1g := by
        unfold _e1; rw [← hcol_a2g h1]
        rw [← (show a2g c1 = h1 by rw [ha2g_eq, _a7, if_pos (by omega), ha2h]), _c7]
      rw [ha2g_lo]; exact _l0 c1 h1 a1g
  obtain ⟨hv_out, hord_sc, hundo_sc⟩ := _k7 hv_gap hsc_ne hne_gap hsc_nd hsc_disj hsc_adj hsc_join
  let L_out := sc ++ L_gap
  have hne_out : L_out ≠ [] := List.append_ne_nil_of_left_ne_nil hsc_ne _
  have hlen_out : L_out.length = L_trim.length + 3 * _f0 c1 h1 L_trim + 3 := by
    simp [L_out, hsc_len, L_gap, _j6]; omega
  have hcross_le := _n1 c1 h1 hv.nodup
  have hord_gap := _m9 c1 h1 hv.nodup
  have hhead_out : L_out.head hne_out = sc.head hsc_ne := List.head_append_of_ne_nil hsc_ne
  have hlast_out : L_out.getLast hne_out = a2g := List.getLast_append_of_ne_nil _ hne_gap
  have hbox_h1 : |h1| <= (B_box : ℤ) + 1 := by
    have := (hbox c1).1
    rcases ha1_c with h' | h' <;> (rw [h'] at this; rw [abs_le] at this ⊢; omega)
  have hbox_a1g : ∀ k : Fin 3, |a1g k| <= (B_box : ℤ) + 4 := by
    intro k; have := (hbox k).1; rw [ha1g_eq]; dsimp only [a1]
    by_cases hk : k = c1
    . subst k; rw [_a7]; split_ifs <;> (rw [abs_le] at this ⊢; omega)
    . rw [_b0 c1 h1 _ hk]; rw [abs_le] at this ⊢; omega
  have hbox_a2g : ∀ k : Fin 3, |a2g k| <= (B_box : ℤ) + 4 := by
    intro k; have := (hbox k).2; rw [ha2g_eq]; dsimp only [a2]
    by_cases hk : k = c1
    . subst k; rw [_a7]; split_ifs <;> (rw [abs_le] at this ⊢; omega)
    . rw [_b0 c1 h1 _ hk]; rw [abs_le] at this ⊢; omega
  have hbox_head : ∀ k : Fin 3, |(L_out.head hne_out) k| <= (B_box : ℤ) + 5 := by
    intro k; rw [hhead_out]
    have hmem : sc.head hsc_ne ∈ _a0 c1 h1 a1g := hsc_toF ▸ List.mem_toFinset.mpr (List.head_mem hsc_ne)
    simp only [_a0, _d0, _b6, _d1, Finset.mem_insert, Finset.mem_singleton] at hmem
    have ha1g_k := hbox_a1g k
    rcases hmem with heq | heq | heq <;> (
      rw [heq]; by_cases hk : k = c1
      . subst k; simp only [setCoord_same]; rw [abs_le] at hbox_h1 ⊢; omega
      . simp only [_a3 _ hk]; rw [abs_le] at ha1g_k ⊢; omega)
  refine ⟨⟨L_out, ev_gap, true, [(c1, h1)], c1, c1, _v0 c1, h1, h1, 0, 0, a1g, a2g, _c3 c1 h1,
    hv_out, hne_out, by have := hv.len_ge; omega, by rw [hlast_out, hhead_out]; exact hsc_close, rfl, ?_, by omega, ?_, ?_, ?_, by simp, ?_, ?_⟩⟩
  . intro u v hev hmem
    have hna : ¬ Adjacent u v := by have := hv.ev_nonadj _ hev; rwa [_p3] at this
    have hg := _i6 c1 h1 hna hmem
    rw [_b9 sc L_gap hsc_ne hne_gap]
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hg)
  . omega
  . have hlen_sub : L_out.length - L_trim.length = 3 * _f0 c1 h1 L_trim + 3 := by omega
    rw [hlen_sub]
    dsimp only [L_out, L_gap] at hord_sc ⊢
    rw [hsc_len] at hord_sc
    omega
  . intro x k
    by_cases hk : k = c1
    . subst k; rw [_a7]; split_ifs <;> omega
    . rw [_b0 c1 h1 _ hk]; omega
  . refine ⟨fun k => ⟨?_, ?_, by simp; omega, by simp; omega, ?_, ?_⟩, ?_, ?_, ?_⟩
    . rw [hlast_out]; have := hbox_a2g k; omega
    . have := hbox_head k; omega
    . have := hbox_a1g k; omega
    . have := hbox_a2g k; omega
    . omega
    . omega
    . intro pl hpl; simp only [List.mem_singleton] at hpl; subst hpl; dsimp only; omega
  . intro a1_trim a2_trim ds1 ds2
    dsimp only
    have hnot_in : s(L_out.getLast hne_out, L_out.head hne_out) ∉ _a6 L_out := fun hm =>
      _j3 hv_out.nodup (by have := hv.len_ge; dsimp only [L_out, L_gap] at hlen_out ⊢; omega) hne_out (Finset.mem_filter.mp hm).1
    rw [Finset.erase_insert hnot_in, <- hsc_toF, hundo_sc]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons, List.foldl_nil]
    exact _k1 c1 h1 L_trim
set_option maxHeartbeats 1600000 in
private lemma _r5 {L_trim : List Pt} {ev0 : Option (Sym2 Pt)}
    {s B_box D_trim B_sep : ℕ}
    (hs : 10 <= s) (hv : ValidPath L_trim ev0) (hne : L_trim ≠ [])
    (hB_div : L_trim.length / s <= B_sep)
    (c1 c2 : Fin 3) (h1 h2 : ℤ)
    (hsep1 : _d6 c1 h1 L_trim.toFinset <= B_sep)
    (hsep2 : _d6 c2 h2 L_trim.toFinset <= B_sep)
    (ha1_c : L_trim.head hne c1 = h1 \/ L_trim.head hne c1 = h1 + 1)
    (ha2_c : L_trim.getLast hne c2 = h2 \/ L_trim.getLast hne c2 = h2 + 1)
    (hnot_sc : ¬ ((c1, h1) = (c2, h2) /\ ∀ k ≠ c1, L_trim.head hne k = L_trim.getLast hne k))
    (hnc1 : s(_e1 c1 h1 (L_trim.head hne), _a1 (_e1 c1 h1 (L_trim.head hne)) c1 (h1 + 1)) ∉ _a6 L_trim)
    (hnc2 : s(_e1 c2 h2 (L_trim.getLast hne), _a1 (_e1 c2 h2 (L_trim.getLast hne)) c2 (h2 + 1)) ∉ _a6 L_trim)
    (hbox : ∀ k : Fin 3, |L_trim.head hne k| <= (B_box : ℤ) /\ |L_trim.getLast hne k| <= (B_box : ℤ))
    (hdist : ∀ k : Fin 3, |L_trim.head hne k - L_trim.getLast hne k| <= (D_trim : ℤ)) :
    Nonempty (TrimConnectResult L_trim ev0 s B_box D_trim B_sep) := by
  let a1 := L_trim.head hne
  let a2 := L_trim.getLast hne
  have hex_p : ∀ k : Fin 3, ∃ pk : ℤ,
      max (a1 k) (a2 k) + 10 <= pk /\ pk <= max (a1 k) (a2 k) + 10 + (s : ℤ) - 1 ∧
      _d6 k pk L_trim.toFinset <= B_sep := by
    intro k
    let H := Finset.Icc (max (a1 k) (a2 k) + 10) (max (a1 k) (a2 k) + 10 + (s : ℤ) - 1)
    have hcard : H.card = s := by dsimp only [H]; rw [Int.card_Icc]; omega
    have hneH : H.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨pk, hpk_mem, hpk_sep⟩ := _m4 k H hneH L_trim.toFinset
    rw [hcard, List.toFinset_card_of_nodup hv.nodup] at hpk_sep
    rw [Finset.mem_Icc] at hpk_mem
    have hle_div : _d6 k pk L_trim.toFinset <= L_trim.length / s :=
      (Nat.le_div_iff_mul_le (by omega : 0 < s)).mpr hpk_sep
    exact ⟨pk, hpk_mem.1, hpk_mem.2, hle_div.trans hB_div⟩
  have hex_q : ∀ k : Fin 3, ∃ qk : ℤ,
      min (a1 k) (a2 k) - 10 - (s : ℤ) <= qk /\ qk <= min (a1 k) (a2 k) - 11 ∧
      _d6 k qk L_trim.toFinset <= B_sep := by
    intro k
    let H := Finset.Icc (min (a1 k) (a2 k) - 10 - (s : ℤ)) (min (a1 k) (a2 k) - 11)
    have hcard : H.card = s := by dsimp only [H]; rw [Int.card_Icc]; omega
    have hneH : H.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨qk, hqk_mem, hqk_sep⟩ := _m4 k H hneH L_trim.toFinset
    rw [hcard, List.toFinset_card_of_nodup hv.nodup] at hqk_sep
    rw [Finset.mem_Icc] at hqk_mem
    have hle_div : _d6 k qk L_trim.toFinset <= L_trim.length / s :=
      (Nat.le_div_iff_mul_le (by omega : 0 < s)).mpr hqk_sep
    exact ⟨qk, hqk_mem.1, hqk_mem.2, hle_div.trans hB_div⟩
  choose p hp_lo hp_hi hp_sep using hex_p
  choose q hq_lo hq_hi hq_sep using hex_q
  have hq_lt_h1 : q c1 < h1 := by have := hq_hi c1; dsimp only [a1] at this; rcases ha1_c with h' | h' <;> omega
  have hh1_lt_p : h1 < p c1 := by have := hp_lo c1; dsimp only [a1] at this; rcases ha1_c with h' | h' <;> omega
  have hq_lt_h2 : q c2 < h2 := by have := hq_hi c2; dsimp only [a2] at this; rcases ha2_c with h' | h' <;> omega
  have hh2_lt_p : h2 < p c2 := by have := hp_lo c2; dsimp only [a2] at this; rcases ha2_c with h' | h' <;> omega
  have hq_lt_p : ∀ k : Fin 3, q k < p k := fun k => by have := hq_hi k; have := hp_lo k; omega
  let base : List (Fin 3 × ℤ) := [(0, p 0), (1, p 1), (2, p 2), (0, q 0), (1, q 1), (2, q 2)]
  let raw : List (Fin 3 × ℤ) :=
    (if (c1, h1) = (c2, h2) then [(c1, h1)] else [(c1, h1), (c2, h2)]) ++ base
  have hbase_nd : base.Nodup := by
    simp only [base, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      Prod.mk.injEq, List.nodup_nil, and_true, not_false_eq_true]
    have h0 := hq_lt_p 0; have h1' := hq_lt_p 1; have h2' := hq_lt_p 2
    refine ⟨⟨by simp, by simp, fun h => by omega, by simp, by simp⟩,
            ⟨by simp, by simp, fun h => by omega, by simp⟩,
            ⟨by simp, by simp, fun h => by omega⟩,
            ⟨by simp, by simp⟩, by simp⟩
  have hnot_base : ∀ (c : Fin 3) (h : ℤ), q c < h -> h < p c -> (c, h) ∉ base := by
    intro c h hqh hhp hm
    simp only [base, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hnd_raw : raw.Nodup := by
    dsimp only [raw]
    split_ifs with heq
    . simp only [List.cons_append, List.nil_append, List.nodup_cons]
      exact ⟨hnot_base c1 h1 hq_lt_h1 hh1_lt_p, hbase_nd⟩
    . simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨heq, hnot_base c1 h1 hq_lt_h1 hh1_lt_p⟩, hnot_base c2 h2 hq_lt_h2 hh2_lt_p, hbase_nd⟩
  have hB_raw : ∀ pl ∈ raw, _d6 pl.1 pl.2 L_trim.toFinset <= B_sep := by
    intro pl hpl
    dsimp only [raw] at hpl
    have hmem_base : pl ∈ base -> _d6 pl.1 pl.2 L_trim.toFinset <= B_sep := by
      intro hm; simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      . exact hp_sep 0
      . exact hp_sep 1
      . exact hp_sep 2
      . exact hq_sep 0
      . exact hq_sep 1
      . exact hq_sep 2
    split_ifs at hpl with heq
    . simp only [List.cons_append, List.nil_append, List.mem_cons] at hpl
      rcases hpl with rfl | hm
      . exact hsep1
      . exact hmem_base hm
    . simp only [List.cons_append, List.nil_append, List.mem_cons] at hpl
      rcases hpl with rfl | rfl | hm
      . exact hsep1
      . exact hsep2
      . exact hmem_base hm
  have hraw_len_le : raw.length <= 8 := by dsimp only [raw, base]; split_ifs <;> simp
  obtain ⟨mg⟩ := _r4 hv raw hnd_raw hB_raw
  let off : ℕ := if (c1, h1) = (c2, h2) then 1 else 2
  have hraw_len : raw.length = off + 6 := by dsimp only [raw, base, off]; split_ifs <;> simp
  let idx1 : Fin raw.length := ⟨0, by omega⟩
  let idx2 : Fin raw.length := ⟨if (c1, h1) = (c2, h2) then 0 else 1, by simp only [hraw_len, off]; split_ifs <;> omega⟩
  let idxP : Fin 3 -> Fin raw.length := fun k => ⟨off + k.val, by omega⟩
  let idxQ : Fin 3 -> Fin raw.length := fun k => ⟨off + 3 + k.val, by omega⟩
  have hraw_idx1 : raw[idx1] = (c1, h1) := by simp only [Fin.getElem_fin, raw, idx1]; split_ifs <;> rfl
  have hraw_idx2 : raw[idx2] = (c2, h2) := by
    simp only [Fin.getElem_fin, raw, idx2]; split_ifs with heq
    . exact heq
    . rfl
  have hraw_idxP : ∀ k : Fin 3, raw[idxP k] = (k, p k) := by
    intro k; fin_cases k <;> (simp only [Fin.getElem_fin, raw, base, idxP, off]; split_ifs <;> rfl)
  have hraw_idxQ : ∀ k : Fin 3, raw[idxQ k] = (k, q k) := by
    intro k; fin_cases k <;> (simp only [Fin.getElem_fin, raw, base, idxQ, off]; split_ifs <;> rfl)
  let H1 : ℤ := mg.posOf idx1
  let H2 : ℤ := mg.posOf idx2
  let P : Pt := fun k => mg.posOf (idxP k)
  let Q : Pt := fun k => mg.posOf (idxQ k)
  have hne_mg : mg.L ≠ [] := by
    intro h; have := congrArg List.length h; rw [List.length_nil] at this; have := mg.len_eq; have := hv.len_ge; omega
  let a1m := mg.mapPt a1
  let a2m := mg.mapPt a2
  have hhead_mg : mg.L.head hne_mg = a1m := mg.head_eq hne hne_mg
  have hlast_mg : mg.L.getLast hne_mg = a2m := mg.last_eq hne hne_mg
  have ha1m_hi : ∀ k : Fin 3, a1m k + 10 <= P k := by
    intro k
    let pkPt : Pt := fun j => if j = k then p k else 0
    have h1' := (mg.mapPt_order a1 pkPt k).2.2.2 10 (by omega) (by simp only [pkPt, ↓reduceIte]; have := hp_lo k; omega)
    have h2' := (mg.mapPt_shift_pos (idxP k) pkPt).1 (by rw [hraw_idxP k]; simp [pkPt])
    rw [hraw_idxP k] at h2'; dsimp only [a1m, P]; rw [← h2']; exact h1'
  have ha2m_hi : ∀ k : Fin 3, a2m k + 10 <= P k := by
    intro k
    let pkPt : Pt := fun j => if j = k then p k else 0
    have h1' := (mg.mapPt_order a2 pkPt k).2.2.2 10 (by omega) (by simp only [pkPt, ↓reduceIte]; have := hp_lo k; omega)
    have h2' := (mg.mapPt_shift_pos (idxP k) pkPt).1 (by rw [hraw_idxP k]; simp [pkPt])
    rw [hraw_idxP k] at h2'; dsimp only [a2m, P]; rw [← h2']; exact h1'
  have ha1m_lo : ∀ k : Fin 3, Q k + 14 <= a1m k := by
    intro k
    let qkPt : Pt := fun j => if j = k then q k + 1 else 0
    have h1' := (mg.mapPt_order qkPt a1 k).2.2.2 10 (by omega) (by simp only [qkPt, ↓reduceIte]; have := hq_hi k; omega)
    have h2' := (mg.mapPt_shift_pos (idxQ k) qkPt).2.1 (by rw [hraw_idxQ k]; simp [qkPt])
    rw [hraw_idxQ k] at h2'; dsimp only [a1m, Q]; rw [h2'] at h1'; omega
  have ha2m_lo : ∀ k : Fin 3, Q k + 14 <= a2m k := by
    intro k
    let qkPt : Pt := fun j => if j = k then q k + 1 else 0
    have h1' := (mg.mapPt_order qkPt a2 k).2.2.2 10 (by omega) (by simp only [qkPt, ↓reduceIte]; have := hq_hi k; omega)
    have h2' := (mg.mapPt_shift_pos (idxQ k) qkPt).2.1 (by rw [hraw_idxQ k]; simp [qkPt])
    rw [hraw_idxQ k] at h2'; dsimp only [a2m, Q]; rw [h2'] at h1'; omega
  have hH1_hi : H1 + 4 <= P c1 := mg.pos_order idx1 (idxP c1) (by rw [hraw_idx1, hraw_idxP]) (by rw [hraw_idx1, hraw_idxP]; exact hh1_lt_p)
  have hH1_lo : Q c1 + 4 <= H1 := mg.pos_order (idxQ c1) idx1 (by rw [hraw_idxQ, hraw_idx1]) (by rw [hraw_idxQ, hraw_idx1]; exact hq_lt_h1)
  have hH2_hi : H2 + 4 <= P c2 := mg.pos_order idx2 (idxP c2) (by rw [hraw_idx2, hraw_idxP]) (by rw [hraw_idx2, hraw_idxP]; exact hh2_lt_p)
  have hH2_lo : Q c2 + 4 <= H2 := mg.pos_order (idxQ c2) idx2 (by rw [hraw_idxQ, hraw_idx2]) (by rw [hraw_idxQ, hraw_idx2]; exact hq_lt_h2)
  have ha1m_c1 : a1m c1 = H1 \/ a1m c1 = H1 + 4 := by
    have hs := mg.mapPt_shift_pos idx1 a1
    rw [hraw_idx1] at hs
    rcases ha1_c with h' | h'
    . exact Or.inl (hs.1 h')
    . exact Or.inr (hs.2.1 h')
  have ha2m_c2 : a2m c2 = H2 \/ a2m c2 = H2 + 4 := by
    have hs := mg.mapPt_shift_pos idx2 a2
    rw [hraw_idx2] at hs
    rcases ha2_c with h' | h'
    . exact Or.inl (hs.1 h')
    . exact Or.inr (hs.2.1 h')
  have hemp1_mg : _d3 c1 H1 a1m mg.L := by
    have := mg.empty_col_pres idx1 a1 (by rw [hraw_idx1]; exact hnc1)
    rw [hraw_idx1] at this; exact this
  have hemp2_mg : _d3 c2 H2 a2m mg.L := by
    have := mg.empty_col_pres idx2 a2 (by rw [hraw_idx2]; exact hnc2)
    rw [hraw_idx2] at this; exact this
  have hclean1_mg : _j7 c1 H1 mg.L := by
    have := mg.clean idx1; rw [hraw_idx1] at this; exact this
  have hclean2_mg : _j7 c2 H2 mg.L := by
    have := mg.clean idx2; rw [hraw_idx2] at this; exact this
  let d1 : Fin 3 := if c1 = c2 then _v0 c1 else _i4 c1 c2
  have hcd1 : c1 ≠ d1 := by
    dsimp only [d1]; split_ifs with h
    . exact (_t7 c1).symm
    . exact (_i9 h).symm
  have hcd2 : c2 ≠ d1 := by
    dsimp only [d1]; split_ifs with h
    . rw [← h]; exact (_t7 c1).symm
    . exact (_i3 h).symm
  let f1 := _i4 c1 d1
  let f2 := _i4 c2 d1
  have hf1_c1 : f1 ≠ c1 := _i9 hcd1
  have hf1_d1 : f1 ≠ d1 := _i3 hcd1
  have hf2_c2 : f2 ≠ c2 := _i9 hcd2
  have hf2_d1 : f2 ≠ d1 := _i3 hcd2
  let doSwap : Bool := decide ((c1, h1) = (c2, h2) /\ a1m d1 < a2m d1)
  let L_start : List Pt := if doSwap then mg.L.reverse else mg.L
  have hv_start : ValidPath L_start mg.ev := by
    dsimp only [L_start]; split_ifs
    . exact _n2 mg.valid
    . exact mg.valid
  have hne_start : L_start ≠ [] := by
    dsimp only [L_start]; split_ifs
    . exact List.reverse_ne_nil_iff.mpr hne_mg
    . exact hne_mg
  let a1g := L_start.head hne_start
  let a2g := L_start.getLast hne_start
  have ha12g_eq : (doSwap = false -> a1g = a1m /\ a2g = a2m) /\ (doSwap = true -> a1g = a2m /\ a2g = a1m) := by
    constructor
    . intro hf; simp only [a1g, a2g, L_start, hf, Bool.false_eq_true, ↓reduceIte, hhead_mg, hlast_mg, and_self]
    . intro ht
      simp only [a1g, a2g, L_start, ht, ↓reduceIte, List.head_reverse, List.getLast_reverse, hhead_mg, hlast_mg, and_self]
  have hmem_start : ∀ v, v ∈ L_start ↔ v ∈ mg.L := by
    intro v; dsimp only [L_start]; split_ifs <;> simp
  have hpe_start : _a2 L_start = _a2 mg.L := by
    dsimp only [L_start]; split_ifs
    . exact _f5 mg.L
    . rfl
  have htoF_start : L_start.toFinset = mg.L.toFinset := by ext v; simp [hmem_start]
  have hre_start : _a6 L_start = _a6 mg.L := by unfold _a6; rw [hpe_start]
  have hlen_start : L_start.length = mg.L.length := by dsimp only [L_start]; split_ifs <;> simp
  have ha1g_hi : ∀ k : Fin 3, a1g k + 10 <= P k := by
    intro k; cases hds : doSwap
    . rw [(ha12g_eq.1 hds).1]; exact ha1m_hi k
    . rw [(ha12g_eq.2 hds).1]; exact ha2m_hi k
  have ha2g_hi : ∀ k : Fin 3, a2g k + 10 <= P k := by
    intro k; cases hds : doSwap
    . rw [(ha12g_eq.1 hds).2]; exact ha2m_hi k
    . rw [(ha12g_eq.2 hds).2]; exact ha1m_hi k
  have ha1g_lo : ∀ k : Fin 3, Q k + 14 <= a1g k := by
    intro k; cases hds : doSwap
    . rw [(ha12g_eq.1 hds).1]; exact ha1m_lo k
    . rw [(ha12g_eq.2 hds).1]; exact ha2m_lo k
  have ha2g_lo : ∀ k : Fin 3, Q k + 14 <= a2g k := by
    intro k; cases hds : doSwap
    . rw [(ha12g_eq.1 hds).2]; exact ha2m_lo k
    . rw [(ha12g_eq.2 hds).2]; exact ha1m_lo k
  have ha1g_c1 : a1g c1 = H1 \/ a1g c1 = H1 + 4 := by
    cases hds : doSwap
    . rw [(ha12g_eq.1 hds).1]; exact ha1m_c1
    . have hsame : (c1, h1) = (c2, h2) := (of_decide_eq_true hds).1
      have hc : c1 = c2 := (Prod.mk.inj hsame).1
      have hH : H1 = H2 := by simp [H1, H2, idx1, idx2, hsame]
      rw [(ha12g_eq.2 hds).1, hc, hH]; exact ha2m_c2
  have ha2g_c2 : a2g c2 = H2 \/ a2g c2 = H2 + 4 := by
    cases hds : doSwap
    . rw [(ha12g_eq.1 hds).2]; exact ha2m_c2
    . have hsame : (c1, h1) = (c2, h2) := (of_decide_eq_true hds).1
      have hc : c1 = c2 := (Prod.mk.inj hsame).1
      have hH : H1 = H2 := by simp [H1, H2, idx1, idx2, hsame]
      rw [(ha12g_eq.2 hds).2, <- hc, <- hH]; exact ha1m_c1
  have hemp1_start : _d3 c1 H1 a1g L_start := by
    unfold _d3; simp only [hmem_start]
    cases hds : doSwap
    . rw [(ha12g_eq.1 hds).1]; exact hemp1_mg
    . have hsame : (c1, h1) = (c2, h2) := (of_decide_eq_true hds).1
      have hc : c1 = c2 := (Prod.mk.inj hsame).1
      have hH : H1 = H2 := by simp [H1, H2, idx1, idx2, hsame]
      rw [(ha12g_eq.2 hds).1, hc, hH]; exact hemp2_mg
  have hemp2_start : _d3 c2 H2 a2g L_start := by
    unfold _d3; simp only [hmem_start]
    cases hds : doSwap
    . rw [(ha12g_eq.1 hds).2]; exact hemp2_mg
    . have hsame : (c1, h1) = (c2, h2) := (of_decide_eq_true hds).1
      have hc : c1 = c2 := (Prod.mk.inj hsame).1
      have hH : H1 = H2 := by simp [H1, H2, idx1, idx2, hsame]
      rw [(ha12g_eq.2 hds).2, <- hc, <- hH]; exact hemp1_mg
  have hclean1_start : _j7 c1 H1 L_start := fun col => by
    rcases hclean1_mg col with hemp | hpil
    . left; unfold _d3 at hemp ⊢; simp only [hmem_start]; exact hemp
    . right; unfold _c9 at hpil ⊢; rw [hpe_start]; exact hpil
  have hclean2_start : _j7 c2 H2 L_start := fun col => by
    rcases hclean2_mg col with hemp | hpil
    . left; unfold _d3 at hemp ⊢; simp only [hmem_start]; exact hemp
    . right; unfold _c9 at hpil ⊢; rw [hpe_start]; exact hpil
  have hsep_rows : (c1 ≠ c2) \/ (c1 = c2 /\ (H1 + 4 <= H2 \/ H2 + 4 <= H1)) ∨
      (c1 = c2 /\ H1 = H2 /\ (a1g f1 ≠ a2g f1 \/ a2g d1 < a1g d1)) := by
    by_cases hceq : c1 = c2
    . by_cases hh : h1 = h2
      . right; right
        have hsame : (c1, h1) = (c2, h2) := Prod.ext hceq hh
        have hH : H1 = H2 := by simp [H1, H2, idx1, idx2, hsame]
        refine ⟨hceq, hH, ?_⟩
        by_cases hf : a1g f1 = a2g f1
        . right
          have hne_d1 : a1 d1 ≠ a2 d1 := by
            intro hd_eq
            apply hnot_sc
            refine ⟨hsame, fun k hk => ?_⟩
            rcases _e8 hcd1 hf1_c1.symm hf1_d1.symm (x := k) with rfl | rfl | rfl
            . exact absurd rfl hk
            . exact hd_eq
            . have hf_m : a1m f1 = a2m f1 := by
                cases hds : doSwap
                . rw [← (ha12g_eq.1 hds).1, <- (ha12g_eq.1 hds).2]; exact hf
                . rw [← (ha12g_eq.2 hds).2, <- (ha12g_eq.2 hds).1]; exact hf.symm
              by_contra hne_f
              rcases lt_or_gt_of_ne hne_f with hlt | hgt
              . exact absurd hf_m (ne_of_lt ((mg.mapPt_order a1 a2 f1).1 hlt))
              . exact absurd hf_m (ne_of_gt ((mg.mapPt_order a2 a1 f1).1 hgt))
          have hne_dm : a1m d1 ≠ a2m d1 := by
            rcases lt_or_gt_of_ne hne_d1 with hlt | hgt
            . exact ne_of_lt ((mg.mapPt_order a1 a2 d1).1 hlt)
            . exact ne_of_gt ((mg.mapPt_order a2 a1 d1).1 hgt)
          cases hds : doSwap
          . have hnot : ¬ a1m d1 < a2m d1 := fun hlt => by
              have : doSwap = true := decide_eq_true ⟨hsame, hlt⟩; rw [hds] at this; exact Bool.false_ne_true this
            rw [(ha12g_eq.1 hds).1, (ha12g_eq.1 hds).2]; omega
          . have hlt : a1m d1 < a2m d1 := (of_decide_eq_true hds).2
            rw [(ha12g_eq.2 hds).1, (ha12g_eq.2 hds).2]; exact hlt
        . exact Or.inl hf
      . right; left
        refine ⟨hceq, ?_⟩
        rcases lt_or_gt_of_ne hh with hlt | hgt
        . left; exact mg.pos_order idx1 idx2 (by rw [hraw_idx1, hraw_idx2]; exact hceq) (by rw [hraw_idx1, hraw_idx2]; exact hlt)
        . right; exact mg.pos_order idx2 idx1 (by rw [hraw_idx2, hraw_idx1]; exact hceq.symm) (by rw [hraw_idx2, hraw_idx1]; exact hgt)
    . exact Or.inl hceq
  let e1 := _g3 c1 H1 a1g
  obtain ⟨he1_ne, he1_len, he1_nd, he1_head, he1_join, he1_adj, he1_sites, he1_disj⟩ :=
    _p1 ha1g_c1 hemp1_start
  obtain ⟨hv_1in, hord_1in, hundo_1in⟩ := _k7 hv_start he1_ne hne_start he1_nd he1_disj he1_adj he1_join
  let L1_in := e1 ++ L_start
  have hne_1in : L1_in ≠ [] := List.append_ne_nil_of_left_ne_nil he1_ne _
  let s1 := _b6 c1 H1 a1g
  have hhead_1in : L1_in.head hne_1in = s1 := by rw [List.head_append_of_ne_nil he1_ne, he1_head]
  have hlast_1in : L1_in.getLast hne_1in = a2g := List.getLast_append_of_ne_nil _ hne_start
  let steps1 := (P d1 + 2 - a1g d1).toNat
  have hsteps1_pos : 1 <= steps1 := by dsimp only [steps1]; have := ha1g_hi d1; omega
  have hcols1 : ∀ k : ℕ, 1 <= k -> k <= steps1 →
      _d3 c1 H1 (_b8 (L1_in.head hne_1in) d1 1 (k : ℤ)) L1_in ∨
      _c9 c1 H1 (_b8 (L1_in.head hne_1in) d1 1 (k : ℤ)) L1_in := by
    intro k hk1 _
    let col := _b8 (L1_in.head hne_1in) d1 1 (k : ℤ)
    have hcol_d1 : col d1 = a1g d1 + k := by
      dsimp only [col]; rw [hhead_1in, _c2]; simp [s1, _b6, _a3 _ hcd1.symm]
    have hnot_e1 : ∀ v, v d1 = a1g d1 + k -> v ∉ e1 := fun v hvd hve => by
      have hs := he1_sites v hve
      simp only [_a0, _d0, _b6, _d1, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> (rw [_a3 _ hcd1.symm] at hvd; omega)
    rcases hclean1_start col with hemp | hpil
    . left
      refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
      . rcases List.mem_append.mp hm with h' | h'
        . exact hnot_e1 _ (by unfold _d0; rw [_a3 _ hcd1.symm]; exact hcol_d1) h'
        . exact hemp.1 h'
      . rcases List.mem_append.mp hm with h' | h'
        . exact hnot_e1 _ (by unfold _b6; rw [_a3 _ hcd1.symm]; exact hcol_d1) h'
        . exact hemp.2.1 h'
      . rcases List.mem_append.mp hm with h' | h'
        . exact hnot_e1 _ (by unfold _d1; rw [_a3 _ hcd1.symm]; exact hcol_d1) h'
        . exact hemp.2.2 h'
    . right
      have hsub_pe : _a2 L_start ⊆ _a2 L1_in := by
        rw [_b9 e1 L_start he1_ne hne_start]
        exact Finset.subset_union_right.trans (Finset.subset_insert _ _)
      exact ⟨hsub_pe hpil.1, hsub_pe hpil.2.1, hsub_pe hpil.2.2.1, hsub_pe hpil.2.2.2⟩
  have hlast1_empty : 1 <= steps1 -> _d3 c1 H1 (_b8 (L1_in.head hne_1in) d1 1 (steps1 : ℤ)) L1_in := by
    intro _
    let col := _b8 (L1_in.head hne_1in) d1 1 (steps1 : ℤ)
    have hcol_d1 : col d1 = P d1 + 2 := by
      dsimp only [col, steps1]; rw [hhead_1in, _c2]
      have := ha1g_hi d1; simp only [s1, _b6, _a3 _ hcd1.symm]; omega
    have hnot_site : ∀ r : ℤ, (r = H1 + 1 \/ r = H1 + 2 \/ r = H1 + 3) -> _a1 col c1 r ∉ L1_in := by
      intro r hr hm
      rcases List.mem_append.mp hm with h' | h'
      . have hs := he1_sites _ h'
        simp only [_a0, _d0, _b6, _d1, Finset.mem_insert, Finset.mem_singleton] at hs
        have hd : _a1 col c1 r d1 = P d1 + 2 := by rw [_a3 _ hcd1.symm, hcol_d1]
        have := ha1g_hi d1
        rcases hs with heq | heq | heq <;> (rw [heq, _a3 _ hcd1.symm] at hd; omega)
      . have hmg := (hmem_start _).mp h'
        have htube := mg.tubes idx1 (idxP d1) (by rw [hraw_idx1, hraw_idxP]; exact hcd1) _ hmg
        rw [hraw_idx1, hraw_idxP] at htube
        apply htube
        refine ⟨?_, ?_, ?_, ?_⟩
        . rw [setCoord_same]; rcases hr with rfl | rfl | rfl <;> omega
        . rw [setCoord_same]; rcases hr with rfl | rfl | rfl <;> omega
        . rw [_a3 _ hcd1.symm, hcol_d1]; dsimp only [P]; omega
        . rw [_a3 _ hcd1.symm, hcol_d1]; dsimp only [P]; omega
    exact ⟨hnot_site (H1 + 1) (Or.inl rfl), hnot_site (H1 + 2) (Or.inr (Or.inl rfl)), hnot_site (H1 + 3) (Or.inr (Or.inr rfl))⟩
  obtain ⟨r1⟩ := _t8 hcd1 (Or.inl rfl) steps1 hv_1in hne_1in
    (by rw [hhead_1in]; simp [s1, _b6]) hcols1 hlast1_empty
  let T1 : Finset Pt := e1.toFinset ∪ _d5 c1 d1 H1 s1 1 steps1
  have hT1_coords : ∀ v ∈ T1, H1 + 1 <= v c1 /\ v c1 <= H1 + 3 ∧
      a1g d1 <= v d1 /\ v d1 <= P d1 + 2 /\ v f1 = a1g f1 := by
    intro v hvT
    rcases Finset.mem_union.mp hvT with hve | hvr
    . have hs := he1_sites v (List.mem_toFinset.mp hve)
      simp only [_a0, _d0, _b6, _d1, Finset.mem_insert, Finset.mem_singleton] at hs
      have := ha1g_hi d1
      rcases hs with rfl | rfl | rfl <;>
        exact ⟨by simp, by simp, by simp [_a3 _ hcd1.symm], by simp [_a3 _ hcd1.symm]; omega, by simp [_a3 _ hf1_c1]⟩
    . simp only [_d5, _m2, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc] at hvr
      rcases hvr with ⟨_, ⟨k, ⟨hk1, hk2⟩, rfl⟩, hvs⟩
      simp only [_a0, _d0, _b6, _d1, Finset.mem_insert, Finset.mem_singleton] at hvs
      have := ha1g_hi d1
      dsimp only [steps1] at hk2
      rcases hvs with rfl | rfl | rfl <;> (
        refine ⟨by simp, by simp, ?_, ?_, ?_⟩
        . simp only [_a3 _ hcd1.symm, _c2, s1, _b6]; omega
        . simp only [_a3 _ hcd1.symm, _c2, s1, _b6]; omega
        . simp only [_a3 _ hf1_c1, _c0 _ hf1_d1, s1, _b6])
  have h1_ext_mem : ∀ v ∉ T1, v ∈ r1.L' ↔ v ∈ L_start := by
    intro v hvT
    have hnot_e1 : v ∉ e1 := fun h => hvT (Finset.mem_union_left _ (List.mem_toFinset.mpr h))
    have hnot_r1 : v ∉ _d5 c1 d1 H1 (L1_in.head hne_1in) 1 steps1 := by
      rw [hhead_1in]; exact fun h => hvT (Finset.mem_union_right _ h)
    rw [r1.ext_mem v hnot_r1]
    dsimp only [e1] at hnot_e1
    simp only [L1_in, List.mem_append, hnot_e1, false_or]
  have h1_ext_edges : ∀ e, (∀ v ∈ e, v ∉ T1) -> (e ∈ _a2 r1.L' ↔ e ∈ _a2 L_start) := by
    intro e heT
    have hnot_r1 : ∀ v ∈ e, v ∉ _d5 c1 d1 H1 (L1_in.head hne_1in) 1 steps1 := by
      rw [hhead_1in]; exact fun v hv h => heT v hv (Finset.mem_union_right _ h)
    rw [r1.ext_edges e hnot_r1, _b9 e1 L_start he1_ne hne_start, Finset.mem_insert, Finset.mem_union]
    have h1' : e ≠ s(e1.getLast he1_ne, L_start.head hne_start) := fun heq =>
      heT (e1.getLast he1_ne) (by rw [heq]; simp) (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.getLast_mem he1_ne)))
    have h2' : e ∉ _a2 e1 := fun hm => by
      induction e using Sym2.ind with
      | _ u w => exact heT u (by simp) (Finset.mem_union_left _ (List.mem_toFinset.mpr (_b2 hm).1))
    simp only [h1', h2', false_or]
  let L1_rev := r1.L'.reverse
  have hv_1rev : ValidPath L1_rev mg.ev := _n2 r1.valid
  have hne_1rev : L1_rev ≠ [] := List.reverse_ne_nil_iff.mpr r1.hne'
  have hhead_1rev : L1_rev.head hne_1rev = a2g := by rw [List.head_reverse, r1.last_eq, hlast_1in]
  let e1_end : Pt := _a1 (_a1 a1g c1 (H1 + 2)) d1 (P d1 + 2)
  have hlast_1rev : L1_rev.getLast hne_1rev = e1_end := by
    rw [List.getLast_reverse, r1.head_eq, hhead_1in]
    ext k
    by_cases hk : k = d1
    . subst k; simp only [_c2, s1, _b6, e1_end, setCoord_same, _a3 _ hcd1.symm]
      dsimp only [steps1]; have := ha1g_hi d1; omega
    . simp only [_c0 _ hk, s1, _b6, e1_end, _a3 _ hk]
  let s2 := _b6 c2 H2 a2g
  let steps2 := (a2g d1 - (Q d1 + 2)).toNat
  have hsteps2_pos : 1 <= steps2 := by dsimp only [steps2]; have := ha2g_lo d1; omega
  have hcol2_not_T1 : ∀ (k : ℕ), k <= steps2 -> ∀ v ∈ _a0 c2 H2 (_b8 s2 d1 (-1) (k : ℤ)), v ∉ T1 := by
    intro k hk v hv hT
    have ht1 := hT1_coords v hT
    have hv_c2 : H2 + 1 <= v c2 /\ v c2 <= H2 + 3 := by
      simp only [_a0, _d0, _b6, _d1, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> simp
    have hv_d1 : v d1 = a2g d1 - k := by
      simp only [_a0, _d0, _b6, _d1, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;>
        (simp only [_a3 _ hcd2.symm, _c2, s2, _b6]; omega)
    have hv_f2 : v f2 = a2g f2 := by
      simp only [_a0, _d0, _b6, _d1, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;>
        simp only [_a3 _ hf2_c2, _c0 _ hf2_d1, s2, _b6]
    rcases hsep_rows with hne_c | ⟨rfl, hHsep⟩ | ⟨rfl, hH_eq, hsep3⟩
    .
      have hf1_eq : f1 = c2 := by
        rcases _e8 hcd1 hf1_c1.symm hf1_d1.symm (x := c2) with h | h | h
        . exact absurd h.symm hne_c
        . exact absurd h hcd2
        . exact h.symm
      rw [hf1_eq] at ht1
      have ha1g_ng2 : a1g c2 <= H2 \/ H2 + 4 <= a1g c2 := by
        cases hds : doSwap
        . rw [(ha12g_eq.1 hds).1]
          have hs := mg.mapPt_shift_pos idx2 a1; rw [hraw_idx2] at hs
          rcases le_or_gt (a1 c2) h2 with hle | hgt
          . exact Or.inl (hs.2.2.1 hle)
          . exact Or.inr (hs.2.2.2 hgt)
        . exact absurd (Prod.mk.inj (of_decide_eq_true hds).1).1 hne_c
      omega
    . omega
    . have hf2_eq : f2 = f1 := rfl
      rw [hf2_eq] at hv_f2
      rcases hsep3 with hnf | hdlt <;> omega
  have ha2g_empty_1rev : _d3 c2 H2 a2g L1_rev := by
    have hnotB : _d0 c2 H2 a2g ∉ T1 := by
      have h1 := hcol2_not_T1 0 (Nat.zero_le _) (_d0 c2 H2 s2) (by simp [_a0, _p5])
      simpa [s2, _d0, _b6, _e7] using h1
    have hnotM : _b6 c2 H2 a2g ∉ T1 := by
      have h1 := hcol2_not_T1 0 (Nat.zero_le _) (_b6 c2 H2 s2) (by simp [_a0, _p5])
      simpa [s2, _b6, _e7] using h1
    have hnotT : _d1 c2 H2 a2g ∉ T1 := by
      have h1 := hcol2_not_T1 0 (Nat.zero_le _) (_d1 c2 H2 s2) (by simp [_a0, _p5])
      simpa [s2, _d1, _b6, _e7] using h1
    unfold _d3
    simp only [L1_rev, List.mem_reverse, h1_ext_mem _ hnotB, h1_ext_mem _ hnotM, h1_ext_mem _ hnotT]
    exact hemp2_start
  let e2 := _g3 c2 H2 a2g
  obtain ⟨he2_ne, he2_len, he2_nd, he2_head, he2_join, he2_adj, he2_sites, he2_disj⟩ :=
    _p1 ha2g_c2 ha2g_empty_1rev
  obtain ⟨hv_2in, hord_2in, hundo_2in⟩ := _k7 hv_1rev he2_ne hne_1rev he2_nd he2_disj he2_adj
    (by rwa [hhead_1rev])
  let L2_in := e2 ++ L1_rev
  have hne_2in : L2_in ≠ [] := List.append_ne_nil_of_left_ne_nil he2_ne _
  have hhead_2in : L2_in.head hne_2in = s2 := by rw [List.head_append_of_ne_nil he2_ne, he2_head]
  have hlast_2in : L2_in.getLast hne_2in = e1_end := by rw [List.getLast_append_of_ne_nil _ hne_1rev, hlast_1rev]
  have hcols2 : ∀ k : ℕ, 1 <= k -> k <= steps2 →
      _d3 c2 H2 (_b8 (L2_in.head hne_2in) d1 (-1) (k : ℤ)) L2_in ∨
      _c9 c2 H2 (_b8 (L2_in.head hne_2in) d1 (-1) (k : ℤ)) L2_in := by
    intro k hk1 hk2
    let col := _b8 (L2_in.head hne_2in) d1 (-1) (k : ℤ)
    have hcol_eq : col = _b8 s2 d1 (-1) (k : ℤ) := by dsimp only [col]; rw [hhead_2in]
    have hcol_d1 : col d1 = a2g d1 - k := by
      rw [hcol_eq, _c2]; simp [s2, _b6, _a3 _ hcd2.symm]; omega
    have hnot_e2 : ∀ v, v d1 = a2g d1 - k -> v ∉ e2 := fun v hvd hve => by
      have hs := he2_sites v hve
      simp only [_a0, _d0, _b6, _d1, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> (rw [_a3 _ hcd2.symm] at hvd; omega)
    have hnotB : _d0 c2 H2 col ∉ T1 := hcol2_not_T1 k hk2 _ (by rw [hcol_eq]; simp [_a0])
    have hnotM : _b6 c2 H2 col ∉ T1 := hcol2_not_T1 k hk2 _ (by rw [hcol_eq]; simp [_a0])
    have hnotT : _d1 c2 H2 col ∉ T1 := hcol2_not_T1 k hk2 _ (by rw [hcol_eq]; simp [_a0])
    rcases hclean2_start col with hemp | hpil
    . left
      refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
      . rcases List.mem_append.mp hm with h' | h'
        . exact hnot_e2 _ (by unfold _d0; rw [_a3 _ hcd2.symm]; exact hcol_d1) h'
        . exact hemp.1 ((h1_ext_mem _ hnotB).mp (List.mem_reverse.mp h'))
      . rcases List.mem_append.mp hm with h' | h'
        . exact hnot_e2 _ (by unfold _b6; rw [_a3 _ hcd2.symm]; exact hcol_d1) h'
        . exact hemp.2.1 ((h1_ext_mem _ hnotM).mp (List.mem_reverse.mp h'))
      . rcases List.mem_append.mp hm with h' | h'
        . exact hnot_e2 _ (by unfold _d1; rw [_a3 _ hcd2.symm]; exact hcol_d1) h'
        . exact hemp.2.2 ((h1_ext_mem _ hnotT).mp (List.mem_reverse.mp h'))
    . right
      have hnot_lo : _e1 c2 H2 col ∉ T1 := fun hT => by
        have ht1 := hT1_coords _ hT
        rcases hsep_rows with hne_c | ⟨rfl, hHsep⟩ | ⟨rfl, hH_eq, hsep3⟩
        . have hM_in : _b6 c2 H2 col ∈ mg.L := (hmem_start _).mp (_b5 hpil).2.1
          have htube := mg.tubes idx1 idx2 (by rw [hraw_idx1, hraw_idx2]; exact hne_c) _ hM_in
          rw [hraw_idx1, hraw_idx2] at htube
          apply htube
          have hc1_eq : (_b6 c2 H2 col) c1 = (_e1 c2 H2 col) c1 := by
            simp [_b6, _e1, _a3 _ hne_c]
          dsimp only [H1, H2] at ht1 hc1_eq ⊢
          exact ⟨by omega, by omega, by simp [_b6], by simp [_b6]⟩
        . simp only [_e1, setCoord_same] at ht1; omega
        . have hd : (_e1 c1 H2 col) d1 = a2g d1 - k := by unfold _e1; rw [_a3 _ hcd2.symm]; exact hcol_d1
          have hf : (_e1 c1 H2 col) f1 = a2g f1 := by
            rw [hcol_eq]; unfold _e1 s2 _b6
            rw [_a3 _ hf1_c1, _c0 _ hf1_d1, _a3 _ hf1_c1]
          rcases hsep3 with hnf | hdlt <;> omega
      have hnot_hi : _g8 c2 H2 col ∉ T1 := fun hT => by
        have ht1 := hT1_coords _ hT
        rcases hsep_rows with hne_c | ⟨rfl, hHsep⟩ | ⟨rfl, hH_eq, hsep3⟩
        . have hM_in : _b6 c2 H2 col ∈ mg.L := (hmem_start _).mp (_b5 hpil).2.1
          have htube := mg.tubes idx1 idx2 (by rw [hraw_idx1, hraw_idx2]; exact hne_c) _ hM_in
          rw [hraw_idx1, hraw_idx2] at htube
          apply htube
          have hc1_eq : (_b6 c2 H2 col) c1 = (_g8 c2 H2 col) c1 := by
            simp [_b6, _g8, _a3 _ hne_c]
          dsimp only [H1, H2] at ht1 hc1_eq ⊢
          exact ⟨by omega, by omega, by simp [_b6], by simp [_b6]⟩
        . simp only [_g8, setCoord_same] at ht1; omega
        . have hd : (_g8 c1 H2 col) d1 = a2g d1 - k := by unfold _g8; rw [_a3 _ hcd2.symm]; exact hcol_d1
          have hf : (_g8 c1 H2 col) f1 = a2g f1 := by
            rw [hcol_eq]; unfold _g8 s2 _b6
            rw [_a3 _ hf1_c1, _c0 _ hf1_d1, _a3 _ hf1_c1]
          rcases hsep3 with hnf | hdlt <;> omega
      have hsub_pe : _a2 r1.L' ⊆ _a2 L2_in := by
        rw [_b9 e2 L1_rev he2_ne hne_1rev, _f5]
        exact Finset.subset_union_right.trans (Finset.subset_insert _ _)
      refine ⟨hsub_pe ((h1_ext_edges _ (fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption)).mpr hpil.1),
              hsub_pe ((h1_ext_edges _ (fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption)).mpr hpil.2.1),
              hsub_pe ((h1_ext_edges _ (fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption)).mpr hpil.2.2.1),
              hsub_pe ((h1_ext_edges _ (fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption)).mpr hpil.2.2.2)⟩
  have hlast2_empty : 1 <= steps2 -> _d3 c2 H2 (_b8 (L2_in.head hne_2in) d1 (-1) (steps2 : ℤ)) L2_in := by
    intro _
    let col := _b8 (L2_in.head hne_2in) d1 (-1) (steps2 : ℤ)
    have hcol_eq : col = _b8 s2 d1 (-1) (steps2 : ℤ) := by dsimp only [col]; rw [hhead_2in]
    have hcol_d1 : col d1 = Q d1 + 2 := by
      rw [hcol_eq, _c2]; dsimp only [steps2]
      have := ha2g_lo d1; simp only [s2, _b6, _a3 _ hcd2.symm]; omega
    have hnot_site : ∀ r : ℤ, (r = H2 + 1 \/ r = H2 + 2 \/ r = H2 + 3) -> _a1 col c2 r ∉ L2_in := by
      intro r hr hm
      rcases List.mem_append.mp hm with h' | h'
      . have hs := he2_sites _ h'
        simp only [_a0, _d0, _b6, _d1, Finset.mem_insert, Finset.mem_singleton] at hs
        have hd : _a1 col c2 r d1 = Q d1 + 2 := by rw [_a3 _ hcd2.symm, hcol_d1]
        have := ha2g_lo d1
        rcases hs with heq | heq | heq <;> (rw [heq, _a3 _ hcd2.symm] at hd; omega)
      . have hnotT1 : _a1 col c2 r ∉ T1 := by
          apply hcol2_not_T1 steps2 le_rfl
          rw [← hcol_eq]; simp only [_a0, _d0, _b6, _d1, Finset.mem_insert, Finset.mem_singleton]
          rcases hr with rfl | rfl | rfl <;> simp
        have hmg := (hmem_start _).mp ((h1_ext_mem _ hnotT1).mp (List.mem_reverse.mp h'))
        have htube := mg.tubes idx2 (idxQ d1) (by rw [hraw_idx2, hraw_idxQ]; exact hcd2) _ hmg
        rw [hraw_idx2, hraw_idxQ] at htube
        apply htube
        refine ⟨?_, ?_, ?_, ?_⟩
        . rw [setCoord_same]; rcases hr with rfl | rfl | rfl <;> omega
        . rw [setCoord_same]; rcases hr with rfl | rfl | rfl <;> omega
        . rw [_a3 _ hcd2.symm, hcol_d1]; dsimp only [Q]; omega
        . rw [_a3 _ hcd2.symm, hcol_d1]; dsimp only [Q]; omega
    exact ⟨hnot_site (H2 + 1) (Or.inl rfl), hnot_site (H2 + 2) (Or.inr (Or.inl rfl)), hnot_site (H2 + 3) (Or.inr (Or.inr rfl))⟩
  obtain ⟨r2⟩ := _t8 hcd2 (Or.inr rfl) steps2 hv_2in hne_2in
    (by rw [hhead_2in]; simp [s2, _b6]) hcols2 hlast2_empty
  let T2 : Finset Pt := e2.toFinset ∪ _d5 c2 d1 H2 s2 (-1) steps2
  have hT2_coords : ∀ v ∈ T2, H2 + 1 <= v c2 /\ v c2 <= H2 + 3 ∧
      Q d1 + 2 <= v d1 /\ v d1 <= a2g d1 /\ v f2 = a2g f2 := by
    intro v hvT
    rcases Finset.mem_union.mp hvT with hve | hvr
    . have hs := he2_sites v (List.mem_toFinset.mp hve)
      simp only [_a0, _d0, _b6, _d1, Finset.mem_insert, Finset.mem_singleton] at hs
      have := ha2g_lo d1
      rcases hs with rfl | rfl | rfl <;>
        exact ⟨by simp, by simp, by simp [_a3 _ hcd2.symm]; omega, by simp [_a3 _ hcd2.symm], by simp [_a3 _ hf2_c2]⟩
    . simp only [_d5, _m2, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc] at hvr
      rcases hvr with ⟨_, ⟨k, ⟨hk1, hk2⟩, rfl⟩, hvs⟩
      simp only [_a0, _d0, _b6, _d1, Finset.mem_insert, Finset.mem_singleton] at hvs
      have := ha2g_lo d1
      dsimp only [steps2] at hk2
      rcases hvs with rfl | rfl | rfl <;> (
        refine ⟨by simp, by simp, ?_, ?_, ?_⟩
        . simp only [_a3 _ hcd2.symm, _c2, s2, _b6]; omega
        . simp only [_a3 _ hcd2.symm, _c2, s2, _b6]; omega
        . simp only [_a3 _ hf2_c2, _c0 _ hf2_d1, s2, _b6])
  have h2_ext_mem : ∀ v ∉ T2, v ∈ r2.L' ↔ v ∈ r1.L' := by
    intro v hvT
    have hnot_e2 : v ∉ e2 := fun h => hvT (Finset.mem_union_left _ (List.mem_toFinset.mpr h))
    have hnot_r2 : v ∉ _d5 c2 d1 H2 (L2_in.head hne_2in) (-1) steps2 := by
      rw [hhead_2in]; exact fun h => hvT (Finset.mem_union_right _ h)
    rw [r2.ext_mem v hnot_r2]
    dsimp only [e2] at hnot_e2
    simp only [L2_in, L1_rev, List.mem_append, List.mem_reverse, hnot_e2, false_or]
  let tube := _o5 c1 c2 d1 H1 H2 P Q a1g a2g
  obtain ⟨ht_ne, ht_nd, ht_adj, ht_head_adj, ht_last_adj, ht_coords, ht_len⟩ :=
    _t2 hcd1 hcd2 ha1g_hi ha1g_lo ha2g_hi ha2g_lo hH1_hi hH1_lo hH2_hi hH2_lo
  let e2_end : Pt := _a1 (_a1 a2g c2 (H2 + 2)) d1 (Q d1 + 2)
  have hhead_r2 : r2.L'.head r2.hne' = e2_end := by
    rw [r2.head_eq, hhead_2in]
    ext k
    by_cases hk : k = d1
    . subst k; simp only [_c2, s2, _b6, e2_end, setCoord_same, _a3 _ hcd2.symm]
      dsimp only [steps2]; have := ha2g_lo d1; omega
    . simp only [_c0 _ hk, s2, _b6, e2_end, _a3 _ hk]
  have hlast_r2 : r2.L'.getLast r2.hne' = e1_end := by rw [r2.last_eq, hlast_2in]
  have htube_disj : ∀ v ∈ tube, v ∉ r2.L' := by
    intro v hvt hvr2
    have hvc := ht_coords v hvt
    have hPQ : ∀ k : Fin 3, Q k + 24 <= P k := fun k => by have := ha1g_hi k; have := ha1g_lo k; omega
    have hnot_T1 : v ∉ T1 := fun hT => by
      have ht1 := hT1_coords v hT
      have h1f := ha1g_hi f1; have h1d := ha1g_lo d1; have hPQd := hPQ d1
      dsimp only [f1, f2] at ht1 h1f h1d hPQd hvc
      rcases hvc with ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3', h4'⟩ | ⟨h1', h2', h3', h4'⟩ | ⟨h1', h2', h3', h4'⟩ | ⟨h1', h2', h3', h4'⟩ | ⟨h1', h2', h3', h4'⟩
      . omega
      . omega
      . have hf1_in : _i4 c1 d1 = c2 \/ _i4 c1 d1 = _i4 c2 d1 := by
          rcases _e8 hcd2 hf2_c2.symm hf2_d1.symm (x := f1) with h' | h' | h'
          . exact Or.inl h'
          . exact absurd h' hf1_d1
          . exact Or.inr h'
        rcases hf1_in with heq | heq
        . rw [heq] at ht1; have := ha1g_hi c2; omega
        . rw [heq] at ht1; have := ha1g_hi f2; dsimp only [f2] at this; omega
      . omega
      . omega
      . omega
      . omega
    have hnot_T2 : v ∉ T2 := fun hT => by
      have ht2 := hT2_coords v hT
      have h2d := ha2g_hi d1; have h2fh := ha2g_hi f2; have h2fl := ha2g_lo f2; have hPQd := hPQ d1
      dsimp only [f1, f2] at ht2 h2d h2fh h2fl hPQd hvc
      rcases hvc with ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3', h4'⟩ | ⟨h1', h2', h3', h4'⟩ | ⟨h1', h2', h3', h4'⟩ | ⟨h1', h2', h3', h4'⟩ | ⟨h1', h2', h3', h4'⟩
      . omega
      . omega
      . omega
      . omega
      . omega
      . omega
      . omega
    have hv_mg : v ∈ mg.L := (hmem_start v).mp ((h1_ext_mem v hnot_T1).mp ((h2_ext_mem v hnot_T2).mp hvr2))
    rcases hvc with ⟨hc, hd, _⟩ | ⟨hd, hf, _⟩ | ⟨hc, hf, _, _⟩ | ⟨hd, hf, _, _⟩ | ⟨hd, hc, _, _⟩ | ⟨hd, hf, _, _⟩ | ⟨hc, hd, _, _⟩
    . have h := mg.tubes idx1 (idxP d1) (by simp only [hraw_idx1, hraw_idxP]; exact hcd1) v hv_mg
      simp only [hraw_idx1, hraw_idxP] at h; dsimp only [H1, P] at hc hd; exact h ⟨by omega, by omega, by omega, by omega⟩
    . have h := mg.tubes (idxP d1) (idxP f1) (by simp only [hraw_idxP]; exact hf1_d1.symm) v hv_mg
      simp only [hraw_idxP] at h; dsimp only [P, f1] at hd hf h; exact h ⟨by omega, by omega, by omega, by omega⟩
    . have h := mg.tubes (idxP c2) (idxP f2) (by simp only [hraw_idxP]; exact hf2_c2.symm) v hv_mg
      simp only [hraw_idxP] at h; dsimp only [P, f2] at hc hf h; exact h ⟨by omega, by omega, by omega, by omega⟩
    . have h := mg.tubes (idxQ d1) (idxP f2) (by simp only [hraw_idxQ, hraw_idxP]; exact hf2_d1.symm) v hv_mg
      simp only [hraw_idxQ, hraw_idxP] at h; dsimp only [P, Q, f2] at hd hf h; exact h ⟨by omega, by omega, by omega, by omega⟩
    . have h := mg.tubes (idxQ d1) (idxQ c2) (by simp only [hraw_idxQ]; exact hcd2.symm) v hv_mg
      simp only [hraw_idxQ] at h; dsimp only [Q] at hd hc; exact h ⟨by omega, by omega, by omega, by omega⟩
    . have h := mg.tubes (idxQ d1) (idxQ f2) (by simp only [hraw_idxQ]; exact hf2_d1.symm) v hv_mg
      simp only [hraw_idxQ] at h; dsimp only [Q, f2] at hd hf h; exact h ⟨by omega, by omega, by omega, by omega⟩
    . have h := mg.tubes idx2 (idxQ d1) (by simp only [hraw_idx2, hraw_idxQ]; exact hcd2) v hv_mg
      simp only [hraw_idx2, hraw_idxQ] at h; dsimp only [H2, Q] at hc hd; exact h ⟨by omega, by omega, by omega, by omega⟩
  obtain ⟨hv_out, hord_tube, hundo_tube⟩ := _k7 r2.valid ht_ne r2.hne' ht_nd htube_disj ht_adj
    (by rw [hhead_r2]; exact ht_last_adj)
  let L_out := tube ++ r2.L'
  have hne_out : L_out ≠ [] := List.append_ne_nil_of_left_ne_nil ht_ne _
  have hhead_out : L_out.head hne_out = tube.head ht_ne := List.head_append_of_ne_nil ht_ne
  have hlast_out : L_out.getLast hne_out = e1_end := by rw [List.getLast_append_of_ne_nil _ r2.hne', hlast_r2]
  have hPQ_diff : ∀ k : Fin 3, (P k - Q k).toNat <= D_trim + 2 * s + 50 := by
    intro k
    have h1' := mg.pos_bound (idxP k); rw [hraw_idxP] at h1'
    have h2' := mg.pos_bound (idxQ k); rw [hraw_idxQ] at h2'
    have h3' := hp_hi k; have h4' := hq_lo k; have h5' := abs_le.mp (hdist k)
    dsimp only [P, Q, a1, a2] at h1' h2' h3' h4' h5' ⊢; omega
  have hbox_P : ∀ k : Fin 3, |P k| <= (B_box : ℤ) + (s : ℤ) + 50 := by
    intro k
    have h1' := mg.pos_bound (idxP k); rw [hraw_idxP] at h1'
    have h2' := hp_lo k; have h3' := hp_hi k
    have hb1 := abs_le.mp (hbox k).1; have hb2 := abs_le.mp (hbox k).2
    dsimp only [P, a1, a2] at h1' h2' h3' hb1 hb2 ⊢; rw [abs_le]; omega
  have hbox_Q : ∀ k : Fin 3, |Q k| <= (B_box : ℤ) + (s : ℤ) + 50 := by
    intro k
    have h1' := mg.pos_bound (idxQ k); rw [hraw_idxQ] at h1'
    have h2' := hq_lo k; have h3' := hq_hi k
    have hb1 := abs_le.mp (hbox k).1; have hb2 := abs_le.mp (hbox k).2
    dsimp only [Q, a1, a2] at h1' h2' h3' hb1 hb2 ⊢; rw [abs_le]; omega
  have hbox_H1 : |H1| <= (B_box : ℤ) + 30 := by
    have h1' := mg.pos_bound idx1; rw [hraw_idx1] at h1'
    have hb1 := abs_le.mp (hbox c1).1
    dsimp only [H1] at h1' ⊢; rw [abs_le]
    rcases ha1_c with h' | h' <;> omega
  have hbox_H2 : |H2| <= (B_box : ℤ) + 30 := by
    have h1' := mg.pos_bound idx2; rw [hraw_idx2] at h1'
    have hb2 := abs_le.mp (hbox c2).2
    dsimp only [H2] at h1' ⊢; rw [abs_le]
    rcases ha2_c with h' | h' <;> omega
  have hbox_a1g : ∀ k : Fin 3, |a1g k| <= (B_box : ℤ) + 30 := by
    intro k
    have hb1 := abs_le.mp (hbox k).1; have hb2 := abs_le.mp (hbox k).2
    have hm1 := mg.mapPt_bound a1 k; have hm2 := mg.mapPt_bound a2 k
    cases hds : doSwap
    . rw [(ha12g_eq.1 hds).1]; dsimp only [a1m, a1] at hm1 ⊢; rw [abs_le]; omega
    . rw [(ha12g_eq.2 hds).1]; dsimp only [a2m, a2] at hm2 ⊢; rw [abs_le]; omega
  have hbox_a2g : ∀ k : Fin 3, |a2g k| <= (B_box : ℤ) + 30 := by
    intro k
    have hb1 := abs_le.mp (hbox k).1; have hb2 := abs_le.mp (hbox k).2
    have hm1 := mg.mapPt_bound a1 k; have hm2 := mg.mapPt_bound a2 k
    cases hds : doSwap
    . rw [(ha12g_eq.1 hds).2]; dsimp only [a2m, a2] at hm2 ⊢; rw [abs_le]; omega
    . rw [(ha12g_eq.2 hds).2]; dsimp only [a1m, a1] at hm1 ⊢; rw [abs_le]; omega
  have hbox_e1 : ∀ k : Fin 3, |e1_end k| <= (B_box : ℤ) + (s : ℤ) + 55 := by
    intro k
    have h1' := abs_le.mp (hbox_H1); have h2' := abs_le.mp (hbox_P d1); have h3' := abs_le.mp (hbox_a1g k)
    dsimp only [e1_end]; rw [abs_le]
    by_cases hkd : k = d1
    . subst k; simp only [setCoord_same]; omega
    . rw [_a3 _ hkd]
      by_cases hkc : k = c1
      . subst k; simp only [setCoord_same]; omega
      . rw [_a3 _ hkc]; omega
  have hbox_head : ∀ k : Fin 3, |(L_out.head hne_out) k| <= (B_box : ℤ) + (s : ℤ) + 60 := by
    intro k; rw [hhead_out]
    have hstep := abs_le.mp (_e5 ht_head_adj k)
    have he1 := abs_le.mp (hbox_e1 k)
    dsimp only [e1_end, tube] at he1 hstep ⊢
    rw [abs_le]; omega
  have hlen_bounds : L_trim.length + 4 <= L_out.length ∧
      L_out.length <= L_trim.length + 200000 * B_sep + 12 * D_trim + 30 * s + 700 := by
    have h1 := mg.len_eq; have h2 := mg.cross_le; have h3 := mg.sep_bound
    have hpow : 4 ^ raw.length <= 4 ^ 8 := Nat.pow_le_pow_right (by omega) hraw_len_le
    have hr1_ge : L1_in.length <= r1.L'.length := r1.len_ge
    have hr1_le : r1.L'.length <= L1_in.length + steps1 := r1.len_le
    have hr2_ge : L2_in.length <= r2.L'.length := r2.len_ge
    have hr2_le : r2.L'.length <= L2_in.length + steps2 := r2.len_le
    have hst1 : steps1 <= D_trim + 2 * s + 50 := by
      have := hPQ_diff d1; have := ha1g_lo d1; dsimp only [steps1]; omega
    have hst2 : steps2 <= D_trim + 2 * s + 50 := by
      have := hPQ_diff d1; have := ha2g_hi d1; dsimp only [steps2]; omega
    have hsum_PQ : ∑ k : Fin 3, (P k - Q k).toNat <= 3 * (D_trim + 2 * s + 50) := by
      calc ∑ k : Fin 3, (P k - Q k).toNat
          <= ∑ _k : Fin 3, (D_trim + 2 * s + 50) := Finset.sum_le_sum fun k _ => hPQ_diff k
        _ = 3 * (D_trim + 2 * s + 50) := by simp
    have hlen_out : L_out.length = tube.length + r2.L'.length := List.length_append
    have hlen_1in : L1_in.length = 2 + mg.L.length := by
      simp only [L1_in, List.length_append, e1, he1_len, hlen_start]
    have hlen_2in : L2_in.length = 2 + r1.L'.length := by
      simp only [L2_in, L1_rev, List.length_append, List.length_reverse, e2, he2_len]
    have hsep_num : mg.totalSep <= 65535 * B_sep := by
      have : 4 ^ raw.length - 1 <= 65535 := by omega
      exact h3.trans (Nat.mul_le_mul_right B_sep this)
    have ht_len' : tube.length <= 3 * (∑ k : Fin 3, (P k - Q k).toNat) + 30 := ht_len
    omega
  have hord_all : _d7 L_trim.toFinset + 2 * (L_out.length - L_trim.length) ≤
      _d7 L_out.toFinset + 140000 * B_sep := by
    have hmg_o := mg.ordAdj_bound; have hmg_l := mg.len_eq; have hmg_s := mg.sep_bound
    have hpow : 4 ^ raw.length <= 4 ^ 8 := Nat.pow_le_pow_right (by omega) hraw_len_le
    have hsep_num : mg.totalSep <= 65535 * B_sep := hmg_s.trans (Nat.mul_le_mul_right B_sep (by omega))
    have h1 : _d7 mg.L.toFinset + 2 * 2 <= _d7 L1_in.toFinset := by
      simpa only [htoF_start, he1_len] using hord_1in
    have h2 : _d7 L1_in.toFinset + 2 * (r1.L'.length - L1_in.length) <= _d7 r1.L'.toFinset := r1.ordAdj_ge
    have hrevF : L1_rev.toFinset = r1.L'.toFinset := by ext v; simp [L1_rev]
    have h3 : _d7 r1.L'.toFinset + 2 * 2 <= _d7 L2_in.toFinset := by
      simpa only [hrevF, he2_len] using hord_2in
    have h4 : _d7 L2_in.toFinset + 2 * (r2.L'.length - L2_in.length) <= _d7 r2.L'.toFinset := r2.ordAdj_ge
    have h5 : _d7 r2.L'.toFinset + 2 * tube.length <= _d7 L_out.toFinset := hord_tube
    have hr1_ge : L1_in.length <= r1.L'.length := r1.len_ge
    have hr2_ge : L2_in.length <= r2.L'.length := r2.len_ge
    have hlen_1in : L1_in.length = 2 + mg.L.length := by
      simp only [L1_in, List.length_append, e1, he1_len, hlen_start]
    have hlen_2in : L2_in.length = 2 + r1.L'.length := by
      simp only [L2_in, L1_rev, List.length_append, List.length_reverse, e2, he2_len]
    have hlen_out : L_out.length = tube.length + r2.L'.length := List.length_append
    have hlo_ge := hlen_bounds.1
    omega
  have hlen_out_ge3 : 3 <= L_out.length := by have := hlen_bounds.1; omega
  refine ⟨⟨L_out, mg.ev, false, mg.inserted, c1, c2, d1, H1, H2, P, Q, a1g, a2g, mg.mapPt,
    hv_out, hne_out, hlen_out_ge3, by rw [hlast_out, hhead_out]; exact ht_head_adj,
    mg.ev_eq, ?_, by have := hlen_bounds.1; omega, hlen_bounds.2, hord_all, ?_, by rw [mg.inserted_len]; exact hraw_len_le, ?_, ?_⟩⟩
  .
    intro u v hev hmem
    have hna : ¬ Adjacent u v := by have := hv.ev_nonadj _ hev; rwa [_p3] at this
    have hmg_e : s(mg.mapPt u, mg.mapPt v) ∈ _a2 L_start := by
      rw [hpe_start]; exact mg.nonadj_edge_pres u v hna hmem
    have hnot_T1_pt : ∀ x : Pt, mg.mapPt x ∉ T1 := fun x hT => by
      have ht1 := hT1_coords _ hT
      have hs := mg.mapPt_shift_pos idx1 x; simp only [hraw_idx1] at hs
      dsimp only [H1] at ht1
      rcases le_or_gt (x c1) h1 with hle | hgt
      . have := hs.2.2.1 hle; omega
      . have := hs.2.2.2 hgt; omega
    have hnot_T2_pt : ∀ x : Pt, mg.mapPt x ∉ T2 := fun x hT => by
      have ht2 := hT2_coords _ hT
      have hs := mg.mapPt_shift_pos idx2 x; simp only [hraw_idx2] at hs
      dsimp only [H2] at ht2
      rcases le_or_gt (x c2) h2 with hle | hgt
      . have := hs.2.2.1 hle; omega
      . have := hs.2.2.2 hgt; omega
    have hr1_e : s(mg.mapPt u, mg.mapPt v) ∈ _a2 r1.L' :=
      (h1_ext_edges _ (fun w hw => by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> exact hnot_T1_pt _)).mpr hmg_e
    have h2in_e : s(mg.mapPt u, mg.mapPt v) ∈ _a2 L2_in := by
      rw [_b9 e2 L1_rev he2_ne hne_1rev, _f5]
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hr1_e)
    have hr2_e : s(mg.mapPt u, mg.mapPt v) ∈ _a2 r2.L' := by
      refine (r2.ext_edges _ fun w hw hm => ?_).mpr h2in_e
      rw [hhead_2in] at hm
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> exact hnot_T2_pt _ (Finset.mem_union_right _ hm)
    rw [_b9 tube r2.L' ht_ne r2.hne']
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hr2_e)
  .
    intro x k; have := mg.mapPt_bound x k; omega
  .
    refine ⟨fun k => ⟨?_, hbox_head k, by have := hbox_P k; omega, by have := hbox_Q k; omega,
      by have := hbox_a1g k; omega, by have := hbox_a2g k; omega⟩, by omega, by omega, ?_⟩
    . rw [hlast_out]; have := hbox_e1 k; omega
    . intro pl hpl
      rcases mg.inserted_bound pl hpl with ⟨i, h1', h2', h3'⟩
      have hraw_box : |(raw[i]).2| <= (B_box : ℤ) + (s : ℤ) + 20 := by
        have hmem_raw : raw[i] ∈ raw := List.getElem_mem _
        have hbase_box : ∀ q' ∈ base, |q'.2| <= (B_box : ℤ) + (s : ℤ) + 20 := by
          intro q' hq'; simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hq'
          rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl
          . have := hp_lo 0; have := hp_hi 0; have := abs_le.mp (hbox 0).1; have := abs_le.mp (hbox 0).2; dsimp only [a1, a2] at *; rw [abs_le]; omega
          . have := hp_lo 1; have := hp_hi 1; have := abs_le.mp (hbox 1).1; have := abs_le.mp (hbox 1).2; dsimp only [a1, a2] at *; rw [abs_le]; omega
          . have := hp_lo 2; have := hp_hi 2; have := abs_le.mp (hbox 2).1; have := abs_le.mp (hbox 2).2; dsimp only [a1, a2] at *; rw [abs_le]; omega
          . have := hq_lo 0; have := hq_hi 0; have := abs_le.mp (hbox 0).1; have := abs_le.mp (hbox 0).2; dsimp only [a1, a2] at *; rw [abs_le]; omega
          . have := hq_lo 1; have := hq_hi 1; have := abs_le.mp (hbox 1).1; have := abs_le.mp (hbox 1).2; dsimp only [a1, a2] at *; rw [abs_le]; omega
          . have := hq_lo 2; have := hq_hi 2; have := abs_le.mp (hbox 2).1; have := abs_le.mp (hbox 2).2; dsimp only [a1, a2] at *; rw [abs_le]; omega
        have hmem_raw' : raw[i] ∈ (if (c1, h1) = (c2, h2) then [(c1, h1)] else [(c1, h1), (c2, h2)]) ++ base := hmem_raw
        split_ifs at hmem_raw'
        . simp only [List.cons_append, List.nil_append, List.mem_cons] at hmem_raw'
          rcases hmem_raw' with h' | h'
          . rw [h']; have := abs_le.mp (hbox c1).1; rw [abs_le]; rcases ha1_c with hc | hc <;> omega
          . exact hbase_box _ h'
        . simp only [List.cons_append, List.nil_append, List.mem_cons] at hmem_raw'
          rcases hmem_raw' with h' | h' | h'
          . rw [h']; have := abs_le.mp (hbox c1).1; rw [abs_le]; rcases ha1_c with hc | hc <;> omega
          . rw [h']; have := abs_le.mp (hbox c2).2; rw [abs_le]; rcases ha2_c with hc | hc <;> omega
          . exact hbase_box _ h'
      have hrl : (raw.length : ℤ) <= 8 := by exact_mod_cast hraw_len_le
      rw [abs_le] at hraw_box ⊢; omega
  .
    intro a1_trim a2_trim ds1 ds2
    dsimp only
    have hnot_in : s(L_out.getLast hne_out, L_out.head hne_out) ∉ _a6 L_out := fun hm =>
      _j3 hv_out.nodup hlen_out_ge3 hne_out (Finset.mem_filter.mp hm).1
    rw [Finset.erase_insert hnot_in, hundo_tube]
    have hundo_r2 := _k4 hcd2 (Or.inr rfl) hv_2in hne_2in steps2 hcols2 r2
    rw [hhead_2in] at hundo_r2
    rw [hundo_r2, hundo_2in]
    have hrev_pair : (L1_rev.toFinset, _a6 L1_rev) = (r1.L'.toFinset, _a6 r1.L') := by
      ext1
      . ext v; simp [L1_rev]
      . exact _n4 r1.L'
    rw [hrev_pair]
    have hundo_r1 := _k4 hcd1 (Or.inl rfl) hv_1in hne_1in steps1 hcols1 r1
    rw [hhead_1in] at hundo_r1
    rw [hundo_r1, hundo_1in, htoF_start, hre_start]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact mg.collapse_inv
lemma _p8 {L0 : List Pt} {ev0 : Option (Sym2 Pt)} {s B_box D_ends : ℕ}
    (hs : 10 <= s) (hv0 : ValidPath L0 ev0) (hne0 : L0 ≠ [])
    (hlen0 : 2 * s ^ 3 + 10 <= L0.length)
    (hadj_head : ∀ i (hi : i < s ^ 3), Adjacent (L0[i]'(by omega)) (L0[i + 1]'(by omega)))
    (hadj_tail : ∀ i (hi : i < s ^ 3), Adjacent (L0.reverse[i]'(by simp; omega)) (L0.reverse[i + 1]'(by simp; omega)))
    (hbox0 : ∀ v ∈ L0, ∀ k : Fin 3, |v k| <= (B_box : ℤ))
    (hdist0 : ∀ k : Fin 3, |L0.head hne0 k - L0.getLast hne0 k| <= (D_ends : ℤ)) :
    Nonempty (StageResult L0 ev0 s B_box D_ends) := by
  have h1s : 1 <= s := by omega
  obtain ⟨T1⟩ := _s1 h1s hv0.nodup (by omega) hadj_head
  obtain ⟨T2⟩ := _s1 h1s (List.nodup_reverse.mpr hv0.nodup) (by simp; omega) hadj_tail
  let j1 := T1.j
  let j2 := T2.j
  have hj1_le : j1 <= s ^ 3 := T1.hj_le
  have hj2_le : j2 <= s ^ 3 := T2.hj_le
  let L_trim := (L0.drop j1).take (L0.length - j1 - j2)
  have htrim_len : L_trim.length = L0.length - j1 - j2 := by simp [L_trim]
  have hL0_split : L0 = L0.take j1 ++ L_trim ++ L0.drop (L0.length - j2) := by
    refine List.ext_getElem ?_ fun k hk1 hk2 => ?_
    . simp [L_trim]; omega
    . simp only [L_trim, List.append_assoc, List.getElem_append, List.length_take, List.length_drop,
        List.getElem_take, List.getElem_drop]
      have hm1 : min j1 L0.length = j1 := Nat.min_eq_left (by omega)
      have hm2 : min (L0.length - j1 - j2) (L0.length - j1) = L0.length - j1 - j2 := Nat.min_eq_left (by omega)
      simp only [hm1, hm2]
      split_ifs <;> congr 1 <;> omega
  have hv_trim : ValidPath L_trim ev0 := _p4 hv0 hL0_split (by omega)
  have hne_trim : L_trim ≠ [] := by intro h; have := congrArg List.length h; rw [List.length_nil] at this; omega
  have htrim_head : L_trim.head hne_trim = L0[j1]'(by omega) := by
    rw [List.head_eq_getElem_zero]; simp [L_trim]
  have htrim_last : L_trim.getLast hne_trim = L0[L0.length - 1 - j2]'(by omega) := by
    rw [List.getLast_eq_getElem]; simp only [L_trim, List.getElem_take, List.getElem_drop, List.length_take, List.length_drop]
    congr 1; omega
  have htrim_last_rev : L_trim.getLast hne_trim = L0.reverse[j2]'(by simp; omega) := by
    rw [htrim_last, List.getElem_reverse]
  have htrim_sub : L_trim.toFinset ⊆ L0.toFinset := by
    intro v hv; rw [List.mem_toFinset] at hv ⊢; rw [hL0_split]; simp [hv]
  obtain ⟨ds1, ds2, hds1_len, hds2_len, hreattach⟩ := _q7 (L := L0) (by omega : j1 + j2 + 2 <= L0.length)
    (fun i hi => hadj_head i (by omega)) (fun i hi => hadj_tail i (by omega))
  let B_sep := L0.length / s
  have hsep1 : _d6 T1.c T1.h L_trim.toFinset <= B_sep := by
    have h1 := _r7 (c := T1.c) (h := T1.h) htrim_sub
    have h2 : _d6 T1.c T1.h L0.toFinset <= B_sep :=
      (Nat.le_div_iff_mul_le (by omega : 0 < s)).mpr T1.hsep
    exact h1.trans h2
  have hsep2 : _d6 T2.c T2.h L_trim.toFinset <= B_sep := by
    have hrevF : L0.reverse.toFinset = L0.toFinset := by ext v; simp
    have h1 := _r7 (c := T2.c) (h := T2.h) htrim_sub
    have h2 : _d6 T2.c T2.h L0.toFinset <= B_sep := by
      have := T2.hsep; rw [hrevF, List.length_reverse] at this
      exact (Nat.le_div_iff_mul_le (by omega : 0 < s)).mpr this
    exact h1.trans h2
  have hnc1 : s(_e1 T1.c T1.h (L_trim.head hne_trim), _a1 (_e1 T1.c T1.h (L_trim.head hne_trim)) T1.c (T1.h + 1)) ∉ _a6 L_trim := by
    intro hm
    have hsub : _a6 L_trim ⊆ _a6 (L0.drop j1) := by
      have heq : L0.drop j1 = L_trim ++ (L0.drop j1).drop (L0.length - j1 - j2) := (List.take_append_drop _ _).symm
      exact (_j9 heq).1
    have h1 := T1.hempty_col (by omega)
    rw [htrim_head] at hm
    exact h1 (hsub hm)
  have hnc2 : s(_e1 T2.c T2.h (L_trim.getLast hne_trim), _a1 (_e1 T2.c T2.h (L_trim.getLast hne_trim)) T2.c (T2.h + 1)) ∉ _a6 L_trim := by
    intro hm
    have hsub : _a6 L_trim ⊆ _a6 (L0.reverse.drop j2) := by
      have hrev_eq : L0.reverse.drop j2 = L_trim.reverse ++ (L0.take j1).reverse := by
        have h1 : L0.reverse = (L0.drop (L0.length - j2)).reverse ++ (L_trim.reverse ++ (L0.take j1).reverse) := by
          conv_lhs => rw [hL0_split]
          simp [List.reverse_append, List.append_assoc]
        have hlen_d : (L0.drop (L0.length - j2)).reverse.length = j2 := by simp; omega
        rw [h1, List.drop_left' hlen_d]
      have hsub1 := (_j9 hrev_eq).1
      rwa [_n4] at hsub1
    have h2 := T2.hempty_col (by simp; omega)
    rw [htrim_last_rev] at hm
    exact h2 (hsub hm)
  have ha1_c : L_trim.head hne_trim T1.c = T1.h \/ L_trim.head hne_trim T1.c = T1.h + 1 := by
    rw [htrim_head]; have h1 := T1.hcoord (by omega)
    cases hs1 : T1.sdir <;> simp only [hs1, ↓reduceIte, Bool.false_eq_true] at h1
    . exact Or.inr h1
    . exact Or.inl h1
  have ha2_c : L_trim.getLast hne_trim T2.c = T2.h \/ L_trim.getLast hne_trim T2.c = T2.h + 1 := by
    rw [htrim_last_rev]; have h2 := T2.hcoord (by simp; omega)
    cases hs2 : T2.sdir <;> simp only [hs2, ↓reduceIte, Bool.false_eq_true] at h2
    . exact Or.inr h2
    . exact Or.inl h2
  have hbox_trim : ∀ k : Fin 3, |L_trim.head hne_trim k| <= (B_box : ℤ) /\ |L_trim.getLast hne_trim k| <= (B_box : ℤ) :=
    fun k => ⟨hbox0 _ (List.mem_toFinset.mp (htrim_sub (List.mem_toFinset.mpr (List.head_mem hne_trim)))) k,
              hbox0 _ (List.mem_toFinset.mp (htrim_sub (List.mem_toFinset.mpr (List.getLast_mem hne_trim)))) k⟩
  have hwalk_disp : ∀ (M : List Pt) (m : ℕ) (hm : m < M.length),
      (∀ i (hi : i < m), Adjacent (M[i]'(by omega)) (M[i + 1]'(by omega))) →
      ∀ k : Fin 3, |(M[0]'(by omega)) k - (M[m]'hm) k| <= (m : ℤ) := by
    intro M m hm hadj k
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := ih (by omega) (fun i hi => hadj i (by omega))
      have h2 := _e5 (hadj m (by omega)) k
      have h3 : (M[0]'(by omega)) k - (M[m + 1]'hm) k =
          ((M[0]'(by omega)) k - (M[m]'(by omega)) k) + ((M[m]'(by omega)) k - (M[m + 1]'hm) k) := by ring
      rw [h3]
      calc |((M[0]'(by omega)) k - (M[m]'(by omega)) k) + ((M[m]'(by omega)) k - (M[m + 1]'hm) k)|
          <= |(M[0]'(by omega)) k - (M[m]'(by omega)) k| + |(M[m]'(by omega)) k - (M[m + 1]'hm) k| := abs_add_le _ _
        _ <= (m : ℤ) + 1 := add_le_add h1 h2
        _ = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
  have hdist_trim : ∀ k : Fin 3, |L_trim.head hne_trim k - L_trim.getLast hne_trim k| <= ((D_ends + 2 * s ^ 3 : ℕ) : ℤ) := by
    intro k
    have hd1 := abs_le.mp (hwalk_disp L0 j1 (by omega) (fun i hi => hadj_head i (by omega)) k)
    have hd2 := abs_le.mp (hwalk_disp L0.reverse j2 (by simp; omega) (fun i hi => hadj_tail i (by omega)) k)
    have hd0 := abs_le.mp (hdist0 k)
    rw [← List.head_eq_getElem_zero hne0, <- htrim_head] at hd1
    have hrev0 : L0.reverse[0]'(by simp; omega) = L0.getLast hne0 := by
      rw [← List.head_eq_getElem_zero (List.reverse_ne_nil_iff.mpr hne0), List.head_reverse]
    rw [hrev0, <- htrim_last_rev] at hd2
    have hj1z : (j1 : ℤ) <= ((s ^ 3 : ℕ) : ℤ) := by exact_mod_cast hj1_le
    have hj2z : (j2 : ℤ) <= ((s ^ 3 : ℕ) : ℤ) := by exact_mod_cast hj2_le
    rw [abs_le]; push_cast at hj1z hj2z ⊢; omega
  have hres : Nonempty (TrimConnectResult L_trim ev0 s B_box (D_ends + 2 * s ^ 3) B_sep) := by
    by_cases hsc : (T1.c, T1.h) = (T2.c, T2.h) /\ ∀ k ≠ T1.c, L_trim.head hne_trim k = L_trim.getLast hne_trim k
    . have hc : T1.c = T2.c := (Prod.mk.inj hsc.1).1
      have hh : T1.h = T2.h := (Prod.mk.inj hsc.1).2
      exact _q8 hv_trim hne_trim T1.c T1.h hsep1 ha1_c (by rwa [hc, hh]) hsc.2 hnc1 hbox_trim
    . exact _r5 hs hv_trim hne_trim (Nat.div_le_div_right (by omega))
        T1.c T2.c T1.h T2.h hsep1 hsep2 ha1_c ha2_c hsc hnc1 hnc2 hbox_trim hdist_trim
  obtain ⟨tc⟩ := hres
  let m : StageMeta :=
    ⟨tc.isShortcut, tc.L_out.getLast tc.hne_out, tc.L_out.head tc.hne_out, tc.inserted,
     tc.c1, tc.c2, tc.d1, tc.H1, tc.H2, tc.P, tc.Q, tc.a1g, tc.a2g,
     L0[j1]'(by omega), ds1, L0[L0.length - 1 - j2]'(by omega), ds2⟩
  have hev_in_trim : ∀ u v : Pt, ev0 = some s(u, v) -> s(u, v) ∈ _a2 L0 -> s(u, v) ∈ _a2 L_trim := by
    intro u v hev hmem
    have hna : ¬ Adjacent u v := by have := hv0.ev_nonadj _ hev; rwa [_p3] at this
    rw [_e3] at hmem
    rcases hmem with ⟨i, hi, heq⟩
    have hi_ge : j1 <= i := by
      by_contra hlt
      have ha := hadj_head i (by omega)
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      . exact hna (h1 ▸ h2 ▸ ha)
      . exact hna (_a4 (h1 ▸ h2 ▸ ha))
    have hi_le : i + 1 < L0.length - j2 := by
      by_contra hge
      have hrev := hadj_tail (L0.length - 2 - i) (by omega)
      simp only [List.getElem_reverse] at hrev
      have hrev' : Adjacent (L0[i + 1]'hi) (L0[i]'(by omega)) := by convert hrev using 2 <;> omega
      rcases Sym2.eq_iff.mp heq with ⟨hu, hv'⟩ | ⟨hu, hv'⟩
      . exact hna (hu ▸ hv' ▸ _a4 hrev')
      . exact hna (hu ▸ hv' ▸ hrev')
    rw [_e3]
    refine ⟨i - j1, by omega, ?_⟩
    simp only [L_trim, List.getElem_take, List.getElem_drop]
    have ha : j1 + (i - j1) = i := by omega
    have hb : j1 + (i - j1 + 1) = i + 1 := by omega
    simpa [ha, hb] using heq
  have hord_trim_loss : _d7 L0.toFinset <= _d7 L_trim.toFinset + 12 * (j1 + j2) := by
    have h1 := _s0 htrim_sub
    rw [List.toFinset_card_of_nodup hv0.nodup, List.toFinset_card_of_nodup hv_trim.nodup] at h1
    omega
  refine ⟨⟨tc.L_out, tc.ev_out, m, tc.mapPt, tc.valid, tc.hne_out, tc.len_ge, tc.close_adj,
    tc.ev_out_eq, fun u v hev hm => tc.ev_out_mem u v hev (hev_in_trim u v hev hm),
    by have := tc.len_lower; omega,
    by have := tc.len_upper; dsimp only [B_sep] at this; omega,
    by have := tc.ordAdj_bound; have := tc.len_lower; dsimp only [B_sep] at this; omega,
    tc.mapPt_shift_le, tc.inserted_len, rfl, by dsimp only [m]; omega, by dsimp only [m]; omega, ?_, ?_⟩⟩
  .
    have hb := tc.ints_bound
    refine ⟨fun k => ⟨(hb.1 k).1, (hb.1 k).2.1, (hb.1 k).2.2.1, (hb.1 k).2.2.2.1,
      (hb.1 k).2.2.2.2.1, (hb.1 k).2.2.2.2.2,
      by dsimp only [m]; exact le_trans (hbox0 _ (List.getElem_mem _) k) (by omega),
      by dsimp only [m]; exact le_trans (hbox0 _ (List.getElem_mem _) k) (by omega)⟩, hb.2.1, hb.2.2.1, hb.2.2.2⟩
  .
    unfold _e0
    have hut := tc.undo_trim (L0[j1]'(by omega)) (L0[L0.length - 1 - j2]'(by omega)) ds1 ds2
    dsimp only [m] at hut ⊢
    rw [hut]
    exact hreattach
end CollapsingWalks
namespace CollapsingWalks
open scoped Classical
open Filter Topology
lemma _q3 {L : List Pt} {u v : Pt}
    (hv : ValidPath L (some s(u, v))) (hne : L ≠ [])
    (hclose : Adjacent (L.getLast hne) (L.head hne))
    (hev_mem : s(u, v) ∈ _a2 L) :
    ∃ (W : List Pt) (hW_ne : W ≠ []),
      ValidPath W none ∧
      W.length = L.length ∧
      W.toFinset = L.toFinset ∧
      ((W.head hW_ne = u /\ W.getLast hW_ne = v) \/ (W.head hW_ne = v /\ W.getLast hW_ne = u)) ∧
      _a6 W = insert s(L.getLast hne, L.head hne) (_a6 L) := by
  rcases _e3.mp hev_mem with ⟨idx, hidx, heq⟩
  let A := L.take (idx + 1)
  let B := L.drop (idx + 1)
  have hL_eq : L = A ++ B := (List.take_append_drop (idx + 1) L).symm
  have hA_ne : A ≠ [] := by intro h; have := congrArg List.length h; rw [List.length_nil] at this; simp [A, Nat.min_eq_left (by omega : idx + 1 <= L.length)] at this
  have hB_ne : B ≠ [] := by intro h; have := congrArg List.length h; rw [List.length_nil] at this; simp [B] at this; omega
  have hA_head : A.head hA_ne = L.head hne := by
    rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]; simp [A]
  have hA_last : A.getLast hA_ne = L[idx]'(by omega) := by
    rw [List.getLast_eq_getElem]; simp only [A, List.getElem_take, List.length_take]; congr 1; omega
  have hB_head : B.head hB_ne = L[idx + 1]'hidx := by
    rw [List.head_eq_getElem_zero]; simp [B]
  have hB_last : B.getLast hB_ne = L.getLast hne := by
    rw [List.getLast_eq_getElem, List.getLast_eq_getElem]; simp only [B, List.getElem_drop, List.length_drop]
    congr 1; omega
  let W := B ++ A
  have hW_ne : W ≠ [] := List.append_ne_nil_of_left_ne_nil hB_ne _
  have hW_perm : W.Perm L := by rw [hL_eq]; exact List.perm_append_comm
  have hW_nd : W.Nodup := hW_perm.nodup_iff.mpr hv.nodup
  have hW_len : W.length = L.length := hW_perm.length_eq
  have hW_toF : W.toFinset = L.toFinset := by ext x; simp [hW_perm.mem_iff]
  have hparts := _a8 hv hL_eq
  have hA_adj : ∀ i (hi : i + 1 < A.length), Adjacent A[i] A[i + 1] := by
    intro i hi
    rcases hparts.1 i hi with ha | hbad
    . exact ha
    . exfalso
      have hsub := Option.some.inj hbad
      rw [heq] at hsub
      have hAi : A[i]'(by omega) = L[i]'(by simp [A] at hi; omega) := List.getElem_take
      have hAi1 : A[i + 1]'hi = L[i + 1]'(by simp [A] at hi; omega) := List.getElem_take
      rw [hAi, hAi1] at hsub
      have hi_lt : i + 1 < idx + 1 := by simp [A] at hi; omega
      rcases Sym2.eq_iff.mp hsub with ⟨h1, h2⟩ | ⟨h1, h2⟩
      . have := (List.Nodup.getElem_inj_iff hv.nodup).mp h1; have := (List.Nodup.getElem_inj_iff hv.nodup).mp h2; omega
      . have := (List.Nodup.getElem_inj_iff hv.nodup).mp h1; have := (List.Nodup.getElem_inj_iff hv.nodup).mp h2; omega
  have hB_adj : ∀ i (hi : i + 1 < B.length), Adjacent B[i] B[i + 1] := by
    intro i hi
    rcases hparts.2.1 i hi with ha | hbad
    . exact ha
    . exfalso
      have hsub := Option.some.inj hbad
      rw [heq] at hsub
      have hBi : B[i]'(by omega) = L[idx + 1 + i]'(by simp [B] at hi; omega) := List.getElem_drop
      have hBi1 : B[i + 1]'hi = L[idx + 1 + (i + 1)]'(by simp [B] at hi; omega) := List.getElem_drop
      rw [hBi, hBi1] at hsub
      rcases Sym2.eq_iff.mp hsub with ⟨h1, h2⟩ | ⟨h1, h2⟩
      . have := (List.Nodup.getElem_inj_iff hv.nodup).mp h1; have := (List.Nodup.getElem_inj_iff hv.nodup).mp h2; omega
      . have := (List.Nodup.getElem_inj_iff hv.nodup).mp h1; have := (List.Nodup.getElem_inj_iff hv.nodup).mp h2; omega
  have hvW : ValidPath W none :=
    _b3 hB_ne hA_ne hW_nd (fun _ h => by simp at h)
      (fun i hi => Or.inl (hB_adj i hi)) (fun i hi => Or.inl (hA_adj i hi))
      (Or.inl (by rw [hB_last, hA_head]; exact hclose))
  have hW_ends : (W.head hW_ne = u /\ W.getLast hW_ne = v) \/ (W.head hW_ne = v /\ W.getLast hW_ne = u) := by
    rw [List.head_append_of_ne_nil hB_ne, hB_head, List.getLast_append_of_ne_nil _ hA_ne, hA_last]
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    . exact Or.inr ⟨h2.symm, h1.symm⟩
    . exact Or.inl ⟨h1.symm, h2.symm⟩
  have hW_re : _a6 W = insert s(L.getLast hne, L.head hne) (_a6 L) := by
    unfold _a6
    rw [_b9 B A hB_ne hA_ne, hB_last, hA_head]
    have hpeL : _a2 L = insert s(L[idx]'(by omega), L[idx + 1]'hidx) (_a2 A ∪ _a2 B) := by
      conv_lhs => rw [hL_eq]
      rw [_b9 A B hA_ne hB_ne, hA_last, hB_head]
    rw [hpeL]
    have hna_uv : ¬ _s9 s(L[idx]'(by omega), L[idx + 1]'hidx) := by
      rw [← heq]; exact hv.ev_nonadj _ rfl
    ext e
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
    constructor
    . rintro ⟨rfl | heB | heA, hadj⟩
      . exact Or.inl rfl
      . exact Or.inr ⟨Or.inr (Or.inr heB), hadj⟩
      . exact Or.inr ⟨Or.inr (Or.inl heA), hadj⟩
    . rintro (rfl | ⟨he_eq | heA | heB, hadj⟩)
      . exact ⟨Or.inl rfl, hclose⟩
      . exact absurd (he_eq ▸ hadj) hna_uv
      . exact ⟨Or.inr (Or.inr heA), hadj⟩
      . exact ⟨Or.inr (Or.inl heB), hadj⟩
  exact ⟨W, hW_ne, hvW, hW_len, hW_toF, hW_ends, hW_re⟩
noncomputable def _n8 (m : ℕ) (Q : Fin m -> Pt) (v0 : Pt) : Finset Pt × Finset (Sym2 Pt) :=
  ((Finset.univ.image Q).image (· + v0),
   Finset.univ.image fun i : Fin m => s(Q i + v0, Q (finRotate m i) + v0))
lemma _r2 {L : List Pt} (hv : ValidPath L none) (hne : L ≠ [])
    (hclose : Adjacent (L.getLast hne) (L.head hne)) (hlen : 3 <= L.length) :
    let v0 := L.head hne
    let Q : Fin L.length -> Pt := fun i => L[i.val]'i.isLt - v0
    Q ∈ polygons L.length ∧
    Even L.length ∧
    _d7 (Finset.univ.image Q) = _d7 L.toFinset ∧
    _n8 L.length Q v0 = (L.toFinset, insert s(L.getLast hne, L.head hne) (_a6 L)) := by
  intro v0 Q
  have hQ_inj : Function.Injective Q := by
    intro i j heq
    have h1 : L[i.val]'i.isLt = L[j.val]'j.isLt := by
      have := congrArg (· + v0) heq; simpa [Q] using this
    exact Fin.ext ((List.Nodup.getElem_inj_iff hv.nodup).mp h1)
  have hQ_mem : Q ∈ polygons L.length := by
    refine ⟨by omega, hQ_inj, ?_, ?_⟩
    . intro i hi
      have hi0 : i.val = 0 := hi
      simp only [Q, hi0, <- List.head_eq_getElem_zero hne, v0, sub_self]
    . intro i
      have hrot := _b1 i
      by_cases hlast : i.val + 1 = L.length
      . have h0 : (finRotate L.length i).val = 0 := by rw [hrot, hlast, Nat.mod_self]
        dsimp only [Q]
        have hi_eq : L[i.val]'i.isLt = L.getLast hne := by rw [List.getLast_eq_getElem]; congr 1; omega
        have hj_eq : L[(finRotate L.length i).val]'(finRotate L.length i).isLt = L.head hne := by
          rw [List.head_eq_getElem_zero]; congr 1
        rw [hi_eq, hj_eq]
        exact _f6 (-v0) hclose
      . have hnext : (finRotate L.length i).val = i.val + 1 := by
          rw [hrot]; exact Nat.mod_eq_of_lt (by omega)
        dsimp only [Q]
        have hj_eq : L[(finRotate L.length i).val]'(finRotate L.length i).isLt = L[i.val + 1]'(by omega) := by
          congr 1
        rw [hj_eq]
        have hstep := hv.step_valid i.val (by omega)
        rcases hstep with ha | hbad
        . exact _f6 (-v0) ha
        . simp at hbad
  have hV_eq : (Finset.univ.image Q).image (· + v0) = L.toFinset := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_iff_getElem]
    constructor
    . rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i.val, i.isLt, by simp [Q]⟩
    . rintro ⟨i, hi, rfl⟩
      exact ⟨Q ⟨i, hi⟩, ⟨⟨i, hi⟩, rfl⟩, by simp [Q]⟩
  have hord : _d7 (Finset.univ.image Q) = _d7 L.toFinset := by
    rw [← hV_eq, _o1]
  have hE_eq : (Finset.univ.image fun i : Fin L.length => s(Q i + v0, Q (finRotate L.length i) + v0)) =
      insert s(L.getLast hne, L.head hne) (_a6 L) := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, _a6,
      Finset.mem_filter, _e3]
    constructor
    . rintro ⟨i, rfl⟩
      simp only [Q, sub_add_cancel]
      have hrot := _b1 i
      by_cases hlast : i.val + 1 = L.length
      . left
        have h0 : (finRotate L.length i).val = 0 := by rw [hrot, hlast, Nat.mod_self]
        have hi_eq : L[i.val]'i.isLt = L.getLast hne := by rw [List.getLast_eq_getElem]; congr 1; omega
        have hj_eq : L[(finRotate L.length i).val]'(finRotate L.length i).isLt = L.head hne := by
          rw [List.head_eq_getElem_zero]; congr 1
        rw [hi_eq, hj_eq]
      . right
        have hnext : (finRotate L.length i).val = i.val + 1 := by
          rw [hrot]; exact Nat.mod_eq_of_lt (by omega)
        have hj_eq : L[(finRotate L.length i).val]'(finRotate L.length i).isLt = L[i.val + 1]'(by omega) := by
          congr 1
        rw [hj_eq]
        refine ⟨⟨i.val, by omega, rfl⟩, ?_⟩
        rcases hv.step_valid i.val (by omega) with ha | hbad
        . exact ha
        . simp at hbad
    . rintro (rfl | ⟨⟨i, hi, rfl⟩, _⟩)
      . refine ⟨⟨L.length - 1, by omega⟩, ?_⟩
        simp only [Q, sub_add_cancel]
        have h0 : (finRotate L.length ⟨L.length - 1, by omega⟩).val = 0 := by
          rw [_b1]; dsimp only; rw [Nat.sub_add_cancel (by omega : 1 <= L.length), Nat.mod_self]
        have hj_eq : L[(finRotate L.length ⟨L.length - 1, by omega⟩).val]'(finRotate L.length _).isLt = L.head hne := by
          rw [List.head_eq_getElem_zero]; congr 1
        rw [hj_eq, <- List.getLast_eq_getElem hne]
      . refine ⟨⟨i, by omega⟩, ?_⟩
        simp only [Q, sub_add_cancel]
        have hnext : (finRotate L.length ⟨i, by omega⟩).val = i + 1 := by
          rw [_b1]; exact Nat.mod_eq_of_lt hi
        have hj_eq : L[(finRotate L.length ⟨i, by omega⟩).val]'(finRotate L.length _).isLt = L[i + 1]'hi := by
          congr 1
        rw [hj_eq]
  exact ⟨hQ_mem, _u8 hQ_mem, hord, Prod.ext hV_eq hE_eq⟩
def _m0 {α : Type*} {K : ℕ} (f : Fin K -> Option α) : List α :=
  (List.finRange K).filterMap f
lemma _j2 {α : Type*} {K : ℕ} {l : List α} (hl : l.length <= K) :
    ∃ f : Fin K -> Option α, _m0 f = l := by
  refine ⟨fun i => if h : i.val < l.length then some (l[i.val]'h) else none, ?_⟩
  unfold _m0
  have hsplit : List.finRange K =
      ((List.finRange l.length).map fun i => ⟨i.val, by omega⟩) ++
      ((List.finRange (K - l.length)).map fun i => ⟨l.length + i.val, by omega⟩) := by
    refine List.ext_getElem ?_ fun k hk1 hk2 => ?_
    . simp; omega
    . simp only [List.getElem_finRange, List.getElem_append, List.length_map, List.length_finRange,
        List.getElem_map]
      split_ifs <;> (apply Fin.ext; simp; try omega)
  rw [hsplit, List.filterMap_append]
  have h2 : (((List.finRange (K - l.length)).map fun i => (⟨l.length + i.val, by omega⟩ : Fin K)).filterMap
      fun i => if h : i.val < l.length then some (l[i.val]'h) else none) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    simp only [show ¬ (l.length + i.val < l.length) by omega, ↓reduceDIte]
  rw [h2, List.append_nil]
  have h1 : (((List.finRange l.length).map fun i => (⟨i.val, by omega⟩ : Fin K)).filterMap
      fun i => if h : i.val < l.length then some (l[i.val]'h) else none) = l := by
    rw [List.filterMap_map]
    have hfun : ((fun i : Fin K => if h : i.val < l.length then some (l[i.val]'h) else none) ∘
        fun i : Fin l.length => (⟨i.val, by omega⟩ : Fin K)) = fun i => some (l[i.val]'i.isLt) := by
      ext i; simp [i.isLt]
    have hfm : ∀ (xs : List (Fin l.length)) (g : Fin l.length -> α),
        xs.filterMap (fun i => some (g i)) = xs.map g := fun xs g => by induction xs <;> simp [*]
    rw [hfun, hfm]
    refine List.ext_getElem (by simp) fun k hk1 hk2 => by simp
  exact h1
noncomputable def _g2 (M K : ℕ) : Finset StageMeta :=
  let B := _m6 M
  let I := Finset.Icc (-(M : ℤ)) (M : ℤ)
  let Pl := (Finset.univ : Finset (Fin 3)) ×ˢ I
  let Ins := (Finset.univ : Finset (Fin 8 -> Option (Fin 3 × I)))
  let Ds := (Finset.univ : Finset (Fin K -> Option (Fin 6)))
  let A1 := (Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset (Fin 3)) ×ˢ
            (Finset.univ : Finset (Fin 3)) ×ˢ (Finset.univ : Finset (Fin 3))
  let A2 := B ×ˢ B ×ˢ B ×ˢ B ×ˢ B ×ˢ B ×ˢ B ×ˢ B
  let A3 := I ×ˢ I ×ˢ Ins ×ˢ Ds ×ˢ Ds
  (A1 ×ˢ A2 ×ˢ A3).image fun x =>
    let ⟨⟨isSc, c1, c2, d1⟩, ⟨cl, ch, P, Q, a1g, a2g, a1t, a2t⟩, ⟨H1, H2, fIns, fDs1, fDs2⟩⟩ := x
    ⟨isSc, cl, ch,
     (_m0 fIns).map fun p => (p.1, p.2.val),
     c1, c2, d1, H1, H2, P, Q, a1g, a2g, a1t, _m0 fDs1, a2t, _m0 fDs2⟩
lemma _q9 {M K : ℕ} {m : StageMeta}
    (hins_len : m.inserted.length <= 8) (hds1 : m.ds1.length <= K) (hds2 : m.ds2.length <= K)
    (hpts : ∀ k : Fin 3, |m.closeLast k| <= (M : ℤ) /\ |m.closeHead k| <= (M : ℤ) ∧
      |m.P k| <= (M : ℤ) /\ |m.Q k| <= (M : ℤ) /\ |m.a1g k| <= (M : ℤ) /\ |m.a2g k| <= (M : ℤ) ∧
      |m.a1_trim k| <= (M : ℤ) /\ |m.a2_trim k| <= (M : ℤ))
    (hH1 : |m.H1| <= (M : ℤ)) (hH2 : |m.H2| <= (M : ℤ))
    (hins_b : ∀ pl ∈ m.inserted, |pl.2| <= (M : ℤ)) :
    m ∈ _g2 M K := by
  let I := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hmemI : ∀ z : ℤ, |z| <= (M : ℤ) -> z ∈ I := fun z hz => Finset.mem_Icc.mpr (abs_le.mp hz)
  let insSub : List (Fin 3 × I) := m.inserted.pmap (fun p hp => (p.1, ⟨p.2, hmemI p.2 (hins_b p hp)⟩)) (fun _ h => h)
  have hins_sub_len : insSub.length <= 8 := by simpa [insSub] using hins_len
  obtain ⟨fIns, hfIns⟩ := _j2 hins_sub_len
  obtain ⟨fDs1, hfDs1⟩ := _j2 hds1
  obtain ⟨fDs2, hfDs2⟩ := _j2 hds2
  have hins_eq : (_m0 fIns).map (fun p : Fin 3 × I => (p.1, p.2.val)) = m.inserted := by
    rw [hfIns]
    refine List.ext_getElem (by simp [insSub]) fun i hi1 hi2 => by
      simp [insSub]
  unfold _g2
  rw [Finset.mem_image]
  refine ⟨⟨⟨m.isShortcut, m.c1, m.c2, m.d1⟩,
    ⟨m.closeLast, m.closeHead, m.P, m.Q, m.a1g, m.a2g, m.a1_trim, m.a2_trim⟩,
    ⟨m.H1, m.H2, fIns, fDs1, fDs2⟩⟩, ?_, ?_⟩
  . simp only [Finset.mem_product, Finset.mem_univ, true_and, and_true, _o3]
    exact ⟨⟨fun k => (hpts k).1, fun k => (hpts k).2.1, fun k => (hpts k).2.2.1,
            fun k => (hpts k).2.2.2.1, fun k => (hpts k).2.2.2.2.1, fun k => (hpts k).2.2.2.2.2.1,
            fun k => (hpts k).2.2.2.2.2.2.1, fun k => (hpts k).2.2.2.2.2.2.2⟩,
           hmemI m.H1 hH1, hmemI m.H2 hH2⟩
  . cases m; dsimp only at hins_eq hfDs1 hfDs2 ⊢; rw [hfDs1, hfDs2, hins_eq]
lemma _s3 (M K : ℕ) :
    (_g2 M K).card <= 54 * (2 * M + 1) ^ 26 * (1 + 3 * (2 * M + 1)) ^ 8 * 7 ^ (2 * K) := by
  unfold _g2
  refine (Finset.card_image_le).trans ?_
  have hI : (Finset.Icc (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 := by simp; omega
  have hB : (_m6 M).card = (2 * M + 1) ^ 3 := _p6 M
  simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_option, Fintype.card_prod, Fintype.card_coe, hI, hB]
  have hpow : 7 ^ K * 7 ^ K = 7 ^ (2 * K) := by rw [← pow_add, two_mul]
  rw [show 2 * (3 * (3 * 3)) = 54 by norm_num]
  have h26 : (2 * M + 1) ^ 3 * ((2 * M + 1) ^ 3 * ((2 * M + 1) ^ 3 * ((2 * M + 1) ^ 3 *
      ((2 * M + 1) ^ 3 * ((2 * M + 1) ^ 3 * ((2 * M + 1) ^ 3 * (2 * M + 1) ^ 3)))))) *
      ((2 * M + 1) * (2 * M + 1)) = (2 * M + 1) ^ 26 := by ring
  calc 54 *
      ((2 * M + 1) ^ 3 * ((2 * M + 1) ^ 3 * ((2 * M + 1) ^ 3 * ((2 * M + 1) ^ 3 *
        ((2 * M + 1) ^ 3 * ((2 * M + 1) ^ 3 * ((2 * M + 1) ^ 3 * (2 * M + 1) ^ 3)))))) *
        ((2 * M + 1) * ((2 * M + 1) * ((3 * (2 * M + 1) + 1) ^ 8 * ((6 + 1) ^ K * (6 + 1) ^ K)))))
      = 54 * ((2 * M + 1) ^ 3 * ((2 * M + 1) ^ 3 * ((2 * M + 1) ^ 3 * ((2 * M + 1) ^ 3 *
          ((2 * M + 1) ^ 3 * ((2 * M + 1) ^ 3 * ((2 * M + 1) ^ 3 * (2 * M + 1) ^ 3)))))) *
          ((2 * M + 1) * (2 * M + 1))) * (1 + 3 * (2 * M + 1)) ^ 8 * (7 ^ K * 7 ^ K) := by ring
    _ = 54 * (2 * M + 1) ^ 26 * (1 + 3 * (2 * M + 1)) ^ 8 * 7 ^ (2 * K) := by rw [h26, hpow]
    _ <= _ := le_rfl
def _b7 {n : ℕ} (w : Fin (n + 1) -> Pt) : List Pt :=
  (List.finRange (n + 1)).map w
lemma _i7 {n : ℕ} (w : Fin (n + 1) -> Pt) : (_b7 w).length = n + 1 := by
  simp [_b7]
lemma _e9 {n : ℕ} (w : Fin (n + 1) -> Pt) : _b7 w ≠ [] := by
  intro h; have := congrArg List.length h; simp [_b7] at this
lemma _i1 {n : ℕ} {w : Fin (n + 1) -> Pt} (hinj : Function.Injective w) :
    (_b7 w).Nodup :=
  (List.nodup_finRange (n + 1)).map hinj
lemma _d9 {n : ℕ} (w : Fin (n + 1) -> Pt) :
    (_b7 w).toFinset = Finset.univ.image w := by
  ext x; simp [_b7]
lemma _i8 {n : ℕ} (w : Fin (n + 1) -> Pt) :
    (_b7 w).head (_e9 w) = w ⟨0, Nat.zero_lt_succ n⟩ := by
  rw [List.head_eq_getElem_zero]; simp [_b7]
lemma _g4 {n : ℕ} (w : Fin (n + 1) -> Pt) :
    (_b7 w).getLast (_e9 w) = w (Fin.last n) := by
  rw [List.getLast_eq_getElem]; simp [_b7, Fin.last]
lemma _k2 {n : ℕ} {w : Fin (n + 1) -> Pt}
    (hadj : ∀ i : Fin n, Adjacent (w i.castSucc) (w i.succ)) :
    ∀ i (hi : i + 1 < (_b7 w).length), Adjacent (_b7 w)[i] (_b7 w)[i + 1] := by
  intro i hi
  simp only [_b7, List.length_map, List.length_finRange] at hi
  simp only [_b7, List.getElem_map, List.getElem_finRange]
  exact hadj ⟨i, by omega⟩
lemma _l7 {n : ℕ} {w1 w2 : Fin (n + 1) -> Pt}
    (h : _b7 w1 = _b7 w2) : w1 = w2 := by
  funext i
  have := congrArg (fun L => L[i.val]?) h
  simp [_b7, i.isLt] at this
  exact this
def _k5 (n : ℕ) : ℕ := max 10 (Nat.sqrt (Nat.sqrt n))
def _k0 (n : ℕ) : ℕ :=
  1200000 * (n / _k5 n) + 200 * (_k5 n) ^ 3 + 100 * (Nat.log 2 (12 * n + 4001) + 1) + 1000000
lemma _r9 : Tendsto (fun n : ℕ => (_k5 n : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨m, hm⟩ := exists_nat_gt B
  refine ⟨m ^ 4, fun n hn => ?_⟩
  have h1 : m ^ 2 <= Nat.sqrt n := by
    rw [Nat.le_sqrt]; calc m ^ 2 * m ^ 2 = m ^ 4 := by ring
      _ <= n := hn
  have h2 : m <= Nat.sqrt (Nat.sqrt n) := by
    rw [Nat.le_sqrt]; calc m * m = m ^ 2 := by ring
      _ <= Nat.sqrt n := h1
  have h3 : m <= _k5 n := le_trans h2 (le_max_right _ _)
  exact le_trans hm.le (by exact_mod_cast h3)
lemma _p9 : Tendsto (fun n : ℕ => (_k0 n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hinvS : Tendsto (fun n : ℕ => (1 : ℝ) / (_k5 n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop _r9
  have h1 : Tendsto (fun n : ℕ => (1200000 : ℝ) * ((n / _k5 n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ (by simpa using hinvS.const_mul 1200000)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hs_pos : (0 : ℝ) < (_k5 n : ℝ) := by
      have : 10 <= _k5 n := le_max_left _ _; exact_mod_cast (by omega : 0 < _k5 n)
    have hdiv : ((n / _k5 n : ℕ) : ℝ) <= (n : ℝ) / (_k5 n : ℝ) := by
      rw [le_div_iff₀ hs_pos]
      exact_mod_cast Nat.div_mul_le_self n (_k5 n)
    calc (1200000 : ℝ) * ((n / _k5 n : ℕ) : ℝ) / (n : ℝ)
        <= (1200000 : ℝ) * ((n : ℝ) / (_k5 n : ℝ)) / (n : ℝ) := by gcongr
      _ = 1200000 * (_k5 n : ℝ)⁻¹ := by field_simp [hn_pos.ne']
  have h2 : Tendsto (fun n : ℕ => (200 : ℝ) * ((_k5 n) ^ 3 : ℕ) / (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ (by simpa using hinvS.const_mul 200)
    filter_upwards [eventually_ge_atTop (10 ^ 4)] with n hn
    have hge10 : 10 <= Nat.sqrt (Nat.sqrt n) := by
      have hsq : 100 <= Nat.sqrt n := by rw [Nat.le_sqrt]; omega
      rw [Nat.le_sqrt]; omega
    have hs_eq : _k5 n = Nat.sqrt (Nat.sqrt n) := max_eq_right hge10
    have hs4_le : (_k5 n) ^ 4 <= n := by
      rw [hs_eq]
      have ha : Nat.sqrt (Nat.sqrt n) * Nat.sqrt (Nat.sqrt n) <= Nat.sqrt n := Nat.sqrt_le _
      have hb : Nat.sqrt n * Nat.sqrt n <= n := Nat.sqrt_le _
      calc (Nat.sqrt (Nat.sqrt n)) ^ 4
          = (Nat.sqrt (Nat.sqrt n) * Nat.sqrt (Nat.sqrt n)) * (Nat.sqrt (Nat.sqrt n) * Nat.sqrt (Nat.sqrt n)) := by ring
        _ <= Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul ha ha
        _ <= n := hb
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hs_pos : (0 : ℝ) < (_k5 n : ℝ) := by exact_mod_cast (by have := le_max_left 10 (Nat.sqrt (Nat.sqrt n)); omega : 0 < _k5 n)
    have hs4_r : (_k5 n : ℝ) ^ 4 <= (n : ℝ) := by exact_mod_cast hs4_le
    rw [Nat.cast_pow, div_le_iff₀ hn_pos]
    have hmul : (_k5 n : ℝ) ^ 3 <= (_k5 n : ℝ)⁻¹ * (n : ℝ) := by
      rw [inv_mul_eq_div, le_div_iff₀ hs_pos]
      calc (_k5 n : ℝ) ^ 3 * (_k5 n : ℝ) = (_k5 n : ℝ) ^ 4 := by ring
        _ <= (n : ℝ) := hs4_r
    linarith
  have h3 : Tendsto (fun n : ℕ => (100 : ℝ) * ((Nat.log 2 (12 * n + 4001) + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have hlog_raw : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hlin : Tendsto (fun n : ℕ => (12 * (n : ℝ) + 4001)) atTop atTop :=
      (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
    have hlog_div : Tendsto (fun n : ℕ => (20000 / Real.log 2) * (Real.log (12 * (n : ℝ) + 4001) / (12 * (n : ℝ) + 4001)) + 100 / (n : ℝ)) atTop (𝓝 0) := by
      have ha := (hlog_raw.comp hlin).const_mul (20000 / Real.log 2)
      have hb : Tendsto (fun n : ℕ => (100 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using ha.add hb
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hlog_div
    filter_upwards [eventually_ge_atTop 100] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h2pow : (2 : ℝ) ^ (Nat.log 2 (12 * n + 4001)) <= (12 * (n : ℝ) + 4001) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : 12 * n + 4001 ≠ 0)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_le : (Nat.log 2 (12 * n + 4001) : ℝ) <= Real.log (12 * (n : ℝ) + 4001) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]
      have := Real.log_le_log (by positivity) h2pow
      rwa [Real.log_pow] at this
    have hdom : 12 * (n : ℝ) + 4001 <= 200 * (n : ℝ) := by
      have : (100 : ℝ) <= (n : ℝ) := by exact_mod_cast hn
      linarith
    have hlog_nn : 0 <= Real.log (12 * (n : ℝ) + 4001) := Real.log_nonneg (by linarith)
    have hfrac : Real.log (12 * (n : ℝ) + 4001) / (n : ℝ) <= 200 * (Real.log (12 * (n : ℝ) + 4001) / (12 * (n : ℝ) + 4001)) := by
      rw [mul_div_assoc', div_le_div_iff₀ hn_pos (by linarith)]
      nlinarith
    push_cast
    rw [mul_add, add_div, mul_one]
    gcongr
    calc (100 : ℝ) * (Nat.log 2 (12 * n + 4001) : ℝ) / (n : ℝ)
        <= (100 : ℝ) * (Real.log (12 * (n : ℝ) + 4001) / Real.log 2) / (n : ℝ) := by gcongr
      _ = (100 / Real.log 2) * (Real.log (12 * (n : ℝ) + 4001) / (n : ℝ)) := by ring
      _ <= (100 / Real.log 2) * (200 * (Real.log (12 * (n : ℝ) + 4001) / (12 * (n : ℝ) + 4001))) := by gcongr
      _ = (20000 / Real.log 2) * (Real.log (12 * (n : ℝ) + 4001) / (12 * (n : ℝ) + 4001)) := by ring
  have h4 : Tendsto (fun n : ℕ => (1000000 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsum := (((h1.add h2).add h3).add h4)
  simp only [add_zero] at hsum
  refine hsum.congr' (Eventually.of_forall fun n => ?_)
  unfold _k0
  push_cast
  ring
private lemma _r8 (M K : ℕ) :
    ∃ AuxSpace : Finset (Pt × Pt × StageMeta × StageMeta),
      AuxSpace.card <= (2 * M + 1) ^ 6 *
        (54 * (2 * M + 1) ^ 26 * (1 + 3 * (2 * M + 1)) ^ 8 * 7 ^ (2 * K)) ^ 2 ∧
      ∀ (v0 t : Pt) (m1 m2 : StageMeta),
        (∀ k : Fin 3, |v0 k| <= (M : ℤ)) →
        (∀ k : Fin 3, |t k| <= (M : ℤ)) →
        m1 ∈ _g2 M K →
        m2 ∈ _g2 M K →
        (v0, t, m1, m2) ∈ AuxSpace := by
  refine ⟨(_m6 M) ×ˢ (_m6 M) ×ˢ (_g2 M K) ×ˢ (_g2 M K), ?_, ?_⟩
  . have hB : (_m6 M).card = (2 * M + 1) ^ 3 := _p6 M
    have hm := _s3 M K
    simp only [Finset.card_product, hB]
    have h1 : (2 * M + 1) ^ 3 * ((2 * M + 1) ^ 3 * ((_g2 M K).card * (_g2 M K).card)) =
        (2 * M + 1) ^ 6 * ((_g2 M K).card) ^ 2 := by ring
    rw [h1]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 2)
  . intro v0 t m1 m2 hv0 ht hm1 hm2
    exact Finset.mem_product.mpr ⟨_o3.mpr hv0,
      Finset.mem_product.mpr ⟨_o3.mpr ht, Finset.mem_product.mpr ⟨hm1, hm2⟩⟩⟩
private lemma _t6 (n : ℕ) :
    ∃ AuxSpace : Finset (Pt × Pt × StageMeta × StageMeta),
      AuxSpace.card <= 2 ^ (_k0 n) ∧
      ∀ (v0 t : Pt) (m1 m2 : StageMeta),
        (∀ k : Fin 3, |v0 k| <= ((6 * n + 2000 : ℕ) : ℤ)) →
        (∀ k : Fin 3, |t k| <= ((6 * n + 2000 : ℕ) : ℤ)) →
        m1 ∈ _g2 (6 * n + 2000) ((_k5 n) ^ 3) →
        m2 ∈ _g2 (6 * n + 2000) ((_k5 n) ^ 3) →
        (v0, t, m1, m2) ∈ AuxSpace := by
  obtain ⟨AuxSpace, haux_le, hmem⟩ := _r8 (6 * n + 2000) ((_k5 n) ^ 3)
  refine ⟨AuxSpace, ?_, hmem⟩
  let s := _k5 n
  have h2M : 2 * (6 * n + 2000) + 1 = 12 * n + 4001 := by omega
  rw [h2M] at haux_le
  let L := Nat.log 2 (12 * n + 4001) + 1
  have hlt2 : 12 * n + 4001 < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) _
  have h1_3 : 1 + 3 * (12 * n + 4001) <= 4 * 2 ^ L := by omega
  have h54 : 54 ^ 2 <= 2 ^ 12 := by norm_num
  have h7 : 7 ^ (4 * s ^ 3) <= (2 ^ 3) ^ (4 * s ^ 3) := Nat.pow_le_pow_left (by norm_num) _
  have hbase1 : (12 * n + 4001) ^ 58 <= (2 ^ L) ^ 58 := Nat.pow_le_pow_left hlt2.le _
  have hbase2 : (1 + 3 * (12 * n + 4001)) ^ 16 <= (4 * 2 ^ L) ^ 16 := Nat.pow_le_pow_left h1_3 _
  have hstep : (12 * n + 4001) ^ 6 *
      (54 * (12 * n + 4001) ^ 26 * (1 + 3 * (12 * n + 4001)) ^ 8 * 7 ^ (2 * s ^ 3)) ^ 2 ≤
      2 ^ (12 + 32 + 74 * L + 12 * s ^ 3) := by
    calc (12 * n + 4001) ^ 6 *
          (54 * (12 * n + 4001) ^ 26 * (1 + 3 * (12 * n + 4001)) ^ 8 * 7 ^ (2 * s ^ 3)) ^ 2
        = 54 ^ 2 * (12 * n + 4001) ^ 58 * (1 + 3 * (12 * n + 4001)) ^ 16 * 7 ^ (4 * s ^ 3) := by ring
      _ <= 2 ^ 12 * (2 ^ L) ^ 58 * (4 * 2 ^ L) ^ 16 * (2 ^ 3) ^ (4 * s ^ 3) := by
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h54 hbase1) hbase2) h7
      _ = 2 ^ 12 * 2 ^ (L * 58) * (2 ^ 32 * 2 ^ (L * 16)) * 2 ^ (3 * (4 * s ^ 3)) := by
          rw [mul_pow, <- pow_mul, <- pow_mul, <- pow_mul, show (4 : ℕ) ^ 16 = 2 ^ 32 by norm_num]
      _ = 2 ^ (12 + 32 + 74 * L + 12 * s ^ 3) := by
          rw [← pow_add 2 12 (L * 58), <- pow_add 2 32 (L * 16), <- pow_add 2, <- pow_add 2,
            show 12 + L * 58 + (32 + L * 16) + 3 * (4 * s ^ 3) = 12 + 32 + 74 * L + 12 * s ^ 3 by omega]
  have hexp : 12 + 32 + 74 * L + 12 * s ^ 3 <= _k0 n := by
    unfold _k0; dsimp only [L, s]; omega
  exact (haux_le.trans hstep).trans (Nat.pow_le_pow_right (by omega) hexp)
set_option maxHeartbeats 1200000 in
private lemma _u5 {n s R M_box : ℕ} {v : Pt}
    (AuxSpace : Finset (Pt × Pt × StageMeta × StageMeta))
    (hAux_mem : ∀ (v0 t : Pt) (m1 m2 : StageMeta),
      (∀ k : Fin 3, |v0 k| <= ((6 * n + 2000 : ℕ) : ℤ)) →
      (∀ k : Fin 3, |t k| <= ((6 * n + 2000 : ℕ) : ℤ)) →
      m1 ∈ _g2 (6 * n + 2000) ((_k5 n) ^ 3) →
      m2 ∈ _g2 (6 * n + 2000) ((_k5 n) ^ 3) →
      (v0, t, m1, m2) ∈ AuxSpace)
    (hn8 : 10 ^ 8 <= n) (hs_ge : 2000000 <= s) (hs_eq : s = _k5 n)
    (hs3_small : 1000 * s ^ 3 <= n) (hR_le : R <= 2 * s ^ 3)
    (hR_big : (n + 1) ^ 2 + 7 < (2 * R + 1) ^ 3) (hM_eq : M_box = 6 * n + 2000)
    (w1 w2 : Fin (n + 1) -> Pt) (hw1 : w1 ∈ walks n) (hw2 : w2 ∈ walks n)
    (hv1 : w1 (Fin.last n) = v) (hv2 : w2 (Fin.last n) = v) :
    ∃ (k : ℕ) (Q : Fin (2 * k) -> Pt) (aux : Pt × Pt × StageMeta × StageMeta),
      k ∈ Finset.Icc (n - _k0 n) (n + _k0 n) ∧
      Q ∈ polygons (2 * k) ∧
      aux ∈ AuxSpace ∧
      walkContacts w1 + walkContacts w2 <= polygonContacts Q + _k0 n ∧
      _e0 aux.2.2.1 (_e0 aux.2.2.2 (_n8 (2 * k) Q aux.1)) =
        ((_b7 w1 ++ (_b7 (fun i => w2 i + aux.2.1)).reverse).toFinset,
         _a6 (_b7 w1 ++ (_b7 (fun i => w2 i + aux.2.1)).reverse)) ∧
      Disjoint (Finset.univ.image w1) ((Finset.univ.image w2).image (· + aux.2.1)) ∧
      ¬ Adjacent v (v + aux.2.1) := by
  have hs_le_s3 : s <= s ^ 3 := le_self_pow₀ (by omega) (by omega)
  have hcard1 : (Finset.univ.image w1).card = n + 1 := by
    rw [Finset.card_image_of_injective _ hw1.2.1, Finset.card_univ, Fintype.card_fin]
  have hcard2 : (Finset.univ.image w2).card = n + 1 := by
    rw [Finset.card_image_of_injective _ hw2.2.1, Finset.card_univ, Fintype.card_fin]
  obtain ⟨t, ht_box, ht_ne0, ht_na, ht_disj⟩ :=
    _m8 (Finset.univ.image w1) (Finset.univ.image w2) R
      (by rw [hcard1, hcard2, <- sq]; exact hR_big)
  have ht_na_v : ¬ Adjacent v (v + t) := fun ha => ht_na (by
    have := _f6 (-v) ha; simpa using this)
  let w2t : Fin (n + 1) -> Pt := fun i => w2 i + t
  have hw2t_inj : Function.Injective w2t := fun i j h => hw2.2.1 (add_left_injective t h)
  have hw2t_adj : ∀ i : Fin n, Adjacent (w2t i.castSucc) (w2t i.succ) :=
    fun i => _f6 t (hw2.2.2 i)
  let L1 := _b7 w1
  let L2 := _b7 w2t
  let L0 := L1 ++ L2.reverse
  have hL1_ne : L1 ≠ [] := _e9 w1
  have hL2_ne : L2 ≠ [] := _e9 w2t
  have hL2r_ne : L2.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hL2_ne
  have hL0_ne : L0 ≠ [] := List.append_ne_nil_of_left_ne_nil hL1_ne _
  have hL0_len : L0.length = 2 * n + 2 := by simp [L0, L1, L2, _i7]; omega
  have hL12_disj : ∀ a ∈ L1, ∀ b ∈ L2.reverse, a ≠ b := by
    intro a ha b hb heq
    subst heq
    have h1 : a ∈ Finset.univ.image w1 := _d9 w1 ▸ List.mem_toFinset.mpr ha
    have h2 : a ∈ (Finset.univ.image w2).image (· + t) := by
      have hb' := List.mem_reverse.mp hb
      rw [← List.mem_toFinset, _d9] at hb'
      simpa [w2t, Finset.image_image] using hb'
    exact Finset.disjoint_left.mp ht_disj h1 h2
  have hL0_nd : L0.Nodup := List.nodup_append.mpr
    ⟨_i1 hw1.2.1, List.nodup_reverse.mpr (_i1 hw2t_inj), hL12_disj⟩
  have hv0 : ValidPath L0 (some s(v, v + t)) := by
    refine _b3 hL1_ne hL2r_ne hL0_nd
      (fun e he => by simp only [Option.some.injEq] at he; subst he; exact ht_na_v)
      (fun i hi => Or.inl (_k2 hw1.2.2 i hi))
      (_i5 fun i hi => Or.inl (_k2 hw2t_adj i hi)) ?_
    right
    rw [_g4, hv1, List.head_reverse, _g4]
    simp [w2t, hv2]
  have hev0_mem : s(v, v + t) ∈ _a2 L0 := by
    rw [_b9 L1 L2.reverse hL1_ne hL2r_ne, _g4, hv1,
      List.head_reverse, _g4]
    simp [w2t, hv2]
  have hL0_head : L0.head hL0_ne = 0 := by
    rw [List.head_append_of_ne_nil hL1_ne, _i8]; exact hw1.1
  have hL0_last : L0.getLast hL0_ne = t := by
    rw [List.getLast_append_of_ne_nil _ hL2r_ne, List.getLast_reverse, _i8]
    change w2 0 + t = t
    rw [hw2.1, zero_add]
  have hadj_h0 : ∀ i (hi : i < s ^ 3), Adjacent (L0[i]'(by omega)) (L0[i + 1]'(by omega)) := by
    intro i hi
    have h1 : i < L1.length := by simp [L1, _i7]; omega
    have h2 : i + 1 < L1.length := by simp [L1, _i7]; omega
    simp only [L0, List.getElem_append_left h1, List.getElem_append_left h2]
    exact _k2 hw1.2.2 i h2
  have hadj_t0 : ∀ i (hi : i < s ^ 3), Adjacent (L0.reverse[i]'(by simp; omega)) (L0.reverse[i + 1]'(by simp; omega)) := by
    intro i hi
    have hrev : L0.reverse = L2 ++ L1.reverse := by simp [L0, List.reverse_append]
    have h1 : i < L2.length := by simp [L2, _i7]; omega
    have h2 : i + 1 < L2.length := by simp [L2, _i7]; omega
    simp only [hrev, List.getElem_append_left h1, List.getElem_append_left h2]
    exact _k2 hw2t_adj i h2
  have hbox0 : ∀ x ∈ L0, ∀ k : Fin 3, |x k| <= ((n + R : ℕ) : ℤ) := by
    intro x hx k
    have htk := abs_le.mp (ht_box k)
    rcases List.mem_append.mp hx with hx1 | hx2
    . rcases List.mem_map.mp hx1 with ⟨i, _, rfl⟩
      have := abs_le.mp (_j8 hw1 i k)
      rw [abs_le]; push_cast; omega
    . rcases List.mem_map.mp (List.mem_reverse.mp hx2) with ⟨i, _, rfl⟩
      have := abs_le.mp (_j8 hw2 i k)
      simp only [w2t, Pi.add_apply]; rw [abs_le]; push_cast; omega
  have hdist0 : ∀ k : Fin 3, |L0.head hL0_ne k - L0.getLast hL0_ne k| <= (R : ℤ) := by
    intro k; rw [hL0_head, hL0_last]
    have := abs_le.mp (ht_box k); simp only [Pi.zero_apply, zero_sub, abs_neg]; rw [abs_le]; omega
  obtain ⟨st1⟩ := _p8 (B_box := n + R) (D_ends := R)
    (by omega) hv0 hL0_ne (by omega) hadj_h0 hadj_t0 hbox0 hdist0
  have hev1_mem : s(st1.mapPt v, st1.mapPt (v + t)) ∈ _a2 st1.L_out :=
    st1.ev_out_mem v (v + t) rfl hev0_mem
  have hv1_out : ValidPath st1.L_out (some s(st1.mapPt v, st1.mapPt (v + t))) := by
    have := st1.valid; rw [st1.ev_out_eq] at this; simpa [Sym2.map_mk] using this
  obtain ⟨W, hW_ne, hvW, hW_len, hW_toF, hW_ends, hW_re⟩ :=
    _q3 hv1_out st1.hne_out st1.close_adj hev1_mem
  have hdiv_3n : (3 * n) / s <= 3 * (n / s) + 2 := by
    have hq := Nat.div_add_mod n s
    have hm := Nat.mod_lt n (by omega : 0 < s)
    have : 3 * n < (3 * (n / s) + 3) * s := by nlinarith
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr this)
  have hdiv_L0 : L0.length / s <= 3 * (n / s) + 2 :=
    (Nat.div_le_div_right (by omega : L0.length <= 3 * n)).trans hdiv_3n
  have hW_len_le : W.length <= 3 * n := by
    have h1 := st1.len_upper
    have hns_big : 2000000 * (n / s) <= n :=
      le_trans (Nat.mul_le_mul_right _ hs_ge) (by rw [mul_comm]; exact Nat.div_mul_le_self n s)
    omega
  have hdiv_W : W.length / s <= 3 * (n / s) + 2 :=
    (Nat.div_le_div_right hW_len_le).trans hdiv_3n
  have hW_len_ge : 2 * s ^ 3 + 10 <= W.length := by have := st1.len_lower; omega
  have hW_adj : ∀ i (hi : i + 1 < W.length), Adjacent W[i] W[i + 1] := fun i hi => by
    rcases hvW.step_valid i hi with ha | hbad
    . exact ha
    . simp at hbad
  have hW_head_box : ∀ k : Fin 3, |W.head hW_ne k| <= (n : ℤ) + (R : ℤ) + 24 := by
    intro k
    have hv_b : |v k| <= (n : ℤ) := by rw [← hv1]; exact _j8 hw1 (Fin.last n) k
    have htk := abs_le.mp (ht_box k)
    have hm1 := st1.mapPt_shift_le v k
    have hm2 := st1.mapPt_shift_le (v + t) k
    simp only [Pi.add_apply] at hm2
    rcases hW_ends with ⟨hW1, _⟩ | ⟨hW1, _⟩ <;> (rw [hW1]; rw [abs_le] at hv_b ⊢; omega)
  have hW_box : ∀ x ∈ W, ∀ k : Fin 3, |x k| <= ((4 * n + R + 24 : ℕ) : ℤ) := by
    intro x hx k
    rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    have hdisp : ∀ m (hm : m < W.length), |(W[0]'(by omega)) k - (W[m]'hm) k| <= (m : ℤ) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have h1 := ih (by omega)
        have h2 := _e5 (hW_adj m hm) k
        have h3 : (W[0]'(by omega)) k - (W[m + 1]'hm) k =
            ((W[0]'(by omega)) k - (W[m]'(by omega)) k) + ((W[m]'(by omega)) k - (W[m + 1]'hm) k) := by ring
        rw [h3]
        calc |((W[0]'(by omega)) k - (W[m]'(by omega)) k) + ((W[m]'(by omega)) k - (W[m + 1]'hm) k)|
            <= |(W[0]'(by omega)) k - (W[m]'(by omega)) k| + |(W[m]'(by omega)) k - (W[m + 1]'hm) k| := abs_add_le _ _
          _ <= (m : ℤ) + 1 := add_le_add h1 h2
          _ = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    have hd := abs_le.mp (hdisp i hi)
    have hh := abs_le.mp (hW_head_box k)
    rw [← List.head_eq_getElem_zero hW_ne] at hd
    rw [abs_le]; push_cast; omega
  have hW_dist : ∀ k : Fin 3, |W.head hW_ne k - W.getLast hW_ne k| <= ((R + 24 : ℕ) : ℤ) := by
    intro k
    have htk := abs_le.mp (ht_box k)
    have hm1 := st1.mapPt_shift_le v k
    have hm2 := st1.mapPt_shift_le (v + t) k
    simp only [Pi.add_apply] at hm2
    rcases hW_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2]; rw [abs_le]; push_cast; omega)
  obtain ⟨st2⟩ := _p8 (B_box := 4 * n + R + 24) (D_ends := R + 24)
    (by omega) hvW hW_ne hW_len_ge
    (fun i hi => hW_adj i (by omega))
    (fun i hi => by
      rcases (_n2 hvW).step_valid i (by simp; omega) with ha | hbad
      . exact ha
      . simp at hbad)
    hW_box hW_dist
  have hv2_out : ValidPath st2.L_out none := by
    have := st2.valid; rw [st2.ev_out_eq] at this; simpa using this
  obtain ⟨hQ_mem, hQ_even, hQ_ord, hQ_graph⟩ :=
    _r2 hv2_out st2.hne_out st2.close_adj st2.len_ge
  rcases hQ_even with ⟨k, hk_eq⟩
  have h2k : st2.L_out.length = 2 * k := by omega
  let Q : Fin (2 * k) -> Pt := fun i => st2.L_out[i.val]'(by omega) - st2.L_out.head st2.hne_out
  have hQ_mem' : Q ∈ polygons (2 * k) := by
    have hcast : ∀ (m1 m2 : ℕ) (hm : m1 = m2) (f : Fin m1 -> Pt), f ∈ polygons m1 →
        (fun i : Fin m2 => f ⟨i.val, hm ▸ i.isLt⟩) ∈ polygons m2 := by
      intro m1 m2 hm f hf; subst hm; exact hf
    exact hcast st2.L_out.length (2 * k) h2k _ hQ_mem
  have hQ_ord' : _d7 (Finset.univ.image Q) = _d7 st2.L_out.toFinset := by
    rw [← hQ_ord]; congr 1; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => ⟨⟨i.val, by omega⟩, hi⟩, fun ⟨i, hi⟩ => ⟨⟨i.val, by omega⟩, hi⟩⟩
  have hQ_graph' : _n8 (2 * k) Q (st2.L_out.head st2.hne_out) =
      (st2.L_out.toFinset, insert s(st2.L_out.getLast st2.hne_out, st2.L_out.head st2.hne_out) (_a6 st2.L_out)) := by
    rw [← hQ_graph]
    have hcast_g : ∀ (m1 m2 : ℕ) (hm : m1 = m2) (f : Fin m1 -> Pt) (v0 : Pt),
        _n8 m2 (fun i : Fin m2 => f ⟨i.val, hm ▸ i.isLt⟩) v0 = _n8 m1 f v0 := by
      intro m1 m2 hm f v0; subst hm; rfl
    exact hcast_g st2.L_out.length (2 * k) h2k
      (fun i : Fin st2.L_out.length => st2.L_out[i.val] - st2.L_out.head st2.hne_out)
      (st2.L_out.head st2.hne_out)
  have hgn_def : _k0 n = 1200000 * (n / s) + 200 * s ^ 3 + 100 * (Nat.log 2 (12 * n + 4001) + 1) + 1000000 := by
    unfold _k0; rw [← hs_eq]
  have hk_mem : k ∈ Finset.Icc (n - _k0 n) (n + _k0 n) := by
    rw [Finset.mem_Icc]
    have h1_lo := st1.len_lower; have h1_hi := st1.len_upper
    have h2_lo := st2.len_lower; have h2_hi := st2.len_upper
    omega
  have hcont : walkContacts w1 + walkContacts w2 <= polygonContacts Q + _k0 n := by
    have h0_1 := _r3 hw1
    have h0_2 := _r3 hw2
    have h0_u : _d7 (Finset.univ.image w1) + _d7 (Finset.univ.image w2) <= _d7 L0.toFinset := by
      have htoF0 : L0.toFinset = Finset.univ.image w1 ∪ (Finset.univ.image w2).image (· + t) := by
        ext x
        simp only [L0, L1, L2, List.toFinset_append, List.toFinset_reverse, Finset.mem_union,
          _d9, Finset.mem_image, Finset.mem_univ, true_and, w2t]
        constructor
        . rintro (h | ⟨i, rfl⟩)
          . exact Or.inl h
          . exact Or.inr ⟨w2 i, ⟨i, rfl⟩, rfl⟩
        . rintro (h | ⟨_, ⟨i, rfl⟩, rfl⟩)
          . exact Or.inl h
          . exact Or.inr ⟨i, rfl⟩
      rw [htoF0]
      have hu := _n9 ht_disj
      rw [_o1] at hu
      exact hu
    have h1_o := st1.ordAdj_bound
    have h2_o := st2.ordAdj_bound
    have hdiv_st1 : st1.L_out.length / s <= 3 * (n / s) + 2 := by rw [← hW_len]; exact hdiv_W
    rw [hW_toF, hW_len] at h2_o
    have hQ_p := _l2 hQ_mem'
    rw [hQ_ord'] at hQ_p
    omega
  have haux_mem : (st2.L_out.head st2.hne_out, t, st1.smeta, st2.smeta) ∈ AuxSpace := by
    have hB1 : ((n + R : ℕ) : ℤ) + (s : ℤ) + 60 <= (M_box : ℤ) := by omega
    have hB2 : ((4 * n + R + 24 : ℕ) : ℤ) + (s : ℤ) + 60 <= (M_box : ℤ) := by omega
    have hm1 := st1.meta_ints_bound
    have hm2 := st2.meta_ints_bound
    refine hAux_mem _ _ _ _ ?_ ?_ ?_ ?_
    . intro k'; rw [← hM_eq, <- st2.meta_close_head]; have := (hm2.1 k').2.1; omega
    . intro k'; rw [← hM_eq]; have := ht_box k'; omega
    . rw [← hs_eq, <- hM_eq]
      exact _q9 st1.meta_inserted_len st1.meta_ds1_len st1.meta_ds2_len
        (fun k' => ⟨by have := (hm1.1 k').1; omega, by have := (hm1.1 k').2.1; omega,
          by have := (hm1.1 k').2.2.1; omega, by have := (hm1.1 k').2.2.2.1; omega,
          by have := (hm1.1 k').2.2.2.2.1; omega, by have := (hm1.1 k').2.2.2.2.2.1; omega,
          by have := (hm1.1 k').2.2.2.2.2.2.1; omega, by have := (hm1.1 k').2.2.2.2.2.2.2; omega⟩)
        (by have := hm1.2.1; omega) (by have := hm1.2.2.1; omega)
        (fun pl hpl => by have := hm1.2.2.2 pl hpl; omega)
    . rw [← hs_eq, <- hM_eq]
      exact _q9 st2.meta_inserted_len st2.meta_ds1_len st2.meta_ds2_len
        (fun k' => ⟨by have := (hm2.1 k').1; omega, by have := (hm2.1 k').2.1; omega,
          by have := (hm2.1 k').2.2.1; omega, by have := (hm2.1 k').2.2.2.1; omega,
          by have := (hm2.1 k').2.2.2.2.1; omega, by have := (hm2.1 k').2.2.2.2.2.1; omega,
          by have := (hm2.1 k').2.2.2.2.2.2.1; omega, by have := (hm2.1 k').2.2.2.2.2.2.2; omega⟩)
        (by have := hm2.2.1; omega) (by have := hm2.2.2.1; omega)
        (fun pl hpl => by have := hm2.2.2.2 pl hpl; omega)
  have hundo_both : _e0 st1.smeta (_e0 st2.smeta
      (_n8 (2 * k) Q (st2.L_out.head st2.hne_out))) = (L0.toFinset, _a6 L0) := by
    rw [hQ_graph', st2.undo_eq, hW_toF, hW_re, st1.undo_eq]
  exact ⟨k, Q, (st2.L_out.head st2.hne_out, t, st1.smeta, st2.smeta),
    hk_mem, hQ_mem', haux_mem, hcont, hundo_both, ht_disj, ht_na_v⟩
private lemma _v8 {n : ℕ} {v : Pt}
    (Wv : Finset (Fin (n + 1) -> Pt))
    (hWv : ∀ w ∈ Wv, w ∈ walks n /\ w (Fin.last n) = v)
    (fPair : (Fin (n + 1) -> Pt) × (Fin (n + 1) -> Pt) →
      (Σ k : ℕ, Fin (2 * k) -> Pt) × (Pt × Pt × StageMeta × StageMeta))
    (hundo : ∀ p ∈ Wv ×ˢ Wv,
      _e0 (fPair p).2.2.2.1 (_e0 (fPair p).2.2.2.2
        (_n8 (2 * (fPair p).1.1) (fPair p).1.2 (fPair p).2.1)) =
      ((_b7 p.1 ++ (_b7 (fun i => p.2 i + (fPair p).2.2.1)).reverse).toFinset,
       _a6 (_b7 p.1 ++ (_b7 (fun i => p.2 i + (fPair p).2.2.1)).reverse)))
    (hdisj : ∀ p ∈ Wv ×ˢ Wv,
      Disjoint (Finset.univ.image p.1) ((Finset.univ.image p.2).image (· + (fPair p).2.2.1)))
    (hna : ∀ p ∈ Wv ×ˢ Wv, ¬ Adjacent v (v + (fPair p).2.2.1)) :
    Set.InjOn fPair (Wv ×ˢ Wv : Finset _) := by
  intro ⟨w1, w2⟩ hp1_c ⟨w1', w2'⟩ hp2_c heq
  have hp1 : (w1, w2) ∈ Wv ×ˢ Wv := Finset.mem_coe.mp hp1_c
  have hp2 : (w1', w2') ∈ Wv ×ˢ Wv := Finset.mem_coe.mp hp2_c
  have hu1 := hundo (w1, w2) hp1
  have hu2 := hundo (w1', w2') hp2
  have hdisj1 := hdisj (w1, w2) hp1
  have hdisj2 := hdisj (w1', w2') hp2
  have hna1 := hna (w1, w2) hp1
  have hna2 := hna (w1', w2') hp2
  rw [← heq] at hu2 hdisj2 hna2
  let t := (fPair (w1, w2)).2.2.1
  have hG0_eq :
      ((_b7 w1 ++ (_b7 (fun i => w2 i + t)).reverse).toFinset,
       _a6 (_b7 w1 ++ (_b7 (fun i => w2 i + t)).reverse)) =
      ((_b7 w1' ++ (_b7 (fun i => w2' i + t)).reverse).toFinset,
       _a6 (_b7 w1' ++ (_b7 (fun i => w2' i + t)).reverse)) :=
    hu1.symm.trans hu2
  have hE_eq : _a6 (_b7 w1 ++ (_b7 (fun i => w2 i + t)).reverse) =
      _a6 (_b7 w1' ++ (_b7 (fun i => w2' i + t)).reverse) := congrArg Prod.snd hG0_eq
  have hre_split : ∀ (t' : Pt) (a b' : Fin (n + 1) -> Pt), (a, b') ∈ Wv ×ˢ Wv →
      ¬ Adjacent v (v + t') →
      _a6 (_b7 a ++ (_b7 (fun i => b' i + t')).reverse) =
        _a2 (_b7 a) ∪ _a2 (_b7 (fun i => b' i + t')) := by
    intro t' a b' hab hna'
    have ha_w := (hWv a (Finset.mem_product.mp hab).1).1
    have hb_w := (hWv b' (Finset.mem_product.mp hab).2).1
    have hav := (hWv a (Finset.mem_product.mp hab).1).2
    have hbv := (hWv b' (Finset.mem_product.mp hab).2).2
    unfold _a6
    rw [_b9 _ _ (_e9 a) (List.reverse_ne_nil_iff.mpr (_e9 _)),
      _g4, hav, List.head_reverse, _g4, hbv, _f5]
    ext e
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
    constructor
    . rintro ⟨rfl | h1 | h2, hadj⟩
      . exact absurd hadj hna'
      . exact Or.inl h1
      . exact Or.inr h2
    . rintro (h1 | h2)
      . refine ⟨Or.inr (Or.inl h1), ?_⟩
        rcases _e3.mp h1 with ⟨i, hi, rfl⟩
        exact _k2 ha_w.2.2 i hi
      . refine ⟨Or.inr (Or.inr h2), ?_⟩
        rcases _e3.mp h2 with ⟨i, hi, rfl⟩
        exact _k2 (w := fun i => b' i + t') (fun j => _f6 t' (hb_w.2.2 j)) i hi
  have hE1 := hre_split t w1 w2 hp1 hna1
  have hE2 := hre_split t w1' w2' hp2 hna2
  let E := _a2 (_b7 w1) ∪ _a2 (_b7 (fun i => w2 i + t))
  have hE_eq' : _a2 (_b7 w1') ∪ _a2 (_b7 (fun i => w2' i + t)) = E := by
    dsimp only [E]; rw [← hE1, <- hE2, hE_eq]
  have hw1_w := (hWv w1 (Finset.mem_product.mp hp1).1).1
  have hw2_w := (hWv w2 (Finset.mem_product.mp hp1).2).1
  have hw1'_w := (hWv w1' (Finset.mem_product.mp hp2).1).1
  have hw2'_w := (hWv w2' (Finset.mem_product.mp hp2).2).1
  have hL1_eq : _b7 w1 = _b7 w1' := by
    refine _i0 (E := E)
      (_i1 hw1_w.2.1) (_i1 hw1'_w.2.1)
      (_e9 w1) (_e9 w1')
      (by rw [_i8, _i8]; exact hw1_w.1.trans hw1'_w.1.symm)
      Finset.subset_union_left (by rw [← hE_eq']; exact Finset.subset_union_left) ?_ ?_
    . intro x hx u hxu
      rcases Finset.mem_union.mp hxu with h | h
      . exact h
      . exfalso
        have hx1 : x ∈ Finset.univ.image w1 := _d9 w1 ▸ List.mem_toFinset.mpr hx
        have hx2 : x ∈ (Finset.univ.image w2).image (· + t) := by
          have := (_b2 h).1
          rw [← List.mem_toFinset, _d9] at this
          simpa [Finset.image_image] using this
        exact Finset.disjoint_left.mp hdisj1 hx1 hx2
    . intro x hx u hxu
      rw [← hE_eq'] at hxu
      rcases Finset.mem_union.mp hxu with h | h
      . exact h
      . exfalso
        have hx1 : x ∈ Finset.univ.image w1' := _d9 w1' ▸ List.mem_toFinset.mpr hx
        have hx2 : x ∈ (Finset.univ.image w2').image (· + t) := by
          have := (_b2 h).1
          rw [← List.mem_toFinset, _d9] at this
          simpa [Finset.image_image] using this
        exact Finset.disjoint_left.mp hdisj2 hx1 hx2
  have hL2_eq : _b7 (fun i => w2 i + t) = _b7 (fun i => w2' i + t) := by
    refine _i0 (E := E)
      (_i1 fun i j h => hw2_w.2.1 (add_left_injective t h))
      (_i1 fun i j h => hw2'_w.2.1 (add_left_injective t h))
      (_e9 _) (_e9 _)
      (by rw [_i8, _i8]; change w2 0 + t = w2' 0 + t; rw [hw2_w.1, hw2'_w.1])
      Finset.subset_union_right (by rw [← hE_eq']; exact Finset.subset_union_right) ?_ ?_
    . intro x hx u hxu
      rcases Finset.mem_union.mp hxu with h | h
      . exfalso
        have hx1 : x ∈ Finset.univ.image w1 := _d9 w1 ▸ List.mem_toFinset.mpr (_b2 h).1
        have hx2 : x ∈ (Finset.univ.image w2).image (· + t) := by
          rw [← List.mem_toFinset, _d9] at hx
          simpa [Finset.image_image] using hx
        exact Finset.disjoint_left.mp hdisj1 hx1 hx2
      . exact h
    . intro x hx u hxu
      rw [← hE_eq'] at hxu
      rcases Finset.mem_union.mp hxu with h | h
      . exfalso
        have hx1 : x ∈ Finset.univ.image w1' := _d9 w1' ▸ List.mem_toFinset.mpr (_b2 h).1
        have hx2 : x ∈ (Finset.univ.image w2').image (· + t) := by
          rw [← List.mem_toFinset, _d9] at hx
          simpa [Finset.image_image] using hx
        exact Finset.disjoint_left.mp hdisj2 hx1 hx2
      . exact h
  have hw1_eq : w1 = w1' := _l7 hL1_eq
  have hw2_eq : w2 = w2' := by
    have := _l7 hL2_eq
    funext i; exact add_left_injective t (congrFun this i)
  exact Prod.ext hw1_eq hw2_eq
private lemma _s7 {n : ℕ} {b : ℝ} (hb : 0 <= b)
    (Wv : Finset (Fin (n + 1) -> Pt)) (K_range : Finset ℕ)
    {Aux : Type*} (AuxSpace : Finset Aux)
    (fPair : (Fin (n + 1) -> Pt) × (Fin (n + 1) -> Pt) -> (Σ k : ℕ, Fin (2 * k) -> Pt) × Aux)
    (hf_inj : Set.InjOn fPair (Wv ×ˢ Wv : Finset _))
    (hmaps : ∀ p ∈ Wv ×ˢ Wv, (fPair p).1 ∈ K_range.sigma fun k => (_f8 (2 * k)).toFinset)
    (haux : ∀ p ∈ Wv ×ˢ Wv, (fPair p).2 ∈ AuxSpace)
    (hcont : ∀ p ∈ Wv ×ˢ Wv, walkContacts p.1 + walkContacts p.2 <= polygonContacts (fPair p).1.2 + _k0 n)
    (hAux_card : AuxSpace.card <= 2 ^ (_k0 n)) :
    (∑ w ∈ Wv, Real.exp (b * (walkContacts w : ℝ))) ^ 2 ≤
      (2 : ℝ) ^ (_k0 n) * Real.exp (b * (_k0 n : ℝ)) *
        ∑ k ∈ K_range, polygonSum (2 * k) b := by
  let Target := K_range.sigma fun k => (_f8 (2 * k)).toFinset
  have hsq : (∑ w ∈ Wv, Real.exp (b * (walkContacts w : ℝ))) ^ 2 =
      ∑ p ∈ Wv ×ˢ Wv, Real.exp (b * ((walkContacts p.1 + walkContacts p.2 : ℕ) : ℝ)) := by
    rw [sq, Finset.sum_mul_sum, <- Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [hsq]
  have hfib_eq : ∑ p ∈ Wv ×ˢ Wv, Real.exp (b * ((walkContacts p.1 + walkContacts p.2 : ℕ) : ℝ)) =
      ∑ t ∈ Target, ∑ p ∈ (Wv ×ˢ Wv).filter (fun p => (fPair p).1 = t),
        Real.exp (b * ((walkContacts p.1 + walkContacts p.2 : ℕ) : ℝ)) := by
    symm
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_eq_single ((fPair p).1)]
    . rw [if_pos rfl]
    . intro t _ ht; exact if_neg (Ne.symm ht)
    . intro hnot; exact absurd (hmaps p hp) hnot
  rw [hfib_eq]
  have hfiber : ∀ t ∈ Target,
      ∑ p ∈ (Wv ×ˢ Wv).filter (fun p => (fPair p).1 = t),
        Real.exp (b * ((walkContacts p.1 + walkContacts p.2 : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ (_k0 n) * Real.exp (b * (_k0 n : ℝ)) * Real.exp (b * (polygonContacts t.2 : ℝ)) := by
    intro t _ht
    have hcard_f : ((Wv ×ˢ Wv).filter fun p => (fPair p).1 = t).card <= AuxSpace.card := by
      refine Finset.card_le_card_of_injOn (fun p => (fPair p).2) ?_ ?_
      . intro p hp
        exact Finset.mem_coe.mpr (haux p (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1)
      . intro p1 hp1 p2 hp2 h2eq
        have hp1' := Finset.mem_filter.mp (Finset.mem_coe.mp hp1)
        have hp2' := Finset.mem_filter.mp (Finset.mem_coe.mp hp2)
        exact hf_inj hp1'.1 hp2'.1 (Prod.ext (hp1'.2.trans hp2'.2.symm) h2eq)
    have hterm_le : ∀ p ∈ (Wv ×ˢ Wv).filter (fun p => (fPair p).1 = t),
        Real.exp (b * ((walkContacts p.1 + walkContacts p.2 : ℕ) : ℝ)) ≤
          Real.exp (b * (_k0 n : ℝ)) * Real.exp (b * (polygonContacts t.2 : ℝ)) := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hc := hcont p hp'.1
      have hpc : polygonContacts (fPair p).1.2 = polygonContacts t.2 :=
        congrArg (fun x : Σ k, Fin (2 * k) -> Pt => polygonContacts x.2) hp'.2
      rw [hpc] at hc
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hc_r : ((walkContacts p.1 + walkContacts p.2 : ℕ) : ℝ) <= (polygonContacts t.2 : ℝ) + (_k0 n : ℝ) := by
        exact_mod_cast hc
      rw [← mul_add, add_comm (_k0 n : ℝ)]
      exact mul_le_mul_of_nonneg_left hc_r hb
    calc ∑ p ∈ (Wv ×ˢ Wv).filter (fun p => (fPair p).1 = t),
            Real.exp (b * ((walkContacts p.1 + walkContacts p.2 : ℕ) : ℝ))
        <= ∑ _p ∈ (Wv ×ˢ Wv).filter (fun p => (fPair p).1 = t),
            (Real.exp (b * (_k0 n : ℝ)) * Real.exp (b * (polygonContacts t.2 : ℝ))) :=
          Finset.sum_le_sum hterm_le
      _ = (((Wv ×ˢ Wv).filter fun p => (fPair p).1 = t).card : ℝ) *
            (Real.exp (b * (_k0 n : ℝ)) * Real.exp (b * (polygonContacts t.2 : ℝ))) := by simp
      _ <= (2 : ℝ) ^ (_k0 n) * (Real.exp (b * (_k0 n : ℝ)) * Real.exp (b * (polygonContacts t.2 : ℝ))) := by
          gcongr; exact_mod_cast (hcard_f.trans hAux_card)
      _ = (2 : ℝ) ^ (_k0 n) * Real.exp (b * (_k0 n : ℝ)) * Real.exp (b * (polygonContacts t.2 : ℝ)) := by ring
  calc ∑ t ∈ Target, ∑ p ∈ (Wv ×ˢ Wv).filter (fun p => (fPair p).1 = t),
          Real.exp (b * ((walkContacts p.1 + walkContacts p.2 : ℕ) : ℝ))
      <= ∑ t ∈ Target,
          ((2 : ℝ) ^ (_k0 n) * Real.exp (b * (_k0 n : ℝ)) * Real.exp (b * (polygonContacts t.2 : ℝ))) :=
        Finset.sum_le_sum hfiber
    _ = (2 : ℝ) ^ (_k0 n) * Real.exp (b * (_k0 n : ℝ)) *
          ∑ t ∈ Target, Real.exp (b * (polygonContacts t.2 : ℝ)) := by rw [← Finset.mul_sum]
    _ = (2 : ℝ) ^ (_k0 n) * Real.exp (b * (_k0 n : ℝ)) *
          ∑ k ∈ K_range, polygonSum (2 * k) b := by
        congr 1
        dsimp only [Target]
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold polygonSum
        rw [finsum_mem_eq_finite_toFinset_sum _ (_f8 (2 * k))]
lemma pair_map_spec (b : ℝ) (hb : 0 <= b) : _u3 b := by
  refine ⟨_k0, _p9, ?_⟩
  have hSlim := tendsto_atTop_atTop.mp _r9 (2000000 : ℝ)
  rcases hSlim with ⟨N2, hN2⟩
  refine ⟨max N2 (10 ^ 8), fun n hn v => ?_⟩
  have hn2 : N2 <= n := le_trans (le_max_left _ _) hn
  have hn8 : 10 ^ 8 <= n := le_trans (le_max_right _ _) hn
  let s := _k5 n
  have hs_ge : 2000000 <= s := by
    have := hN2 n hn2; exact_mod_cast this
  have hs_eq : s = Nat.sqrt (Nat.sqrt n) := by
    unfold s _k5; apply max_eq_right
    have hsq : 100 <= Nat.sqrt n := by rw [Nat.le_sqrt]; omega
    rw [Nat.le_sqrt]; omega
  have hs4_le : s ^ 4 <= n := by
    rw [hs_eq]
    have ha : Nat.sqrt (Nat.sqrt n) * Nat.sqrt (Nat.sqrt n) <= Nat.sqrt n := Nat.sqrt_le _
    have hb' : Nat.sqrt n * Nat.sqrt n <= n := Nat.sqrt_le _
    calc (Nat.sqrt (Nat.sqrt n)) ^ 4
        = (Nat.sqrt (Nat.sqrt n) * Nat.sqrt (Nat.sqrt n)) * (Nat.sqrt (Nat.sqrt n) * Nat.sqrt (Nat.sqrt n)) := by ring
      _ <= Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul ha ha
      _ <= n := hb'
  have hs3_small : 1000 * s ^ 3 <= n := by
    have : 1000 * s ^ 3 <= s * s ^ 3 := Nat.mul_le_mul_right _ (by omega)
    calc 1000 * s ^ 3 <= s * s ^ 3 := this
      _ = s ^ 4 := by ring
      _ <= n := hs4_le
  let R := (s + 1) ^ 3
  have hR_le : R <= 2 * s ^ 3 := by
    have h1 : (s + 1) ^ 3 = s ^ 3 + 3 * s ^ 2 + 3 * s + 1 := by ring
    have h2 : 4 * s ^ 2 <= s ^ 3 := by
      calc 4 * s ^ 2 <= s * s ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = s ^ 3 := by ring
    have h3 : 3 * s + 1 <= s ^ 2 := by nlinarith
    dsimp only [R]; omega
  have hs1_pow4 : n < (s + 1) ^ 4 := by
    rw [hs_eq]
    have h1 : Nat.sqrt n < (Nat.sqrt (Nat.sqrt n) + 1) * (Nat.sqrt (Nat.sqrt n) + 1) := Nat.lt_succ_sqrt _
    have h2 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt _
    have h3 : Nat.sqrt n + 1 <= (Nat.sqrt (Nat.sqrt n) + 1) ^ 2 := by nlinarith
    calc n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := h2
      _ <= (Nat.sqrt (Nat.sqrt n) + 1) ^ 2 * (Nat.sqrt (Nat.sqrt n) + 1) ^ 2 := Nat.mul_le_mul h3 h3
      _ = (Nat.sqrt (Nat.sqrt n) + 1) ^ 4 := by ring
  have hR_big : (n + 1) ^ 2 + 7 < (2 * R + 1) ^ 3 := by
    have h1 : n + 1 <= (s + 1) ^ 4 := hs1_pow4
    have h2 : (n + 1) ^ 2 <= (s + 1) ^ 8 := by
      calc (n + 1) ^ 2 = (n + 1) * (n + 1) := by ring
        _ <= (s + 1) ^ 4 * (s + 1) ^ 4 := Nat.mul_le_mul h1 h1
        _ = (s + 1) ^ 8 := by ring
    have h3 : (s + 1) ^ 9 <= R ^ 3 := by dsimp only [R]; rw [← pow_mul]
    have h4 : (s + 1) ^ 8 + 7 < 8 * (s + 1) ^ 9 := by
      have : 10 <= s + 1 := by omega
      have hpos : 1 <= (s + 1) ^ 8 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h5 : 8 * R ^ 3 < (2 * R + 1) ^ 3 := by nlinarith
    omega
  let Wv := (_g9 n).toFinset.filter fun w => w (Fin.last n) = v
  have hWv : ∀ w ∈ Wv, w ∈ walks n /\ w (Fin.last n) = v := fun w hw =>
    ⟨(_g9 n).mem_toFinset.mp (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩
  obtain ⟨AuxSpace, hAux_card, hAux_mem⟩ := _t6 n
  let K_range := Finset.Icc (n - _k0 n) (n + _k0 n)
  have hbuild_pair : ∀ p ∈ Wv ×ˢ Wv,
      ∃ y : (Σ k : ℕ, Fin (2 * k) -> Pt) × (Pt × Pt × StageMeta × StageMeta),
        y.1.1 ∈ K_range ∧
        y.1.2 ∈ polygons (2 * y.1.1) ∧
        y.2 ∈ AuxSpace ∧
        walkContacts p.1 + walkContacts p.2 <= polygonContacts y.1.2 + _k0 n ∧
        _e0 y.2.2.2.1 (_e0 y.2.2.2.2 (_n8 (2 * y.1.1) y.1.2 y.2.1)) =
          ((_b7 p.1 ++ (_b7 (fun i => p.2 i + y.2.2.1)).reverse).toFinset,
           _a6 (_b7 p.1 ++ (_b7 (fun i => p.2 i + y.2.2.1)).reverse)) ∧
        Disjoint (Finset.univ.image p.1) ((Finset.univ.image p.2).image (· + y.2.2.1)) ∧
        ¬ Adjacent v (v + y.2.2.1) := by
    intro ⟨w1, w2⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hw1_f, hw2_f⟩
    obtain ⟨k, Q, aux, h1, h2, h3, h4, h5, h6, h7⟩ :=
      _u5 AuxSpace hAux_mem hn8 hs_ge rfl hs3_small hR_le hR_big rfl w1 w2
        (hWv w1 hw1_f).1 (hWv w2 hw2_f).1 (hWv w1 hw1_f).2 (hWv w2 hw2_f).2
    exact ⟨(⟨k, Q⟩, aux), h1, h2, h3, h4, h5, h6, h7⟩
  let fPair : (Fin (n + 1) -> Pt) × (Fin (n + 1) -> Pt) →
      (Σ k : ℕ, Fin (2 * k) -> Pt) × (Pt × Pt × StageMeta × StageMeta) := fun p =>
    if hp : p ∈ Wv ×ˢ Wv then (hbuild_pair p hp).choose
    else (⟨2, _h7 2⟩, (0, 0, ⟨true, 0, 0, [], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, [], 0, []⟩,
      ⟨true, 0, 0, [], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, [], 0, []⟩))
  have hf_eq : ∀ p (hp : p ∈ Wv ×ˢ Wv), fPair p = (hbuild_pair p hp).choose := fun p hp => dif_pos hp
  have hf_inj : Set.InjOn fPair (Wv ×ˢ Wv : Finset _) :=
    _v8 Wv hWv fPair
      (fun p hp => by rw [hf_eq p hp]; exact (hbuild_pair p hp).choose_spec.2.2.2.2.1)
      (fun p hp => by rw [hf_eq p hp]; exact (hbuild_pair p hp).choose_spec.2.2.2.2.2.1)
      (fun p hp => by rw [hf_eq p hp]; exact (hbuild_pair p hp).choose_spec.2.2.2.2.2.2)
  exact _s7 hb Wv K_range AuxSpace fPair hf_inj
    (fun p hp => by
      rw [hf_eq p hp, Finset.mem_sigma]
      exact ⟨(hbuild_pair p hp).choose_spec.1, (_f8 _).mem_toFinset.mpr (hbuild_pair p hp).choose_spec.2.1⟩)
    (fun p hp => by rw [hf_eq p hp]; exact (hbuild_pair p hp).choose_spec.2.2.1)
    (fun p hp => by rw [hf_eq p hp]; exact (hbuild_pair p hp).choose_spec.2.2.2.1)
    hAux_card
end CollapsingWalks
theorem OMA.solution : type_of% @OMA.S_collapsing_walks_and_rings_same_free_energy.main := by
  intro b hb
  exact CollapsingWalks.main_of_concat_and_pair hb
    (CollapsingWalks.concat_map_spec b hb.le)
    (CollapsingWalks.pair_map_spec b hb.le)
