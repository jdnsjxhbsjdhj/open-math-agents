import OMAStatements.S_e_incr_topo
import Mathlib

namespace OMA.S_e_incr_topo

open scoped BigOperators

/-! ### Section 1: Acyclicity & Reachability Lemmas -/

lemma transGen_strict_ord {n : ℕ} {G : DiGraph n} {ord : Fin n → Fin n}
    (hord : IsTopoOrder G ord) {x y : Fin n} (h : Relation.TransGen G x y) :
    (ord x : ℕ) < ord y := by
  induction h with
  | single hxy => exact hord.2 _ _ hxy
  | tail _ hbc ih => exact lt_trans ih (hord.2 _ _ hbc)

lemma isAcyclic_of_isTopoOrder {n : ℕ} (G : DiGraph n) (ord : Fin n → Fin n)
    (hord : IsTopoOrder G ord) : IsAcyclic G := by
  intro u hu
  exact Nat.lt_irrefl _ (transGen_strict_ord hord hu)

lemma isAcyclic_mono {n : ℕ} {G₁ G₂ : DiGraph n}
    (hsub : ∀ x y, G₁ x y → G₂ x y) (h2 : IsAcyclic G₂) : IsAcyclic G₁ := by
  intro u hu
  exact h2 u (Relation.TransGen.mono hsub u u hu)

lemma transGen_addEdge_cases {n : ℕ} {G : DiGraph n} {u v x y : Fin n}
    (h : Relation.TransGen (addEdge G u v) x y) :
    Relation.TransGen G x y ∨ (Reachable G x u ∧ Reachable G v y) := by
  induction h with
  | single hxy =>
      rcases hxy with hG | ⟨rfl, rfl⟩
      · exact Or.inl (Relation.TransGen.single hG)
      · exact Or.inr ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  | tail _ hbc ih =>
      rcases hbc with hG | ⟨rfl, rfl⟩
      · rcases ih with hG' | ⟨hxu, hvb⟩
        · exact Or.inl (Relation.TransGen.tail hG' hG)
        · exact Or.inr ⟨hxu, Relation.ReflTransGen.tail hvb hG⟩
      · rcases ih with hG' | ⟨hxu, _⟩
        · exact Or.inr ⟨hG'.to_reflTransGen, Relation.ReflTransGen.refl⟩
        · exact Or.inr ⟨hxu, Relation.ReflTransGen.refl⟩

lemma isAcyclic_addEdge_iff {n : ℕ} (G : DiGraph n) (u v : Fin n)
    (hG : IsAcyclic G) : IsAcyclic (addEdge G u v) ↔ ¬ Reachable G v u := by
  constructor
  · intro hadd hvu
    have hvu' : Reachable (addEdge G u v) v u :=
      Relation.ReflTransGen.mono (fun _ _ h => Or.inl h) v u hvu
    have huv' : addEdge G u v u v := Or.inr ⟨rfl, rfl⟩
    have hcyc : Relation.TransGen (addEdge G u v) u u :=
      Relation.TransGen.head' huv' hvu'
    exact hadd u hcyc
  · intro hnot x hxx
    rcases transGen_addEdge_cases hxx with hGxx | ⟨hxu, hvx⟩
    · exact hG x hGxx
    · exact hnot (Relation.ReflTransGen.trans hvx hxu)

/-! ### Section 2: MNR Order, Rank, Locality, Monotonicity & Step Cost -/

lemma mnrLt_irrefl {n : ℕ} (G : DiGraph n) (ord : Fin n → Fin n) (u v x : Fin n) :
    ¬ mnrLt G ord u v x x := by
  intro h
  rcases h with hlt | ⟨_, hlt⟩
  · exact Nat.lt_irrefl _ hlt
  · exact Nat.lt_irrefl _ hlt

lemma mnrLt_trans {n : ℕ} (G : DiGraph n) (ord : Fin n → Fin n) (u v x y z : Fin n)
    (hxy : mnrLt G ord u v x y) (hyz : mnrLt G ord u v y z) :
    mnrLt G ord u v x z := by
  rcases hxy with h1 | ⟨he1, h1⟩ <;> rcases hyz with h2 | ⟨he2, h2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (he2 ▸ h1)
  · exact Or.inl (he1.symm ▸ h2)
  · exact Or.inr ⟨he1.trans he2, lt_trans h1 h2⟩

lemma mnrLt_total {n : ℕ} (G : DiGraph n) (ord : Fin n → Fin n)
    (hinj : Function.Injective ord) (u v x y : Fin n) (hxy : x ≠ y) :
    mnrLt G ord u v x y ∨ mnrLt G ord u v y x := by
  rcases lt_trichotomy (mnrBlock G ord u v x) (mnrBlock G ord u v y) with h | h | h
  · exact Or.inl (Or.inl h)
  · have hne : (ord x : ℕ) ≠ (ord y : ℕ) := by
      intro heq
      exact hxy (hinj (Fin.ext heq))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl (Or.inr ⟨h, hlt⟩)
    · exact Or.inr (Or.inr ⟨h.symm, hgt⟩)
  · exact Or.inr (Or.inl h)

lemma mnrRank_lt_n {n : ℕ} (G : DiGraph n) (ord : Fin n → Fin n) (u v w : Fin n) :
    mnrRank G ord u v w < n := by
  classical
  unfold mnrRank
  have hsub : Finset.univ.filter (fun z : Fin n => mnrLt G ord u v z w) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro heq
    have hw : w ∈ Finset.univ.filter (fun z : Fin n => mnrLt G ord u v z w) := by
      rw [heq]; exact Finset.mem_univ w
    rw [Finset.mem_filter] at hw
    exact mnrLt_irrefl G ord u v w hw.2
  calc (Finset.univ.filter (fun z : Fin n => mnrLt G ord u v z w)).card
      < (Finset.univ : Finset (Fin n)).card := Finset.card_lt_card hsub
    _ = n := by simp

lemma mnrRank_lt_of_mnrLt {n : ℕ} (G : DiGraph n) (ord : Fin n → Fin n) (u v x y : Fin n)
    (hxy : mnrLt G ord u v x y) : mnrRank G ord u v x < mnrRank G ord u v y := by
  classical
  unfold mnrRank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨x, ?_, ?_⟩
    · simp [hxy]
    · simp [mnrLt_irrefl]
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact mnrLt_trans G ord u v z x y hz hxy

lemma card_ord_lt_eq {n : ℕ} (ord : Fin n → Fin n) (hbij : Function.Bijective ord) (w : Fin n) :
    (Finset.univ.filter (fun z : Fin n => (ord z : ℕ) < ord w)).card = (ord w : ℕ) := by
  classical
  have himg : (Finset.univ.filter (fun z : Fin n => (ord z : ℕ) < ord w)).image (fun z => (ord z : ℕ)) =
      Finset.range (ord w : ℕ) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hk
      have hkn : k < n := lt_trans hk (ord w).isLt
      obtain ⟨z, hz⟩ := hbij.2 ⟨k, hkn⟩
      refine ⟨z, ?_, ?_⟩
      · simpa [hz] using hk
      · simp [hz]
  have hinj : Set.InjOn (fun z : Fin n => (ord z : ℕ))
      (Finset.univ.filter (fun z : Fin n => (ord z : ℕ) < ord w)) := by
    intro a _ b _ hab
    exact hbij.1 (Fin.ext hab)
  rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_range]

lemma mnrUpdate_eq_ord_of_lt {n : ℕ} (G : DiGraph n) (ord : Fin n → Fin n) (u v : Fin n)
    (h : (ord u : ℕ) < ord v) : mnrUpdate G ord u v = ord := by
  classical
  unfold mnrUpdate
  simp [h]

lemma mnrUpdate_apply_of_ge {n : ℕ} (G : DiGraph n) (ord : Fin n → Fin n) (u v w : Fin n)
    (h : (ord v : ℕ) ≤ ord u) :
    (mnrUpdate G ord u v w : ℕ) = mnrRank G ord u v w := by
  classical
  unfold mnrUpdate
  have hnot : ¬ ((ord u : ℕ) < ord v) := not_lt.mpr h
  have hlt : mnrRank G ord u v w < n := mnrRank_lt_n G ord u v w
  simp [hnot, hlt]

lemma mnrBlock_eq_zero {n : ℕ} (G : DiGraph n) (ord : Fin n → Fin n) (u v w : Fin n)
    (h : (ord w : ℕ) < ord v) : mnrBlock G ord u v w = 0 := by
  classical
  unfold mnrBlock
  simp [h]

lemma mnrBlock_eq_three {n : ℕ} (G : DiGraph n) (ord : Fin n → Fin n) (u v w : Fin n)
    (hvu : (ord v : ℕ) ≤ ord u) (h : (ord u : ℕ) < ord w) : mnrBlock G ord u v w = 3 := by
  classical
  unfold mnrBlock
  have h1 : ¬ ((ord w : ℕ) < ord v) := by omega
  simp [h1, h]

lemma mnrBlock_eq_two {n : ℕ} (G : DiGraph n) (ord : Fin n → Fin n) (u v w : Fin n)
    (h1 : (ord v : ℕ) ≤ ord w) (h2 : (ord w : ℕ) ≤ ord u) (hr : Reachable G v w) :
    mnrBlock G ord u v w = 2 := by
  classical
  unfold mnrBlock
  have h1' : ¬ ((ord w : ℕ) < ord v) := not_lt.mpr h1
  have h2' : ¬ ((ord u : ℕ) < ord w) := not_lt.mpr h2
  simp [h1', h2', hr]

lemma mnrBlock_eq_one {n : ℕ} (G : DiGraph n) (ord : Fin n → Fin n) (u v w : Fin n)
    (h1 : (ord v : ℕ) ≤ ord w) (h2 : (ord w : ℕ) ≤ ord u) (hr : ¬ Reachable G v w) :
    mnrBlock G ord u v w = 1 := by
  classical
  unfold mnrBlock
  have h1' : ¬ ((ord w : ℕ) < ord v) := not_lt.mpr h1
  have h2' : ¬ ((ord u : ℕ) < ord w) := not_lt.mpr h2
  simp [h1', h2', hr]

lemma mnrBlock_lt_three_iff {n : ℕ} (G : DiGraph n) (ord : Fin n → Fin n) (u v w : Fin n)
    (hvu : (ord v : ℕ) ≤ ord u) :
    mnrBlock G ord u v w < 3 ↔ (ord w : ℕ) ≤ ord u := by
  classical
  unfold mnrBlock
  split_ifs with h1 h2 h3 <;> omega

lemma mnrBlock_eq_zero_iff {n : ℕ} (G : DiGraph n) (ord : Fin n → Fin n) (u v w : Fin n) :
    mnrBlock G ord u v w = 0 ↔ (ord w : ℕ) < ord v := by
  classical
  unfold mnrBlock
  split_ifs with h1 h2 h3 <;> simp [h1]

lemma mnrBlock_le_three {n : ℕ} (G : DiGraph n) (ord : Fin n → Fin n) (u v w : Fin n) :
    mnrBlock G ord u v w ≤ 3 := by
  classical
  unfold mnrBlock
  split_ifs <;> omega

lemma mnrUpdate_bijective {n : ℕ} (G : DiGraph n) (ord : Fin n → Fin n)
    (hbij : Function.Bijective ord) (u v : Fin n) :
    Function.Bijective (mnrUpdate G ord u v) := by
  by_cases huv : (ord u : ℕ) < ord v
  · rw [mnrUpdate_eq_ord_of_lt G ord u v huv]
    exact hbij
  · have hvu : (ord v : ℕ) ≤ ord u := le_of_not_gt huv
    rw [← Finite.injective_iff_bijective]
    intro x y hxy
    by_contra hne
    have hval : mnrRank G ord u v x = mnrRank G ord u v y := by
      have := congrArg Fin.val hxy
      simpa [mnrUpdate_apply_of_ge G ord u v _ hvu] using this
    rcases mnrLt_total G ord hbij.1 u v x y hne with hlt | hgt
    · exact Nat.ne_of_lt (mnrRank_lt_of_mnrLt G ord u v x y hlt) hval
    · exact Nat.ne_of_gt (mnrRank_lt_of_mnrLt G ord u v y x hgt) hval

lemma mnrUpdate_isTopoOrder {n : ℕ} (G : DiGraph n) (ord : Fin n → Fin n)
    (hord : IsTopoOrder G ord) (u v : Fin n) (hnot : ¬ Reachable G v u) :
    IsTopoOrder (addEdge G u v) (mnrUpdate G ord u v) := by
  refine ⟨mnrUpdate_bijective G ord hord.1 u v, ?_⟩
  by_cases huv : (ord u : ℕ) < ord v
  · rw [mnrUpdate_eq_ord_of_lt G ord u v huv]
    intro x y hxy
    rcases hxy with hG | ⟨rfl, rfl⟩
    · exact hord.2 x y hG
    · exact huv
  · have hvu : (ord v : ℕ) ≤ ord u := le_of_not_gt huv
    intro x y hxy
    rw [mnrUpdate_apply_of_ge G ord u v x hvu, mnrUpdate_apply_of_ge G ord u v y hvu]
    apply mnrRank_lt_of_mnrLt
    rcases hxy with hG | ⟨hx, hy⟩
    · have hxy_ord : (ord x : ℕ) < ord y := hord.2 x y hG
      by_cases hx0 : (ord x : ℕ) < ord v
      · have hbx : mnrBlock G ord u v x = 0 := mnrBlock_eq_zero G ord u v x hx0
        by_cases hy0 : (ord y : ℕ) < ord v
        · exact Or.inr ⟨by rw [hbx, mnrBlock_eq_zero G ord u v y hy0], hxy_ord⟩
        · have hby : 0 < mnrBlock G ord u v y := by
            by_contra hle
            have h0 : mnrBlock G ord u v y = 0 := by omega
            exact hy0 ((mnrBlock_eq_zero_iff G ord u v y).mp h0)
          exact Or.inl (by omega)
      · have hxv : (ord v : ℕ) ≤ ord x := le_of_not_gt hx0
        have hyv : (ord v : ℕ) ≤ ord y := le_of_lt (lt_of_le_of_lt hxv hxy_ord)
        by_cases hxu : (ord u : ℕ) < ord x
        · have hyu : (ord u : ℕ) < ord y := lt_trans hxu hxy_ord
          exact Or.inr ⟨by rw [mnrBlock_eq_three G ord u v x hvu hxu,
              mnrBlock_eq_three G ord u v y hvu hyu], hxy_ord⟩
        · have hxu' : (ord x : ℕ) ≤ ord u := le_of_not_gt hxu
          by_cases hyu : (ord u : ℕ) < ord y
          · have hbx : mnrBlock G ord u v x < 3 :=
              (mnrBlock_lt_three_iff G ord u v x hvu).mpr hxu'
            have hby : mnrBlock G ord u v y = 3 := mnrBlock_eq_three G ord u v y hvu hyu
            exact Or.inl (by omega)
          · have hyu' : (ord y : ℕ) ≤ ord u := le_of_not_gt hyu
            by_cases hrx : Reachable G v x
            · have hry : Reachable G v y := Relation.ReflTransGen.tail hrx hG
              exact Or.inr ⟨by rw [mnrBlock_eq_two G ord u v x hxv hxu' hrx,
                  mnrBlock_eq_two G ord u v y hyv hyu' hry], hxy_ord⟩
            · have hbx : mnrBlock G ord u v x = 1 :=
                mnrBlock_eq_one G ord u v x hxv hxu' hrx
              by_cases hry : Reachable G v y
              · have hby : mnrBlock G ord u v y = 2 :=
                  mnrBlock_eq_two G ord u v y hyv hyu' hry
                exact Or.inl (by omega)
              · have hby : mnrBlock G ord u v y = 1 :=
                  mnrBlock_eq_one G ord u v y hyv hyu' hry
                exact Or.inr ⟨by omega, hxy_ord⟩
    · rw [hx, hy]
      have hbu : mnrBlock G ord u v u = 1 :=
        mnrBlock_eq_one G ord u v u hvu le_rfl hnot
      have hbv : mnrBlock G ord u v v = 2 :=
        mnrBlock_eq_two G ord u v v le_rfl hvu Relation.ReflTransGen.refl
      exact Or.inl (by omega)

lemma mnrUpdate_locality {n : ℕ} (G : DiGraph n) (ord : Fin n → Fin n)
    (hbij : Function.Bijective ord) (u v w : Fin n) (hvu : (ord v : ℕ) ≤ ord u)
    (hout : (ord w : ℕ) < ord v ∨ (ord u : ℕ) < ord w) :
    mnrUpdate G ord u v w = ord w := by
  classical
  apply Fin.ext
  rw [mnrUpdate_apply_of_ge G ord u v w hvu, ← card_ord_lt_eq ord hbij w]
  unfold mnrRank
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hout with hlt | hgt
  · have hbw : mnrBlock G ord u v w = 0 := mnrBlock_eq_zero G ord u v w hlt
    constructor
    · intro h
      rcases h with h1 | ⟨_, h2⟩
      · omega
      · exact h2
    · intro hzw
      have hbz : mnrBlock G ord u v z = 0 :=
        mnrBlock_eq_zero G ord u v z (lt_trans hzw hlt)
      exact Or.inr ⟨by omega, hzw⟩
  · have hbw : mnrBlock G ord u v w = 3 := mnrBlock_eq_three G ord u v w hvu hgt
    constructor
    · intro h
      rcases h with h1 | ⟨_, h2⟩
      · have hzu : (ord z : ℕ) ≤ ord u :=
          (mnrBlock_lt_three_iff G ord u v z hvu).mp (by omega)
        exact lt_of_le_of_lt hzu hgt
      · exact h2
    · intro hzw
      by_cases hzu : (ord z : ℕ) ≤ ord u
      · have hbz : mnrBlock G ord u v z < 3 :=
          (mnrBlock_lt_three_iff G ord u v z hvu).mpr hzu
        exact Or.inl (by omega)
      · have hbz : mnrBlock G ord u v z = 3 :=
          mnrBlock_eq_three G ord u v z hvu (lt_of_not_ge hzu)
        exact Or.inr ⟨by omega, hzw⟩

lemma mnrUpdate_left_shift_B {n : ℕ} (G : DiGraph n) (ord : Fin n → Fin n)
    (hbij : Function.Bijective ord) (u v w : Fin n)
    (h1 : (ord v : ℕ) ≤ ord w) (h2 : (ord w : ℕ) ≤ ord u) (hr : ¬ Reachable G v w) :
    (mnrUpdate G ord u v w : ℕ) ≤ ord w := by
  classical
  have hvu : (ord v : ℕ) ≤ ord u := le_trans h1 h2
  rw [mnrUpdate_apply_of_ge G ord u v w hvu, ← card_ord_lt_eq ord hbij w]
  unfold mnrRank
  apply Finset.card_le_card
  intro z hz
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  have hbw : mnrBlock G ord u v w = 1 := mnrBlock_eq_one G ord u v w h1 h2 hr
  rcases hz with hlt | ⟨_, hord_lt⟩
  · have hbz0 : mnrBlock G ord u v z = 0 := by omega
    have hzv : (ord z : ℕ) < ord v := (mnrBlock_eq_zero_iff G ord u v z).mp hbz0
    exact lt_of_lt_of_le hzv h1
  · exact hord_lt

lemma mnrUpdate_right_shift_F {n : ℕ} (G : DiGraph n) (ord : Fin n → Fin n)
    (hbij : Function.Bijective ord) (u v w : Fin n)
    (h1 : (ord v : ℕ) ≤ ord w) (h2 : (ord w : ℕ) ≤ ord u) (hr : Reachable G v w) :
    (ord w : ℕ) ≤ mnrUpdate G ord u v w := by
  classical
  have hvu : (ord v : ℕ) ≤ ord u := le_trans h1 h2
  rw [mnrUpdate_apply_of_ge G ord u v w hvu, ← card_ord_lt_eq ord hbij w]
  unfold mnrRank
  apply Finset.card_le_card
  intro z hz
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  have hbw : mnrBlock G ord u v w = 2 := mnrBlock_eq_two G ord u v w h1 h2 hr
  have hzu : (ord z : ℕ) ≤ ord u := le_trans (le_of_lt hz) h2
  have hbz_lt3 : mnrBlock G ord u v z < 3 := (mnrBlock_lt_three_iff G ord u v z hvu).mpr hzu
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hbz_lt3) with hlt | heq
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, hz⟩

lemma mnrStepCost_le_window {n : ℕ} (G : DiGraph n) (ord : Fin n → Fin n)
    (hbij : Function.Bijective ord) (u v : Fin n) (hvu : (ord v : ℕ) ≤ ord u) :
    mnrStepCost G ord u v ≤ (ord u : ℕ) - (ord v : ℕ) + 1 := by
  classical
  unfold mnrStepCost
  have hsub : Finset.univ.filter (fun w : Fin n => mnrUpdate G ord u v w ≠ ord w) ⊆
      Finset.univ.filter (fun w : Fin n => (ord v : ℕ) ≤ ord w ∧ (ord w : ℕ) ≤ ord u) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    by_contra hout
    have hout' : (ord w : ℕ) < ord v ∨ (ord u : ℕ) < ord w := by omega
    exact hw (mnrUpdate_locality G ord hbij u v w hvu hout')
  have hcard : (Finset.univ.filter (fun w : Fin n => (ord v : ℕ) ≤ ord w ∧ (ord w : ℕ) ≤ ord u)).card ≤
      (Finset.Icc (ord v : ℕ) (ord u : ℕ)).card := by
    have hinj : Set.InjOn (fun w : Fin n => (ord w : ℕ))
        (Finset.univ.filter (fun w : Fin n => (ord v : ℕ) ≤ ord w ∧ (ord w : ℕ) ≤ ord u)) := by
      intro a _ b _ hab
      exact hbij.1 (Fin.ext hab)
    rw [← Finset.card_image_of_injOn hinj]
    apply Finset.card_le_card
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨w, hw, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact Finset.mem_Icc.mpr hw
  calc (Finset.univ.filter (fun w : Fin n => mnrUpdate G ord u v w ≠ ord w)).card
      ≤ (Finset.univ.filter (fun w : Fin n => (ord v : ℕ) ≤ ord w ∧ (ord w : ℕ) ≤ ord u)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.Icc (ord v : ℕ) (ord u : ℕ)).card := hcard
    _ = (ord u : ℕ) - (ord v : ℕ) + 1 := by
        rw [Nat.card_Icc]
        omega

lemma mnrStepCost_le_n {n : ℕ} (G : DiGraph n) (ord : Fin n → Fin n) (u v : Fin n) :
    mnrStepCost G ord u v ≤ n := by
  classical
  unfold mnrStepCost
  calc (Finset.univ.filter (fun w : Fin n => mnrUpdate G ord u v w ≠ ord w)).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

lemma mnrStepCost_zero_of_lt {n : ℕ} (G : DiGraph n) (ord : Fin n → Fin n) (u v : Fin n)
    (h : (ord u : ℕ) < ord v) : mnrStepCost G ord u v = 0 := by
  classical
  unfold mnrStepCost
  rw [mnrUpdate_eq_ord_of_lt G ord u v h]
  simp

/-! ### Section 3: Incremental Stream Maintenance & Constructive DAG Topo-Order -/

lemma graphOfEdges_mono {n : ℕ} (G₁ G₂ : DiGraph n)
    (hsub : ∀ x y, G₁ x y → G₂ x y) (σ : List (Fin n × Fin n)) :
    ∀ x y, graphOfEdges G₁ σ x y → graphOfEdges G₂ σ x y := by
  induction σ generalizing G₁ G₂ with
  | nil => exact hsub
  | cons e es ih =>
      apply ih
      intro x y h
      rcases h with h1 | h2
      · exact Or.inl (hsub x y h1)
      · exact Or.inr h2

lemma graphOfEdges_subset {n : ℕ} (G : DiGraph n) (σ : List (Fin n × Fin n)) :
    ∀ x y, G x y → graphOfEdges G σ x y := by
  induction σ generalizing G with
  | nil => intro x y h; exact h
  | cons e es ih =>
      intro x y h
      exact ih (addEdge G e.1 e.2) x y (Or.inl h)

lemma mnrRun_correct {n : ℕ} (G : DiGraph n) (ord : Fin n → Fin n) (σ : List (Fin n × Fin n))
    (hord : IsTopoOrder G ord) (hacyc : IsAcyclic (graphOfEdges G σ)) :
    IsTopoOrder (graphOfEdges G σ) (mnrRun G ord σ) ∧
    mnrTotalCost G ord σ ≤ σ.length * n := by
  induction σ generalizing G ord with
  | nil =>
      simp [graphOfEdges, mnrRun, mnrTotalCost, hord]
  | cons e es ih =>
      have hacyc_step : IsAcyclic (addEdge G e.1 e.2) :=
        isAcyclic_mono (graphOfEdges_subset (addEdge G e.1 e.2) es) hacyc
      have hGacyc : IsAcyclic G := isAcyclic_of_isTopoOrder G ord hord
      have hnot : ¬ Reachable G e.2 e.1 :=
        (isAcyclic_addEdge_iff G e.1 e.2 hGacyc).mp hacyc_step
      have hord' : IsTopoOrder (addEdge G e.1 e.2) (mnrUpdate G ord e.1 e.2) :=
        mnrUpdate_isTopoOrder G ord hord e.1 e.2 hnot
      obtain ⟨hfinal, hcost⟩ := ih (addEdge G e.1 e.2) (mnrUpdate G ord e.1 e.2) hord' hacyc
      refine ⟨hfinal, ?_⟩
      simp only [mnrTotalCost, List.length_cons]
      have hstep : mnrStepCost G ord e.1 e.2 ≤ n := mnrStepCost_le_n G ord e.1 e.2
      calc mnrStepCost G ord e.1 e.2 +
            mnrTotalCost (addEdge G e.1 e.2) (mnrUpdate G ord e.1 e.2) es
          ≤ n + es.length * n := Nat.add_le_add hstep hcost
        _ = (es.length + 1) * n := by ring

lemma isTopoOrder_empty_id (n : ℕ) : IsTopoOrder (emptyGraph n) id := by
  refine ⟨Function.bijective_id, ?_⟩
  intro u v h
  exact False.elim h

lemma graphOfEdges_iff_mem {n : ℕ} (G : DiGraph n) (σ : List (Fin n × Fin n)) (x y : Fin n) :
    graphOfEdges G σ x y ↔ G x y ∨ (x, y) ∈ σ := by
  induction σ generalizing G with
  | nil => simp [graphOfEdges]
  | cons e es ih =>
      simp only [graphOfEdges, ih, addEdge, List.mem_cons]
      constructor
      · rintro ((hG | ⟨rfl, rfl⟩) | hmem)
        · exact Or.inl hG
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr hmem)
      · rintro (hG | heq | hmem)
        · exact Or.inl (Or.inl hG)
        · cases heq; exact Or.inl (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr hmem

lemma exists_topoOrder_of_isAcyclic {n : ℕ} (G : DiGraph n) (hG : IsAcyclic G) :
    ∃ ord : Fin n → Fin n, IsTopoOrder G ord := by
  classical
  let σ : List (Fin n × Fin n) :=
    (Finset.univ.filter (fun p : Fin n × Fin n => G p.1 p.2)).toList
  have heq : graphOfEdges (emptyGraph n) σ = G := by
    funext x y
    apply propext
    rw [graphOfEdges_iff_mem]
    simp [emptyGraph, σ]
  have hacyc : IsAcyclic (graphOfEdges (emptyGraph n) σ) := heq ▸ hG
  obtain ⟨hord, _⟩ := mnrRun_correct (emptyGraph n) id σ (isTopoOrder_empty_id n) hacyc
  exact ⟨mnrRun (emptyGraph n) id σ, heq ▸ hord⟩

/-! ### Section 4: Longest-Path Level Potential & Tight `n(n-1)/2` Amortized Bound -/

lemma hasPathLen_le_ord {n : ℕ} {G : DiGraph n} {ord : Fin n → Fin n}
    (hord : IsTopoOrder G ord) :
    ∀ k (x : Fin n), HasPathLen G k x → k ≤ (ord x : ℕ)
  | 0, _, _ => Nat.zero_le _
  | k + 1, x, ⟨y, hyx, hy⟩ => by
      have hk : k ≤ (ord y : ℕ) := hasPathLen_le_ord hord k y hy
      have hlt : (ord y : ℕ) < ord x := hord.2 y x hyx
      omega

lemma hasPathLen_mono {n : ℕ} {G₁ G₂ : DiGraph n}
    (hsub : ∀ a b, G₁ a b → G₂ a b) :
    ∀ k (x : Fin n), HasPathLen G₁ k x → HasPathLen G₂ k x
  | 0, _, _ => trivial
  | k + 1, x, ⟨y, hyx, hy⟩ => ⟨y, hsub y x hyx, hasPathLen_mono hsub k y hy⟩

lemma level_hasPathLen {n : ℕ} (G : DiGraph n) (x : Fin n) :
    HasPathLen G (level G x) x := by
  classical
  unfold level
  have hne : ((Finset.range n).filter (fun k => HasPathLen G k x)).Nonempty := by
    refine ⟨0, ?_⟩
    simp [Finset.mem_filter, Finset.mem_range, x.pos, HasPathLen]
  obtain ⟨k, hk_mem, hk_sup⟩ :=
    Finset.exists_mem_eq_sup _ hne (id : ℕ → ℕ)
  rw [hk_sup]
  exact (Finset.mem_filter.mp hk_mem).2

lemma le_level_of_hasPathLen {n : ℕ} (G : DiGraph n) (x : Fin n) {k : ℕ}
    (hkn : k < n) (hk : HasPathLen G k x) : k ≤ level G x := by
  classical
  unfold level
  have hmem : k ∈ (Finset.range n).filter (fun j => HasPathLen G j x) := by
    simp [Finset.mem_filter, Finset.mem_range, hkn, hk]
  exact Finset.le_sup (f := (id : ℕ → ℕ)) hmem

lemma level_le_ord {n : ℕ} {G : DiGraph n} {ord : Fin n → Fin n}
    (hord : IsTopoOrder G ord) (x : Fin n) :
    level G x ≤ (ord x : ℕ) :=
  hasPathLen_le_ord hord (level G x) x (level_hasPathLen G x)

lemma level_lt_n {n : ℕ} {G : DiGraph n} (hG : IsAcyclic G) (x : Fin n) :
    level G x < n := by
  obtain ⟨ord, hord⟩ := exists_topoOrder_of_isAcyclic G hG
  exact lt_of_le_of_lt (level_le_ord hord x) (ord x).isLt

lemma level_edge_strict {n : ℕ} {G : DiGraph n} (hG : IsAcyclic G) {y x : Fin n}
    (hyx : G y x) : level G y < level G x := by
  obtain ⟨ord, hord⟩ := exists_topoOrder_of_isAcyclic G hG
  have hy_path : HasPathLen G (level G y) y := level_hasPathLen G y
  have hx_path : HasPathLen G (level G y + 1) x := ⟨y, hyx, hy_path⟩
  have hlt : level G y + 1 < n := by
    have hle : level G y + 1 ≤ (ord x : ℕ) := hasPathLen_le_ord hord _ x hx_path
    exact lt_of_le_of_lt hle (ord x).isLt
  exact le_level_of_hasPathLen G x hlt hx_path

lemma level_mono {n : ℕ} {G₁ G₂ : DiGraph n}
    (hsub : ∀ a b, G₁ a b → G₂ a b) (x : Fin n) :
    level G₁ x ≤ level G₂ x := by
  classical
  unfold level
  apply Finset.sup_mono
  intro k hk
  simp only [Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, hasPathLen_mono hsub k x hk.2⟩

lemma sum_range_id_eq (n : ℕ) :
    ∑ k ∈ Finset.range n, k = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [Nat.add_sub_cancel]
      have hmul : 2 ∣ m * (m - 1) := Nat.even_mul_pred_self m |>.two_dvd
      rcases hmul with ⟨q, hq⟩
      have h2 : (m + 1) * m = 2 * (q + m) := by
        cases m with
        | zero => simp at hq; omega
        | succ k =>
            have : (k + 1) * k = 2 * q := by simpa using hq
            linarith
      omega

lemma sum_ord_eq {n : ℕ} (ord : Fin n → Fin n) (hbij : Function.Bijective ord) :
    ∑ x : Fin n, (ord x : ℕ) = n * (n - 1) / 2 := by
  have h1 : ∑ x : Fin n, (ord x : ℕ) = ∑ x : Fin n, (x : ℕ) := by
    refine Fintype.sum_bijective ord hbij _ _ (fun _ => rfl)
  rw [h1, Fin.sum_univ_eq_sum_range (fun k => k) n, sum_range_id_eq]

lemma sum_level_le {n : ℕ} (G : DiGraph n) (hG : IsAcyclic G) :
    ∑ x : Fin n, level G x ≤ n * (n - 1) / 2 := by
  obtain ⟨ord, hord⟩ := exists_topoOrder_of_isAcyclic G hG
  calc ∑ x : Fin n, level G x
      ≤ ∑ x : Fin n, (ord x : ℕ) := Finset.sum_le_sum (fun x _ => level_le_ord hord x)
    _ = n * (n - 1) / 2 := sum_ord_eq ord hord.1

lemma telescope_nat_fin {m : ℕ} (f : Fin (m + 1) → ℕ)
    (hmono : ∀ t : Fin m, f t.castSucc ≤ f t.succ) :
    ∑ t : Fin m, (f t.succ - f t.castSucc) = f (Fin.last m) - f 0 := by
  induction m with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      have hmono' : ∀ t : Fin k, f t.castSucc.castSucc ≤ f t.succ.castSucc := by
        intro t
        have hsc : t.castSucc.succ = t.succ.castSucc := Fin.ext rfl
        rw [← hsc]
        exact hmono t.castSucc
      have ih' := ih (fun i => f i.castSucc) hmono'
      have hsum_eq : ∑ i : Fin k, (f i.castSucc.succ - f i.castSucc.castSucc) =
          ∑ t : Fin k, (f t.succ.castSucc - f t.castSucc.castSucc) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hsc : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
        rw [hsc]
      have hle1 : f 0 ≤ f (Fin.last k).castSucc := by
        have : ∀ j : Fin (k + 1), f 0 ≤ f j.castSucc := by
          intro j
          induction j using Fin.induction with
          | zero => exact le_rfl
          | succ i hi =>
              have hsc : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
              rw [← hsc]
              exact le_trans hi (hmono i.castSucc)
        exact this (Fin.last k)
      have hle2 : f (Fin.last k).castSucc ≤ f (Fin.last (k + 1)) := by
        simpa [Fin.succ_last] using hmono (Fin.last k)
      have hlast : (Fin.last k).succ = Fin.last (k + 1) := Fin.succ_last k
      rw [hsum_eq, ih', hlast]
      change f (Fin.last k).castSucc - f 0 + (f (Fin.last (k + 1)) - f (Fin.last k).castSucc) =
        f (Fin.last (k + 1)) - f 0
      omega

lemma level_chain_potential {n m : ℕ} (G : Fin (m + 1) → DiGraph n)
    (hmono : ∀ t : Fin m, ∀ x y : Fin n, G t.castSucc x y → G t.succ x y)
    (hacyc : IsAcyclic (G (Fin.last m))) :
    (∀ t : Fin m, ∀ x : Fin n, level (G t.castSucc) x ≤ level (G t.succ) x) ∧
    ∑ t : Fin m, ∑ x : Fin n, (level (G t.succ) x - level (G t.castSucc) x) ≤
      n * (n - 1) / 2 := by
  have hlev_mono : ∀ t : Fin m, ∀ x : Fin n, level (G t.castSucc) x ≤ level (G t.succ) x :=
    fun t x => level_mono (hmono t) x
  refine ⟨hlev_mono, ?_⟩
  rw [Finset.sum_comm]
  have htel : ∀ x : Fin n,
      ∑ t : Fin m, (level (G t.succ) x - level (G t.castSucc) x) =
        level (G (Fin.last m)) x - level (G 0) x :=
    fun x => telescope_nat_fin (fun t => level (G t) x) (fun t => hlev_mono t x)
  calc ∑ x : Fin n, ∑ t : Fin m, (level (G t.succ) x - level (G t.castSucc) x)
      = ∑ x : Fin n, (level (G (Fin.last m)) x - level (G 0) x) :=
        Finset.sum_congr rfl (fun x _ => htel x)
    _ ≤ ∑ x : Fin n, level (G (Fin.last m)) x :=
        Finset.sum_le_sum (fun x _ => Nat.sub_le _ _)
    _ ≤ n * (n - 1) / 2 := sum_level_le (G (Fin.last m)) hacyc

/-! ### Section 5: Tightness on the Directed Chain Graph -/

lemma chainGraph_isTopoOrder_id (n : ℕ) : IsTopoOrder (chainGraph n) id := by
  refine ⟨Function.bijective_id, ?_⟩
  intro x y hxy
  simp only [chainGraph, id_eq] at hxy ⊢
  omega

lemma chainGraph_hasPathLen (n : ℕ) :
    ∀ (k : ℕ) (x : Fin n), k = (x : ℕ) → HasPathLen (chainGraph n) k x
  | 0, _, _ => trivial
  | k + 1, x, hk => by
      let y : Fin n := ⟨k, by omega⟩
      refine ⟨y, ?_, chainGraph_hasPathLen n k y rfl⟩
      simp [chainGraph, y, hk]

lemma chainGraph_level (n : ℕ) (x : Fin n) : level (chainGraph n) x = (x : ℕ) := by
  apply le_antisymm
  · exact level_le_ord (chainGraph_isTopoOrder_id n) x
  · exact le_level_of_hasPathLen (chainGraph n) x x.isLt
      (chainGraph_hasPathLen n (x : ℕ) x rfl)

lemma chainGraph_tight (n : ℕ) :
    IsAcyclic (chainGraph n) ∧ ∑ x : Fin n, level (chainGraph n) x = n * (n - 1) / 2 := by
  refine ⟨isAcyclic_of_isTopoOrder (chainGraph n) id (chainGraph_isTopoOrder_id n), ?_⟩
  calc ∑ x : Fin n, level (chainGraph n) x
      = ∑ x : Fin n, (x : ℕ) := Finset.sum_congr rfl (fun x _ => chainGraph_level n x)
    _ = n * (n - 1) / 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun k => k) n, sum_range_id_eq]

/-! ### Section 6: Main Theorem Assembly -/

theorem main_proof :
    (∀ (n : ℕ) (G : DiGraph n) (ord : Fin n → Fin n),
      IsTopoOrder G ord → IsAcyclic G) ∧
    (∀ (n : ℕ) (G : DiGraph n) (u v : Fin n),
      IsAcyclic G → (IsAcyclic (addEdge G u v) ↔ ¬ Reachable G v u)) ∧
    (∀ (n : ℕ) (G : DiGraph n) (ord : Fin n → Fin n) (u v : Fin n),
      IsTopoOrder G ord → ¬ Reachable G v u →
      IsTopoOrder (addEdge G u v) (mnrUpdate G ord u v) ∧
      ((ord u : ℕ) < ord v →
        mnrUpdate G ord u v = ord ∧ mnrStepCost G ord u v = 0) ∧
      ((ord v : ℕ) ≤ ord u →
        (∀ w : Fin n, ((ord w : ℕ) < ord v ∨ (ord u : ℕ) < ord w) →
          mnrUpdate G ord u v w = ord w) ∧
        (∀ w : Fin n, (ord v : ℕ) ≤ ord w → (ord w : ℕ) ≤ ord u → ¬ Reachable G v w →
          (mnrUpdate G ord u v w : ℕ) ≤ ord w) ∧
        (∀ w : Fin n, (ord v : ℕ) ≤ ord w → (ord w : ℕ) ≤ ord u → Reachable G v w →
          (ord w : ℕ) ≤ mnrUpdate G ord u v w) ∧
        mnrStepCost G ord u v ≤ (ord u : ℕ) - (ord v : ℕ) + 1 ∧
        mnrStepCost G ord u v ≤ n)) ∧
    (∀ (n : ℕ) (σ : List (Fin n × Fin n)),
      IsAcyclic (graphOfEdges (emptyGraph n) σ) →
      IsTopoOrder (graphOfEdges (emptyGraph n) σ) (mnrRun (emptyGraph n) id σ) ∧
      mnrTotalCost (emptyGraph n) id σ ≤ σ.length * n) ∧
    (∀ (n : ℕ) (G : DiGraph n), IsAcyclic G → ∃ ord : Fin n → Fin n, IsTopoOrder G ord) ∧
    (∀ (n : ℕ) (G : DiGraph n), IsAcyclic G →
      (∀ x : Fin n, level G x < n) ∧
      (∀ y x : Fin n, G y x → level G y < level G x)) ∧
    (∀ (n m : ℕ) (G : Fin (m + 1) → DiGraph n),
      (∀ t : Fin m, ∀ x y : Fin n, G t.castSucc x y → G t.succ x y) →
      IsAcyclic (G (Fin.last m)) →
      (∀ t : Fin m, ∀ x : Fin n, level (G t.castSucc) x ≤ level (G t.succ) x) ∧
      ∑ t : Fin m, ∑ x : Fin n, (level (G t.succ) x - level (G t.castSucc) x) ≤
        n * (n - 1) / 2) ∧
    (∀ (n : ℕ),
      IsAcyclic (chainGraph n) ∧
      ∑ x : Fin n, level (chainGraph n) x = n * (n - 1) / 2) := by
  refine ⟨fun n G ord h => isAcyclic_of_isTopoOrder G ord h,
    fun n G u v h => isAcyclic_addEdge_iff G u v h,
    fun n G ord u v hord hnot => ⟨mnrUpdate_isTopoOrder G ord hord u v hnot,
      fun hlt => ⟨mnrUpdate_eq_ord_of_lt G ord u v hlt, mnrStepCost_zero_of_lt G ord u v hlt⟩,
      fun hle => ⟨fun w hout => mnrUpdate_locality G ord hord.1 u v w hle hout,
        fun w h1 h2 hr => mnrUpdate_left_shift_B G ord hord.1 u v w h1 h2 hr,
        fun w h1 h2 hr => mnrUpdate_right_shift_F G ord hord.1 u v w h1 h2 hr,
        mnrStepCost_le_window G ord hord.1 u v hle,
        mnrStepCost_le_n G ord u v⟩⟩,
    fun n σ hacyc => mnrRun_correct (emptyGraph n) id σ (isTopoOrder_empty_id n) hacyc,
    fun n G hG => exists_topoOrder_of_isAcyclic G hG,
    fun n G hG => ⟨fun x => level_lt_n hG x, fun y x hyx => level_edge_strict hG hyx⟩,
    fun n m G hmono hacyc => level_chain_potential G hmono hacyc,
    fun n => chainGraph_tight n⟩

end OMA.S_e_incr_topo

theorem OMA.solution :
    type_of% @OMA.S_e_incr_topo.main :=
  OMA.S_e_incr_topo.main_proof
