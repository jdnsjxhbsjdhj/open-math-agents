import OMAStatements.S_mo_440101
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_440101_R1

-- A system of finite p-groups. Each stage maps into the next derived subgroup.
-- For each marked element, strict exponent growth among subgroups omitting it is well-founded.
def H1 : Prop :=
  ∃ (p : ℕ) (F : ℕ → Type) (groups : ∀ n, Group (F n)),
    letI := groups
    ∃ e : ∀ i j, i ≤ j → F i →* F j,
      DirectedSystem F (fun i j h => e i j h) ∧
      (∀ i j h, Function.Injective (e i j h)) ∧
      (∀ n, Finite (F n)) ∧ p.Prime ∧ (∀ n, IsPGroup p (F n)) ∧
      (∀ n x, e n (n + 1) (Nat.le_succ n) x ∈ commutator (F (n + 1))) ∧
      (∀ k > 0, ∃ n, ∃ x : F n, x ^ k ≠ 1) ∧
      ∀ i (a : F i), WellFounded (fun (Y X : Σ n, Subgroup (F n)) =>
        ∃ (hi : i ≤ Y.1) (h : X.1 < Y.1),
          X.2.map (e X.1 Y.1 h.le) ≤ Y.2 ∧ e i Y.1 hi a ∉ Y.2 ∧
          ¬ Monoid.exponent Y.2 ∣ Monoid.exponent X.2)

-- Well-founded exponent growth forces every proper subgroup of a covered group to be bounded.
def H2 : Prop :=
  ∀ (F : ℕ → Type) [∀ n, Group (F n)] (e : ∀ i j, i ≤ j → F i →* F j)
    (G : Type) [Group G] (f : ∀ n, F n →* G),
    (∀ n, Finite (F n)) →
    (∀ i j (h : i ≤ j) x, f j (e i j h x) = f i x) →
    (∀ g : G, ∃ n x, f n x = g) →
    (∀ i (a : F i), WellFounded (fun (Y X : Σ n, Subgroup (F n)) =>
      ∃ (hi : i ≤ Y.1) (h : X.1 < Y.1),
        X.2.map (e X.1 Y.1 h.le) ≤ Y.2 ∧ e i Y.1 hi a ∉ Y.2 ∧
        ¬ Monoid.exponent Y.2 ∣ Monoid.exponent X.2)) →
    ∀ H : Subgroup G, H ≠ ⊤ → Monoid.exponent H ≠ 0

end OMA.R_mo_440101_R1

namespace OMA.R_mo_440101_R1

private theorem locallyFinite_of_cover (F : ℕ → Type) [∀ n, Group (F n)]
    (e : ∀ i j, i ≤ j → F i →* F j) (hfinite : ∀ n, Finite (F n))
    {G : Type} [Group G] (f : ∀ n, F n →* G)
    (compat : ∀ i j (h : i ≤ j) x, f j (e i j h x) = f i x)
    (cover : ∀ g : G, ∃ n x, f n x = g)
    (H : Subgroup G) (hH : H.FG) : Finite H := by
  classical
  obtain ⟨s, rfl⟩ := hH
  have coverFinset (s : Finset G) : ∃ n, ∀ x ∈ s, x ∈ (f n).range := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨m, y, hy⟩ := cover a
      obtain ⟨n, hn⟩ := ih
      refine ⟨max m n, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨e m _ (le_max_left m n) y, (compat m _ _ y).trans hy⟩
      · obtain ⟨z, hz⟩ := hn x hx
        exact ⟨e n _ (le_max_right m n) z, (compat n _ _ z).trans hz⟩
  obtain ⟨n, hn⟩ := coverFinset s
  have hle : Subgroup.closure (↑s : Set G) ≤ (f n).range :=
    (Subgroup.closure_le (K := (f n).range)).mpr hn
  have := hfinite n
  have : Finite (f n).range :=
    Finite.of_surjective (f n).rangeRestrict (MonoidHom.rangeRestrict_surjective _)
  exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

theorem main : H1 → H2 → type_of% @OMA.S_mo_440101.main := by
  rintro ⟨p, F, groups, hF⟩ hbound
  letI := groups
  obtain ⟨e, ds, hins, hfinite, hp, hpgroup, hderived, hgrowth, hwf⟩ := hF
  haveI : DirectedSystem F (fun i j h => e i j h) := ds
  let G := DirectLimit F e
  let f (i : ℕ) : F i →* G :=
    { toFun := fun x => ⟦⟨i, x⟩⟧
      map_one' := (DirectLimit.one_def i).symm
      map_mul' := fun x y => (DirectLimit.mul_def i x y).symm }
  have compat (i j : ℕ) (h : i ≤ j) (x : F i) : f j (e i j h x) = f i x :=
    DirectLimit.mk_apply i j x h
  have cover (g : G) : ∃ n x, f n x = g := by
    obtain ⟨n, x, hx⟩ := DirectLimit.exists_eq_mk e g
    exact ⟨n, x, hx.symm⟩
  refine ⟨p, G, inferInstance, hp, ?_, locallyFinite_of_cover F e hfinite f compat cover,
    ?_, ?_, hbound F e G f hfinite compat cover hwf⟩
  · rw [isPGroup_iff_pow_pow_eq_one]
    intro g
    obtain ⟨n, x, rfl⟩ := cover g
    obtain ⟨k, hk⟩ := (isPGroup_iff_pow_pow_eq_one.mp (hpgroup n)) x
    exact ⟨k, by rw [← map_pow, hk, map_one]⟩
  · apply top_unique
    intro g _
    obtain ⟨n, x, rfl⟩ := cover g
    rw [← compat n (n + 1) (Nat.le_succ n) x]
    have hm := Subgroup.mem_map_of_mem (f (n + 1)) (hderived n x)
    rw [map_commutator_eq] at hm
    exact Subgroup.commutator_mono le_top le_top hm
  · rw [Monoid.exponent_eq_zero_iff_forall]
    intro k hk
    obtain ⟨n, x, hx⟩ := hgrowth k hk
    refine ⟨f n x, ?_⟩
    intro heq
    apply hx
    apply DirectLimit.mk_injective e hins n
    change f n (x ^ k) = f n 1
    simpa only [map_pow, map_one] using heq

end OMA.R_mo_440101_R1

namespace OMA.R_mo_440101_R1

private theorem wellFounded_of_bound (F : ℕ → Type) [∀ n, Group (F n)]
    (e : ∀ i j, i ≤ j → F i →* F j) (hfinite : ∀ n, Finite (F n))
    (hinjStage : ∀ i j h, Function.Injective (e i j h)) {G : Type} [Group G]
    (f : ∀ n, F n →* G)
    (compat : ∀ i j (h : i ≤ j) x, f j (e i j h x) = f i x)
    (hinj : ∀ i, Function.Injective (f i))
    (hbound : ∀ H : Subgroup G, H ≠ ⊤ → Monoid.exponent H ≠ 0)
    (i : ℕ) (a : F i) : WellFounded (fun (Y X : Σ n, Subgroup (F n)) =>
      ∃ (hi : i ≤ Y.1) (h : X.1 < Y.1),
        X.2.map (e X.1 Y.1 h.le) ≤ Y.2 ∧ e i Y.1 hi a ∉ Y.2 ∧
        ¬ Monoid.exponent Y.2 ∣ Monoid.exponent X.2) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨u, hu⟩
  let A : ℕ → Subgroup G := fun n => (u (n + 1)).2.map (f (u (n + 1)).1)
  have hmono : Monotone A := by
    apply monotone_nat_of_le_succ
    intro n y hy
    obtain ⟨z, hz, rfl⟩ := hy
    obtain ⟨_, hn, hle, _, _⟩ := hu (n + 1)
    exact ⟨_, hle (Subgroup.mem_map_of_mem (e _ _ hn.le) hz), compat _ _ _ _⟩
  let H := ⨆ n, A n
  have hnot : f i a ∉ H := by
    rw [show H = ⨆ n, A n from rfl, Subgroup.mem_iSup_of_directed hmono.directed_le]
    rintro ⟨n, b, hb, heq⟩
    obtain ⟨hi, _, _, ha, _⟩ := hu n
    apply ha
    have eq : b = e i (u (n + 1)).1 hi a :=
      hinj _ (heq.trans (compat _ _ _ _).symm)
    exact eq ▸ hb
  have hH : 0 < Monoid.exponent H :=
    Nat.pos_of_ne_zero (hbound H (fun h => hnot (h ▸ Subgroup.mem_top _)))
  let ex : ℕ → ℕ := fun n => Monoid.exponent (u (n + 1)).2
  have hdivExp (n : ℕ) : ex n ∣ Monoid.exponent H := by
    apply Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr
    intro x
    let y : H := ⟨f _ x.val, le_iSup A n (Subgroup.mem_map_of_mem (f _) x.property)⟩
    apply Subtype.ext
    apply hinj (u (n + 1)).1
    change f _ (x.val ^ _) = f _ 1
    rw [map_pow, map_one]
    exact congrArg Subtype.val (Monoid.pow_exponent_eq_one y)
  have hgrow (n : ℕ) : ex n < ex (n + 1) := by
    obtain ⟨_, hn, hle, _, hnotDiv⟩ := hu (n + 1)
    have hdvd : ex n ∣ ex (n + 1) := by
      apply Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr
      intro x
      let y : (u (n + 1 + 1)).2 :=
        ⟨e _ _ hn.le x.val, hle (Subgroup.mem_map_of_mem (e _ _ hn.le) x.property)⟩
      apply Subtype.ext
      apply hinjStage _ _ hn.le
      change e _ _ hn.le (x.val ^ _) = e _ _ hn.le 1
      rw [map_pow, map_one]
      exact congrArg Subtype.val (Monoid.pow_exponent_eq_one y)
    have hfin := hfinite (u (n + 1 + 1)).1
    have hpos : 0 < ex (n + 1) := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
    apply lt_of_le_of_ne (Nat.le_of_dvd hpos hdvd)
    intro heq
    apply hnotDiv
    change ex (n + 1) ∣ ex n
    rw [← heq]
  have hindex (n : ℕ) : n ≤ ex n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n hn => exact hn.trans_lt (hgrow n)
  have hle := Nat.le_of_dvd hH (hdivExp (Monoid.exponent H + 1))
  exact (Nat.not_succ_le_self _) ((hindex _).trans hle)

end OMA.R_mo_440101_R1

namespace OMA.R_mo_440101_R1

private theorem finite_subset_stage {G : Type} [Group G] (F : ℕ → Subgroup G)
    (hmono : Monotone F) (htop : (⨆ n, F n) = ⊤) (s : Finset G) :
    ∃ n, (↑s : Set G) ⊆ F n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x s _ ih =>
    have hx : x ∈ ⨆ n, F n := by rw [htop]; exact Subgroup.mem_top x
    obtain ⟨m, hm⟩ := (Subgroup.mem_iSup_of_directed hmono.directed_le).mp hx
    obtain ⟨n, hn⟩ := ih
    refine ⟨max m n, ?_⟩
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact hmono (le_max_left m n) hm
    · exact hmono (le_max_right m n) (hn hg)

theorem finite_tower_of_witness :
    (∃ (p : ℕ) (G : Type) (_ : Group G), p.Prime ∧ IsPGroup p G ∧
      (∀ H : Subgroup G, H.FG → Finite H) ∧ commutator G = ⊤ ∧ Monoid.exponent G = 0 ∧
      ∀ H : Subgroup G, H ≠ ⊤ → Monoid.exponent H ≠ 0) → H1 := by
  classical
  rintro ⟨p, G, hG, hp, hpgroup, hloc, hperfect, hexp, hbound⟩
  choose x hx using fun n =>
    Monoid.exponent_eq_zero_iff_forall.mp hexp (n + 1) (Nat.succ_pos n)
  have hclosure : Subgroup.closure (Set.range x) = ⊤ := by
    by_contra hn
    let K := Subgroup.closure (Set.range x)
    let e := Monoid.exponent K
    have he : e ≠ 0 := hbound K hn
    have eq : e - 1 + 1 = e := by omega
    let y : K := ⟨x (e - 1), Subgroup.subset_closure ⟨e - 1, rfl⟩⟩
    apply hx (e - 1)
    rw [eq]
    exact congrArg Subtype.val (Monoid.pow_exponent_eq_one y)
  let s : ℕ → Finset G := fun n => (Finset.range n).image x
  let F : ℕ → Subgroup G := fun n => Subgroup.closure (↑(s n) : Set G)
  have hmono : Monotone F := fun m n h =>
    Subgroup.closure_mono (Finset.image_subset_image (Finset.range_mono h))
  have hfinite (n : ℕ) : Finite (F n) := hloc _ ⟨s n, rfl⟩
  have hxmem (n : ℕ) : x n ∈ F (n + 1) :=
    Subgroup.subset_closure (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), rfl⟩)
  have htop : (⨆ n, F n) = ⊤ := by
    apply top_unique
    rw [← hclosure, Subgroup.closure_le]
    rintro _ ⟨n, rfl⟩
    exact Subgroup.mem_iSup_of_mem (n + 1) (hxmem n)
  let C : ℕ → Subgroup G := fun n => ⁅F n, F n⁆
  have hCmono : Monotone C := fun _ _ h => Subgroup.commutator_mono (hmono h) (hmono h)
  have hCtop : (⨆ n, C n) = ⊤ := by
    apply top_unique
    rw [← hperfect, commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    have cover (z : G) : ∃ n, z ∈ F n := by
      refine (Subgroup.mem_iSup_of_directed hmono.directed_le).mp ?_
      rw [htop]
      exact Subgroup.mem_top z
    obtain ⟨i, hi⟩ := cover a
    obtain ⟨j, hj⟩ := cover b
    exact Subgroup.mem_iSup_of_mem (max i j)
      (Subgroup.commutator_mem_commutator (hmono (le_max_left i j) hi) (hmono (le_max_right i j) hj))
  have liftStage (n : ℕ) : ∃ m, F n ≤ C m := by
    obtain ⟨m, hm⟩ := finite_subset_stage C hCmono hCtop (s n)
    exact ⟨m, (Subgroup.closure_le (K := C m)).mpr hm⟩
  choose next hnext using liftStage
  let ix : ℕ → ℕ := Nat.rec 0 (fun _ j => max (j + 1) (next j))
  have hix : Monotone ix := by
    apply monotone_nat_of_le_succ
    intro n
    exact (Nat.le_succ (ix n)).trans (le_max_left _ _)
  have hleix (n : ℕ) : n ≤ ix n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n hn => exact (Nat.succ_le_succ hn).trans (le_max_left _ _)
  let K n := F (ix n)
  let emb (i j : ℕ) (h : i ≤ j) : K i →* K j := Subgroup.inclusion (hmono (hix h))
  have hd : DirectedSystem (fun n => K n) (fun i j h => emb i j h) :=
    ⟨fun _ _ => Subtype.ext rfl, fun _ _ _ _ _ _ => Subtype.ext rfl⟩
  have hfi (n : ℕ) : Finite (K n) := hfinite (ix n)
  have hinj (i j : ℕ) (h : i ≤ j) : Function.Injective (emb i j h) :=
    Subgroup.inclusion_injective (hmono (hix h))
  refine ⟨p, fun n => K n, fun n => inferInstance, emb, hd, hinj, hfi, hp,
    fun n => hpgroup.to_subgroup (K n), ?_, ?_, ?_⟩
  · intro n z
    have hz : z.val ∈ C (ix (n + 1)) :=
      hCmono (le_max_right (ix n + 1) (next (ix n))) (hnext (ix n) z.property)
    change z.val ∈ ⁅K (n + 1), K (n + 1)⁆ at hz
    rw [← Subgroup.map_subtype_commutator] at hz
    obtain ⟨w, hw, heq⟩ := hz
    have eq : w = emb n (n + 1) (Nat.le_succ n) z := Subtype.ext heq
    exact eq ▸ hw
  · intro k hk
    have eq : k - 1 + 1 = k := by omega
    have hmem : x (k - 1) ∈ K k := hmono (hleix k) (eq ▸ hxmem (k - 1))
    refine ⟨k, ⟨x (k - 1), hmem⟩, ?_⟩
    intro h
    apply hx (k - 1)
    rw [eq]
    exact congrArg Subtype.val h
  · exact wellFounded_of_bound (fun n => K n) emb hfi hinj (fun n => (K n).subtype) (fun _ _ _ _ => rfl)
      (fun _ => Subtype.val_injective) hbound

end OMA.R_mo_440101_R1
