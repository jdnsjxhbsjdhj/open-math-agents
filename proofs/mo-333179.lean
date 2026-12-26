import OMAStatements.S_mo_333179

open OMA.S_mo_333179

namespace W

variable {R : Type} [CommRing R] {P : Type} [SemilatticeInf P] [DecidableEq P]

lemma d_single (D : Diagram R P) (n : ℕ) (α : Fin (n + 2) → P) (x : D.M (meet α)) :
    d D n (DFinsupp.single α x) = ∑ i : Fin (n + 2),
      (-1 : R) ^ (i : ℕ) • DFinsupp.single (α ∘ i.succAbove) (D.map (face_le α i) x) := by
  unfold d
  rw [DFinsupp.lsum_single]
  simp [LinearMap.sum_apply]

lemma single_congr (D : Diagram R P) {n : ℕ} {a : P} (x : D.M a) {β γ : Fin (n + 1) → P}
    (e : β = γ) (h : a ≤ meet β) (k : a ≤ meet γ) :
    (DFinsupp.single β (D.map h x) : Chains D n) = DFinsupp.single γ (D.map k x) := by
  subst e; rfl

lemma rep_congr (V : P) {n : ℕ} {β γ : Fin (n + 1) → P} (e : β = γ)
    (x : (rep (R := R) V).M (meet β)) (y : (rep (R := R) V).M (meet γ))
    (h : (show repSub (R := R) V (meet β) from x).1 = (show repSub (R := R) V (meet γ) from y).1) :
    (DFinsupp.single β x : Chains (rep V) n) = DFinsupp.single γ y := by
  subst e
  have : x = y := Subtype.ext h
  rw [this]

lemma cons_mono (V : P) {n : ℕ} (α : Fin (n + 1) → P) :
    (repSub (R := R) V (meet α)) ≤ repSub V (meet (Fin.cons V α : Fin (n + 2) → P)) := by
  rintro x (hx | hx)
  · exact Or.inl hx
  · refine Or.inr (le_meet fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa using hx.trans (meet_le α j)

noncomputable def h (V : P) (n : ℕ) : Chains (rep (R := R) V) n →ₗ[R] Chains (rep (R := R) V) (n + 1) :=
  DFinsupp.lsum ℕ (fun α => (DFinsupp.lsingle (R := R)
    (M := fun β : Fin (n + 2) → P => (rep (R := R) V).M (meet β)) (Fin.cons V α)).comp
      (Submodule.inclusion (cons_mono V α)))

lemma h_single (V : P) (n : ℕ) (α : Fin (n + 1) → P) (x : (rep (R := R) V).M (meet α)) :
    h V n (DFinsupp.single α x) = DFinsupp.single (Fin.cons V α : Fin (n + 2) → P)
      (Submodule.inclusion (cons_mono V α) x) := by
  unfold h
  rw [DFinsupp.lsum_single]
  rfl

lemma cons_face {n : ℕ} (V : P) (α : Fin (n + 2) → P) (i : Fin (n + 2)) :
    (Fin.cons V α : Fin (n + 3) → P) ∘ i.succ.succAbove = Fin.cons V (α ∘ i.succAbove) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [Fin.succ_succAbove_zero]
  · simp [Fin.succ_succAbove_succ]

lemma cons_face0 {n : ℕ} (V : P) (α : Fin (n + 2) → P) :
    (Fin.cons V α : Fin (n + 3) → P) ∘ (0 : Fin (n + 3)).succAbove = α := by
  funext j
  simp

lemma homotopy (V : P) (n : ℕ) (c : Chains (rep (R := R) V) (n + 1)) :
    d (rep V) (n + 1) (h V (n + 1) c) + h V n (d (rep V) n c) = c := by
  have key : (d (rep V) (n + 1)).comp (h V (n + 1)) + (h V n).comp (d (rep (R := R) V) n)
      = LinearMap.id := by
    refine DFinsupp.lhom_ext fun α x => ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply]
    rw [h_single, d_single, d_single, map_sum, Fin.sum_univ_succ]
    have e0 : (-1 : R) ^ ((0 : Fin (n + 3)) : ℕ) • (DFinsupp.single
        ((Fin.cons V α : Fin (n + 3) → P) ∘ (0 : Fin (n + 3)).succAbove)
        ((rep V).map (face_le _ 0) (Submodule.inclusion (cons_mono V α) x)) :
          Chains (rep (R := R) V) (n + 1)) = DFinsupp.single α x := by
      rw [Fin.val_zero, pow_zero, one_smul]
      exact rep_congr V (cons_face0 V α) _ _ rfl
    rw [e0, add_assoc, ← Finset.sum_add_distrib]
    refine add_eq_left.mpr ?_
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, h_single, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, neg_add_eq_zero]
    congr 1
    exact rep_congr V (cons_face V α i) _ _ rfl
  have := LinearMap.congr_fun key c
  simpa using this

lemma aug_single (V : P) (α : Fin 1 → P) (x : (rep (R := R) V).M (meet α)) :
    aug V (DFinsupp.single α x) = (show repSub (R := R) V (meet α) from x).1 := by
  unfold aug
  rw [DFinsupp.lsum_single]
  rfl

noncomputable def base (V : P) : R →ₗ[R] Chains (rep (R := R) V) 0 where
  toFun r := DFinsupp.single (fun _ => V)
    (⟨r, Or.inr (le_meet (α := fun _ : Fin 1 => V) fun _ => le_refl V)⟩ :
      repSub (R := R) V (meet fun _ : Fin 1 => V))
  map_add' a b := by
    rw [← DFinsupp.single_add]; rfl
  map_smul' c a := by
    rw [RingHom.id_apply, ← DFinsupp.single_smul]; rfl

lemma homotopy0 (V : P) (c : Chains (rep (R := R) V) 0) :
    d (rep V) 0 (h V 0 c) + base V (aug V c) = c := by
  have key : (d (rep V) 0).comp (h V 0) + (base V).comp (aug (R := R) V) = LinearMap.id := by
    refine DFinsupp.lhom_ext fun α x => ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply]
    rw [h_single, d_single, aug_single, Fin.sum_univ_two]
    have e0 : (-1 : R) ^ ((0 : Fin 2) : ℕ) • (DFinsupp.single
        ((Fin.cons V α : Fin 2 → P) ∘ (0 : Fin 2).succAbove)
        ((rep V).map (face_le _ 0) (Submodule.inclusion (cons_mono V α) x)) :
          Chains (rep (R := R) V) 0) = DFinsupp.single α x := by
      rw [Fin.val_zero, pow_zero, one_smul]
      refine rep_congr V ?_ _ _ rfl
      funext j
      simp
    rw [e0, add_assoc]
    refine add_eq_left.mpr ?_
    rw [Fin.val_one, pow_one, neg_one_smul, neg_add_eq_zero]
    refine rep_congr V ?_ _ _ rfl
    funext j
    have : j = 0 := Fin.ext (by omega)
    subst this
    rfl
  have := LinearMap.congr_fun key c
  simpa using this

lemma aug_d (V : P) : (aug (R := R) V).comp (d (rep V) 0) = 0 := by
  refine DFinsupp.lhom_ext fun α x => ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  rw [d_single, map_sum, Fin.sum_univ_two]
  rw [map_smul, map_smul, aug_single, aug_single]
  simp [rep, Submodule.coe_inclusion]
  exact add_neg_cancel _

end W

theorem OMA.solution : type_of% @OMA.S_mo_333179.main := by
  intro R _ P _ _
  refine ⟨fun D => ⟨?_, ?_⟩, fun V => ⟨?_, ?_, ?_⟩⟩
  · intro a b hab x
    have hm : meet (![a, b] : Fin 2 → P) = a := by
      apply le_antisymm
      · simpa using meet_le (![a, b] : Fin 2 → P) 0
      · refine le_meet fun i => ?_
        fin_cases i <;> simp [hab]
    refine ⟨DFinsupp.single ![a, b] (D.map (le_of_eq hm.symm) x), ?_⟩
    rw [W.d_single, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
      neg_one_smul, ← sub_eq_add_neg, D.map_comp, D.map_comp]
    unfold incl
    rw [D.map_comp]
    congr 1
    · refine W.single_congr D x ?_ _ _
      funext j
      have : j = 0 := Fin.ext (by omega)
      subst this; rfl
    · refine W.single_congr D x ?_ _ _
      funext j
      have : j = 0 := Fin.ext (by omega)
      subst this; rfl
  · intro N _ _ g hg
    refine ⟨DFinsupp.lsum ℕ (fun α => g (meet α)), ⟨?_, ?_⟩, ?_⟩
    · intro α x
      rw [DFinsupp.lsum_single]
    · refine DFinsupp.lhom_ext fun α x => ?_
      simp only [LinearMap.comp_apply, LinearMap.zero_apply]
      rw [W.d_single, map_sum, Fin.sum_univ_two]
      rw [map_smul, map_smul, DFinsupp.lsum_single, DFinsupp.lsum_single, hg, hg]
      simp
    · rintro φ ⟨hφ, -⟩
      refine DFinsupp.lhom_ext fun α x => ?_
      rw [hφ, DFinsupp.lsum_single]
  · intro r
    refine ⟨W.base V r, ?_⟩
    show aug V (DFinsupp.single _ _) = r
    rw [W.aug_single]
  · apply le_antisymm
    · intro c hc
      refine ⟨W.h V 0 c, ?_⟩
      have := W.homotopy0 V c
      rw [LinearMap.mem_ker.mp hc, map_zero, add_zero] at this
      exact this
    · rintro _ ⟨c, rfl⟩
      exact LinearMap.congr_fun (W.aug_d V) c
  · intro n c hc
    refine ⟨W.h V (n + 1) c, ?_⟩
    have := W.homotopy V n c
    rw [LinearMap.mem_ker.mp hc, map_zero, add_zero] at this
    exact this
