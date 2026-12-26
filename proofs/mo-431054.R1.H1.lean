import OMAReductions.R_mo_431054_R1
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal


namespace OMA.MO431054

open Cardinal OMA.S_mo_431054

theorem mk_baire : #(ℕ → ℕ) = 𝔠 := by
  simp only [mk_arrow, lift_id, mk_nat, aleph0_power_aleph0]

theorem mk_strategy : #Strategy = 𝔠 := by
  change #(List ℕ → ℕ) = 𝔠
  simp only [mk_arrow, lift_id, mk_list_eq_mk, mk_nat, aleph0_power_aleph0]

/-- Play the prescribed move for this round, regardless of earlier moves. -/
def fixed (x : ℕ → ℕ) : Strategy := fun h => x (h.length / 2)

theorem history_length (s t : Strategy) (n : ℕ) : (history s t n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [history, ih]

theorem play_fixed_left (x : ℕ → ℕ) (t : Strategy) (k : ℕ) :
    play (fixed x) t (2 * k) = x k := by
  have hm : 2 * k % 2 = 0 := by omega
  have hd : (2 * k) / 2 = k := by omega
  simp [play, hm, fixed, history_length, hd]

theorem play_fixed_right (s : Strategy) (x : ℕ → ℕ) (k : ℕ) :
    play s (fixed x) (2 * k + 1) = x k := by
  have hd : (2 * k + 1) / 2 = k := by omega
  simp [play, fixed, history_length, hd]

end OMA.MO431054


namespace OMA.MO431054

open Cardinal Ordinal Set

private abbrev Stage := (𝔠 : Cardinal.{0}).ord.ToType

private theorem mk_rectangle (i : Stage) : #(Iic i × Iic i) < 𝔠 := by
  have hi : #(Iic i) < 𝔠 := by
    have hcard : #Stage = 𝔠 := Cardinal.mk_ord_toType _
    have htype : (Cardinal.ord #Stage) = typeLT Stage := by
      rw [hcard, Ordinal.type_toType]
    have hinf : ℵ₀ ≤ #Stage := by rw [hcard]; exact Cardinal.aleph0_le_continuum
    simpa [hcard] using Cardinal.mk_Iic_lt i htype hinf
  rw [Cardinal.mk_prod, Cardinal.lift_id]
  exact Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hi hi

private theorem outside_range {D X : Type} (f : D → X) (h : #D < #X) :
    ∃ x, ∀ d, x ≠ f d := by
  obtain ⟨x,hx⟩ := Cardinal.compl_nonempty_of_mk_lt_mk (Cardinal.mk_range_le.trans_lt h : #(range f) < #X)
  exact ⟨x, fun d he => hx ⟨d, he.symm⟩⟩

private theorem bounded_indices {S : Type} (enum : Stage ≃ S) (T : Set S)
    (hT : #T < (𝔠 : Cardinal.{0}).ord.cof) : ∃ i : Stage, ∀ t ∈ T, enum.symm t ≤ i := by
  let R := enum.symm '' T
  have hsmall : #R < Order.cof Stage := by
    rw [Ordinal.cof_toType]
    exact (Cardinal.mk_image_le : #(enum.symm '' T) ≤ #T).trans_lt hT
  have hn : ¬ IsCofinal R := fun hc => (not_le_of_gt hsmall) (Order.cof_le hc)
  unfold IsCofinal at hn
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  exact ⟨i, fun t ht => le_of_lt (hi _ ⟨t,ht,rfl⟩)⟩

/-! A sequence of stages assigns negative and positive outcomes without conflict.
   At each stage, an observation outside a small range gives a fresh strategy. -/
section

variable {S X V : Type} (play : S → S → V)
variable (first second : V → X) (fixed : X → S)
variable (first_fixed : ∀ x t, first (play (fixed x) t) = x)
variable (second_fixed : ∀ s x, second (play s (fixed x)) = x)
variable (enum : Stage ≃ S) (hX : #X = 𝔠)

private noncomputable def pick (i : Stage) (f : Iic i × Iic i → X) : X :=
  Classical.choose (outside_range f (by rw [hX]; exact mk_rectangle i))

private theorem pick_ne (i : Stage) (f : Iic i × Iic i → X) (a : Iic i × Iic i) :
    pick hX i f ≠ f a := Classical.choose_spec (outside_range f (by rw [hX]; exact mk_rectangle i)) a

private noncomputable def earlierPositive [Inhabited S] (i : Stage)
    (prev : ∀ j : Stage, j < i → S × S) (v : Iic i × Iic i) : X :=
  if h : v.1.val < i then second (play (prev v.1.val h).1 (enum v.2.val)) else
    second (play default (enum v.2.val))

private noncomputable def chooseSecond [Inhabited S] (i : Stage) (prev : ∀ j : Stage, j < i → S × S) : S :=
  fixed (pick hX i (earlierPositive play second enum i prev))

private noncomputable def negativeTo (i : Stage) (prev : ∀ j : Stage, j < i → S × S)
    (current : S) (v : Iic i × Iic i) : X :=
  first (play (enum v.2.val) (if h : v.1.val < i then (prev v.1.val h).2 else current))

private noncomputable def selection [Inhabited S] (i : Stage) (prev : ∀ j : Stage, j < i → S × S) : S × S :=
  let t := chooseSecond play second fixed enum hX i prev
  (fixed (pick hX i (negativeTo play first enum i prev t)), t)

private noncomputable def picked [Inhabited S] : Stage → S × S :=
  (wellFounded_lt : WellFounded ((· < ·) : Stage → Stage → Prop)).fix
    (selection play first second fixed enum hX)

private theorem picked_equation [Inhabited S] (i : Stage) :
    picked play first second fixed enum hX i =
      selection play first second fixed enum hX i (fun j _ => picked play first second fixed enum hX j) := by
  unfold picked
  rw [WellFounded.fix_eq]

include first_fixed second_fixed in
private theorem separation [Inhabited S] (i j a b : Stage) (ha : a ≤ i) (hb : b ≤ j) :
    play (picked play first second fixed enum hX i).1 (enum a) ≠
      play (enum b) (picked play first second fixed enum hX j).2 := by
  by_cases hij : i < j
  · conv_rhs => rw [picked_equation play first second fixed enum hX j]
    let prev (k : Stage) (_ : k < j) : S × S := picked play first second fixed enum hX k
    let obs := earlierPositive play second enum j prev
    let point : Iic j × Iic j := (⟨i,hij.le⟩, ⟨a,ha.trans hij.le⟩)
    have hne := pick_ne hX j obs point
    have hobs : obs point = second (play (picked play first second fixed enum hX i).1 (enum a)) := by
      simp [obs, point, earlierPositive, prev, hij]
    intro he
    apply hne
    rw [hobs, he]
    exact (second_fixed _ _).symm
  · have hji : j ≤ i := le_of_not_gt hij
    conv_lhs => rw [picked_equation play first second fixed enum hX i]
    let prev (k : Stage) (_ : k < i) : S × S := picked play first second fixed enum hX k
    let t := chooseSecond play second fixed enum hX i prev
    let obs := negativeTo play first enum i prev t
    let point : Iic i × Iic i := (⟨j,hji⟩, ⟨b,hb.trans hji⟩)
    have hne := pick_ne hX i obs point
    have hobs : obs point = first (play (enum b) (picked play first second fixed enum hX j).2) := by
      rcases lt_or_eq_of_le hji with hj | hj
      · simp [obs, point, negativeTo, prev, hj]
      · subst j
        simp only [obs, point, negativeTo, lt_irrefl, dite_false]
        rw [picked_equation play first second fixed enum hX i]
        rfl
    intro he
    apply hne
    rw [hobs, ← he]
    exact (first_fixed _ _).symm

include first_fixed second_fixed enum hX in
theorem payoff_below_cofinality [Inhabited S] (κ : Cardinal.{0})
    (hκ : κ < (𝔠 : Cardinal.{0}).ord.cof) :
    ∃ A : Set V,
      (∀ U : Set S, #U ≤ κ → ∃ t : S, ∀ s ∈ U, play s t ∉ A) ∧
      (∀ U : Set S, #U ≤ κ → ∃ s : S, ∀ t ∈ U, play s t ∈ A) := by
  let moves := picked play first second fixed enum hX
  let A : Set V := {v | ∃ i j : Stage, j ≤ i ∧ play (moves i).1 (enum j) = v}
  refine ⟨A, ?_, ?_⟩
  · intro U hU
    obtain ⟨i,hi⟩ := bounded_indices enum U (hU.trans_lt hκ)
    refine ⟨(moves i).2, fun s hs hmem => ?_⟩
    obtain ⟨j,k,hk,h⟩ := hmem
    have hn := separation play first second fixed first_fixed second_fixed enum hX j i k (enum.symm s) hk (hi s hs)
    apply hn
    simpa [moves] using h
  · intro U hU
    obtain ⟨i,hi⟩ := bounded_indices enum U (hU.trans_lt hκ)
    refine ⟨(moves i).1, fun t ht => ⟨i, enum.symm t, hi t ht, ?_⟩⟩
    rw [Equiv.apply_symm_apply]

end

end OMA.MO431054

namespace OMA.MO431054

open Cardinal OMA.S_mo_431054

private noncomputable def strategies : (𝔠 : Cardinal.{0}).ord.ToType ≃ Strategy :=
  Classical.choice (Cardinal.eq.mp (by rw [Cardinal.mk_ord_toType, mk_strategy]))

theorem hard_payoff : OMA.R_mo_431054_R1.H1 := by
  intro κ hκ
  apply payoff_below_cofinality play (fun g k => g (2*k)) (fun g k => g (2*k+1)) fixed
    (fun x t => funext (play_fixed_left x t)) (fun s x => funext (play_fixed_right s x))
    strategies mk_baire κ hκ

end OMA.MO431054

theorem OMA.solution : OMA.R_mo_431054_R1.H1 := OMA.MO431054.hard_payoff
