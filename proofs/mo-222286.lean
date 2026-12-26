import OMAStatements.S_mo_222286
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_222286 Cardinal

theorem sigma_mono {k n : ℕ} {φ : Fm n} (h : Sigma k φ) : ∀ l, k ≤ l → Sigma l φ := by
  induction h with
  | delta0 h => exact fun l _ => .delta0 h
  | neg _ ih =>
    intro l hl
    obtain ⟨l, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    exact .neg (ih l (by omega))
  | ex _ ih =>
    intro l hl
    obtain ⟨l, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    exact .ex (ih _ hl)

theorem adm_mono {m n : ℕ} (h : m ≤ n) {A : ZFSet.{0}} (hA : Admissible n A) : Admissible m A :=
  ⟨hA.nonempty, hA.trans, hA.pair, hA.union, hA.sep,
    fun k φ hφ => hA.coll k φ (sigma_mono hφ n h)⟩

theorem her_iff {κ : Cardinal.{0}} {x : ZFSet.{0}} :
    HerCard κ x ↔ x.card ≤ κ ∧ ∀ y ∈ x, HerCard κ y := by
  unfold HerCard
  rw [ZFSet.hereditarily_iff]

theorem her_rank {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (x : ZFSet.{0}) :
    HerCard κ x → x.rank < (Order.succ κ).ord := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    intro hx
    obtain ⟨hc, hy⟩ := her_iff.1 hx
    let g : Shrink.{0} x → Ordinal.{0} := fun i => ((equivShrink x).symm i).1.rank
    have h1 : ⨆ i, g i + 1 < (Order.succ κ).ord := by
      apply Ordinal.iSup_add_one_lt_of_lt_cof
      · rw [(isRegular_succ hκ).cof_ord]
        exact Order.lt_succ_of_le hc
      · intro i
        exact ih _ ((equivShrink x).symm i).2 (hy _ ((equivShrink x).symm i).2)
    refine lt_of_le_of_lt (ZFSet.rank_le_iff.2 fun y hyx => ?_) h1
    have h2 := Ordinal.lt_iSup_add_one g (equivShrink x ⟨y, hyx⟩)
    simpa [g] using h2

theorem exists_adm {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (n : ℕ) :
    ∃ A, Admissible n A ∧ ∀ x, x ∈ A ↔ HerCard κ x := by
  have key : ∀ x, x ∈ ZFSet.sep (HerCard κ) (ZFSet.vonNeumann (Order.succ κ).ord) ↔
      HerCard κ x := by
    intro x
    rw [ZFSet.mem_sep, ZFSet.mem_vonNeumann]
    exact ⟨fun h => h.2, fun h => ⟨her_rank hκ x h, h⟩⟩
  generalize ZFSet.sep (HerCard κ) (ZFSet.vonNeumann (Order.succ κ).ord) = A at key
  refine ⟨A, ⟨⟨∅, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, key⟩
  · rw [key, her_iff]
    simp
  · intro x hx y hy
    rw [key] at hx ⊢
    exact (her_iff.1 hx).2 y hy
  · intro x hx y hy
    rw [key] at hx hy ⊢
    rw [her_iff]
    constructor
    · refine ZFSet.card_insert_le.trans ?_
      rw [ZFSet.card_singleton]
      exact (add_lt_aleph0 one_lt_aleph0 one_lt_aleph0).le.trans hκ
    · intro z hz
      rcases ZFSet.mem_pair.1 hz with rfl | rfl <;> assumption
  · intro x hx
    rw [key] at hx ⊢
    obtain ⟨hc, hy⟩ := her_iff.1 hx
    rw [her_iff]
    constructor
    · let g : Shrink.{0} x → ZFSet.{0} := fun i => ((equivShrink x).symm i).1
      have h1 : ZFSet.sUnion x ⊆ ZFSet.iUnion g := by
        intro z hz
        obtain ⟨w, hw, hzw⟩ := ZFSet.mem_sUnion.1 hz
        rw [ZFSet.mem_iUnion]
        exact ⟨equivShrink x ⟨w, hw⟩, by simpa [g] using hzw⟩
      refine (ZFSet.card_mono h1).trans ?_
      have h2 := ZFSet.lift_card_iUnion_le_sum_card (f := g)
      rw [Cardinal.lift_id] at h2
      refine h2.trans ((Cardinal.sum_le_sum _ (fun _ => κ) fun i =>
        (her_iff.1 (hy _ ((equivShrink x).symm i).2)).1).trans ?_)
      rw [Cardinal.sum_const']
      exact (mul_le_mul_left hc κ).trans (mul_eq_self hκ).le
    · intro z hz
      obtain ⟨w, hw, hzw⟩ := ZFSet.mem_sUnion.1 hz
      exact (her_iff.1 (hy w hw)).2 z hzw
  · intro m φ _ v _ a ha
    refine ⟨ZFSet.sep (fun x => Sat A φ (Fin.cons x v)) a, ?_, fun x => ZFSet.mem_sep⟩
    rw [key] at ha ⊢
    rw [her_iff] at ha ⊢
    exact ⟨(ZFSet.card_mono (ZFSet.sep_subset)).trans ha.1,
      fun y hy => ha.2 y (ZFSet.mem_sep.1 hy).1⟩
  · intro m φ _ v _ a ha h
    choose! F hF hS using h
    let g : Shrink.{0} a → ZFSet.{0} := fun i => F ((equivShrink a).symm i).1
    refine ⟨ZFSet.range g, ?_, fun x hx => ⟨F x, ?_, hS x hx⟩⟩
    · rw [key] at ha ⊢
      rw [her_iff] at ha ⊢
      constructor
      · have h2 := ZFSet.lift_card_range_le (f := g)
        rw [Cardinal.lift_id, Cardinal.lift_id] at h2
        exact h2.trans ha.1
      · intro y hy
        obtain ⟨i, rfl⟩ := ZFSet.mem_range.1 hy
        exact (key _).1 (hF _ ((equivShrink a).symm i).2)
    · rw [ZFSet.mem_range]
      exact ⟨equivShrink a ⟨x, hx⟩, by simp [g]⟩

theorem bound {n : ℕ} {f : ZFSet.{0} → ZFSet.{0}} (hf : ERec n f) {κ : Cardinal.{0}}
    (hκ : ℵ₀ ≤ κ) (x : ZFSet.{0}) (hx : HerCard κ x) : HerCard κ (f x) := by
  obtain ⟨φ, _, h⟩ := hf
  obtain ⟨A, hA, key⟩ := exists_adm hκ n
  exact (key _).1 (h A hA x ((key _).2 hx)).1

theorem her_ord (o : Ordinal.{0}) (ho : o ≤ Ordinal.omega0) : HerCard ℵ₀ o.toZFSet := by
  induction o using Ordinal.induction with
  | _ o ih =>
    rw [her_iff]
    constructor
    · rw [Ordinal.card_toZFSet]
      simpa using Ordinal.card_le_card ho
    · intro y hy
      obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hy
      exact ih a ha (ha.le.trans ho)

theorem union_rec (n : ℕ) : ERec n ZFSet.sUnion := by
  refine ⟨.and (.neg (.bex 1 (.neg (.bex 1 (.mem 1 0)))))
    (.neg (.bex 0 (.bex 0 (.neg (.mem 0 3))))), .delta0 (by simp [Delta0]), ?_⟩
  intro A hA x hx
  refine ⟨hA.union x hx, fun y hy => ?_⟩
  have t : ∀ {a b}, a ∈ A → b ∈ a → b ∈ A := fun ha hb => hA.trans _ ha hb
  have e : Sat A (.and (.neg (.bex 1 (.neg (.bex 1 (.mem 1 0)))))
    (.neg (.bex 0 (.bex 0 (.neg (.mem 0 3)))))) ![x, y] ↔
    (¬ ∃ z ∈ A, z ∈ y ∧ ¬ ∃ w ∈ A, w ∈ x ∧ z ∈ w) ∧
      ¬ ∃ w ∈ A, w ∈ x ∧ ∃ z ∈ A, z ∈ w ∧ ¬ z ∈ y := Iff.rfl
  rw [e]
  constructor
  · rintro ⟨h1, h2⟩
    push Not at h1 h2
    ext z
    rw [ZFSet.mem_sUnion]
    constructor
    · intro hz
      obtain ⟨w, _, hw⟩ := h1 z (t hy hz) hz
      exact ⟨w, hw⟩
    · rintro ⟨w, hw, hz⟩
      exact h2 w (t hx hw) hw z (t (t hx hw) hz) hz
  · rintro rfl
    push Not
    constructor
    · intro z _ hz
      obtain ⟨w, hw, hzw⟩ := ZFSet.mem_sUnion.1 hz
      exact ⟨w, t hx hw, hw, hzw⟩
    · intro w _ hw z _ hz
      exact ZFSet.mem_sUnion.2 ⟨w, hw, hz⟩

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_222286.main := by
  refine ⟨?_, fun n f hf κ hκ x hx => bound hf hκ x hx, ?_, ?_, union_rec⟩
  · rintro m n f hmn ⟨φ, hφ, h⟩
    exact ⟨φ, hφ, fun A hA => h A (adm_mono hmn hA)⟩
  · intro n hn
    have h := (her_iff.1 (bound hn le_rfl _ (her_ord Ordinal.omega0 le_rfl))).1
    rw [ZFSet.card_powerset, Ordinal.card_toZFSet, Ordinal.card_omega0] at h
    exact (Cardinal.cantor _).not_ge h
  · intro n f hf x hx
    exact (her_iff.1 (bound hf le_rfl x hx)).1
