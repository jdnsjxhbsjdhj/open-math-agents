import OMAStatements.S_mo_322920
import Mathlib

namespace OMA_Helpers
open ZFSet Ordinal OMA.S_mo_322920
universe u

def ex (i : ℕ) (p : Fm) : Fm := .neg (.all i (.neg p))

def limF (x : ℕ) : Fm :=
  .and (ex 3 (.mem 3 x)) (.all 3 (.neg (.and (.mem 3 x) (.neg (ex 4 (.and (.mem 4 x) (.mem 3 4)))))))

def cF : Fm := ex 1 (.and (limF 1) (.all 2 (.and
  (.all 3 (.neg (.and (.mem 3 2) (.neg (.mem 3 1)))))
  (.neg (.and (.mem 2 1) (limF 2))))))

def Lim (A : Set ZFSet.{u}) (x : ZFSet.{u}) : Prop :=
  (∃ z ∈ A, z ∈ x) ∧ ∀ z ∈ A, z ∈ x → ∃ t ∈ A, t ∈ x ∧ z ∈ t

theorem sat_cF (A : Set ZFSet.{u}) (v : ℕ → ZFSet.{u}) : Sat A cF v ↔
    ∃ w ∈ A, Lim A w ∧ ∀ x ∈ A, (∀ z ∈ A, z ∈ x → z ∈ w) ∧ (x ∈ w → ¬ Lim A x) := by
  simp [cF, limF, ex, Sat, Lim, Function.update]
  constructor
  · rintro ⟨w, hw, z, hz, hzw, h1, h2⟩
    exact ⟨w, hw, ⟨⟨z, hz, hzw⟩, h1⟩, h2⟩
  · rintro ⟨w, hw, ⟨⟨z, hz, hzw⟩, h1⟩, h2⟩
    exact ⟨w, hw, z, hz, hzw, h1, h2⟩

theorem lim_rank {A : Set ZFSet.{u}} {x : ZFSet.{u}} (h : Lim A x) : ω ≤ rank x := by
  obtain ⟨⟨z, hzA, hz⟩, h⟩ := h
  have key : ∀ n : ℕ, ∃ z ∈ A, z ∈ x ∧ (n : Ordinal.{u}) ≤ rank z := by
    intro n
    induction n with
    | zero => exact ⟨z, hzA, hz, by simp⟩
    | succ n ih =>
      obtain ⟨a, haA, ha, hn⟩ := ih
      obtain ⟨t, htA, ht, hat⟩ := h a haA ha
      refine ⟨t, htA, ht, ?_⟩
      have := hn.trans_lt (rank_lt_of_mem hat)
      have h2 := Order.succ_le_of_lt this
      simpa using h2
  rw [Ordinal.omega0_le]
  intro n
  obtain ⟨a, _, ha, hn⟩ := key n
  exact hn.trans (rank_lt_of_mem ha).le

theorem od_ord (b : Ordinal.{u}) : OD b.toZFSet := by
  refine ⟨Order.succ b, .eq 0 1, fun _ => b, fun _ => Order.lt_succ b, ?_, ?_⟩
  · exact mem_vonNeumann.2 (by rw [rank_toZFSet]; exact Order.lt_succ b)
  · intro z _
    simp [Sat]

theorem hod_ord (b : Ordinal.{u}) : b.toZFSet.Hereditarily OD := by
  induction b using WellFoundedLT.induction with
  | _ b ih =>
    rw [ZFSet.Hereditarily]
    refine ⟨od_ord b, fun y hy => ?_⟩
    obtain ⟨a, ha, rfl⟩ := mem_toZFSet_iff.1 hy
    exact ih a ha

theorem ord_mem {a k : Ordinal.{u}} (h : a < k) : a.toZFSet ∈ HH k :=
  ⟨by rw [mem_vonNeumann, rank_toZFSet]; exact h, hod_ord a⟩

theorem c_VV (v : ℕ → ZFSet.{u}) : Sat (VV (ω + 1)) cF v := by
  rw [sat_cF]
  have hlt : (ω : Ordinal.{u}) < ω + 1 := by simp
  have up : ∀ z : ZFSet.{u}, z ∈ vonNeumann ω → z ∈ VV (ω + 1) := by
    intro z hz
    rw [mem_vonNeumann] at hz
    exact mem_vonNeumann.2 (hz.trans hlt)
  refine ⟨vonNeumann ω, mem_vonNeumann.2 (by rw [rank_vonNeumann]; exact hlt), ⟨?_, ?_⟩, ?_⟩
  · have : (∅ : ZFSet.{u}) ∈ vonNeumann ω := mem_vonNeumann.2 (by simp [Ordinal.omega0_pos])
    exact ⟨∅, up _ this, this⟩
  · intro z _ hz
    have : ({z} : ZFSet.{u}) ∈ vonNeumann ω := by
      rw [mem_vonNeumann] at hz ⊢
      rw [rank_singleton]
      exact Ordinal.isSuccLimit_omega0.succ_lt hz
    exact ⟨{z}, up _ this, this, by simp⟩
  · intro x hx
    refine ⟨fun z _ hz => ?_, fun hx h => ?_⟩
    · have h1 : rank x < ω + 1 := mem_vonNeumann.1 hx
      exact mem_vonNeumann.2 ((rank_lt_of_mem hz).trans_le (Order.lt_add_one_iff.1 h1))
    · exact absurd (mem_vonNeumann.1 hx) (not_lt.2 (lim_rank h))

theorem c_HH (v : ℕ → ZFSet.{u}) (k : Ordinal.{u}) (h : Sat (HH k) cF v) : k = ω + 1 := by
  rw [sat_cF] at h
  obtain ⟨w, hw, hl, h⟩ := h
  have h1 : ω < k := (lim_rank hl).trans_lt (mem_vonNeumann.1 hw.1)
  refine le_antisymm (not_lt.1 fun h2 => ?_) (Order.add_one_le_of_lt h1)
  have h3 := (h _ (ord_mem h2)).1 _ (ord_mem h1)
    (mem_toZFSet_iff.2 ⟨ω, by simp, rfl⟩)
  refine (h _ (ord_mem h1)).2 h3 ⟨⟨(0 : Ordinal).toZFSet, ord_mem (Ordinal.omega0_pos.trans h1),
    mem_toZFSet_iff.2 ⟨0, Ordinal.omega0_pos, rfl⟩⟩, ?_⟩
  intro z _ hz
  obtain ⟨a, ha, rfl⟩ := mem_toZFSet_iff.1 hz
  have hs : Order.succ a < ω := Ordinal.isSuccLimit_omega0.succ_lt ha
  exact ⟨(Order.succ a).toZFSet, ord_mem (hs.trans h1), mem_toZFSet_iff.2 ⟨_, hs, rfl⟩,
    mem_toZFSet_iff.2 ⟨a, Order.lt_succ a, rfl⟩⟩

theorem reals_unc (h : ({y | y ⊆ vonNeumann ω} : Set ZFSet.{u}).Countable) : False := by
  let f : Set ℕ → {y : ZFSet.{u} | y ⊆ vonNeumann ω} := fun s =>
    ⟨ZFSet.sep (fun z => ∃ n ∈ s, z = ((n : ℕ) : Ordinal.{u}).toZFSet) (vonNeumann ω),
      fun z hz => (ZFSet.mem_sep.1 hz).1⟩
  have hf : ∀ s (n : ℕ), (n : Ordinal.{u}).toZFSet ∈ (f s).1 ↔ n ∈ s := by
    intro s n
    simp only [f, ZFSet.mem_sep, mem_vonNeumann, rank_toZFSet]
    constructor
    · rintro ⟨_, m, hm, e⟩
      have := congrArg rank e
      rw [rank_toZFSet, rank_toZFSet] at this
      have : n = m := by exact_mod_cast this
      exact this ▸ hm
    · exact fun hn => ⟨Ordinal.natCast_lt_omega0 n, n, hn, rfl⟩
  have hi : Function.Injective f := by
    intro s t e
    ext n
    rw [← hf s, ← hf t, e]
  haveI := h.to_subtype
  obtain ⟨g, hg⟩ := exists_injective_nat {y : ZFSet.{u} | y ⊆ vonNeumann ω}
  exact Function.cantor_injective _ (hg.comp hi)

theorem part1 (H : Correct.{u}) : ∀ y ∈ ODReal.{u}, ∀ (l : Ordinal.{u}) (c : Fm), y ∈ VV l →
    Sat (VV l) c (fun _ => y) → (∀ k, Sat (HH k) c (fun _ => y) → k = l) →
      ∀ p : Fm, Sat (VV l) p (fun _ => y) ↔ Sat (HH l) p fun _ => y := by
  intro y hy l c hl hc hu
  have key : ∀ p : Fm, Sat (VV l) p (fun _ => y) → Sat (HH l) p fun _ => y := by
    intro p hp
    obtain ⟨k, _, h1, h2⟩ := H y hy (.and c p) ⟨l, hl, hc, hp⟩
    obtain rfl := hu k h1
    exact h2
  exact fun p => ⟨key p, fun h => by_contra fun hn => key (.neg p) hn h⟩

theorem real_mem {y : ZFSet.{u}} (h : y ⊆ vonNeumann ω) : y ∈ VV (ω + 1) :=
  mem_vonNeumann.2 (Order.lt_add_one_iff.2 (subset_vonNeumann.1 h))

end OMA_Helpers

open OMA_Helpers OMA.S_mo_322920 in
theorem OMA.solution : type_of% @OMA.S_mo_322920.main := by
  intro H
  have h2 := fun y hy => part1 H y hy _ cF (real_mem hy.1) (c_VV _) (c_HH _)
  refine ⟨part1 H, h2, ?_⟩
  intro hc y hy q hq
  by_contra hn
  push Not at hn
  have h3 := (h2 y hy (.all 1 q)).2 hn
  refine reals_unc (hc.mono ?_)
  intro u hu
  exact ⟨hu, hq u (real_mem hu) (h3 u (real_mem hu))⟩
