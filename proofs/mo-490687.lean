import OMAStatements.S_mo_490687
import Mathlib

namespace OMA_Helpers
open ZFSet Ordinal Cardinal OMA.S_mo_490687

theorem mem_L {l : Ordinal.{0}} {x : ZFSet.{0}} : x ∈ Level l ↔ rank x < l := mem_vonNeumann

theorem tr {l : Ordinal.{0}} {x y : ZFSet.{0}} (hx : x ∈ Level l) (h : y ∈ x) : y ∈ Level l :=
  mem_L.2 ((rank_lt_of_mem h).trans (mem_L.1 hx))

theorem sub {l : Ordinal.{0}} {x y : ZFSet.{0}} (hx : x ∈ Level l) (h : y ⊆ x) : y ∈ Level l :=
  mem_L.2 ((rank_mono h).trans_lt (mem_L.1 hx))

theorem ins {l : Ordinal.{0}} (hl : Order.IsSuccLimit l) {x y : ZFSet.{0}} (hx : x ∈ Level l)
    (hy : y ∈ Level l) : insert x y ∈ Level l := by
  rw [mem_L] at *
  rw [rank_insert]
  exact max_lt (hl.succ_lt hx) hy

theorem emp {l : Ordinal.{0}} (hl : Order.IsSuccLimit l) : (∅ : ZFSet.{0}) ∈ Level l := by
  rw [mem_L, rank_empty]
  exact hl.bot_lt

theorem sing {l : Ordinal.{0}} (hl : Order.IsSuccLimit l) {x : ZFSet.{0}} (hx : x ∈ Level l) :
    ({x} : ZFSet.{0}) ∈ Level l := by
  rw [mem_L] at *
  rw [rank_singleton]
  exact hl.succ_lt hx

noncomputable def N : ℕ → ZFSet.{0}
  | 0 => ∅
  | n + 1 => insert (N n) (N n)

noncomputable def W : ZFSet.{0} := ZFSet.range N

theorem mem_W {x : ZFSet.{0}} : x ∈ W ↔ ∃ n, N n = x := by simp [W]

theorem rank_N (n : ℕ) : rank (N n) = n := by
  induction n with
  | zero => simp [N]
  | succ n ih => simp [N, ih]

theorem rank_W : rank W ≤ ω := by
  rw [rank_le_iff]
  intro y hy
  obtain ⟨n, rfl⟩ := mem_W.1 hy
  rw [rank_N]
  exact Ordinal.natCast_lt_omega0 n

theorem zermelo (l : Ordinal.{0}) (hl : Order.IsSuccLimit l) (hw : ω < l) :
    IsZermeloModel (Level l) where
  transitive x hx y hy := tr hx hy
  extensionality x hx y hy h := by
    ext z
    exact ⟨fun hz => (h z (tr hx hz)).1 hz, fun hz => (h z (tr hy hz)).2 hz⟩
  foundation x hx := by
    rintro ⟨y, -, hy⟩
    obtain ⟨z, hz, h⟩ := ZFSet.regularity x (by rintro rfl; exact ZFSet.notMem_empty _ hy)
    refine ⟨z, tr hx hz, hz, fun w _ hw hwx => ?_⟩
    have : w ∈ x ∩ z := by simp [hw, hwx]
    rw [h] at this
    exact ZFSet.notMem_empty _ this
  pairing x hx y hy := ⟨{x, y}, ins hl hx (sing hl hy), by simp⟩
  union x hx := by
    refine ⟨⋃₀ x, mem_L.2 ((rank_sUnion_le x).trans_lt (mem_L.1 hx)), fun z _ => ?_⟩
    rw [mem_sUnion]
    exact ⟨fun ⟨y, h, h'⟩ => ⟨y, tr hx h, h, h'⟩, fun ⟨y, _, h, h'⟩ => ⟨y, h, h'⟩⟩
  powerset x hx := by
    refine ⟨powerset x, mem_L.2 ?_, fun z hz => ?_⟩
    · rw [rank_powerset]
      exact hl.succ_lt (mem_L.1 hx)
    · rw [mem_powerset]
      exact ⟨fun h w _ hw => h hw, fun h w hw => h w (tr hz hw) hw⟩
  infinity := by
    refine ⟨W, mem_L.2 (rank_W.trans_lt hw), ⟨∅, emp hl, mem_W.2 ⟨0, rfl⟩, by simp⟩, ?_⟩
    intro x hx hxW
    obtain ⟨n, rfl⟩ := mem_W.1 hxW
    refine ⟨N (n + 1), ins hl hx hx, mem_W.2 ⟨_, rfl⟩, fun z _ => ?_⟩
    simp [N, or_comm]
  separation φ v hv a ha := by
    classical
    refine ⟨ZFSet.sep (fun x => Sat (Level l) φ (Function.update v 0 x)) a,
      sub ha (fun x hx => (ZFSet.mem_sep.1 hx).1), fun x _ => ZFSet.mem_sep⟩
  choice a ha hne hdis := by
    classical
    have hne' : ∀ x : ZFSet.{0}, ∃ y, x ∈ a → y ∈ x := by
      intro x
      by_cases h : x ∈ a
      · obtain ⟨y, _, hy⟩ := hne x (tr ha h) h
        exact ⟨y, fun _ => hy⟩
      · exact ⟨∅, fun h' => absurd h' h⟩
    choose g hg using hne'
    refine ⟨ZFSet.sep (fun z => ∃ x ∈ a, z = g x) (⋃₀ a),
      sub (mem_L.2 ((rank_sUnion_le a).trans_lt (mem_L.1 ha)))
        (fun x hx => (ZFSet.mem_sep.1 hx).1), fun x hx hxa => ?_⟩
    refine ⟨g x, ⟨tr hx (hg x hxa), hg x hxa,
      ZFSet.mem_sep.2 ⟨mem_sUnion.2 ⟨x, hxa, hg x hxa⟩, x, hxa, rfl⟩⟩, ?_⟩
    rintro z ⟨hz, hzx, hzc⟩
    obtain ⟨_, y, hya, rfl⟩ := ZFSet.mem_sep.1 hzc
    rw [hdis x hx y (tr ha hya) hxa hya ⟨_, hz, hzx, hg y hya⟩]

def por (a b : Formula) : Formula := .neg (.conj (.neg a) (.neg b))
def pimp (a b : Formula) : Formula := .neg (.conj a (.neg b))
def piff (a b : Formula) : Formula := .conj (pimp a b) (pimp b a)
def ex (i : ℕ) (a : Formula) : Formula := .neg (.all i (.neg a))

theorem sat_por (M a b v) : Sat M (por a b) v ↔ Sat M a v ∨ Sat M b v := by
  simp only [por, Sat]; tauto
theorem sat_pimp (M a b v) : Sat M (pimp a b) v ↔ (Sat M a v → Sat M b v) := by
  simp only [pimp, Sat]; tauto
theorem sat_piff (M a b v) : Sat M (piff a b) v ↔ (Sat M a v ↔ Sat M b v) := by
  simp only [piff, Sat, sat_pimp]; tauto
theorem sat_ex (M i a v) : Sat M (ex i a) v ↔ ∃ m ∈ M, Sat M a (Function.update v i m) := by
  simp only [ex, Sat]; push Not; rfl

def F : Formula :=
  ex 4 (.conj (.mem 1 4) (.conj (.mem 0 1) (.all 5 (pimp (.mem 5 4) (por (.eq 5 3)
    (ex 6 (ex 7 (.conj (.mem 7 4) (.conj (.mem 6 7) (.conj (.mem 6 2)
      (.all 8 (piff (.mem 8 5) (por (.eq 8 7)
        (.all 9 (piff (.mem 9 8) (por (.mem 9 6) (.eq 9 6)))))))))))))))))

def Nice (M : Set ZFSet.{0}) (Y0 f : ZFSet.{0}) : Prop :=
  ∀ p ∈ M, p ∈ f → p = Y0 ∨ ∃ i ∈ M, ∃ q ∈ M, q ∈ f ∧ i ∈ q ∧ i ∈ W ∧
    ∀ w ∈ M, w ∈ p ↔ (w = q ∨ ∀ u ∈ M, u ∈ w ↔ (u ∈ i ∨ u = i))

theorem sat_F (M : Set ZFSet.{0}) (Y0 x y : ZFSet.{0}) :
    Sat M F (Function.update (Function.update
      (fun i => if i = 2 then W else if i = 3 then Y0 else ∅) 0 x) 1 y) ↔
    ∃ f ∈ M, y ∈ f ∧ x ∈ y ∧ Nice M Y0 f := by
  simp [F, Nice, Sat, sat_por, sat_pimp, sat_piff, sat_ex, Function.update_apply]

noncomputable def Y (β : Ordinal.{0}) : ℕ → ZFSet.{0}
  | 0 => {∅, vonNeumann β}
  | n + 1 => {N (n + 1), Y β n}

theorem rank_Y {β : Ordinal.{0}} (hβ : ω ≤ β) (n : ℕ) : rank (Y β n) = β + n + 1 := by
  induction n with
  | zero => simp [Y]
  | succ n ih =>
    rw [Y, rank_pair, rank_N, ih]
    have : ((n + 1 : ℕ) : Ordinal.{0}) ≤ β + n + 1 :=
      ((Ordinal.natCast_lt_omega0 _).le.trans hβ).trans (by rw [add_assoc]; exact le_self_add)
    rw [max_eq_right (Order.succ_le_succ this)]
    simp [add_assoc]

theorem N_mem_Y (β : Ordinal.{0}) (n : ℕ) : N n ∈ Y β n := by
  cases n <;> simp [Y, N]

theorem N_inj {n m : ℕ} (h : N n = N m) : n = m := by
  have := congrArg rank h
  simpa [rank_N] using this

theorem mem_Y {β : Ordinal.{0}} (hβ : ω ≤ β) {n m : ℕ} (h : N m ∈ Y β n) : m = n := by
  have hm : rank (N m) < ω := by rw [rank_N]; exact Ordinal.natCast_lt_omega0 m
  cases n with
  | zero =>
    simp only [Y, ZFSet.mem_pair] at h
    rcases h with h | h
    · exact N_inj h
    · rw [h, rank_vonNeumann] at hm
      exact absurd hm hβ.not_gt
  | succ n =>
    simp only [Y, ZFSet.mem_pair] at h
    rcases h with h | h
    · exact N_inj h
    · rw [h, rank_Y hβ, add_assoc] at hm
      exact absurd hm (hβ.trans le_self_add).not_gt

theorem succ_char {l : Ordinal.{0}} (hl : Order.IsSuccLimit l) {w i : ZFSet.{0}}
    (hw : w ∈ Level l) (hi : i ∈ Level l) :
    (∀ u ∈ Level l, u ∈ w ↔ (u ∈ i ∨ u = i)) ↔ w = insert i i := by
  constructor
  · intro h
    ext u
    rw [ZFSet.mem_insert_iff, or_comm]
    refine ⟨fun hu => (h u (tr hw hu)).1 hu, fun hu => (h u ?_).2 hu⟩
    rcases hu with hu | rfl
    · exact tr hi hu
    · exact hi
  · rintro rfl u _
    rw [ZFSet.mem_insert_iff, or_comm]

theorem nice_mem {l β : Ordinal.{0}} (hl : Order.IsSuccLimit l) (hβ : ω ≤ β) {f : ZFSet.{0}}
    (hf : Nice (Level l) (Y β 0) f) (p : ZFSet.{0}) : p ∈ Level l → p ∈ f → ∃ n, p = Y β n := by
  induction p using ZFSet.inductionOn with
  | _ p ih =>
    intro hp hpf
    rcases hf p hp hpf with h | ⟨i, hi, q, hq, hqf, hiq, hiW, h⟩
    · exact ⟨0, h⟩
    · obtain ⟨n, rfl⟩ := ih q ((h q hq).2 (Or.inl rfl)) hq hqf
      obtain ⟨m, rfl⟩ := mem_W.1 hiW
      obtain rfl := mem_Y hβ hiq
      refine ⟨m + 1, ?_⟩
      ext w
      rw [Y, ZFSet.mem_pair, or_comm]
      constructor
      · intro hw
        have hwl := tr hp hw
        rw [← succ_char hl hwl hi |>.trans (by rfl : _ ↔ w = N (m + 1))]
        exact (h w hwl).1 hw
      · intro hw
        have hwl : w ∈ Level l := by
          rcases hw with rfl | rfl
          · exact hq
          · exact ins hl hi hi
        refine (h w hwl).2 (hw.imp_right fun hw => (succ_char hl hwl hi).2 hw)

theorem norepl (β : Ordinal.{0}) (hβ : ω ≤ β) : ¬ Replacement (Level (β + ω)) := by
  intro H
  have hl : Order.IsSuccLimit (β + ω) := Ordinal.isSuccLimit_add β Ordinal.isSuccLimit_omega0
  have hlt : ∀ n : ℕ, β + n < β + ω := fun n =>
    (add_lt_add_iff_left β).2 (Ordinal.natCast_lt_omega0 n)
  have hYl : ∀ n, Y β n ∈ Level (β + ω) := fun n => by
    rw [mem_L, rank_Y hβ]
    exact_mod_cast hl.succ_lt (hlt n)
  have hWl : W ∈ Level (β + ω) :=
    mem_L.2 (rank_W.trans_lt (hβ.trans_lt (by simpa using hlt 0 |>.trans_le le_rfl)))
  have key : ∀ (n : ℕ) (y : ZFSet.{0}), y ∈ Level (β + ω) →
      ((∃ f ∈ Level (β + ω), y ∈ f ∧ N n ∈ y ∧ Nice (Level (β + ω)) (Y β 0) f) ↔ y = Y β n) := by
    intro n y hy
    constructor
    · rintro ⟨f, hf, hyf, hny, hnice⟩
      obtain ⟨m, rfl⟩ := nice_mem hl hβ hnice y hy hyf
      rw [mem_Y hβ hny]
    · rintro rfl
      classical
      refine ⟨ZFSet.sep (fun p => ∃ k, p = Y β k) (vonNeumann (β + (n + 2 : ℕ))),
        sub (x := vonNeumann (β + (n + 2 : ℕ))) ?_ (fun x hx => (ZFSet.mem_sep.1 hx).1),
        ?_, N_mem_Y β n, ?_⟩
      · rw [mem_L, rank_vonNeumann]
        exact hlt _
      · refine ZFSet.mem_sep.2 ⟨?_, n, rfl⟩
        rw [mem_vonNeumann, rank_Y hβ, add_assoc]
        refine (add_lt_add_iff_left β).2 ?_
        exact_mod_cast Nat.lt_succ_self (n + 1)
      · intro p hp hpf
        obtain ⟨hpv, k, rfl⟩ := ZFSet.mem_sep.1 hpf
        cases k with
        | zero => exact Or.inl rfl
        | succ k =>
          right
          have hN : N k ∈ Level (β + ω) := tr (hYl k) (N_mem_Y β k)
          refine ⟨N k, hN, Y β k, hYl k, ZFSet.mem_sep.2 ⟨?_, k, rfl⟩,
            N_mem_Y β k, mem_W.2 ⟨k, rfl⟩, ?_⟩
          · refine (isTransitive_vonNeumann _).mem_trans ?_ hpv
            simp [Y]
          · intro w hw
            rw [succ_char hl hw hN, Y, ZFSet.mem_pair, or_comm]
            rfl
  obtain ⟨b, hb, h⟩ := H F (fun i => if i = 2 then W else if i = 3 then Y β 0 else ∅)
    (by
      intro i
      split_ifs
      · exact hWl
      · exact hYl 0
      · exact emp hl) W hWl (by
      intro x hx
      obtain ⟨n, rfl⟩ := mem_W.1 hx
      refine ⟨Y β n, ⟨hYl n, (sat_F _ _ _ _).2 ((key n _ (hYl n)).2 rfl)⟩, ?_⟩
      rintro y ⟨hy, hs⟩
      exact (key n y hy).1 ((sat_F _ _ _ _).1 hs))
  have hb' : ∀ n, Y β n ∈ b := fun n =>
    h (N n) (mem_W.2 ⟨n, rfl⟩) _ (hYl n) ((sat_F _ _ _ _).2 ((key n _ (hYl n)).2 rfl))
  have hr := mem_L.1 hb
  obtain ⟨c, hc, hc'⟩ := (Ordinal.lt_add_iff (by simp)).1 hr
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hc
  have h1 := rank_lt_of_mem (hb' n)
  rw [rank_Y hβ] at h1
  exact absurd (h1.trans_le hc') (not_lt.2 le_self_add)

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_490687.main := by
  refine ⟨fun α => (ZFSet.card_vonNeumann _).trans (Cardinal.beth_eq_preBeth α).symm,
    zermelo, norepl, fun l m hl _ hw hlm => ⟨ZFSet.vonNeumann l, ?_, zermelo l hl hw⟩⟩
  exact ZFSet.vonNeumann_mem_of_lt hlm
