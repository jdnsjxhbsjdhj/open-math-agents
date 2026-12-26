import OMAStatements.S_mo_393967
import Mathlib

namespace OMA_Helpers
open ZFSet Ordinal OMA.S_mo_393967
universe u

def ex (i : ℕ) (a : Fml) : Fml := .neg (.all i (.neg a))
def imp (a b : Fml) : Fml := .neg (.and a (.neg b))
def bi (a b : Fml) : Fml := .and (imp a b) (imp b a)

theorem sat_ex (M : ZFSet.{u}) (v i a) :
    Sat M v (ex i a) ↔ ∃ y ∈ M, Sat M (Function.update v i y) a := by
  simp [ex, Sat]
theorem sat_imp (M : ZFSet.{u}) (v a b) : Sat M v (imp a b) ↔ (Sat M v a → Sat M v b) := by
  simp [imp, Sat]
theorem sat_bi (M : ZFSet.{u}) (v a b) : Sat M v (bi a b) ↔ (Sat M v a ↔ Sat M v b) := by
  simp only [bi, Sat, sat_imp]; tauto

def fv : Fml → ℕ
  | .mem i j => max i j + 1
  | .eq i j => max i j + 1
  | .neg a => fv a
  | .and a b => max (fv a) (fv b)
  | .all i a => max (i + 1) (fv a)

def rel (w : ℕ) : Fml → Fml
  | .mem i j => .mem i j
  | .eq i j => .eq i j
  | .neg a => .neg (rel w a)
  | .and a b => .and (rel w a) (rel w b)
  | .all i a => .all i (imp (.mem i w) (rel w a))

theorem sat_rel (M W : ZFSet.{u}) (hW : W ⊆ M) (w : ℕ) (a : Fml) : ∀ (v v' : ℕ → ZFSet.{u}),
    fv a ≤ w → v w = W → (∀ n < w, v n = v' n) → (Sat M v (rel w a) ↔ Sat W v' a) := by
  induction a with
  | mem i j =>
    intro v v' hf hw hv
    simp only [fv] at hf
    simp only [rel, Sat]
    rw [hv i (by omega), hv j (by omega)]
  | eq i j =>
    intro v v' hf hw hv
    simp only [fv] at hf
    simp only [rel, Sat]
    rw [hv i (by omega), hv j (by omega)]
  | neg a ih =>
    intro v v' hf hw hv
    simp only [rel, Sat]
    rw [ih v v' hf hw hv]
  | and a b iha ihb =>
    intro v v' hf hw hv
    simp only [fv] at hf
    simp only [rel, Sat]
    rw [iha v v' (by omega) hw hv, ihb v v' (by omega) hw hv]
  | all i a ih =>
    intro v v' hf hw hv
    simp only [fv] at hf
    have hi : w ≠ i := by omega
    simp only [rel, Sat, sat_imp, Function.update_self, Function.update_of_ne hi, hw]
    have key : ∀ b, (Sat M (Function.update v i b) (rel w a) ↔
        Sat W (Function.update v' i b) a) := by
      intro b
      refine ih _ _ (by omega) (by rw [Function.update_of_ne hi, hw]) ?_
      intro n hn
      by_cases h : n = i
      · subst h; simp
      · simp [Function.update_of_ne h, hv n hn]
    constructor
    · intro h b hb
      exact (key b).1 (h b (hW hb) hb)
    · intro h b _ hb
      exact (key b).2 (h b hb)

def sb (w : ℕ) : Fml := .all (w+5) (imp (.mem (w+5) (w+3)) (.mem (w+5) (w+4)))

def lev (w : ℕ) : Fml :=
  ex (w+1) (.and
    (.all (w+2) (imp (.mem (w+2) (w+1)) (.all (w+3) (bi (.mem (w+3) (w+2))
      (ex (w+4) (.and (.mem (w+4) (w+1)) (.and (.mem (w+4) (w+2)) (sb w))))))))
    (.all (w+3) (bi (.mem (w+3) w) (ex (w+4) (.and (.mem (w+4) (w+1)) (sb w))))))

theorem sat_lev (M : ZFSet.{u}) (v w) : Sat M v (lev w) ↔ ∃ h ∈ M,
    (∀ s ∈ M, s ∈ h → ∀ t ∈ M, (t ∈ s ↔ ∃ r ∈ M, r ∈ h ∧ r ∈ s ∧ ∀ q ∈ M, q ∈ t → q ∈ r)) ∧
    ∀ t ∈ M, (t ∈ v w ↔ ∃ r ∈ M, r ∈ h ∧ ∀ q ∈ M, q ∈ t → q ∈ r) := by
  simp [lev, sb, sat_ex, sat_imp, sat_bi, Sat, Function.update]

theorem level_of (S s : ZFSet.{u}) (hS : ∀ r ∈ S, r = V_ (rank r))
    (h : ∀ t, t ∈ s ↔ ∃ r ∈ S, t ⊆ r) : s = V_ (rank s) := by
  ext t
  rw [mem_vonNeumann]
  refine ⟨rank_lt_of_mem, fun ht => ?_⟩
  obtain ⟨p, hp, hle⟩ := lt_rank_iff.1 ht
  obtain ⟨r, hr, hpr⟩ := (h p).1 hp
  refine (h t).2 ⟨r, hr, ?_⟩
  rw [hS r hr, subset_vonNeumann]
  exact hle.trans (rank_mono hpr)

theorem lev_sound (θ : Ordinal.{u}) (v w) (hw : v w ∈ V_ θ) (h : Sat (V_ θ) v (lev w)) :
    v w = V_ (rank (v w)) := by
  obtain ⟨h, hh, h1, h2⟩ := (sat_lev _ _ _).1 h
  have T := isTransitive_vonNeumann θ
  have sub : ∀ t ∈ V_ θ, ∀ r, (∀ q ∈ V_ θ, q ∈ t → q ∈ r) ↔ t ⊆ r := fun t ht r =>
    ⟨fun H q hq => H q (T _ ht hq) hq, fun H q _ hq => H hq⟩
  have hl : ∀ s, s ∈ h → s = V_ (rank s) := by
    intro s
    induction s using ZFSet.inductionOn with
    | _ s ih =>
      intro hs
      have hsM := T _ hh hs
      apply level_of (ZFSet.sep (fun r => r ∈ h) s) s
      · intro r hr
        rw [ZFSet.mem_sep] at hr
        exact ih r hr.1 hr.2
      · intro t
        constructor
        · intro ht
          have htM := T _ hsM ht
          obtain ⟨r, hr, a, b, c⟩ := (h1 s hsM hs t htM).1 ht
          exact ⟨r, ZFSet.mem_sep.2 ⟨b, a⟩, (sub t htM r).1 c⟩
        · rintro ⟨r, hr, htr⟩
          rw [ZFSet.mem_sep] at hr
          have hrM := T _ hsM hr.1
          have htM := mem_vonNeumann_of_subset htr hrM
          exact (h1 s hsM hs t htM).2 ⟨r, hrM, hr.2, hr.1, (sub t htM r).2 htr⟩
  apply level_of h _ hl
  intro t
  constructor
  · intro ht
    have htM := T _ hw ht
    obtain ⟨r, hr, a, c⟩ := (h2 t htM).1 ht
    exact ⟨r, a, (sub t htM r).1 c⟩
  · rintro ⟨r, hr, htr⟩
    have hrM := T _ hh hr
    have htM := mem_vonNeumann_of_subset htr hrM
    exact (h2 t htM).2 ⟨r, hrM, hr, (sub t htM r).2 htr⟩

theorem lev_complete (θ δ : Ordinal.{u}) (v w) (hw : v w = V_ δ) (hδ : δ < θ) :
    Sat (V_ θ) v (lev w) := by
  rw [sat_lev, hw]
  have T := isTransitive_vonNeumann θ
  have sub : ∀ t ∈ V_ θ, ∀ r, (∀ q ∈ V_ θ, q ∈ t → q ∈ r) ↔ t ⊆ r := fun t ht r =>
    ⟨fun H q hq => H q (T _ ht hq) hq, fun H q _ hq => H hq⟩
  have hm : ∀ r, r ∈ ZFSet.sep (fun s => ∃ γ < δ, s = V_ γ) (V_ δ) ↔ ∃ γ < δ, r = V_ γ := by
    intro r
    rw [ZFSet.mem_sep]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    obtain ⟨γ, hγ, rfl⟩ := h
    exact vonNeumann_mem_of_lt hγ
  have lvl : ∀ γ < θ, V_ γ ∈ V_ θ := fun γ h => vonNeumann_mem_of_lt h
  refine ⟨ZFSet.sep (fun s => ∃ γ < δ, s = V_ γ) (V_ δ),
    mem_vonNeumann_of_subset (fun r hr => (ZFSet.mem_sep.1 hr).1) (lvl δ hδ), ?_, ?_⟩
  · intro s _ hs t ht
    obtain ⟨γ, hγ, rfl⟩ := (hm s).1 hs
    rw [mem_vonNeumann']
    constructor
    · rintro ⟨a, ha, hta⟩
      exact ⟨V_ a, lvl a (ha.trans (hγ.trans hδ)), (hm _).2 ⟨a, ha.trans hγ, rfl⟩,
        vonNeumann_mem_of_lt ha, (sub t ht _).2 hta⟩
    · rintro ⟨r, _, hr, hrs, htr⟩
      obtain ⟨a, _, rfl⟩ := (hm r).1 hr
      exact ⟨a, vonNeumann_mem_vonNeumann_iff.1 hrs, (sub t ht _).1 htr⟩
  · intro t ht
    rw [mem_vonNeumann']
    constructor
    · rintro ⟨a, ha, hta⟩
      exact ⟨V_ a, lvl a (ha.trans hδ), (hm _).2 ⟨a, ha, rfl⟩, (sub t ht _).2 hta⟩
    · rintro ⟨r, _, hr, htr⟩
      obtain ⟨a, ha, rfl⟩ := (hm r).1 hr
      exact ⟨a, ha, (sub t ht _).1 htr⟩

def E (w : ℕ) (a : Fml) : Fml := ex 1 (.and (.mem 1 w) (.and (.mem 0 w) (rel w a)))

theorem sat_E (M x z : ZFSet.{u}) (δ : Ordinal.{u}) (w : ℕ) (a : Fml) (h2 : 2 ≤ w)
    (hf : fv a ≤ w) (hM : V_ δ ⊆ M) :
    Sat M (Function.update (asg x z) w (V_ δ)) (E w a) ↔ ∃ y, Models δ a x y := by
  have h1 : w ≠ 1 := by omega
  have h0 : 0 ≠ w := by omega
  have key : ∀ y, Sat M (Function.update (Function.update (asg x z) w (V_ δ)) 1 y) (rel w a) ↔
      Sat (V_ δ) (asg x y) a := by
    intro y
    refine sat_rel M _ hM w a _ _ hf (by simp [Function.update_of_ne h1]) ?_
    intro n hn
    have : n ≠ w := by omega
    by_cases h : n = 1
    · subst h; simp [asg]
    · simp [Function.update_of_ne h, Function.update_of_ne this, asg, h]
  simp only [E, sat_ex, Sat, key, Models, Function.update_self, Function.update_of_ne h1,
    Function.update_of_ne h0, Function.update_of_ne (show (0:ℕ) ≠ 1 by decide)]
  simp only [asg, if_true]
  constructor
  · rintro ⟨y, _, a, b, c⟩; exact ⟨y, b, a, c⟩
  · rintro ⟨y, b, a, c⟩; exact ⟨y, hM a, a, b, c⟩

theorem empty_mem {x : ZFSet.{u}} {θ : Ordinal.{u}} (h : x ∈ V_ θ) : (∅ : ZFSet.{u}) ∈ V_ θ :=
  mem_vonNeumann_of_subset (ZFSet.empty_subset x) h

theorem upd (x y z : ZFSet.{u}) : Function.update (asg x z) 1 y = asg x y := by
  funext n
  by_cases h : n = 1
  · subst h; simp [asg]
  · simp [Function.update_of_ne h, asg, h]

theorem single_iff (l : Ordinal.{u}) : SingleRepl l ↔ SetReflection l := by
  constructor
  · intro H χ A hA h
    have hs : ∀ (θ : Ordinal.{u}) (x y : ZFSet.{u}),
        Models θ (.and χ (.all 2 (.neg (.mem 2 1)))) x y ↔ y = ∅ ∧ Models θ χ x ∅ := by
      intro θ x y
      simp only [Models, Sat, Function.update_self,
        Function.update_of_ne (show (1:ℕ) ≠ 2 by decide)]
      have : asg x y 1 = y := by simp [asg]
      rw [this]
      constructor
      · rintro ⟨a, b, c, d⟩
        have hy : y = ∅ := (ZFSet.eq_empty y).2 fun q hq =>
          d q (isTransitive_vonNeumann θ _ b hq) hq
        subst hy
        exact ⟨rfl, a, b, c⟩
      · rintro ⟨rfl, a, b, c⟩
        exact ⟨a, b, c, fun q _ => ZFSet.notMem_empty q⟩
    obtain ⟨β, hβ, h'⟩ := H _ A hA (fun x hx => by
      obtain ⟨α, hα, hh⟩ := h x hx
      refine ⟨α, hα, fun θ h1 h2 => ⟨∅, (hs θ x ∅).2 ⟨rfl, hh θ h1 h2⟩, fun y hy => ?_⟩⟩
      exact ((hs θ x y).1 hy).1)
    refine ⟨β, hβ, fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := h' x hx
    exact ((hs β x y).1 hy).2
  · intro H φ A hA h
    have hs : ∀ (θ : Ordinal.{u}) (x : ZFSet.{u}),
        Models θ (ex 1 φ) x ∅ ↔ ∃ y, Models θ φ x y := by
      intro θ x
      simp only [Models, sat_ex, upd]
      constructor
      · rintro ⟨a, _, y, b, c⟩; exact ⟨y, a, b, c⟩
      · rintro ⟨y, a, b, c⟩; exact ⟨a, empty_mem a, y, b, c⟩
    simp only [← hs]
    apply H _ A hA
    intro x hx
    obtain ⟨α, hα, hh⟩ := h x hx
    exact ⟨α, hα, fun θ h1 h2 => (hs θ x).2 (hh θ h1 h2).exists⟩

theorem to_local (l : Ordinal.{u}) (H : SetReflection l) : LocalRepl l := by
  intro ψ A hA h
  let w := max 2 (fv ψ)
  have h2 : 2 ≤ w := le_max_left _ _
  have hf : fv ψ ≤ w := le_max_right _ _
  obtain ⟨β, hβ, hh⟩ := H (ex w (.and (lev w) (E w ψ))) A hA (fun x hx => by
    obtain ⟨y, ⟨δ, hδ, hy⟩, _⟩ := h x hx
    refine ⟨δ, hδ, fun θ h1 _ => ?_⟩
    have hxM := vonNeumann_subset_of_le h1.le hy.1
    refine ⟨hxM, empty_mem hxM, (sat_ex _ _ _ _).2 ⟨V_ δ, vonNeumann_mem_of_lt h1, ?_, ?_⟩⟩
    · exact lev_complete θ δ _ w (by simp) h1
    · exact (sat_E _ x ∅ δ w ψ h2 hf (vonNeumann_subset_of_le h1.le)).2 ⟨y, hy⟩)
  refine ⟨ZFSet.sep (fun y => ∃ x ∈ A, ∃ θ < l, Models θ ψ x y) (V_ β),
    mem_vonNeumann_of_subset (fun r hr => (ZFSet.mem_sep.1 hr).1) (vonNeumann_mem_of_lt hβ), ?_⟩
  intro y
  rw [ZFSet.mem_sep]
  refine ⟨fun h => h.2, fun hy => ⟨?_, hy⟩⟩
  obtain ⟨x, hx, hxy⟩ := hy
  obtain ⟨_, _, hs⟩ := hh x hx
  obtain ⟨W, hW, hL, hE⟩ := (sat_ex _ _ _ _).1 hs
  have hWl := lev_sound β _ w (by simpa using hW) hL
  rw [Function.update_self] at hWl
  have hlt : rank W < β := mem_vonNeumann.1 hW
  rw [hWl] at hE
  obtain ⟨y', hy'⟩ := (sat_E _ x ∅ _ w ψ h2 hf (vonNeumann_subset_of_le hlt.le)).1 hE
  have : y = y' := (h x hx).unique hxy ⟨_, hlt.trans hβ, hy'⟩
  rw [this]
  exact vonNeumann_subset_of_le hlt.le hy'.2.1

theorem of_limit (l : Ordinal.{u}) (hl : Order.IsSuccLimit l) (H : LimitRepl l) :
    SingleRepl l := by
  intro φ A hA h
  let w := max 2 (fv φ)
  have h2 : 2 ≤ w := le_max_left _ _
  have hf : fv φ ≤ w := le_max_right _ _
  have h1w : 1 ≠ w := by omega
  let ψ : Fml := .all w (bi (.mem w 1) (.and (lev w) (.neg (E w φ))))
  -- the set of bad levels
  let Y : ZFSet.{u} → ZFSet.{u} := fun x =>
    ZFSet.sep (fun W => ∃ δ < l, W = V_ δ ∧ ¬ ∃ y, Models δ φ x y) (V_ l)
  have hY : ∀ x W, W ∈ Y x ↔ ∃ δ < l, W = V_ δ ∧ ¬ ∃ y, Models δ φ x y := by
    intro x W
    simp only [Y, ZFSet.mem_sep]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    obtain ⟨δ, hδ, rfl, _⟩ := h
    exact vonNeumann_mem_of_lt hδ
  have hs : ∀ (θ : Ordinal.{u}) (x y : ZFSet.{u}), Sat (V_ θ) (asg x y) ψ ↔
      ∀ W ∈ V_ θ, (W ∈ y ↔ ∃ δ, W = V_ δ ∧ ¬ ∃ z, Models δ φ x z) := by
    intro θ x y
    simp only [ψ, Sat, sat_bi, Function.update_self, Function.update_of_ne h1w]
    refine forall₂_congr fun W hW => ?_
    have e : asg x y 1 = y := by simp [asg]
    rw [e]
    refine iff_congr Iff.rfl ?_
    have hlt := mem_vonNeumann.1 hW
    constructor
    · rintro ⟨hL, hE⟩
      have hWl := lev_sound θ _ w (by simpa using hW) hL
      rw [Function.update_self] at hWl
      refine ⟨_, hWl, fun hz => hE ?_⟩
      have := (sat_E _ x y _ w φ h2 hf (vonNeumann_subset_of_le hlt.le)).2 hz
      rwa [← hWl] at this
    · rintro ⟨δ, rfl, hz⟩
      rw [rank_vonNeumann] at hlt
      exact ⟨lev_complete θ δ _ w (by simp) hlt,
        fun hE => hz ((sat_E _ x y _ w φ h2 hf (vonNeumann_subset_of_le hlt.le)).1 hE)⟩
  have hgood : ∀ x ∈ A, ∃ α < l, ∀ θ, α < θ → θ < l → Models θ ψ x (Y x) := by
    intro x hx
    obtain ⟨α, hα, hh⟩ := h x hx
    have hxl : rank x < l := (rank_lt_of_mem hx).trans (mem_vonNeumann.1 hA)
    refine ⟨max (rank x) (Order.succ α), max_lt hxl (hl.succ_lt hα), fun θ h1 hθ => ?_⟩
    have hαθ := (le_max_right _ _).trans_lt h1
    refine ⟨mem_vonNeumann.2 ((le_max_left _ _).trans_lt h1), ?_, ?_⟩
    · rw [mem_vonNeumann]
      refine lt_of_le_of_lt ?_ hαθ
      rw [rank_le_iff]
      intro W hW
      obtain ⟨δ, hδ, rfl, hz⟩ := (hY x W).1 hW
      rw [rank_vonNeumann, Order.lt_succ_iff]
      by_contra hc
      exact hz (hh δ (not_le.1 hc) hδ).exists
    · rw [hs]
      intro W hW
      rw [hY]
      constructor
      · rintro ⟨δ, _, a⟩; exact ⟨δ, a⟩
      · rintro ⟨δ, rfl, a⟩
        exact ⟨δ, (vonNeumann_mem_vonNeumann_iff.1 hW).trans hθ, rfl, a⟩
  obtain ⟨B, hB, hB'⟩ := H ψ A hA (fun x hx => by
    refine ⟨Y x, hgood x hx, ?_⟩
    rintro y ⟨α, hα, hy⟩
    ext W
    rw [hY]
    constructor
    · intro hW
      have hθ := hl.succ_lt hα
      have hm := hy _ (Order.lt_succ α) hθ
      have hWM := isTransitive_vonNeumann _ _ hm.2.1 hW
      obtain ⟨δ, rfl, a⟩ := ((hs _ x y).1 hm.2.2 W hWM).1 hW
      exact ⟨δ, (vonNeumann_mem_vonNeumann_iff.1 hWM).trans hθ, rfl, a⟩
    · rintro ⟨δ, hδ, rfl, a⟩
      have hm := hy (Order.succ (max α δ)) (Order.lt_succ_of_le (le_max_left _ _))
        (hl.succ_lt (max_lt hα hδ))
      exact ((hs _ x y).1 hm.2.2 _ (vonNeumann_mem_of_lt
        (Order.lt_succ_of_le (le_max_right _ _)))).2 ⟨δ, rfl, a⟩)
  have hBl := mem_vonNeumann.1 hB
  refine ⟨rank B, hBl, fun x hx => ?_⟩
  by_contra hc
  have h1 : V_ (rank B) ∈ Y x := (hY _ _).2 ⟨_, hBl, rfl, hc⟩
  have h3 : Y x ∈ B := (hB' _).2 ⟨x, hx, hgood x hx⟩
  have h4 := (rank_lt_of_mem h1).trans (rank_lt_of_mem h3)
  rw [rank_vonNeumann] at h4
  exact lt_irrefl _ h4

theorem limit_inacc (κ : Cardinal.{u}) (hκ : κ.IsInaccessible) : LimitRepl κ.ord := by
  have hl : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hκ.aleph0_lt.le
  intro ψ A hA h
  have hcard : ZFSet.card A < κ := by
    have hr := mem_vonNeumann.1 hA
    refine (card_mono (subset_vonNeumann_self A)).trans_lt ?_
    rw [card_vonNeumann]
    exact (Cardinal.preBeth_lt_preBeth.2 hr).trans_eq hκ.preBeth_ord
  choose f hf hu using h
  let g : Shrink.{u} A → ZFSet.{u} := fun i =>
    f ((equivShrink A).symm i).1 ((equivShrink A).symm i).2
  refine ⟨ZFSet.range g, ?_, ?_⟩
  · rw [mem_vonNeumann, rank_range]
    apply Ordinal.iSup_lt_of_lt_cof
    · rw [hκ.isRegular.cof_ord]; exact hcard
    · intro i
      apply hl.succ_lt
      obtain ⟨α, hα, hh⟩ := hf ((equivShrink A).symm i).1 ((equivShrink A).symm i).2
      have hθ := hl.succ_lt hα
      exact (mem_vonNeumann.1 (hh _ (Order.lt_succ α) hθ).2.1).trans hθ
  · intro y
    rw [ZFSet.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, ((equivShrink A).symm i).2, hf _ _⟩
    · rintro ⟨x, hx, hy⟩
      refine ⟨equivShrink A ⟨x, hx⟩, ?_⟩
      simp only [g, Equiv.symm_apply_apply]
      exact (hu x hx y hy).symm

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_393967.main := by
  refine ⟨fun l hl _ => ⟨OMA_Helpers.single_iff l, fun h => ?_, OMA_Helpers.of_limit l hl⟩,
    fun κ hκ => ⟨OMA_Helpers.limit_inacc κ hκ, ?_⟩⟩
  · exact OMA_Helpers.to_local l ((OMA_Helpers.single_iff l).1 h)
  · exact OMA_Helpers.of_limit _ (Cardinal.isSuccLimit_ord hκ.aleph0_lt.le)
      (OMA_Helpers.limit_inacc κ hκ)
