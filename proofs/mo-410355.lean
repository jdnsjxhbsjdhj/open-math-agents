import OMAStatements.S_mo_410355

namespace OMA.P_mo_410355

open ZFSet OMA.S_mo_410355 Matrix

universe u

/-! ### Formulas -/

section
variable {r : Type}

def imp {n : ℕ} (p q : Fm r n) : Fm r n := .neg (.and p (.neg q))
def or {n : ℕ} (p q : Fm r n) : Fm r n := .neg (.and (.neg p) (.neg q))
def iff {n : ℕ} (p q : Fm r n) : Fm r n := .and (imp p q) (imp q p)
def ex {n : ℕ} (p : Fm r (n + 1)) : Fm r n := .neg (.all (.neg p))
def bex {n : ℕ} (i : Fin n) (p : Fm r (n + 1)) : Fm r n := ex (.and (.mem 0 i.succ) p)
def ball {n : ℕ} (i : Fin n) (p : Fm r (n + 1)) : Fm r n := .all (imp (.mem 0 i.succ) p)

variable {M : Set ZFSet.{u}} {T : r → ZFSet.{u} → ZFSet.{u} → Prop} {n : ℕ} {v : Fin n → ZFSet.{u}}

lemma sat_imp {p q : Fm r n} : Sat M T v (imp p q) ↔ (Sat M T v p → Sat M T v q) := by simp [imp, Sat]
lemma sat_or {p q : Fm r n} : Sat M T v (or p q) ↔ (Sat M T v p ∨ Sat M T v q) := by
  simp only [or, Sat]; tauto
lemma sat_iff {p q : Fm r n} : Sat M T v (iff p q) ↔ (Sat M T v p ↔ Sat M T v q) := by
  simp only [iff, Sat, sat_imp]; exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
lemma sat_ex {p : Fm r (n + 1)} : Sat M T v (ex p) ↔ ∃ x ∈ M, Sat M T (vecCons x v) p := by simp [ex, Sat]

lemma sat_bex (hM : Trans M) {i : Fin n} (hi : v i ∈ M) {p : Fm r (n + 1)} :
    Sat M T v (bex i p) ↔ ∃ x ∈ v i, Sat M T (vecCons x v) p := by
  simp only [bex, sat_ex, Sat, cons_val_zero, cons_val_succ]
  exact ⟨fun ⟨x, _, h1, h2⟩ => ⟨x, h1, h2⟩, fun ⟨x, h1, h2⟩ => ⟨x, hM _ hi x h1, h1, h2⟩⟩

lemma sat_ball (hM : Trans M) {i : Fin n} (hi : v i ∈ M) {p : Fm r (n + 1)} :
    Sat M T v (ball i p) ↔ ∀ x ∈ v i, Sat M T (vecCons x v) p := by
  simp only [ball, Sat, sat_imp, cons_val_zero, cons_val_succ]
  exact ⟨fun h x h1 => h x (hM _ hi x h1) h1, fun h x _ h1 => h x h1⟩

lemma hcons (hv : ∀ i, v i ∈ M) {x : ZFSet.{u}} (hx : x ∈ M) : ∀ i, vecCons x v i ∈ M := by
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa using hx
  · simpa using hv i

def fSub (x y : Fin n) : Fm r n := ball x (.mem 0 y.succ)
def fDbl (z a b : Fin n) : Fm r n := .and (.mem a z) (.and (.mem b z) (ball z (or (.eq 0 a.succ) (.eq 0 b.succ))))
def fPr (p a b : Fin n) : Fm r n := .and (bex p (fDbl 0 a.succ a.succ)) (.and (bex p (fDbl 0 a.succ b.succ))
  (ball p (or (fDbl 0 a.succ a.succ) (fDbl 0 a.succ b.succ))))
def fSc (y x : Fin n) : Fm r n := .and (.mem x y) (.and (ball x (.mem 0 y.succ))
  (ball y (or (.mem 0 x.succ) (.eq 0 x.succ))))

variable (hM : Trans M) (hv : ∀ i, v i ∈ M)
include hM hv

lemma s_sub (x y : Fin n) : Sat M T v (fSub x y) ↔ v x ⊆ v y := by
  rw [fSub, sat_ball hM (hv x)]
  simp only [Sat, cons_val_zero, cons_val_succ]
  exact Iff.rfl

lemma s_dbl (z a b : Fin n) : Sat M T v (fDbl z a b) ↔ v z = {v a, v b} := by
  simp only [fDbl, Sat, sat_ball hM (hv z), sat_or, cons_val_zero, cons_val_succ]
  constructor
  · rintro ⟨h1, h2, h3⟩
    ext x
    rw [ZFSet.mem_pair]
    exact ⟨h3 x, by rintro (rfl | rfl) <;> assumption⟩
  · intro h
    rw [h]
    simp only [ZFSet.mem_pair]
    exact ⟨by simp, by simp, fun x hx => hx⟩

lemma s_pr (p a b : Fin n) : Sat M T v (fPr p a b) ↔ v p = pair (v a) (v b) := by
  have key : ∀ x ∈ v p, ∀ c d : Fin n, Sat M T (vecCons x v) (fDbl 0 c.succ d.succ) ↔ x = {v c, v d} := by
    intro x hx c d
    rw [s_dbl hM (hcons hv (hM _ (hv p) x hx))]
    simp
  simp only [fPr, Sat, sat_ball hM (hv p), sat_bex hM (hv p), sat_or]
  have e : pair (v a) (v b) = {({v a, v a} : ZFSet.{u}), {v a, v b}} := by simp [pair]
  constructor
  · rintro ⟨⟨x, hx, h1⟩, ⟨y, hy, h2⟩, h3⟩
    rw [key x hx] at h1
    rw [key y hy] at h2
    subst h1 h2
    ext z
    rw [e, ZFSet.mem_pair]
    constructor
    · intro hz
      have := h3 z hz
      rwa [key z hz, key z hz] at this
    · rintro (rfl | rfl) <;> assumption
  · intro h
    have h1 : ({v a, v a} : ZFSet.{u}) ∈ v p := by rw [h, e, ZFSet.mem_pair]; exact Or.inl rfl
    have h2 : ({v a, v b} : ZFSet.{u}) ∈ v p := by rw [h, e, ZFSet.mem_pair]; exact Or.inr rfl
    refine ⟨⟨_, h1, (key _ h1 _ _).2 rfl⟩, ⟨_, h2, (key _ h2 _ _).2 rfl⟩, fun z hz => ?_⟩
    rw [key z hz, key z hz]
    rwa [h, e, ZFSet.mem_pair] at hz

lemma s_sc (y x : Fin n) : Sat M T v (fSc y x) ↔ v y = insert (v x) (v x) := by
  simp only [fSc, Sat, sat_ball hM (hv y), sat_ball hM (hv x), sat_or, cons_val_zero, cons_val_succ]
  constructor
  · rintro ⟨h1, h2, h3⟩
    ext z
    rw [ZFSet.mem_insert_iff]
    refine ⟨fun h => (h3 z h).symm, ?_⟩
    rintro (rfl | h)
    · exact h1
    · exact h2 z h
  · intro h
    rw [h]
    simp only [ZFSet.mem_insert_iff]
    exact ⟨Or.inl trivial, fun z hz => Or.inr hz, fun z hz => hz.symm⟩

end

/-! ### Levels of the cumulative hierarchy, after Scott -/

def Bel (x w : ZFSet.{u}) : Prop := x ∈ w ∨ x ⊆ w
def Hist (M : Set ZFSet.{u}) (h : ZFSet.{u}) : Prop :=
  ∀ w ∈ h, ∀ x ∈ M, x ∈ w ↔ ∃ t ∈ h, t ∈ w ∧ Bel x t
def Acc (M : Set ZFSet.{u}) (w h : ZFSet.{u}) : Prop := ∀ x ∈ M, x ∈ w ↔ ∃ t ∈ h, Bel x t
def Lev (M : Set ZFSet.{u}) (w : ZFSet.{u}) : Prop := ∃ h ∈ M, Hist M h ∧ Acc M w h

section
variable {r : Type} {M : Set ZFSet.{u}} {T : r → ZFSet.{u} → ZFSet.{u} → Prop} {n : ℕ} {v : Fin n → ZFSet.{u}}

def fBel (x w : Fin n) : Fm r n := or (.mem x w) (fSub x w)
def fHist (h : Fin n) : Fm r n := ball h (.all (iff (.mem 0 (Fin.succ 0))
  (bex h.succ.succ (.and (.mem 0 (Fin.succ (Fin.succ 0))) (fBel (Fin.succ 0) 0)))))
def fAcc (w h : Fin n) : Fm r n := .all (iff (.mem 0 w.succ) (bex h.succ (fBel (Fin.succ 0) 0)))
def fLev (w : Fin n) : Fm r n := ex (.and (fHist 0) (fAcc w.succ 0))

variable (hM : Trans M) (hv : ∀ i, v i ∈ M)
include hM hv

lemma s_bel (x w : Fin n) : Sat M T v (fBel x w) ↔ Bel (v x) (v w) := by
  rw [fBel, sat_or, s_sub hM hv]; rfl

lemma s_hist (h : Fin n) : Sat M T v (fHist h) ↔ Hist M (v h) := by
  rw [fHist, sat_ball hM (hv h)]
  refine forall₂_congr fun w hw => ?_
  have h1 := hcons hv (hM _ (hv h) w hw)
  simp only [Sat, sat_iff]
  refine forall₂_congr fun x hx => ?_
  have h2 := hcons h1 hx
  rw [sat_bex hM (h2 _)]
  simp only [cons_val_zero, cons_val_succ, Sat]
  refine iff_congr Iff.rfl (exists_congr fun t => and_congr_right fun ht => and_congr_right fun _ => ?_)
  rw [s_bel hM (hcons h2 (hM _ (hv h) t ht))]
  simp

lemma s_acc (w h : Fin n) : Sat M T v (fAcc w h) ↔ Acc M (v w) (v h) := by
  simp only [fAcc, Sat, sat_iff]
  refine forall₂_congr fun x hx => ?_
  have h2 := hcons hv hx
  rw [sat_bex hM (h2 _)]
  simp only [cons_val_zero, cons_val_succ]
  refine iff_congr Iff.rfl (exists_congr fun t => and_congr_right fun ht => ?_)
  rw [s_bel hM (hcons h2 (hM _ (hv h) t ht))]
  simp

lemma s_lev (w : Fin n) : Sat M T v (fLev w) ↔ Lev M (v w) := by
  rw [fLev, sat_ex]
  refine exists_congr fun h => and_congr_right fun hh => ?_
  have h1 := hcons hv hh
  simp only [Sat, s_hist hM h1, s_acc hM h1, cons_val_zero, cons_val_succ]

end

section
variable {M : Set ZFSet.{u}} (hM : Trans M)

/-- w consists of the elements of M of rank less than the rank of w. -/
def IsV (M : Set ZFSet.{u}) (w : ZFSet.{u}) : Prop := ∀ x ∈ M, x ∈ w ↔ rank x < rank w

include hM

lemma isV_of {w h : ZFSet.{u}} (hw : w ∈ M) (hh : ∀ t ∈ h, IsV M t) (ha : Acc M w h) : IsV M w := by
  have key : ∀ x ∈ M, ∀ t ∈ h, Bel x t ↔ rank x ≤ rank t := by
    intro x hx t ht
    constructor
    · rintro (h1 | h1)
      · exact (rank_lt_of_mem h1).le
      · exact rank_mono h1
    · intro h1
      right
      intro y hy
      exact (hh t ht y (hM _ hx y hy)).2 ((rank_lt_of_mem hy).trans_le h1)
  intro x hx
  refine ⟨rank_lt_of_mem, fun h1 => ?_⟩
  obtain ⟨y, hy, h2⟩ := lt_rank_iff.1 h1
  obtain ⟨t, ht, h3⟩ := (ha y (hM _ hw y hy)).1 hy
  exact (ha x hx).2 ⟨t, ht, (key x hx t ht).2 (h2.trans ((key y (hM _ hw y hy) t ht).1 h3))⟩

lemma hist_isV {h : ZFSet.{u}} (hh : h ∈ M) (hH : Hist M h) : ∀ w ∈ h, IsV M w := by
  intro w
  induction w using ZFSet.inductionOn with
  | _ w ih =>
    intro hw
    apply isV_of hM (hM _ hh w hw) (h := ZFSet.sep (fun t => t ∈ w) h)
    · intro t ht
      rw [ZFSet.mem_sep] at ht
      exact ih t ht.2 ht.1
    · intro x hx
      rw [hH w hw x hx]
      simp only [ZFSet.mem_sep, and_assoc]

lemma lev_isV {w : ZFSet.{u}} (hw : w ∈ M) (h : Lev M w) : IsV M w := by
  obtain ⟨h, hh, h1, h2⟩ := h
  exact isV_of hM hw (hist_isV hM hh h1) h2

lemma isV_trans {w : ZFSet.{u}} (hw : w ∈ M) (h : IsV M w) {x y : ZFSet.{u}} (hx : x ∈ w) (hy : y ∈ x) : y ∈ w :=
  (h y (hM _ (hM _ hw x hx) y hy)).2 ((rank_lt_of_mem hy).trans (rank_lt_of_mem hx))

lemma isV_cmp {w w' : ZFSet.{u}} (hw : w ∈ M) (hw' : w' ∈ M) (h : IsV M w) (h' : IsV M w') :
    w ∈ w' ∨ w = w' ∨ w' ∈ w := by
  rcases lt_trichotomy (rank w) (rank w') with h1 | h1 | h1
  · exact Or.inl ((h' w hw).2 h1)
  · refine Or.inr (Or.inl ?_)
    ext x
    constructor
    · intro hx
      exact (h' x (hM _ hw x hx)).2 (h1 ▸ rank_lt_of_mem hx)
    · intro hx
      exact (h x (hM _ hw' x hx)).2 (h1 ▸ rank_lt_of_mem hx)
  · exact Or.inr (Or.inr ((h w' hw').2 h1))

end

section
variable {r : Type} {M : Set ZFSet.{u}} {T : r → ZFSet.{u} → ZFSet.{u} → Prop} (hM : Trans M) (hZ : ZFC M T)
include hM hZ

lemma sing_mem {x : ZFSet.{u}} (hx : x ∈ M) : ({x} : ZFSet.{u}) ∈ M := by
  have := hZ.pairing x hx x hx
  simpa using this

lemma pair_mem {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) : pair x y ∈ M :=
  hZ.pairing _ (sing_mem hM hZ hx) _ (hZ.pairing x hx y hy)

lemma un_mem {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) : x ∪ y ∈ M := by
  have := hZ.union _ (hZ.pairing x hx y hy)
  convert this using 1
  ext z; simp

lemma ins_mem {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) : insert x y ∈ M := by
  have := un_mem hM hZ (sing_mem hM hZ hx) hy
  convert this using 1
  ext z; simp

/-- If the levels in X are closed downwards, they form a history, whose level exists. -/
lemma mk_lev {X : ZFSet.{u}} (hX : X ∈ M) (h : ∀ w ∈ X, Lev M w → ∀ t ∈ w, Lev M t → t ∈ X) :
    ∃ w ∈ M, Lev M w ∧ ∀ x ∈ M, x ∈ w ↔ ∃ t ∈ X, Lev M t ∧ Bel x t := by
  obtain ⟨H, hH, hHm⟩ := hZ.separation 0 (fLev 0) ![] (fun i => i.elim0) X hX
  have hHm : ∀ y, y ∈ H ↔ y ∈ X ∧ Lev M y := by
    intro y
    rw [hHm]
    refine and_congr_right fun hy => ?_
    rw [s_lev hM (hcons (fun i => i.elim0) (hM _ hX y hy))]; simp
  have hhist : Hist M H := by
    intro w hw x hx
    obtain ⟨hwX, hwL⟩ := (hHm w).1 hw
    have hwM := hM _ hX w hwX
    have hwV := lev_isV hM hwM hwL
    constructor
    · intro hxw
      obtain ⟨h', hh', h1, h2⟩ := hwL
      obtain ⟨t, ht, hxt⟩ := (h2 x hx).1 hxw
      have htM := hM _ hh' t ht
      have htw : t ∈ w := (h2 t htM).2 ⟨t, ht, Or.inr fun z hz => hz⟩
      have htL : Lev M t := by
        -- the members of h' in t form a history of t
        obtain ⟨K, hK, hKm⟩ := hZ.separation 1 (.mem 0 (Fin.succ 0)) ![t] (by simpa using htM) h' hh'
        have hKm : ∀ y, y ∈ K ↔ y ∈ h' ∧ y ∈ t := fun y => by rw [hKm]; simp [Sat]
        refine ⟨K, hK, fun s hs z hz => ?_, fun z hz => ?_⟩
        · obtain ⟨h3, h4⟩ := (hKm s).1 hs
          rw [h1 s h3 z hz]
          refine exists_congr fun q => ?_
          rw [hKm]
          constructor
          · rintro ⟨h5, h6, h7⟩
            exact ⟨⟨h5, isV_trans hM htM (hist_isV hM hh' h1 t ht) h4 h6⟩, h6, h7⟩
          · rintro ⟨⟨h5, _⟩, h6, h7⟩; exact ⟨h5, h6, h7⟩
        · rw [h1 t ht z hz]
          refine exists_congr fun q => ?_
          rw [hKm, and_assoc]
      exact ⟨t, (hHm t).2 ⟨h w hwX ((hHm w).1 hw).2 t htw htL, htL⟩, htw, hxt⟩
    · rintro ⟨t, _, htw, hxt⟩
      rw [hwV x hx]
      refine lt_of_le_of_lt ?_ (rank_lt_of_mem htw)
      rcases hxt with h3 | h3
      · exact (rank_lt_of_mem h3).le
      · exact rank_mono h3
  obtain ⟨P, hP, hPm⟩ := hZ.power _ (hZ.union _ hH)
  have hB := un_mem hM hZ (hZ.union _ hH) hP
  obtain ⟨w, hw, hwm⟩ := hZ.separation 1 (bex (Fin.succ 0) (fBel (Fin.succ 0) 0)) ![H] (by simpa using hH) _ hB
  have hacc : Acc M w H := by
    intro x hx
    have hv1 : ∀ i, (![x, H] : Fin 2 → ZFSet.{u}) i ∈ M := by
      intro i; fin_cases i
      · exact hx
      · exact hH
    rw [hwm, sat_bex hM (hv1 _)]
    have : ∀ t ∈ H, (Sat M T (vecCons t ![x, H]) (fBel (Fin.succ 0) 0) ↔ Bel x t) := fun t ht => by
      rw [s_bel hM (hcons hv1 (hM _ hH t ht))]; simp
    constructor
    · rintro ⟨_, t, ht, h1⟩
      exact ⟨t, ht, (this t ht).1 h1⟩
    · rintro ⟨t, ht, h1⟩
      refine ⟨?_, t, ht, (this t ht).2 h1⟩
      rw [ZFSet.mem_union]
      rcases h1 with h1 | h1
      · exact Or.inl (ZFSet.mem_sUnion.2 ⟨t, ht, h1⟩)
      · exact Or.inr ((hPm x hx).2 fun z hz => ZFSet.mem_sUnion.2 ⟨t, ht, h1 hz⟩)
  refine ⟨w, hw, ⟨H, hH, hhist, hacc⟩, fun x hx => ?_⟩
  rw [hacc x hx]
  refine exists_congr fun t => ?_
  rw [hHm, and_assoc]

lemma lev_cover (x : ZFSet.{u}) : x ∈ M → ∃ w ∈ M, Lev M w ∧ x ∈ w := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    intro hx
    have hv2 : ∀ z ∈ M, ∀ w ∈ M, ∀ i, (![w, z] : Fin 2 → ZFSet.{u}) i ∈ M := by
      intro z hz w hw i; fin_cases i
      · exact hw
      · exact hz
    have hs : ∀ z ∈ M, ∀ w ∈ M, (Sat M T ![w, z] (.and (fLev 0) (.mem (Fin.succ 0) 0)) ↔ Lev M w ∧ z ∈ w) := by
      intro z hz w hw
      simp only [Sat, s_lev hM (hv2 z hz w hw)]
      simp
    obtain ⟨B, hB, hBm⟩ := hZ.collection 0 (.and (fLev 0) (.mem (Fin.succ 0) 0)) ![] (fun i => i.elim0) x hx
      (fun z hz => by
        obtain ⟨w, hw, h1, h2⟩ := ih z hz (hM _ hx z hz)
        exact ⟨w, hw, (hs z (hM _ hx z hz) w hw).2 ⟨h1, h2⟩⟩)
    obtain ⟨U, hU, hUm⟩ := hZ.separation 0 (fLev 0) ![] (fun i => i.elim0) B hB
    have hUm : ∀ y, y ∈ U ↔ y ∈ B ∧ Lev M y := by
      intro y
      rw [hUm]
      refine and_congr_right fun hy => ?_
      rw [s_lev hM (hcons (fun i => i.elim0) (hM _ hB y hy))]; simp
    obtain ⟨w1, hw1, hL1, hm1⟩ := mk_lev hM hZ (un_mem hM hZ hU (hZ.union _ hU)) (by
      intro w hw _ t ht _
      rw [ZFSet.mem_union, ZFSet.mem_sUnion] at hw ⊢
      rcases hw with hw | ⟨s, hs, hw⟩
      · exact Or.inr ⟨w, hw, ht⟩
      · have hsM := hM _ hU s hs
        exact Or.inr ⟨s, hs, isV_trans hM hsM (lev_isV hM hsM ((hUm s).1 hs).2) hw ht⟩)
    have hsub : x ⊆ w1 := by
      intro z hz
      have hzM := hM _ hx z hz
      obtain ⟨w, hwB, h1⟩ := hBm z hz
      have h2 := (hs z hzM w (hM _ hB w hwB)).1 h1
      exact (hm1 z hzM).2 ⟨w, ZFSet.mem_union.2 (Or.inl ((hUm w).2 ⟨hwB, h2.1⟩)), h2.1, Or.inl h2.2⟩
    obtain ⟨w2, hw2, hL2, hm2⟩ := mk_lev hM hZ (ins_mem hM hZ hw1 hw1) (by
      intro w hw _ t ht _
      rw [ZFSet.mem_insert_iff] at hw ⊢
      rcases hw with rfl | hw
      · exact Or.inr ht
      · exact Or.inr (isV_trans hM hw1 (lev_isV hM hw1 hL1) hw ht))
    exact ⟨w2, hw2, hL2, (hm2 x hx).2 ⟨w1, ZFSet.mem_insert_iff.2 (Or.inl rfl), hL1, Or.inr hsub⟩⟩

end

/-! ### One step of the closure under witnesses -/

def Good (M : Set ZFSet.{u}) (T : ZFSet.{u} → ZFSet.{u} → Prop) (u' u : ZFSet.{u}) : Prop :=
  Lev M u' ∧ u ∈ u' ∧ ∀ c ∈ u, ∀ t ∈ u, (∃ y ∈ M, T c (pair y t)) → ∃ y ∈ u', T c (pair y t)

def Step (M : Set ZFSet.{u}) (T : ZFSet.{u} → ZFSet.{u} → Prop) (u' u : ZFSet.{u}) : Prop :=
  Good M T u' u ∧ ∀ s ∈ u', ¬ Good M T s u

def Ch (M : Set ZFSet.{u}) (T : ZFSet.{u} → ZFSet.{u} → Prop) (f e w0 : ZFSet.{u}) : Prop :=
  ∀ k ∈ M, ∀ u ∈ M, pair k u ∈ f → (k = e ∧ u = w0) ∨
    ∃ j ∈ M, ∃ u' ∈ M, pair j u' ∈ f ∧ k = insert j j ∧ Step M T u u'

def Reach (M : Set ZFSet.{u}) (T : ZFSet.{u} → ZFSet.{u} → Prop) (w k e w0 : ZFSet.{u}) : Prop :=
  ∃ f ∈ M, Ch M T f e w0 ∧ pair k w ∈ f

section
variable {n : ℕ}

def fW (y t c : Fin n) : Fm Unit n := ex (.and (fPr 0 y.succ t.succ) (.ext () c.succ 0))
def fGood (a b : Fin n) : Fm Unit n := .and (fLev a) (.and (.mem b a) (ball b (ball b.succ
  (imp (ex (fW 0 (Fin.succ 0) (Fin.succ (Fin.succ 0))))
    (bex a.succ.succ (fW 0 (Fin.succ 0) (Fin.succ (Fin.succ 0))))))))
def fStep (a b : Fin n) : Fm Unit n := .and (fGood a b) (ball a (.neg (fGood 0 b.succ)))
def fIn (f k w : Fin n) : Fm Unit n := bex f (fPr 0 k.succ w.succ)
def fCh (f e w : Fin n) : Fm Unit n := .all (.all (imp (fIn f.succ.succ (Fin.succ 0) 0)
  (or (.and (.eq (Fin.succ 0) e.succ.succ) (.eq 0 w.succ.succ))
    (ex (ex (.and (fIn f.succ.succ.succ.succ (Fin.succ 0) 0)
      (.and (fSc (Fin.succ (Fin.succ (Fin.succ 0))) (Fin.succ 0)) (fStep (Fin.succ (Fin.succ 0)) 0))))))))
def fRe (w k e z : Fin n) : Fm Unit n := ex (.and (fCh 0 e.succ z.succ) (fIn 0 k.succ w.succ))

variable {M : Set ZFSet.{u}} {T : ZFSet.{u} → ZFSet.{u} → Prop} {v : Fin n → ZFSet.{u}}
variable (hM : Trans M) (hZ : ZFC (r := Unit) M fun _ => T)
include hM hZ

lemma s_W (hv : ∀ i, v i ∈ M) (y t c : Fin n) :
    Sat M (fun _ => T) v (fW y t c) ↔ T (v c) (pair (v y) (v t)) := by
  rw [fW, sat_ex]
  constructor
  · rintro ⟨q, hq, h1, h2⟩
    rw [s_pr hM (hcons hv hq)] at h1
    simp only [Sat, cons_val_zero, cons_val_succ] at h1 h2
    rwa [h1] at h2
  · intro h
    have hq := pair_mem hM hZ (hv y) (hv t)
    refine ⟨_, hq, (s_pr hM (hcons hv hq) _ _ _).2 ?_, ?_⟩
    · simp only [cons_val_zero, cons_val_succ]
    · simpa only [Sat, cons_val_zero, cons_val_succ] using h

lemma s_good (hv : ∀ i, v i ∈ M) (a b : Fin n) :
    Sat M (fun _ => T) v (fGood a b) ↔ Good M T (v a) (v b) := by
  simp only [fGood, Sat, s_lev hM hv, sat_ball hM (hv b)]
  refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun c hc => ?_
  have h1 := hcons hv (hM _ (hv b) c hc)
  rw [sat_ball hM (h1 _)]
  simp only [cons_val_succ]
  refine forall₂_congr fun t ht => ?_
  have h2 := hcons h1 (hM _ (hv b) t ht)
  rw [sat_imp, sat_ex, sat_bex hM (h2 _)]
  simp only [cons_val_succ]
  refine imp_congr (exists_congr fun y => and_congr_right fun hy => ?_)
    (exists_congr fun y => and_congr_right fun hy => ?_)
  · rw [s_W hM hZ (hcons h2 hy)]; simp only [cons_val_zero, cons_val_succ]
  · rw [s_W hM hZ (hcons h2 (hM _ (hv a) y hy))]; simp only [cons_val_zero, cons_val_succ]

lemma s_step (hv : ∀ i, v i ∈ M) (a b : Fin n) :
    Sat M (fun _ => T) v (fStep a b) ↔ Step M T (v a) (v b) := by
  simp only [fStep, Sat, s_good hM hZ hv, sat_ball hM (hv a)]
  refine and_congr_right fun _ => forall₂_congr fun c hc => ?_
  rw [s_good hM hZ (hcons hv (hM _ (hv a) c hc))]
  simp only [cons_val_zero, cons_val_succ]

lemma s_in (hv : ∀ i, v i ∈ M) (f k w : Fin n) :
    Sat M (fun _ => T) v (fIn f k w) ↔ pair (v k) (v w) ∈ v f := by
  rw [fIn, sat_bex hM (hv f)]
  constructor
  · rintro ⟨q, hq, h1⟩
    rw [s_pr hM (hcons hv (hM _ (hv f) q hq))] at h1
    simp only [cons_val_zero, cons_val_succ] at h1
    rwa [h1] at hq
  · intro h
    refine ⟨_, h, (s_pr hM (hcons hv (hM _ (hv f) _ h)) _ _ _).2 ?_⟩
    simp only [cons_val_zero, cons_val_succ]

lemma s_ch (hv : ∀ i, v i ∈ M) (f e w : Fin n) :
    Sat M (fun _ => T) v (fCh f e w) ↔ Ch M T (v f) (v e) (v w) := by
  simp only [fCh, Sat]
  refine forall₂_congr fun k hk => forall₂_congr fun u hu => ?_
  have h2 := hcons (hcons hv hk) hu
  rw [sat_imp, s_in hM hZ h2, sat_or, sat_ex]
  simp only [Sat, cons_val_zero, cons_val_succ]
  refine imp_congr Iff.rfl (or_congr Iff.rfl (exists_congr fun j => and_congr_right fun hj => ?_))
  rw [sat_ex]
  refine exists_congr fun u' => and_congr_right fun hu' => ?_
  have h4 := hcons (hcons h2 hj) hu'
  simp only [Sat, s_in hM hZ h4, s_sc hM h4, s_step hM hZ h4, cons_val_zero, cons_val_succ]

lemma s_re (hv : ∀ i, v i ∈ M) (w k e z : Fin n) :
    Sat M (fun _ => T) v (fRe w k e z) ↔ Reach M T (v w) (v k) (v e) (v z) := by
  rw [fRe, sat_ex]
  refine exists_congr fun f => and_congr_right fun hf => ?_
  simp only [Sat, s_ch hM hZ (hcons hv hf), s_in hM hZ (hcons hv hf), cons_val_zero, cons_val_succ]

end

section
variable {M : Set ZFSet.{u}} {T : ZFSet.{u} → ZFSet.{u} → Prop}
variable (hM : Trans M) (hZ : ZFC (r := Unit) M fun _ => T)
include hM hZ

lemma pair_lev {u u1 u2 c t : ZFSet.{u}} (h1 : u1 ∈ M) (h2 : u2 ∈ M) (hu1 : IsV M u1) (hu2 : IsV M u2)
    (hu : u ∈ u1) (h12 : u1 ∈ u2) (hc : c ∈ u) (ht : t ∈ u) : pair c t ∈ u2 := by
  have huM := hM _ h1 u hu
  have hcM := hM _ huM c hc
  have htM := hM _ huM t ht
  have a1 : ∀ d ∈ u, ({c, d} : ZFSet.{u}) ∈ M → ({c, d} : ZFSet.{u}) ∈ u1 := by
    intro d hd hm
    rw [hu1 _ hm]
    refine lt_of_le_of_lt (rank_mono ?_) (rank_lt_of_mem hu)
    intro z hz
    rcases ZFSet.mem_pair.1 hz with rfl | rfl <;> assumption
  have b1 : ({c, c} : ZFSet.{u}) ∈ u1 := a1 c hc (hZ.pairing _ hcM _ hcM)
  have b2 : ({c, t} : ZFSet.{u}) ∈ u1 := a1 t ht (hZ.pairing _ hcM _ htM)
  rw [hu2 _ (pair_mem hM hZ hcM htM)]
  refine lt_of_le_of_lt (rank_mono ?_) (rank_lt_of_mem h12)
  intro z hz
  rw [pair, ZFSet.mem_pair] at hz
  rcases hz with rfl | rfl
  · simpa using b1
  · exact b2

lemma ex_good {u : ZFSet.{u}} (hu : u ∈ M) : ∃ u' ∈ M, Good M T u' u := by
  obtain ⟨u1, h1, hL1, hu1⟩ := lev_cover hM hZ u hu
  obtain ⟨u2, h2, hL2, hu2⟩ := lev_cover hM hZ u1 h1
  -- q y x : x is a pair c t and T c (pair y t)
  let q : Fm Unit 2 := ex (ex (.and (fPr (Fin.succ (Fin.succ (Fin.succ 0))) (Fin.succ 0) 0)
    (fW (Fin.succ (Fin.succ 0)) 0 (Fin.succ 0))))
  have hq : ∀ y ∈ M, ∀ x ∈ M, ∀ w : Fin 0 → ZFSet.{u},
      (Sat M (fun _ => T) (vecCons y (vecCons x w)) q ↔ ∃ c ∈ M, ∃ t ∈ M, x = pair c t ∧ T c (pair y t)) := by
    intro y hy x hx w
    have hv := hcons (hcons (v := w) (fun i => i.elim0) hx) hy
    simp only [q, sat_ex]
    refine exists_congr fun c => and_congr_right fun hc => exists_congr fun t => and_congr_right fun ht => ?_
    have h4 := hcons (hcons hv hc) ht
    simp only [Sat, s_pr hM h4, s_W hM hZ h4, cons_val_zero, cons_val_succ]
  let q' : Fm Unit 2 := or q (.all (.neg (ex (ex (.and
    (fPr (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))) (Fin.succ 0) 0)
    (fW (Fin.succ (Fin.succ 0)) 0 (Fin.succ 0)))))))
  have hq' : ∀ y ∈ M, ∀ x ∈ M, ∀ w : Fin 0 → ZFSet.{u}, (Sat M (fun _ => T) (vecCons y (vecCons x w)) q' ↔
      (∃ c ∈ M, ∃ t ∈ M, x = pair c t ∧ T c (pair y t)) ∨
        ∀ y ∈ M, ¬ ∃ c ∈ M, ∃ t ∈ M, x = pair c t ∧ T c (pair y t)) := by
    intro y hy x hx w
    have hv := hcons (hcons (v := w) (fun i => i.elim0) hx) hy
    rw [sat_or, hq y hy x hx]
    refine or_congr Iff.rfl ?_
    simp only [Sat, sat_ex]
    refine forall₂_congr fun z hz => not_congr ?_
    refine exists_congr fun c => and_congr_right fun hc => exists_congr fun t => and_congr_right fun ht => ?_
    have h4 := hcons (hcons (hcons hv hz) hc) ht
    simp only [s_pr hM h4, s_W hM hZ h4, cons_val_zero, cons_val_succ]
  obtain ⟨b, hb, hbm⟩ := hZ.collection 0 q' ![] (fun i => i.elim0) u2 h2 (by
    intro x hx
    have hxM := hM _ h2 x hx
    by_cases h : ∃ y ∈ M, ∃ c ∈ M, ∃ t ∈ M, x = pair c t ∧ T c (pair y t)
    · obtain ⟨y, hy, h⟩ := h
      exact ⟨y, hy, (hq' y hy x hxM _).2 (Or.inl h)⟩
    · push Not at h
      refine ⟨x, hxM, (hq' x hxM x hxM _).2 (Or.inr ?_)⟩
      rintro y hy ⟨c, hc, t, ht, h3, h4⟩
      exact h y hy c hc t ht h3 h4)
  obtain ⟨w, hw, hLw, hpw⟩ := lev_cover hM hZ _ (hZ.pairing u hu b hb)
  have hwV := lev_isV hM hw hLw
  have huw : u ∈ w := isV_trans hM hw hwV hpw (by simp)
  have hbw : b ∈ w := isV_trans hM hw hwV hpw (by simp)
  refine ⟨w, hw, hLw, huw, fun c hc t ht hy => ?_⟩
  have hp := pair_lev hM hZ h1 h2 (lev_isV hM h1 hL1) (lev_isV hM h2 hL2) hu1 hu2 hc ht
  have hpM := hM _ h2 _ hp
  obtain ⟨y, hyb, h5⟩ := hbm _ hp
  rw [hq' y (hM _ hb y hyb) _ hpM] at h5
  rcases h5 with ⟨c', _, t', _, h6, h7⟩ | h5
  · obtain ⟨rfl, rfl⟩ := pair_inj.1 h6
    exact ⟨y, isV_trans hM hw hwV hbw hyb, h7⟩
  · obtain ⟨y, hy, h8⟩ := hy
    exact (h5 y hy ⟨c, hM _ hu c hc, t, hM _ hu t ht, rfl, h8⟩).elim

lemma ex_step {u : ZFSet.{u}} (hu : u ∈ M) : ∃ u' ∈ M, Step M T u' u := by
  obtain ⟨g, hg, hgg⟩ := ex_good hM hZ hu
  obtain ⟨m, ⟨hm, hmg⟩, hmin⟩ := ZFSet.mem_wf.has_min {z | z ∈ M ∧ Good M T z u} ⟨g, hg, hgg⟩
  exact ⟨m, hm, hmg, fun s hs h => hmin s ⟨hM _ hm s hs, h⟩ hs⟩

omit hZ in
lemma step_uniq {u a b : ZFSet.{u}} (ha : a ∈ M) (hb : b ∈ M) (h1 : Step M T a u) (h2 : Step M T b u) : a = b := by
  rcases isV_cmp hM ha hb (lev_isV hM ha h1.1.1) (lev_isV hM hb h2.1.1) with h | h | h
  · exact (h2.2 a h h1.1).elim
  · exact h
  · exact (h1.2 b h h2.1).elim

end

lemma num_zero : num.{u} 0 = ∅ := by simp [num]
lemma num_succ (k : ℕ) : num.{u} (k + 1) = insert (num k) (num k) := by
  simp only [num, Nat.cast_add, Nat.cast_one]
  exact Ordinal.toZFSet_add_one _
lemma num_inj {a b : ℕ} (h : num.{u} a = num b) : a = b := by
  have := Ordinal.toZFSet_injective h
  exact_mod_cast this
lemma mem_om {x : ZFSet.{u}} : x ∈ Ordinal.omega0.toZFSet ↔ ∃ k : ℕ, x = num k := by
  rw [Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 ha
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, Ordinal.natCast_lt_omega0 k, rfl⟩
lemma sc_inj {a b : ZFSet.{u}} (h : insert a a = (insert b b : ZFSet.{u})) : a = b := by
  have h1 : a ∈ (insert b b : ZFSet.{u}) := h ▸ (by simp)
  have h2 : b ∈ (insert a a : ZFSet.{u}) := h ▸ (by simp)
  rw [ZFSet.mem_insert_iff] at h1 h2
  rcases h1 with h1 | h1
  · exact h1
  · rcases h2 with h2 | h2
    · exact h2.symm
    · exact (ZFSet.mem_asymm h1 h2).elim

section
variable {M : Set ZFSet.{u}} {T : ZFSet.{u} → ZFSet.{u} → Prop}
variable (hM : Trans M) (hZ : ZFC (r := Unit) M fun _ => T)
include hM hZ

/-- The sequence of steps from w0 exists in M. -/
lemma ex_seq {w0 : ZFSet.{u}} (h0 : w0 ∈ M) : ∃ w : ℕ → ZFSet.{u}, w 0 = w0 ∧ (∀ k, w k ∈ M) ∧
    (∀ k, Step M T (w (k + 1)) (w k)) ∧ ∃ W ∈ M, ∀ y, y ∈ W ↔ ∃ k, y = w k := by
  have hst : ∀ a : M, ∃ b : M, Step M T b a := fun a => by
    obtain ⟨b, hb, h⟩ := ex_step hM hZ a.2
    exact ⟨⟨b, hb⟩, h⟩
  choose g hg using hst
  obtain ⟨w, hw0, hwM, hws⟩ : ∃ w : ℕ → ZFSet.{u}, w 0 = w0 ∧ (∀ k, w k ∈ M) ∧
      ∀ k, Step M T (w (k + 1)) (w k) := by
    refine ⟨fun k => (g^[k] ⟨w0, h0⟩ : M), rfl, fun k => Subtype.prop _, fun k => ?_⟩
    simp only [Function.iterate_succ_apply']
    exact hg _
  refine ⟨w, hw0, hwM, hws, ?_⟩
  have hO := hZ.infinity
  have hnum : ∀ k, num k ∈ M := fun k => hM _ hO _ (mem_om.2 ⟨k, rfl⟩)
  have he : (∅ : ZFSet.{u}) ∈ M := by rw [← num_zero]; exact hnum 0
  have huniq : ∀ f ∈ M, Ch M T f ∅ w0 → ∀ k : ℕ, ∀ x, pair (num k) x ∈ f → x = w k := by
    intro f hf hc k
    have hx : ∀ k, ∀ x, pair (num k) x ∈ f → x ∈ M := by
      intro k x hx
      have h1 := hM _ hf _ hx
      exact hM _ (hM _ h1 {num k, x} (by simp [pair])) x (by simp)
    induction k with
    | zero =>
      intro x hxf
      rcases hc _ (hnum 0) x (hx _ x hxf) hxf with h | ⟨j, _, _, _, _, h, _⟩
      · rw [h.2, hw0]
      · rw [num_zero] at h
        exact (ZFSet.notMem_empty j (h ▸ (by simp))).elim
    | succ k ih =>
      intro x hxf
      have hxM := hx _ x hxf
      rcases hc _ (hnum _) x hxM hxf with h | ⟨j, _, u', _, h1, h2, h3⟩
      · rw [num_succ] at h
        exact (ZFSet.notMem_empty (num k) (h.1 ▸ (by simp))).elim
      · rw [num_succ] at h2
        obtain rfl := sc_inj h2
        rw [ih u' h1] at h3
        exact step_uniq hM hxM (hwM _) h3 (hws k)
  have hex : ∀ k : ℕ, Reach M T (w k) (num k) ∅ w0 := by
    intro k
    induction k with
    | zero =>
      refine ⟨{pair (num 0) (w 0)}, sing_mem hM hZ (pair_mem hM hZ (hnum 0) (hwM 0)), ?_, by simp⟩
      intro k _ x _ h
      rw [ZFSet.mem_singleton, pair_inj] at h
      exact Or.inl ⟨h.1.trans num_zero, h.2.trans hw0⟩
    | succ k ih =>
      obtain ⟨f, hf, hc, hkf⟩ := ih
      refine ⟨insert (pair (num (k + 1)) (w (k + 1))) f,
        ins_mem hM hZ (pair_mem hM hZ (hnum _) (hwM _)) hf, ?_, by simp⟩
      intro j hj x hx h
      rw [ZFSet.mem_insert_iff] at h
      rcases h with h | h
      · obtain ⟨rfl, rfl⟩ := pair_inj.1 h
        exact Or.inr ⟨num k, hnum k, w k, hwM k, ZFSet.mem_insert_iff.2 (Or.inr hkf), num_succ k, hws k⟩
      · rcases hc j hj x hx h with h | ⟨i, hi, u', hu', h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨i, hi, u', hu', ZFSet.mem_insert_iff.2 (Or.inr h1), h2⟩
  have hre : ∀ k x, Reach M T x (num k) ∅ w0 ↔ x = w k := by
    intro k x
    constructor
    · rintro ⟨f, hf, hc, h⟩; exact huniq f hf hc k x h
    · rintro rfl; exact hex k
  have hp : ∀ i, (![∅, w0] : Fin 2 → ZFSet.{u}) i ∈ M := by
    intro i; fin_cases i
    · exact he
    · exact h0
  have hsat : ∀ k x, x ∈ M → (Sat M (fun _ => T) (vecCons x (vecCons (num k) ![∅, w0]))
      (fRe 0 (Fin.succ 0) (Fin.succ (Fin.succ 0)) (Fin.succ (Fin.succ (Fin.succ 0)))) ↔ x = w k) := by
    intro k x hx
    rw [s_re hM hZ (hcons (hcons hp (hnum k)) hx), ← hre k x]
    simp only [cons_val_zero, cons_val_succ]
  obtain ⟨B, hB, hBm⟩ := hZ.collection 2 _ ![∅, w0] hp _ hO (by
    intro x hx
    obtain ⟨k, rfl⟩ := mem_om.1 hx
    exact ⟨w k, hwM k, (hsat k _ (hwM k)).2 rfl⟩)
  have hp3 : ∀ i, (![Ordinal.omega0.toZFSet, ∅, w0] : Fin 3 → ZFSet.{u}) i ∈ M := hcons hp hO
  obtain ⟨W, hW, hWm⟩ := hZ.separation 3 (bex (Fin.succ 0) (fRe (Fin.succ 0) 0
    (Fin.succ (Fin.succ (Fin.succ 0))) (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))))
    ![Ordinal.omega0.toZFSet, ∅, w0] hp3 B hB
  refine ⟨W, hW, fun y => ?_⟩
  rw [hWm]
  constructor
  · rintro ⟨hy, h⟩
    have hyM := hM _ hB y hy
    have h1 := hcons hp3 hyM
    rw [sat_bex hM (h1 _)] at h
    obtain ⟨x, hx, h⟩ := h
    obtain ⟨k, rfl⟩ := mem_om.1 hx
    rw [s_re hM hZ (hcons h1 (hnum k))] at h
    exact ⟨k, (hre k y).1 h⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨y, hy, h⟩ := hBm _ (mem_om.2 ⟨k, rfl⟩)
    obtain rfl := (hsat k y (hM _ hB y hy)).1 h
    have h1 := hcons hp3 (hwM k)
    refine ⟨hy, ?_⟩
    rw [sat_bex hM (h1 _)]
    refine ⟨num k, mem_om.2 ⟨k, rfl⟩, ?_⟩
    rw [s_re hM hZ (hcons h1 (hnum k))]
    exact (hre k _).2 rfl

end

/-! ### Codes -/

lemma gn_inj : ∀ {n : ℕ} (p q : Fm Empty n), gn p = gn q → p = q := by
  intro n p
  have hc : ∀ {a b : ℕ}, 5 * a = 5 * b → a = b := fun h => by omega
  induction p with
  | mem i j =>
    intro q h
    cases q <;> simp only [gn] at h <;> first | omega | skip
    · have h := Nat.pair_eq_pair.1 (hc h)
      rw [Fin.ext h.1, Fin.ext h.2]
    · rename_i a _ _; exact a.elim
  | eq i j =>
    intro q h
    cases q <;> simp only [gn] at h <;> first | omega | skip
    · have h := Nat.pair_eq_pair.1 (hc (Nat.add_right_cancel h))
      rw [Fin.ext h.1, Fin.ext h.2]
    · rename_i a _ _; exact a.elim
  | ext a => exact a.elim
  | neg p ih =>
    intro q h
    cases q <;> simp only [gn] at h <;> first | omega | skip
    · rename_i a _ _; exact a.elim
    · rw [ih _ (hc (Nat.add_right_cancel h))]
  | and p q ih1 ih2 =>
    intro q h
    cases q <;> simp only [gn] at h <;> first | omega | skip
    · rename_i a _ _; exact a.elim
    · have h := Nat.pair_eq_pair.1 (hc (Nat.add_right_cancel h))
      rw [ih1 _ h.1, ih2 _ h.2]
  | all p ih =>
    intro q h
    cases q <;> simp only [gn] at h <;> first | omega | skip
    · rename_i a _ _; exact a.elim
    · rw [ih _ (hc (Nat.add_right_cancel h))]

lemma tup_inj : ∀ {n : ℕ} (v w : Fin n → ZFSet.{u}), tup v = tup w → v = w
  | 0, v, w, _ => funext fun i => i.elim0
  | n + 1, v, w, h => by
    simp only [tup] at h
    obtain ⟨h1, h2⟩ := pair_inj.1 h
    have h3 := tup_inj _ _ h2
    funext i
    refine Fin.cases h1 (fun i => ?_) i
    exact congrFun h3 i

lemma truth_iff {M : Set ZFSet.{u}} {n : ℕ} {p : Fm Empty n} {v : Fin n → ZFSet.{u}} (hv : ∀ i, v i ∈ M) :
    Truth M (num (Nat.pair n (gn p))) (tup v) ↔ Sat M none v p := by
  constructor
  · rintro ⟨m, q, w, _, h1, h2, h3⟩
    obtain ⟨rfl, h4⟩ := Nat.pair_eq_pair.1 (num_inj h1)
    obtain rfl := gn_inj _ _ h4
    obtain rfl := tup_inj _ _ h2
    exact h3
  · intro h
    exact ⟨n, p, v, hv, rfl, rfl, h⟩

/-! ### Elementary submodels inside M -/

lemma vec_bound {w : ℕ → ZFSet.{u}} (hmono : ∀ k m, k ≤ m → w k ⊆ w m) {n : ℕ} {v : Fin n → ZFSet.{u}}
    (hv : ∀ i, ∃ k, v i ∈ w k) : ∃ m, ∀ i, v i ∈ w m := by
  choose f hf using hv
  exact ⟨Finset.univ.sup f, fun i => hmono _ _ (Finset.le_sup (Finset.mem_univ i)) (hf i)⟩

lemma reflect {M : Set ZFSet.{u}} (hK : KT M) {x : ZFSet.{u}} (hx : x ∈ M) : ∃ N ∈ M, x ∈ N ∧ CTM (cl N) ∧
    ∀ (n : ℕ) (p : Fm Empty n) (v : Fin n → ZFSet.{u}), (∀ i, v i ∈ N) →
      (Sat (cl N) none v p ↔ Sat M none v p) := by
  obtain ⟨⟨hcount, hM, hZ0⟩, hZ⟩ := hK
  have hO := hZ.infinity
  obtain ⟨w0, h0, hL0, hp0⟩ := lev_cover hM hZ _ (hZ.pairing x hx _ hO)
  have hV0 := lev_isV hM h0 hL0
  have hx0 : x ∈ w0 := isV_trans hM h0 hV0 hp0 (by simp)
  have hO0 : Ordinal.omega0.toZFSet ∈ w0 := isV_trans hM h0 hV0 hp0 (by simp)
  obtain ⟨w, hw0, hwM, hws, W, hW, hWm⟩ := ex_seq hM hZ h0
  have hV : ∀ k, IsV M (w k) := by
    intro k
    cases k with
    | zero => rw [hw0]; exact hV0
    | succ k => exact lev_isV hM (hwM _) (hws k).1.1
  have hsucc : ∀ k, w k ∈ w (k + 1) := fun k => (hws k).1.2.1
  have hmono : ∀ k m, k ≤ m → w k ⊆ w m := by
    intro k m h
    induction m, h using Nat.le_induction with
    | base => exact fun z hz => hz
    | succ m _ ih => exact fun z hz => isV_trans hM (hwM _) (hV _) (hsucc m) (ih hz)
  have hdown : ∀ k, ∀ z ∈ M, rank z ≤ rank (w k) → z ∈ w (k + 1) := fun k z hz h =>
    (hV _ z hz).2 (h.trans_lt (rank_lt_of_mem (hsucc k)))
  have hN : ∀ y, y ∈ (⋃₀ W : ZFSet.{u}) ↔ ∃ k, y ∈ w k := by
    intro y
    rw [ZFSet.mem_sUnion]
    constructor
    · rintro ⟨z, hz, hy⟩
      obtain ⟨k, rfl⟩ := (hWm z).1 hz
      exact ⟨k, hy⟩
    · rintro ⟨k, hk⟩
      exact ⟨w k, (hWm _).2 ⟨k, rfl⟩, hk⟩
  have hNM : (⋃₀ W : ZFSet.{u}) ∈ M := hZ.union _ hW
  generalize (⋃₀ W : ZFSet.{u}) = N at hN hNM
  have hsub : ∀ y ∈ N, y ∈ M := hM _ hNM
  have hNt : Trans (cl N) := by
    intro y hy z hz
    obtain ⟨k, hk⟩ := (hN y).1 hy
    exact (hN z).2 ⟨k, isV_trans hM (hwM k) (hV k) hk hz⟩
  have hO' : ∀ k, Ordinal.omega0.toZFSet ∈ w k := fun k => hmono 0 k (Nat.zero_le k) (hw0 ▸ hO0)
  have hnum : ∀ j k, num j ∈ w k := fun j k =>
    isV_trans hM (hwM k) (hV k) (hO' k) (mem_om.2 ⟨j, rfl⟩)
  have hpair : ∀ k, ∀ c ∈ w k, ∀ t ∈ w k, pair c t ∈ w (k + 2) := fun k c hc t ht =>
    pair_lev hM hZ (hwM (k + 1)) (hwM (k + 2)) (hV _) (hV _) (hsucc k) (hsucc (k + 1)) hc ht
  have htup : ∀ n m : ℕ, ∃ k, ∀ v : Fin n → ZFSet.{u}, (∀ i, v i ∈ w m) → tup v ∈ w k := by
    intro n m
    induction n with
    | zero => exact ⟨0, fun v _ => by simpa only [tup, num_zero] using hnum 0 0⟩
    | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨max m k + 2, fun v hv => ?_⟩
      exact hpair _ _ (hmono _ _ (le_max_left _ _) (hv 0)) _
        (hmono _ _ (le_max_right _ _) (hk (vecTail v) fun i => hv i.succ))
  have hwit : ∀ (n m : ℕ) (p : Fm Empty (n + 1)), ∃ k, ∀ v : Fin n → ZFSet.{u}, (∀ i, v i ∈ w m) →
      (∃ y ∈ M, Sat M none (vecCons y v) p) → ∃ y ∈ w k, Sat M none (vecCons y v) p := by
    intro n m p
    obtain ⟨k, hk⟩ := htup n m
    refine ⟨k + 1, fun v hv hy => ?_⟩
    have hvM : ∀ i, v i ∈ M := fun i => hM _ (hwM m) _ (hv i)
    have key : ∀ y ∈ M, (Truth M (num (Nat.pair (n + 1) (gn p))) (pair y (tup v)) ↔
        Sat M none (vecCons y v) p) := fun y hy => truth_iff (v := vecCons y v) (hcons hvM hy)
    obtain ⟨y, hy, h⟩ := hy
    obtain ⟨z, hz, h'⟩ := (hws k).1.2.2 _ (hnum _ k) _ (hk v hv) ⟨y, hy, (key y hy).2 h⟩
    exact ⟨z, hz, (key z (hM _ (hwM _) z hz)).1 h'⟩
  have hel : ∀ (n : ℕ) (p : Fm Empty n) (v : Fin n → ZFSet.{u}), (∀ i, v i ∈ N) →
      (Sat (cl N) none v p ↔ Sat M none v p) := by
    intro n p
    induction p with
    | mem i j => intro v _; exact Iff.rfl
    | eq i j => intro v _; exact Iff.rfl
    | ext a => exact a.elim
    | neg p ih => intro v hv; exact not_congr (ih v hv)
    | and p q ih1 ih2 => intro v hv; exact and_congr (ih1 v hv) (ih2 v hv)
    | @all n p ih =>
      intro v hv
      constructor
      · intro h
        by_contra hc
        simp only [Sat] at hc
        push Not at hc
        obtain ⟨m, hm⟩ := vec_bound hmono fun i => (hN _).1 (hv i)
        obtain ⟨k, hk⟩ := hwit n m (.neg p)
        obtain ⟨y, hy, h1⟩ := hk v hm hc
        have hyN := (hN y).2 ⟨k, hy⟩
        exact h1 ((ih _ (hcons (M := cl N) hv hyN)).1 (h y hyN))
      · intro h y hy
        exact (ih _ (hcons (M := cl N) hv hy)).2 (h y (hsub y hy))
  refine ⟨N, hNM, (hN x).2 ⟨0, hw0 ▸ hx0⟩, ⟨hcount.mono hsub, hNt, ?_⟩, hel⟩
  constructor
  · intro y hy z hz
    obtain ⟨m, hm⟩ := vec_bound hmono (v := ![y, z]) (fun i => by
      fin_cases i
      · exact (hN _).1 hy
      · exact (hN _).1 hz)
    refine (hN _).2 ⟨m + 1, hdown m _ (hZ.pairing y (hsub y hy) z (hsub z hz)) (rank_mono ?_)⟩
    intro t ht
    rcases ZFSet.mem_pair.1 ht with rfl | rfl
    · exact hm 0
    · exact hm 1
  · intro y hy
    obtain ⟨k, hk⟩ := (hN y).1 hy
    exact (hN _).2 ⟨k + 1, hdown k _ (hZ.union y (hsub y hy)) ((rank_sUnion_le y).trans (rank_lt_of_mem hk).le)⟩
  · intro y hy
    obtain ⟨k, hk⟩ := (hN y).1 hy
    obtain ⟨p, hp, hpm⟩ := hZ.power y (hsub y hy)
    refine ⟨p, (hN p).2 ⟨k + 1, hdown k p hp ?_⟩, fun z hz => hpm z (hsub z hz)⟩
    rw [rank_le_iff]
    intro z hz
    exact (rank_mono ((hpm z (hM _ hp z hz)).1 hz)).trans_lt (rank_lt_of_mem hk)
  · exact (hN _).2 ⟨0, hO' 0⟩
  · intro y hy h1 h2
    obtain ⟨k, hk⟩ := (hN y).1 hy
    have hyM := hsub y hy
    obtain ⟨c, hc, hcm⟩ := hZ.choice y hyM h1 h2
    have hUM := hZ.union y hyM
    obtain ⟨d, hd, hdm⟩ := hZ0.separation 1 (.mem 0 (Fin.succ 0)) ![c] (by simpa using hc) _ hUM
    have hdm : ∀ z, z ∈ d ↔ z ∈ (⋃₀ y : ZFSet.{u}) ∧ z ∈ c := fun z => by rw [hdm]; simp [Sat]
    refine ⟨d, (hN d).2 ⟨k + 1, hdown k d hd ?_⟩, fun t ht => ?_⟩
    · exact (rank_mono fun z hz => ((hdm z).1 hz).1).trans
        ((rank_sUnion_le y).trans (rank_lt_of_mem hk).le)
    · obtain ⟨z, hz, hzc, hu⟩ := hcm t ht
      exact ⟨z, hz, (hdm z).2 ⟨ZFSet.mem_sUnion.2 ⟨t, ht, hz⟩, hzc⟩, fun s hs hsd => hu s hs ((hdm s).1 hsd).2⟩
  · intro n p v hv a ha
    obtain ⟨k, hk⟩ := (hN a).1 ha
    obtain ⟨b, hb, hbm⟩ := hZ0.separation n p v (fun i => hsub _ (hv i)) a (hsub a ha)
    refine ⟨b, (hN b).2 ⟨k + 1, hdown k b hb ?_⟩, fun y => ?_⟩
    · exact (rank_mono fun z hz => ((hbm z).1 hz).1).trans (rank_lt_of_mem hk).le
    · rw [hbm]
      refine and_congr_right fun hy => (hel _ p _ (hcons (M := cl N) hv ?_)).symm
      exact hNt a ha y hy
  · intro n p v hv a ha h
    obtain ⟨m, hm⟩ := vec_bound hmono fun i => (hN _).1 (hv i)
    obtain ⟨j, hj⟩ := (hN a).1 ha
    obtain ⟨k, hk⟩ := hwit (n + 1) (max m j) p
    refine ⟨w k, (hN _).2 ⟨k + 1, hsucc k⟩, fun x hx => ?_⟩
    have hxN : x ∈ N := hNt a ha x hx
    have hxv := hcons (M := cl N) hv hxN
    obtain ⟨y, hy, h1⟩ := h x hx
    obtain ⟨z, hz, h2⟩ := hk (vecCons x v) (hcons (M := cl (w (max m j)))
      (fun i => hmono _ _ (le_max_left _ _) (hm i))
      (hmono _ _ (le_max_right _ _) (isV_trans hM (hwM j) (hV j) hj hx)))
      ⟨y, hsub y hy, (hel _ p _ (hcons (M := cl N) hxv hy)).1 h1⟩
    exact ⟨z, hz, (hel _ p _ (hcons (M := cl N) hxv ((hN z).2 ⟨k, hz⟩))).2 h2⟩

/-- A transitive element of M has smaller height than M. -/
lemma ord_out {M : Set ZFSet.{u}} (h : CTM M) {N : ZFSet.{u}} (hN : N ∈ M) (hNt : Trans (cl N)) :
    ∃ o : Ordinal.{u}, o.toZFSet ∈ M ∧ o.toZFSet ∉ N := by
  obtain ⟨_, hM, hZ⟩ := h
  let q : Fm Empty 1 := .and (ball 0 (fSub 0 (Fin.succ 0))) (ball 0 (ball 0 (fSub 0 (Fin.succ 0))))
  obtain ⟨b, hb, hbm⟩ := hZ.separation 0 q ![] (fun i => i.elim0) N hN
  have hbm : ∀ y, y ∈ b ↔ y ∈ N ∧ y.IsOrdinal := by
    intro y
    rw [hbm, ZFSet.isOrdinal_iff_forall_mem_isTransitive]
    refine and_congr_right fun hy => ?_
    have h1 := hcons (v := (![] : Fin 0 → ZFSet.{u})) (fun i => i.elim0) (hM _ hN y hy)
    simp only [q, Sat, sat_ball hM (h1 _)]
    refine and_congr (forall₂_congr fun z hz => ?_) (forall₂_congr fun z hz => ?_)
    · rw [s_sub hM (hcons h1 (hM _ (h1 0) z hz))]; simp only [cons_val_zero, cons_val_succ]
    · have h2 := hcons h1 (hM _ (h1 0) z hz)
      rw [sat_ball hM (h2 _)]
      refine forall₂_congr fun t ht => ?_
      rw [s_sub hM (hcons h2 (hM _ (h2 0) t ht))]; simp only [cons_val_zero, cons_val_succ]
  have hbo : b.IsOrdinal := by
    rw [ZFSet.isOrdinal_iff_forall_mem_isOrdinal]
    refine ⟨fun y hy z hz => ?_, fun y hy => ((hbm y).1 hy).2⟩
    obtain ⟨h1, h2⟩ := (hbm y).1 hy
    exact (hbm z).2 ⟨hNt y h1 z hz, h2.mem hz⟩
  refine ⟨b.rank, ?_, ?_⟩ <;> rw [hbo.toZFSet_rank_eq]
  · exact hb
  · exact fun h => ZFSet.mem_irrefl b ((hbm b).2 ⟨h, hbo⟩)

/-- The step common to both classes. -/
lemma imh_weird {K : Set ZFSet.{u} → Prop} (hKC : ∀ A, K A → CTM A) {q : Fm Empty 0} (hq : BDFor K q)
    {M : Set ZFSet.{u}} (h : IMH K M) : ∃ r, Weird K M r := by
  obtain ⟨A, hA, hMA, hAq⟩ := hq.1 M h.1
  obtain ⟨B, hB, hBM, hBq⟩ := h.2 q A hA hAq ⟨A, hKC A hA, ⟨fun _ h => h, fun _ h => h⟩, hMA⟩
  obtain ⟨r, hr, hr1, hr2⟩ := hq.2 B hB hBq
  exact ⟨r, hBM.1 hr, hr1, fun N hN hNK o ho => hr2 N hN hNK o (hBM.2 o ho)⟩

lemma weird_out {K : Set ZFSet.{u} → Prop} (hKC : ∀ A, K A → CTM A) {M : Set ZFSet.{u}} (hM : CTM M)
    {r : ZFSet.{u}} (h : Weird K M r) : ∀ N ∈ M, r ∈ N → ¬ K (cl N) := by
  intro N hN hr hK
  obtain ⟨o, h1, h2⟩ := ord_out hM hN (hKC _ hK).2.1
  exact h2 (h.2.2 N hr hK o h1)

theorem main :
    (∀ M : Set ZFSet.{u}, KT M →
      (∀ x ∈ M, ∃ N ∈ M, x ∈ N ∧ CTM (cl N) ∧
        ∀ (n : ℕ) (p : Fm Empty n) (v : Fin n → ZFSet.{u}), (∀ i, v i ∈ N) →
          (Sat (cl N) none v p ↔ Sat M none v p)) ∧
      ¬ ∃ r, Weird CTM M r) ∧
    (∀ q : Fm Empty 0, BDFor.{u} CTM q →
      (∀ A : Set ZFSet.{u}, KT A → ¬ Sat A none ![] q) ∧
      ∀ M : Set ZFSet.{u}, IMH CTM M →
        (∃ r ∈ M, r ⊆ Ordinal.omega0.toZFSet ∧ ∀ N ∈ M, r ∈ N → ¬ CTM (cl N)) ∧ ¬ KT M ∧ ¬ IMH KT M) ∧
    (∀ q : Fm Empty 0, BDFor.{u} KT q → ∀ M : Set ZFSet.{u}, IMH KT M →
      ∃ r ∈ M, r ⊆ Ordinal.omega0.toZFSet ∧ ∀ N ∈ M, r ∈ N → ¬ KT (cl N)) := by
  have h1 : ∀ M : Set ZFSet.{u}, KT M → ¬ ∃ r, Weird CTM M r := by
    rintro M hK ⟨r, hr⟩
    obtain ⟨N, hN, hrN, hc, _⟩ := reflect hK hr.1
    exact weird_out (fun _ h => h) hK.1 hr N hN hrN hc
  refine ⟨fun M hK => ⟨fun x hx => reflect hK hx, h1 M hK⟩, fun q hq => ⟨fun A hA hAq => ?_, fun M hM => ?_⟩,
    fun q hq M hM => ?_⟩
  · exact h1 A hA (hq.2 A hA.1 hAq)
  · obtain ⟨r, hr⟩ := imh_weird (fun _ h => h) hq hM
    have h2 : ¬ KT M := fun hK => h1 M hK ⟨r, hr⟩
    exact ⟨⟨r, hr.1, hr.2.1, weird_out (fun _ h => h) hM.1 hr⟩, h2, fun h => h2 h.1⟩
  · obtain ⟨r, hr⟩ := imh_weird (fun _ h => h.1) hq hM
    exact ⟨r, hr.1, hr.2.1, weird_out (fun _ h => h.1) hM.1.1 hr⟩

end OMA.P_mo_410355

theorem OMA.solution : type_of% @OMA.S_mo_410355.main := by
  exact OMA.P_mo_410355.main
