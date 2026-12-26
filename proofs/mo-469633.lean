import OMAStatements.S_mo_469633
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_469633

abbrev V := ℕ → ZFSet.{0}
def im (p q : Fm) : Fm := .neg (.and p (.neg q))
def bi (p q : Fm) : Fm := .and (im p q) (im q p)
def dj (p q : Fm) : Fm := .neg (.and (.neg p) (.neg q))
def ex (p : Fm) : Fm := .neg (.all (.neg p))

variable {M : Set ZFSet.{0}}

theorem s_im (p q : Fm) (v : V) : Sat M (im p q) v ↔ (Sat M p v → Sat M q v) := by
  simp [im, Sat]
theorem s_bi (p q : Fm) (v : V) : Sat M (bi p q) v ↔ (Sat M p v ↔ Sat M q v) := by
  simp only [bi, Sat, s_im]; tauto
theorem s_dj (p q : Fm) (v : V) : Sat M (dj p q) v ↔ (Sat M p v ∨ Sat M q v) := by
  simp only [dj, Sat]; tauto
theorem s_ex (p : Fm) (v : V) : Sat M (ex p) v ↔ ∃ x ∈ M, Sat M p (cons x v) := by
  simp [ex, Sat]

theorem cM {x : ZFSet.{0}} {v : V} (hx : x ∈ M) (hv : ∀ n, v n ∈ M) : ∀ n, cons x v n ∈ M := by
  intro n; cases n
  · exact hx
  · exact hv _

/-- p = {x, y} -/
def UP (p x y : ℕ) : Fm := .all (bi (.mem 0 (p+1)) (dj (.eq 0 (x+1)) (.eq 0 (y+1))))
/-- p = x ∪ {x} -/
def SU (p x : ℕ) : Fm := .all (bi (.mem 0 (p+1)) (dj (.mem 0 (x+1)) (.eq 0 (x+1))))
/-- z = (x, y) -/
def OP (z x y : ℕ) : Fm :=
  ex (ex (.and (UP 1 (x+2) (x+2)) (.and (UP 0 (x+2) (y+2)) (UP (z+2) 1 0))))

theorem s_UP (hM : Dom M) (p x y : ℕ) (v : V) (hv : ∀ n, v n ∈ M) :
    Sat M (UP p x y) v ↔ v p = {v x, v y} := by
  simp only [UP, Sat, s_bi, s_dj, cons]
  constructor
  · intro h
    ext z
    rw [ZFSet.mem_pair]
    constructor
    · intro hz; exact (h z (hM.trans _ (hv p) _ hz)).1 hz
    · intro hz
      refine (h z ?_).2 hz
      rcases hz with rfl | rfl <;> exact hv _
  · intro h z _
    rw [h, ZFSet.mem_pair]

theorem s_SU (hM : Dom M) (p x : ℕ) (v : V) (hv : ∀ n, v n ∈ M) :
    Sat M (SU p x) v ↔ ∀ z, z ∈ v p ↔ (z ∈ v x ∨ z = v x) := by
  simp only [SU, Sat, s_bi, s_dj, cons]
  constructor
  · intro h z
    constructor
    · intro hz; exact (h z (hM.trans _ (hv p) _ hz)).1 hz
    · intro hz
      refine (h z ?_).2 hz
      rcases hz with hz | rfl
      · exact hM.trans _ (hv x) _ hz
      · exact hv _
  · intro h z _
    exact h z

theorem pair_eq (x y : ZFSet.{0}) : ZFSet.pair x y = {{x, x}, {x, y}} := by
  simp [ZFSet.pair]

theorem s_OP (hM : Dom M) (z x y : ℕ) (v : V) (hv : ∀ n, v n ∈ M) :
    Sat M (OP z x y) v ↔ v z = ZFSet.pair (v x) (v y) := by
  simp only [OP, s_ex, Sat]
  constructor
  · rintro ⟨a, ha, b, hb, h1, h2, h3⟩
    have hc := cM hb (cM ha hv)
    rw [s_UP hM _ _ _ _ hc] at h1 h2 h3
    simp only [cons] at h1 h2 h3
    rw [h3, h1, h2, pair_eq]
  · intro h
    have ha := hM.pair _ (hv x) _ (hv x)
    have hb := hM.pair _ (hv x) _ (hv y)
    have hc := cM hb (cM ha hv)
    refine ⟨_, ha, _, hb, ?_⟩
    rw [s_UP hM _ _ _ _ hc, s_UP hM _ _ _ _ hc, s_UP hM _ _ _ _ hc]
    exact ⟨rfl, rfl, h.trans (pair_eq _ _)⟩

theorem of_pair_mem (hM : Dom M) {x y : ZFSet.{0}} (h : ZFSet.pair x y ∈ M) : x ∈ M ∧ y ∈ M := by
  rw [pair_eq] at h
  have h2 : ({x, y} : ZFSet.{0}) ∈ M := hM.trans _ h _ (by simp)
  exact ⟨hM.trans _ h2 _ (by simp), hM.trans _ h2 _ (by simp)⟩

noncomputable def N (k : ℕ) : ZFSet.{0} := ((k : ℕ) : Ordinal.{0}).toZFSet
noncomputable abbrev W : ZFSet.{0} := Ordinal.omega0.toZFSet

theorem mem_W {x : ZFSet.{0}} : x ∈ W ↔ ∃ k, x = N k := by
  rw [Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 ha
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, Ordinal.lt_omega0.2 ⟨k, rfl⟩, rfl⟩

theorem N0 (z : ZFSet.{0}) : z ∉ N 0 := by
  rw [N, Ordinal.mem_toZFSet_iff]
  rintro ⟨a, ha, _⟩
  simp at ha

theorem NS (k : ℕ) (z : ZFSet.{0}) : z ∈ N (k+1) ↔ (z ∈ N k ∨ z = N k) := by
  have key : ∀ a : Ordinal.{0}, a < ((k+1 : ℕ) : Ordinal.{0}) ↔ (a < (k : Ordinal.{0}) ∨ a = k) := by
    intro a
    rw [Nat.cast_succ, ← Order.succ_eq_add_one, Order.lt_succ_iff, le_iff_lt_or_eq]
  simp only [N, Ordinal.mem_toZFSet_iff, key]
  constructor
  · rintro ⟨a, ha | rfl, rfl⟩
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr rfl
  · rintro (⟨a, ha, rfl⟩ | rfl)
    · exact ⟨a, Or.inl ha, rfl⟩
    · exact ⟨_, Or.inr rfl, rfl⟩

theorem NM (hM : Dom M) (k : ℕ) : N k ∈ M := hM.trans _ hM.omega _ (mem_W.2 ⟨k, rfl⟩)

theorem jcons (j : ZFSet.{0} → ZFSet.{0}) (x : ZFSet.{0}) (v : V) :
    (fun n => j (cons x v n)) = cons (j x) (fun n => j (v n)) := by
  funext n; cases n <;> rfl

variable {j : ZFSet.{0} → ZFSet.{0}}

theorem j_up (hM : Dom M) (hj : Elem M j) {x y : ZFSet.{0}} (hx : x ∈ M) (hy : y ∈ M) :
    j {x, y} = {j x, j y} := by
  have hv := cM (hM.pair _ hx _ hy) (cM hx (fun _ => hy) (v := fun _ => y))
  have h := (hj.2 (UP 0 1 2) _ hv).1 ((s_UP hM _ _ _ _ hv).2 rfl)
  exact (s_UP hM _ _ _ _ (fun n => hj.1 _ (hv n))).1 h

theorem j_pair (hM : Dom M) (hj : Elem M j) {x y : ZFSet.{0}} (hx : x ∈ M) (hy : y ∈ M) :
    j (ZFSet.pair x y) = ZFSet.pair (j x) (j y) := by
  rw [pair_eq, pair_eq, j_up hM hj (hM.pair _ hx _ hx) (hM.pair _ hx _ hy), j_up hM hj hx hx,
    j_up hM hj hx hy]

theorem j_mem (hj : Elem M j) {x y : ZFSet.{0}} (hx : x ∈ M) (hy : y ∈ M) :
    x ∈ y ↔ j x ∈ j y :=
  hj.2 (.mem 0 1) (cons x fun _ => y) (cM hx fun _ => hy)

theorem j_N (hM : Dom M) (hj : Elem M j) (k : ℕ) : j (N k) = N k := by
  induction k with
  | zero =>
    have h := (hj.2 (.all (.neg (.mem 0 1))) (fun _ => N 0) (fun _ => NM hM 0)).1
      (fun z _ => N0 z)
    ext z
    refine ⟨fun hz => ?_, fun hz => (N0 z hz).elim⟩
    exact (h z (hM.trans _ (hj.1 _ (NM hM 0)) _ hz) hz).elim
  | succ k ih =>
    have hv := cM (NM hM (k+1)) (fun _ => NM hM k) (v := fun _ => N k)
    have h := (hj.2 (SU 0 1) _ hv).1 ((s_SU hM _ _ _ hv).2 (NS k))
    have h' := (s_SU hM _ _ _ (fun n => hj.1 _ (hv n))).1 h
    simp only [cons, ih] at h'
    ext z
    rw [h' z, NS]

def OM : Fm := .all (im (.mem 0 1) (dj (.all (.neg (.mem 0 1))) (ex (.and (.mem 0 2) (SU 1 0)))))

theorem j_W (hM : Dom M) (hj : Elem M j) {x : ZFSet.{0}} (hx : x ∈ j W) : x ∈ W := by
  have h0 : Sat M OM (fun _ => W) := by
    intro x hx
    rw [s_im, s_dj, s_ex]
    intro h
    obtain ⟨k, rfl⟩ := mem_W.1 h
    cases k with
    | zero => exact Or.inl fun z _ => N0 z
    | succ k =>
      refine Or.inr ⟨N k, NM hM k, mem_W.2 ⟨k, rfl⟩, ?_⟩
      rw [s_SU hM _ _ _ (cM (NM hM k) (cM hx fun _ => hM.omega))]
      exact NS k
  have h1 := (hj.2 OM _ (fun _ => hM.omega)).1 h0
  have hw : j W ∈ M := hj.1 _ hM.omega
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    have hxM := hM.trans _ hw _ hx
    have h2 := h1 x hxM
    rw [s_im, s_dj, s_ex] at h2
    rcases h2 hx with h | ⟨y, hy, hyw, h⟩
    · refine mem_W.2 ⟨0, ?_⟩
      ext z
      exact ⟨fun hz => (h z (hM.trans _ hxM _ hz) hz).elim, fun hz => (N0 z hz).elim⟩
    · rw [s_SU hM _ _ _ (cM hy (cM hxM fun _ => hw))] at h
      simp only [cons] at h
      obtain ⟨k, rfl⟩ := mem_W.1 (ih y ((h y).2 (Or.inr rfl)) hyw)
      refine mem_W.2 ⟨k+1, ?_⟩
      ext z
      rw [h z, NS]

def SQ : Fm := .all (im (.mem 0 1) (ex (.and (.mem 0 3) (ex (OP 2 1 0)))))
def UQ : Fm := .all (.all (im (.and (ex (.and (.mem 0 3) (OP 0 4 2)))
  (ex (.and (.mem 0 3) (OP 0 4 1)))) (.eq 1 0)))

theorem s_SQ (hM : Dom M) {s w : ZFSet.{0}} (hs : s ∈ M) (hw : w ∈ M) :
    Sat M SQ (cons s fun _ => w) ↔ ∀ z ∈ s, ∃ n ∈ w, ∃ a, z = ZFSet.pair n a := by
  simp only [SQ, Sat, s_im, s_ex]
  constructor
  · intro h z hz
    have hzM := hM.trans _ hs _ hz
    obtain ⟨n, hn, hnw, a, ha, h3⟩ := h z hzM hz
    exact ⟨n, hnw, a, (s_OP hM _ _ _ _ (cM ha (cM hn (cM hzM (cM hs fun _ => hw))))).1 h3⟩
  · intro h z hzM hz
    obtain ⟨n, hnw, a, rfl⟩ := h z hz
    obtain ⟨hn, ha⟩ := of_pair_mem hM hzM
    exact ⟨n, hn, hnw, a, ha,
      (s_OP hM _ _ _ _ (cM ha (cM hn (cM hzM (cM hs fun _ => hw))))).2 rfl⟩

theorem s_UQ (hM : Dom M) {s n : ZFSet.{0}} (hs : s ∈ M) (hn : n ∈ M) :
    Sat M UQ (cons s fun _ => n) ↔
      ∀ a b, ZFSet.pair n a ∈ s → ZFSet.pair n b ∈ s → a = b := by
  simp only [UQ, Sat, s_im, s_ex]
  constructor
  · intro h a b h1 h2
    have h1M := hM.trans _ hs _ h1
    have h2M := hM.trans _ hs _ h2
    have ha := (of_pair_mem hM h1M).2
    have hb := (of_pair_mem hM h2M).2
    exact h a ha b hb ⟨⟨_, h1M, h1, (s_OP hM _ _ _ _
      (cM h1M (cM hb (cM ha (cM hs fun _ => hn))))).2 rfl⟩, ⟨_, h2M, h2, (s_OP hM _ _ _ _
      (cM h2M (cM hb (cM ha (cM hs fun _ => hn))))).2 rfl⟩⟩
  · rintro h a ha b hb ⟨⟨u, hu, hus, h1⟩, ⟨t, ht, hts, h2⟩⟩
    have h1 := (s_OP hM _ _ _ _ (cM hu (cM hb (cM ha (cM hs fun _ => hn))))).1 h1
    have h2 := (s_OP hM _ _ _ _ (cM ht (cM hb (cM ha (cM hs fun _ => hn))))).1 h2
    simp only [cons] at h1 h2 hus hts
    subst h1 h2
    exact h a b hus hts

theorem j_seq (hM : Dom M) (hj : Elem M j) {F : Set ZFSet.{0}} {s : ZFSet.{0}} (hs : s ∈ M)
    (h : Seq F s) (z : ZFSet.{0}) :
    z ∈ j s ↔ ∃ n a, ZFSet.pair n a ∈ s ∧ z = ZFSet.pair n (j a) := by
  have fwd : ∀ n a, ZFSet.pair n a ∈ s → ZFSet.pair n (j a) ∈ j s := by
    intro n a hna
    have hp := hM.trans _ hs _ hna
    obtain ⟨hn, ha⟩ := of_pair_mem hM hp
    have := (j_mem hj hp hs).1 hna
    rw [j_pair hM hj hn ha] at this
    obtain ⟨m, hm, b, _, e⟩ := h.1 _ hna
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective e
    obtain ⟨k, rfl⟩ := mem_W.1 hm
    rwa [j_N hM hj] at this
  constructor
  · intro hz
    have h1 := (hj.2 SQ _ (cM hs fun _ => hM.omega)).1 ((s_SQ hM hs hM.omega).2
      (fun z hz => by obtain ⟨n, hn, a, _, e⟩ := h.1 z hz; exact ⟨n, hn, a, e⟩))
    rw [jcons, s_SQ hM (hj.1 _ hs) (hj.1 _ hM.omega)] at h1
    obtain ⟨n, hn, b, rfl⟩ := h1 z hz
    have hn := j_W hM hj hn
    obtain ⟨a, ha, hu⟩ := h.2 n hn
    have hnM := hM.trans _ hM.omega _ hn
    have h2 := (hj.2 UQ _ (cM hs fun _ => hnM)).1 ((s_UQ hM hs hnM).2
      (fun a b ha hb => (hu a ha).trans (hu b hb).symm))
    obtain ⟨k, rfl⟩ := mem_W.1 hn
    rw [jcons, s_UQ hM (hj.1 _ hs) (hj.1 _ hnM), j_N hM hj] at h2
    exact ⟨_, a, ha, by rw [h2 _ _ hz (fwd _ _ ha)]⟩
  · rintro ⟨n, a, hna, rfl⟩
    exact fwd n a hna

def lift (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => f n + 1

def ren : (ℕ → ℕ) → Fm → Fm
  | f, .mem a b => .mem (f a) (f b)
  | f, .eq a b => .eq (f a) (f b)
  | f, .neg p => .neg (ren f p)
  | f, .and p q => .and (ren f p) (ren f q)
  | f, .all p => .all (ren (lift f) p)

theorem s_ren (p : Fm) : ∀ (f : ℕ → ℕ) (v : V), Sat M (ren f p) v ↔ Sat M p (fun n => v (f n)) := by
  induction p with
  | mem a b => intro f v; rfl
  | eq a b => intro f v; rfl
  | neg p ih => intro f v; simp only [ren, Sat, ih]
  | and p q ih1 ih2 => intro f v; simp only [ren, Sat, ih1, ih2]
  | all p ih =>
    intro f v
    simp only [ren, Sat, ih]
    refine forall_congr' fun x => forall_congr' fun _ => ?_
    have : (fun n => cons x v (lift f n)) = cons x (fun n => v (f n)) := by
      funext n; cases n <;> rfl
    rw [this]

def g : ℕ → ℕ
  | 0 => 0
  | _ + 1 => 2

theorem s_def (p : Fm) (s x : ZFSet.{0}) :
    Sat M (.all (bi (ren g p) (.eq 0 1))) (cons x fun _ => s) ↔
      ∀ y ∈ M, (Sat M p (cons y fun _ => s) ↔ y = x) := by
  simp only [Sat, s_bi, s_ren]
  refine forall_congr' fun y => forall_congr' fun _ => ?_
  have : (fun n => cons y (cons x fun _ => s) (g n)) = cons y (fun _ => s) := by
    funext n; cases n <;> rfl
  rw [this]
  rfl

theorem j_def (hj : Elem M j) {p : Fm} {s x : ZFSet.{0}} (hs : s ∈ M) (h : Defines M p s x) :
    Defines M p (j s) (j x) := by
  refine ⟨hj.1 _ h.1, ?_⟩
  have := (hj.2 _ _ (cM h.1 fun _ => hs)).1 ((s_def p s x).2 h.2)
  rwa [jcons, s_def] at this

theorem def_uniq {p : Fm} {s x y : ZFSet.{0}} (h : Defines M p s x) (h' : Defines M p s y) :
    x = y := (h'.2 x h.1).1 ((h.2 x h.1).2 rfl)

theorem part1 (hM : Dom M) (hV : VHod M) {k : ZFSet.{0} → ZFSet.{0}} (hj : Elem M j)
    (hk : Elem M k) (H : ∀ a ∈ M, IsOrd a → j a = k a) : ∀ x ∈ M, j x = k x := by
  intro x hx
  obtain ⟨s, hs, hS, p, hp⟩ := hV x hx
  have e : j s = k s := by
    ext z
    rw [j_seq hM hj hs hS, j_seq hM hk hs hS]
    refine exists_congr fun n => exists_congr fun a => and_congr_right fun hna => ?_
    obtain ⟨m, _, b, hb, e⟩ := hS.1 _ hna
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective e
    rw [H _ (of_pair_mem hM (hM.trans _ hs _ hna)).2 hb]
  have h1 := j_def hj hs hp
  rw [e] at h1
  exact def_uniq h1 (j_def hk hs hp)

theorem part3 (hM : Dom M) (hj : Elem M j) {s : ZFSet.{0}} (hs : s ∈ M)
    (hS : Seq {a | IsOrd a ∧ j a = a} s) (x : ZFSet.{0}) (hx : Dfn M s x) : j x = x := by
  obtain ⟨p, hp⟩ := hx
  have e : j s = s := by
    ext z
    rw [j_seq hM hj hs hS]
    constructor
    · rintro ⟨n, a, hna, rfl⟩
      obtain ⟨m, _, b, hb, e⟩ := hS.1 _ hna
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective e
      rwa [hb.2]
    · intro hz
      obtain ⟨m, _, b, hb, rfl⟩ := hS.1 _ hz
      exact ⟨m, b, hz, by rw [hb.2]⟩
  have h1 := j_def hj hs hp
  rw [e] at h1
  exact def_uniq h1 hp

end OMA_Helpers

open OMA_Helpers OMA.S_mo_469633 in
theorem OMA.solution : type_of% @OMA.S_mo_469633.main := by
  intro M hM hV
  refine ⟨fun j k hj hk H => part1 hM hV hj hk H,
    fun j hj s hs hS => ⟨j_seq hM hj hs hS, fun p x h => j_def hj hs h⟩,
    fun j hj => ⟨fun s hs hS x hx => part3 hM hj hs hS x hx, ?_⟩⟩
  rintro ⟨x, hx, hne⟩
  constructor
  · refine ⟨x, hx, ?_⟩
    rintro ⟨s, hs, hS, hd⟩
    exact hne (part3 hM hj hs hS x hd)
  · by_contra hc
    push Not at hc
    exact hne (part1 hM hV (k := fun x => x) hj ⟨fun _ h => h, fun _ _ _ => Iff.rfl⟩ hc x hx)
