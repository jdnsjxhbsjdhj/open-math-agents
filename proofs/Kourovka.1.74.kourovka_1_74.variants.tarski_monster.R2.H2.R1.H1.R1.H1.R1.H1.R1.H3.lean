import OMAReductions.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! All `p`-th powers of words of length at most `r`, with `16 * (2 * r + 1) ≤ p`, satisfy a
classical small cancellation condition. Hence short kernel elements need short relators. -/
-- Credit: @bigdegenenergy

namespace WeightedFirst

abbrev X := Fin 2 × Bool
abbrev F := FreeGroup (Fin 2)
abbrev Pw := (ℤ → X) × ℕ
def iv (z : X) : X := (z.1, !z.2)
lemma iviv (z : X) : iv (iv z) = z := by simp [iv]
/-- The formal inverse of a word. -/
def ir (w : List X) : List X := (w.map iv).reverse
lemma ir_ir (w : List X) : ir (ir w) = w := by
  simp only [ir, List.map_reverse, List.reverse_reverse, List.map_map]
  conv_rhs => rw [← List.map_id w]
  exact List.map_congr_left fun z _ => iviv z
lemma ir_app (v w : List X) : ir (v ++ w) = ir w ++ ir v := by simp [ir]
lemma ir_cons (s : X) (w : List X) : ir (s :: w) = ir w ++ [iv s] := by simp [ir]
lemma ir_nil : ir [] = [] := rfl

/-- Derivations: van Kampen diagrams that are read from the first letter of the boundary. -/
inductive D (P : List X → Prop) : List X → ℕ → Prop
  | nil (k : ℕ) : D P [] k
  | br (s : X) (a b : List X) (k m : ℕ) : D P a k → D P b m → D P (s :: (a ++ iv s :: b)) (k + m)
  | ce (s : X) (v w : List X) (k : ℕ) : P (s :: v) → D P (ir v ++ w) k → D P (s :: w) (k + 1)

section
variable {P : List X → Prop}

lemma D.add {w : List X} {k : ℕ} (h : D P w k) (m : ℕ) : D P w (k + m) := by
  induction h with
  | nil k => exact D.nil _
  | br s a b k1 k2 _ h2 _ ih2 => rw [add_assoc]; exact D.br s a b _ _ (by assumption) ih2
  | ce s v w k hv _ ih => rw [add_right_comm]; exact D.ce s v w _ hv ih

lemma D.conc {z w : List X} {k m : ℕ} (h : D P z k) (hw : D P w m) : D P (z ++ w) (k + m) := by
  induction h with
  | nil k => rw [add_comm]; exact hw.add k
  | br s a b k1 k2 h1 _ _ ih2 =>
    rw [add_assoc, List.cons_append, List.append_assoc, List.cons_append]
    exact D.br s a _ _ _ h1 ih2
  | ce s v w' k hv _ ih =>
    rw [add_right_comm]
    exact D.ce s v _ _ hv (by change D P (ir v ++ (w' ++ w)) (k + m); rw [← List.append_assoc]; exact ih)

/-- Insert a derived word at any place. -/
lemma D.ins {w : List X} {k : ℕ} (h : D P w k) : ∀ (x y z : List X) (m : ℕ), w = x ++ y → D P z m →
    D P (x ++ (z ++ y)) (k + m) := by
  induction h with
  | nil k =>
    intro x y z m h hz
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h.symm
    rw [add_comm]; simpa using hz.add k
  | br s a b k1 k2 h1 h2 ih1 ih2 =>
    intro x y z m h hz
    cases x with
    | nil => rw [← (show _ = y from h), add_comm]; exact hz.conc (D.br s a b _ _ h1 h2)
    | cons s' x =>
      obtain ⟨rfl, h'⟩ := List.cons.inj h
      replace h : a ++ iv s :: b = x ++ y := h'
      rcases List.append_eq_append_iff.mp h with ⟨c, rfl, hc⟩ | ⟨c, rfl, rfl⟩
      · cases c with
        | nil =>
          simp only [List.nil_append] at hc
          subst hc
          have := D.br s _ b _ _ (ih1 a [] z m (by simp) hz) h2
          rw [add_right_comm]; simpa using this
        | cons c0 c =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj hc
          have := D.br s a _ _ _ h1 (ih2 c y z m rfl hz)
          rw [add_assoc]; simpa using this
      · have := D.br s _ b _ _ (ih1 x c z m rfl hz) h2
        rw [add_right_comm]; simpa using this
  | ce s v w' k hv h1 ih =>
    intro x y z m h hz
    cases x with
    | nil => rw [← (show _ = y from h), add_comm]; exact hz.conc (D.ce s v _ _ hv h1)
    | cons s' x =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      rw [add_right_comm]
      refine D.ce s v _ _ hv ?_
      have := ih (ir v ++ x) y z m (by simp) hz
      simpa using this

lemma D.cj {z : List X} {k : ℕ} (h : D P z k) (σ : List X) : D P (ir σ ++ (z ++ σ)) k := by
  induction σ generalizing z with
  | nil => simpa [ir] using h
  | cons s σ ih =>
    have h1 := D.br (iv s) z [] k 0 h (D.nil 0)
    rw [iviv, add_zero] at h1
    have h2 := ih h1
    rw [ir_cons]
    simpa using h2

variable (hr : ∀ a b, P (a ++ b) → P (b ++ a)) (hi : ∀ a, P a → P (ir a))
include hr hi

def Rot (P : List X → Prop) (k : ℕ) : Prop := ∀ a b, D P (a ++ b) k → D P (b ++ a) k

/-- Replace a subword by the other part of a relator. -/
lemma rep {w : List X} {k : ℕ} (h : D P w k) : (∀ j ≤ k, Rot P j) → ∀ (p τ q σ : List X), w = p ++ (τ ++ q) →
    σ ≠ [] → P (τ ++ ir σ) → D P (p ++ (σ ++ q)) (k + 1) := by
  have first : ∀ (k : ℕ) (τ q σ : List X), D P (τ ++ q) k → σ ≠ [] → P (τ ++ ir σ) →
      D P (σ ++ q) (k + 1) := by
    intro k τ q σ h hσ hP
    obtain ⟨s, σ, rfl⟩ := List.exists_cons_of_ne_nil hσ
    refine D.ce s (σ ++ ir τ) _ _ ?_ ?_
    · have := hi _ hP
      rw [ir_app, ir_ir] at this
      exact this
    · rw [ir_app, ir_ir]
      have := h.ins τ q (ir σ ++ ([] ++ σ)) 0 rfl ((D.nil 0).cj σ)
      simpa using this
  induction h with
  | nil k =>
    intro _ p τ q σ h hσ hP
    obtain ⟨rfl, h⟩ := List.append_eq_nil_iff.mp h.symm
    exact first _ τ q σ (by
      have h' : τ ++ q = [] := by first | exact h | exact h.symm
      rw [h']; exact D.nil k) hσ hP
  | br s a b k1 k2 h1 h2 ih1 ih2 =>
    intro hR p τ q σ h hσ hP
    cases p with
    | nil => exact first _ τ q σ (by rw [← (show _ = τ ++ q from h)]; exact D.br s a b _ _ h1 h2) hσ hP
    | cons s' p =>
      obtain ⟨rfl, h'⟩ := List.cons.inj h
      have inside : ∀ τ1 τ2, a = p ++ τ1 → τ = τ1 ++ iv s :: τ2 → b = τ2 ++ q →
          D P (s :: (p ++ (σ ++ q))) (k1 + k2 + 1) := by
        rintro τ1 τ2 rfl rfl rfl
        refine D.ce s (ir τ1 ++ (σ ++ ir τ2)) _ _ ?_ ?_
        · have h3 := hi _ hP
          rw [ir_app, ir_app, ir_cons, ir_ir, iviv] at h3
          have h4 := hr (σ ++ ir τ2) (s :: ir τ1) (by simpa using h3)
          simpa using h4
        · rw [ir_app, ir_app, ir_ir, ir_ir]
          have h3 := (hR k1 (by omega) _ _ h1).cj σ
          have h4 := h2.ins τ2 q _ _ rfl h3
          rw [add_comm]
          simpa using h4
      have inA : ∀ c, a = p ++ (τ ++ c) → q = c ++ iv s :: b →
          D P (s :: (p ++ (σ ++ q))) (k1 + k2 + 1) := by
        rintro c ha rfl
        have := D.br s _ b _ _ (ih1 (fun j hj => hR j (by omega)) p τ c σ ha hσ hP) h2
        rw [add_right_comm]; simpa using this
      replace h : a ++ iv s :: b = p ++ (τ ++ q) := h'
      rcases List.append_eq_append_iff.mp h with ⟨c, hp, hc⟩ | ⟨c, ha, hc⟩
      · cases c with
        | nil =>
          simp only [List.append_nil, List.nil_append] at hp hc
          cases τ with
          | nil => exact inA [] (by simp [hp]) (by simpa using hc.symm)
          | cons t τ =>
            obtain ⟨rfl, rfl⟩ := List.cons.inj hc
            exact inside [] τ (by simp [hp]) rfl rfl
        | cons c0 c =>
          obtain ⟨rfl, hb⟩ := List.cons.inj hc
          have := D.br s a _ _ _ h1 (ih2 (fun j hj => hR j (by omega)) c τ q σ hb hσ hP)
          rw [hp, add_assoc]; simpa using this
      · rcases List.append_eq_append_iff.mp hc with ⟨d, rfl, hq⟩ | ⟨d, rfl, hq⟩
        · exact inA d ha hq
        · cases d with
          | nil => exact inA [] (by simpa using ha) (by simpa using hq.symm)
          | cons d0 d =>
            obtain ⟨rfl, hb⟩ := List.cons.inj hq
            exact inside c d ha rfl hb
  | ce s v w' k hv h1 ih =>
    intro hR p τ q σ h hσ hP
    cases p with
    | nil => exact first _ τ q σ (by rw [← (show _ = τ ++ q from h)]; exact D.ce s v _ _ hv h1) hσ hP
    | cons s' p =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      refine D.ce s v _ _ hv ?_
      have := ih (fun j hj => hR j (by omega)) (ir v ++ p) τ q σ (by simp) hσ hP
      simpa using this

lemma rot_all (k : ℕ) : Rot P k := by
  induction k using Nat.strong_induction_on with
  | _ k IH =>
  have one : ∀ s a, D P (s :: a) k → D P (a ++ [s]) k := by
    intro s a h
    generalize hw : s :: a = w at h
    cases h with
    | nil => simp at hw
    | br s' a' b k1 k2 h1 h2 =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj hw
      have h3 := D.br (iv s) b [] _ 0 h2 (D.nil 0)
      rw [iviv, add_zero] at h3
      have := h1.conc h3
      simpa using this
    | ce s' v w' j hv h1 =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj hw
      have h2 := IH j (by omega) _ _ h1
      have h3 := rep hr hi h2 (fun i hi => IH i (by omega)) a (ir v) [] [s] (by simp) (by simp) (by
        have := hi _ hv
        rw [ir_cons] at this
        exact this)
      simpa using h3
  intro a
  induction a with
  | nil => intro b h; simpa using h
  | cons s a ih =>
    intro b h
    have h1 := one s (a ++ b) h
    rw [List.append_assoc] at h1
    have := ih _ h1
    simpa using this

/-- Remove a relator at the end of a word. -/
lemma remEnd {w : List X} {k : ℕ} (h : D P w k) : ∀ p τ, w = p ++ τ → p ≠ [] → P τ → D P p (k + 1) := by
  induction h with
  | nil k => intro p τ h hp _; exact absurd (List.append_eq_nil_iff.mp h.symm).1 hp
  | br s a b k1 k2 h1 h2 ih1 ih2 =>
    intro p τ h hp hP
    obtain ⟨s', p, rfl⟩ := List.exists_cons_of_ne_nil hp
    obtain ⟨rfl, h'⟩ := List.cons.inj h
    have inside : ∀ τ1 τ2, a = p ++ τ1 → τ = τ1 ++ iv s :: τ2 → b = τ2 → D P (s :: p) (k1 + k2 + 1) := by
      rintro τ1 τ2 rfl rfl rfl
      refine D.ce s (ir τ1 ++ ir b) _ _ ?_ ?_
      · have h3 := hi _ hP
        rw [ir_app, ir_cons, iviv] at h3
        have h4 := hr (ir b) (s :: ir τ1) (by simpa using h3)
        simpa using h4
      · rw [ir_app, ir_ir, ir_ir, add_comm]
        have := h2.conc (rot_all hr hi k1 _ _ h1)
        simpa using this
    replace h : a ++ iv s :: b = p ++ τ := h'
    rcases List.append_eq_append_iff.mp h with ⟨c, rfl, hc⟩ | ⟨c, ha, hc⟩
    · cases c with
      | nil => exact inside [] b (by simp) (by simpa using hc.symm) rfl
      | cons c0 c =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj hc
        rw [add_assoc]
        by_cases hc0 : c = []
        · subst hc0; exact D.br s a [] _ _ h1 (D.nil _)
        · exact D.br s a c _ _ h1 (ih2 c τ rfl hc0 hP)
    · exact inside c b ha hc rfl
  | ce s v w' k hv h1 ih =>
    intro p τ h hp hP
    obtain ⟨s', p, rfl⟩ := List.exists_cons_of_ne_nil hp
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    refine D.ce s v _ _ hv ?_
    by_cases h0 : ir v ++ p = []
    · rw [h0]; exact D.nil _
    · exact ih _ τ (by simp) h0 hP

/-- Free deletion. -/
lemma del {w : List X} {k : ℕ} (h : D P w k) : ∀ p t q, w = p ++ t :: iv t :: q → D P (p ++ q) k := by
  induction h with
  | nil k => intro p t q h; simp at h
  | br s a b k1 k2 h1 h2 ih1 ih2 =>
    intro p t q h
    cases p with
    | nil =>
      obtain ⟨rfl, h⟩ := List.cons.inj h
      cases a with
      | nil =>
        obtain ⟨-, rfl⟩ := List.cons.inj h
        rw [add_comm]; exact h2.add k1
      | cons a0 a =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        have := (rot_all hr hi k1 [iv s] a h1).conc h2
        simpa using this
    | cons s' p =>
      obtain ⟨rfl, h'⟩ := List.cons.inj h
      replace h : a ++ iv s :: b = p ++ (t :: iv t :: q) := h'
      rcases List.append_eq_append_iff.mp h with ⟨c, rfl, hc⟩ | ⟨c, rfl, hc⟩
      · cases c with
        | nil =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj hc
          rw [iviv] at h2
          have := h2.ins [s] q a k1 rfl h1
          rw [add_comm]; simpa using this
        | cons c0 c =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj hc
          have := D.br s a _ _ _ h1 (ih2 c t q rfl)
          simpa using this
      · cases c with
        | nil =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj hc
          rw [iviv] at h2
          have := h2.ins [s] q p k1 rfl (by simpa using h1)
          rw [add_comm]; simpa using this
        | cons c0 c =>
          obtain ⟨rfl, hc'⟩ := List.cons.inj hc
          cases c with
          | nil =>
            obtain ⟨h3, rfl⟩ := List.cons.inj hc'
            have h4 : t = s := by rw [← iviv t, h3, iviv]
            subst h4
            have := (rot_all hr hi k1 p [t] h1).conc h2
            simpa using this
          | cons c1 c =>
            obtain ⟨rfl, rfl⟩ := List.cons.inj hc'
            have := D.br s _ b _ _ (ih1 p t c rfl) h2
            simpa using this
  | ce s v w' k hv h1 ih =>
    intro p t q h
    cases p with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      have h2 := hi _ hv
      rw [ir_cons] at h2
      by_cases hq : q = []
      · subst hq; exact D.nil _
      · have h3 := rot_all hr hi k (ir v ++ [iv s]) q (by simpa using h1)
        exact remEnd hr hi h3 q _ rfl hq h2
    | cons s' p =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      refine D.ce s v _ _ hv ?_
      have := ih (ir v ++ p) t q (by simp)
      simpa using this
end

lemma mk_iv (z : X) : FreeGroup.mk [iv z] = (FreeGroup.mk [z])⁻¹ := by rw [FreeGroup.inv_mk]; rfl
lemma mk_cons (z : X) (w : List X) : FreeGroup.mk (z :: w) = FreeGroup.mk [z] * FreeGroup.mk w := by
  rw [FreeGroup.mul_mk]; rfl
lemma mk_app (v w : List X) : FreeGroup.mk (v ++ w) = FreeGroup.mk v * FreeGroup.mk w :=
  FreeGroup.mul_mk.symm

/-- The subword of `g` that starts at `a` and has length `m`. -/
def wl (g : ℤ → X) (a : ℤ) (m : ℕ) : List X := (List.range m).map fun i : ℕ => g (a + i)
def wd (g : ℤ → X) (a : ℤ) (m : ℕ) : F := FreeGroup.mk (wl g a m)
def loop (g : Pw) : F := FreeGroup.mk ((List.range g.2).map fun i : ℕ => g.1 i)

lemma wl_len (g : ℤ → X) (a : ℤ) (m : ℕ) : (wl g a m).length = m := by simp [wl]

lemma wl_add (g : ℤ → X) (a : ℤ) (m n : ℕ) : wl g a (m + n) = wl g a m ++ wl g (a + m) n := by
  unfold wl
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp]
  congr 1; push_cast; ring

lemma wl_shift (g : ℤ → X) (a b : ℤ) (m : ℕ) : wl (fun i => g (i + b)) a m = wl g (a + b) m := by
  unfold wl
  apply List.map_congr_left
  intro i _
  simp only
  congr 1; ring

lemma wl_succ (g : ℤ → X) (a : ℤ) (m : ℕ) : wl g a (m + 1) = g a :: wl g (a + 1) m := by
  rw [add_comm, wl_add]
  simp [wl]

lemma loop_eq (g : Pw) : loop g = wd g.1 0 g.2 := by simp [loop, wd, wl]

lemma wd_per {g : Pw} (h : ∀ i, g.1 (i + g.2) = g.1 i) (a : ℤ) (m : ℕ) :
    wl g.1 (a + g.2) m = wl g.1 a m := by
  unfold wl
  apply List.map_congr_left
  intro i _
  rw [← h (a + i)]
  congr 1; ring

def ArS (G : Set Pw) (Ar : ℕ → F → Prop) : Prop :=
  ∀ k x, Ar k x ↔ ∃ l : List F, l.length = k ∧ l.prod = x ∧
      ∀ y ∈ l, ∃ g ∈ G, ∃ u, y = u * FreeGroup.mk ((List.range g.2).map fun i : ℕ => g.1 i) * u⁻¹

section
variable {G : Set Pw} {Ar : ℕ → F → Prop} (hA : ArS G Ar)
include hA

lemma ar_mul {k m : ℕ} {x y : F} (h1 : Ar k x) (h2 : Ar m y) : Ar (k + m) (x * y) := by
  obtain ⟨l, a1, a2, a3⟩ := (hA _ _).mp h1
  obtain ⟨l', b1, b2, b3⟩ := (hA _ _).mp h2
  exact (hA _ _).mpr ⟨l ++ l', by simp [a1, b1], by simp [a2, b2], fun y hy => by
    rcases List.mem_append.mp hy with h | h
    · exact a3 y h
    · exact b3 y h⟩

lemma ar_conj {k : ℕ} {x : F} (h1 : Ar k x) (v : F) : Ar k (v * x * v⁻¹) := by
  obtain ⟨l, a1, a2, a3⟩ := (hA _ _).mp h1
  refine (hA _ _).mpr ⟨l.map (MulAut.conj v), by simp [a1], ?_, fun y hy => ?_⟩
  · rw [← map_list_prod, a2]; rfl
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨g, hg, u, rfl⟩ := a3 z hz
    exact ⟨g, hg, v * u, by simp only [MulAut.conj_apply]; group⟩

lemma ar_loop {g : Pw} (hg : g ∈ G) : Ar 1 (loop g) :=
  (hA _ _).mpr ⟨[loop g], rfl, by simp, fun y hy => ⟨g, hg, 1, by
    rw [List.mem_singleton.mp hy]; simp [loop]⟩⟩

lemma ar_zero (x : F) : Ar 0 x ↔ x = 1 := by
  rw [hA]
  constructor
  · rintro ⟨l, h1, h2, -⟩
    rw [List.length_eq_zero_iff.mp h1] at h2
    simpa using h2.symm
  · rintro rfl
    exact ⟨[], rfl, rfl, by simp⟩
end

lemma mk_ir (w : List X) : FreeGroup.mk (ir w) = (FreeGroup.mk w)⁻¹ := by
  rw [FreeGroup.inv_mk]; rfl

def Rl (G : Set Pw) (τ : List X) : Prop := ∃ g ∈ G, τ = wl g.1 0 g.2

section
variable {G : Set Pw} (hG : ∀ g ∈ G, 0 < g.2 ∧ (∀ i, g.1 (i + g.2) = g.1 i) ∧
      (∀ i, g.1 (i + 1) ≠ ((g.1 i).1, !(g.1 i).2)) ∧
      ∀ j : ℤ, ((fun i => g.1 (i + j)), g.2) ∈ G ∧
        ((fun i => ((g.1 (j - i)).1, !(g.1 (j - i)).2)), g.2) ∈ G)
include hG

lemma rl_rot (a b : List X) (h : Rl G (a ++ b)) : Rl G (b ++ a) := by
  obtain ⟨g, hg, h⟩ := h
  have hl := congrArg List.length h
  rw [wl_len, List.length_append] at hl
  refine ⟨_, ((hG g hg).2.2.2 a.length).1, ?_⟩
  simp only
  rw [wl_shift, zero_add, ← hl, add_comm, wl_add]
  rw [← hl, wl_add, zero_add] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by rw [wl_len])
  rw [← h2]
  congr 1
  have h3 := wd_per (hG g hg).2.1 0 a.length
  rw [zero_add, ← hl] at h3
  rw [← Nat.cast_add, h3]
  exact h1

lemma rl_inv (a : List X) (h : Rl G a) : Rl G (ir a) := by
  obtain ⟨g, hg, rfl⟩ := h
  refine ⟨_, ((hG g hg).2.2.2 ((g.2 : ℤ) - 1)).2, ?_⟩
  apply List.ext_getElem
  · simp [wl, ir]
  · intro i h1 h2
    rw [wl_len] at h2
    simp only [wl, ir, List.getElem_reverse, List.getElem_map, List.getElem_range,
      List.length_map, List.length_range, iv]
    rw [show (0 : ℤ) + ((g.2 - 1 - i : ℕ) : ℤ) = (g.2 : ℤ) - 1 - (0 + i) by omega]

variable {Ar : ℕ → F → Prop} (hA : ArS G Ar)
include hA

omit hG in
lemma sound {w : List X} {k : ℕ} (h : D (Rl G) w k) : ∃ k' ≤ k, Ar k' (FreeGroup.mk w) := by
  induction h with
  | nil k => exact ⟨0, by omega, (ar_zero hA _).mpr rfl⟩
  | br s a b k1 k2 _ _ ih1 ih2 =>
    obtain ⟨m1, e1, h1⟩ := ih1
    obtain ⟨m2, e2, h2⟩ := ih2
    refine ⟨m1 + m2, by omega, ?_⟩
    have h3 := ar_mul hA (ar_conj hA h1 (FreeGroup.mk [s])) h2
    rw [mk_cons, mk_app, mk_cons (iv s), mk_iv]
    have h4 : FreeGroup.mk [s] * (FreeGroup.mk a * ((FreeGroup.mk [s])⁻¹ * FreeGroup.mk b)) =
      FreeGroup.mk [s] * FreeGroup.mk a * (FreeGroup.mk [s])⁻¹ * FreeGroup.mk b := by group
    rw [h4]; exact h3
  | ce s v w k hv _ ih =>
    obtain ⟨m, e, h1⟩ := ih
    obtain ⟨g, hg, hv⟩ := hv
    refine ⟨1 + m, by omega, ?_⟩
    have h3 := ar_mul hA (ar_loop hA hg) h1
    rw [loop_eq, wd, ← hv, mk_app, mk_ir, mk_cons s v] at h3
    rw [mk_cons]
    have h4 : FreeGroup.mk [s] * FreeGroup.mk v * ((FreeGroup.mk v)⁻¹ * FreeGroup.mk w) =
      FreeGroup.mk [s] * FreeGroup.mk w := by group
    rw [← h4]; exact h3

omit hA in
lemma one_cell {τ : List X} (h : Rl G τ) : D (Rl G) τ 1 := by
  obtain ⟨g, hg, h1⟩ := h
  have h0 := (hG g hg).1
  cases τ with
  | nil =>
    have := congrArg List.length h1
    rw [wl_len] at this
    simp only [List.length_nil] at this
    omega
  | cons s v =>
    refine D.ce s v v 0 ⟨g, hg, h1⟩ ?_
    have := (D.nil (P := Rl G) 0).cj v
    simpa using this

lemma complete {w : List X} {k : ℕ} (h : Ar k (FreeGroup.mk w)) : D (Rl G) w k := by
  have hU : ∃ U, FreeGroup.mk U = FreeGroup.mk w ∧ D (Rl G) U k := by
    obtain ⟨l, h1, h2, h3⟩ := (hA _ _).mp h
    clear h
    rw [← h2]
    clear h2
    induction l generalizing k with
    | nil => exact ⟨[], rfl, D.nil _⟩
    | cons y l ih =>
      obtain ⟨U, e1, e2⟩ := ih rfl (fun z hz => h3 z (by simp [hz]))
      obtain ⟨g, hg, u, rfl⟩ := h3 y (by simp)
      have h4 := (one_cell hG ⟨g, hg, rfl⟩).cj (ir u.toWord)
      rw [ir_ir] at h4
      refine ⟨_, ?_, by
        have h5 := h4.conc e2
        rw [← h1, List.length_cons, add_comm]
        exact h5⟩
      rw [mk_app, mk_app, mk_app, mk_ir, FreeGroup.mk_toWord, e1, List.prod_cons]
      have h6 : FreeGroup.mk (wl g.1 0 g.2) =
          FreeGroup.mk ((List.range g.2).map fun i : ℕ => g.1 i) := (loop_eq g).symm
      rw [h6]; simp only [mul_assoc]
  obtain ⟨U, h1, h2⟩ := hU
  have h3 : D (Rl G) (w ++ (ir w ++ U)) k := by
    have h4 := ((D.nil (P := Rl G) 0).cj (ir w)).conc h2
    rw [ir_ir, zero_add] at h4
    simpa using h4
  have h5 : FreeGroup.Red (ir w ++ U) [] := by
    have h6 : FreeGroup.mk (ir w ++ U) = FreeGroup.mk [] := by
      rw [mk_app, mk_ir, h1, inv_mul_cancel]; rfl
    obtain ⟨c, a1, a2⟩ := FreeGroup.Red.exact.mp h6
    rwa [FreeGroup.Red.nil_iff.mp a2] at a1
  have h7 : ∀ V V', FreeGroup.Red V V' → D (Rl G) (w ++ V) k → D (Rl G) (w ++ V') k := by
    intro V V' hV
    induction hV with
    | refl => exact id
    | tail _ hs ih =>
      intro h8
      have h9 := ih h8
      cases hs with
      | @not L1 L2 x b =>
        have := del (rl_rot hG) (rl_inv hG) h9 (w ++ L1) (x, b) L2 (by simp [iv])
        simpa using this
  simpa using h7 _ _ h5 h3
end

end WeightedFirst

namespace WeightedFirst
theorem firstLetter :
  ∀ (G : Set ((ℤ → Fin 2 × Bool) × ℕ)),
    (∀ g ∈ G, 0 < g.2 ∧ (∀ i, g.1 (i + g.2) = g.1 i) ∧
      (∀ i, g.1 (i + 1) ≠ ((g.1 i).1, !(g.1 i).2)) ∧
      ∀ j : ℤ, ((fun i => g.1 (i + j)), g.2) ∈ G ∧
        ((fun i => ((g.1 (j - i)).1, !(g.1 (j - i)).2)), g.2) ∈ G) →
    ∀ (Ar : ℕ → FreeGroup (Fin 2) → Prop),
    (∀ k x, Ar k x ↔ ∃ l : List (FreeGroup (Fin 2)), l.length = k ∧ l.prod = x ∧
      ∀ y ∈ l, ∃ g ∈ G, ∃ u, y = u * FreeGroup.mk ((List.range g.2).map fun i : ℕ => g.1 i) * u⁻¹) →
    ∀ (k : ℕ) (s : Fin 2 × Bool) (w : List (Fin 2 × Bool)), Ar k (FreeGroup.mk (s :: w)) →
      (∃ a b k₁ k₂, w = a ++ (s.1, !s.2) :: b ∧ k₁ + k₂ ≤ k ∧ Ar k₁ (FreeGroup.mk a) ∧
        Ar k₂ (FreeGroup.mk b)) ∨
      ∃ g ∈ G, ∃ k', k' + 1 ≤ k ∧ g.1 0 = s ∧
        Ar k' ((FreeGroup.mk ((List.range g.2).map fun i : ℕ => g.1 i))⁻¹ * FreeGroup.mk (s :: w)) := by
  intro G hG Ar hA k s w h
  have h1 := complete hG hA h
  generalize hw : s :: w = u at h1
  cases h1 with
  | nil => simp at hw
  | br s' a b k1 k2 a1 a2 =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hw
    obtain ⟨m1, e1, b1⟩ := sound hA a1
    obtain ⟨m2, e2, b2⟩ := sound hA a2
    exact Or.inl ⟨a, b, m1, m2, rfl, by omega, b1, b2⟩
  | ce s' v w' j hv a1 =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hw
    obtain ⟨m, e, b⟩ := sound hA a1
    obtain ⟨g, hg, hv⟩ := hv
    have h0 := (hG g hg).1
    refine Or.inr ⟨g, hg, m, by omega, ?_, ?_⟩
    · obtain ⟨N, hN⟩ := Nat.exists_eq_add_of_lt h0
      rw [hN, zero_add, wl_succ] at hv
      exact (List.cons.inj hv).1.symm
    · have h2 : FreeGroup.mk ((List.range g.2).map fun i : ℕ => g.1 i) = FreeGroup.mk (s :: v) := by
        rw [hv]; exact loop_eq g
      rw [h2, mk_cons s v, mk_cons s w]
      rw [mk_app, mk_ir] at b
      have h3 : (FreeGroup.mk [s] * FreeGroup.mk v)⁻¹ * (FreeGroup.mk [s] * FreeGroup.mk w) =
        (FreeGroup.mk v)⁻¹ * FreeGroup.mk w := by group
      rw [h3]; exact b

end WeightedFirst


-- Adapted from the checked rank-one counting proof.
-- Credit: @bigdegenenergy

namespace WeightedCount

abbrev X := Fin 2 × Bool
abbrev F := FreeGroup (Fin 2)
/-- A periodic word with its period. -/
abbrev Pw := (ℤ → X) × ℕ
/-- A segment of the boundary: a free segment, or an arc of a relator. -/
abbrev Sg := List X × Option Pw

def iv (z : X) : X := (z.1, !z.2)
lemma iviv (z : X) : iv (iv z) = z := by simp [iv]
lemma mk_iv (z : X) : FreeGroup.mk [iv z] = (FreeGroup.mk [z])⁻¹ := by rw [FreeGroup.inv_mk]; rfl
lemma mk_cons (z : X) (w : List X) : FreeGroup.mk (z :: w) = FreeGroup.mk [z] * FreeGroup.mk w := by
  rw [FreeGroup.mul_mk]; rfl
lemma mk_app (v w : List X) : FreeGroup.mk (v ++ w) = FreeGroup.mk v * FreeGroup.mk w :=
  FreeGroup.mul_mk.symm

/-- The subword of `g` that starts at `a` and has length `m`. -/
def wl (g : ℤ → X) (a : ℤ) (m : ℕ) : List X := (List.range m).map fun i : ℕ => g (a + i)
def wd (g : ℤ → X) (a : ℤ) (m : ℕ) : F := FreeGroup.mk (wl g a m)
def loop (g : Pw) : F := FreeGroup.mk ((List.range g.2).map fun i : ℕ => g.1 i)

lemma wl_len (g : ℤ → X) (a : ℤ) (m : ℕ) : (wl g a m).length = m := by simp [wl]

lemma wl_add (g : ℤ → X) (a : ℤ) (m n : ℕ) : wl g a (m + n) = wl g a m ++ wl g (a + m) n := by
  unfold wl
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp]
  congr 1; push_cast; ring

lemma wl_shift (g : ℤ → X) (a b : ℤ) (m : ℕ) : wl (fun i => g (i + b)) a m = wl g (a + b) m := by
  unfold wl
  apply List.map_congr_left
  intro i _
  simp only
  congr 1; ring

lemma wl_succ (g : ℤ → X) (a : ℤ) (m : ℕ) : wl g a (m + 1) = g a :: wl g (a + 1) m := by
  rw [add_comm, wl_add]
  simp [wl]

lemma wl_rev (g : ℤ → X) (a : ℤ) (m : ℕ) :
    wl (fun i => iv (g (a - i))) 0 m = FreeGroup.invRev (wl g (a - m + 1) m) := by
  apply List.ext_getElem
  · simp [wl, FreeGroup.invRev]
  · intro i h1 h2
    rw [wl_len] at h1
    simp only [wl, FreeGroup.invRev, List.getElem_reverse, List.getElem_map, List.getElem_range,
      List.length_map, List.length_range, iv]
    rw [show a - (m : ℤ) + 1 + ((m - 1 - i : ℕ) : ℤ) = a - (0 + i) by omega]

lemma loop_eq (g : Pw) : loop g = wd g.1 0 g.2 := by simp [loop, wd, wl]

def Clo (G : Set Pw) : Prop := ∀ g ∈ G, 0 < g.2 ∧ (∀ i, g.1 (i + g.2) = g.1 i) ∧
      (∀ i, g.1 (i + 1) ≠ ((g.1 i).1, !(g.1 i).2)) ∧
      ∀ j : ℤ, ((fun i => g.1 (i + j)), g.2) ∈ G ∧
        ((fun i => ((g.1 (j - i)).1, !(g.1 (j - i)).2)), g.2) ∈ G

lemma wd_per {g : Pw} (h : ∀ i, g.1 (i + g.2) = g.1 i) (a : ℤ) (m : ℕ) :
    wl g.1 (a + g.2) m = wl g.1 a m := by
  unfold wl
  apply List.map_congr_left
  intro i _
  rw [← h (a + i)]
  congr 1; ring

/-- Move a loop along an arc. -/
lemma loop_move {g : Pw} (h : ∀ i, g.1 (i + g.2) = g.1 i) (m : ℕ) :
    loop g * wd g.1 0 m = wd g.1 0 m * loop ((fun i => g.1 (i + m)), g.2) := by
  have h1 : loop ((fun i => g.1 (i + m)), g.2) = wd g.1 m g.2 := by
    rw [loop_eq]; simp only [wd]; rw [wl_shift, zero_add]
  rw [h1, loop_eq]
  have h2 : wl g.1 0 (g.2 + m) = wl g.1 0 (m + g.2) := by rw [add_comm]
  rw [wl_add, wl_add, wd_per h, zero_add] at h2
  simp only [wd]
  rw [← mk_app, ← mk_app, h2]

/-- The boundary word of a list of segments. -/
def wo (ws : List Sg) : List X := ws.flatMap Prod.fst
lemma wo_cons (s : Sg) (ws : List Sg) : wo (s :: ws) = s.1 ++ wo ws := by simp [wo]
lemma wo_app (A B : List Sg) : wo (A ++ B) = wo A ++ wo B := by simp [wo]
lemma wo_nil : wo [] = [] := rfl

def NoInv (σ : List X) : Prop := ∀ a s b, σ ≠ a ++ s :: iv s :: b

def Ok (G : Set Pw) (s : Sg) : Prop :=
  s.1 ≠ [] ∧ NoInv s.1 ∧ ∀ g, s.2 = some g → g ∈ G ∧ s.1 = wl g.1 0 s.1.length

/-- `Res m ws x`: `x` is the value of the boundary word after `m` cells are put back. -/
def Res : ℕ → List Sg → F → Prop
  | m, [], x => m = 0 ∧ x = 1
  | m, s :: ws, x => (∃ y, Res m ws y ∧ x = FreeGroup.mk s.1 * y) ∨
      ∃ m' y g, m = m' + 1 ∧ s.2 = some g ∧ Res m' ws y ∧ x = (loop g)⁻¹ * FreeGroup.mk s.1 * y

lemma res_zero (ws : List Sg) : Res 0 ws (FreeGroup.mk (wo ws)) := by
  induction ws with
  | nil => exact ⟨rfl, rfl⟩
  | cons s ws ih => exact Or.inl ⟨_, ih, by rw [wo_cons, mk_app]⟩

lemma res_app {m n : ℕ} {A B : List Sg} {x y : F} (h1 : Res m A x) (h2 : Res n B y) :
    Res (m + n) (A ++ B) (x * y) := by
  induction A generalizing m x with
  | nil => obtain ⟨rfl, rfl⟩ := h1; simpa using h2
  | cons s A ih =>
    rcases h1 with ⟨z, hz, rfl⟩ | ⟨m', z, g, rfl, hg, hz, rfl⟩
    · exact Or.inl ⟨_, ih hz, by group⟩
    · exact Or.inr ⟨m' + n, _, g, by omega, hg, ih hz, by group⟩

lemma res_split {m : ℕ} {A B : List Sg} {x : F} (h : Res m (A ++ B) x) :
    ∃ m1 m2 y z, m = m1 + m2 ∧ Res m1 A y ∧ Res m2 B z ∧ x = y * z := by
  induction A generalizing m x with
  | nil => exact ⟨0, m, 1, x, by simp, ⟨rfl, rfl⟩, h, by simp⟩
  | cons s A ih =>
    rcases h with ⟨z, hz, rfl⟩ | ⟨m', z, g, rfl, hg, hz, rfl⟩
    · obtain ⟨m1, m2, y, w, e, h1, h2, rfl⟩ := ih hz
      exact ⟨m1, m2, _, w, e, Or.inl ⟨y, h1, rfl⟩, h2, by group⟩
    · obtain ⟨m1, m2, y, w, e, h1, h2, rfl⟩ := ih hz
      exact ⟨m1 + 1, m2, _, w, by omega, Or.inr ⟨m1, y, g, rfl, hg, h1, rfl⟩, h2, by group⟩

/-- A segment, or nothing if the word is empty. -/
def op (σ : List X) (t : Option Pw) : List Sg := if σ = [] then [] else [(σ, t)]
/-- Shift of a tag. -/
def sh (t : Option Pw) (m : ℕ) : Option Pw := t.map fun g => ((fun i => g.1 (i + m)), g.2)

lemma wo_op (σ : List X) (t : Option Pw) : wo (op σ t) = σ := by
  unfold op; split_ifs with h
  · rw [h]; rfl
  · simp [wo]

lemma res_op {m : ℕ} {σ : List X} {t : Option Pw} {x : F} (h : Res m (op σ t) x) :
    (m = 0 ∧ x = FreeGroup.mk σ) ∨ ∃ g, m = 1 ∧ t = some g ∧ x = (loop g)⁻¹ * FreeGroup.mk σ := by
  unfold op at h; split_ifs at h with h0
  · obtain ⟨rfl, rfl⟩ := h; rw [h0]; exact Or.inl ⟨rfl, rfl⟩
  · rcases h with ⟨z, ⟨rfl, rfl⟩, rfl⟩ | ⟨m', z, g, rfl, hg, ⟨rfl, rfl⟩, rfl⟩
    · exact Or.inl ⟨rfl, by simp⟩
    · exact Or.inr ⟨g, rfl, hg, by simp⟩

/-- Signed length. -/
def sc (s : Sg) : ℤ := match s.2 with
  | none => -(s.1.length : ℤ)
  | some _ => (s.1.length : ℤ)
def eps (t : Option Pw) : ℤ := match t with
  | none => -1
  | some _ => 1
lemma eps_le (t : Option Pw) : eps t ≤ 1 := by cases t <;> simp [eps]
def Sc (ws : List Sg) : ℤ := (ws.map sc).sum
lemma Sc_app (A B : List Sg) : Sc (A ++ B) = Sc A + Sc B := by simp [Sc]
lemma Sc_cons (s : Sg) (B : List Sg) : Sc (s :: B) = sc s + Sc B := by simp [Sc]
lemma Sc_op (σ : List X) (t : Option Pw) : Sc (op σ t) = eps t * σ.length := by
  unfold op; split_ifs with h
  · simp [h, Sc]
  · cases t <;> simp [Sc, sc, eps]
lemma sc_eq (σ : List X) (t : Option Pw) : sc (σ, t) = eps t * σ.length := by
  cases t <;> simp [sc, eps]
lemma eps_sh (t : Option Pw) (m : ℕ) : eps (sh t m) = eps t := by cases t <;> rfl
lemma len_op (σ : List X) (t : Option Pw) : (op σ t).length ≤ 1 := by
  unfold op; split_ifs <;> simp

lemma split_wo (ws : List Sg) (a : List X) (y : X) (b : List X) (h : wo ws = a ++ y :: b) :
    ∃ A α t β C, ws = A ++ (α ++ y :: β, t) :: C ∧ a = wo A ++ α ∧ b = β ++ wo C := by
  induction ws generalizing a with
  | nil => simp [wo] at h
  | cons s ws ih =>
    obtain ⟨σ, t⟩ := s
    rw [wo_cons] at h
    simp only at h
    rcases List.append_eq_append_iff.mp h with ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
    · obtain ⟨A, α, t', β, C, rfl, rfl, rfl⟩ := ih c h2
      exact ⟨(σ, t) :: A, α, t', β, C, rfl, by rw [h1, wo_cons]; simp, rfl⟩
    · cases c with
      | nil =>
        simp only [List.append_nil, List.nil_append] at h1 h2
        obtain ⟨A, α, t', β, C, rfl, h3, rfl⟩ := ih [] (by rw [← h2]; rfl)
        exact ⟨(σ, t) :: A, α, t', β, C, rfl, by rw [← h1, wo_cons, List.append_assoc, ← h3]; simp, rfl⟩
      | cons z c =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        exact ⟨[], a, t, c, ws, by rw [h1]; rfl, by simp [wo], rfl⟩

section
variable {G : Set Pw} (hG : Clo G)
include hG

lemma ok_left {α β : List X} {y : X} {t : Option Pw} (h : Ok G (α ++ y :: β, t)) :
    ∀ s ∈ op α t, Ok G s := by
  intro s hs
  unfold op at hs; split_ifs at hs with h0
  · simp at hs
  · obtain rfl := List.mem_singleton.mp hs
    refine ⟨h0, fun a z b hab => h.2.1 a z (b ++ y :: β) (by simp only at hab ⊢; rw [hab]; simp), fun g hg => ?_⟩
    obtain ⟨h1, h2⟩ := h.2.2 g hg
    refine ⟨h1, ?_⟩
    simp only [List.length_append] at h2 ⊢
    rw [wl_add] at h2
    exact (List.append_inj h2 (by rw [wl_len])).1

lemma ok_right {α β : List X} {y : X} {t : Option Pw} (h : Ok G (α ++ y :: β, t)) :
    ∀ s ∈ op β (sh t (α.length + 1)), Ok G s := by
  intro s hs
  unfold op at hs; split_ifs at hs with h0
  · simp at hs
  · obtain rfl := List.mem_singleton.mp hs
    refine ⟨h0, fun a z b hab => h.2.1 (α ++ y :: a) z b (by simp only at hab ⊢; rw [hab]; simp), fun g hg => ?_⟩
    cases t with
    | none => simp [sh] at hg
    | some g0 =>
      obtain ⟨h1, h2⟩ := h.2.2 g0 rfl
      simp only [sh, Option.map_some, Option.some.injEq] at hg
      subst hg
      refine ⟨((hG _ h1).2.2.2 _).1, ?_⟩
      have h3 : α ++ y :: β = (α ++ [y]) ++ β := by simp
      simp only at h2 ⊢
      rw [h3, List.length_append, wl_add] at h2
      have h4 := (List.append_inj h2 (by rw [wl_len])).2
      rw [wl_shift]
      simpa using h4

omit hG in
lemma resA {A C : List Sg} {α β : List X} {y : X} {t : Option Pw} {m : ℕ} {x : F}
    (h : Res m (A ++ op α t) x) :
    Res m (A ++ (α ++ y :: β, t) :: C) (x * FreeGroup.mk (y :: (β ++ wo C))) := by
  obtain ⟨m1, m2, u, v, rfl, h1, h2, rfl⟩ := res_split h
  have key : Res m2 ((α ++ y :: β, t) :: C) (v * FreeGroup.mk (y :: (β ++ wo C))) := by
    rcases res_op h2 with ⟨rfl, rfl⟩ | ⟨g, rfl, hg, rfl⟩
    · exact Or.inl ⟨_, res_zero C, by simp only [← mk_app]; simp⟩
    · refine Or.inr ⟨0, _, g, rfl, hg, res_zero C, ?_⟩
      rw [mul_assoc, mul_assoc]
      simp only [← mk_app]; simp
  rw [mul_assoc]
  exact res_app h1 key

lemma resB {A C : List Sg} {α β : List X} {y : X} {t : Option Pw} {m : ℕ} {x : F}
    (hok : Ok G (α ++ y :: β, t)) (h : Res m (op β (sh t (α.length + 1)) ++ C) x) :
    Res m (A ++ (α ++ y :: β, t) :: C) (FreeGroup.mk (wo A ++ α ++ [y]) * x) := by
  obtain ⟨m1, m2, u, v, rfl, h1, h2, rfl⟩ := res_split h
  have key : Res (m1 + m2) ((α ++ y :: β, t) :: C) (FreeGroup.mk (α ++ [y]) * (u * v)) := by
    have h3 : FreeGroup.mk (α ++ y :: β) = FreeGroup.mk (α ++ [y]) * FreeGroup.mk β := by
      rw [← mk_app]; simp
    rcases res_op h1 with ⟨rfl, rfl⟩ | ⟨g, rfl, hg, rfl⟩
    · refine Or.inl ⟨v, by simpa using h2, ?_⟩
      simp only [h3]; group
    · cases t with
      | none => simp [sh] at hg
      | some g0 =>
        simp only [sh, Option.map_some, Option.some.injEq] at hg
        refine Or.inr ⟨m2, v, g0, by omega, rfl, h2, ?_⟩
        obtain ⟨a1, a2⟩ := hok.2.2 g0 rfl
        have h4 := loop_move (hG _ a1).2.1 (α.length + 1)
        rw [hg] at h4
        have h5 : wd g0.1 0 (α.length + 1) = FreeGroup.mk (α ++ [y]) := by
          have h6 : α ++ y :: β = (α ++ [y]) ++ β := by simp
          simp only at a2
          rw [h6, List.length_append, wl_add] at a2
          have h7 := (List.append_inj a2 (by rw [wl_len])).1
          simp only [List.length_append, List.length_singleton] at h7
          rw [wd, ← h7]
        rw [h5] at h4
        simp only [h3]
        have h6 : FreeGroup.mk (α ++ [y]) * (loop g)⁻¹ = (loop g0)⁻¹ * FreeGroup.mk (α ++ [y]) := by
          rw [mul_inv_eq_iff_eq_mul, mul_assoc, ← h4]; group
        rw [← mul_assoc, ← mul_assoc, h6]
        group
  have h8 := res_app (res_zero A) key
  rw [zero_add] at h8
  have h9 : FreeGroup.mk (wo A ++ α ++ [y]) * (u * v) =
      FreeGroup.mk (wo A) * (FreeGroup.mk (α ++ [y]) * (u * v)) := by
    rw [List.append_assoc, mk_app, mul_assoc]
  rw [h9]
  exact h8
end

def ArS (G : Set Pw) (Ar : ℕ → F → Prop) : Prop :=
  ∀ k x, Ar k x ↔ ∃ l : List F, l.length = k ∧ l.prod = x ∧
      ∀ y ∈ l, ∃ g ∈ G, ∃ u, y = u * FreeGroup.mk ((List.range g.2).map fun i : ℕ => g.1 i) * u⁻¹

section
variable {G : Set Pw} {Ar : ℕ → F → Prop} (hA : ArS G Ar)
include hA

lemma ar_mul {k m : ℕ} {x y : F} (h1 : Ar k x) (h2 : Ar m y) : Ar (k + m) (x * y) := by
  obtain ⟨l, a1, a2, a3⟩ := (hA _ _).mp h1
  obtain ⟨l', b1, b2, b3⟩ := (hA _ _).mp h2
  exact (hA _ _).mpr ⟨l ++ l', by simp [a1, b1], by simp [a2, b2], fun y hy => by
    rcases List.mem_append.mp hy with h | h
    · exact a3 y h
    · exact b3 y h⟩

lemma ar_conj {k : ℕ} {x : F} (h1 : Ar k x) (v : F) : Ar k (v * x * v⁻¹) := by
  obtain ⟨l, a1, a2, a3⟩ := (hA _ _).mp h1
  refine (hA _ _).mpr ⟨l.map (MulAut.conj v), by simp [a1], ?_, fun y hy => ?_⟩
  · rw [← map_list_prod, a2]; rfl
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨g, hg, u, rfl⟩ := a3 z hz
    exact ⟨g, hg, v * u, by simp only [MulAut.conj_apply]; group⟩

lemma ar_loop {g : Pw} (hg : g ∈ G) : Ar 1 (loop g) :=
  (hA _ _).mpr ⟨[loop g], rfl, by simp, fun y hy => ⟨g, hg, 1, by
    rw [List.mem_singleton.mp hy]; simp [loop]⟩⟩

lemma ar_zero (x : F) : Ar 0 x ↔ x = 1 := by
  rw [hA]
  constructor
  · rintro ⟨l, h1, h2, -⟩
    rw [List.length_eq_zero_iff.mp h1] at h2
    simpa using h2.symm
  · rintro rfl
    exact ⟨[], rfl, rfl, by simp⟩
end

/-- The area is `κ`, and each cell that is put back makes the area larger by one. -/
def Inv (Ar : ℕ → F → Prop) (ws : List Sg) (κ : ℕ) : Prop :=
  Ar κ (FreeGroup.mk (wo ws)) ∧ ∀ m x k, Res m ws x → Ar k x → κ + m ≤ k

/-- The first and the last segment are arcs that continue a common mirror arc of length `t`. -/
def OC (ws : List Sg) (t : ℕ) : Prop := t = 0 ∨ ∃ σ g B τ h, ws = (σ, some g) :: (B ++ [(τ, some h)]) ∧
  ∀ i : ℕ, i < t → g.1 (-1 - i) = iv (h.1 (τ.length + i))

section
variable {G : Set Pw} (hG : Clo G) {Ar : ℕ → F → Prop} (hA : ArS G Ar) {L : ℕ}
  (hP : ∀ g ∈ G, ∀ h ∈ G, (∀ i : ℕ, i < L → g.1 i = h.1 i) → g = h)
include hG hA hP

/-- A mirror arc is short, because the area is minimal. -/
lemma oc_le {ws : List Sg} (hok : ∀ s ∈ ws, Ok G s) {κ t : ℕ} (hI : Inv Ar ws κ) (ht : OC ws t) :
    t ≤ L := by
  by_contra hcon
  rcases ht with rfl | ⟨σ, g, B, τ, h, rfl, hm⟩
  · omega
  obtain ⟨g1, g2⟩ := (hok (σ, some g) (by simp)).2.2 g rfl
  obtain ⟨h1, h2⟩ := (hok (τ, some h) (by simp)).2.2 h rfl
  have e := hP _ ((hG _ g1).2.2.2 (-1)).2 _ ((hG _ h1).2.2.2 τ.length).1 (fun i hi => by
    have := hm i (by omega)
    change iv (g.1 (-1 - i)) = h.1 (i + τ.length)
    rw [this, iviv, add_comm])
  have hloop : loop ((fun i => h.1 (i + τ.length)), h.2) = (loop g)⁻¹ := by
    rw [← e, loop_eq, loop_eq]
    simp only [wd]
    rw [FreeGroup.inv_mk]
    have h3 := wl_rev g.1 (-1) g.2
    simp only [iv] at h3
    rw [h3]
    congr 2
    rw [← wd_per (hG _ g1).2.1]
    congr 1; ring
  have hmove := loop_move (hG _ h1).2.1 τ.length
  have hτ : wd h.1 0 τ.length = FreeGroup.mk τ := by rw [wd]; simp only at h2; rw [← h2]
  rw [hτ, hloop] at hmove
  have hr : Res 2 ((σ, some g) :: (B ++ [(τ, some h)]))
      ((loop g)⁻¹ * FreeGroup.mk σ * (FreeGroup.mk (wo B) * ((loop h)⁻¹ * FreeGroup.mk τ * 1))) :=
    Or.inr ⟨1, _, g, rfl, rfl, by
      have := res_app (res_zero B) (n := 1) (B := [(τ, some h)])
        (y := (loop h)⁻¹ * FreeGroup.mk τ * 1) (Or.inr ⟨0, 1, h, rfl, rfl, ⟨rfl, rfl⟩, rfl⟩)
      simpa using this, rfl⟩
  have hx : (loop g)⁻¹ * FreeGroup.mk σ * (FreeGroup.mk (wo B) * ((loop h)⁻¹ * FreeGroup.mk τ * 1)) =
      (loop g)⁻¹ * FreeGroup.mk (wo ((σ, some g) :: (B ++ [(τ, some h)]))) * (loop g)⁻¹⁻¹ := by
    have h5 : (loop h)⁻¹ * FreeGroup.mk τ = FreeGroup.mk τ * loop g := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hmove]; group
    rw [mul_one, h5, wo_cons, wo_app]
    simp only [wo_cons, wo_nil, List.append_nil, mk_app]
    group
  rw [hx] at hr
  have := hI.2 2 _ κ hr (ar_conj hA hI.1 _)
  omega

/-- The new segment after the removal of a cell. -/
lemma cell {s : X} {σ : List X} {t0 : Option Pw} {rest : List Sg}
    (hok : ∀ z ∈ (s :: σ, t0) :: rest, Ok G z) {κ k' : ℕ}
    (hI : Inv Ar ((s :: σ, t0) :: rest) κ) {g : Pw} (hg : g ∈ G) (hs : g.1 0 = s) (hN : 2 ≤ g.2)
    (hk : k' + 1 ≤ κ) (hk' : Ar k' ((loop g)⁻¹ * FreeGroup.mk (s :: (σ ++ wo rest)))) :
    ∃ ν g', ν.length = g.2 - 1 ∧ (∀ z ∈ (ν, some g') :: (op σ (sh t0 1) ++ rest), Ok G z) ∧
      
      FreeGroup.mk (wo ((ν, some g') :: (op σ (sh t0 1) ++ rest))) =
        (loop g)⁻¹ * FreeGroup.mk (s :: (σ ++ wo rest)) ∧
      Inv Ar ((ν, some g') :: (op σ (sh t0 1) ++ rest)) k' := by
  obtain ⟨p0, p1, p2, p3⟩ := hG _ hg
  let g' : Pw := ((fun i => iv (g.1 (((g.2 : ℤ) - 1) - i))), g.2)
  have hg' : g' ∈ G := (p3 _).2
  let ν := wl g'.1 0 (g.2 - 1)
  have hl : loop g' = (loop g)⁻¹ := by
    rw [loop_eq, loop_eq]
    simp only [wd, g']
    rw [wl_rev, FreeGroup.inv_mk]
    congr 3; ring
  have hν : FreeGroup.mk ν = (loop g)⁻¹ * FreeGroup.mk [s] := by
    have h1 : wl g'.1 0 g.2 = ν ++ [iv s] := by
      conv_lhs => rw [show g.2 = (g.2 - 1) + 1 by omega]
      rw [wl_add]
      congr 1
      simp only [wl, List.range_one, List.map_cons, List.map_nil, g']
      rw [← hs]
      congr 3
      push_cast [Nat.cast_sub (show 1 ≤ g.2 by omega)]
      ring
    have h2 : loop g' = FreeGroup.mk ν * (FreeGroup.mk [s])⁻¹ := by
      rw [loop_eq, wd]
      change FreeGroup.mk (wl g'.1 0 g.2) = _
      rw [h1, mk_app, mk_iv]
    rw [← hl, h2]; group
  have hok0 := hok (s :: σ, t0) (by simp)
  have back : ∀ m x, Res m (op σ (sh t0 1) ++ rest) x →
      Res m ((s :: σ, t0) :: rest) (FreeGroup.mk [s] * x) := by
    intro m x hx
    have := resB hG (A := []) (C := rest) (α := []) (β := σ) (y := s) (t := t0) hok0
      (by simpa using hx)
    simpa [wo_nil] using this
  refine ⟨ν, g', by rw [wl_len], ?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · refine ⟨?_, ?_, ?_⟩
      · intro h
        have := congrArg List.length h
        simp only [ν, wl_len, List.length_nil] at this
        omega
      · intro a y b hab
        have h1 : ν[a.length]? = some y := by simp only at hab; rw [hab]; simp
        have h2 : ν[a.length + 1]? = some (iv y) := by simp only at hab; rw [hab]; simp
        simp only [ν, wl, List.getElem?_map, Option.map_eq_some_iff] at h1 h2
        obtain ⟨i, hi, rfl⟩ := h1
        obtain ⟨j, hj, hj'⟩ := h2
        obtain ⟨w1, rfl⟩ := List.getElem?_eq_some_iff.mp hi
        obtain ⟨w2, rfl⟩ := List.getElem?_eq_some_iff.mp hj
        simp only [List.getElem_range] at hj'
        apply (hG _ hg').2.2.1 (0 + (a.length : ℤ))
        rw [show (0 : ℤ) + a.length + 1 = 0 + ((a.length + 1 : ℕ) : ℤ) by push_cast; ring]
        exact hj'
      · intro h hh
        obtain rfl := Option.some.inj hh
        exact ⟨hg', by simp only [ν, wl_len]⟩
    · rcases List.mem_append.mp hz with hz | hz
      · exact ok_right hG (α := []) (β := σ) (y := s) hok0 z (by simpa using hz)
      · exact hok z (by simp [hz])
  · rw [wo_cons, wo_app, wo_op, mk_app, hν, mul_assoc, ← mk_app]
    rfl
  · rw [wo_cons, wo_app, wo_op, mk_app, hν, mul_assoc, ← mk_app]
    exact hk'
  · intro m x k hx hk2
    rcases hx with ⟨y, hy, rfl⟩ | ⟨m', y, g'', rfl, hg'', hy, rfl⟩
    · have h1 := back m y hy
      have h2 := ar_mul hA (ar_loop hA hg) hk2
      have h3 := hI.2 _ _ _ h1 (by
        have h4 : loop g * (FreeGroup.mk ν * y) = FreeGroup.mk [s] * y := by rw [hν]; group
        rw [← h4]; exact h2)
      omega
    · obtain rfl := Option.some.inj hg''
      have h1 := back m' y hy
      have h3 := hI.2 _ _ _ h1 (by
        have h4 : (loop g')⁻¹ * FreeGroup.mk ν * y = FreeGroup.mk [s] * y := by rw [hν, hl]; group
        rw [← h4]; exact hk2)
      omega
end

lemma wo_ne {G : Set Pw} {ws : List Sg} (hok : ∀ s ∈ ws, Ok G s) (h : wo ws = []) : ws = [] := by
  cases ws with
  | nil => rfl
  | cons s ws =>
    rw [wo_cons] at h
    exact absurd (List.append_eq_nil_iff.mp h).1 (hok s (by simp)).1

lemma len_op_ne {σ : List X} (t : Option Pw) (h : σ ≠ []) : op σ t = [(σ, t)] := by simp [op, h]

lemma oc_cases {s : X} {σ : List X} {t0 : Option Pw} {A' : List Sg} {α : List X} {t : Option Pw} {r : ℕ}
    (hσ : σ ≠ []) (hα : α ≠ [])
    (h : OC ((s :: σ, t0) :: (A' ++ [(α ++ [iv s], t)])) r)
    (hG : ∀ g, t0 = some g → g.1 0 = s)
    (hH : ∀ h, t = some h → h.1 α.length = iv s) :
    (r = 0 ∧ eps t0 + eps t ≤ 0) ∨
      (eps t0 = 1 ∧ eps t = 1 ∧ OC ((σ, sh t0 1) :: (A' ++ [(α, t)])) (r + 1)) := by
  cases t0 with
  | none =>
    left
    refine ⟨?_, by have := eps_le t; simp only [eps] at this ⊢; omega⟩
    rcases h with h | ⟨σ', g, B, τ, h', h1, -⟩
    · exact h
    · simp at h1
  | some g0 =>
    cases t with
    | none =>
      left
      refine ⟨?_, by simp [eps]⟩
      rcases h with h | ⟨σ', g, B, τ, h', h1, -⟩
      · exact h
      · have h2 := (List.cons.inj h1).2
        have h3 := (List.append_inj' h2 rfl).2
        simp at h3
    | some h0 =>
      right
      refine ⟨rfl, rfl, Or.inr ⟨σ, _, A', α, h0, rfl, fun i hi => ?_⟩⟩
      simp only
      cases i with
      | zero =>
        have e1 := hG g0 rfl
        have e2 := hH h0 rfl
        simp only [Nat.cast_zero, add_zero, sub_zero]
        rw [e2, iviv, ← e1]
        congr 1
      | succ i =>
        rcases h with h | ⟨σ', g, B, τ, h', h1, hm⟩
        · omega
        · have h2 := List.cons.inj h1
          have h3 := (List.append_inj' h2.2 rfl).2
          simp only [Prod.mk.injEq, Option.some.injEq, List.cons.injEq, and_true] at h2 h3
          obtain ⟨rfl, rfl⟩ := h3
          obtain ⟨⟨-, rfl⟩, -⟩ := h2
          have h4 := hm i (by omega)
          simp only [List.length_append, List.length_singleton] at h4
          rw [show (-1 : ℤ) - ((i + 1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = -1 - i by push_cast; ring, h4]
          congr 2; push_cast; ring

noncomputable def bonus (K : Subgroup F) (B : ℤ) (x : F) : ℤ := by
  classical
  exact if x ∈ K then 0 else B

lemma bonus_mul (K : Subgroup F) {B : ℤ} (hB : 0 ≤ B) (x y : F) :
    bonus K B (x * y) ≤ bonus K B x + bonus K B y := by
  classical
  by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
  · simp [bonus, hx, hy, K.mul_mem hx hy]
  all_goals
    unfold bonus
    split_ifs <;> omega

lemma bonus_one (K : Subgroup F) (B : ℤ) : bonus K B 1 = 0 := by
  classical
  simp [bonus]

lemma bonus_nonneg (K : Subgroup F) {B : ℤ} (hB : 0 ≤ B) (x : F) :
    0 ≤ bonus K B x := by
  classical
  unfold bonus
  split_ifs <;> omega

lemma bonus_conj (K : Subgroup F) (hK : K.Normal) (B : ℤ) (u x : F) :
    bonus K B (u * x * u⁻¹) = bonus K B x := by
  classical
  have h : u * x * u⁻¹ ∈ K ↔ x ∈ K := by
    refine ⟨fun hx => ?_, fun hx => hK.conj_mem _ hx u⟩
    have h0 := hK.conj_mem _ hx u⁻¹
    have e : u⁻¹ * (u * x * u⁻¹) * u⁻¹⁻¹ = x := by group
    rwa [e] at h0
  simp only [bonus, h]

section
variable {G : Set Pw} (hG : Clo G) {Ar : ℕ → F → Prop} (hA : ArS G Ar) {L : ℕ}
  (hP : ∀ g ∈ G, ∀ h ∈ G, (∀ i : ℕ, i < L → g.1 i = h.1 i) → g = h)
  (hFL : ∀ (k : ℕ) (s : X) (w : List X), Ar k (FreeGroup.mk (s :: w)) →
      (∃ a b k₁ k₂, w = a ++ (s.1, !s.2) :: b ∧ k₁ + k₂ ≤ k ∧ Ar k₁ (FreeGroup.mk a) ∧
        Ar k₂ (FreeGroup.mk b)) ∨
      ∃ g ∈ G, ∃ k', k' + 1 ≤ k ∧ g.1 0 = s ∧
        Ar k' ((FreeGroup.mk ((List.range g.2).map fun i : ℕ => g.1 i))⁻¹ * FreeGroup.mk (s :: w)))
  {M N : ℤ} (hM : M = 4 * L + 4) (hN : 4 * M ≤ N)
  (K : Subgroup F) (hK : K.Normal) {B : ℤ} (hB : 0 ≤ B)
  (hNG : ∀ g ∈ G, N + bonus K B (loop g) ≤ g.2)
include hG hA hP hFL hM hN hK hB hNG

theorem count (κ : ℕ) : ∀ (n : ℕ) (ws : List Sg), (wo ws).length = n → ws ≠ [] → (∀ s ∈ ws, Ok G s) →
    Inv Ar ws κ → ∀ t, OC ws t →
    Sc ws + κ * N + bonus K B (FreeGroup.mk (wo ws)) ≤ M * ws.length + 2 * (κ * M) - (M + 2 * L + 2) - 2 * t := by
  induction κ using Nat.strong_induction_on with
  | _ κ ihκ =>
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro ws hn hne hok hI t ht
  have IH : ∀ (k : ℕ) (us : List Sg), (k < κ ∨ k ≤ κ ∧ (wo us).length < n) → us ≠ [] →
      (∀ s ∈ us, Ok G s) → Inv Ar us k → ∀ t, OC us t →
      Sc us + k * N + bonus K B (FreeGroup.mk (wo us)) ≤ M * us.length + 2 * (k * M) - (M + 2 * L + 2) - 2 * t := by
    intro k us hk h1 h2 h3 t h4
    rcases hk with hk | ⟨hk, hl⟩
    · exact ihκ k hk _ us rfl h1 h2 h3 t h4
    · rcases Nat.lt_or_ge k κ with h5 | h5
      · exact ihκ k h5 _ us rfl h1 h2 h3 t h4
      · obtain rfl : k = κ := by omega
        exact ihn _ hl us rfl h1 h2 h3 t h4
  have htL := oc_le hG hA hP hok hI ht
  have hL0 : (0 : ℤ) ≤ L := by positivity
  have htL' : (t : ℤ) ≤ L := by exact_mod_cast htL
  have hM0 : 0 < M := by omega
  obtain ⟨⟨σ0, t0⟩, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hok0 := hok (σ0, t0) (by simp)
  obtain ⟨s, σ, rfl⟩ := List.exists_cons_of_ne_nil hok0.1
  have hw : wo ((s :: σ, t0) :: rest) = s :: (σ ++ wo rest) := by rw [wo_cons]; rfl
  have hAr := hI.1
  rw [hw] at hAr hn
  have hlen_op := len_op σ (sh t0 1)
  have hScw : Sc ((s :: σ, t0) :: rest) = eps t0 + Sc (op σ (sh t0 1) ++ rest) := by
    rw [Sc_cons, sc_eq, Sc_app, Sc_op, eps_sh]; push_cast [List.length_cons]; ring
  have he0 := eps_le t0
  rcases hFL κ s _ hAr with ⟨a, b, k1, k2, hab, hk, hk1, hk2⟩ | ⟨g, hg, k', hk', hgs, hAr'⟩
  · -- the first edge is a bridge
    have hab' : wo (op σ (sh t0 1) ++ rest) = a ++ iv s :: b := by rw [wo_app, wo_op]; exact hab
    have hok1 : ∀ z ∈ op σ (sh t0 1) ++ rest, Ok G z := by
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact ok_right hG (α := []) (β := σ) (y := s) hok0 z (by simpa using hz)
      · exact hok z (by simp [hz])
    have back : ∀ m x, Res m (op σ (sh t0 1) ++ rest) x →
        Res m ((s :: σ, t0) :: rest) (FreeGroup.mk [s] * x) := by
      intro m x hx
      have := resB hG (A := []) (C := rest) (α := []) (β := σ) (y := s) (t := t0) hok0
        (by simpa using hx)
      simpa [wo_nil] using this
    obtain ⟨A, α, t1, β, C, hsp, rfl, rfl⟩ := split_wo _ _ _ _ hab'
    have he1 := eps_le t1
    have hokc : Ok G (α ++ iv s :: β, t1) := hok1 _ (by rw [hsp]; simp)
    have hokA : ∀ z ∈ A ++ op α t1, Ok G z := by
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hok1 z (by rw [hsp]; simp [hz])
      · exact ok_left hG hokc z hz
    have hokB : ∀ z ∈ op β (sh t1 (α.length + 1)) ++ C, Ok G z := by
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact ok_right hG hokc z hz
      · exact hok1 z (by rw [hsp]; simp [hz])
    have hwA : wo (A ++ op α t1) = wo A ++ α := by rw [wo_app, wo_op]
    have hwB : wo (op β (sh t1 (α.length + 1)) ++ C) = β ++ wo C := by rw [wo_app, wo_op]
    have hbonus : bonus K B (FreeGroup.mk (wo ((s :: σ, t0) :: rest))) ≤
        bonus K B (FreeGroup.mk (wo (A ++ op α t1))) +
          bonus K B (FreeGroup.mk (wo (op β (sh t1 (α.length + 1)) ++ C))) := by
      rw [hw, hab, hwA, hwB, mk_cons s, mk_app (wo A ++ α),
        show ((s.1, !s.2) : X) = iv s from rfl, mk_cons (iv s), mk_iv]
      have he : FreeGroup.mk [s] * (FreeGroup.mk (wo A ++ α) *
          ((FreeGroup.mk [s])⁻¹ * FreeGroup.mk (β ++ wo C))) =
          (FreeGroup.mk [s] * FreeGroup.mk (wo A ++ α) * (FreeGroup.mk [s])⁻¹) * FreeGroup.mk (β ++ wo C) := by
        group
      rw [he]
      exact (bonus_mul K hB _ _).trans_eq (by rw [bonus_conj K hK])
    have hIA : Inv Ar (A ++ op α t1) k1 := by
      refine ⟨by rw [hwA]; exact hk1, fun m x k hx hkx => ?_⟩
      have h1 := back m _ (hsp ▸ resA (C := C) (β := β) (y := iv s) hx)
      have h2 := ar_mul hA (ar_conj hA hkx (FreeGroup.mk [s])) hk2
      have h3 := hI.2 _ _ _ h1 (by
        rw [mk_cons (iv s), mk_iv]
        have h4 : FreeGroup.mk [s] * x * (FreeGroup.mk [s])⁻¹ * FreeGroup.mk (β ++ wo C) =
          FreeGroup.mk [s] * (x * ((FreeGroup.mk [s])⁻¹ * FreeGroup.mk (β ++ wo C))) := by group
        rw [← h4]; exact h2)
      omega
    have hIB : Inv Ar (op β (sh t1 (α.length + 1)) ++ C) k2 := by
      refine ⟨by rw [hwB]; exact hk2, fun m x k hx hkx => ?_⟩
      have h1 := back m _ (hsp ▸ resB hG (A := A) hokc hx)
      have h2 := ar_mul hA (ar_conj hA hk1 (FreeGroup.mk [s])) hkx
      have h3 := hI.2 _ _ _ h1 (by
        rw [mk_app, mk_iv]
        have h4 : FreeGroup.mk [s] * FreeGroup.mk (wo A ++ α) * (FreeGroup.mk [s])⁻¹ * x =
          FreeGroup.mk [s] * (FreeGroup.mk (wo A ++ α) * (FreeGroup.mk [s])⁻¹ * x) := by group
        rw [← h4]; exact h2)
      omega
    have hκ : κ = k1 + k2 := by
      have h1 := hIA.2 0 _ _ (res_zero _) hIA.1
      have h2 := hI.2 0 _ (k1 + k2) (res_zero _) (by
        have h2 := ar_mul hA (ar_conj hA hk1 (FreeGroup.mk [s])) hk2
        rw [hw, hab, mk_cons s, mk_app, mk_cons (s.1, !s.2), show ((s.1, !s.2) : X) = iv s from rfl, mk_iv]
        have h4 : FreeGroup.mk [s] * FreeGroup.mk (wo A ++ α) * (FreeGroup.mk [s])⁻¹ *
            FreeGroup.mk (β ++ wo C) = FreeGroup.mk [s] * (FreeGroup.mk (wo A ++ α) *
              ((FreeGroup.mk [s])⁻¹ * FreeGroup.mk (β ++ wo C))) := by group
        rw [← h4]; exact h2)
      omega
    have hSc1 : Sc (op σ (sh t0 1) ++ rest) = Sc (A ++ op α t1) +
        Sc (op β (sh t1 (α.length + 1)) ++ C) + eps t1 := by
      rw [hsp]
      simp only [Sc_app, Sc_cons, Sc_op, sc_eq, eps_sh, List.length_append, List.length_cons]
      push_cast; ring
    have hlA : (wo (A ++ op α t1)).length < n := by
      rw [hwA, ← hn, hab]; simp only [List.length_cons, List.length_append]; omega
    have hlB : (wo (op β (sh t1 (α.length + 1)) ++ C)).length < n := by
      rw [hwB, ← hn, hab]; simp only [List.length_cons, List.length_append]; omega
    have hq : (op σ (sh t0 1)).length + rest.length = A.length + C.length + 1 := by
      have := congrArg List.length hsp
      simp only [List.length_append, List.length_cons] at this
      omega
    have ha1 := len_op α t1
    have hb1 := len_op β (sh t1 (α.length + 1))
    have mm : ∀ q r : ℕ, q ≤ r → M * (q : ℤ) ≤ M * (r : ℤ) := fun q r h =>
      mul_le_mul_of_nonneg_left (by exact_mod_cast h) hM0.le
    have kk : ((κ : ℕ) : ℤ) * N = k1 * N + k2 * N := by rw [hκ]; push_cast; ring
    have kk' : ((κ : ℕ) : ℤ) * M = k1 * M + k2 * M := by rw [hκ]; push_cast; ring
    have hql : ((s :: σ, t0) :: rest).length = rest.length + 1 := rfl
    rw [hScw, hSc1, kk, kk', hql]
    by_cases hAe : A ++ op α t1 = []
    · -- the first two letters cancel
      have hk10 : k1 = 0 := by
        have h1 := hIA.2 0 _ 0 (res_zero _) ((ar_zero hA _).mpr (by rw [hAe]; rfl))
        omega
      have hA0 : A = [] := (List.append_eq_nil_iff.mp hAe).1
      have hα0 : α = [] := by
        by_contra h
        rw [len_op_ne _ h] at hAe
        simp at hAe
      subst hA0 hα0
      have hσ0 : σ = [] := by
        by_contra h
        rw [len_op_ne _ h] at hsp
        have h1 := (List.cons.inj hsp).1
        simp only [Prod.mk.injEq, List.nil_append] at h1
        exact hok0.2.1 [] s β (by rw [h1.1]; rfl)
      have hop0 : (op σ (sh t0 1)).length = 0 := by rw [hσ0]; rfl
      rw [hAe, hk10]
      simp only [hAe, wo_nil, show FreeGroup.mk [] = 1 from rfl, bonus_one, zero_add] at hbonus
      by_cases hBe : op β (sh t1 (([] : List X).length + 1)) ++ C = []
      · have hk20 : k2 = 0 := by
          have h1 := hIB.2 0 _ 0 (res_zero _) ((ar_zero hA _).mpr (by rw [hBe]; rfl))
          omega
        rw [hBe, hk20]
        simp only [hBe, wo_nil, show FreeGroup.mk [] = 1 from rfl, bonus_one, add_zero] at hbonus
        have h1 := mm 2 (rest.length + 1) (by simp only [List.length_nil] at hq; omega)
        simp only [Sc, List.map_nil, List.sum_nil]
        push_cast at h1 ⊢
        linarith
      · have h1 := IH k2 _ (Or.inr ⟨by omega, hlB⟩) hBe hokB hIB 0 (Or.inl rfl)
        have h2 := mm ((op β (sh t1 (([] : List X).length + 1)) ++ C).length + 1) (rest.length + 1) (by
          simp only [List.length_nil, List.length_append] at hq ⊢ hb1; omega)
        simp only [Sc, List.map_nil, List.sum_nil] at h1 ⊢
        push_cast at h1 h2 ⊢
        linarith
    · by_cases hBe : op β (sh t1 (α.length + 1)) ++ C = []
      · have hk20 : k2 = 0 := by
          have h1 := hIB.2 0 _ 0 (res_zero _) ((ar_zero hA _).mpr (by rw [hBe]; rfl))
          omega
        have hC0 : C = [] := (List.append_eq_nil_iff.mp hBe).2
        have hβ0 : β = [] := by
          by_contra h
          rw [len_op_ne _ h] at hBe
          simp at hBe
        subst hC0 hβ0
        rw [hBe, hk20]
        simp only [hBe, wo_nil, show FreeGroup.mk [] = 1 from rfl, bonus_one, add_zero] at hbonus
        by_cases hsw : σ = [] ∨ α = []
        · -- a segment is used up
          have h1 := IH k1 _ (Or.inr ⟨by omega, hlA⟩) hAe hokA hIA 0 (Or.inl rfl)
          have h2 := mm ((A ++ op α t1).length + 1) (rest.length + 1) (by
            simp only [List.length_nil, List.length_append] at hq ⊢
            rcases hsw with h | h
            · have : (op σ (sh t0 1)).length = 0 := by rw [h]; rfl
              omega
            · have : (op α t1).length = 0 := by rw [h]; rfl
              omega)
          simp only [Sc, List.map_nil, List.sum_nil] at h1 ⊢
          push_cast at h1 h2 ⊢
          linarith
        · -- the mirror arc continues
          push Not at hsw
          obtain ⟨hσ, hα⟩ := hsw
          rw [len_op_ne _ hσ] at hsp hq
          rw [len_op_ne _ hα] at hAe hokA hIA hlA hbonus ⊢
          cases A with
          | nil =>
            -- only one segment
            have h0 := List.cons.inj hsp
            simp only [Prod.mk.injEq] at h0
            obtain ⟨⟨e1, e2⟩, e3⟩ := h0
            have h1 := IH k1 _ (Or.inr ⟨by omega, hlA⟩) hAe hokA hIA 0 (Or.inl rfl)
            have hr : rest = [] := by simpa using e3
            subst hr
            have he : eps t1 = eps t0 := by rw [← e2, eps_sh]
            simp only [List.nil_append] at hbonus
            have ht0 : t = 0 := by
              rcases ht with h | ⟨_, _, B, _, _, h, -⟩
              · exact h
              · simp at h
            subst ht0
            cases t0 with
            | none =>
              rw [he]
              simp only [Sc, List.map_nil, List.sum_nil, eps] at h1 ⊢
              simp only [List.nil_append, List.length_singleton, List.length_nil] at h1 ⊢
              push_cast at h1 ⊢
              linarith
            | some g0 =>
              exfalso
              have h3 : 0 ≤ Sc ([] ++ [(α, t1)]) := by
                rw [List.nil_append, Sc_cons, sc_eq, he]; simp [eps, Sc]
              have h4 : (0 : ℤ) ≤ k1 * (N - 2 * M) := mul_nonneg (by positivity) (by linarith)
              simp only [List.nil_append, List.length_singleton] at h1
              rw [List.nil_append] at h3
              push_cast at h1
              have hb := bonus_nonneg K hB (FreeGroup.mk (wo [(α, t1)]))
              nlinarith
          | cons A0 A' =>
            have h0 := List.cons.inj hsp
            obtain ⟨rfl, hrest⟩ := h0
            change rest = A' ++ [(α ++ [iv s], t1)] at hrest
            subst hrest
            have htag0 : ∀ g, t0 = some g → g.1 0 = s := by
              intro g hg
              have h1 := (hok0.2.2 g hg).2
              simp only [List.length_cons] at h1
              rw [wl_succ] at h1
              exact (List.cons.inj h1).1.symm
            have htag1 : ∀ h, t1 = some h → h.1 α.length = iv s := by
              intro h hh
              have h1 := (hokc.2.2 h hh).2
              simp only [List.length_append, List.length_singleton] at h1
              rw [wl_add] at h1
              have h2 := (List.append_inj h1 (by rw [wl_len])).2
              simpa [wl] using h2.symm
            rcases oc_cases hσ hα ht htag0 htag1 with ⟨rfl, he⟩ | ⟨e1, e2, hoc⟩
            · have h1 := IH k1 _ (Or.inr ⟨by omega, hlA⟩) hAe hokA hIA 0 (Or.inl rfl)
              simp only [Sc, List.map_nil, List.sum_nil] at h1 ⊢
              simp only [List.length_append, List.length_cons, List.length_nil] at h1 ⊢
              push_cast at h1 ⊢
              linarith
            · have h1 := IH k1 _ (Or.inr ⟨by omega, hlA⟩) hAe hokA hIA (t + 1) hoc
              rw [e1, e2]
              simp only [Sc, List.map_nil, List.sum_nil] at h1 ⊢
              simp only [List.length_append, List.length_cons, List.length_nil] at h1 ⊢
              push_cast at h1 ⊢
              linarith
      · -- the diagram splits
        have h1 := IH k1 _ (Or.inr ⟨by omega, hlA⟩) hAe hokA hIA 0 (Or.inl rfl)
        have h2 := IH k2 _ (Or.inr ⟨by omega, hlB⟩) hBe hokB hIB 0 (Or.inl rfl)
        have h3 := mm ((A ++ op α t1).length + (op β (sh t1 (α.length + 1)) ++ C).length)
          (rest.length + 1 + 1) (by simp only [List.length_append]; omega)
        push_cast at h1 h2 h3 ⊢
        linarith
  · -- the first edge is on a cell
    have hgN := hNG g hg
    have hb := bonus_nonneg K hB (loop g)
    obtain ⟨ν, g', hν, hok', hlabel, hI'⟩ := cell hG hA hP hok hI hg hgs (by omega) hk' hAr'
    have hbonus : bonus K B (FreeGroup.mk (wo ((s :: σ, t0) :: rest))) ≤
        bonus K B (loop g) + bonus K B
          (FreeGroup.mk (wo ((ν, some g') :: (op σ (sh t0 1) ++ rest)))) := by
      rw [hlabel, hw]
      have he : loop g * ((loop g)⁻¹ * FreeGroup.mk (s :: (σ ++ wo rest))) =
          FreeGroup.mk (s :: (σ ++ wo rest)) := by group
      have hmul := bonus_mul K hB (loop g) ((loop g)⁻¹ * FreeGroup.mk (s :: (σ ++ wo rest)))
      rwa [he] at hmul
    have h1 := IH k' _ (Or.inl (by omega)) (by simp) hok' hI' 0 (Or.inl rfl)
    have hκ : κ = k' + 1 := by
      have h2 := hI.2 0 _ (1 + k') (res_zero _) (by
        have h3 := ar_mul hA (ar_loop hA hg) hAr'
        rw [hw]
        have h4 := mul_inv_cancel_left (loop g) (FreeGroup.mk (s :: (σ ++ wo rest)))
        rw [← h4]; exact h3)
      omega
    rw [Sc_cons, sc_eq, hν] at h1
    rw [hScw, hκ]
    have h2 : M * (((ν, some g') :: (op σ (sh t0 1) ++ rest)).length : ℤ) ≤ M * ((rest.length : ℤ) + 1 + 1) :=
      mul_le_mul_of_nonneg_left (by simp only [List.length_cons, List.length_append]; push_cast; omega) hM0.le
    have h3 : ((g.2 - 1 : ℕ) : ℤ) = (g.2 : ℤ) - 1 := by omega
    rw [h3] at h1
    have he : eps (some g') = 1 := rfl
    rw [he] at h1
    simp only [List.length_cons] at h1 h2 ⊢
    push_cast at h1 h2 ⊢
    linarith
end

end WeightedCount

namespace WeightedCount

/-- Words in the classical small cancellation kernel use relators of perimeter at most twice
the free-group word length. The short-piece bound is uniform across the presentation. -/
theorem boundedSupport (G : Set Pw) (hG : Clo G) (Ar : ℕ → F → Prop) (hA : ArS G Ar)
    (L : ℕ) (hP : ∀ g ∈ G, ∀ h ∈ G, (∀ i : ℕ, i < L → g.1 i = h.1 i) → g = h)
    (hFL : ∀ (k : ℕ) (s : X) (w : List X), Ar k (FreeGroup.mk (s :: w)) →
      (∃ a b k₁ k₂, w = a ++ (s.1, !s.2) :: b ∧ k₁ + k₂ ≤ k ∧ Ar k₁ (FreeGroup.mk a) ∧
        Ar k₂ (FreeGroup.mk b)) ∨
      ∃ g ∈ G, ∃ k', k' + 1 ≤ k ∧ g.1 0 = s ∧
        Ar k' ((FreeGroup.mk ((List.range g.2).map fun i : ℕ => g.1 i))⁻¹ * FreeGroup.mk (s :: w)))
    (N : ℤ) (hN : 4 * (4 * (L : ℤ) + 4) ≤ N) (hNG : ∀ g ∈ G, N ≤ g.2)
    (x : F) (hx : ∃ k, Ar k x) :
    x ∈ Subgroup.normalClosure {r | ∃ g ∈ G, r = loop g ∧ g.2 ≤ 2 * x.norm} := by
  classical
  let K := Subgroup.normalClosure {r | ∃ g ∈ G, r = loop g ∧ g.2 ≤ 2 * x.norm}
  change x ∈ K
  by_contra hxOut
  let B : ℤ := max 0 (2 * (x.norm : ℤ) + 1 - N)
  have hB : 0 ≤ B := le_max_left _ _
  have hx1 : x ≠ 1 := fun e => hxOut (e ▸ K.one_mem)
  have hcost : ∀ g ∈ G, N + bonus K B (loop g) ≤ g.2 := by
    intro g hg
    by_cases hr : loop g ∈ K
    · simpa [bonus, hr] using hNG g hg
    · have hlong : 2 * x.norm < g.2 :=
        lt_of_not_ge (fun h => hr (Subgroup.subset_normalClosure ⟨g, hg, rfl, h⟩))
      have hz : 2 * (x.norm : ℤ) < g.2 := by exact_mod_cast hlong
      simp only [bonus, if_neg hr, B, add_max, add_zero]
      exact max_le (hNG g hg) (by omega)
  let κ := Nat.find hx
  have hκ : Ar κ x := Nat.find_spec hx
  have hκ0 : κ ≠ 0 := by
    intro h
    rw [h] at hκ
    exact hx1 ((ar_zero hA x).mp hκ)
  have hw : x.toWord ≠ [] := by simpa using hx1
  have hwo : FreeGroup.mk (wo [(x.toWord, none)]) = x := by simp [wo, FreeGroup.mk_toWord]
  have hc := count hG hA hP hFL rfl hN K (by dsimp [K]; infer_instance) hB hcost
    κ _ [(x.toWord, none)] rfl (by simp) (by
      intro s hs
      obtain rfl := List.mem_singleton.mp hs
      refine ⟨hw, fun a z b hab => ?_, fun g hg => by simp at hg⟩
      have h2 : FreeGroup.IsReduced x.toWord := FreeGroup.isReduced_toWord
      simp only at hab
      rw [hab] at h2
      have h3 := List.isChain_iff_getElem.mp h2 a.length (by simp)
      simp [iv] at h3) (by
      refine ⟨by rw [hwo]; exact hκ, fun m y k hy hk => ?_⟩
      rcases hy with ⟨z, ⟨rfl, rfl⟩, rfl⟩ | ⟨m', z, g, -, hg, -⟩
      · have h2 : FreeGroup.mk x.toWord * 1 = x := by rw [mul_one, FreeGroup.mk_toWord]
        simp only at hk
        rw [h2] at hk
        exact Nat.find_min' hx hk
      · simp at hg) 0 (Or.inl rfl)
  simp only [hwo, bonus, if_neg hxOut, Sc, sc, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.length_singleton, Nat.cast_one, mul_one, add_zero, Nat.cast_zero, mul_zero,
    sub_zero] at hc
  have hnorm : (x.toWord.length : ℤ) = x.norm := rfl
  rw [hnorm] at hc
  have hκpos : (1 : ℤ) ≤ κ := by omega
  have htail : (0 : ℤ) ≤ ((κ : ℤ) - 1) * (N - 2 * (4 * (L : ℤ) + 4)) :=
    mul_nonneg (by linarith) (by linarith)
  have hfirst : N + B ≤ (x.norm : ℤ) + 6 * (L + 1) := by nlinarith
  have hlarge : 2 * (x.norm : ℤ) + 1 ≤ N + B := by
    have hb := le_max_right (0 : ℤ) (2 * (x.norm : ℤ) + 1 - N)
    change 2 * (x.norm : ℤ) + 1 - N ≤ B at hb
    omega
  linarith

end WeightedCount

namespace WeightedCount

/-- Bounded support for presentations with uniformly short pieces. -/
theorem normalClosure_boundedSupport (G : Set Pw) (hG : Clo G)
    (L : ℕ) (hP : ∀ g ∈ G, ∀ h ∈ G, (∀ i : ℕ, i < L → g.1 i = h.1 i) → g = h)
    (hNG : ∀ g ∈ G, 16 * (L + 1) ≤ g.2)
    (x : F) (hx : x ∈ Subgroup.normalClosure (loop '' G)) :
    x ∈ Subgroup.normalClosure {r | ∃ g ∈ G, r = loop g ∧ g.2 ≤ 2 * x.norm} := by
  let Ar : ℕ → F → Prop := fun k x => ∃ l : List F, l.length = k ∧ l.prod = x ∧
    ∀ y ∈ l, ∃ g ∈ G, ∃ u, y = u * loop g * u⁻¹
  have hA : ArS G Ar := fun _ _ => Iff.rfl
  have hinv (g : Pw) (hg : g ∈ G) :
      ∃ g' ∈ G, loop g' = (loop g)⁻¹ := by
    let g' : Pw := (fun i => iv (g.1 (g.2 - 1 - i)), g.2)
    refine ⟨g', (hG g hg).2.2.2 (g.2 - 1) |>.2, ?_⟩
    rw [loop_eq, loop_eq, wd, wd, FreeGroup.inv_mk]
    have hh := wl_rev g.1 (g.2 - 1) g.2
    change FreeGroup.mk (wl (fun i => iv (g.1 (g.2 - 1 - i))) 0 g.2) = _
    rw [hh, show (g.2 : ℤ) - 1 - g.2 + 1 = 0 by omega]
  have ha : ∃ k, Ar k x := by
    refine Subgroup.closure_induction (p := fun x _ => ∃ k, Ar k x)
      ?_ ⟨0, (ar_zero hA 1).mpr rfl⟩ ?_ ?_ hx
    · intro r hr
      obtain ⟨y, ⟨g, hg, rfl⟩, hz⟩ := Group.mem_conjugatesOfSet_iff.mp hr
      obtain ⟨u, rfl⟩ := isConj_iff.mp hz
      exact ⟨1, ar_conj hA (ar_loop hA hg) u⟩
    · rintro y z - - ⟨k, hk⟩ ⟨k', hk'⟩
      exact ⟨k + k', ar_mul hA hk hk'⟩
    · rintro y - ⟨k, l, hk, hy, hrel⟩
      refine ⟨k, (l.map (fun t => t⁻¹)).reverse, by simp [hk], by
        rw [← hy, List.prod_inv_reverse], fun z hz => ?_⟩
      simp only [List.mem_reverse, List.mem_map] at hz
      obtain ⟨v, hv, rfl⟩ := hz
      obtain ⟨g, hg, u, rfl⟩ := hrel v hv
      obtain ⟨g', hg', e⟩ := hinv g hg
      refine ⟨g', hg', u, ?_⟩
      rw [e]
      group
  exact boundedSupport G hG Ar hA L hP (WeightedFirst.firstLetter G hG Ar hA)
    (16 * (L + 1)) (by ring_nf; exact le_rfl) (by
      intro g hg
      exact_mod_cast hNG g hg) x ha

end WeightedCount

/-- A shared prefix as long as the sum of the two periods determines both extensions. -/
theorem eq_of_common_periodic_prefix {α : Type} {f g : ℤ → α} {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m)
    (hf : Function.Periodic f (n : ℤ)) (hg : Function.Periodic g (m : ℤ))
    (h : ∀ k : ℕ, k < n + m → f k = g k) : f = g := by
  have hmz : 0 < (m : ℤ) := Int.natCast_pos.mpr hm
  have hnz : 0 < (n : ℤ) := Int.natCast_pos.mpr hn
  have hg' : Function.Periodic g (n : ℤ) := by
    intro z
    let r := z % (m : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg _ hmz.ne'
    have hrm : r < (m : ℤ) := Int.emod_lt_of_pos _ hmz
    have hr : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
    have hlt : r.toNat < m := by omega
    have hz : ∃ k : ℤ, z = r + k * (m : ℤ) :=
      ⟨z / (m : ℤ), by dsimp [r]; have hz := Int.ediv_mul_add_emod z m; omega⟩
    obtain ⟨k, hk⟩ := hz
    have hgr : g (r + n) = g r := by
      have h1 := h r.toNat (by omega)
      have h2 := h (r.toNat + n) (by omega)
      rw [hr] at h1
      rw [Int.natCast_add, hr, hf] at h2
      exact h2.symm.trans h1
    rw [hk, show r + k * (m : ℤ) + n = (r + n) + k * (m : ℤ) by omega,
      show g (r + n + k * (m : ℤ)) = g (r + n) by simpa using (hg.int_mul k) (r + n),
      show g (r + k * (m : ℤ)) = g r by simpa using (hg.int_mul k) r, hgr]
  funext z
  let r := z % (n : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hnz.ne'
  have hrn : r < (n : ℤ) := Int.emod_lt_of_pos _ hnz
  have hr : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
  have ha := h r.toNat (by omega)
  rw [hr] at ha
  have hz : z = r + z / (n : ℤ) * (n : ℤ) := by
    dsimp [r]
    have he := Int.ediv_mul_add_emod z n
    omega
  calc
    f z = f r := by
      conv_lhs => rw [hz]
      simpa using (hf.int_mul (z / (n : ℤ))) r
    _ = g r := ha
    _ = g z := by
      conv_rhs => rw [hz]
      simpa using ((hg'.int_mul (z / (n : ℤ))) r).symm

/-- The first block of an integer-indexed word. -/
def wordBlock {α : Type} (f : ℤ → α) (n : ℕ) : List α :=
  (List.range n).map (fun i : ℕ => f i)

lemma periodic_wordBlock_mul {α : Type} {f : ℤ → α} {d : ℕ}
    (hf : Function.Periodic f (d : ℤ)) (k : ℕ) :
    wordBlock f (k * d) = (List.replicate k (wordBlock f d)).flatten := by
  induction k with
  | zero => simp [wordBlock]
  | succ k ih =>
    rw [Nat.succ_mul, List.replicate_succ', List.flatten_concat, ← ih]
    unfold wordBlock
    rw [List.range_add, List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i hi
    have he : f ((k * d + i : ℕ) : ℤ) = f i := by
      rw [Nat.cast_add, Nat.cast_mul, add_comm]
      simpa [nsmul_eq_mul] using (hf.nsmul k) (i : ℤ)
    simpa [Function.comp, Nat.add_comm] using he

lemma word_period_gcd {α : Type} {f : ℤ → α} {m n : ℕ}
    (hm : Function.Periodic f (m : ℤ)) (hn : Function.Periodic f (n : ℤ)) :
    Function.Periodic f ((m.gcd n : ℕ) : ℤ) := by
  let shift : (ℤ → α) → (ℤ → α) := fun w i => w (i + 1)
  have hshift (k : ℕ) (i : ℤ) : (shift^[k] f) i = f (i + k) := by
    induction k generalizing i with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change (shift^[k] f) (i + 1) = f (i + (k + 1 : ℕ))
      rw [ih]
      congr 1
      omega
  have hper (k : ℕ) : Function.IsPeriodicPt shift k f ↔ Function.Periodic f (k : ℤ) := by
    constructor
    · intro h i
      exact (hshift k i).symm.trans (congrFun h i)
    · intro h
      funext i
      exact (hshift k i).trans (h i)
  exact (hper _).mp (((hper _).mpr hm).gcd ((hper _).mpr hn))

/-- Two primitive blocks generating the same periodic extension have the same length. -/
theorem eq_period_of_primitive {α : Type} {f : ℤ → α} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n)
    (hfm : Function.Periodic f (m : ℤ)) (hfn : Function.Periodic f (n : ℤ))
    (hprim_m : ∀ d, 0 < d → d < m → ∀ k : ℕ,
      wordBlock f m ≠ (List.replicate k (wordBlock f d)).flatten)
    (hprim_n : ∀ d, 0 < d → d < n → ∀ k : ℕ,
      wordBlock f n ≠ (List.replicate k (wordBlock f d)).flatten) :
    m = n := by
  let d := m.gcd n
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hm
  have hdvdm : d ∣ m := Nat.gcd_dvd_left m n
  have hdvdn : d ∣ n := Nat.gcd_dvd_right m n
  have hf := word_period_gcd hfm hfn
  have eq_of_dvd (s : ℕ) (hs : 0 < s) (hdvds : d ∣ s)
      (hp : ∀ t, 0 < t → t < s → ∀ k : ℕ,
        wordBlock f s ≠ (List.replicate k (wordBlock f t)).flatten) : d = s := by
    by_contra hne
    have hl := lt_of_le_of_ne (Nat.le_of_dvd hs hdvds) hne
    obtain ⟨k, hk⟩ := hdvds
    apply hp d hd hl k
    have hword := periodic_wordBlock_mul hf k
    rwa [Nat.mul_comm k d, ← hk] at hword
  exact (eq_of_dvd m hm hdvdm hprim_m).symm.trans (eq_of_dvd n hn hdvdn hprim_n)

namespace WeightedCount

/-- Perimeter bound for powers in the classical range, where the common exponent
dominates the largest base length by a fixed factor. -/
theorem purePerimeterBound (G : Set Pw) (hG : Clo G) (p r : ℕ)
    (hp : 16 * (2 * r + 1) ≤ p)
    (hperiod : ∀ g ∈ G, ∃ n : ℕ, 0 < n ∧ n ≤ r ∧ g.2 = p * n ∧
      Function.Periodic g.1 (n : ℤ) ∧
      ∀ d, 0 < d → d < n → ∀ k : ℕ,
        wordBlock g.1 n ≠ (List.replicate k (wordBlock g.1 d)).flatten)
    (K : Subgroup F) (hK : ∀ g ∈ G, g.2 < p * r → loop g ∈ K)
    [K.Normal] (x : F) (hx : x ∈ Subgroup.normalClosure (loop '' G))
    (hxK : x ∉ K) : p * r ≤ 2 * x.norm := by
  have hpiece : ∀ g ∈ G, ∀ f ∈ G, (∀ i : ℕ, i < 2 * r → g.1 i = f.1 i) → g = f := by
    intro g hg f hf hmatch
    obtain ⟨n, hn, hnr, hglen, hgper, hgprim⟩ := hperiod g hg
    obtain ⟨m, hm, hmr, hflen, hfper, hfprim⟩ := hperiod f hf
    have hgf : g.1 = f.1 := eq_of_common_periodic_prefix hn hm hgper hfper
      (fun i hi => hmatch i (by omega))
    have hnm : n = m := eq_period_of_primitive hn hm hgper
      (hgf.symm ▸ hfper) hgprim (hgf.symm ▸ hfprim)
    exact Prod.ext hgf (by rw [hglen, hflen, hnm])
  have hmin : ∀ g ∈ G, 16 * (2 * r + 1) ≤ g.2 := by
    intro g hg
    obtain ⟨n, hn, _, hlen, _⟩ := hperiod g hg
    rw [hlen]
    exact hp.trans (Nat.le_mul_of_pos_right _ hn)
  have hbound := normalClosure_boundedSupport G hG (2 * r) hpiece hmin x hx
  by_contra h
  apply hxK
  refine Subgroup.normalClosure_le_normal ?_ hbound
  rintro _ ⟨g, hg, rfl, hlen⟩
  exact hK g hg (lt_of_le_of_lt hlen (lt_of_not_ge h))

end WeightedCount

namespace WeightedCount

/-- Rotating the starting index conjugates the represented group element. -/
theorem wordBlock_shift_isConj (f : ℤ → X) {n : ℕ} (hn : 0 < n)
    (hf : Function.Periodic f (n : ℤ)) (j : ℤ) :
    IsConj (FreeGroup.mk (wordBlock f n))
      (FreeGroup.mk (wordBlock (fun i => f (i + j)) n)) := by
  let t := j % (n : ℤ)
  have ht0 : 0 ≤ t := Int.emod_nonneg _ (Int.natCast_pos.mpr hn).ne'
  have htn : t < (n : ℤ) := Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hn)
  have ht : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht0
  have hlt : t.toNat < n := by omega
  have hj : j = t + j / (n : ℤ) * (n : ℤ) := by
    dsimp [t]
    have h := Int.ediv_mul_add_emod j n
    omega
  have hf' : (fun i => f (i + j)) = (fun i => f (i + t)) := by
    funext i
    have he : i + j = (i + t) + (j / (n : ℤ)) * (n : ℤ) := by omega
    rw [he]
    simpa using (hf.int_mul (j / (n : ℤ))) (i + t)
  rw [hf']
  have hdef (g : ℤ → X) : wordBlock g n = wl g 0 n := by simp [wordBlock, wl]
  have hw₁ : wordBlock f n = wl f 0 t.toNat ++ wl f t (n - t.toNat) := by
    rw [hdef]
    conv_lhs => rw [show n = t.toNat + (n - t.toNat) by omega, wl_add]
    rw [zero_add, ht]
  have hw₂ : wordBlock (fun i => f (i + t)) n =
      wl f t (n - t.toNat) ++ wl f 0 t.toNat := by
    rw [hdef]
    rw [wl_shift, zero_add]
    conv_lhs => rw [show n = (n - t.toNat) + t.toNat by omega, wl_add]
    have hsum : t + ((n - t.toNat : ℕ) : ℤ) = n := by omega
    rw [hsum]
    rw [← zero_add (n : ℤ), wd_per (g := (f, n)) hf]
  rw [hw₁, hw₂, mk_app, mk_app]
  exact isConj_iff.mpr ⟨(FreeGroup.mk (wl f 0 t.toNat))⁻¹, by group⟩

end WeightedCount

namespace WeightedCount

lemma periodic_shift_iff (f : ℤ → X) (j d : ℤ) :
    Function.Periodic (fun i => f (i + j)) d ↔ Function.Periodic f d := by
  constructor
  · intro hf t
    have := hf (t - j)
    dsimp only at this
    rwa [show t - j + d + j = t + d by omega, sub_add_cancel] at this
  · intro hf t
    change f (t + d + j) = f (t + j)
    rw [show t + d + j = t + j + d by omega, hf]

lemma periodic_reverse_iff (f : ℤ → X) (j d : ℤ) :
    Function.Periodic (fun i => iv (f (j - i))) d ↔ Function.Periodic f d := by
  constructor
  · intro hf t
    have h := congrArg iv (hf (j - t - d))
    simp only [iviv] at h
    rw [show j - (j - t - d + d) = t by omega, show j - (j - t - d) = t + d by omega] at h
    exact h.symm
  · intro hf t
    change iv (f (j - (t + d))) = iv (f (j - t))
    congr 1
    have h := hf (j - (t + d))
    rwa [show j - (t + d) + d = j - t by omega, eq_comm] at h

lemma unique_minimal_word_period {f : ℤ → X} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n)
    (hfm : Function.Periodic f (m : ℤ)) (hfn : Function.Periodic f (n : ℤ))
    (hmin_m : ∀ d : ℕ, 0 < d → d < m → ¬ Function.Periodic f (d : ℤ))
    (hmin_n : ∀ d : ℕ, 0 < d → d < n → ¬ Function.Periodic f (d : ℤ)) :
    m = n := by
  have hd := word_period_gcd hfm hfn
  have hd0 := Nat.gcd_pos_of_pos_left n hm
  have hm' : m.gcd n = m :=
    le_antisymm (Nat.le_of_dvd hm (Nat.gcd_dvd_left m n)) (le_of_not_gt fun h => hmin_m _ hd0 h hd)
  have hn' : m.gcd n = n :=
    le_antisymm (Nat.le_of_dvd hn (Nat.gcd_dvd_right m n)) (le_of_not_gt fun h => hmin_n _ hd0 h hd)
  exact hm'.symm.trans hn'

end WeightedCount

namespace WeightedCount

/-- The uniformly periodic family containing all cyclically reduced pure relators up to rank r. -/
def pureFamily (p r : ℕ) : Set Pw :=
  {g | ∃ n : ℕ, 0 < n ∧ n ≤ r ∧ g.2 = p * n ∧
    Function.Periodic g.1 (n : ℤ) ∧
    (∀ d : ℕ, 0 < d → d < n → ¬ Function.Periodic g.1 (d : ℤ)) ∧
    ∀ i : ℤ, g.1 (i + 1) ≠ iv (g.1 i)}

theorem pureFamily_clo {p r : ℕ} (hp : 0 < p) : Clo (pureFamily p r) := by
  intro g hg
  obtain ⟨n, hn, hnr, hl, hpn, hmin, hred⟩ := hg
  refine ⟨by rw [hl]; exact Nat.mul_pos hp hn, ?_, hred, ?_⟩
  · rw [hl, Nat.cast_mul]
    simpa [nsmul_eq_mul] using hpn.nsmul p
  · intro j
    constructor
    · refine ⟨n, hn, hnr, hl, (periodic_shift_iff _ _ _).mpr hpn, ?_, ?_⟩
      · exact fun d hd hd' h => hmin d hd hd' ((periodic_shift_iff _ _ _).mp h)
      · intro i
        simpa only [show i + 1 + j = i + j + 1 by omega] using hred (i + j)
    · refine ⟨n, hn, hnr, hl, (periodic_reverse_iff _ _ _).mpr hpn, ?_, ?_⟩
      · exact fun d hd hd' h => hmin d hd hd' ((periodic_reverse_iff _ _ _).mp h)
      · intro i h
        change iv (g.1 (j - (i + 1))) = iv (iv (g.1 (j - i))) at h
        simp only [iviv] at h
        apply hred (j - (i + 1))
        rw [show j - (i + 1) + 1 = j - i by omega]
        exact h.symm

theorem pureFamily_boundedSupport {p r : ℕ}
    (hp : 16 * (2 * r + 1) ≤ p) (x : F)
    (hx : x ∈ Subgroup.normalClosure (loop '' pureFamily p r)) :
    x ∈ Subgroup.normalClosure
      {w | ∃ g ∈ pureFamily p r, w = loop g ∧ g.2 ≤ 2 * x.norm} := by
  have hp0 : 0 < p := by omega
  refine normalClosure_boundedSupport _ (pureFamily_clo hp0) (2 * r) ?_ ?_ x hx
  · intro g hg f hf hmatch
    obtain ⟨n, hn, hnr, hglen, hgper, hgmin, _⟩ := hg
    obtain ⟨m, hm, hmr, hflen, hfper, hfmin, _⟩ := hf
    have hgf : g.1 = f.1 := eq_of_common_periodic_prefix hn hm hgper hfper
      (fun i hi => hmatch i (by omega))
    have hnm : n = m := unique_minimal_word_period hn hm hgper
      (hgf.symm ▸ hfper) hgmin (hgf.symm ▸ hfmin)
    exact Prod.ext hgf (by rw [hglen, hflen, hnm])
  · intro g hg
    obtain ⟨n, hn, _, hlen, _⟩ := hg
    rw [hlen]
    exact hp.trans (Nat.le_mul_of_pos_right _ hn)

end WeightedCount

namespace WeightedCount

theorem pureFamily_relativeBound {p r : ℕ} (hp : 16 * (2 * r + 1) ≤ p)
    (K : Subgroup F) [K.Normal]
    (hK : ∀ A : F, A.norm < r → A ^ p ∈ K)
    (x : F) (hx : x ∈ Subgroup.normalClosure (loop '' pureFamily p r))
    (hxK : x ∉ K) : p * r ≤ 2 * x.norm := by
  by_contra hBound
  apply hxK
  refine Subgroup.normalClosure_le_normal ?_ (pureFamily_boundedSupport hp x hx)
  rintro _ ⟨g, hg, rfl, hlen⟩
  obtain ⟨n, hn, hr, hpLen, hper, _⟩ := hg
  have hnr : n < r := by
    by_contra! h
    apply hBound
    exact (Nat.mul_le_mul_left p h).trans (hpLen ▸ hlen)
  let A := FreeGroup.mk (wordBlock g.1 n)
  have hAnorm : A.norm < r := lt_of_le_of_lt (by
    have h := FreeGroup.norm_mk_le (L₁ := wordBlock g.1 n)
    simpa [A, wordBlock] using h) hnr
  have hloop : loop g = A ^ p := by
    change FreeGroup.mk (wordBlock g.1 g.2) = (FreeGroup.mk (wordBlock g.1 n)) ^ p
    rw [hpLen, periodic_wordBlock_mul hper, FreeGroup.pow_mk]
  rw [hloop]
  exact hK A hAnorm

end WeightedCount

namespace WeightedCount

open FreeGroup

lemma cyclic_of_no_shorter (K : Subgroup F) (A : F)
    (hshort : ∀ B : F, B.norm < A.norm → ∀ k : ℤ,
      ¬ ∃ g, g * A * g⁻¹ * (B ^ k)⁻¹ ∈ K) : IsCyclicallyReduced A.toWord := by
  let L := A.toWord
  let C := reduceCyclically.conjugator L
  let R := reduceCyclically L
  have hL : C ++ R ++ invRev C = L :=
    reduceCyclically.conj_conjugator_reduceCyclically L
  have hA : mk C * mk R * (mk C)⁻¹ = A := by
    rw [inv_mk, mul_mk, mul_mk, hL, mk_toWord]
  have hR : IsCyclicallyReduced R :=
    reduceCyclically.isCyclicallyReduced isReduced_toWord
  have hC : C = [] := by
    by_contra hne
    have hpos : 0 < C.length := List.length_pos_iff.mpr hne
    have hlen := congrArg List.length hL
    simp only [List.length_append, invRev_length] at hlen
    have hlt : (mk R).norm < A.norm :=
      lt_of_le_of_lt norm_mk_le (by change R.length < L.length; omega)
    apply hshort (mk R) hlt 1
    refine ⟨(mk C)⁻¹, ?_⟩
    rw [zpow_one, ← hA]
    convert K.one_mem using 1 <;> group
  have hRL : R = L := by simpa [hC, invRev] using hL
  simpa only [hRL] using hR

def extendWord (l : List X) (i : ℤ) : X := l.getD (i % (l.length : ℤ)).toNat (0, true)

lemma extendWord_periodic (l : List X) : Function.Periodic (extendWord l) (l.length : ℤ) :=
  fun i => by simp only [extendWord, Int.add_emod_right]

lemma wordBlock_extendWord (l : List X) : wordBlock (extendWord l) l.length = l := by
  apply List.ext_getElem
  · simp [wordBlock]
  · intro i hi hj
    simp only [wordBlock, List.getElem_map, List.getElem_range, extendWord]
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj),
      Int.toNat_natCast, List.getD_eq_getElem _ _ hj]

lemma extendWord_reduced {l : List X} (hn : 0 < l.length) (hl : IsCyclicallyReduced l) (i : ℤ) :
    extendWord l (i + 1) ≠ iv (extendWord l i) := by
  let k := i % (l.length : ℤ)
  have hnz : 0 < (l.length : ℤ) := by exact_mod_cast hn
  have hk0 : 0 ≤ k := Int.emod_nonneg _ hnz.ne'
  have hkn : k < (l.length : ℤ) := Int.emod_lt_of_pos _ hnz
  have hk : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
  have hj : k.toNat < l.length := by omega
  have e : (i + 1) % (l.length : ℤ) = (k + 1) % (l.length : ℤ) := by
    rw [Int.add_emod, Int.add_emod k 1, Int.emod_emod]
  unfold extendWord
  change l.getD ((i + 1) % (l.length : ℤ)).toNat _ ≠ iv (l.getD k.toNat _)
  rw [e, List.getD_eq_getElem _ _ hj]
  by_cases h : k + 1 < (l.length : ℤ)
  · have hnext : k.toNat + 1 < l.length := by omega
    rw [Int.emod_eq_of_lt (by omega) h, show (k + 1).toNat = k.toNat + 1 by omega,
      List.getD_eq_getElem _ _ hnext]
    have hs := List.isChain_iff_getElem.mp hl.isReduced _ hnext
    intro he
    have h1 := hs (congrArg Prod.fst he).symm
    have h2 := congrArg Prod.snd he
    simp only [iv] at h2
    rw [← h1] at h2
    simp at h2
  · have he : k + 1 = (l.length : ℤ) := by omega
    rw [he, Int.emod_self, Int.toNat_zero, List.getD_eq_getElem _ _ hn]
    have ha : l[k.toNat] ∈ l.getLast? := by
      rw [List.getLast?_eq_getElem?, show l.length - 1 = k.toNat by omega,
        List.getElem?_eq_getElem hj]
      rfl
    have hb : l[0] ∈ l.head? := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hn]
      rfl
    intro hbad
    have h1 := hl.2 _ ha _ hb (congrArg Prod.fst hbad).symm
    have h2 := congrArg Prod.snd hbad
    simp only [iv] at h2
    rw [← h1] at h2
    simp at h2

theorem power_mem_pureFamily {p r : ℕ} (K : Subgroup F) (A : F)
    (hpos : 0 < A.norm) (hle : A.norm ≤ r)
    (hshort : ∀ B : F, B.norm < A.norm → ∀ k : ℤ,
      ¬ ∃ g, g * A * g⁻¹ * (B ^ k)⁻¹ ∈ K) :
    A ^ p ∈ loop '' pureFamily p r := by
  let g : Pw := (extendWord A.toWord, p * A.norm)
  have hper : Function.Periodic g.1 (A.norm : ℤ) := extendWord_periodic A.toWord
  have hblock : wordBlock g.1 A.norm = A.toWord := wordBlock_extendWord A.toWord
  have hmin : ∀ d : ℕ, 0 < d → d < A.norm → ¬ Function.Periodic g.1 (d : ℤ) := by
    intro d hd hlt hdper
    let n := A.norm.gcd d
    have hsmall : n < A.norm := (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)).trans_lt hlt
    obtain ⟨k, hkn⟩ := Nat.gcd_dvd_left A.norm d
    have he := periodic_wordBlock_mul (word_period_gcd hper hdper) k
    rw [Nat.mul_comm k n, ← hkn, hblock] at he
    let B := FreeGroup.mk (wordBlock g.1 n)
    have hB : B.norm < A.norm :=
      lt_of_le_of_lt (by simpa [B, wordBlock] using
        (FreeGroup.norm_mk_le (L₁ := wordBlock g.1 n))) hsmall
    have hA : A = B ^ k := by
      change A = (FreeGroup.mk (wordBlock g.1 n)) ^ k
      rw [FreeGroup.pow_mk, ← he, FreeGroup.mk_toWord]
    refine hshort B hB k ⟨1, ?_⟩
    rw [zpow_natCast, ← hA]
    simpa using K.one_mem
  refine ⟨g, ⟨A.norm, hpos, hle, rfl, hper, hmin,
    extendWord_reduced hpos (cyclic_of_no_shorter K A hshort)⟩, ?_⟩
  change FreeGroup.mk (wordBlock g.1 (p * A.norm)) = A ^ p
  rw [periodic_wordBlock_mul hper, hblock, ← FreeGroup.pow_mk, FreeGroup.mk_toWord]

end WeightedCount

namespace WeightedCount

open FreeGroup

theorem purePrefix_perimeter (K : ℕ → Subgroup F) (per : ℕ → F → Prop)
    (p m : ℕ) (hp : 16 * (2 * (m + 1) + 1) ≤ p)
    (hzero : K 0 = ⊥)
    (hstep : ∀ i < m + 1, K (i + 1) = Subgroup.normalClosure
      ((K i : Set F) ∪ {w | ∃ A, per i A ∧ w = A ^ p}))
    (hperiod : ∀ i A, per i A → A.norm = i + 1 ∧
      ∀ B : F, B.norm < A.norm → ∀ k : ℤ, ¬ ∃ g, g * A * g⁻¹ * (B ^ k)⁻¹ ∈ K i)
    (hshort : ∀ A : F, A.norm < m + 1 → A ^ p ∈ K m)
    (x : F) (hx : x ∈ K (m + 1)) (hxK : x ∉ K m) : p * (m + 1) ≤ 2 * x.norm := by
  have hnormal : (K m).Normal := by
    cases m with
    | zero => rw [hzero]; infer_instance
    | succ m => rw [hstep _ (by omega)]; exact Subgroup.normalClosure_normal
  apply pureFamily_relativeBound hp (K m) hshort x _ hxK
  let N := Subgroup.normalClosure (loop '' pureFamily p (m + 1))
  suffices ∀ i ≤ m + 1, K i ≤ N from this (m + 1) le_rfl hx
  intro i
  induction i with
  | zero => intro _; rw [hzero]; exact bot_le
  | succ i ih =>
    intro hi
    rw [hstep i (by omega)]
    apply Subgroup.normalClosure_le_normal
    rintro w (hw | ⟨A, hA, rfl⟩)
    · exact ih (by omega) hw
    · obtain ⟨hlen, ha⟩ := hperiod i A hA
      exact Subgroup.subset_normalClosure
        (power_mem_pureFamily (K i) A (by omega) (by omega) ha)

end WeightedCount

namespace WeightedCount

open FreeGroup

theorem pow_mem_of_conj_pow_mod (K : Subgroup F) [K.Normal]
    (A B g : F) (k : ℤ) (p : ℕ) (hB : B ^ p ∈ K)
    (h : g * A * g⁻¹ * (B ^ k)⁻¹ ∈ K) : A ^ p ∈ K := by
  let φ := QuotientGroup.mk' K
  have hb : φ B ^ p = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff (N := K) _).mpr hB
  have hconj : φ g * φ A * (φ g)⁻¹ = (φ B) ^ k := by
    have ha : φ (g * A * g⁻¹ * (B ^ k)⁻¹) = 1 := (QuotientGroup.eq_one_iff (N := K) _).mpr h
    simp only [_root_.map_mul, _root_.map_inv, map_zpow] at ha
    exact mul_inv_eq_one.mp ha
  have hk : ((φ B) ^ k) ^ p = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hb, one_zpow]
  rw [← hconj, conj_pow] at hk
  have hx : φ A ^ p = 1 := by
    calc
      φ A ^ p = (φ g)⁻¹ * (φ g * φ A ^ p * (φ g)⁻¹) * φ g := by group
      _ = 1 := by rw [hk, mul_one, inv_mul_cancel]
  exact (QuotientGroup.eq_one_iff (N := K) _).mp (by
    change φ (A ^ p) = 1
    rwa [map_pow])

end WeightedCount

namespace WeightedCount

open FreeGroup

/-- The pure prefix case in the parameter range covered by classical short overlaps.
The representation of a shorter word by an earlier period is the ancestor lemma `to_period`. -/
theorem purePrefix_perimeter_from_period_rep
    (K : ℕ → Subgroup F) (per : ℕ → F → Prop)
    (p m : ℕ) (hp : 16 * (2 * (m + 1) + 1) ≤ p)
    (hzero : K 0 = ⊥)
    (hstep : ∀ i < m + 1, K (i + 1) = Subgroup.normalClosure
      ((K i : Set F) ∪ {w | ∃ A, per i A ∧ w = A ^ p}))
    (hperiod : ∀ i A, per i A → A.norm = i + 1 ∧
      ∀ B : F, B.norm < A.norm → ∀ k : ℤ, ¬ ∃ g, g * A * g⁻¹ * (B ^ k)⁻¹ ∈ K i)
    (hrepr : ∀ A : F, A.norm ≤ m → A ∈ K m ∨
      ∃ j < m, ∃ B, per j B ∧ ∃ k : ℤ, ∃ g, g * A * g⁻¹ * (B ^ k)⁻¹ ∈ K m)
    (x : F) (hx : x ∈ K (m + 1)) (hxK : x ∉ K m) : p * (m + 1) ≤ 2 * x.norm := by
  have hnormal : (K m).Normal := by
    cases m with
    | zero => rw [hzero]; infer_instance
    | succ m => rw [hstep _ (by omega)]; exact Subgroup.normalClosure_normal
  refine purePrefix_perimeter K per p m hp hzero hstep hperiod ?_ x hx hxK
  have hmono : ∀ j ≤ m, K j ≤ K m := by
    intro j hj
    have hle (i : ℕ) (hi : j ≤ i) : i ≤ m → K j ≤ K i := by
      induction i, hi using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ i hi ih =>
        intro hlim
        refine le_trans (ih (by omega)) ?_
        intro y hy
        rw [hstep _ (by omega)]
        exact Subgroup.subset_normalClosure (Or.inl hy)
    exact hle m hj le_rfl
  intro A hA
  rcases hrepr A (by omega) with ha | ⟨j, hj, B, hB, k, g, hg⟩
  · exact Subgroup.pow_mem _ ha p
  · have hb : B ^ p ∈ K (j + 1) := by
      rw [hstep j (by omega)]
      exact Subgroup.subset_normalClosure (Or.inr ⟨B, hB, rfl⟩)
    exact pow_mem_of_conj_pow_mod (K m) A B g k p (hmono _ (by omega) hb) hg

end WeightedCount

namespace WeightedCount

open FreeGroup

/-- Bounded support in the pure prefix case when the exponent dominates the ranks. -/
theorem purePrefix_bounded_support (K : ℕ → Subgroup F) (per : ℕ → F → Prop)
    (p m h : ℕ) (hp : 16 * (2 * (m + 1) + 1) ≤ p) (hh : 2 ≤ h)
    (hzero : K 0 = ⊥)
    (hstep : ∀ i < m + 1, K (i + 1) = Subgroup.normalClosure
      ((K i : Set F) ∪ {w | ∃ A, per i A ∧ w = A ^ p}))
    (hperiod : ∀ i A, per i A → A.norm = i + 1 ∧
      ∀ B : F, B.norm < A.norm → ∀ k : ℤ, ¬ ∃ g, g * A * g⁻¹ * (B ^ k)⁻¹ ∈ K i)
    (hrepr : ∀ A : F, A.norm ≤ m → A ∈ K m ∨
      ∃ j < m, ∃ B, per j B ∧ ∃ k : ℤ, ∃ g, g * A * g⁻¹ * (B ^ k)⁻¹ ∈ K m)
    (x : F) (hx : x ∈ K (m + 1)) :
    x ∈ Subgroup.normalClosure ((K m : Set F) ∪
      {w | (∃ A, per m A ∧ w = A ^ p) ∧ w.norm ≤ h * x.norm}) := by
  by_cases hxK : x ∈ K m
  · exact Subgroup.subset_normalClosure (Or.inl hxK)
  · have hl := purePrefix_perimeter_from_period_rep K per p m hp hzero hstep hperiod hrepr
      x hx hxK
    rw [hstep _ (by omega)] at hx
    apply Subgroup.normalClosure_mono ?_ hx
    rintro w (hw | ⟨A, hA, rfl⟩)
    · exact Or.inl hw
    · obtain ⟨hAn, hAs⟩ := hperiod m A hA
      have hcyc := cyclic_of_no_shorter (K m) A hAs
      have hlen : (A ^ p).norm = p * A.norm := by
        simp [FreeGroup.norm, toWord_pow, (hcyc.flatten_replicate p).isReduced.reduce_eq,
          List.length_flatten]
      refine Or.inr ⟨⟨A, hA, rfl⟩, ?_⟩
      rw [hlen, hAn]
      exact hl.trans (Nat.mul_le_mul_right _ hh)

end WeightedCount

open WeightedCount FreeGroup in
/-- Every power of a word of length at most `r` lies in the closure of the powers of
primitive cyclically reduced words of length at most `r`. -/
theorem WeightedCount.pow_mem_pureClosure (p r : ℕ) : ∀ (k : ℕ) (A : FreeGroup (Fin 2)),
    A.norm = k → k ≤ r → A ^ p ∈ Subgroup.normalClosure (loop '' pureFamily p r) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro A hA hr
    by_cases h0 : A.norm = 0
    · rw [FreeGroup.norm_eq_zero.mp h0, one_pow]
      exact one_mem _
    by_cases hs : ∀ B : FreeGroup (Fin 2), B.norm < A.norm → ∀ k : ℤ,
        ¬ ∃ g, g * A * g⁻¹ * (B ^ k)⁻¹ ∈ (⊥ : Subgroup (FreeGroup (Fin 2)))
    · exact Subgroup.subset_normalClosure
        (power_mem_pureFamily ⊥ A (Nat.pos_of_ne_zero h0) (hA.le.trans hr) hs)
    · push Not at hs
      obtain ⟨B, hB, l, g, hg⟩ := hs
      haveI : (Subgroup.normalClosure (loop '' pureFamily p r)).Normal :=
        Subgroup.normalClosure_normal
      exact pow_mem_of_conj_pow_mod _ A B g l p
        (ih B.norm (hA ▸ hB) B rfl ((hB.le.trans hA.le).trans hr))
        ((bot_le : (⊥ : Subgroup (FreeGroup (Fin 2))) ≤ _) hg)

theorem OMA.solution : OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  unfold OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1_H1_R1_H1_R1_H1_R1.H3
  intro F N p r hp x hx hlen
  by_contra hxK
  haveI : (N p r).Normal := Subgroup.normalClosure_normal
  refine absurd (WeightedCount.pureFamily_relativeBound hp (N p r) ?_ x ?_ hxK) (not_le.mpr hlen)
  · intro A hA
    exact Subgroup.subset_normalClosure ⟨A, Nat.lt_succ_iff.mp hA, rfl⟩
  · refine Subgroup.normalClosure_le_normal ?_ hx
    rintro w ⟨A, hA, rfl⟩
    exact WeightedCount.pow_mem_pureClosure p (r + 1) A.norm A rfl hA
