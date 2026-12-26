import OMAStatements.S_mo_432492
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_432492

def orF (φ ψ : Fml) : Fml := .neg (.and (.neg φ) (.neg ψ))
def iffF (φ ψ : Fml) : Fml := .and (.neg (.and φ (.neg ψ))) (.neg (.and ψ (.neg φ)))
def exF (i : ℕ) (φ : Fml) : Fml := .neg (.all i (.neg φ))
def pairF (p a b q r : ℕ) : Fml :=
  .all q (iffF (.mem q p) (orF (.all r (iffF (.mem r q) (.eq r a)))
    (.all r (iffF (.mem r q) (orF (.eq r a) (.eq r b))))))
def relF (J a b p q r : ℕ) : Fml := exF p (.and (.mem p J) (pairF p a b q r))

variable {M : Type} {E : M → M → Prop}

@[simp] theorem sat_or (w : ℕ → M) (φ ψ) : Sat E w (orF φ ψ) ↔ (Sat E w φ ∨ Sat E w ψ) := by
  simp only [orF, Sat]; tauto
@[simp] theorem sat_iff (w : ℕ → M) (φ ψ) : Sat E w (iffF φ ψ) ↔ (Sat E w φ ↔ Sat E w ψ) := by
  simp only [iffF, Sat]; tauto
@[simp] theorem sat_ex (w : ℕ → M) (i φ) :
    Sat E w (exF i φ) ↔ ∃ x, Sat E (Function.update w i x) φ := by
  simp [exF, Sat]

theorem sat_pair (w : ℕ → M) (p a b q r : ℕ) (h1 : p ≠ q) (h2 : a ≠ q) (h3 : b ≠ q)
    (h4 : q ≠ r) (h5 : a ≠ r) (h6 : b ≠ r) :
    Sat E w (pairF p a b q r) ↔ IsPair E (w p) (w a) (w b) := by
  simp [pairF, Sat, IsPair, h1, h2, h3, h4, h5, h6]

theorem sat_rel (w : ℕ → M) (J p a b q r : ℕ) (h1 : p ≠ q) (h2 : a ≠ q) (h3 : b ≠ q)
    (h4 : q ≠ r) (h5 : a ≠ r) (h6 : b ≠ r) (h7 : J ≠ p) (h8 : a ≠ p) (h9 : b ≠ p) :
    Sat E w (relF J a b p q r) ↔ OMA.S_mo_432492.Rel E (w J) (w a) (w b) := by
  simp [relF, Sat, OMA.S_mo_432492.Rel, sat_pair, h1, h2, h3, h4, h5, h6, h7, h8, h9]

theorem typed_pair (σ : ℕ → ℕ) (p a b q r : ℕ) (h1 : σ p = σ a + 2) (h2 : σ b = σ a)
    (h3 : σ q = σ a + 1) (h4 : σ r = σ a) : Typed σ (pairF p a b q r) := by
  simp [pairF, orF, iffF, Typed, h1, h2, h3, h4]

theorem typed_rel (σ : ℕ → ℕ) (J p a b q r : ℕ) (h0 : σ J = σ a + 3) (h1 : σ p = σ a + 2)
    (h2 : σ b = σ a) (h3 : σ q = σ a + 1) (h4 : σ r = σ a) :
    Typed σ (relF J a b p q r) := by
  simp [relF, exF, Typed, typed_pair, h0, h1, h2, h3, h4]

/-- translation of the new membership -/
def T (σ : ℕ → ℕ) : Fml → Fml
  | .mem i j => exF (7 * σ j + 3) (.and
      (relF (7 * (σ j + 3) + 2) (7 * j) (7 * σ j + 3) (7 * (σ j + 2) + 4) (7 * (σ j + 1) + 5)
        (7 * σ j + 6)) (.mem (7 * i) (7 * σ j + 3)))
  | .eq i j => .eq (7 * i) (7 * j)
  | .neg φ => .neg (T σ φ)
  | .and φ ψ => .and (T σ φ) (T σ ψ)
  | .all i φ => .all (7 * i) (.neg (.and (.mem (7 * i) (7 * (σ i + 1) + 1)) (.neg (T σ φ))))

def ty (σ : ℕ → ℕ) (n : ℕ) : ℕ := if n % 7 = 0 then σ (n / 7) else n / 7

theorem ty0 (σ : ℕ → ℕ) (k : ℕ) : ty σ (7 * k) = σ k := by simp [ty]
theorem tyc (σ : ℕ → ℕ) (k c : ℕ) (h : 0 < c) (h' : c < 7) : ty σ (7 * k + c) = k := by
  have h1 : (7 * k + c) % 7 ≠ 0 := by omega
  have h2 : (7 * k + c) / 7 = k := by omega
  rw [ty, if_neg h1, h2]

theorem typed_T (σ : ℕ → ℕ) (φ : Fml) (h : Typed σ φ) : Typed (ty σ) (T σ φ) := by
  induction φ with
  | mem i j =>
    simp only [Typed] at h
    refine ⟨typed_rel _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_, ?_⟩ <;>
      simp only [Typed, ty0, tyc _ _ 1, tyc _ _ 2, tyc _ _ 3, tyc _ _ 4, tyc _ _ 5, tyc _ _ 6,
        Nat.reduceLT, h]
  | eq i j => simpa [T, Typed, ty0] using h
  | neg φ ih => exact ih h
  | and φ ψ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | all i φ ih =>
    refine ⟨?_, ih h⟩
    simp only [Typed, ty0, tyc _ _ 1, Nat.reduceLT]

theorem sat_T (σ : ℕ → ℕ) (A J : M) (φ : Fml) : ∀ (w : ℕ → M) (v : ℕ → {x // E x A}),
    (∀ k, w (7 * k) = (v k).1) → (∀ k, w (7 * k + 1) = A) → (∀ k, w (7 * k + 2) = J) →
    (Sat E w (T σ φ) ↔ Sat (NewMem E A J) v φ) := by
  induction φ with
  | mem i j =>
    intro w v h0 h1 h2
    simp only [T, sat_ex, Sat, NewMem]
    refine exists_congr fun z => ?_
    rw [sat_rel _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)]
    rw [Function.update_self, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), h0, h0, h2]
  | eq i j =>
    intro w v h0 h1 h2
    simp only [T, Sat, h0, Subtype.ext_iff]
  | neg φ ih =>
    intro w v h0 h1 h2
    simp only [T, Sat, ih w v h0 h1 h2]
  | and φ ψ ih1 ih2 =>
    intro w v h0 h1 h2
    simp only [T, Sat, ih1 w v h0 h1 h2, ih2 w v h0 h1 h2]
  | all i φ ih =>
    intro w v h0 h1 h2
    simp only [T, Sat]
    have key : ∀ x (hx : E x A), Sat E (Function.update w (7 * i) x) (T σ φ) ↔
        Sat (NewMem E A J) (Function.update v i ⟨x, hx⟩) φ := by
      intro x hx
      apply ih
      · intro k
        by_cases hk : k = i
        · subst hk; simp
        · rw [Function.update_of_ne (by omega), Function.update_of_ne hk, h0]
      · intro k; rw [Function.update_of_ne (by omega), h1]
      · intro k; rw [Function.update_of_ne (by omega), h2]
    have e : ∀ x, Function.update w (7 * i) x (7 * (σ i + 1) + 1) = A := by
      intro x; rw [Function.update_of_ne (by omega), h1]
    simp only [Function.update_self, e]
    constructor
    · rintro h ⟨x, hx⟩
      exact (key x hx).1 (by_contra fun hn => h x ⟨hx, hn⟩)
    · rintro h x ⟨hx, hn⟩
      exact hn ((key x hx).2 (h ⟨x, hx⟩))

theorem toNF (h : IsStrZ M E) (A J : M) (hJ : IsBij E A J) :
    IsNF {x // E x A} (NewMem E A J) := by
  obtain ⟨h1, h2, h3⟩ := hJ
  have mk : ∀ z, (∀ y, E y z → E y A) → ∃ b : {x // E x A}, ∀ x, NewMem E A J x b ↔ E x.1 z := by
    intro z hz
    obtain ⟨b, ⟨hb, hr⟩, -⟩ := h3 z hz
    refine ⟨⟨b, hb⟩, fun x => ⟨?_, fun hx => ⟨z, hr, hx⟩⟩⟩
    rintro ⟨z', hz', hx⟩
    rwa [(h1 b hb).unique hr hz']
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨m⟩ := h.nonempty
    obtain ⟨b, hb⟩ := h.separation (.neg (.eq 0 0)) ⟨fun _ => 0, rfl⟩ (fun _ => m) 0 A
    obtain ⟨c, -⟩ := mk b fun y hy => ((hb y).1 hy).1
    exact ⟨c⟩
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    obtain ⟨z, hz, -⟩ := h1 a ha
    obtain ⟨z', hz', -⟩ := h1 b hb
    have : z = z' := by
      apply h.ext
      intro x
      constructor
      · intro hx
        obtain ⟨t, ht, hxt⟩ := (hab ⟨x, h2 a z ha hz x hx⟩).1 ⟨z, hz, hx⟩
        rwa [(h1 b hb).unique hz' ht]
      · intro hx
        obtain ⟨t, ht, hxt⟩ := (hab ⟨x, h2 b z' hb hz' x hx⟩).2 ⟨z', hz', hx⟩
        rwa [(h1 a ha).unique hz ht]
    subst this
    exact Subtype.ext ((h3 z (h2 a z ha hz)).unique ⟨ha, hz⟩ ⟨hb, hz'⟩)
  · rintro φ ⟨σ, hσ⟩ v i
    let w : ℕ → M := fun n => if n % 7 = 0 then (v (n / 7)).1 else if n % 7 = 1 then A else J
    obtain ⟨b, hb⟩ := h.separation (T σ φ) ⟨ty σ, typed_T σ φ hσ⟩ w (7 * i) A
    obtain ⟨c, hc⟩ := mk b fun y hy => ((hb y).1 hy).1
    refine ⟨c, fun x => ?_⟩
    rw [hc, hb, and_iff_right x.2]
    apply sat_T
    · intro k
      by_cases hk : k = i
      · subst hk; simp
      · rw [Function.update_of_ne (by omega), Function.update_of_ne hk]; simp [w]
    · intro k
      rw [Function.update_of_ne (by omega)]
      have : (7 * k + 1) % 7 = 1 := by omega
      simp [w, this]
    · intro k
      rw [Function.update_of_ne (by omega)]
      have : (7 * k + 2) % 7 = 2 := by omega
      simp [w, this]

theorem noInj (h : IsStrZ M E) (A J : M) (hJ : IsBij E A J) :
    ¬ ∃ S, IsInjToSingletons E A S := by
  rintro ⟨S, s1, s2⟩
  obtain ⟨h1, h2, h3⟩ := hJ
  obtain ⟨D, hD⟩ := h.separation
    (exF 4 (exF 5 (exF 6 (.and (.mem 4 1) (.and (.all 10 (iffF (.mem 10 5) (.eq 10 0)))
      (.and (relF 3 4 5 7 8 9) (.and (relF 2 4 6 7 8 9) (.neg (.mem 0 6)))))))))
    ⟨fun n => if n = 0 ∨ n = 10 then 0 else if n = 1 ∨ n = 8 then 2 else if n = 7 then 3 else
      if n = 2 ∨ n = 3 then 4 else 1, by simp [exF, iffF, Typed, typed_rel]⟩
    (fun n => if n = 1 then A else if n = 2 then J else S) 0 A
  simp [Sat, sat_rel] at hD
  obtain ⟨d, ⟨hd, hdD⟩, -⟩ := h3 D fun y hy => ((hD y).1 hy).1
  obtain ⟨x, u, hx, hu, hS⟩ := s1 d hd
  have key : ¬ E x D := by
    intro hxD
    obtain ⟨-, y, hy, u', hu', hS', z, hz, hxz⟩ := (hD x).1 hxD
    have e : u' = u := h.ext _ _ fun r => (hu' r).trans (hu r).symm
    subst e
    have e2 := s2 _ _ _ hy hd hS' hS
    subst e2
    exact hxz ((h1 y hy).unique hdD hz ▸ hxD)
  exact key ((hD x).2 ⟨hx, d, hd, u, hu, hS, D, hdD, key⟩)

theorem pair_diag {p a b c : M} (h : IsPair E p a b) (h' : IsPair E p c c)
    (hp : ∀ a b, ∃ s, ∀ x, E x s ↔ x = a ∨ x = b) : a = b := by
  obtain ⟨s, hs⟩ := hp a b
  have h1 := (h' s).1 ((h s).2 (Or.inr hs))
  simp only [or_self] at h1
  exact ((h1 a).1 ((hs a).2 (Or.inl rfl))).trans ((h1 b).1 ((hs b).2 (Or.inr rfl))).symm

theorem ofNF (h : IsNF M E) : IsStrZ M E ∧ ∃ A J, IsBij E A J := by
  have hp : ∀ a b, ∃ c, ∀ x, E x c ↔ x = a ∨ x = b := by
    intro a b
    obtain ⟨c, hc⟩ := h.comprehension (orF (.eq 0 1) (.eq 0 2)) ⟨fun _ => 0, by simp [orF, Typed]⟩
      (fun n => if n = 1 then a else b) 0
    exact ⟨c, by simpa [Sat] using hc⟩
  have hs : ∀ a, ∃ c, ∀ x, E x c ↔ x = a := fun a => by simpa using hp a a
  refine ⟨⟨h.nonempty, h.ext, hp, ?_, ?_, ?_⟩, ?_⟩
  · intro a
    obtain ⟨c, hc⟩ := h.comprehension (exF 2 (.and (.mem 2 1) (.mem 0 2)))
      ⟨fun n => if n = 0 then 0 else if n = 1 then 2 else 1, by simp [exF, Typed]⟩ (fun _ => a) 0
    exact ⟨c, by simpa [Sat] using hc⟩
  · intro a
    obtain ⟨c, hc⟩ := h.comprehension (.all 2 (.neg (.and (.mem 2 0) (.neg (.mem 2 1)))))
      ⟨fun n => if n = 2 then 0 else 1, by simp [Typed]⟩ (fun _ => a) 0
    exact ⟨c, by simpa [Sat] using hc⟩
  · intro φ hφ v i a
    obtain ⟨b, hb⟩ := h.comprehension φ hφ v i
    obtain ⟨c, hc⟩ := h.comprehension (.and (.mem 0 1) (.mem 0 2))
      ⟨fun n => if n = 0 then 0 else 1, by simp [Typed]⟩ (fun n => if n = 1 then a else b) 0
    refine ⟨c, fun x => ?_⟩
    rw [← hb, hc]
    simp [Sat]
  · obtain ⟨m⟩ := h.nonempty
    obtain ⟨V, hV⟩ := h.comprehension (.eq 0 0) ⟨fun _ => 0, rfl⟩ (fun _ => m) 0
    obtain ⟨J, hJ⟩ := h.comprehension (exF 1 (pairF 0 1 1 2 3))
      ⟨fun n => if n = 0 then 2 else if n = 2 then 1 else 0, by
        simp only [exF, Typed]; apply typed_pair <;> simp⟩ (fun _ => m) 0
    simp [Sat] at hV
    simp [sat_pair] at hJ
    have hr : ∀ x z, OMA.S_mo_432492.Rel E J x z ↔ x = z := by
      intro x z
      constructor
      · rintro ⟨p, hpJ, hpp⟩
        obtain ⟨c, hc⟩ := (hJ p).1 hpJ
        exact pair_diag hpp hc hp
      · rintro rfl
        obtain ⟨s, hs1⟩ := hs x
        obtain ⟨p, hp1⟩ := hs s
        have : IsPair E p x x := by
          intro q
          rw [hp1]
          simp only [or_self]
          exact ⟨fun e => e ▸ hs1, fun e => h.ext _ _ fun r => (e r).trans (hs1 r).symm⟩
        exact ⟨p, (hJ p).2 ⟨x, this⟩, this⟩
    refine ⟨V, J, ?_, ?_, ?_⟩ <;> simp [hr, hV]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_432492.main := by
  refine ⟨fun M E h A J hJ => ⟨OMA_Helpers.toNF h A J hJ, OMA_Helpers.noInj h A J hJ⟩, ?_, ?_⟩
  · rintro ⟨M, E, h⟩
    exact ⟨M, E, OMA_Helpers.ofNF h⟩
  · rintro ⟨M, E, h, A, J, hJ⟩
    exact ⟨_, _, OMA_Helpers.toNF h A J hJ⟩
