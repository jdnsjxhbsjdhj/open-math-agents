import OMAReductions.R_oeis_a007980_R1

open Finset

-- Step oeis-a007980.R1.H1: hypothesis H1 of reduction oeis-a007980.R1.
-- Vendors the merged root proof proofs/oeis-a007980.lean verbatim (OMA.solution -> OMA.root;
-- statement import dropped because OMAReductions.R_oeis_a007980_R1 already imports it).
-- All credit for the mathematics goes to the original proof author. 
/-!
# The maximum number of regions cut out by cevians

The geometric arrangement lemmas below are adapted, with credit, from
@rodolfoquint's public contribution to OEIS A000212 in
https://github.com/lefttosolve2/open-math-agents/pull/37365, commit
7a6f852ff9a7803b21dc46306be841ad192b996a. The source definitions of a cevian
and its point set in that contribution come from @justusklocke-cloud.
The extremal argument is due to Sela Fried, Journal of Integer Sequences
29 (2026), Article 26.1.8.

This proof uses just the standard triangle. It also handles repeated
cevians and identifies the OEIS recurrence with the exact extremal count.
-/

namespace OMA.Gx

structure G (w : Fin 3 → ℝ × ℝ) where
  v : Fin 3
  e : ℝ × ℝ
  m : e ∈ openSegment ℝ (w (v + 1)) (w (v + 2))

def G.Rw {w : Fin 3 → ℝ × ℝ} (c : G w) : Set (ℝ × ℝ) :=
  segment ℝ (w c.v) c.e

lemma Qd (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

def C : Fin 3 → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (0, 1)

def o : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}

lemma Rv : IsOpen o := by
  have β : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have γ : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  have ζ : IsOpen {p : ℝ × ℝ | p.1 + p.2 < 1} :=
    isOpen_lt (continuous_fst.add continuous_snd) continuous_const
  exact β.inter (γ.inter ζ)

lemma Rq : Convex ℝ o := by
  intro p π q ρ a b ξ ο γ
  obtain ⟨η, θ, ι⟩ := π
  obtain ⟨κ, μ, ν⟩ := ρ
  refine ⟨?_, ?_, ?_⟩
  · change 0 < a * p.1 + b * q.1
    obtain rfl | β := eq_or_lt_of_le ξ
    · simp only [zero_mul, zero_add]
      have ζ : b = 1 := by linarith
      rw [ζ, one_mul]; exact κ
    · nlinarith
  · change 0 < a * p.2 + b * q.2
    obtain rfl | β := eq_or_lt_of_le ξ
    · simp only [zero_mul, zero_add]
      have ζ : b = 1 := by linarith
      rw [ζ, one_mul]; exact μ
    · nlinarith
  · change (a * p.1 + b * q.1) + (a * p.2 + b * q.2) < 1
    obtain rfl | β := eq_or_lt_of_le ξ
    · have ζ : b = 1 := by linarith
      rw [ζ]; linarith
    · nlinarith

noncomputable def Qx {n : ℕ} (c : Fin n → G C) : ℕ∞ :=
  ENat.card (ConnectedComponents ↥(o \ ⋃ i, (c i).Rw))

/-!
## 2. Coordinates, line equations, and pairwise intersections on the standard triangle
-/

def X (c : G C) : ℝ :=
  match c.v with
  | 0 => c.e.2
  | 1 => c.e.2
  | 2 => c.e.1

lemma l (c : G C) :
    0 < X c ∧ X c < 1 ∧
      c.e = match c.v with
        | 0 => (1 - X c, X c)
        | 1 => (0, X c)
        | 2 => (X c, 0) := by
  obtain ⟨u, v, κ, μ, ζ, γ⟩ := c.m
  obtain h | h | h := Qd c.v
  · rw [h] at γ
    have β : ((u : ℝ), (v : ℝ)) = c.e := by
      simpa [C] using γ
    have η : c.e.1 = u := congrArg Prod.fst β.symm
    have θ : c.e.2 = v := congrArg Prod.snd β.symm
    have ι : X c = v := by simp [X, h, θ]
    rw [h, ι]
    refine ⟨μ, by linarith, ?_⟩
    ext
    · simp [η]; linarith
    · simp [θ]
  · rw [h] at γ
    have β : ((0 : ℝ), (u : ℝ)) = c.e := by
      simpa [C] using γ
    have η : c.e.1 = 0 := congrArg Prod.fst β.symm
    have θ : c.e.2 = u := congrArg Prod.snd β.symm
    have ι : X c = u := by simp [X, h, θ]
    rw [h, ι]
    refine ⟨κ, by linarith, ?_⟩
    ext
    · simp [η]
    · simp [θ]
  · rw [h] at γ
    have β : ((v : ℝ), (0 : ℝ)) = c.e := by
      simpa [C] using γ
    have η : c.e.1 = v := congrArg Prod.fst β.symm
    have θ : c.e.2 = 0 := congrArg Prod.snd β.symm
    have ι : X c = v := by simp [X, h, η]
    rw [h, ι]
    refine ⟨μ, by linarith, ?_⟩
    ext
    · simp [η]
    · simp [θ]

lemma Rt {c₁ c₂ : G C}
    (θ : c₁.v = c₂.v) (η : X c₁ = X c₂) : c₁ = c₂ := by
  have γ := (l c₁).2.2
  have ζ := (l c₂).2.2
  have β : c₁.e = c₂.e := by
    rw [γ, ζ, θ, η]
  cases c₁; cases c₂
  simp only at θ β
  subst θ; subst β; rfl

def W (v : Fin 3) (t : ℝ) (β : 0 < t) (γ : t < 1) : G C where
  v := v
  e := match v with
    | 0 => (1 - t, t)
    | 1 => (0, t)
    | 2 => (t, 0)
  m := by
    fin_cases v
    · refine ⟨1 - t, t, by linarith, β, by ring, ?_⟩
      ext <;> simp [C]
    · refine ⟨t, 1 - t, β, by linarith, by ring, ?_⟩
      ext <;> simp [C]
    · refine ⟨1 - t, t, by linarith, β, by ring, ?_⟩
      ext <;> simp [C]

lemma Qa (v : Fin 3) (t : ℝ) (β : 0 < t) (γ : t < 1) :
    X (W v t β γ) = t := by
  fin_cases v <;> rfl

def A (c : G C) (p : ℝ × ℝ) : ℝ :=
  match c.v with
  | 0 => X c * p.1 - (1 - X c) * p.2
  | 1 => X c * (1 - p.1) - p.2
  | 2 => X c * (1 - p.2) - p.1

lemma Ql (c : G C) (p q : ℝ × ℝ) (s : ℝ) :
    A c ((1 - s) • p + s • q) = (1 - s) * A c p + s * A c q := by
  unfold A
  cases c.v using Fin.cases with
  | zero => simp; ring
  | succ i =>
    cases i using Fin.cases with
    | zero => simp; ring
    | succ j =>
      cases j using Fin.cases with
      | zero => simp; ring
      | succ k => exact Fin.elim0 k

lemma Qu (c : G C) : Continuous (A c) := by
  unfold A
  cases c.v using Fin.cases with
  | zero => fun_prop
  | succ i =>
    cases i using Fin.cases with
    | zero => fun_prop
    | succ j =>
      cases j using Fin.cases with
      | zero => fun_prop
      | succ k => exact Fin.elim0 k

lemma Rp (c : G C) :
    ∃ v : ℝ × ℝ, ∀ p (ε : ℝ), A c (p + ε • v) = A c p + ε := by
  unfold A
  cases c.v using Fin.cases with
  | zero => refine ⟨(1, -1), fun p ε => ?_⟩; simp; ring
  | succ i =>
    cases i using Fin.cases with
    | zero => refine ⟨(0, -1), fun p ε => ?_⟩; simp; ring
    | succ j =>
      cases j using Fin.cases with
      | zero => refine ⟨(-1, 0), fun p ε => ?_⟩; simp; ring
      | succ k => exact Fin.elim0 k

def E (c : G C) (s : ℝ) : ℝ × ℝ :=
  (1 - s) • C c.v + s • c.e

def w (c : G C) (p : ℝ × ℝ) : ℝ :=
  match c.v with
  | 0 => p.1 + p.2
  | 1 => 1 - p.1
  | 2 => 1 - p.2

lemma Qe (c : G C) {s : ℝ} (γ : 0 < s) (ζ : s < 1) :
    E c s ∈ o ∧ A c (E c s) = 0 := by
  obtain ⟨η, θ, β⟩ := l c
  obtain h | h | h := Qd c.v
  · rw [E, A, β, h]
    simp only [C, Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, zero_add]
    refine ⟨⟨by nlinarith, by nlinarith, by nlinarith⟩, by ring⟩
  · rw [E, A, β, h]
    simp only [C, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add]
    refine ⟨⟨by linarith, by nlinarith, by nlinarith⟩, by ring⟩
  · rw [E, A, β, h]
    simp only [C, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add]
    refine ⟨⟨by nlinarith, by linarith, by nlinarith⟩, by ring⟩

lemma Qy (c : G C) (s : ℝ) :
    w c (E c s) = s := by
  obtain ⟨_, _, β⟩ := l c
  obtain h | h | h := Qd c.v
  · rw [w, E, β, h]; simp [C]; ring
  · rw [w, E, β, h]; simp [C]
  · rw [w, E, β, h]; simp [C]

lemma Rh (c : G C) : Function.Injective (E c) := by
  intro s₁ s₂ h
  have := congrArg (w c) h
  simpa [Qy] using this

lemma Y {c : G C} {p : ℝ × ℝ}
    (ι : p ∈ o) (θ : A c p = 0) :
    0 < w c p ∧ w c p < 1 ∧ E c (w c p) = p := by
  obtain ⟨_, _, β⟩ := l c
  obtain ⟨γ, ζ, η⟩ := ι
  obtain h | h | h := Qd c.v
  · rw [A, h] at θ
    rw [w, E, β, h]
    refine ⟨by linarith, by linarith, ?_⟩
    ext <;> simp [C] <;> linarith
  · rw [A, h] at θ
    rw [w, E, β, h]
    refine ⟨by linarith, by linarith, ?_⟩
    ext <;> simp [C] <;> linarith
  · rw [A, h] at θ
    rw [w, E, β, h]
    refine ⟨by linarith, by linarith, ?_⟩
    ext <;> simp [C] <;> linarith

lemma Qo {c : G C} {p : ℝ × ℝ} (ν : p ∈ o) :
    p ∈ c.Rw ↔ A c p = 0 := by
  constructor
  · rintro ⟨u, v, ξ, ο, ι, rfl⟩
    have θ : u = 1 - v := by linarith
    rw [θ]
    have μ : (1 - v) • C c.v + v • c.e = E c v := rfl
    rw [μ]
    obtain ⟨_, _, β⟩ := l c
    rcases Qd c.v with h | h | h <;> (rw [A, E, β, h]; simp [C]; ring)
  · intro κ
    obtain ⟨ζ, η, γ⟩ := Y ν κ
    refine ⟨1 - w c p, w c p, by linarith, ζ.le, by ring, γ⟩

lemma Qf {c₁ c₂ : G C}
    (ρ : c₁.v = c₂.v) (ζ : c₁ ≠ c₂) {p : ℝ × ℝ} (π : p ∈ o) :
    ¬ (p ∈ c₁.Rw ∧ p ∈ c₂.Rw) := by
  rintro ⟨μ, ν⟩
  rw [Qo π] at μ ν
  have β : X c₁ ≠ X c₂ := fun γ => ζ (Rt ρ γ)
  obtain ⟨η, θ, ι⟩ := π
  obtain h | h | h := Qd c₁.v
  · have κ : c₂.v = 0 := ρ.symm.trans h
    rw [A, h] at μ; rw [A, κ] at ν
    have : (X c₁ - X c₂) * (p.1 + p.2) = 0 := by linarith
    obtain ξ | ο := mul_eq_zero.mp this
    · exact β (sub_eq_zero.mp ξ)
    · linarith
  · have κ : c₂.v = 1 := ρ.symm.trans h
    rw [A, h] at μ; rw [A, κ] at ν
    have : (X c₁ - X c₂) * (1 - p.1) = 0 := by linarith
    obtain ξ | ο := mul_eq_zero.mp this
    · exact β (sub_eq_zero.mp ξ)
    · linarith
  · have κ : c₂.v = 2 := ρ.symm.trans h
    rw [A, h] at μ; rw [A, κ] at ν
    have : (X c₁ - X c₂) * (1 - p.2) = 0 := by linarith
    obtain ξ | ο := mul_eq_zero.mp this
    · exact β (sub_eq_zero.mp ξ)
    · linarith

-- The three distinct-vertex cases share one skeleton: the crossing point is
-- (u/D, v/D) and uniqueness follows from the two line equations.
lemma Rx {c₁ c₂ : G C} (u v D : ℝ) (θ : 0 < D) (μ : 0 < u) (ν : 0 < v)
    (γ : u + v < D)
    (e1 : A c₁ (u / D, v / D) = 0) (e2 : A c₂ (u / D, v / D) = 0)
    (κ : ∀ x y : ℝ, A c₁ (x, y) = 0 → A c₂ (x, y) = 0 → x * D = u ∧ y * D = v) :
    ∃! p : ℝ × ℝ, p ∈ o ∧ p ∈ c₁.Rw ∧ p ∈ c₂.Rw := by
  have β : ((u / D, v / D) : ℝ × ℝ) ∈ o :=
    ⟨div_pos μ θ, div_pos ν θ, by rw [← add_div, div_lt_one θ]; exact γ⟩
  refine ⟨(u / D, v / D), ⟨β, (Qo β).mpr e1, (Qo β).mpr e2⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨ι, ζ, η⟩
  obtain ⟨ξ, ο⟩ := κ x y ((Qo ι).mp ζ) ((Qo ι).mp η)
  ext
  · change x = u / D
    rw [eq_div_iff θ.ne']; exact ξ
  · change y = v / D
    rw [eq_div_iff θ.ne']; exact ο

lemma Qq {c₁ c₂ : G C}
    (κ : c₁.v = 0) (μ : c₂.v = 1) :
    ∃! p : ℝ × ℝ, p ∈ o ∧ p ∈ c₁.Rw ∧ p ∈ c₂.Rw := by
  set a := X c₁
  set b := X c₂
  obtain ⟨β, γ, _⟩ := l c₁
  obtain ⟨ζ, η, _⟩ := l c₂
  set D := a + (1 - a) * b
  have ν : 0 < D := by nlinarith
  refine Rx ((1 - a) * b) (a * b) D ν (by nlinarith) (by nlinarith)
    (by dsimp only [D]; nlinarith) ?_ ?_ ?_
  · rw [A, κ]; field_simp [ν.ne']; dsimp only [a, b, D]; ring
  · rw [A, μ]; field_simp [ν.ne']; dsimp only [a, b, D]; ring
  · intro x y θ ι
    rw [A, κ] at θ
    rw [A, μ] at ι
    dsimp only [a, b, D] at θ ι ⊢
    constructor <;> nlinarith

lemma Qr {c₁ c₂ : G C}
    (κ : c₁.v = 0) (μ : c₂.v = 2) :
    ∃! p : ℝ × ℝ, p ∈ o ∧ p ∈ c₁.Rw ∧ p ∈ c₂.Rw := by
  set a := X c₁
  set b := X c₂
  obtain ⟨β, γ, _⟩ := l c₁
  obtain ⟨ζ, η, _⟩ := l c₂
  set D := (1 - a) + a * b
  have ν : 0 < D := by nlinarith
  refine Rx ((1 - a) * b) (a * b) D ν (by nlinarith) (by nlinarith)
    (by dsimp only [D]; nlinarith) ?_ ?_ ?_
  · rw [A, κ]; field_simp [ν.ne']; dsimp only [a, b, D]; ring
  · rw [A, μ]; field_simp [ν.ne']; dsimp only [a, b, D]; ring
  · intro x y θ ι
    rw [A, κ] at θ
    rw [A, μ] at ι
    dsimp only [a, b, D] at θ ι ⊢
    constructor <;> nlinarith

lemma Qs {c₁ c₂ : G C}
    (κ : c₁.v = 1) (μ : c₂.v = 2) :
    ∃! p : ℝ × ℝ, p ∈ o ∧ p ∈ c₁.Rw ∧ p ∈ c₂.Rw := by
  set a := X c₁
  set b := X c₂
  obtain ⟨β, γ, _⟩ := l c₁
  obtain ⟨ζ, η, _⟩ := l c₂
  set D := 1 - a * b
  have ν : 0 < D := by nlinarith
  refine Rx (b * (1 - a)) (a * (1 - b)) D ν (by nlinarith) (by nlinarith)
    (by dsimp only [D]; nlinarith) ?_ ?_ ?_
  · rw [A, κ]; field_simp [ν.ne']; dsimp only [a, b, D]; ring
  · rw [A, μ]; field_simp [ν.ne']; dsimp only [a, b, D]; ring
  · intro x y θ ι
    rw [A, κ] at θ
    rw [A, μ] at ι
    dsimp only [a, b, D] at θ ι ⊢
    constructor <;> nlinarith

lemma Qn {c₁ c₂ : G C} (ξ : c₁.v ≠ c₂.v) :
    ∃! p : ℝ × ℝ, p ∈ o ∧ p ∈ c₁.Rw ∧ p ∈ c₂.Rw := by
  rcases Qd c₁.v with ι | ι | ι <;> rcases Qd c₂.v with κ | κ | κ
  · exact (ξ (ι.trans κ.symm)).elim
  · exact Qq ι κ
  · exact Qr ι κ
  · obtain ⟨p, ⟨ν, ζ, γ⟩, β⟩ := Qq κ ι
    exact ⟨p, ⟨ν, γ, ζ⟩, fun q ⟨μ, η, θ⟩ => β q ⟨μ, θ, η⟩⟩
  · exact (ξ (ι.trans κ.symm)).elim
  · exact Qs ι κ
  · obtain ⟨p, ⟨ν, ζ, γ⟩, β⟩ := Qr κ ι
    exact ⟨p, ⟨ν, γ, ζ⟩, fun q ⟨μ, η, θ⟩ => β q ⟨μ, θ, η⟩⟩
  · obtain ⟨p, ⟨ν, ζ, γ⟩, β⟩ := Qs κ ι
    exact ⟨p, ⟨ν, γ, ζ⟩, fun q ⟨μ, η, θ⟩ => β q ⟨μ, θ, η⟩⟩
  · exact (ξ (ι.trans κ.symm)).elim

noncomputable def Qi (c₁ c₂ : G C) : ℝ × ℝ :=
  if h : c₁.v ≠ c₂.v then (Qn h).choose else (0, 0)

lemma Rd {c₁ c₂ : G C} (h : c₁.v ≠ c₂.v) :
    Qi c₁ c₂ ∈ o ∧ Qi c₁ c₂ ∈ c₁.Rw ∧ Qi c₁ c₂ ∈ c₂.Rw := by
  rw [Qi, dif_pos h]
  exact (Qn h).choose_spec.1

lemma Qg {c₁ c₂ : G C} {p : ℝ × ℝ}
    (h : c₁.v ≠ c₂.v) (ζ : p ∈ o) (β : p ∈ c₁.Rw) (γ : p ∈ c₂.Rw) :
    p = Qi c₁ c₂ := by
  rw [Qi, dif_pos h]
  exact (Qn h).choose_spec.2 p ⟨ζ, β, γ⟩

lemma Rb {c d : G C} (υ : c ≠ d)
    {s₁ t s₂ : ℝ} (ψ : 0 < t) (ω : t < 1) (φ : s₁ < t) (χ : t < s₂)
    (ζ : A d (E c t) = 0) :
    (decide (0 < A d (E c s₁))) ≠
      (decide (0 < A d (E c s₂))) := by
  set a := A d c.e - A d (C c.v)
  have κ : ∀ s : ℝ, A d (E c s) = a * (s - t) := by
    intro s
    have Α := Ql d (C c.v) c.e s
    have Β := Ql d (C c.v) c.e t
    change A d (E c s) = _ at Α
    change A d (E c t) = _ at Β
    dsimp only [a]; linarith
  have Γ : a ≠ 0 := by
    intro ξ
    have γ := Qe c ψ ω
    have β := Qe c (show 0 < t / 2 by linarith) (show t / 2 < 1 by linarith)
    have ς : E c t ∈ d.Rw := (Qo γ.1).mpr ζ
    have ρ : E c (t / 2) ∈ d.Rw :=
      (Qo β.1).mpr (by rw [κ, ξ, zero_mul])
    have π : E c t ∈ c.Rw := (Qo γ.1).mpr γ.2
    have ο : E c (t / 2) ∈ c.Rw := (Qo β.1).mpr β.2
    by_cases Δ : c.v = d.v
    · exact Qf Δ υ γ.1 ⟨π, ς⟩
    · have η := Qg Δ γ.1 π ς
      have θ := Qg Δ β.1 ο ρ
      have ι := Rh c (η.trans θ.symm)
      linarith
  rw [κ s₁, κ s₂]
  obtain μ | ν := lt_or_gt_of_ne Γ
  · have Α : 0 < a * (s₁ - t) := by nlinarith
    have Β : ¬ (0 < a * (s₂ - t)) := by nlinarith
    simp [Α, Β]
  · have Α : ¬ (0 < a * (s₁ - t)) := by nlinarith
    have Β : 0 < a * (s₂ - t) := by nlinarith
    simp [Α, Β]

/-!
## 3. Hyperplane arrangement regions via sign vectors
-/

def K (S : Finset (G C)) : Set (ℝ × ℝ) :=
  o \ ⋃ c ∈ S, c.Rw

noncomputable def J (S : Finset (G C)) (p : ℝ × ℝ) : S → Bool :=
  fun c => decide (0 < A c.1 p)

noncomputable def L (S : Finset (G C)) : Finset (S → Bool) := by
  classical
  exact univ.filter (fun σ => ∃ p ∈ K S, J S p = σ)

lemma Lm {S : Finset (G C)} {σ : S → Bool} : σ ∈ L S ↔ ∃ p ∈ K S, J S p = σ := by
  simp [L]

lemma Rr {S : Finset (G C)} {p : ℝ × ℝ} :
    p ∈ K S ↔ p ∈ o ∧ ∀ c ∈ S, A c p ≠ 0 := by
  simp only [K, Set.mem_diff, Set.mem_iUnion, not_exists]
  constructor
  · rintro ⟨θ, γ⟩
    exact ⟨θ, fun c η ζ => γ c η ((Qo θ).mpr ζ)⟩
  · rintro ⟨θ, γ⟩
    exact ⟨θ, fun c η β => γ c η ((Qo θ).mp β)⟩

lemma Qt (S : Finset (G C)) (σ : S → Bool) :
    IsOpen {p : ℝ × ℝ | p ∈ K S ∧ J S p = σ} := by
  have η : {p : ℝ × ℝ | p ∈ K S ∧ J S p = σ} =
      o ∩ ⋂ c : S, if σ c then {p | 0 < A c.1 p} else {p | A c.1 p < 0} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Rr]
    constructor
    · rintro ⟨⟨μ, θ⟩, γ⟩
      refine ⟨μ, fun c => ?_⟩
      have ι : decide (0 < A c.1 p) = σ c := congrFun γ c
      cases ζ : σ c
      · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_setOf_eq]
        rw [ζ, decide_eq_false_iff_not] at ι
        exact lt_of_le_of_ne (not_lt.mp ι) (θ c.1 c.2)
      · simp only [↓reduceIte, Set.mem_setOf_eq]
        rw [ζ, decide_eq_true_eq] at ι
        exact ι
    · rintro ⟨μ, β⟩
      refine ⟨⟨μ, fun c κ => ?_⟩, funext fun c => ?_⟩
      · have h := β ⟨c, κ⟩
        cases ζ : σ ⟨c, κ⟩ <;> simp only [ζ, Bool.false_eq_true, ↓reduceIte, Set.mem_setOf_eq] at h
        · exact ne_of_lt h
        · exact ne_of_gt h
      · have h := β c
        cases ζ : σ c <;> simp only [ζ, Bool.false_eq_true, ↓reduceIte, Set.mem_setOf_eq] at h
        · simp [J, not_lt.mpr h.le]
        · simp [J, h]
  rw [η]
  refine Rv.inter (isOpen_iInter_of_finite fun c => ?_)
  cases σ c
  · exact isOpen_lt (Qu c.1) continuous_const
  · exact isOpen_lt continuous_const (Qu c.1)

lemma Qw (S : Finset (G C)) (σ : S → Bool) :
    Convex ℝ {p : ℝ × ℝ | p ∈ K S ∧ J S p = σ} := by
  intro p ⟨Δ, χ⟩ q ⟨Ε, ψ⟩ a b ω Α υ
  have γ := (Rr.mp Δ).1
  have ζ := (Rr.mp Ε).1
  have π : a • p + b • q ∈ o := Rq γ ζ ω Α υ
  have ς : a = 1 - b := by linarith
  have ν : ∀ c : S, A c.1 (a • p + b • q) = a * A c.1 p + b * A c.1 q := by
    intro c
    rw [ς, Ql]
  have μ : ∀ c : S,
      (σ c = true → 0 < A c.1 (a • p + b • q)) ∧
      (σ c = false → A c.1 (a • p + b • q) < 0) := by
    intro c
    have ξ := congrFun χ c
    have ο := congrFun ψ c
    dsimp only [J] at ξ ο
    have θ := (Rr.mp Δ).2 c.1 c.2
    have κ := (Rr.mp Ε).2 c.1 c.2
    rw [ν c]
    constructor
    · intro Ζ
      rw [Ζ, decide_eq_true_eq] at ξ ο
      obtain rfl | β := eq_or_lt_of_le ω
      · have φ : b = 1 := by linarith
        rw [φ]; linarith
      · nlinarith
    · intro Γ
      rw [Γ, decide_eq_false_iff_not] at ξ ο
      have η : A c.1 p < 0 := lt_of_le_of_ne (not_lt.mp ξ) θ
      have ι : A c.1 q < 0 := lt_of_le_of_ne (not_lt.mp ο) κ
      obtain rfl | β := eq_or_lt_of_le ω
      · have φ : b = 1 := by linarith
        rw [φ]; linarith
      · nlinarith
  refine ⟨Rr.mpr ⟨π, fun c Β => ?_⟩, funext fun c => ?_⟩
  · cases ρ : σ ⟨c, Β⟩
    · exact ne_of_lt ((μ ⟨c, Β⟩).2 ρ)
    · exact ne_of_gt ((μ ⟨c, Β⟩).1 ρ)
  · cases ρ : σ c
    · simp [J, not_lt.mpr ((μ c).2 ρ).le]
    · simp [J, (μ c).1 ρ]

lemma Qz (S : Finset (G C)) :
    ENat.card (ConnectedComponents ↥(K S)) = ((L S).card : ℕ∞) := by
  classical
  have γ : ∀ σ : S → Bool,
      IsClopen {x : ↥(K S) | J S x.1 = σ} := by
    intro σ
    refine ⟨?_, ?_⟩
    · rw [← isOpen_compl_iff]
      have η : ({x : ↥(K S) | J S x.1 = σ})ᶜ =
          ⋃ τ : {τ : S → Bool // τ ≠ σ}, {x : ↥(K S) | J S x.1 = τ.1} := by
        ext x
        simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_iUnion]
        constructor
        · intro ρ; exact ⟨⟨J S x.1, ρ⟩, rfl⟩
        · rintro ⟨⟨τ, ρ⟩, h⟩; exact h ▸ ρ
      rw [η]
      refine isOpen_iUnion fun τ => ?_
      have ο : {x : ↥(K S) | J S x.1 = τ.1} =
          Subtype.val ⁻¹' {p : ℝ × ℝ | p ∈ K S ∧ J S p = τ.1} := by
        ext x; simp [x.2]
      rw [ο]
      exact (Qt S τ.1).preimage continuous_subtype_val
    · have ο : {x : ↥(K S) | J S x.1 = σ} =
          Subtype.val ⁻¹' {p : ℝ × ℝ | p ∈ K S ∧ J S p = σ} := by
        ext x; simp [x.2]
      rw [ο]
      exact (Qt S σ).preimage continuous_subtype_val
  have ς : ∀ x y : ↥(K S),
      connectedComponent x = connectedComponent y → J S x.1 = J S y.1 := by
    intro x y φ
    have ν : y ∈ connectedComponent x := φ ▸ mem_connectedComponent
    have ο : connectedComponent x ⊆ {z : ↥(K S) | J S z.1 = J S x.1} :=
      (γ (J S x.1)).connectedComponent_subset (by simp)
    exact (ο ν).symm
  let ι : ConnectedComponents ↥(K S) → ↥(L S) :=
    Quotient.lift
      (fun x : ↥(K S) =>
        (⟨J S x.1, by
          simp only [Lm]
          exact ⟨x.1, x.2, rfl⟩⟩ : ↥(L S)))
      (fun x y φ => Subtype.ext (ς x y φ))
  have κ : Function.Bijective ι := by
    constructor
    · intro a b π
      refine Quotient.inductionOn₂ a b (fun x y h => ?_) π
      have ξ : J S x.1 = J S y.1 := congrArg Subtype.val h
      apply Quotient.sound
      change connectedComponent x = connectedComponent y
      let F : Set (ℝ × ℝ) := {p | p ∈ K S ∧ J S p = J S x.1}
      have θ : F ⊆ K S := fun p ω => ω.1
      have ζ : IsPreconnected F := (Qw S (J S x.1)).isPreconnected
      let ψ : Set ↥(K S) := Subtype.val ⁻¹' F
      have β : IsPreconnected ψ := by
        rw [Topology.IsInducing.subtypeVal.isPreconnected_image.symm]
        have μ : Subtype.val '' ψ = F := by
          ext p
          simp only [ψ, Set.mem_image, Set.mem_preimage, Subtype.exists]
          constructor
          · rintro ⟨q, _, Α, rfl⟩; exact Α
          · intro ω; exact ⟨p, θ ω, ω, rfl⟩
        rw [μ]; exact ζ
      have υ : x ∈ ψ := ⟨x.2, rfl⟩
      have χ : y ∈ ψ := ⟨y.2, ξ.symm⟩
      exact connectedComponent_eq (β.subset_connectedComponent υ χ)
    · rintro ⟨σ, Β⟩
      simp only [Lm] at Β
      obtain ⟨p, ω, ξ⟩ := Β
      refine ⟨ConnectedComponents.mk ⟨p, ω⟩, Subtype.ext ξ⟩
  rw [ENat.card_congr (Equiv.ofBijective ι κ)]
  simp [ENat.card_eq_coe_fintype_card]

/-!
## 4. Zaslavsky insertion step
-/

noncomputable def Qj (S : Finset (G C)) (c : G C) : Finset (ℝ × ℝ) := by
  classical
  exact (S.filter (fun d => d.v ≠ c.v)).image (Qi c)

lemma Z {S : Finset (G C)} {c : G C} (κ : c ∉ S) {p : ℝ × ℝ} :
    p ∈ Qj S c ↔ p ∈ o ∧ p ∈ c.Rw ∧ ∃ d ∈ S, p ∈ d.Rw := by
  classical
  simp only [Qj, mem_image, mem_filter]
  constructor
  · rintro ⟨d, ⟨γ, η⟩, rfl⟩
    obtain ⟨μ, β, ζ⟩ := Rd η.symm
    exact ⟨μ, β, d, γ, ζ⟩
  · rintro ⟨μ, β, d, γ, ζ⟩
    have ι : c ≠ d := fun θ => κ (θ ▸ γ)
    have η : d.v ≠ c.v := fun θ =>
      Qf θ.symm ι μ ⟨β, ζ⟩
    exact ⟨d, ⟨γ, η⟩, (Qg η.symm μ β ζ).symm⟩

noncomputable def Qc (S : Finset (G C)) (c : G C) : Finset ℝ := by
  classical
  exact (Qj S c).image (w c)

lemma Rm {S : Finset (G C)} {c : G C} (ι : c ∉ S) :
    (Qc S c).card = (Qj S c).card := by
  classical
  unfold Qc
  refine card_image_of_injOn ?_
  intro p κ q μ β
  have γ := (Z ι).mp κ
  have ζ := (Z ι).mp μ
  have η := (Y γ.1 ((Qo γ.1).mp γ.2.1)).2.2
  have θ := (Y ζ.1 ((Qo ζ.1).mp ζ.2.1)).2.2
  rw [← η, ← θ, β]

lemma Ri {S : Finset (G C)} {c : G C} (γ : c ∉ S)
    {t : ℝ} (η : t ∈ Qc S c) : 0 < t ∧ t < 1 := by
  classical
  rw [Qc, mem_image] at η
  obtain ⟨p, ζ, rfl⟩ := η
  have β := (Z γ).mp ζ
  have h := Y β.1 ((Qo β.1).mp β.2.1)
  exact ⟨h.1, h.2.1⟩

lemma Qb {S : Finset (G C)} {c : G C} (ς : c ∉ S)
    {s : ℝ} (ο : 0 < s) (π : s < 1) :
    E c s ∈ K S ↔ s ∉ Qc S c := by
  classical
  have ζ := Qe c ο π
  have η : E c s ∈ c.Rw := (Qo ζ.1).mpr ζ.2
  rw [Rr]
  constructor
  · intro ⟨_, μ⟩ β
    rw [Qc, mem_image] at β
    obtain ⟨p, υ, κ⟩ := β
    have ν := (Z ς).mp υ
    have ξ : E c (w c p) = p :=
      (Y ν.1 ((Qo ν.1).mp ν.2.1)).2.2
    rw [κ] at ξ
    obtain ⟨d, θ, ι⟩ := ν.2.2
    rw [← ξ] at ι
    exact μ d θ ((Qo ζ.1).mp ι)
  · intro γ
    refine ⟨ζ.1, fun d θ ρ => γ ?_⟩
    have ι : E c s ∈ d.Rw := (Qo ζ.1).mpr ρ
    have υ : E c s ∈ Qj S c :=
      (Z ς).mpr ⟨ζ.1, η, d, θ, ι⟩
    rw [Qc, mem_image]
    exact ⟨E c s, υ, Qy c s⟩

lemma Rk : ∀ (n : ℕ) (T : Finset ℝ) (Η Δ : ℝ),
    Η < Δ → T.card = n → (∀ t ∈ T, Η < t ∧ t < Δ) →
    ∀ k : ℕ, k ≤ n →
      ∃ s : ℝ, Η < s ∧ s < Δ ∧ s ∉ T ∧ (T.filter (· < s)).card = k := by
  intro n
  induction n with
  | zero =>
    intro T Η Δ ν κ _ k Ε
    have Γ : T = ∅ := card_eq_zero.mp κ
    have ς : k = 0 := by omega
    subst Γ; subst ς
    exact ⟨(Η + Δ) / 2, by linarith, by linarith, by simp, by simp⟩
  | succ n ih =>
    intro T Η Δ ν κ Γ k Ε
    have φ : T.Nonempty := card_pos.mp (by omega)
    set m := T.max' φ
    have η : m ∈ T := max'_mem T φ
    have ξ : ∀ x ∈ T, x ≤ m := fun x Ζ => le_max' T x Ζ
    have ζ := Γ m η
    set V := T.erase m
    have β : V.card = n := by
      rw [card_erase_of_mem η, κ]; omega
    have γ : ∀ x ∈ V, Η < x ∧ x < m := fun x Ζ =>
      ⟨(Γ x (mem_of_mem_erase Ζ)).1,
       lt_of_le_of_ne (ξ x (mem_of_mem_erase Ζ)) (ne_of_mem_erase Ζ)⟩
    by_cases υ : k = n + 1
    · subst υ
      refine ⟨(m + Δ) / 2, by linarith, by linarith, ?_, ?_⟩
      · intro π
        have := ξ ((m + Δ) / 2) π
        linarith
      · have μ : T.filter (· < (m + Δ) / 2) = T := by
          apply filter_true_of_mem
          intro x Ζ
          have := ξ x Ζ
          linarith
        rw [μ, κ]
    · have ο : k ≤ n := by omega
      obtain ⟨s, ψ, ω, ι, θ⟩ := ih V Η m ζ.1 β γ k ο
      refine ⟨s, ψ, lt_trans ω ζ.2, ?_, ?_⟩
      · intro χ
        by_cases ρ : s = m
        · linarith
        · exact ι (mem_erase.mpr ⟨ρ, χ⟩)
      · have μ : T.filter (· < s) = V.filter (· < s) := by
          ext x
          simp only [mem_filter, V, mem_erase]
          constructor
          · rintro ⟨Α, Β⟩
            exact ⟨⟨by linarith, Α⟩, Β⟩
          · rintro ⟨⟨_, Α⟩, Β⟩
            exact ⟨Α, Β⟩
        rw [μ, θ]

noncomputable def Qh (S : Finset (G C)) (c : G C) :
    Finset (S → Bool) := by
  classical
  exact (L S).filter (fun σ =>
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ E c s ∈ K S ∧ J S (E c s) = σ)

lemma Rn {S : Finset (G C)} {c : G C} (Ü : c ∉ S) :
    (Qh S c).card = (Qj S c).card + 1 := by
  classical
  set T := Qc S c
  have π : ∀ t ∈ T, 0 < t ∧ t < 1 := fun t Þ => Ri Ü Þ
  have ξ : T.card = (Qj S c).card := Rm Ü
  have Æ : ∀ k : Fin (T.card + 1),
      ∃ s : ℝ, 0 < s ∧ s < 1 ∧ s ∉ T ∧ (T.filter (· < s)).card = k.val :=
    fun k => Rk T.card T 0 1 zero_lt_one rfl π k.val (Nat.le_of_lt_succ k.isLt)
  choose Ø ν ο η θ using Æ
  let f : Fin (T.card + 1) → (S → Bool) := fun k => J S (E c (Ø k))
  have φ : ∀ k : Fin (T.card + 1), f k ∈ Qh S c := by
    intro k
    have ω : E c (Ø k) ∈ K S :=
      (Qb Ü (ν k) (ο k)).mpr (η k)
    simp only [Qh, mem_filter, Lm]
    exact ⟨⟨E c (Ø k), ω, rfl⟩, Ø k, ν k, ο k, ω, rfl⟩
  have β : ∀ {s₁ s₂ : ℝ},
      0 < s₁ → s₁ < 1 → 0 < s₂ → s₂ < 1 → s₁ ∉ T → s₂ ∉ T →
      (T.filter (· < s₁)).card < (T.filter (· < s₂)).card →
      J S (E c s₁) ≠ J S (E c s₂) := by
    intro s₁ s₂ Τ Υ Χ Ψ Φ Ω Ê
    have Ο : s₁ < s₂ := by
      by_contra É
      push_neg at É
      have ΢ : T.filter (· < s₂) ⊆ T.filter (· < s₁) := by
        intro x ß
        rw [mem_filter] at ß ⊢
        exact ⟨ß.1, lt_of_lt_of_le ß.2 É⟩
      exact absurd (card_le_card ΢) (not_le_of_gt Ê)
    have ΢ : T.filter (· < s₁) ⊆ T.filter (· < s₂) := by
      intro x ß
      rw [mem_filter] at ß ⊢
      exact ⟨ß.1, lt_trans ß.2 Ο⟩
    have Δ : T.filter (· < s₁) ⊂ T.filter (· < s₂) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨΢, fun Å => by rw [Å] at Ê; exact lt_irrefl _ Ê⟩
    obtain ⟨t, Ñ, Ð⟩ := exists_of_ssubset Δ
    rw [mem_filter] at Ð Ñ
    have Ò : t ∈ T := Ñ.1
    have Η : t < s₂ := Ñ.2
    have Ζ : s₁ < t := by
      have Ç : s₁ ≤ t := not_lt.mp (fun h => Ð ⟨Ò, h⟩)
      exact lt_of_le_of_ne Ç (fun Å => Φ (Å ▸ Ò))
    have À : t ∈ Qc S c := Ò
    rw [Qc, mem_image] at À
    obtain ⟨p, Ý, Ô⟩ := À
    have Ì := (Z Ü).mp Ý
    have χ : E c t = p := by
      rw [← Ô]
      exact (Y Ì.1 ((Qo Ì.1).mp Ì.2.1)).2.2
    obtain ⟨d, Ã, Ä⟩ := Ì.2.2
    have Ë : c ≠ d := fun Å => Ü (Å ▸ Ã)
    have Θ : A d (E c t) = 0 := by
      rw [χ]
      exact (Qo Ì.1).mp Ä
    have Ε := π t Ò
    intro Å
    have Λ := congrFun Å ⟨d, Ã⟩
    exact Rb Ë Ε.1 Ε.2 Ζ Η Θ Λ
  have γ : ∀ {s₁ s₂ : ℝ},
      0 < s₁ → s₁ < 1 → 0 < s₂ → s₂ < 1 → s₁ ∉ T → s₂ ∉ T →
      (T.filter (· < s₁)).card = (T.filter (· < s₂)).card →
      J S (E c s₁) = J S (E c s₂) := by
    intro s₁ s₂ Τ Υ Χ Ψ Φ Ω Γ
    have ζ : ∀ {a b : ℝ}, a < b →
        (T.filter (· < a)).card = (T.filter (· < b)).card →
        ∀ t ∈ T, ¬ (a < t ∧ t < b) := by
      intro a b Á Å t Þ ⟨Â, Ó⟩
      have ΢ : T.filter (· < a) ⊆ T.filter (· < b) := by
        intro x ß; rw [mem_filter] at ß ⊢; exact ⟨ß.1, lt_trans ß.2 Á⟩
      have Ë : T.filter (· < a) ≠ T.filter (· < b) := by
        intro h
        have Μ : t ∈ T.filter (· < a) := h ▸ mem_filter.mpr ⟨Þ, Ó⟩
        rw [mem_filter] at Μ
        linarith
      have Ê := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨΢, Ë⟩)
      omega
    have ρ : E c s₁ ∈ K S := (Qb Ü Τ Υ).mpr Φ
    have ς : E c s₂ ∈ K S := (Qb Ü Χ Ψ).mpr Ω
    funext d
    by_contra Ë
    have Ν : A d.1 (E c s₁) ≠ 0 := (Rr.mp ρ).2 d.1 d.2
    have Ξ : A d.1 (E c s₂) ≠ 0 := (Rr.mp ς).2 d.1 d.2
    have Β : A d.1 (E c s₁) * A d.1 (E c s₂) < 0 := by
      by_cases Ú : 0 < A d.1 (E c s₁)
      · have Û : ¬ (0 < A d.1 (E c s₂)) := by
          intro Û; apply Ë; simp [J, Ú, Û]
        have Κ : A d.1 (E c s₂) < 0 := lt_of_le_of_ne (not_lt.mp Û) Ξ
        nlinarith
      · have Û : 0 < A d.1 (E c s₂) := by
          by_contra Û; apply Ë; simp [J, Ú, Û]
        have Ι : A d.1 (E c s₁) < 0 := lt_of_le_of_ne (not_lt.mp Ú) Ν
        nlinarith
    set á := A d.1 (E c s₁)
    set â := A d.1 (E c s₂)
    have μ : á - â ≠ 0 := by
      intro Ù
      have : á = â := sub_eq_zero.mp Ù
      rw [this] at Β
      nlinarith [sq_nonneg â]
    set α := á / (á - â)
    have Õ : 0 < α := by
      obtain Ú | Ú := lt_or_gt_of_ne Ν
      · have Û : 0 < â := by nlinarith
        exact div_pos_of_neg_of_neg Ú (by linarith)
      · have Û : â < 0 := by nlinarith
        exact div_pos Ú (by linarith)
    have Ö : α < 1 := by
      obtain Ú | Ú := lt_or_gt_of_ne Ν
      · have Û : 0 < â := by nlinarith
        rw [div_lt_one_of_neg (by linarith)]; linarith
      · have Û : â < 0 := by nlinarith
        rw [div_lt_one (by linarith)]; linarith
    set t := (1 - α) * s₁ + α * s₂
    have Ï : 0 < t := by nlinarith
    have Ð : t < 1 := by nlinarith
    have ι : E c t = (1 - α) • E c s₁ + α • E c s₂ := by
      ext <;> simp [E, t] <;> ring
    have Θ : A d.1 (E c t) = 0 := by
      rw [ι, Ql]
      change (1 - α) * á + α * â = 0
      dsimp only [α]
      field_simp [μ]
      ring
    have Ò : t ∈ T := by
      by_contra Α
      have ω := (Qb Ü Ï Ð).mpr Α
      exact (Rr.mp ω).2 d.1 d.2 Θ
    obtain Ê | rfl | È := lt_trichotomy s₁ s₂
    · exact ζ Ê Γ t Ò ⟨by nlinarith, by nlinarith⟩
    · exact Ë rfl
    · exact ζ È Γ.symm t Ò ⟨by nlinarith, by nlinarith⟩
  have υ : Function.Injective f := by
    intro k₁ k₂ Å
    by_contra Ë
    obtain Ê | È := lt_or_gt_of_ne (Fin.val_ne_of_ne Ë)
    · exact β (ν k₁) (ο k₁) (ν k₂) (ο k₂)
        (η k₁) (η k₂) (by rw [θ k₁, θ k₂]; exact Ê) Å
    · exact β (ν k₂) (ο k₂) (ν k₁) (ο k₁)
        (η k₂) (η k₁) (by rw [θ k₂, θ k₁]; exact È) Å.symm
  have κ : Qh S c = univ.image f := by
    ext σ
    simp only [mem_image, mem_univ, true_and]
    constructor
    · intro à
      simp only [Qh, mem_filter] at à
      obtain ⟨_, s, Í, Î, ω, Ρ⟩ := à
      have ψ : s ∉ T := (Qb Ü Í Î).mp ω
      have É : (T.filter (· < s)).card ≤ T.card := card_filter_le _ _
      let k : Fin (T.card + 1) := ⟨(T.filter (· < s)).card, Nat.lt_succ_of_le É⟩
      refine ⟨k, ?_⟩
      rw [← Ρ]
      exact γ (ν k) (ο k) Í Î (η k) ψ (θ k)
    · rintro ⟨k, rfl⟩
      exact φ k
  rw [κ, card_image_of_injective _ υ, card_fin, ξ]

open Classical in
lemma Rf {S : Finset (G C)} {c : G C} (Ì : c ∉ S) :
    (L (insert c S)).card = (L S).card + (Qj S c).card + 1 := by
  classical
  let Æ : (↥(insert c S) → Bool) → (↥S → Bool) :=
    fun τ d => τ ⟨d.1, mem_insert_of_mem d.2⟩
  let ς : (↥S → Bool) → Bool → (↥(insert c S) → Bool) :=
    fun σ b d => if h : d.1 ∈ S then σ ⟨d.1, h⟩ else b
  have π : ∀ σ b, Æ (ς σ b) = σ := by
    intro σ b; funext d; simp [Æ, ς, d.2]
  have θ : ∀ σ b, ς σ b ⟨c, mem_insert_self c S⟩ = b := by
    intro σ b; simp [ς, Ì]
  have ν : ∀ τ, ς (Æ τ) (τ ⟨c, mem_insert_self c S⟩) = τ := by
    intro τ; funext d
    by_cases h : d.1 ∈ S
    · simp [ς, Æ, h]
    · have Ν : d.1 = c := by
        obtain Ξ | Ζ := mem_insert.mp d.2
        · exact Ξ
        · exact (h Ζ).elim
      have Δ : d = ⟨c, mem_insert_self c S⟩ := Subtype.ext Ν
      rw [Δ]; simp [ς, Ì]
  have υ : ∀ σ, ς σ true ≠ ς σ false := by
    intro σ Ξ
    have := congrFun Ξ ⟨c, mem_insert_self c S⟩
    simp [ς, Ì] at this
  have κ : ∀ τ ∈ L (insert c S), Æ τ ∈ L S := by
    intro τ Ö
    simp only [Lm] at Ö ⊢
    obtain ⟨p, Ï, Θ⟩ := Ö
    have Φ : p ∈ K S := by
      rw [Rr] at Ï ⊢
      exact ⟨Ï.1, fun d Í => Ï.2 d (mem_insert_of_mem Í)⟩
    refine ⟨p, Φ, ?_⟩
    rw [← Θ]; funext d; rfl
  have η : ∀ σ ∈ L S,
      (ς σ true ∈ L (insert c S) ∧ ς σ false ∈ L (insert c S)) ↔
        σ ∈ Qh S c := by
    intro σ Õ
    constructor
    · rintro ⟨Ñ, Î⟩
      simp only [Lm] at Ñ Î
      obtain ⟨p, Ï, Â⟩ := Ñ
      obtain ⟨q, Ð, Ã⟩ := Î
      have χ : 0 < A c p := by
        have h := congrFun Â ⟨c, mem_insert_self c S⟩
        rw [θ] at h
        exact of_decide_eq_true h
      have ψ : A c q < 0 := by
        have h := congrFun Ã ⟨c, mem_insert_self c S⟩
        rw [θ] at h
        have Ο := not_lt.mp (of_decide_eq_false h)
        exact lt_of_le_of_ne Ο ((Rr.mp Ð).2 c (mem_insert_self c S))
      have Φ : p ∈ K S ∧ J S p = σ := by
        refine ⟨Rr.mpr ⟨(Rr.mp Ï).1,
          fun d Í => (Rr.mp Ï).2 d (mem_insert_of_mem Í)⟩, ?_⟩
        funext d
        have := congrFun Â ⟨d.1, mem_insert_of_mem d.2⟩
        simpa [J, ς, d.2] using this
      have Χ : q ∈ K S ∧ J S q = σ := by
        refine ⟨Rr.mpr ⟨(Rr.mp Ð).1,
          fun d Í => (Rr.mp Ð).2 d (mem_insert_of_mem Í)⟩, ?_⟩
        funext d
        have := congrFun Ã ⟨d.1, mem_insert_of_mem d.2⟩
        simpa [J, ς, d.2] using this
      set a := A c p / (A c p - A c q)
      have Κ : 0 < a := div_pos χ (by linarith)
      have Λ : a < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      set r := (1 - a) • p + a • q
      have Ω : r ∈ K S ∧ J S r = σ :=
        Qw S σ Φ Χ (by linarith) Κ.le (by ring)
      have Ψ : A c r = 0 := by
        rw [Ql]
        dsimp only [a]
        field_simp [show A c p - A c q ≠ 0 by linarith]
        ring
      obtain ⟨À, Á, Η⟩ := Y (Rr.mp Ω.1).1 Ψ
      simp only [Qh, mem_filter]
      exact ⟨Õ, w c r, À, Á, by rw [Η]; exact Ω.1, by rw [Η]; exact Ω.2⟩
    · intro Α
      simp only [Qh, mem_filter] at Α
      obtain ⟨_, s, À, Á, Ω, Θ⟩ := Α
      set r := E c s
      have Ψ : A c r = 0 := (Qe c À Á).2
      have Ε := Qt S σ
      have ω : r ∈ {p : ℝ × ℝ | p ∈ K S ∧ J S p = σ} := ⟨Ω, Θ⟩
      rw [Metric.isOpen_iff] at Ε
      obtain ⟨δ, Ó, Β⟩ := Ε r ω
      obtain ⟨v, Ò⟩ := Rp c
      set M := max |v.1| |v.2| + 1
      have Ê : 0 < M := by positivity
      set ε := δ / (2 * M)
      have Ô : 0 < ε := div_pos Ó (by positivity)
      have μ : ∀ t : ℝ, |t| ≤ ε → r + t • v ∈ Metric.ball r δ := by
        intro t Ñ
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        have È : |(r + t • v).1 - r.1| = |t| * |v.1| := by
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, add_sub_cancel_left, abs_mul]
        have É : |(r + t • v).2 - r.2| = |t| * |v.2| := by
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, add_sub_cancel_left, abs_mul]
        rw [È, É]
        have Ρ : |t| * |v.1| ≤ ε * M := by
          have : |v.1| ≤ M := by dsimp only [M]; linarith [le_max_left |v.1| |v.2|]
          nlinarith [abs_nonneg t, abs_nonneg v.1]
        have ΢ : |t| * |v.2| ≤ ε * M := by
          have : |v.2| ≤ M := by dsimp only [M]; linarith [le_max_right |v.1| |v.2|]
          nlinarith [abs_nonneg t, abs_nonneg v.2]
        have Ä : ε * M < δ := by
          dsimp only [ε]; field_simp [Ê.ne']; linarith
        exact max_lt (lt_of_le_of_lt Ρ Ä) (lt_of_le_of_lt ΢ Ä)
      have ο : r + ε • v ∈ {p : ℝ × ℝ | p ∈ K S ∧ J S p = σ} :=
        Β (μ ε (by rw [abs_of_pos Ô]))
      have ξ : r + (-ε) • v ∈ {p : ℝ × ℝ | p ∈ K S ∧ J S p = σ} :=
        Β (μ (-ε) (by rw [abs_neg, abs_of_pos Ô]))
      constructor
      · simp only [Lm]
        refine ⟨r + ε • v, ?_, ?_⟩
        · rw [Rr]
          refine ⟨(Rr.mp ο.1).1, fun d Í => ?_⟩
          obtain rfl | Μ := mem_insert.mp Í
          · rw [Ò, Ψ, zero_add]; exact Ô.ne'
          · exact (Rr.mp ο.1).2 d Μ
        · funext d
          by_cases h : d.1 ∈ S
          · simp only [ς, dif_pos h]
            exact congrFun ο.2 ⟨d.1, h⟩
          · have Ν : d.1 = c := by
              obtain Ξ | Ζ := mem_insert.mp d.2
              · exact Ξ
              · exact (h Ζ).elim
            simp only [ς, dif_neg h, J, Ν, Ò, Ψ, zero_add, Ô, decide_true]
      · simp only [Lm]
        refine ⟨r + (-ε) • v, ?_, ?_⟩
        · rw [Rr]
          refine ⟨(Rr.mp ξ.1).1, fun d Í => ?_⟩
          obtain rfl | Μ := mem_insert.mp Í
          · rw [Ò, Ψ, zero_add]; linarith
          · exact (Rr.mp ξ.1).2 d Μ
        · funext d
          by_cases h : d.1 ∈ S
          · simp only [ς, dif_pos h]
            exact congrFun ξ.2 ⟨d.1, h⟩
          · have Ν : d.1 = c := by
              obtain Ξ | Ζ := mem_insert.mp d.2
              · exact Ξ
              · exact (h Ζ).elim
            simp only [ς, dif_neg h, J, Ν, Ò, Ψ, zero_add]
            exact decide_eq_false (by linarith)
  have β : ∀ σ ∈ L S,
      ς σ true ∈ L (insert c S) ∨ ς σ false ∈ L (insert c S) := by
    intro σ Õ
    have Å := Õ
    simp only [Lm] at Å
    obtain ⟨p, Ï, Θ⟩ := Å
    by_cases Ç : A c p = 0
    · obtain ⟨À, Á, Η⟩ := Y (Rr.mp Ï).1 Ç
      have Â : σ ∈ Qh S c := by
        simp only [Qh, mem_filter]
        exact ⟨Õ, w c p, À, Á, by rw [Η]; exact Ï, by rw [Η]; exact Θ⟩
      exact Or.inl ((η σ Õ).mpr Â).1
    · have φ : p ∈ K (insert c S) := by
        rw [Rr]
        refine ⟨(Rr.mp Ï).1, fun d Í => ?_⟩
        obtain rfl | Μ := mem_insert.mp Í
        · exact Ç
        · exact (Rr.mp Ï).2 d Μ
      have ρ : J (insert c S) p = ς σ (decide (0 < A c p)) := by
        funext d
        by_cases h : d.1 ∈ S
        · simp only [ς, dif_pos h]
          exact congrFun Θ ⟨d.1, h⟩
        · have Ν : d.1 = c := by
            obtain Ξ | Ζ := mem_insert.mp d.2
            · exact Ξ
            · exact (h Ζ).elim
          simp only [ς, dif_neg h, J, Ν]
      cases Ë : decide (0 < A c p)
      · right; simp only [Lm]
        exact ⟨p, φ, by rw [← Ë]; exact ρ⟩
      · left; simp only [Lm]
        exact ⟨p, φ, by rw [← Ë]; exact ρ⟩
  have γ : ∀ σ ∈ L S,
      ((L (insert c S)).filter (fun τ => Æ τ = σ)).card =
        1 + if σ ∈ Qh S c then 1 else 0 := by
    intro σ Õ
    have Ι : (L (insert c S)).filter (fun τ => Æ τ = σ) ⊆
        {ς σ true, ς σ false} := by
      intro τ Ö
      rw [mem_filter] at Ö
      have Ξ := ν τ
      rw [Ö.2] at Ξ
      cases Ë : τ ⟨c, mem_insert_self c S⟩ <;>
        (rw [Ë] at Ξ; simp [← Ξ])
    by_cases Â : σ ∈ Qh S c
    · rw [if_pos Â]
      have Γ := (η σ Õ).mpr Â
      have Ξ : (L (insert c S)).filter (fun τ => Æ τ = σ) =
          {ς σ true, ς σ false} := by
        apply Subset.antisymm Ι
        intro τ Ö
        simp only [mem_insert, mem_singleton] at Ö
        obtain rfl | rfl := Ö
        · exact mem_filter.mpr ⟨Γ.1, π σ true⟩
        · exact mem_filter.mpr ⟨Γ.2, π σ false⟩
      rw [Ξ, card_pair (υ σ)]
    · rw [if_neg Â, add_zero]
      have ι : ¬ (ς σ true ∈ L (insert c S) ∧
          ς σ false ∈ L (insert c S)) := fun h => Â ((η σ Õ).mp h)
      obtain Ñ | Î := β σ Õ
      · have Τ : ς σ false ∉ L (insert c S) := fun h => ι ⟨Ñ, h⟩
        have Ξ : (L (insert c S)).filter (fun τ => Æ τ = σ) = {ς σ true} := by
          apply Subset.antisymm
          · intro τ Ö
            have Ζ := Ι Ö
            simp only [mem_insert, mem_singleton] at Ζ ⊢
            obtain rfl | rfl := Ζ
            · rfl
            · exact (Τ (mem_filter.mp Ö).1).elim
          · intro τ Ö
            rw [mem_singleton] at Ö; subst Ö
            exact mem_filter.mpr ⟨Ñ, π σ true⟩
        rw [Ξ, card_singleton]
      · have Υ : ς σ true ∉ L (insert c S) := fun h => ι ⟨h, Î⟩
        have Ξ : (L (insert c S)).filter (fun τ => Æ τ = σ) = {ς σ false} := by
          apply Subset.antisymm
          · intro τ Ö
            have Ζ := Ι Ö
            simp only [mem_insert, mem_singleton] at Ζ ⊢
            obtain rfl | rfl := Ζ
            · exact (Υ (mem_filter.mp Ö).1).elim
            · rfl
          · intro τ Ö
            rw [mem_singleton] at Ö; subst Ö
            exact mem_filter.mpr ⟨Î, π σ false⟩
        rw [Ξ, card_singleton]
  rw [card_eq_sum_card_fiberwise κ]
  rw [sum_congr rfl γ, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  have ζ : Qh S c ⊆ L S := filter_subset _ _
  rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr ζ]
  simp only [Nat.cast_id]
  rw [Rn Ì]
  omega

/-!
## 5. Exact region formula, double counting, Turan bound, and general position
-/

noncomputable def U (S : Finset (G C)) : Finset (ℝ × ℝ) := by
  classical
  exact ((S ×ˢ S).filter (fun p => p.1.v ≠ p.2.v)).image (fun p => Qi p.1 p.2)

noncomputable def Qk (S : Finset (G C)) (p : ℝ × ℝ) : ℕ := by
  classical
  exact (S.filter (fun c => p ∈ c.Rw)).card

lemma Ru {S : Finset (G C)} {p : ℝ × ℝ} :
    p ∈ U S ↔ p ∈ o ∧ ∃ c₁ ∈ S, ∃ c₂ ∈ S, c₁ ≠ c₂ ∧ p ∈ c₁.Rw ∧ p ∈ c₂.Rw := by
  classical
  simp only [U, mem_image, mem_filter, mem_product, Prod.exists]
  constructor
  · rintro ⟨c₁, c₂, ⟨⟨β, γ⟩, ζ⟩, rfl⟩
    obtain ⟨κ, θ, ι⟩ := Rd ζ
    exact ⟨κ, c₁, β, c₂, γ, fun h => ζ (congrArg G.v h), θ, ι⟩
  · rintro ⟨κ, c₁, β, c₂, γ, η, θ, ι⟩
    have ζ : c₁.v ≠ c₂.v := fun μ => Qf μ η κ ⟨θ, ι⟩
    exact ⟨c₁, c₂, ⟨⟨β, γ⟩, ζ⟩, (Qg ζ κ θ ι).symm⟩

lemma Qv {S : Finset (G C)} {p : ℝ × ℝ}
    (μ : p ∈ U S) : 2 ≤ Qk S p := by
  classical
  obtain ⟨_, c₁, γ, c₂, ζ, η, θ, ι⟩ := Ru.mp μ
  have β : ({c₁, c₂} : Finset (G C)) ⊆ S.filter (fun c => p ∈ c.Rw) := by
    intro c κ
    simp only [mem_insert, mem_singleton] at κ
    obtain rfl | rfl := κ
    · exact mem_filter.mpr ⟨γ, θ⟩
    · exact mem_filter.mpr ⟨ζ, ι⟩
  have := card_le_card β
  rwa [card_pair η] at this

lemma Re (S : Finset (G C)) :
    (L S).card = 1 + S.card + ∑ p ∈ U S, (Qk S p - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have μ : U ∅ = ∅ := by simp [U]
    rw [μ, sum_empty, card_empty]
    have ξ : L ∅ = univ := by
      ext σ
      simp only [Lm, mem_univ, iff_true]
      refine ⟨(1 / 4, 1 / 4), ?_, funext fun x => notMem_empty x.1 x.2 |>.elim⟩
      rw [Rr]
      exact ⟨⟨by norm_num, by norm_num, by norm_num⟩, fun c Ι => (notMem_empty c Ι).elim⟩
    rw [ξ, card_univ]
    simp
  | @insert c S Ι ih =>
    rw [Rf Ι, ih, card_insert_of_notMem Ι]
    have β : U S ⊆ U (insert c S) := by
      intro p Κ
      obtain ⟨Λ, c₁, υ, c₂, φ, Δ, Η, Θ⟩ := Ru.mp Κ
      exact Ru.mpr
        ⟨Λ, c₁, mem_insert_of_mem υ, c₂, mem_insert_of_mem φ, Δ, Η, Θ⟩
    have γ : Qj S c ⊆ U (insert c S) := by
      intro p Κ
      obtain ⟨Λ, χ, d, ψ, ω⟩ := (Z Ι).mp Κ
      exact Ru.mpr
        ⟨Λ, c, mem_insert_self c S, d, mem_insert_of_mem ψ,
          fun Α => Ι (Α ▸ ψ), χ, ω⟩
    have Ζ : ∀ p ∈ U (insert c S),
        Qk (insert c S) p - 1 =
          (Qk S p - 1) + if p ∈ Qj S c then 1 else 0 := by
      intro p Κ
      by_cases Ε : p ∈ Qj S c
      · rw [if_pos Ε]
        obtain ⟨Λ, χ, d, ψ, ω⟩ := (Z Ι).mp Ε
        have ζ : Qk (insert c S) p = Qk S p + 1 := by
          unfold Qk
          rw [filter_insert, if_pos χ, card_insert_of_notMem]
          intro ρ; exact Ι (mem_filter.mp ρ).1
        have η : 1 ≤ Qk S p := card_pos.mpr ⟨d, mem_filter.mpr ⟨ψ, ω⟩⟩
        omega
      · rw [if_neg Ε, add_zero]
        have ν : p ∉ c.Rw := by
          intro χ
          obtain ⟨Λ, c₁, υ, c₂, φ, Δ, Η, Θ⟩ := Ru.mp Κ
          obtain rfl | ο := mem_insert.mp υ
          · obtain rfl | π := mem_insert.mp φ
            · exact Δ rfl
            · exact Ε ((Z Ι).mpr ⟨Λ, χ, c₂, π, Θ⟩)
          · exact Ε ((Z Ι).mpr ⟨Λ, χ, c₁, ο, Η⟩)
        have ι : Qk (insert c S) p = Qk S p := by
          unfold Qk
          rw [filter_insert, if_neg ν]
        rw [ι]
    have θ : ∀ p ∈ U (insert c S), p ∉ U S → Qk S p - 1 = 0 := by
      intro p Κ ς
      have Γ : Qk S p ≤ 1 := by
        by_contra Β
        push_neg at Β
        obtain ⟨c₁, υ, c₂, φ, Δ⟩ := one_lt_card.mp Β
        rw [mem_filter] at υ φ
        have Λ := (Ru.mp Κ).1
        exact ς (Ru.mpr ⟨Λ, c₁, υ.1, c₂, φ.1, Δ, υ.2, φ.2⟩)
      omega
    have κ :
        ∑ p ∈ U (insert c S), (Qk (insert c S) p - 1) =
          (∑ p ∈ U S, (Qk S p - 1)) + (Qj S c).card := by
      rw [sum_congr rfl Ζ, sum_add_distrib]
      congr 1
      · exact (sum_subset β θ).symm
      · rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr γ]
        simp
    omega

lemma Rj (S : Finset (G C)) :
    ∑ p ∈ U S, Qk S p * (Qk S p - 1) =
      2 * ((S.filter (·.v = 0)).card * (S.filter (·.v = 1)).card +
           (S.filter (·.v = 1)).card * (S.filter (·.v = 2)).card +
           (S.filter (·.v = 2)).card * (S.filter (·.v = 0)).card) := by
  classical
  set P := (S ×ˢ S).filter (fun q => q.1.v ≠ q.2.v)
  have κ : ∀ q ∈ P, Qi q.1 q.2 ∈ U S := fun q Μ =>
    mem_image_of_mem _ Μ
  have γ : P.card =
      ∑ p ∈ U S, (P.filter (fun q => Qi q.1 q.2 = p)).card :=
    card_eq_sum_card_fiberwise κ
  have η : ∀ p ∈ U S,
      (P.filter (fun q => Qi q.1 q.2 = p)).card = Qk S p * (Qk S p - 1) := by
    intro p Λ
    have Ν := (Ru.mp Λ).1
    set Δ := S.filter (fun c => p ∈ c.Rw)
    have ψ : P.filter (fun q => Qi q.1 q.2 = p) = (Δ ×ˢ Δ).filter (fun q => q.1 ≠ q.2) := by
      ext ⟨c₁, c₂⟩
      simp only [P, Δ, mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨ς, υ⟩, χ⟩, ο⟩
        obtain ⟨_, Ζ, Η⟩ := Rd χ
        rw [ο] at Ζ Η
        exact ⟨⟨⟨ς, Ζ⟩, ⟨υ, Η⟩⟩, fun h => χ (congrArg G.v h)⟩
      · rintro ⟨⟨⟨ς, Ζ⟩, ⟨υ, Η⟩⟩, ω⟩
        have χ : c₁.v ≠ c₂.v := fun Ξ => Qf Ξ ω Ν ⟨Ζ, Η⟩
        exact ⟨⟨⟨ς, υ⟩, χ⟩, (Qg χ Ν Ζ Η).symm⟩
    rw [ψ]
    have ι : ((Δ ×ˢ Δ).filter (fun q => q.1 = q.2)).card = Δ.card := by
      have β : (Δ ×ˢ Δ).filter (fun q => q.1 = q.2) = Δ.image (fun c => (c, c)) := by
        ext ⟨a, b⟩
        simp only [mem_filter, mem_product, mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨Θ, _⟩, rfl⟩; exact ⟨a, Θ, rfl, rfl⟩
        · rintro ⟨c, Κ, rfl, rfl⟩; exact ⟨⟨Κ, Κ⟩, rfl⟩
      rw [β, card_image_of_injective _ (fun a b h => congrArg Prod.fst h)]
    have θ := card_filter_add_card_filter_not (s := Δ ×ˢ Δ) (p := fun q => q.1 = q.2)
    rw [card_product, ι] at θ
    have π : Δ.card * Δ.card = Δ.card + Δ.card * (Δ.card - 1) := by
      cases h : Δ.card with
      | zero => simp
      | succ k => simp [Nat.mul_succ]; ring
    change ((Δ ×ˢ Δ).filter (fun q => ¬ q.1 = q.2)).card = Δ.card * (Δ.card - 1)
    omega
  rw [← sum_congr rfl η, ← γ]
  -- Count P directly by vertex pairs
  set Α := S.filter (·.v = 0)
  set Β := S.filter (·.v = 1)
  set Γ := S.filter (·.v = 2)
  have μ : S = Α ∪ (Β ∪ Γ) := by
    ext c
    simp only [Α, Β, Γ, mem_union, mem_filter]
    constructor
    · intro Κ
      obtain h | h | h := Qd c.v
      · exact Or.inl ⟨Κ, h⟩
      · exact Or.inr (Or.inl ⟨Κ, h⟩)
      · exact Or.inr (Or.inr ⟨Κ, h⟩)
    · rintro (⟨Κ, _⟩ | ⟨Κ, _⟩ | ⟨Κ, _⟩) <;> exact Κ
  have ν : ((S ×ˢ S).filter (fun q => q.1.v = q.2.v)).card =
      Α.card * Α.card + Β.card * Β.card + Γ.card * Γ.card := by
    have ψ : (S ×ˢ S).filter (fun q => q.1.v = q.2.v) =
        (Α ×ˢ Α) ∪ ((Β ×ˢ Β) ∪ (Γ ×ˢ Γ)) := by
      ext ⟨a, b⟩
      simp only [Α, Β, Γ, mem_filter, mem_product, mem_union]
      constructor
      · rintro ⟨⟨Θ, Ι⟩, Ξ⟩
        obtain h | h | h := Qd a.v
        · exact Or.inl ⟨⟨Θ, h⟩, ⟨Ι, Ξ.symm.trans h⟩⟩
        · exact Or.inr (Or.inl ⟨⟨Θ, h⟩, ⟨Ι, Ξ.symm.trans h⟩⟩)
        · exact Or.inr (Or.inr ⟨⟨Θ, h⟩, ⟨Ι, Ξ.symm.trans h⟩⟩)
      · rintro (⟨⟨Θ, Ζ⟩, ⟨Ι, Η⟩⟩ | ⟨⟨Θ, Ζ⟩, ⟨Ι, Η⟩⟩ | ⟨⟨Θ, Ζ⟩, ⟨Ι, Η⟩⟩) <;>
          exact ⟨⟨Θ, Ι⟩, Ζ.trans Η.symm⟩
    rw [ψ]
    have ξ : Disjoint (Β ×ˢ Β) (Γ ×ˢ Γ) := by
      rw [disjoint_left]; rintro ⟨a, b⟩ Ζ Η
      simp only [Β, Γ, mem_product, mem_filter] at Ζ Η
      exact absurd (Ζ.1.2.symm.trans Η.1.2) (by decide)
    have φ : Disjoint (Α ×ˢ Α) ((Β ×ˢ Β) ∪ (Γ ×ˢ Γ)) := by
      rw [disjoint_left]; rintro ⟨a, b⟩ Ε ρ
      simp only [Α, Β, Γ, mem_union, mem_product, mem_filter] at Ε ρ
      obtain Ζ | Η := ρ
      · exact absurd (Ε.1.2.symm.trans Ζ.1.2) (by decide)
      · exact absurd (Ε.1.2.symm.trans Η.1.2) (by decide)
    rw [card_union_of_disjoint φ, card_union_of_disjoint ξ,
      card_product, card_product, card_product]
    omega
  have ζ : S.card = Α.card + Β.card + Γ.card := by
    have ξ : Disjoint Β Γ := by
      rw [disjoint_left]; intro a Ζ Η
      simp only [Β, Γ, mem_filter] at Ζ Η
      exact absurd (Ζ.2.symm.trans Η.2) (by decide)
    have φ : Disjoint Α (Β ∪ Γ) := by
      rw [disjoint_left]; intro a Ε ρ
      simp only [Α, Β, Γ, mem_union, mem_filter] at Ε ρ
      obtain Ζ | Η := ρ
      · exact absurd (Ε.2.symm.trans Ζ.2) (by decide)
      · exact absurd (Ε.2.symm.trans Η.2) (by decide)
    conv_lhs => rw [μ]
    rw [card_union_of_disjoint φ, card_union_of_disjoint ξ]
    omega
  have θ := card_filter_add_card_filter_not (s := S ×ˢ S) (p := fun q => q.1.v = q.2.v)
  rw [card_product, ν, ζ] at θ
  change ((S ×ˢ S).filter (fun q => ¬ q.1.v = q.2.v)).card = _
  nlinarith
lemma Rs (n : ℕ) :
    (n / 3) + ((n + 1) / 3) + ((n + 2) / 3) = n ∧
      (n / 3) * ((n + 1) / 3) + ((n + 1) / 3) * ((n + 2) / 3) + ((n + 2) / 3) * (n / 3) = n ^ 2 / 3 := by
  obtain ⟨q, rfl | rfl | rfl⟩ : ∃ q, n = 3 * q ∨ n = 3 * q + 1 ∨ n = 3 * q + 2 :=
    ⟨n / 3, by omega⟩
  · have γ : 3 * q / 3 = q := by omega
    have ζ : (3 * q + 1) / 3 = q := by omega
    have η : (3 * q + 2) / 3 = q := by omega
    have β : (3 * q) ^ 2 / 3 = 3 * q ^ 2 := by
      have : (3 * q) ^ 2 = 3 * (3 * q ^ 2) := by ring
      rw [this, Nat.mul_div_right _ (by norm_num)]
    rw [γ, ζ, η, β]
    constructor <;> ring
  · have γ : (3 * q + 1) / 3 = q := by omega
    have ζ : (3 * q + 1 + 1) / 3 = q := by omega
    have η : (3 * q + 1 + 2) / 3 = q + 1 := by omega
    have β : (3 * q + 1) ^ 2 / 3 = 3 * q ^ 2 + 2 * q := by
      have : (3 * q + 1) ^ 2 = 3 * (3 * q ^ 2 + 2 * q) + 1 := by ring
      rw [this]; omega
    rw [γ, ζ, η, β]
    constructor <;> ring
  · have γ : (3 * q + 2) / 3 = q := by omega
    have ζ : (3 * q + 2 + 1) / 3 = q + 1 := by omega
    have η : (3 * q + 2 + 2) / 3 = q + 1 := by omega
    have β : (3 * q + 2) ^ 2 / 3 = 3 * q ^ 2 + 4 * q + 1 := by
      have : (3 * q + 2) ^ 2 = 3 * (3 * q ^ 2 + 4 * q + 1) + 1 := by ring
      rw [this]; omega
    rw [γ, ζ, η, β]
    constructor <;> ring

lemma Qm (F : Finset ℝ) (k : ℕ) :
    ∃ f : Fin k → ℝ, Function.Injective f ∧ ∀ i, 0 < f i ∧ f i < 1 ∧ f i ∉ F := by
  classical
  induction k with
  | zero =>
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨f, ζ, β⟩ := ih
    let B : Finset ℝ := F ∪ univ.image f
    have θ : (Set.Ioo (0 : ℝ) 1).Infinite := Set.Ioo_infinite zero_lt_one
    obtain ⟨x, η, γ⟩ := (θ.diff (finite_toSet B)).nonempty
    simp only [Set.mem_Ioo, mem_coe, B, mem_union, mem_image,
      mem_univ, true_and, not_or, not_exists] at η γ
    let g : Fin (k + 1) → ℝ := Fin.snoc f x
    refine ⟨g, ?_, ?_⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases (fun _ => rfl) (fun j' h => ?_) j
        simp only [g, Fin.snoc_last, Fin.snoc_castSucc] at h
        exact (γ.2 j' h.symm).elim
      · refine Fin.lastCases (fun h => ?_) (fun j' h => ?_) j
        · simp only [g, Fin.snoc_last, Fin.snoc_castSucc] at h
          exact (γ.2 i' h).elim
        · simp only [g, Fin.snoc_castSucc] at h
          exact congrArg Fin.castSucc (ζ h)
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [g, Fin.snoc_last]
        exact ⟨η.1, η.2, γ.1⟩
      · simp only [g, Fin.snoc_castSucc]
        exact β i'

lemma Ra (n : ℕ) :
    ∃ c : Fin n → G C, Function.Injective c ∧
      Qx c = ((1 + n + n ^ 2 / 3 : ℕ) : ℕ∞) := by
  classical
  set Ú := n / 3
  set Û := (n + 1) / 3
  set Ü := (n + 2) / 3
  obtain ⟨Κ, ω⟩ := Rs n
  obtain ⟨Ì, ξ, θ⟩ := Qm ∅ Ú
  obtain ⟨Í, ο, ι⟩ := Qm ∅ Û
  let É : Fin Ú → G C := fun i => W 0 (Ì i) (θ i).1 (θ i).2.1
  let Ê : Fin Û → G C := fun j => W 1 (Í j) (ι j).1 (ι j).2.1
  let F : Finset ℝ :=
    (univ : Finset (Fin Ú × Fin Û)).image
      (fun ij => let p := Qi (É ij.1) (Ê ij.2); p.1 / (1 - p.2))
  obtain ⟨Î, π, μ⟩ := Qm F Ü
  let Ë : Fin Ü → G C := fun k => W 2 (Î k) (μ k).1 (μ k).2.1
  let Η : Fin Ú ⊕ Fin Û ⊕ Fin Ü ≃ Fin n :=
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
      (finSumFinEquiv.trans (finCongr (by omega)))
  let g : Fin Ú ⊕ Fin Û ⊕ Fin Ü → G C
    | Sum.inl i => É i
    | Sum.inr (Sum.inl j) => Ê j
    | Sum.inr (Sum.inr k) => Ë k
  have χ : Function.Injective g := by
    intro a b Ο
    rcases a with i | (j | k) <;> rcases b with i' | (j' | k')
    · have Ô := congrArg X Ο
      simp only [g, É, Qa] at Ô
      exact congrArg Sum.inl (ξ Ô)
    · have Ö := congrArg G.v Ο; simp [g, É, Ê, W] at Ö
    · have Ö := congrArg G.v Ο; simp [g, É, Ë, W] at Ö
    · have Ö := congrArg G.v Ο; simp [g, É, Ê, W] at Ö
    · have Ô := congrArg X Ο
      simp only [g, Ê, Qa] at Ô
      exact congrArg (Sum.inr ∘ Sum.inl) (ο Ô)
    · have Ö := congrArg G.v Ο; simp [g, Ê, Ë, W] at Ö
    · have Ö := congrArg G.v Ο; simp [g, É, Ë, W] at Ö
    · have Ö := congrArg G.v Ο; simp [g, Ê, Ë, W] at Ö
    · have Ô := congrArg X Ο
      simp only [g, Ë, Qa] at Ô
      exact congrArg (Sum.inr ∘ Sum.inr) (π Ô)
  let c : Fin n → G C := g ∘ Η.symm
  have ς : Function.Injective c := χ.comp Η.symm.injective
  let S : Finset (G C) := univ.image c
  have ν : S.card = n := by
    rw [card_image_of_injective _ ς, card_fin]
  have ρ : S = univ.image g := by
    ext x
    simp only [S, mem_image, mem_univ, true_and, c, Function.comp_apply]
    exact ⟨fun ⟨i, Ó⟩ => ⟨Η.symm i, Ó⟩, fun ⟨a, Ò⟩ => ⟨Η a, by simpa using Ò⟩⟩
  have Μ : (S.filter (·.v = 0)).card = Ú := by
    have ΢ : S.filter (·.v = 0) = univ.image É := by
      ext x
      rw [ρ]
      simp only [mem_filter, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨⟨a, rfl⟩, Ö⟩
        obtain i | (j | k) := a
        · exact ⟨i, rfl⟩
        · simp [g, Ê, W] at Ö
        · simp [g, Ë, W] at Ö
      · rintro ⟨i, rfl⟩
        exact ⟨⟨Sum.inl i, rfl⟩, rfl⟩
    rw [΢, card_image_of_injective _ (fun i j h => by
      have Ô := congrArg X h; simp only [É, Qa] at Ô; exact ξ Ô),
      card_fin]
  have Ν : (S.filter (·.v = 1)).card = Û := by
    have ΢ : S.filter (·.v = 1) = univ.image Ê := by
      ext x
      rw [ρ]
      simp only [mem_filter, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨⟨a, rfl⟩, Ö⟩
        obtain i | (j | k) := a
        · simp [g, É, W] at Ö
        · exact ⟨j, rfl⟩
        · simp [g, Ë, W] at Ö
      · rintro ⟨j, rfl⟩
        exact ⟨⟨Sum.inr (Sum.inl j), rfl⟩, rfl⟩
    rw [΢, card_image_of_injective _ (fun i j h => by
      have Ô := congrArg X h; simp only [Ê, Qa] at Ô; exact ο Ô),
      card_fin]
  have Ξ : (S.filter (·.v = 2)).card = Ü := by
    have ΢ : S.filter (·.v = 2) = univ.image Ë := by
      ext x
      rw [ρ]
      simp only [mem_filter, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨⟨a, rfl⟩, Ö⟩
        obtain i | (j | k) := a
        · simp [g, É, W] at Ö
        · simp [g, Ê, W] at Ö
        · exact ⟨k, rfl⟩
      · rintro ⟨k, rfl⟩
        exact ⟨⟨Sum.inr (Sum.inr k), rfl⟩, rfl⟩
    rw [΢, card_image_of_injective _ (fun i j h => by
      have Ô := congrArg X h; simp only [Ë, Qa] at Ô; exact π Ô),
      card_fin]
  have ψ : ∀ p ∈ U S, Qk S p = 2 := by
    intro p Ô
    have Τ := Qv Ô
    have Φ : Qk S p ≤ 2 := by
      by_contra Υ
      push_neg at Υ
      have Õ := (Ru.mp Ô).1
      set È := S.filter (fun x => p ∈ x.Rw)
      have Α : Set.InjOn G.v (È : Set (G C)) := by
        intro x Ø y Ù Ç
        by_contra Χ
        exact Qf Ç Χ Õ
          ⟨(mem_filter.mp Ø).2, (mem_filter.mp Ù).2⟩
      have β : (È.image G.v).card = È.card :=
        card_image_of_injOn Α
      have γ : È.image G.v ⊆ univ := subset_univ _
      have η : È.image G.v = univ := by
        apply eq_of_subset_of_card_le γ
        rw [card_fin, β]
        exact Υ
      have Β : (0 : Fin 3) ∈ È.image G.v := η ▸ mem_univ _
      have Γ : (1 : Fin 3) ∈ È.image G.v := η ▸ mem_univ _
      have Δ : (2 : Fin 3) ∈ È.image G.v := η ▸ mem_univ _
      obtain ⟨x0, Ä, Á⟩ := mem_image.mp Β
      obtain ⟨x1, Å, Â⟩ := mem_image.mp Γ
      obtain ⟨x2, Æ, Ã⟩ := mem_image.mp Δ
      rw [mem_filter, ρ, mem_image] at Ä Å Æ
      obtain ⟨⟨a0, _, rfl⟩, Ψ⟩ := Ä
      obtain ⟨⟨a1, _, rfl⟩, Ω⟩ := Å
      obtain ⟨⟨a2, _, rfl⟩, À⟩ := Æ
      obtain ⟨i, rfl⟩ : ∃ i, a0 = Sum.inl i := by
        obtain i | (j | k) := a0
        · exact ⟨i, rfl⟩
        · simp [g, Ê, W] at Á
        · simp [g, Ë, W] at Á
      obtain ⟨j, rfl⟩ : ∃ j, a1 = Sum.inr (Sum.inl j) := by
        obtain i' | (j | k) := a1
        · simp [g, É, W] at Â
        · exact ⟨j, rfl⟩
        · simp [g, Ë, W] at Â
      obtain ⟨k, rfl⟩ : ∃ k, a2 = Sum.inr (Sum.inr k) := by
        obtain i' | (j' | k) := a2
        · simp [g, É, W] at Ã
        · simp [g, Ê, W] at Ã
        · exact ⟨k, rfl⟩
      have Ε : p = Qi (É i) (Ê j) :=
        Qg (show (0 : Fin 3) ≠ 1 by decide) Õ Ψ Ω
      have φ := (Qo Õ).mp À
      change A (Ë k) p = 0 at φ
      rw [A] at φ
      have Λ : (Ë k).v = 2 := rfl
      rw [Λ, Qa] at φ
      have Θ : 1 - p.2 ≠ 0 := by rcases Õ with ⟨Ï, Ð, Ñ⟩; linarith
      have υ : Î k = p.1 / (1 - p.2) := by
        rw [eq_div_iff Θ]; linarith
      have κ : Î k ∈ F := by
        rw [υ, Ε]
        exact mem_image.mpr ⟨(i, j), mem_univ _, rfl⟩
      exact (μ k).2.2 κ
    omega
  have ζ : ∑ p ∈ U S, (Qk S p - 1) = n ^ 2 / 3 := by
    have Ρ := Rj S
    rw [Μ, Ν, Ξ, ω] at Ρ
    have Ð : ∑ p ∈ U S, Qk S p * (Qk S p - 1) =
        2 * ∑ p ∈ U S, (Qk S p - 1) := by
      rw [mul_sum]
      refine sum_congr rfl fun p Ô => ?_
      rw [ψ p Ô]
    omega
  have Ζ : (L S).card = 1 + n + n ^ 2 / 3 := by
    rw [Re S, ν, ζ]
  refine ⟨c, ς, ?_⟩
  unfold Qx
  have Ι : o \ ⋃ i, (c i).Rw = K S := by
    rw [K]
    congr 1
    ext p
    simp only [Set.mem_iUnion, S, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, Ó⟩ => ⟨c i, ⟨i, rfl⟩, Ó⟩, fun ⟨_, ⟨i, rfl⟩, Ó⟩ => ⟨i, Ó⟩⟩
  rw [Ι, Qz S, Ζ]
open OMA.S_oeis_a007980

lemma Rc {p : ℝ × ℝ} (ι : p ∈ o) (c : G C) :
    p ∈ cevianSet c.v (X c) ↔ p ∈ c.Rw := by
  have ν (v : Fin 3) : C v = vertex v := by fin_cases v <;> rfl
  have θ : c.e = oppositePoint c.v (X c) := by
    have h := (l c).2.2
    rcases Qd c.v with μ | μ | μ <;> rw [μ] at h ⊢ <;> exact h
  have η (s : ℝ) : E c s =
      ((1 - s) * (vertex c.v).1 + s * (oppositePoint c.v (X c)).1,
        (1 - s) * (vertex c.v).2 + s * (oppositePoint c.v (X c)).2) := by
    rw [E, ν, θ] <;> rfl
  rw [Qo ι]
  constructor
  · rintro ⟨s, γ, ζ, β⟩
    have ξ := (Qe c γ ζ).2
    rwa [η s, ← β] at ξ
  · intro ξ
    obtain ⟨γ, ζ, κ⟩ := Y ι ξ
    exact ⟨w c p, γ, ζ, κ.symm.trans (η _)⟩

noncomputable def Rg {n : ℕ} (d : Fin n → Fin 3 × ℝ) : ℕ :=
  Nat.card (ConnectedComponents ↥(openTriangle \ ⋃ i, cevianSet (d i).1 (d i).2))

lemma Rl {n : ℕ} (c : Fin n → G C) :
    Rg (fun i => ((c i).v, X (c i))) = (Qx c).toNat := by
  have β : openTriangle \ ⋃ i, cevianSet (c i).v (X (c i)) =
      o \ ⋃ i, (c i).Rw := by
    ext p
    simp only [Set.mem_diff, Set.mem_iUnion, not_exists]
    constructor
    · rintro ⟨η, ζ⟩
      exact ⟨η, fun i γ => ζ i ((Rc η (c i)).mpr γ)⟩
    · rintro ⟨η, ζ⟩
      exact ⟨η, fun i γ => ζ i ((Rc η (c i)).mp γ)⟩
  unfold Rg Qx
  change Nat.card (ConnectedComponents ↥(openTriangle \ ⋃ i, cevianSet (c i).v (X (c i)))) = _
  rw [β] <;> rfl
def N (n : ℕ) : ℤ := ((1 + n + n ^ 2 / 3 : ℕ) : ℤ)

lemma H (q r : ℕ) : N (3*q+r) =
    1 + 3*(q : ℤ) + (r : ℤ) + 3*(q : ℤ)^2 + 2*(q : ℤ)*r + ((r^2/3 : ℕ) : ℤ) := by
  have β : (3*q+r)^2 / 3 = 3*q^2 + 2*q*r + r^2/3 := by
    have γ : (3*q+r)^2 = r^2 + (3*q^2 + 2*q*r)*3 := by ring
    rw [γ]
    omega
  unfold N
  rw [β]
  push_cast <;> ring

lemma Ro (n : ℕ) : N (n+5) =
    2 * N (n+4) - N (n+3) + N (n+2) -
      2 * N (n+1) + N n := by
  obtain ⟨q, h | h | h⟩ : ∃ q, n = 3*q ∨ n = 3*q+1 ∨ n = 3*q+2 := ⟨n/3, by omega⟩
  · subst n
    change N (3*q+5) = 2 * N (3*q+4) - N (3*q+3) + N (3*q+2) - 2 * N (3*q+1) + N (3*q+0)
    rw [H q 0, H q 1, H q 2, H q 3, H q 4, H q 5]
    norm_num <;> ring
  · subst n
    change N (3*q+6) = 2 * N (3*q+5) - N (3*q+4) + N (3*q+3) - 2 * N (3*q+2) + N (3*q+1)
    rw [H q 1, H q 2, H q 3, H q 4, H q 5, H q 6]
    norm_num <;> ring
  · subst n
    change N (3*q+7) = 2 * N (3*q+6) - N (3*q+5) + N (3*q+4) - 2 * N (3*q+3) + N (3*q+2)
    rw [H q 2, H q 3, H q 4, H q 5, H q 6, H q 7]
    norm_num <;> ring

lemma Qp : ∀ n : ℕ, a n = N n
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | 4 => by decide
  | n + 5 => by
      rw [a, Qp (n+4), Qp (n+3), Qp (n+2),
        Qp (n+1), Qp n]
      exact (Ro n).symm

end OMA.Gx

open OMA.Gx OMA.S_oeis_a007980 in
theorem OMA.solution : OMA.R_oeis_a007980_R1.H1 := by
  classical
  intro n
  rw [Qp, N, Int.toNat_natCast]
  obtain ⟨c, -, β⟩ := Ra n
  refine ⟨fun i => ((c i).v, X (c i)), fun i =>
    ⟨(l (c i)).1, (l (c i)).2.1⟩, ?_⟩
  show _ = Rg fun i => ((c i).v, X (c i))
  simp only [Rl, β, ENat.toNat_natCast]
