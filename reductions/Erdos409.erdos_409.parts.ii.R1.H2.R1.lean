import OMAReductions.R_Erdos409_erdos_409_parts_ii_R1

namespace OMA.R_Erdos409_erdos_409_parts_ii_R1_H2_R1

open scoped Nat

/-- For odd prime powers the square of the totient dominates the argument.
Multiplicativity then gives this bound for all odd integers. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m ≤ (φ m)^2

/-- Some prime index survives every finite round. By H1 each search
only needs to inspect indices y with 2*y+1 ≤ (2*x)^2. -/
def H2 : Prop :=
  let survives : ℕ → ℕ → Prop := Nat.rec (motive := fun _ => ℕ → Prop)
    (fun _ => True) (fun _ prev x => ∃ y : ℕ, x < y ∧ φ (2*y+1) = 2*x ∧ prev y)
  ∃ x : ℕ, (2*x+1).Prime ∧ ∀ d : ℕ, survives d x

lemma uniform (P : ℕ → ℕ → Prop)
    (dec : ∀ d y : ℕ, P (d+1) y → P d y)
    (b : ℕ) (h : ∀ d : ℕ, ∃ y : ℕ, y ≤ b ∧ P d y) :
    ∃ y : ℕ, ∀ d : ℕ, P d y := by
  induction b with
  | zero =>
    refine ⟨0, fun d => ?_⟩
    obtain ⟨y, hy, hp⟩ := h d
    rwa [Nat.eq_zero_of_le_zero hy] at hp
  | succ b ih =>
    by_cases hc : ∀ d : ℕ, P d (b+1)
    · exact ⟨_, hc⟩
    push Not at hc
    obtain ⟨k, hk⟩ := hc
    have lower (d t y : ℕ) (hp : P (d+t) y) : P d y := by
      induction t with
      | zero => exact hp
      | succ t ht => exact ht (dec _ _ hp)
    apply ih
    intro d
    obtain ⟨y, hy, hp⟩ := h (d+k)
    refine ⟨y, ?_, lower d k y hp⟩
    by_contra! hn
    have eq : y = b+1 := by omega
    subst y
    rw [Nat.add_comm] at hp
    exact hk (lower k d _ hp)

theorem main : H1 → H2 → OMA.R_Erdos409_erdos_409_parts_ii_R1.H2 := by
  intro bound h
  obtain ⟨r, prime, hr⟩ := h
  let survives : ℕ → ℕ → Prop := Nat.rec (motive := fun _ => ℕ → Prop)
    (fun _ => True) (fun _ prev x => ∃ y : ℕ, x < y ∧ φ (2*y+1) = 2*x ∧ prev y)
  have down (d x : ℕ) (h : survives (d+1) x) : survives d x := by
    induction d generalizing x with
    | zero => trivial
    | succ d ih =>
      obtain ⟨y, hy, he, hs⟩ := h
      exact ⟨y, hy, he, ih y hs⟩
  
  let S := {x : ℕ // ∀ d : ℕ, survives d x}
  have step (x : S) : ∃ y : S, x.val < y.val ∧ φ (2*y.val+1) = 2*x.val := by
    obtain ⟨y, hy⟩ := uniform
      (fun d y => x.val < y ∧ φ (2*y+1) = 2*x.val ∧ survives d y)
      (fun d y hp => ⟨hp.1, hp.2.1, down d y hp.2.2⟩)
      ((2*x.val)^2) (by
        intro d
        obtain ⟨y, lt, eq, hs⟩ := x.property (d+1)
        have hb := bound (2*y+1) ⟨y, rfl⟩
        rw [eq] at hb
        exact ⟨y, by omega, lt, eq, hs⟩)
    exact ⟨⟨y, fun d => (hy d).2.2⟩, (hy 0).1, (hy 0).2.1⟩
  choose f hf using step
  let a : ℕ → S := fun k => f^[k] ⟨r, hr⟩
  have next (k : ℕ) : a (k+1) = f (a k) := Function.iterate_succ_apply' _ _ _
  refine ⟨fun k => 2*(a k).val+1, prime, ?_, ?_⟩
  · change 2*(a 0).val+1 < 2*(a (0+1)).val+1
    rw [next 0]
    have := (hf (a 0)).1
    omega
  · intro k
    change φ (2*(a (k+1)).val+1)+1 = 2*(a k).val+1
    rw [next, (hf (a k)).2]

end OMA.R_Erdos409_erdos_409_parts_ii_R1_H2_R1
