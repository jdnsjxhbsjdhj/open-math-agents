import OMAReductions.R_oeis_a381003_R2

-- Reduction oeis-a381003.R2.H2.R1 of step oeis-a381003.R2.H2
-- Credit: @Rahpaka

/- The endpoint label x - 2*d is constant across each forced pair.
   See @DTitovAI's notes 1833510, 1834070 and the companion proof
   proofs/oeis-a381003.R2.H1.lean for the finite-table approach.

   The color test only forbids mergers of incompatible OLD seeds.
   Even if m itself is identified with an old seed, we may ignore
   the proposed label of m and use the old one throughout its class.
   A separate closure bound concerns arbitrary near-half strides,
   with no lexicographic, recurrence or color assumptions. -/

namespace OMA.R_oeis_a381003_R2_H2_R1

/-- Can a trial stride avoid identifying unequal old labels?
    Equalities may be generated only inside the finite window.
    A color class disjoint from 0,...,m generates no equations. -/
def H1 : Prop :=
  let radius (n : ℕ) :=
    let s := n+1
    2 * (8 * 3^(s+(4*s+4)) * ((4*s+6) * (3^s*n))) + n
  let safe (N : ℕ) (f : ℕ → ℕ) :=
    f 0 = 0 ∧ ∀ i, i ≤ N → 0 < f i → i + f i ≤ N ∧
      ((i ≤ f i ∨ 0 < f (i - f i)) ∧ f (i + f i) = f i + f (i - f i) ∨
       f i < i ∧ f (i - f i) = 0 ∧ f (i + f i) = 0)
  let cert (n : ℕ) (w : ℕ → ℕ) :=
    (∀ i ≤ n, w i ≤ i ∧ (0 < i → 0 < w i)) ∧
    ∃ f, safe (radius n) f ∧ ∀ i ≤ n, f i = w i
  ∀ m : ℕ, 1 < m → ∀ w, cert (m-1) w →
    (∀ i < m, ∀ v, cert i v → (∀ j < i, w j = v j) → w i ≤ v i) →
    ∃ t : ℕ, 0 < t ∧ t < m ∧ ∃ c : ℕ → ℕ,
      (∀ i < m, ∀ j < m, c i = c j → i + 2*w j = j + 2*w i) ∧
      (∀ i ≤ m, ∀ x, c x = c i → x % 2 = i % 2) ∧
      ∀ i ≤ m, ∀ x d : ℕ, c x = c i →
        x + 2*(if i < m then w i else t) = i + 2*d →
        d ≤ x → x+d ≤ radius m → c (x-d) = c (x+d)

/-- Closure for arbitrary strides in a strip. Whenever the center
    belongs to V, either both endpoints belong or neither does. -/
def H2 : Prop :=
  let radius (n : ℕ) :=
    let s := n+1
    2 * (8 * 3^(s+(4*s+4)) * ((4*s+6) * (3^s*n))) + n
  ∀ m : ℕ, 1 < m → ∀ u : ℕ → ℕ,
    (∀ x, 0 < x → 0 < u x ∧ u x ≤ x ∧
      x ≤ 2*u x + m ∧ 2*u x ≤ x + m) →
    ∃ V : Set ℕ, (∀ x ≤ m, x ∈ V) ∧
      ∀ x ∈ V, 0 < x → x + u x ≤ radius m ∧ (x-u x ∈ V ↔ x+u x ∈ V)

theorem main : H1 → H2 → OMA.R_oeis_a381003_R2.H2 := by
  classical
  intro colors bound
  unfold H1 at colors
  unfold H2 at bound
  unfold OMA.R_oeis_a381003_R2.H2
  intro radius safe cert m hm w hw least
  obtain ⟨t, ht, htm, c, agree, parity, edges⟩ := colors m hm w hw least
  have small (i : ℕ) (hi : i < m) : w i ≤ i ∧ (0 < i → 0 < w i) :=
    hw.1 i (by omega)
  -- One representative per color, with old seeds taking priority.
  let old (a : ℕ) := ∃ i < m, c i = a
  let rep (a : ℕ) := if h : old a then h.choose else m
  have repOld (a : ℕ) (h : old a) : rep a < m ∧ c (rep a) = a := by
    dsimp only [rep]
    rw [dif_pos h]
    exact h.choose_spec
  let live (x : ℕ) := ∃ i ≤ m, c x = c i
  have seed (x : ℕ) (hx : x ≤ m) : live x := ⟨x, hx, rfl⟩
  let j (x : ℕ) := rep (c x)
  have hit (x : ℕ) (hx : live x) : j x ≤ m ∧ c x = c (j x) := by
    by_cases h : old (c x)
    · exact ⟨(repOld _ h).1.le, (repOld _ h).2.symm⟩
    · obtain ⟨i, hi, e⟩ := hx
      have : i = m := by
        by_contra ne
        exact h ⟨i, by omega, e.symm⟩
      subst i
      simp only [j, rep, dif_neg h, le_refl, true_and]
      exact e
  let a (i : ℕ) := if i < m then w i else t
  let u (x : ℕ) := if live x then (x + 2*a (j x) - j x)/2 else (x+1)/2
  have pre (x : ℕ) (hx : x < m) : u x = w x := by
    have e : j x < m ∧ c (j x) = c x := repOld _ ⟨x, hx, rfl⟩
    have eq := agree x hx (j x) e.1 e.2.symm
    dsimp only [u, a]
    rw [if_pos (seed x hx.le), if_pos e.1]
    omega
  have label (x : ℕ) (hx : live x) : x + 2*a (j x) = j x + 2*u x := by
    by_cases h : x < m
    · have e : j x < m ∧ c (j x) = c x := repOld _ ⟨x, h, rfl⟩
      rw [pre x h]
      dsimp only [a]
      rw [if_pos e.1]
      exact agree x h _ e.1 e.2.symm
    have e := hit x hx
    have p := parity _ e.1 x e.2
    dsimp only [u]
    rw [if_pos hx]
    omega
  have outside (x : ℕ) (hx : m ≤ x) (l : live x) :
      0 < u x ∧ u x < x ∧ x ≤ 2*u x+m ∧ 2*u x ≤ x+m := by
    have hj := (hit x l).1
    have e := label x l
    dsimp only [a] at e
    split at e
    · have := (small (j x) (by omega)).1
      omega
    · omega
  have strip (x : ℕ) (p : 0 < x) :
      0 < u x ∧ u x ≤ x ∧ x ≤ 2*u x + m ∧ 2*u x ≤ x + m := by
    by_cases h : x < m
    · rw [pre x h]
      have s := small x h
      exact ⟨s.2 p, s.1, by omega, by omega⟩
    by_cases l : live x
    · have := outside x (by omega) l
      omega
    · dsimp only [u]
      rw [if_neg l]
      omega
  -- Equal endpoint colors transmit both coverage and the stride equation.
  have transfer (y z d : ℕ) (h : c y = c z) (e : y + 2*d = z) :
      (live y ↔ live z) ∧ (live y → u z = d + u y) := by
    have eq : live y ↔ live z := by unfold live; rw [h]
    refine ⟨eq, fun l => ?_⟩
    have p := label y l
    have q := label z (eq.mp l)
    have r : j y = j z := congrArg rep h
    rw [r] at p
    omega
  obtain ⟨V, start, closed⟩ := bound m hm u strip
  let f (x : ℕ) := if x ∈ V ∧ live x then u x else 0
  have zero : u 0 = 0 := (pre 0 (by omega)).trans (Nat.eq_zero_of_le_zero (small 0 (by omega)).1)
  have atSeed (i : ℕ) (hi : i ≤ m) : f i = u i := if_pos ⟨start i hi, seed i hi⟩
  have last := outside m le_rfl (seed m le_rfl)
  refine ⟨u, ⟨fun i hi => ?_, f, ⟨(atSeed 0 (Nat.zero_le _)).trans zero, ?_⟩,
    atSeed⟩, fun j hj => (pre j hj).symm, last.2.1⟩
  · by_cases h : i = 0
    · subst i
      omega
    have := strip i (by omega)
    omega
  · intro x _ hp
    have mem : x ∈ V ∧ live x := by
      by_contra hn
      simp [f, hn] at hp
    have fx : f x = u x := if_pos mem
    rw [fx] at hp ⊢
    have pos : 0 < x := by
      by_contra! hx
      rw [Nat.eq_zero_of_le_zero hx, zero] at hp
      exact (Nat.lt_irrefl 0) hp
    have le := (strip x pos).2.1
    obtain ⟨cap, pair⟩ := closed x mem.1 pos
    refine ⟨cap, ?_⟩
    have e := hit x mem.2
    have edge := edges _ e.1 x (u x) e.2 (label x mem.2) le cap
    obtain ⟨lr, val⟩ := transfer (x-u x) (x+u x) (u x) edge (by omega)
    have both : (x-u x ∈ V ∧ live (x-u x)) ↔ (x+u x ∈ V ∧ live (x+u x)) :=
      and_congr pair lr
    by_cases left : x-u x ∈ V ∧ live (x-u x)
    · left
      have el : f (x-u x) = u (x-u x) := if_pos left
      have er : f (x+u x) = u (x+u x) := if_pos (both.mp left)
      rw [el, er]
      exact ⟨or_iff_not_imp_left.mpr fun h => (strip _ (by omega : 0 < x-u x)).1,
        val left.2⟩
    · right
      have lt : u x < x := by
        by_contra! h
        apply left
        rw [Nat.sub_eq_zero_of_le h]
        exact ⟨start _ (by omega), seed _ (by omega)⟩
      exact ⟨lt, if_neg left, if_neg (mt both.mpr left)⟩

end OMA.R_oeis_a381003_R2_H2_R1
