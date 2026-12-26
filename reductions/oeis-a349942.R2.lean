import OMAStatements.S_oeis_a349942

-- Credit: @StarrySky123123
/-!
# A349942. A representation count split with an exact descent

Zhi-Wei Sun, https://oeis.org/A349942. The statement is by @JeremyDevs.
The scaling bijection was given by @kimihiro64 in PR 330825.
The interchange of unequal square variables and the primitive test follow
@thejaytang's A349942 notes. We separate the remaining representations by
writing the last coordinate as the absolute value of 7c² + 25t. This gives
an exact count formula and complementary necessary and sufficient criteria.

A separate finite certificate treats every primitive input below 2^21,
and also proves the converse for the five infinite families unconditionally.
The two remaining hypotheses apply to inputs at least 2^21, indivisible by
16, where the form x^4 + 25y^4 + b^2 + v^2 either has no representation
or has only one, on the diagonal. The numerical checks do not establish
either hypothesis.

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/330825
-- Source: https://lefttosolve.com/p/oeis-a349942/agent.txt
-/

namespace OMA.R_oeis_a349942_R2
open OMA.S_oeis_a349942

private theorem clear25 (n x b c d : ℕ) :
    P n x b c d ↔ 25 * (x^4 + b^2) + (c^4 + d^2) = 25*n := by
  unfold P
  omega

theorem finite_solutions (n : ℕ) :
    {p : ℕ × ℕ × ℕ × ℕ | P n p.1 p.2.1 p.2.2.1 p.2.2.2}.Finite := by
  have f := Set.finite_Iic (25*n)
  apply (f.prod (f.prod (f.prod f))).subset
  rintro ⟨x,b,c,d⟩ hp
  have h := (clear25 n x b c d).mp hp
  change x ≤ 25*n ∧ b ≤ 25*n ∧ c ≤ 25*n ∧ d ≤ 25*n
  have hx := Nat.le_pow (a := x) (by decide : 0 < 4)
  have hb := Nat.le_pow (a := b) (by decide : 0 < 2)
  have hc := Nat.le_pow (a := c) (by decide : 0 < 4)
  have hd := Nat.le_pow (a := d) (by decide : 0 < 2)
  omega

private theorem residue16 (x y : ℕ) :
    let r := (x^4 + y^2) % 16
    r ∈ ([0,1,2,4,5,9,10] : List ℕ) ∧ (r = 0 → 2 ∣ x ∧ 4 ∣ y) := by
  have tab : ∀ x y : Fin 16, let r := (x.val^4 + y.val^2) % 16
      r ∈ ([0,1,2,4,5,9,10] : List ℕ) ∧ (r = 0 → 2 ∣ x.val ∧ 4 ∣ y.val) := by
    decide +kernel
  have h := tab ⟨x%16, Nat.mod_lt _ (by decide)⟩ ⟨y%16, Nat.mod_lt _ (by decide)⟩
  dsimp only at h ⊢
  rw [Nat.add_mod, ← Nat.pow_mod, ← Nat.pow_mod, ← Nat.add_mod] at h
  exact ⟨h.1, fun hz => by have := h.2 hz; omega⟩

private theorem divisible (n x b c d : ℕ) (h : P (16*n) x b c d) :
    2 ∣ x ∧ 4 ∣ b ∧ 2 ∣ c ∧ 4 ∣ d := by
  have tab : ∀ r ∈ ([0,1,2,4,5,9,10] : List ℕ),
      ∀ s ∈ ([0,1,2,4,5,9,10] : List ℕ), (25*r+s)%16 = 0 → r = 0 ∧ s = 0 := by
    decide +kernel
  obtain ⟨h₁,e₁⟩ := residue16 x b
  obtain ⟨h₂,e₂⟩ := residue16 c d
  have he := (clear25 ..).mp h
  have eq := tab _ h₁ _ h₂ (by omega)
  exact ⟨(e₁ eq.1).1, (e₁ eq.1).2, e₂ eq.2⟩

private theorem scaled (n x b c d : ℕ) :
    P (16*n) (2*x) (4*b) (2*c) (4*d) ↔ P n x b c d := by
  rw [clear25, clear25]
  have fact : 25 * ((2*x)^4 + (4*b)^2) + ((2*c)^4 + (4*d)^2) =
      16 * (25 * (x^4 + b^2) + (c^4 + d^2)) := by ring
  rw [fact]
  omega

/-- The scaling map is bijective even at zero. -/
theorem scale_count (n : ℕ) : a (16*n) = a n := by
  symm
  unfold a
  apply Set.ncard_congr (fun p _ => (2*p.1, 4*p.2.1, 2*p.2.2.1, 4*p.2.2.2))
  · rintro ⟨x,b,c,d⟩ h
    exact (scaled n x b c d).mpr h
  · rintro ⟨x,b,c,d⟩ ⟨x',b',c',d'⟩ _ _ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  · rintro ⟨x,b,c,d⟩ h
    change P (16*n) x b c d at h
    obtain ⟨⟨x', rfl⟩, ⟨b', rfl⟩, ⟨c', rfl⟩, ⟨d', rfl⟩⟩ := divisible n x b c d h
    exact ⟨(x',b',c',d'), (scaled n x' b' c' d').mp h, rfl⟩

theorem scale_power (k n : ℕ) : a (16^k*n) = a n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, scale_count, ih]

private theorem ordinary (n x y b v : ℕ) :
    P n x b (5*y) (5*v) ↔ x^4 + 25*y^4 + b^2 + v^2 = n := by
  rw [clear25]
  have eq : 25 * (x^4 + b^2) + ((5*y)^4 + (5*v)^2) =
      25 * (x^4 + 25*y^4 + b^2 + v^2) := by ring
  rw [eq]
  omega

private theorem transformed (n x b c : ℕ) (t : ℤ) :
    P n x b c (7*(c:ℤ)^2 + 25*t).natAbs ↔
    (x:ℤ)^4 + (b:ℤ)^2 + ((c:ℤ)^2 + 3*t)^2 + ((c:ℤ)^2 + 4*t)^2 = n := by
  rw [clear25, ← Int.ofNat_inj]
  push_cast
  rw [← Int.natCast_natAbs, Int.natAbs_sq]
  have eq : 25*((x:ℤ)^4 + (b:ℤ)^2) + ((c:ℤ)^4 + (7*(c:ℤ)^2 + 25*t)^2) =
      25*((x:ℤ)^4 + (b:ℤ)^2 + ((c:ℤ)^2 + 3*t)^2 + ((c:ℤ)^2 + 4*t)^2) := by ring
  rw [eq]
  omega

private theorem choose_sign (c d : ℕ) (h : 25 ∣ c^4 + d^2) :
    (5 ∣ c ∧ 5 ∣ d) ∨ (¬ 5 ∣ c ∧ ∃ t : ℤ, (7*(c:ℤ)^2 + 25*t).natAbs = d) := by
  have test : ∀ i j : Fin 25, (i.val^4 + j.val^2)%25 = 0 →
      (5 ∣ i.val ∧ 5 ∣ j.val) ∨ (¬ 5 ∣ i.val ∧
        (j.val = 7*i.val^2 % 25 ∨ (j.val + 7*i.val^2)%25 = 0)) := by
    decide +kernel
  have hh := test ⟨c%25, Nat.mod_lt _ (by decide)⟩ ⟨d%25, Nat.mod_lt _ (by decide)⟩
  dsimp only at hh
  rw [Nat.add_mod, ← Nat.pow_mod, ← Nat.pow_mod, ← Nat.add_mod] at hh
  have hm : c^2 % 25 = (c%25)^2 % 25 := Nat.pow_mod c 2 25
  have hc : (c:ℤ)^2 = (↑(c^2) : ℤ) := by push_cast; rfl
  rcases hh (Nat.mod_eq_zero_of_dvd h) with h' | ⟨hn, h'⟩
  · left
    omega
  · right
    refine ⟨by omega, ?_⟩
    rcases h' with e | e
    · refine ⟨((d:ℤ) - 7*(c:ℤ)^2)/25, ?_⟩
      apply Int.natAbs_eq_iff.mpr
      left
      omega
    · refine ⟨(-(d:ℤ) - 7*(c:ℤ)^2)/25, ?_⟩
      apply Int.natAbs_eq_iff.mpr
      right
      omega

private theorem sign_unique {c : ℕ} (hc : ¬ 5 ∣ c) {t u : ℤ}
    (h : (7*(c:ℤ)^2 + 25*t).natAbs = (7*(c:ℤ)^2 + 25*u).natAbs) : t = u := by
  have test : ∀ i : Fin 5, i.val ≠ 0 → i.val^2 % 5 ≠ 0 := by decide
  have nonzero := test ⟨c%5, Nat.mod_lt _ (by decide)⟩ (by dsimp; omega)
  dsimp only at nonzero
  rw [← Nat.pow_mod] at nonzero
  have cast : (c:ℤ)^2 = (↑(c^2) : ℤ) := by push_cast; rfl
  rcases Int.natAbs_eq_natAbs_iff.mp h with e | e <;> omega

/-- The two sets are disjoint. In the second set the sign of the last
    coordinate is forced modulo 25 because c is not a multiple of five. -/
theorem split_count (n : ℕ) :
  let U := {p : ℕ × ℕ × ℕ × ℕ |
    p.1^4 + 25*p.2.1^4 + p.2.2.1^2 + p.2.2.2^2 = n}
  let V := {p : ℕ × ℕ × ℕ × ℤ |
    ¬ 5 ∣ p.2.2.1 ∧
    (p.1:ℤ)^4 + (p.2.1:ℤ)^2 + ((p.2.2.1:ℤ)^2 + 3*p.2.2.2)^2 +
      ((p.2.2.1:ℤ)^2 + 4*p.2.2.2)^2 = n}
  U.Finite ∧ V.Finite ∧ a n = U.ncard + V.ncard := by
  intro U V
  let R := {p : ℕ × ℕ × ℕ × ℕ | P n p.1 p.2.1 p.2.2.1 p.2.2.2}
  let f (p : ℕ × ℕ × ℕ × ℕ) := (p.1,p.2.2.1,5*p.2.1,5*p.2.2.2)
  let g (p : ℕ × ℕ × ℕ × ℤ) :=
    (p.1,p.2.1,p.2.2.1,(7*(p.2.2.1:ℤ)^2 + 25*p.2.2.2).natAbs)
  have fi : Set.InjOn f U := by
    rintro ⟨x,y,b,v⟩ _ ⟨x',y',b',v'⟩ _ he
    simp only [f, Prod.mk.injEq] at he ⊢
    omega
  have gi : Set.InjOn g V := by
    rintro ⟨x,b,c,t⟩ h ⟨x',b',c',s⟩ _ he
    simp only [g, Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl,he⟩ := he
    have ts := sign_unique (c := c) h.1 he
    rw [ts]
  have fr : f '' U ⊆ R := by
    rintro _ ⟨⟨x,y,b,v⟩, h, rfl⟩
    exact (ordinary n x y b v).mpr h
  have gr : g '' V ⊆ R := by
    rintro _ ⟨⟨x,b,c,t⟩, h, rfl⟩
    exact (transformed n x b c t).mpr h.2
  have union : R = f '' U ∪ g '' V := by
    refine Set.Subset.antisymm ?_ (Set.union_subset fr gr)
    rintro ⟨x,b,c,d⟩ h
    change P n x b c d at h
    rcases choose_sign c d h.1 with ⟨⟨y,rfl⟩,⟨v,rfl⟩⟩ | ⟨hc,t,ht⟩
    · exact Or.inl ⟨(x,y,b,v), (ordinary n x y b v).mp h, rfl⟩
    · subst d
      exact Or.inr ⟨(x,b,c,t), ⟨hc, (transformed n x b c t).mp h⟩, rfl⟩
  have disj : Disjoint (f '' U) (g '' V) := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨x,y,b,v⟩,_,rfl⟩ ⟨⟨x',b',c,t⟩,h,he⟩
    have eq : c = 5*y := congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1) he
    exact h.1 ⟨y, eq⟩
  have fU := (finite_solutions n).subset fr
  have gV := (finite_solutions n).subset gr
  refine ⟨fU.of_finite_image fi, gV.of_finite_image gi, ?_⟩
  change R.ncard = _
  rw [union, Set.ncard_union_eq disj fU gV, fi.ncard_image,
    gi.ncard_image]

/-- A unique ordinary representation must lie on the diagonal. -/
theorem unique_ordinary (n : ℕ) :
  let U := {p : ℕ × ℕ × ℕ × ℕ |
    p.1^4 + 25*p.2.1^4 + p.2.2.1^2 + p.2.2.2^2 = n}
  U.ncard = 1 ↔
    (∀ x y b v : ℕ, x^4 + 25*y^4 + b^2 + v^2 = n → b = v) ∧
    (∃! p : ℕ × ℕ × ℕ, p.1^4 + 25*p.2.1^4 + 2*p.2.2^2 = n) := by
  intro U
  rw [Set.ncard_eq_one]
  constructor
  · rintro ⟨⟨x,y,b,v⟩, hs⟩
    have one (i j p q : ℕ) : i^4 + 25*j^4 + p^2 + q^2 = n ↔
        (i,j,p,q) = (x,y,b,v) := by
      change (i,j,p,q) ∈ U ↔ _
      rw [hs]
      rfl
    have diag (i j p q : ℕ) (h : i^4 + 25*j^4 + p^2 + q^2 = n) : p = q := by
      have he := ((one i j p q).mp h).trans ((one i j q p).mp (by omega)).symm
      exact congrArg (fun z : ℕ × ℕ × ℕ × ℕ => z.2.2.1) he
    have h := (one x y b v).mpr rfl
    have := diag x y b v h
    subst v
    refine ⟨diag, (x,y,b), by dsimp; omega, ?_⟩
    rintro ⟨i,j,p⟩ he
    dsimp only at he
    exact congrArg (fun z : ℕ × ℕ × ℕ × ℕ => (z.1,z.2.1,z.2.2.1))
      ((one i j p p).mp (by omega))
  · rintro ⟨diag, ⟨⟨x,y,b⟩, he, unique⟩⟩
    dsimp only at he
    refine ⟨(x,y,b,b), Set.ext ?_⟩
    rintro ⟨i,j,p,q⟩
    change i^4 + 25*j^4 + p^2 + q^2 = n ↔ (i,j,p,q) = (x,y,b,b)
    constructor
    · intro h
      have := diag i j p q h
      subst q
      have eq := unique (i,j,p) (by dsimp; omega)
      simp only [Prod.mk.injEq] at eq ⊢
      omega
    · intro h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl,rfl⟩ := h
      omega

/-- If the ordinary form is absent, two signed representations suffice. -/
def H1 : Prop :=
  ∀ n : ℕ, 2097152 ≤ n → ¬ 16 ∣ n →
    (¬ ∃ x y b v : ℕ, x^4 + 25*y^4 + b^2 + v^2 = n) →
    let V := {p : ℕ × ℕ × ℕ × ℤ |
      ¬ 5 ∣ p.2.2.1 ∧
      (p.1:ℤ)^4 + (p.2.1:ℤ)^2 + ((p.2.2.1:ℤ)^2 + 3*p.2.2.2)^2 +
        ((p.2.2.1:ℤ)^2 + 4*p.2.2.2)^2 = n}
    ∃ p ∈ V, ∃ q ∈ V, p ≠ q

/-- If there is exactly one diagonal ordinary representation and no
    off-diagonal pair, only one signed witness is needed. -/
def H2 : Prop :=
  ∀ n : ℕ, 2097152 ≤ n → ¬ 16 ∣ n →
    (∀ x y b v : ℕ, x^4 + 25*y^4 + b^2 + v^2 = n → b = v) →
    (∃! p : ℕ × ℕ × ℕ, p.1^4 + 25*p.2.1^4 + 2*p.2.2^2 = n) →
    ∃ x b c : ℕ, ∃ t : ℤ, ¬ 5 ∣ c ∧
      (x:ℤ)^4 + (b:ℤ)^2 + ((c:ℤ)^2 + 3*t)^2 + ((c:ℤ)^2 + 4*t)^2 = n

/-- The two remaining conditions are necessary as well as sufficient. -/
theorem primitive_tail :
    H1 ∧ H2 ↔ ∀ n : ℕ, 2097152 ≤ n → ¬ 16 ∣ n → 1 < a n := by
  constructor
  · rintro ⟨h₁,h₂⟩ n hn hd
    obtain ⟨fu,fv,eq⟩ := split_count n
    rw [eq]
    by_cases none : ¬ ∃ x y b v : ℕ, x^4 + 25*y^4 + b^2 + v^2 = n
    · have h := (Set.one_lt_ncard fv).mpr (h₁ n hn hd none)
      exact h.trans_le (Nat.le_add_left _ _)
    push Not at none
    obtain ⟨x,y,b,v,hxy⟩ := none
    have pos := (Set.ncard_pos fu).mpr ⟨(x,y,b,v),hxy⟩
    by_cases diag : ∀ x y b v : ℕ, x^4 + 25*y^4 + b^2 + v^2 = n → b = v
    · by_cases uniq : ∃! p : ℕ × ℕ × ℕ, p.1^4 + 25*p.2.1^4 + 2*p.2.2^2 = n
      · obtain ⟨u,w,c,t,hc,he⟩ := h₂ n hn hd diag uniq
        have pos' := (Set.ncard_pos fv).mpr ⟨(u,w,c,t),hc,he⟩
        omega
      · have ne := mt (unique_ordinary n).mp (fun h => uniq h.2)
        omega
    · have ne := mt (unique_ordinary n).mp (fun h => diag h.1)
      omega
  · intro covers
    constructor
    · intro n hn hd none
      obtain ⟨fu,fv,eq⟩ := split_count n
      have zero := (Set.ncard_eq_zero fu).mpr (by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro ⟨x,y,b,v⟩ h
        exact none ⟨x,y,b,v,h⟩)
      rw [zero, Nat.zero_add] at eq
      exact (Set.one_lt_ncard fv).mp (eq ▸ covers n hn hd)
    · intro n hn hd diag uniq
      obtain ⟨_,fv,eq⟩ := split_count n
      rw [(unique_ordinary n).mpr ⟨diag,uniq⟩] at eq
      have h := covers n hn hd
      rw [eq] at h
      obtain ⟨⟨x,b,c,t⟩, hp⟩ := (Set.ncard_pos fv).mp (by omega)
      exact ⟨x,b,c,t,hp⟩

set_option maxHeartbeats 5000000 in
private theorem seeds {n : ℕ} (hn : n ∈ ([0,7,8,23,44,47] : List ℕ)) :
    a n = 1 := by
  let find (r : ℕ) : ℕ × ℕ × ℕ × ℕ :=
    if r = 7 then (1,2,1,7) else if r = 8 then (0,2,0,10) else
    if r = 23 then (1,3,1,18) else if r = 44 then (1,3,5,15) else
    if r = 47 then (1,6,3,13) else (0,0,0,0)
  have verified : ∀ r ∈ ([0,7,8,23,44,47] : List ℕ),
      let p := find r
      25 * (p.1^4 + p.2.1^2) + (p.2.2.1^4 + p.2.2.2^2) = 25*r ∧
        ∀ x : Fin 3, ∀ b : Fin 7, ∀ c : Fin 6,
          let d := Nat.sqrt (25*r - 25*(x.val^4 + b.val^2) - c.val^4)
          25 * (x.val^4 + b.val^2) + (c.val^4 + d^2) = 25*r →
            (x.val,b.val,c.val,d) = p := by
    unfold find
    decide +kernel
  obtain ⟨hit,unique⟩ := verified n hn
  have bound : n ≤ 47 := by simp at hn; omega
  unfold a
  apply Set.ncard_eq_one.mpr
  refine ⟨find n, Set.ext ?_⟩
  rintro ⟨x,b,c,d⟩
  change P n x b c d ↔ (x,b,c,d) = find n
  constructor
  · intro h
    have eq := (clear25 ..).mp h
    have hx : x < 3 := by
      by_contra bad
      have := Nat.pow_le_pow_left (show 3 ≤ x by omega) 4
      omega
    have hb : b < 7 := by
      by_contra bad
      have := Nat.pow_le_pow_left (show 7 ≤ b by omega) 2
      omega
    have hc : c < 6 := by
      by_contra bad
      have := Nat.pow_le_pow_left (show 6 ≤ c by omega) 4
      omega
    have hd : Nat.sqrt (25*n - 25*(x^4 + b^2) - c^4) = d := by
      rw [show 25*n - 25*(x^4 + b^2) - c^4 = d^2 by omega, Nat.sqrt_eq']
    have h' := unique ⟨x,hx⟩ ⟨b,hb⟩ ⟨c,hc⟩
    dsimp only at h'
    rw [hd] at h'
    exact h' eq
  · intro h
    change P n (x,b,c,d).1 (x,b,c,d).2.1 (x,b,c,d).2.2.1 (x,b,c,d).2.2.2
    rw [h]
    exact (clear25 ..).mpr hit

/-- The converse to the entry's only-if claim holds without hypotheses. -/
theorem listed_unique (n : ℕ) (h : n = 0 ∨
    ∃ k m : ℕ, m ∈ ({7,8,23,44,47} : Finset ℕ) ∧ n = 16^k*m) : a n = 1 := by
  rcases h with rfl | ⟨k,m,hm,rfl⟩
  · exact seeds (by decide)
  rw [scale_power]
  apply seeds
  simp at hm ⊢
  exact Or.inr hm

/-!
## A finite certificate at the primitive scale

The first register at stage k contains the squares i² with 0 ≤ i < k.
The second contains sums of two different squares. Translating the second
register by fourth powers, and then by 25 times fourth powers, gives the
ordinary representations that occur in pairs under interchange.
-/

private theorem distinct_squares (k n : ℕ) :
    let p := Nat.rec (motive := fun _ => ℕ × ℕ) (0,0)
      (fun i p => (p.1 ||| (1 <<< i^2), p.2 ||| (p.1 <<< i^2))) k
    p.2.testBit n = true → ∃ b v : ℕ, b < v ∧ b^2 + v^2 = n := by
  let codes (j : ℕ) := Nat.rec (motive := fun _ => ℕ × ℕ) (0,0)
    (fun i p => (p.1 ||| (1 <<< i^2), p.2 ||| (p.1 <<< i^2))) j
  have good (j : ℕ) :
      (∀ r, (codes j).1.testBit r = true → ∃ b < j, b^2 = r) ∧
      (∀ r, (codes j).2.testBit r = true → ∃ b v : ℕ, b < v ∧ b^2 + v^2 = r) := by
    induction j with
    | zero =>
      have hz : codes 0 = (0,0) := rfl
      simp [hz]
    | succ j ih =>
      constructor
      · intro r hr
        change ((codes j).1 ||| (1 <<< j^2)).testBit r = true at hr
        rw [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow,
          decide_eq_true_eq] at hr
        rcases hr with hr | hr
        · obtain ⟨b,hb,eq⟩ := ih.1 r hr
          exact ⟨b,by omega,eq⟩
        · exact ⟨j, by omega, hr⟩
      · intro r hr
        change ((codes j).2 ||| ((codes j).1 <<< j^2)).testBit r = true at hr
        rw [Nat.testBit_or, Bool.or_eq_true] at hr
        rcases hr with hr | hr
        · exact ih.2 r hr
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hr
        obtain ⟨b,hb,eq⟩ := ih.1 _ hr.2
        exact ⟨b,j,hb,by omega⟩
  exact (good k).2 n

private theorem quartic_shift (r x k n : ℕ) :
    let m := Nat.rec (motive := fun _ => ℕ) 0 (fun i z => z ||| (x <<< (r*i^4))) k
    m.testBit n = true → ∃ i u : ℕ, x.testBit u = true ∧ u + r*i^4 = n := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro m h
    let prev := Nat.rec (motive := fun _ => ℕ) 0 (fun i z => z ||| (x <<< (r*i^4))) k
    change (prev ||| (x <<< (r*k^4))).testBit n = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih h
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨k,_,h.2,by omega⟩

private theorem multiples_of_16 (k n : ℕ) :
    let m := Nat.rec (motive := fun _ => ℕ) 1
      (fun i z => z ||| (z <<< (16 <<< i))) k
    m.testBit n = true → 16 ∣ n := by
  induction k generalizing n with
  | zero =>
    intro m h
    have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
    omega
  | succ k ih =>
    intro m h
    let prev := Nat.rec (motive := fun _ => ℕ) 1 (fun i z => z ||| (z <<< (16 <<< i))) k
    change (prev ||| (prev <<< (16 <<< k))).testBit n = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih n h
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.shiftLeft_eq] at h
    have := ih _ h.2
    omega

private theorem recorded (L : List ℕ) (n : ℕ)
    (h : (L.foldr (fun u x => x ||| (1 <<< u)) (0:ℕ)).testBit n = true) :
    n ∈ L := by
  induction L with
  | nil => simp at h
  | cons u L ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft,
      Nat.testBit_two_pow, decide_eq_true_eq] at h
    exact List.mem_cons.mpr (h.elim (fun a => Or.inr (ih a)) (fun b => Or.inl b.symm))

private theorem mask_complete {m width n : ℕ}
    (h : (m &&& ((1 <<< width) - 1)) = (1 <<< width) - 1) (hn : n < width) :
    m.testBit n = true := by
  have hb : ((1 <<< width) - 1 : ℕ).testBit n = true := by
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hn
  have he := congrArg (fun x : ℕ => x.testBit n) h
  rw [Nat.testBit_and, hb, Bool.and_eq_true] at he
  exact he.1

private theorem swap_pair {n x y b v : ℕ}
    (eq : x^4 + 25*y^4 + b^2 + v^2 = n) (hne : b ≠ v) : 1 < a n := by
  apply (Set.one_lt_ncard (finite_solutions n)).mpr
  refine ⟨(x,b,5*y,5*v), (ordinary n x y b v).mpr eq, (x,v,5*y,5*b),
    (ordinary n x y v b).mpr (by omega), ?_⟩
  intro he
  exact hne (congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.1) he)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
/-- The kernel checks a bit for each primitive index below 2^21. The 55
    supplemental pairs are checked directly against the cleared equation. -/
theorem primitive_prefix {n : ℕ} (hn : n < 2097152) (hd : ¬ 16 ∣ n)
    (hm : n ∉ ({7,8,23,44,47} : Finset ℕ)) : 1 < a n := by
  let patches : List (ℕ × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) :=
    [(3,(0,1,1,7),(1,0,1,7)), (12,(1,1,3,13),(1,3,1,7)),
      (15,(1,1,1,18),(1,2,3,13)), (19,(0,3,3,13),(1,1,4,13)),
      (22,(0,3,1,18),(1,1,2,22)), (24,(0,2,2,22),(2,2,0,10)),
      (28,(1,1,5,5),(1,5,1,7)), (72,(0,2,4,38),(0,6,0,30)),
      (88,(0,6,6,2),(2,2,4,38)), (92,(1,9,3,13),(3,1,3,13)),
      (95,(1,6,3,37),(1,9,1,18)), (103,(1,2,7,7),(1,10,1,7)),
      (124,(1,5,7,7),(1,7,1,43)), (168,(0,2,4,62),(0,2,8,2)),
      (184,(2,2,4,62),(2,2,8,2)), (239,(1,9,3,62),(1,15,1,18)),
      (264,(0,10,4,62),(0,10,8,2)), (268,(1,11,5,55),(1,13,7,7)),
      (280,(0,6,2,78),(2,10,4,62)), (348,(1,1,1,93),(1,11,7,57)),
      (407,(1,3,9,58),(1,10,3,87)), (408,(0,2,10,10),(2,14,0,70)),
      (428,(1,9,1,93),(1,11,3,87)), (460,(1,1,1,107),(1,17,7,43)),
      (463,(1,2,1,107),(3,6,1,93)), (472,(0,2,6,102),(0,6,6,98)),
      (524,(1,3,3,113),(1,9,7,93)), (543,(1,2,9,83),(1,10,7,93)),
      (568,(0,10,6,102),(0,18,2,78)), (607,(1,1,11,22),(1,7,1,118)),
      (623,(1,6,11,3),(1,15,9,58)), (664,(0,14,6,102),(2,10,8,98)),
      (748,(1,7,11,53),(1,17,1,107)), (887,(1,11,3,138),(1,27,3,62)),
      (1048,(0,18,10,90),(2,22,8,98)), (1052,(1,9,9,133),(3,1,9,133)),
      (1084,(1,1,7,157),(1,11,11,97)), (1247,(1,30,1,93),(1,33,3,62)),
      (1436,(1,25,9,117),(1,33,1,93)), (1463,(1,34,3,87),(1,34,9,33)),
      (1532,(1,3,11,153),(1,9,11,147)), (1567,(1,17,13,58),(1,22,7,157)),
      (1580,(1,39,3,37),(3,3,1,193)), (1607,(1,2,9,183),(1,29,3,138)),
      (1688,(0,2,6,202),(0,38,2,78)), (1751,(1,6,1,207),(1,38,3,87)),
      (1783,(1,14,7,193),(1,19,7,182)), (1943,(1,27,13,42),(3,3,11,178)),
      (1948,(1,19,7,193),(1,23,13,83)), (2047,(1,7,7,218),(1,14,13,133)),
      (2348,(1,23,3,213),(3,3,13,167)), (3304,(2,14,2,278),(2,22,14,178)),
      (4152,(0,2,2,322),(2,18,8,302)), (6535,(1,2,13,367),(1,26,19,127)),
      (11407,(1,10,23,53),(1,41,11,478))]
  let value (p : ℕ × ℕ × ℕ × ℕ) :=
    25*(p.1^4 + p.2.1^2) + (p.2.2.1^4 + p.2.2.2^2)
  have valid : ∀ p ∈ patches,
      value p.2.1 = 25*p.1 ∧ value p.2.2 = 25*p.1 ∧ p.2.1 ≠ p.2.2 := by
    unfold patches value
    decide +kernel
  let pairs := Nat.rec (motive := fun _ => ℕ × ℕ) (0,0)
    (fun i p => (p.1 ||| (1 <<< i^2), p.2 ||| (p.1 <<< i^2))) 1449
  let move := fun (r x k : ℕ) => Nat.rec (motive := fun _ => ℕ) 0
    (fun i z => z ||| (x <<< (r*i^4))) k
  let mult := Nat.rec (motive := fun _ => ℕ) 1
    (fun i z => z ||| (z <<< (16 <<< i))) 17
  let rest := [7,8,23,44,47] ++ patches.map Prod.fst
  let extras := rest.foldr (fun u x => x ||| (1 <<< u)) (0:ℕ)
  let regular := move 25 (move 1 pairs.2 39) 18
  let low := (1 <<< 2097152) - 1
  have cover : ((regular ||| mult ||| extras) &&& low) = low := by
    unfold regular mult extras low rest patches move pairs
    decide +kernel
  have hit := mask_complete cover hn
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_or, Bool.or_eq_true] at hit
  rcases hit with (reg | mul) | extra
  · obtain ⟨y,u,hu,ey⟩ := quartic_shift 25 (move 1 pairs.2 39) 18 n reg
    obtain ⟨x,r,hr,ex⟩ := quartic_shift 1 pairs.2 39 u hu
    obtain ⟨b,v,hbv,eq⟩ := distinct_squares 1449 r hr
    exact swap_pair (x := x) (y := y) (by omega) hbv.ne
  · exact (hd (multiples_of_16 17 n mul)).elim
  · have mem := recorded rest n extra
    rcases List.mem_append.mp mem with listed | others
    · simp at listed hm
      omega
    obtain ⟨p,hp,ep⟩ := List.mem_map.mp others
    obtain ⟨e₁,e₂,ne⟩ := valid p hp
    rw [ep] at e₁ e₂
    apply (Set.one_lt_ncard (finite_solutions n)).mpr
    exact ⟨p.2.1,(clear25 ..).mpr e₁,p.2.2,(clear25 ..).mpr e₂,ne⟩

private theorem strip16 (n : ℕ) (hn : 0 < n) :
    ∃ k m : ℕ, n = 16^k*m ∧ ¬ 16 ∣ m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hd : 16 ∣ n
    · obtain ⟨q,hq⟩ := hd
      obtain ⟨k,m,he,hm⟩ := ih q (by omega) (by omega)
      refine ⟨k+1,m,?_,hm⟩
      rw [hq,he,pow_succ',mul_assoc]
    · exact ⟨0,n,by simp,hd⟩

private theorem classify (n : ℕ)
    (tail : ∀ r : ℕ, r ≤ n → 2097152 ≤ r → ¬ 16 ∣ r → 1 < a r) :
    0 < a n ∧ (a n = 1 ↔
      n = 0 ∨ ∃ k m : ℕ, m ∈ ({7,8,23,44,47} : Finset ℕ) ∧ n = 16^k*m) := by
  by_cases listed : n = 0 ∨ ∃ k m : ℕ, m ∈ ({7,8,23,44,47} : Finset ℕ) ∧ n = 16^k*m
  · have one := listed_unique n listed
    exact ⟨by omega, fun _ => listed, listed_unique n⟩
  have pos : 0 < n := Nat.pos_of_ne_zero (fun e => listed (Or.inl e))
  obtain ⟨k,m,eq,hd⟩ := strip16 n pos
  have hm : m ∉ ({7,8,23,44,47} : Finset ℕ) := fun h => listed (Or.inr ⟨k,m,h,eq⟩)
  have le : m ≤ n := by
    rw [eq]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have large : 1 < a m := by
    rcases lt_or_ge m 2097152 with sm | big
    · exact primitive_prefix sm hd hm
    · exact tail m le big hd
  have cnt : a n = a m := eq ▸ scale_power k m
  exact ⟨by omega, fun h => by omega, listed_unique n⟩

/-- The classification holds unconditionally for 16^k times any integer
    in the interval [0, 2^21). -/
theorem certified_family (r k : ℕ) (hr : r < 2097152) :
    let n := 16^k*r
    0 < a n ∧ (a n = 1 ↔ n = 0 ∨
      ∃ j m : ℕ, m ∈ ({7,8,23,44,47} : Finset ℕ) ∧ n = 16^j*m) := by
  intro n
  have lower := classify r (by intros; omega)
  have eq : a n = a r := scale_power k r
  refine ⟨eq.symm ▸ lower.1, ?_, listed_unique n⟩
  intro h
  rcases lower.2.mp (eq.symm.trans h) with hz | ⟨j,m,hm,hj⟩
  · left
    simp [n,hz]
  · refine Or.inr ⟨k+j,m,hm,?_⟩
    dsimp [n]
    rw [hj,pow_add,mul_assoc]

/-- The remaining two statements are equivalent to the conjecture.
    The reverse implication needs only the entry's original only-if direction. -/
theorem exact_reduction :
    H1 ∧ H2 ↔ ∀ n : ℕ, 0 < a n ∧ (a n = 1 → n = 0 ∨
      ∃ k m : ℕ, m ∈ ({7,8,23,44,47} : Finset ℕ) ∧ n = 16^k*m) := by
  constructor
  · intro h n
    have full := classify n (fun r _ => primitive_tail.mp h r)
    exact ⟨full.1,full.2.mp⟩
  · intro h
    apply primitive_tail.mpr
    intro n hn hd
    obtain ⟨pos,unique⟩ := h n
    by_contra bad
    rcases unique (by omega) with hz | ⟨k,m,hm,eq⟩
    · omega
    cases k with
    | zero =>
      rw [pow_zero,one_mul] at eq
      simp at hm
      omega
    | succ k =>
      rw [pow_succ',mul_assoc] at eq
      exact hd ⟨_,eq⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a349942.main := by
  intro h1 h2
  exact exact_reduction.mp ⟨h1,h2⟩

end OMA.R_oeis_a349942_R2
