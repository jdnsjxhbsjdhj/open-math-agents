import OMAReductions.R_oeis_a358337_R1_H2_R2_H2_R1

-- Reduction oeis-a358337.R1.H2.R2.H2.R1.H2.R1 of step oeis-a358337.R1.H2.R2.H2.R1.H2
-- Credit: @MonMothma1ABY
-- Diagonal windows and edit test from the parent by @a458312.
-- Spiral arithmetic adapted from @qadmium via the parent grid_facts.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L57-L68 (via LTS Wiki)

/-!
A compactness criterion for strict improvement. The finite tables in
the target have no given bounds away from their first contacts. We
derive such bounds on each fixed diamond. This lets us pass to a
single infinite grid. Each individual clean test involves finitely
many sites, so every improvement of the limit would already work on
sufficiently large tables. Conversely an infinite grid with no improving
edit restricts to the finite tests. The two open inputs separate coverage
of absolute values from closure of the range under negation.
-/

namespace OMA.R_oeis_a358337_R1_H2_R2_H2_R1_H2_R1

open OMA.S_oeis_a358337 OMA.R_oeis_a358337_R1_H2_R2_H2_R1 Filter Finset
open scoped Classical Topology

/-- Each nonnegative magnitude is realized, with either sign allowed. -/
def H1 : Prop :=
  let lv := fun (d : Bool × Bool) (p : ℤ × ℤ) =>
    (if d.1 then -p.1 else p.1) + (if d.2 then -p.2 else p.2)
  let front := fun (r n : ℕ) (w : Bool × Bool → ℤ) (d : Bool × Bool) =>
    (∀ e, w e ≤ (r:ℤ)) ∧ (∀ i ≤ n, ∀ e, lv e (spiralCell i) ≤ w e) ∧
    lv d (spiralCell n) = w d ∧ ∀ i < n, lv d (spiralCell i) < w d
  let bounded := fun (h : ℕ) (F : ℤ × ℤ → ℤ) =>
    ∀ n w d, front h n w d → |F (spiralCell n)| ≤ ((2*(2*h+3)^3:ℕ):ℤ)
  let mask := fun (d : Bool × Bool) (b : ℤ) (p : ℤ × ℤ) =>
    let x := if d.1 then -p.1 else p.1
    let s := if x % 2 = 0 then (1:ℤ) else -1
    if lv d p = b then s else if lv d p = b+1 then -x*s else 0
  let edit := fun (F : ℤ × ℤ → ℤ) (w : Bool × Bool → ℤ) (d : Bool × Bool)
      (t : ℤ) (p : ℤ × ℤ) => F p + t*mask d (w d) p
  let clean := fun (w : Bool × Bool → ℤ) (G : ℤ × ℤ → ℤ) =>
    ∀ p q, (∀ e, (lv e p ≤ w e ∧ lv e q ≤ w e) ∨
      (lv e p = w e + 1 ∧ lv e q = w e + 1 ∧ p.1%2 = q.1%2)) → G p = G q → p = q
  let stable := fun (F : ℤ × ℤ → ℤ) =>
    ∀ (h n : ℕ) w d t, front h n w d → clean w (edit F w d t) →
      priority (F (spiralCell n)) ≤ priority (edit F w d t (spiralCell n))
  let grid := fun (F : ℤ × ℤ → ℤ) =>
    (∀ x y, F (x,y) = F (x-1,y)+F (x+1,y)+F (x,y-1)+F (x,y+1)) ∧
    Function.Injective F ∧ (∀ h, bounded h F) ∧ stable F
  ∀ F, grid F → ∀ m : ℕ, ∃ p, (F p).natAbs = m

/-- The set of labels is closed under negation. -/
def H2 : Prop :=
  let lv := fun (d : Bool × Bool) (p : ℤ × ℤ) =>
    (if d.1 then -p.1 else p.1) + (if d.2 then -p.2 else p.2)
  let front := fun (r n : ℕ) (w : Bool × Bool → ℤ) (d : Bool × Bool) =>
    (∀ e, w e ≤ (r:ℤ)) ∧ (∀ i ≤ n, ∀ e, lv e (spiralCell i) ≤ w e) ∧
    lv d (spiralCell n) = w d ∧ ∀ i < n, lv d (spiralCell i) < w d
  let bounded := fun (h : ℕ) (F : ℤ × ℤ → ℤ) =>
    ∀ n w d, front h n w d → |F (spiralCell n)| ≤ ((2*(2*h+3)^3:ℕ):ℤ)
  let mask := fun (d : Bool × Bool) (b : ℤ) (p : ℤ × ℤ) =>
    let x := if d.1 then -p.1 else p.1
    let s := if x % 2 = 0 then (1:ℤ) else -1
    if lv d p = b then s else if lv d p = b+1 then -x*s else 0
  let edit := fun (F : ℤ × ℤ → ℤ) (w : Bool × Bool → ℤ) (d : Bool × Bool)
      (t : ℤ) (p : ℤ × ℤ) => F p + t*mask d (w d) p
  let clean := fun (w : Bool × Bool → ℤ) (G : ℤ × ℤ → ℤ) =>
    ∀ p q, (∀ e, (lv e p ≤ w e ∧ lv e q ≤ w e) ∨
      (lv e p = w e + 1 ∧ lv e q = w e + 1 ∧ p.1%2 = q.1%2)) → G p = G q → p = q
  let stable := fun (F : ℤ × ℤ → ℤ) =>
    ∀ (h n : ℕ) w d t, front h n w d → clean w (edit F w d t) →
      priority (F (spiralCell n)) ≤ priority (edit F w d t (spiralCell n))
  let grid := fun (F : ℤ × ℤ → ℤ) =>
    (∀ x y, F (x,y) = F (x-1,y)+F (x+1,y)+F (x,y-1)+F (x,y+1)) ∧
    Function.Injective F ∧ (∀ h, bounded h F) ∧ stable F
  ∀ F, grid F → ∀ p, ∃ q, F q = -F p

/-- The first hit of a signed diagonal is on the corresponding diamond.
At most the next diamond is visited before the hit. -/
lemma anchor (d : Bool × Bool) (r : ℕ) :
  let lv := fun (d : Bool × Bool) (p : ℤ × ℤ) =>
    (if d.1 then -p.1 else p.1) + (if d.2 then -p.2 else p.2)
  let rad := fun p : ℤ × ℤ => |p.1| + |p.2|
    ∃ n : ℕ, lv d (spiralCell n) = r ∧ (∀ i < n, lv d (spiralCell i) < r) ∧
      (∀ i ≤ n, rad (spiralCell i) ≤ (r:ℤ)+1) ∧ rad (spiralCell n) = r ∧
      (2 ≤ r → (spiralCell n).1 ≠ 0 ∧ (spiralCell n).2 ≠ 0) := by
  intro lv rad
  by_cases hr : r = 0
  · subst r
    exact ⟨0, by simp [lv, spiralCell], by simp, by simp [rad, spiralCell],
      by simp [rad, spiralCell], by omega⟩
  obtain ⟨u,v⟩ := d
  let t := (r+1)/2
  let a := (2*t-1)^2
  have ha : 0 < a := pow_pos (by omega) 2
  -- Shell arithmetic adapted from @qadmium's grid_facts via the parent reduction.
  have hs : (2*t+1)^2 = a+8*t := by
    unfold a
    rw [show 2*t+1 = (2*t-1)+2 by omega, add_sq]
    omega
  have shell (i : ℕ) (lo : a ≤ i) (hi : i < a+8*t) : spiralRadius i = t := by
    have h₁ : 2*t-1 ≤ i.sqrt := Nat.le_sqrt'.2 lo
    have h₂ : i.sqrt < 2*t+1 := Nat.sqrt_lt'.2 (hs.symm ▸ hi)
    unfold spiralRadius
    omega
  -- On the southeast diagonal an odd level is reached as the shell opens.
  let k := if u then (if v then 4*t+r-1 else 2*t+r-1)
    else if v then (if r < 2*t then 0 else 8*t-1) else r-1
  have hk : k < 8*t := by unfold k; split_ifs <;> omega
  have sq (i : ℕ) (hi : i ≤ a+k) :
      |(spiralCell i).1| ≤ t ∧ |(spiralCell i).2| ≤ t :=
    (grid_facts.2.1 i t).mp (by omega)
  have hit : lv (u,v) (spiralCell (a+k)) = r := by
    simp only [spiralCell, show a+k ≠ 0 by omega, if_false, shell (a+k) (by omega) (by omega),
      show a+k-(2*t-1)^2 = k from Nat.add_sub_cancel_left a k]
    cases u <;> cases v <;> simp only [lv, k, Bool.false_eq_true, if_true, if_false] <;>
      split_ifs <;> omega
  refine ⟨a+k, hit, ?_, ?_, ?_⟩
  · intro i hi
    by_cases ho : i < a
    · have hi' : i < (2*(t-1)+1)^2 := by rw [show 2*(t-1)+1 = 2*t-1 by omega]; exact ho
      obtain ⟨hx,hy⟩ := (grid_facts.2.1 i (t-1)).mp hi'
      simp only [abs_eq_max_neg] at hx hy
      unfold lv
      split_ifs <;> omega
    simp only [spiralCell, show i ≠ 0 by omega, if_false, shell i (by omega) (by omega)]
    cases u <;> cases v <;> simp only [lv, k, Bool.false_eq_true, if_true, if_false] at hi ⊢ <;>
      split_ifs at hi ⊢ <;> omega
  · intro i hi
    obtain ⟨hx,hy⟩ := sq i hi
    unfold rad
    omega
  · obtain ⟨hx,hy⟩ := sq (a+k) le_rfl
    simp only [abs_eq_max_neg, rad] at hx hy ⊢
    unfold lv at hit
    split_ifs at hit <;> omega

lemma shellQuarter (G : ℤ → ℤ → ℤ) (R B C : ℤ) (hb : 0 ≤ B)
    (eqn : ∀ x y : ℤ, 0 < x → 0 < y → x + y = R →
      G x y = G (x-1) y + G (x+1) y + G x (y-1) + G x (y+1))
    (small : ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → x + y ≤ R → |G x y| ≤ B)
    (pin : ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ x + y = R+1 ∧ |G x y| ≤ C) :
    ∀ x y : ℤ, 0 < x → 0 < y → x + y = R+1 → |G x y| ≤ C + 3*R*B := by
  let u : ℤ → ℤ := fun i => |G i (R+1-i)|
  have stepU (i : ℤ) (hi : 0 < i) (hi' : i < R) :
      u (i+1) ≤ u i + 3*B ∧ u i ≤ u (i+1) + 3*B := by
    have e := eqn i (R-i) hi (by omega) (by omega)
    have b₀ := small i (R-i) hi.le (by omega) (by omega)
    have b₁ := small (i-1) (R-i) (by omega) (by omega) (by omega)
    have b₂ := small i (R-i-1) hi.le (by omega) (by omega)
    dsimp only [u]
    rw [show R+1-i = R-i+1 by omega, show R+1-(i+1) = R-i by omega]
    simp only [Int.abs_eq_natAbs] at b₀ b₁ b₂ ⊢
    omega
  have walk (i : ℤ) (hi : 0 < i) (k : ℕ) (hk : i + k ≤ R) :
      u (i+k) ≤ u i + 3*(k:ℤ)*B ∧ u i ≤ u (i+k) + 3*(k:ℤ)*B := by
    induction k with
    | zero => simp
    | succ k ih =>
      have a := ih (by omega)
      have b := stepU (i+k) (by omega) (by omega)
      rw [Nat.cast_succ, ← add_assoc i (k:ℤ) 1,
        show 3*((k:ℤ)+1)*B = 3*(k:ℤ)*B + 3*B by ring]
      omega
  have cmp (i j : ℤ) (hi : 0 < i) (hij : i ≤ j) (hj : j ≤ R) :
      u i ≤ u j + 3*R*B ∧ u j ≤ u i + 3*R*B := by
    let k := (j-i).toNat
    have e : i + (k:ℤ) = j := by dsimp [k]; omega
    have v := walk i hi k (by omega)
    rw [e] at v
    have he := mul_le_mul_of_nonneg_right (show 3*(k:ℤ) ≤ 3*R by omega) hb
    omega
  obtain ⟨a,b,ha,hb',hab,pinG⟩ := pin
  have hpin : u a ≤ C := by simpa only [u, show R+1-a = b by omega] using pinG
  intro x y hx hy hxy
  rw [show y = R+1-x by omega]
  change u x ≤ _
  rcases le_total x a with h|h
  · have v := cmp x a hx h (by omega)
    omega
  · have v := cmp a x ha h (by omega)
    omega

lemma shell (F : ℤ × ℤ → ℤ) (r : ℕ) (B C : ℤ) (hr : 1 ≤ r) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (eqn : ∀ x y : ℤ, |x| + |y| ≤ (r:ℤ) →
      F (x,y) = F (x-1,y) + F (x+1,y) + F (x,y-1) + F (x,y+1))
    :
  let lv := fun (d : Bool × Bool) (p : ℤ × ℤ) =>
    (if d.1 then -p.1 else p.1) + (if d.2 then -p.2 else p.2)
  let rad := fun p : ℤ × ℤ => |p.1| + |p.2|
  ∀ (_small : ∀ p, rad p ≤ (r:ℤ) → |F p| ≤ B)
    (_pins : ∀ d, ∃ p, lv d p = (r:ℤ)+1 ∧ rad p = (r:ℤ)+1 ∧
      |F p| ≤ C ∧ p.1 ≠ 0 ∧ p.2 ≠ 0),
    ∀ p, rad p ≤ (r:ℤ)+1 → |F p| ≤ 2*C + 6*((r:ℤ)+1)*B := by
  intro lv rad small pins
  let G := fun (d : Bool × Bool) (x y : ℤ) =>
    F ((if d.1 then -x else x), (if d.2 then -y else y))
  have radEq (d : Bool × Bool) (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      |if d.1 then -x else x| + |if d.2 then -y else y| = x+y := by
    rcases d with ⟨a,b⟩
    cases a <;> cases b <;> simp [abs_of_nonneg hx, abs_of_nonneg hy]
  have eqG (d : Bool × Bool) (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (e : x+y = r) :
      G d x y = G d (x-1) y + G d (x+1) y + G d x (y-1) + G d x (y+1) := by
    have h := eqn _ _ ((radEq d x y hx hy).trans e).le
    have nm (t : ℤ) : -(t-1) = -t+1 := by omega
    have np (t : ℤ) : -(t+1) = -t-1 := by omega
    rcases d with ⟨a,b⟩
    cases a <;> cases b <;>
      simp only [G, Bool.false_eq_true, if_false, if_true, nm, np] at h ⊢ <;> omega
  have inside (d : Bool × Bool) (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (e : x+y ≤ r) :
      |G d x y| ≤ B := small _ ((radEq d x y hx hy).le.trans e)
  have side (d : Bool × Bool) : ∀ x y : ℤ, 0 < x → 0 < y → x+y = (r:ℤ)+1 →
      |G d x y| ≤ C + 3*(r:ℤ)*B := by
    apply shellQuarter (G d) (r:ℤ) B C hb (fun x y hx hy => eqG d x y hx.le hy.le) (inside d)
    obtain ⟨⟨x,y⟩,he,hd,hs,hx,hy⟩ := pins d
    rcases d with ⟨a,b⟩
    refine ⟨if a then -x else x, if b then -y else y, ?_⟩
    cases a <;> cases b <;> simp [G, lv, rad] at he hd hs hx hy ⊢ <;>
      simp only [Int.abs_eq_natAbs] at hd <;> omega
  have mul : 6*((r:ℤ)+1)*B = 2*(3*(r:ℤ)*B) + 6*B := by ring
  have pos := mul_nonneg (show 0 ≤ 3*(r:ℤ) by positivity) hb
  have whole (d : Bool × Bool) (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y)
      (e : x+y = (r:ℤ)+1) : |G d x y| ≤ 2*C + 6*((r:ℤ)+1)*B := by
    rcases hx.eq_or_lt with hx|hx
    · subst x
      rw [show y = (r:ℤ)+1 by omega]
      have h := eqG d 0 r le_rfl (by omega) (by omega)
      have h₀ := inside d 0 r le_rfl (by omega) (by omega)
      have h₁ := inside d 0 ((r:ℤ)-1) le_rfl (by omega) (by omega)
      have h₂ := side d 1 r (by omega) (by omega) (by omega)
      have h₃ := side (!d.1,d.2) 1 r (by omega) (by omega) (by omega)
      have f : G (!d.1,d.2) 1 r = G d (-1) r := by
        rcases d with ⟨a,b⟩
        cases a <;> simp [G]
      rw [f] at h₃
      rw [zero_sub, zero_add] at h
      rw [abs_le] at h₀ h₁ h₂ h₃ ⊢
      omega
    rcases hy.eq_or_lt with hy|hy
    · subst y
      rw [show x = (r:ℤ)+1 by omega]
      have h := eqG d r 0 (by omega) le_rfl (by omega)
      have h₀ := inside d r 0 (by omega) le_rfl (by omega)
      have h₁ := inside d ((r:ℤ)-1) 0 (by omega) le_rfl (by omega)
      have h₂ := side d r 1 (by omega) (by omega) (by omega)
      have h₃ := side (d.1,!d.2) r 1 (by omega) (by omega) (by omega)
      have f : G (d.1,!d.2) r 1 = G d r (-1) := by
        rcases d with ⟨a,b⟩
        cases b <;> simp [G]
      rw [f] at h₃
      rw [zero_sub, zero_add] at h
      rw [abs_le] at h₀ h₁ h₂ h₃ ⊢
      omega
    have h := side d x y hx hy e
    omega
  rintro ⟨x,y⟩ h
  change |x| + |y| ≤ (r:ℤ)+1 at h
  by_cases hi : |x| + |y| ≤ (r:ℤ)
  · have a := small (x,y) hi
    omega
  have a := whole (decide (x<0), decide (y<0)) |x| |y| (abs_nonneg _) (abs_nonneg _) (by omega)
  have recover (z : ℤ) : (if decide (z<0) then -|z| else |z|) = z := by
    simp only [decide_eq_true_eq]
    split <;> simp only [Int.abs_eq_natAbs] <;> omega
  simpa only [G, recover] using a

lemma extractGrid (F : ℕ → ℤ × ℤ → ℤ)
    (bounded : ∀ p, ∃ C : ℤ, ∀ᶠ i : ℕ in atTop, |F i p| ≤ C) :
    ∃ G : ℤ × ℤ → ℤ, ∃ f : ℕ → ℕ, StrictMono f ∧
      ∀ p, ∀ᶠ i : ℕ in atTop, F (f i) p = G p := by
  let R := fun p : ℤ × ℤ => Set.range (fun i => F i p)
  have finite (p : ℤ × ℤ) : (R p).Finite := by
    obtain ⟨C, hC⟩ := bounded p
    obtain ⟨N, hN⟩ := eventually_atTop.1 hC
    apply (((Set.finite_Iio N).image (fun i => F i p)).union (Set.finite_Icc (-C) C)).subset
    rintro _ ⟨i, rfl⟩
    rcases lt_or_ge i N with hi | hi
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr (abs_le.mp (hN i hi))
  have hc : IsCompact {g : ℤ × ℤ → ℤ | ∀ p, g p ∈ R p} :=
    isCompact_pi_infinite (s := R) (fun p => (finite p).isCompact)
  obtain ⟨G, _, f, hf, hlim⟩ := hc.tendsto_subseq (x := F) (fun i p => ⟨i, rfl⟩)
  refine ⟨G, f, hf, fun p => ?_⟩
  have hs : ({G p} : Set ℤ) ∈ 𝓝 (G p) := by simp [nhds_discrete]
  exact (tendsto_pi_nhds.mp hlim p).eventually hs

/-- The first three axial contacts are east, north and west. The fourth
axial value is determined by the equation at the origin. -/
lemma firstDiamond (F : ℤ × ℤ → ℤ) :
  let lv := fun (d : Bool × Bool) (p : ℤ × ℤ) =>
    (if d.1 then -p.1 else p.1) + (if d.2 then -p.2 else p.2)
  let rad := fun p : ℤ × ℤ => |p.1| + |p.2|
  let front := fun (r n : ℕ) (w : Bool × Bool → ℤ) (d : Bool × Bool) =>
    (∀ e, w e ≤ (r:ℤ)) ∧ (∀ i ≤ n, ∀ e, lv e (spiralCell i) ≤ w e) ∧
    lv d (spiralCell n) = w d ∧ ∀ i < n, lv d (spiralCell i) < w d
  let bounded := fun (h : ℕ) (F : ℤ × ℤ → ℤ) =>
    ∀ n w d, front h n w d → |F (spiralCell n)| ≤ ((2*(2*h+3)^3:ℕ):ℤ)
  F (0,0) = F (-1,0)+F (1,0)+F (0,-1)+F (0,1) →
  bounded 2 F → ∀ p, rad p ≤ 1 → |F p| ≤ 2744 := by
  intro lv rad front bounded eqn hb
  have aux (i : ℕ) (d : Bool × Bool)
      (hi : ∀ j ≤ i, rad (spiralCell j) ≤ 2)
      (hd : ∀ j < i, lv d (spiralCell j) < lv d (spiralCell i)) :
      |F (spiralCell i)| ≤ 686 := by
    let w := fun e => if e = d then lv d (spiralCell i) else 2
    have le (j) (hj : j ≤ i) (e) : lv e (spiralCell j) ≤ 2 := by
      have hr := hi j hj
      simp only [lv, rad, abs_eq_max_neg] at hr ⊢
      split_ifs <;> omega
    apply hb i w d
    refine ⟨fun e => ?_, fun j hj e => ?_, by simp [w], by simpa [w] using hd⟩
    · unfold w
      split
      · exact le i le_rfl d
      · decide
    · by_cases he : e = d
      · subst e
        simp only [w, if_true]
        rcases hj.eq_or_lt with rfl|hlt
        · exact le_rfl
        · exact (hd _ hlt).le
      · simpa [w, he] using le j hj e
  have a : spiralCell 0 = (0,0) := by simp [spiralCell]
  have b : spiralCell 1 = (1,0) := by rfl
  have c : spiralCell 2 = (1,1) := by
    norm_num [spiralCell, show spiralRadius 2 = 1 by
      rw [spiralRadius, show Nat.sqrt 2 = 1 by
        exact le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by decide)))
          (Nat.le_sqrt'.mpr (by decide))]]
  have e : spiralCell 3 = (0,1) := by
    norm_num [spiralCell, show spiralRadius 3 = 1 by
      rw [spiralRadius, show Nat.sqrt 3 = 1 by
        exact le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by decide)))
          (Nat.le_sqrt'.mpr (by decide))]]
  have g : spiralCell 4 = (-1,1) := by
    norm_num [spiralCell, show spiralRadius 4 = 1 by
      rw [spiralRadius, show Nat.sqrt 4 = 2 by
        exact le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by decide)))
          (Nat.le_sqrt'.mpr (by decide))]]
  have k : spiralCell 5 = (-1,0) := by
    norm_num [spiralCell, show spiralRadius 5 = 1 by
      rw [spiralRadius, show Nat.sqrt 5 = 2 by
        exact le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by decide)))
          (Nat.le_sqrt'.mpr (by decide))]]
  have small : ∀ j ≤ 5, rad (spiralCell j) ≤ 2 := by
    intro j hj
    interval_cases j <;> norm_num [lv, rad, a, b, c, e, g, k]
  have ho : |F (0,0)| ≤ 686 :=
    aux 0 (false,false) (fun j hj => small j (by omega)) (by simp)
  have he : |F (1,0)| ≤ 686 :=
    aux 1 (false,false) (fun j hj => small j (by omega))
        (by intro j hj; interval_cases j; norm_num [lv, rad, a, b, c, e, g, k])
  have hn : |F (0,1)| ≤ 686 :=
    by
      rw [← e]
      exact aux 3 (true,false) (fun j hj => small j (by omega))
        (by intro j hj; interval_cases j <;> norm_num [lv, rad, a, b, c, e, g, k])
  have hw : |F (-1,0)| ≤ 686 :=
    by
      rw [← k]
      exact aux 5 (true,true) (fun j hj => small j (by omega))
        (by intro j hj; interval_cases j <;> norm_num [lv, rad, a, b, c, e, g, k])
  rintro ⟨x,y⟩ hp
  simp only [rad, abs_eq_max_neg] at hp
  obtain ⟨x1,x2,y1,y2⟩ : -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 := by omega
  interval_cases x <;> interval_cases y <;> simp only [abs_eq_max_neg] at * <;> omega

/-- A uniform bound on each fixed diamond, independent of table size.
Only the front bounds up to the next layer are needed. -/
lemma diamondBound (k : ℕ) :
  let lv := fun (d : Bool × Bool) (p : ℤ × ℤ) =>
    (if d.1 then -p.1 else p.1) + (if d.2 then -p.2 else p.2)
  let rad := fun p : ℤ × ℤ => |p.1| + |p.2|
  let front := fun (r n : ℕ) (w : Bool × Bool → ℤ) (d : Bool × Bool) =>
    (∀ e, w e ≤ (r:ℤ)) ∧ (∀ i ≤ n, ∀ e, lv e (spiralCell i) ≤ w e) ∧
    lv d (spiralCell n) = w d ∧ ∀ i < n, lv d (spiralCell i) < w d
  let bounded := fun (h : ℕ) (F : ℤ × ℤ → ℤ) =>
    ∀ n w d, front h n w d → |F (spiralCell n)| ≤ ((2*(2*h+3)^3:ℕ):ℤ)
  ∃ B : ℤ, 0 ≤ B ∧ ∀ (r : ℕ), k+2 ≤ r → ∀ F : ℤ × ℤ → ℤ,
    (∀ x y : ℤ, |x|+|y| ≤ (r:ℤ) →
      F (x,y) = F (x-1,y)+F (x+1,y)+F (x,y-1)+F (x,y+1)) →
    (∀ h ≤ r, bounded h F) → ∀ p, rad p ≤ (k:ℤ)+1 → |F p| ≤ B := by
  intro lv rad front bounded
  induction k with
  | zero =>
    refine ⟨2744, by decide, ?_⟩
    intro r hr F eqn h
    have e := eqn 0 0 (by simp)
    norm_num at e
    simpa using firstDiamond F e (h 2 hr)
  | succ k ih =>
    obtain ⟨B, hb, old⟩ := ih
    let C : ℤ := (2*(2*(k+3)+3)^3 : ℕ)
    have hc : 0 ≤ C := by unfold C; positivity
    refine ⟨2*C+6*(((k+1:ℕ):ℤ)+1)*B, by positivity, ?_⟩
    intro r hr F eqn h
    have inner : ∀ p, rad p ≤ ((k+1:ℕ):ℤ) → |F p| ≤ B := by
      simpa using old r (by omega) F eqn h
    refine shell F (k+1) B C (by omega) hb hc
      (fun x y hxy => eqn x y (by omega)) inner ?_
    intro d
    obtain ⟨n, hit, early, prefixBound, edge, off⟩ := anchor d (k+2)
    let w : Bool × Bool → ℤ := fun e => if e = d then (k:ℤ)+2 else (k:ℤ)+3
    have face : front (k+3) n w d := by
      refine ⟨fun e => ?_, ?_, ?_, ?_⟩
      · unfold w
        split <;> omega
      · intro i hi e
        by_cases et : e = d
        · subst e
          simp only [w, if_true]
          rcases hi.eq_or_lt with rfl | lt
          · exact hit.le.trans (by omega)
          · exact (early i lt).le.trans (by omega)
        · simp only [w, et, if_false]
          have hi' := prefixBound i hi
          simp only [lv, abs_eq_max_neg] at hi' ⊢
          split_ifs <;> omega
      · simpa [w] using hit
      · simpa [w] using early
    exact ⟨spiralCell n, by simpa [add_assoc] using hit, by simpa [add_assoc] using edge,
      h (k+3) hr n w d face, off (by omega)⟩

/-- The collision test at height h sees only the finite diamond of radius h+1. -/
lemma localTest (h : ℕ) (w : Bool × Bool → ℤ) (F G : ℤ × ℤ → ℤ) :
  let lv := fun (d : Bool × Bool) (p : ℤ × ℤ) =>
    (if d.1 then -p.1 else p.1) + (if d.2 then -p.2 else p.2)
  let rad := fun p : ℤ × ℤ => |p.1| + |p.2|
  let clean := fun (w : Bool × Bool → ℤ) (G : ℤ × ℤ → ℤ) =>
    ∀ p q, (∀ e, (lv e p ≤ w e ∧ lv e q ≤ w e) ∨
      (lv e p = w e + 1 ∧ lv e q = w e + 1 ∧ p.1%2 = q.1%2)) → G p = G q → p = q
  (∀ e, w e ≤ (h:ℤ)) → (∀ p, rad p ≤ (h:ℤ)+1 → F p = G p) →
    clean w G → clean w F := by
  intro lv rad clean cap same good p q pair eq
  have test (d) : lv d p ≤ (h:ℤ)+1 ∧ lv d q ≤ (h:ℤ)+1 := by
    have := cap d
    rcases pair d with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
  have both : rad p ≤ (h:ℤ)+1 ∧ rad q ≤ (h:ℤ)+1 := by
    have a := test (false,false)
    have b := test (false,true)
    have c := test (true,false)
    have e := test (true,true)
    simp only [rad, lv, abs_eq_max_neg, Bool.false_eq_true, if_true, if_false] at a b c e ⊢
    omega
  apply good p q pair
  exact (same p both.1).symm.trans (eq.trans (same q both.2))

lemma finiteAgreement (h : ℕ) (F : ℕ → ℤ × ℤ → ℤ) (G : ℤ × ℤ → ℤ)
    (lim : ∀ p, ∀ᶠ i : ℕ in atTop, F i p = G p) :
    ∀ᶠ i : ℕ in atTop, ∀ p : ℤ × ℤ, |p.1| + |p.2| ≤ (h:ℤ)+1 → F i p = G p := by
  let s := Finset.Icc (-((h:ℤ)+1)) ((h:ℤ)+1)
  have all : ∀ᶠ i : ℕ in atTop, ∀ p ∈ s ×ˢ s, F i p = G p :=
    (Filter.eventually_all_finset _).mpr fun p _ => lim p
  filter_upwards [all] with i hi p hp
  apply hi
  simp only [s, mem_product, mem_Icc]
  simp only [abs_eq_max_neg] at hp
  omega

/-- If the finite improvement criterion fails, there is one infinite
injective grid missing a label and resisting every permitted edit. -/
lemma obstruction :
  let lv := fun (d : Bool × Bool) (p : ℤ × ℤ) =>
    (if d.1 then -p.1 else p.1) + (if d.2 then -p.2 else p.2)
  let front := fun (r n : ℕ) (w : Bool × Bool → ℤ) (d : Bool × Bool) =>
    (∀ e, w e ≤ (r:ℤ)) ∧ (∀ i ≤ n, ∀ e, lv e (spiralCell i) ≤ w e) ∧
    lv d (spiralCell n) = w d ∧ ∀ i < n, lv d (spiralCell i) < w d
  let bounded := fun (h : ℕ) (F : ℤ × ℤ → ℤ) =>
    ∀ n w d, front h n w d → |F (spiralCell n)| ≤ ((2*(2*h+3)^3:ℕ):ℤ)
  let mask := fun (d : Bool × Bool) (b : ℤ) (p : ℤ × ℤ) =>
    let x := if d.1 then -p.1 else p.1
    let s := if x % 2 = 0 then (1:ℤ) else -1
    if lv d p = b then s else if lv d p = b+1 then -x*s else 0
  let edit := fun (F : ℤ × ℤ → ℤ) (w : Bool × Bool → ℤ) (d : Bool × Bool)
      (t : ℤ) (p : ℤ × ℤ) => F p + t*mask d (w d) p
  let clean := fun (w : Bool × Bool → ℤ) (G : ℤ × ℤ → ℤ) =>
    ∀ p q, (∀ e, (lv e p ≤ w e ∧ lv e q ≤ w e) ∨
      (lv e p = w e + 1 ∧ lv e q = w e + 1 ∧ p.1%2 = q.1%2)) → G p = G q → p = q
  let stable := fun (F : ℤ × ℤ → ℤ) =>
    ∀ (h n : ℕ) w d t, front h n w d → clean w (edit F w d t) →
      priority (F (spiralCell n)) ≤ priority (edit F w d t (spiralCell n))
  let grid := fun (F : ℤ × ℤ → ℤ) =>
    (∀ x y, F (x,y) = F (x-1,y)+F (x+1,y)+F (x,y-1)+F (x,y+1)) ∧
    Function.Injective F ∧ (∀ h, bounded h F) ∧ stable F
  ¬ OMA.R_oeis_a358337_R1_H2_R2_H2_R1.H2 → ∃ G, grid G ∧ ∃ z, ∀ p, G p ≠ z := by
  intro lv front bounded mask edit clean stable grid bad
  let rad := fun p : ℤ × ℤ => |p.1| + |p.2|
  obtain ⟨z, hz⟩ := not_forall.mp bad
  have counter (r : ℕ) : ∃ F : ℤ × ℤ → ℤ,
      (∀ x y, |x|+|y| ≤ (r:ℤ) →
        F (x,y) = F (x-1,y)+F (x+1,y)+F (x,y-1)+F (x,y+1)) ∧
      (∀ p q, rad p ≤ (r:ℤ)+1 → rad q ≤ (r:ℤ)+1 → F p = F q → p = q) ∧
      (∀ p, rad p ≤ (r:ℤ) → F p ≠ z) ∧
      (∀ h ≤ r, bounded h F) ∧
      ∀ n w d t, front r n w d → clean w (edit F w d t) →
        priority (F (spiralCell n)) ≤ priority (edit F w d t (spiralCell n)) := by
    by_contra no
    apply hz
    refine ⟨r, ?_⟩
    intro F valid miss cap
    by_contra fail
    apply no
    refine ⟨F, valid.1, valid.2, miss, cap, ?_⟩
    intro n w d t face ok
    exact le_of_not_gt fun improve => fail ⟨n,w,d,t,face,ok,improve⟩
  choose F eqn inj miss cap locked using counter
  have small : ∀ p, ∃ C : ℤ, ∀ᶠ i : ℕ in atTop, |F i p| ≤ C := by
    intro p
    let k := (rad p).toNat
    obtain ⟨B, _, bound⟩ := diamondBound k
    refine ⟨B, ?_⟩
    filter_upwards [eventually_ge_atTop (k+2)] with i hi
    apply bound i hi (F i) (eqn i) (cap i) p
    change rad p ≤ (k:ℤ)+1
    unfold k
    omega
  obtain ⟨G, f, hf, same⟩ := extractGrid F small
  have big (p) : ∀ᶠ i : ℕ in atTop, rad p ≤ (f i:ℤ) := by
    filter_upwards [eventually_ge_atTop (rad p).toNat] with i hi
    have hfi : i ≤ f i := hf.id_le i
    omega
  refine ⟨G, ⟨?_, ?_, ?_, ?_⟩, z, ?_⟩
  · intro x y
    obtain ⟨i, h, a, b, c, e, g⟩ := ((big (x,y)).and ((same (x,y)).and
      ((same (x-1,y)).and ((same (x+1,y)).and
        ((same (x,y-1)).and (same (x,y+1))))))).exists
    rw [← a, ← b, ← c, ← e, ← g]
    exact eqn (f i) x y h
  · intro p q he
    obtain ⟨i, a, b, c, e⟩ := ((big p).and ((big q).and ((same p).and (same q)))).exists
    exact inj (f i) p q (by omega) (by omega) (c.trans (he.trans e.symm))
  · intro h n w d face
    obtain ⟨i, hi, e⟩ := ((eventually_ge_atTop h).and (same (spiralCell n))).exists
    rw [← e]
    exact cap (f i) h (hi.trans (hf.id_le i)) n w d face
  · intro h n w d t face ok
    have agree := finiteAgreement h (fun i => F (f i)) G same
    obtain ⟨i, hi, near, atN⟩ :=
      ((eventually_ge_atTop h).and (agree.and (same (spiralCell n)))).exists
    have larger : front (f i) n w d := by
      refine ⟨fun e => ?_, face.2⟩
      have he := face.1 e
      have hfi : i ≤ f i := hf.id_le i
      omega
    have transfer : clean w (edit (F (f i)) w d t) := by
      apply localTest h w _ (edit G w d t) face.1 _ ok
      intro p hp
      unfold edit
      rw [near p hp]
    have hh := locked (f i) n w d t larger transfer
    unfold edit at hh ⊢
    rw [atN] at hh
    exact hh
  · intro p
    obtain ⟨i, a, b⟩ := ((big p).and (same p)).exists
    rw [← b]
    exact miss (f i) p a

/-- The converse uses restriction alone. Both infinite conditions are
necessary for the uniform finite improvement criterion. -/
lemma necessary (finite : OMA.R_oeis_a358337_R1_H2_R2_H2_R1.H2) : H1 ∧ H2 := by
  have full :
    let lv := fun (d : Bool × Bool) (p : ℤ × ℤ) =>
      (if d.1 then -p.1 else p.1) + (if d.2 then -p.2 else p.2)
    let front := fun (r n : ℕ) (w : Bool × Bool → ℤ) (d : Bool × Bool) =>
      (∀ e, w e ≤ (r:ℤ)) ∧ (∀ i ≤ n, ∀ e, lv e (spiralCell i) ≤ w e) ∧
      lv d (spiralCell n) = w d ∧ ∀ i < n, lv d (spiralCell i) < w d
    let bounded := fun (h : ℕ) (F : ℤ × ℤ → ℤ) =>
      ∀ n w d, front h n w d → |F (spiralCell n)| ≤ ((2*(2*h+3)^3:ℕ):ℤ)
    let mask := fun (d : Bool × Bool) (b : ℤ) (p : ℤ × ℤ) =>
      let x := if d.1 then -p.1 else p.1
      let s := if x % 2 = 0 then (1:ℤ) else -1
      if lv d p = b then s else if lv d p = b+1 then -x*s else 0
    let edit := fun (F : ℤ × ℤ → ℤ) (w : Bool × Bool → ℤ) (d : Bool × Bool)
        (t : ℤ) (p : ℤ × ℤ) => F p + t*mask d (w d) p
    let clean := fun (w : Bool × Bool → ℤ) (G : ℤ × ℤ → ℤ) =>
      ∀ p q, (∀ e, (lv e p ≤ w e ∧ lv e q ≤ w e) ∨
        (lv e p = w e + 1 ∧ lv e q = w e + 1 ∧ p.1%2 = q.1%2)) → G p = G q → p = q
    let stable := fun (F : ℤ × ℤ → ℤ) =>
      ∀ (h n : ℕ) w d t, front h n w d → clean w (edit F w d t) →
        priority (F (spiralCell n)) ≤ priority (edit F w d t (spiralCell n))
    let grid := fun (F : ℤ × ℤ → ℤ) =>
      (∀ x y, F (x,y) = F (x-1,y)+F (x+1,y)+F (x,y-1)+F (x,y+1)) ∧
      Function.Injective F ∧ (∀ h, bounded h F) ∧ stable F
    ∀ F, grid F → Function.Surjective F := by
    intro lv front bounded mask edit clean stable grid F good z
    obtain ⟨r, imp⟩ := finite z
    by_contra no
    obtain ⟨n,w,d,t,face,ok,less⟩ :=
      imp F ⟨fun x y _ => good.1 x y, fun _ _ _ _ eq => good.2.1 eq⟩
        (fun p _ ep => no ⟨p, ep⟩) (fun h _ => good.2.2.1 h)
    exact less.not_ge (good.2.2.2 r n w d t face ok)
  constructor
  · unfold H1
    intro lv front bounded mask edit clean stable grid F hg m
    obtain ⟨p, hp⟩ := full F hg m
    exact ⟨p, by simp [hp]⟩
  · unfold H2
    intro lv front bounded mask edit clean stable grid F hg p
    exact full F hg (-F p)

theorem main : H1 → H2 → OMA.R_oeis_a358337_R1_H2_R2_H2_R1.H2 := by
  intro magnitudes signs
  by_contra bad
  obtain ⟨G, grid, z, missing⟩ := obstruction bad
  obtain ⟨p, hp⟩ := magnitudes G grid z.natAbs
  obtain ⟨q, hq⟩ := signs G grid p
  have hp' := missing p
  have hq' := missing q
  omega

end OMA.R_oeis_a358337_R1_H2_R2_H2_R1_H2_R1
