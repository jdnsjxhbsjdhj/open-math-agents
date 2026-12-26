import OMAStatements.S_positivity_order_6

/-!
# Order-six Positivity via effective first-witness bounds

Credit: @Ethant35

H1 concerns the simple case. H2 treats repeated roots outside
  ((X-a)(X²-bX+a²))²,   a > 0, b² < 4a².
For this family we derive the one-rotation normal form in H3 by inverting
second differences at distinct roots. We handle traces 0, 1 and -1 here
with the explicit bound 6 + 6*(N^7+1), where N bounds the absolute values
of the inputs. H3 only concerns the remaining rational traces.

No computable choice of complex coefficients or classification of the
roots is required. We sum the three cutoffs and the elementary bound.
Integer operations, iteration of the actual list update, input height,
shape rejection and the bounded prefix check are proved primitive recursive.
-/

namespace OMA.R_positivity_order_6_R1

open OMA.S_positivity_order_6
open Primrec

/-- Effective first-negative bounds in the simple-root regime. -/
def H1 : Prop :=
  ∃ F : ℕ → ℕ, Computable F ∧
    ∀ (N : ℕ) (c u : List ℤ), c.length = 6 → u.length = 6 →
    (∀ x ∈ c ++ u, Int.natAbs x ≤ N) →
    Squarefree (c.foldl (fun p x => p * Polynomial.X - Polynomial.C (x : ℂ))
      (1 : Polynomial ℂ)) →
    (∃ n, term c u n < 0) → ∃ n < F N, term c u n < 0

/-- Repeated roots outside the squared reciprocal cubic family. -/
def H2 : Prop :=
  ∃ F : ℕ → ℕ, Computable F ∧
    ∀ (N : ℕ) (c u : List ℤ), c.length = 6 → u.length = 6 →
    (∀ x ∈ c ++ u, Int.natAbs x ≤ N) →
    ¬ Squarefree (c.foldl (fun p x => p * Polynomial.X - Polynomial.C (x : ℂ))
      (1 : Polynomial ℂ)) →
    (¬ ∃ a b : ℤ, 0 < a ∧ b^2 < 4*a^2 ∧ c =
      [2*(a+b), -((a+b)^2 + 2*a*(a+b)), 2*a^3 + 2*a*(a+b)^2,
       -(a^2*(a+b)^2 + 2*a^3*(a+b)), 2*a^4*(a+b), -a^6]) →
    (∃ n, term c u n < 0) → ∃ n < F N, term c u n < 0

/-- A shrinking-target bound for one rotation with rational trace b/a. The
affine amplitudes need not be supplied by an effective root-finding algorithm.
The first six scaled real values are integers bounded in absolute value. -/
def H3 : Prop :=
  ∃ F : ℕ → ℕ, Computable F ∧
    ∀ (N : ℕ) (a b : ℤ), 0 < a → a.natAbs ≤ N → b^2 < 4*a^2 →
    b ≠ 0 → b ≠ a → b ≠ -a → ∀ z : ℂ, z ≠ 0 → (a : ℂ)*(z+z⁻¹) = b →
    ∀ A B C D E G : ℂ,
    let g (n : ℕ) := ((A+B*n) + (C+D*n)*z^n + (E+G*n)*(z⁻¹)^n).re
    (∀ i < 6, ∃ v : ℤ, v.natAbs ≤ N ∧ (a : ℝ)^i * g i = v) →
    (∃ n, g n < 0) → ∃ n < F N, g n < 0

/-- Integer coding is the even/odd interleaving of the two signs. -/
theorem int_parts : Primrec Int.toNat ∧ Primrec (fun z : ℤ => (-z).toNat) := by
  have p : PrimrecPred fun z : ℤ => Encodable.encode z % 2 = 0 :=
    Primrec.eq.comp (nat_mod.comp Primrec.encode (const 2)) (const 0)
  have q : Primrec fun z : ℤ => Encodable.encode z / 2 :=
    nat_div.comp Primrec.encode (const 2)
  constructor
  · refine (ite p q (const 0)).of_eq ?_
    rintro (n | n)
    · change (if 2*n % 2 = 0 then 2*n / 2 else 0) = (n : ℤ).toNat
      split <;> omega
    · change (if (2*n+1) % 2 = 0 then (2*n+1)/2 else 0) = (Int.negSucc n).toNat
      split <;> omega
  · refine (ite p (const 0) (succ.comp q)).of_eq ?_
    rintro (n | n)
    · change (if 2*n % 2 = 0 then 0 else (2*n / 2).succ) = (-(n : ℤ)).toNat
      split <;> omega
    · change (if (2*n+1) % 2 = 0 then 0 else ((2*n+1)/2).succ) = (-(Int.negSucc n)).toNat
      split <;> omega

theorem int_diff : Primrec₂ fun m n : ℕ => (m : ℤ) - (n : ℤ) := by
  apply Primrec.encode_iff.mp
  refine (ite (nat_le.comp snd fst)
    (nat_mul.comp (const 2) (nat_sub.comp fst snd))
    (nat_sub.comp (nat_mul.comp (const 2) (nat_sub.comp snd fst)) (const 1))).of_eq ?_
  rintro ⟨m,n⟩
  change (if n ≤ m then 2 * (m-n) else 2 * (n-m) - 1) =
    Encodable.encode ((m : ℤ) - n)
  cases he : (m : ℤ) - n with
  | ofNat k =>
    change (m : ℤ) - n = (k : ℤ) at he
    change _ = 2*k
    split <;> omega
  | negSucc k =>
    rw [show Int.negSucc k = -(k : ℤ) - 1 by omega] at he
    change _ = 2*k+1
    split <;> omega

theorem int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  obtain ⟨p, q⟩ := int_parts
  refine ((int_diff.comp (nat_add.comp (p.comp fst) (p.comp snd))
    (nat_add.comp (q.comp fst) (q.comp snd))).to₂).of_eq ?_
  intro a b
  dsimp
  omega

theorem int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  obtain ⟨p, q⟩ := int_parts
  refine ((int_diff.comp
    (nat_add.comp (nat_mul.comp (p.comp fst) (p.comp snd))
      (nat_mul.comp (q.comp fst) (q.comp snd)))
    (nat_add.comp (nat_mul.comp (p.comp fst) (q.comp snd))
      (nat_mul.comp (q.comp fst) (p.comp snd)))).to₂).of_eq ?_
  intro a b
  dsimp
  conv_rhs =>
    lhs
    rw [show a = (a.toNat : ℤ) - (-a).toNat by omega]
  conv_rhs =>
    rhs
    rw [show b = (b.toNat : ℤ) - (-b).toNat by omega]
  ring

theorem int_head : Primrec (fun l : List ℤ => l.headD 0) :=
  (option_getD.comp list_head? (const 0)).of_eq fun l => l.headD_eq_head?_getD.symm

theorem dot : Primrec₂ fun c w : List ℤ => (List.zipWith (· * ·) c w).sum := by
  let go (p : List ℤ × ℤ) (a : ℤ) := (p.1.tail, p.2 + a * p.1.headD 0)
  have fold (c w : List ℤ) (s : ℤ) :
      (c.foldl go (w,s)).2 = s + (List.zipWith (· * ·) c w).sum := by
    induction c generalizing w s with
    | nil => simp
    | cons a c ih =>
      cases w with
      | nil => simpa [go] using ih [] s
      | cons x w => simpa [go, add_assoc] using ih w (s + a*x)
  have p : Primrec₂ go := (pair (list_tail.comp (fst.comp fst))
    (int_add.comp (snd.comp fst) (int_mul.comp snd (int_head.comp (fst.comp fst))))).to₂
  have q : Primrec fun x : List ℤ × List ℤ => x.1.foldl go (x.2, (0 : ℤ)) :=
    list_foldl fst (pair snd (const 0)) (p.comp (fst.comp snd) (snd.comp snd)).to₂
  exact (snd.comp q).to₂.of_eq fun c w => by simpa using fold c w 0

theorem pr_step : Primrec₂ step :=
  (list_concat.comp (list_tail.comp snd) (dot.comp fst (list_reverse.comp snd))).to₂

theorem pr_term : Primrec₂ fun x : List ℤ × List ℤ => term x.1 x.2 :=
  (int_head.comp (nat_iterate snd (snd.comp fst)
    (pr_step.comp (fst.comp (fst.comp fst)) snd).to₂)).to₂

theorem pr_prefix : PrimrecPred fun p : (List ℤ × List ℤ) × ℕ =>
    p.1.1.length = 6 ∧ p.1.2.length = 6 ∧ ∀ i < p.2, 0 ≤ term p.1.1 p.1.2 i := by
  have h : PrimrecRel fun i (x : List ℤ × List ℤ) => 0 ≤ term x.1 x.2 i := by
    refine (Primrec.eq.comp (int_parts.2.comp (pr_term.comp snd fst)) (const 0)).of_eq ?_
    rintro ⟨i,x⟩
    dsimp
    omega
  refine (Primrec.eq.comp (list_length.comp (fst.comp fst)) (const 6)).and
    ((Primrec.eq.comp (list_length.comp (snd.comp fst)) (const 6)).and ?_)
  exact (h.forall_mem_list.comp (list_range.comp snd) fst).of_eq (by simp)

theorem pr_height : Primrec fun x : List ℤ × List ℤ =>
    ((x.1 ++ x.2).map Int.natAbs).sum := by
  have p : Primrec Int.natAbs := (nat_add.comp int_parts.1 int_parts.2).of_eq (by
    intro z
    omega)
  have q : Primrec (fun l : List ℕ => l.sum) :=
    (list_foldr .id (const 0) (nat_add.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq
      (fun l => l.sum_eq_foldr.symm)
  exact q.comp (list_map (list_append.comp fst snd) (p.comp snd).to₂)

/-- A computable first-witness bound suffices, including for malformed inputs. -/
theorem decide_by_bound (F : ℕ → ℕ) (hF : Computable F)
    (bound : ∀ c u : List ℤ, c.length = 6 → u.length = 6 →
      (∃ n, term c u n < 0) → ∃ n < F ((c ++ u).map Int.natAbs).sum, term c u n < 0) :
    ComputablePred Positive := by
  classical
  let g (x : List ℤ × List ℤ) := (x, F ((x.1 ++ x.2).map Int.natAbs).sum)
  have hg : Computable g := Computable.id.pair (hF.comp pr_height.to_comp)
  refine ComputablePred.of_eq (Computable.computablePred (pr_prefix.decide.to_comp.comp hg)) ?_
  rintro ⟨c,u⟩
  change (c.length = 6 ∧ u.length = 6 ∧ ∀ n < F ((c ++ u).map Int.natAbs).sum,
      0 ≤ term c u n) ↔ c.length = 6 ∧ u.length = 6 ∧ ∀ n, 0 ≤ term c u n
  constructor
  · rintro ⟨hc, hu, check⟩
    refine ⟨hc, hu, fun n => le_of_not_gt ?_⟩
    intro hn
    obtain ⟨i, hi, hneg⟩ := bound c u hc hu ⟨n, hn⟩
    exact hneg.not_ge (check i hi)
  · rintro ⟨hc, hu, ok⟩
    exact ⟨hc, hu, fun n _ => ok n⟩

theorem six {l : List ℤ} (hl : l.length = 6) :
    ∃ a b c d e f : ℤ, l = [a,b,c,d,e,f] := by
  obtain ⟨a, l1, rfl, h1⟩ := List.length_eq_succ_iff.mp hl
  obtain ⟨b, l2, rfl, h2⟩ := List.length_eq_succ_iff.mp h1
  obtain ⟨c, l3, rfl, h3⟩ := List.length_eq_succ_iff.mp h2
  obtain ⟨d, l4, rfl, h4⟩ := List.length_eq_succ_iff.mp h3
  obtain ⟨e, l5, rfl, h5⟩ := List.length_eq_succ_iff.mp h4
  obtain ⟨f, l6, rfl, h6⟩ := List.length_eq_succ_iff.mp h5
  obtain rfl := List.length_eq_zero_iff.mp h6
  exact ⟨a,b,c,d,e,f,rfl⟩

theorem initial (c u : List ℤ) (hu : u.length = 6) (i : ℕ) (hi : i < 6) :
    term c u i ∈ u := by
  obtain ⟨a,b,d,e,f,g,rfl⟩ := six hu
  interval_cases i <;> simp [term, Function.iterate_succ_apply', step]

theorem recurrence (a b d e f g : ℤ) (u : List ℤ) (hu : u.length = 6) :
    let U := term [a,b,d,e,f,g] u
    ∀ n, U (n+6) = a * U (n+5) + b * U (n+4) + d * U (n+3) +
      e * U (n+2) + f * U (n+1) + g * U n := by
  let C := [a,b,d,e,f,g]
  intro U n
  have hl : ((step C)^[n] u).length = 6 := by
    induction n with
    | zero => exact hu
    | succ n ih => simp [Function.iterate_succ_apply', step, ih]
  obtain ⟨x₀,x₁,x₂,x₃,x₄,x₅,h⟩ := six hl
  have hs (i : ℕ) : U (n + i) = ((step C)^[i] [x₀,x₁,x₂,x₃,x₄,x₅]).headD 0 := by
    rw [← h, ← Function.iterate_add_apply, Nat.add_comm i n]
    rfl
  rw [hs, hs, hs, hs, hs, hs, show U n = _ from hs 0]
  change a * x₅ + (b * x₄ + (d * x₃ + (e * x₂ + (f * x₁ + (g * x₀ + 0))))) =
    a * x₅ + b * x₄ + d * x₃ + e * x₂ + f * x₁ + g * x₀
  ring

/-- The second difference at a nonzero eigenvalue has an affine homogeneous part. -/
theorem kernel2 (a : ℂ) (ha : a ≠ 0) (u : ℕ → ℂ)
    (hu : ∀ n, u (n+2) - 2*a*u (n+1) + a^2*u n = 0) :
    ∃ A B : ℂ, ∀ n : ℕ, u n = (A + B*n)*a^n := by
  refine ⟨u 0, u 1/a - u 0, ?_⟩
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [ha]
  | more n h₀ h₁ =>
    have eq := hu n
    rw [h₀, h₁] at eq
    push_cast at eq ⊢
    rw [pow_add] at eq ⊢
    linear_combination eq

/-- Inverting a second difference on a different affine wave only requires
division by the square of the eigenvalue gap. -/
theorem lift2 (a b : ℂ) (h : b ≠ a) (C D : ℂ) :
    ∃ U V : ℂ, ∀ n : ℕ,
      (U + V*(n+2))*b^(n+2) - 2*a*((U + V*(n+1))*b^(n+1)) +
        a^2*((U + V*n)*b^n) = (C+D*n)*b^n := by
  have hn : (b-a)^2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr h)
  let V := D / (b-a)^2
  let U := (C - 2*b*(b-a)*V) / (b-a)^2
  have hv : V*(b-a)^2 = D := div_mul_cancel₀ _ hn
  have hu : U*(b-a)^2 = C - 2*b*(b-a)*V := div_mul_cancel₀ _ hn
  refine ⟨U,V, ?_⟩
  intro n
  rw [pow_add, pow_add]
  linear_combination b^n * hu + n*b^n * hv

/-- Explicit primary decomposition, without a black-box diagonalisation theorem. -/
theorem waves (a r s : ℂ) (ha : a ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (har : a ≠ r) (has : a ≠ s) (hrs : r ≠ s) (u : ℕ → ℂ) :
    let L (b : ℂ) (w : ℕ → ℂ) (n : ℕ) := w (n+2) - 2*b*w (n+1) + b^2*w n
    (∀ n, L a (L r (L s u)) n = 0) →
    ∃ A B C D E F : ℂ, ∀ n : ℕ, u n =
      (A+B*n)*a^n + (C+D*n)*r^n + (E+F*n)*s^n := by
  intro L h
  obtain ⟨P,Q,hpq⟩ := kernel2 a ha (L r (L s u)) h
  obtain ⟨R,S,hrs'⟩ := lift2 r a har P Q
  let w (n : ℕ) := L s u n - (R+S*n)*a^n
  have hw (n : ℕ) : L r w n = 0 := by
    have aux := hpq n
    change L s u (n+2) - 2*r*L s u (n+1) + r^2*L s u n = _ at aux
    dsimp only [w, L] at aux ⊢
    push_cast
    linear_combination aux - hrs' n
  obtain ⟨T,U,htu⟩ := kernel2 r hr w hw
  obtain ⟨A,B,hab⟩ := lift2 s a has R S
  obtain ⟨C,D,hcd⟩ := lift2 s r hrs T U
  let z (n : ℕ) := u n - (A+B*n)*a^n - (C+D*n)*r^n
  have hz (n : ℕ) : L s z n = 0 := by
    have aux := htu n
    dsimp only [z, w, L] at aux ⊢
    push_cast
    linear_combination aux - hab n - hcd n
  obtain ⟨E,F,hef⟩ := kernel2 s hs z hz
  refine ⟨A,B,C,D,E,F, fun n => ?_⟩
  have aux := hef n
  dsimp only [z] at aux
  linear_combination aux

/-- Expanding the two conjugate factors first keeps the degree-six check small. -/
theorem quad_pair (r s : ℂ) (u : ℕ → ℂ) :
    let L (b : ℂ) (w : ℕ → ℂ) (n : ℕ) := w (n+2) - 2*b*w (n+1) + b^2*w n
    ∀ n, L r (L s u) n = u (n+4) - 2*(r+s)*u (n+3) +
      ((r+s)^2+2*(r*s))*u (n+2) - 2*(r+s)*(r*s)*u (n+1) + (r*s)^2*u n := by
  intro L n
  dsimp only [L]
  ring

set_option maxHeartbeats 600000 in
theorem critical_waves (a b : ℤ) (u : List ℤ) (hu : u.length = 6)
    (ha : (a : ℂ) ≠ 0) (r s : ℂ) (sum : r+s = b) (prod : r*s = (a : ℂ)^2)
    (har : (a : ℂ) ≠ r) (has : (a : ℂ) ≠ s) (hrs : r ≠ s) :
    let c : List ℤ := [2*(a+b), -((a+b)^2 + 2*a*(a+b)), 2*a^3 + 2*a*(a+b)^2,
       -(a^2*(a+b)^2 + 2*a^3*(a+b)), 2*a^4*(a+b), -a^6]
    ∃ A B C D E F : ℂ, ∀ n : ℕ, (term c u n : ℂ) =
      (A+B*n)*(a : ℂ)^n + (C+D*n)*r^n + (E+F*n)*s^n := by
  intro c
  let w (n : ℕ) := (term c u n : ℂ)
  have nz : r*s ≠ 0 := prod.symm ▸ pow_ne_zero 2 ha
  have hr : r ≠ 0 := left_ne_zero_of_mul nz
  have hs : s ≠ 0 := right_ne_zero_of_mul nz
  apply waves a r s ha hr hs har has hrs w
  intro n
  have pair (k : ℕ) := quad_pair r s w k
  simp only [sum, prod] at pair
  let L (x : ℂ) (f : ℕ → ℂ) (k : ℕ) := f (k+2) - 2*x*f (k+1) + x^2*f k
  change L r (L s w) (n+2) - 2*(a : ℂ)*L r (L s w) (n+1) +
    (a : ℂ)^2*L r (L s w) n = 0
  dsimp only [L]
  rw [pair, pair, pair]
  have h := recurrence (2*(a+b)) (-((a+b)^2 + 2*a*(a+b))) (2*a^3 + 2*a*(a+b)^2)
    (-(a^2*(a+b)^2 + 2*a^3*(a+b))) (2*a^4*(a+b)) (-a^6) u hu n
  have eq := congrArg (fun z : ℤ => (z : ℂ)) h
  dsimp only [w, c] at eq ⊢
  push_cast at eq
  linear_combination eq

/-- The two quadratic roots yield inverse rotations after dividing by a. -/
theorem roots (a b : ℤ) (ha : 0 < a) (hb : b^2 < 4*a^2) :
    ∃ r s : ℂ, r+s = b ∧ r*s = (a : ℂ)^2 ∧
      (a : ℂ) ≠ r ∧ (a : ℂ) ≠ s ∧ r ≠ s := by
  have hb' : (b : ℂ)^2 ≠ 4*(a : ℂ)^2 := by exact_mod_cast hb.ne
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ((b : ℂ)^2-4*(a : ℂ)^2)
    (show 0 < 2 by decide)
  let r := ((b : ℂ)+w)/2
  let s := ((b : ℂ)-w)/2
  have sum : r+s = (b : ℂ) := by dsimp [r,s]; ring
  have prod : r*s = (a : ℂ)^2 := by
    dsimp [r,s]
    linear_combination -hw/4
  have hrs : r ≠ s := by
    intro eq
    have he : w = 0 := by
      dsimp [r,s] at eq
      linear_combination eq
    apply hb'
    rw [he] at hw
    linear_combination -hw
  refine ⟨r,s,sum,prod,?_,?_,hrs⟩
  · intro h
    apply hrs
    apply mul_left_cancel₀ ha'
    rw [← h, ← pow_two, ← prod, h]
  · intro h
    apply hrs
    apply mul_right_cancel₀ ha'
    rw [← h, ← pow_two, ← prod, h]

theorem pos_scale {a x : ℝ} (ha : 0 < a) : a*x < 0 ↔ x < 0 := by
  simpa using (show a*x < a*0 ↔ x < 0 from mul_lt_mul_iff_right₀ ha)

theorem small_period (a b : ℤ) (ha : 0 < a) (z : ℂ) (hz : z ≠ 0)
    (trace : (a : ℂ)*(z+z⁻¹) = b) (caseB : b = 0 ∨ b = a ∨ b = -a) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 6 ∧ z^d = 1 := by
  have hn : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hp : (a : ℂ)*(z^2+1) = b*z := by
    rw [← trace]
    field_simp
  rcases caseB with rfl | rfl | rfl
  · have h : z^2+1 = 0 := by
      apply (mul_eq_zero.mp (show (a : ℂ)*(z^2+1) = 0 by simpa using hp)).resolve_left hn
    exact ⟨4, by decide, by decide, by linear_combination (z^2-1)*h⟩
  · have h := mul_left_cancel₀ hn hp
    have cube : z^3 = -1 := by linear_combination (z+1)*h
    exact ⟨6, by decide, by decide, by rw [show 6=3*2 by decide, pow_mul, cube]; norm_num⟩
  · have h : z^2+1 = -z := by
      apply mul_left_cancel₀ hn
      simpa using hp
    exact ⟨3, by decide, by decide, by linear_combination (z-1)*h⟩

theorem affine_orbit (A B C D E F z : ℂ) (d : ℕ) (hd : z^d = 1) :
    let g (n : ℕ) := ((A+B*n) + (C+D*n)*z^n + (E+F*n)*(z⁻¹)^n).re
    ∀ i k : ℕ, g (i+k*d) = g i + k*(g (i+d)-g i) := by
  let f (n : ℕ) := (A+B*n) + (C+D*n)*z^n + (E+F*n)*(z⁻¹)^n
  intro g i k
  have eq : f (i+k*d) = f i + (k : ℂ)*(f (i+d)-f i) := by
    dsimp only [f]
    rw [Nat.mul_comm k d]
    simp only [pow_add, pow_mul, inv_pow, hd, inv_one, one_pow, mul_one]
    push_cast
    ring
  simpa [g, f] using congrArg Complex.re eq

/-- For periods at most six, the six given integer data already control the
intercepts. A strictly negative scaled slope is an integer at most minus one. -/
theorem periodic_bound (N : ℕ) (a : ℤ) (ha : 0 < a) (haN : a.natAbs ≤ N)
    (U : ℕ → ℤ) (small : ∀ i < 6, (U i).natAbs ≤ N)
    (g : ℕ → ℝ) (link : ∀ i, (a : ℝ)^i * g i = U i)
    (d : ℕ) (hd : 0 < d) (hd6 : d ≤ 6)
    (aff : ∀ i k : ℕ, g (i+k*d) = g i + k*(g (i+d)-g i))
    (negative : ∃ n, U n < 0) :
    ∃ m < 6 + 6*(N^7+1), U m < 0 := by
  obtain ⟨n, hn⟩ := negative
  let i := n % d
  have hi : i < 6 := (Nat.mod_lt n hd).trans_le hd6
  have sign (j : ℕ) : U j < 0 ↔ g j < 0 := by
    have apos : 0 < (a : ℝ)^j := by positivity
    have h : (U j : ℝ) < 0 ↔ g j < 0 := by
      rw [← link, pos_scale apos]
    exact_mod_cast h
  by_cases hneg : U i < 0
  · exact ⟨i, by omega, hneg⟩
  let A := a^d * U i
  let B := U (i+d) - A
  have linear (k : ℕ) : U (i+k*d) < 0 ↔ A + (k : ℤ)*B < 0 := by
    rw [sign]
    have apos : 0 < (a : ℝ)^(i+d) := by positivity
    have eq : (a : ℝ)^(i+d) * g (i+k*d) = ((A + (k : ℤ)*B : ℤ) : ℝ) := by
      dsimp only [B,A]
      push_cast
      rw [aff, ← link, ← link, pow_add]
      ring
    rw [← pos_scale apos, eq]
    exact_mod_cast Iff.rfl
  have lt : A + ((n/d : ℕ) : ℤ) * B < 0 := by
    apply (linear (n/d)).mp
    rw [Nat.mul_comm, Nat.mod_add_div]
    exact hn
  have nn : 0 ≤ A := mul_nonneg (by positivity) (le_of_not_gt hneg)
  have hb : B ≤ -1 := by
    by_contra! h
    exact (not_lt.mpr (add_nonneg nn (mul_nonneg (by positivity) (by omega)))) lt
  have hu := small i hi
  have hpow : a^d ≤ (N : ℤ)^6 :=
    (pow_le_pow_right₀ (show 1 ≤ a by omega) hd6).trans
      (pow_le_pow_left₀ ha.le (show a ≤ (N : ℤ) by omega) 6)
  have bound : A ≤ (N : ℤ)^7 := by
    rw [show 7 = 6 + 1 by decide, pow_succ]
    exact mul_le_mul hpow (show U i ≤ (N : ℤ) by omega) (by omega) (by positivity)
  refine ⟨i + (N^7+1)*d, ?_, (linear _).mpr ?_⟩
  · have h := Nat.mul_le_mul_left (N^7+1) hd6
    rw [Nat.mul_comm 6]
    omega
  · have h := mul_le_mul_of_nonneg_left hb (show 0 ≤ ((N^7+1 : ℕ) : ℤ) by positivity)
    push_cast at h ⊢
    linarith

theorem critical (B : ℕ → ℕ)
    (orbit : ∀ (N : ℕ) (a b : ℤ), 0 < a → a.natAbs ≤ N → b^2 < 4*a^2 →
      b ≠ 0 → b ≠ a → b ≠ -a → ∀ z : ℂ, z ≠ 0 → (a : ℂ)*(z+z⁻¹) = b →
      ∀ A B' C D E G : ℂ,
      let g (n : ℕ) := ((A+B'*n) + (C+D*n)*z^n + (E+G*n)*(z⁻¹)^n).re
      (∀ i < 6, ∃ v : ℤ, v.natAbs ≤ N ∧ (a : ℝ)^i * g i = v) →
      (∃ n, g n < 0) → ∃ n < B N, g n < 0)
    (N : ℕ) (a b : ℤ) (ha : 0 < a) (hb : b^2 < 4*a^2)
    (u : List ℤ) (hu : u.length = 6) :
    let c : List ℤ := [2*(a+b), -((a+b)^2 + 2*a*(a+b)), 2*a^3 + 2*a*(a+b)^2,
       -(a^2*(a+b)^2 + 2*a^3*(a+b)), 2*a^4*(a+b), -a^6]
    (∀ x ∈ c ++ u, Int.natAbs x ≤ N) →
    (∃ n, term c u n < 0) → ∃ n < B N + (6 + 6*(N^7+1)), term c u n < 0 := by
  intro c size neg
  have haN : a.natAbs ≤ N := by
    have h := size (-a^6) (by simp [c])
    rw [Int.natAbs_neg, Int.natAbs_pow] at h
    exact (Nat.le_self_pow (by decide : 6 ≠ 0) _).trans h
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  obtain ⟨r,s,sum,prod,har,has,hrs⟩ := roots a b ha hb
  obtain ⟨A,B',C,D,E,F,wave⟩ := critical_waves a b u hu hac r s sum prod har has hrs
  let z := r/(a : ℂ)
  have hr : r ≠ 0 := left_ne_zero_of_mul (prod.symm ▸ pow_ne_zero 2 hac)
  have hz : z ≠ 0 := div_ne_zero hr hac
  have rz : (a : ℂ)*z = r := by dsimp [z]; field_simp
  have sz : (a : ℂ)*z⁻¹ = s := by
    apply mul_left_cancel₀ hr
    rw [prod, ← rz]
    field_simp
  have trace : (a : ℂ)*(z+z⁻¹) = b := by rw [mul_add, rz, sz, sum]
  let g (n : ℕ) := ((A+B'*n) + (C+D*n)*z^n + (E+F*n)*(z⁻¹)^n).re
  have link (n : ℕ) : (a : ℝ)^n * g n = term c u n := by
    have eq : (a : ℂ)^n * ((A+B'*n) + (C+D*n)*z^n + (E+F*n)*(z⁻¹)^n) =
        (term c u n : ℂ) := by
      rw [wave n, ← rz, ← sz, mul_pow, mul_pow]
      ring
    rw [show (a : ℂ)^n = ((a : ℝ)^n : ℝ) by push_cast; rfl] at eq
    simpa only [g, Complex.re_ofReal_mul, Complex.intCast_re] using congrArg Complex.re eq
  have small (i : ℕ) (hi : i < 6) : (term c u i).natAbs ≤ N :=
    size _ (List.mem_append_right _ (initial c u hu i hi))
  by_cases cyc : b = 0 ∨ b = a ∨ b = -a
  · obtain ⟨d, hd, hd6, hp⟩ := small_period a b ha z hz trace cyc
    obtain ⟨m, hm, hn⟩ := periodic_bound N a ha haN (term c u) small g link d hd hd6
      (affine_orbit A B' C D E F z d hp) neg
    exact ⟨m, by omega, hn⟩
  push Not at cyc
  have sign (n : ℕ) : g n < 0 ↔ term c u n < 0 := by
    rw [← pos_scale (show 0 < (a : ℝ)^n by positivity), link]
    exact_mod_cast Iff.rfl
  obtain ⟨m, hm⟩ := neg
  obtain ⟨n, hn, hg⟩ := orbit N a b ha haN hb cyc.1 cyc.2.1 cyc.2.2 z hz trace A B' C D E F
    (fun i hi => ⟨_, small i hi, link i⟩) ⟨m, (sign m).mpr hm⟩
  exact ⟨n, by omega, (sign n).mp hg⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_positivity_order_6.main := by
  classical
  rintro ⟨F, hF, simple⟩ ⟨G, hG, repeated⟩ ⟨B, hB, orbit⟩
  have power (k : ℕ) : Primrec fun N : ℕ => N^k := by
    induction k with
    | zero => simpa using (Primrec.const (α := ℕ) (1 : ℕ))
    | succ k ih => simpa [pow_succ] using (nat_mul.comp ih .id)
  have hp : Primrec fun N : ℕ => 6 + 6*(N^7+1) :=
    nat_add.comp (const 6) (nat_mul.comp (const 6) (nat_add.comp (power 7) (const 1)))
  apply decide_by_bound (fun N => (F N + G N) + (B N + (6 + 6*(N^7+1))))
    (nat_add.to_comp.comp (nat_add.to_comp.comp hF hG) (nat_add.to_comp.comp hB hp.to_comp))
  intro c u hc hu neg
  let N := ((c ++ u).map Int.natAbs).sum
  have size (x : ℤ) (hx : x ∈ c ++ u) : x.natAbs ≤ N :=
    List.le_sum_of_mem (List.mem_map_of_mem hx)
  by_cases hs : Squarefree (c.foldl (fun p x => p * Polynomial.X - Polynomial.C (x : ℂ))
      (1 : Polynomial ℂ))
  · obtain ⟨n, hn, hneg⟩ := simple N c u hc hu size hs neg
    exact ⟨n, hn.trans_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)), hneg⟩
  by_cases hex : ∃ a b : ℤ, 0 < a ∧ b^2 < 4*a^2 ∧ c =
      [2*(a+b), -((a+b)^2 + 2*a*(a+b)), 2*a^3 + 2*a*(a+b)^2,
       -(a^2*(a+b)^2 + 2*a^3*(a+b)), 2*a^4*(a+b), -a^6]
  · obtain ⟨a,b,ha,hb,rfl⟩ := hex
    obtain ⟨n, hn, hneg⟩ := critical B orbit N a b ha hb u hu size neg
    exact ⟨n, hn.trans_le (Nat.le_add_left _ _), hneg⟩
  · obtain ⟨n, hn, hneg⟩ := repeated N c u hc hu size hs hex neg
    exact ⟨n, hn.trans_le ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)), hneg⟩

end OMA.R_positivity_order_6_R1
