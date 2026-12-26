import OMAReductions.R_mo_486328_R1_H1_R2

/-!
# From a relation on integers to a real analytic relation

The first hypothesis asks for the one-dimensional eventual-zero dichotomy
in a ring of functions closed under factorial on the positive half-line.
This follows mathematically from van den Dries and Speissegger, The field
of reals with multisummable series and the exponential function (2000).

The second hypothesis separates real analytic factorial monomials, with
arbitrary powers of the independent variable. We prove the passage from
natural-number evaluations to this statement using real analyticity,
the identity principle and an expansion in polynomial coefficients.

Author: GPT 6.3 Astra
Credit: @TommyMaHaoKun
SPDX-License-Identifier: Apache-2.0
-/

namespace OMA.R_mo_486328_R1_H1_R2_H2_R1

open OMA.S_mo_486328 Polynomial Filter Finset
open scoped Topology

/-- A one-variable consequence of o-minimality with positive-real Gamma. -/
def H1 : Prop :=
  ∃ R : Subring (ℝ → ℝ), (fun x => x) ∈ R ∧
    (∀ f ∈ R, (∀ x : ℝ, 0 < x → 0 ≤ f x) →
      (fun x => Real.Gamma (f x + 1)) ∈ R) ∧
    ∀ f ∈ R, (∀ᶠ x in atTop, f x = 0) ∨ (∀ᶠ x in atTop, f x ≠ 0)

/-- A holomorphic extension near the positive axis gives real analyticity. -/
lemma gamma_positive_analytic (x : ℝ) (hx : 0 < x) :
    AnalyticAt ℝ Real.Gamma x := by
  have h : AnalyticAt ℂ Complex.Gamma (x : ℂ) := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    have hpos : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), 0 < z.re :=
      continuousAt_const.eventually_lt Complex.continuous_re.continuousAt
        (show 0 < (x : ℂ).re from hx)
    filter_upwards [hpos] with z hz
    apply Complex.differentiableAt_Gamma
    intro m hm
    rw [hm, Complex.neg_re, Complex.natCast_re] at hz
    exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg m))) hz
  have hr : AnalyticAt ℝ Complex.Gamma (x : ℂ) := h.restrictScalars
  exact (Complex.reCLM.analyticAt _).comp
    (hr.comp (Complex.ofRealCLM.analyticAt x))

/-- Intersect with the analytic functions to invoke the identity theorem. -/
lemma analytic_subring (h : H1) :
    ∃ R : Subring (ℝ → ℝ), (fun x => x) ∈ R ∧
      (∀ f ∈ R, (∀ x : ℝ, 0 < x → 0 ≤ f x) →
        (fun x => Real.Gamma (f x + 1)) ∈ R) ∧
      ∀ f ∈ R, (∀ n : ℕ, f n = 0) → ∀ x : ℝ, 0 < x → f x = 0 := by
  obtain ⟨S, hx, hΓ, hzero⟩ := h
  let R : Subring (ℝ → ℝ) := {
    carrier := { f | f ∈ S ∧ AnalyticOnNhd ℝ f (Set.Ioi 0) }
    zero_mem' := ⟨S.zero_mem, fun _ _ => analyticAt_const⟩
    one_mem' := ⟨S.one_mem, fun _ _ => analyticAt_const⟩
    add_mem' := by
      intro f g hf hg
      exact ⟨S.add_mem hf.1 hg.1, fun x xp => (hf.2 x xp).add (hg.2 x xp)⟩
    neg_mem' := by
      intro f hf
      exact ⟨S.neg_mem hf.1, fun x xp => (hf.2 x xp).neg⟩
    mul_mem' := by
      intro f g hf hg
      exact ⟨S.mul_mem hf.1 hg.1, fun x xp => (hf.2 x xp).mul (hg.2 x xp)⟩ }
  refine ⟨R, ⟨hx, fun _ _ => analyticAt_id⟩, ?_, ?_⟩
  · intro f hf hp
    refine ⟨hΓ f hf.1 hp, ?_⟩
    intro x xp
    have pos : 0 < f x + 1 := add_pos_of_nonneg_of_pos (hp x xp) zero_lt_one
    exact AnalyticAt.comp (f := fun y => f y + 1) (x := x)
      (gamma_positive_analytic _ pos) ((hf.2 x xp).add (analyticAt_const (v := (1 : ℝ))))
  · intro f hf hn
    rcases hzero f hf.1 with hz | hz
    · obtain ⟨a, ha⟩ := eventually_atTop.1 hz
      let b := max a 0 + 1
      have hb : 0 < b := by dsimp [b]; linarith [le_max_right a (0 : ℝ)]
      have hab : a < b := by dsimp [b]; linarith [le_max_left a (0 : ℝ)]
      have he : f =ᶠ[𝓝 b] fun _ => 0 := by
        filter_upwards [lt_mem_nhds hab] with x xh using ha x xh.le
      have hh : Set.EqOn f (fun _ => 0) (Set.Ioi 0) :=
        hf.2.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
          isPreconnected_Ioi hb he
      exact fun _ xp => hh xp
    · obtain ⟨a, ha⟩ := eventually_atTop.1 hz
      obtain ⟨n, hn'⟩ := exists_nat_gt a
      exact (ha n hn'.le (hn n)).elim

/-- Coefficients of a real relation separate using the finite supports. -/
lemma separate_coefficients (s : Finset ℕ) (F : ℕ → ℝ → ℝ) (p : ℕ → ℤ[X])
    (hi : LinearIndependent ℝ (fun z : (Σ _ : ↥s, ℕ) =>
      fun x : Set.Ioi (0 : ℝ) => (x.val ^ z.2) * F z.1.val x.val))
    (h : ∀ x : ℝ, 0 < x →
      (∑ k ∈ s, (∑ j ∈ (p k).support, ((p k).coeff j : ℝ) * x ^ j) * F k x) = 0) :
    ∀ k ∈ s, p k = 0 := by
  let I : Finset (Σ _ : ↥s, ℕ) := s.attach.sigma (fun k => (p k.val).support)
  let c : (Σ _ : ↥s, ℕ) → ℝ := fun z => ((p z.1.val).coeff z.2 : ℝ)
  have hsum : (∑ z ∈ I, c z • (fun x : Set.Ioi (0 : ℝ) =>
      (x.val ^ z.2) * F z.1.val x.val)) = 0 := by
    funext x
    dsimp [I]
    rw [Finset.sum_apply, Finset.sum_sigma]
    simp only [Pi.smul_apply, smul_eq_mul, c, ← mul_assoc]
    simp_rw [← Finset.sum_mul]
    rw [Finset.sum_attach s (fun k =>
      (∑ i ∈ (p k).support, ((p k).coeff i : ℝ) * x.val ^ i) * F k x.val)]
    exact h x.val x.property
  have zc := (linearIndependent_iff'.mp hi) I c hsum
  intro k hk
  ext j
  rw [Polynomial.coeff_zero]
  by_contra hne
  have hz : (⟨⟨k, hk⟩, j⟩ : Σ _ : ↥s, ℕ) ∈ I := by
    exact Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Polynomial.mem_support_iff.mpr hne⟩
  have hz' := zc _ hz
  dsimp [c] at hz'
  exact hne (by exact_mod_cast hz')

/-- Linear independence of real analytic monomials, with powers of x.
The normal forms use the same constant-free argument encoding as the
parent. The quadratic growth separates these arguments from the slopes. -/
def H2 : Prop :=
  let L:= List ℕ
  let T:= ℕ × L
  let P:= List T
  let e: L → ℕ:= List.rec (motive:= fun _ => ℕ) 0 fun i _ n => Nat.pair i n+1
  let f: P → ℕ:= List.rec (motive:= fun _ => ℕ) 0 fun t _ n => Nat.pair (Nat.pair t.1 (e t.2)) n+1
  let i (x: ℕ): L → L:= List.rec (motive:= fun _ => L) [x] fun y l r =>
    if x ≤ y then x::y::l else y::r
  let j (x: T) (p: P):= @ite P (x.1 = 0) (Nat.decEq x.1 0) p
    (@List.rec T (fun _ => P) [x] (fun y l r =>
      @ite P (e x.2 = e y.2) (Nat.decEq _ _) ((x.1+y.1,y.2)::l)
        (@ite P (e x.2 ≤ e y.2) (Nat.decLe _ _) (x::y::l) (y::r))) p)
  let a (p q: P):= p.foldl (flip j) q
  let m (p q: P):= p.foldl (fun l x =>
    a l (q.foldl (fun r y => j (x.1*y.1,x.2.foldl (flip i) y.2) r) [])) []
  let F (p: P) :=
    let c:= (p.filter fun x => x.2.isEmpty).foldl (fun n x => n+x.1) 0
    let r:= p.filter fun x => !x.2.isEmpty
    List.casesOn (motive:= fun _ => P) r [(c.factorial,[])] fun _ _ =>
      Nat.rec [(1,[2*f r+1])] (fun k => m (j (k+1,[]) r)) c
  let N: Term → P:= Term.rec [] [(1,[])] (fun x => [(1,[2*x])])
    (fun _ _ => a) (fun _ _ => m) fun _ => F
  let V: Term → Prop:= Term.rec True True (·=0) (fun _ _ => And) (fun _ _ => And) fun _ => id
  let E: Term → ℝ → ℝ:= Term.rec (fun _ => 0) (fun _ => 1)
    (fun _ x => x) (fun _ _ f g x => f x + g x) (fun _ _ f g x => f x * g x)
    (fun _ f x => Real.Gamma (f x+1))
  ∀ (s A B: Finset ℕ) (u v: ℕ → ℕ → ℕ) (t: ℕ → Term),
    let g b n:= (t b).eval (fun _ => n)
    let F (k: ℕ) (x: ℝ) :=
      (∏ a ∈ A, (Real.Gamma ((a: ℝ) * x+1)) ^ u k a) *
      (∏ b ∈ B, (Real.Gamma (E (t b) x+1)) ^ v k b)
    (∀ a ∈ A, 0 < a) →
    (∀ b ∈ B, V (t b) ∧ (∀ c, (c,[]) ∉ N (t b)) ∧ ∀ᶠ n in atTop, n^2 ≤ g b n) →
    Set.InjOn (N ∘ t) ↑B →
    (∀ k ∈ s, ∀ l ∈ s, k ≠ l →
      (∃ a ∈ A, u k a ≠ u l a) ∨ ∃ b ∈ B, v k b ≠ v l b) →
    LinearIndependent ℝ (fun z: (Σ _: ↥s, ℕ) =>
      fun x: Set.Ioi (0: ℝ) => (x.val ^ z.2) * F z.1.val x.val)

/-- Compatibility of recursive real interpretation with integer inputs. -/
lemma term_real (R : Subring (ℝ → ℝ)) (hx : (fun x => x) ∈ R)
    (hΓ : ∀ f ∈ R, (∀ x : ℝ, 0 < x → 0 ≤ f x) →
      (fun x => Real.Gamma (f x + 1)) ∈ R) :
  let E : Term → ℝ → ℝ := Term.rec (fun _ => 0) (fun _ => 1)
    (fun _ x => x) (fun _ _ f g x => f x + g x) (fun _ _ f g x => f x * g x)
    (fun _ f x => Real.Gamma (f x + 1))
  ∀ t : Term, E t ∈ R ∧ (∀ x : ℝ, 0 < x → 0 ≤ E t x) ∧
    ∀ n : ℕ, E t n = (t.eval (fun _ => n) : ℝ) := by
  intro E t
  induction t with
  | zero => exact ⟨R.zero_mem, fun _ _ => le_rfl, fun _ => (Nat.cast_zero (R := ℝ)).symm⟩
  | one => exact ⟨R.one_mem, fun _ _ => zero_le_one, fun _ => (Nat.cast_one (R := ℝ)).symm⟩
  | var i => exact ⟨hx, fun _ h => h.le, fun _ => rfl⟩
  | add a b ha hb =>
    refine ⟨R.add_mem ha.1 hb.1, fun x xp => add_nonneg (ha.2.1 x xp) (hb.2.1 x xp), ?_⟩
    intro n
    change E a n + E b n = ((a.eval (fun _ => n) + b.eval (fun _ => n) : ℕ) : ℝ)
    rw [ha.2.2, hb.2.2, Nat.cast_add]
  | mul a b ha hb =>
    refine ⟨R.mul_mem ha.1 hb.1, fun x xp => mul_nonneg (ha.2.1 x xp) (hb.2.1 x xp), ?_⟩
    intro n
    change E a n * E b n = ((a.eval (fun _ => n) * b.eval (fun _ => n) : ℕ) : ℝ)
    rw [ha.2.2, hb.2.2, Nat.cast_mul]
  | factorial a ha =>
    refine ⟨hΓ (E a) ha.1 ha.2.1, ?_, ?_⟩
    · intro x xp
      exact (Real.Gamma_pos_of_pos (add_pos_of_nonneg_of_pos (ha.2.1 x xp) zero_lt_one)).le
    · intro n
      change Real.Gamma (E a n + 1) = ((a.eval (fun _ => n)).factorial : ℝ)
      rw [ha.2.2, Real.Gamma_nat_eq_factorial]

/-- Transport a polynomial relation to all positive real arguments. -/
lemma transport_relation (h : H1) (s A B : Finset ℕ) (u v : ℕ → ℕ → ℕ)
    (p : ℕ → ℤ[X]) (t : ℕ → Term)
    (he : ∀ n : ℕ, (∑ k ∈ s, (eval (n : ℤ) (p k) * ∏ a ∈ A, ((a*n).factorial : ℤ)^u k a) *
      ∏ b ∈ B, (((t b).eval (fun _ => n)).factorial : ℤ)^v k b) = 0) :
  let E : Term → ℝ → ℝ := Term.rec (fun _ => 0) (fun _ => 1)
    (fun _ x => x) (fun _ _ f g x => f x + g x) (fun _ _ f g x => f x * g x)
    (fun _ f x => Real.Gamma (f x + 1))
  let F (k : ℕ) (x : ℝ) :=
    (∏ a ∈ A, (Real.Gamma ((a : ℝ) * x + 1)) ^ u k a) *
    (∏ b ∈ B, (Real.Gamma (E (t b) x + 1)) ^ v k b)
  ∀ x : ℝ, 0 < x →
    (∑ k ∈ s, (∑ j ∈ (p k).support, ((p k).coeff j : ℝ) * x ^ j) * F k x) = 0 := by
  intro E F
  obtain ⟨R, hx, hΓ, hzero⟩ := analytic_subring h
  have ht : ∀ w : Term, E w ∈ R ∧ (∀ x : ℝ, 0 < x → 0 ≤ E w x) ∧
      ∀ n : ℕ, E w n = (w.eval (fun _ => n) : ℝ) := term_real R hx hΓ
  have hF (k : ℕ) : F k ∈ R := by
    have hA (a : ℕ) : (fun x : ℝ => Real.Gamma ((a : ℝ) * x + 1)) ∈ R :=
      hΓ (fun x => (a : ℝ) * x) (R.mul_mem (natCast_mem R a) hx)
        (fun x xp => mul_nonneg (Nat.cast_nonneg a) xp.le)
    have hB (b : ℕ) : (fun x : ℝ => Real.Gamma (E (t b) x + 1)) ∈ R :=
      hΓ _ (ht (t b)).1 (ht (t b)).2.1
    have hprod := R.mul_mem
      (R.prod_mem (t := A) (fun a _ => R.pow_mem (hA a) (u k a)))
      (R.prod_mem (t := B) (fun b _ => R.pow_mem (hB b) (v k b)))
    simpa only [show F k = ((∏ a ∈ A,
        (fun x : ℝ => Real.Gamma ((a : ℝ) * x + 1)) ^ u k a) *
        ∏ b ∈ B, (fun x : ℝ => Real.Gamma (E (t b) x + 1)) ^ v k b) by
      funext x
      simp only [F, Pi.mul_apply, Finset.prod_apply, Pi.pow_apply]] using hprod
  let C (k : ℕ) (x : ℝ) := ∑ j ∈ (p k).support, ((p k).coeff j : ℝ) * x ^ j
  have hC (k : ℕ) : C k ∈ R := by
    have HC : C k = ∑ j ∈ (p k).support, ((p k).coeff j : ℝ → ℝ) * (fun x => x)^j := by
      funext x
      simp only [C, Finset.sum_apply, Pi.mul_apply, Pi.intCast_apply, Pi.pow_apply]
    rw [HC]
    exact R.sum_mem (fun j _ => R.mul_mem (intCast_mem R _) (R.pow_mem hx j))
  let W (x : ℝ) := ∑ k ∈ s, C k x * F k x
  have hW : W ∈ R := by
    have HW : W = ∑ k ∈ s, C k * F k := by
      funext x
      simp only [W, Finset.sum_apply, Pi.mul_apply]
    rw [HW]
    exact R.sum_mem (fun k _ => R.mul_mem (hC k) (hF k))
  apply hzero W hW
  intro n
  have hnat (w : Term) : E w n = (w.eval (fun _ => n) : ℝ) := (ht w).2.2 n
  have hc (k : ℕ) : C k n = ((eval (n : ℤ) (p k) : ℤ) : ℝ) := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    simp only [C, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  have ha (a : ℕ) : Real.Gamma ((a : ℝ) * n + 1) = ((a*n).factorial : ℝ) := by
    rw [← Nat.cast_mul, Real.Gamma_nat_eq_factorial]
  have he' := congrArg (fun z : ℤ => (z : ℝ)) (he n)
  simpa only [W, F, hc, ha, hnat, Real.Gamma_nat_eq_factorial, Int.cast_sum, Int.cast_mul,
    Int.cast_prod, Int.cast_pow, Int.cast_natCast, Int.cast_zero, mul_assoc] using he'

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_mo_486328_R1_H1_R2.H2 := by
  intro hzero hind
  rintro ⟨s,A,B,u,v,p,t,hs,ha,hp,ht,hi,hd,_,_,he⟩
  obtain ⟨k,hk⟩ := hs
  let E : Term → ℝ → ℝ := Term.rec (fun _ => 0) (fun _ => 1)
    (fun _ x => x) (fun _ _ f g x => f x + g x) (fun _ _ f g x => f x * g x)
    (fun _ f x => Real.Gamma (f x + 1))
  let F (k : ℕ) (x : ℝ) :=
    (∏ a ∈ A, (Real.Gamma ((a : ℝ) * x + 1)) ^ u k a) *
    (∏ b ∈ B, (Real.Gamma (E (t b) x + 1)) ^ v k b)
  exact hp k hk (separate_coefficients s F p
    (hind s A B u v t ha ht hi hd)
    (transport_relation hzero s A B u v p t he) k hk)

end OMA.R_mo_486328_R1_H1_R2_H2_R1
