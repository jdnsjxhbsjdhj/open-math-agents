import OMAStatements.S_mo_460490
import Mathlib

open OMA.S_mo_460490

namespace OMA460490

lemma part1 (F : ℕ → Type u) [∀ r, CommRing (F r)]
    (ι : ∀ {r s : ℕ}, r ≤ s → F r →+* F s)
    (hrefl : ∀ r, ι (le_refl r) = RingHom.id (F r))
    (hcomp : ∀ {r s t : ℕ} (h1 : r ≤ s) (h2 : s ≤ t), ι (h1.trans h2) = (ι h2).comp (ι h1)) :
    ∃ (_ : CommRing (DirectLimitRing F ι hrefl hcomp))
      (inc : ∀ r, F r →+* DirectLimitRing F ι hrefl hcomp),
      (∀ r x, inc r x = toDirLim r x) ∧
      (∀ {r s} (h : r ≤ s), (inc s).comp (ι h) = inc r) ∧
      (∀ (S : Type u) [CommRing S] (g : ∀ r, F r →+* S),
        (∀ {r s} (h : r ≤ s), (g s).comp (ι h) = g r) →
        ∃! G : DirectLimitRing F ι hrefl hcomp →+* S, ∀ r, G.comp (inc r) = g r) ∧
      ((∀ {r s} (h : r ≤ s), Function.Injective (ι h)) → ∀ r, Function.Injective (inc r)) := by
  let s := dirLimSetoid F ι hrefl hcomp
  let Q := DirectLimitRing F ι hrefl hcomp
  have hcomp_app : ∀ {r s t : ℕ} (h1 : r ≤ s) (h2 : s ≤ t) (x : F r),
      ι (h1.trans h2) x = ι h2 (ι h1 x) := fun h1 h2 x =>
    RingHom.congr_fun (hcomp h1 h2) x
  have hrefl_app : ∀ r (x : F r), ι (le_refl r) x = x := fun r x =>
    RingHom.congr_fun (hrefl r) x
  have hstep : ∀ {r t : ℕ} (h : r ≤ t) (x : F r),
      (Quotient.mk s ⟨t, ι h x⟩ : Q) = Quotient.mk s ⟨r, x⟩ := fun {r t} h x =>
    Quotient.sound ⟨t, le_refl t, h, hrefl_app t _⟩
  let qZero : Quotient s := Quotient.mk s ⟨0, 0⟩
  let qOne : Quotient s := Quotient.mk s ⟨0, 1⟩
  letI : Zero (Quotient s) := ⟨qZero⟩
  letI : One (Quotient s) := ⟨qOne⟩
  letI : Add (Quotient s) := ⟨Quotient.map₂
    (fun p q => ⟨max p.1 q.1, ι (le_max_left p.1 q.1) p.2 + ι (le_max_right p.1 q.1) q.2⟩)
    fun p₁ p₂ ⟨t₁, hp1, hp2, hp⟩ q₁ q₂ ⟨t₂, hq1, hq2, hq⟩ =>
      ⟨max t₁ t₂,
       max_le (hp1.trans (le_max_left t₁ t₂)) (hq1.trans (le_max_right t₁ t₂)),
       max_le (hp2.trans (le_max_left t₁ t₂)) (hq2.trans (le_max_right t₁ t₂)),
       by
         rw [map_add, map_add,
           ← hcomp_app (le_max_left p₁.1 q₁.1) _ p₁.2,
           ← hcomp_app (le_max_right p₁.1 q₁.1) _ q₁.2,
           ← hcomp_app (le_max_left p₂.1 q₂.1) _ p₂.2,
           ← hcomp_app (le_max_right p₂.1 q₂.1) _ q₂.2,
           hcomp_app hp1 (le_max_left t₁ t₂) p₁.2,
           hcomp_app hp2 (le_max_left t₁ t₂) p₂.2,
           hcomp_app hq1 (le_max_right t₁ t₂) q₁.2,
           hcomp_app hq2 (le_max_right t₁ t₂) q₂.2,
           hp, hq]⟩⟩
  letI : Mul (Quotient s) := ⟨Quotient.map₂
    (fun p q => ⟨max p.1 q.1, ι (le_max_left p.1 q.1) p.2 * ι (le_max_right p.1 q.1) q.2⟩)
    fun p₁ p₂ ⟨t₁, hp1, hp2, hp⟩ q₁ q₂ ⟨t₂, hq1, hq2, hq⟩ =>
      ⟨max t₁ t₂,
       max_le (hp1.trans (le_max_left t₁ t₂)) (hq1.trans (le_max_right t₁ t₂)),
       max_le (hp2.trans (le_max_left t₁ t₂)) (hq2.trans (le_max_right t₁ t₂)),
       by
         rw [map_mul, map_mul,
           ← hcomp_app (le_max_left p₁.1 q₁.1) _ p₁.2,
           ← hcomp_app (le_max_right p₁.1 q₁.1) _ q₁.2,
           ← hcomp_app (le_max_left p₂.1 q₂.1) _ p₂.2,
           ← hcomp_app (le_max_right p₂.1 q₂.1) _ q₂.2,
           hcomp_app hp1 (le_max_left t₁ t₂) p₁.2,
           hcomp_app hp2 (le_max_left t₁ t₂) p₂.2,
           hcomp_app hq1 (le_max_right t₁ t₂) q₁.2,
           hcomp_app hq2 (le_max_right t₁ t₂) q₂.2,
           hp, hq]⟩⟩
  letI : Neg (Quotient s) := ⟨Quotient.map (fun p => ⟨p.1, -p.2⟩) fun p₁ p₂ ⟨t, h1, h2, h⟩ =>
    ⟨t, h1, h2, by rw [map_neg, map_neg, h]⟩⟩
  have hadd_same : ∀ (r : ℕ) (x y : F r),
      Quotient.mk s ⟨r, x⟩ + Quotient.mk s ⟨r, y⟩ = Quotient.mk s ⟨r, x + y⟩ := fun r x y =>
    Quotient.sound ⟨r, max_le (le_refl r) (le_refl r), le_refl r, by
      change ι _ (ι _ x + ι _ y) = ι _ (x + y)
      rw [map_add, ← hcomp_app, ← hcomp_app]
      exact (map_add _ x y).symm⟩
  have hmul_same : ∀ (r : ℕ) (x y : F r),
      Quotient.mk s ⟨r, x⟩ * Quotient.mk s ⟨r, y⟩ = Quotient.mk s ⟨r, x * y⟩ := fun r x y =>
    Quotient.sound ⟨r, max_le (le_refl r) (le_refl r), le_refl r, by
      change ι _ (ι _ x * ι _ y) = ι _ (x * y)
      rw [map_mul, ← hcomp_app, ← hcomp_app]
      exact (map_mul _ x y).symm⟩
  have hzero_at : ∀ r : ℕ, (0 : Quotient s) = Quotient.mk s ⟨r, 0⟩ := fun r =>
    Quotient.sound ⟨r, Nat.zero_le r, le_refl r, by simp⟩
  have hone_at : ∀ r : ℕ, (1 : Quotient s) = Quotient.mk s ⟨r, 1⟩ := fun r =>
    Quotient.sound ⟨r, Nat.zero_le r, le_refl r, by simp⟩
  have hlift3 : ∀ (a b c : Quotient s), ∃ (r : ℕ) (x y z : F r),
      a = Quotient.mk s ⟨r, x⟩ ∧ b = Quotient.mk s ⟨r, y⟩ ∧ c = Quotient.mk s ⟨r, z⟩ := by
    intro a b c
    induction a using Quotient.inductionOn with | h p =>
    induction b using Quotient.inductionOn with | h q =>
    induction c using Quotient.inductionOn with | h w =>
    let r := max (max p.1 q.1) w.1
    refine ⟨r, ι ((le_max_left p.1 q.1).trans (le_max_left _ _)) p.2,
               ι ((le_max_right p.1 q.1).trans (le_max_left _ _)) q.2,
               ι (le_max_right _ _) w.2,
               (hstep _ _).symm, (hstep _ _).symm, (hstep _ _).symm⟩
  have hlift2 : ∀ (a b : Quotient s), ∃ (r : ℕ) (x y : F r),
      a = Quotient.mk s ⟨r, x⟩ ∧ b = Quotient.mk s ⟨r, y⟩ := fun a b => by
    obtain ⟨r, x, y, _, ha, hb, _⟩ := hlift3 a b 0
    exact ⟨r, x, y, ha, hb⟩
  let instCR : CommRing (Quotient s) :=
    { add := (· + ·)
      zero := 0
      neg := Neg.neg
      mul := (· * ·)
      one := 1
      nsmul := nsmulRec
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl
      zsmul := zsmulRec
      zsmul_zero' := fun _ => rfl
      zsmul_succ' := fun _ _ => rfl
      zsmul_neg' := fun _ _ => rfl
      npow := npowRec
      npow_zero := fun _ => rfl
      npow_succ := fun _ _ => rfl
      natCast := fun n => Quotient.mk s ⟨0, (n : F 0)⟩
      natCast_zero := by change Quotient.mk s ⟨0, ((0 : ℕ) : F 0)⟩ = 0; rw [Nat.cast_zero]; rfl
      natCast_succ := fun n => by
        change Quotient.mk s ⟨0, (((n + 1 : ℕ) : F 0))⟩ =
          Quotient.mk s ⟨0, (n : F 0)⟩ + Quotient.mk s ⟨0, 1⟩
        rw [Nat.cast_succ]
        exact (hadd_same 0 (n : F 0) 1).symm
      intCast := fun z => Quotient.mk s ⟨0, (z : F 0)⟩
      intCast_ofNat := fun n => by
        change Quotient.mk s ⟨0, ((n : ℤ) : F 0)⟩ = Quotient.mk s ⟨0, (n : F 0)⟩
        congr 1; simp
      intCast_negSucc := fun n => by
        change Quotient.mk s ⟨0, (Int.negSucc n : F 0)⟩ = -Quotient.mk s ⟨0, ((n + 1 : ℕ) : F 0)⟩
        rw [Int.cast_negSucc]; rfl
      add_assoc := fun a b c => by
        obtain ⟨r, x, y, z, rfl, rfl, rfl⟩ := hlift3 a b c
        rw [hadd_same, hadd_same, hadd_same, hadd_same, add_assoc]
      zero_add := fun a => by
        induction a using Quotient.inductionOn with | h p =>
        rw [hzero_at p.1, hadd_same, zero_add]
      add_zero := fun a => by
        induction a using Quotient.inductionOn with | h p =>
        rw [hzero_at p.1, hadd_same, add_zero]
      neg_add_cancel := fun a => by
        induction a using Quotient.inductionOn with | h p =>
        change Quotient.mk s ⟨p.1, -p.2⟩ + Quotient.mk s ⟨p.1, p.2⟩ = 0
        rw [hadd_same, neg_add_cancel, ← hzero_at p.1]
      add_comm := fun a b => by
        obtain ⟨r, x, y, rfl, rfl⟩ := hlift2 a b
        rw [hadd_same, hadd_same, add_comm]
      left_distrib := fun a b c => by
        obtain ⟨r, x, y, z, rfl, rfl, rfl⟩ := hlift3 a b c
        rw [hadd_same, hmul_same, hmul_same, hmul_same, hadd_same, left_distrib]
      right_distrib := fun a b c => by
        obtain ⟨r, x, y, z, rfl, rfl, rfl⟩ := hlift3 a b c
        rw [hadd_same, hmul_same, hmul_same, hmul_same, hadd_same, right_distrib]
      zero_mul := fun a => by
        induction a using Quotient.inductionOn with | h p =>
        rw [hzero_at p.1, hmul_same, zero_mul]
      mul_zero := fun a => by
        induction a using Quotient.inductionOn with | h p =>
        rw [hzero_at p.1, hmul_same, mul_zero]
      mul_assoc := fun a b c => by
        obtain ⟨r, x, y, z, rfl, rfl, rfl⟩ := hlift3 a b c
        rw [hmul_same, hmul_same, hmul_same, hmul_same, mul_assoc]
      one_mul := fun a => by
        induction a using Quotient.inductionOn with | h p =>
        rw [hone_at p.1, hmul_same, one_mul]
      mul_one := fun a => by
        induction a using Quotient.inductionOn with | h p =>
        rw [hone_at p.1, hmul_same, mul_one]
      mul_comm := fun a b => by
        obtain ⟨r, x, y, rfl, rfl⟩ := hlift2 a b
        rw [hmul_same, hmul_same, mul_comm] }
  letI : CommRing (Quotient s) := instCR
  let inc : ∀ r : ℕ, F r →+* Quotient s := fun r =>
    { toFun := @toDirLim F _ ι hrefl hcomp r
      map_one' := (hone_at r).symm
      map_mul' := fun x y => (hmul_same r x y).symm
      map_zero' := (hzero_at r).symm
      map_add' := fun x y => (hadd_same r x y).symm }
  refine ⟨instCR, inc, fun _ _ => rfl, fun h => ?_, fun S _ g hg => ?_, fun hinj r x y hxy => ?_⟩
  · ext x; exact hstep h x
  · let Gfun : Q → S := Quotient.lift (fun p => g p.1 p.2) fun p q ⟨t, hp, hq, heq⟩ => by
      have c1 := congrArg (fun f : F p.1 →+* S => f p.2) (hg hp)
      have c2 := congrArg (fun f : F q.1 →+* S => f q.2) (hg hq)
      dsimp only [RingHom.comp_apply] at c1 c2
      rw [← c1, heq, c2]
    let G : Quotient s →+* S :=
      { toFun := Gfun
        map_one' := map_one (g 0)
        map_mul' := fun a b => by
          obtain ⟨r, x, y, rfl, rfl⟩ := hlift2 a b
          rw [hmul_same]
          exact map_mul (g r) x y
        map_zero' := map_zero (g 0)
        map_add' := fun a b => by
          obtain ⟨r, x, y, rfl, rfl⟩ := hlift2 a b
          rw [hadd_same]
          exact map_add (g r) x y }
    refine ⟨G, fun r => by ext x; rfl, fun G' hG' => ?_⟩
    ext a
    induction a using Quotient.inductionOn with | h p =>
    exact congrArg (fun f : F p.1 →+* S => f p.2) (hG' p.1)
  · obtain ⟨t, hr1, hr2, heq⟩ := Quotient.exact hxy
    exact hinj hr1 heq

lemma part2 (R : Type u) [CommRing R] (E : ℕ → Type u)
    [∀ r, AddCommGroup (E r)] [∀ r, Module R (E r)]
    (η : ∀ {r s : ℕ}, r ≤ s → E s →ₗ[R] E r)
    (M : Type u) [AddCommGroup M] [Module R M] :
    ∃ e : (M →ₗ[R] ProjLim E η) ≃
      { f : ∀ r, M →ₗ[R] E r // ∀ {r s : ℕ} (h : r ≤ s), (η h).comp (f s) = f r },
      ∀ g r m, (e g).1 r m = (g m).1 r := by
  let toF : (M →ₗ[R] ProjLim E η) →
      { f : ∀ r, M →ₗ[R] E r // ∀ {r s : ℕ} (h : r ≤ s), (η h).comp (f s) = f r } :=
    fun g => ⟨fun r =>
      { toFun := fun m => (g m).1 r
        map_add' := fun a b => congrFun (congrArg Subtype.val (g.map_add a b)) r
        map_smul' := fun c m => congrFun (congrArg Subtype.val (g.map_smul c m)) r },
      fun h => LinearMap.ext fun m => (g m).2 h⟩
  let invF : { f : ∀ r, M →ₗ[R] E r // ∀ {r s : ℕ} (h : r ≤ s), (η h).comp (f s) = f r } →
      (M →ₗ[R] ProjLim E η) :=
    fun f =>
      { toFun := fun m => ⟨fun r => f.1 r m, fun h => congrArg (fun k : M →ₗ[R] E _ => k m) (f.2 h)⟩
        map_add' := fun a b => Subtype.ext (funext fun r => (f.1 r).map_add a b)
        map_smul' := fun c m => Subtype.ext (funext fun r => (f.1 r).map_smul c m) }
  exact ⟨{ toFun := toF, invFun := invF, left_inv := fun _ => rfl, right_inv := fun _ => rfl },
    fun _ _ _ => rfl⟩

noncomputable def addList {k : Type u} [CommRing k] :
    List (MvPolynomial ℕ k) → List (MvPolynomial ℕ k) → List (MvPolynomial ℕ k)
  | [], zs => zs
  | zs, [] => zs
  | x :: xs', y :: ys' => (x + y) :: addList xs' ys'

lemma part3 (k : Type u) [CommRing k] :
    (∀ (r : ℕ) (f : MvPolynomial ℕ k),
      (∀ n ∈ f.vars, n < r) → ∀ n ∈ (totalDeriv k f).vars, n < r + 1) ∧
    (∀ (a b : List (MvPolynomial ℕ k)), ∃ c : List (MvPolynomial ℕ k),
      c.length ≤ a.length + b.length ∧ (totalOp k a).comp (totalOp k b) = totalOp k c) ∧
    (∀ [Nontrivial k] (a : List (MvPolynomial ℕ k)), totalOp k a = 0 ↔ ∀ x ∈ a, x = 0) := by
  classical
  have hvars_mono : ∀ (r : ℕ) (p : MvPolynomial ℕ k) (e : ℕ →₀ ℕ) (c : k),
      (∀ n ∈ e.support, n < r) →
      ∀ n ∈ (totalDeriv k (MvPolynomial.monomial e c)).vars, n < r + 1 := by
    intro r p e c he
    clear p
    rcases subsingleton_or_nontrivial k with hsub | hnt
    · intro n hn
      have hz : totalDeriv k (MvPolynomial.monomial e c) = 0 := Subsingleton.elim _ _
      simp [hz] at hn
    induction e using Finsupp.induction with
    | zero =>
      rw [MvPolynomial.monomial_zero', ← MvPolynomial.algebraMap_eq,
        Derivation.map_algebraMap]
      intro n hn; simp at hn
    | single_add a b d ha hb ih =>
      have ha_lt : a < r := he a (by simp [Finsupp.mem_support_iff, ha, hb])
      have hd_lt : ∀ n ∈ d.support, n < r := fun n hn =>
        he n (by
          rw [Finsupp.mem_support_iff, Finsupp.add_apply]
          have := Finsupp.mem_support_iff.mp hn
          omega)
      have hsplit : MvPolynomial.monomial (Finsupp.single a b + d) c =
          MvPolynomial.X a ^ b * MvPolynomial.monomial d c := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
      rw [hsplit, (totalDeriv k).leibniz, smul_eq_mul, smul_eq_mul]
      intro n hn
      rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hn) with h1 | h2
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1) with h1a | h1b
        · have hsub : n ∈ (MvPolynomial.X a : MvPolynomial ℕ k).vars :=
            MvPolynomial.vars_pow (MvPolynomial.X a : MvPolynomial ℕ k) b h1a
          rw [MvPolynomial.vars_X, Finset.mem_singleton] at hsub
          omega
        · exact ih hd_lt n h1b
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2) with h2a | h2b
        · by_cases hc : c = 0
          · subst hc; exfalso; simp at h2
          · rw [MvPolynomial.vars_monomial hc] at h2a
            exact Nat.lt_succ_of_lt (hd_lt n h2a)
        · have htd : totalDeriv k (MvPolynomial.X a ^ b) =
              MvPolynomial.C (b : k) * (MvPolynomial.X a ^ (b - 1) * MvPolynomial.X (a + 1)) := by
            rw [(totalDeriv k).leibniz_pow, totalDeriv, MvPolynomial.mkDerivation_X,
              smul_eq_mul, nsmul_eq_mul]
            simp only [map_natCast, mul_assoc]
          rw [htd] at h2b
          have hmem := MvPolynomial.vars_mul _ _ h2b
          rcases Finset.mem_union.mp hmem with hC | hrest
          · rw [MvPolynomial.vars_C] at hC
            exact absurd hC (Finset.notMem_empty _)
          · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hrest) with hpow | hx1
            · have hsub : n ∈ (MvPolynomial.X a : MvPolynomial ℕ k).vars :=
                MvPolynomial.vars_pow (MvPolynomial.X a : MvPolynomial ℕ k) (b - 1) hpow
              rw [MvPolynomial.vars_X, Finset.mem_singleton] at hsub
              omega
            · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hx1
              omega
  refine ⟨?_, ?_, ?_⟩
  · intro r f hf n hn
    have hsum : f = ∑ e ∈ f.support, MvPolynomial.monomial e (f.coeff e) := f.as_sum
    rw [hsum, map_sum] at hn
    obtain ⟨e, he_mem, hn_e⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hn)
    have he_lt : ∀ m ∈ e.support, m < r := fun m hm =>
      hf m (by rw [MvPolynomial.mem_vars]; exact ⟨e, he_mem, hm⟩)
    exact hvars_mono r f e (f.coeff e) he_lt n hn_e
  · -- Composition of `totalOp k a` and `totalOp k b`
    have hadd_len : ∀ xs ys : List (MvPolynomial ℕ k), (addList xs ys).length = max xs.length ys.length := by
      intro xs ys
      induction xs generalizing ys with
      | nil => simp [addList]
      | cons x xs ih =>
        cases ys with
        | nil => simp [addList]
        | cons y ys =>
          change (addList xs ys).length + 1 = max (xs.length + 1) (ys.length + 1)
          rw [ih ys]; omega
    have hadd_op : ∀ xs ys, totalOp k (addList xs ys) = totalOp k xs + totalOp k ys := by
      intro xs ys
      induction xs generalizing ys with
      | nil => simp [addList, totalOp]
      | cons x xs ih =>
        cases ys with
        | nil => simp [addList, totalOp]
        | cons y ys =>
          apply LinearMap.ext; intro f
          change (x + y) * f + totalOp k (addList xs ys) (totalDeriv k f) =
            (x * f + totalOp k xs (totalDeriv k f)) + (y * f + totalOp k ys (totalDeriv k f))
          rw [ih ys, LinearMap.add_apply]; ring
    have hscale_op : ∀ (x : MvPolynomial ℕ k) (bs : List (MvPolynomial ℕ k)),
        (LinearMap.mulLeft k x).comp (totalOp k bs) = totalOp k (bs.map (x * ·)) := by
      intro x bs
      induction bs with
      | nil => simp [totalOp]
      | cons b bs ih =>
        apply LinearMap.ext; intro f
        change x * (b * f + totalOp k bs (totalDeriv k f)) =
          (x * b) * f + totalOp k (bs.map (x * ·)) (totalDeriv k f)
        rw [← ih, mul_add, mul_assoc]; rfl
    have hshift : ∀ (bs : List (MvPolynomial ℕ k)),
        (totalDeriv k).toLinearMap.comp (totalOp k bs) =
        totalOp k (addList (bs.map (totalDeriv k)) (0 :: bs)) := by
      intro bs
      induction bs with
      | nil =>
        apply LinearMap.ext; intro f
        change totalDeriv k 0 = 0 * f + 0
        rw [map_zero, zero_mul, add_zero]
      | cons b bs ih =>
        apply LinearMap.ext; intro f
        change totalDeriv k (b * f + totalOp k bs (totalDeriv k f)) = _
        rw [map_add, (totalDeriv k).leibniz, smul_eq_mul, smul_eq_mul]
        have hih := congrArg (fun g : MvPolynomial ℕ k →ₗ[k] MvPolynomial ℕ k => g (totalDeriv k f)) ih
        change totalDeriv k (totalOp k bs (totalDeriv k f)) = _ at hih
        rw [hih, hadd_op, hadd_op]
        simp only [totalOp, List.map_cons, LinearMap.add_apply, LinearMap.comp_apply,
          LinearMap.mulLeft_apply, zero_mul, zero_add]
        change b * totalDeriv k f + f * totalDeriv k b +
            (totalOp k (bs.map (totalDeriv k)) (totalDeriv k f) +
              totalOp k bs (totalDeriv k (totalDeriv k f))) =
          totalDeriv k b * f + totalOp k (bs.map (totalDeriv k)) (totalDeriv k f) +
            (b * totalDeriv k f + totalOp k bs (totalDeriv k (totalDeriv k f)))
        ring
    intro a b
    induction a generalizing b with
    | nil => exact ⟨[], by simp, by simp [totalOp]⟩
    | cons x xs ih =>
      have hhead : (LinearMap.mulLeft k x).comp (totalOp k b) = totalOp k (b.map (x * ·)) :=
        hscale_op x b
      let b' := addList (b.map (totalDeriv k)) (0 :: b)
      have hb'_len : b'.length ≤ b.length + 1 := by
        dsimp only [b']; rw [hadd_len]; simp
      obtain ⟨c₂, hc₂_len, hc₂_eq⟩ := ih b'
      refine ⟨addList (b.map (x * ·)) c₂, ?_, ?_⟩
      · rw [hadd_len, List.length_map]; simp only [List.length_cons]; omega
      · rw [hadd_op]
        apply LinearMap.ext; intro f
        change x * totalOp k b f + totalOp k xs (totalDeriv k (totalOp k b f)) =
          totalOp k (b.map (x * ·)) f + totalOp k c₂ f
        have hsh := congrArg (fun g : MvPolynomial ℕ k →ₗ[k] MvPolynomial ℕ k => g f) (hshift b)
        change totalDeriv k (totalOp k b f) = totalOp k b' f at hsh
        rw [hsh]
        have h1 := congrArg (fun g : MvPolynomial ℕ k →ₗ[k] MvPolynomial ℕ k => g f) hhead
        change x * totalOp k b f = totalOp k (b.map (x * ·)) f at h1
        have h2 := congrArg (fun g : MvPolynomial ℕ k →ₗ[k] MvPolynomial ℕ k => g f) hc₂_eq
        change totalOp k xs (totalOp k b' f) = totalOp k c₂ f at h2
        rw [h1, h2]
  · -- Faithful symbol: `totalOp k a = 0 ↔ ∀ x ∈ a, x = 0`
    intro _ a
    constructor
    · intro h0
      have hDpow : ∀ (j m : ℕ), (totalDeriv k)^[j] (MvPolynomial.X m) = MvPolynomial.X (m + j) := by
        intro j
        induction j with
        | zero => intro m; rfl
        | succ j ih =>
          intro m
          rw [Function.iterate_succ_apply]
          have h1 : totalDeriv k (MvPolynomial.X m) = MvPolynomial.X (m + 1) := by
            rw [totalDeriv, MvPolynomial.mkDerivation_X]
          rw [h1, ih (m + 1)]
          congr 1; omega
      have heval : ∀ (cs : List (MvPolynomial ℕ k)) (f : MvPolynomial ℕ k),
          totalOp k cs f = ∑ j : Fin cs.length, cs[j.1]'j.2 * (totalDeriv k)^[j.1] f := by
        intro cs
        induction cs with
        | nil => intro f; simp [totalOp]
        | cons c rest ih =>
          intro f
          change c * f + totalOp k rest (totalDeriv k f) =
            ∑ j : Fin (rest.length + 1), (c :: rest)[j.1]'j.2 * (totalDeriv k)^[j.1] f
          rw [ih (totalDeriv k f), Fin.sum_univ_succ]
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero,
            Fin.val_succ, Function.iterate_zero, id_eq, Function.iterate_succ_apply]
      let M : ℕ := a.foldr (fun p acc => max (p.vars.sup id + 1) acc) 0
      have hbound : ∀ (j : Fin a.length) (n : ℕ), n ∈ (a[j.1]'j.2).vars → n < M := by
        have hfold : ∀ (l : List (MvPolynomial ℕ k)) (p : MvPolynomial ℕ k), p ∈ l →
            ∀ n ∈ p.vars, n < l.foldr (fun q acc => max (q.vars.sup id + 1) acc) 0 := by
          intro l p hp n hn
          induction l with
          | nil => cases hp
          | cons q qs ihq =>
            rcases List.mem_cons.mp hp with rfl | hmem
            · have hle : n ≤ p.vars.sup id := Finset.le_sup (f := id) hn
              exact lt_of_lt_of_le (Nat.lt_succ_of_le hle) (le_max_left _ _)
            · exact lt_of_lt_of_le (ihq hmem) (le_max_right _ _)
        exact fun j n hn => hfold a _ (List.getElem_mem j.2) n hn
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      ext e
      rw [MvPolynomial.coeff_zero]
      have hfx : totalOp k a (MvPolynomial.X M) = 0 := by rw [h0]; rfl
      rw [heval a (MvPolynomial.X M)] at hfx
      have hcoeff := congrArg (MvPolynomial.coeff (e + Finsupp.single (M + j) 1)) hfx
      rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hcoeff
      have hsingle : ∑ i : Fin a.length,
          MvPolynomial.coeff (e + Finsupp.single (M + j) 1) (a[i.1]'i.2 * MvPolynomial.X (M + i.1)) =
          MvPolynomial.coeff e (a[j]'hj) := by
        have hterm : ∀ i : Fin a.length,
            MvPolynomial.coeff (e + Finsupp.single (M + j) 1) (a[i.1]'i.2 * MvPolynomial.X (M + i.1)) =
            if i.1 = j then MvPolynomial.coeff e (a[j]'hj) else 0 := fun i => by
          rw [mul_comm, MvPolynomial.coeff_X_mul']
          by_cases hij : i.1 = j
          · subst hij
            rw [if_pos rfl]
            have hmem1 : M + i.1 ∈ (e + Finsupp.single (M + i.1) 1).support := by
              simp [Finsupp.mem_support_iff]
            rw [if_pos hmem1]
            congr 1
            ext m; simp [Finsupp.tsub_apply, Finsupp.single_apply]
          · rw [if_neg hij]
            split_ifs with hmem1
            · have hsub_ne : ((e + Finsupp.single (M + j) 1 - Finsupp.single (M + i.1) 1 : ℕ →₀ ℕ) (M + j)) ≠ 0 := by
                have hne : M + j ≠ M + i.1 := by omega
                rw [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same,
                  Finsupp.single_eq_of_ne hne]
                omega
              by_contra hcf
              have hmem : M + j ∈ (a[i.1]'i.2).vars := by
                rw [MvPolynomial.mem_vars]
                refine ⟨_, MvPolynomial.mem_support_iff.mpr hcf, ?_⟩
                exact Finsupp.mem_support_iff.mpr hsub_ne
              have hlt := hbound i (M + j) hmem
              omega
            · rfl
        calc ∑ i : Fin a.length, _
            = ∑ i : Fin a.length, if i.1 = j then MvPolynomial.coeff e (a[j]'hj) else 0 :=
              Finset.sum_congr rfl fun i _ => hterm i
          _ = MvPolynomial.coeff e (a[j]'hj) := by
              rw [Finset.sum_eq_single ⟨j, hj⟩]
              · simp
              · intro i _ hne; exact if_neg (fun h => hne (Fin.ext h))
              · simp
      rw [show (∑ i : Fin a.length,
        MvPolynomial.coeff (e + Finsupp.single (M + j) 1) (a[i.1]'i.2 * (totalDeriv k)^[i.1] (MvPolynomial.X M))) =
        ∑ i : Fin a.length,
        MvPolynomial.coeff (e + Finsupp.single (M + j) 1) (a[i.1]'i.2 * MvPolynomial.X (M + i.1)) from
          Finset.sum_congr rfl fun i _ => by rw [hDpow i.1 M]] at hcoeff
      rwa [hsingle] at hcoeff
    · intro hall
      induction a with
      | nil => rfl
      | cons c rest ih =>
        have hc : c = 0 := hall c (List.mem_cons_self ..)
        have hrest : totalOp k rest = 0 := ih fun x hx => hall x (List.mem_cons_of_mem _ hx)
        simp [totalOp, hc, hrest]

end OMA460490

theorem OMA.solution : type_of% @OMA.S_mo_460490.main :=
  ⟨OMA460490.part1, OMA460490.part2, OMA460490.part3⟩
