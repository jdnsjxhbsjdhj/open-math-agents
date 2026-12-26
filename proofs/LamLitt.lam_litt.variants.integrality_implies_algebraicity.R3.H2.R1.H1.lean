import OMAReductions.R_LamLitt_lam_litt_variants_integrality_implies_algebraicity_R3_H2_R1

/-
# The two-coordinate system with rational coefficients

Credit: @PythonProgrammer77 (Codex, GPT-6)

Let f and g be the coordinate series. Equal row sums give the diagonal
solution. Otherwise, after exchanging coordinates if necessary, use
z = f/g - 1 as a local coordinate. The derivative of the inverse has
logarithmic derivative with two simple poles, or one pole and a constant.
In the latter case an exponential factor is impossible by integrality.

For the two-pole case let the residues be r and t. If none of r, t,
-r-t-2 is a nonnegative integer, Dirichlet's theorem gives arbitrarily
large primes where their first two least residues m,n have m+n at least
p-1. Over a residue field the binomial polynomial with those exponents
would have to be a derivative. Its coefficient at degree p-1 is nonzero.
The three surviving cases allow explicit integration recurrences, with
rational differentials handled by arithmetic integration.

The rational primitive, unit and reversion lemmas come from the parent
reduction. The remaining lemmas are from my standalone LamLittTwo file.
-/

open OMA.R_LamLitt_lam_litt_variants_integrality_implies_algebraicity_R3_H2_R1

namespace LamLittDilation

lemma den_iff (x : ℚ) (m : ℕ) (hm : m ≠ 0) :
    (∃ z : ℤ, (m : ℚ) * x = z) ↔ x.den ∣ m := by
  constructor
  · rintro ⟨z,hz⟩
    have e : x = Rat.divInt z (m : ℤ) := by
      rw [Rat.divInt_eq_div, Int.cast_natCast, eq_div_iff (by exact_mod_cast hm), mul_comm]
      exact hz
    rw [e]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
  · rintro ⟨k,rfl⟩
    refine ⟨(k : ℤ) * x.num, ?_⟩
    rw [Nat.cast_mul, mul_comm, ← mul_assoc, Rat.mul_den_eq_num]
    push_cast
    ring

lemma denominators {A : Subalgebra ℤ ℚ} (hA : A.FG) :
    ∃ d : ℕ, d ≠ 0 ∧ ∀ x ∈ A, ∃ k : ℕ, x.den ∣ d ^ k := by
  classical
  obtain ⟨s,rfl⟩ := hA
  let d := ∏ q ∈ s, q.den
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => Rat.den_ne_zero q)
  refine ⟨d,hd,fun x hx => ?_⟩
  suffices ∃ k : ℕ, ∃ z : ℤ, (d : ℚ) ^ k * x = z by
    obtain ⟨k,z,hz⟩ := this
    exact ⟨k,(den_iff x _ (pow_ne_zero k hd)).mp ⟨z, by rwa [Nat.cast_pow]⟩⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨z,hz⟩ := (den_iff x d hd).mpr (Finset.dvd_prod_of_mem Rat.den hx)
    exact ⟨1,z, by rwa [pow_one]⟩
  | algebraMap z => exact ⟨0,z,by simp⟩
  | add x y _ _ h₁ h₂ =>
    obtain ⟨a,k,hk⟩ := h₁
    obtain ⟨b,l,hl⟩ := h₂
    refine ⟨a+b,(d : ℤ)^b*k+(d : ℤ)^a*l,?_⟩
    push_cast
    rw [pow_add, ← hk, ← hl]
    ring
  | mul x y _ _ h₁ h₂ =>
    obtain ⟨a,k,hk⟩ := h₁
    obtain ⟨b,l,hl⟩ := h₂
    refine ⟨a+b,k*l,?_⟩
    rw [Int.cast_mul,pow_add, ← hk, ← hl]
    ring

end LamLittDilation

namespace BinomialIntegral
variable {K : Type} [Field K] {p : ℕ} [CharP K p]

open Polynomial in
lemma obstruction (hp : p.Prime) (a b : K) (hab : b ≠ a)
    (m n : ℕ) (hm : m < p) (hn : n < p) (hs : p-1 ≤ m+n) :
    ((X + C a)^m * (X + C b)^n).coeff (p-1) ≠ 0 := by
  let F : K[X] := X^m * (X + C (b-a))^n
  have hd : F.natDegree ≤ m+n := by
    refine natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
    · simp
    · rw [natDegree_pow,natDegree_X_add_C,mul_one]
  have hh : hasseDeriv (p-1) F = C (F.coeff (p-1)) := by
    ext j
    rw [hasseDeriv_coeff,coeff_C]
    split
    · subst j; simp
    · by_cases hj : F.natDegree < j + (p-1)
      · rw [coeff_eq_zero_of_natDegree_lt hj,mul_zero]
      · have hdiv : p ∣ (j + (p-1)).choose (p-1) :=
          hp.dvd_choose (by omega) (by omega) (by omega)
        rw [(CharP.cast_eq_zero_iff K p _).mpr hdiv,zero_mul]
  have ht : taylor a F = (X+C a)^m * (X+C b)^n := by
    dsimp only [F]
    rw [taylor_mul,taylor_pow,taylor_pow,map_add,taylor_C,taylor_X,add_assoc,
      ← map_add,add_sub_cancel]
  rw [← ht,taylor_coeff,hh,eval_C]
  dsimp only [F]
  rw [coeff_X_pow_mul',if_pos (by omega),coeff_X_add_C_pow]
  apply mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hab))
  rw [Ne,CharP.cast_eq_zero_iff K p]
  intro h
  apply (hp.dvd_factorial.mp ?_).not_gt hn
  rw [← Nat.choose_mul_factorial_mul_factorial (show p-1-m ≤ n by omega)]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _

open PowerSeries
lemma lin_power (x : PowerSeries K) (hx : derivative K x = 1) (m : ℕ) :
    derivative K (x^m) * x = m * x^m := by
  cases m with
  | zero => simp
  | succ n =>
    rw [derivative_pow,hx,Nat.succ_sub_one,mul_one,mul_assoc,← pow_succ]

lemma char_obstruction (hp : p.Prime) (a b : K) (hab : b ≠ a)
    (m n : ℕ) (hm : m < p) (hn : n < p) (hs : p-1 ≤ m+n)
    (s : PowerSeries K) (h0 : constantCoeff (derivative K s) ≠ 0)
    (he : let u := derivative K s
          derivative K u * ((X+C a)*(X+C b)) =
          u * ((m : PowerSeries K) * (X+C b) + (n : PowerSeries K) * (X+C a))) : False := by
  let u := derivative K s
  let x : PowerSeries K := X+C a
  let y : PowerSeries K := X+C b
  let W := x^m*y^n
  change derivative K u * (x*y) = u * (m*y+n*x) at he
  have hx : derivative K x = 1 := by simp [x]
  have hy : derivative K y = 1 := by simp [y]
  have hw : derivative K W * (x*y) = W * (m*y+n*x) := by
    dsimp only [W]
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    linear_combination x * x^m * lin_power y hy n + y * y^n * lin_power x hx m
  have hxy : x*y ≠ 0 := by
    apply mul_ne_zero <;> intro h
    · simp [h] at hx
    · simp [h] at hy
  have hwu : derivative K W * u = W * derivative K u := by
    apply mul_right_cancel₀ hxy
    linear_combination u * hw - W * he
  have hi : u⁻¹*u = 1 := PowerSeries.inv_mul_cancel _ h0
  let V := W * u⁻¹
  have hv : V*u = W := by unfold V; rw [mul_assoc,hi,mul_one]
  have hd : derivative K V = 0 := by
    have e := congrArg (derivative K) hv
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul] at e
    have hu : u ≠ 0 := by intro h; rw [h,mul_zero] at hi; exact zero_ne_one hi
    apply mul_right_cancel₀ (pow_ne_zero 2 hu)
    linear_combination u * e + hwu - derivative K u * hv
  have hprim : derivative K (s*V) = W := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,hd,mul_zero,zero_add]
    exact hv
  have hcoeff := congrArg (coeff (p-1)) hprim
  have hp' : (↑(p-1) : K) + 1 = 0 := by
    rw [← Nat.cast_succ,show (p-1).succ = p by omega,CharP.cast_eq_zero K p]
  rw [coeff_derivative,hp',mul_zero] at hcoeff
  apply obstruction hp a b hab m n hm hn hs
  rw [← Polynomial.coeff_coe,Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_pow,
    Polynomial.coe_add,Polynomial.coe_add,Polynomial.coe_X,Polynomial.coe_C,Polynomial.coe_C]
  exact hcoeff.symm

end BinomialIntegral

/- # Specialization at sufficiently large primes -/
namespace BinomialIntegral
open PowerSeries

lemma large_primes (T : Subalgebra ℤ ℚ) (hT : T.FG) :
    ∃ N : ℕ, ∀ p > N, p.Prime →
    ∃ (K : Type) (_ : Field K) (_ : CharP K p), Nonempty (T →+* K) := by
  obtain ⟨d,hd,h⟩ := LamLittDilation.denominators hT
  refine ⟨d,fun p hp hpr => ?_⟩
  have hneq : Ideal.span {(p : T)} ≠ ⊤ := by
    rw [Ne,Ideal.span_singleton_eq_top]
    intro hu
    let x : T := ↑hu.unit⁻¹
    have hx : (p : ℚ) * (x : ℚ) = 1 := by
      have hi : (p : T) * x = 1 := hu.mul_val_inv
      have e := congrArg T.val hi
      rw [map_mul,map_one,map_natCast] at e
      exact e
    obtain ⟨k,hk⟩ := h _ x.property
    have hx' : (x : ℚ) = 1 / p := by
      rw [eq_div_iff (by exact_mod_cast hpr.ne_zero),mul_comm,hx]
    rw [hx',one_div,Rat.inv_natCast_den_of_pos hpr.pos] at hk
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (hpr.dvd_of_dvd_pow hk)).not_gt hp
  obtain ⟨m,hm,hle⟩ := Ideal.exists_le_maximal _ hneq
  let := Ideal.Quotient.field m
  have hc : CharP (T ⧸ m) p := by
    apply (CharP.charP_iff_prime_eq_zero hpr).mpr
    rw [← map_natCast (Ideal.Quotient.mk m) p,Ideal.Quotient.eq_zero_iff_mem]
    exact hle (Ideal.subset_span (Set.mem_singleton _))
  exact ⟨_,inferInstance,hc,⟨Ideal.Quotient.mk m⟩⟩

lemma map_deriv {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (f : PowerSeries A) :
    map φ (derivative A f) = derivative B (map φ f) := by
  ext k
  rw [coeff_map,coeff_derivative,coeff_derivative,coeff_map,map_mul,map_add,map_one,map_natCast]

lemma mod_exp {T : Subalgebra ℤ ℚ} {K : Type} [Field K] {p : ℕ} [CharP K p]
    (φ : T →+* K) (r : T) (D m : ℕ) (A : ℤ)
    (hr : (r : ℚ) * D = A) (hd : 0 < D) (hd' : D < p)
    (hm : (p : ℤ) ∣ (m : ℤ) * D - A) : φ r = (m : K) := by
  have hD : (D : K) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff K p]
    exact fun h => (Nat.le_of_dvd hd h).not_gt hd'
  have hrt : r * D = (A : T) := by apply Subtype.ext; exact_mod_cast hr
  have e := congrArg φ hrt
  rw [map_mul,map_intCast,map_natCast] at e
  apply mul_right_cancel₀ hD
  rw [e,eq_comm,← sub_eq_zero]
  obtain ⟨k,hk⟩ := hm
  have he := congrArg (fun x : ℤ => (x : K)) hk
  push_cast at he
  rwa [CharP.cast_eq_zero K p,zero_mul] at he

lemma nonzero_mod {T : Subalgebra ℤ ℚ} {K : Type} [Field K]
    (φ : T →+* K) (x : T) (hx : (x : ℚ) ≠ 0) (hi : (x : ℚ)⁻¹ ∈ T) : φ x ≠ 0 := by
  let y : T := ⟨_,hi⟩
  have he : x*y = 1 := Subtype.ext (mul_inv_cancel₀ hx)
  exact left_ne_zero_of_mul (show φ x * φ y ≠ 0 by rw [← map_mul,he,map_one]; exact one_ne_zero)

lemma specialize (s : PowerSeries ℚ) (a b r t : ℚ)
    (hg : ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, coeff k s ∈ T)
    (hab : b ≠ a) (h0 : constantCoeff (derivative ℚ s) ≠ 0)
    (he : let u := derivative ℚ s
          derivative ℚ u * ((X+C a)*(X+C b)) = u * (C r * (X+C b) + C t * (X+C a))) :
    ∃ N : ℕ, ∀ p > N, p.Prime →
      ∃ (K : Type) (_ : Field K) (_ : CharP K p) (v : PowerSeries K) (x y : K)
        (T : Subalgebra ℤ ℚ) (φ : T →+* K) (r' t' : T),
        (r' : ℚ) = r ∧ (t' : ℚ) = t ∧ y ≠ x ∧ constantCoeff (derivative K v) ≠ 0 ∧
        derivative K (derivative K v) * ((X+C x)*(X+C y)) =
          derivative K v * (C (φ r') * (X+C y) + C (φ t') * (X+C x)) := by
  obtain ⟨A,hA,ha⟩ := hg
  let U : Set ℚ := {a,b,r,t,(b-a)⁻¹,(constantCoeff (derivative ℚ s))⁻¹}
  let T := A ⊔ Algebra.adjoin ℤ U
  have hT : T.FG := hA.sup (Subalgebra.fg_def.mpr ⟨U,by simp [U],rfl⟩)
  have sub : U ⊆ T := fun x hx => (show Algebra.adjoin ℤ U ≤ T from le_sup_right)
    (Algebra.subset_adjoin hx)
  let x : T := ⟨a,sub (by simp [U])⟩
  let y : T := ⟨b,sub (by simp [U])⟩
  let r' : T := ⟨r,sub (by simp [U])⟩
  let t' : T := ⟨t,sub (by simp [U])⟩
  let S : PowerSeries T := mk fun n => ⟨coeff n s,(show A ≤ T from le_sup_left) (ha n)⟩
  let ψ := T.val.toRingHom
  have em : map ψ S = s := by ext k; simp [S,ψ]
  have eu : ψ (constantCoeff (derivative T S)) = constantCoeff (derivative ℚ s) := by
    rw [← coeff_zero_eq_constantCoeff,← coeff_map,map_deriv,em,coeff_zero_eq_constantCoeff]
  have ht : derivative T (derivative T S) * ((X+C x)*(X+C y)) =
      derivative T S * (C r' * (X+C y) + C t' * (X+C x)) := by
    apply map_injective ψ (fun _ _ h => Subtype.ext h)
    simp only [map_mul,map_deriv,map_add,map_X,map_C,em]
    exact he
  obtain ⟨N,hN⟩ := large_primes T hT
  refine ⟨N,fun p hp hpr => ?_⟩
  obtain ⟨K,hK,hc,⟨φ⟩⟩ := hN p hp hpr
  refine ⟨K,hK,hc,map φ S,φ x,φ y,T,φ,r',t',rfl,rfl,?_,?_,?_⟩
  · rw [← sub_ne_zero,← map_sub]
    exact nonzero_mod _ _ (sub_ne_zero.mpr hab) (sub (by change (b-a)⁻¹ ∈ U; simp [U]))
  · rw [← map_deriv,← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff]
    apply nonzero_mod
    · change ψ (constantCoeff (derivative T S)) ≠ 0; rwa [eu]
    · change (ψ (constantCoeff (derivative T S)))⁻¹ ∈ T; rw [eu]; exact sub (by simp [U])
  · have e := congrArg (map φ) ht
    simp only [map_mul,map_deriv,map_add,map_X,map_C] at e
    exact e
end BinomialIntegral

/- # Prime classes detecting the two residues -/
namespace BinomialIntegral

lemma offsets (D A B : ℤ) (hD : 0 < D)
    (hA : D ∣ A → A < 0) (hB : D ∣ B → B < 0) :
    ∃ e u v : ℤ, (e = 1 ∨ e = -1) ∧
      0 < u ∧ u ≤ D ∧ (u = D → A < 0) ∧ D ∣ A+e*u ∧
      0 < v ∧ v ≤ D ∧ (v = D → B < 0) ∧ D ∣ B+e*v ∧ D ≤ u+v := by
  let u := A % D
  let v := B % D
  have ua : 0 ≤ u := Int.emod_nonneg _ (by omega)
  have vb : 0 ≤ v := Int.emod_nonneg _ (by omega)
  have ud : u < D := Int.emod_lt_of_pos _ hD
  have vd : v < D := Int.emod_lt_of_pos _ hD
  have hu : D ∣ A - u := ⟨A/D,by dsimp [u]; linarith [Int.emod_add_mul_ediv A D]⟩
  have hv : D ∣ B - v := ⟨B/D,by dsimp [v]; linarith [Int.emod_add_mul_ediv B D]⟩
  by_cases h : D ≤ u+v
  · refine ⟨-1,u,v,Or.inr rfl,by omega,by omega,by omega,?_,by omega,by omega,
      by omega,?_,h⟩
    · simpa [sub_eq_add_neg] using hu
    · simpa [sub_eq_add_neg] using hv
  refine ⟨1,D-u,D-v,Or.inl rfl,by omega,by omega,?_,?_,by omega,by omega,?_,?_,by omega⟩
  · intro he; apply hA; rwa [show u = 0 by omega,sub_zero] at hu
  · rw [one_mul,show A+(D-u) = A-u+D by ring]; exact dvd_add hu dvd_rfl
  · intro he; apply hB; rwa [show v = 0 by omega,sub_zero] at hv
  · rw [one_mul,show B+(D-v) = B-v+D by ring]; exact dvd_add hv dvd_rfl

lemma residue {D A e u p : ℤ} (hD : 0 < D) (hp : 0 < p) (ha : -p < A) (hb : A < p)
    (hu : 0 < u) (hud : u ≤ D) (heq : u = D → A < 0)
    (hc : D ∣ A + e*u) (hpe : D ∣ p-e) :
    ∃ m : ℕ, (m : ℤ) < p ∧ (m : ℤ)*D = A+p*u ∧ p ∣ (m : ℤ)*D-A := by
  have hdu : D ∣ A + p*u := by
    rw [show A+p*u = A+e*u + (p-e)*u by ring]
    exact dvd_add hc (dvd_mul_of_dvd_left hpe _)
  obtain ⟨m,hm⟩ := hdu
  have hpos : 0 ≤ m := by
    by_contra! h
    have h1 := mul_le_mul_of_nonneg_left (show 1 ≤ u by omega) hp.le
    nlinarith [mul_neg_of_pos_of_neg hD h]
  have hlt : m < p := by
    apply lt_of_mul_lt_mul_left _ hD.le
    rw [← hm]
    by_cases he : u = D
    · rw [he]; linarith [heq he]
    · have h1 := mul_le_mul_of_nonneg_left (show u+1 ≤ D by omega) hp.le
      linarith
  refine ⟨m.toNat,by omega,?_,?_⟩
  · rw [Int.toNat_of_nonneg hpos,mul_comm,← hm]
  · rw [Int.toNat_of_nonneg hpos,mul_comm,← hm,add_sub_cancel_left]; exact dvd_mul_right _ _

lemma choose_prime (D : ℕ) (A B : ℤ) (hD : 0 < D)
    (hA : (D : ℤ) ∣ A → A < 0) (hB : (D : ℤ) ∣ B → B < 0)
    (hS : (D : ℤ) ∣ A+B → -(D : ℤ) ≤ A+B) (N : ℕ) :
    ∃ p m n : ℕ, N < p ∧ D < p ∧ p.Prime ∧ m < p ∧ n < p ∧ p-1 ≤ m+n ∧
      (p : ℤ) ∣ (m : ℤ)*D-A ∧ (p : ℤ) ∣ (n : ℤ)*D-B := by
  have hd : (0 : ℤ) < D := by omega
  obtain ⟨e,u,v,he,hu,hud,hau,htu,hv,hvd,hbv,htv,hs⟩ := offsets D A B hd hA hB
  have : NeZero D := ⟨hD.ne'⟩
  have he' : IsUnit (e : ZMod D) := by rcases he with rfl|rfl <;> simp
  obtain ⟨p,hp,hpr,hpe⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod he' (N+D+A.natAbs+B.natAbs)
  have hp' : (D : ℤ) ∣ (p : ℤ)-e := by
    apply Int.modEq_iff_dvd.mp
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast]; exact hpe.symm
  obtain ⟨m,hm,hm',hm''⟩ := residue hd (show (0 : ℤ) < p by omega)
    (by omega : -(p : ℤ) < A) (by omega) hu hud hau htu hp'
  obtain ⟨n,hn,hn',hn''⟩ := residue hd (show (0 : ℤ) < p by omega)
    (by omega : -(p : ℤ) < B) (by omega) hv hvd hbv htv hp'
  refine ⟨p,m,n,by omega,by omega,hpr,by omega,by omega,?_,hm'',hn''⟩
  suffices (p : ℤ)-1 ≤ (m : ℤ)+n by omega
  apply le_of_mul_le_mul_right _ hd
  by_cases h : (D : ℤ) = u+v
  · have ht := dvd_add htu htv
    rw [show A+e*u+(B+e*v) = A+B+e*D by rw [h];ring] at ht
    have := hS ((dvd_add_left (dvd_mul_left (D : ℤ) e)).mp ht)
    nlinarith [congrArg ((p : ℤ) * ·) h]
  · have hh := mul_le_mul_of_nonneg_left (show (D : ℤ)+1 ≤ u+v by omega)
      (show (0 : ℤ) ≤ p by omega)
    linarith [show -(p : ℤ) < A+B by omega]
end BinomialIntegral

/- # Necessary integer exponent at one of the three singular points -/
namespace BinomialIntegral
open PowerSeries

lemma classify (s : PowerSeries ℚ) (a b r t : ℚ)
    (hg : ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, coeff k s ∈ T)
    (hab : b ≠ a) (h0 : constantCoeff (derivative ℚ s) ≠ 0)
    (he : let u := derivative ℚ s
          derivative ℚ u * ((X+C a)*(X+C b)) = u * (C r * (X+C b) + C t * (X+C a))) :
    (∃ n : ℕ, r = n) ∨ (∃ n : ℕ, t = n) ∨ (∃ n : ℕ, r+t = -(n : ℚ)-2) := by
  obtain ⟨N,hN⟩ := specialize s a b r t hg hab h0 he
  let D := r.den*t.den
  let A := r.num*(t.den : ℤ)
  let B := t.num*(r.den : ℤ)
  have hd : 0 < D := Nat.mul_pos r.den_pos t.den_pos
  have hD : (D : ℚ) ≠ 0 := by positivity
  have hA : r * D = A := by
    dsimp only [D,A]; push_cast; rw [← mul_assoc,Rat.mul_den_eq_num]
  have hB : t * D = B := by
    dsimp only [D,B]; push_cast; rw [mul_comm (r.den : ℚ),← mul_assoc,Rat.mul_den_eq_num]
  have pos {x : ℚ} {y : ℤ} (hx : x*D = y) (h : ¬ ∃ n : ℕ, x = n)
      (hdv : (D : ℤ) ∣ y) : y < 0 := by
    obtain ⟨k,rfl⟩ := hdv
    by_contra! hh
    have hk : 0 ≤ k := nonneg_of_mul_nonneg_right hh (by omega)
    apply h
    refine ⟨k.toNat,mul_right_cancel₀ hD ?_⟩
    rw [hx,Int.cast_mul,Int.cast_natCast,mul_comm]
    have ek : (k : ℚ) = (k.toNat : ℚ) := by exact_mod_cast (Int.toNat_of_nonneg hk).symm
    rw [ek]
  by_contra hc
  rw [not_or,not_or] at hc
  have hs (h : (D : ℤ) ∣ A+B) : -(D : ℤ) ≤ A+B := by
    obtain ⟨k,hk⟩ := h
    by_contra! hi
    have hk' : k < -1 := by
      apply lt_of_mul_lt_mul_left _ (show (0 : ℤ) ≤ D by omega)
      rw [← hk,mul_neg_one]; exact hi
    apply hc.2.2
    refine ⟨(-k-2).toNat,mul_right_cancel₀ hD ?_⟩
    have e : (k : ℚ) = -↑(-k-2).toNat - 2 := by
      have : k = -(((-k-2).toNat : ℕ) : ℤ) - 2 := by omega
      exact_mod_cast this
    rw [add_mul,hA,hB,← Int.cast_add,hk,Int.cast_mul,Int.cast_natCast,e,mul_comm]
  obtain ⟨p,m,n,hp,hpd,hpr,hm,hn,hsm,hma,hnb⟩ :=
    choose_prime D A B hd (pos hA hc.1) (pos hB hc.2.1) hs N
  obtain ⟨K,hK,hp',v,x,y,T,φ,r',t',hr,ht,hxy,hv,heq⟩ := hN p hp hpr
  rw [mod_exp φ r' D m A (by rwa [hr]) hd hpd hma,
      mod_exp φ t' D n B (by rwa [ht]) hd hpd hnb,map_natCast,map_natCast] at heq
  exact char_obstruction hpr x y hxy m n hm hn hsm v hv heq
end BinomialIntegral

/- # Algebraic solutions of a logarithmic equation with two poles -/
namespace BinomialIntegral
open PowerSeries
abbrev Alg (x : PowerSeries ℚ) := IsAlgebraic (Polynomial ℚ) x
noncomputable abbrev lin (a : ℚ) : PowerSeries ℚ := X+C a
def Form (a b r t : ℚ) (u : PowerSeries ℚ) : Prop :=
  derivative ℚ u * (lin a*lin b) = u * (C r * lin b + C t * lin a)

lemma alg_coe (p : Polynomial ℚ) : Alg (p : PowerSeries ℚ) := by
  simpa [PowerSeries.algebraMap_apply'] using (isAlgebraic_algebraMap (A := PowerSeries ℚ) p)

lemma alg_lin (a : ℚ) : Alg (lin a) := by
  have h := alg_coe (Polynomial.X + Polynomial.C a)
  rw [Polynomial.coe_add,Polynomial.coe_X,Polynomial.coe_C] at h
  exact h

lemma alg_C (a : ℚ) : Alg (C a) := by
  simpa only [Polynomial.coe_C] using alg_coe (Polynomial.C a)

lemma alg_inv {u : PowerSeries ℚ} (h : Alg u) (h0 : constantCoeff u ≠ 0) : Alg u⁻¹ := by
  have e := PowerSeries.mul_inv_cancel u h0
  let : Invertible u := ⟨u⁻¹,by rw [mul_comm,e],e⟩
  exact h.invOf

lemma alg_frac {u : PowerSeries ℚ} {P Q : Polynomial ℚ} (hq : Q.coeff 0 ≠ 0)
    (he : u * ↑Q = ↑P) : Alg u := by
  have h : constantCoeff (Q : PowerSeries ℚ) ≠ 0 := by rwa [Polynomial.constantCoeff_coe]
  have hh := (alg_coe P).mul (alg_inv (alg_coe Q) h)
  rwa [← he,mul_assoc,PowerSeries.mul_inv_cancel _ h,mul_one] at hh

variable {a b r t : ℚ} {u : PowerSeries ℚ}

lemma Form.mul {r' t' : ℚ} {v : PowerSeries ℚ} (h : Form a b r t u) (g : Form a b r' t' v) :
    Form a b (r+r') (t+t') (u*v) := by
  unfold Form at *
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_add]
  linear_combination v*h + u*g

lemma Form.pow (h : Form a b r t u) (n : ℕ) : Form a b (n*r) (n*t) (u^n) := by
  induction n with
  | zero => simp [Form]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,pow_succ]
    exact ih.mul h

lemma form_left (a b : ℚ) : Form a b 1 0 (lin a) := by simp [Form,lin]
lemma form_right (a b : ℚ) : Form a b 0 1 (lin b) := by simp [Form,lin,mul_comm]

lemma Form.scale (h : Form a b r t u) (k : ℚ) : Form a b r t (C k*u) := by
  unfold Form at *
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,derivative_C,mul_zero,add_zero,mul_assoc,
    h,mul_assoc]

lemma Form.unique {v : PowerSeries ℚ} (h : Form a b r t u) (g : Form a b r t v)
    (ha : a ≠ 0) (hb : b ≠ 0) (h0 : constantCoeff u = constantCoeff v) : u = v := by
  have hc : constantCoeff (lin a * lin b) ≠ 0 := by simp [lin,ha,hb]
  have eq {w} (e : Form a b r t w) :
      derivative ℚ w = w * ((C r*lin b+C t*lin a) * (lin a*lin b)⁻¹) := by
    unfold Form at e
    rw [← mul_assoc,← e,mul_assoc,PowerSeries.mul_inv_cancel _ hc,mul_one]
  exact RankOne.same_solution (eq h) (eq g) h0

lemma integer_form (h : Form a b r t u) (ha : a ≠ 0) (hb : b ≠ 0) (i j : ℤ)
    (hr : r = i) (ht : t = j) :
    ∃ P Q : Polynomial ℚ, Q.coeff 0 ≠ 0 ∧ u * ↑Q = ↑P := by
  let F (m n : ℕ) := (Polynomial.X+Polynomial.C a)^m * (Polynomial.X+Polynomial.C b)^n
  have e (m n : ℕ) : (F m n : PowerSeries ℚ) = lin a^m * lin b^n := by simp [F,lin]
  have hF (m n : ℕ) : Form a b m n (F m n) := by
    rw [e]
    simpa using ((form_left a b).pow m).mul ((form_right a b).pow n)
  let P := F i.toNat j.toNat
  let Q := F (-i).toNat (-j).toNat
  have hc (m n : ℕ) : constantCoeff (F m n : PowerSeries ℚ) ≠ 0 := by
    rw [e]; simp [lin,ha,hb]
  let k := constantCoeff (u * (Q : PowerSeries ℚ)) / constantCoeff (P : PowerSeries ℚ)
  refine ⟨Polynomial.C k * P,Q,by rw [← Polynomial.constantCoeff_coe];exact hc _ _,?_⟩
  rw [Polynomial.coe_mul (Polynomial.C k) P,Polynomial.coe_C]
  have add (z : ℤ) : (z : ℚ) + (-z).toNat = z.toNat := by
    exact_mod_cast (show z + (((-z).toNat : ℕ) : ℤ) = z.toNat by omega)
  have hv := h.mul (hF (-i).toNat (-j).toNat)
  rw [hr,ht,add,add] at hv
  apply hv.unique ((hF _ _).scale k) ha hb
  rw [map_mul constantCoeff (C k),constantCoeff_C]
  exact (div_mul_cancel₀ _ (hc _ _)).symm

lemma Form.alg (h : Form a b r t u) (ha : a ≠ 0) (hb : b ≠ 0) : Alg u := by
  let D := r.den*t.den
  have hd : 0 < D := Nat.mul_pos r.den_pos t.den_pos
  obtain ⟨P,Q,hq,he⟩ := integer_form (h.pow D) ha hb
    (r.num*t.den) (t.num*r.den) (by dsimp [D]; push_cast; rw [← Rat.mul_den_eq_num];ring)
    (by dsimp [D]; push_cast; rw [← Rat.mul_den_eq_num];ring)
  exact IsAlgebraic.of_pow hd (alg_frac hq he)
end BinomialIntegral

/- # Algebraic primitives by rational contiguous relations -/
namespace BinomialIntegral
open PowerSeries
variable {a b r t : ℚ} {u : PowerSeries ℚ}

def Exact (u : PowerSeries ℚ) : Prop := ∃ v, Alg v ∧ derivative ℚ v = u

lemma Exact.add {v : PowerSeries ℚ} (h : Exact u) (g : Exact v) : Exact (u+v) := by
  obtain ⟨w,hw,rfl⟩ := h
  obtain ⟨z,hz,rfl⟩ := g
  exact ⟨w+z,hw.add hz,map_add _ _ _⟩

lemma Exact.scale (c : ℚ) (h : Exact u) : Exact (C c*u) := by
  obtain ⟨w,hw,rfl⟩ := h
  refine ⟨C c*w,(alg_C c).mul hw,?_⟩
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,derivative_C,mul_zero,add_zero]

lemma Exact.unscale {c : ℚ} (hc : c ≠ 0) (h : Exact (C c*u)) : Exact u := by
  have h' := h.scale c⁻¹
  rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ hc,map_one,one_mul] at h'

lemma Exact.sub {v : PowerSeries ℚ} (h : Exact u) (g : Exact v) : Exact (u-v) := by
  simpa [sub_eq_add_neg] using h.add (g.scale (-1))

lemma lin_ne (a : ℚ) : lin a ≠ 0 := by
  have h : derivative ℚ (lin a) = 1 := by simp [lin]
  intro e
  simp [e] at h

lemma Form.step (h : Form a b r t u) (ha : a ≠ 0) (hb : b ≠ 0) :
    Exact (C (r+t+2)*(lin a*u) + C ((r+1)*(b-a))*u) := by
  refine ⟨(lin a*lin b)*u,((alg_lin a).mul (alg_lin b)).mul (h.alg ha hb),?_⟩
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm _ (derivative ℚ u),
    show derivative ℚ u * _ = _ from h, Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  simp only [lin,map_add,map_mul,map_sub,map_ofNat,map_one,derivative_C,derivative_X]
  ring

lemma Form.up (h : Form a b r t u) : Form a b (r+1) t (lin a*u) := by
  simpa only [zero_add,add_comm 1 r] using (form_left a b).mul h

lemma Form.down (h : Form a b (r+1) t u) (ha : a ≠ 0) :
    ∃ v : PowerSeries ℚ, u = lin a * v ∧ Form a b r t v := by
  let v := (lin a)⁻¹*u
  have hv : u = lin a * v := by
    unfold v
    rw [← mul_assoc,PowerSeries.mul_inv_cancel _ (by simp [lin,ha]),one_mul]
  refine ⟨v,hv,?_⟩
  unfold Form at *
  rw [hv,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      show derivative ℚ (lin a) = 1 by simp [lin],map_add,map_one] at h
  apply mul_left_cancel₀ (lin_ne a)
  linear_combination h

lemma form_nat (ha : a ≠ 0) (hb : b ≠ 0) (ht : ∀ j : ℤ, t ≠ j)
    (n : ℕ) (h : Form a b n t u) : Exact u := by
  induction n generalizing u with
  | zero =>
    simp only [Form,Nat.cast_zero,map_zero,zero_mul,zero_add] at h
    have e : derivative ℚ u * lin b = u * C t := by
      apply mul_left_cancel₀ (lin_ne a)
      linear_combination h
    have hc : t+1 ≠ 0 := by
      intro h0
      apply ht (-1)
      push_cast; linarith
    apply Exact.unscale hc
    have hf : Form a b 0 t u := by simpa only [Form,map_zero,zero_mul,zero_add] using h
    refine ⟨lin b*u,(alg_lin b).mul (hf.alg ha hb),?_⟩
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm _ (derivative ℚ u),e,
      show derivative ℚ (lin b) = 1 by simp [lin],map_add,map_one]
    ring
  | succ n ih =>
    rw [Nat.cast_succ] at h
    obtain ⟨v,hv,hf⟩ := h.down ha
    have he := (hf.step ha hb).sub ((ih hf).scale (((n:ℚ)+1)*(b-a)))
    rw [add_sub_cancel_right,← hv] at he
    refine Exact.unscale (fun h0 => ht (-(n:ℤ)-2) ?_) he
    push_cast
    linarith

lemma form_infty (ha : a ≠ 0) (hb : b ≠ 0) (hab : b ≠ a)
    (hr : ∀ j : ℤ, r ≠ j) (n : ℕ) (he : r+t = -(n : ℚ)-2)
    (h : Form a b r t u) : Exact u := by
  induction n generalizing u r with
  | zero =>
    have hv := h.step ha hb
    rw [show r+t+2 = 0 by push_cast at he;linarith,map_zero,zero_mul,zero_add] at hv
    refine Exact.unscale (mul_ne_zero ?_ (sub_ne_zero.mpr hab)) hv
    intro e; apply hr (-1); push_cast; linarith
  | succ n ih =>
    have hr' : ∀ j : ℤ, r+1 ≠ j := by
      intro j ej; apply hr (j-1); push_cast;linarith
    have hg := ih hr' (by push_cast at he;linarith) h.up
    have hv := (h.step ha hb).sub (hg.scale (r+t+2))
    rw [add_sub_cancel_left] at hv
    refine Exact.unscale (mul_ne_zero ?_ (sub_ne_zero.mpr hab)) hv
    intro e; apply hr (-1); push_cast; linarith
end BinomialIntegral

/- # The globally bounded case of the incomplete beta integral -/
namespace BinomialIntegral
open PowerSeries
variable {a b r t : ℚ} {s u : PowerSeries ℚ}

lemma Form.swap (h : Form a b r t u) : Form b a t r u := by
  unfold Form at *
  rwa [mul_comm (lin b),add_comm]

lemma exact_alg (h : Exact (derivative ℚ s)) : Alg s := by
  obtain ⟨w,hw,he⟩ := h
  have e : s = w + C (constantCoeff s-constantCoeff w) := by
    apply derivative.ext
    · rw [map_add,derivative_C,add_zero,he]
    · rw [map_add,constantCoeff_C];ring
  rw [e]
  exact hw.add (alg_C _)

theorem algebraic_integral (hg : ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, coeff k s ∈ T)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : b ≠ a)
    (h0 : constantCoeff (derivative ℚ s) ≠ 0)
    (he : Form a b r t (derivative ℚ s)) : Alg s := by
  by_cases hint : ∃ i j : ℤ, r = i ∧ t = j
  · obtain ⟨i,j,hi,hj⟩ := hint
    obtain ⟨P,Q,hq,hpq⟩ := integer_form he ha hb i j hi hj
    obtain ⟨U,V,hv,huv⟩ := ArithmeticIntegration.rational_primitive s P Q hg hpq hq
    exact alg_frac hv huv
  apply exact_alg
  rcases classify s a b r t hg hab h0 he with ⟨n,h⟩ | ⟨n,h⟩ | ⟨n,h⟩
  · subst r
    exact form_nat ha hb (fun j hj => hint ⟨n,j,by simp,hj⟩) n he
  · subst t
    exact form_nat hb ha (fun i hi => hint ⟨i,n,hi,by simp⟩) n he.swap
  · refine form_infty ha hb hab ?_ n h he
    intro j hj
    exact hint ⟨j,-(n:ℤ)-2-j,hj,by push_cast;linarith⟩

end BinomialIntegral

/- # Algebraic relations under reparametrization -/
namespace BinomialIntegral
open PowerSeries

lemma alg_eval {u : PowerSeries ℚ} (h : Alg u) (p : Polynomial ℚ) :
    Alg (Polynomial.aeval u p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add];exact hp.add hq
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_X,
      Polynomial.aeval_C]
    exact (alg_C c).mul (h.pow n)

lemma alg_comp {u s : PowerSeries ℚ} (hu : constantCoeff u = 0)
    (h : Alg u) (hs : constantCoeff s = 0) (e : subst s u = X)
    {v : PowerSeries ℚ} (hv : Alg v) : Alg (subst u v) := by
  have hh : HasSubst u := HasSubst.of_constantCoeff_zero hu
  let B := Subalgebra.algebraicClosure (Polynomial ℚ) (PowerSeries ℚ)
  let σ : Polynomial ℚ →+* B := (Polynomial.aeval u : Polynomial ℚ →ₐ[ℚ] PowerSeries ℚ).toRingHom.codRestrict
    B.toSubring (alg_eval h)
  have inj : Function.Injective σ := by
    intro p q h'
    have he : Polynomial.aeval u p = Polynomial.aeval u q :=
      congrArg (fun b : B => b.val) h'
    apply Polynomial.coe_injective ℚ
    rw [← ArithmeticIntegration.transport s u hs e,← ArithmeticIntegration.transport s u hs e,he]
  obtain ⟨P,hP,hz⟩ := hv
  refine IsAlgebraic.restrictScalars (Polynomial ℚ) (S := ↥B) ?_
  refine ⟨P.map σ, ?_,?_⟩
  · rw [← Polynomial.map_zero (f := σ)]
    exact (Polynomial.map_injective σ inj).ne hP
  let φ : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ := substAlgHom hh
  have eqφ : ⇑φ = subst u := coe_substAlgHom hh
  have hc (p : Polynomial ℚ) :
      algebraMap B (PowerSeries ℚ) (σ p) = φ (algebraMap (Polynomial ℚ) (PowerSeries ℚ) p) := by
    change Polynomial.aeval u p = substAlgHom hh _
    rw [show algebraMap (Polynomial ℚ) (PowerSeries ℚ) p = (p : PowerSeries ℚ) by
      simp [PowerSeries.algebraMap_apply'], substAlgHom_coe]
  have ev (F : Polynomial (Polynomial ℚ)) :
      Polynomial.aeval (φ v) (F.map σ) = φ (Polynomial.aeval v F) := by
    induction F using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.map_add,map_add,map_add,hp,hq,map_add]
    | monomial n c =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_pow,
        Polynomial.map_X,Polynomial.map_C,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,hc]
  rw [← eqφ,ev,hz,map_zero]

lemma as_bivariate (y : PowerSeries ℚ) (P : Polynomial (Polynomial ℚ)) :
    Polynomial.aeval y P = Polynomial.aevalAeval X y P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_mul,map_pow,map_pow,
      Polynomial.aeval_X,Polynomial.aevalAeval_Y, Polynomial.aeval_C,Polynomial.aevalAeval_C]
    congr 1
    simp only [PowerSeries.algebraMap_apply',Algebra.algebraMap_self,PowerSeries.map_id,id_eq]
    induction c using Polynomial.induction_on' with
    | add a b ha hb => rw [Polynomial.coe_add,map_add,ha,hb]
    | monomial m a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coe_mul,Polynomial.coe_pow,
        Polynomial.coe_C,Polynomial.coe_X,map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C]
      rfl

lemma subst_bivariate (φ : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ) (x y : PowerSeries ℚ)
    (P : Polynomial (Polynomial ℚ)) :
    φ (Polynomial.aevalAeval x y P) = Polynomial.aevalAeval (φ x) (φ y) P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | monomial n c =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,
      Polynomial.aevalAeval_C,Polynomial.aevalAeval_Y,Polynomial.aeval_algHom_apply]

lemma reversion_algebraic {s u : PowerSeries ℚ} (hu : constantCoeff u = 0)
    (he : subst u s = X) (ha : IsAlgebraic (Polynomial ℚ) s) :
    IsAlgebraic (Polynomial ℚ) u := by
  obtain ⟨P,hp,hz⟩ := ha
  have hh : HasSubst u := HasSubst.of_constantCoeff_zero hu
  let φ : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ := substAlgHom hh
  have hφ : φ s = X := by rw [show ⇑φ = subst u from coe_substAlgHom hh,he]
  have hX : φ X = u := substAlgHom_X hh
  refine ⟨Polynomial.Bivariate.swap P, (map_ne_zero_iff _ (Polynomial.Bivariate.swap.injective)).mpr hp,?_⟩
  rw [as_bivariate,Polynomial.Bivariate.aevalAeval_swap,← hφ,← hX,
    subst_bivariate φ X s P |>.symm,← as_bivariate,hz,map_zero]

end BinomialIntegral

/- # Elimination of an exponential factor -/
namespace BinomialIntegral
open PowerSeries ArithmeticIntegration

def Good (u : PowerSeries ℚ) := ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, coeff k u ∈ T

lemma Good.deriv {u} (h : Good u) : Good (derivative ℚ u) := by
  obtain ⟨A,hA,ha⟩ := h
  refine ⟨A,hA,fun n => ?_⟩
  rw [coeff_derivative]
  exact A.mul_mem (ha _) (A.add_mem (A.natCast_mem _) (one_mem _))

lemma no_exp {v : PowerSeries ℚ} (hg : Good v) (h0 : constantCoeff v ≠ 0)
    (c : ℚ) (he : derivative ℚ v = C c*v) : c = 0 := by
  by_contra hc
  obtain ⟨A,hA,ha⟩ := hg
  let S : Set ℚ := {c⁻¹,(constantCoeff v)⁻¹}
  let T := A ⊔ Algebra.adjoin ℤ S
  have sub : S ⊆ T := fun x hx => (show Algebra.adjoin ℤ S ≤ T from le_sup_right)
    (Algebra.subset_adjoin hx)
  have eq (n : ℕ) : (n.factorial : ℚ) * coeff n v = c^n * constantCoeff v := by
    induction n with
    | zero => simp
    | succ n ih =>
      have e := congrArg (coeff n) he
      rw [coeff_derivative,coeff_C_mul] at e
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
      linear_combination (n.factorial : ℚ)*e+c*ih
  apply missing_inverse T (hA.sup (Subalgebra.fg_def.mpr ⟨S,by simp [S],rfl⟩))
  intro n
  have hfac : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h := T.mul_mem (T.mul_mem (T.natCast_mem n.factorial)
    ((show A ≤ T from le_sup_left) (ha (n+1))))
    (T.mul_mem (T.pow_mem (show c⁻¹ ∈ T from sub (by simp [S])) (n+1))
      (show (constantCoeff v)⁻¹ ∈ T from sub (by simp [S])))
  convert h using 1
  have e := eq (n+1)
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ] at e
  rw [inv_pow]
  field_simp
  linear_combination -e

lemma no_extra {u : PowerSeries ℚ} (hg : Good u) (h0 : constantCoeff u ≠ 0)
    (r c : ℚ) (he : derivative ℚ u * lin 1 = u * (C r + C c * lin 1)) :
    c = 0 := by
  let x := lin 1
  have hx : constantCoeff x = 1 := by simp [x,lin]
  have dx : derivative ℚ x = 1 := by simp [x,lin]
  have hh := PowerSeries.mul_inv_cancel x (by simp [hx])
  let L := x⁻¹
  have hd : derivative ℚ u = u * (C r * L + C c) := by
    change derivative ℚ u * x = u * (C r + C c * x) at he
    rw [← mul_one (derivative ℚ u),← hh,← mul_assoc,he,mul_assoc,add_mul,
      mul_assoc (C c),hh,mul_one]
  have hl : derivative ℚ L = L * (-L) := by
    dsimp only [L]
    rw [Derivation.leibniz_of_mul_eq_one _ (PowerSeries.inv_mul_cancel x (by simp [hx])),
      smul_eq_mul,dx]
    ring
  have aux (v w : PowerSeries ℚ) (hv : derivative ℚ v = v*w) (n : ℕ) :
      derivative ℚ (v^n) = v^n * (n*w) := by
    cases n with
    | zero => simp
    | succ n =>
      rw [derivative_pow,Nat.succ_sub_one,hv,pow_succ]; ring
  let m := r.num.toNat
  let n := (-r.num).toNat
  let v := u^r.den * x^n * L^m
  have hv : Good v := by
    obtain ⟨S,hS⟩ := good_algebra
    have gx : Good x := by
      refine ⟨⊥,Subalgebra.fg_bot,fun k => ?_⟩
      simp only [x, lin,map_add,coeff_C,coeff_X]; apply Subalgebra.add_mem <;> split <;> simp
    exact (hS v).mp (S.mul_mem (S.mul_mem (S.pow_mem ((hS u).mpr hg) _)
      (S.pow_mem ((hS x).mpr gx) _)) (S.pow_mem ((hS L).mpr (fg_inv gx)) _))
  have hv0 : constantCoeff v ≠ 0 := by
    simp [v,L,hx,constantCoeff_inv,h0]
  have hx' : derivative ℚ x = x * L := dx.trans hh.symm
  have e : derivative ℚ v = C (r.den*c) * v := by
    have hr : (r.den : PowerSeries ℚ) * C r = (m : PowerSeries ℚ)-n := by
      rw [← map_natCast C,← map_mul,mul_comm,Rat.mul_den_eq_num,map_intCast]
      rw [← Int.cast_natCast,← Int.cast_natCast (R := PowerSeries ℚ) n,← Int.cast_sub,Int.toNat_sub_toNat_neg]
    dsimp only [v]
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      aux u _ hd,aux x _ hx',aux L _ hl,map_mul,map_natCast]
    linear_combination u^r.den*x^n*L^m*L*hr
  exact (mul_eq_zero.mp (no_exp hv hv0 _ e)).resolve_left (by exact_mod_cast r.den_ne_zero)
end BinomialIntegral

/- # Differential of the inverse ratio -/
namespace BinomialIntegral
open PowerSeries

lemma inv_eq (s V : PowerSeries ℚ) (α β c d : ℚ)
    (hi : derivative ℚ s * (lin 1 * (C α * lin 1 + C β)) * V = 1)
    (hd : derivative ℚ V = V^2 * (C c * lin 1 + C d) * derivative ℚ s) :
    let u := derivative ℚ s
    derivative ℚ u * (lin 1 * (C α * lin 1 + C β)) =
      u * (-(C α * lin 1 + C β + C α * lin 1 + (C c * lin 1 + C d))) := by
  let u := derivative ℚ s
  let H := C α * lin 1 + C β
  let J := C c * lin 1 + C d
  have hx : derivative ℚ (lin 1) = 1 := by simp [lin]
  have dh : derivative ℚ H = C α := by
    unfold H
    rw [map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,hx,derivative_C,derivative_C]
    ring
  change u * (lin 1 * H) * V = 1 at hi
  change derivative ℚ V = V^2 * J * u at hd
  have he := congrArg (derivative ℚ) hi
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
    Derivation.leibniz,smul_eq_mul,smul_eq_mul,hx,dh,hd,
    show derivative ℚ 1 = 0 by simp] at he
  have hn : V ≠ 0 := by intro h;rw [h,mul_zero] at hi; exact zero_ne_one hi
  apply mul_right_cancel₀ hn
  change derivative ℚ u * (lin 1 * H) * V = u * (-(H+C α*lin 1+J)) * V
  linear_combination he - u*V*J*hi

lemma split_eq (s : PowerSeries ℚ) (α β c d : ℚ) (hb : β ≠ 0) (ha : α+β ≠ 0)
    (hg : Good s) (h0 : constantCoeff (derivative ℚ s) ≠ 0)
    (he : let u := derivative ℚ s
          derivative ℚ u * (lin 1 * (C α * lin 1 + C β)) =
          u * (-(C α * lin 1 + C β + C α * lin 1 + (C c * lin 1 + C d)))) :
    Alg s ∧ Alg (derivative ℚ s) := by
  let u := derivative ℚ s
  change derivative ℚ u * _ = u * _ at he
  by_cases hα : α = 0
  · subst α
    let r := -1-d/β
    let t := -c/β
    have er : β*r = -(β+d) := by unfold r;field_simp;ring
    have et : β*t = -c := by unfold t;field_simp
    have eq : derivative ℚ u * lin 1 = u * (C r + C t * lin 1) := by
      apply mul_left_cancel₀ (show C β ≠ (0 : PowerSeries ℚ) by simpa using hb)
      have er' := congrArg (C (R := ℚ)) er
      have et' := congrArg (C (R := ℚ)) et
      simp only [map_mul,map_neg,map_add] at er' et'
      rw [map_zero] at he
      linear_combination he - u * er' - u * lin 1 * et'
    have ez := no_extra hg.deriv h0 r t eq
    rw [ez,map_zero,zero_mul,add_zero] at eq
    have hf : Form 1 2 r 0 u := by
      unfold Form
      rw [map_zero,zero_mul,add_zero]
      linear_combination lin 2 * eq
    exact ⟨algebraic_integral hg one_ne_zero (by norm_num) (by norm_num) h0 hf,
      hf.alg one_ne_zero (by norm_num)⟩
  let b := 1 + β/α
  let r := -1-d/β
  let t := -1-c/α+d/β
  have hbn : b ≠ 0 := by
    unfold b; rw [← div_self hα,← add_div]; exact div_ne_zero ha hα
  have hba : b ≠ 1 := by
    unfold b; exact ne_of_apply_ne (fun x : ℚ => x-1) (by simpa using div_ne_zero hb hα)
  have hlin : C α * lin b = C α * lin 1 + C β := by
    have hq : α*b = α+β := by unfold b;field_simp
    simp only [lin,mul_add,← map_mul,hq,map_add,mul_one]
    ring
  have he1 : α*(r+t) = -(α+α+c) := by unfold r t;field_simp;ring
  have he2 : β*r = -(β+d) := by unfold r;field_simp;ring
  have hq : C α * (C r * lin b + C t * lin 1) =
      -(C α * lin 1 + C β + C α * lin 1 + (C c * lin 1 + C d)) := by
    have er := congrArg (C (R := ℚ)) he1
    have et := congrArg (C (R := ℚ)) he2
    simp only [map_mul,map_neg,map_add] at er et
    linear_combination C r * hlin + lin 1 * er + et
  have hf : Form 1 b r t u := by
    unfold Form
    apply mul_left_cancel₀ (show C α ≠ (0 : PowerSeries ℚ) by simpa using hα)
    linear_combination he + derivative ℚ u * lin 1 * hlin - u * hq
  exact ⟨algebraic_integral hg one_ne_zero hbn hba h0 hf,hf.alg one_ne_zero hbn⟩
end BinomialIntegral

/- # Inverting the ratio in two dimensions -/
namespace BinomialIntegral
open PowerSeries ArithmeticIntegration

lemma ratio (z g : PowerSeries ℚ) (α β c d : ℚ)
    (hz : constantCoeff z = 0) (hg : constantCoeff g = 1)
    (hα : α + β ≠ 0) (hβ : β ≠ 0) (h : Good z)
    (dz : derivative ℚ z = (z+1) * (C α * (z+1) + C β) * g)
    (dg : derivative ℚ g = g^2 * (C c * (z+1) + C d)) : Alg z ∧ Alg g := by
  have hv : coeff 1 z ≠ 0 := by
    have e := congrArg constantCoeff dz
    simp only [map_mul,map_add,hg,hz,map_one,constantCoeff_C,zero_add,mul_one,one_mul] at e
    rw [← coeff_zero_eq_constantCoeff,coeff_derivative] at e
    simpa using e.trans_ne hα
  obtain ⟨s,hs,he,he',hgs⟩ := revert_fg z hz hv h
  have hh : HasSubst s := HasSubst.of_constantCoeff_zero hs
  have hh' : HasSubst z := HasSubst.of_constantCoeff_zero hz
  let φ : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ := substAlgHom hh
  have ep : ⇑φ = subst s := coe_substAlgHom hh
  have hφ : φ (z+1) = lin 1 := by rw [map_add,map_one,ep,he]; simp [lin]
  have cc (r : ℚ) : φ (C r) = C r := φ.commutes r
  let V := φ g
  have hi : derivative ℚ s * (lin 1 * (C α * lin 1 + C β)) * V = 1 := by
    have e : φ (derivative ℚ z) * derivative ℚ s = 1 := by
      rw [ep,← derivative_subst hh,he,derivative_X]
    rw [dz,map_mul,map_mul,hφ,map_add,map_mul,cc,hφ,cc] at e
    unfold V;linear_combination e
  have hd : derivative ℚ V = V^2 * (C c * lin 1 + C d) * derivative ℚ s := by
    have e : derivative ℚ V = φ (derivative ℚ g) * derivative ℚ s := by
      unfold V; rw [ep,derivative_subst hh]
    rw [e,dg,map_mul,map_pow,map_add,map_mul,cc,hφ,cc]
  have h0 : constantCoeff (derivative ℚ s) ≠ 0 := by
    have e := congrArg constantCoeff hi
    rw [map_mul,map_mul,map_one] at e
    exact left_ne_zero_of_mul (left_ne_zero_of_mul (e.trans_ne one_ne_zero))
  obtain ⟨as',ad⟩ := split_eq s α β c d hβ hα hgs h0 (inv_eq s V α β c d hi hd)
  have az := reversion_algebraic hz he' as'
  have aw := alg_comp hz az hs he ad
  let W := subst z (derivative ℚ s) * ((z+1) * (C α * (z+1) + C β))
  have ai : Alg W :=
    aw.mul ((az.add isAlgebraic_one).mul (((alg_C α).mul (az.add isAlgebraic_one)).add (alg_C β)))
  have ew : W * g = 1 := by
    unfold W
    rw [mul_assoc,← dz,← derivative_subst hh',he',derivative_X]
  let : Invertible W := ⟨g,by rw [mul_comm,ew],ew⟩
  exact ⟨az, IsAlgebraic.invOf ai⟩

lemma distinct (f g : PowerSeries ℚ) (a b c d : ℚ) (hf : constantCoeff f = 1)
    (hg : constantCoeff g = 1) (gf : Good f) (gg : Good g)
    (df : derivative ℚ f = f * (C a * f + C b * g))
    (dg : derivative ℚ g = g * (C c * f + C d * g))
    (hne : a+b ≠ c+d) (hbd : b ≠ d) : Alg f ∧ Alg g := by
  let z := f*g⁻¹-1
  have hz : constantCoeff z = 0 := by simp [z,hf,hg,constantCoeff_inv]
  have eq : f = (z+1)*g := by
    unfold z
    rw [sub_add_cancel,mul_assoc,PowerSeries.inv_mul_cancel g (by simp [hg]),mul_one]
  have gz : Good z := by
    obtain ⟨S,hS⟩ := good_algebra
    exact (hS z).mp (S.sub_mem ((hS _).mpr (fg_mul gf (fg_inv gg))) (one_mem S))
  have dg' : derivative ℚ g = g^2 * (C c * (z+1) + C d) := by rw [dg,eq];ring
  have dz : derivative ℚ z = (z+1) * (C (a-c) * (z+1) + C (b-d)) * g := by
    have e := congrArg (derivative ℚ) eq
    rw [df,eq,Derivation.leibniz,smul_eq_mul,smul_eq_mul,dg',map_add,
      show derivative ℚ 1 = 0 by simp,add_zero] at e
    apply mul_right_cancel₀ (show g ≠ 0 from fun h => by simp [h] at hg)
    rw [map_sub C a c,map_sub C b d]
    linear_combination -e
  obtain ⟨az,ag⟩ := ratio z g (a-c) (b-d) c d hz hg (by intro h;apply hne;linarith)
    (sub_ne_zero.mpr hbd) gz dz dg'
  rw [eq]
  exact ⟨(az.add isAlgebraic_one).mul ag,ag⟩
end BinomialIntegral

/- # The two dimensional system -/
namespace BinomialIntegral
open PowerSeries ArithmeticIntegration

theorem algebraic_pair (f g : PowerSeries ℚ) (a b c d : ℚ) (hf : constantCoeff f = 1)
    (hg : constantCoeff g = 1) (gf : Good f) (gg : Good g)
    (df : derivative ℚ f = f * (C a * f + C b * g))
    (dg : derivative ℚ g = g * (C c * f + C d * g)) : Alg f ∧ Alg g := by
  by_cases h : a+b = c+d
  · have e : f = g := by
      apply sub_eq_zero.mp
      apply RankOne.zero_solution (M := C a * f + C d * g) (by rw [map_sub,hf,hg,sub_self])
      have hc := congrArg (C (R := ℚ)) h
      rw [map_add,map_add] at hc
      rw [map_sub,df,dg]
      linear_combination f*g*hc
    subst g
    have hu : Good (f-1) := by
      obtain ⟨S,hS⟩ := good_algebra
      exact (hS _).mp (S.sub_mem ((hS _).mpr gf) (one_mem S))
    have ha : Alg (f-1) := by
      apply RankOne.rational_autonomous (by rw [map_sub,hf,map_one,sub_self]) hu 1
        (Polynomial.C (a+b) * (Polynomial.X+1)^2) (by simp)
      rw [map_sub,show derivative ℚ 1 = 0 by simp,sub_zero,df,map_one,mul_one,
        map_mul,Polynomial.aeval_C, PowerSeries.algebraMap_eq,map_pow,map_add,map_add,
        Polynomial.aeval_X,map_one,sub_add_cancel]
      ring
    have h' : Alg f := by simpa using ha.add isAlgebraic_one
    exact ⟨h',h'⟩
  by_cases hb : b ≠ d
  · exact distinct f g a b c d hf hg gf gg df dg h hb
  have hca : c ≠ a := by intro he;apply h;rw [he,not_ne_iff.mp hb]
  exact (distinct g f d c b a hg hf gg gf
    (by rw [dg,add_comm]) (by rw [df,add_comm]) (by intro e;apply h;linarith) hca).symm


end BinomialIntegral

theorem OMA.solution : OMA.R_LamLitt_lam_litt_variants_integrality_implies_algebraicity_R3_H2_R1.H1 := by
  exact BinomialIntegral.algebraic_pair
