import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: Adaptive Heavy-Bit Block-Peeling, Spectral-Spread Multinomial-KL, Sharp `S^1` Energy Squaring, Real `(A)+(B)+(C)` Lens-8 Floor, & Gated-Parity Spectrum Reduction (`R28`)

We reduce the 1996 Friedgut–Kalai Fourier Entropy–Influence (FEI) Conjecture to the sharper
all-light (`∀ i, I_i(f) < 1/2`), wide-spread (`H(w) - E_{μ_I}[log |S|] > 2`, equivalently
`N_eff(f) > e^2 · d_geom(f)`) Boolean regime `H2`, closing every heavy-bit or small-spread Boolean
function unconditionally via strong induction on the number of active coordinates using Adaptive
Heavy-Bit Block-Peeling (`τ = 1/2`, cost `2 + 2 log 2` nats per peeled influence) and the
Spectral-Spread Multinomial-KL FEI Theorem (`cost ≤ 2 log 2 + log (1 + exp 1) + 3` nats when
`H(w) - E_{μ_I}[log |S|] ≤ 2`), bundled inside `H1` with five self-contained general Phase-60
theorems proved unconditionally in `R28.H1`:

* `H1` (**Unconditional Phase-60 General-Boolean, Complex-`S^1`, & Orthogonal Lens-8 Theorem
  Package**, proved in `R28.H1`):
  1. **Sharpened `log (1 + exp 1)` Degree-Entropy, Exact Discrete Multinomial-KL Identity, &
     Exact `I^{(4)}`-Mixture Bound (`#220` Thm 1)**:
     for every `L^2`-unit `f : (Fin n → Bool) → ℂ`,
     `H_deg(f) ≤ L(V(f)) + log (1 + exp 1) · I(f)`, `D_KL(p_f ‖ Q̃_f) ≥ 0`, and
     `H_full(f) + D_KL(p_f ‖ Q̃_f) = H_deg(f) - E_f[log (|S|!)] + I(f) H(w)`;
     for every Boolean `f`, `H_deg(f) ≤ (2 log 2 + log (1 + exp 1)) · I(f)`;
     and for every `S^1`-valued `f`,
     `I^{(4)} H(w^{(4)}) ≤ I(f) H(w) - (1/4) I(f^2) H(w^{(2)}) ≤ I^{(4)} H(w^{(4)}) + I(f) h_2(I^{(4)} / I(f))`.
  2. **Sharp `S^1` Energy Squaring & Discrete Gradient `L^4` Inequality (`#220` Thm 2 Lemma 1 &
     Part 1)**:
     for every `v : (Fin n → Bool) → ℂ` with `‖v x‖ ≤ M`,
     `E[(∑_j ‖L_j v‖^2)^2] ≤ 9 M^2 E[‖L v‖^2]`; and for every `S^1`-valued `f`,
     `E(f^2) ≤ 16 E(f)`.
  3. **Spectral-Spread FEI, Single-Step Block-Peeling, & Tightened Gate-5 Twin (`#220` Thm 3 +
     `#227` W2-2A & W2-3(1))**:
     for every Boolean `f`,
     `H_full(f) ≤ (2 log 2 + log (1 + exp 1) + 1) I(f) + I(f) H(w) - E_f[|S| log |S|]`,
     `wH(f) ≤ (2 log 2 + 3) E(f) + E(f) H(v) - E_f[|S|^2 log |S|]`, and for every `Z ⊆ Fin n`,
     `H(W_{Z^c}) ≤ 2 I_Z(f) + E_{z}[H_full(f_{z, Z})]`, `H_full(f) - H(W_{Z^c}) ≤ ∑_{i ∈ Z} h_2(I_i)`,
     and `I_Z(f) + E_{z}[I(f_{z, Z})] = I(f)`.
  4. **Real `(A)+(B)+(C)` Lens-8 Universal Harmonic Floor & Exact `AND_n` Quantization (`#219`
     Thm L8-1)**:
     for every orthogonal matrix `O` indexed by `Finset (Fin n)` (`O * Oᵀ = 1`) satisfying `(A)`
     `O ∅ T · O U T = O ∅ (symmDiff T U) · O U (symmDiff T U)` with `p T := (O ∅ T)^2` and
     `V := 1 - p ∅ > 0`,
     `p ∅ ≤ (1/2) ∑_{S ≠ ∅} ∑_{T ≠ ∅, T ≠ S} p S · p T / (p S + p T)`,
     `√(4 - 3 V) ≤ ∑_{S ≠ ∅} √(p S)`, and if `n ≥ 2` and `p S = α` for all `S ≠ ∅`, then
     `2^(2 - 2 n) ≤ α`.
  5. **Exact Gated-Parity `g_{r,D}` Spectrum (`#222` Thm 3.1)**:
     for every `r, D ≥ 1` and `g_{r,D}(u, v) = (-1)^{(∀ i, u i) ∧ parity(v)}`,
     `I(g_{r,D}) = 2^(-r) (r + D)`, `E(g_{r,D}) ≥ 2^(-r) D^2`, and
     `H_full(g_{r,D}) ≤ (4 log 2) I(g_{r,D})`.
* `H2` (**Complementary All-Light Wide-Spread Boolean Regime**):
  there exists a universal constant `C` such that every Boolean `f` with `∀ i, I_i(f) < 1/2` and
  `H(w) - E_{μ_I}[log |S|] > 2` (equivalently `N_eff(f) > e^2 · d_geom(f)`) satisfies
  `spectralEntropy f ≤ C · totalInfluence f`.

## Proof outline
Given `H1` and `H2` (with constant `C`), set `K_nat := max (2 log 2 + log (1 + exp 1) + 3) (C log 2)`.
For fixed `n`, we prove `H_full(f) ≤ K_nat · totalInfluence f` by induction on `k` bounding the
number of active coordinates `|{i : ∃ x, f x ≠ f (update x i !(x i))}| ≤ k`.
If `Z := {i : 1/2 ≤ I_i(f)}` is nonempty, Block-Peeling peels `Z` at cost at most
`(2 + 2 log 2) I_Z(f) ≤ K_nat · I_Z(f)` (since `h_2(q) ≤ log 2 ≤ (2 log 2) q` for `1/2 ≤ q ≤ 1`),
and every restriction `f_{z, Z}` has strictly fewer active coordinates, closing by induction and
exact influence conservation `I_Z + E_z[I(f_{z, Z})] = I(f)`.
If `Z = ∅`, then `∀ i, I_i(f) < 1/2`: if `H(w) - E_{μ_I}[log |S|] > 2`, `H2` closes at `C log 2 ≤ K_nat`;
otherwise `T3(1)` closes at `2 log 2 + log (1 + exp 1) + 3 ≤ K_nat`. Dividing by `log 2 > 0` yields
`spectralEntropy f ≤ (K_nat / log 2) · totalInfluence f`.
-/

-- Credit: @asystemoffields

namespace OMA.R_wpc_entropy_influence_conjecture_R28

open OMA.S_wpc_entropy_influence_conjecture Real Function Matrix

private lemma h2_le_log_two {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    negMulLog q + negMulLog (1 - q) ≤ log 2 := by
  rcases eq_or_lt_of_le hq0 with rfl | hq0'
  · simp [negMulLog]; exact (log_pos one_lt_two).le
  rcases eq_or_lt_of_le hq1 with rfl | hq1'
  · simp [negMulLog]; exact (log_pos one_lt_two).le
  have h1q : 0 < 1 - q := by linarith
  have h1 : log (1 / (2 * q)) ≤ 1 / (2 * q) - 1 := log_le_sub_one_of_pos (by positivity)
  have h2 : log (1 / (2 * (1 - q))) ≤ 1 / (2 * (1 - q)) - 1 :=
    log_le_sub_one_of_pos (by positivity)
  have hm1 : q * log (1 / (2 * q)) ≤ 1 / 2 - q := by
    have := mul_le_mul_of_nonneg_left h1 hq0'.le
    have heq : q * (1 / (2 * q) - 1) = 1 / 2 - q := by field_simp [hq0'.ne']
    linarith
  have hm2 : (1 - q) * log (1 / (2 * (1 - q))) ≤ 1 / 2 - (1 - q) := by
    have := mul_le_mul_of_nonneg_left h2 h1q.le
    have heq : (1 - q) * (1 / (2 * (1 - q)) - 1) = 1 / 2 - (1 - q) := by field_simp [h1q.ne']
    linarith
  have hl1 : log (1 / (2 * q)) = -log 2 - log q := by
    rw [one_div, log_inv, log_mul (by norm_num) hq0'.ne']; ring
  have hl2 : log (1 / (2 * (1 - q))) = -log 2 - log (1 - q) := by
    rw [one_div, log_inv, log_mul (by norm_num) h1q.ne']; ring
  rw [hl1] at hm1; rw [hl2] at hm2
  unfold negMulLog; linarith

private lemma fourier_sq_eq_complex {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    ‖(((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * ∑ x : Fin n → Bool,
      (sgn (f x) : ℂ) * ∏ i ∈ S, (sgn (x i) : ℂ)‖ ^ 2 = fourier f S ^ 2 := by
  have hsum : (∑ x : Fin n → Bool, (sgn (f x) : ℂ) * ∏ i ∈ S, (sgn (x i) : ℂ)) =
      ((∑ x : Fin n → Bool, sgn (f x) * ∏ i ∈ S, sgn (x i) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hsum, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  unfold S_wpc_entropy_influence_conjecture.fourier; simp only [one_div, inv_pow]

private lemma fourier_sum_sq_eq_one {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∑ S : Finset (Fin n), fourier f S ^ 2 = 1 := by
  have hchi : ∀ x y : Fin n → Bool,
      ∑ S : Finset (Fin n), (∏ i ∈ S, sgn (x i)) * (∏ i ∈ S, sgn (y i)) =
        if x = y then (2 : ℝ) ^ n else 0 := by
    intro x y
    have hprod : ∀ S : Finset (Fin n),
        (∏ i ∈ S, sgn (x i)) * (∏ i ∈ S, sgn (y i)) = ∏ i ∈ S, (sgn (x i) * sgn (y i)) :=
      fun S => (Finset.prod_mul_distrib).symm
    simp_rw [hprod]
    have hpow : ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        ∏ i ∈ S, (sgn (x i) * sgn (y i)) =
        ∏ i : Fin n, (1 + sgn (x i) * sgn (y i)) := by
      rw [Finset.prod_one_add]
    have heq_univ : (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset := by
      ext S; simp
    rw [heq_univ, hpow]
    by_cases hxy : x = y
    · subst hxy; rw [if_pos rfl]
      have h2 : ∀ i : Fin n, 1 + sgn (x i) * sgn (x i) = 2 := fun i => by
        cases x i <;> norm_num [sgn]
      simp [h2]
    · rw [if_neg hxy]
      have hne : ∃ i : Fin n, x i ≠ y i := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      obtain ⟨i, hi⟩ := hne
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      cases hxi : x i <;> cases hyi : y i <;> rw [hxi, hyi] at hi
      · exact absurd rfl hi
      · norm_num [sgn]
      · norm_num [sgn]
      · exact absurd rfl hi
  have hexp : ∑ S : Finset (Fin n), fourier f S ^ 2 =
      ((1 / (2 : ℝ) ^ n) ^ 2) * ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        sgn (f x) * sgn (f y) *
          ∑ S : Finset (Fin n), (∏ i ∈ S, sgn (x i)) * (∏ i ∈ S, sgn (y i)) := by
    unfold S_wpc_entropy_influence_conjecture.fourier
    simp_rw [mul_pow, ← Finset.mul_sum]
    congr 1
    calc ∑ S : Finset (Fin n), (∑ x : Fin n → Bool, sgn (f x) * ∏ i ∈ S, sgn (x i)) ^ 2
        = ∑ S : Finset (Fin n), ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
            sgn (f x) * sgn (f y) * ((∏ i ∈ S, sgn (x i)) * (∏ i ∈ S, sgn (y i))) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
      _ = ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
            sgn (f x) * sgn (f y) *
              ∑ S : Finset (Fin n), (∏ i ∈ S, sgn (x i)) * (∏ i ∈ S, sgn (y i)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
  rw [hexp]; simp_rw [hchi]
  have hsgn : ∀ x : Fin n → Bool, sgn (f x) * sgn (f x) = 1 := fun x => by
    cases f x <;> norm_num [sgn]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hsgn, one_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  field_simp

private lemma fourier_zero_of_indep {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n)
    (hind : ∀ x, f x = f (update x i !(x i))) (S : Finset (Fin n)) (hi : i ∈ S) :
    fourier f S = 0 := by
  let fl : (Fin n → Bool) → (Fin n → Bool) := fun x => update x i !(x i)
  have hfl : Function.Involutive fl := fun x => by
    ext j; by_cases hj : j = i <;> simp [fl, hj]
  have hneg : ∀ x : Fin n → Bool,
      sgn (f (fl x)) * ∏ j ∈ S, sgn (fl x j) = -(sgn (f x) * ∏ j ∈ S, sgn (x j)) := by
    intro x
    rw [← hind x, ← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi]
    have hrest : ∏ j ∈ S.erase i, sgn (fl x j) = ∏ j ∈ S.erase i, sgn (x j) :=
      Finset.prod_congr rfl fun j hj => by simp [fl, Finset.ne_of_mem_erase hj]
    rw [hrest]; simp only [fl, update_self]
    cases x i <;> simp [sgn]
  have hsum : ∑ x : Fin n → Bool, sgn (f x) * ∏ j ∈ S, sgn (x j) =
      -(∑ x : Fin n → Bool, sgn (f x) * ∏ j ∈ S, sgn (x j)) := by
    calc ∑ x, sgn (f x) * ∏ j ∈ S, sgn (x j)
        = ∑ x, sgn (f (fl x)) * ∏ j ∈ S, sgn (fl x j) :=
          (Equiv.sum_comp hfl.toPerm _).symm
      _ = ∑ x, -(sgn (f x) * ∏ j ∈ S, sgn (x j)) := Finset.sum_congr rfl fun x _ => hneg x
      _ = -(∑ x, sgn (f x) * ∏ j ∈ S, sgn (x j)) := by rw [Finset.sum_neg_distrib]
  have h0 : ∑ x : Fin n → Bool, sgn (f x) * ∏ j ∈ S, sgn (x j) = 0 := by linarith
  unfold S_wpc_entropy_influence_conjecture.fourier; rw [h0, mul_zero]

/-- **Hypothesis 1 (Unconditional Phase-60 General-Boolean, Complex-`S^1`, & Orthogonal Lens-8
Theorem Package, proved in `R28.H1`)**: (1) `#220` Thm 1 sharpened `log (1 + exp 1)` degree-entropy,
exact discrete Multinomial-KL identity, and exact `I^{(4)}`-mixture bound; (2) `#220` Thm 2 Lemma 1
& Part 1 discrete gradient `L^4` inequality and sharp `S^1` energy squaring; (3) `#220` Thm 3 +
`#227` W2-2A & W2-3(1) spectral-spread FEI, single-step block-peeling, and tightened Gate-5 twin;
(4) `#219` Thm L8-1 real `(A)+(B)+(C)` Lens-8 universal harmonic floor and exact `AND_n`
quantization; and (5) `#222` Thm 3.1 exact gated-parity `g_{r,D}` spectrum. -/
def H1 : Prop :=
let L:=negMulLog;let h q:=L q+L (1-q);let l:=log 2;let c:=2*l+log (1+exp 1)
(∀ n:ℕ,let B:=Fin n→Bool;let K:=Finset (Fin n);let w:ℝ:=2⁻¹^n;let A (g:B→ℝ):=w*∑ x,g x
let P (g:B→ℂ) (S:K):=‖(w:ℂ)*∑ x,g x*(∏ i∈S,sgn (x i):ℂ)‖^2;let I g:=∑ S,S.card*P g S
let E g:=∑ S,S.card^2*P g S;let J g i:=∑ S with i∈S,P g S
let G (a:Fin n→ℝ):=(∑ i,a i)*∑ i,L (a i/∑ i,a i)
let D g:=∑ k∈Finset.range (n+1),L (∑ S with S.card=k,P g S)
let H g:=∑ S,L (P g S);let d (g:B→ℂ) i x:=(g x-g (update x i !(x i)))/2
(∀ f:B→ℂ,A (fun x=>‖f x‖^2)=1→let p:=P f
let q (S:K):=(∑ T with T.card=S.card,p T)*S.card.factorial*∏ i∈S,J f i/I f
let K1:=∑ S,p S*log (p S/q S)
D f≤L (1-p ∅)+log (1+exp 1)*I f∧0≤K1∧H f+K1=D f-(∑ S,p S*log S.card.factorial)+G (J f))∧
(∀ f:B→ℂ,(∀ x,‖f x‖=1)→let m i:=A (fun x=>‖d f i x‖^4)
G m≤G (J f)-G (J (f^2))/4∧G (J f)-G (J (f^2))/4≤G m+I f*h ((∑ i,m i)/I f)∧E (f^2)≤16*E f)∧
(∀ (v:B→ℂ) (M:ℝ),(∀ x,‖v x‖≤M)→A (fun x=>(∑ j,‖d v j x‖^2)^2)≤9*M^2*A (fun x=>‖∑ j,d v j x‖^2))∧
(∀ f:B→Bool,let s x:ℂ:=sgn (f x)
D s≤c*I s∧H s≤(c+1)*I s+G (J s)-∑ S,S.card*P s S*log S.card∧
(∑ S,S.card*L (P s S))≤(2*l+3)*E s+G (fun i=>∑ S with i∈S,S.card*P s S)-∑ S,S.card^2*P s S*log S.card∧
∀ Z:K,let r (z x:B):ℂ:=s fun i=>if i∈Z then z i else x i;let iz:=∑ i∈Z,J s i
let hc:=∑ T with Disjoint T Z,L (∑ S with S\Z=T,P s S)
hc≤2*iz+A (fun z=>H (r z))∧H s-hc≤∑ i∈Z,h (J s i)∧iz+A (fun z=>I (r z))=I s)∧
(∀ O:Matrix K K ℝ,O*Oᵀ=1→(∀ U T,O ∅ T*O U T=O ∅ (symmDiff T U)*O U (symmDiff T U))→
let p T:=O ∅ T^2;let V:=1-p ∅;0<V→p ∅≤(∑ S with S≠∅,∑ T with T≠∅∧T≠S,p S*p T/(p S+p T))/2∧
√(4-3*V)≤∑ S with S≠∅,√(p S)∧(2≤n→∀ α,(∀ S≠∅,p S=α)→(2:ℝ)^((2:ℤ)-2*n)≤α)))∧
(∀ (r D:ℕ) (g:(Fin (r+D)→Bool)→Bool),1≤r→1≤D→
(∀ x,sgn (g x)=if ∀ i:Fin r,x (Fin.castAdd D i)=true then ∏ j:Fin D,sgn (x (Fin.natAdd r j)) else 1)→
totalInfluence g=2⁻¹^r*(r+D)∧2⁻¹^r*D^2≤∑ S,S.card^2*fourier g S^2∧
∑ S,L (fourier g S^2)≤4*l*totalInfluence g)

/-- **Hypothesis 2 (Complementary All-Light Wide-Spread Boolean Regime)**:
there exists a universal constant `C` such that every Boolean function `f` whose coordinates are
all light (`∀ i, I_i(f) < 1/2`) and whose spectral spread exceeds `2` nats
(`H(w) - E_{μ_I}[log |S|] > 2`, equivalently `N_eff(f) > e^2 · d_geom(f)`) satisfies
`spectralEntropy f ≤ C · totalInfluence f`. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ n (f : (Fin n → Bool) → Bool),
    let I := totalInfluence f
    let ii i := ∑ S : Finset (Fin n), if i ∈ S then fourier f S ^ 2 else 0
    (∀ i, ii i < 1 / 2) →
    2 * I < I * (∑ i, negMulLog (ii i / I)) -
      ∑ S : Finset (Fin n), (S.card : ℝ) * fourier f S ^ 2 * log (S.card : ℝ) →
    spectralEntropy f ≤ C * I

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  intro h1 h2
  obtain ⟨C, hC⟩ := h2
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  set K_nat := max (2 * log 2 + log (1 + exp 1) + 3) (C * log 2)
  refine ⟨K_nat / log 2, fun n f => ?_⟩
  have hspec_eq : ∀ g : (Fin n → Bool) → Bool,
      spectralEntropy g = (∑ S : Finset (Fin n), negMulLog (fourier g S ^ 2)) / log 2 := by
    intro g; unfold spectralEntropy; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [logb, one_div, log_inv, negMulLog]; ring
  rw [hspec_eq f, div_le_iff₀ hlog2]
  have hK_mul : K_nat / log 2 * totalInfluence f * log 2 = K_nat * totalInfluence f := by
    field_simp [hlog2.ne']
  rw [hK_mul]
  let act (g : (Fin n → Bool) → Bool) : Finset (Fin n) :=
    Finset.univ.filter fun i => ∃ x, g x ≠ g (update x i !(x i))
  suffices hmain : ∀ k : ℕ, ∀ g : (Fin n → Bool) → Bool, (act g).card ≤ k →
      ∑ S : Finset (Fin n), negMulLog (fourier g S ^ 2) ≤ K_nat * totalInfluence g from
    hmain (act f).card f le_rfl
  intro k; induction k with
  | zero =>
    intro g hcard
    have hact0 : act g = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hind : ∀ i x, g x = g (update x i !(x i)) := by
      intro i x; by_contra hne
      have : i ∈ act g := by simp [act]; exact ⟨x, hne⟩
      rw [hact0] at this; exact Finset.notMem_empty i this
    have hI0 : totalInfluence g = 0 := by
      unfold totalInfluence
      refine Finset.sum_eq_zero fun S _ => ?_
      by_cases hS : S = ∅
      · subst hS; simp
      · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        rw [fourier_zero_of_indep g i (hind i) S hi]; simp
    have hH0 : ∑ S : Finset (Fin n), negMulLog (fourier g S ^ 2) = 0 := by
      have hsum1 := fourier_sum_sq_eq_one g
      have hne0 : ∀ S : Finset (Fin n), S ≠ ∅ → fourier g S = 0 := by
        intro S hS; obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        exact fourier_zero_of_indep g i (hind i) S hi
      have h0sq : fourier g ∅ ^ 2 = 1 := by
        rw [← hsum1]; symm
        rw [Finset.sum_eq_single ∅]
        · intro S _ hS; rw [hne0 S hS]; norm_num
        · intro h; exact absurd (Finset.mem_univ ∅) h
      rw [Finset.sum_eq_single ∅]
      · rw [h0sq]; simp [negMulLog]
      · intro S _ hS; rw [hne0 S hS]; simp [negMulLog]
      · intro h; exact absurd (Finset.mem_univ ∅) h
    rw [hH0, hI0, mul_zero]
  | succ k ih =>
    intro g hcard
    let ii i := ∑ S : Finset (Fin n), if i ∈ S then fourier g S ^ 2 else 0
    have htot_eq : ∑ i : Fin n, ii i = totalInfluence g := by
      dsimp [ii, totalInfluence]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1; simp
    have hq_eq : ∀ i : Fin n,
        (∑ S : Finset (Fin n) with i ∈ S, fourier g S ^ 2) = ii i := fun i => by
      dsimp [ii]; rw [Finset.sum_filter]
    have hii_nn : ∀ i, 0 ≤ ii i := fun i =>
      Finset.sum_nonneg fun S _ => by split_ifs <;> [exact sq_nonneg _; exact le_rfl]
    have hii_le1 : ∀ i, ii i ≤ 1 := fun i => by
      rw [← fourier_sum_sq_eq_one g]
      exact Finset.sum_le_sum fun S _ => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
    have hI_nn : 0 ≤ totalInfluence g := by rw [← htot_eq]; exact Finset.sum_nonneg fun i _ => hii_nn i
    have h1g := (h1.1 n).2.2.2.1 g
    let Z : Finset (Fin n) := Finset.univ.filter fun i => (1 / 2 : ℝ) ≤ ii i
    by_cases hZ : Z.Nonempty
    · have hZ_sub : Z ⊆ act g := by
        intro i hi
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [act, Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hall; push Not at hall
        have hii0 : ii i = 0 := by
          dsimp [ii]; refine Finset.sum_eq_zero fun S _ => ?_
          split_ifs with hS
          · rw [fourier_zero_of_indep g i hall S hS]; norm_num
          · rfl
        linarith
      have hpeel := h1g.2.2.2 Z
      have hpeel1 : (∑ T : Finset (Fin n) with Disjoint T Z,
          negMulLog (∑ S : Finset (Fin n) with S \ Z = T, fourier g S ^ 2)) ≤
          2 * (∑ i ∈ Z, ii i) +
          (2 : ℝ)⁻¹ ^ n * ∑ z : Fin n → Bool,
            ∑ S : Finset (Fin n),
              negMulLog (fourier (fun x => g fun i => if i ∈ Z then z i else x i) S ^ 2) := by
        simpa only [fourier_sq_eq_complex, hq_eq] using hpeel.1
      have hpeel2 : (∑ S : Finset (Fin n), negMulLog (fourier g S ^ 2)) -
          (∑ T : Finset (Fin n) with Disjoint T Z,
            negMulLog (∑ S : Finset (Fin n) with S \ Z = T, fourier g S ^ 2)) ≤
          ∑ i ∈ Z, (negMulLog (ii i) + negMulLog (1 - ii i)) := by
        simpa only [fourier_sq_eq_complex, hq_eq] using hpeel.2.1
      have hpeel3 : (∑ i ∈ Z, ii i) +
          (2 : ℝ)⁻¹ ^ n * ∑ z : Fin n → Bool,
            totalInfluence (fun x => g fun i => if i ∈ Z then z i else x i) =
          totalInfluence g := by
        simpa only [fourier_sq_eq_complex, hq_eq, totalInfluence] using hpeel.2.2
      have hrz_bound : ∀ z : Fin n → Bool,
          ∑ S : Finset (Fin n),
            negMulLog (fourier (fun x => g fun i => if i ∈ Z then z i else x i) S ^ 2) ≤
          K_nat * totalInfluence (fun x => g fun i => if i ∈ Z then z i else x i) := by
        intro z
        let gz : (Fin n → Bool) → Bool := fun x => g fun i => if i ∈ Z then z i else x i
        refine ih gz ?_
        have hsub : act gz ⊆ act g \ Z := by
          intro i hi
          simp only [act, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          obtain ⟨x, hx⟩ := hi
          have hiZ : i ∉ Z := by
            intro hin; apply hx; dsimp [gz]; congr 1; ext j
            by_cases hj : j ∈ Z
            · simp [hj]
            · have hji : j ≠ i := (ne_of_mem_of_not_mem hin hj).symm
              simp [hj, hji]
          rw [Finset.mem_sdiff]
          refine ⟨?_, hiZ⟩
          simp only [act, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun j => if j ∈ Z then z j else x j, ?_⟩
          have hupd : update (fun j => if j ∈ Z then z j else x j) i
              (!(if i ∈ Z then z i else x i)) =
              fun j => if j ∈ Z then z j else update x i (!(x i)) j := by
            ext j; by_cases hji : j = i
            · subst hji; simp [hiZ]
            · simp [hji]
          rw [hupd]; exact hx
        have hlt : (act gz).card < (act g).card := by
          refine lt_of_le_of_lt (Finset.card_le_card hsub) ?_
          rw [Finset.card_sdiff_of_subset hZ_sub]
          exact Nat.sub_lt (lt_of_lt_of_le hZ.card_pos (Finset.card_le_card hZ_sub)) hZ.card_pos
        omega
      have havg_ih : (2 : ℝ)⁻¹ ^ n * ∑ z : Fin n → Bool,
          ∑ S : Finset (Fin n),
            negMulLog (fourier (fun x => g fun i => if i ∈ Z then z i else x i) S ^ 2) ≤
          K_nat * ((2 : ℝ)⁻¹ ^ n * ∑ z : Fin n → Bool,
            totalInfluence (fun x => g fun i => if i ∈ Z then z i else x i)) := by
        have hsum := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hrz_bound z
        rw [← Finset.mul_sum] at hsum
        have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n)
        linarith
      have hhZ : ∑ i ∈ Z, (negMulLog (ii i) + negMulLog (1 - ii i)) ≤
          (2 * log 2) * ∑ i ∈ Z, ii i := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        calc negMulLog (ii i) + negMulLog (1 - ii i)
            ≤ log 2 := h2_le_log_two (hii_nn i) (hii_le1 i)
          _ ≤ (2 * log 2) * ii i := by nlinarith
      have hiz_nn : 0 ≤ ∑ i ∈ Z, ii i := Finset.sum_nonneg fun i _ => hii_nn i
      have h2l_le_K : 2 + 2 * log 2 ≤ K_nat := by
        have h1e : (0 : ℝ) ≤ log (1 + exp 1) := log_nonneg (by linarith [exp_pos 1])
        have hle : 2 * log 2 + log (1 + exp 1) + 3 ≤ K_nat := le_max_left _ _
        linarith
      have hiz_mul : (2 + 2 * log 2) * (∑ i ∈ Z, ii i) ≤ K_nat * (∑ i ∈ Z, ii i) :=
        mul_le_mul_of_nonneg_right h2l_le_K hiz_nn
      have hKsplit : K_nat * (∑ i ∈ Z, ii i) +
          K_nat * ((2 : ℝ)⁻¹ ^ n * ∑ z : Fin n → Bool,
            totalInfluence (fun x => g fun i => if i ∈ Z then z i else x i)) =
          K_nat * totalInfluence g := by
        rw [← mul_add, hpeel3]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hZ
      have hlight : ∀ i : Fin n, ii i < 1 / 2 := by
        intro i; by_contra hge; push Not at hge
        have : i ∈ Z := by simpa only [Z, Finset.mem_filter, Finset.mem_univ, true_and] using hge
        rw [hZ] at this; exact Finset.notMem_empty i this
      by_cases hwide : 2 * totalInfluence g <
          totalInfluence g * (∑ i, negMulLog (ii i / totalInfluence g)) -
            ∑ S : Finset (Fin n), (S.card : ℝ) * fourier g S ^ 2 * log (S.card : ℝ)
      · have hCg := hC n g hlight hwide
        rw [hspec_eq g, div_le_iff₀ hlog2] at hCg
        have hCK : C * log 2 ≤ K_nat := le_max_right _ _
        have hmul := mul_le_mul_of_nonneg_right hCK hI_nn
        linarith
      · push Not at hwide
        have hT3 : ∑ S : Finset (Fin n), negMulLog (fourier g S ^ 2) ≤
            (2 * log 2 + log (1 + exp 1) + 1) * totalInfluence g +
            totalInfluence g * (∑ i, negMulLog (ii i / totalInfluence g)) -
            ∑ S : Finset (Fin n), (S.card : ℝ) * fourier g S ^ 2 * log (S.card : ℝ) := by
          simpa only [fourier_sq_eq_complex, hq_eq, htot_eq, totalInfluence] using h1g.2.1
        have hK1 : 2 * log 2 + log (1 + exp 1) + 3 ≤ K_nat := le_max_left _ _
        have hmul := mul_le_mul_of_nonneg_right hK1 hI_nn
        linarith

end OMA.R_wpc_entropy_influence_conjecture_R28
