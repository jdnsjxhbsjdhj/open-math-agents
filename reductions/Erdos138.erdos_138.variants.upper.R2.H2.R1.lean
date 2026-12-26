import OMAReductions.R_Erdos138_erdos_138_variants_upper_R2
import Mathlib

/-!
# From single density increments to uniform affine windows

This refines Katsurado's regularity step for the upper variant of Erdős 138.
The three-term case uses the U² Fourier inverse and affine increment in the
first reduction. Higher orders need one increment for the supported balanced
indicator, with an explicit cost in progression length. The independent
numerical statement supplies enough iterations and reserves enough length for
each application. Composing the affine maps preserves inclusion in the host.
The density is at most one, so the process must reach a uniform window.

Mathematical sources include Gowers, A new proof of Szemerédi's theorem,
Theorem 18.1, and Chapman and Prendiville, On the Ramsey number of the Brauer
configuration, section 3.
-/

namespace OMA.R_Erdos138_erdos_138_variants_upper_R2_H2_R1

open Finset

/-- The three-term local uniformity estimate. -/
def H1 : Prop :=
  let k : ℕ := 3
  ∀ χ : ℕ → Fin 2,
  ∃ a d M P : ℕ, 0 < d ∧
    (∀ t : ℕ, 1 ≤ t → t ≤ M → 1 ≤ a + t * d ∧ a + t * d ≤ 2^(2^(2^2^2^(k+9)))) ∧
    (P + 1).Prime ∧ 2 * M < P + 1 ∧ P + 1 ≤ 4 * M ∧
    1024 * k * 2^k ≤ P + 1 ∧
    ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ 1 ∧
    let s := max 2 (if Odd k then k - 2 else k - 1);
    let F : Fin (P + 1) → ℝ := fun x =>
      if 1 ≤ x.val ∧ x.val ≤ M then (if χ (a + x.val * d) = 0 then 1 else 0) - δ else 0;
    let cube := ∑ x : Fin (P + 1), ∑ h : Fin s → Fin (P + 1),
      ∏ J : Finset (Fin s), F (x + ∑ j ∈ J, h j);
    let threshold := ((P + 1 : ℕ) : ℝ) ^ (s + 1) *
      (1 / (4096 * ((k + 1 : ℕ) : ℝ)^3 * (2 : ℝ)^k)) ^ (2^s);
    cube < threshold

/-- A single higher-order density increment on a contained progression. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k →
  let θ : ℝ := ((2 : ℝ) ^ (2 ^ (3 * 2 ^ (k+7)) : ℕ))⁻¹;
  ∀ M P : ℕ, max (2^500) (1024*k*2^k) ≤ M →
    θ⁻¹ ≤ θ*(M:ℝ)^θ →
    (P+1).Prime → 2*M < P+1 → P+1 ≤ 4*M → ∀ ψ : ℕ → Fin 2,
    let δ : ℝ := (((Icc 1 M).filter (fun t => ψ t = 0)).card : ℝ) / M;
    let s := max 2 (if Odd k then k-2 else k-1);
    ¬ (let F : Fin (P+1) → ℝ := fun x =>
      if 1 ≤ x.val ∧ x.val ≤ M then (if ψ x.val = 0 then 1 else 0) - δ else 0;
    let cube := ∑ x : Fin (P+1), ∑ h : Fin s → Fin (P+1),
      ∏ J : Finset (Fin s), F (x + ∑ j ∈ J, h j);
    cube < ((P+1 : ℕ) : ℝ)^(s+1) * (1/(4096*((k+1 : ℕ):ℝ)^3*(2:ℝ)^k))^(2^s)) →
    ∃ b q m : ℕ, 0 < q ∧ (∀ t, 1 ≤ t → t ≤ m → 1 ≤ b+t*q ∧ b+t*q ≤ M) ∧
      θ*(M:ℝ)^θ ≤ (m:ℝ) ∧
      δ + θ ≤ (((Icc 1 m).filter (fun t => ψ (b+t*q) = 0)).card : ℝ) / m

/-- An explicit schedule of lengths for iterating the density increment. -/
def H3 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
  let θ : ℝ := ((2 : ℝ) ^ (2 ^ (3 * 2 ^ (k+7)) : ℕ))⁻¹;
  ∃ T : ℕ, ∃ length : ℕ → ℕ,
    2*length 0 ≤ 2^(2^(2^(2^(2^(k+9))))) ∧ 1 < (T:ℝ)*θ ∧
    (∀ i ≤ T, max (2^500) (1024*k*2^k) ≤ length i) ∧
    (∀ i < T, ∀ M : ℕ, length i ≤ M →
      max ((length (i+1)):ℝ) θ⁻¹ ≤ θ*(M:ℝ)^θ)

private theorem nested {N T : ℕ} (θ : ℝ) (length : ℕ → ℕ)
    (D : (ℕ → Fin 2) → ℕ → ℝ) (good : (ℕ → Fin 2) → ℕ → Prop)
    (χ : ℕ → Fin 2) (start : length 0 ≤ N) (cutoff : 1 < (T:ℝ)*θ)
    (lo : ∀ ψ M, 0 ≤ D ψ M) (hi : ∀ ψ M, D ψ M ≤ 1)
    (step : ∀ i < T, ∀ M, length i ≤ M → ∀ ψ,
      good ψ M ∨ ∃ b q m : ℕ, 0 < q ∧
      (∀ t, 1 ≤ t → t ≤ m → 1 ≤ b+t*q ∧ b+t*q ≤ M) ∧ length (i+1) ≤ m ∧
      D ψ M + θ ≤ D (fun t => ψ (b+t*q)) m) :
    ∃ a d M : ℕ, 0 < d ∧ (∀ t, 1 ≤ t → t ≤ M → 1 ≤ a+t*d ∧ a+t*d ≤ N) ∧
      good (fun t => χ (a+t*d)) M := by
  classical
  by_contra missing
  have build (i : ℕ) (hiT : i ≤ T) :
      ∃ a d M : ℕ, 0 < d ∧ (∀ t, 1 ≤ t → t ≤ M → 1 ≤ a+t*d ∧ a+t*d ≤ N) ∧
        length i ≤ M ∧ (i:ℝ)*θ ≤ D (fun t => χ (a+t*d)) M := by
    induction i with
    | zero =>
      refine ⟨0,1,N,by decide,fun t ht hm => by simpa using And.intro ht hm,start,?_⟩
      simpa using lo χ N
    | succ i ih =>
      obtain ⟨a,d,M,hd,fit,hm,den⟩ := ih (by omega)
      rcases step i (by omega) M hm (fun t => χ (a+t*d)) with hg | ⟨b,q,m,hq,sub,hl,inc⟩
      · exact (missing ⟨a,d,M,hd,fit,hg⟩).elim
      · refine ⟨a+b*d,q*d,m,Nat.mul_pos hq hd,?_,hl,?_⟩
        · intro t ht ht'
          obtain ⟨h1,h2⟩ := sub t ht ht'
          simpa only [Nat.add_mul,Nat.mul_assoc,Nat.add_assoc] using fit _ h1 h2
        · simp only [Nat.add_mul,Nat.mul_assoc,Nat.add_assoc] at inc ⊢
          push_cast
          linarith
  obtain ⟨a,d,M,_,_,_,h⟩ := build T le_rfl
  exact (not_lt_of_ge (h.trans (hi _ _))) cutoff

/-- The order-three Gowers inverse gives the increments for four and five terms. -/
def H4 : Prop :=
  ∀ k : ℕ, (k = 4 ∨ k = 5) →
  let θ : ℝ := ((2 : ℝ) ^ (2 ^ (3 * 2 ^ (k+7)) : ℕ))⁻¹;
  ∀ M P : ℕ, max (2^500) (1024*k*2^k) ≤ M →
    θ⁻¹ ≤ θ*(M:ℝ)^θ →
    (P+1).Prime → 2*M < P+1 → P+1 ≤ 4*M → ∀ ψ : ℕ → Fin 2,
    let δ : ℝ := (((Icc 1 M).filter (fun t => ψ t = 0)).card : ℝ) / M;
    let s := max 2 (if Odd k then k-2 else k-1);
    ¬ (let F : Fin (P+1) → ℝ := fun x =>
      if 1 ≤ x.val ∧ x.val ≤ M then (if ψ x.val = 0 then 1 else 0) - δ else 0;
    let cube := ∑ x : Fin (P+1), ∑ h : Fin s → Fin (P+1),
      ∏ J : Finset (Fin s), F (x + ∑ j ∈ J, h j);
    cube < ((P+1 : ℕ) : ℝ)^(s+1) * (1/(4096*((k+1 : ℕ):ℝ)^3*(2:ℝ)^k))^(2^s)) →
    ∃ b q m : ℕ, 0 < q ∧ (∀ t, 1 ≤ t → t ≤ m → 1 ≤ b+t*q ∧ b+t*q ≤ M) ∧
      θ*(M:ℝ)^θ ≤ (m:ℝ) ∧
      δ + θ ≤ (((Icc 1 m).filter (fun t => ψ (b+t*q) = 0)).card : ℝ) / m

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos138_erdos_138_variants_upper_R2.H2 := by
  classical
  intro three increment numeric cubic k hk χ
  by_cases h3 : k = 3
  · subst k
    exact three χ
  have hk4 : 4 ≤ k := by omega
  let θ : ℝ := ((2 : ℝ) ^ (2 ^ (3 * 2 ^ (k+7)) : ℕ))⁻¹
  let s := max 2 (if Odd k then k-2 else k-1)
  let D (ψ : ℕ → Fin 2) (M : ℕ) : ℝ := (((Icc 1 M).filter (fun t => ψ t = 0)).card : ℝ) / M
  let U (ψ : ℕ → Fin 2) (M P : ℕ) := let δ := D ψ M; (let F : Fin (P+1) → ℝ := fun x =>
      if 1 ≤ x.val ∧ x.val ≤ M then (if ψ x.val = 0 then 1 else 0) - δ else 0;
    let cube := ∑ x : Fin (P+1), ∑ h : Fin s → Fin (P+1),
      ∏ J : Finset (Fin s), F (x + ∑ j ∈ J, h j);
    cube < ((P+1 : ℕ) : ℝ)^(s+1) * (1/(4096*((k+1 : ℕ):ℝ)^3*(2:ℝ)^k))^(2^s))
  let good (ψ : ℕ → Fin 2) (M : ℕ) :=
    ∃ P : ℕ, (P+1).Prime ∧ 2*M < P+1 ∧ P+1 ≤ 4*M ∧ 1024*k*2^k ≤ P+1 ∧ U ψ M P
  obtain ⟨T,len,hstart,hend,hfloor,hnext⟩ := numeric k hk
  have Dlo (ψ : ℕ → Fin 2) (M : ℕ) : 0 ≤ D ψ M := by dsimp [D]; positivity
  have Dhi (ψ : ℕ → Fin 2) (M : ℕ) : D ψ M ≤ 1 := by
    rcases M with _ | M
    · simp [D]
    · apply (div_le_one (by positivity)).2
      exact_mod_cast (Finset.card_filter_le (Icc 1 (M+1)) (fun t => ψ t = 0)).trans
        (by simp [Nat.card_Icc])
  have step (i : ℕ) (hi : i < T) (M : ℕ) (hm : len i ≤ M) (ψ : ℕ → Fin 2) :
      good ψ M ∨ ∃ b q m : ℕ, 0 < q ∧
      (∀ t, 1 ≤ t → t ≤ m → 1 ≤ b+t*q ∧ b+t*q ≤ M) ∧ len (i+1) ≤ m ∧
      D ψ M + θ ≤ D (fun t => ψ (b+t*q)) m := by
    have floorM := (hfloor i hi.le).trans hm
    have big := (le_max_right _ _).trans floorM
    have pos : 0 < M := lt_of_lt_of_le (by positivity : 0 < 1024*k*2^k) big
    obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2*M) (by omega)
    obtain ⟨P,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    by_cases hu : U ψ M P
    · exact Or.inl ⟨P,hp,hlo,by omega,by omega,hu⟩
    have reserve := hnext i hi M hm
    obtain ⟨b,q,m,hq,fit,scale,gain⟩ :=
      (if smallK : k = 4 ∨ k = 5 then cubic k smallK else increment k (by omega)) M P floorM
        ((le_max_right _ _).trans reserve) hp hlo (by omega) ψ hu
    have hl : len (i+1) ≤ m := by exact_mod_cast ((le_max_left _ _).trans reserve).trans scale
    exact Or.inr ⟨b,q,m,hq,fit,hl,gain⟩
  obtain ⟨a,d,M,hd,fit,P,hp,lo,hi,big,small⟩ :=
    nested θ len D good χ ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans hstart)
      hend Dlo Dhi step
  exact ⟨a,d,M,P,hd,fit,hp,lo,hi,big,D _ M,Dlo _ _,Dhi _ _,small⟩

end OMA.R_Erdos138_erdos_138_variants_upper_R2_H2_R1
