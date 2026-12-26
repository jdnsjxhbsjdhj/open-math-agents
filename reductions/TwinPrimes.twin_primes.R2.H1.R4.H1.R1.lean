import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4
import Mathlib

/-! Combine the zero-free region, character sums, weighted distribution and prime products. -/
-- Credit: @ZJU-LAPUTA

open Filter Finset Real
open scoped Classical Topology BigOperators Interval

open scoped Classical
open InversePhase renaming rowCost → ρ, taylorCost → σ
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1

def H1 : Prop :=
  (∃ c > (0:ℝ), ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ≠1 →
      let zero (s : ℂ) := 0<s.re ∧ χ.LFunction s=0
      let exceptional (s : ℂ) := zero s ∧ s.im=0 ∧ 1-s.re≤c/log q
      (∀ s : ℂ, zero s → (χ^2≠1 ∨ s.im≠0) → c/(log q+log (|s.im|+2))≤1-s.re) ∧
      (∀ s t, exceptional s → exceptional t → s=t) ∧
      (∀ s, exceptional s → analyticOrderNatAt χ.LFunction s=1)) ∧
  (let V {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℕ) (s t : ℝ) :=
      (1/(2*Real.pi*Complex.I):ℂ) • (Complex.I • ∫ y in -t..t,
        let z : ℂ := (s:ℂ)+y*Complex.I
        logDeriv χ.LFunction z * (-((x:ℂ)^z/z)))
    let Λ {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) := χ n*(ArithmeticFunction.vonMangoldt n:ℂ)
    ∃ C > (0:ℝ), ∀ {q : ℕ} [NeZero q], 3≤q → ∀ χ : DirichletCharacter ℂ q,
      ∀ {x : ℕ}, 2<x → ∀ {t u : ℝ}, 2≤t → t≤x → t≤u →
      let s := 1+1/log (x:ℝ)
      ‖V χ x s u-V χ 1 s u-((∑ n ∈ Ico 1 x, Λ χ n)+(1/2:ℂ)*Λ χ x)‖ ≤
        C*((x:ℝ)/t*(log ((q*x:ℕ):ℝ))^2)) ∧
  (let zeros (f : ℂ → ℂ) := {p : (Σ z : ℂ,
      Fin (Int.toNat (MeromorphicOn.divisor f Set.univ z))) // p.1≠0}
    let factor (m : ℕ) (z : ℂ) := (1-z)*Complex.exp (-Complex.logTaylor (m+1) (-z))
    ∀ (f : ℂ → ℂ) (r : ℝ), 0≤r → (∃ z, f z≠0) → Differentiable ℂ f →
      (∀ e : ℝ, 0<e → ∃ C > (0:ℝ), ∀ z, ‖f z‖≤exp (C*(1+‖z‖)^(r+e))) →
      ∃ p : Polynomial ℂ, p.degree≤⌊r⌋₊ ∧ ∀ z,
        f z=Complex.exp (p.eval z)*z^(analyticOrderNatAt f 0)*
          ∏' w : zeros f, factor ⌊r⌋₊ (z/w.1.1)) ∧
  (∀ e > (0:ℝ), ∃ c > 0,
      ∀ q [NeZero q] (χ : DirichletCharacter ℂ q), χ^2=1 → χ≠1 →
        ∀ t : ℝ, 1-c*(q:ℝ)^(-e)<t → χ.LFunction t≠0)

def H2 : Prop :=
  ((∃ c > (0:ℝ), ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ≠1 →
      let zero (s : ℂ) := 0<s.re ∧ χ.LFunction s=0
      let exceptional (s : ℂ) := zero s ∧ s.im=0 ∧ 1-s.re≤c/log q
      (∀ s : ℂ, zero s → (χ^2≠1 ∨ s.im≠0) → c/(log q+log (|s.im|+2))≤1-s.re) ∧
      (∀ s t, exceptional s → exceptional t → s=t) ∧
      (∀ s, exceptional s → analyticOrderNatAt χ.LFunction s=1)) ∧
  (let V {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℕ) (s t : ℝ) :=
      (1/(2*Real.pi*Complex.I):ℂ) • (Complex.I • ∫ y in -t..t,
        let z : ℂ := (s:ℂ)+y*Complex.I
        logDeriv χ.LFunction z * (-((x:ℂ)^z/z)))
    let Λ {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) := χ n*(ArithmeticFunction.vonMangoldt n:ℂ)
    ∃ C > (0:ℝ), ∀ {q : ℕ} [NeZero q], 3≤q → ∀ χ : DirichletCharacter ℂ q,
      ∀ {x : ℕ}, 2<x → ∀ {t u : ℝ}, 2≤t → t≤x → t≤u →
      let s := 1+1/log (x:ℝ)
      ‖V χ x s u-V χ 1 s u-((∑ n ∈ Ico 1 x, Λ χ n)+(1/2:ℂ)*Λ χ x)‖ ≤
        C*((x:ℝ)/t*(log ((q*x:ℕ):ℝ))^2)) ∧
  (let zeros (f : ℂ → ℂ) := {p : (Σ z : ℂ,
      Fin (Int.toNat (MeromorphicOn.divisor f Set.univ z))) // p.1≠0}
    let factor (m : ℕ) (z : ℂ) := (1-z)*Complex.exp (-Complex.logTaylor (m+1) (-z))
    ∀ (f : ℂ → ℂ) (r : ℝ), 0≤r → (∃ z, f z≠0) → Differentiable ℂ f →
      (∀ e : ℝ, 0<e → ∃ C > (0:ℝ), ∀ z, ‖f z‖≤exp (C*(1+‖z‖)^(r+e))) →
      ∃ p : Polynomial ℂ, p.degree≤⌊r⌋₊ ∧ ∀ z,
        f z=Complex.exp (p.eval z)*z^(analyticOrderNatAt f 0)*
          ∏' w : zeros f, factor ⌊r⌋₊ (z/w.1.1)) ∧
  (∀ e > (0:ℝ), ∃ c > 0,
      ∀ q [NeZero q] (χ : DirichletCharacter ℂ q), χ^2=1 → χ≠1 →
        ∀ t : ℝ, 1-c*(q:ℝ)^(-e)<t → χ.LFunction t≠0)) →
  ∃ a > (0:ℝ), ∀ A > (0:ℝ), ∃ C > (0:ℝ),
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ {x : ℕ}, 2 ≤ x → (q:ℝ) ≤ (log x)^A →
      ‖∑ n ∈ Icc 1 x, (ArithmeticFunction.vonMangoldt n : ℂ)*χ (n:ZMod q)‖ ≤
        C*((x:ℝ)*exp (-(a*sqrt (log x))))

def H3 : Prop :=
  ((∃ a > (0:ℝ), ∀ A > (0:ℝ), ∃ C > (0:ℝ),
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ {x : ℕ}, 2 ≤ x → (q:ℝ) ≤ (log x)^A →
      ‖∑ n ∈ Icc 1 x, (ArithmeticFunction.vonMangoldt n : ℂ)*χ (n:ZMod q)‖ ≤
        C*((x:ℝ)*exp (-(a*sqrt (log x))))) →
  ∀ t : ℝ, t < 1/2 → ∀ A : ℝ, 1 ≤ A → ∃ C > (0:ℝ), ∀ {X : ℝ}, 3 ≤ X →
    (∑ q ∈ Icc 1 ⌊X^t⌋₊, ⨆ a : (ZMod q)ˣ, ⨆ y : Fin (⌊X⌋₊+1),
      |(∑ n ∈ Icc 1 y.val, if (a:ZMod q)=(n:ZMod q) then ArithmeticFunction.vonMangoldt n else 0) -
        (∑ n ∈ Icc 1 y.val, ArithmeticFunction.vonMangoldt n)/(q.totient:ℝ)|) ≤
      C*(X/(log X)^A)) ∧
  (∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)+Nat.find (σ e b)≤N)

def H4 : Prop :=
  (∃ M K : ℝ, 0<K ∧ ∀ n : ℕ, 2≤n →
    |(∑ p ∈ (Ioc 0 n).filter Nat.Prime, (1:ℝ)/p) - (log (log n)+M)| ≤ K/log n ∧
    ∃ E : ℝ, |E| ≤ K/log n ∧
      (∏ p ∈ (Ioc 0 n).filter Nat.Prime, (1-(1:ℝ)/p)) =
        exp (-eulerMascheroniConstant)*exp E/log n) ∧
  ((66015/100000:ℝ) ≤ ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1) ∧
  (let P (S : BoundingSieve) := S.prodPrimes.primeFactors
  let V S (s : ℝ) := ∏ p ∈ (P S).filter (fun p : ℕ => (p:ℝ)<s), (1-S.nu p)
  let dim S K := ∀ x y : ℝ, 2≤x → x≤y →
    (∏ p ∈ (P S).filter (fun p : ℕ => x≤(p:ℝ) ∧ (p:ℝ)<y), (1-S.nu p)⁻¹)≤log y/log x*(1+K/log x)
  let L : ℕ → ℝ → ℝ := Nat.rec (fun _ => 0) (fun n f s =>
    if n=0 then s⁻¹*(3-min s 3) else s⁻¹*∫ t in
    min (max s (2+(((n+1)%2:ℕ):ℝ))) (2+((n+1:ℕ):ℝ))..(2+((n+1:ℕ):ℝ)), f (t-1))
  let J N s := ∑ n∈Icc 1 N, if n%2=N%2 then L n s else 0
  let R (b : Bool) (S : BoundingSieve) (D : ℝ) := ∑ t∈(P S).powerset,
    (if ((t.prod id:ℕ):ℝ)<D ∧ (∀ p∈t, let U:=t.filter (p≤·);
      U.card%2=(if b then 1 else 0) → ((U.prod id:ℕ):ℝ)*(p:ℝ)^2<D)
      then (-1:ℝ)^t.card else 0)*∏ p∈t,S.nu p
  ∃ C>0, ∀ S K, 2≤K → dim S K → ∀ D z : ℝ, 1<D → 1<z → z≤D →
    (∀ p∈P S,(p:ℝ)<z) → let r := (⌈D⌉₊:ℝ); let s:=log r/log z;
    2≤ s → s^13≤log r → exp 1≤log r → ∀ b,
    let N:=2*(P S).card+(if b then 1 else 2)
    let E:=exp (sqrt K)*(log r)^(-(1/3:ℝ))
    |R b S D-V S z|≤V S z*min (J N s+C*exp (-s)*E) (C*exp (-s)*(1+E)))

theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4.H1 := by
  intro region chars mean products
  have h := chars region
  exact ⟨⟨⟨h,mean.1 h,products.1,products.2.2⟩,products.2.1⟩,mean.2⟩

end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1
