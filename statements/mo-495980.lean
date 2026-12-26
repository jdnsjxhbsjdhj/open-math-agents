import Mathlib

/-!
# A CM counterexample to simultaneous vanishing of oldform periods

Source: https://mathoverflow.net/questions/495980
Formalization: @manolosake

For a split prime p, a root ρ of T²+T+1 modulo p selects the prime
ideal (p,ω−ρ) in the Eisenstein integers. Use its primary generator ϖ and
the curve y²=x³+ϖ²/4. Cubic reciprocity writes the coefficients of its Hecke
theta series as α times the inverse cubic residue symbol (α/ϖ)₃. Each ideal
coprime to 3ϖ has a unique generator α=m+nω congruent to 1 modulo 3.
The primitive divides each Fourier coefficient by 2πi times its index.
The associated level 27p comes from the modulus 3ϖ and discriminant −3.

The statement expresses a negative answer to the universal question: there
is a split prime, a choice of prime above it and an actual Γ₁(27p) matrix
for which all integer dilations have a nonzero radial integral. The
substitution in the integral contributes the nonzero scalar p^(-k).
-/
noncomputable section
open Filter
open scoped Topology
namespace OMA.S_mo_495980

def omegaCM : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
/-- Inverse cubic residue character at the prime with ω reducing to ρ. -/
def cubicChar (p : ℕ) (ρ s : ℤ) : ℂ :=
  let t := s^((p-1)/3)%(p:ℤ)
  if s%(p:ℤ)=0 then 0 else if t=1 then 1
  else if t=ρ%(p:ℤ) then omegaCM^2 else omegaCM

def normIndex (v : ℤ × ℤ) : ℤ := v.1^2-v.1*v.2+v.2^2
def primaryCoefficient (p : ℕ) (ρ : ℤ) (v : ℤ × ℤ) : ℂ :=
  if v.1%3=1 ∧ v.2%3=0 then
    ((v.1:ℂ)+(v.2:ℂ)*omegaCM)*cubicChar p ρ (v.1+ρ*v.2)
  else 0
def primitive (p : ℕ) (ρ : ℤ) (z : ℂ) : ℂ :=
  ∑' v : ℤ × ℤ, primaryCoefficient p ρ v *
    Complex.exp (2*Real.pi*Complex.I*(normIndex v:ℂ)*z) /
    (2*Real.pi*Complex.I*(normIndex v:ℂ))
def radial (p : ℕ) (ρ : ℤ) (r : ℚ) (y : ℝ) : ℂ :=
  primitive p ρ ((r:ℂ)+Complex.I*(y:ℂ))
def inGammaOne (N a b c d : ℤ) : Prop :=
  a*d-b*c=1 ∧ a%N=1 ∧ c%N=0 ∧ d%N=1
def oldPeriod (p : ℕ) (ρ : ℤ) (r : ℚ) (k : ℤ) (y : ℝ) : ℂ :=
  (radial p ρ ((p:ℚ)^k*r) y-radial p ρ 0 y)/(p:ℂ)^k

/-! Arithmetic of the level-189 modular-symbol certificate used in the reduction. -/
def cusp : ℚ := 703/1700
def boundary (P : ℚ → ℂ) : Prop :=
  ∀ r : ℚ, Tendsto (radial 7 4 r) (𝓝[>] (0:ℝ)) (𝓝 (P r))
def invariant (P : ℚ → ℂ) : Prop :=
  (∀ (r : ℚ) (m : ℤ), P (r+m)=P r) ∧
  ∀ (r : ℚ) (m : ℤ), 1+189*(m:ℚ)*r≠0 → P (r/(1+189*(m:ℚ)*r))=P r
def finitePeriods (P : ℚ → ℂ) : Prop :=
  (∀ n : ℕ, n<16 → P ((7:ℚ)^n*cusp)≠P 0) ∧
  (∀ n : ℕ, n<10 → P (cusp/(7:ℚ)^n)≠P 0)

/-- Eisenstein integers in the basis 1,ω, with ω²+ω+1=0. -/
abbrev EisensteinPair := ℤ × ℤ
def zeroE : EisensteinPair := (0,0)
def addE (x y : EisensteinPair) : EisensteinPair := (x.1+y.1,x.2+y.2)
def negE (x : EisensteinPair) : EisensteinPair := (-x.1,-x.2)
def subE (x y : EisensteinPair) : EisensteinPair := addE x (negE y)
def mulE (x y : EisensteinPair) : EisensteinPair := (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1-x.2*y.2)
def valueE (x : EisensteinPair) : ℂ := (x.1:ℂ)+(x.2:ℂ)*omegaCM
def chiE (s : ℤ) : EisensteinPair :=
  if s%7=1 ∨ s%7=6 then (1,0) else if s%7=3 ∨ s%7=4 then (0,1)
  else if s%7=2 ∨ s%7=5 then (-1,-1) else zeroE

/-- Inverses of the units of the two prime-power residue rings. -/
def inverse27 : Array ℤ := #[0, 1, 14, 0, 7, 11, 0, 4, 17, 0, 19, 5, 0, 25, 2, 0, 22, 8, 0, 10, 23, 0, 16, 20, 0, 13, 26]
def inverse7 : Array ℤ := #[0, 1, 4, 5, 2, 3, 6]

/-- Coordinates on the projective line modulo a prime power. A primitive
bottom row lies either in the chart with unit d or the chart with unit c. -/
def localIndex (q p : ℤ) (inverses : Array ℤ) (c d : ℤ) : ℕ :=
  if d%p ≠ 0 then ((c*inverses[(d%q).toNat]! % q).toNat)
  else (q + (d*inverses[(c%q).toNat]! % q)/p).toNat

/-- CRT identifies the 288 cosets with the 36 by 8 pairs of local coordinates.
The nonzero coordinate modulo seven gives the character multiplier. -/
def symbol (tab : Array EisensteinPair) (c d : ℤ) : EisensteinPair :=
  let i := 8*localIndex 27 3 inverse27 c d + localIndex 7 7 inverse7 c d
  mulE (chiE (if d%7=0 then c else d)) (tab[i]?.getD zeroE)


/-- Consecutive continued-fraction convergents give unimodular edges. After
the first division each positive denominator strictly decreases, and any pair of steps at least halves it.
Twice the binary logarithm plus three covers the initial and final divisions. -/
def windAux (tab : Array EisensteinPair) : ℕ → ℤ → ℤ → ℤ → ℤ → ℤ → EisensteinPair
  | 0, _, _, _, _, _ => zeroE
  | fuel+1, a, d, prev, now, sign =>
    if d=0 then zeroE else
      let next := (a/d)*now+prev
      addE (symbol tab next (sign*now))
        (windAux tab fuel d (a%d) now next (-sign))

def wind (tab : Array EisensteinPair) (r : ℚ) : EisensteinPair := windAux tab (2*r.den.log2+3) r.num r.den 1 0 (-1)
def endpoint (tab : Array EisensteinPair) (a d : ℤ) : EisensteinPair :=
  if d=0 then zeroE else wind tab ((a:ℚ)/(d:ℚ))

def heckeSum (tab : Array EisensteinPair) (p : ℕ) (g : ℤ × ℤ × ℤ × ℤ) : EisensteinPair :=
  let (a,b,c,d) := g
  let finite := ((List.range p).map fun j =>
    subE (endpoint tab (a+j*c) (p*c)) (endpoint tab (b+j*d) (p*d))).foldr addE zeroE
  if p=2 then addE finite (mulE (chiE p) (subE (endpoint tab (p*a) c) (endpoint tab (p*b) d)))
  else finite

def cosetIndex (g : ℤ × ℤ × ℤ × ℤ) : ℕ :=
  let (_,_,c,d) := g
  8*localIndex 27 3 inverse27 c d + localIndex 7 7 inverse7 c d

/-- Independent T₂ rows after the two Manin relations have been imposed.
U₃ and U₇ each add two rows. Integer elimination gives successive
dimensions 48, 6, 4 and 2 before the cusp normalizations. -/
def heckeTwoRows : List ℕ := [0, 16, 20, 28, 31, 33, 41, 49, 63, 66, 82, 86, 95, 107, 117, 127, 128, 132, 148, 159, 165, 173, 186, 191, 198, 221, 231, 239, 241, 243, 246, 247, 252, 260, 261, 264, 267, 269, 271, 273, 274, 282]

def rowOK (tab : Array EisensteinPair) (g : ℤ × ℤ × ℤ × ℤ) : Bool :=
  let (a,b,c,d) := g
  let s := symbol tab c d
  let i := cosetIndex g
  a*d-b*c == 1 && addE s (symbol tab d (-c)) == zeroE &&
    addE s (addE (symbol tab d (-c-d)) (symbol tab (-c-d) c)) == zeroE &&
    (!(heckeTwoRows.contains i) || heckeSum tab 2 g == zeroE) &&
    (!(i == 0 || i == 252) ||
      (heckeSum tab 3 g == zeroE && heckeSum tab 7 g == mulE (1,3) s))

/-- The blocks must cover the projective line exactly once in CRT order. -/
def normalizedSymbol (tab : Array EisensteinPair) (blocks : List (List (ℤ × ℤ × ℤ × ℤ))) : Prop :=
  tab.size=288 ∧ (blocks.flatten.map cosetIndex) = List.range 288 ∧
  (blocks.all fun block => block.all (rowOK tab))=true ∧
  wind tab 0=(1,0) ∧ wind tab (1/3)=(0,1)

def comparisons (tab : Array EisensteinPair) : Prop :=
  (∀ n : ℕ, n<16 → subE (wind tab ((7:ℚ)^n*cusp)) (wind tab 0) ≠ zeroE) ∧
  (∀ n : ℕ, n<10 → subE (wind tab (cusp/(7:ℚ)^n)) (wind tab 0) ≠ zeroE)


/-- Negative answer to simultaneous vanishing for the stated family of CM newforms. -/
theorem main : ∃ (p : ℕ) (ρ a b c d : ℤ),
    Nat.Prime p ∧ p%3=1 ∧ (ρ^2+ρ+1)%(p:ℤ)=0 ∧
    inGammaOne (27*p) a b c d ∧ d≠0 ∧
    ∀ k : ℤ, ∃ z : ℂ, z≠0 ∧
      Tendsto (oldPeriod p ρ ((b:ℚ)/(d:ℚ)) k) (𝓝[>] (0:ℝ)) (𝓝 z) := by
  sorry
end OMA.S_mo_495980
