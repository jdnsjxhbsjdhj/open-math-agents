import OMAReductions.R_mo_462058_R1_H2_R1

-- Reduction mo-462058.R1.H2.R1.H4.R1 of step mo-462058.R1.H2.R1.H4
-- Credit: @a458312

/-!
# An obstruction at powers of two to changing orientations

GSofer's MathOverflow question 462058, in @thomasharvey94's
orientation step. I checked H1 separately in Lean. In particular
this resolves all finite sets of asymmetric orbits on the axes,
with arbitrary symmetric background. The same holds for a single
row min(x,y)=b whenever choose(max(x,y)+1,b) is odd at each orbit.
Even infinite sets on such a row are settled if sufficiently long
gaps occur arbitrarily far out. The irregular cases remain open.

Write X for places where f differs from g, and Y for places where
g differs from the transpose of f. They are disjoint and symmetric.
For X test an outer point (r,b) attaining both the largest coordinate
and the largest coordinate difference. Likewise test (s,b) for Y.
It suffices to check this locally within the observed triangle.

In the second moment difference, mark one visit to each set. Reversal
and reflection give a factor four. Modulo two the remaining expression
uses three walk kernels. Over the reflected plane a dyadic time is just
four translations. For a nonzero product at the length below, the next
powers of two must be a permutation of 4P,2P,2P, where P = 2^k.
This forces both marked sites to lie at the indicated extremes.
Shortest paths to the reflected images give the two binomial factors.

Source: https://mathoverflow.net/questions/462058
Moment polarization: @chenyangsu in mo-462058.R1.H2.R1.H2.
-/

namespace OMA.R_mo_462058_R1_H2_R1_H4_R1
open OMA.S_mo_462058

/-- Exact, finite, second moment obstruction in a single measurement.
Only the values inside distance n are constrained. -/
def H1 : Prop :=
  ∀ (f g : Vertex → Bool) (r s b n k : ℕ),
    (∀ p : Vertex, p.1+p.2 ≤ n → (f p).toNat + (f p.swap).toNat =
      (g p).toNat + (g p.swap).toNat) →
    b < r → b < s → f (r,b) ≠ g (r,b) → g (s,b) ≠ f (b,s) →
    (∀ p : Vertex, p.1+p.2 ≤ n → f p ≠ g p →
      max p.1 p.2 ≤ r ∧ max p.1 p.2 + b ≤ r + min p.1 p.2) →
    (∀ p : Vertex, p.1+p.2 ≤ n → g p ≠ f p.swap →
      max p.1 p.2 ≤ s ∧ max p.1 p.2 + b ≤ s + min p.1 p.2) →
    ((r+1).choose b : ZMod 2) = 1 → ((s+1).choose b : ZMod 2) = 1 →
    2*(r+s+3-b) < 2^k → 2*n+2*(r+s+3-b)=8*2^k →
    ∃ t : ℤ,
      ((walkSums f (2*n) (0,0)).map (fun x : ℕ => (x:ℤ)^2)).sum -
      ((walkSums g (2*n) (0,0)).map (fun x : ℕ => (x:ℤ)^2)).sum = 8*t+4

/-- Finitely many asymmetric orbits. A candidate pair of extreme
points on the same row with odd multiplicities is always obstructed. -/
def H2 : Prop :=
  ∀ f g : Vertex → Bool,
    (∀ v, (f v).toNat + (f v.swap).toNat = (g v).toNat + (g v.swap).toNat) →
    (∃ u : Vertex, u.2 < u.1 ∧ f u = true ∧ f u.swap = false ∧ g u = true) →
    (∃ v : Vertex, v.2 < v.1 ∧ f v = false ∧ f v.swap = true ∧ g v = false) →
    (∃ w : Vertex, f w ≠ g w) →
    {p : Vertex | f p ≠ f p.swap}.Finite →
    (∀ r s b : ℕ, b < r → b < s → f (r,b) ≠ g (r,b) → g (s,b) ≠ f (b,s) →
      ((r+1).choose b : ZMod 2) = 1 → ((s+1).choose b : ZMod 2) = 1 →
      ∃ p : Vertex, p.1+p.2 ≤ 15*(r+s+3-b) ∧
        ((f p ≠ g p ∧ (r < max p.1 p.2 ∨ r + min p.1 p.2 < max p.1 p.2 + b)) ∨
         (g p ≠ f p.swap ∧ (s < max p.1 p.2 ∨ s + min p.1 p.2 < max p.1 p.2 + b)))) →
    ∃ n, walkSums f (2*n) (0,0) ≠ walkSums g (2*n) (0,0)

/-- Infinitely many asymmetric orbits, with a local obstruction to every
eligible pair. On a single row of odd multiplicities this requires
another asymmetric orbit before the explicit linear cutoff. -/
def H3 : Prop :=
  ∀ f g : Vertex → Bool,
    (∀ v, (f v).toNat + (f v.swap).toNat = (g v).toNat + (g v.swap).toNat) →
    (∃ u : Vertex, u.2 < u.1 ∧ f u = true ∧ f u.swap = false ∧ g u = true) →
    (∃ v : Vertex, v.2 < v.1 ∧ f v = false ∧ f v.swap = true ∧ g v = false) →
    (∃ w : Vertex, f w ≠ g w) →
    {p : Vertex | f p ≠ f p.swap}.Infinite →
    (∀ r s b : ℕ, b < r → b < s → f (r,b) ≠ g (r,b) → g (s,b) ≠ f (b,s) →
      ((r+1).choose b : ZMod 2) = 1 → ((s+1).choose b : ZMod 2) = 1 →
      ∃ p : Vertex, p.1+p.2 ≤ 15*(r+s+3-b) ∧
        ((f p ≠ g p ∧ (r < max p.1 p.2 ∨ r + min p.1 p.2 < max p.1 p.2 + b)) ∨
         (g p ≠ f p.swap ∧ (s < max p.1 p.2 ∨ s + min p.1 p.2 < max p.1 p.2 + b)))) →
    ∃ n, walkSums f (2*n) (0,0) ≠ walkSums g (2*n) (0,0)

/-- A candidate pair forces an extra discrepancy at a quantitatively
bounded distance. This uses only the second moments up to that bound. -/
theorem obstruction (test : H1) (f g : Vertex → Bool)
    (fold : ∀ p : Vertex, (f p).toNat + (f p.swap).toNat =
      (g p).toNat + (g p.swap).toNat)
    (r s b : ℕ) (hr : b<r) (hs : b < s)
    (hx : f (r,b) ≠ g (r,b)) (hy : g (s,b) ≠ f (b,s))
    (hu : ((r+1).choose b : ZMod 2) = 1) (hv : ((s+1).choose b : ZMod 2) = 1)
    (obs : ∀ n ≤ 15*(r+s+3-b),
      ((walkSums f (2*n) (0,0)).map (fun x : ℕ => (x:ℤ)^2)).sum =
      ((walkSums g (2*n) (0,0)).map (fun x : ℕ => (x:ℤ)^2)).sum) :
    ∃ p : Vertex, p.1+p.2 ≤ 15*(r+s+3-b) ∧
        ((f p ≠ g p ∧ (r < max p.1 p.2 ∨ r + min p.1 p.2 < max p.1 p.2 + b)) ∨
         (g p ≠ f p.swap ∧ (s < max p.1 p.2 ∨ s + min p.1 p.2 < max p.1 p.2 + b))) := by
  by_contra hn
  let D := 2*(r+s+3-b)
  let k := Nat.log 2 D + 1
  let n := 4*2^k-(r+s+3-b)
  have hd : D ≠ 0 := by unfold D;omega
  have high : D < 2^k := Nat.lt_pow_succ_log_self (by decide : 1 < 2) D
  have low : 2^k ≤ 2*D := by
    unfold k
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 hd
    omega
  have en : 2*n+2*(r+s+3-b)=8*2^k := by unfold n;unfold D at high;omega
  have hbound : n ≤ 15*(r+s+3-b) := by unfold D at low;omega
  have fx (p : Vertex) (hp : p.1+p.2 ≤ n) (h : f p ≠ g p) :
      max p.1 p.2 ≤ r ∧ max p.1 p.2+b ≤ r + min p.1 p.2 := by
    by_contra! h'
    exact hn ⟨p,hp.trans hbound,Or.inl ⟨h,by omega⟩⟩
  have gy (p : Vertex) (hp : p.1+p.2 ≤ n) (h : g p ≠ f p.swap) :
      max p.1 p.2 ≤ s ∧ max p.1 p.2+b ≤ s + min p.1 p.2 := by
    by_contra! h'
    exact hn ⟨p,hp.trans hbound,Or.inr ⟨h,by omega⟩⟩
  obtain ⟨t,ht⟩ := test f g r s b n k (fun p _ => fold p) hr hs hx hy fx gy hu hv high en
  rw [obs n hbound,sub_self] at ht
  omega

lemma last_orbit (P : Vertex → Prop) (b R : ℕ)
    (existsP : ∃ v : Vertex, max v.1 v.2 ≤ R ∧ P v)
    (h : ∀ v : Vertex, v.1+v.2 ≤ 30*R+45 → P v →
      P v.swap ∧ max v.1 v.2 ≤ R ∧ min v.1 v.2=b ∧ b < max v.1 v.2 ∧
        (((max v.1 v.2)+1).choose b : ZMod 2) = 1) :
    ∃ r : ℕ, b<r ∧ r ≤ R ∧ P (r,b) ∧ ((r+1).choose b : ZMod 2) = 1 ∧
      ∀ p : Vertex, p.1+p.2 ≤ 30*R+45 → P p →
        max p.1 p.2 ≤ r ∧ max p.1 p.2+b ≤ r + min p.1 p.2 := by
  classical
  let S := (Finset.Iic (R,R)).filter P
  have smem (v : Vertex) (hv : max v.1 v.2 ≤ R) (hp : P v) : v ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (max_le_iff.mp hv),hp⟩
  obtain ⟨v,hv,hp⟩ := existsP
  obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image S (fun u => max u.1 u.2)
    ⟨v,smem v hv hp⟩
  have hle : z.1 ≤ R ∧ z.2 ≤ R := Finset.mem_Iic.mp (Finset.mem_filter.mp hz).1
  have hz' : P z := (Finset.mem_filter.mp hz).2
  obtain ⟨hh,lt,mn,le,hodd⟩ := h z (by omega) hz'
  refine ⟨_,le,lt,?_,hodd,?_⟩
  · have eq : (max z.1 z.2,b) = z ∨ (max z.1 z.2,b) = z.swap := by
      by_cases a : z.2 ≤ z.1
      · exact Or.inl (Prod.ext (by dsimp;omega) (by dsimp;omega))
      exact Or.inr (Prod.ext (by dsimp;omega) (by dsimp;omega))
    rcases eq with e|e
    · exact e.symm ▸ hz'
    · exact e.symm ▸ hh
  intro p h₁ h₂
  obtain ⟨_,hr,he,_⟩ := h p h₁ h₂
  have := hmax p (smem p hr h₂)
  exact ⟨this,by omega⟩

lemma orientations (f g : Vertex → Bool)
    (fold : ∀ p : Vertex, (f p).toNat + (f p.swap).toNat =
      (g p).toNat + (g p.swap).toNat) (p : Vertex) :
    (f p ≠ g p → f p ≠ f p.swap ∧ f p.swap ≠ g p.swap) ∧
    (g p ≠ f p.swap → f p ≠ f p.swap ∧ g p.swap ≠ f p) := by
  have hh := fold p
  cases h₁ : f p <;> cases h₂ : g p <;> cases h₃ : f p.swap <;>
    cases h₄ : g p.swap <;> simp_all

/-- Rigidity on a single row up to an explicit linear cutoff. The symmetric
part of f is completely arbitrary. The asymmetric positions after the
cutoff are likewise unrestricted. -/
theorem one_row (test : H1) (f g : Vertex → Bool) (R b : ℕ)
    (fold : ∀ p : Vertex, (f p).toNat + (f p.swap).toNat =
      (g p).toNat + (g p.swap).toNat)
    (row : ∀ p : Vertex, p.1+p.2 ≤ 30*R+45 → f p ≠ f p.swap →
      max p.1 p.2 ≤ R ∧ min p.1 p.2=b ∧
        (((max p.1 p.2)+1).choose b : ZMod 2) = 1)
    (obs : ∀ n ≤ 30*R+45,
      ((walkSums f (2*n) (0,0)).map (fun x : ℕ => (x:ℤ)^2)).sum =
      ((walkSums g (2*n) (0,0)).map (fun x : ℕ => (x:ℤ)^2)).sum) :
    (∀ p : Vertex, max p.1 p.2 ≤ R → f p=g p) ∨
    (∀ p : Vertex, max p.1 p.2 ≤ R → g p=f p.swap) := by
  by_contra! bad
  have aux (p : Vertex) (h : p.1+p.2 ≤ 30*R+45) (hp : f p ≠ f p.swap) :
      max p.1 p.2 ≤ R ∧ min p.1 p.2=b ∧ b < max p.1 p.2 ∧
        (((max p.1 p.2)+1).choose b : ZMod 2) = 1 := by
    obtain ⟨h₁,h₂,h₃⟩ := row p h hp
    have e : p.1 ≠ p.2 := fun eq => hp (congrArg f (Prod.ext eq eq.symm))
    exact ⟨h₁,h₂,by omega,h₃⟩
  obtain ⟨r,hr,hR,hx,hu,hX⟩ := last_orbit (fun p => f p ≠ g p) b R bad.1 (by
    intro p h hp
    obtain ⟨a,c⟩ := (orientations f g fold p).1 hp
    exact ⟨c,aux p h a⟩)
  obtain ⟨s,hs,hS,hy,hv,hY⟩ := last_orbit (fun p => g p ≠ f p.swap) b R bad.2 (by
    intro p h hp
    obtain ⟨a,c⟩ := (orientations f g fold p).2 hp
    exact ⟨c,aux p h a⟩)
  obtain ⟨p,hp,cases⟩ := obstruction test f g fold r s b hr hs hx hy hu hv
    (fun n hn => obs n (by omega))
  rcases cases with ⟨u,v⟩|⟨u,v⟩
  · have := hX p (by omega) u;omega
  · have := hY p (by omega) u;omega

theorem main : H1 → H2 → H3 → OMA.R_mo_462058_R1_H2_R1.H4 := by
  intro test finite unbounded f g fold hp hm hw
  by_contra! obs
  have bad : (∀ r s b : ℕ, b < r → b < s → f (r,b) ≠ g (r,b) → g (s,b) ≠ f (b,s) →
      ((r+1).choose b : ZMod 2) = 1 → ((s+1).choose b : ZMod 2) = 1 →
      ∃ p : Vertex, p.1+p.2 ≤ 15*(r+s+3-b) ∧
        ((f p ≠ g p ∧ (r < max p.1 p.2 ∨ r + min p.1 p.2 < max p.1 p.2 + b)) ∨
         (g p ≠ f p.swap ∧ (s < max p.1 p.2 ∨ s + min p.1 p.2 < max p.1 p.2 + b)))) := by
    intro r s b hr hs hx hy hu hv
    exact obstruction test f g fold r s b hr hs hx hy hu hv (fun n _ => by rw [obs n])
  have result : ∃ n, walkSums f (2*n) (0,0) ≠ walkSums g (2*n) (0,0) := by
    by_cases h : {p : Vertex | f p ≠ f p.swap}.Finite
    · exact finite f g fold hp hm hw h bad
    exact unbounded f g fold hp hm hw h bad
  exact result.elim fun n hn => hn (obs n)

end OMA.R_mo_462058_R1_H2_R1_H4_R1
