import OMAStatements.S_oeis_a303434

/-!
# A303434. A sector criterion and a family with no angular restriction

For the formulation of Sun's problem by @JeremyDevs, first remove the two
powers of three. If the remainder is s = P(x)+P(y), then

  12s + 1 = (3(x+y) - 1)² + (3(x-y))².

Recovering nonnegative indices ordinarily requires control of the angle.
When s is 52 modulo 625, a representation of the norm by two arbitrary
squares suffices. Remove 25² from the norm, then use the companion's five
rotations to put the point back in the desired sector and residue class.
For every n left over, H2 asks for a single bounded square test after shifts.
-/

namespace Sun303434

private theorem twice_pent (x : ℕ) : 2*((x*(3*x-1)/2 : ℕ):ℤ) = (x:ℤ)*(3*x-1) := by
  by_cases hx : x=0
  · simp [hx]
  have hpos : 1 ≤ 3*x := by omega
  have he : 2 ∣ x*(3*x-1) := by
    by_cases h : x%2=0
    · exact dvd_mul_of_dvd_left (show 2 ∣ x by omega) _
    · exact dvd_mul_of_dvd_right (show 2 ∣ 3*x-1 by omega) _
  calc
    _ = ((2*(x*(3*x-1)/2) : ℕ):ℤ) := by push_cast; rfl
    _ = ((x*(3*x-1) : ℕ):ℤ) := by rw [Nat.mul_div_cancel' he]
    _ = _ := by push_cast [Int.ofNat_sub hpos]; rfl

theorem sector {s : ℕ} (u v : ℤ) (h : 12*(s:ℤ)+1 = u^2 + v^2)
    (hu : u%3=2) (hv : v%3=0) (l : -u-1 ≤ v) (r : v ≤ u+1) :
    ∃ x y : ℕ, s = x*(3*x-1)/2 + y*(3*y-1)/2 := by
  have hp : ¬Even (u^2+v^2) := by rw [← h,Int.even_iff]; omega
  rw [Int.even_add, Int.even_pow' (by decide : 2 ≠ 0), Int.even_pow' (by decide : 2 ≠ 0),
    Int.even_iff, Int.even_iff] at hp
  have crt : IsCoprime (2:ℤ) 3 := ⟨-1,1,by norm_num⟩
  let x := ((u+1+v)/6).toNat
  let y := ((u+1-v)/6).toNat
  have hx : 6*(x:ℤ)=u+1+v := by
    dsimp [x]
    rw [Int.toNat_of_nonneg (by omega)]
    apply Int.mul_ediv_cancel'
    exact crt.mul_dvd (by omega) (by omega)
  have hy : 6*(y:ℤ)=u+1-v := by
    dsimp [y]
    rw [Int.toNat_of_nonneg (by omega)]
    apply Int.mul_ediv_cancel'
    exact crt.mul_dvd (by omega) (by omega)
  have ue : u=3*((x:ℤ)+y)-1 := by omega
  have ve : v=3*((x:ℤ)-y) := by omega
  rw [ue,ve] at h
  refine ⟨x,y,?_⟩
  apply Int.ofNat_inj.mp
  rw [Nat.cast_add]
  nlinarith only [h,twice_pent x,twice_pent y]

theorem build {s x y : ℕ} (hs : s = x*(3*x-1)/2 + y*(3*y-1)/2) :
    ∃ u v : ℤ, 12*(s:ℤ)+1 = u^2+v^2 ∧ u%3=2 ∧ v%3=0 ∧ -u-1≤v ∧ v≤u+1 := by
  have hs' := congrArg (fun k : ℕ => (k:ℤ)) hs
  change (s:ℤ) = ((x*(3*x-1)/2 + y*(3*y-1)/2 : ℕ):ℤ) at hs'
  rw [Nat.cast_add] at hs'
  refine ⟨3*((x:ℤ)+y)-1,3*((x:ℤ)-y),?_,by omega,by omega,by omega,by omega⟩
  nlinarith only [hs', twice_pent x, twice_pent y]

end Sun303434

namespace OMA.R_oeis_a303434_R1
open Sun303434 OMA.S_oeis_a303434

/-- Lift an arbitrary lattice point of norm 1 modulo 3 into a prescribed
sector and residue class while multiplying its norm by 625. -/
def H1 : Prop := ∀ a b : ℤ, (a^2+b^2)%3=1 →
  ∃ u v : ℤ, 625*(a^2+b^2) = u^2+v^2 ∧ u%3=2 ∧ v%3=0 ∧ -u ≤ v ∧ v ≤ u

/-- The remaining shifts. Exclude pure sums of powers and require an
inert prime obstruction for every shift pair in the automatic class.
Outside that class it remains to find one multiple of three whose
complementary square has the correct root and angle. -/
def H2 : Prop := ∀ n : ℕ, 1 < n →
  (∀ i j : ℕ, n ≠ 3^i + 3^j) →
  (∀ i j s : ℕ, n = 3^i + 3^j + s → s%625 = 52 →
    ∃ p ∈ (12*s+1).primeFactors, p%4=3 ∧ ¬Even (padicValNat p (12*s+1))) →
  ∃ i j s v : ℕ, n = 3^i + 3^j + s ∧ s%625 ≠ 52 ∧ v%3=0 ∧
    v^2 ≤ 12*s+1 ∧ IsSquare (12*s+1-v^2) ∧
    Nat.sqrt (12*s+1-v^2) % 3 = 2 ∧ v ≤ Nat.sqrt (12*s+1-v^2) + 1

/-- A square factor can be removed without losing representability. -/
theorem strip {m : ℕ} (hm : m ≠ 0) (h : ∃ a b : ℕ, 625*m = a^2+b^2) :
    ∃ a b : ℕ, m = a^2+b^2 := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hp he
  obtain ⟨pp, pd, _⟩ := Nat.mem_primeFactors.mp hp
  let _ : Fact p.Prime := ⟨pp⟩
  have hp' := Nat.mem_primeFactors.mpr
    ⟨pp, dvd_mul_of_dvd_right pd 625, mul_ne_zero (by decide) hm⟩
  have e := Nat.eq_sq_add_sq_iff.mp h p hp' he
  rw [show 625 = (25:ℕ)^2 by decide, padicValNat.mul (by decide) hm,
    padicValNat.pow, Nat.even_add, Nat.even_mul] at e
  exact e.mp (.inl (by decide))

theorem automatic (turn : H1) {s : ℕ} (hs : s%625=52) :
    (∃ x y : ℕ, s=x*(3*x-1)/2 + y*(3*y-1)/2) ↔
    ∀ p ∈ (12*s+1).primeFactors, p%4=3 → Even (padicValNat p (12*s+1)) := by
  rw [← Nat.eq_sq_add_sq_iff]
  constructor
  · rintro ⟨x,y,h⟩
    obtain ⟨u,v,e,_⟩ := build h
    refine ⟨u.natAbs,v.natAbs,?_⟩
    apply Int.ofNat_inj.mp
    push_cast
    simpa only [Int.natCast_natAbs, sq_abs] using e
  · intro h
    let m := (12*s+1)/625
    have eq : 12*s+1 = 625*m := by dsimp [m]; omega
    rw [eq] at h
    obtain ⟨a,b,ab⟩ := strip (by omega) h
    have e : (m:ℤ)=(a:ℤ)^2+(b:ℤ)^2 := by exact_mod_cast ab
    obtain ⟨u,v,uv,hu,hv,l,r⟩ := turn a b (by rw [← e]; omega)
    apply sector u v _ hu hv (by omega) (by omega)
    rw [← uv, ← e]
    exact_mod_cast eq

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a303434.main := by
  intro turn left n hn
  suffices ∃ i j s x y : ℕ, n=3^i+3^j+s ∧ s=x*(3*x-1)/2+y*(3*y-1)/2 by
    obtain ⟨i,j,s,x,y,e,h⟩ := this
    exact ⟨_,_,⟨x,i,rfl⟩,⟨y,j,rfl⟩,by omega⟩
  by_cases pure : ∀ i j : ℕ, n ≠ 3^i+3^j
  · by_cases bad : ∀ i j s : ℕ, n=3^i+3^j+s → s%625=52 →
        ∃ p ∈ (12*s+1).primeFactors, p%4=3 ∧ ¬Even (padicValNat p (12*s+1))
    · obtain ⟨i,j,s,v,e,_,hv,bd,sqv,root,r⟩ := left n hn pure bad
      refine ⟨i,j,s,?_⟩
      suffices ∃ x y : ℕ, s=x*(3*x-1)/2+y*(3*y-1)/2 by
        obtain ⟨x,y,h⟩ := this
        exact ⟨x,y,e,h⟩
      let u := Nat.sqrt (12*s+1-v^2)
      have us : u^2=12*s+1-v^2 := by
        obtain ⟨w,hw⟩ := sqv
        dsimp [u]
        rw [hw, Nat.sqrt_eq, sq]
      apply sector u v _ (by omega) (by omega) (by omega) (by omega)
      exact_mod_cast (show 12*s+1=u^2+v^2 by omega)
    · push Not at bad
      obtain ⟨i,j,s,e,hs,good⟩ := bad
      obtain ⟨x,y,h⟩ := (automatic turn hs).mpr good
      exact ⟨i,j,s,x,y,e,h⟩
  · push Not at pure
    obtain ⟨i,j,e⟩ := pure
    exact ⟨i,j,0,0,0,by omega,rfl⟩

end OMA.R_oeis_a303434_R1
