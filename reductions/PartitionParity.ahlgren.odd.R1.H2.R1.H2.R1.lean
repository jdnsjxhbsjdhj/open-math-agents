import OMAReductions.R_PartitionParity_ahlgren_odd_R1_H2_R1
/-!
# Square classes of the leading coefficients in the odd progression sieve

Credit: @Genbox

The first potentially odd index has the form a + d * 2^K - 1.
Here a is the order of the sieved partition series, hence a is not 1.
A repeated square class at two nearby exponents of the same parity
would give a bounded nonzero difference of two arbitrarily large squares.
We use this spacing argument to choose K while holding the level fixed.

H1 is the uniform eta quotient and progression projection.
For H2 the expected bound is 2L. A prime outside 2L appearing to odd
order in an odd index can be replaced by infinitely many primes with
the same Hecke data modulo two, giving infinitely many square classes.
-/
open PowerSeries
open scoped Classical
namespace OMA.R_PartitionParity_ahlgren_odd_R1_H2_R1_H2_R1

lemma spacing (q x y : ℕ) (h : x ≠ y) :
    q*x^2 + q*y ≤ q*y^2 ∨ q*y^2 + q*y ≤ q*x^2 := by
  rcases lt_or_gt_of_ne h with h|h
  · left
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  · right
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ (by nlinarith)

lemma escape (a d B N : ℕ) (ha : a ≠ 1) (hd : 0 < d) :
    ∃ K : ℕ, N ≤ K ∧ 1 < a+d*2^K ∧
      ∀ q y : ℕ, q ≤ B → q*y^2 + 1 ≠ a+d*2^K := by
  let C := (a+1)*2^(2*(B+1))
  let M := N+C^2+2
  have huge (i : ℕ) : C^2+2 < a+d*2^(M+2*i) := by
    have hu : M+2*i < 2^(M+2*i) := Nat.lt_two_pow_self
    have hv := Nat.mul_le_mul_right (2^(M+2*i)) hd
    unfold M at *
    omega
  by_contra! h
  have hrep (i : ℕ) : ∃ q y : ℕ, q ≤ B ∧ q*y^2+1=a+d*2^(M+2*i) := by
    apply h
    · unfold M; omega
    · specialize huge i; omega
  choose q y hq hy using hrep
  obtain ⟨i,hi,j,hj,hne,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s:=Finset.range (B+2)) (t:=Finset.range (B+1)) (f:=q) (by simp)
    (fun i _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hq i)))
  have pair : ∃ i j : ℕ, i < j ∧ j ≤ B+1 ∧ q i=q j := by
    simp only [Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · exact ⟨i,j,hlt,by omega,he⟩
    · exact ⟨j,i,hlt,by omega,he.symm⟩
  obtain ⟨i,j,hij,hj,he⟩ := pair
  let r := 2^(j-i)
  have hr : 1 < r := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega)
  have hc : (a+1)*r^2 ≤ C := by
    apply Nat.mul_le_mul_left
    unfold r
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have big : C < q j * y j := by
    have hu := huge j
    rw [← hy j] at hu
    have hp : 1 ≤ q j := by
      by_contra! hz
      simp [show q j = 0 by omega] at hu
    have hm := Nat.mul_le_mul_right (q j*y j^2) hp
    rw [one_mul,show q j * (q j*y j^2) = (q j*y j)^2 by ring] at hm
    by_contra! hle
    have hl := Nat.pow_le_pow_left hle 2
    omega
  have eq : q j * (r*y i)^2 + r^2 + a = q j * y j^2 + 1 + a*r^2 := by
    have hi := hy i
    rw [he] at hi
    have hh : 2^(M+2*j) = 2^(M+2*i)*r^2 := by
      unfold r
      rw [← pow_mul,← pow_add,show M+2*i+(j-i)*2=M+2*j by omega]
    rw [hy j,hh]
    linear_combination r^2*hi
  have hne : r*y i ≠ y j := by
    intro hn
    rw [hn] at eq
    have hzero : ((a:ℤ)-1)*((r:ℤ)^2-1)=0 := by
      zify at eq
      linear_combination -eq
    rcases mul_eq_zero.mp hzero with h1|h1
    · omega
    · nlinarith [show (1:ℤ) < r by omega]
  have h1 : a*r^2+r^2 ≤ C := by simpa [add_mul] using hc
  have h2 : a ≤ a*r^2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hr2 : 1 ≤ r^2 := by exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  rcases spacing (q j) (r*y i) (y j) hne with h|h <;> omega
/-- A single level works for all large exponents in the progression sieve. -/
def H1 : Prop :=
  let pent : PowerSeries (ZMod 2) := PowerSeries.mk fun m =>
    if ∃ k : ℤ, 2 * (m : ℤ) = k * (3 * k - 1) then 1 else 0
  let delta := X * pent ^ 24
  ∀ (r t : ℕ), 0 < t → r < t →
    ∃ L N : ℕ, 0 < L ∧ ∀ K : ℕ, N ≤ K →
      ∃ (k : ℤ) (F : CuspForm (↑(CongruenceSubgroup.Gamma1 L) : Subgroup (GL (Fin 2) ℝ)) k)
        (b : ℕ → ℤ),
        (∀ m : ℕ, (UpperHalfPlane.qExpansion 1 F).coeff m = (b m : ℂ)) ∧
        ∀ M : ℕ, 1 ≤ M → (b (M-1) : ZMod 2) =
          coeff M ((mk fun m => if m % (24*t) = 24*r then
            (Nat.partitionNumber (r+t*(m/(24*t))) : ZMod 2) else 0) *
            (mk fun m => if 24*t ∣ m then coeff (m/(24*t)) delta else 0) ^ (2^K))

/-- At fixed level, forms supported modulo two on finitely many square classes
have a uniform bound on the squarefree parts of their positive odd indices. -/
def H2 : Prop :=
  ∀ L : ℕ, 0 < L → ∃ B : ℕ, ∀ (k : ℤ)
    (F : CuspForm (↑(CongruenceSubgroup.Gamma1 L) : Subgroup (GL (Fin 2) ℝ)) k)
    (b : ℕ → ℤ), (∀ m : ℕ, (UpperHalfPlane.qExpansion 1 F).coeff m = (b m : ℂ)) →
    {q : ℕ | Squarefree q ∧ ∃ y : ℕ, 0 < y ∧ Odd (b (q*y^2))}.Finite →
    ∀ m : ℕ, 0 < m → Odd (b m) → ∃ q y : ℕ, q ≤ B ∧ q*y^2=m

lemma nz_int (z : ℤ) : (z : ZMod 2) ≠ 0 ↔ Odd z := by
  rw [← not_iff_not,not_not,Int.not_odd_iff_even,even_iff_two_dvd,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num

lemma series_escape (P V : PowerSeries (ZMod 2)) (hP : coeff 1 P = 0)
    (hV : constantCoeff V = 0) (B N : ℕ) :
    ∃ K : ℕ, N ≤ K ∧ (P * V^(2^K) = 0 ∨
      ∃ m : ℕ, 0 < m ∧ coeff (m+1) (P * V^(2^K)) ≠ 0 ∧
      ∀ q y : ℕ, q ≤ B → q*y^2 ≠ m) := by
  by_cases hp : P = 0
  · exact ⟨N,le_rfl,Or.inl (by simp [hp])⟩
  by_cases hv : V = 0
  · exact ⟨N,le_rfl,Or.inl (by simp [hv,zero_pow (show 2^N ≠ 0 by positivity)])⟩
  let a := P.order.toNat
  let d := V.order.toNat
  have ha : a ≠ 1 := by
    intro he
    exact (coeff_order hp) (by change coeff a P = 0; rwa [he])
  have heP : P.order = ↑a := (ENat.natCast_toNat (mt order_eq_top.mp hp)).symm
  have heV : V.order = ↑d := (ENat.natCast_toNat (mt order_eq_top.mp hv)).symm
  have hd : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro h
    exact (order_ne_zero_iff_constCoeff_eq_zero.mpr hV) (by rw [heV,h,Nat.cast_zero])
  obtain ⟨K,hK,hm,he⟩ := escape a d B N ha hd
  refine ⟨K,hK,Or.inr ⟨a+d*2^K-1,by omega,?_,?_⟩⟩
  · rw [Nat.sub_add_cancel (by omega)]
    apply (order_eq_nat.mp ?_).1
    rw [order_mul,order_pow,heP,heV,nsmul_eq_mul,mul_comm d]
    push_cast
    rfl
  · intro q y hq hy
    exact he q y hq (by omega)

theorem main : H1 → H2 → OMA.R_PartitionParity_ahlgren_odd_R1_H2_R1.H2 := by
  intro forms bound
  let pent : PowerSeries (ZMod 2) := mk fun m =>
    if ∃ k : ℤ, 2 * (m : ℤ) = k * (3 * k - 1) then 1 else 0
  let delta := X * pent ^ 24
  intro r t ht hr
  obtain ⟨L,N,hL,hforms⟩ := forms r t ht hr
  obtain ⟨B,hB⟩ := bound L hL
  let P : PowerSeries (ZMod 2) := mk fun m => if m % (24*t) = 24*r then
    (Nat.partitionNumber (r+t*(m/(24*t))) : ZMod 2) else 0
  let V : PowerSeries (ZMod 2) := mk fun m =>
    if 24*t ∣ m then coeff (m/(24*t)) delta else 0
  have hp : coeff 1 P = 0 := by
    unfold P
    rw [coeff_mk, Nat.mod_eq_of_lt (by omega : 1 < 24*t), if_neg (by omega)]
  have hv : constantCoeff V = 0 := by
    rw [← coeff_zero_eq_constantCoeff]
    simp [V,delta]
  obtain ⟨K,hK,he⟩ := series_escape P V hp hv B N
  obtain ⟨k,F,b,hF,hb⟩ := hforms K hK
  refine ⟨K,L,k,F,b,hL,hF,hb,?_⟩
  have hc (m : ℕ) : (b m : ZMod 2) = coeff (m+1) (P*V^(2^K)) := hb (m+1) (by omega)
  rintro ⟨m,_,hm⟩ hf
  rcases he with hz|⟨u,hu,ho,hex⟩
  · apply (nz_int _).mpr hm
    rw [hc,hz,map_zero]
  · obtain ⟨q,y,hq,h⟩ := hB k F b hF hf u hu ((nz_int _).mp (by rwa [hc]))
    exact hex q y hq h

end OMA.R_PartitionParity_ahlgren_odd_R1_H2_R1_H2_R1

