import OMAReductions.R_mo_297054_R1_H2_R1_H2_R1_H2_R1

-- Reduction of mo-297054.R1.H2.R1.H2.R1.H2.R1.H3. Credit: @wanghaozong88.
-- In a fixed degree an active composition witnesses each nonzero power
-- coefficient. The companion proofs settle arbitrary singleton-plus-one
-- spectra and the six-term disk estimate outside a compact mass and phase
-- region. A longer remaining spectrum has at least two non-singleton lengths.

namespace OMA.R_mo_297054_R1_H2_R1_H2_R1_H2_R1_H3_R1
open Finset

theorem cutoff (q : ℕ → ℂ) (n d : ℕ) (hd : d ≤ n)
    (hs : ∀ l : List ℕ, l.sum=n → (∀ j ∈ l, 0<j ∧ q j ≠ 0) → l.length ≤ d) :
    let Q : PowerSeries ℂ := PowerSeries.mk (fun j => if j=0 then 0 else q j)
    PowerSeries.coeff n (∑ k ∈ Finset.range (n+1), PowerSeries.C ((-2:ℂ)^k / k.factorial) * Q^k) = PowerSeries.coeff n (∑ k ∈ Finset.range (d+1), PowerSeries.C ((-2:ℂ)^k / k.factorial) * Q^k) := by
  intro Q
  have witness (k j : ℕ) (h : PowerSeries.coeff j (Q^k) ≠ 0) :
      ∃ l : List ℕ, l.sum=j ∧ l.length=k ∧ ∀ a ∈ l, 0<a ∧ q a ≠ 0 := by
    induction k generalizing j with
    | zero =>
      have hz : j=0 := by by_contra hz; simp [PowerSeries.coeff_one,hz] at h
      exact ⟨[],by simp [hz],by simp,by simp⟩
    | succ k ih =>
      rw [pow_succ,KrzyzReduction.coeff_product] at h
      obtain ⟨i,hi,hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hm
      have hle := Finset.mem_range.mp hi
      change (PowerSeries.coeff (j-i) (PowerSeries.mk (fun v => if v=0 then 0 else q v))) ≠ 0 at hb
      rw [PowerSeries.coeff_mk] at hb
      have hn : j-i ≠ 0 := by intro hz; simp [hz] at hb
      rw [if_neg hn] at hb
      obtain ⟨l,hl,hk,ha⟩ := ih i ha
      refine ⟨(j-i)::l,by simp [hl,Nat.sub_add_cancel (by omega : i ≤ j)],by simp [hk],?_⟩
      intro a ham
      rcases List.mem_cons.mp ham with rfl|ham
      · exact ⟨by omega,hb⟩
      · exact ha _ ham
  have stable (k : ℕ) (hk : d ≤ k) : PowerSeries.coeff n (∑ k ∈ Finset.range (k+1), PowerSeries.C ((-2:ℂ)^k / k.factorial) * Q^k) = PowerSeries.coeff n (∑ k ∈ Finset.range (d+1), PowerSeries.C ((-2:ℂ)^k / k.factorial) * Q^k) := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have hz : PowerSeries.coeff n (Q^(k+1)) = 0 := by
        by_contra hh
        obtain ⟨l,hl,hk',hm⟩ := witness (k+1) n hh
        have hu := hs l hl hm
        omega
      rw [Finset.sum_range_succ, map_add, PowerSeries.coeff_C_mul, hz, mul_zero, add_zero]
      exact ih
  exact stable n hd

def H1 : Prop :=
  ∀ n m : ℕ, 6 ≤ n → m ≤ 2*n+1 →
  ∀ (w : Fin m → ℝ) (u : Fin m → ℂ), (∀ i, 0 ≤ w i) → (∀ i, ‖u i‖=1) →
    let t := ∑ i, w i
    let q (k : ℕ) : ℂ := ∑ i, (w i:ℂ)*u i^k
    let Q : PowerSeries ℂ := PowerSeries.mk (fun j => if j=0 then 0 else q j)
    Real.exp (t-1) < t*(1+2*t)^(n-1) → ∀ d : ℕ, 6 ≤ d → d ≤ n →
    (∀ l : List ℕ, l.sum=n → (∀ j ∈ l, 0<j ∧ q j ≠ 0) → l.length=1 ∨ l.length=d) →
    Real.exp (-t)*‖PowerSeries.coeff n (∑ k ∈ Finset.range (d+1), PowerSeries.C ((-2:ℂ)^k / k.factorial) * Q^k)‖ ≤ 2/Real.exp 1

def H2 : Prop :=
  ∀ n m : ℕ, 6 ≤ n → m ≤ 2*n+1 →
  ∀ (w : Fin m → ℝ) (u : Fin m → ℂ), (∀ i, 0 ≤ w i) → (∀ i, ‖u i‖=1) →
    let t := ∑ i, w i
    let q (k : ℕ) : ℂ := ∑ i, (w i:ℂ)*u i^k
    let Q : PowerSeries ℂ := PowerSeries.mk (fun j => if j=0 then 0 else q j)
    let a (k : ℕ) := PowerSeries.coeff n (Q^(k+1))/(t:ℂ)^(k+1)
    let F := ∑ k ∈ Finset.range 6, ((t:ℂ)*(-2*(t:ℂ))^k/((k+1).factorial:ℂ))*a k
    Real.exp (t-1) < t*(1+2*t)^(n-1) →
    (∀ l : List ℕ, l.sum=n → (∀ j ∈ l, 0<j ∧ q j ≠ 0) → l.length ≤ 6) →
    (t ≤ 23/20 ∨ 17/12 ≤ t ∨ (∀ c : ℂ, ‖c‖=1 → (‖F‖:ℂ)=c*F →
      -9/100 ≤ (c*a 1).re ∨ -4/25 ≤ (c*a 2).re ∨ -7/50 ≤ (c*a 3).re ∨ -1/16 ≤ (c*a 4).re)) →
    Real.exp (-t)*‖PowerSeries.coeff n (∑ k ∈ Finset.range (6+1), PowerSeries.C ((-2:ℂ)^k / k.factorial) * Q^k)‖ ≤ 2/Real.exp 1

def H3 : Prop :=
  ∀ n m : ℕ, 6 ≤ n → m ≤ 2*n+1 →
  ∀ (w : Fin m → ℝ) (u : Fin m → ℂ), (∀ i, 0 ≤ w i) → (∀ i, ‖u i‖=1) →
    let t := ∑ i, w i
    let q (k : ℕ) : ℂ := ∑ i, (w i:ℂ)*u i^k
    let Q : PowerSeries ℂ := PowerSeries.mk (fun j => if j=0 then 0 else q j)
    let a (k : ℕ) := PowerSeries.coeff n (Q^(k+1))/(t:ℂ)^(k+1)
    let F := ∑ k ∈ Finset.range 6, ((t:ℂ)*(-2*(t:ℂ))^k/((k+1).factorial:ℂ))*a k
    Real.exp (t-1) < t*(1+2*t)^(n-1) →
    (∀ l : List ℕ, l.sum=n → (∀ j ∈ l, 0<j ∧ q j ≠ 0) → l.length ≤ 6) →
    23/20<t → t<17/12 →
    (∃ l : List ℕ, l.sum=n ∧ (∀ j ∈ l, 0<j ∧ q j ≠ 0) ∧ l.length=6) →
    (∃ c : ℂ, ‖c‖=1 ∧ (‖F‖:ℂ)=c*F ∧ (c*a 1).re < -9/100 ∧ (c*a 2).re < -4/25 ∧
      (c*a 3).re < -7/50 ∧ (c*a 4).re < -1/16) →
    Real.exp (-t)*‖PowerSeries.coeff n (∑ k ∈ Finset.range (6+1), PowerSeries.C ((-2:ℂ)^k / k.factorial) * Q^k)‖ ≤ 2/Real.exp 1

def H4 : Prop :=
  ∀ n m : ℕ, 6 ≤ n → m ≤ 2*n+1 →
  ∀ (w : Fin m → ℝ) (u : Fin m → ℂ), (∀ i, 0 ≤ w i) → (∀ i, ‖u i‖=1) →
    let t := ∑ i, w i
    let q (k : ℕ) : ℂ := ∑ i, (w i:ℂ)*u i^k
    let Q : PowerSeries ℂ := PowerSeries.mk (fun j => if j=0 then 0 else q j)
    Real.exp (t-1) < t*(1+2*t)^(n-1) →
    (∃ l s : List ℕ, l.sum=n ∧ (∀ j ∈ l, 0<j ∧ q j ≠ 0) ∧ 7 ≤ l.length ∧
      s.sum=n ∧ (∀ j ∈ s, 0<j ∧ q j ≠ 0) ∧ 2 ≤ s.length ∧ s.length ≠ l.length) →
    Real.exp (-t)*‖PowerSeries.coeff n (∑ k ∈ Finset.range (n+1), PowerSeries.C ((-2:ℂ)^k / k.factorial) * Q^k)‖ ≤ 2/Real.exp 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_297054_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro two regular compact higher n m hn hm w u hw hu t q hmass hex
  let Q : PowerSeries ℂ := PowerSeries.mk (fun j => if j=0 then 0 else q j)
  let a (k : ℕ) := PowerSeries.coeff n (Q^(k+1))/(t:ℂ)^(k+1)
  let F := ∑ k ∈ Finset.range 6, ((t:ℂ)*(-2*(t:ℂ))^k/((k+1).factorial:ℂ))*a k
  by_cases h6 : ∀ l : List ℕ, l.sum=n → (∀ j ∈ l, 0<j ∧ q j ≠ 0) → l.length ≤ 6
  · rw [cutoff q n 6 hn h6]
    by_cases hgood : t ≤ 23/20 ∨ 17/12 ≤ t ∨ (∀ c : ℂ, ‖c‖=1 → (‖F‖:ℂ)=c*F →
      -9/100 ≤ (c*a 1).re ∨ -4/25 ≤ (c*a 2).re ∨ -7/50 ≤ (c*a 3).re ∨ -1/16 ≤ (c*a 4).re)
    · exact regular n m hn hm w u hw hu hmass h6 hgood
    · push Not at hgood
      obtain ⟨hlo,hhi,bad⟩ := hgood
      obtain ⟨l,hl,ha,hd⟩ := hex
      have hupp := h6 l hl ha
      exact compact n m hn hm w u hw hu hmass h6 hlo hhi ⟨l,hl,ha,by omega⟩ bad
  · push Not at h6
    obtain ⟨l,hl,ha,hlarge⟩ := h6
    by_cases htwo : ∀ s : List ℕ, s.sum=n → (∀ j ∈ s, 0<j ∧ q j ≠ 0) →
        s.length=1 ∨ s.length=l.length
    · have upper (s : List ℕ) (hp : ∀ j ∈ s, 0<j) : s.length ≤ s.sum := by
        induction s with
        | nil => simp
        | cons j s ih =>
          have hj := hp j (by simp)
          have hs := ih (fun i hi => hp i (by simp [hi]))
          simp only [List.length_cons,List.sum_cons]
          omega
      have hd : l.length ≤ n := (upper l (fun j hj => (ha j hj).1)).trans_eq hl
      rw [cutoff q n l.length hd (fun s hs he => by have := htwo s hs he; omega)]
      exact two n m hn hm w u hw hu hmass l.length (by omega) hd htwo
    · push Not at htwo
      obtain ⟨s,hs,ha',hone,hne⟩ := htwo
      have hpos : s.length ≠ 0 := by
        rintro he
        have hem := List.length_eq_zero_iff.mp he
        simp [hem] at hs
        omega
      exact higher n m hn hm w u hw hu hmass ⟨l,s,hl,ha,by omega,hs,ha',by omega,hne⟩

end OMA.R_mo_297054_R1_H2_R1_H2_R1_H2_R1_H3_R1
