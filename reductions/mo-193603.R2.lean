import OMAStatements.S_mo_193603
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.PrimeSquareOrbits
open Function
open scoped Classical


theorem cost_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : (fun n : ℕ => n.factorization.sum (fun p e => e*p^2)) (a*b) = (fun n : ℕ => n.factorization.sum (fun p e => e*p^2)) a + (fun n : ℕ => n.factorization.sum (fun p e => e*p^2)) b := by
  change (a*b).factorization.sum _ = _
  rw [Nat.factorization_mul ha.ne' hb.ne']
  apply Finsupp.sum_add_index' <;> simp [Nat.add_mul]

theorem cost_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) : (fun n : ℕ => n.factorization.sum (fun p e => e*p^2)) (p^e) = e*p^2 := by
  change (p^e).factorization.sum _ = _
  rw [hp.factorization_pow, Finsupp.sum_single_index]
  simp

theorem step_cost_square {x m : ℕ} (h : (fun n : ℕ => n.factorization.sum (fun p e => e*p^2)) x = m^2) : (let C := (fun n : ℕ => n.factorization.sum (fun p e => e*p^2)); fun n : ℕ => if IsSquare (C n) then Nat.sqrt (C n) else C n) x = m := by
  change (if IsSquare ((fun n : ℕ => n.factorization.sum (fun p e => e*p^2)) x) then Nat.sqrt ((fun n : ℕ => n.factorization.sum (fun p e => e*p^2)) x) else (fun n : ℕ => n.factorization.sum (fun p e => e*p^2)) x) = _
  rw [h, if_pos (IsSquare.sq m), Nat.sqrt_eq']

section
variable {C A : ℕ → ℕ} (laws : (∀ {x y : ℕ}, 0 < x → 0 < y → C (x*y) = C x+C y) ∧
    (∀ {p : ℕ}, p.Prime → ∀ e : ℕ, C (p^e) = e*p^2) ∧
    (∀ {x m : ℕ}, C x=m^2 → A x=m))
include laws


theorem geometric_step {p : ℕ} (hp : p.Prime) (s : ℕ) : A (p^(s^2)) = p*s := by
  apply laws.2.2
  rw [laws.2.1 hp]
  ring

theorem larger_ancestor (m : ℕ) (hm : 4 ≤ m) : ∃ v : ℕ, m < v ∧ A v = m := by
  by_cases even : m%2=0
  · let t := m/2
    have mt : m=2*t := by dsimp [t]; omega
    have ht : 2 ≤ t := by omega
    refine ⟨2^(t^2),?_,(geometric_step laws Nat.prime_two t).trans mt.symm⟩
    exact (show m ≤ t^2 by nlinarith only [mt,ht]).trans_lt (Nat.lt_two_pow_self)
  · let t := m/2
    have mt : m=2*t+1 := by dsimp [t]; omega
    have ht : 2 ≤ t := by omega
    let e := t*t+t-2
    have ee : e+2=t*t+t := by dsimp [e];omega
    refine ⟨3*2^e,?_,?_⟩
    · have ex : e < 2^e := Nat.lt_two_pow_self
      nlinarith only [ex,ee,ht,mt,Nat.mul_le_mul ht ht]
    · apply laws.2.2
      rw [laws.1 (by decide) (by positivity),laws.2.1 Nat.prime_two]
      have three := laws.2.1 Nat.prime_three 1
      rw [pow_one] at three
      rw [three]
      nlinarith only [ee,mt]

/-- Every target at least four has arbitrarily large ancestors. -/
theorem large_ancestors (m B : ℕ) (hm : 4 ≤ m) :
    ∃ u t : ℕ, B ≤ u ∧ A^[t] u = m := by
  induction B with
  | zero => exact ⟨m,0,Nat.zero_le _,rfl⟩
  | succ B ih =>
    obtain ⟨u,t,ub,hit⟩ := ih
    by_cases more : B+1 ≤ u
    · exact ⟨u,t,more,hit⟩
    by_cases h : 4 ≤ u
    · obtain ⟨v,uv,back⟩ := larger_ancestor laws u h
      exact ⟨v,t+1,by omega,(congrArg (A^[t]) back).trans hit⟩
    · exact ⟨m,0,by omega,rfl⟩

/-- Multiplication by powers of two chosen primes can prescribe all
sufficiently large square values of the additive prime-factor sum. -/
theorem two_prime_lift {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (diff : r≠s)
    (c m : ℕ) (hc : 0 < c) (big : C c+r^2*s^2 ≤ m^2) :
    ∃ i j : ℕ, A (c*r^i*s^j) = m := by
  have cop : Nat.Coprime (r^2) (s^2) :=
    Nat.Coprime.pow_right 2 (Nat.Coprime.pow_left 2 ((Nat.coprime_primes hr hs).mpr diff))
  have small : (r^2).pred*(s^2).pred ≤ m^2-C c := by
    have u := Nat.mul_le_mul (Nat.pred_le (r^2)) (Nat.pred_le (s^2))
    omega
  obtain ⟨i,j,eq⟩ := Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le (r^2) (s^2) (m^2-C c)
    (cop.gcd_eq_one ▸ one_dvd _) small
  refine ⟨i,j,laws.2.2 ?_⟩
  rw [laws.1 (Nat.mul_pos hc (pow_pos hr.pos _)) (pow_pos hs.pos _),
    laws.1 hc (pow_pos hr.pos _),laws.2.1 hr,laws.2.1 hs]
  omega


/-- The backward orbit of each m≥4 meets every congruence class arbitrarily high. -/
theorem orbit_hits_progression (m M a B : ℕ) (hm : 4 ≤ m) (hM : 0 < M) :
    ∃ n k : ℕ, B < n ∧ n ≡ a [MOD M] ∧ A^[k] n = m := by
  obtain ⟨r,hr,_,r1⟩ := Nat.exists_prime_gt_modEq_one 1 hM.ne'
  obtain ⟨s,hs,rs,s1⟩ := Nat.exists_prime_gt_modEq_one r hM.ne'
  let c := a+(B+1)*M
  have cb : B < c := by
    have h := Nat.mul_le_mul_left (B+1) hM
    dsimp [c]; omega
  obtain ⟨u,t,ub,back⟩ := large_ancestors laws m (C c+r^2*s^2) hm
  have ub2 := ub.trans (show u ≤ u^2 by simpa only [pow_two] using Nat.le_mul_self u)
  obtain ⟨i,j,hit⟩ := two_prime_lift laws hr hs rs.ne c u (by omega) ub2
  have hmul : 1 ≤ r^i*s^j := Nat.mul_pos (pow_pos hr.pos _) (pow_pos hs.pos _)
  have cn : c ≤ c*r^i*s^j := by
    simpa only [Nat.mul_one,Nat.mul_assoc] using Nat.mul_le_mul_left c hmul
  have cg : c ≡ a [MOD M] := by dsimp [c,Nat.ModEq];simp
  refine ⟨c*r^i*s^j,t+1,cb.trans_le cn,?_,(congrArg (A^[t]) hit).trans back⟩
  simpa using (cg.mul (r1.pow i)).mul (s1.pow j)

/-- The index of the pure prime power may itself be prescribed modulo M. -/
theorem universal_progression_powers (m p M a B : ℕ) (hm : 4 ≤ m) (hp : p.Prime) (hM : 0 < M) :
    ∃ t d : ℕ, B < t ∧ t ≡ a [MOD M] ∧ A^[d] (p^(t^2))=m := by
  obtain ⟨v,k,big,con,back⟩ := orbit_hits_progression laws m (p*M) (p*a) (p*B) hm (Nat.mul_pos hp.pos hM)
  have pp : p∣v := ((con.of_dvd (dvd_mul_right p M)).dvd_iff (dvd_refl p)).mpr (dvd_mul_right p a)
  obtain ⟨t,eq⟩ := pp
  rw [eq] at big con back
  refine ⟨t,k+1,Nat.lt_of_mul_lt_mul_left big,Nat.ModEq.mul_left_cancel' hp.ne_zero con,?_⟩
  exact (congrArg (A^[k]) (geometric_step laws hp t)).trans back

end
end OMA.PrimeSquareOrbits

namespace OMA.R_mo_193603_R2
open Function OMA.PrimeSquareOrbits
open scoped Classical

/-- Orbit boundedness along one prime-power sequence. The index t may be
restricted to any one congruence class beyond a finite initial segment. -/
def H1 : Prop :=
  let C := fun n : ℕ => n.factorization.sum (fun p e => e*p^2)
  let A := fun n : ℕ => if IsSquare (C n) then Nat.sqrt (C n) else C n
  ∃ p M a B : ℕ, p.Prime ∧ 0 < M ∧ ∀ t : ℕ, B < t → t ≡ a [MOD M] →
    ∃ U : ℕ, ∀ j : ℕ, A^[j] (p^(t^2)) ≤ U

/-- In a possibly different prime-power sequence, every bounded orbit
eventually reaches a fixed point. -/
def H2 : Prop :=
  let C := fun n : ℕ => n.factorization.sum (fun p e => e*p^2)
  let A := fun n : ℕ => if IsSquare (C n) then Nat.sqrt (C n) else C n
  ∃ p M a B : ℕ, p.Prime ∧ 0 < M ∧ ∀ t : ℕ, B < t → t ≡ a [MOD M] →
    (∃ U : ℕ, ∀ j : ℕ, A^[j] (p^(t^2)) ≤ U) →
    ∃ l : ℕ, A (A^[l] (p^(t^2))) = A^[l] (p^(t^2))

theorem main : H1 → H2 → type_of% @OMA.S_mo_193603.main := by
  intro finite cycles m hm
  let C := fun n : ℕ => n.factorization.sum (fun p e => e*p^2)
  let A := fun n : ℕ => if IsSquare (C n) then Nat.sqrt (C n) else C n
  change ∃ l : ℕ, A (A^[l] m) = A^[l] m
  have laws : (∀ {x y : ℕ}, 0 < x → 0 < y → C (x*y) = C x+C y) ∧
    (∀ {p : ℕ}, p.Prime → ∀ e : ℕ, C (p^e) = e*p^2) ∧
    (∀ {x m : ℕ}, C x=m^2 → A x=m) :=
    ⟨fun hx hy => cost_mul hx hy,fun hp e => cost_prime_pow hp e,fun h => step_cost_square h⟩
  have prime_fixed (p : ℕ) (hp : p.Prime) : A p = p := by
    simpa [A,C] using geometric_step laws hp 1
  by_cases large : 4 ≤ m
  · obtain ⟨p,M,a,B,hp,hM,small⟩ := finite
    have bound (x : ℕ) (hx : 4 ≤ x) : ∃ U : ℕ, ∀ j : ℕ, A^[j] x ≤ U := by
      obtain ⟨t,d,tb,con,hit⟩ := universal_progression_powers laws x p M a B hx hp hM
      change A^[d] (p^(t^2))=x at hit
      obtain ⟨U,all⟩ := small t tb con
      refine ⟨U,fun j => ?_⟩
      rw [←hit,←Function.iterate_add_apply]
      exact all _
    obtain ⟨q,N,b,D,hq,hN,stop⟩ := cycles
    obtain ⟨t,d,tb,con,hit⟩ := universal_progression_powers laws m q N b (max D 2) large hq hN
    change A^[d] (q^(t^2))=m at hit
    have expBig : 2 ≤ t^2 := by nlinarith only [Nat.le_max_right D 2,tb,Nat.le_mul_self t]
    have start : 4 ≤ q^(t^2) := (Nat.pow_le_pow_left hq.two_le 2).trans
      (Nat.pow_le_pow_right hq.pos expBig)
    obtain ⟨l,fix⟩ := stop t (by omega) con (bound _ start)
    change A (A^[l] (q^(t^2)))=A^[l] (q^(t^2)) at fix
    refine ⟨l,?_⟩
    rw [←hit,(Function.Commute.iterate_iterate_self A l d) (q^(t^2))]
    exact ((Function.Commute.self_iterate A d) _).trans (congrArg (A^[d]) fix)
  · rcases (show m=2 ∨ m=3 by omega) with rfl|rfl
    · exact ⟨0,prime_fixed 2 Nat.prime_two⟩
    · exact ⟨0,prime_fixed 3 Nat.prime_three⟩

end OMA.R_mo_193603_R2
