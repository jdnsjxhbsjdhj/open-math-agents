import OMAReductions.R_oeis_a318239_R1_H3_R1
import Mathlib.Tactic.NormNum.LegendreSymbol

/- The group order argument is from the A318239ThreeFactors certificate. -/
namespace A318239ThreeFactors
open OMA.S_oeis_a318239

private theorem logs {n i j k : ℕ} (even : 2 ∣ n) (cop : (i+j+k).Coprime n)
    (hi : ¬ i.Coprime n) (hj : ¬ j.Coprime n) (hk : ¬ k.Coprime n)
    (hij : ¬ (i+j).Coprime n) (hik : ¬ (i+k).Coprime n) (hjk : ¬ (j+k).Coprime n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q≠2 ∧ r≠2 ∧ q≠r ∧ q∣n ∧ r∣n := by
  have parity : ¬ 2 ∣ i+j+k := fun d =>
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,d,even⟩) cop
  have witness {x : ℕ} (odd : ¬ 2 ∣ x) (bad : ¬ x.Coprime n) :
      ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q∣n ∧ q∣x := by
    obtain ⟨q,hq,dx,dn⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    exact ⟨q,hq,fun e => odd (e ▸ dx),dn,dx⟩
  obtain ⟨q,hq,odd,dn⟩ : ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q∣n := by
    have one : (¬ 2∣i) ∨ (¬ 2∣j) ∨ (¬ 2∣k) := by omega
    rcases one with a | b | c
    · obtain ⟨q,s,t,u,_⟩ := witness a hi
      exact ⟨q,s,t,u⟩
    · obtain ⟨q,s,t,u,_⟩ := witness b hj
      exact ⟨q,s,t,u⟩
    · obtain ⟨q,s,t,u,_⟩ := witness c hk
      exact ⟨q,s,t,u⟩
  by_contra none
  have allOdd {x : ℕ} (o : ¬ 2∣x) (bad : ¬ x.Coprime n) : q∣x := by
    obtain ⟨r,hr,ro,rn,rx⟩ := witness o bad
    by_cases same : q=r
    · exact same ▸ rx
    · exact False.elim (none ⟨q,r,hq,hr,odd,ro,same,dn,rn⟩)
  have component (x y z : ℕ) (ox : ¬ 2∣x+y+z)
      (bx : ¬ x.Coprime n) (byy : ¬ y.Coprime n) (bz : ¬ z.Coprime n)
      (bxy : ¬ (x+y).Coprime n) (bxz : ¬ (x+z).Coprime n) : q∣x := by
    by_cases xodd : ¬ 2∣x
    · exact allOdd xodd bx
    · by_cases yodd : ¬ 2∣y
      · simpa using Nat.dvd_sub (allOdd (by omega : ¬ 2∣x+y) bxy) (allOdd yodd byy)
      · simpa using Nat.dvd_sub (allOdd (by omega : ¬ 2∣x+z) bxz) (allOdd (by omega) bz)
  have di := component i j k parity hi hj hk hij hik
  have dj := component j i k (by simpa [add_comm,add_assoc,add_left_comm] using parity)
    hj hi hk (by simpa [add_comm] using hij) hjk
  have dk := component k i j (by simpa [add_comm,add_assoc,add_left_comm] using parity)
    hk hi hj (by simpa [add_comm] using hik) (by simpa [add_comm] using hjk)
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,dvd_add (dvd_add di dj) dk,dn⟩) cop

/-- Every factorization of a least primitive root into three nontrivial factors
forces at least two distinct odd primes in the group order. -/
theorem three_factor_obstruction {a b c p : ℕ} (ha : 1<a) (hb : 1<b) (hc : 1<c) (hp : 2<p)
    (h : IsLeastPrimitiveRoot (a*b*c) p) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q≠2 ∧ r≠2 ∧ q≠r ∧ q∣p-1 ∧ r∣p-1 := by
  let _ : Fact p.Prime := ⟨h.1⟩
  have hn : 0<p-1 := by omega
  let _ : NeZero (p-1) := ⟨Nat.ne_of_gt hn⟩
  let g : ZMod p := ((a*b*c : ℕ) : ZMod p)
  have hg : IsPrimitiveRoot g (p-1) := h.2.2.1
  have nz : g≠0 := by
    intro hz
    have one := hg.pow_eq_one
    rw [hz,zero_pow (by omega : p-1≠0)] at one
    exact zero_ne_one one
  have an : (a : ZMod p)≠0 := by intro z; apply nz; simp [g,z]
  have bn : (b : ZMod p)≠0 := by intro z; apply nz; simp [g,z]
  have cn : (c : ZMod p)≠0 := by intro z; apply nz; simp [g,z]
  obtain ⟨i,_,ai⟩ := hg.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one an)
  obtain ⟨j,_,bj⟩ := hg.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one bn)
  obtain ⟨k,_,ck⟩ := hg.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one cn)
  have ab : g^(i+j)=((a*b : ℕ) : ZMod p) := by rw [pow_add,ai,bj,Nat.cast_mul]
  have ac : g^(i+k)=((a*c : ℕ) : ZMod p) := by rw [pow_add,ai,ck,Nat.cast_mul]
  have bc : g^(j+k)=((b*c : ℕ) : ZMod p) := by rw [pow_add,bj,ck,Nat.cast_mul]
  have total : g^(i+j+k)=g := by rw [pow_add,ab,ck]; simp [g]
  have even : 2∣p-1 := by
    have primeOdd := h.1.eq_two_or_odd.resolve_left (by omega)
    omega
  have bad {x e : ℕ} (pos : 0<x) (lt : x<a*b*c) (eq : g^e=(x : ZMod p)) :
      ¬ e.Coprime (p-1) := fun cop => h.2.2.2 x pos lt (eq ▸ hg.pow_of_coprime e cop)
  have lab : a*b<a*b*c := by simpa using Nat.mul_lt_mul_of_pos_left hc (by positivity : 0<a*b)
  have lac : a*c<a*b*c := by
    have l := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hb (by omega : 0<a)) (by omega : 0<c)
    simpa using l
  have lbc : b*c<a*b*c := by
    have l := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right ha (by omega : 0<b)) (by omega : 0<c)
    simpa using l
  have la : a<a*b := by simpa using Nat.mul_lt_mul_of_pos_left hb (by omega : 0<a)
  have lb : b<a*b := by simpa using Nat.mul_lt_mul_of_pos_right ha (by omega : 0<b)
  have lc : c<b*c := by simpa using Nat.mul_lt_mul_of_pos_right hb (by omega : 0<c)
  apply logs even ((hg.pow_iff_coprime hn _).mp (total ▸ hg))
  · exact bad (by omega) (la.trans lab) ai
  · exact bad (by omega) (lb.trans lab) bj
  · exact bad (by omega) (lc.trans lbc) ck
  · exact bad (by positivity) lab ab
  · exact bad (by positivity) lac ac
  · exact bad (by positivity) lbc bc

end A318239ThreeFactors

namespace A318239OddRestriction

open OMA.S_oeis_a318239

private theorem class_table {r : ℕ} (hr : r < 180) (hodd : r % 2 = 1)
    (h : jacobiSym 45 r = -1) :
    r % 5 = 2 ∨ r % 5 = 3 := by
  interval_cases r <;> norm_num at hodd <;> norm_num at h <;> decide

private theorem restrict45 {q : ℕ} (hrootq : IsLeastPrimitiveRoot 45 q) :
    2 < q ∧ (q % 5 = 2 ∨ q % 5 = 3) ∧
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ 2 ∧ s ≠ 2 ∧ r ≠ s ∧ r ∣ q - 1 ∧ s ∣ q - 1 := by
  have hp := hrootq.1
  have hgt : 2 < q := by
    have hq := hp.two_le
    by_contra! h
    have he : q = 2 := by omega
    subst q
    have h1 : IsPrimitiveRoot ((1 : ℕ) : ZMod 2) (2 - 1) := by
      refine ⟨by decide, ?_⟩
      intro k _
      exact one_dvd k
    exact hrootq.2.2.2 1 (by decide) (by decide) h1
  have hpos : 0 < q-1 := by omega

  have hlo : 0 < (q-1)/2 := Nat.div_pos (by omega) (by decide)

  have hhi : (q-1)/2 < q-1 := Nat.div_lt_self hpos (by decide)

  have htest := ((IsPrimitiveRoot.iff hpos).mp hrootq.2.2.1).2 _ hlo hhi

  letI : Fact q.Prime := ⟨hp⟩

  have hodd := hp.eq_two_or_odd.resolve_left (by omega : q ≠ 2)

  have hodd' := hp.eq_two_or_odd'.resolve_left (by omega : q ≠ 2)

  have heq : q/2 = (q-1)/2 := by omega

  have hnc : ((45:ℤ) : ZMod q) = ((45:ℕ) : ZMod q) := Int.cast_natCast 45

  have ha0 : ((45:ℤ) : ZMod q) ≠ 0 := by

    intro hz

    rw [hnc] at hz

    have h := hrootq.2.2.1.pow_eq_one

    rw [hz, zero_pow (Nat.ne_of_gt hpos)] at h

    exact zero_ne_one h

  have hleg : legendreSym q 45 = -1 := by

    apply (legendreSym.eq_neg_one_iff_not_one q ha0).mpr

    intro h1

    have h := legendreSym.eq_pow q 45

    rw [h1, Int.cast_one, heq, hnc] at h

    exact htest h.symm

  rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.mod_right (45 : ℤ) hodd'] at hleg

  change jacobiSym 45 (q % 180) = -1 at hleg
  have hrOdd : (q % 180) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd q (by decide : 2 ∣ 180)]
    omega
  have hc := class_table (r := q % 180) (Nat.mod_lt _ (by decide)) hrOdd hleg
  have hlow : q % 180 % 5 = q % 5 := Nat.mod_mod_of_dvd q (by decide)
  rw [hlow] at hc
  exact ⟨hgt, hc, A318239ThreeFactors.three_factor_obstruction
    (a := 3) (b := 3) (c := 5) (by decide) (by decide) (by decide) hgt hrootq⟩

end A318239OddRestriction

theorem OMA.solution : OMA.R_oeis_a318239_R1_H3_R1.H4 := by
  exact fun _ h => A318239OddRestriction.restrict45 h
