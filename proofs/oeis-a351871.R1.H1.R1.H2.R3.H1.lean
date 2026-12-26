import OMAReductions.R_oeis_a351871_R1_H1_R1_H2_R3
import Mathlib

-- Step oeis-a351871.R1.H1.R1.H2.R3.H1: hypothesis H1 of reduction oeis-a351871.R1.H1.R1.H2.R3
-- Credit: @marchandb
-- H1 := ∀ a b p : ℕ, 0 < a → 0 < b → 0 < p → st a b p=(a,b) →   ∀ i : ℕ, (st a b i).1 ≤ 2^(3*((8+(p+3)*((p+1)/2))*2^(p/2)))

/-!
OEIS A351871
Source: https://oeis.org/A351871
Credit: Sudharsan Rajendiran
Generalized conjecture: Robert Gerbicz, September 2022.
Reduction oeis-a351871.R1.H1.R1.H2.R3.H1.
-/

namespace OMA
open S_oeis_a351871
open Finset

private def den (m : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∏ i ∈ range n, m i

set_option maxHeartbeats 1600000 in
private theorem den_step (m : ℕ → ℕ) (n : ℕ) :
    den m (n+1) = den m n * m n := by
  simp only [den, prod_range_succ]

set_option maxHeartbeats 1600000 in
private theorem local_row (x y z M : ℕ)
    (hx : 0 < x) (hy : 0 < y) (hxm : x ≤ M) (hym : y ≤ M)
    (hz : z = Nat.gcd x y + (x+y) / Nat.gcd x y) :
    z + 1 ≤ 2 * (max x y + 1) ∧
    ∃ h : ℕ, 0 < h ∧ h*z ≤ 4*M ∧
      ∃ m l r c : ℕ, 0 < m ∧ m ≤ h ∧ l ≤ 1 ∧ r ≤ 1 ∧
        0 < c ∧ c ≤ m*h ∧ m*z = l*x + r*y + c := by
  let g := Nat.gcd x y
  let q := (x+y)/g
  let v := y/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left y hx
  have hxg : g*(x/g) = x :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
  have hvg : g*v = y :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
  have hdiv : g ∣ x+y := by
    refine ⟨x/g+v, ?_⟩
    rw [Nat.mul_add, hxg, hvg]
  have hqg : g*q = x+y := Nat.mul_div_cancel' hdiv
  have hq : 0 < q := by
    apply Nat.pos_of_ne_zero
    intro e
    rw [e, Nat.mul_zero] at hqg
    exact (Nat.ne_of_gt (Nat.add_pos_left hx y)) hqg.symm
  have hv : 0 < v := by
    apply Nat.pos_of_ne_zero
    intro e
    rw [e, Nat.mul_zero] at hvg
    exact (Nat.ne_of_gt hy) hvg.symm
  have hvq : v ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ hg
    rw [hvg, hqg]
    exact Nat.le_add_left _ _
  change z = g + q at hz
  have hgq : g+q ≤ g*q+1 := by
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (show 1 ≤ g from hg)
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show 1 ≤ q from hq)
    rw [hs, ht]
    nlinarith [Nat.zero_le (s*t)]
  constructor
  · have h₁ := le_max_left x y
    have h₂ := le_max_right x y
    omega
  · by_cases h : g ≤ q
    · have hgz : g*z ≤ 4*M := by
        calc
          g*z = g*g + g*q := by rw [hz]; ring
          _ ≤ g*q + g*q := Nat.add_le_add_right (Nat.mul_le_mul_left g h) _
          _ ≤ 4*M := by omega
      refine ⟨g, hg, hgz, g, 1, 1, g*g, hg, le_rfl,
        le_rfl, le_rfl, Nat.mul_pos hg hg, le_rfl, ?_⟩
      calc
        g*z = g*q + g*g := by rw [hz]; ring
        _ = 1*x + 1*y + g*g := by rw [hqg]; ring
    · have hqz : q*z ≤ 4*M := by
        calc
          q*z = g*q + q*q := by rw [hz]; ring
          _ ≤ g*q + g*q := Nat.add_le_add_left
            (Nat.mul_le_mul_right q (by omega : q ≤ g)) _
          _ ≤ 4*M := by omega
      refine ⟨q, hq, hqz, v, 0, 1, v*q, hv, hvq,
        by decide, le_rfl, Nat.mul_pos hv hq, le_rfl, ?_⟩
      calc
        v*z = g*v + v*q := by rw [hz]; ring
        _ = 0*x + 1*y + v*q := by rw [hvg]; ring

set_option maxHeartbeats 1600000 in
private theorem growth (X : ℕ → ℕ)
    (hs : ∀ i, X (i+2)+1 ≤ 2*(max (X i) (X (i+1))+1))
    (j k : ℕ) :
    max (X (j+k)) (X (j+k+1))+1 ≤
      2^k*(max (X j) (X (j+1))+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hs (j+k)
    have h₁ := le_max_right (X (j+k)) (X (j+k+1))
    rw [pow_succ]
    have hk : j + k.succ = j+k+1 := by omega
    rw [hk]
    change max (X (j+k+1)) (X (j+k+2)) + 1 ≤ _
    have he : 2^k*2*(max (X j) (X (j+1))+1) =
        2*(2^k*(max (X j) (X (j+1))+1)) := by ring
    rw [he]
    omega

private def radius (p i : ℕ) : ℕ := 2^(p+2-i)

set_option maxHeartbeats 1600000 in
private theorem sparse (X h : ℕ → ℕ) (p : ℕ)
    (_hp : 0 < p) (hpos : ∀ i, 0 < X i)
    (hend : X (p+1) = X 1)
    (hs : ∀ i, X (i+2)+1 ≤ 2*(max (X i) (X (i+1))+1))
    (hh : ∀ i, h i * X (i+2) ≤ 4*X 1) :
    ((range p).filter (fun i => radius p i < h i)).card ≤ p/2 := by
  let E := (range p).filter (fun i => radius p i < h i)
  have next : ∀ i ∈ E, i+1 ∈ range p ∧ i+1 ∉ E := by
    intro i hi
    obtain ⟨hip, hib⟩ := mem_filter.mp hi
    have hil := mem_range.mp hip
    have hi2 : i+1 < p := by
      by_contra hn
      have he : i+2 = p+1 := by omega
      have ht := hh i
      rw [he, hend] at ht
      have hr : 4 ≤ radius p i := by
        unfold radius
        exact Nat.pow_le_pow_right (by decide : 0 < 2)
          (show 2 ≤ p+2-i by omega)
      have hc := Nat.mul_lt_mul_of_pos_right
        (show 4 < h i by omega) (hpos 1)
      omega
    refine ⟨mem_range.mpr hi2, ?_⟩
    intro hn
    have hn' := (mem_filter.mp hn).2
    let k := p-(i+2)
    let V := max (X (i+2)) (X (i+3))
    have hk : i+2+k+1 = p+1 := by unfold k; omega
    have hg := growth X hs (i+2) k
    have hg' : X 1 + 1 ≤ 2^k*(V+1) := by
      rw [hk, hend] at hg
      exact le_trans
        (Nat.add_le_add_right (le_max_right (X (i+2+k)) (X 1)) 1) hg
    have hv : 1 ≤ V := by
      exact le_trans (hpos (i+2)) (le_max_left _ _)
    have hm : 4*X 1 ≤ 2^(k+3)*V := by
      have hu := Nat.mul_le_mul_left (2^k)
        (show V+1 ≤ 2*V by omega)
      calc
        4*X 1 ≤ 4*(2^k*(V+1)) := by omega
        _ ≤ 4*(2^k*(2*V)) := Nat.mul_le_mul_left 4 hu
        _ = 2^(k+3)*V := by rw [pow_add]; ring
    have hr₁ : 2^(k+3) ≤ radius p i := by
      unfold radius
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      unfold k
      omega
    have hr₂ : 2^(k+3) ≤ radius p (i+1) := by
      unfold radius
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      unfold k
      omega
    rcases le_total (X (i+2)) (X (i+3)) with hc | hc
    · have ev : V = X (i+3) := max_eq_right hc
      rw [ev] at hm
      have hu := Nat.mul_lt_mul_of_pos_right
        (lt_of_le_of_lt hr₂ hn') (hpos (i+3))
      have ht := hh (i+1)
      change h (i+1)*X (i+3) ≤ 4*X 1 at ht
      omega
    · have ev : V = X (i+2) := max_eq_left hc
      rw [ev] at hm
      have hu := Nat.mul_lt_mul_of_pos_right
        (lt_of_le_of_lt hr₁ hib) (hpos (i+2))
      have ht := hh i
      omega
  have hd : Disjoint E (E.image Nat.succ) := by
    apply disjoint_left.mpr
    intro j hj hj'
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj'
    exact (next i hi).2 hj
  have hu : E ∪ E.image Nat.succ ⊆ range p := by
    intro j hj
    rcases mem_union.mp hj with he | he
    · exact (mem_filter.mp he).1
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp he
      exact (next i hi).1
  have hc := card_le_card hu
  rw [card_union_of_disjoint hd,
    card_image_of_injective E Nat.succ_injective, card_range] at hc
  change E.card ≤ p/2
  omega

private def cost (p : ℕ) : ℕ := ∑ i ∈ range p, (p+2-i)

set_option maxHeartbeats 1600000 in
private theorem cost_eq (p : ℕ) : 2*cost p = p*(p+5) := by
  have aux : ∀ n : ℕ, n ≤ p →
      2*(∑ i ∈ range n, (p+2-i)) + n*n = n*(2*p+5) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hi := ih (by omega)
      rw [sum_range_succ]
      have he : p+2-n+n = p+2 := by omega
      nlinarith only [hi, he]
  have h := aux p le_rfl
  unfold cost
  nlinarith only [h]

set_option maxHeartbeats 1600000 in
private theorem radius_prod (p : ℕ) :
    (∏ i ∈ range p, radius p i) = 2^cost p := by
  have aux : ∀ n : ℕ, (∏ i ∈ range n, radius p i) =
      2^(∑ i ∈ range n, (p+2-i)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ, sum_range_succ, ih, pow_add]
      rfl
  exact aux p

set_option maxHeartbeats 1600000 in
private theorem product_mono_nat (s : Finset ℕ) (f g : ℕ → ℕ)
    (h : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact Nat.mul_le_mul (h a (mem_insert_self _ _))
      (ih (fun i hi => h i (mem_insert_of_mem hi)))

set_option maxHeartbeats 1600000 in
private theorem product_split (s S : Finset ℕ) (f g : ℕ → ℕ) :
    (∏ i ∈ s, f i * (if i ∈ S then g i else 1)) =
      (∏ i ∈ s, f i) * ∏ i ∈ s.filter (fun i => i ∈ S), g i := by
  rw [prod_mul_distrib, prod_filter]

set_option maxHeartbeats 1600000 in
private theorem exponent_bound (p : ℕ) :
    2*(cost p + 2*p + 3) ≤ 3*(8+(p+3)*((p+1)/2)) := by
  have hc := cost_eq p
  have hh : p ≤ 2*((p+1)/2) := by omega
  have hm := Nat.mul_le_mul_left (3*(p+3)) hh
  have hs : 10*p ≤ p*p+25 := by
    have hz : (10:ℤ)*(p:ℤ) ≤ (p:ℤ)*(p:ℤ)+25 := by
      nlinarith [sq_nonneg ((p:ℤ)-5)]
    exact_mod_cast hz
  nlinarith only [hc, hm, hs, Nat.zero_le p]

set_option maxHeartbeats 1600000 in
private theorem pack (p : ℕ) (h : ℕ → ℕ)
    (hs : ((range p).filter (fun i => radius p i < h i)).card ≤ p/2) :
    ∃ L : ℕ, L*L ≤ 2^(3*((8+(p+3)*((p+1)/2))*2^(p/2))) ∧
      ∀ m : ℕ → ℕ,
        (∀ i, m i ≤ h i ∧ (L < h i → m i = 1)) →
        4*(2*(2^p)^2*den m p) ≤ L := by
  let E := (range p).filter (fun i => radius p i < h i)
  let C := cost p + 2*p + 3
  let good := E.powerset.filter
    (fun s => 2^C*(∏ i ∈ s, h i) ≤ 2^(C*2^s.card))
  have hem : (∅ : Finset ℕ) ∈ good := by
    simp [good]
  obtain ⟨S, hS, hmax⟩ := exists_max_image good
    (fun s => s.card) ⟨∅, hem⟩
  obtain ⟨hSE, hbudget⟩ := mem_filter.mp hS
  have hsub : S ⊆ E := mem_powerset.mp hSE
  have hcard : S.card ≤ p/2 := le_trans (card_le_card hsub) hs
  let L := 2^(C*2^S.card)
  have large : ∀ i ∈ E, i ∉ S → L < h i := by
    intro i hi hni
    by_contra hn
    have hle : h i ≤ L := by omega
    have hnew : insert i S ∈ good := by
      apply mem_filter.mpr
      constructor
      · apply mem_powerset.mpr
        intro j hj
        rcases mem_insert.mp hj with rfl | hj'
        · exact hi
        · exact hsub hj'
      · rw [prod_insert hni, card_insert_of_notMem hni]
        calc
          2^C*(h i*(∏ j ∈ S, h j)) =
              (2^C*(∏ j ∈ S, h j))*h i := by ring
          _ ≤ L*L := Nat.mul_le_mul hbudget hle
          _ = 2^(C*2^(S.card+1)) := by
            unfold L
            rw [← pow_add, pow_succ]
            congr 1
            ring
    have hbad := hmax (insert i S) hnew
    rw [card_insert_of_notMem hni] at hbad
    omega
  refine ⟨L, ?_, ?_⟩
  · unfold L
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    have he : 2*C ≤ 3*(8+(p+3)*((p+1)/2)) := exponent_bound p
    have ht := Nat.pow_le_pow_right (by decide : 0 < 2) hcard
    calc
      C*2^S.card + C*2^S.card = (2*C)*2^S.card := by ring
      _ ≤ (3*(8+(p+3)*((p+1)/2)))*2^(p/2) := Nat.mul_le_mul he ht
      _ = 3*((8+(p+3)*((p+1)/2))*2^(p/2)) := by ring
  · intro m hm
    have hprod : den m p ≤ 2^cost p*(∏ i ∈ S, h i) := by
      have hf : (range p).filter (fun i => i ∈ S) = S := by
        ext i
        simp only [mem_filter]
        exact ⟨fun a => a.2, fun a => ⟨(mem_filter.mp (hsub a)).1, a⟩⟩
      calc
        den m p ≤ ∏ i ∈ range p,
            radius p i * (if i ∈ S then h i else 1) := by
          apply product_mono_nat
          intro i hi
          have hr : 1 ≤ radius p i := by
            unfold radius
            exact pow_pos (by decide : 0 < 2) _
          by_cases his : i ∈ S
          · rw [if_pos his]
            exact le_trans (hm i).1 (by
              simpa using Nat.mul_le_mul_right (h i) hr)
          · rw [if_neg his, Nat.mul_one]
            by_cases he : radius p i < h i
            · have hh := large i (mem_filter.mpr ⟨hi, he⟩) his
              rw [(hm i).2 hh]
              exact hr
            · exact le_trans (hm i).1 (by omega)
        _ = 2^cost p*(∏ i ∈ S, h i) := by
          rw [product_split, hf, radius_prod]
    calc
      4*(2*(2^p)^2*den m p) ≤
          4*(2*(2^p)^2*(2^cost p*(∏ i ∈ S, h i))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hprod)
      _ = 2^C*(∏ i ∈ S, h i) := by
        unfold C
        rw [pow_add, pow_add, Nat.mul_comm 2 p, pow_mul]
        ring
      _ ≤ L := hbudget

set_option maxHeartbeats 1600000 in
private theorem affine_close
    (A M q U D a b c d e f u v : ℕ)
    (hM : 0 < M) (hU : 0 < U)
    (hA : q*A = a*A+b*M+c)
    (hB : q*M = d*A+e*M+f)
    (hbc : 0 < b+c) (hf : 0 < f)
    (hd : d ≤ U*q) (hc : c ≤ U*q*D) (hfu : f ≤ U*q*D)
    (hdet : a*e+q*u = b*d+q*v) :
    M ≤ 2*U^2*q*D := by
  have hb : b ≤ b*M := by
    simpa using Nat.mul_le_mul_left b (show 1 ≤ M from hM)
  have ha : a < q := by
    by_contra hn
    have hh := Nat.mul_le_mul_right A (show q ≤ a by omega)
    omega
  have he : e < q := by
    by_contra hn
    have hh := Nat.mul_le_mul_right M (show q ≤ e by omega)
    omega
  let s := q-a
  let t := q-e
  have sa : s+a = q := Nat.sub_add_cancel (by omega)
  have te : t+e = q := Nat.sub_add_cancel (by omega)
  have sp : 0 < s := by omega
  have hsa : s*A = b*M+c := by
    have hh : s*A+a*A = q*A := by rw [← Nat.add_mul, sa]
    omega
  have hte : t*M = d*A+f := by
    have hh : t*M+e*M = q*M := by rw [← Nat.add_mul, te]
    omega
  have helim : s*t*M = b*d*M+(d*c+s*f) := by
    calc
      s*t*M = s*(t*M) := by ring
      _ = d*(s*A)+s*f := by rw [hte]; ring
      _ = b*d*M+(d*c+s*f) := by rw [hsa]; ring
  have hgt : b*d < s*t := by
    by_contra hn
    have hh := Nat.mul_le_mul_right M (show s*t ≤ b*d by omega)
    have hp := Nat.mul_pos sp hf
    omega
  have hp : s*t+q*(a+e) = a*e+q*q := by
    calc
      s*t+q*(a+e) = s*t+(t+e)*a+(s+a)*e := by rw [te, sa]; ring
      _ = a*e+(s+a)*(t+e) := by ring
      _ = a*e+q*q := by rw [sa, te]
  have hdif : s*t+q*(u+a+e) = b*d+q*(v+q) := by
    calc
      s*t+q*(u+a+e) = (s*t+q*(a+e))+q*u := by ring
      _ = (a*e+q*u)+q*q := by rw [hp]; ring
      _ = b*d+q*(v+q) := by rw [hdet]; ring
  have huv : u+a+e < v+q := by
    by_contra hn
    have hh := Nat.mul_le_mul_left q (show v+q ≤ u+a+e by omega)
    omega
  have hgap : b*d+q ≤ s*t := by
    have hh := Nat.mul_le_mul_left q
      (show u+a+e+1 ≤ v+q by omega)
    rw [Nat.mul_succ] at hh
    omega
  have hmain : q*M ≤ d*c+s*f := by
    have hh := Nat.mul_le_mul_right M hgap
    rw [Nat.add_mul] at hh
    omega
  have hsu : s ≤ U*q := by
    have hh : q ≤ U*q := by
      simpa using Nat.mul_le_mul_right q (show 1 ≤ U from hU)
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < q by omega)
  calc
    q*M ≤ d*c+s*f := hmain
    _ ≤ U*q*(U*q*D)+U*q*(U*q*D) :=
      Nat.add_le_add (Nat.mul_le_mul hd hc) (Nat.mul_le_mul hsu hfu)
    _ = q*(2*U^2*q*D) := by ring

set_option maxHeartbeats 1600000 in
private theorem affine_run (X m l r c : ℕ → ℕ) (D p : ℕ)
    (hm : ∀ i, 0 < m i)
    (hl : ∀ i, l i ≤ 1) (hr : ∀ i, r i ≤ 1)
    (hc : ∀ i, 0 < c i)
    (hu : ∀ i, i < p → c i ≤ m i*D)
    (heq : ∀ i, m i*X (i+2) = l i*X i+r i*X (i+1)+c i)
    (n : ℕ) (hn : n ≤ p) :
    ∃ a b w d e f u v : ℕ,
      den m n*X n = a*X 0+b*X 1+w ∧
      den m n*X (n+1) = d*X 0+e*X 1+f ∧
      a ≤ 2^n*den m n ∧ b ≤ 2^n*den m n ∧
      d ≤ 2^n*den m n ∧ e ≤ 2^n*den m n ∧
      w+den m n*D ≤ 2^n*den m n*D ∧
      f+den m n*D ≤ 2^n*den m n*D ∧
      0 < den m n ∧ 0 < e+f ∧
      (0 < n → 0 < b+w) ∧ (0 < n → 0 < f) ∧
      a*e+den m n*u = b*d+den m n*v := by
  induction n with
  | zero =>
    refine ⟨1, 0, 0, 0, 1, 0, 0, 1, ?_⟩
    simp [den]
  | succ n ih =>
    obtain ⟨a,b,w,d,e,f,u,v,hx,hy,ha,hb,hd,he,hw,hf,hq,hef,
      _,_,hdet⟩ := ih (by omega)
    let q := den m n
    have hm' := hm n
    have hln : l n ≤ m n := le_trans (hl n) hm'
    have hrn : r n ≤ m n := le_trans (hr n) hm'
    have hcn := hu n (by omega)
    have mulbound (x : ℕ) (h : x ≤ 2^n*q) :
        m n*x ≤ 2^(n+1)*(q*m n) := by
      calc
        m n*x ≤ m n*(2^n*q) := Nat.mul_le_mul_left _ h
        _ ≤ m n*(2^n*q)+m n*(2^n*q) := Nat.le_add_right _ _
        _ = 2^(n+1)*(q*m n) := by rw [pow_succ]; ring
    have addbound (x y : ℕ) (hx' : x ≤ 2^n*q) (hy' : y ≤ 2^n*q) :
        l n*x+r n*y ≤ 2^(n+1)*(q*m n) := by
      calc
        l n*x+r n*y ≤ m n*(2^n*q)+m n*(2^n*q) :=
          Nat.add_le_add (Nat.mul_le_mul hln hx') (Nat.mul_le_mul hrn hy')
        _ = 2^(n+1)*(q*m n) := by rw [pow_succ]; ring
    have hfirst : m n*f+q*m n*D ≤ 2^(n+1)*(q*m n)*D := by
      calc
        m n*f+q*m n*D = m n*(f+q*D) := by ring
        _ ≤ m n*(2^n*q*D) := Nat.mul_le_mul_left _ hf
        _ ≤ m n*(2^n*q*D)+m n*(2^n*q*D) := Nat.le_add_right _ _
        _ = 2^(n+1)*(q*m n)*D := by rw [pow_succ]; ring
    have hsecond : l n*w+r n*f+q*c n+q*m n*D ≤
        2^(n+1)*(q*m n)*D := by
      calc
        l n*w+r n*f+q*c n+q*m n*D ≤
            m n*w+m n*f+q*(m n*D)+q*m n*D :=
          Nat.add_le_add_right
            (Nat.add_le_add
              (Nat.add_le_add (Nat.mul_le_mul_right w hln)
                (Nat.mul_le_mul_right f hrn))
              (Nat.mul_le_mul_left q hcn)) _
        _ = m n*(w+q*D)+m n*(f+q*D) := by ring
        _ ≤ m n*(2^n*q*D)+m n*(2^n*q*D) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hw) (Nat.mul_le_mul_left _ hf)
        _ = 2^(n+1)*(q*m n)*D := by rw [pow_succ]; ring
    have hpos : 0 < l n*w+r n*f+q*c n := by
      have ht : 0 < q*c n := Nat.mul_pos hq (hc n)
      omega
    rw [den_step]
    refine ⟨m n*d, m n*e, m n*f, l n*a+r n*d, l n*b+r n*e,
      l n*w+r n*f+q*c n, l n*v, l n*u, ?_, ?_,
      mulbound d hd, mulbound e he, addbound a d ha hd,
      addbound b e hb he, hfirst, hsecond, Nat.mul_pos hq hm',
      ?_, ?_, ?_, ?_⟩
    · calc
        den m n*m n*X (n+1) = m n*(den m n*X (n+1)) := by ring
        _ = m n*d*X 0+m n*e*X 1+m n*f := by rw [hy]; ring
    · change den m n*m n*X (n+2) = _
      calc
        den m n*m n*X (n+2) = den m n*(m n*X (n+2)) := by ring
        _ = l n*(den m n*X n)+r n*(den m n*X (n+1))+den m n*c n := by
          rw [heq n]
          ring
        _ = (l n*a+r n*d)*X 0+(l n*b+r n*e)*X 1+
            (l n*w+r n*f+q*c n) := by rw [hx, hy]; unfold q; ring
    · omega
    · intro _
      rw [← Nat.mul_add]
      exact Nat.mul_pos hm' hef
    · intro _
      exact hpos
    · calc
        m n*d*(l n*b+r n*e)+den m n*m n*(l n*v) =
            m n*l n*(b*d+den m n*v)+m n*r n*d*e := by ring
        _ = m n*l n*(a*e+den m n*u)+m n*r n*d*e := by rw [hdet]
        _ = m n*e*(l n*a+r n*d)+den m n*m n*(l n*u) := by ring

set_option maxHeartbeats 1600000 in
private theorem cycle_bound (X : ℕ → ℕ) (p : ℕ)
    (hp : 0 < p) (hpos : ∀ i, 0 < X i)
    (hmax : ∀ i, X i ≤ X 1)
    (h0 : X p = X 0) (h1 : X (p+1) = X 1)
    (hrec : ∀ i, X (i+2) = Nat.gcd (X i) (X (i+1)) +
      (X i+X (i+1))/Nat.gcd (X i) (X (i+1))) :
    X 1 ≤ 2^(3*((8+(p+3)*((p+1)/2))*2^(p/2))) := by
  have rows := fun i => local_row (X i) (X (i+1)) (X (i+2)) (X 1)
    (hpos i) (hpos (i+1)) (hmax i) (hmax (i+1)) (hrec i)
  have hg := fun i => (rows i).1
  choose h hh using (fun i => (rows i).2)
  have hb := fun i => (hh i).2.1
  have hs := sparse X h p hp hpos h1 hg hb
  obtain ⟨L,hL,hpack⟩ := pack p h hs
  let W := fun i => if L < h i then X (i+2) else h i
  have trimmed : ∀ i, ∃ m l r c : ℕ,
      0 < m ∧ m ≤ h i ∧ (L < h i → m = 1) ∧
      l ≤ 1 ∧ r ≤ 1 ∧ 0 < c ∧ c ≤ m*W i ∧
      m*X (i+2) = l*X i+r*X (i+1)+c := by
    intro i
    by_cases hi : L < h i
    · refine ⟨1,0,0,X (i+2),by decide,(hh i).1,
        fun _ => rfl,by decide,by decide,hpos _,?_,?_⟩
      · simp [W,hi]
      · simp
    · obtain ⟨m,l,r,c,hm,hmh,hl,hr,hc,hu,he⟩ := (hh i).2.2
      refine ⟨m,l,r,c,hm,hmh,fun h' => (hi h').elim,hl,hr,hc,?_,he⟩
      simpa [W,hi] using hu
  choose m l r c ht using trimmed
  have hm := fun i => (ht i).1
  have hml := fun i => (ht i).2.1
  have hmt := fun i => (ht i).2.2.1
  have hl := fun i => (ht i).2.2.2.1
  have hr := fun i => (ht i).2.2.2.2.1
  have hc := fun i => (ht i).2.2.2.2.2.1
  have hu := fun i => (ht i).2.2.2.2.2.2.1
  have heq := fun i => (ht i).2.2.2.2.2.2.2
  have hk := hpack m (fun i => ⟨hml i,hmt i⟩)
  obtain ⟨j,hj,hjmax⟩ := exists_max_image (range p) W
    ⟨0,mem_range.mpr hp⟩
  let D := W j
  have hcD : ∀ i, i < p → c i ≤ m i*D := by
    intro i hi
    exact le_trans (hu i) (Nat.mul_le_mul_left _
      (hjmax i (mem_range.mpr hi)))
  obtain ⟨a,b,w,d,e,f,u,v,hx,hy,_,_,hd,_,hw,hf,_,_,hbc,hfp,hdet⟩ :=
    affine_run X m l r c D p hm hl hr hc hcD heq p le_rfl
  rw [h0] at hx
  rw [h1] at hy
  let K := 2*(2^p)^2*den m p
  have hmain : X 1 ≤ K*D := by
    exact affine_close (X 0) (X 1) (den m p) (2^p) D
      a b w d e f u v (hpos 1) (pow_pos (by decide : 0 < 2) _)
      hx hy (hbc hp) (hfp hp) hd (by omega) (by omega) hdet
  have hKL : 4*K ≤ L := hk
  have hD : D ≤ L := by
    by_cases hsmall : L < h j
    · have hDj : D = X (j+2) := by simp [D,W,hsmall]
      have hDp : 0 < D := by rw [hDj]; exact hpos _
      have hb' : h j*D ≤ 4*X 1 := by rw [hDj]; exact hb j
      have hlt := Nat.mul_lt_mul_of_pos_right
        (show 4*K < h j by omega) hDp
      have hlow : 4*X 1 ≤ 4*K*D := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ hmain
      omega
    · have hDj : D = h j := by simp [D,W,hsmall]
      omega
  exact le_trans hmain (le_trans
    (Nat.mul_le_mul (show K ≤ L by omega) hD) hL)

end OMA

open OMA OMA.S_oeis_a351871 Finset

set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_oeis_a351871_R1_H1_R1_H2_R3.H1 := by
  intro a b p ha hb hp hcycle
  let t := term a b
  have both : ∀ n, 0 < (st a b n).1 ∧ 0 < (st a b n).2 := by
    intro n
    induction n with
    | zero => exact ⟨ha,hb⟩
    | succ n ih =>
      rw [st]
      exact ⟨ih.2, Nat.add_pos_left (Nat.gcd_pos_of_pos_left _ ih.1) _⟩
  have tpos : ∀ n, 0 < t n := fun n => (both n).1
  have per : ∀ n, st a b (n+p) = st a b n := by
    intro n
    induction n with
    | zero => simpa [st] using hcycle
    | succ n ih =>
      rw [Nat.succ_add]
      simp only [st,ih]
  have tper : ∀ n, t (n+p) = t n := by
    intro n
    exact congrArg Prod.fst (per n)
  have trec : ∀ n, t (n+2) = Nat.gcd (t n) (t (n+1)) +
      (t n+t (n+1))/Nat.gcd (t n) (t (n+1)) := by
    intro n
    rfl
  obtain ⟨j,hj,hmax⟩ := exists_max_image (range p)
    (fun n => t (n+1)) ⟨0,mem_range.mpr hp⟩
  have dom : ∀ n, t (n+1) ≤ t (j+1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < p
      · exact hmax n (mem_range.mpr hn)
      · have ht := ih (n-p) (by omega)
        calc
          t (n+1) = t (n-p+1+p) := by congr 1; omega
          _ = t (n-p+1) := tper _
          _ ≤ t (j+1) := ht
  have dom' : ∀ n, t n ≤ t (j+1) := by
    intro n
    calc
      t n = t (n+p) := (tper n).symm
      _ = t (n+p-1+1) := by congr 1; omega
      _ ≤ t (j+1) := dom _
  let X := fun n => t (j+n)
  have xmax : ∀ n, X n ≤ X 1 := fun n => dom' (j+n)
  have x0 : X p = X 0 := by
    unfold X
    simpa using tper j
  have x1 : X (p+1) = X 1 := by
    unfold X
    rw [show j+(p+1) = j+1+p by omega]
    exact tper _
  have xr : ∀ n, X (n+2) = Nat.gcd (X n) (X (n+1)) +
      (X n+X (n+1))/Nat.gcd (X n) (X (n+1)) := by
    intro n
    unfold X
    simpa only [Nat.add_assoc] using trec (j+n)
  have bound := cycle_bound X p hp (fun n => tpos (j+n)) xmax x0 x1 xr
  intro i
  exact le_trans (dom' i) bound
