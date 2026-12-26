import OMAReductions.R_oeis_a370047_R1

-- Credit: @tibbar213
-- Source: https://oeis.org/A370047

namespace OMA.R_oeis_a370047_R1_H2_R1

open OMA.S_oeis_a370047 OMA.R_oeis_a370047_R1

private lemma head (n : ℕ) : a (n+2) = (terms n).getD 0 0 := by
  unfold a
  rw [if_neg (by omega)]
  obtain ⟨s,hs⟩ := rev_prefix n 2
  rw [hs,List.getD_append _ _ _ _ (by rw [List.length_reverse,(inv n).2.2.2]; omega)]
  have len := (inv n).2.2.2
  rw [List.getD_eq_getElem _ _ (by rw [List.length_reverse,len]; omega),
    List.getElem_reverse,List.getD_eq_getElem _ _ (by omega)]
  congr 1
  all_goals have := (inv n).2.2.2; omega

private lemma next_eq (n : ℕ) : a (n+3) = next (terms n) := by
  rw [head (n+1),terms_succ,List.getD_cons_zero]

private lemma occurs {x : ℕ} (n : ℕ) (hx : x ∈ terms n) : ∃ i, a (i+2) = x ∨ x = 1 := by
  induction n with
  | zero =>
    refine ⟨0,?_⟩
    rw [head]
    simp [terms] at hx ⊢
    omega
  | succ n ih =>
    rw [terms_succ,List.mem_cons] at hx
    rcases hx with h|h
    · exact ⟨n+1,Or.inl ((next_eq n).trans h.symm)⟩
    · exact ih h

private lemma factor {x y d : ℕ} (h : 1 < d) (hx : 0 < x) (u : d ∣ x) (v : d ∣ y) :
    1 < Nat.gcd x y := h.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left y hx) (Nat.dvd_gcd u v))

private lemma large (k : ℕ) : ∃ N, ∀ n ≥ N, k < a (n+2) := by
  have inj : Function.Injective (fun i => a (i+2)) := by
    intro i j h
    have := a_inj (n := i+2) (n' := j+2) (by omega) (by omega) h
    omega
  exact Filter.tendsto_atTop_atTop.mp inj.nat_tendsto_atTop (k+1)

private lemma selectOrSeen {n y d e : ℕ} (hy : 1 < y) (hd : 1 < d) (he : 1 < e)
    (dx : d ∣ a (n+2)) (ex : e ∣ sopfr (a (n+2))) (dy : d ∣ y) (ey : e ∣ sopfr y) :
    (∃ i, a (i+2) = y) ∨ a (n+3) ≤ y := by
  by_cases seen : y ∈ terms n
  · obtain ⟨i,h|h⟩ := occurs n seen
    · exact Or.inl ⟨i,h⟩
    · omega
  rw [head] at dx ex
  right
  rw [next_eq]
  exact Nat.sInf_le (s := {k | 0 < k ∧ k ∉ terms n ∧ 1 < Nat.gcd k ((terms n).getD 0 0) ∧
    1 < Nat.gcd (sopfr k) (sopfr ((terms n).getD 0 0))})
    ⟨by omega,seen,factor hd (by omega) dy dx,
      factor he (by have := two_le_sopfr hy; omega) ey ex⟩

/-- A pair of nontrivial divisors recurring together forces every member of their class. -/
private lemma force {d e y : ℕ} (hd : 1 < d) (he : 1 < e) (hy : 1 < y)
    (dy : d ∣ y) (ey : e ∣ sopfr y)
    (often : ∀ N : ℕ, ∃ n ≥ N, d ∣ a (n+2) ∧ e ∣ sopfr (a (n+2))) : ∃ i, a (i+2) = y := by
  obtain ⟨N,hN⟩ := large y
  obtain ⟨n,hn,u,v⟩ := often N
  exact (selectOrSeen hy hd he u v dy ey).resolve_right (not_le.mpr (hN (n+1) (by omega)))

/-- Large powers of d*m carry both sets of divisors, so they connect the two classes. -/
theorem all_from_pair {d e : ℕ} (hd : 1 < d) (he : 1 < e)
    (often : ∀ N : ℕ, ∃ n ≥ N, d ∣ a (n+2) ∧ e ∣ sopfr (a (n+2)))
    (m : ℕ) (hm : 1 < m) : ∃ n, a (n+2) = m := by
  have sm := two_le_sopfr hm
  apply force hm sm hm (dvd_refl _) (dvd_refl _)
  intro N
  let B := (terms N).sum
  let r := e * sopfr m * (B+1)
  have big : B < r := Nat.lt_succ_self _ |>.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  have b : 1 < d*m := hd.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  have val : r < (d*m)^r := Nat.lt_pow_self b
  have dr : d ∣ (d*m)^r := (dvd_mul_right _ _).trans (dvd_pow_self _ (by omega))
  have mr : m ∣ (d*m)^r := (dvd_mul_left _ _).trans (dvd_pow_self _ (by omega))
  have sum : e * sopfr m ∣ sopfr ((d*m)^r) := by
    rw [sopfr_pow _ (by omega)]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  obtain ⟨i,hi⟩ := force hd he (by omega) dr ((dvd_mul_right _ _).trans sum) often
  refine ⟨i,?_,hi.symm ▸ mr,?_⟩
  · by_contra! h
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h.le
    obtain ⟨s,hs⟩ := rev_prefix i k
    have hmem : a (i+2) ∈ terms N := by
      rw [hk,← List.mem_reverse,hs]
      apply List.mem_append_left
      rw [List.mem_reverse,head,List.getD_eq_getElem _ _ (by rw [(inv i).2.2.2]; omega)]
      exact List.getElem_mem _
    have : a (i+2) ≤ B := List.le_sum_of_mem hmem
    omega
  · rw [hi]; exact (dvd_mul_left _ _).trans sum

open Filter

/-- Use 2 and 3 to prescribe a positive sum of prime factors in any residue class. -/
private lemma multiplier {p e : ℕ} (hp : p.Prime) (he : 1 < e) :
    ∃ c : ℕ, 2 ≤ c ∧ c ≤ 3 ^ (4*e) ∧ 2 ∣ c ∧ e ∣ sopfr (p*c) := by
  let t := 4*e - p%e
  let i := t/2 - t%2
  let j := t%2
  have r := Nat.mod_lt p (by omega : 0 < e)
  have ht : 1 ≤ i ∧ 2*i + 3*j = t ∧ i+j ≤ 4*e := by unfold i j t; omega
  have dv : 2 ∣ 2^i * 3^j := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  refine ⟨2^i * 3^j,Nat.le_of_dvd (by positivity) dv,?_,dv,?_⟩
  · calc
      _ ≤ 3^i * 3^j := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) ht.2.2
  · have sp : sopfr p = p := by simp [sopfr, Nat.primeFactorsList_prime hp]
    rw [sopfr_mul hp.ne_zero (by positivity),sp,sopfr_mul (by positivity) (by positivity),
      sopfr_pow _ (by decide),sopfr_pow _ (by decide),show sopfr 2 = 2 by simp [sopfr],
      show sopfr 3 = 3 by simp [sopfr,Nat.primeFactorsList_prime Nat.prime_three]]
    refine ⟨p/e+4,?_⟩
    have := Nat.mod_add_div p e
    rw [Nat.mul_add e]
    unfold t at ht
    omega

private lemma pair_below {x y c p q : ℕ} (hy : 1 < y)
    (h : 1 < Nat.gcd x y) (small : y ≤ x.minFac*c)
    (hq : 1 < q) (dq : q ∣ sopfr y) (hc : c ≤ p) (hb : q ≤ p) : y.minFac ≤ p := by
  by_cases prime : y.Prime
  · have sy : sopfr y = y := by simp [sopfr, Nat.primeFactorsList_prime prime]
    rw [sy] at dq
    exact (Nat.minFac_le_of_dvd hq dq).trans hb
  let g := (Nat.gcd x y).minFac
  have pg : g.Prime := Nat.minFac_prime (by omega)
  have dg : g ∣ Nat.gcd x y := Nat.minFac_dvd _
  obtain ⟨r,hr⟩ := dg.trans (Nat.gcd_dvd_right x y)
  have hmin : x.minFac ≤ g := Nat.minFac_le_of_dvd pg.two_le (dg.trans (Nat.gcd_dvd_left x y))
  have hrle : r ≤ c := by
    apply Nat.le_of_mul_le_mul_left _ pg.pos
    exact (hr.ge.trans small).trans (Nat.mul_le_mul_right _ hmin)
  have h2 : 2 ≤ r := by
    have r0 : r ≠ 0 := by intro e; rw [e,mul_zero] at hr; omega
    have r1 : r ≠ 1 := by intro e; rw [e,mul_one] at hr; exact prime (hr.symm ▸ pg)
    omega
  exact (Nat.minFac_le_of_dvd h2 (show r ∣ y from ⟨g,hr.trans (Nat.mul_comm _ _)⟩)).trans (hrle.trans hc)

private lemma term_gt (n : ℕ) : 1 < a (n+2) := by
  rw [head]; exact (inv n).2.2.1

private lemma adjacent (n : ℕ) : 1 < Nat.gcd (a (n+2)) (a (n+3)) := by
  rw [next_eq,head,Nat.gcd_comm]
  exact (next_spec (inv n).2.2.1).2.2.1

/-- A visit by two consecutive sums with small prime divisors produces a term
with both prime divisors bounded, either in the past or at the next step. -/
private lemma visit (B N n : ℕ) (hN : (terms N).sum < (a (n+2)).minFac) (hn : N ≤ n)
    (u : (sopfr (a (n+2))).minFac ≤ B) (v : (sopfr (a (n+3))).minFac ≤ B) :
    ∃ i ≥ N, (a (i+2)).minFac ≤ 3^(4*B) + B + 2 ∧ (sopfr (a (i+2))).minFac ≤ B := by
  let p := (a (n+2)).minFac
  let e := (sopfr (a (n+2))).minFac
  have hp : p.Prime := Nat.minFac_prime (term_gt n).ne'
  have he : 1 < e := (Nat.minFac_prime (show 1 < sopfr (a (n+2)) from two_le_sopfr (term_gt n)).ne').two_le
  obtain ⟨c,hc,cb,even,div⟩ := multiplier hp he
  have hb : c ≤ 3^(4*B) := cb.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ u))
  have pc : p ≤ p*c := Nat.le_mul_of_pos_right _ (by omega)
  rcases selectOrSeen (n := n) (hp.one_lt.trans_le pc) hp.one_lt he (Nat.minFac_dvd _)
      (Nat.minFac_dvd _) (dvd_mul_right p c) div with ⟨i,hi⟩|small
  · refine ⟨i,?_,?_,?_⟩
    · by_contra! h
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h.le
      obtain ⟨s,hs⟩ := rev_prefix i k
      have hmem : a (i+2) ∈ terms N := by
        rw [hk,← List.mem_reverse,hs]
        apply List.mem_append_left
        rw [List.mem_reverse,head,List.getD_eq_getElem _ _ (by rw [(inv i).2.2.2]; omega)]
        exact List.getElem_mem _
      have := List.le_sum_of_mem hmem
      change (terms N).sum < p at hN
      omega
    · rw [hi]
      apply le_trans (Nat.minFac_le_of_dvd (le_refl 2) (dvd_mul_of_dvd_right even p))
      omega
    · rw [hi]; exact (Nat.minFac_le_of_dvd he div).trans u
  · refine ⟨n+1,by omega,?_,v⟩
    have hq : 1 < (sopfr (a (n+3))).minFac :=
      (Nat.minFac_prime (show 1 < sopfr (a (n+3)) from two_le_sopfr (term_gt (n+1))).ne').two_le
    exact pair_below (term_gt (n+1)) (adjacent n) small hq (Nat.minFac_dvd _) (by omega) (by omega)

/-- A uniform bound at both coordinates yields a recurring fixed pair. -/
theorem all_from_bounds (D E : ℕ) (often : ∀ N, ∃ n ≥ N,
    (a (n+2)).minFac ≤ D ∧ (sopfr (a (n+2))).minFac ≤ E) :
    ∀ m, 1 < m → ∃ n, a (n+2) = m := by
  have many : ∃ᶠ n : ℕ in atTop, ∃ d : Fin (D+1), ∃ e : Fin (E+1),
      1 < d.val ∧ 1 < e.val ∧ d.val ∣ a (n+2) ∧ e.val ∣ sopfr (a (n+2)) := by
    apply frequently_atTop.mpr
    intro N
    obtain ⟨n,hn,d,e⟩ := often N
    exact ⟨n,hn,⟨_,Nat.lt_succ_of_le d⟩,⟨_,Nat.lt_succ_of_le e⟩,
      (Nat.minFac_prime (term_gt n).ne').two_le,
      (Nat.minFac_prime (show 1 < sopfr (a (n+2)) from two_le_sopfr (term_gt n)).ne').two_le,
      Nat.minFac_dvd _,Nat.minFac_dvd _⟩
  obtain ⟨d,h⟩ := frequently_exists.mp many
  obtain ⟨e,h⟩ := frequently_exists.mp h
  have h' := frequently_atTop.mp h
  obtain ⟨_,_,hd,he,_⟩ := h' 0
  apply all_from_pair hd he
  intro N
  obtain ⟨n,hn,_,_,u,v⟩ := h' N
  exact ⟨n,hn,u,v⟩

theorem sums_suffice (B : ℕ) (often : ∀ N, ∃ n ≥ N,
    (sopfr (a (n+2))).minFac ≤ B ∧ (sopfr (a (n+3))).minFac ≤ B) :
    ∀ m, 1 < m → ∃ n, a (n+2) = m := by
  by_cases freq : ∃ D : ℕ, ∀ N, ∃ n ≥ N,
      (a (n+2)).minFac ≤ D ∧ (sopfr (a (n+2))).minFac ≤ B
  · obtain ⟨D,hD⟩ := freq
    exact all_from_bounds D B hD
  push Not at freq
  apply all_from_bounds (3^(4*B)+B+2) B
  intro N
  obtain ⟨M,hM⟩ := freq (terms N).sum
  obtain ⟨n,hn,u,v⟩ := often (max M N)
  have low : (terms N).sum < (a (n+2)).minFac := by
    by_contra! bad
    exact (hM n (by omega) bad).not_ge u
  exact visit B N n low (by omega) u v

open Finset

/-- A finite counting principle. Each exceptional integer spoils at most two edges of
an injective path, once at the left endpoint and once at the right endpoint. -/
theorem count_edges (B X N C : ℕ) (I : Finset ℕ)
    (sizeI : X ≤ C * I.card)
    (small : ∀ i ∈ I, N ≤ i ∧ a (i+2) < X ∧ a (i+3) < X)
    (rare : (2*C) * ((range X).filter (fun m => B < (sopfr m).minFac)).card < X) :
    ∃ i ≥ N, (sopfr (a (i+2))).minFac ≤ B ∧ (sopfr (a (i+3))).minFac ≤ B := by
  let S := (range X).filter fun m => B < (sopfr m).minFac
  let L := I.filter fun i => B < (sopfr (a (i+2))).minFac
  let R := I.filter fun i => B < (sopfr (a (i+3))).minFac
  have left : L.card ≤ S.card := by
    apply card_le_card_of_injOn (fun i => a (i+2))
    · intro i hi
      obtain ⟨u,v⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (small i u).2.1,v⟩
    · intro i _ j _ he
      have := a_inj (n := i+2) (n' := j+2) (by omega) (by omega) he
      omega
  have right : R.card ≤ S.card := by
    apply card_le_card_of_injOn (fun i => a (i+3))
    · intro i hi
      obtain ⟨u,v⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (small i u).2.2,v⟩
    · intro i _ j _ he
      have := a_inj (n := i+3) (n' := j+3) (by omega) (by omega) he
      omega
  by_contra! bad
  have cover : I ⊆ L ∪ R := by
    intro i hi
    by_cases b : B < (sopfr (a (i+2))).minFac
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hi,b⟩))
    exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hi,bad i (small i hi).1 (le_of_not_gt b)⟩))
  have cnt : I.card ≤ 2*S.card := by
    have := (card_le_card cover).trans (card_union_le L R)
    omega
  apply rare.not_ge
  calc
    X ≤ C * I.card := sizeI
    _ ≤ C * (2*S.card) := Nat.mul_le_mul_left _ cnt
    _ = 2*C*S.card := by ring

/-- At arbitrarily large scales a positive proportion of short edges survives
in every tail. No growth bound on individual terms or particular indices is required. -/
def H1 : Prop := ∃ C : ℕ, ∀ N : ℕ, ∃ X ≥ N, ∃ I : Finset ℕ,
  X ≤ C * I.card ∧ ∀ i ∈ I, N ≤ i ∧ a (i+2) < X ∧ a (i+3) < X

/-- An arithmetic density estimate independent of the greedy walk. -/
def H2 : Prop := ∀ K : ℕ, ∃ B M : ℕ, ∀ X ≥ M,
  K * ((Finset.range X).filter (fun m => B < (sopfr m).minFac)).card < X

theorem main : H1 → H2 → OMA.R_oeis_a370047_R1.H2 := by
  rintro ⟨C,edges⟩ sieve m hm
  obtain ⟨B,M,hB⟩ := sieve (2*C)
  have many : ∀ N, ∃ i ≥ N, (sopfr (a (i+2))).minFac ≤ B ∧
      (sopfr (a (i+3))).minFac ≤ B := by
    intro N
    obtain ⟨X,hX,I,sizeI,small⟩ := edges (max M N)
    apply count_edges B X N C I sizeI _ (hB X (by omega))
    intro i hi
    obtain ⟨hi',u,v⟩ := small i hi
    exact ⟨by omega,u,v⟩
  obtain ⟨i,h⟩ := sums_suffice B many m (by omega)
  exact ⟨i+2,h⟩

end OMA.R_oeis_a370047_R1_H2_R1
