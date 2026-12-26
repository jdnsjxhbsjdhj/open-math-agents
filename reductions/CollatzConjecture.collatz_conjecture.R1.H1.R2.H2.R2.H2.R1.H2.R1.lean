import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1
import Mathlib

-- Credit: @TheBeems

/-! Exact affine common-tail certificates cover 181 classes mod 73728 and 28 classes mod 124416. The resulting reduction keeps the original leaf for the two residual sets. All certificates apply to every eligible starting value, not samples. -/
namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1
open CollatzConjecture

private theorem affine_eval (z t : ℕ) (p : ℕ × ℕ) :
    let f : ℕ × ℕ → ℕ × ℕ := fun a =>
      if a.2 % 2 = 0 then (a.1 / 2, a.2 / 2) else (3*a.1, 3*a.2+1)
    (∀ j : Fin t, ((f^[j.val]) p).1 % 2 = 0) →
    (collatzStep^[t]) (p.1*z+p.2) = ((f^[t]) p).1*z + ((f^[t]) p).2 := by
  intro f h
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    have hp : p.1 % 2 = 0 := by
      simpa using h ⟨0, Nat.zero_lt_succ t⟩
    have hx : (p.1*z+p.2)%2=p.2%2 := by
      rw [Nat.add_mod, Nat.mul_mod, hp]
      simp
    have he : collatzStep (p.1*z+p.2) = (f p).1*z+(f p).2 := by
      by_cases hb : p.2 % 2 = 0
      · have ha : p.1 = 2 * (p.1/2) := by omega
        have hb' : p.2 = 2 * (p.2/2) := by omega
        have hsum : p.1*z+p.2 = 2*(p.1/2*z+p.2/2) := by
          calc
            _ = (2*(p.1/2))*z+2*(p.2/2) := by rw [←ha, ←hb']
            _ = _ := by ring
        rw [collatzStep, if_pos (Nat.even_iff.mpr (hx.trans hb))]
        change (p.1*z+p.2)/2 = (if p.2%2=0 then (p.1/2,p.2/2) else (3*p.1,3*p.2+1)).1*z +
          (if p.2%2=0 then (p.1/2,p.2/2) else (3*p.1,3*p.2+1)).2
        rw [if_pos hb, hsum]
        exact Nat.mul_div_cancel_left _ (by decide)
      · rw [collatzStep, if_neg (fun hEven => hb (hx.symm.trans (Nat.even_iff.mp hEven)))]
        change 3*(p.1*z+p.2)+1 = (if p.2%2=0 then (p.1/2,p.2/2) else (3*p.1,3*p.2+1)).1*z +
          (if p.2%2=0 then (p.1/2,p.2/2) else (3*p.1,3*p.2+1)).2
        rw [if_neg hb]
        simp
        ring
    have hnext : ∀ j : Fin t, ((f^[j.val]) (f p)).1 % 2 = 0 := by
      intro j
      have hh := h ⟨j.val+1, by omega⟩
      simpa only [Function.iterate_succ_apply] using hh
    rw [Function.iterate_succ_apply, he, ih (f p) hnext, Function.iterate_succ_apply]

private theorem shared_cert (M r A B i j k z : ℕ)
    (hz : k ≤ z) (hA : A ≤ M) (hpos : 0 < A*k+B)
    (hlt : A*k+B < M*k+r) (h3A : A%3=0) (h3B : B%3≠0) :
    let f : ℕ × ℕ → ℕ × ℕ := fun a =>
      if a.2 % 2 = 0 then (a.1 / 2, a.2 / 2) else (3*a.1, 3*a.2+1)
    (∀ l : Fin i, ((f^[l.val]) (M,r)).1 % 2 = 0) →
    (∀ l : Fin j, ((f^[l.val]) (A,B)).1 % 2 = 0) →
    (f^[i]) (M,r) = (f^[j]) (A,B) →
    ∃ m u v : ℕ, 0 < m ∧ m < M*z+r ∧ m%3≠0 ∧
      (collatzStep^[u]) (M*z+r) = (collatzStep^[v]) m := by
  intro f hi hj hmeet
  refine ⟨A*z+B,i,j,?_,?_,?_,?_⟩
  · exact hpos.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left A hz) B)
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hz
    rw [Nat.mul_add,Nat.mul_add]
    have hw := Nat.mul_le_mul_right w hA
    omega
  · rw [Nat.add_mod,Nat.mul_mod,h3A]
    simpa using h3B
  · have h1 := affine_eval z i (M,r) hi
    have h2 := affine_eval z j (A,B) hj
    change (collatzStep^[i]) (M*z+r) = ((f^[i]) (M,r)).1*z+((f^[i]) (M,r)).2 at h1
    change (collatzStep^[j]) (A*z+B) = ((f^[j]) (A,B)).1*z+((f^[j]) (A,B)).2 at h2
    rw [h1,h2,hmeet]


private theorem residue_cert (M r A B i j k n : ℕ)
    (hn : 300 < n) (hr : n % M = r)
    (hk : k=0 ∨ (k=1 ∧ r≤300))
    (hA : A≤M) (hpos : 0 < A*k+B) (hlt : A*k+B<M*k+r)
    (h3A : A%3=0) (h3B : B%3≠0) :
    let f : ℕ × ℕ → ℕ × ℕ := fun a =>
      if a.2 % 2 = 0 then (a.1 / 2, a.2 / 2) else (3*a.1, 3*a.2+1)
    (∀ l : Fin i, ((f^[l.val]) (M,r)).1%2=0) →
    (∀ l : Fin j, ((f^[l.val]) (A,B)).1%2=0) →
    (f^[i]) (M,r) = (f^[j]) (A,B) →
    ∃ m u v : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ (collatzStep^[u]) n = (collatzStep^[v]) m := by
  intro f hi hj hmeet
  have he : n=M*(n/M)+r := by
    have hh := Nat.mod_add_div n M
    rw [hr] at hh
    omega
  have hmin : k ≤ n/M := by
    rcases hk with h|⟨h,hrle⟩
    · rw [h]
      exact Nat.zero_le _
    · rw [h]
      by_cases hz : n/M=0
      · rw [hz,mul_zero,zero_add] at he
        omega
      · exact Nat.pos_of_ne_zero hz
  obtain ⟨m,u,v,hm,hml,h3,ht⟩ := shared_cert M r A B i j k (n/M) hmin hA hpos hlt h3A h3B hi hj hmeet
  exact ⟨m,u,v,hm,by rwa [he],h3,by rwa [he]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem covered73728 (n : ℕ) (hn : 300 < n) (h : n%73728 ∈ ([347,815,1535,1607,1787,1823,2075,2471,2975,3119,3911,4091,4199,4379,4955,6215,6431,6683,7079,7259,8447,8699,8735,8807,8987,9383,9563,10031,10175,10823,11687,11867,12443,13307,13991,14063,14171,14567,14639,15431,15647,15899,16295,17519,17663,17915,17951,18779,19247,19967,20039,20219,20903,21407,21551,21659,22127,22343,22811,23387,23783,24863,25115,25511,26303,26879,27131,27167,27239,27995,28463,29255,29435,30119,30191,30299,30623,30875,30911,31559,32423,32999,33071,33791,34043,34079,34331,34799,35375,36095,36167,36347,36455,36635,37211,37679,38399,38471,38651,38687,39335,39515,39839,39983,40559,40775,41243,41639,42287,43259,43295,43547,45311,45383,45563,45671,45851,46427,46895,47687,48551,48731,49343,49775,50171,50855,51503,52295,52511,52763,53231,53375,54527,54779,55643,55967,56111,56831,56903,57083,57119,57767,58415,58559,58991,59207,59423,59675,60251,61727,61799,61979,62375,62447,63131,63743,63995,64031,64859,65255,65327,66119,66335,66983,67163,67631,67739,67775,68603,69287,69863,70655,70727,70907,70943,71195,71663,72095,72959,73031,73211] : List ℕ)) :
  ∃ m u v : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ (collatzStep^[u]) n = (collatzStep^[v]) m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact residue_cert 73728 347 52488 248 16 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 815 52488 581 16 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 1535 55296 1151 19 16 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 1607 34992 763 15 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 1787 52488 1273 17 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 1823 26244 649 18 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 2075 59049 1663 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 2471 52488 1760 16 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 2975 39366 1589 19 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 3119 52488 2221 17 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 3911 52488 2785 17 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 4091 39366 2185 20 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 4199 59049 3364 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 4379 62208 3695 18 10 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 4955 59049 3970 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 6215 39366 3319 20 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 6431 52488 4579 16 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 6683 62208 5639 16 8 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 7079 59049 5671 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 7259 59049 5815 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 8447 55296 6335 17 14 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 8699 34992 4129 15 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 8735 59049 6997 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 8807 39366 4703 19 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 8987 62208 7583 20 12 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 9383 59049 7516 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 9563 52488 6809 16 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 10031 52488 7142 16 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 10175 59049 8150 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 10823 34992 5137 15 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 11687 52488 8321 16 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 11867 52488 8449 17 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 12443 59049 9967 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 13307 39366 7106 19 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 13991 52488 9961 17 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 14063 59049 11264 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 14171 39366 7567 20 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 14567 59049 11668 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 14639 39366 7817 19 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 15431 39366 8240 19 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 15647 52488 11140 16 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 15899 62208 13415 16 8 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 16295 39366 8701 20 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 17519 59049 14032 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 17663 55296 13247 17 14 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 17915 34992 8503 15 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 17951 59049 14378 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 18779 52488 13370 16 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 19247 52488 13703 16 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 19967 55296 14975 19 16 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 20039 34992 9511 15 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 20219 52488 14395 17 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 20903 52488 14882 16 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 21407 59049 17146 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 21551 52488 15343 17 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 21659 59049 17348 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 22127 39366 11815 19 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 22343 52488 15907 17 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 22811 62208 19247 18 10 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 23387 39366 12488 19 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 23783 59049 19049 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 24863 52488 17701 16 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 25115 62208 21191 16 8 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 25511 39366 13622 19 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 26303 59049 21067 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 26879 55296 20159 17 14 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 27131 34992 12877 15 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 27167 39366 14506 19 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 27239 59049 21817 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 27995 52488 19931 16 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 28463 52488 20264 16 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 29255 34992 13885 15 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 29435 59049 23576 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 30119 52488 21443 16 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 30191 59049 24181 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 30299 52488 21571 17 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 30623 39366 16351 20 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 30875 39366 16486 19 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 30911 26244 11003 18 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 31559 59049 25277 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 32423 52488 23083 17 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 32999 39366 17620 19 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 33071 59049 26488 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 33791 55296 25343 21 18 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 34043 69984 32315 19 6 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 34079 52488 24262 16 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 34331 62208 28967 16 8 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 34799 39366 18581 19 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 35375 59049 28333 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 36095 55296 27071 17 14 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 36167 69984 34331 19 6 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 36347 34992 17251 15 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 36455 39366 19465 20 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 36635 62208 30911 22 14 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 37211 52488 26492 16 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 37679 52488 26825 16 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 38399 55296 28799 19 16 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 38471 34992 18259 15 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 38651 52488 27517 17 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 38687 26244 13771 18 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 39335 52488 28004 16 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 39515 59049 31649 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 39839 39366 21272 19 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 39983 52488 28465 17 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 40559 59049 32485 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 40775 52488 29029 17 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 41243 62208 34799 18 10 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 41639 59049 33350 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 42287 39366 22579 20 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 43259 69984 41063 21 8 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 43295 52488 30823 16 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 43547 62208 36743 16 8 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 45311 55296 33983 17 14 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 45383 69984 43079 21 8 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 45563 34992 21625 15 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 45671 39366 24386 19 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 45851 62208 38687 20 12 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 46427 52488 33053 16 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 46895 52488 33386 16 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 47687 34992 22633 15 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 48551 52488 34565 16 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 48731 52488 34693 17 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 49343 59049 39520 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 49775 59049 39866 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 50171 39366 26789 19 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 50855 52488 36205 17 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 51503 39366 27500 19 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 52295 39366 27923 19 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 52511 52488 37384 16 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 52763 62208 44519 16 8 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 53231 59049 42634 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 53375 39366 28499 20 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 54527 55296 40895 17 14 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 54779 34992 25999 15 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 55643 52488 39614 16 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 55967 59049 44825 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 56111 52488 39947 16 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 56831 55296 42623 19 16 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 56903 34992 27007 15 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 57083 52488 40639 17 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 57119 59049 45748 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 57767 52488 41126 16 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 58415 52488 41587 17 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 58559 39366 31267 20 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 58991 39366 31498 19 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 59207 52488 42151 17 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 59423 59049 47593 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 59675 62208 50351 18 10 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 60251 39366 32171 19 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 61727 52488 43945 16 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 61799 59049 49496 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 61979 62208 52295 16 8 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 62375 39366 33305 19 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 62447 39366 33343 20 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 63131 59049 50563 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 63743 55296 47807 17 14 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 63995 34992 30373 15 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 64031 39366 34189 19 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 64859 52488 46175 16 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 65255 59049 52264 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 65327 52488 46508 16 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 66119 34992 31381 15 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 66335 39366 35419 20 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 66983 52488 47687 16 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 67163 52488 47815 17 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 67631 59049 54167 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 67739 39366 36169 19 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 67775 26244 24125 18 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 68603 59049 54946 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 69287 52488 49327 17 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 69863 39366 37303 19 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 70655 55296 52991 21 18 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 70727 59049 56647 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 70907 69984 67307 19 6 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 70943 52488 50506 16 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 71195 62208 60071 16 8 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 71663 39366 38264 19 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 72095 59049 57742 21 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 72959 55296 54719 17 14 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 73031 69984 69323 19 6 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 73728 73211 34992 34747 15 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem covered124416 (n : ℕ) (hn : 300 < n) (h : n%124416 ∈ ([2075,7259,10823,18599,22811,23783,31559,34151,39335,40955,48731,53915,54887,61691,64283,65255,69467,73031,80807,85019,93767,95387,96359,101543,103163,110939,117095,123899] : List ℕ)) :
  ∃ m u v : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ (collatzStep^[u]) n = (collatzStep^[v]) m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact residue_cert 124416 2075 98304 1639 6 16 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 124416 7259 98304 5735 6 16 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 124416 10823 98304 8551 8 18 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 124416 18599 98304 14695 8 18 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 124416 22811 98304 18023 6 16 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 124416 23783 98304 18791 8 18 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 124416 31559 98304 24935 8 18 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 124416 34151 98304 26983 8 18 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 124416 39335 98304 31079 8 18 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 124416 40955 98304 32359 6 16 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 124416 48731 98304 38503 6 16 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 124416 53915 98304 42599 6 16 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 124416 54887 98304 43367 8 18 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 124416 61691 98304 48743 6 16 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 124416 64283 98304 50791 6 16 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 124416 65255 98304 51559 8 18 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 124416 69467 98304 54887 6 16 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 124416 73031 98304 57703 8 18 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 124416 80807 98304 63847 8 18 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 124416 85019 98304 67175 6 16 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 124416 93767 98304 74087 8 18 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 124416 95387 98304 75367 6 16 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 124416 96359 98304 76135 8 18 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 124416 101543 98304 80231 8 18 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 124416 103163 98304 81511 6 16 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 124416 110939 98304 87655 6 16 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 124416 117095 98304 92519 8 18 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 124416 123899 98304 97895 6 16 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n%4608 ∈ ([167,239,347,671,743,815,959,1535,1607,1787,1823,1895,2075,2471]:List ℕ) → n%73728 ∉ ([347,815,1535,1607,1787,1823,2075,2471,2975,3119,3911,4091,4199,4379,4955,6215,6431,6683,7079,7259,8447,8699,8735,8807,8987,9383,9563,10031,10175,10823,11687,11867,12443,13307,13991,14063,14171,14567,14639,15431,15647,15899,16295,17519,17663,17915,17951,18779,19247,19967,20039,20219,20903,21407,21551,21659,22127,22343,22811,23387,23783,24863,25115,25511,26303,26879,27131,27167,27239,27995,28463,29255,29435,30119,30191,30299,30623,30875,30911,31559,32423,32999,33071,33791,34043,34079,34331,34799,35375,36095,36167,36347,36455,36635,37211,37679,38399,38471,38651,38687,39335,39515,39839,39983,40559,40775,41243,41639,42287,43259,43295,43547,45311,45383,45563,45671,45851,46427,46895,47687,48551,48731,49343,49775,50171,50855,51503,52295,52511,52763,53231,53375,54527,54779,55643,55967,56111,56831,56903,57083,57119,57767,58415,58559,58991,59207,59423,59675,60251,61727,61799,61979,62375,62447,63131,63743,63995,64031,64859,65255,65327,66119,66335,66983,67163,67631,67739,67775,68603,69287,69863,70655,70727,70907,70943,71195,71663,72095,72959,73031,73211]:List ℕ) → n%124416 ∉ ([2075,7259,10823,18599,22811,23783,31559,34151,39335,40955,48731,53915,54887,61691,64283,65255,69467,73031,80807,85019,93767,95387,96359,101543,103163,110939,117095,123899]:List ℕ) → (∃ B : ℕ, ∀ t : ℕ, (collatzStep^[t]) n ≤ B) ∨ (∃ m i j : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ (collatzStep^[i]) n = (collatzStep^[j]) m)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n%4608 ∈ ([2543,2651,2687,2975,3119,3227,3263,3695,3839,3911,4091,4127,4199,4379]:List ℕ) → n%73728 ∉ ([347,815,1535,1607,1787,1823,2075,2471,2975,3119,3911,4091,4199,4379,4955,6215,6431,6683,7079,7259,8447,8699,8735,8807,8987,9383,9563,10031,10175,10823,11687,11867,12443,13307,13991,14063,14171,14567,14639,15431,15647,15899,16295,17519,17663,17915,17951,18779,19247,19967,20039,20219,20903,21407,21551,21659,22127,22343,22811,23387,23783,24863,25115,25511,26303,26879,27131,27167,27239,27995,28463,29255,29435,30119,30191,30299,30623,30875,30911,31559,32423,32999,33071,33791,34043,34079,34331,34799,35375,36095,36167,36347,36455,36635,37211,37679,38399,38471,38651,38687,39335,39515,39839,39983,40559,40775,41243,41639,42287,43259,43295,43547,45311,45383,45563,45671,45851,46427,46895,47687,48551,48731,49343,49775,50171,50855,51503,52295,52511,52763,53231,53375,54527,54779,55643,55967,56111,56831,56903,57083,57119,57767,58415,58559,58991,59207,59423,59675,60251,61727,61799,61979,62375,62447,63131,63743,63995,64031,64859,65255,65327,66119,66335,66983,67163,67631,67739,67775,68603,69287,69863,70655,70727,70907,70943,71195,71663,72095,72959,73031,73211]:List ℕ) → n%124416 ∉ ([2075,7259,10823,18599,22811,23783,31559,34151,39335,40955,48731,53915,54887,61691,64283,65255,69467,73031,80807,85019,93767,95387,96359,101543,103163,110939,117095,123899]:List ℕ) → (∃ B : ℕ, ∀ t : ℕ, (collatzStep^[t]) n ≤ B) ∨ (∃ m i j : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ (collatzStep^[i]) n = (collatzStep^[j]) m)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2 n hn hr
  by_cases hF : n%73728 ∈ ([347,815,1535,1607,1787,1823,2075,2471,2975,3119,3911,4091,4199,4379,4955,6215,6431,6683,7079,7259,8447,8699,8735,8807,8987,9383,9563,10031,10175,10823,11687,11867,12443,13307,13991,14063,14171,14567,14639,15431,15647,15899,16295,17519,17663,17915,17951,18779,19247,19967,20039,20219,20903,21407,21551,21659,22127,22343,22811,23387,23783,24863,25115,25511,26303,26879,27131,27167,27239,27995,28463,29255,29435,30119,30191,30299,30623,30875,30911,31559,32423,32999,33071,33791,34043,34079,34331,34799,35375,36095,36167,36347,36455,36635,37211,37679,38399,38471,38651,38687,39335,39515,39839,39983,40559,40775,41243,41639,42287,43259,43295,43547,45311,45383,45563,45671,45851,46427,46895,47687,48551,48731,49343,49775,50171,50855,51503,52295,52511,52763,53231,53375,54527,54779,55643,55967,56111,56831,56903,57083,57119,57767,58415,58559,58991,59207,59423,59675,60251,61727,61799,61979,62375,62447,63131,63743,63995,64031,64859,65255,65327,66119,66335,66983,67163,67631,67739,67775,68603,69287,69863,70655,70727,70907,70943,71195,71663,72095,72959,73031,73211]:List ℕ)
  · exact Or.inr (covered73728 n hn hF)
  by_cases hV : n%124416 ∈ ([2075,7259,10823,18599,22811,23783,31559,34151,39335,40955,48731,53915,54887,61691,64283,65255,69467,73031,80807,85019,93767,95387,96359,101543,103163,110939,117095,123899]:List ℕ)
  · exact Or.inr (covered124416 n hn hV)
  have hsplit : n%4608 ∈ ([167,239,347,671,743,815,959,1535,1607,1787,1823,1895,2075,2471]:List ℕ) ∨ n%4608 ∈ ([2543,2651,2687,2975,3119,3227,3263,3695,3839,3911,4091,4127,4199,4379]:List ℕ) := by
    have he : ([167,239,347,671,743,815,959,1535,1607,1787,1823,1895,2075,2471,2543,2651,2687,2975,3119,3227,3263,3695,3839,3911,4091,4127,4199,4379]:List ℕ) = [167,239,347,671,743,815,959,1535,1607,1787,1823,1895,2075,2471] ++ [2543,2651,2687,2975,3119,3227,3263,3695,3839,3911,4091,4127,4199,4379] := by rfl
    rw [he,List.mem_append] at hr
    exact hr
  rcases hsplit with h|h
  · exact h1 n hn h hF hV
  · exact h2 n hn h hF hV

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1
