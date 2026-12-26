import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @TheBeems

/-! Exact affine common-tail certificates for 52 hierarchical residual progressions. The remaining classes are split by short versus long initial odd runs. -/
namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1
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

private theorem covered73728 (n : ℕ) (hn : 300 < n) (h : n%73728 ∈ ([6143]:List ℕ)) :
  ∃ m u v : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ (collatzStep^[u]) n = (collatzStep^[v]) m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  exact residue_cert 73728 6143 55296 4607 23 20 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem covered147456 (n : ℕ) (hn : 300 < n) (h : n%147456 ∈ ([74399,6503,84767,24647,98555,102335,106223,32603,108455,42215,121595,133799,60719]:List ℕ)) :
  ∃ m u v : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ (collatzStep^[u]) n = (collatzStep^[v]) m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact residue_cert 147456 74399 118098 59587 22 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 147456 6503 118098 5209 22 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 147456 84767 118098 67891 22 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 147456 24647 118098 19741 22 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 147456 98555 139968 93551 23 10 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 147456 102335 118098 81961 22 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 147456 106223 118098 85075 22 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 147456 32603 118098 26113 22 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 147456 108455 118098 86863 22 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 147456 42215 118098 33811 22 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 147456 121595 118098 97387 22 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 147456 133799 118098 107161 22 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 147456 60719 118098 48631 22 1 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem covered294912 (n : ℕ) (hn : 300 < n) (h : n%294912 ∈ ([73967,78503,152879,9959,89339,166559,241439,20507,246119,248999,102047,249575,176927,33863,181607,185063,260123,41819,42143,264263,265127,193703,47039,195359,121703,195611,198383,272219,198887,200615,129191,277439,133871,134375,135419,213755,217391,217535]:List ℕ)) :
  ∃ m u v : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ (collatzStep^[u]) n = (collatzStep^[v]) m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact residue_cert 294912 73967 177147 44431 24 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 78503 177147 47156 24 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 152879 177147 91832 24 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 9959 177147 5983 24 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 89339 177147 53665 24 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 166559 177147 100049 24 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 241439 177147 145028 24 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 20507 177147 12319 24 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 246119 177147 147839 24 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 248999 177147 149569 24 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 102047 177147 61298 24 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 249575 177147 149915 24 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 176927 177147 106277 24 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 33863 177147 20342 24 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 181607 177147 109088 24 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 185063 177147 111164 24 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 260123 177147 156251 24 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 41819 177147 25121 24 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 42143 177147 25315 24 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 264263 177147 158738 24 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 265127 177147 159257 24 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 193703 177147 116354 24 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 47039 177147 28256 24 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 195359 209952 139079 24 8 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 121703 177147 73105 24 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 195611 177147 117500 24 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 198383 177147 119165 24 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 272219 177147 163517 24 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 198887 177147 119468 24 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 200615 177147 120506 24 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 129191 177147 77603 24 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 277439 177147 166652 24 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 133871 177147 80414 24 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 134375 177147 80717 24 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 135419 279936 128543 25 12 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 213755 177147 128399 24 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 217391 177147 130583 24 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact residue_cert 294912 217535 177147 130669 24 0 0 n hn h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n%4608 ∈ ([167,347,743,1607,1787,1895,2075,2471]:List ℕ) → n%73728 ∉ ([347,815,1535,1607,1787,1823,2075,2471,2975,3119,3911,4091,4199,4379,4955,6215,6431,6683,7079,7259,8447,8699,8735,8807,8987,9383,9563,10031,10175,10823,11687,11867,12443,13307,13991,14063,14171,14567,14639,15431,15647,15899,16295,17519,17663,17915,17951,18779,19247,19967,20039,20219,20903,21407,21551,21659,22127,22343,22811,23387,23783,24863,25115,25511,26303,26879,27131,27167,27239,27995,28463,29255,29435,30119,30191,30299,30623,30875,30911,31559,32423,32999,33071,33791,34043,34079,34331,34799,35375,36095,36167,36347,36455,36635,37211,37679,38399,38471,38651,38687,39335,39515,39839,39983,40559,40775,41243,41639,42287,43259,43295,43547,45311,45383,45563,45671,45851,46427,46895,47687,48551,48731,49343,49775,50171,50855,51503,52295,52511,52763,53231,53375,54527,54779,55643,55967,56111,56831,56903,57083,57119,57767,58415,58559,58991,59207,59423,59675,60251,61727,61799,61979,62375,62447,63131,63743,63995,64031,64859,65255,65327,66119,66335,66983,67163,67631,67739,67775,68603,69287,69863,70655,70727,70907,70943,71195,71663,72095,72959,73031,73211]:List ℕ) → n%124416 ∉ ([2075,7259,10823,18599,22811,23783,31559,34151,39335,40955,48731,53915,54887,61691,64283,65255,69467,73031,80807,85019,93767,95387,96359,101543,103163,110939,117095,123899]:List ℕ) → n%73728 ∉ ([6143]:List ℕ) → n%147456 ∉ ([74399,6503,84767,24647,98555,102335,106223,32603,108455,42215,121595,133799,60719]:List ℕ) → n%294912 ∉ ([73967,78503,152879,9959,89339,166559,241439,20507,246119,248999,102047,249575,176927,33863,181607,185063,260123,41819,42143,264263,265127,193703,47039,195359,121703,195611,198383,272219,198887,200615,129191,277439,133871,134375,135419,213755,217391,217535]:List ℕ) → (∃ B : ℕ, ∀ t : ℕ, (collatzStep^[t]) n ≤ B) ∨ (∃ m i j : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ (collatzStep^[i]) n = (collatzStep^[j]) m)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n%4608 ∈ ([239,671,815,959,1535,1823]:List ℕ) → n%73728 ∉ ([347,815,1535,1607,1787,1823,2075,2471,2975,3119,3911,4091,4199,4379,4955,6215,6431,6683,7079,7259,8447,8699,8735,8807,8987,9383,9563,10031,10175,10823,11687,11867,12443,13307,13991,14063,14171,14567,14639,15431,15647,15899,16295,17519,17663,17915,17951,18779,19247,19967,20039,20219,20903,21407,21551,21659,22127,22343,22811,23387,23783,24863,25115,25511,26303,26879,27131,27167,27239,27995,28463,29255,29435,30119,30191,30299,30623,30875,30911,31559,32423,32999,33071,33791,34043,34079,34331,34799,35375,36095,36167,36347,36455,36635,37211,37679,38399,38471,38651,38687,39335,39515,39839,39983,40559,40775,41243,41639,42287,43259,43295,43547,45311,45383,45563,45671,45851,46427,46895,47687,48551,48731,49343,49775,50171,50855,51503,52295,52511,52763,53231,53375,54527,54779,55643,55967,56111,56831,56903,57083,57119,57767,58415,58559,58991,59207,59423,59675,60251,61727,61799,61979,62375,62447,63131,63743,63995,64031,64859,65255,65327,66119,66335,66983,67163,67631,67739,67775,68603,69287,69863,70655,70727,70907,70943,71195,71663,72095,72959,73031,73211]:List ℕ) → n%124416 ∉ ([2075,7259,10823,18599,22811,23783,31559,34151,39335,40955,48731,53915,54887,61691,64283,65255,69467,73031,80807,85019,93767,95387,96359,101543,103163,110939,117095,123899]:List ℕ) → n%73728 ∉ ([6143]:List ℕ) → n%147456 ∉ ([74399,6503,84767,24647,98555,102335,106223,32603,108455,42215,121595,133799,60719]:List ℕ) → n%294912 ∉ ([73967,78503,152879,9959,89339,166559,241439,20507,246119,248999,102047,249575,176927,33863,181607,185063,260123,41819,42143,264263,265127,193703,47039,195359,121703,195611,198383,272219,198887,200615,129191,277439,133871,134375,135419,213755,217391,217535]:List ℕ) → (∃ B : ℕ, ∀ t : ℕ, (collatzStep^[t]) n ≤ B) ∨ (∃ m i j : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ (collatzStep^[i]) n = (collatzStep^[j]) m)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hn h0 ha hb
  by_cases hc73728 : n%73728 ∈ ([6143]:List ℕ)
  · exact Or.inr (covered73728 n hn hc73728)
  by_cases hc147456 : n%147456 ∈ ([74399,6503,84767,24647,98555,102335,106223,32603,108455,42215,121595,133799,60719]:List ℕ)
  · exact Or.inr (covered147456 n hn hc147456)
  by_cases hc294912 : n%294912 ∈ ([73967,78503,152879,9959,89339,166559,241439,20507,246119,248999,102047,249575,176927,33863,181607,185063,260123,41819,42143,264263,265127,193703,47039,195359,121703,195611,198383,272219,198887,200615,129191,277439,133871,134375,135419,213755,217391,217535]:List ℕ)
  · exact Or.inr (covered294912 n hn hc294912)
  have hsplit : n%4608 ∈ ([167,347,743,1607,1787,1895,2075,2471]:List ℕ) ∨ n%4608 ∈ ([239,671,815,959,1535,1823]:List ℕ) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h0 ⊢
    omega
  rcases hsplit with hs | hs
  · exact h1 n hn hs ha hb hc73728 hc147456 hc294912
  · exact h2 n hn hs ha hb hc73728 hc147456 hc294912

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1
