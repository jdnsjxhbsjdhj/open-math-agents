import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H4_R1_H2_R1

-- A residue lift for the 2475 core and an eight-term AM-GM certificate.
-- Arithmetic and finite seed computations are proved within the kernel.
-- Use AM-GM on five scaled cofactors of P = abcde and three copies of P.
-- This bounds the excess when at least two factors of 11 occur.
namespace OddBranch

theorem twoAG (a b : Nat) : 4*(a*b) ≤ (a+b)^2 := by
  rcases Nat.le_total a b with h|h
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show (a+(a+t))^2 = 4*(a*(a+t))+t^2 by grind]
    omega
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show (b+t+b)^2 = 4*((b+t)*b)+t^2 by grind]
    omega

theorem fourAG (a b c d : Nat) : 4^4*((a*b)*(c*d)) ≤ ((a+b)+(c+d))^4 := by
  have h := Nat.mul_le_mul (twoAG a b) (twoAG c d)
  have j := Nat.pow_le_pow_left (twoAG (a+b) (c+d)) 2
  apply Nat.le_trans _ (show (4*((a+b)*(c+d)))^2 ≤ ((a+b)+(c+d))^4 from by
    rw [← Nat.pow_mul] at j
    exact j)
  rw [Nat.mul_pow, Nat.mul_pow]
  have f := Nat.mul_le_mul_left (4^2) h
  rw [show 4^4*((a*b)*(c*d)) = 4^2*(4*(a*b)*(4*(c*d))) by grind]
  exact f

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem eightAG (a b c d e f g h : Nat) :
    8^8*(((a*b)*(c*d))*((e*f)*(g*h))) ≤ (((a+b)+(c+d))+((e+f)+(g+h)))^8 := by
  have j := Nat.pow_le_pow_left (twoAG ((a+b)+(c+d)) ((e+f)+(g+h))) 4
  rw [← Nat.pow_mul] at j
  apply Nat.le_trans _ j
  rw [Nat.mul_pow, Nat.mul_pow]
  rw [show 8^8*(((a*b)*(c*d))*((e*f)*(g*h))) =
     4^4*(4^4*((a*b)*(c*d))*(4^4*((e*f)*(g*h)))) by
          rw [show (8:Nat)^8 = 4^4*(4^4*4^4) by decide]
          ac_rfl]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (fourAG a b c d) (fourAG e f g h))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem reciprocal (a b c d e : Nat)
    (small : a*b*c*d*e ≤ 850^5) :
    5*(a*b*c*d*e) ≤ 850*(b*c*d*e+a*c*d*e+a*b*d*e+a*b*c*e+a*b*c*d) := by
  let p := a*b*c*d*e
  let u := 850*(b*c*d*e)
  let v := 850*(a*c*d*e)
  let x := 850*(a*b*d*e)
  let y := 850*(a*b*c*e)
  let z := 850*(a*b*c*d)
  have prod : ((u*v)*(x*y))*((z*p)*(p*p)) = 850^5*p^7 := by
    unfold u v x y z p
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
    ac_rfl
  have g := eightAG u v x y z p p p
  rw [prod] at g
  have h : (8*p)^8 ≤ ((u+v+(x+y))+(z+p+(p+p)))^8 := by
    rw [Nat.mul_pow, show p^8 = p*p^7 by rw [Nat.pow_succ,Nat.mul_comm (p^7)]]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ small)) g
  have s : 8*p ≤ ((u+v+(x+y))+(z+p+(p+p))) := by
    apply Nat.le_of_not_gt
    intro neg
    exact Nat.not_lt_of_le h (Nat.pow_lt_pow_left neg (by decide))
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_add]
  change 5*p ≤ u+v+x+y+z
  omega

theorem excess (a b c d e m sigma : Nat) (hm : 1 ≤ m)
    (eq : m = 2640825*(a*b*c*d*e))
    (limit : m < 10^21)
    (lower : 5252702*((a*b*c*d*e)+(b*c*d*e+a*c*d*e+a*b*d*e+a*b*c*e+a*b*c*d)) ≤ sigma) :
    2*m + 23 ≤ sigma := by
  have := reciprocal a b c d e (by omega)
  omega

end OddBranch
-- Certify subset sums for the proper divisors of 2475. The frame omits
-- only 2, 7 and 22 at the low end and their reflections at the high end.
namespace OddBranch

def Reach (L : List Nat) (x : Nat) : Prop :=
  ∃ V : List Nat, V.Sublist L ∧ V.sum = x

def bits : List Nat → Nat
  | [] => 1
  | w::L => bits L ||| ((bits L) <<< w)

theorem fromBit (L : List Nat) (x : Nat) (h : (bits L).testBit x = true) :
    Reach L x := by
  induction L generalizing x with
  | nil =>
    have hx : x=0 := by
      have b := Nat.testBit_two_pow_sub_one 1 x
      change (1:Nat).testBit x = decide (x < 1) at b
      change (1:Nat).testBit x = true at h
      rw [h] at b
      have := of_decide_eq_true b.symm
      omega
    exact ⟨[],List.Sublist.refl _,hx.symm⟩
  | cons d L ih =>
    rw [bits,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨v,sub,eq⟩ := ih x h
      exact ⟨v,sub.cons _,eq⟩
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨v,sub,eq⟩ := ih (x-d) h.2
      exact ⟨d::v,sub.cons_cons _, by rw [List.sum_cons,eq]; omega⟩

def seed : List Nat := [1,3,5,9,11,15,25,33,45,55,75,99,165,225,275,495,825]

def Frame (L : List Nat) : Prop :=
  (∀ x : Nat, 23 ≤ x → x+23 ≤ L.sum → Reach L x) ∧
  (∀ x : Nat, x < 23 → x ≠ 2 → x ≠ 7 → x ≠ 22 → Reach L x)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem baseFrame : Frame seed := by
  have mask : (bits seed ||| (2^23-1)) &&& (2^2339-1) = 2^2339-1 := by decide +kernel
  constructor
  · intro x lo hi
    rw [show seed.sum=2361 by decide] at hi
    have h := congrArg (fun n : Nat => n.testBit x) mask
    simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow_sub_one,
      show ¬x < 23 by omega,show x < 2339 by omega] at h
    exact fromBit _ _ (by simpa using h)
  · intro x hx h2 h7 h22
    have test : ∀ j : Fin 23, j.val = 2 ∨ j.val = 7 ∨ j.val = 22 ∨
        (bits seed).testBit j.val = true := by decide +kernel
    exact fromBit _ _ ((((test ⟨x,hx⟩).resolve_left h2).resolve_left h7).resolve_left h22)

theorem flip {L : List Nat} {x : Nat} (h : Reach L x) : Reach L (L.sum-x) := by
  obtain ⟨v,sub,rfl⟩ := h
  suffices ∃ w : List Nat, w.Sublist L ∧ w.sum + v.sum = L.sum by
    obtain ⟨w,s,e⟩ := this
    exact ⟨w,s,by omega⟩
  induction sub with
  | slnil => exact ⟨[],.refl _,rfl⟩
  | cons a _ ih =>
    obtain ⟨w,s,e⟩ := ih
    exact ⟨a::w,s.cons_cons _,by rw [List.sum_cons,List.sum_cons]; omega⟩
  | cons_cons a _ ih =>
    obtain ⟨w,s,e⟩ := ih
    exact ⟨w,s.cons _,by rw [List.sum_cons,List.sum_cons]; omega⟩

def Anchors (A : List Nat) (q : Nat) : Prop :=
  ∀ x : Nat, ∃ r, Reach A r ∧ r ≤ q+23 ∧ x%q=r%q

theorem viaInterval {A : List Nat} {q : Nat} (hq : 0 < q)
    (h : ∀ x : Nat, 23 ≤ x → x ≤ q+22 → Reach A x) : Anchors A q := by
  intro x
  let t := 23+(x+23*q-23)%q
  have ht := Nat.mod_lt (x+23*q-23) hq
  refine ⟨t,h t (by unfold t; omega) (by unfold t; omega), by unfold t; omega, ?_⟩
  unfold t
  rw [Nat.add_mod_mod,show 23+(x+23*q-23)=x+23*q by omega,Nat.add_mul_mod_self_right]

theorem smallAnchor (A : List Nat) (q : Nat) (pos : 0 < q)
    (test : ∀ j : Fin q, (bits A).testBit j.val = true ∨
       ((bits A).testBit (j.val+q) = true ∧ j.val ≤ 23) ∨
       ((bits A).testBit (j.val+q+q) = true ∧ j.val+q ≤ 23)) : Anchors A q := by
  intro x
  have lt := Nat.mod_lt x pos
  have eq := Nat.mod_eq_of_lt lt
  rcases test ⟨x%q,lt⟩ with h|h|h
  · exact ⟨x%q,fromBit _ _ h,by omega,eq.symm⟩
  · exact ⟨x%q+q,fromBit _ _ h.1,by have t := h.2; dsimp at t; omega,by rw [Nat.add_mod_right,eq]⟩
  · exact ⟨x%q+q+q,fromBit _ _ h.1,by have t := h.2; dsimp at t; omega,by rw [Nat.add_mod_right,Nat.add_mod_right,eq]⟩

theorem five : Anchors [1,3,9] 5 := smallAnchor _ _ (by decide) (by decide +kernel)
theorem eleven : Anchors [1,3,5,9,15] 11 := smallAnchor _ _ (by decide) (by decide +kernel)

end OddBranch
-- To represent x in the lower half, choose an anchor r congruent to x
-- modulo q. Represent (x-r)/q in L. Complement for the upper half.
namespace OddBranch

def nextList (L A : List Nat) (q : Nat) := L.map (q*·) ++ A

theorem scale_sum (L : List Nat) (q : Nat) : (L.map (q*·)).sum = q*L.sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem promote {L A : List Nat} {q : Nat} (h : Frame L) (a : Anchors A q)
    (qmin : 5 ≤ q) (space : 23*q+46 ≤ L.sum) (sz : A.sum ≤ 3*L.sum)
    (incl : ∀ x, x ≤ 23*q+23 → x ≠ 2 → x ≠ 7 → x ≠ 22 → Reach (nextList L A q) x) : Frame (nextList L A q) := by
  let W := nextList L A q
  have eq : W.sum=q*L.sum+A.sum := by unfold W nextList; rw [List.sum_append,scale_sum]
  have low (x : Nat) (hx : 23 ≤ x) (hi : 2*x ≤ W.sum) : Reach W x := by
    by_cases close : x ≤ 23*q+23
    · exact incl x close (by omega) (by omega) (by omega)
    obtain ⟨r,hr,small,res⟩ := a x
    have pos : 0 < q := by omega
    have rx : r ≤ x := by omega
    let y := (x-r)/q
    have xy : q*y+r=x := by
      have e1 := Nat.div_add_mod x q
      have e2 := Nat.div_add_mod r q
      have hmod : (x-r)%q=0 := by
        have g : x-r = q*(x/q-r/q) := by rw [Nat.mul_sub]; omega
        rw [g,Nat.mul_mod_right]
      have e3 := Nat.div_add_mod (x-r) q
      unfold y
      omega
    have ylo : 23 ≤ y := by
      apply Nat.le_of_not_gt
      intro smallY
      have := Nat.mul_le_mul_left q (show y ≤ 22 by omega)
      omega
    have yhi : y+23 ≤ L.sum := by
      apply Nat.le_of_mul_le_mul_left (c:=q) _ pos
      rw [Nat.mul_add]
      have f := Nat.mul_le_mul_right L.sum qmin
      omega
    obtain ⟨v,sv,ev⟩ := h.1 y ylo yhi
    obtain ⟨w,sw,ew⟩ := hr
    exact ⟨v.map (q*·) ++ w,(sv.map (q*·)).append sw,
      by rw [List.sum_append,scale_sum,ev,ew,xy]⟩
  constructor
  · intro x lo hi
    change x+23 ≤ W.sum at hi
    by_cases t : 2*x ≤ W.sum
    · exact low _ lo t
    have ht := flip (low (W.sum-x) (by omega) (by omega))
    rw [show W.sum-(W.sum-x)=x by omega] at ht
    exact ht
  · intro x hx h2 h7 h22
    exact incl x (by omega) h2 h7 h22

end OddBranch
-- Handle the small targets for repeated primes by finite tables for 5 and 11.
-- For a fresh prime the old list already supplies the whole low interval.
namespace OddBranch

def near (q : Nat) (A : List Nat) (x : Nat) : Bool :=
  (List.range 46).any fun y =>
    y != 2 && y != 7 && y != 22 && decide (q*y ≤ x) && (bits A).testBit (x-q*y)

def smallOK (q : Nat) (A : List Nat) : Prop :=
  ∀ i : Fin (23*q+24), i.val=2 ∨ i.val=7 ∨ i.val=22 ∨ near q A i.val=true

def d99 : List Nat := [1,3,9,11,33,99]
def d225 : List Nat := [25,75,225,5,15,45,1,3,9]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem case5 : smallOK 5 d99 := by unfold smallOK; decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem case11 : smallOK 11 d225 := by unfold smallOK; decide +kernel

def Helps (B A : List Nat) := ∀ x, Reach B x → Reach A x

theorem viaLow {q : Nat} {L A B : List Nat} (fr : Frame L)
    (lim : 68 ≤ L.sum) (h : smallOK q B) (sub : Helps B A)
    (x : Nat) (hx : x ≤ 23*q+23) (h2 : x ≠ 2) (h7 : x ≠ 7) (h22 : x ≠ 22) :
    Reach (nextList L A q) x := by
  have ev := (((h ⟨x,by omega⟩).resolve_left h2).resolve_left h7).resolve_left h22
  obtain ⟨y,hy,t⟩ := List.any_eq_true.mp ev
  simp only [List.mem_range] at hy
  simp only [Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at t
  have yl : Reach L y := by
    by_cases f : y < 23
    · exact fr.2 _ f t.1.1.1.1 t.1.1.1.2 t.1.1.2
    · exact fr.1 _ (by omega) (by omega)
  obtain ⟨v,a,b⟩ := yl
  obtain ⟨w,c,d⟩ := sub _ (fromBit B (x-q*y) t.2)
  exact ⟨v.map (q*·) ++ w,(a.map (q*·)).append c,by rw [List.sum_append,scale_sum,b,d]; omega⟩

theorem arch {L : List Nat} {q : Nat} (fr : Frame L) (p : 23*q+46 ≤ L.sum)
    (x : Nat) (hx : x ≤ 23*q+23) (h2 : x ≠ 2) (h7 : x ≠ 7) (h22 : x ≠ 22) :
    Reach L x := by
  by_cases h : x < 23
  · exact fr.2 _ h h2 h7 h22
  · exact fr.1 _ (by omega) (by omega)

theorem extend {A L : List Nat} (q y : Nat) (h : Reach A y) :
    Reach (nextList L A q) y := by
  obtain ⟨w,sw,e⟩ := h
  exact ⟨w,sw.trans (List.sublist_append_right _ _),e⟩

theorem helpAnc {A B : List Nat} {q : Nat} (h : Helps B A)
    (ha : Anchors B q) : Anchors A q := by
  intro x
  obtain ⟨r,r1,r2,r3⟩ := ha x
  exact ⟨r,h _ r1,r2,r3⟩

structure Box where
  m : Nat
  L : List Nat

def Box.total (s : Box) := s.m+s.L.sum
def Box.good (s : Box) := Frame s.L ∧ s.m ≤ 2*s.L.sum

def grow (s : Box) (q : Nat) (A : List Nat) : Nat → Box
  | 0 => s
  | t+1 => let b := grow s q A t
           ⟨q*b.m,nextList b.L A q⟩

theorem grow_m (s : Box) (q : Nat) (A : List Nat) (t : Nat) :
    (grow s q A t).m = q^t*s.m := by
  induction t with
  | zero => simp [grow]
  | succ t ih => simp only [grow,ih,Nat.pow_succ]; ac_rfl

theorem grow_step (s : Box) (q : Nat) (A : List Nat) (t : Nat) :
    (grow s q A (t+1)).total = q*(grow s q A t).total+A.sum := by
  simp only [Box.total,grow,nextList,List.sum_append,scale_sum,Nat.mul_add,Nat.add_assoc]

theorem grow_floor (s : Box) (q : Nat) (A : List Nat) (t : Nat) :
    q^t*s.L.sum ≤ (grow s q A t).L.sum := by
  induction t with
  | zero => simp [grow]
  | succ t ih =>
    simp only [grow,nextList,List.sum_append,scale_sum]
    rw [Nat.pow_succ,show q^t*q*s.L.sum = q*(q^t*s.L.sum) by ac_rfl]
    exact Nat.le_trans (Nat.mul_le_mul_left _ ih) (Nat.le_add_right _ _)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem grow_good {s : Box} {q : Nat} {A : List Nat} (t : Nat)
    (h : s.good) (qmin : 5 ≤ q) (space : 23*q+46 ≤ s.L.sum)
    (size : A.sum ≤ 3*s.L.sum) (anc : Anchors A q)
    (low : ∀ L, Frame L → 68 ≤ L.sum → ∀ x, x ≤ 23*q+23 → x ≠ 2 → x ≠ 7 →
      x ≠ 22 → Reach (nextList L A q) x) : (grow s q A t).good := by
  constructor
  · induction t with
    | zero => exact h.1
    | succ t ih =>
      have h0 := grow_floor s q A t
      have h1 := Nat.mul_le_mul_right s.L.sum (show 1 ≤ q^t from Nat.pow_pos (by omega))
      exact promote ih anc qmin (by omega) (by omega) (low _ ih (by omega))
  · rw [grow_m]
    have h0 := grow_floor s q A t
    have h1 := Nat.mul_le_mul_left (q^t) h.2
    rw [show q^t*(2*s.L.sum)=2*(q^t*s.L.sum) by ac_rfl] at h1
    omega

def fresh (s : Box) (q t : Nat) := grow s q (s.m::s.L) t

theorem fresh_good {s : Box} {q : Nat} (h : s.good) (t : Nat)
    (qmin : 5 ≤ q) (space : 23*q+46 ≤ s.L.sum) : (fresh s q t).good := by
  have inc : Helps s.L (s.m::s.L) := by
    rintro x ⟨v,hv,e⟩
    exact ⟨v,hv.cons _,e⟩
  have anc : Anchors s.L q := viaInterval (by omega) (fun x lo hi => h.1.1 x lo (by omega))
  exact grow_good t h qmin space (by rw [List.sum_cons]; have := h.2; omega)
    (helpAnc inc anc)
    (fun L _ _ x a b c d => extend _ _ (inc _ (arch h.1 space x a b c d)))
end OddBranch
-- Grow the seed by further powers of 5 and 11. The lower bounds on total
-- divisor sums scale at least as fast as the numbers themselves.
namespace OddBranch
def start : Box := ⟨2475,seed⟩
def fives (a : Nat) := grow start 5 d99 a
def co : Nat → List Nat
  | 0 => d225
  | a+1 => [5^(a+3),3*5^(a+3),9*5^(a+3)] ++ co a
def core (a b : Nat) := grow (fives a) 11 (co a) b

theorem co_has (a : Nat) : Helps d225 (co a) := by
  induction a with
  | zero => exact fun _ h => h
  | succ a ih =>
    intro x hx
    obtain ⟨w,hw,e⟩ := ih x hx
    exact ⟨w,hw.trans (List.sublist_append_right _ _),e⟩

theorem co_step (a : Nat) : (co (a+1)).sum = 5*(co a).sum + 13 := by
  induction a with
  | zero => decide
  | succ a ih =>
    simp only [co,List.sum_append,List.sum_cons,List.sum_nil] at ih ⊢
    rw [show a+1+3 = a+3+1 by omega,Nat.pow_succ 5 (a+3)]
    omega

theorem fives_total (a : Nat) : (fives a).total = 12*(co a).sum := by
  induction a with
  | zero => decide
  | succ a ih =>
    unfold fives at *
    rw [grow_step,ih,co_step,show d99.sum=156 by decide]
    omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem fives_good (a : Nat) : (fives a).good := by
  have hs : start.good := ⟨baseFrame,by decide⟩
  exact grow_good a hs (by decide) (by decide) (by decide)
    (helpAnc (by rintro x ⟨v,hv,e⟩; exact ⟨v,hv.trans (List.sublist_append_left _ [11,33,99]),e⟩) five)
    (fun L fr lim => viaLow fr lim case5 (fun _ h => h))

theorem core_min (a b : Nat) : 2475 ≤ (core a b).m := by
  unfold core fives
  rw [grow_m,grow_m,show start.m=2475 by rfl]
  have h := Nat.mul_le_mul_right 2475 (show 1 ≤ 5^a from Nat.pow_pos (by decide))
  have g := Nat.mul_le_mul_right (5^a*2475) (show 1 ≤ 11^b from Nat.pow_pos (by decide))
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem core_good (a b : Nat) : (core a b).good := by
  have f := fives_good a
  have hs := f.2
  have hm : 2475 ≤ (fives a).m := core_min a 0
  have ht := fives_total a
  unfold Box.total at ht
  have anc : Anchors d225 11 := smallAnchor _ _ (by decide) (by decide +kernel)
  exact grow_good b f (by decide) (by omega) (by omega)
    (helpAnc (co_has a) anc) (fun L fr lim => viaLow fr lim case11 (co_has a))

theorem core_space (a b : Nat) : 2361 ≤ (core a b).L.sum := by
  have h := grow_floor start 5 d99 a
  have f : 2361 ≤ (fives a).L.sum := by
    apply Nat.le_trans _ h
    rw [show start.L.sum=2361 by decide]
    simpa using Nat.mul_le_mul_right 2361 (show 1 ≤ 5^a from Nat.pow_pos (by decide))
  apply Nat.le_trans _ (grow_floor (fives a) 11 (co a) b)
  exact Nat.le_trans f (by simpa using Nat.mul_le_mul_right (fives a).L.sum (show 1 ≤ 11^b from Nat.pow_pos (by decide)))

def Lower (s : Box) (m t : Nat) : Prop := ∃ r : Nat, 1 ≤ r ∧ s.m = r*m ∧ r*t ≤ s.total

theorem advance {s : Box} {q : Nat} {A : List Nat} {m t : Nat}
    (pos : 1 ≤ q) (k : Nat) (h : Lower (grow s q A 1) m t) :
    Lower (grow s q A (k+1)) m t := by
  induction k with
  | zero => exact h
  | succ k ih =>
    obtain ⟨r,hr,hm,hs⟩ := ih
    refine ⟨q*r,Nat.mul_pos pos hr,?_,?_⟩
    · change q*(grow s q A (k+1)).m=q*r*m
      rw [hm,Nat.mul_assoc]
    · rw [grow_step,Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left q hs) (Nat.le_add_right _ _)

theorem lower_fresh {s : Box} {m t q : Nat} (h : Lower s m t)
    (pos : 1 ≤ q) (k : Nat) : Lower (fresh s q (k+1)) (m*q) (t*(q+1)) := by
  apply advance pos
  obtain ⟨r,hr,hm,hs⟩ := h
  refine ⟨r,hr,?_,?_⟩
  · change q*s.m = r*(m*q)
    rw [hm]
    ac_rfl
  · rw [grow_step, List.sum_cons, ← Nat.mul_assoc]
    change r*t*(q+1) ≤ q*s.total+s.total
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (r*t)]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hs) hs

theorem core_lower (a b : Nat) : Lower (core a (b+1)) 27225 53599 := by
  have bound : 5^a * 403 ≤ (co a).sum := by
    induction a with
    | zero => decide
    | succ a ih =>
      rw [co_step,Nat.pow_succ,show 5^a*5*403=5*(5^a*403) by ac_rfl]
      omega
  unfold core
  apply advance (by decide)
  refine ⟨5^a,Nat.pow_pos (by decide),?_,?_⟩
  · rw [grow_m]
    unfold fives
    rw [grow_m,show start.m=2475 by rfl]
    omega
  · rw [grow_step]
    change 5^a*53599 ≤ 11*(fives a).total + (co a).sum
    rw [fives_total, show (53599:Nat)=403*133 by decide, ← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right 133 bound)
    omega

theorem total3 {s : Box} {q : Nat} (h : s.total % 3=0) (t : Nat) :
    (fresh s q t).total % 3=0 := by
  unfold fresh
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [grow_step,List.sum_cons, Nat.add_mod,Nat.mul_mod,ih]
    change (q%3*0%3 + s.total%3)%3=0
    rw [h]
    simp

theorem fresh_size {s : Box} {q : Nat} (hq : 1 ≤ q) (t : Nat) :
    s.m*q ≤ (fresh s q (t+1)).m := by
  unfold fresh
  rw [grow_m,Nat.pow_succ,Nat.mul_comm s.m]
  exact Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul_right q (show 1 ≤ q^t from Nat.pow_pos hq))

end OddBranch
-- Check the sizes for each fresh prime and finish the subset-sum argument.
-- With just one factor of 11 the excess is a multiple of three.
namespace OddBranch

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem cut {a b c d e : Nat} (ha : 99 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    (lim : 240075*a*b*c*d*e < 10^21) :
    b ≤ 5000 ∧ e ≤ 44000000 := by
  constructor
  · apply Nat.le_of_not_gt
    intro n
    have f : 240075*99*5000*5000*5000*5000 ≤ 240075*a*b*c*d*e :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
       (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · have f : 240075*99*99*99*99*e ≤ 240075*a*b*c*d*e :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul
       (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) (by omega)) (by omega)) (by omega))
    omega

theorem up {m : Nat} {s : Box} {q : Nat} (h : m ≤ s.m) (hq : 99 ≤ q) (t : Nat) :
    m*99 ≤ (fresh s q (t+1)).m :=
  Nat.le_trans (Nat.mul_le_mul h hq) (fresh_size (by omega) t)

theorem finish {s : Box} (fr : s.good) (pos : 23 ≤ s.m) (ab : 2*s.m < s.total)
    (ex : (s.total%3=0 ∧ s.m%3=0) ∨ 2*s.m+23 ≤ s.total) : Reach s.L s.m := by
  unfold Box.total at ab ex
  by_cases big : s.m+23 ≤ s.L.sum
  · exact fr.1.1 _ pos big
  · have h := fr.1.2 (s.L.sum-s.m) (by omega) (by omega) (by omega) (by omega)
    have g := flip h
    rwa [show s.L.sum-(s.L.sum-s.m)=s.m by omega] at g

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem expand_lower (a b c d e : Nat) :
   5252702*((a*b*c*d*e)+(b*c*d*e+a*c*d*e+a*b*d*e+a*b*c*e+a*b*c*d)) ≤
    53599*(97+1)*(a+1)*(b+1)*(c+1)*(d+1)*(e+1) := by
  rw [show (53599:Nat)*(97+1) = 5252702 by decide]
  simp only [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem lifted_excess {s : Box} {a b c d e : Nat}
    (h : Lower s (27225*97*a*b*c*d*e) (53599*(97+1)*(a+1)*(b+1)*(c+1)*(d+1)*(e+1)))
    (pos : 23 ≤ s.m) (lim : s.m < 10^21) : 2*s.m+23 ≤ s.total := by
  let m := 27225*97*a*b*c*d*e
  let t := 53599*(97+1)*(a+1)*(b+1)*(c+1)*(d+1)*(e+1)
  obtain ⟨r,hr,hm,hs⟩ := h
  change s.m=r*m at hm
  change r*t ≤ s.total at hs
  have f := Nat.mul_le_mul_right m hr
  have mp : 1 ≤ m := by
    by_cases zz : m=0
    · rw [zz,Nat.mul_zero] at hm
      omega
    · omega
  have g : 2*m+23 ≤ t := excess a b c d e m t mp (by unfold m; simp only [← Nat.mul_assoc])
    (by omega) (expand_lower a b c d e)
  have k := Nat.mul_le_mul_left r g
  rw [Nat.mul_add,show r*(2*m)=2*(r*m) by ac_rfl,← hm] at k
  omega

theorem num3 {s : Box} {q : Nat} (t : Nat) (h : s.m%3=0) : (fresh s q t).m%3=0 := by
  unfold fresh
  rw [grow_m,Nat.mul_mod,h]
  simp

def branch (v w z a b c d e i j k l u : Nat) : Box :=
  (fresh (fresh (fresh (fresh (fresh (fresh (core v w) 97 (z+1)) a (i+1)) b (j+1)) c (k+1)) d (l+1)) e (u+1))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem mainArithmetic (v w z a b c d e i j k l u : Nat)
    (ha : 99 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e) :
    let s := branch v w z a b c d e i j k l u
    s.m < 10^21 → 2*s.m < s.total → Reach s.L s.m := by
  let s0 := core v w
  let s1 := fresh s0 97 (z+1)
  let s2 := fresh s1 a (i+1)
  let s3 := fresh s2 b (j+1)
  let s4 := fresh s3 c (k+1)
  let s5 := fresh s4 d (l+1)
  let s6 := fresh s5 e (u+1)
  change s6.m < 10^21 → 2*s6.m < s6.total → Reach s6.L s6.m
  intro lim ab
  have m1 : 240075 ≤ s1.m :=
    Nat.le_trans (Nat.mul_le_mul_right 97 (core_min v w)) (fresh_size (by decide) z)
  have m2 : 240075*a ≤ s2.m :=
    Nat.le_trans (Nat.mul_le_mul_right a m1) (fresh_size (by omega) i)
  have m3 : 240075*a*b ≤ s3.m :=
    Nat.le_trans (Nat.mul_le_mul_right b m2) (fresh_size (by omega) j)
  have m4 : 240075*a*b*c ≤ s4.m :=
    Nat.le_trans (Nat.mul_le_mul_right c m3) (fresh_size (by omega) k)
  have m5 : 240075*a*b*c*d ≤ s5.m :=
    Nat.le_trans (Nat.mul_le_mul_right d m4) (fresh_size (by omega) l)
  have m6 : 240075*a*b*c*d*e ≤ s6.m :=
    Nat.le_trans (Nat.mul_le_mul_right e m5) (fresh_size (by omega) u)
  obtain ⟨hb,he⟩ := cut ha hab hbc hcd hde (Nat.lt_of_le_of_lt m6 lim)
  have f1 : s1.good := fresh_good (core_good v w) _ (by decide)
    (Nat.le_trans (by decide) (core_space v w))
  have n1 := m1
  have f2 : s2.good := fresh_good f1 _ (by omega) (by have := f1.2; omega)
  have n2 : 240075*99 ≤ s2.m := up n1 (by omega) i
  have f3 : s3.good := fresh_good f2 _ (by omega) (by have := f2.2; omega)
  have n3 : 240075*99*99 ≤ s3.m := up n2 (by omega) j
  have f4 : s4.good := fresh_good f3 _ (by omega) (by have := f3.2; omega)
  have n4 : 240075*99*99*99 ≤ s4.m := up n3 (by omega) k
  have f5 : s5.good := fresh_good f4 _ (by omega) (by have := f4.2; omega)
  have n5 : 240075*99*99*99*99 ≤ s5.m := up n4 (by omega) l
  have f6 : s6.good := fresh_good f5 _ (by omega) (by have := f5.2; omega)
  have n6 : 240075*99*99*99*99*99 ≤ s6.m := up n5 (by omega) u
  have pos : 23 ≤ s6.m := by omega
  apply finish f6 pos ab
  cases w with
  | zero =>
    left
    constructor
    · apply total3
      apply total3
      apply total3
      apply total3
      apply total3
      apply total3
      change (fives v).total%3=0
      rw [fives_total]; omega
    · apply num3
      apply num3
      apply num3
      apply num3
      apply num3
      apply num3
      change (fives v).m%3=0
      unfold fives
      rw [grow_m,show start.m=2475 by rfl,Nat.mul_mod]
      simp
  | succ w =>
    right
    have r0 := core_lower v w
    have r1 := lower_fresh (q:=97) r0 (by decide) z
    have r2 := lower_fresh (q:=a) r1 (by omega) i
    have r3 := lower_fresh (q:=b) r2 (by omega) j
    have r4 := lower_fresh (q:=c) r3 (by omega) k
    have r5 := lower_fresh (q:=d) r4 (by omega) l
    have r6 := lower_fresh (q:=e) r5 (by omega) u
    exact lifted_excess r6 pos lim
end OddBranch
-- Separately verify that each constructed divisor list is exhaustive and
-- duplicate-free. Only m q A records precisely the divisors away from q.
namespace OddBranch

def Atom (q : Nat) : Prop := 1 < q ∧ ∀ a b : Nat, q ∣ a*b → q ∣ a ∨ q ∣ b
def Exact (m : Nat) (L : List Nat) := L.Nodup ∧ ∀ d, d ∈ L ↔ d ∣ m
def ExactBox (s : Box) := Exact s.m (s.m::s.L)
def Only (m q : Nat) (A : List Nat) :=
  A.Nodup ∧ ∀ d, d ∈ A ↔ d ∣ m ∧ ¬ q ∣ d

theorem baseCheck (m : Nat) (L : List Nat) (p : 0 < m)
    (n : L.Nodup) (b : ∀ x ∈ L, x ∣ m)
    (c : ∀ x : Fin (m+1), x.val ∣ m → x.val ∈ L) : Exact m L := by
  refine ⟨n,fun d => ⟨b d,fun h => ?_⟩⟩
  exact c ⟨d,Nat.lt_succ_of_le (Nat.le_of_dvd p h)⟩ h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem initial : ExactBox start := by
  change Exact 2475 (2475::seed)
  apply baseCheck _ _ (by decide) (by decide)
  · simp [seed]
  · decide +kernel

theorem strip {q m d : Nat} (p : Atom q) (h : ¬q ∣ d) :
    d ∣ q*m ↔ d ∣ m := by
  constructor
  · rintro ⟨k,e⟩
    have hq : q ∣ d*k := e ▸ Nat.dvd_mul_right q m
    obtain ⟨r,hr⟩ := (p.2 _ _ hq).resolve_left h
    rw [hr,show d*(q*r)=q*(d*r) by ac_rfl] at e
    exact ⟨r,Nat.eq_of_mul_eq_mul_left (by have := p.1; omega) e⟩
  · intro g
    exact Nat.dvd_trans g (Nat.dvd_mul_left m q)

theorem detach {q m : Nat} {A : List Nat} (p : Atom q) (a : Only m q A) :
    Only (q*m) q A := by
  refine ⟨a.1,fun d => ?_⟩
  rw [a.2]
  exact ⟨fun h => ⟨(strip p h.2).mpr h.1,h.2⟩,fun h => ⟨(strip p h.2).mp h.1,h.2⟩⟩

theorem times {m q : Nat} {L A : List Nat} (p : Atom q) (e : Exact m L)
    (a : Only m q A) : Exact (q*m) (nextList L A q) := by
  have pos : 0 < q := by have := p.1;omega
  unfold nextList
  constructor
  · apply List.pairwise_append.mpr
    refine ⟨List.pairwise_map.mpr (List.Pairwise.imp (fun h he => h (Nat.eq_of_mul_eq_mul_left pos he)) e.1),a.1,?_⟩
    intro x hx y hy h
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hx
    exact ((a.2 _).mp hy).2 ⟨d,h.symm⟩
  · intro d
    rw [List.mem_append,List.mem_map,a.2]
    constructor
    · rintro (⟨b,bL,rfl⟩|h)
      · exact Nat.mul_dvd_mul_left _ ((e.2 _).mp bL)
      · exact (strip p h.2).mpr h.1
    · intro h
      by_cases hd : q ∣ d
      · obtain ⟨k,rfl⟩ := hd
        exact Or.inl ⟨k,(e.2 k).mpr ((Nat.mul_dvd_mul_iff_left pos).mp h),rfl⟩
      · exact Or.inr ⟨(strip p hd).mp h,hd⟩

end OddBranch
-- Multiplying by q splits the divisors into scaled old divisors and the
-- unchanged divisors away from q. This remains valid at every exponent.
namespace OddBranch
theorem times_exact {s : Box} {q : Nat} {A : List Nat} (t : Nat) (p : Atom q)
    (e : ExactBox s) (o : Only s.m q A) : ExactBox (grow s q A t) := by
  induction t with
  | zero => exact e
  | succ t ih =>
    have f (i : Nat) : Only (grow s q A i).m q A := by
      induction i with
      | zero => exact o
      | succ i hi => exact detach p hi
    exact times p ih (f t)

theorem no_power {q m : Nat} (p : Atom q) (h : ¬ q ∣ m) (t : Nat) : ¬ q ∣ m^t := by
  induction t with
  | zero => exact Nat.not_dvd_of_pos_of_lt (by simp) p.1
  | succ t ih =>
    rw [Nat.pow_succ]
    exact fun w => (p.2 _ _ w).elim ih h

theorem select {q m : Nat} {A : List Nat} (h : Exact m A) (ne : ¬q ∣ m) :
    Only m q A :=
  ⟨h.1,fun _ => ⟨fun hd => ⟨(h.2 _).mp hd,fun g => ne (Nat.dvd_trans g ((h.2 _).mp hd))⟩,
    fun a => (h.2 _).mpr a.1⟩⟩

theorem co_layer (a : Nat) : co (a+1) = nextList (co a) [1,3,9] 5 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    conv => lhs; rw [co]
    conv => rhs; unfold nextList; rw [co,List.map_append,List.append_assoc]
    unfold nextList at ih
    rw [← ih,show a+1+3=a+3+1 by omega,Nat.pow_succ 5 (a+3)]
    simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append]
    rw [show 5^(a+3)*5 = 5*5^(a+3) by ac_rfl,
        show 3*(5*5^(a+3))=5*(3*5^(a+3)) by ac_rfl,
        show 9*(5*5^(a+3))=5*(9*5^(a+3)) by ac_rfl]

theorem strip_power {q m : Nat} {A : List Nat} (p : Atom q)
    (o : Only m q A) (a : Nat) : Only (q^a*m) q A := by
  induction a with
  | zero => simpa using o
  | succ a ih =>
    rw [Nat.pow_succ,show q^a*q*m = q*(q^a*m) by ac_rfl]
    exact detach p ih

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem co_exact (a : Nat) (p : Atom 5) : Exact (5^a*225) (co a) := by
  induction a with
  | zero =>
    change Exact 225 d225
    apply baseCheck _ _ (by decide) (by decide)
    · simp [d225]
    · decide +kernel
  | succ a ih =>
    have e : Exact 9 [1,3,9] := by
      apply baseCheck _ _ (by decide) (by decide)
      · simp
      · decide
    have h := strip_power p (select (q:=5) e (by decide)) (a+2)
    rw [show 5^(a+2)*9=5^a*225 by rw [Nat.pow_add,Nat.mul_assoc]] at h
    rw [Nat.pow_succ,show 5^a*5*225=5*(5^a*225) by ac_rfl,co_layer]
    exact times p ih h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem exact_core (a b : Nat) (f : Atom 5) (p : Atom 11) : ExactBox (core a b) := by
  have e : Exact 99 d99 := by
    apply baseCheck _ _ (by decide) (by decide)
    · simp [d99]
    · decide +kernel
  have g : ExactBox (fives a) :=
    times_exact a f initial (strip_power f (select e (by decide)) 2)
  apply times_exact b p g
  have ne : ¬11 ∣ 5^a*225 := by
    intro bad
    exact (p.2 _ _ bad).elim (no_power p (by decide) a) (by decide)
  have z := detach p (select (co_exact a f) ne)
  rw [show (fives a).m=11*(5^a*225) by unfold fives; rw [grow_m,show start.m=2475 by rfl];omega]
  exact z

theorem exact_fresh {s : Box} {q : Nat} (p : Atom q) (e : ExactBox s)
    (h : ¬ q ∣ s.m) (t : Nat) : ExactBox (fresh s q t) :=
  times_exact t p e (select e h)

theorem above_fresh {s : Box} {q p : Nat} (t : Nat)
    (hq : Atom q) (hp : 0 < p) (lt : p < q)
    (ne : ¬ q ∣ s.m) : ¬q ∣ (fresh s p t).m := by
  unfold fresh
  rw [grow_m]
  exact fun bad => (hq.2 _ _ bad).elim (no_power hq (Nat.not_dvd_of_pos_of_lt hp lt) _) ne

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem above_core (a b : Nat) {q : Nat} (hq : Atom q) (lt : 11 < q) :
    ¬q ∣ (core a b).m := by
  unfold core fives
  rw [grow_m,grow_m,show start.m=2475 by rfl]
  intro bad
  have np {t : Nat} (h : 0 < t) (l : t ≤ 11) := Nat.not_dvd_of_pos_of_lt h (Nat.lt_of_le_of_lt l lt)
  have m := (hq.2 _ _ bad).resolve_left (no_power hq (np (by decide) (by decide)) _)
  have k := (hq.2 _ _ m).resolve_left (no_power hq (np (by decide) (by decide)) _)
  have z := (hq.2 9 (5^2*11) k).resolve_left (np (by decide) (by decide))
  exact (hq.2 _ _ z).elim (no_power hq (np (by decide) (by decide)) _) (np (by decide) (by decide))

end OddBranch
-- Combine the arithmetic and enumeration results, allowing all exponents
-- in this branch and without using the deficiency of proper divisors.
namespace OddBranch

def NoWeird (m : Nat) : Prop :=
  ∃ L : List Nat, L.Nodup ∧ (∀ d, d ∈ L ↔ d ∣ m ∧ d < m) ∧
    (m < L.sum → ∃ V : List Nat, V.Sublist L ∧ V.sum = m)

theorem conclude {s : Box} (hm : 0 < s.m) (e : ExactBox s)
    (h : 2*s.m < s.total → Reach s.L s.m) : NoWeird s.m := by
  obtain ⟨ne,nd⟩ := List.nodup_cons.mp e.1
  refine ⟨s.L,nd,?_,?_⟩
  · intro d
    have k := e.2 d
    rw [List.mem_cons] at k
    constructor
    · intro hd
      have dv := k.mp (.inr hd)
      exact ⟨dv,Nat.lt_of_le_of_ne (Nat.le_of_dvd hm dv) (fun u => ne (u ▸ hd))⟩
    · rintro ⟨hd,lt⟩
      exact (k.mpr hd).resolve_left (by omega)
  · intro q
    exact h (by unfold Box.total; omega)

theorem branch_m (v w z a b c d e i j k l u : Nat) :
    (branch v w z a b c d e i j k l u).m =
      3^2 * 5^(v+2) * 11^(w+1) * 97^(z+1) *
      a^(i+1)*b^(j+1)*c^(k+1)*d^(l+1)*e^(u+1) := by
  unfold branch fresh core fives
  simp only [grow_m,show start.m=3^2*5^2*11 by rfl,
    Nat.pow_add 5 v 2,Nat.pow_add 11 w 1,Nat.pow_one]
  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem noWeirdBranch (v w z a b c d e i j k l u : Nat)
    (hf : Atom 5) (hg : Atom 11) (h97 : Atom 97)
    (A : Atom a) (B : Atom b) (C : Atom c) (D : Atom d) (E : Atom e)
    (ha : 99 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) :
    let n := 3^2 * 5^(v+2) * 11^(w+1) * 97^(z+1) *
      a^(i+1)*b^(j+1)*c^(k+1)*d^(l+1)*e^(u+1)
    n < 10^21 → NoWeird n := by
  rw [← branch_m v w z a b c d e i j k l u]
  dsimp only
  intro lim
  let s0 := core v w
  let s1 := fresh s0 97 (z+1)
  let s2 := fresh s1 a (i+1)
  let s3 := fresh s2 b (j+1)
  let s4 := fresh s3 c (k+1)
  let s5 := fresh s4 d (l+1)
  let s6 := fresh s5 e (u+1)
  have t0 : ExactBox s0 := exact_core v w hf hg
  have n0 := core_min v w
  have t1 : ExactBox s1 := exact_fresh h97 t0 (above_core v w h97 (by omega)) _
  have n1 : 2475*97 ≤ s1.m :=
    Nat.le_trans (Nat.mul_le_mul_right 97 n0) (fresh_size (by omega) _)
  have t2 : ExactBox s2 := exact_fresh A t1 (above_fresh (z+1) A (by omega) (by omega) (above_core v w A (by omega))) _
  have n2 : 2475*97*a ≤ s2.m :=
    Nat.le_trans (Nat.mul_le_mul_right a n1) (fresh_size (by omega) _)
  have t3 : ExactBox s3 := exact_fresh B t2 (above_fresh (i+1) B (by omega) (by omega) (above_fresh (z+1) B (by omega) (by omega) (above_core v w B (by omega)))) _
  have n3 : 2475*97*a*b ≤ s3.m :=
    Nat.le_trans (Nat.mul_le_mul_right b n2) (fresh_size (by omega) _)
  have t4 : ExactBox s4 := exact_fresh C t3 (above_fresh (j+1) C (by omega) (by omega) (above_fresh (i+1) C (by omega) (by omega) (above_fresh (z+1) C (by omega) (by omega) (above_core v w C (by omega))))) _
  have n4 : 2475*97*a*b*c ≤ s4.m :=
    Nat.le_trans (Nat.mul_le_mul_right c n3) (fresh_size (by omega) _)
  have t5 : ExactBox s5 := exact_fresh D t4 (above_fresh (k+1) D (by omega) (by omega) (above_fresh (j+1) D (by omega) (by omega) (above_fresh (i+1) D (by omega) (by omega) (above_fresh (z+1) D (by omega) (by omega) (above_core v w D (by omega)))))) _
  have n5 : 2475*97*a*b*c*d ≤ s5.m :=
    Nat.le_trans (Nat.mul_le_mul_right d n4) (fresh_size (by omega) _)
  have t6 : ExactBox s6 := exact_fresh E t5 (above_fresh (l+1) E (by omega) (by omega) (above_fresh (k+1) E (by omega) (by omega) (above_fresh (j+1) E (by omega) (by omega) (above_fresh (i+1) E (by omega) (by omega) (above_fresh (z+1) E (by omega) (by omega) (above_core v w E (by omega))))))) _
  have n6 : 2475*97*a*b*c*d*e ≤ s6.m :=
    Nat.le_trans (Nat.mul_le_mul_right e n5) (fresh_size (by omega) _)
  have pos : 0 < s6.m := by
    apply Nat.lt_of_lt_of_le _ n6
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by decide)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
  exact conclude pos t6 (mainArithmetic v w z a b c d e i j k l u ha
    (by omega) (by omega) (by omega) (by omega) lim)

end OddBranch

-- Convert the sublist witness to a finset and unpack the reduction's slots.
namespace OddBranch

theorem atomOfPrime {p : ℕ} (hp : p.Prime) : Atom p :=
  ⟨hp.one_lt, fun _ _ => hp.dvd_mul.mp⟩

theorem fromList {n : ℕ} (h : NoWeird n) : ¬n.Weird := by
  rintro ⟨ab,bad⟩
  obtain ⟨L,nd,allD,fill⟩ := h
  have eq : n.properDivisors = L.toFinset := by
    ext d
    rw [List.mem_toFinset,Nat.mem_properDivisors,allD]
  have pos : 0 < n := by
    by_contra! hn
    have z : n=0 := by omega
    subst n
    simp [Nat.Abundant] at ab
  unfold Nat.Abundant at ab
  rw [eq, List.sum_toFinset (fun d : ℕ => d) nd] at ab
  have gt : n < L.sum := by simpa using ab
  obtain ⟨V,sv,vs⟩ := fill gt
  apply bad
  refine ⟨pos,V.toFinset,?_,?_⟩
  · rw [eq]
    exact fun d hd => List.mem_toFinset.mpr (sv.subset (List.mem_toFinset.mp hd))
  · rw [List.sum_toFinset (fun d : ℕ => d) (nd.sublist sv)]
    simpa using vs

end OddBranch

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H4_R1_H2_R1.H2 := by
  intro xs ys pack _
  obtain ⟨hs,tail,len⟩ := pack
  obtain ⟨⟨p,x⟩,l1,⟨_,e3,_,fix3⟩,h1,rfl⟩ := List.forall₂_cons_left_iff.mp hs
  obtain ⟨⟨r,v⟩,l2,⟨p5,e5,vmin,_⟩,h2,rfl⟩ := List.forall₂_cons_left_iff.mp h1
  obtain ⟨⟨s,w⟩,l3,⟨p11,e11,wmin,_⟩,h3,rfl⟩ := List.forall₂_cons_left_iff.mp h2
  obtain ⟨⟨t,z⟩,l4,⟨p97,e97,zmin,_⟩,h4,rfl⟩ := List.forall₂_cons_left_iff.mp h3
  have e4 := List.forall₂_nil_left_iff.mp h4
  have ex : 2=x := fix3 rfl
  change 3=p at e3
  change 5=r at e5
  change 11=s at e11
  change 97=t at e97
  subst p r s t x l4
  change 2 ≤ v at vmin
  change 1 ≤ w at wmin
  change 1 ≤ z at zmin
  obtain _ | ⟨⟨a,i⟩,ys⟩ := ys
  · simp at len
  obtain _ | ⟨⟨b,j⟩,ys⟩ := ys
  · simp at len
  obtain _ | ⟨⟨c,k⟩,ys⟩ := ys
  · simp at len
  obtain _ | ⟨⟨d,l⟩,ys⟩ := ys
  · simp at len
  obtain _ | ⟨⟨e,u⟩,ys⟩ := ys
  · simp at len
  simp at len
  subst ys
  simp only [List.foldr_cons,List.foldr_nil] at tail
  obtain ⟨ha,_,pa,_,hi,hb,_,pb,_,hj,hc,_,pc,_,hk,hd,_,pd,_,hl,he,_,pe,_,hu,_⟩ := tail
  have claim := OddBranch.noWeirdBranch (v-2) (w-1) (z-1) a b c d e
    (i-1) (j-1) (k-1) (l-1) (u-1)
    (OddBranch.atomOfPrime p5) (OddBranch.atomOfPrime p11) (OddBranch.atomOfPrime p97)
    (OddBranch.atomOfPrime pa) (OddBranch.atomOfPrime pb) (OddBranch.atomOfPrime pc)
    (OddBranch.atomOfPrime pd) (OddBranch.atomOfPrime pe) ha
    (by omega) (by omega) (by omega) (by omega)
  simp only [Nat.sub_add_cancel vmin,Nat.sub_add_cancel wmin,Nat.sub_add_cancel zmin,
    Nat.sub_add_cancel hi,Nat.sub_add_cancel hj,Nat.sub_add_cancel hk,
    Nat.sub_add_cancel hl,Nat.sub_add_cancel hu,Nat.mul_assoc] at claim
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,Nat.mul_one]
  intro lim hw _
  exact OddBranch.fromList (claim lim) hw

