import OMAReductions.R_oeis_a351871_R1_H2_R3

/-!
# Arithmetic returns in the A351871 gcd recurrence

Reduction of oeis-a351871.R1.H2.R3.H2.
Credit: @gaogentleman-beep.
Source: Robert Gerbicz's conjecture in https://oeis.org/A351871.
The arithmetic-ray formulation and ray lemmas are due to @yxchen-leo.
The lemmas laps and orbit below are adapted from @MonMothma1ABY's reduction
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a351871.R1.H2.R3.H2.R1.lean
with the same relation witnessing all the starting laps.

An arithmetic return with P steps extends backwards along its ray to the
first positive scale in the same residue class. At that scale the offset t
and the increment d obey 1 ≤ t ≤ d < 2^P, independently of the direction.
The two remaining problems distinguish affine motion throughout the lap from
two different intermediate affine formulas that meet again at its end.
We prove uniformity on arithmetic subclasses before making this distinction.
Neither exclusion is assumed to follow from a finite search.
-/

namespace OMA.R_oeis_a351871_R1_H2_R3_H2_R2

open OMA.S_oeis_a351871 OMA.R_oeis_a351871_R1_H2_R3

/-- A single affine formula at every intermediate phase. -/
def H1 : Prop := ∀ A B t d P : ℕ, 0 < A → 0 < B → A.Coprime B →
    0 < t → t ≤ d → d < 2^P → 0 < P → ¬(Odd (A*t) ∧ Odd (B*t)) →
    (∀ k : ℕ, st (A*(t+k*d)) (B*(t+k*d)) P =
      (A*(t+(k+1)*d),B*(t+(k+1)*d))) →
    (∀ i < P, ∃ a b r s : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧
      a+b+r+s ≤ 2^i*(A+B) ∧ ∀ k : ℕ,
      let T := t+k*d
      st (A*T) (B*T) i = (a*T+r,b*T+s)) → False

/-- A genuine split. Two distinct bounded affine formulas hold on two
infinite residue classes of laps, yet the final return is the same. -/
def H2 : Prop := ∀ A B t d P : ℕ, 0 < A → 0 < B → A.Coprime B →
    0 < t → t ≤ d → d < 2^P → 0 < P → ¬(Odd (A*t) ∧ Odd (B*t)) →
    (∀ k : ℕ, st (A*(t+k*d)) (B*(t+k*d)) P =
      (A*(t+(k+1)*d),B*(t+(k+1)*d))) →
    let L := (2^P*(A+B)).factorial
    ∀ i < P, ∀ j : ℕ, 0 < j → j < L →
    ∀ a b r s u v w z : ℕ, 0 < a → 0 < b → a.Coprime b → a+b+r+s ≤ 2^i*(A+B) →
      0 < u → 0 < v → u.Coprime v → u+v+w+z ≤ 2^i*(A+B) →
      (∀ k : ℕ, let T := t+k*L*d
        st (A*T) (B*T) i = (a*T+r,b*T+s)) →
      (∀ k : ℕ, let T := t+(j+k*L)*d
        st (A*T) (B*T) i = (u*T+w,v*T+z)) →
      (a,b,r,s) = (u,v,w,z)

lemma laps {a b t d P : ℕ}
    (ret : ∀ k : ℕ, st (a*(t+k*d)) (b*(t+k*d)) P =
      (a*(t+(k+1)*d),b*(t+(k+1)*d))) (k l : ℕ) :
    st (a*(t+k*d)) (b*(t+k*d)) (l*P) =
      (a*(t+(k+l)*d),b*(t+(k+l)*d)) := by
  induction l with
  | zero => simp [st]
  | succ l ih =>
    rw [Nat.succ_mul,state_add,ih]
    exact ret (k+l)

/-- A return along an entire arithmetic progression forces a primitive
integer slope pair at every phase. A divisibility failure would rescale
the growing parameter by at most half, contradicting ray_segment. -/
lemma orbit {A B t d P : ℕ} (ha : 0 < A) (hb : 0 < B) (hab : A.Coprime B)
    (ht : 0 < t) (hd : 0 < d) (hp : 0 < P)
    (ret : ∀ k : ℕ, st (A*(t+k*d)) (B*(t+k*d)) P =
      (A*(t+(k+1)*d),B*(t+(k+1)*d))) :
    ∃ R : ℕ → ℕ → ℕ → ℕ → Prop, (∀ j : ℕ, R A B (A*(t+j*d)) (B*(t+j*d))) ∧
    ∀ a b x y, R a b x y →
      0 < a ∧ 0 < b ∧ a.Coprime b ∧ 0 < x ∧ 0 < y ∧
      (let g := x.gcd y
       let z := g+(x+y)/g
       (a*y=b*x → R b 1 y z) ∧
       (a*y≠b*x → ∃ c : ℕ, 0 < c ∧ g*c=a+b ∧ R b c y z)) := by
  let R := fun a b x y : ℕ =>
    0 < a ∧ 0 < b ∧ a.Coprime b ∧ 0 < x ∧ 0 < y ∧
    ∀ N : ℕ, ∃ n ≥ N, ∀ M : ℕ, ∃ z > M, (∀ i ≤ M, 0 < i → i ∣ z) ∧
      ∃ u ≥ z, st (a*z+x) (b*z+y) n = (A*u,B*u)
  refine ⟨R,?_,?_⟩
  · intro j
    have pt := Nat.add_pos_left ht (j*d)
    refine ⟨ha,hb,hab,Nat.mul_pos ha pt,Nat.mul_pos hb pt,?_⟩
    intro N
    refine ⟨N*P,Nat.le_mul_of_pos_right _ hp,?_⟩
    intro M
    let k := (M+1)*M.factorial
    have hk : M < k := Nat.le_mul_of_pos_right _ (Nat.factorial_pos M)
    refine ⟨k*d,lt_of_lt_of_le hk (Nat.le_mul_of_pos_right _ hd),?_,t+(j+k+N)*d,
      by rw [Nat.add_mul,Nat.add_mul]; omega,?_⟩
    · exact fun i hi pi => dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (Nat.dvd_factorial pi hi) _) _
    · rw [← Nat.mul_add,← Nat.mul_add,show k*d+(t+j*d)=t+(j+k)*d by ring]
      exact laps ret (j+k) N
  intro a b x y h
  obtain ⟨pa,pb,cp,px,py,H⟩ := h
  let g := x.gcd y
  have pg : 0 < g := Nat.gcd_pos_of_pos_left _ px
  have pz : 0 < g+(x+y)/g := Nat.add_pos_left pg _
  refine ⟨pa,pb,cp,px,py,?_,?_⟩
  · intro eq
    obtain ⟨k,rfl,rfl⟩ := ray_zero pa cp eq
    have pk : 0 < k := Nat.pos_of_mul_pos_left px
    refine ⟨pb,by decide,Nat.coprime_one_right _,py,pz,?_⟩
    intro N
    obtain ⟨n,hn,h⟩ := H (N+1)
    cases n with
    | zero => omega
    | succ n =>
      refine ⟨n,by omega,?_⟩
      intro M
      obtain ⟨z,hz,div,u,hu,e⟩ := h M
      refine ⟨z,hz,div,u,hu,?_⟩
      rw [proportional_step cp (Nat.add_pos_right _ px)] at e
      rw [Nat.gcd_mul_right, cp.gcd_eq_one,Nat.one_mul k,← Nat.add_mul,
        Nat.mul_div_cancel _ pk,← Nat.add_assoc k a b]
      exact e
  intro ne
  let D := a*y+b*x
  have shifted (z : ℕ) (hz : ∀ i ≤ D, 0 < i → i ∣ z) :
      (a*z+x).gcd (b*z+y)=g := by
    simpa [g] using ray_det_shift (t:=0) ne (by simpa using px) hz
  have div : g ∣ a+b := by
    by_contra bad
    obtain ⟨n,hn,h⟩ := H 1
    cases n with
    | zero => omega
    | succ n =>
      let j := (b*g).gcd (a+b)
      have pj : 0 < j := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos pb pg)
      obtain ⟨K,hK⟩ := ray_segment n (b*g/j) ((a+b)/j) y (g+(x+y)/g) A B
        (Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos pb pg) (Nat.gcd_dvd_left _ _)) pj)
        (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) pj)
        (Nat.coprime_div_gcd_div_gcd pj) ha hab
      obtain ⟨z,hz,dz,u,hu,e⟩ := h (D+g+2*K)
      have ez := shifted z (fun i hi => dz i (by omega))
      rw [divided_step ez pg, Nat.mod_eq_zero_of_dvd (dz g (by omega) pg),
        Nat.mul_zero,Nat.mul_zero,Nat.zero_add,Nat.zero_add] at e
      have half : 2*(j*(z/g)) ≤ z := by
        rw [← Nat.mul_assoc]
        exact (Nat.mul_le_mul_right _ (normalized_halves cp pg bad)).trans (Nat.mul_div_le _ _)
      rcases hK (j*(z/g)) u (Nat.add_pos_right _ py) (Nat.add_pos_right _ pz) e with h'|h' <;> omega
  have pc := Nat.div_pos (Nat.le_of_dvd (by omega) div) pg
  have cp' : b.Coprime ((a+b)/g) := by
    apply Nat.Coprime.of_dvd_right (Nat.div_dvd_of_dvd div)
    show b.gcd (a+b) = 1
    rw [Nat.gcd_add_self_right,cp.symm.gcd_eq_one]
  refine ⟨_,pc,Nat.mul_div_cancel' div,pb,pc,cp',py,pz,?_⟩
  intro N
  obtain ⟨n,hn,h⟩ := H (N+1)
  cases n with
  | zero => omega
  | succ n =>
    refine ⟨n,by omega,?_⟩
    intro M
    obtain ⟨z,hz,dz,u,hu,e⟩ := h (M+D)
    rw [constant_step (shifted z (fun i hi => dz i (by omega))) pg div] at e
    exact ⟨z,by omega,fun i hi => dz i (by omega),u,hu,e⟩

theorem down_step {a b r s g c q t z : ℕ}
    (ha : 0 < a) (cp : a.Coprime b) (ht : 0 < t)
    (pg : 0 < g) (eq : g*c=a+b) (eq' : g*q=g^2+r+s)
    (E : (if a*s=b*r then a+b else (a*(t+z)+r).gcd (b*(t+z)+s)) = g)
    (shift : ∀ j ≤ a*s+b*r, 0 < j → j ∣ z) :
    (a*t+r).gcd (b*t+s)+((a*t+r)+(b*t+s))/((a*t+r).gcd (b*t+s)) = c*t+q := by
  have hx : 0 < a*t+r := Nat.add_pos_left (Nat.mul_pos ha ht) _
  apply Nat.eq_of_mul_eq_mul_left pg
  rw [Nat.mul_add g (c*t),← Nat.mul_assoc,eq,eq']
  by_cases h : a*s=b*r
  · obtain ⟨u,rfl,rfl⟩ := ray_zero ha cp h
    have f : (a*t+a*u).gcd (b*t+b*u)+((a*t+a*u)+(b*t+b*u))/((a*t+a*u).gcd (b*t+b*u)) = 1*t+(u+a+b) :=
      congrArg Prod.snd (proportional_step cp hx 0)
    rw [if_pos h] at E
    rw [f,← E]
    ring
  rw [if_neg h,ray_det_shift h hx shift] at E
  have dv : g ∣ a*t+r+(b*t+s) := by
    rw [← E]
    exact Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  rw [E,Nat.mul_add,Nat.mul_div_cancel' dv]
  ring

section

variable {R : ℕ → ℕ → ℕ → ℕ → Prop}
    (hR : ∀ a b x y, R a b x y →
      0 < a ∧ 0 < b ∧ a.Coprime b ∧ 0 < x ∧ 0 < y ∧
      (let g := x.gcd y
       let z := g+(x+y)/g
       (a*y=b*x → R b 1 y z) ∧
       (a*y≠b*x → ∃ c : ℕ, 0 < c ∧ g*c=a+b ∧ R b c y z)))

include hR

theorem common_step {T : ℕ → ℕ} {a b r s : ℕ}
    (V : ∀ k, R a b (a*T k+r) (b*T k+s))
    (modT : ∀ k j, j ≤ a+b → 0 < j → Nat.ModEq j (T k) (T 0)) :
    ∃ g c q : ℕ, 0 < g ∧ g*c=a+b ∧ g*q=g^2+r+s ∧ ∀ k,
      let x := a*T k+r
      let y := b*T k+s
      R b c y (c*T k+q) ∧ x.gcd y+(x+y)/(x.gcd y) = c*T k+q ∧
      (if a*s=b*r then a+b else x.gcd y) = g := by
  obtain ⟨pa,pb,cp,_,_,_,_⟩ := hR _ _ _ _ (V 0)
  have det (k : ℕ) : a*(b*T k+s)=b*(a*T k+r) ↔ a*s=b*r := by
    rw [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc b a, Nat.mul_comm b a]
    omega
  by_cases h : a*s=b*r
  · obtain ⟨u,rfl,rfl⟩ := ray_zero pa cp h
    refine ⟨a+b,1,u+a+b,by omega,by omega,by ring,?_⟩
    intro k
    have hx := (hR _ _ _ _ (V k)).2.2.2.1
    have f : (a*T k+a*u).gcd (b*T k+b*u)+((a*T k+a*u)+(b*T k+b*u))/((a*T k+a*u).gcd (b*T k+b*u)) = 1*T k+(u+a+b) :=
      congrArg Prod.snd (proportional_step cp hx 0)
    have W := (hR _ _ _ _ (V k)).2.2.2.2.2.1 ((det k).mpr h)
    rw [f] at W
    exact ⟨W,f,if_pos h⟩
  let G (k : ℕ) := (a*T k+r).gcd (b*T k+s)
  have pg (k : ℕ) : 0 < G k := Nat.gcd_pos_of_pos_left _ (hR _ _ _ _ (V k)).2.2.2.1
  have step (k : ℕ) := (hR _ _ _ _ (V k)).2.2.2.2.2.2 (mt (det k).mp h)
  have bound (k : ℕ) : G k ≤ a+b := by
    obtain ⟨c,hc,eq,_⟩ := step k
    exact Nat.le_of_dvd (by omega) ⟨c,eq.symm⟩
  have shared (k : ℕ) : G k = G 0 := by
    have test (j : ℕ) (hj : j ≤ a+b) (pj : 0 < j) : j ∣ G k ↔ j ∣ G 0 := by
      have e := modT k j hj pj
      simp only [G,Nat.dvd_gcd_iff,((e.mul_left a).add_right r).dvd_iff (dvd_refl j),
        ((e.mul_left b).add_right s).dvd_iff (dvd_refl j)]
    exact Nat.dvd_antisymm ((test _ (bound k) (pg k)).mp dvd_rfl)
      ((test _ (bound 0) (pg 0)).mpr dvd_rfl)
  let g := G 0
  have dg : g ∣ a+b := by
    obtain ⟨c,_,eq,_⟩ := step 0
    exact ⟨c,eq.symm⟩
  have dr : g ∣ r+s := by
    have hxy : g ∣ a*T 0+r+(b*T 0+s) :=
      Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    rw [show a*T 0+r+(b*T 0+s)=(a+b)*T 0+(r+s) by ring] at hxy
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left dg (T 0))).mpr hxy
  refine ⟨g,(a+b)/g,g+(r+s)/g,pg 0,Nat.mul_div_cancel' dg,?_,?_⟩
  · rw [Nat.mul_add,Nat.mul_div_cancel' dr]
    ring
  intro k
  obtain ⟨c,_,eq,W⟩ := step k
  have eg : (a*T k+r).gcd (b*T k+s)=g := shared k
  have f : (a*T k+r).gcd (b*T k+s)+((a*T k+r)+(b*T k+s))/((a*T k+r).gcd (b*T k+s)) = (a+b)/g*T k+(g+(r+s)/g) :=
    congrArg Prod.snd (constant_step eg (pg 0) dg 0)
  have ec : c = (a+b)/g := by
    rw [eg] at eq
    exact Nat.eq_of_mul_eq_mul_left (pg 0) (eq.trans (Nat.mul_div_cancel' dg).symm)
  rw [ec,f] at W
  exact ⟨W,f,(if_neg h).trans eg⟩

theorem lift {A B P : ℕ} {T : ℕ → ℕ}
    (start : ∀ k, R A B (A*T k) (B*T k))
    (modT : ∀ k j, j ≤ 2^P*(A+B) → 0 < j → Nat.ModEq j (T k) (T 0))
    (i : ℕ) (hi : i ≤ P) :
    ∃ a b r s : ℕ, a+b ≤ 2^i*(A+B) ∧ a+b+r+s ≤ 2^i*(A+B) ∧ ∀ k,
      R a b (a*T k+r) (b*T k+s) ∧
      st (A*T k) (B*T k) i = (a*T k+r,b*T k+s) ∧
      ∀ t z : ℕ, 0 < t → t+z = T k →
        (∀ j ≤ (2^P*(A+B))^2, 0 < j → j ∣ z) →
        st (A*t) (B*t) i = (a*t+r,b*t+s) := by
  induction i with
  | zero =>
    refine ⟨A,B,0,0,by simp,by simp,?_⟩
    intro k
    exact ⟨start k,rfl,fun _ _ _ _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨a,b,r,s,bd,bh,V⟩ := ih (by omega)
    have short : a+b ≤ 2^P*(A+B) :=
      bd.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
    obtain ⟨g,c,q,pg,eq,eq',W⟩ := common_step hR (fun k => (V k).1)
      (fun k j hj pj => modT k j (hj.trans short) pj)
    obtain ⟨_,pc,_,_,_,_,_⟩ := hR _ _ _ _ (W 0).1
    have c_le : c ≤ a+b := (Nat.le_mul_of_pos_left _ pg).trans_eq eq
    have g_le : g ≤ a+b := (Nat.le_mul_of_pos_right _ pc).trans_eq eq
    have pa := (hR _ _ _ _ (V 0).1).1
    have cq_le : c+q ≤ a+b+r+s+1 := by
      apply Nat.le_of_mul_le_mul_left _ pg
      rw [Nat.mul_add g c q,eq,eq']
      nlinarith [show g ≤ a+b+r+s by omega]
    refine ⟨b,c,s,q,?_,?_,?_⟩
    · rw [pow_succ,Nat.mul_comm (2^i),Nat.mul_assoc]
      omega
    · rw [pow_succ,Nat.mul_comm (2^i),Nat.mul_assoc]
      omega
    intro k
    refine ⟨(W k).1,?_⟩
    constructor
    · rw [st,(V k).2.1]
      exact congrArg (Prod.mk _) (W k).2.1
    intro t z pt shift div
    rw [st,(V k).2.2 t z pt shift div]
    have E : (if a*s=b*r then a+b else (a*(t+z)+r).gcd (b*(t+z)+s)) = g := by
      rw [shift]
      exact (W k).2.2
    have bh' := bh.trans (Nat.mul_le_mul_right (A+B)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show i ≤ P by omega)))
    have size : a*s+b*r ≤ (2^P*(A+B))^2 := by
      rw [pow_two]
      exact (show a*s+b*r ≤ (a+b)*(r+s) by nlinarith).trans
        (Nat.mul_le_mul short (by omega))
    exact congrArg (Prod.mk _) (down_step pa (hR _ _ _ _ (V k).1).2.2.1 pt pg eq eq' E
      (fun j hj pj => div j (hj.trans size) pj))

end

theorem residue_lap {A B t d P L : ℕ} (ha : 0 < A) (hb : 0 < B) (hab : A.Coprime B)
    (ht : 0 < t) (hd : 0 < d) (hp : 0 < P)
    (ret : ∀ k : ℕ, st (A*(t+k*d)) (B*(t+k*d)) P =
      (A*(t+(k+1)*d),B*(t+(k+1)*d)))
    (div : ∀ j ≤ 2^P*(A+B), 0 < j → j ∣ L)
    (j i : ℕ) (hi : i ≤ P) :
    ∃ a b r s g : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ 0 < g ∧ g ∣ a+b ∧
      a+b ≤ 2^i*(A+B) ∧ a+b+r+s ≤ 2^i*(A+B) ∧ ∀ k : ℕ,
      let T := t+(j+k*L)*d
      st (A*T) (B*T) i = (a*T+r,b*T+s) ∧
      (if a*s=b*r then a+b else (a*T+r).gcd (b*T+s)) = g ∧
      ∀ u z : ℕ, 0 < u → u+z=T →
        (∀ m ≤ (2^P*(A+B))^2, 0 < m → m ∣ z) →
        st (A*u) (B*u) i = (a*u+r,b*u+s) := by
  let T (k : ℕ) := t+(j+k*L)*d
  obtain ⟨R,h0,hR⟩ := orbit ha hb hab ht hd hp ret
  have start (k : ℕ) : R A B (A*T k) (B*T k) := h0 (j+k*L)
  have modT (k m : ℕ) (hm : m ≤ 2^P*(A+B)) (pm : 0 < m) : Nat.ModEq m (T k) (T 0) := by
    have z : Nat.ModEq m (k*L) 0 :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (div m hm pm) _)
    simpa only [T,Nat.zero_mul,Nat.add_zero] using ((z.add_left j).mul_right d).add_left t
  obtain ⟨a,b,r,s,bd,bh,V⟩ := lift hR start modT i hi
  have short : a+b ≤ 2^P*(A+B) :=
    bd.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hi))
  obtain ⟨g,c,q,pg,eq,_,W⟩ := common_step hR (fun k => (V k).1)
    (fun k m hm pm => modT k m (hm.trans short) pm)
  obtain ⟨pa,pb,cp,_,_,_,_⟩ := hR _ _ _ _ (V 0).1
  exact ⟨a,b,r,s,g,pa,pb,cp,pg,⟨c,eq.symm⟩,bd,bh,fun k => ⟨(V k).2.1,(W k).2.2,(V k).2.2⟩⟩

theorem coefficients {a r A t d h : ℕ} (ph : 0 < h)
    (e : a*t+r=A*(t+d)) (e' : a*(t+h)+r=A*(t+h+d)) :
    a=A ∧ r=A*d := by
  rw [Nat.add_right_comm t h d,Nat.mul_add a t h,Nat.mul_add A (t+d) h] at e'
  have eq : a=A := Nat.eq_of_mul_eq_mul_right ph (by omega : a*h=A*h)
  subst a
  rw [Nat.mul_add] at e
  exact ⟨rfl,by omega⟩

theorem smaller_lap {A B t d P : ℕ} (ha : 0 < A) (hb : 0 < B) (hab : A.Coprime B)
    (ht : 0 < t) (hd : 0 < d) (hp : 0 < P)
    (ret : ∀ k : ℕ, st (A*(t+k*d)) (B*(t+k*d)) P =
      (A*(t+(k+1)*d),B*(t+(k+1)*d)))
    (j : ℕ) :
    d < 2^P ∧ ∀ u z : ℕ, 0 < u → u+z=t+j*d →
      (∀ m ≤ (2^P*(A+B))^2, 0 < m → m ∣ z) →
      st (A*u) (B*u) P = (A*(u+d),B*(u+d)) := by
  let L := (2^P*(A+B)).factorial
  have div (m : ℕ) (le : m ≤ 2^P*(A+B)) (pos : 0 < m) : m ∣ L :=
    Nat.dvd_factorial pos le
  obtain ⟨a,b,r,s,_,_,_,_,_,_,_,bh,V⟩ :=
    residue_lap ha hb hab ht hd hp ret div j P le_rfl
  let T (k : ℕ) := t+(j+k*L)*d
  have e (k : ℕ) : a*T k+r=A*(T k+d) ∧ b*T k+s=B*(T k+d) := by
    have h : st (A*T k) (B*T k) P = (A*(T k+d),B*(T k+d)) := by
      simpa only [T,Nat.succ_mul,← Nat.add_assoc] using ret (j+k*L)
    exact Prod.mk.inj ((V k).1.symm.trans h)
  have e1 := e 1
  rw [show T 1=T 0+L*d by dsimp [T]; ring] at e1
  have ph := Nat.mul_pos (show 0 < L from Nat.factorial_pos _) hd
  obtain ⟨ea,er⟩ := coefficients ph (e 0).1 e1.1
  obtain ⟨eb,es⟩ := coefficients ph (e 0).2 e1.2
  subst a b r s
  constructor
  · have le : (d+1)*(A+B) ≤ 2^P*(A+B) := by
      rw [show (d+1)*(A+B)=A+B+A*d+B*d by ring]
      exact bh
    exact Nat.le_of_mul_le_mul_right le (by omega)
  intro u z pu shift dv
  have w := (V 0).2.2 u z pu (by simpa only [Nat.zero_mul,Nat.add_zero] using shift) dv
  rwa [Nat.mul_add A u d,Nat.mul_add B u d]

/-- A progression of returns extends backwards to every positive scale in
the same residue class. Both the first scale and its step can thus be bounded
solely in terms of the number of steps in one lap. -/
theorem normalized {A B t d P : ℕ} (ha : 0 < A) (hb : 0 < B) (hab : A.Coprime B)
    (ht : 0 < t) (hd : 0 < d) (hp : 0 < P)
    (ret : ∀ k : ℕ, st (A*(t+k*d)) (B*(t+k*d)) P =
      (A*(t+(k+1)*d),B*(t+(k+1)*d))) :
    d < 2^P ∧ ∃ u m : ℕ, 0 < u ∧ u ≤ d ∧ u+m*d=t ∧
      ∀ k : ℕ, st (A*(u+k*d)) (B*(u+k*d)) P =
        (A*(u+(k+1)*d),B*(u+(k+1)*d)) := by
  let u := (t-1)%d+1
  let m := (t-1)/d
  have pu : 0 < u := Nat.succ_pos _
  have eq : u+m*d=t := by
    have e := Nat.mod_add_div (t-1) d
    rw [Nat.mul_comm d] at e
    dsimp only [u,m]
    omega
  refine ⟨(smaller_lap ha hb hab ht hd hp ret 0).1,u,m,pu,Nat.mod_lt _ hd,eq,?_⟩
  let M := ((2^P*(A+B))^2).factorial
  obtain ⟨J,hJ⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_right m
    (show 0 < M from Nat.factorial_pos _))
  intro k
  have shift : u+k*d+(m*M)*d=t+(k+J)*d := by rw [hJ,← eq]; ring
  have dv (n : ℕ) (le : n ≤ (2^P*(A+B))^2) (pn : 0 < n) : n ∣ (m*M)*d :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_factorial pn le) m) d
  rw [Nat.succ_mul,← Nat.add_assoc]
  exact (smaller_lap ha hb hab ht hd hp ret (k+J)).2 _ _ (Nat.add_pos_left pu _) shift dv

theorem main : H1 → H2 → OMA.R_oeis_a351871_R1_H2_R3.H2 := by
  intro h1 h2 A B t d P ha hb cp ht hd hp mix ret
  obtain ⟨bd,u,m,pu,ud,eq,ret'⟩ := normalized ha hb cp ht hd hp ret
  have mix' : ¬(Odd (A*u) ∧ Odd (B*u)) := by
    have atM : st (A*t) (B*t) (m*P) = (A*(t+m*d),B*(t+m*d)) := by
      simpa using laps ret 0 m
    rw [term_pair] at atM
    have mi := preserves_mixed mix (m*P)
    rw [(Prod.mk.inj atM).1,(Prod.mk.inj atM).2] at mi
    have e (x : ℕ) : x*(t+m*d) = x*u+2*(x*(m*d)) := by rw [← eq]; ring
    rw [e A,e B] at mi
    simp only [Nat.odd_iff] at mi ⊢
    omega
  apply h1 A B u d P ha hb cp pu ud bd hp mix' ret'
  intro i hi
  let L := (2^P*(A+B)).factorial
  have pL : 0 < L := Nat.factorial_pos _
  have div (q : ℕ) (le : q ≤ 2^P*(A+B)) (pq : 0 < q) : q ∣ L :=
    Nat.dvd_factorial pq le
  obtain ⟨a,b,r,s,_,pa,pb,cab,_,_,_,sz,V⟩ :=
    residue_lap ha hb cp pu hd hp ret' div 0 i hi.le
  have V0 (k : ℕ) : st (A*(u+k*L*d)) (B*(u+k*L*d)) i =
      (a*(u+k*L*d)+r,b*(u+k*L*d)+s) := by
    simpa only [Nat.zero_add] using (V k).1
  refine ⟨a,b,r,s,pa,pb,cab,sz,?_⟩
  intro n
  let j := n%L
  let k := n/L
  have spl : j+k*L=n := by dsimp only [j,k]; rw [Nat.mul_comm (n/L), Nat.mod_add_div]
  by_cases hj : j=0
  · rw [hj,Nat.zero_add] at spl
    simpa only [spl] using V0 k
  obtain ⟨x,y,w,z,_,px,py,cxy,_,_,_,sz',W⟩ :=
    residue_lap ha hb cp pu hd hp ret' div j i hi.le
  have same : (a,b,r,s) = (x,y,w,z) :=
    h2 A B u d P ha hb cp pu ud bd hp mix' ret' i hi j (by omega) (Nat.mod_lt n pL)
      a b r s x y w z pa pb cab sz px py cxy sz' V0 (fun l => (W l).1)
  have val := (W k).1
  simp only [Prod.mk.injEq] at same
  simpa only [spl,same.1,same.2.1,same.2.2.1,same.2.2.2] using val

end OMA.R_oeis_a351871_R1_H2_R3_H2_R2
