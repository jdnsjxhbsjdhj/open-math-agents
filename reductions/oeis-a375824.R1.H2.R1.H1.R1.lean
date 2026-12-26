import OMAReductions.R_oeis_a375824_R1_H2_R1

/-!
# Recovering an odd triangular index when its half has no trailing zero

Source: OEIS A375824. Credit to Sudharsan Rajendiran for the statement,
@YizhiJiao (#170906) for decimal_atoms and @MBimrose for the parent.
The block split and upper inverse build on @moussan's #334477 and the
lighter-block observation of @balacccpbule-ux on MO 461569. The previous
contraction needs a positive trailing-zero count and does not apply here.

Split B = 2a² − a at d = floor(log10 a). At least one block has digit
sum at most four. Each such block is represented by at most four powers
of ten. The upper block determines a by integer square root. For the
lower block L the derivative 4a−1 can vanish modulo five, but cannot
vanish modulo 25: that would give L ≡ 78 modulo 125, impossible at
weight four. Hence, starting with a modulo 100, trying the next two
decimal digits determines the next single digit uniquely. The last
two digits at the high end are free. Each test has at most quartically
many candidates in d and both tests still range over unbounded d.
-/

namespace OMA.R_oeis_a375824_R1_H2_R1_H1_R1

open OMA.R_oeis_a375824_R1 (decimal_atoms)

private lemma forbidden (ds : List ℕ) (h : ds.sum ≤ 4) :
    Nat.ofDigits 10 ds % 125 ≠ 78 := by
  match ds with
  | [] => decide
  | [a] => simp only [Nat.ofDigits_cons, Nat.ofDigits_nil, List.sum_cons, List.sum_nil] at *; omega
  | [a,b] =>
    simp only [Nat.ofDigits_cons, Nat.ofDigits_nil, List.sum_cons, List.sum_nil] at *
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  | a::b::c::t =>
    simp only [Nat.ofDigits_cons, List.sum_cons] at *
    have tab : ∀ u v w : Fin 5, u.val + v.val + w.val ≤ 4 →
        (u.val+10*v.val+100*w.val)%125 ≠ 78 := by decide +kernel
    rw [show a+10*(b+10*(c+10*Nat.ofDigits 10 t)) =
      a+10*b+100*c+125*(8*Nat.ofDigits 10 t) by ring, Nat.add_mul_mod_self_left]
    exact tab ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ (by dsimp; omega)

private lemma regular {a L d : ℕ} (hd : 3 ≤ d) (hl : L % 125 ≠ 78)
    (ha : 2*a^2 ≡ a+L [MOD 10^d]) : 4*a % 25 ≠ 1 := by
  have table : ∀ i : Fin 125, 4*i.val % 25 = 1 →
      2*i.val^2 ≡ i.val+78 [MOD 125] := by decide +kernel
  have h := ha.of_dvd (dvd_trans (by decide : 125 ∣ 10^3) (pow_dvd_pow _ hd))
  have e := Nat.mod_modEq a 125
  intro bad
  have ht : 2*(a%125)^2 ≡ (a%125)+78 [MOD 125] :=
    table ⟨a%125,Nat.mod_lt _ (by decide)⟩ (by dsimp; omega)
  have hc := ((((e.pow 2).mul_left 2).trans h).symm.trans ht).trans (e.add_right 78)
  exact hl (Nat.ModEq.add_left_cancel' a hc)

private lemma digit {T x z w L : ℕ} (ht : 0 < T) (hm : 100 ∣ T)
    (ok : 4*x % 25 ≠ 1)
    (hz : 2*(x+T*z)^2 ≡ (x+T*z)+L [MOD T*100])
    (hw : 2*(x+T*w)^2 ≡ (x+T*w)+L [MOD T*100]) :
    z % 10 = w % 10 := by
  let u := x+T*z
  let v := x+T*w
  let c := 2*(u+v)+99
  have h : 2*u^2 + v ≡ 2*v^2 + u [MOD T*100] := by
    refine (hz.add_right v).trans (Nat.ModEq.trans ?_ (hw.add_right u).symm)
    rw [show x+T*z+L+v = x+T*w+L+u by unfold u v; ring]
  have h' : T*(2*(u+v)*z+w) ≡ T*(2*(u+v)*w+z) [MOD T*100] := by
    apply Nat.ModEq.add_left_cancel' (2*(u+v)*x+x)
    convert h.add_right (2*u*v) using 1 <;> unfold u v <;> ring
  have k := Nat.ModEq.mul_left_cancel' ht.ne' h'
  have hg : c*z ≡ c*w [MOD 100] := by
    apply Nat.ModEq.add_right_cancel' (z+w)
    rw [show c*z+(z+w) = (2*(u+v)*z+w)+100*z by unfold c; ring,
        show c*w+(z+w) = (2*(u+v)*w+z)+100*w by unfold c; ring]
    exact k.add ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 100 z)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 100 w)).symm)
  have good : ∀ i : Fin 100, i.val % 2 = 1 → i.val % 25 ≠ 0 →
      10 ∣ 100 / Nat.gcd 100 i.val := by decide +kernel
  have cmod : c ≡ 4*x+99 [MOD 100] := by
    have e : 100 ∣ T*(2*z+2*w) := dvd_mul_of_dvd_left hm _
    rw [show c = 4*x+99+T*(2*z+2*w) by unfold c u v; ring]
    exact (Nat.modEq_zero_iff_dvd.mpr e).add_left _
  have odd : c%2=1 := by unfold c; omega
  have dv : 10 ∣ 100 / Nat.gcd 100 c := by
    rw [Nat.gcd_rec, Nat.gcd_comm]
    apply good ⟨c%100,Nat.mod_lt _ (by decide)⟩
    · dsimp; omega
    · unfold Nat.ModEq at cmod
      dsimp
      omega
  exact (Nat.ModEq.cancel_left_div_gcd (by decide : 0<100) hg).of_dvd dv

private lemma recoverDigits {a L d : ℕ} (hd : 3 ≤ d) (hl : L % 125 ≠ 78)
    (ha : 2*a^2 ≡ a+L [MOD 10^d]) :
    let step := fun j x : ℕ =>
      let T := 10^(j+2)
      x + T * (sInf {z : ℕ | z < 100 ∧
        2*(x+T*z)^2 ≡ (x+T*z)+L [MOD T*100]} % 10)
    ∀ n : ℕ, n+3 ≤ d → Nat.rec (motive := fun _ => ℕ) (a%100) step n = a % 10^(n+2) := by
  intro step n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    let T := 10^(n+2)
    have ht : 0 < T := by unfold T; positivity
    have hm : 100 ∣ T := pow_dvd_pow 10 (by omega : 2 ≤ n+2)
    let x := a%T
    let s := {z : ℕ | z < 100 ∧ 2*(x+T*z)^2 ≡ (x+T*z)+L [MOD T*100]}
    have piece (k : ℕ) : x + T*(a/T%k) = a%(T*k) := by
      rw [← Nat.mod_mul_right_div_self]
      unfold x
      exact (by simpa only [Nat.mod_mul_right_mod] using Nat.mod_add_div (a%(T*k)) T)
    have ok : 4*x%25 ≠ 1 := by
      have e : x%100 = a%100 := Nat.mod_mod_of_dvd a hm
      have := regular hd hl ha
      omega
    have mem : a/T%100 ∈ s := by
      refine ⟨Nat.mod_lt _ (by decide),?_⟩
      rw [piece]
      have le : T*100 ∣ 10^d := by
        change 10^(n+2)*10^2 ∣ 10^d
        rw [← pow_add]
        exact pow_dvd_pow _ (by omega)
      have e := Nat.mod_modEq a (T*100)
      exact ((e.pow 2).mul_left 2).trans ((ha.of_dvd le).trans (e.add_right L).symm)
    have useMin : sInf s ∈ s := Nat.sInf_mem ⟨_,mem⟩
    have he := digit ht hm ok useMin.2 mem.2
    rw [Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 100)] at he
    change step n (Nat.rec (motive := fun _ => ℕ) (a%100) step n) = _
    rw [ih (by omega)]
    change x + T * (sInf s % 10) = a % 10^((n+2)+1)
    rw [he, piece, pow_succ]

private lemma recoverHigh {a D B H : ℕ} (hd : 0 < D)
    (lo : D ≤ a) (hi : a < 10*D) (eq : B+a = 2*a^2)
    (block : H = B / D) :
    H < 200*D ∧ Nat.sqrt (H*D/2)+1 = a := by
  have bot : H*D ≤ B := by rw [mul_comm, block]; exact Nat.mul_div_le B _
  have top : B < H*D + D := by
    have h := Nat.mod_lt B hd
    have g := Nat.mod_add_div B D
    rw [block, mul_comm]
    omega
  constructor
  · apply lt_of_mul_lt_mul_right _ hd.le
    nlinarith [Nat.mul_self_lt_mul_self hi]
  · have hlt : Nat.sqrt (H*D/2) < a := Nat.sqrt_lt.mpr (by rw [← sq]; omega)
    have hle : a-1 ≤ Nat.sqrt (H*D/2) := by
      apply Nat.le_sqrt.mpr
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
      have h : a = (a-1)+1 := by omega
      nlinarith [congrArg (fun z : ℕ => z^2) h]
    omega

private lemma positions {b V : ℕ} (hi : V < 10^b)
    (ds : List ℕ) (he : V = Nat.ofDigits 10 ds) (hw : ds.sum ≤ 4) :
    ∃ E : List ℕ, E.length ≤ 4 ∧ (∀ i ∈ E, i < b) ∧
      V = (E.map (fun i => 10^i)).sum ∧ ds.sum = E.length := by
  obtain ⟨A,_,len,val⟩ := decimal_atoms ds
  refine ⟨A,by omega,?_,he.trans val,len.symm⟩
  intro i hi'
  have le : 10^i ≤ (A.map (fun j => 10^j)).sum := by
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hi'
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    omega
  rw [← val, ← he] at le
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp (le.trans_lt hi)

/-- Invert a sparse upper block. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ E : List ℕ, 3 ≤ d → E.length ≤ 4 → (∀ i ∈ E, i < d+3) →
    let H := (E.map (fun i => 10^i)).sum
    let a := Nat.sqrt (H*10^d/2)+1
    let B := 2*a^2-a
    10^d ≤ a → a < 10^(d+1) → ¬ 10 ∣ a → (a%9=0 ∨ a%9=5) →
    210010000005 < B → B / 10^d = H →
    ((Nat.digits 10 B).take d).sum + E.length = 9 →
    ∃ e : ℕ, a = 10^e+8 ∨ a = 4*10^e+1

/-- Invert a sparse lower block. The infimum is over at most 100 choices
and only its units digit is used. u and v give the two free end pairs. -/
def H2 : Prop :=
  ∀ d u v : ℕ, ∀ E : List ℕ, 3 ≤ d → u < 100 → v < 100 →
    E.length ≤ 4 → (∀ i ∈ E, i < d) →
    let L := (E.map (fun i => 10^i)).sum
    let step := fun j x : ℕ =>
      let T := 10^(j+2)
      x + T * (sInf {z : ℕ | z < 100 ∧
        2*(x+T*z)^2 ≡ (x+T*z)+L [MOD T*100]} % 10)
    let a := Nat.rec (motive := fun _ => ℕ) u step (d-3) + 10^(d-1)*v
    let B := 2*a^2-a
    10^d ≤ a → a < 10^(d+1) → ¬ 10 ∣ a → (a%9=0 ∨ a%9=5) →
    210010000005 < B → B % 10^d = L →
    E.length + ((Nat.digits 10 B).drop d).sum = 9 →
    ∃ e : ℕ, a = 10^e+8 ∨ a = 4*10^e+1

theorem main : H1 → H2 → OMA.R_oeis_a375824_R1_H2_R1.H1 := by
  intro h₁ h₂ a ha hnd hres hcut hw
  let d := Nat.log 10 a
  let B := 2*a^2-a
  have lo : 10^d ≤ a := Nat.pow_log_le_self _ ha.ne'
  have hi : a < 10^(d+1) := Nat.lt_pow_succ_log_self (by decide) a
  have hd : 3 ≤ d := by
    by_contra! h
    have le := hi.trans_le (Nat.pow_le_pow_right (by decide) (by omega : d+1 ≤ 3))
    have sq := Nat.mul_self_lt_mul_self le
    rw [← pow_two] at sq
    omega
  have eq : B + a = 2*a^2 := Nat.sub_add_cancel (by nlinarith)
  let H := B / 10^d
  let L := B % 10^d
  have split : ((Nat.digits 10 B).take d).sum + ((Nat.digits 10 B).drop d).sum = 9 := by
    rw [← List.sum_append, List.take_append_drop]
    exact hw
  by_cases h : ((Nat.digits 10 B).drop d).sum ≤ 4
  · have rh := recoverHigh (H:=H) (by positivity) lo (by rw [pow_succ'] at hi; exact hi) eq rfl
    have bound : H < 10^(d+3) := by
      rw [pow_add]
      have := rh.1
      norm_num
      omega
    obtain ⟨E,elen,em,he,ew⟩ := positions bound _
      (Nat.self_div_pow_eq_ofDigits_drop d B (by decide)) h
    have test := h₁ d E hd elen em
    dsimp only at test
    rw [← he, rh.2] at test
    rw [ew] at split
    exact test lo hi hnd hres hcut rfl split
  · have small : ((Nat.digits 10 B).take d).sum ≤ 4 := by omega
    have rep : L = Nat.ofDigits 10 ((Nat.digits 10 B).take d) :=
      Nat.self_mod_pow_eq_ofDigits_take d B (by decide)
    have bad : L % 125 ≠ 78 := by rw [rep]; exact forbidden _ small
    obtain ⟨E,elen,em,he,ew⟩ := positions (Nat.mod_lt B (by positivity : 0 < 10^d)) _ rep small
    have fix : 2*a^2 ≡ a+L [MOD 10^d] := by
      rw [← eq, add_comm B a]
      exact (Nat.mod_modEq B (10^d)).symm.add_left _
    have lift := recoverDigits hd bad fix (d-3) (by omega)
    rw [show d-3+2 = d-1 by omega] at lift
    have v : a / 10^(d-1) < 100 := by
      apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      rw [show 100 * 10^(d-1) = 10^(d+1) by
        change 10^2 * 10^(d-1) = _
        rw [← pow_add, show 2+(d-1)=d+1 by omega]]
      exact hi
    have test := h₂ d (a%100) (a/10^(d-1)) E hd (Nat.mod_lt _ (by decide)) v elen em
    dsimp only at test
    rw [← he, lift, Nat.mod_add_div] at test
    rw [ew] at split
    exact test lo hi hnd hres hcut rfl split

end OMA.R_oeis_a375824_R1_H2_R1_H1_R1
