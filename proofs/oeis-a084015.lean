import OMAStatements.S_oeis_a084015
import Mathlib

/-!
# Decimal palindromic multiples of a prescribed length

Source: https://oeis.org/A084015, Amarnath Murthy and Meenakshi Srikanth.
First proof: @gaudinfrederic, DemosMathNT (#30709).
Shorter construction: @MonMothma1ABY.

Two repunits with the same residue differ by a repunit times a
base power. Keep the power as padding if 10 divides n. If n is coprime
to 10, place a repunit at each end and let overlapping ones add to twos.

Otherwise write n = r*m where r is the full power of 2 or 5 dividing n,
say r = p^e. Write r itself in e places and repeat that block d times,
where a base-10^e repunit of length d ≤ m is divisible by m. Reflect
the repeated block across a central run of zeros. Both halves are
multiples of m, and the full number is divisible by r*m. Since 2e ≤ r
there is room for both halves. This yields a strict palindrome whenever
10 does not divide n.
-/

namespace Pal015

lemma split {n : ℕ} (hn : 0 < n) (h : ¬ 10 ∣ n) (hc : ¬ Nat.Coprime n 10) :
    ∃ e r m : ℕ, 0 < e ∧ 0 < r ∧ 0 < m ∧ r*m=n ∧ r ∣ 10^e ∧ ¬ 10 ∣ r ∧
      r < 10^e ∧ 2*e ≤ r ∧ Nat.Coprime m 10 := by
  have cop (x : ℕ) : x.Coprime 10 ↔ ¬ 2 ∣ x ∧ ¬ 5 ∣ x := by
    rw [Nat.coprime_comm, show 10 = 2*5 by rfl, Nat.coprime_mul_iff_left,
      Nat.prime_two.coprime_iff_not_dvd, (by decide : Nat.Prime 5).coprime_iff_not_dvd]
  rw [cop] at hc
  obtain ⟨p, hp, hd⟩ : ∃ p : ℕ, (p = 2 ∨ p = 5) ∧ p ∣ n := by
    by_cases h2 : 2 ∣ n
    · exact ⟨2, .inl rfl, h2⟩
    · exact ⟨5, .inr rfl, by omega⟩
  obtain ⟨e,m,hm,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p (by omega)
  have ep : 0 < e := Nat.pos_of_ne_zero fun he => hm (by simpa [eq,he] using hd)
  have md : m ∣ n := eq.symm ▸ Nat.dvd_mul_left _ _
  have rd : p^e ∣ n := eq.symm ▸ Nat.dvd_mul_right _ _
  refine ⟨e,p^e,m,ep,Nat.pos_of_dvd_of_pos rd hn,Nat.pos_of_dvd_of_pos md hn,eq.symm,
    pow_dvd_pow_of_dvd (by rcases hp with rfl|rfl <;> decide) e,fun f => h (f.trans rd),
    Nat.pow_lt_pow_left (by omega) ep.ne',
    (Nat.mul_le_mul_right e (by omega : 2 ≤ p)).trans (Nat.mul_le_pow (by omega) e),?_⟩
  rw [cop]
  rcases hp with rfl|rfl <;> constructor <;> intro hv <;> have := hv.trans md <;> omega

end Pal015

namespace Pal015

/-- Superimpose two length-d repunits at the opposite ends of a length-n
word. Their intersection, if any, consists entirely of twos. -/
lemma overlap {n d : ℕ} (hd : 0 < d) (le : d ≤ n)
    (h : n ∣ Nat.ofDigits 10 (List.replicate d 1)) :
    ∃ l : List ℕ, l.length=n ∧ (∀ x ∈ l, x < 10) ∧ l.getLast? ≠ some 0 ∧
      l.reverse=l ∧ n ∣ Nat.ofDigits 10 l := by
  have blocks : ∃ a b x : ℕ, a+b+a=n ∧ x<10 ∧ (a=0 → x≠0) ∧
      n ∣ Nat.ofDigits 10 (List.replicate a 1 ++ (List.replicate b x ++ List.replicate a 1)) := by
    by_cases short : 2*d ≤ n
    · refine ⟨d,n-2*d,0,by omega,by decide,by omega,?_⟩
      simp only [Nat.ofDigits_append,List.length_replicate,Nat.ofDigits_replicate_zero,zero_add]
      exact dvd_add h (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _)
    · let a := n-d
      let b := d-a
      have ab : a+b=d := by omega
      have ba : b+a=d := by omega
      have two : Nat.ofDigits 10 (List.replicate b 2) =
          2*Nat.ofDigits 10 (List.replicate b 1) := by
        clear ab ba
        induction b with
        | zero => simp
        | succ i ih => rw [List.replicate_succ,List.replicate_succ,Nat.ofDigits_cons,
                            Nat.ofDigits_cons,ih]; ring
      refine ⟨a,b,2,by omega,by decide,by omega,?_⟩
      have left := h
      rw [← ab,List.replicate_add,Nat.ofDigits_append,List.length_replicate] at left
      rw [← ba,List.replicate_add,Nat.ofDigits_append,List.length_replicate] at h
      simp only [Nat.ofDigits_append,List.length_replicate,two]
      simpa only [two_mul,mul_add,add_assoc] using dvd_add left (dvd_mul_of_dvd_right h (10^a))
  obtain ⟨a,b,x,len,lt,nz,dv⟩ := blocks
  refine ⟨_,by simp; omega,?_,?_,by simp,dv⟩
  · simp only [List.mem_append,List.mem_replicate]
    intro z hz
    omega
  · simp only [List.getLast?_append,List.getLast?_replicate]
    split_ifs <;> simp_all

end Pal015

namespace Pal015
open Nat List

/-- Collide the first m+1 repunits modulo m. The factor b^i can be
kept as zero padding, or cancelled when b is a unit modulo m. -/
lemma collision {m : ℕ} (hm : 0 < m) (b : ℕ) :
    ∃ d i : ℕ, 0 < d ∧ i+d ≤ m ∧ m ∣ b^i * ofDigits b (replicate d 1) := by
  let f : Fin (m+1) → Fin m := fun i => ⟨ofDigits b (replicate i.val 1) % m, Nat.mod_lt _ hm⟩
  obtain ⟨x,y,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  obtain ⟨i,j,lt,e⟩ : ∃ i j : Fin (m+1), i < j ∧ f i=f j := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨x,y,h,eq⟩
    exact ⟨y,x,h,eq.symm⟩
  refine ⟨j.val-i.val,i.val,by omega,by omega,?_⟩
  have k := congrArg Fin.val e
  change ofDigits b (replicate i.val 1) % m = ofDigits b (replicate j.val 1) % m at k
  conv_rhs at k => rw [show j.val=i.val+(j.val-i.val) by omega, replicate_add, ofDigits_append, length_replicate]
  simpa using (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mp k

lemma repunit {m b : ℕ} (hm : 0 < m) (hc : m.Coprime b) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ m ∣ ofDigits b (replicate d 1) := by
  obtain ⟨d,i,dp,le,h⟩ := collision hm b
  exact ⟨d,dp,by omega,(hc.pow_right i).dvd_of_dvd_mul_left h⟩

lemma copies (w : List ℕ) (d : ℕ) :
    ofDigits 10 (replicate d w).flatten =
    ofDigits 10 w * ofDigits (10^w.length) (replicate d 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    simp only [replicate_succ,flatten_cons,ofDigits_append,ih,ofDigits_cons]
    ring

lemma realize {n : ℕ} (hn : 0 < n) {l : List ℕ} (hl : l.length=n)
    (lt : ∀ x ∈ l, x < 10) (nz : l.getLast? ≠ some 0) :
    0 < ofDigits 10 l ∧ digits 10 (ofDigits 10 l) = l := by
  have eq := digits_ofDigits 10 (by decide) l lt (by
    intro h he
    exact nz (by simp [getLast?_eq_some_getLast h,he]))
  refine ⟨Nat.pos_of_ne_zero fun e => ?_,eq⟩
  rw [e,digits_zero] at eq
  simp [← eq] at hl
  omega

end Pal015

namespace Pal015
open Nat List

/-- The low half repeats the decimal digits of the exceptional prime
power r, padded to e places. The high half is its reflection. -/
lemma strict {n : ℕ} (hn : 0 < n) (h : ¬ 10 ∣ n) :
    ∃ l : List ℕ, l.length=n ∧ (∀ x ∈ l, x < 10) ∧ l.getLast? ≠ some 0 ∧
      l.reverse=l ∧ n ∣ ofDigits 10 l := by
  by_cases hc : n.Coprime 10
  · obtain ⟨d,p,q,r⟩ := repunit hn hc
    exact overlap p q r
  obtain ⟨e,r,m,ep,rp,mp,rfl,rd,rz,rs,er,cm⟩ := split hn h hc
  let w := digits 10 r ++ replicate (e-(digits 10 r).length) 0
  have wl : w.length=e := by
    have b := (digits_length_le_iff (by decide : 1<10) r).mpr rs
    simp only [w,length_append,length_replicate]; omega
  have wr : ofDigits 10 w=r := by simp [w,ofDigits_append,ofDigits_digits]
  have wt : ∀ x ∈ w, x < 10 := by
    intro x hx
    rcases mem_append.mp hx with h|h
    · exact digits_lt_base (by decide) h
    · exact (List.mem_replicate.mp h).2 ▸ (by decide : 0 < 10)
  obtain ⟨d,dp,dm,hd⟩ := repunit mp (cm.pow_right e)
  let v := (replicate d w).flatten
  have vl : v.length=d*e := by simp [v, length_flatten,wl]
  have vl' : 2*v.length ≤ r*m := by
    rw [vl,show 2*(d*e)=2*e*d by ring]
    exact Nat.mul_le_mul er dm
  have vt (x) (hx : x ∈ v) : x < 10 := by
    obtain ⟨l,hl,mem⟩ := mem_flatten.mp hx
    rw [(mem_replicate.mp hl).2] at mem
    exact wt x mem
  have vh : v.head?=some (r%10) := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero dp.ne'
    simp [v,w,replicate_succ,digits_def' (by decide : 1<10) rp]
  let g := r*m-2*v.length
  refine ⟨v ++ (replicate g 0 ++ v.reverse),?_,?_,?_,?_,?_⟩
  · simp only [g,length_append,length_replicate,length_reverse]; omega
  · intro x hx
    simp only [mem_append,mem_replicate,mem_reverse] at hx
    rcases hx with a|⟨_,rfl⟩|a
    · exact vt _ a
    · decide
    · exact vt _ a
  · simp [getLast?_append,vh, show r%10≠0 from mt Nat.dvd_of_mod_eq_zero rz]
  · simp [append_assoc]
  · rw [ofDigits_append,ofDigits_append,ofDigits_replicate_zero,zero_add]
    apply dvd_add
    · unfold v
      rw [copies,wr,wl]
      exact mul_dvd_mul_left r hd
    · apply Nat.mul_dvd_mul
      · exact rd.trans (pow_dvd_pow 10 (by rw [vl]; nlinarith : e ≤ v.length))
      · apply dvd_mul_of_dvd_right
        simp only [v,reverse_flatten,map_replicate,reverse_replicate,copies,length_reverse,wl]
        exact dvd_mul_of_dvd_right hd _

end Pal015

namespace Pal015
open Nat List

lemma witness {n : ℕ} (hn : 0 < n) :
    ∃ x : ℕ, 0 < x ∧ n ∣ x ∧ (digits 10 x).length=n ∧
      (let l := (digits 10 x).dropWhile (· == 0); l.reverse=l) ∧
      (¬ 10 ∣ n → (digits 10 x).reverse=digits 10 x) := by
  by_cases h : 10 ∣ n
  · obtain ⟨d,i,p,le,hd⟩ := collision hn 10
    let l : List ℕ := replicate (n-d) 0 ++ replicate d 1
    have len : l.length=n := by simp only [l,length_append,length_replicate]; omega
    have lt : ∀ x ∈ l, x < 10 := by
      intro x hx
      simp only [l,mem_append,mem_replicate] at hx
      rcases hx with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
    have nz : l.getLast? ≠ some 0 := by
      obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
      simp [l,getLast?_append,getLast?_replicate]
    obtain ⟨pos,eq⟩ := realize hn len lt nz
    refine ⟨ofDigits 10 l,pos,?_,by rw [eq,len],?_,fun nh => (nh h).elim⟩
    · simp only [l,ofDigits_append,ofDigits_replicate_zero,length_replicate,zero_add]
      exact hd.trans (mul_dvd_mul_right (pow_dvd_pow 10 (by omega : i ≤ n-d)) _)
    · rw [eq]
      have clean (a : ℕ) :
          (replicate a 0 ++ replicate d 1 : List ℕ).dropWhile (· == 0) = replicate d 1 := by
        induction a with
        | zero =>
          obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
          simp [replicate_succ]
        | succ a ih => simp [replicate_succ,ih]
      simp [l,clean]
  obtain ⟨l,len,lt,nz,rev,dv⟩ := strict hn h
  obtain ⟨pos,eq⟩ := realize hn len lt nz
  refine ⟨ofDigits 10 l,pos,dv,by rw [eq,len],?_,fun _ => by rw [eq,rev]⟩
  rw [eq]
  have nh : l.head? ≠ some 0 := by rw [← getLast?_reverse,rev]; exact nz
  have clean : l.dropWhile (· == 0)=l := by
    cases l with
    | nil => rfl
    | cons a as => simp at nh; simp [nh]
  simp [clean,rev]

end Pal015

theorem OMA.solution : type_of% @OMA.S_oeis_a084015.main := by
  intro n hn
  obtain ⟨x,p,d,l,t,_⟩ := Pal015.witness hn
  have hx : x < 10^n := by
    rw [← l]
    exact Nat.lt_base_pow_length_digits (by decide)
  have mem : x ∈ (Finset.range (10^n)).filter
      (fun a => n ∣ a ∧ (Nat.digits 10 a).length=n ∧ OMA.S_oeis_a084015.isPal a) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx,d,l,List.Palindrome.iff_reverse_eq.mpr t⟩
  exact p.trans_le (Finset.le_sup (f:=id) mem)
