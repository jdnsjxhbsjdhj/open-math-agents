import OMAReductions.R_oeis_a351871_R1

-- Reduction oeis-a351871.R1.H1.R2 of step oeis-a351871.R1.H1
-- Credit: @KishanBagaria

/-!
# Prime divisors at a maximum of the A351871 gcd recurrence

For two consecutive members a,M of a cycle, suppose M is maximal. Put
g = gcd(a,M), e = gcd(M,c), and v = M/g, where c is the next member.
Each of g,e,v is a nontrivial divisor of M. Their common gcd is one:
a prime dividing all three would also divide a/g because c=g+a/g+v.
Consequently M has at least two distinct prime factors. The two open
steps only concern odd cycles seeded at their maximum, split by the
number of distinct prime factors of that maximum.

The second part certifies odd seeds which can never belong to any cycle.
While the gcd stays one the shifted pair (a+1,b+1) obeys the Fibonacci
recurrence, and its Cassini form changes sign. Its two neighbouring
integers contain all possible common divisors. Finite residue windows
can therefore certify an infinite coprime trajectory. This proves
exponential escape starting at (5,17).

Sources: Robert Gerbicz's conjecture in OEIS A351871 and Augusto Santi's
discussion at https://math.stackexchange.com/q/4387881. The shifted
Fibonacci description also appears in the proof for the distinct seed
(1,1) of A355898 in Tom Adamczewski, arXiv:2608.11941, Appendix A.
-/
namespace OMA.R_oeis_a351871_R1_H1_R2
open OMA.S_oeis_a351871


/-- At a maximum, the two neighbouring gcds and the complementary divisor
are all nontrivial divisors of the maximum. They have no common divisor > 1. -/
theorem peak_divisors (a b : Nat) (ha : 0 < a)
    (hc : (st a b 1).2 ≤ b) (hd : (st a b 2).2 ≤ b) :
    let g := a.gcd b
    let e := b.gcd ((st a b 1).2)
    let v := b / g
    1 < g ∧ 1 < e ∧ 1 < v ∧ g ∣ b ∧ e ∣ b ∧ v ∣ b ∧
      ∀ p, p ∣ g → p ∣ e → p ∣ v → p = 1 := by
  let g := a.gcd b
  let c := (st a b 1).2
  let e := b.gcd c
  let u := a / g
  let v := b / g
  have gb : g ∣ b := Nat.gcd_dvd_right a b
  have ga : g ∣ a := Nat.gcd_dvd_left a b
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have ueq : u*g = a := Nat.div_mul_cancel ga
  have veq : v*g = b := Nat.div_mul_cancel gb
  have uv : u.Coprime v := Nat.coprime_div_gcd_div_gcd gp
  have ceq : c = g + (u+v) := by
    show g + (a+b)/g = _
    rw [← ueq, ← veq, ← Nat.add_mul, Nat.mul_div_cancel _ gp]
  have cp : 0 < c := by rw [ceq]; exact Nat.lt_of_lt_of_le gp (Nat.le_add_right _ _)
  have ep : 0 < e := Nat.gcd_pos_of_pos_right _ cp
  have g2 : 1 < g := by
    apply Classical.byContradiction
    intro small
    have hg : a.gcd b = 1 := by change g = 1; omega
    simp only [st, hg,Nat.div_one] at hc
    omega
  have e2 : 1 < e := by
    apply Classical.byContradiction
    intro small
    have he : b.gcd c = 1 := by change e = 1; omega
    change (st b c 1).2 ≤ b at hd
    simp only [st, he,Nat.div_one] at hd
    omega
  have v2 : 1 < v := by
    apply Classical.byContradiction
    intro small
    have gv : g ≤ b := Nat.le_of_dvd (by omega) gb
    have vp : 0 < v := Nat.div_pos gv gp
    have vone : v = 1 := by omega
    rw [vone, Nat.one_mul] at veq
    change c ≤ b at hc
    rw [vone] at ceq
    have hlt : b < c := by rw [ceq, veq]; exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    exact (Nat.not_lt_of_ge hc) hlt
  refine ⟨g2,e2,v2,gb,Nat.gcd_dvd_left b c,⟨g,by simpa [Nat.mul_comm] using veq.symm⟩,?_⟩
  intro p pg pe pv
  have pc : p ∣ c := Nat.dvd_trans pe (Nat.gcd_dvd_right b c)
  rw [ceq] at pc
  have puv := (Nat.dvd_add_iff_right pg).mpr pc
  have pu := (Nat.dvd_add_iff_left pv).mpr puv
  have pp := Nat.dvd_gcd pu pv
  rw [uv.gcd_eq_one] at pp
  exact Nat.dvd_one.mp pp


private theorem next_odd {a b : Nat} (ha : a%2=1) (hb : b%2=1) :
    (st a b 1).2 % 2 = 1 := by
  let g := a.gcd b
  have hg : g ∣ a := Nat.gcd_dvd_left a b
  have eqg : a / g * g = a := Nat.div_mul_cancel hg
  have eqs : (a+b) / g * g = a+b :=
    Nat.div_mul_cancel (Nat.dvd_add hg (Nat.gcd_dvd_right a b))
  have hoddG : g%2=1 := by
    have e := congrArg (fun z : Nat => z%2) eqg
    rw [Nat.mul_mod] at e
    by_cases h : g%2 = 0
    · rw [h,Nat.mul_zero] at e; omega
    · omega
  have hsum : ((a+b)/g)%2=0 := by
    have e := congrArg (fun z : Nat => z%2) eqs
    rw [Nat.mul_mod, hoddG, Nat.mul_one, Nat.mod_mod, Nat.add_mod, ha, hb] at e
    exact e
  show (g+(a+b)/g)%2=1
  rw [Nat.add_mod, hoddG, hsum]

private theorem state_odd {x y : Nat} (hx : x%2=1) (hy : y%2=1) (n : Nat) :
    (st x y n).1%2=1 ∧ (st x y n).2%2=1 := by
  induction n with
  | zero => exact ⟨hx,hy⟩
  | succ n ih => exact ⟨ih.2,next_odd ih.1 ih.2⟩

private theorem reseed (x y i k : Nat) :
    st x y (i+k) = st (st x y i).1 (st x y i).2 k := by
  induction k with
  | zero => exact (Prod.eta (st x y i)).symm
  | succ k ih =>
    change ((st x y (i+k)).2,(st (st x y (i+k)).1 (st x y (i+k)).2 1).2) = _
    rw [ih]
    rfl

private theorem peak_of_period (f : Nat → Nat) (P : Nat) (hp : 0<P)
    (period : ∀ j, f (P+j) = f j) : ∃ r, ∀ k, f k ≤ f r := by
  have bounded (B : Nat) : ∃ r, ∀ k ≤ B, f k ≤ f r := by
    induction B with
    | zero => exact ⟨0,fun k hk => (show k = 0 by omega) ▸ Nat.le_refl _⟩
    | succ B ih =>
      obtain ⟨r,h⟩ := ih
      by_cases c : f (B+1) ≤ f r
      · exact ⟨r,fun k hk => if he : k=B+1 then he ▸ c else h k (by omega)⟩
      · exact ⟨B+1,fun k hk => if he : k=B+1 then he ▸ Nat.le_refl _ else Nat.le_trans (h k (by omega)) (by omega)⟩
  obtain ⟨r,hr⟩ := bounded P
  refine ⟨r,fun k => ?_⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
    if h : k ≤ P then exact hr k h
    else
      have eqn := period (k-P)
      rw [show P+(k-P)=k by omega] at eqn
      rw [eqn]
      exact ih (k-P) (by omega)

/-- An odd cycle cannot have a maximum supported on a single prime. -/
theorem two_prime_factors_at_peak {a M : Nat} (ha : 0 < a) (hc : (st a M 1).2 ≤ M)
    (hd : (st a M 2).2 ≤ M) :
    ∃ p q : Nat, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ M ∧ q ∣ M := by
  obtain ⟨hg,he,hv,gb,eb,vb,nocommon⟩ := peak_divisors a M ha hc hd
  obtain ⟨p,hp,pg⟩ := Nat.exists_prime_and_dvd (by omega : a.gcd M ≠ 1)
  have pm := Nat.dvd_trans pg gb
  have alt (d : Nat) (h1 : 1<d) (h2 : d∣M) (h3 : ¬ p∣d) :
      ∃ q : Nat, q.Prime ∧ p ≠ q ∧ q∣M := by
    obtain ⟨q,hq,qd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
    exact ⟨q,hq,fun pq => h3 (pq ▸ qd),Nat.dvd_trans qd h2⟩
  have other : ∃ q : Nat, q.Prime ∧ p ≠ q ∧ q∣M := by
    by_cases hE : p ∣ M.gcd ((st a M 1).2)
    · by_cases hV : p ∣ M / a.gcd M
      · have := nocommon p pg hE hV; have := hp.one_lt; omega
      · exact alt _ hv vb hV
    · exact alt _ he eb hE
  obtain ⟨q,hq,hpq,qm⟩ := other
  exact ⟨p,q,hp,hq,hpq,pm,qm⟩

/-- A row seeded at an odd peak with exactly two distinct prime divisors cannot
return to that seed while keeping its second coordinate at most the peak. -/
def H1 : Prop :=
  ∀ a M p q : Nat, Odd a → Odd M → p.Prime → q.Prime → p ≠ q → p ∣ M → q ∣ M →
    (∀ r : Nat, r.Prime → r ∣ M → r = p ∨ r = q) →
    (∀ k, (st a M k).2 ≤ M) → ∀ d : Nat, 0 < d → st a M d ≠ (a,M)

/-- The same return obstruction for peaks with three distinct prime divisors. -/
def H2 : Prop :=
  ∀ a M p q r : Nat, Odd a → Odd M → p.Prime → q.Prime → r.Prime →
    p ≠ q → p ≠ r → q ≠ r → p ∣ M → q ∣ M → r ∣ M →
    (∀ k, (st a M k).2 ≤ M) → ∀ d : Nat, 0 < d → st a M d ≠ (a,M)

theorem no_repeat (h1 : H1) (h2 : H2) (x y : Nat) (hx : Odd x) (hy : Odd y)
    (i P : Nat) (hp : 0 < P) (repeatPair : st x y (i+P) = st x y i) : False := by
  have period (k : Nat) : st x y (i+(P+k)) = st x y (i+k) := by
    rw [← Nat.add_assoc, reseed x y (i+P) k, repeatPair, ← reseed]
  obtain ⟨r,hr⟩ := peak_of_period (fun k => (st x y (i+k)).2) P hp
    (fun k => congrArg Prod.snd (period k))
  let a := (st x y (i+r)).1
  let M := (st x y (i+r)).2
  have top (k : Nat) : (st a M k).2 ≤ M := by
    change (st (st x y (i+r)).1 (st x y (i+r)).2 k).2 ≤ _
    rw [← reseed, Nat.add_assoc]; exact hr (r+k)
  have closed : st a M P = (a,M) := by
    change st (st x y (i+r)).1 (st x y (i+r)).2 P = _
    rw [← reseed, Nat.add_assoc, Nat.add_comm r P, period]
  have odds := state_odd (Nat.odd_iff.mp hx) (Nat.odd_iff.mp hy) (i+r)
  have oa : Odd a := Nat.odd_iff.mpr odds.1
  have om : Odd M := Nat.odd_iff.mpr odds.2
  have ap : 0<a := by change 0 < (st x y (i+r)).1; omega
  obtain ⟨p,q,hp',hq,pq,pm,qm⟩ := two_prime_factors_at_peak ap (top 1) (top 2)
  by_cases other : ∃ t : Nat, t.Prime ∧ t∣M ∧ p ≠ t ∧ q ≠ t
  · obtain ⟨t,ht,tm,pt,qt⟩ := other
    exact h2 a M p q t oa om hp' hq ht pq pt qt pm qm tm top P hp closed
  · have only (t : Nat) (ht : t.Prime) (tm : t∣M) : t=p ∨ t=q := by
      by_cases tp : t=p
      · exact Or.inl tp
      · by_cases tq : t=q
        · exact Or.inr tq
        · exact False.elim (other ⟨t,ht,tm,Ne.symm tp,Ne.symm tq⟩)
    exact h1 a M p q oa om hp' hq pq pm qm only top P hp closed


/-- The affine Fibonacci orbit has alternating Cassini form. Checking each
nontrivial divisor of its two positive neighbouring integers over one modular
period certifies that the entire original recurrence remains coprime. -/
theorem certify_cassini_windows (x y k : Nat) (hk : 0<k)
    (start : y*y+y = x*y+x*x+3*x+(k+2) ∨ x*y+x*x+3*x = y*y+y+k) :
  let free := fun (x y n : Nat) => Nat.rec (motive := fun _ => Nat × Nat) (x,y) (fun _ (s : Nat × Nat) => (s.2,s.1+s.2+1)) n
  let residues := fun (p x y n : Nat) => Nat.rec (motive := fun _ => Nat × Nat) (x%p,y%p)
      (fun _ (s : Nat × Nat) => (s.2,(s.1+s.2+1)%p)) n
  (∀ d : Nat, 1<d → (d ∣ k ∨ d ∣ k+2) →
    ∃ P : Nat, 0<P ∧ residues d x y P = residues d x y 0 ∧
      ∀ j : Fin P, residues d x y j ≠ (0,0)) →
    ∀ n : Nat, st x y n = free x y n ∧ (st x y n).1.gcd (st x y n).2 = 1 := by
  let free := fun (x y n : Nat) => Nat.rec (motive := fun _ => Nat × Nat) (x,y) (fun _ (s : Nat × Nat) => (s.2,s.1+s.2+1)) n
  let residues := fun (p x y n : Nat) => Nat.rec (motive := fun _ => Nat × Nat) (x%p,y%p)
      (fun _ (s : Nat × Nat) => (s.2,(s.1+s.2+1)%p)) n
  have residues_eq (p x y n : Nat) :
      residues p x y n = ((free x y n).1 % p, (free x y n).2 % p) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change ((residues p x y n).2, ((residues p x y n).1+(residues p x y n).2+1)%p) =
        ((free x y n).2%p, ((free x y n).1+(free x y n).2+1)%p)
      rw [ih]
      congr 1
      rw [← Nat.add_mod_mod, ← Nat.add_mod_mod]
      simp [Nat.add_mod]

  have excludes (p x y d : Nat) (hd : 0 < d)
      (hper : residues p x y d = residues p x y 0)
      (hwin : ∀ k : Fin d, residues p x y k ≠ (0,0)) (n : Nat) :
      residues p x y n ≠ (0,0) := by
    have rep (i : Nat) : residues p x y (d + i) = residues p x y i := by
      induction i with
      | zero => exact hper
      | succ i ih =>
        change ((residues p x y (d+i)).2, ((residues p x y (d+i)).1 + (residues p x y (d+i)).2 + 1) % p) = _
        rw [ih]
    induction n using Nat.strongRecOn with
    | ind n ih =>
      if h : n < d then exact hwin ⟨n,h⟩
      else
        have eqn := rep (n-d)
        rw [show d + (n-d) = n by omega] at eqn
        rw [eqn]
        exact ih (n-d) (by omega)

  have cassini_orbit (x y k : Nat)
      (start : y*y+y = x*y+x*x+3*x+(k+2) ∨ x*y+x*x+3*x = y*y+y+k) (n : Nat) :
      let (a,b) := free x y n
      b*b+b = a*b+a*a+3*a+(k+2) ∨ a*b+a*a+3*a = b*b+b+k := by
    induction n with
    | zero => exact start
    | succ n ih =>
      cases h : free x y n with
      | mk a b =>
        rw [h] at ih
        change _ = _ ∨ _ = _
        simp only [free,h]
        rcases ih with hi | hi
        · right; grind
        · left; grind

  have cassini_divisors (x y k : Nat)
      (start : y*y+y = x*y+x*x+3*x+(k+2) ∨ x*y+x*x+3*x = y*y+y+k) (n : Nat) :
      let g := (free x y n).1.gcd (free x y n).2
      g ∣ k ∨ g ∣ k+2 := by
    have hc := cassini_orbit x y k start n
    cases h : free x y n with
    | mk a b =>
      rw [h] at hc
      let g := a.gcd b
      have ha : g ∣ a := Nat.gcd_dvd_left a b
      have hb : g ∣ b := Nat.gcd_dvd_right a b
      have hl : g ∣ b*b+b := Nat.dvd_add (Nat.dvd_mul_left_of_dvd hb b) hb
      have hr : g ∣ a*b+a*a+3*a := Nat.dvd_add
        (Nat.dvd_add (Nat.dvd_mul_left_of_dvd hb a) (Nat.dvd_mul_left_of_dvd ha a))
        (Nat.dvd_mul_left_of_dvd ha 3)
      rcases hc with e | e
      · right; rw [e] at hl; exact (Nat.dvd_add_iff_right hr).mpr hl
      · left; rw [e] at hr; exact (Nat.dvd_add_iff_right hl).mpr hr

  have certify_free (x y k : Nat) (hk : 0<k)
      (start : y*y+y = x*y+x*x+3*x+(k+2) ∨ x*y+x*x+3*x = y*y+y+k)
      (check : ∀ d : Nat, 1<d → (d ∣ k ∨ d ∣ k+2) →
        ∃ P : Nat, 0<P ∧ residues d x y P = residues d x y 0 ∧
          ∀ j : Fin P, residues d x y j ≠ (0,0)) (n : Nat) :
      st x y n = free x y n ∧ (st x y n).1.gcd (st x y n).2 = 1 := by
    have cop (i : Nat) : (free x y i).1.gcd (free x y i).2 = 1 := by
      let a := (free x y i).1
      let b := (free x y i).2
      let g := a.gcd b
      have ds := cassini_divisors x y k start i
      change g ∣ k ∨ g ∣ k+2 at ds
      have pos : 0<g := by
        rcases ds with h | h
        · exact Nat.pos_of_dvd_of_pos h hk
        · exact Nat.pos_of_dvd_of_pos h (by omega)
      by_cases h : 1<g
      · obtain ⟨P,hp,per,win⟩ := check g h ds
        have miss := excludes g x y P hp per win i
        rw [residues_eq] at miss
        exact False.elim (miss (Prod.ext (Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left a b))
          (Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right a b))))
      · change g=1; omega
    have same (i : Nat) : st x y i = free x y i := by
      induction i with
      | zero => rfl
      | succ i ih =>
        simp only [st,ih,cop,Nat.div_one]
        change (_,_) = ((free x y i).2,(free x y i).1+(free x y i).2+1)
        grind
    exact ⟨same n,same n ▸ cop n⟩

  exact fun check n => certify_free x y k hk start check n

set_option maxRecDepth 8000 in
/-- The odd start (5,17) stays coprime forever and escapes exponentially.
Its second coordinate after 2n steps is at least 17·2^n. -/
theorem seed_five_seventeen (n : Nat) :
    (st 5 17 n).1.gcd (st 5 17 n).2 = 1 ∧ 17*2^n ≤ (st 5 17 (2*n)).2 := by
  let free := fun (x y n : Nat) => Nat.rec (motive := fun _ => Nat × Nat) (x,y) (fun _ (s : Nat × Nat) => (s.2,s.1+s.2+1)) n
  let residues := fun (p x y n : Nat) => Nat.rec (motive := fun _ => Nat × Nat) (x%p,y%p)
      (fun _ (s : Nat × Nat) => (s.2,(s.1+s.2+1)%p)) n
  have win179 : ∀ k : Fin 178, residues 179 5 17 k ≠ (0,0) := by decide +kernel
  have win181 : ∀ k : Fin 90, residues 181 5 17 k ≠ (0,0) := by decide +kernel

  have classify : ∀ g : Fin 182, g.val ∣ 179 ∨ g.val ∣ 181 →
      g.val = 1 ∨ g.val = 179 ∨ g.val = 181 := by decide +kernel



  have seed_check (d : Nat) (hd : 1<d) (hdiv : d ∣ 179 ∨ d ∣ 179+2) :
      ∃ P : Nat, 0<P ∧ residues d 5 17 P = residues d 5 17 0 ∧
        ∀ j : Fin P, residues d 5 17 j ≠ (0,0) := by
    have size : d<182 := by
      rcases hdiv with h | h
      · have := Nat.le_of_dvd (by decide : 0<179) h; omega
      · have := Nat.le_of_dvd (by decide : 0<181) h; omega
    rcases classify ⟨d,size⟩ hdiv with one | first | second
    · change d=1 at one; omega
    · change d=179 at first; subst d
      exact ⟨178,by decide,by decide +kernel,win179⟩
    · change d=181 at second; subst d
      exact ⟨90,by decide,by decide +kernel,win181⟩

  have cert (i : Nat) := certify_cassini_windows 5 17 179 (by decide) (by decide) seed_check i
  change (st 5 17 n).1.gcd (st 5 17 n).2 = 1 ∧ 17*2^n ≤ (st 5 17 (2*n)).2
  refine ⟨(cert n).2,?_⟩
  rw [(cert (2*n)).1]
  change 17*2^n ≤ (free 5 17 (2*n)).2
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_succ]
    change 17*(2^n*2) ≤ (free 5 17 (2*n)).2 + ((free 5 17 (2*n)).1+(free 5 17 (2*n)).2+1) + 1
    have h := Nat.mul_le_mul_right 2 ih
    rw [Nat.mul_assoc] at h
    omega

theorem main : H1 → H2 → OMA.R_oeis_a351871_R1.H1 := by
  intro h1 h2 x y _ _ hx hy i j eqn
  by_cases lt : i < j
  · exact False.elim (no_repeat h1 h2 x y hx hy i (j-i) (by omega)
      (by rw [show i+(j-i)=j by omega]; exact eqn.symm))
  · by_cases gt : j < i
    · exact False.elim (no_repeat h1 h2 x y hx hy j (i-j) (by omega)
        (by rw [show j+(i-j)=i by omega]; exact eqn))
    · omega

end OMA.R_oeis_a351871_R1_H1_R2
