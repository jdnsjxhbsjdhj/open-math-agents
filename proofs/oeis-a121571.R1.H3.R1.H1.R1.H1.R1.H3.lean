import OMAReductions.R_oeis_a121571_R1_H3_R1_H1_R1_H1_R1

/-! Count missing sums of distinct prime fourth powers in the eight residue
classes 145 through 152. For a prime p at least seven write p⁴=240w+1.
The small primes leave three possible cardinalities in these classes.
A dynamic program stores the sums in a binary integer per cardinality.
Subtracting the least possible sum in a row and discarding bits outside
the backward-propagated cutoffs keeps the certified calculation finite.
Above each cutoff, overlapping translated intervals of subset sums
supply a representation at every quotient. Credit: @Oceanswave. -/


namespace PrimeFourthRows
open Finset

/-- Each row represents one fixed number of primes, with bit i giving the quotient sum. -/
def rows (bound : ℕ) : List ℕ → ℕ → ℕ
  | [],k => if k=0 then 1 else 0
  | _::ws,0 => rows bound ws 0
  | w::ws,k+1 => rows bound ws (k+1) |||
      (((rows bound ws k) <<< (w^4/240)) &&& (2^(bound+1)-1))

theorem row_spec (bound : ℕ) (ps : List ℕ) (uniq : ps.Nodup) (k q : ℕ) (hq : q ≤ bound) :
    (rows bound ps k).testBit q = true ↔
    ∃ T ⊆ ps.toFinset, T.card = k ∧ ∑ p ∈ T, p^4/240 = q := by
  classical
  induction ps generalizing k q with
  | nil =>
    cases k <;> simp [rows,Nat.testBit_one_eq_true_iff_self_eq_zero] <;> omega
  | cons p ps ih =>
    have hp : p ∉ ps.toFinset := by simpa using (List.nodup_cons.mp uniq).1
    have tail := (List.nodup_cons.mp uniq).2
    rw [List.toFinset_cons]
    cases k with
    | zero =>
      rw [rows,ih tail 0 q hq]
      simp
    | succ k =>
      rw [rows,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,
        Nat.testBit_two_pow_sub_one, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true]
      simp only [decide_eq_true_eq, Nat.lt_succ_iff, hq, and_true]
      constructor
      · rintro (skip|⟨hw,hit⟩)
        · obtain ⟨T,sub,card,total⟩ := (ih tail (k+1) q hq).mp skip
          exact ⟨T,sub.trans (subset_insert p _),card,total⟩
        · obtain ⟨T,sub,card,total⟩ := (ih tail k (q-p^4/240) (by omega)).mp hit
          have fresh : p∉T := fun h => hp (sub h)
          refine ⟨insert p T,insert_subset_insert _ sub,by simp [fresh,card],?_⟩
          rw [sum_insert fresh,total];omega
      · rintro ⟨T,sub,card,total⟩
        by_cases used : p∈T
        · right
          have sub' : T.erase p ⊆ ps.toFinset := by
            intro t ht
            exact (mem_insert.mp (sub (mem_of_mem_erase ht))).resolve_left (ne_of_mem_erase ht)
          have part := sum_erase_add T (fun w : ℕ => w^4/240) used
          change (∑ w ∈ T.erase p, w^4/240) + p^4/240 = ∑ w ∈ T, w^4/240 at part
          rw [total] at part
          exact ⟨by omega,(ih tail k (q-p^4/240) (by omega)).mpr
            ⟨T.erase p,sub',by rw [card_erase_of_mem used,card];omega,by omega⟩⟩
        · left
          exact (ih tail (k+1) q hq).mpr ⟨T,fun i hi =>
            (mem_insert.mp (sub hi)).resolve_left (fun eq => used (eq ▸ hi)),card,total⟩

theorem prime_quotient {p : ℕ} (hp : p.Prime) (small : 7≤p) (large : p≤763) :
    p^4 = 240*(p^4/240)+1 := by
  have tab : ∀ j : Fin 764, j.val.Prime → 7≤j.val → j.val^4%240=1 := by decide +kernel
  have mod := tab ⟨p,by omega⟩ hp small
  change p^4%240=1 at mod
  omega

def early : Finset ℕ := {2,3,5}
def primes : List ℕ := (((Icc 7 763).filter Nat.Prime).sort (·≤·))

private theorem prime_limit {s : Finset ℕ} {m p : ℕ} (total : m=∑ i ∈ s,i^4)
    (bound : m≤340250525752) (mem : p∈s) : p≤763 := by
  have small : p^4≤∑ i ∈ s,i^4 := single_le_sum (fun (i : ℕ) _ => Nat.zero_le (i^4)) mem
  by_contra! bad
  have big := Nat.pow_le_pow_left (show 764≤p by omega) 4
  norm_num at big
  omega

private theorem base_eq {s : Finset ℕ} (h : s⊆primes.toFinset) :
    ∑ p ∈ s,p^4 = 240*(∑ p ∈ s,p^4/240)+s.card := by
  have each (p : ℕ) (hp : p∈s) : p^4=240*(p^4/240)+1 := by
    have hm := h hp
    simp [primes] at hm
    exact prime_quotient hm.2 hm.1.1 hm.1.2
  rw [sum_congr rfl each,sum_add_distrib,←mul_sum]
  simp

/-- The first 76 eligible primes already exceed the global budget.
Comparison uses the total deficit from 401^4 on primes below 401. -/
theorem card_cap {T : Finset ℕ} (pr : ∀ p ∈ T, 7≤p ∧ p.Prime)
    (total : ∑ p ∈ T,p^4 ≤ 340250525752) : T.card ≤ 75 := by
  classical
  let low := (Finset.Icc 7 401).filter Nat.Prime
  have subset : T.filter (· ≤ 401) ⊆ low := by
    intro i hi
    obtain ⟨hi,le⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(pr i hi).1,le⟩,(pr i hi).2⟩
  have deficit : ∑ p ∈ T, (401^4 - p^4) ≤ ∑ p ∈ low, (401^4-p^4) := by
    rw [← Finset.sum_filter_add_sum_filter_not T (·≤401) (fun p : ℕ => 401^4-p^4)]
    have z : ∑ p ∈ T.filter (fun a => ¬a≤401), (401^4-p^4)=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' := (mem_filter.mp hi).2
      have bound : 401 ≤ i := by omega
      exact Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left bound 4)
    rw [z,add_zero]
    exact sum_le_sum_of_subset subset
  have val : ∑ p ∈ low, (401^4-p^4) = 1604296996800 := by decide +kernel
  have offset : T.card * 401^4 ≤ (∑ p ∈ T,p^4) + (∑ p ∈ T,(401^4-p^4)) := by
    rw [← sum_add_distrib, ← Nat.nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun i hi => by omega)
  omega


theorem rep_iff_rows {m : ℕ} (bound : m≤340250525752) :
    OMA.S_oeis_a121571.Rep m ↔
    ∃ E ⊆ early, ∃ k q : ℕ, k≤75 ∧ q≤340250525752/240 ∧
      (rows (340250525752/240) primes k).testBit q = true ∧
      m = (∑ p ∈ E,p^4)+240*q+k := by
  classical
  have nd : primes.Nodup := Finset.sort_nodup _ _
  constructor
  · rintro ⟨s,good,total⟩
    let E := s ∩ early
    let T := s \ early
    have hE : E ⊆ early := inter_subset_right
    have hT : T ⊆ primes.toFinset := by
      intro p hp
      obtain ⟨ms,ne⟩ := mem_sdiff.mp hp
      have pp := good p ms
      have hi := prime_limit total bound ms
      have lo : 7≤p := by
        by_contra! lt
        have cases : ∀ i : Fin 7, i.val.Prime → i.val∈early := by decide
        exact ne (cases ⟨p,lt⟩ pp)
      simpa [primes] using (show (7≤p ∧ p≤763) ∧ p.Prime from ⟨⟨lo,hi⟩,pp⟩)
    have pieces : E ∪ T = s := by ext p; simp [E,T];tauto
    have apart : Disjoint E T := disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 (mem_inter.mp a).2)
    have all : m=(∑ p ∈ E,p^4)+240*(∑ p ∈ T,p^4/240)+T.card := by
      calc
        m = ∑ p ∈ E∪T,p^4 := pieces ▸ total
        _ = _ := by rw [sum_union apart,base_eq hT];omega
    have qle : (∑ p ∈ T,p^4/240) ≤ 340250525752/240 := by omega
    have tk : T.card ≤ 75 := by
      apply card_cap
      · intro p hp
        have mem := hT hp
        simp [primes] at mem
        exact ⟨mem.1.1,mem.2⟩
      · rw [base_eq hT];omega
    exact ⟨E,hE,T.card,_,tk,qle,(row_spec _ _ nd _ _ qle).mpr ⟨T,hT,rfl,rfl⟩,all⟩
  · rintro ⟨E,hE,k,q,_,qle,bits,total⟩
    obtain ⟨T,hT,hk,hq⟩ := (row_spec _ _ nd _ _ qle).mp bits
    have inT {p : ℕ} (hp : p∈T) : (7≤p ∧ p≤763) ∧ p.Prime := by
      simpa [primes] using hT hp
    have inE {p : ℕ} (hp : p∈E) : p=2 ∨ p=3 ∨ p=5 := by simpa [early] using hE hp
    have apart : Disjoint E T := disjoint_left.mpr fun p he ht => by
      have lo := (inT ht).1.1
      rcases inE he with rfl|rfl|rfl <;> omega
    refine ⟨E∪T,?_,?_⟩
    · intro p hp
      rcases mem_union.mp hp with he|ht
      · rcases inE he with rfl|rfl|rfl <;> decide
      · exact (inT ht).2
    · rw [sum_union apart,base_eq hT,hk,hq,total];omega


theorem special_rows (r q : ℕ) (hr : 145≤r ∧ r≤152)
    (lim : 240*q+r≤340250525752) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔
      (rows (340250525752/240) primes (r-97)).testBit q=true ∨
      (rows (340250525752/240) primes (r-81)).testBit q=true ∨
      (2≤q ∧ (rows (340250525752/240) primes (r-145)).testBit (q-2)=true) := by
  let offsets : Finset ℕ := {0,16,81,97,625,641,706,722}
  have off : early.powerset.image (fun E => ∑ p ∈ E,p^4) = offsets := by decide +kernel
  have realize {e : ℕ} (he : e∈offsets) : ∃ E⊆early, ∑ p ∈ E,p^4=e := by
    rw [← off,mem_image] at he
    obtain ⟨E,mem,eq⟩ := he
    exact ⟨E,mem_powerset.mp mem,eq⟩
  rw [rep_iff_rows lim]
  constructor
  · rintro ⟨E,hE,k,u,cap,ub,bit,h⟩
    have m : (∑ p ∈ E,p^4)∈offsets := off ▸ mem_image_of_mem _ (mem_powerset.mpr hE)
    simp only [offsets,mem_insert,mem_singleton] at m
    rcases m with h0|h16|h81|h97|h625|h641|h706|h722
    · exfalso; omega
    · exfalso; omega
    · have uq : u=q := by omega
      have kr : k=r-81 := by omega
      rw [kr,uq] at bit
      exact Or.inr (Or.inl bit)
    · have uq : u=q := by omega
      have kr : k=r-97 := by omega
      rw [kr,uq] at bit
      exact Or.inl bit
    · have uq : u+2=q := by omega
      have kr : k=r-145 := by omega
      have uq' : u=q-2 := by omega
      rw [kr,uq'] at bit
      exact Or.inr (Or.inr ⟨by omega,bit⟩)
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · have mk (e k u : ℕ) (he : e∈offsets) (cap : k≤75)
        (bit : (rows (340250525752/240) primes k).testBit u=true)
        (eq : 240*q+r=e+240*u+k) :
        ∃ E ⊆ early, ∃ k u : ℕ, k≤75 ∧ u≤340250525752/240 ∧
        (rows (340250525752/240) primes k).testBit u=true ∧ 240*q+r=(∑ p ∈ E,p^4)+240*u+k := by
      obtain ⟨E,hE,es⟩ := realize he
      exact (show ∃ E ⊆ early, ∃ k u : ℕ, k≤75 ∧ u≤340250525752/240 ∧
        (rows (340250525752/240) primes k).testBit u=true ∧ 240*q+r=(∑ p ∈ E,p^4)+240*u+k
        from ⟨E,hE,k,u,cap,by omega,bit,by omega⟩)
    rintro (h|h|⟨hq,h⟩)
    · exact mk 97 _ _ (by decide) (by omega) h (by omega)
    · exact mk 81 _ _ (by decide) (by omega) h (by omega)
    · exact mk 625 _ _ (by decide) (by omega) h (by omega)

end PrimeFourthRows

namespace PrimeFourthChunks

def segment (w x j : ℕ) := (x >>> (j*w)) &&& (2^w-1)

theorem segment_bit {w x j i : ℕ} : (segment w x j).testBit i =
    (decide (i<w) && x.testBit (j*w+i)) := by
  simp only [segment,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]
  rw [Bool.and_comm]

def shiftInto (w d j : ℕ) (old : ℕ → ℕ) : ℕ :=
  if j < d/w then 0 else
    (((old (j-d/w)) <<< (d%w)) &&& (2^w-1)) |||
    (if d/w<j then ((old (j-d/w-1)) &&& (2^w-1)) >>> (w-d%w) else 0)

/-- Read at most two source words to construct a word of a shifted bitset. -/
theorem shiftInto_correct (w d x j : ℕ) (hw : 0<w) :
    shiftInto w d j (segment w x) = segment w (x <<< d) j := by
  have div := Nat.div_add_mod d w
  have rem := Nat.mod_lt d hw
  rw [mul_comm w] at div
  apply Nat.eq_of_testBit_eq
  intro i
  rw [segment_bit,Nat.testBit_shiftLeft]
  by_cases before : j<d/w
  · have skip : j*w+w ≤ (d/w)*w := by
      rw [← Nat.succ_mul];exact Nat.mul_le_mul_right w before
    simp only [shiftInto,if_pos before,Nat.zero_testBit]
    by_cases fit : i<w <;> simp [fit,show i<w → ¬d ≤ j*w+i by omega]
  · let z:=j-d/w
    have pos : d/w ≤ j := by omega
    have ji : j=z+d/w := by dsimp [z];omega
    have coord : j*w=z*w+(d/w)*w := by conv_lhs => rw [ji,Nat.add_mul]
    have width : w-d%w+d%w=w := by omega
    simp only [shiftInto,if_neg before,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft]
    rw [Nat.testBit_two_pow_sub_one,segment_bit]
    by_cases prev : d/w<j
    · rw [if_pos prev,Nat.testBit_shiftRight,Nat.testBit_and,segment_bit,Nat.testBit_two_pow_sub_one]
      have succ : z=z-1+1 := by dsimp [z];omega
      have prevcoord : z*w=(z-1)*w+w := by conv_lhs => rw [succ,Nat.add_mul,one_mul]
      by_cases fit : i<w
      · by_cases carry : d%w ≤ i
        · have idx : (j-d/w)*w+(i-d%w)=j*w+i-d := by change z*w+_= _;omega
          have right : ¬w-d%w+i<w := by omega
          have left : i-d%w<w := by omega
          have valid : d ≤ j*w+i := by omega
          simp [carry,fit,right,left,valid,idx]
        · have idx : (j-d/w-1)*w+(w-d%w+i)=j*w+i-d := by change (z-1)*w+_= _;omega
          have right : w-d%w+i<w := by omega
          have valid : d ≤ j*w+i := by omega
          simp [carry,fit,right,valid,idx]
      · have right : ¬w-d%w+i<w := by omega
        simp [fit,right]
    · have same : j=d/w := by omega
      have zero : j-d/w=0 := by omega
      have coord0 : j*w=(d/w)*w := by rw [same]
      rw [if_neg prev,Nat.zero_testBit]
      by_cases fit : i<w
      · by_cases carry : d%w ≤ i
        · have idx : i-d%w=j*w+i-d := by omega
          have left : i-d%w<w := by omega
          have valid : d ≤ j*w+i := by omega
          simp [fit,carry,zero,idx,valid,show j*w+i-d<w by omega]
        · have invalid : ¬d ≤ j*w+i := by omega
          simp [fit,carry,invalid]
      · simp [fit]


private theorem segment_or (w x y j : ℕ) :
    segment w (x ||| y) j = segment w x j ||| segment w y j := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [segment_bit,Nat.testBit_or,Nat.testBit_or,segment_bit,segment_bit]
  cases decide (t<w) <;> simp

def whole : List ℕ → ℕ → ℕ
  | [],k => if k=0 then 1 else 0
  | _::ds,0 => whole ds 0
  | d::ds,k+1 => whole ds (k+1) ||| (whole ds k <<< d)

def chunk (w : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [],k,j => segment w (if k=0 then 1 else 0) j
  | _::ds,0,j => chunk w ds 0 j
  | d::ds,k+1,j => chunk w ds (k+1) j ||| shiftInto w d j (chunk w ds k)

theorem chunk_correct (w : ℕ) (hw : 0<w) (ds : List ℕ) (k j : ℕ) :
    chunk w ds k j=segment w (whole ds k) j := by
  induction ds generalizing k j with
  | nil => rfl
  | cons d ds ih =>
    cases k with
    | zero => exact ih _ _
    | succ k =>
      have fn : chunk w ds k=segment w (whole ds k) := funext (ih k)
      rw [chunk,whole,ih (k+1),fn,shiftInto_correct _ _ _ _ hw,segment_or]


end PrimeFourthChunks

namespace PrimeFourthFields

def pack (base : ℕ) : List ℕ → ℕ
  | [] => 0
  | z::zs => base*pack base zs+z

theorem land_fields (w a b c d : ℕ) (bfit : b<2^w) (dfit : d<2^w) :
    (2^w*a+b) &&& (2^w*c+d) = 2^w*(a &&& c)+(b &&& d) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have bd : b &&& d < 2^w := (show b &&& d≤b from Nat.and_le_left).trans_lt bfit
  simp only [Nat.testBit_and,Nat.testBit_two_pow_mul_add _ bfit,
    Nat.testBit_two_pow_mul_add _ dfit,Nat.testBit_two_pow_mul_add _ bd]
  split <;> simp [Nat.testBit_and]

def stripe (w n : ℕ) : ℕ :=
  pack (2^(2*w)) (List.replicate n (2^w-1))

def combine (w n x : ℕ) : ℕ :=
  (x &&& stripe w n) + ((x &&& (2^w*stripe w n))/2^w)

/-- The masked addition can be performed on all fields of the packed natural
at once. Each output field contains the sum of its two original halves. -/
theorem combine_pairs (w : ℕ) (ps : List (ℕ×ℕ))
    (fit : ∀ p ∈ ps, p.1<2^w ∧ p.2<2^w) :
    combine w ps.length
      (pack (2^(2*w)) (ps.map (fun (a,b) => 2^w*b+a))) =
    pack (2^(2*w)) (ps.map fun (a,b) => a+b) := by
  induction ps with
  | nil => simp [combine,stripe,pack]
  | cons head ps ih =>
    obtain ⟨a,b⟩ := head
    obtain ⟨ha,hb⟩ := fit (a,b) (by simp)
    have tail : ∀ p ∈ ps, p.1<2^w ∧ p.2<2^w := fun p hp => fit p (by simp [hp])
    let A := 2^w
    let B := 2^(2*w)
    let old := pack B (ps.map fun (a,b) => A*b+a)
    let low := stripe w ps.length
    have sq : B=A*A := by dsimp [A,B];rw [two_mul,pow_add]
    have pos : 0<A := Nat.two_pow_pos w
    have bounded : A*b+a<B := by
      rw [sq]
      calc A*b+a < A*b+A := Nat.add_lt_add_left ha _
           _ = A*(b+1) := by ring
           _ ≤ A*A := Nat.mul_le_mul_left _ hb
    have lowFit : A-1 < B := by rw [sq]; exact (Nat.sub_lt pos (by decide)).trans_le (Nat.le_mul_self _)
    have highFit : A*(A-1)<B := by rw [sq];exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt pos (by decide)) pos
    have lsb : (A*b+a) &&& (A-1) = a := by
      dsimp [A];rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt ha]
    have msb : (A*b+a) &&& (A*(A-1))=A*b := by
      have cat := land_fields w b a (A-1) 0 ha pos
      simp only [Nat.add_zero,Nat.and_zero] at cat
      dsimp [A] at cat ⊢
      rw [cat,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt hb]
    have out := ih tail
    change combine w ps.length old = _ at out
    change _=B*(pack B (ps.map fun (a,b) => a+b))+(a+b)
    rw [← out]
    change ((B*old+(A*b+a)) &&& (B*low+(A-1))) +
      (((B*old+(A*b+a)) &&& (A*(B*low+(A-1))))/A) =
      B*((old &&& low)+(old &&& (A*low))/A)+(a+b)
    rw [show A*(B*low+(A-1))=B*(A*low)+A*(A-1) by ring,
      land_fields (2*w) old _ low _ bounded lowFit,
      land_fields (2*w) old _ (A*low) _ bounded highFit,lsb,msb]
    have divides : A ∣ old &&& (A*low) := by
      rw [Nat.dvd_iff_mod_eq_zero]
      change (old &&& (2^w*low))%2^w=0
      rw [Nat.and_mod_two_pow,Nat.mul_mod_right,Nat.and_zero]
    obtain ⟨v,hv⟩ := divides
    rw [hv,show B*(A*v)+A*b=A*(B*v+b) by ring]
    simp only [Nat.mul_div_cancel_left _ pos]
    ring


theorem stripe_closed (w n : ℕ) : stripe w n=(2^(2*w*n)-1)/(2^w+1) := by
  let A:=2^w
  let B:=2^(2*w)
  have Apos : 0<A := Nat.two_pow_pos w
  have sq : B=A*A := by dsimp [B,A];rw [two_mul,pow_add]
  have eq : stripe w n*(A+1)+1=B^n := by
    induction n with
    | zero => simp [stripe,pack]
    | succ n ih =>
      change (B*stripe w n+(A-1))*(A+1)+1=B^(n+1)
      have small : A-1+1=A := Nat.sub_add_cancel Apos
      rw [pow_succ,← ih,sq]
      nlinarith only [small,congrArg (fun v : ℕ => v*A) small]
  rw [pow_mul]
  change stripe w n = (B^n-1)/(A+1)
  rw [← eq,Nat.add_one_sub_one,Nat.mul_div_cancel _ (by omega)]

def pairs : List ℕ → List (ℕ×ℕ)
  | [] => []
  | [a] => [(a,0)]
  | a::b::l => (a,b)::pairs l

theorem regroup (w : ℕ) (l : List ℕ) :
    pack (2^(2*w)) ((pairs l).map fun (a,b) => 2^w*b+a)=pack (2^w) l := by
  induction l using pairs.induct with
  | case1 => rfl
  | case2 a => simp [pairs,pack]
  | case3 a b l ih =>
    simp only [pairs,List.map_cons,pack,ih]
    have sq : 2^(2*w)=(2^w)*(2^w) := by rw [two_mul,pow_add]
    rw [sq];ring

theorem grouped_sum (l : List ℕ) :
    ((pairs l).map fun (a,b) => a+b).sum=l.sum := by
  induction l using pairs.induct with
  | case1 => rfl
  | case2 a => simp [pairs]
  | case3 a b l ih => simp [pairs,ih,add_assoc]

theorem pairs_size (l : List ℕ) : (pairs l).length=(l.length+1)/2 := by
  induction l using pairs.induct with
  | case1 => rfl
  | case2 a => simp [pairs]
  | case3 a b l ih => simp only [pairs,List.length_cons,ih];omega

theorem pairs_bound {l : List ℕ} {B : ℕ} (pos : 0<B) (good : ∀ i∈l,i<B) :
    ∀ p∈pairs l, p.1<B ∧ p.2<B := by
  induction l using pairs.induct with
  | case1 => simp [pairs]
  | case2 a => simpa [pairs,pos] using good a (by simp)
  | case3 a b l ih =>
    rintro p hp
    rcases List.mem_cons.mp hp with rfl|h
    · exact ⟨good a (by simp),good b (by simp)⟩
    · exact ih (fun z hz => good z (by simp [hz])) p h

/-- One broadword pass merges adjacent fields and preserves their digit sum. -/
theorem stage (w : ℕ) (pos : 0<w) (l : List ℕ) (good : ∀ i∈l,i<2^w) :
    ∃ l' : List ℕ, l'.length=(l.length+1)/2 ∧ l'.sum=l.sum ∧
      (∀ i∈l',i<2^(2*w)) ∧
      combine w ((l.length+1)/2) (pack (2^w) l)=pack (2^(2*w)) l' := by
  let ps:=pairs l
  have fit : ∀ p∈ps,p.1<2^w ∧ p.2<2^w := pairs_bound (Nat.two_pow_pos _) good
  refine ⟨ps.map (fun (a,b) => a+b),by simpa [ps] using pairs_size l,grouped_sum _,?_,?_⟩
  · intro i hi
    obtain ⟨⟨a,b⟩,h,rfl⟩ := List.mem_map.mp hi
    obtain ⟨ha,hb⟩ := fit (a,b) h
    change a+b<2^(2*w)
    have pow : 2≤2^w := Nat.le_self_pow (by omega) 2
    rw [two_mul,pow_add]
    have m := Nat.mul_le_mul_right (2^w) pow
    change a<2^w at ha
    change b<2^w at hb
    omega
  · rw [← pairs_size,← regroup w l]
    exact combine_pairs _ _ fit

theorem pack_mod (B : ℕ) (pos : 1<B) (l : List ℕ) :
    pack B l ≡ l.sum [MOD B-1] := by
  have one : B ≡ 1 [MOD B-1] := by
    have d : B-1 ∣ B-1 := dvd_refl _
    exact (Nat.modEq_iff_dvd' (by omega)).mpr d |>.symm
  induction l with
  | nil => rfl
  | cons a l ih =>
    simpa only [pack,List.sum_cons,one_mul,add_comm a] using (one.mul ih).add_right a


def binaryDigits : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,x => x%2::binaryDigits n (x/2)

private theorem digit_spec (n x : ℕ) (fit : x<2^n) :
    (binaryDigits n x).length=n ∧ (∀ e∈binaryDigits n x,e<2) ∧
    pack 2 (binaryDigits n x)=x ∧
    (binaryDigits n x).sum=x.bitIndices.length ∧ (binaryDigits n x).sum≤n := by
  induction n generalizing x with
  | zero =>
    have eq : x=0 := by simpa using fit
    simp [eq,binaryDigits,pack]
  | succ n ih =>
    have fit' : x/2<2^n := by rw [pow_succ] at fit;omega
    obtain ⟨len,all,packed,sum,low⟩ := ih (x/2) fit'
    simp only [binaryDigits,List.length_cons,List.mem_cons,List.sum_cons,pack]
    refine ⟨by omega,?_,by rw [packed,Nat.div_add_mod],?_,?_⟩
    · intro e he
      rcases he with rfl|h
      · omega
      · exact all _ h
    · rw [sum]
      rcases Nat.mod_two_eq_zero_or_one x with rem|rem
      · have xx : x=2*(x/2) := by omega
        rw [rem,zero_add]
        conv_rhs => rw [xx,Nat.bitIndices_two_mul,List.length_map]
      · have xx : x=2*(x/2)+1 := by omega
        rw [rem]
        conv_rhs => rw [xx,Nat.bitIndices_two_mul_add_one,List.length_cons,List.length_map]
        omega
    · omega

def fastCombine (w n x : ℕ) : ℕ :=
  let stripe := (2^(2*w*n)-1)/(2^w+1)
  (x &&& stripe) + ((x &&& (2^w*stripe))/2^w)

def passes : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,x => x
  | depth+1,w,n,x => passes depth (2*w) ((n+1)/2) (fastCombine w ((n+1)/2) x)

private theorem passes_spec (d w : ℕ) (pos : 0<w) (l : List ℕ) (good : ∀ i∈l,i<2^w) :
    ∃ l' : List ℕ, l'.sum=l.sum ∧
      passes d w l.length (pack (2^w) l) = pack (2^(2^d*w)) l' := by
  induction d generalizing w l with
  | zero => exact ⟨l,rfl,by simp [passes]⟩
  | succ d ih =>
    obtain ⟨next,len,total,ok,packed⟩ := stage w pos l good
    rw [passes]
    have eq (n x : ℕ) : fastCombine w n x=combine w n x := by
      simp only [fastCombine,combine,stripe_closed]
    rw [eq,packed,← len]
    obtain ⟨fin,sum,eval⟩ := ih (2*w) (by omega) next ok
    exact ⟨fin,sum.trans total,by rw [eval,pow_succ];congr 2 <;> ring⟩

/-- Five broadword passes leave 32-bit counts in 32-bit fields. Reduction
modulo 2^32-1 then sums those fields exactly when the input fits below the
modulus in bit length. -/
theorem fast_population (n x : ℕ) (fit : x<2^n) (cap : n<4294967295) :
    passes 5 1 n x % 4294967295=x.bitIndices.length := by
  let l:=binaryDigits n x
  obtain ⟨ln,ok,packed,sum,low⟩ := digit_spec n x fit
  obtain ⟨out,s,acc⟩ := passes_spec 5 1 (by decide) l ok
  have eql : passes 5 1 n x =pack 4294967296 out := by
    change (binaryDigits n x).length=n at ln
    dsimp only [l] at acc
    rwa [ln,pow_one,packed] at acc
  have modv := pack_mod 4294967296 (by decide) out
  change pack 4294967296 out % 4294967295 = out.sum % 4294967295 at modv
  rw [eql,modv,s,Nat.mod_eq_of_lt (low.trans_lt cap),sum]

end PrimeFourthFields

namespace PrimeFourthBand
open PrimeFourthRows PrimeFourthChunks PrimeFourthFields Finset

theorem rows_whole (B : ℕ) (ps : List ℕ) (k i : ℕ) (hi : i≤B) :
    (rows B ps k).testBit i=(whole (ps.map fun p => p^4/240) k).testBit i := by
  induction ps generalizing k i with
  | nil => rfl
  | cons p ps ih =>
    cases k with
    | zero => exact ih _ _ hi
    | succ k =>
      rw [rows,List.map_cons,whole,Nat.testBit_or,Nat.testBit_or,Nat.testBit_and,
        Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
      rw [ih _ _ hi,ih _ _ (Nat.sub_le _ _ |>.trans hi)]
      simp [show i<B+1 by omega]

theorem row_reverse (B : ℕ) (k i : ℕ) (hi : i≤B) :
    (rows B primes k).testBit i=(rows B primes.reverse k).testBit i := by
  have nd : primes.Nodup := sort_nodup _ _
  apply Bool.eq_iff_iff.mpr
  rw [row_spec B _ nd k i hi,row_spec B _ (List.nodup_reverse.mpr nd) k i hi]
  simp

def weights := primes.reverse.map (fun p => p^4/240)

end PrimeFourthBand

namespace PrimeFourthBand
open PrimeFourthRows PrimeFourthChunks PrimeFourthFields Finset
open scoped Classical

theorem discard_large (w j k : ℕ) (heavy light : List ℕ)
    (skip : ∀ d∈heavy, j<d/w) :
    chunk w (heavy++light) k j=chunk w light k j := by
  induction heavy generalizing k with
  | nil => rfl
  | cons d ds ih =>
    have rest : ∀ e∈ds, j<e/w := fun e he => skip e (List.mem_cons_of_mem _ he)
    have first := skip d List.mem_cons_self
    cases k with
    | zero => exact ih _ rest
    | succ k => simpa only [List.cons_append,chunk,shiftInto,if_pos first,Nat.or_zero] using ih (k+1) rest

end PrimeFourthBand

namespace PrimeFourthWide

/-- The kernel's binary shift can build the full cutoff mask directly. -/
def widePow (n : ℕ) : ℕ := 1 <<< n

theorem widePow_eq (n : ℕ) : widePow n=2^n := by simp [widePow,Nat.shiftLeft_eq]

end PrimeFourthWide

namespace PrimeFourthWide
open PrimeFourthChunks PrimeFourthFields

def wideShift (x n : ℕ) : ℕ := x <<< n

theorem wideShift_eq (x n : ℕ) : wideShift x n=x <<< n := rfl

def clipped (mask d x : ℕ) := (wideShift x d) &&& mask

def accumulate (mask d : ℕ) (old : List ℕ) :=
  List.zipWith (fun self prev => self ||| clipped mask d prev) old (0::old)

def tableWide (b K : ℕ) (ds : List ℕ) : List ℕ :=
  ds.foldr (accumulate (widePow b-1)) (1::List.replicate K 0)

def broad (w n x : ℕ) : ℕ :=
  let stripe := (widePow (2*w*n)-1)/(2^w+1)
  (x &&& stripe) + ((x &&& (2^w*stripe))/2^w)

def stages : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,x => x
  | d+1,w,n,x => stages d (2*w) ((n+1)/2) (broad w ((n+1)/2) x)

theorem stages_eq (d w n x : ℕ) : stages d w n x=passes d w n x := by
  induction d generalizing w n x with
  | zero => rfl
  | succ d ih => simp only [stages,passes,ih,broad,fastCombine,widePow_eq]

def ones (n x : ℕ) := stages 5 1 n x % 4294967295

theorem ones_eq (n x : ℕ) (fit : x<2^n) (cap : n<4294967295) :
    ones n x=x.bitIndices.length := by
  rw [ones,stages_eq,fast_population n x fit cap]

end PrimeFourthWide

namespace PrimeFourthWide
open PrimeFourthChunks PrimeFourthBand

private theorem size_acc (mask d : ℕ) (old : List ℕ) :
    (accumulate mask d old).length=old.length := by simp [accumulate]

theorem size_table (b K : ℕ) (ds : List ℕ) : (tableWide b K ds).length=K+1 := by
  induction ds with
  | nil => simp [tableWide]
  | cons d ds ih => exact (size_acc _ _ _).trans ih

private theorem lookup_zero {mask d : ℕ} (old : List ℕ) (pos : 0<old.length) :
    (accumulate mask d old)[0]?.getD 0=old[0]?.getD 0 := by
  rw [List.getElem?_eq_getElem (by simpa [size_acc] using pos),List.getElem?_eq_getElem pos]
  simp [accumulate,List.getElem_zipWith,clipped,wideShift_eq]

private theorem lookup_succ {mask d k : ℕ} (old : List ℕ) (pos : k+1<old.length) :
    (accumulate mask d old)[k+1]?.getD 0=
    old[k+1]?.getD 0 ||| clipped mask d (old[k]?.getD 0) := by
  rw [List.getElem?_eq_getElem (by simpa [size_acc] using pos),List.getElem?_eq_getElem pos,
    List.getElem?_eq_getElem (by omega)]
  simp [accumulate,List.getElem_zipWith]

private theorem extend (b d x y : ℕ) :
    segment b (x ||| (y <<< d)) 0 =
      segment b x 0 ||| clipped (widePow b-1) d (segment b y 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [segment_bit,Nat.testBit_or,clipped,wideShift_eq,Nat.testBit_and,
    widePow_eq,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftLeft,zero_mul,zero_add]
  by_cases fit : i<b
  · have lower : i-d<b := by omega
    simp [fit,lower]
  · simp [fit]

theorem table_correct (b K : ℕ) (ds : List ℕ) (hb : 0<b) {k : ℕ} (hk : k≤K) :
    (tableWide b K ds)[k]?.getD 0=segment b (whole ds k) 0 := by
  induction ds generalizing k with
  | nil =>
    cases k with
    | zero => simp [tableWide,whole,PrimeFourthChunks.segment,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (Nat.one_lt_two_pow hb.ne')]
    | succ k =>
      have below : k<K := by omega
      simp [tableWide,whole,PrimeFourthChunks.segment,List.getElem?_replicate,below]
  | cons d ds ih =>
    change (accumulate (widePow b-1) d (tableWide b K ds))[k]?.getD 0=_
    cases k with
    | zero =>
      rw [lookup_zero (tableWide b K ds) (by rw [size_table];omega),whole]
      exact ih (by omega)
    | succ k =>
      rw [lookup_succ _ (by rw [size_table];omega),ih hk,ih (k:=k) (by omega),whole,extend]

end PrimeFourthWide

namespace PrimeFourthBand
open PrimeFourthRows PrimeFourthChunks PrimeFourthFields Finset

def primeList : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761]


theorem nd_primes : primeList.Nodup := by decide +kernel
theorem sorted_primes : primeList.Pairwise (·≤·) := by decide +kernel
theorem upper_primes : ∀ x∈primeList, x≤763 := by decide +kernel
end PrimeFourthBand

namespace PrimeFourthBand
theorem piece0 : ∀ j : Fin 32, (7 ≤ 0+j.val ∧ (0+j.val).Prime) ↔ 0+j.val∈primeList := by decide +kernel
theorem piece32 : ∀ j : Fin 32, (7 ≤ 32+j.val ∧ (32+j.val).Prime) ↔ 32+j.val∈primeList := by decide +kernel
theorem piece64 : ∀ j : Fin 32, (7 ≤ 64+j.val ∧ (64+j.val).Prime) ↔ 64+j.val∈primeList := by decide +kernel
theorem piece96 : ∀ j : Fin 32, (7 ≤ 96+j.val ∧ (96+j.val).Prime) ↔ 96+j.val∈primeList := by decide +kernel
theorem piece128 : ∀ j : Fin 32, (7 ≤ 128+j.val ∧ (128+j.val).Prime) ↔ 128+j.val∈primeList := by decide +kernel
theorem piece160 : ∀ j : Fin 32, (7 ≤ 160+j.val ∧ (160+j.val).Prime) ↔ 160+j.val∈primeList := by decide +kernel
theorem piece192 : ∀ j : Fin 32, (7 ≤ 192+j.val ∧ (192+j.val).Prime) ↔ 192+j.val∈primeList := by decide +kernel
theorem piece224 : ∀ j : Fin 32, (7 ≤ 224+j.val ∧ (224+j.val).Prime) ↔ 224+j.val∈primeList := by decide +kernel
theorem piece256 : ∀ j : Fin 32, (7 ≤ 256+j.val ∧ (256+j.val).Prime) ↔ 256+j.val∈primeList := by decide +kernel
theorem piece288 : ∀ j : Fin 32, (7 ≤ 288+j.val ∧ (288+j.val).Prime) ↔ 288+j.val∈primeList := by decide +kernel
theorem piece320 : ∀ j : Fin 32, (7 ≤ 320+j.val ∧ (320+j.val).Prime) ↔ 320+j.val∈primeList := by decide +kernel
theorem piece352 : ∀ j : Fin 32, (7 ≤ 352+j.val ∧ (352+j.val).Prime) ↔ 352+j.val∈primeList := by decide +kernel
theorem piece384 : ∀ j : Fin 32, (7 ≤ 384+j.val ∧ (384+j.val).Prime) ↔ 384+j.val∈primeList := by decide +kernel
theorem piece416 : ∀ j : Fin 32, (7 ≤ 416+j.val ∧ (416+j.val).Prime) ↔ 416+j.val∈primeList := by decide +kernel
theorem piece448 : ∀ j : Fin 32, (7 ≤ 448+j.val ∧ (448+j.val).Prime) ↔ 448+j.val∈primeList := by decide +kernel
theorem piece480 : ∀ j : Fin 32, (7 ≤ 480+j.val ∧ (480+j.val).Prime) ↔ 480+j.val∈primeList := by decide +kernel
theorem piece512 : ∀ j : Fin 32, (7 ≤ 512+j.val ∧ (512+j.val).Prime) ↔ 512+j.val∈primeList := by decide +kernel
theorem piece544 : ∀ j : Fin 32, (7 ≤ 544+j.val ∧ (544+j.val).Prime) ↔ 544+j.val∈primeList := by decide +kernel
theorem piece576 : ∀ j : Fin 32, (7 ≤ 576+j.val ∧ (576+j.val).Prime) ↔ 576+j.val∈primeList := by decide +kernel
theorem piece608 : ∀ j : Fin 32, (7 ≤ 608+j.val ∧ (608+j.val).Prime) ↔ 608+j.val∈primeList := by decide +kernel
theorem piece640 : ∀ j : Fin 32, (7 ≤ 640+j.val ∧ (640+j.val).Prime) ↔ 640+j.val∈primeList := by decide +kernel
theorem piece672 : ∀ j : Fin 32, (7 ≤ 672+j.val ∧ (672+j.val).Prime) ↔ 672+j.val∈primeList := by decide +kernel
theorem piece704 : ∀ j : Fin 32, (7 ≤ 704+j.val ∧ (704+j.val).Prime) ↔ 704+j.val∈primeList := by decide +kernel
theorem piece736 : ∀ j : Fin 28, (7 ≤ 736+j.val ∧ (736+j.val).Prime) ↔ 736+j.val∈primeList := by decide +kernel
theorem prime_table (i : Fin 764) : (7 ≤ i.val ∧ i.val.Prime) ↔ i.val∈primeList := by
  by_cases h0 : i.val<32
  · have e := piece0 ⟨i.val-0,by omega⟩
    simpa only [show 0+(i.val-0)=i.val by omega] using e
  by_cases h32 : i.val<64
  · have e := piece32 ⟨i.val-32,by omega⟩
    simpa only [show 32+(i.val-32)=i.val by omega] using e
  by_cases h64 : i.val<96
  · have e := piece64 ⟨i.val-64,by omega⟩
    simpa only [show 64+(i.val-64)=i.val by omega] using e
  by_cases h96 : i.val<128
  · have e := piece96 ⟨i.val-96,by omega⟩
    simpa only [show 96+(i.val-96)=i.val by omega] using e
  by_cases h128 : i.val<160
  · have e := piece128 ⟨i.val-128,by omega⟩
    simpa only [show 128+(i.val-128)=i.val by omega] using e
  by_cases h160 : i.val<192
  · have e := piece160 ⟨i.val-160,by omega⟩
    simpa only [show 160+(i.val-160)=i.val by omega] using e
  by_cases h192 : i.val<224
  · have e := piece192 ⟨i.val-192,by omega⟩
    simpa only [show 192+(i.val-192)=i.val by omega] using e
  by_cases h224 : i.val<256
  · have e := piece224 ⟨i.val-224,by omega⟩
    simpa only [show 224+(i.val-224)=i.val by omega] using e
  by_cases h256 : i.val<288
  · have e := piece256 ⟨i.val-256,by omega⟩
    simpa only [show 256+(i.val-256)=i.val by omega] using e
  by_cases h288 : i.val<320
  · have e := piece288 ⟨i.val-288,by omega⟩
    simpa only [show 288+(i.val-288)=i.val by omega] using e
  by_cases h320 : i.val<352
  · have e := piece320 ⟨i.val-320,by omega⟩
    simpa only [show 320+(i.val-320)=i.val by omega] using e
  by_cases h352 : i.val<384
  · have e := piece352 ⟨i.val-352,by omega⟩
    simpa only [show 352+(i.val-352)=i.val by omega] using e
  by_cases h384 : i.val<416
  · have e := piece384 ⟨i.val-384,by omega⟩
    simpa only [show 384+(i.val-384)=i.val by omega] using e
  by_cases h416 : i.val<448
  · have e := piece416 ⟨i.val-416,by omega⟩
    simpa only [show 416+(i.val-416)=i.val by omega] using e
  by_cases h448 : i.val<480
  · have e := piece448 ⟨i.val-448,by omega⟩
    simpa only [show 448+(i.val-448)=i.val by omega] using e
  by_cases h480 : i.val<512
  · have e := piece480 ⟨i.val-480,by omega⟩
    simpa only [show 480+(i.val-480)=i.val by omega] using e
  by_cases h512 : i.val<544
  · have e := piece512 ⟨i.val-512,by omega⟩
    simpa only [show 512+(i.val-512)=i.val by omega] using e
  by_cases h544 : i.val<576
  · have e := piece544 ⟨i.val-544,by omega⟩
    simpa only [show 544+(i.val-544)=i.val by omega] using e
  by_cases h576 : i.val<608
  · have e := piece576 ⟨i.val-576,by omega⟩
    simpa only [show 576+(i.val-576)=i.val by omega] using e
  by_cases h608 : i.val<640
  · have e := piece608 ⟨i.val-608,by omega⟩
    simpa only [show 608+(i.val-608)=i.val by omega] using e
  by_cases h640 : i.val<672
  · have e := piece640 ⟨i.val-640,by omega⟩
    simpa only [show 640+(i.val-640)=i.val by omega] using e
  by_cases h672 : i.val<704
  · have e := piece672 ⟨i.val-672,by omega⟩
    simpa only [show 672+(i.val-672)=i.val by omega] using e
  by_cases h704 : i.val<736
  · have e := piece704 ⟨i.val-704,by omega⟩
    simpa only [show 704+(i.val-704)=i.val by omega] using e
  have e := piece736 ⟨i.val-736,by omega⟩
  simpa only [show 736+(i.val-736)=i.val by omega] using e
end PrimeFourthBand

namespace PrimeFourthBand
open PrimeFourthRows PrimeFourthChunks PrimeFourthFields Finset
theorem primeSet_eq : ((Icc 7 763).filter Nat.Prime)=primeList.toFinset := by
  ext i
  simp only [mem_filter,mem_Icc,List.mem_toFinset]
  by_cases hi : i<764
  · have e := prime_table ⟨i,hi⟩
    change (7 ≤ i ∧ i.Prime) ↔ i∈primeList at e
    have top : i≤763 := by omega
    tauto
  · constructor
    · rintro ⟨⟨_,le⟩,_⟩;omega
    · intro h;have := upper_primes i h;omega
end PrimeFourthBand

namespace PrimeFourthBand
open PrimeFourthRows PrimeFourthChunks PrimeFourthFields Finset
theorem primes_explicit : primes=primeList :=
  (congrArg (fun S : Finset ℕ => S.sort (·≤·)) primeSet_eq).trans
    ((List.toFinset_sort (·≤·) nd_primes).mpr sorted_primes)

end PrimeFourthBand

namespace PrimeFourthCover
open PrimeFourthRows PrimeFourthChunks PrimeFourthWide PrimeFourthBand Finset

def seedPrimes : List ℕ := [257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7]
def W (p : ℕ) := p^4/240
abbrev seedList := seedPrimes.map W
def seedWord := (tableWide 32000000 8 seedList)[8]?.getD 0

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
def seed_check :
    (seedWord >>> 15976560) &&& ((1 <<< 16023440)-1)=((1 <<< 16023440)-1) := by decide +kernel

private theorem ones_on {word lo len : ℕ}
    (check : (word >>> lo) &&& ((1 <<< len)-1)=((1 <<< len)-1)) {i : ℕ}
    (l : lo ≤ i) (h : i<lo+len) : word.testBit i=true := by
  have e := congrArg (fun x : ℕ => x.testBit (i-lo)) check
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.shiftLeft_eq,one_mul,
    Nat.testBit_two_pow_sub_one,show lo+(i-lo)=i by omega,decide_eq_true (show i-lo < len by omega),Bool.and_true] at e
  exact e

theorem seed_reach (q : ℕ) (lo : 15976560≤q) (hi : q≤31999999) :
    ∃ T ⊆ seedPrimes.toFinset, T.card=8 ∧ ∑ p ∈ T, W p=q := by
  have bit := ones_on seed_check lo (by omega)
  have word : seedWord=segment 32000000 (whole seedList 8) 0 :=
    table_correct _ _ _ (by decide) (by decide)
  rw [word,segment_bit] at bit
  have wb := (Bool.and_eq_true_iff.mp bit).2
  have raw := rows_whole 32000000 seedPrimes 8 q (by omega)
  apply (row_spec 32000000 seedPrimes (by decide +kernel) 8 q (by omega)).mp
  rw [raw]
  have ew : W=(fun p : ℕ => p^4/240) := rfl
  simpa only [seedList,ew,zero_mul,zero_add] using wb

def seedSet := seedPrimes.toFinset

theorem seed_complement (q : ℕ) (lo : 142836280≤q) (hi : q≤158859719) :
    ∃ T ⊆ seedSet, T.card=44 ∧ ∑ p ∈ T, W p=q := by
  have total : ∑ p ∈ seedSet, W p=174836279 := by decide +kernel
  have count : seedSet.card=52 := by decide +kernel
  obtain ⟨s,sub,card,sum⟩ := seed_reach (174836279-q) (by omega) (by omega)
  change s⊆seedSet at sub
  have e := Finset.sum_sdiff sub (f:=W)
  rw [total,sum] at e
  exact ⟨seedSet \ s,Finset.sdiff_subset,by rw [Finset.card_sdiff_of_subset sub,count,card],by omega⟩

end PrimeFourthCover

namespace PrimeFourthCover
open Finset PrimeFourthRows PrimeFourthBand

def Reach (k q : ℕ) : Prop := ∃ T ⊆ primes.toFinset, T.card=k ∧ ∑ p ∈ T, W p=q

private theorem seed_sub : seedSet⊆primes.toFinset := by
  rw [primes_explicit]
  decide +kernel

def legit (k z : ℕ) (ps : List ℕ) : Bool :=
  let F:=ps.toFinset
  decide (44+F.card=k ∧ (∑ p ∈ F, W p)=z ∧ Disjoint seedSet F ∧ F⊆primeList.toFinset)

private theorem shift_seed {k z : ℕ} {ps : List ℕ} (ok : legit k z ps=true)
    (q : ℕ) (low : z+142836280≤q) (high : q≤z+158859719) : Reach k q := by
  let F:=ps.toFinset
  obtain ⟨size,weight,disj,subset⟩ := of_decide_eq_true ok
  obtain ⟨T,sub,card,sum⟩ := seed_complement (q-z) (by omega) (by omega)
  have d : Disjoint T F := disj.mono_left sub
  have subs : F⊆primes.toFinset := by rw [primes_explicit];exact subset
  refine ⟨T∪F,Finset.union_subset (sub.trans seed_sub) subs,?_,?_⟩
  · rw [Finset.card_union_of_disjoint d,card];exact size
  · rw [Finset.sum_union d,sum,weight];omega

def chain (k last atQ : ℕ) : List (ℕ×List ℕ) → Bool
  | [] => decide (last<atQ)
  | (z,ps)::xs =>
    legit k z ps && decide (z+142836280≤atQ ∧ atQ≤z+158859719) &&
      chain k last (z+158859720) xs

theorem all_reach {k last start : ℕ} (xs : List (ℕ×List ℕ)) (ok : chain k last start xs=true)
    (q : ℕ) (lo : start≤q) (hi : q≤last) : Reach k q := by
  induction xs generalizing start with
  | nil =>
    have e := of_decide_eq_true ok
    omega
  | cons a xs ih =>
    obtain ⟨z,ps⟩ := a
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨good,range⟩ := Bool.and_eq_true_iff.mp first
    obtain ⟨low,_⟩ := of_decide_eq_true range
    by_cases cap : q≤z+158859719
    · exact shift_seed good _ (by omega) cap
    · exact ih rest (by omega)

theorem rep_of_reach (r q : ℕ) (hr : 145≤r ∧ r≤152) (lim : 240*q+r≤340250525752)
    (reaches : Reach (r-97) q) : OMA.S_oeis_a121571.Rep (240*q+r) := by
  apply (special_rows r q hr lim).mpr
  apply Or.inl
  exact (row_spec _ _ (sort_nodup _ _) _ _ (by omega)).mpr reaches

end PrimeFourthCover


namespace PrimeFourthCover
def values48 : List (ℕ×List ℕ) := [(88755770,[263, 269, 271, 277]),(104216543,[263, 269, 271, 313]),(120023842,[263, 269, 277, 337]),(135492152,[263, 269, 277, 359]),(150194926,[263, 269, 271, 379]),(164542600,[263, 271, 283, 389]),(180197822,[263, 269, 293, 401]),(195118406,[263, 269, 271, 421]),(210692377,[263, 269, 271, 433]),(224698814,[263, 269, 271, 443]),(240537088,[263, 277, 283, 449]),(255700473,[263, 269, 271, 463]),(271294974,[263, 271, 293, 467]),(287076987,[263, 269, 281, 479]),(302849364,[263, 269, 283, 487]),(318788706,[263, 281, 293, 491]),(334453577,[263, 269, 281, 503]),(348813098,[263, 271, 283, 509]),(364162228,[263, 271, 317, 509]),(380128685,[263, 271, 281, 523]),(395569241,[263, 269, 317, 523]),(411396757,[263, 281, 337, 523]),(426059778,[263, 271, 283, 541]),(441503077,[263, 269, 283, 547]),(457508316,[263, 271, 317, 547]),(473520657,[263, 269, 293, 557]),(487756358,[263, 271, 283, 563]),(503693565,[263, 271, 277, 569]),(519549894,[263, 281, 293, 571]),(534957087,[263, 271, 293, 577]),(550576486,[263, 283, 317, 577]),(565890557,[263, 277, 283, 587]),(581520098,[263, 269, 277, 593]),(596980871,[263, 269, 313, 593]),(612743089,[263, 271, 283, 601]),(628092219,[263, 271, 317, 601]),(643013812,[263, 283, 293, 607]),(657477168,[263, 271, 283, 613]),(672984557,[263, 271, 283, 617]),(688339970,[263, 281, 293, 619]),(704141232,[263, 271, 331, 619]),(718823691,[263, 271, 353, 619]),(733667349,[263, 271, 293, 631]),(749286748,[263, 283, 317, 631]),(764773319,[263, 271, 349, 631]),(780728285,[263, 269, 283, 643]),(796422080,[263, 269, 277, 647]),(811882853,[263, 269, 313, 647]),(826736726,[263, 271, 283, 653]),(842085856,[263, 271, 317, 653]),(857024687,[263, 277, 283, 659]),(872785873,[263, 283, 293, 661]),(887839600,[263, 271, 331, 661]),(902522059,[263, 271, 353, 661]),(918478208,[263, 271, 373, 661]),(934189517,[263, 271, 307, 673]),(948389392,[263, 271, 293, 677]),(964008791,[263, 283, 317, 677]),(979833204,[263, 271, 293, 683]),(995452603,[263, 283, 317, 683]),(1010939174,[263, 271, 349, 683]),(1026572276,[263, 281, 293, 691]),(1042373538,[263, 271, 331, 691]),(1057055997,[263, 271, 353, 691]),(1072428113,[263, 269, 277, 701]),(1087888886,[263, 269, 313, 701]),(1102294965,[263, 271, 337, 701]),(1117092638,[263, 269, 271, 709]),(1132287470,[263, 271, 307, 709]),(1147347877,[263, 277, 331, 709]),(1162030336,[263, 277, 353, 709]),(1177761337,[263, 269, 271, 719]),(1192956169,[263, 271, 307, 719]),(1208016576,[263, 277, 331, 719]),(1222699035,[263, 277, 353, 719]),(1237045357,[263, 271, 293, 727]),(1252664756,[263, 283, 317, 727]),(1267056312,[263, 269, 271, 733])]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
def c48 : chain 48 1417710523 231592050 values48=true := by decide +kernel
def values49 : List (ℕ×List ℕ) := [(114734268,[263, 269, 271, 277, 281]),(130195041,[263, 269, 271, 281, 313]),(144692546,[263, 269, 271, 283, 337]),(160160856,[263, 269, 271, 283, 359]),(176173424,[263, 269, 271, 281, 379]),(190342255,[263, 269, 271, 293, 389]),(205351324,[263, 269, 271, 277, 409]),(221096904,[263, 269, 271, 281, 421]),(236670875,[263, 269, 271, 281, 433]),(251424847,[263, 269, 271, 283, 443]),(266992852,[263, 271, 277, 293, 449]),(282426506,[263, 269, 271, 283, 463]),(298021007,[263, 271, 283, 293, 467]),(313803020,[263, 269, 281, 283, 479]),(329305128,[263, 269, 271, 293, 487]),(343404033,[263, 269, 271, 307, 491]),(357674364,[263, 269, 271, 283, 503]),(373343679,[263, 271, 277, 283, 509]),(388692809,[263, 271, 277, 317, 509]),(402693363,[263, 269, 271, 283, 523]),(418042493,[263, 269, 271, 317, 523]),(433961435,[263, 269, 283, 337, 523]),(449934250,[263, 269, 277, 283, 541]),(463976329,[263, 269, 271, 283, 547]),(479325459,[263, 269, 271, 317, 547]),(494724835,[263, 271, 277, 283, 557]),(509573501,[263, 269, 271, 283, 563]),(525510708,[263, 269, 271, 277, 569]),(541367037,[263, 269, 281, 293, 571]),(556774230,[263, 269, 271, 293, 577]),(572393629,[263, 269, 283, 317, 577]),(588363809,[263, 271, 277, 283, 587]),(603993350,[263, 269, 271, 277, 593]),(619454123,[263, 269, 271, 313, 593]),(634560232,[263, 269, 271, 283, 601]),(649909362,[263, 269, 271, 317, 601]),(665487064,[263, 271, 283, 293, 607]),(681351640,[263, 269, 277, 283, 613]),(696859029,[263, 269, 277, 283, 617]),(711560757,[263, 271, 283, 293, 619]),(725958375,[263, 269, 271, 331, 619]),(740640834,[263, 269, 271, 353, 619]),(755484492,[263, 269, 271, 293, 631]),(771103891,[263, 269, 283, 317, 631]),(786590462,[263, 269, 271, 349, 631]),(802454002,[263, 269, 271, 281, 643]),(816466858,[263, 269, 271, 313, 643]),(831376726,[263, 269, 271, 307, 647]),(846358417,[263, 269, 271, 277, 653]),(861819190,[263, 269, 271, 313, 653]),(876784501,[263, 269, 271, 283, 659]),(892407564,[263, 269, 277, 293, 661]),(906625743,[263, 271, 283, 317, 661]),(921456205,[263, 269, 271, 349, 661]),(937287047,[263, 269, 277, 367, 661]),(953208476,[263, 269, 281, 293, 673]),(968937461,[263, 271, 277, 283, 677]),(984286591,[263, 271, 277, 317, 677]),(999725164,[263, 269, 277, 283, 683]),(1015730403,[263, 271, 277, 317, 683]),(1031351499,[263, 269, 271, 347, 683]),(1046941502,[263, 269, 277, 293, 691]),(1061159681,[263, 271, 283, 317, 691]),(1075990143,[263, 269, 271, 349, 691]),(1091820985,[263, 269, 277, 367, 691]),(1107382759,[263, 269, 271, 307, 701]),(1123099275,[263, 271, 277, 331, 701]),(1138573542,[263, 269, 281, 353, 701]),(1154104613,[263, 269, 271, 307, 709]),(1169821129,[263, 271, 277, 331, 709]),(1185295396,[263, 269, 281, 353, 709]),(1201251545,[263, 269, 281, 373, 709]),(1216740303,[263, 269, 271, 311, 719]),(1231502661,[263, 269, 271, 337, 719]),(1246970971,[263, 269, 271, 359, 719]),(1262367746,[263, 269, 281, 293, 727])]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
def c49 : chain 49 1417710523 257570548 values49=true := by decide +kernel
def values50 : List (ℕ×List ℕ) := [(141460301,[263, 269, 271, 277, 281, 283]),(156809431,[263, 269, 271, 277, 281, 317]),(172728373,[263, 269, 277, 281, 283, 337]),(188673949,[263, 269, 271, 277, 293, 359]),(204391196,[263, 269, 271, 277, 281, 383]),(218984290,[263, 269, 271, 277, 283, 397]),(233525274,[263, 269, 271, 281, 283, 409]),(247822937,[263, 269, 271, 281, 283, 421]),(263396908,[263, 269, 271, 281, 283, 433]),(277403345,[263, 269, 271, 281, 283, 443]),(293062776,[263, 269, 277, 283, 293, 449]),(308405004,[263, 269, 271, 281, 283, 463]),(323946128,[263, 269, 271, 277, 307, 467]),(338810867,[263, 269, 271, 277, 293, 479]),(353835709,[263, 269, 271, 277, 293, 487]),(369382531,[263, 269, 271, 281, 307, 491]),(383652862,[263, 269, 271, 281, 283, 503]),(399143334,[263, 269, 271, 277, 293, 509]),(414762733,[263, 269, 277, 283, 317, 509]),(430729190,[263, 269, 277, 281, 283, 523]),(444768526,[263, 269, 271, 283, 317, 523]),(460417199,[263, 269, 271, 293, 337, 523]),(476390014,[263, 269, 271, 277, 293, 541]),(492012156,[263, 269, 277, 281, 283, 547]),(506051492,[263, 269, 271, 283, 317, 547]),(521972407,[263, 269, 271, 281, 293, 557]),(537609328,[263, 269, 277, 281, 283, 563]),(552236741,[263, 269, 271, 277, 283, 569]),(568093070,[263, 269, 281, 283, 293, 571]),(583500263,[263, 269, 271, 283, 293, 577]),(598849393,[263, 269, 271, 293, 317, 577]),(614163464,[263, 269, 271, 277, 293, 587]),(629971848,[263, 269, 271, 277, 281, 593]),(645432621,[263, 269, 271, 281, 313, 593]),(660538730,[263, 269, 271, 281, 283, 601]),(675887860,[263, 269, 271, 281, 317, 601]),(691412185,[263, 269, 271, 277, 307, 607]),(707330138,[263, 269, 277, 281, 283, 613]),(723314793,[263, 269, 271, 277, 293, 617]),(738933795,[263, 269, 271, 281, 307, 619]),(754215227,[263, 269, 271, 277, 337, 619]),(769683537,[263, 269, 271, 277, 359, 619]),(784923963,[263, 271, 277, 283, 293, 631]),(800769498,[263, 269, 271, 281, 331, 631]),(816199492,[263, 269, 271, 283, 353, 631]),(831714630,[263, 269, 271, 277, 293, 643]),(847069282,[263, 269, 271, 281, 283, 647]),(862418412,[263, 269, 271, 281, 317, 647]),(877066962,[263, 269, 271, 277, 293, 653]),(892686361,[263, 269, 277, 283, 317, 653]),(907493046,[263, 269, 271, 283, 293, 659]),(923151237,[263, 269, 271, 277, 311, 661]),(937913595,[263, 269, 271, 277, 337, 661]),(953381905,[263, 269, 271, 277, 359, 661]),(969078713,[263, 269, 277, 283, 373, 661]),(984964537,[263, 269, 271, 281, 313, 673]),(1000437814,[263, 269, 281, 283, 293, 677]),(1016239076,[263, 269, 271, 283, 331, 677]),(1031881626,[263, 269, 281, 283, 293, 683]),(1047682888,[263, 269, 271, 283, 331, 683]),(1062365347,[263, 269, 271, 283, 353, 683]),(1077685175,[263, 269, 271, 277, 311, 691]),(1092447533,[263, 269, 271, 277, 337, 691]),(1107915843,[263, 269, 271, 277, 359, 691]),(1123075315,[263, 269, 271, 281, 283, 701]),(1138424445,[263, 269, 271, 281, 317, 701]),(1154343387,[263, 269, 281, 283, 337, 701]),(1169797169,[263, 269, 271, 281, 283, 709]),(1185146299,[263, 269, 271, 281, 317, 709]),(1201065241,[263, 269, 281, 283, 337, 709]),(1217010817,[263, 269, 271, 293, 359, 709]),(1233000463,[263, 269, 271, 277, 293, 719]),(1248619862,[263, 269, 277, 283, 317, 719]),(1264106433,[263, 269, 271, 277, 349, 719])]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
def c50 : chain 50 1417710523 284296581 values50=true := by decide +kernel
def values51 : List (ℕ×List ℕ) := [(172168846,[263, 269, 271, 277, 281, 283, 293]),(187517976,[263, 269, 271, 277, 281, 293, 317]),(203274816,[263, 269, 271, 277, 281, 283, 349]),(217048329,[263, 269, 271, 277, 281, 283, 367]),(231117229,[263, 269, 271, 277, 281, 283, 383]),(244962788,[263, 269, 271, 277, 281, 283, 397]),(258055855,[263, 269, 271, 277, 281, 283, 409]),(272353518,[263, 269, 271, 277, 281, 283, 421]),(287927489,[263, 269, 271, 277, 281, 283, 433]),(301933926,[263, 269, 271, 277, 281, 283, 443]),(316983945,[263, 269, 271, 281, 283, 293, 449]),(332935585,[263, 269, 271, 277, 281, 283, 463]),(348530086,[263, 271, 277, 281, 283, 293, 467]),(360806853,[263, 269, 271, 277, 281, 283, 479]),(375831695,[263, 269, 271, 277, 281, 283, 487]),(389805134,[263, 269, 271, 281, 283, 293, 491]),(404529923,[263, 269, 271, 277, 283, 293, 499]),(420436376,[263, 269, 271, 277, 281, 311, 503]),(435152176,[263, 269, 271, 277, 283, 313, 509]),(448461203,[263, 269, 271, 277, 281, 283, 521]),(464235919,[263, 269, 271, 277, 283, 307, 523]),(480217733,[263, 269, 271, 277, 281, 337, 523]),(495686043,[263, 269, 271, 277, 281, 359, 523]),(511651321,[263, 269, 271, 277, 281, 313, 541]),(527485876,[263, 269, 271, 277, 283, 311, 547]),(542520476,[263, 269, 271, 277, 281, 283, 557]),(557869606,[263, 269, 271, 277, 281, 317, 557]),(573347901,[263, 269, 271, 277, 281, 313, 563]),(589118405,[263, 269, 271, 277, 283, 293, 571]),(603300797,[263, 269, 271, 277, 281, 283, 577]),(618649927,[263, 269, 271, 277, 281, 317, 577]),(634568869,[263, 269, 277, 281, 283, 337, 577]),(650172306,[263, 269, 271, 277, 283, 313, 587]),(665589283,[263, 271, 277, 281, 283, 293, 593]),(677869291,[263, 269, 271, 277, 281, 283, 599]),(693304604,[263, 269, 277, 281, 283, 293, 601]),(707104741,[263, 269, 271, 277, 281, 283, 607]),(722453871,[263, 269, 271, 277, 281, 317, 607]),(738038683,[263, 269, 277, 281, 283, 293, 613]),(753178434,[263, 269, 271, 277, 281, 283, 619]),(768527564,[263, 269, 271, 277, 281, 317, 619]),(784446506,[263, 269, 277, 281, 283, 337, 619]),(800392082,[263, 269, 271, 277, 293, 359, 619]),(816023915,[263, 269, 271, 277, 283, 313, 631]),(831221802,[263, 269, 271, 281, 283, 337, 631]),(844890285,[263, 269, 271, 277, 281, 283, 641]),(859888580,[263, 269, 271, 281, 283, 293, 643]),(875582375,[263, 269, 271, 277, 281, 293, 647]),(891201774,[263, 269, 277, 281, 283, 317, 647]),(905240912,[263, 269, 271, 281, 283, 293, 653]),(920590042,[263, 269, 271, 281, 293, 317, 653]),(936184982,[263, 271, 277, 281, 283, 293, 659]),(950889658,[263, 269, 271, 277, 283, 313, 661]),(966087545,[263, 269, 271, 281, 283, 337, 661]),(981555855,[263, 269, 271, 281, 283, 359, 661]),(996229797,[263, 269, 271, 277, 281, 283, 673]),(1011578927,[263, 269, 271, 277, 281, 317, 673]),(1027019044,[263, 269, 271, 277, 281, 307, 677]),(1042217574,[263, 269, 271, 281, 283, 331, 677]),(1057068316,[263, 271, 277, 281, 283, 293, 683]),(1072213469,[263, 269, 271, 277, 283, 331, 683]),(1086895928,[263, 269, 271, 277, 283, 353, 683]),(1102444217,[263, 269, 271, 277, 283, 307, 691]),(1118426031,[263, 269, 271, 277, 281, 337, 691]),(1133894341,[263, 269, 271, 277, 281, 359, 691]),(1147605896,[263, 269, 271, 277, 281, 283, 701]),(1162955026,[263, 269, 271, 277, 281, 317, 701]),(1178873968,[263, 269, 277, 281, 283, 337, 701]),(1194327750,[263, 269, 271, 277, 281, 283, 709]),(1209676880,[263, 269, 271, 277, 281, 317, 709]),(1225595822,[263, 269, 277, 281, 283, 337, 709]),(1241541398,[263, 269, 271, 277, 293, 359, 709]),(1254996449,[263, 269, 271, 277, 281, 283, 719]),(1270345579,[263, 269, 271, 277, 281, 317, 719])]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
def c51 : chain 51 1417710523 315005126 values51=true := by decide +kernel
def values52 : List (ℕ×List ℕ) := [(209180821,[263, 269, 271, 277, 281, 283, 293, 307]),(222183899,[263, 269, 271, 277, 281, 283, 293, 331]),(236866358,[263, 269, 271, 277, 281, 283, 293, 353]),(252822507,[263, 269, 271, 277, 281, 283, 293, 373]),(267577367,[263, 269, 271, 277, 281, 283, 293, 389]),(279906186,[263, 269, 271, 277, 281, 283, 293, 401]),(295067830,[263, 269, 271, 277, 281, 283, 307, 409]),(309365493,[263, 269, 271, 277, 281, 283, 307, 421]),(324939464,[263, 269, 271, 277, 281, 283, 307, 433]),(340912892,[263, 269, 271, 277, 281, 283, 311, 443]),(353910116,[263, 269, 271, 277, 281, 283, 293, 457]),(363644130,[263, 269, 271, 277, 281, 283, 293, 463]),(379630038,[263, 269, 271, 277, 281, 283, 313, 467]),(391515398,[263, 269, 271, 277, 281, 283, 293, 479]),(406540240,[263, 269, 271, 277, 281, 283, 293, 487]),(420639145,[263, 269, 271, 277, 281, 283, 307, 491]),(430508421,[263, 269, 271, 277, 281, 283, 293, 499]),(445195418,[263, 269, 271, 277, 281, 283, 307, 503]),(461130674,[263, 269, 271, 277, 281, 283, 313, 509]),(474880644,[263, 269, 271, 277, 281, 283, 337, 509]),(490214417,[263, 269, 271, 277, 281, 283, 307, 523]),(503217495,[263, 269, 271, 277, 281, 283, 331, 523]),(517899954,[263, 269, 271, 277, 281, 283, 353, 523]),(529094545,[263, 269, 271, 277, 281, 283, 293, 541]),(544443675,[263, 269, 271, 277, 281, 293, 317, 541]),(556560571,[263, 269, 271, 277, 281, 283, 317, 547]),(572209244,[263, 269, 271, 277, 281, 293, 337, 547]),(584595639,[263, 269, 271, 277, 281, 283, 317, 557]),(600073934,[263, 269, 271, 277, 281, 283, 313, 563]),(615096903,[263, 269, 271, 277, 281, 283, 293, 571]),(630446033,[263, 269, 271, 277, 281, 293, 317, 571]),(645375960,[263, 269, 271, 277, 281, 283, 317, 577]),(661024633,[263, 269, 271, 277, 281, 293, 337, 577]),(676150804,[263, 269, 271, 277, 281, 283, 313, 587]),(687406426,[263, 269, 271, 277, 281, 283, 293, 593]),(702755556,[263, 269, 271, 277, 281, 293, 317, 593]),(715777856,[263, 269, 271, 277, 281, 283, 293, 601]),(731126986,[263, 269, 271, 277, 281, 293, 317, 601]),(747096095,[263, 269, 271, 277, 281, 283, 313, 607]),(760511935,[263, 269, 271, 277, 281, 283, 293, 613]),(776019324,[263, 269, 271, 277, 281, 283, 293, 617]),(790190409,[263, 269, 271, 277, 281, 283, 307, 619]),(803193487,[263, 269, 271, 277, 281, 283, 331, 619]),(817875946,[263, 269, 271, 277, 281, 283, 353, 619]),(832719604,[263, 269, 271, 277, 281, 283, 293, 631]),(848068734,[263, 269, 271, 277, 281, 293, 317, 631]),(863825574,[263, 269, 271, 277, 281, 283, 349, 631]),(875598830,[263, 269, 271, 277, 281, 283, 293, 641]),(890722591,[263, 269, 271, 277, 281, 283, 307, 643]),(902308408,[263, 269, 271, 277, 281, 283, 293, 647]),(917657538,[263, 269, 271, 277, 281, 293, 317, 647]),(929771493,[263, 269, 271, 277, 281, 283, 293, 653]),(945120623,[263, 269, 271, 277, 281, 293, 317, 653]),(958002125,[263, 269, 271, 277, 281, 283, 293, 659]),(973888777,[263, 269, 271, 277, 281, 283, 307, 661]),(986891855,[263, 269, 271, 277, 281, 283, 331, 661]),(1001574314,[263, 269, 271, 277, 281, 283, 353, 661]),(1017530463,[263, 269, 271, 277, 281, 283, 373, 661]),(1033241772,[263, 269, 271, 277, 281, 283, 307, 673]),(1047441647,[263, 269, 271, 277, 281, 283, 293, 677]),(1062790777,[263, 269, 271, 277, 281, 293, 317, 677]),(1078547617,[263, 269, 271, 277, 281, 283, 349, 677]),(1094234589,[263, 269, 271, 277, 281, 293, 317, 683]),(1109991429,[263, 269, 271, 277, 281, 283, 349, 683]),(1122119285,[263, 269, 271, 277, 281, 283, 293, 691]),(1137468415,[263, 269, 271, 277, 281, 293, 317, 691]),(1153225255,[263, 269, 271, 277, 281, 283, 349, 691]),(1166998768,[263, 269, 271, 277, 281, 283, 367, 691]),(1178314441,[263, 269, 271, 277, 281, 283, 293, 701]),(1193663571,[263, 269, 271, 277, 281, 293, 317, 701]),(1209420411,[263, 269, 271, 277, 281, 283, 349, 701]),(1225036295,[263, 269, 271, 277, 281, 283, 293, 709]),(1240385425,[263, 269, 271, 277, 281, 293, 317, 709]),(1256142265,[263, 269, 271, 277, 281, 283, 349, 709]),(1269915778,[263, 269, 271, 277, 281, 283, 367, 709])]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
def c52 : chain 52 1417710523 352017101 values52=true := by decide +kernel
def values53 : List (ℕ×List ℕ) := [(248159787,[263, 269, 271, 277, 281, 283, 293, 307, 311]),(262922145,[263, 269, 271, 277, 281, 283, 293, 307, 337]),(278390455,[263, 269, 271, 277, 281, 283, 293, 307, 359]),(292813861,[263, 269, 271, 277, 281, 283, 293, 313, 373]),(307568721,[263, 269, 271, 277, 281, 283, 293, 313, 389]),(321981349,[263, 269, 271, 277, 281, 283, 293, 317, 401]),(337604424,[263, 269, 271, 277, 281, 283, 293, 307, 419]),(352960609,[263, 269, 271, 277, 281, 283, 293, 307, 431]),(366915966,[263, 269, 271, 277, 281, 283, 293, 313, 439]),(381505880,[263, 269, 271, 277, 281, 283, 293, 313, 449]),(397369052,[263, 269, 271, 277, 281, 283, 293, 307, 461]),(412422392,[263, 269, 271, 277, 281, 283, 293, 317, 467]),(424088553,[263, 269, 271, 277, 281, 283, 293, 337, 467]),(439893991,[263, 269, 271, 277, 281, 283, 307, 317, 479]),(454327069,[263, 269, 271, 277, 281, 283, 293, 313, 491]),(469487387,[263, 269, 271, 277, 281, 283, 293, 311, 499]),(480967151,[263, 269, 271, 277, 281, 283, 293, 317, 503]),(493923028,[263, 269, 271, 277, 281, 283, 293, 317, 509]),(505589189,[263, 269, 271, 277, 281, 283, 293, 337, 509]),(520922962,[263, 269, 271, 277, 281, 283, 293, 307, 523]),(533926040,[263, 269, 271, 277, 281, 283, 293, 331, 523]),(548608499,[263, 269, 271, 277, 281, 283, 293, 353, 523]),(564564648,[263, 269, 271, 277, 281, 283, 293, 373, 523]),(579109598,[263, 269, 271, 277, 281, 283, 293, 331, 541]),(593572546,[263, 269, 271, 277, 281, 283, 307, 317, 547]),(607008468,[263, 269, 271, 277, 281, 283, 293, 349, 547]),(621607614,[263, 269, 271, 277, 281, 283, 307, 317, 557]),(632866288,[263, 269, 271, 277, 281, 283, 293, 317, 563]),(647902750,[263, 269, 271, 277, 281, 283, 293, 311, 569]),(663475496,[263, 269, 271, 277, 281, 283, 307, 317, 571]),(676084505,[263, 269, 271, 277, 281, 283, 293, 317, 577]),(687750666,[263, 269, 271, 277, 281, 283, 293, 337, 577]),(703218976,[263, 269, 271, 277, 281, 283, 293, 359, 577]),(716883048,[263, 269, 271, 277, 281, 283, 293, 331, 587]),(729481589,[263, 269, 271, 277, 281, 283, 293, 317, 593]),(741147750,[263, 269, 271, 277, 281, 283, 293, 337, 593]),(755769210,[263, 269, 271, 277, 281, 283, 293, 313, 601]),(769519180,[263, 269, 271, 277, 281, 283, 293, 337, 601]),(779888449,[263, 269, 271, 277, 281, 283, 293, 317, 607]),(791554610,[263, 269, 271, 277, 281, 283, 293, 337, 607]),(802587098,[263, 269, 271, 277, 281, 283, 293, 317, 613]),(818094487,[263, 269, 271, 277, 281, 283, 293, 317, 617]),(833902032,[263, 269, 271, 277, 281, 283, 293, 331, 619]),(848584491,[263, 269, 271, 277, 281, 283, 293, 353, 619]),(864540640,[263, 269, 271, 277, 281, 283, 293, 373, 619]),(874794767,[263, 269, 271, 277, 281, 283, 293, 317, 631]),(886460928,[263, 269, 271, 277, 281, 283, 293, 337, 631]),(901929238,[263, 269, 271, 277, 281, 283, 293, 359, 631]),(917673993,[263, 269, 271, 277, 281, 283, 293, 317, 641]),(932797754,[263, 269, 271, 277, 281, 283, 307, 317, 643]),(944383571,[263, 269, 271, 277, 281, 283, 293, 317, 647]),(956049732,[263, 269, 271, 277, 281, 283, 293, 337, 647]),(971846656,[263, 269, 271, 277, 281, 283, 293, 317, 653]),(983512817,[263, 269, 271, 277, 281, 283, 293, 337, 653]),(997993479,[263, 269, 271, 277, 281, 283, 293, 313, 659]),(1009660510,[263, 269, 271, 277, 281, 283, 293, 317, 661]),(1021326671,[263, 269, 271, 277, 281, 283, 293, 337, 661]),(1036794981,[263, 269, 271, 277, 281, 283, 293, 359, 661]),(1048239008,[263, 269, 271, 277, 281, 283, 293, 373, 661]),(1063950317,[263, 269, 271, 277, 281, 283, 293, 307, 673]),(1076953395,[263, 269, 271, 277, 281, 283, 293, 331, 673]),(1089516810,[263, 269, 271, 277, 281, 283, 293, 317, 677]),(1101182971,[263, 269, 271, 277, 281, 283, 293, 337, 677]),(1115897434,[263, 269, 271, 277, 281, 283, 293, 307, 683]),(1128900512,[263, 269, 271, 277, 281, 283, 293, 331, 683]),(1143582971,[263, 269, 271, 277, 281, 283, 293, 353, 683]),(1159131260,[263, 269, 271, 277, 281, 283, 293, 307, 691]),(1172134338,[263, 269, 271, 277, 281, 283, 293, 331, 691]),(1186816797,[263, 269, 271, 277, 281, 283, 293, 353, 691]),(1202772946,[263, 269, 271, 277, 281, 283, 293, 373, 691]),(1218305795,[263, 269, 271, 277, 281, 283, 293, 313, 701]),(1232055765,[263, 269, 271, 277, 281, 283, 293, 337, 701]),(1247524075,[263, 269, 271, 277, 281, 283, 293, 359, 701]),(1262048270,[263, 269, 271, 277, 281, 283, 293, 307, 709])]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
def c53 : chain 53 1417710523 390996067 values53=true := by decide +kernel
def values54 : List (ℕ×List ℕ) := [(288151141,[263, 269, 271, 277, 281, 283, 293, 307, 311, 313]),(302913499,[263, 269, 271, 277, 281, 283, 293, 307, 313, 337]),(318381809,[263, 269, 271, 277, 281, 283, 293, 307, 313, 359]),(334129524,[263, 269, 271, 277, 281, 283, 293, 307, 311, 379]),(349643884,[263, 269, 271, 277, 281, 283, 293, 313, 317, 389]),(364755341,[263, 269, 271, 277, 281, 283, 293, 307, 311, 409]),(380065392,[263, 269, 271, 277, 281, 283, 293, 307, 313, 421]),(395639363,[263, 269, 271, 277, 281, 283, 293, 307, 313, 433]),(411612791,[263, 269, 271, 277, 281, 283, 293, 311, 313, 443]),(423581043,[263, 269, 271, 277, 281, 283, 293, 313, 317, 449]),(439444215,[263, 269, 271, 277, 281, 283, 293, 307, 317, 461]),(452413746,[263, 269, 271, 277, 281, 283, 293, 313, 317, 467]),(467506339,[263, 269, 271, 277, 281, 283, 293, 307, 311, 479]),(482531181,[263, 269, 271, 277, 281, 283, 293, 307, 311, 487]),(496402232,[263, 269, 271, 277, 281, 283, 293, 313, 317, 491]),(511562550,[263, 269, 271, 277, 281, 283, 293, 311, 317, 499]),(525919016,[263, 269, 271, 277, 281, 283, 293, 307, 331, 503]),(541854272,[263, 269, 271, 277, 281, 283, 293, 313, 331, 509]),(556173077,[263, 269, 271, 277, 281, 283, 293, 307, 313, 521]),(570938015,[263, 269, 271, 277, 281, 283, 293, 307, 331, 523]),(585620474,[263, 269, 271, 277, 281, 283, 293, 307, 353, 523]),(601576623,[263, 269, 271, 277, 281, 283, 293, 307, 373, 523]),(616121573,[263, 269, 271, 277, 281, 283, 293, 307, 331, 541]),(627260470,[263, 269, 271, 277, 281, 283, 293, 313, 317, 547]),(642615625,[263, 269, 271, 277, 281, 283, 293, 307, 347, 547]),(655295538,[263, 269, 271, 277, 281, 283, 293, 313, 317, 557]),(669878263,[263, 269, 271, 277, 281, 283, 293, 307, 317, 563]),(684914725,[263, 269, 271, 277, 281, 283, 293, 307, 311, 569]),(697163420,[263, 269, 271, 277, 281, 283, 293, 313, 317, 571]),(713096480,[263, 269, 271, 277, 281, 283, 293, 307, 317, 577]),(727742020,[263, 269, 271, 277, 281, 283, 293, 313, 337, 577]),(742858936,[263, 269, 271, 277, 281, 283, 293, 307, 311, 587]),(757621294,[263, 269, 271, 277, 281, 283, 293, 307, 337, 587]),(769472943,[263, 269, 271, 277, 281, 283, 293, 313, 317, 593]),(784568777,[263, 269, 271, 277, 281, 283, 293, 307, 311, 599]),(797844373,[263, 269, 271, 277, 281, 283, 293, 313, 317, 601]),(813804227,[263, 269, 271, 277, 281, 283, 293, 307, 311, 607]),(828566585,[263, 269, 271, 277, 281, 283, 293, 307, 337, 607]),(842578452,[263, 269, 271, 277, 281, 283, 293, 313, 317, 613]),(858085841,[263, 269, 271, 277, 281, 283, 293, 313, 317, 617]),(873893386,[263, 269, 271, 277, 281, 283, 293, 313, 331, 619]),(888575845,[263, 269, 271, 277, 281, 283, 293, 313, 353, 619]),(904531994,[263, 269, 271, 277, 281, 283, 293, 313, 373, 619]),(919746632,[263, 269, 271, 277, 281, 283, 293, 307, 331, 631]),(934429091,[263, 269, 271, 277, 281, 283, 293, 307, 353, 631]),(950385240,[263, 269, 271, 277, 281, 283, 293, 307, 373, 631]),(965473290,[263, 269, 271, 277, 281, 283, 293, 311, 317, 643]),(981395546,[263, 269, 271, 277, 281, 283, 293, 307, 317, 647]),(996041086,[263, 269, 271, 277, 281, 283, 293, 313, 337, 647]),(1011838010,[263, 269, 271, 277, 281, 283, 293, 313, 317, 653]),(1027193165,[263, 269, 271, 277, 281, 283, 293, 307, 347, 653]),(1040068642,[263, 269, 271, 277, 281, 283, 293, 313, 317, 659]),(1054612375,[263, 269, 271, 277, 281, 283, 293, 307, 331, 661]),(1069294834,[263, 269, 271, 277, 281, 283, 293, 307, 353, 661]),(1085250983,[263, 269, 271, 277, 281, 283, 293, 307, 373, 661]),(1100005843,[263, 269, 271, 277, 281, 283, 293, 307, 389, 661]),(1115932361,[263, 269, 271, 277, 281, 283, 293, 311, 331, 673]),(1129508164,[263, 269, 271, 277, 281, 283, 293, 313, 317, 677]),(1144863319,[263, 269, 271, 277, 281, 283, 293, 307, 347, 677]),(1159939588,[263, 269, 271, 277, 281, 283, 293, 311, 317, 683]),(1174701946,[263, 269, 271, 277, 281, 283, 293, 317, 337, 683]),(1190170256,[263, 269, 271, 277, 281, 283, 293, 317, 359, 683]),(1204185802,[263, 269, 271, 277, 281, 283, 293, 313, 317, 691]),(1219540957,[263, 269, 271, 277, 281, 283, 293, 307, 347, 691]),(1234719288,[263, 269, 271, 277, 281, 283, 293, 307, 367, 691]),(1248788188,[263, 269, 271, 277, 281, 283, 293, 307, 383, 691]),(1260380958,[263, 269, 271, 277, 281, 283, 293, 313, 317, 701])]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
def c54 : chain 54 1417710523 430987421 values54=true := by decide +kernel
def values55 : List (ℕ×List ℕ) := [(330226304,[263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317]),(344988662,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 337]),(360456972,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 359]),(376204687,[263, 269, 271, 277, 281, 283, 293, 307, 311, 317, 379]),(391653628,[263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 397]),(406830504,[263, 269, 271, 277, 281, 283, 293, 307, 311, 317, 409]),(422140555,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 421]),(437714526,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 433]),(453687954,[263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 443]),(468532908,[263, 269, 271, 277, 281, 283, 293, 307, 313, 331, 449]),(482722622,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 463]),(497365611,[263, 269, 271, 277, 281, 283, 293, 307, 313, 331, 467]),(512560881,[263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 479]),(527585723,[263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 487]),(543437906,[263, 269, 271, 277, 281, 283, 293, 307, 317, 331, 491]),(557970480,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 503]),(572893348,[263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 509]),(588248503,[263, 269, 271, 277, 281, 283, 293, 307, 311, 347, 509]),(602989479,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 523]),(618706440,[263, 269, 271, 277, 281, 283, 293, 311, 317, 337, 523]),(634174750,[263, 269, 271, 277, 281, 283, 293, 311, 317, 359, 523]),(650140028,[263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 541]),(664272445,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 547]),(679989406,[263, 269, 271, 277, 281, 283, 293, 311, 317, 337, 547]),(694274504,[263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 557]),(709869617,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 563]),(724906079,[263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 569]),(736142386,[263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 571]),(752075446,[263, 269, 271, 277, 281, 283, 293, 307, 311, 317, 577]),(766837804,[263, 269, 271, 277, 281, 283, 293, 307, 317, 337, 577]),(782850290,[263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 587]),(797612648,[263, 269, 271, 277, 281, 283, 293, 307, 313, 337, 587]),(813412420,[263, 269, 271, 277, 281, 283, 293, 307, 311, 331, 593]),(827656328,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 599]),(842796238,[263, 269, 271, 277, 281, 283, 293, 307, 313, 331, 601]),(856891778,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 607]),(872608739,[263, 269, 271, 277, 281, 283, 293, 311, 317, 337, 607]),(887530317,[263, 269, 271, 277, 281, 283, 293, 307, 313, 331, 613]),(902965471,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 619]),(918682432,[263, 269, 271, 277, 281, 283, 293, 311, 317, 337, 619]),(934150742,[263, 269, 271, 277, 281, 283, 293, 311, 317, 359, 619]),(948701899,[263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 631]),(963464257,[263, 269, 271, 277, 281, 283, 293, 307, 313, 337, 631]),(978932567,[263, 269, 271, 277, 281, 283, 293, 307, 313, 359, 631]),(994677322,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 641]),(1010425155,[263, 269, 271, 277, 281, 283, 293, 307, 311, 331, 643]),(1023353891,[263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 647]),(1038709046,[263, 269, 271, 277, 281, 283, 293, 307, 311, 347, 647]),(1050816976,[263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 653]),(1066172131,[263, 269, 271, 277, 281, 283, 293, 307, 311, 347, 653]),(1079047608,[263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 659]),(1094603729,[263, 269, 271, 277, 281, 283, 293, 307, 313, 331, 661]),(1109286188,[263, 269, 271, 277, 281, 283, 293, 307, 313, 353, 661]),(1125242337,[263, 269, 271, 277, 281, 283, 293, 307, 313, 373, 661]),(1139997197,[263, 269, 271, 277, 281, 283, 293, 307, 313, 389, 661]),(1155923715,[263, 269, 271, 277, 281, 283, 293, 311, 313, 331, 673]),(1168487130,[263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 677]),(1183842285,[263, 269, 271, 277, 281, 283, 293, 307, 311, 347, 677]),(1197963951,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 683]),(1213680912,[263, 269, 271, 277, 281, 283, 293, 311, 317, 337, 683]),(1229149222,[263, 269, 271, 277, 281, 283, 293, 311, 317, 359, 683]),(1243164768,[263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 691]),(1258519923,[263, 269, 271, 277, 281, 283, 293, 307, 311, 347, 691]),(1273698254,[263, 269, 271, 277, 281, 283, 293, 307, 311, 367, 691])]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
def c55 : chain 55 1417710523 473062584 values55=true := by decide +kernel
end PrimeFourthCover


namespace PrimeFourthCover
open Finset
open scoped Classical

noncomputable def missed (r : ℕ) : ℕ :=
  ((range (340250525752/240+1)).filter (fun q => 240*q+r≤340250525752 ∧
    0<240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card

theorem finish_residue {r b z : ℕ} (hr : 145≤r ∧ r≤152) (cap : 240*b+r≤340250525752)
    (xs : List (ℕ×List ℕ)) (upper : chain (r-97) 1417710523 b xs=true)
    (low : ((range b).filter (fun q => ¬OMA.S_oeis_a121571.Rep (240*q+r))).card=z) : missed r=z := by
  rw [missed,←low]
  apply congrArg Finset.card
  ext q
  simp only [mem_filter,mem_range]
  constructor
  · rintro ⟨q0,le,_,no⟩
    refine ⟨?_,no⟩
    by_contra! high
    exact no (rep_of_reach r q hr le (all_reach xs upper q high (by omega)))
  · rintro ⟨qb,no⟩
    exact ⟨by omega,by omega,by omega,no⟩

theorem sum_eight (f : ℕ → ℕ) :
    (∑ r ∈ range 240, if 145≤r ∧ r≤152 then f r else 0) =
      f 145+f 146+f 147+f 148+f 149+f 150+f 151+f 152 := by
  have reindex : (∑ r ∈ range 240, if 145≤r ∧ r≤152 then f r else 0)=∑ k∈range 8,f (145+k) := by
    rw [←sum_filter]
    apply sum_bij (fun r _ => r-145)
    · intro r hr
      have h := (mem_filter.mp hr).2
      exact mem_range.mpr (by omega)
    · intro i hi j hj eq
      have h := (mem_filter.mp hi).2
      have k := (mem_filter.mp hj).2
      omega
    · intro k hk
      have h := mem_range.mp hk
      exact ⟨145+k,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,by omega⟩
    · intro r hr
      have h := (mem_filter.mp hr).2
      exact congrArg f (by omega)
  rw [reindex]
  simp only [sum_range_succ,sum_range_zero,zero_add]
end PrimeFourthCover

namespace PrimeFourthWindows

def trim (x c : ℕ) : ℕ := if x >>> c=0 then x else x &&& ((1 <<< c)-1)

def value (c d a b : ℕ) : ℕ :=
  if c=0 then 0 else (trim a c ||| (if c≤d then 0 else (trim b (c-d)) <<< d))

def applyCells : List (ℕ×ℕ) → List ℕ → ℕ → List ℕ
  | [],_,_ => []
  | (c,d)::cs,old,lower =>
      value c d (old.headD 0) lower :: applyCells cs old.tail (old.headD 0)

def finalRow (steps : List (List (ℕ×ℕ))) :=
  steps.foldl (fun old cs => applyCells cs old 0) [1]

end PrimeFourthWindows

namespace PrimeFourthWindows

theorem trim_bit (x c i : ℕ) : (trim x c).testBit i=(decide (i<c) && x.testBit i) := by
  by_cases short : x >>> c=0
  · rw [trim,if_pos short]
    by_cases fit : i<c
    · simp [fit]
    · have eq : (x >>> c).testBit (i-c)=x.testBit i := by
        rw [Nat.testBit_shiftRight,Nat.add_sub_of_le (Nat.le_of_not_lt fit)]
      rw [short,Nat.zero_testBit] at eq
      simp [fit,eq.symm]
  · rw [trim,if_neg short,Nat.testBit_and,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,Bool.and_comm]

theorem value_bit (c d a b i : ℕ) (hi : i<c) :
    (value c d a b).testBit i = (a.testBit i || (decide (d ≤ i) && b.testBit (i-d))) := by
  have pos : c≠0 := by omega
  rw [value,if_neg pos,Nat.testBit_or,trim_bit]
  by_cases out : c≤d
  · simp [out,hi,show ¬d ≤ i by omega]
  · rw [if_neg out,Nat.testBit_shiftLeft,trim_bit]
    by_cases under : d ≤ i
    · simp [hi,under,show i-d<c-d by omega]
    · simp [hi,under]

def field (xs : List ℕ) (k : ℕ) := xs[k]?.getD 0

theorem field_head (xs : List ℕ) : field xs 0=xs.headD 0 := by cases xs <;> rfl

theorem field_tail (xs : List ℕ) (k : ℕ) : field xs.tail k=field xs (k+1) := by cases xs <;> rfl

theorem size_cells (cs : List (ℕ×ℕ)) (old : List ℕ) (p : ℕ) :
    (applyCells cs old p).length=cs.length := by
  induction cs generalizing old p with
  | nil => rfl
  | cons cell cs ih => rcases cell with ⟨c,d⟩;simp [applyCells,ih]

theorem cell_index (cs : List (ℕ×ℕ)) (old : List ℕ) (lower k : ℕ) (hk : k<cs.length) :
    field (applyCells cs old lower) k=
      value (cs[k].1) (cs[k].2) (field old k) (if k=0 then lower else field old (k-1)) := by
  induction cs generalizing old lower k with
  | nil => simp at hk
  | cons cell cs ih =>
    rcases cell with ⟨c,d⟩
    cases k with
    | zero => cases old <;> rfl
    | succ k =>
      change field (applyCells cs old.tail (old.headD 0)) k=_
      rw [ih _ _ k (by simpa using hk)]
      simp only [List.getElem_cons_succ,field_tail,Nat.succ_ne_zero,if_false,Nat.add_one_sub_one]
      cases k <;> simp [field_head]

end PrimeFourthWindows

namespace PrimeFourthWindows

abbrev Shape := List (ℕ×ℕ)
def slot (cs : Shape) (k : ℕ) := cs[k]?.getD (0,0)

def fullStep (cs : Shape) (old : List ℕ) : List ℕ :=
  List.ofFn (n:=cs.length) fun k =>
    field old k.val ||| ((if k.val=0 then 0 else field old (k.val-1)) <<< (cs[k].2))

def safe (old cs : Shape) : Bool :=
  (List.range cs.length).all fun k =>
    let (c,d) := slot cs k
    decide ((k≥old.length ∨ c≤(slot old k).1) ∧
       (k=0 ∨ k-1≥old.length ∨ c≤d+(slot old (k-1)).1))

structure Accurate (shape : Shape) (packed actual : List ℕ) : Prop where
  psize : packed.length=shape.length
  asize : actual.length=shape.length
  bits : ∀ k i, k<shape.length → i<(slot shape k).1 →
    (field packed k).testBit i=(field actual k).testBit i

private theorem arbitrary {ss : Shape} {xs ys : List ℕ} (ok : Accurate ss xs ys)
    (k i : ℕ) (within : k≥ss.length ∨ i<(slot ss k).1) :
    (field xs k).testBit i=(field ys k).testBit i := by
  rcases within with out|inside
  · rw [field,field,List.getElem?_eq_none (by have := ok.psize;omega),List.getElem?_eq_none (by have := ok.asize;omega)]
  · by_cases yes : k<ss.length
    · exact ok.bits k i yes inside
    · have a : xs[k]?=none := List.getElem?_eq_none (by have := ok.psize;omega)
      have b : ys[k]?=none := List.getElem?_eq_none (by have := ok.asize;omega)
      simp [field,a,b]

theorem accurate_step {old cs : Shape} {xs ys : List ℕ} (ok : Accurate old xs ys)
    (valid : safe old cs=true) :
    Accurate cs (applyCells cs xs 0) (fullStep cs ys) := by
  refine ⟨size_cells _ _ _,by simp [fullStep],?_⟩
  intro k i hk hi
  have rule := of_decide_eq_true (List.all_eq_true.mp valid k (List.mem_range.mpr hk))
  change (k≥old.length ∨ (slot cs k).1≤(slot old k).1) ∧
    (k=0 ∨ k-1≥old.length ∨ (slot cs k).1≤(slot cs k).2+(slot old (k-1)).1) at rule
  have here : slot cs k=cs[k] := by simp [slot,List.getElem?_eq_getElem hk]
  rw [here] at hi rule
  rw [cell_index _ _ _ _ hk,value_bit _ _ _ _ _ hi]
  have wide : field (fullStep cs ys) k =
      field ys k ||| ((if k=0 then 0 else field ys (k-1)) <<< cs[k].2) := by
    have idx : k<(fullStep cs ys).length := by simpa only [fullStep,List.length_ofFn] using hk
    change ((fullStep cs ys)[k]?.getD 0)=_
    rw [List.getElem?_eq_getElem idx]
    simp only [Option.getD_some,fullStep,List.getElem_ofFn]
    rfl
  rw [wide,Nat.testBit_or,Nat.testBit_shiftLeft,arbitrary ok k i (by omega)]
  by_cases use : cs[k].2 ≤ i
  · by_cases zero : k=0
    · simp [zero]
    · have good : k-1≥old.length ∨ i-cs[k].2<(slot old (k-1)).1 := by omega
      simp only [zero,if_false,arbitrary ok _ _ good]
  · simp [use]

end PrimeFourthWindows

namespace PrimeFourthWindows

def validChain : Shape → List Shape → Bool
  | _,[] => true
  | old,cs::tail => safe old cs && validChain cs tail

def terminal : Shape → List Shape → Shape
  | old,[] => old
  | _,cs::tail => terminal cs tail

theorem verified_chain {old : Shape} {xs ys : List ℕ} (ok : Accurate old xs ys)
    (steps : List Shape) (checks : validChain old steps=true) :
    Accurate (terminal old steps)
      (steps.foldl (fun acc cs => applyCells cs acc 0) xs)
      (steps.foldl (fun acc cs => fullStep cs acc) ys) := by
  induction steps generalizing old xs ys with
  | nil => exact ok
  | cons cs ss ih =>
    obtain ⟨next,rest⟩ := Bool.and_eq_true_iff.mp checks
    exact ih (accurate_step ok next) rest

theorem output_bits (guard : ℕ) (steps : List Shape)
    (checks : validChain [(guard,0)] steps=true) {T i : ℕ}
    (present : T<(terminal [(guard,0)] steps).length)
    (lim : i<(slot (terminal [(guard,0)] steps) T).1) :
    (field (finalRow steps) T).testBit i=
    (field (steps.foldl (fun acc cs => fullStep cs acc) [1]) T).testBit i := by
  have initial : Accurate [(guard,0)] [1] [1] := ⟨rfl,rfl,by intros;rfl⟩
  exact (verified_chain initial steps checks).bits _ _ present lim

end PrimeFourthWindows

namespace PrimeFourthWindows
open PrimeFourthChunks

private theorem field_out (xs : List ℕ) (k : ℕ) (out : xs.length≤k) : field xs k=0 := by
  simp [field,List.getElem?_eq_none out]

theorem full_size (cs : Shape) (old : List ℕ) : (fullStep cs old).length=cs.length := List.length_ofFn

theorem full_field (cs : Shape) (old : List ℕ) (k : ℕ) (hk : k<cs.length) :
    field (fullStep cs old) k=field old k ||| ((if k=0 then 0 else field old (k-1)) <<< cs[k].2) := by
  have idx : k<(fullStep cs old).length := by simpa only [full_size] using hk
  change ((fullStep cs old)[k]?.getD 0)=_
  rw [List.getElem?_eq_getElem idx]
  simp only [fullStep,Option.getD_some,List.getElem_ofFn]
  rfl

private theorem double_shift (x a b : ℕ) : (x <<< a) <<< b=x <<< (a+b) := by
  simp only [Nat.shiftLeft_eq,pow_add,mul_assoc]

def aligned (K : ℕ) (base : ℕ → ℕ) (d : ℕ) (old : ℕ) (cs : Shape) : Bool :=
  decide (cs.length=min (old+1) (K+1)) &&
  (List.range (cs.length-1)).all fun j => decide (base j+d=base (j+1)+(slot cs (j+1)).2)

theorem advance_raw (K : ℕ) (base : ℕ → ℕ) {ds : List ℕ} {ys : List ℕ} {d : ℕ} {cs : Shape}
    (inv : ∀ k≤K, whole ds k=field ys k <<< base k)
    (ok : aligned K base d ys.length cs=true) (k : ℕ) (hk : k≤K) :
    whole (d::ds) k=field (fullStep cs ys) k <<< base k := by
  obtain ⟨len,check⟩ := Bool.and_eq_true_iff.mp ok
  have size : cs.length=min (ys.length+1) (K+1) := of_decide_eq_true len
  by_cases has : k<cs.length
  · rw [full_field cs ys k has]
    cases k with
    | zero => simp [whole,inv _ (by omega)]
    | succ k =>
      have t := of_decide_eq_true (List.all_eq_true.mp check k (List.mem_range.mpr (by omega)))
      have e : base k+d=base (k+1)+cs[k+1].2 := by simpa [slot,List.getElem?_eq_getElem has] using t
      rw [whole,inv _ hk,inv _ (by omega),Nat.shiftLeft_or_distrib]
      simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one,double_shift,e,add_comm (base (k+1))]
  · have far : ys.length<k := by omega
    rw [field_out (fullStep cs ys) k (by rw [full_size];omega),Nat.zero_shiftLeft]
    cases k with
    | zero => omega
    | succ k =>
      rw [whole,inv _ hk,inv k (by omega),field_out ys k (by omega),field_out ys (k+1) (by omega)]
      simp

end PrimeFourthWindows

namespace PrimeFourthWindows
open PrimeFourthChunks

def compatible (K : ℕ) (base : ℕ → ℕ) : ℕ → List ℕ → List Shape → Bool
  | _,[],[] => true
  | n,d::ds,cs::steps => aligned K base d n cs && compatible K base cs.length ds steps
  | _,_,_ => false

theorem chain_raw (K : ℕ) (base : ℕ → ℕ) (ds : List ℕ) (steps : List Shape) {ys old : List ℕ}
    (known : ∀ k≤K, whole old k=field ys k <<< base k)
    (ok : compatible K base ys.length ds steps=true) :
    ∀ k≤K, whole (ds.reverse++old) k=
      field (steps.foldl (fun acc cs => fullStep cs acc) ys) k <<< base k := by
  induction ds generalizing ys old steps with
  | nil =>
    cases steps with
    | nil => simpa using known
    | cons _ _ => simp [compatible] at ok
  | cons d ds ih =>
    cases steps with
    | nil => simp [compatible] at ok
    | cons cs steps =>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
      have here := advance_raw K base known a
      have rest := ih steps here (by simpa only [full_size] using b)
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.foldl_cons] using rest

theorem all_raw (K : ℕ) (base : ℕ → ℕ) (at0 : base 0=0)
    (ds : List ℕ) (steps : List Shape) (ok : compatible K base 1 ds steps=true)
    (k : ℕ) (hk : k≤K) :
    whole ds.reverse k=field (steps.foldl (fun acc cs => fullStep cs acc) [1]) k <<< base k := by
  have start (j : ℕ) (_ : j≤K) : whole [] j=field [1] j <<< base j := by
    cases j with
    | zero => simp [whole,field,at0]
    | succ j => simp [whole,field]
  simpa only [List.append_nil] using chain_raw K base ds steps start ok k hk

theorem final_bit (K : ℕ) (base : ℕ → ℕ) (at0 : base 0=0) (ds : List ℕ) (steps : List Shape)
    (ok : compatible K base 1 ds steps=true) (guard : ℕ)
    (valid : validChain [(guard,0)] steps=true) {k i : ℕ} (hk : k≤K)
    (present : k<(terminal [(guard,0)] steps).length)
    (width : i<(slot (terminal [(guard,0)] steps) k).1) :
    (whole ds.reverse k).testBit (base k+i) = (field (finalRow steps) k).testBit i := by
  rw [all_raw K base at0 ds steps ok k hk,Nat.testBit_shiftLeft,
    Nat.add_sub_cancel_left,decide_eq_true (Nat.le_add_right _ _),Bool.true_and]
  exact (output_bits guard steps valid present width).symm

end PrimeFourthWindows

namespace PrimeFourthWindows
open PrimeFourthChunks PrimeFourthWide PrimeFourthRows PrimeFourthBand Finset
open scoped Classical

def marked (b : ℕ) (steps : List Shape) (base : ℕ → ℕ) (r : ℕ) : ℕ :=
  let out:=finalRow steps
  ((field out (r-97) <<< base (r-97)) ||| (field out (r-81) <<< base (r-81)) |||
    (field out (r-145) <<< (base (r-145)+2))) &&& ((1 <<< b)-1)

theorem shifted_bit (K : ℕ) (base : ℕ → ℕ) (at0 : base 0=0) (ds : List ℕ) (steps : List Shape)
    (ok : compatible K base 1 ds steps=true) (guard : ℕ)
    (valid : validChain [(guard,0)] steps=true) {k q b h : ℕ} (hk : k≤K)
    (present : k<(terminal [(guard,0)] steps).length)
    (cap : b ≤ base k+h+(slot (terminal [(guard,0)] steps) k).1) (lo : q<b) :
    ((whole ds.reverse k) <<< h).testBit q =
      (field (finalRow steps) k <<< (base k+h)).testBit q := by
  rw [all_raw K base at0 ds steps ok k hk]
  have join (x : ℕ) : (x <<< base k) <<< h=x <<< (base k+h) := by
    simp only [Nat.shiftLeft_eq,pow_add,mul_assoc]
  rw [join,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
  by_cases enough : base k+h≤q
  · simp only [decide_eq_true enough,Bool.true_and]
    exact (output_bits guard steps valid present (by omega)).symm
  · simp [enough]

def ready (K guard b r : ℕ) (base : ℕ → ℕ) (steps : List Shape) : Bool :=
  [(r-97,0),(r-81,0),(r-145,2)].all fun (k,h) =>
    decide (k≤K ∧ k<(terminal [(guard,0)] steps).length ∧
      b≤base k+h+(slot (terminal [(guard,0)] steps) k).1)

theorem bit_matches (K guard b r : ℕ) (base : ℕ → ℕ) (at0 : base 0=0)
    (ds : List ℕ) (same : weights=ds.reverse) (steps : List Shape)
    (check : compatible K base 1 ds steps=true) (valid : validChain [(guard,0)] steps=true)
    (wanted : ready K guard b r base steps=true)
    (q : ℕ) (hq : q<b) (hr : 145≤r ∧ r≤152) (lim : 240*q+r≤340250525752) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔ (marked b steps base r).testBit q=true := by
  have conv (k h : ℕ) (mem : (k,h)∈[(r-97,0),(r-81,0),(r-145,2)]) :
      ((whole ds.reverse k) <<< h).testBit q=(field (finalRow steps) k <<< (base k+h)).testBit q := by
    obtain ⟨yes,present,cap⟩ := of_decide_eq_true (List.all_eq_true.mp wanted _ mem)
    exact shifted_bit K base at0 ds steps check guard valid yes present cap hq
  have a := conv (r-97) 0 (by simp)
  have c := conv (r-81) 0 (by simp)
  have d := conv (r-145) 2 (by simp)
  simp only [Nat.shiftLeft_zero,Nat.add_zero] at a c
  have row (k i : ℕ) (le : i≤340250525752/240) :
      (rows (340250525752/240) primes k).testBit i=(whole ds.reverse k).testBit i := calc
    _ = _ := row_reverse _ k i le
    _ = (whole weights k).testBit i := rows_whole _ _ k i le
    _ = _ := congrArg (fun l => (whole l k).testBit i) same
  rw [special_rows _ _ hr lim,row _ _ (by omega),row _ _ (by omega),row _ _ (by omega)]
  rw [marked,Nat.testBit_and,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.testBit_two_pow_sub_one,
    decide_eq_true hq,Bool.and_true,Nat.testBit_or,Nat.testBit_or,←a,←c,←d,Nat.testBit_shiftLeft]
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  simp only [or_assoc]

theorem counted_below (K guard b r : ℕ) (base : ℕ → ℕ) (at0 : base 0=0)
    (ds : List ℕ) (same : weights=ds.reverse) (steps : List Shape)
    (check : compatible K base 1 ds steps=true) (valid : validChain [(guard,0)] steps=true)
    (wanted : ready K guard b r base steps=true) (hr : 145≤r ∧ r≤152)
    (maxb : 240*b+r≤340250525752) :
    ((range b).filter (fun q => ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card=
    b-ones b (marked b steps base r) := by
  let z:=marked b steps base r
  have fit : z<2^b := by
    dsimp [z,marked]
    rw [Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have number : ((range b).filter (fun q => OMA.S_oeis_a121571.Rep (240*q+r))).card=z.bitIndices.length := by
    rw [←List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n:=z))]
    apply congrArg Finset.card
    ext i
    rw [mem_filter,mem_range,List.mem_toFinset,Nat.mem_bitIndices]
    by_cases lo : i<b
    · simpa only [lo,true_and] using bit_matches K guard b r base at0 ds same steps check valid wanted i lo hr (by omega)
    · simp only [lo,false_and,false_iff, Bool.not_eq_true]
      dsimp only [z,marked]
      rw [Nat.testBit_and,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.testBit_two_pow_sub_one]
      simp [lo]
  have cnt := (range b).card_filter_add_card_filter_not (fun q => OMA.S_oeis_a121571.Rep (240*q+r))
  rw [card_range,number,←ones_eq b z fit (by omega)] at cnt
  change _=b-ones b z
  omega

end PrimeFourthWindows

namespace PrimeFourthWindows
open PrimeFourthWide

def capWord (x c : ℕ) : ℕ := if x >>> c=0 then x else x % (1 <<< c)

theorem capWord_eq (x c : ℕ) : capWord x c=trim x c := by
  simp only [capWord,trim,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]

def unionWord (a b : ℕ) : ℕ := if a=0 then b else if b=0 then a else a ||| b

theorem unionWord_eq (a b : ℕ) : unionWord a b=a ||| b := by
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp [unionWord,ha,hb]

def cellWord (c d a b : ℕ) : ℕ :=
  if c=0 then 0 else if c≤d || b=0 then capWord a c else
    unionWord (capWord a c) ((capWord b (c-d)) <<< d)

theorem cellWord_eq (c d a b : ℕ) : cellWord c d a b=value c d a b := by
  by_cases z : c=0
  · simp [cellWord,value,z]
  by_cases large : c≤d
  · simp [cellWord,value,z,large,capWord_eq]
  by_cases empty : b=0
  · simp [cellWord,value,z,large,empty,capWord_eq,trim]
  · simp [cellWord,value,z,large,empty,capWord_eq,unionWord_eq]

def cellsWord : Shape → List ℕ → ℕ → List ℕ
  | [],_,_ => []
  | (c,d)::cs,old,lower =>
    cellWord c d (old.headD 0) lower :: cellsWord cs old.tail (old.headD 0)

theorem cellsWord_eq (cs : Shape) (old : List ℕ) (lower : ℕ) :
    cellsWord cs old lower=applyCells cs old lower := by
  induction cs generalizing lower old with
  | nil => rfl
  | cons a as ih => simp [cellsWord,applyCells,cellWord_eq,ih]

def fastRow (steps : List Shape) := steps.foldl (fun old cs => cellsWord cs old 0) [1]

theorem fastRow_eq (steps : List Shape) : fastRow steps=finalRow steps := by
  simp [fastRow,finalRow,cellsWord_eq]

def fastMarked (b : ℕ) (steps : List Shape) (base : ℕ → ℕ) (r : ℕ) : ℕ :=
  let out:=fastRow steps
  capWord (unionWord (unionWord (field out (r-97) <<< base (r-97))
    (field out (r-81) <<< base (r-81))) (field out (r-145) <<< (base (r-145)+2))) b

theorem cap_mask (x b : ℕ) : capWord x b=x &&& ((1 <<< b)-1) := by
  rw [capWord, Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]
  split
  next small =>
    rw [Nat.mod_eq_of_lt]
    rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff] at small
    rcases small with h|h
    · exact False.elim (absurd h (Nat.two_pow_pos _).ne')
    · exact h
  next _ => rfl

theorem fastMarked_eq (b : ℕ) (ss : List Shape) (base : ℕ → ℕ) (r : ℕ) :
    fastMarked b ss base r=marked b ss base r := by
  simp only [fastMarked,marked,fastRow_eq,unionWord_eq,cap_mask]
end PrimeFourthWindows

namespace PrimeFourthWindows

theorem linkRules (K : ℕ) (base : ℕ → ℕ) (ds es : List ℕ) (xs ys : List Shape) (old : Shape)
    (a : compatible K base old.length ds xs=true)
    (b : validChain old xs=true)
    (rest : compatible K base (terminal old xs).length es ys=true ∧ validChain (terminal old xs) ys=true) :
    compatible K base old.length (ds++es) (xs++ys)=true ∧ validChain old (xs++ys)=true := by
  induction ds generalizing old xs with
  | nil =>
    cases xs with
    | nil => exact rest
    | cons _ _ => simp [compatible] at a
  | cons d ds ih =>
    cases xs with
    | nil => simp [compatible] at a
    | cons x xs =>
      obtain ⟨first,cs⟩ := Bool.and_eq_true_iff.mp a
      obtain ⟨safe1,safe2⟩ := Bool.and_eq_true_iff.mp b
      obtain ⟨cc,ss⟩ := ih xs x cs safe2 rest
      exact ⟨Bool.and_eq_true_iff.mpr ⟨first,cc⟩,Bool.and_eq_true_iff.mpr ⟨safe1,ss⟩⟩

end PrimeFourthWindows

namespace FullCountInput
open PrimeFourthBand PrimeFourthWindows
def inputs : List ℕ := [10, 61, 119, 348, 543, 1166, 2947, 3848, 7809, 11774, 14245, 20332, 32877, 50489, 57691, 83963, 105882, 118326, 162292, 197743, 261426, 368872, 433585, 468962, 546165, 588159, 679364, 1083936, 1227083, 1467814, 1555421, 2053685, 2166190, 2531555, 2941299, 3240818, 3732271, 4277607, 4472013, 5545264, 5781200, 6275577, 6534330, 8258831, 10304056, 11063491, 11458577, 12280398, 13595036, 14055844, 16538025, 18176960, 19934794, 21817143, 22473252, 24530581, 25978498, 26726033, 30708545, 37011975, 38978966, 39991354, 42075163, 50015053, 53741324, 60409697, 61814515, 64697512, 69209634, 75588028, 80653661, 85969737, 89656928, 95408521, 103502487, 107737340, 116595554, 128423603, 130893217, 143779788, 146467188, 154755766, 160473625, 169345680, 181741270, 188188231, 191475284, 198178383, 219346552, 234371394, 242166869, 258339575, 266723142, 279679019, 307000902, 311742141, 356925699, 373025107, 401060175, 418622279, 436754938, 442928057, 461840496, 494699149, 515237580, 536408990, 543609010, 565644440, 588343089, 603850478, 611718133, 660550758, 703429984, 712250315, 730139562, 757602647, 785833279, 795416501, 854769496, 875272801, 906716613, 949950439, 1006145595, 1052867449, 1113536148, 1163928766, 1202831123, 1242700611, 1269825410, 1325404700, 1368271485, 1397421386]
theorem same : weights=inputs.reverse := by
  apply (congrArg (fun ps : List ℕ => ps.reverse.map (fun p => p^4/240)) primes_explicit).trans
  decide +kernel
end FullCountInput

namespace PrimeFourthUniversal
open Finset PrimeFourthRows PrimeFourthCover PrimeFourthBand PrimeFourthWindows PrimeFourthChunks
def offsets : List ℕ := [0,16,81,97,625,641,706,722]

def options (r : ℕ) : List (ℕ×ℕ) := (List.range 76).flatMap fun k =>
  (offsets.filter fun e => (e+k)%240=r).map fun e => (k,(e+k)/240)

theorem options_mem {r k h : ℕ} : (k,h)∈options r ↔
    k≤75 ∧ ∃ e∈offsets, (e+k)%240=r ∧ (e+k)/240=h := by
  simp only [options,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter,
    decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨i,lo,e,⟨off,eq⟩,rfl,e2⟩
    exact ⟨by omega,e,off,eq,e2⟩
  · rintro ⟨lo,e,off,eq,hh⟩
    exact ⟨k,by omega,e,⟨off,eq⟩,rfl,hh⟩

private theorem offset_table : early.powerset.image (fun E => ∑ p∈E,p^4)=offsets.toFinset := by decide +kernel

theorem option_rows {r q : ℕ} (small : r<240) (lim : 240*q+r≤340250525752) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔
      ∃ k h, (k,h)∈options r ∧ h≤q ∧ (rows (340250525752/240) primes k).testBit (q-h)=true := by
  rw [rep_iff_rows lim]
  constructor
  · rintro ⟨E,sub,k,u,low,_,bit,eq⟩
    let e:=∑ p∈E,p^4
    have member : e∈offsets.toFinset := offset_table ▸ mem_image_of_mem _ (mem_powerset.mpr sub)
    change 240*q+r=e+240*u+k at eq
    refine ⟨k,(e+k)/240,options_mem.mpr ⟨low,e,List.mem_toFinset.mp member,by omega,rfl⟩,by omega,?_⟩
    rwa [show q-(e+k)/240=u by omega]
  · rintro ⟨k,h,known,lo,bit⟩
    obtain ⟨cap,e,mem,rem,div⟩ := options_mem.mp known
    have member : e∈early.powerset.image (fun E => ∑ p∈E,p^4) := offset_table ▸ List.mem_toFinset.mpr mem
    obtain ⟨E,sel,weight⟩ := mem_image.mp member
    exact ⟨E,mem_powerset.mp sel,k,q-h,cap,by omega,bit,by omega⟩

theorem option_whole {r q : ℕ} (small : r<240) (lim : 240*q+r≤340250525752) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔
      ∃ k h, (k,h)∈options r ∧ h≤q ∧ (whole weights k).testBit (q-h)=true := by
  rw [option_rows small lim]
  constructor <;> rintro ⟨k,h,mem,cut,bit⟩ <;> refine ⟨k,h,mem,cut,?_⟩
  · rwa [row_reverse _ _ _ (by omega),rows_whole _ _ _ _ (by omega)] at bit
  · rwa [row_reverse _ _ _ (by omega),rows_whole _ _ _ _ (by omega)]

theorem from_reach {r q k h : ℕ} (small : r<240) (lim : 240*q+r≤340250525752)
    (opt : (k,h)∈options r) (hi : h≤q) (reach : Reach k (q-h)) :
    OMA.S_oeis_a121571.Rep (240*q+r) := by
  exact (option_rows small lim).mpr ⟨k,h,opt,hi,(row_spec _ _ (sort_nodup _ _) _ _ (by omega)).mpr reach⟩
end PrimeFourthUniversal

namespace PrimeFourthUniversal
open Finset PrimeFourthBand PrimeFourthWindows PrimeFourthWide PrimeFourthChunks
open scoped Classical

def solo (r k h b K : ℕ) (base : ℕ → ℕ) := (options r).all fun (j,s) =>
  decide (j≤K ∧ ((j,s)=(k,h) ∨ b≤base j+s))

def answerWord (ss : List Shape) (k w : ℕ) := capWord (field (fastRow ss) k) w

theorem exclusive {r k h b K : ℕ} (base : ℕ → ℕ) (at0 : base 0=0)
    (ds : List ℕ) (same : weights=ds.reverse) (ss : List Shape)
    (match_ : compatible K base 1 ds ss=true) (guard : ℕ) (safe : validChain [(guard,0)] ss=true)
    (optionsOK : solo r k h b K base=true) (target : (k,h)∈options r)
    (inRange : k<(terminal [(guard,0)] ss).length)
    (cap : b≤base k+h+(slot (terminal [(guard,0)] ss) k).1)
    (small : r<240) (lim : 240*b+r≤340250525752) (q : ℕ) (within : q<b) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔
      base k+h≤q ∧ (answerWord ss k (b-(base k+h))).testBit (q-(base k+h))=true := by
  have rule (j s : ℕ) (opt : (j,s)∈options r) :
      j≤K ∧ ((j,s)=(k,h) ∨ b≤base j+s) :=
    of_decide_eq_true (List.all_eq_true.mp optionsOK (j,s) opt)
  have raw (j s : ℕ) (hk : j≤K) (hs : s≤q) (hit : (whole weights j).testBit (q-s)=true) :
      base j+s≤q := by
    rw [same,all_raw K base at0 ds ss match_ _ hk,Nat.testBit_shiftLeft] at hit
    obtain ⟨lo,_⟩ := Bool.and_eq_true_iff.mp hit
    have := of_decide_eq_true lo
    omega
  have transfer (enough : base k+h≤q) : (whole weights k).testBit (q-h)=
      (answerWord ss k (b-(base k+h))).testBit (q-(base k+h)) := by
    rw [answerWord,fastRow_eq,capWord_eq,trim_bit,decide_eq_true (by omega),Bool.true_and,same]
    rw [show q-h=base k+(q-(base k+h)) by omega]
    exact final_bit K base at0 ds ss match_ guard safe (rule k h target).1 inRange (by omega)
  rw [option_whole small (by omega)]
  constructor
  · rintro ⟨j,s,opt,hs,bit⟩
    have covered := raw j s (rule j s opt).1 hs bit
    rcases (rule j s opt).2 with eq|impossible
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨covered,(transfer covered).symm.trans bit⟩
    · omega
  · rintro ⟨enough,bit⟩
    exact ⟨k,h,target,by omega,(transfer enough).trans bit⟩

theorem count_word {P : ℕ → Prop} (b l word : ℕ) (size : word<2^(b-l)) (bound : b-l<4294967295)
    (same : ∀ q < b, P q ↔ l≤q ∧ word.testBit (q-l)=true) :
    ((range b).filter (fun q => ¬P q)).card=b-ones (b-l) word := by
  have count : ((range b).filter P).card=word.bitIndices.toFinset.card := by
    apply card_bij (fun q _ => q-l)
    · intro q h
      obtain ⟨qb,p⟩ := mem_filter.mp h
      exact List.mem_toFinset.mpr (Nat.mem_bitIndices.mpr ((same q (mem_range.mp qb)).mp p).2)
    · intro i hi j hj eq
      have a := ((same i (mem_range.mp (mem_filter.mp hi).1)).mp (mem_filter.mp hi).2).1
      have c := ((same j (mem_range.mp (mem_filter.mp hj).1)).mp (mem_filter.mp hj).2).1
      omega
    · intro i hi
      have bit := Nat.mem_bitIndices.mp (List.mem_toFinset.mp hi)
      have small : i<b-l := by
        by_contra! no
        have upper : word<2^i := size.trans_le (Nat.pow_le_pow_right (by decide) no)
        simp [Nat.testBit_lt_two_pow upper] at bit
      refine ⟨l+i,mem_filter.mpr ⟨mem_range.mpr (by omega),(same _ (by omega)).mpr ⟨by omega,?_⟩⟩,by omega⟩
      simpa using bit
  rw [List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n:=word)),←ones_eq _ _ size bound] at count
  have sum := (range b).card_filter_add_card_filter_not P
  rw [count,card_range] at sum
  omega
end PrimeFourthUniversal

namespace PrimeFourthUniversal
open Finset PrimeFourthBand PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
open scoped Classical

theorem bounded_count {r b k h K : ℕ} (base : ℕ → ℕ) (at0 : base 0=0) (ss : List Shape)
    (guard : ℕ) (aligned : compatible K base 1 inputs ss=true) (safe : validChain [(guard,0)] ss=true)
    (sel : solo r k h (b+h) K base=true) (opt : (k,h)∈options r)
    (covered : k<(terminal [(guard,0)] ss).length ∧
      b+h≤base k+h+(slot (terminal [(guard,0)] ss) k).1)
    (rlo : 0<r) (small : r<240) (lim : 240*(b+h)+r≤340250525752)
    (above : ∀ q, b≤q → q≤1417710523 → Reach k q) :
    missed r = b+h-ones (b-base k) (answerWord ss k (b-base k)) := by
  have limited : ∀ q < b+h, OMA.S_oeis_a121571.Rep (240*q+r) ↔
      base k+h≤q ∧ (answerWord ss k (b+h-(base k+h))).testBit (q-(base k+h))=true := by
    intro q qb
    exact exclusive base at0 inputs same ss aligned guard safe sel opt covered.1 covered.2 small lim q qb
  have wordFits : answerWord ss k (b+h-(base k+h))<2^(b+h-(base k+h)) := by
    simp only [answerWord,cap_mask,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have tally := count_word (b+h) (base k+h) _ wordFits (by omega) limited
  have subset : ((range (340250525752/240+1)).filter (fun q => 240*q+r≤340250525752 ∧ 0<240*q+r ∧
        ¬OMA.S_oeis_a121571.Rep (240*q+r)))=
      ((range (b+h)).filter (fun q => ¬OMA.S_oeis_a121571.Rep (240*q+r))) := by
    ext q
    simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨_,max,_,no⟩
      refine ⟨?_,no⟩
      by_contra! out
      exact no (from_reach small max opt (by omega) (above (q-h) (by omega) (by omega)))
    · rintro ⟨low,no⟩
      exact ⟨by omega,by omega,by omega,no⟩
  rw [missed,subset,tally]
  rw [show b+h-(base k+h)=b-base k by omega]

end PrimeFourthUniversal


namespace PrimeFourthCover.Grow
open PrimeFourthChunks
abbrev Span := ℕ × ℕ
abbrev Table := List (List Span)
def row (s : Table) (k : ℕ) := s[k]?.getD []
def Valid (ds : List ℕ) (s : Table) := ∀ k b, b∈row s k → ∀ q, b.1≤q → q≤b.2 → (whole ds k).testBit q=true

def filled (q last : ℕ) : List Span → Bool
  | [] => decide (last<q)
  | (a,b)::ss => if a≤q ∧ q≤b then filled (b+1) last ss else filled q last ss

theorem filled_sound (P : ℕ → Prop) (bs : List Span) (known : ∀ b∈bs,∀ q,b.1≤q → q≤b.2 → P q)
    {first last : ℕ} (ok : filled first last bs=true) (q : ℕ) (lo : first≤q) (hi : q≤last) : P q := by
  induction bs generalizing first with
  | nil => have h := of_decide_eq_true ok; omega
  | cons b bs ih =>
    obtain ⟨u,v⟩ := b
    have tail := fun b hb => known b (List.mem_cons_of_mem _ hb)
    by_cases hit : u≤first ∧ first≤v
    · simp only [filled,if_pos hit] at ok
      by_cases inside : q≤v
      · exact known (u,v) List.mem_cons_self q (by exact hit.1.trans lo) inside
      · exact ih tail ok (by omega)
    · simp only [filled,if_neg hit] at ok
      exact ih tail ok lo

def shift (d : ℕ) (b : Span) : Span := (b.1+d,b.2+d)
def place (b : Span) : List Span → List Span
  | [] => [b]
  | a::xs => if b.1≤a.1 then b::a::xs else a::place b xs
def sortBand : List Span → List Span
  | [] => []
  | b::xs => place b (sortBand xs)
private theorem place_mem (a b : Span) (xs : List Span) : a∈place b xs ↔ a=b ∨ a∈xs := by
  induction xs with
  | nil => simp [place]
  | cons c xs ih => simp only [place];split <;> simp_all [or_left_comm]
private theorem sorted_mem (a : Span) (xs : List Span) : a∈sortBand xs ↔ a∈xs := by
  induction xs with
  | nil => simp [sortBand]
  | cons c xs ih => simp [sortBand,place_mem,ih]
def sources (d : ℕ) (s hints : Table) (k : ℕ) : List Span :=
  sortBand (row s k ++ (if k=0 then [] else (row s (k-1)).map (shift d)) ++ row hints k)

theorem source_sound (ds : List ℕ) (d k : ℕ) {s hints : Table} (old : Valid ds s) (extra : Valid (d::ds) hints)
    {b : Span} (mem : b∈sources d s hints k) {q : ℕ} (lo : b.1≤q) (hi : q≤b.2) :
    (whole (d::ds) k).testBit q=true := by
  simp only [sources,sorted_mem,List.mem_append] at mem
  rcases mem with (past|added)|hint
  · have h := old k b past q lo hi
    cases k <;> simp [whole,Nat.testBit_or,h]
  · cases k with
    | zero => simp at added
    | succ k =>
      simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one,List.mem_map] at added
      obtain ⟨a,inOld,rfl⟩ := added
      simp only [shift] at lo hi
      have before := old k a inOld (q-d) (by omega) (by omega)
      simp [whole,Nat.testBit_or,Nat.testBit_shiftLeft,before,show d≤q by omega]
  · exact extra k b hint q lo hi

def check (d : ℕ) (s hints next : Table) : Bool :=
  (List.range next.length).all fun k => (row next k).all fun b => filled b.1 b.2 (sources d s hints k)

theorem next_valid (ds : List ℕ) (d : ℕ) {s hints next : Table} (old : Valid ds s) (extra : Valid (d::ds) hints)
    (ok : check d s hints next=true) : Valid (d::ds) next := by
  intro k b mem q lo hi
  have inbounds : k<next.length := by
    by_contra! outside
    simp [row,List.getElem?_eq_none outside] at mem
  have test := List.all_eq_true.mp (List.all_eq_true.mp ok k (List.mem_range.mpr inbounds)) b mem
  apply filled_sound (fun i => (whole (d::ds) k).testBit i=true) _ _ test q lo hi
  intro z hz i l h
  exact source_sound ds d k old extra hz l h

theorem empty_valid (ds : List ℕ) : Valid ds [] := by simp [Valid,row]

theorem finish (s : Table) (done_ : Valid PrimeFourthBand.weights s) (k a b : ℕ)
    (mem : (a,b)∈row s k) (q : ℕ) (lo : a≤q) (hi : q≤b) (bound : q≤340250525752/240) : Reach k q := by
  apply (PrimeFourthRows.row_spec _ _ (Finset.sort_nodup _ _) _ _ bound).mp
  change (PrimeFourthRows.rows (340250525752/240) PrimeFourthRows.primes k).testBit q=true
  rw [PrimeFourthBand.row_reverse _ _ _ bound,PrimeFourthBand.rows_whole _ _ _ _ bound]
  exact done_ k (a,b) mem q lo hi

end PrimeFourthCover.Grow

namespace PrimeFourthCover.Grow
open Finset PrimeFourthWide PrimeFourthChunks
def bitsCheck (cap K : ℕ) (ds : List ℕ) (hints : Table) : Bool :=
  let tbl := tableWide cap K ds
  (List.range hints.length).all fun k => (row hints k).all fun b =>
    let mask := (1 <<< (b.2+1-b.1))-1
    decide (k≤K ∧ b.2<cap) && (((tbl[k]?.getD 0 >>> b.1) &&& mask)==mask)

private theorem mask_range {word lo len : ℕ}
    (check : (word >>> lo) &&& ((1 <<< len)-1)=((1 <<< len)-1)) {i : ℕ}
    (l : lo ≤ i) (h : i<lo+len) : word.testBit i=true := by
  have e := congrArg (fun x : ℕ => x.testBit (i-lo)) check
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.shiftLeft_eq,one_mul,
    Nat.testBit_two_pow_sub_one,show lo+(i-lo)=i by omega,decide_eq_true (show i-lo < len by omega),Bool.and_true] at e
  exact e

theorem bits_valid {cap K : ℕ} (cp : 0<cap) (ds : List ℕ) (hints : Table)
    (ok : bitsCheck cap K ds hints=true) : Valid ds hints := by
  intro k b mem q lo hi
  have bounds : k<hints.length := by
    by_contra! bad
    simp [row,List.getElem?_eq_none bad] at mem
  have pass := List.all_eq_true.mp (List.all_eq_true.mp ok k (List.mem_range.mpr bounds)) b mem
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨allow,capb⟩ := of_decide_eq_true left
  have hit := mask_range ((beq_iff_eq.mp right)) lo (by omega : q<b.1+(b.2+1-b.1))
  rw [table_correct cap K ds cp allow,segment_bit] at hit
  simpa only [zero_mul,zero_add] using (Bool.and_eq_true_iff.mp hit).2
def w40 : List ℕ := [5545264, 4472013, 4277607, 3732271, 3240818, 2941299, 2531555, 2166190, 2053685, 1555421, 1467814, 1227083, 1083936, 679364, 588159, 546165, 468962, 433585, 368872, 261426, 197743, 162292, 118326, 105882, 83963, 57691, 50489, 32877, 20332, 14245, 11774, 7809, 3848, 2947, 1166, 543, 348, 119, 61, 10]
def hints40 : Table := [[],[],[],[],[],[],[],[],[],[(3570396,3884464),(4125174,12705559)],[(2094317,17676433)],[(1796974,21426201)],[(1664574,24121802)],[(1625470,26421969)],[(1737921,28538910)],[(2020438,30315431)],[(2258117,31676497)],[(2625876,32918218)],[(3211149,34043492)],[(3819727,35266542)],[(4550860,35963094)],[(5247412,36694227)],[(6470462,37302805)],[(7595736,37888078)],[(8837457,38255837)],[(10198523,38493516)],[(11975044,38776033)],[(14091985,38888484)],[(16392152,38849380)],[(19087753,38716980)],[(22837521,38419637)],[(27808395,36388780),(36629490,36943558)],[],[],[],[],[],[],[],[],[]]
def hints40low : Table := [[],[],[],[],[],[],[],[],[],[(3570396,3884464),(4125174,12705559)],[(2094317,17676433)],[(1796974,21426201)],[(1664574,24121802)],[(1625470,26421969)],[(1737921,28538910)],[(2020438,30315431)],[(2258117,31676497)],[(2625876,32918218)],[(3211149,34043492)],[(3819727,35266542)],[(4550860,35963094)]]
def w40primes : List ℕ := [191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7]
private theorem w40_primes_eq : w40=w40primes.map (fun p : ℕ => p^4/240) := by decide +kernel
private theorem w40_prime_nd : w40primes.Nodup := by decide +kernel
private theorem w40_total : ∑ p∈w40primes.toFinset, p^4/240=40513954 := by decide +kernel
private theorem w40_card : w40primes.toFinset.card=40 := by decide +kernel
private theorem w40_whole_iff (k q : ℕ) (hq : q≤40513954) :
    (whole w40 k).testBit q=true ↔
      ∃ T⊆w40primes.toFinset, T.card=k ∧ ∑ p∈T, p^4/240=q := by
  rw [w40_primes_eq,←PrimeFourthBand.rows_whole 40513954 w40primes k q hq]
  exact PrimeFourthRows.row_spec 40513954 w40primes w40_prime_nd k q hq
private theorem w40_complement (k q : ℕ) (hk : k≤40) (hq : q≤40513954) :
    (whole w40 k).testBit q=(whole w40 (40-k)).testBit (40513954-q) := by
  apply Bool.eq_iff_iff.mpr
  rw [w40_whole_iff k q hq,w40_whole_iff (40-k) (40513954-q) (by omega)]
  constructor
  · rintro ⟨T,sub,hcard,hsum⟩
    refine ⟨w40primes.toFinset\T,Finset.sdiff_subset,?_,?_⟩
    · rw [Finset.card_sdiff_of_subset sub,w40_card,hcard]
    · have e := Finset.sum_sdiff sub (f:=fun p : ℕ => p^4/240)
      rw [w40_total,hsum] at e
      omega
  · rintro ⟨T,sub,hcard,hsum⟩
    refine ⟨w40primes.toFinset\T,Finset.sdiff_subset,?_,?_⟩
    · rw [Finset.card_sdiff_of_subset sub,w40_card,hcard]
      omega
    · have e := Finset.sum_sdiff sub (f:=fun p : ℕ => p^4/240)
      rw [w40_total,hsum] at e
      omega
set_option maxRecDepth 24000 in
set_option maxHeartbeats 10000000 in
def verified40 : bitsCheck 35963095 20 w40 hints40low=true := by decide +kernel
end PrimeFourthCover.Grow

namespace PrimeFourthCover.Grow
open Finset PrimeFourthRows PrimeFourthChunks PrimeFourthBand PrimeFourthWide
def entries (s : Table) : List (ℕ×Span) := (List.range s.length).flatMap fun k => (row s k).map fun b => (k,b)
theorem has_entry {s : Table} {k : ℕ} {b : Span} (mem : b∈row s k) : (k,b)∈entries s := by
  have bounds : k<s.length := by
    by_contra! no
    simp [row,List.getElem?_eq_none no] at mem
  exact List.mem_flatMap.mpr ⟨k,List.mem_range.mpr bounds,List.mem_map.mpr ⟨b,mem,rfl⟩⟩
theorem known40 : Valid w40 hints40 := by
  intro k b mem q lo hi
  have ent := has_entry mem
  have list_ : entries hints40=[(9,(3570396,3884464)),(9,(4125174,12705559)),(10,(2094317,17676433)),(11,(1796974,21426201)),(12,(1664574,24121802)),(13,(1625470,26421969)),(14,(1737921,28538910)),(15,(2020438,30315431)),(16,(2258117,31676497)),(17,(2625876,32918218)),(18,(3211149,34043492)),(19,(3819727,35266542)),(20,(4550860,35963094)),(21,(5247412,36694227)),(22,(6470462,37302805)),(23,(7595736,37888078)),(24,(8837457,38255837)),(25,(10198523,38493516)),(26,(11975044,38776033)),(27,(14091985,38888484)),(28,(16392152,38849380)),(29,(19087753,38716980)),(30,(22837521,38419637)),(31,(27808395,36388780)),(31,(36629490,36943558))] := by decide +kernel
  rw [list_] at ent
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ent
  rcases ent with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact bits_valid (by decide) w40 hints40low verified40 9 (3570396,3884464) (by decide) q lo hi
  · exact bits_valid (by decide) w40 hints40low verified40 9 (4125174,12705559) (by decide) q lo hi
  · exact bits_valid (by decide) w40 hints40low verified40 10 (2094317,17676433) (by decide) q lo hi
  · exact bits_valid (by decide) w40 hints40low verified40 11 (1796974,21426201) (by decide) q lo hi
  · exact bits_valid (by decide) w40 hints40low verified40 12 (1664574,24121802) (by decide) q lo hi
  · exact bits_valid (by decide) w40 hints40low verified40 13 (1625470,26421969) (by decide) q lo hi
  · exact bits_valid (by decide) w40 hints40low verified40 14 (1737921,28538910) (by decide) q lo hi
  · exact bits_valid (by decide) w40 hints40low verified40 15 (2020438,30315431) (by decide) q lo hi
  · exact bits_valid (by decide) w40 hints40low verified40 16 (2258117,31676497) (by decide) q lo hi
  · exact bits_valid (by decide) w40 hints40low verified40 17 (2625876,32918218) (by decide) q lo hi
  · exact bits_valid (by decide) w40 hints40low verified40 18 (3211149,34043492) (by decide) q lo hi
  · exact bits_valid (by decide) w40 hints40low verified40 19 (3819727,35266542) (by decide) q lo hi
  · exact bits_valid (by decide) w40 hints40low verified40 20 (4550860,35963094) (by decide) q lo hi
  · have hlow := bits_valid (by decide) w40 hints40low verified40 19 (3819727,35266542) (by decide) (40513954-q) (by omega) (by omega)
    have hcomp := w40_complement 21 q (by omega) (by omega)
    rw [show 40-21=19 by decide] at hcomp
    rw [hcomp]
    exact hlow
  · have hlow := bits_valid (by decide) w40 hints40low verified40 18 (3211149,34043492) (by decide) (40513954-q) (by omega) (by omega)
    have hcomp := w40_complement 22 q (by omega) (by omega)
    rw [show 40-22=18 by decide] at hcomp
    rw [hcomp]
    exact hlow
  · have hlow := bits_valid (by decide) w40 hints40low verified40 17 (2625876,32918218) (by decide) (40513954-q) (by omega) (by omega)
    have hcomp := w40_complement 23 q (by omega) (by omega)
    rw [show 40-23=17 by decide] at hcomp
    rw [hcomp]
    exact hlow
  · have hlow := bits_valid (by decide) w40 hints40low verified40 16 (2258117,31676497) (by decide) (40513954-q) (by omega) (by omega)
    have hcomp := w40_complement 24 q (by omega) (by omega)
    rw [show 40-24=16 by decide] at hcomp
    rw [hcomp]
    exact hlow
  · have hlow := bits_valid (by decide) w40 hints40low verified40 15 (2020438,30315431) (by decide) (40513954-q) (by omega) (by omega)
    have hcomp := w40_complement 25 q (by omega) (by omega)
    rw [show 40-25=15 by decide] at hcomp
    rw [hcomp]
    exact hlow
  · have hlow := bits_valid (by decide) w40 hints40low verified40 14 (1737921,28538910) (by decide) (40513954-q) (by omega) (by omega)
    have hcomp := w40_complement 26 q (by omega) (by omega)
    rw [show 40-26=14 by decide] at hcomp
    rw [hcomp]
    exact hlow
  · have hlow := bits_valid (by decide) w40 hints40low verified40 13 (1625470,26421969) (by decide) (40513954-q) (by omega) (by omega)
    have hcomp := w40_complement 27 q (by omega) (by omega)
    rw [show 40-27=13 by decide] at hcomp
    rw [hcomp]
    exact hlow
  · have hlow := bits_valid (by decide) w40 hints40low verified40 12 (1664574,24121802) (by decide) (40513954-q) (by omega) (by omega)
    have hcomp := w40_complement 28 q (by omega) (by omega)
    rw [show 40-28=12 by decide] at hcomp
    rw [hcomp]
    exact hlow
  · have hlow := bits_valid (by decide) w40 hints40low verified40 11 (1796974,21426201) (by decide) (40513954-q) (by omega) (by omega)
    have hcomp := w40_complement 29 q (by omega) (by omega)
    rw [show 40-29=11 by decide] at hcomp
    rw [hcomp]
    exact hlow
  · have hlow := bits_valid (by decide) w40 hints40low verified40 10 (2094317,17676433) (by decide) (40513954-q) (by omega) (by omega)
    have hcomp := w40_complement 30 q (by omega) (by omega)
    rw [show 40-30=10 by decide] at hcomp
    rw [hcomp]
    exact hlow
  · have hlow := bits_valid (by decide) w40 hints40low verified40 9 (4125174,12705559) (by decide) (40513954-q) (by omega) (by omega)
    have hcomp := w40_complement 31 q (by omega) (by omega)
    rw [show 40-31=9 by decide] at hcomp
    rw [hcomp]
    exact hlow
  · have hlow := bits_valid (by decide) w40 hints40low verified40 9 (3570396,3884464) (by decide) (40513954-q) (by omega) (by omega)
    have hcomp := w40_complement 31 q (by omega) (by omega)
    rw [show 40-31=9 by decide] at hcomp
    rw [hcomp]
    exact hlow
theorem whole_of_set (ps : List ℕ) (nd : ps.Nodup) (k q : ℕ)
    (known : ∃ T ⊆ ps.toFinset, T.card=k ∧ ∑ p∈T, PrimeFourthCover.W p=q) :
    (whole (ps.map (fun p => p^4/240)) k).testBit q=true := by
  rw [←rows_whole q ps k q le_rfl]
  exact (row_spec q ps nd k q le_rfl).mpr known
def h52 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(142836280,158859719)]]
def w52 : List ℕ := [18176960, 16538025, 14055844, 13595036, 12280398, 11458577, 11063491, 10304056, 8258831, 6534330, 6275577, 5781200, 5545264, 4472013, 4277607, 3732271, 3240818, 2941299, 2531555, 2166190, 2053685, 1555421, 1467814, 1227083, 1083936, 679364, 588159, 546165, 468962, 433585, 368872, 261426, 197743, 162292, 118326, 105882, 83963, 57691, 50489, 32877, 20332, 14245, 11774, 7809, 3848, 2947, 1166, 543, 348, 119, 61, 10]
theorem known52 : Valid w52 h52 := by
  intro k b mem q lo hi
  have ent := has_entry mem
  have list_ : entries h52=[(8,15976560,31999999),(44,142836280,158859719)] := by decide +kernel
  rw [list_] at ent
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ent
  have ds : w52=PrimeFourthCover.seedPrimes.map (fun t => t^4/240) := by decide +kernel
  rw [ds]
  rcases ent with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · apply whole_of_set _ (by decide +kernel)
    exact PrimeFourthCover.seed_reach q lo hi
  · apply whole_of_set _ (by decide +kernel)
    exact PrimeFourthCover.seed_complement q lo hi
def w64 : List ℕ := [50015053, 42075163, 39991354, 38978966, 37011975, 30708545, 26726033, 25978498, 24530581, 22473252, 21817143, 19934794, 18176960, 16538025, 14055844, 13595036, 12280398, 11458577, 11063491, 10304056, 8258831, 6534330, 6275577, 5781200, 5545264, 4472013, 4277607, 3732271, 3240818, 2941299, 2531555, 2166190, 2053685, 1555421, 1467814, 1227083, 1083936, 679364, 588159, 546165, 468962, 433585, 368872, 261426, 197743, 162292, 118326, 105882, 83963, 57691, 50489, 32877, 20332, 14245, 11774, 7809, 3848, 2947, 1166, 543, 348, 119, 61, 10]
def w80 : List ℕ := [143779788, 130893217, 128423603, 116595554, 107737340, 103502487, 95408521, 89656928, 85969737, 80653661, 75588028, 69209634, 64697512, 61814515, 60409697, 53741324, 50015053, 42075163, 39991354, 38978966, 37011975, 30708545, 26726033, 25978498, 24530581, 22473252, 21817143, 19934794, 18176960, 16538025, 14055844, 13595036, 12280398, 11458577, 11063491, 10304056, 8258831, 6534330, 6275577, 5781200, 5545264, 4472013, 4277607, 3732271, 3240818, 2941299, 2531555, 2166190, 2053685, 1555421, 1467814, 1227083, 1083936, 679364, 588159, 546165, 468962, 433585, 368872, 261426, 197743, 162292, 118326, 105882, 83963, 57691, 50489, 32877, 20332, 14245, 11774, 7809, 3848, 2947, 1166, 543, 348, 119, 61, 10]
end PrimeFourthCover.Grow

namespace PrimeFourthCover.Grow
abbrev band40 := hints40
def band41 : Table := [[],[],[],[],[],[],[],[],[],[(3570396,3884464),(4125174,12705559)],[(2094317,18486759)],[(1796974,23457633)],[(1664574,27207401)],[(1625470,29903002)],[(1737921,32203169)],[(2020438,34320110)],[(2258117,36096631)],[(2625876,37457697)],[(3211149,38699418)],[(3819727,39824692)],[(4550860,41047742)],[(5247412,41744294)],[(6470462,42475427)],[(7595736,43084005)],[(8837457,43669278)],[(10198523,44037037)],[(11975044,44274716)],[(14091985,44557233)],[(16392152,44669684)],[(19087753,44630580)],[(22837521,44498180)],[(27808395,44200837)],[(33589595,42169980),(42410690,42724758)]]
def w41 := 5781200::w40
set_option maxRecDepth 14000 in
private def test41 : check 5781200 band40 [] band41=true := by decide +kernel
theorem good41 : Valid w41 band41 := next_valid _ _ known40 (empty_valid _) test41
def band42 : Table := [[],[],[],[],[],[],[],[],[],[(3570396,3884464),(4125174,12705559)],[(2094317,18981136)],[(1796974,24762336)],[(1664574,29733210)],[(1625470,33482978)],[(1737921,36178579)],[(2020438,38478746)],[(2258117,40595687)],[(2625876,42372208)],[(3211149,43733274)],[(3819727,44974995)],[(4550860,46100269)],[(5247412,47323319)],[(6470462,48019871)],[(7595736,48751004)],[(8837457,49359582)],[(10198523,49944855)],[(11975044,50312614)],[(14091985,50550293)],[(16392152,50832810)],[(19087753,50945261)],[(22837521,50906157)],[(27808395,50773757)],[(33589595,50476414)],[(39865172,48445557),(48686267,49000335)]]
def w42 := 6275577::w41
set_option maxRecDepth 14000 in
private def test42 : check 6275577 band41 [] band42=true := by decide +kernel
theorem good42 : Valid w42 band42 := next_valid _ _ good41 (empty_valid _) test42
def band43 : Table := [[],[],[],[],[],[],[],[],[],[(3570396,3884464),(4125174,12705559)],[(2094317,19239889)],[(1796974,25515466)],[(1664574,31296666)],[(1625470,36267540)],[(1737921,40017308)],[(2020438,42712909)],[(2258117,45013076)],[(2625876,47130017)],[(3211149,48906538)],[(3819727,50267604)],[(4550860,51509325)],[(5247412,52634599)],[(6470462,53857649)],[(7595736,54554201)],[(8837457,55285334)],[(10198523,55893912)],[(11975044,56479185)],[(14091985,56846944)],[(16392152,57084623)],[(19087753,57367140)],[(22837521,57479591)],[(27808395,57440487)],[(33589595,57308087)],[(39865172,57010744)],[(46399502,54979887),(55220597,55534665)]]
def w43 := 6534330::w42
set_option maxRecDepth 14000 in
private def test43 : check 6534330 band42 [] band43=true := by decide +kernel
theorem good43 : Valid w43 band43 := next_valid _ _ good42 (empty_valid _) test43
def band44 : Table := [[],[],[],[],[],[],[],[],[],[(3570396,3884464),(4125174,12705559)],[(2094317,20964390)],[(1796974,27498720)],[(1664574,33774297)],[(1625470,39555497)],[(1737921,44526371)],[(2020438,48276139)],[(2258117,50971740)],[(2625876,53271907)],[(3211149,55388848)],[(3819727,57165369)],[(4550860,58526435)],[(5247412,59768156)],[(6470462,60893430)],[(7595736,62116480)],[(8837457,62813032)],[(10198523,63544165)],[(11975044,64152743)],[(14091985,64738016)],[(16392152,65105775)],[(19087753,65343454)],[(22837521,65625971)],[(27808395,65738422)],[(33589595,65699318)],[(39865172,65566918)],[(46399502,65269575)],[(54658333,63238718),(63479428,63793496)]]
def w44 := 8258831::w43
set_option maxRecDepth 14000 in
private def test44 : check 8258831 band43 [] band44=true := by decide +kernel
theorem good44 : Valid w44 band44 := next_valid _ _ good43 (empty_valid _) test44
def band45 : Table := [[],[],[],[],[],[],[],[],[],[(3570396,3884464),(4125174,12705559)],[(2094317,23009615)],[(1796974,31268446)],[(1664574,37802776)],[(1625470,44078353)],[(1737921,49859553)],[(2020438,54830427)],[(2258117,58580195)],[(2625876,61275796)],[(3211149,63575963)],[(3819727,65692904)],[(4550860,67469425)],[(5247412,68830491)],[(6470462,70072212)],[(7595736,71197486)],[(8837457,72420536)],[(10198523,73117088)],[(11975044,73848221)],[(14091985,74456799)],[(16392152,75042072)],[(19087753,75409831)],[(22837521,75647510)],[(27808395,75930027)],[(33589595,76042478)],[(39865172,76003374)],[(46399502,75870974)],[(54658333,75573631)],[(64962389,73542774),(73783484,74097552)]]
def w45 := 10304056::w44
set_option maxRecDepth 14000 in
private def test45 : check 10304056 band44 [] band45=true := by decide +kernel
theorem good45 : Valid w45 band45 := next_valid _ _ good44 (empty_valid _) test45
def band46 : Table := [[],[],[],[],[],[],[],[],[],[(3570396,3884464),(4125174,12705559)],[(2094317,23769050)],[(1796974,34073106)],[(1664574,42331937)],[(1625470,48866267)],[(1737921,55141844)],[(2020438,60923044)],[(2258117,65893918)],[(2625876,69643686)],[(3211149,72339287)],[(3819727,74639454)],[(4550860,76756395)],[(5247412,78532916)],[(6470462,79893982)],[(7595736,81135703)],[(8837457,82260977)],[(10198523,83484027)],[(11975044,84180579)],[(14091985,84911712)],[(16392152,85520290)],[(19087753,86105563)],[(22837521,86473322)],[(27808395,86711001)],[(33589595,86993518)],[(39865172,87105969)],[(46399502,87066865)],[(54658333,86934465)],[(64962389,86637122)],[(76025880,84606265),(84846975,85161043)]]
def w46 := 11063491::w45
set_option maxRecDepth 14000 in
private def test46 : check 11063491 band45 [] band46=true := by decide +kernel
theorem good46 : Valid w46 band46 := next_valid _ _ good45 (empty_valid _) test46
def band47 : Table := [[],[],[],[],[],[],[],[],[],[(3570396,3884464),(4125174,12705559)],[(2094317,24164136)],[(1796974,35227627)],[(1664574,45531683)],[(1625470,53790514)],[(1737921,60324844)],[(2020438,66600421)],[(2258117,72381621)],[(2625876,77352495)],[(3211149,81102263)],[(3819727,83797864)],[(4550860,86098031)],[(5247412,88214972)],[(6470462,89991493)],[(7595736,91352559)],[(8837457,92594280)],[(10198523,93719554)],[(11975044,94942604)],[(14091985,95639156)],[(16392152,96370289)],[(19087753,96978867)],[(22837521,97564140)],[(27808395,97931899)],[(33589595,98169578)],[(39865172,98452095)],[(46399502,98564546)],[(54658333,98525442)],[(64962389,98393042)],[(76025880,98095699)],[(87484457,96064842),(96305552,96619620)]]
def w47 := 11458577::w46
set_option maxRecDepth 14000 in
private def test47 : check 11458577 band46 [] band47=true := by decide +kernel
theorem good47 : Valid w47 band47 := next_valid _ _ good46 (empty_valid _) test47
def band48 : Table := [[],[],[],[],[],[],[],[],[],[(3570396,3884464),(4125174,12705559)],[(2094317,24985957)],[(1796974,36444534)],[(1664574,47508025)],[(1625470,57812081)],[(1737921,66070912)],[(2020438,72605242)],[(2258117,78880819)],[(2625876,84662019)],[(3211149,89632893)],[(3819727,93382661)],[(4550860,96078262)],[(5247412,98378429)],[(6470462,100495370)],[(7595736,102271891)],[(8837457,103632957)],[(10198523,104874678)],[(11975044,105999952)],[(14091985,107223002)],[(16392152,107919554)],[(19087753,108650687)],[(22837521,109259265)],[(27808395,109844538)],[(33589595,110212297)],[(39865172,110449976)],[(46399502,110732493)],[(54658333,110844944)],[(64962389,110805840)],[(76025880,110673440)],[(87484457,110376097)],[(99764855,108345240),(108585950,108900018)]]
def w48 := 12280398::w47
set_option maxRecDepth 14000 in
private def test48 : check 12280398 band47 [] band48=true := by decide +kernel
theorem good48 : Valid w48 band48 := next_valid _ _ good47 (empty_valid _) test48
def band49 : Table := [[],[],[],[],[],[],[],[],[],[(3570396,3884464),(4125174,12705559)],[(2094317,26300595)],[(1796974,38580993)],[(1664574,50039570)],[(1625470,61103061)],[(1737921,71407117)],[(2020438,79665948)],[(2258117,86200278)],[(2625876,92475855)],[(3211149,98257055)],[(3819727,103227929)],[(4550860,106977697)],[(5247412,109673298)],[(6470462,111973465)],[(7595736,114090406)],[(8837457,115866927)],[(10198523,117227993)],[(11975044,118469714)],[(14091985,119594988)],[(16392152,120818038)],[(19087753,121514590)],[(22837521,122245723)],[(27808395,122854301)],[(33589595,123439574)],[(39865172,123807333)],[(46399502,124045012)],[(54658333,124327529)],[(64962389,124439980)],[(76025880,124400876)],[(87484457,124268476)],[(99764855,123971133)],[(113359891,121940276),(122180986,122495054)]]
def w49 := 13595036::w48
set_option maxRecDepth 14000 in
private def test49 : check 13595036 band48 [] band49=true := by decide +kernel
theorem good49 : Valid w49 band49 := next_valid _ _ good48 (empty_valid _) test49
def band50 : Table := [[],[],[],[],[],[],[],[],[],[(3570396,3884464),(4125174,12705559)],[(2094317,26761403)],[(1796974,40356439)],[(1664574,52636837)],[(1625470,64095414)],[(1737921,75158905)],[(2020438,85462961)],[(2258117,93721792)],[(2625876,100256122)],[(3211149,106531699)],[(3819727,112312899)],[(4550860,117283773)],[(5247412,121033541)],[(6470462,123729142)],[(7595736,126029309)],[(8837457,128146250)],[(10198523,129922771)],[(11975044,131283837)],[(14091985,132525558)],[(16392152,133650832)],[(19087753,134873882)],[(22837521,135570434)],[(27808395,136301567)],[(33589595,136910145)],[(39865172,137495418)],[(46399502,137863177)],[(54658333,138100856)],[(64962389,138383373)],[(76025880,138495824)],[(87484457,138456720)],[(99764855,138324320)],[(113359891,138026977)],[(127415735,135996120),(136236830,136550898)]]
def w50 := 14055844::w49
set_option maxRecDepth 14000 in
private def test50 : check 14055844 band49 [] band50=true := by decide +kernel
theorem good50 : Valid w50 band50 := next_valid _ _ good49 (empty_valid _) test50
def band51 : Table := [[],[],[],[],[],[],[],[],[],[(3570396,3884464),(4125174,12705559)],[(2094317,29243584)],[(1796974,43299428)],[(1664574,56894464)],[(1625470,69174862)],[(1737921,80633439)],[(2020438,91696930)],[(2258117,102000986)],[(2625876,110259817)],[(3211149,116794147)],[(3819727,123069724)],[(4550860,128850924)],[(5247412,133821798)],[(6470462,137571566)],[(7595736,140267167)],[(8837457,142567334)],[(10198523,144684275)],[(11975044,146460796)],[(14091985,147821862)],[(16392152,149063583)],[(19087753,150188857)],[(22837521,151411907)],[(27808395,152108459)],[(33589595,152839592)],[(39865172,153448170)],[(46399502,154033443)],[(54658333,154401202)],[(64962389,154638881)],[(76025880,154921398)],[(87484457,155033849)],[(99764855,154994745)],[(113359891,154862345)],[(127415735,154565002)],[(143953760,152534145),(152774855,153088923)]]
def w51 := 16538025::w50
set_option maxRecDepth 14000 in
private def test51 : check 16538025 band50 [] band51=true := by decide +kernel
theorem good51 : Valid w51 band51 := next_valid _ _ good50 (empty_valid _) test51
def band52 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559)],[(2094317,30882519)],[(1796974,47420544)],[(1664574,61476388)],[(1625470,75071424)],[(1737921,87351822)],[(2020438,98810399)],[(2258117,109873890)],[(2625876,120177946)],[(3211149,128436777)],[(3819727,134971107)],[(4550860,141246684)],[(5247412,147027884)],[(6470462,151998758)],[(7595736,155748526)],[(8837457,158444127)],[(10198523,160744294)],[(11975044,162861235)],[(14091985,164637756)],[(16392152,165998822)],[(19087753,167240543)],[(22837521,168365817)],[(27808395,169588867)],[(33589595,170285419)],[(39865172,171016552)],[(46399502,171625130)],[(54658333,172210403)],[(64962389,172578162)],[(76025880,172815841)],[(87484457,173098358)],[(99764855,173210809)],[(113359891,173171705)],[(127415735,173039305)],[(143953760,172741962)],[(162130720,170711105),(170951815,171265883)],[(142836280,158859719)]]
set_option maxRecDepth 14000 in
private def test52 : check 18176960 band51 h52 band52=true := by decide +kernel
theorem good52 : Valid w52 band52 := next_valid _ _ good51 known52 test52
def band53 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,51934793)],[(2094317,32640353)],[(1796974,50817313)],[(1664574,67355338)],[(1625470,81411182)],[(1737921,95006218)],[(2020438,107286616)],[(2258117,118745193)],[(2625876,129808684)],[(3211149,140112740)],[(3819727,148371571)],[(4550860,154905901)],[(5247412,161181478)],[(6470462,166962678)],[(7595736,171933552)],[(8837457,175683320)],[(10198523,178378921)],[(11975044,180679088)],[(14091985,182796029)],[(16392152,184572550)],[(19087753,185933616)],[(22837521,187175337)],[(27808395,188300611)],[(33589595,189523661)],[(39865172,190220213)],[(46399502,190951346)],[(54658333,191559924)],[(64962389,192145197)],[(76025880,192512956)],[(87484457,192750635)],[(99764855,193033152)],[(113359891,193145603)],[(127415735,193106499)],[(143953760,192974099)],[(162130720,192676756)],[(142836280,158859719),(182065514,190645899),(190886609,191200677)],[(162771074,178794513)]]
def w53 := 19934794::w52
set_option maxRecDepth 14000 in
private def test53 : check 19934794 band52 [] band53=true := by decide +kernel
theorem good53 : Valid w53 band53 := next_valid _ _ good52 (empty_valid _) test53
def band54 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,53817142)],[(2094317,34522702),(57728497,73751936)],[(1796974,54457496)],[(1664574,72634456)],[(1625470,89172481)],[(1737921,103228325)],[(2020438,116823361)],[(2258117,129103759)],[(2625876,140562336)],[(3211149,151625827)],[(3819727,161929883)],[(4550860,170188714)],[(5247412,176723044)],[(6470462,182998621)],[(7595736,188779821)],[(8837457,193750695)],[(10198523,197500463)],[(11975044,200196064)],[(14091985,202496231)],[(16392152,204613172)],[(19087753,206389693)],[(22837521,207750759)],[(27808395,208992480)],[(33589595,210117754)],[(39865172,211340804)],[(46399502,212037356)],[(54658333,212768489)],[(64962389,213377067)],[(76025880,213962340)],[(87484457,214330099)],[(99764855,214567778)],[(113359891,214850295)],[(127415735,214962746)],[(143953760,214923642)],[(162130720,214791242)],[(142836280,158859719),(182065514,214493899)],[(162771074,180676862),(203882657,212463042),(212703752,213017820)],[(184588217,200611656)]]
def w54 := 21817143::w53
set_option maxRecDepth 14000 in
private def test54 : check 21817143 band53 [] band54=true := by decide +kernel
theorem good54 : Valid w54 band54 := next_valid _ _ good53 (empty_valid _) test54
def band55 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,54473251)],[(2094317,35178811),(57728497,76290394)],[(1796974,56995954),(80201749,96225188)],[(1664574,76930748)],[(1625470,95107708)],[(1737921,111645733)],[(2020438,125701577)],[(2258117,139296613)],[(2625876,151577011)],[(3211149,163035588)],[(3819727,174099079)],[(4550860,184403135)],[(5247412,192661966)],[(6470462,199196296)],[(7595736,205471873)],[(8837457,211253073)],[(10198523,216223947)],[(11975044,219973715)],[(14091985,222669316)],[(16392152,224969483)],[(19087753,227086424)],[(22837521,228862945)],[(27808395,230224011)],[(33589595,231465732)],[(39865172,232591006)],[(46399502,233814056)],[(54658333,234510608)],[(64962389,235241741)],[(76025880,235850319)],[(87484457,236435592)],[(99764855,236803351)],[(113359891,237041030)],[(127415735,237323547)],[(143953760,237435998)],[(162130720,237396894)],[(142836280,158859719),(182065514,237264494)],[(162771074,181332971),(203882657,236967151)],[(184588217,203150114),(226355909,234936294),(235177004,235491072)],[(207061469,223084908)]]
def w55 := 22473252::w54
set_option maxRecDepth 14000 in
private def test55 : check 22473252 band54 [] band55=true := by decide +kernel
theorem good55 : Valid w55 band55 := next_valid _ _ good54 (empty_valid _) test55
def band56 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,56530580)],[(2094317,37236140),(57728497,79003832)],[(1796974,59709392),(80201749,100820975)],[(1664574,81526535),(104732330,120755769)],[(1625470,101461329)],[(1737921,119638289)],[(2020438,136176314)],[(2258117,150232158)],[(2625876,163827194)],[(3211149,176107592)],[(3819727,187566169)],[(4550860,198629660)],[(5247412,208933716)],[(6470462,217192547)],[(7595736,223726877)],[(8837457,230002454)],[(10198523,235783654)],[(11975044,240754528)],[(14091985,244504296)],[(16392152,247199897)],[(19087753,249500064)],[(22837521,251617005)],[(27808395,253393526)],[(33589595,254754592)],[(39865172,255996313)],[(46399502,257121587)],[(54658333,258344637)],[(64962389,259041189)],[(76025880,259772322)],[(87484457,260380900)],[(99764855,260966173)],[(113359891,261333932)],[(127415735,261571611)],[(143953760,261854128)],[(162130720,261966579)],[(142836280,158859719),(182065514,261927475)],[(162771074,183390300),(203882657,261795075)],[(184588217,205863552),(226355909,261497732)],[(207061469,227680695),(250886490,259466875),(259707585,260021653)],[(231592050,247615489)]]
def w56 := 24530581::w55
set_option maxRecDepth 14000 in
private def test56 : check 24530581 band55 [] band56=true := by decide +kernel
theorem good56 : Valid w56 band56 := next_valid _ _ good55 (empty_valid _) test56
end PrimeFourthCover.Grow

namespace PrimeFourthCover.Grow
def band57 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,57978497)],[(2094317,38684057),(57728497,82509078)],[(1796974,63214638),(80201749,104982330)],[(1664574,85687890),(104732330,126799473)],[(1625470,107505033),(130710828,146734267)],[(1737921,127439827)],[(2020438,145616787)],[(2258117,162154812)],[(2625876,176210656)],[(3211149,189805692)],[(3819727,202086090)],[(4550860,213544667)],[(5247412,224608158)],[(6470462,234912214)],[(7595736,243171045)],[(8837457,249705375)],[(10198523,255980952)],[(11975044,261762152)],[(14091985,266733026)],[(16392152,270482794)],[(19087753,273178395)],[(22837521,275478562)],[(27808395,277595503)],[(33589595,279372024)],[(39865172,280733090)],[(46399502,281974811)],[(54658333,283100085)],[(64962389,284323135)],[(76025880,285019687)],[(87484457,285750820)],[(99764855,286359398)],[(113359891,286944671)],[(127415735,287312430)],[(143953760,287550109)],[(162130720,287832626)],[(142836280,158859719),(182065514,287945077)],[(162771074,184838217),(203882657,287905973)],[(184588217,209368798),(226355909,287773573)],[(207061469,231842050),(250886490,287476230)],[(231592050,253659193),(276864988,285445373),(285686083,286000151)],[(257570548,273593987)]]
def w57 := 25978498::w56
set_option maxRecDepth 14000 in
private def test57 : check 25978498 band56 [] band57=true := by decide +kernel
theorem good57 : Valid w57 band57 := next_valid _ _ good56 (empty_valid _) test57
def band58 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,58726032)],[(2094317,39431592),(57728497,84704530)],[(1796974,65410090),(80201749,109235111)],[(1664574,89940671),(104732330,131708363)],[(1625470,112413923),(130710828,153525506)],[(1737921,134231066),(157436861,173460300)],[(2020438,154165860)],[(2258117,172342820)],[(2625876,188880845)],[(3211149,202936689)],[(3819727,216531725)],[(4550860,228812123)],[(5247412,240270700)],[(6470462,251334191)],[(7595736,261638247)],[(8837457,269897078)],[(10198523,276431408)],[(11975044,282706985)],[(14091985,288488185)],[(16392152,293459059)],[(19087753,297208827)],[(22837521,299904428)],[(27808395,302204595)],[(33589595,304321536)],[(39865172,306098057)],[(46399502,307459123)],[(54658333,308700844)],[(64962389,309826118)],[(76025880,311049168)],[(87484457,311745720)],[(99764855,312476853)],[(113359891,313085431)],[(127415735,313670704)],[(143953760,314038463)],[(162130720,314276142)],[(142836280,158859719),(182065514,314558659)],[(162771074,185585752),(203882657,314671110)],[(184588217,211564250),(226355909,314632006)],[(207061469,236094831),(250886490,314499606)],[(231592050,258568083),(276864988,314202263)],[(257570548,280385226),(303591021,312171406),(312412116,312726184)],[(284296581,300320020)]]
def w58 := 26726033::w57
set_option maxRecDepth 14000 in
private def test58 : check 26726033 band57 [] band58=true := by decide +kernel
theorem good58 : Valid w58 band58 := next_valid _ _ good57 (empty_valid _) test58
def band59 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,62708544)],[(2094317,43414104),(57728497,89434577)],[(1796974,70140137),(80201749,115413075)],[(1664574,96118635),(104732330,139943656)],[(1625470,120649216),(130710828,162416908)],[(1737921,143122468),(157436861,184234051)],[(2020438,164939611),(188145406,204168845)],[(2258117,184874405)],[(2625876,203051365)],[(3211149,219589390)],[(3819727,233645234)],[(4550860,247240270)],[(5247412,259520668)],[(6470462,270979245)],[(7595736,282042736)],[(8837457,292346792)],[(10198523,300605623)],[(11975044,307139953)],[(14091985,313415530)],[(16392152,319196730)],[(19087753,324167604)],[(22837521,327917372)],[(27808395,330612973)],[(33589595,332913140)],[(39865172,335030081)],[(46399502,336806602)],[(54658333,338167668)],[(64962389,339409389)],[(76025880,340534663)],[(87484457,341757713)],[(99764855,342454265)],[(113359891,343185398)],[(127415735,343793976)],[(143953760,344379249)],[(162130720,344747008)],[(142836280,158859719),(182065514,344984687)],[(162771074,189568264),(203882657,345267204)],[(184588217,216294297),(226355909,345379655)],[(207061469,242272795),(250886490,345340551)],[(231592050,266803376),(276864988,345208151)],[(257570548,289276628),(303591021,344910808)],[(284296581,311093771),(334299566,342879951),(343120661,343434729)],[(315005126,331028565)]]
def w59 := 30708545::w58
set_option maxRecDepth 14000 in
private def test59 : check 30708545 band58 [] band59=true := by decide +kernel
theorem good59 : Valid w59 band59 := next_valid _ _ good58 (empty_valid _) test59
def band60 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,69011974)],[(2094317,49717534),(57728497,99720519)],[(1796974,126446552)],[(1664574,152425050)],[(1625470,176955631)],[(1737921,199428883)],[(2020438,180134443),(188145406,221246026)],[(2258117,201951586),(225157381,241180820)],[(2625876,221886380)],[(3211149,240063340)],[(3819727,256601365)],[(4550860,270657209)],[(5247412,284252245)],[(6470462,296532643)],[(7595736,307991220)],[(8837457,319054711)],[(10198523,329358767)],[(11975044,337617598)],[(14091985,344151928)],[(16392152,350427505)],[(19087753,356208705)],[(22837521,361179579)],[(27808395,364929347)],[(33589595,367624948)],[(39865172,369925115)],[(46399502,372042056)],[(54658333,373818577)],[(64962389,375179643)],[(76025880,376421364)],[(87484457,377546638)],[(99764855,378769688)],[(113359891,379466240)],[(127415735,380197373)],[(143953760,380805951)],[(162130720,381391224)],[(142836280,158859719),(182065514,381758983)],[(162771074,195871694),(203882657,381996662)],[(184588217,382279179)],[(207061469,382391630)],[(231592050,382352526)],[(257570548,382220126)],[(284296581,326288603),(334299566,381922783)],[(315005126,348105746),(371311541,379891926),(380132636,380446704)],[(352017101,368040540)]]
def w60 := 37011975::w59
set_option maxRecDepth 14000 in
private def test60 : check 37011975 band59 [] band60=true := by decide +kernel
theorem good60 : Valid w60 band60 := next_valid _ _ good59 (empty_valid _) test60
def band61 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,70978965)],[(2094317,51684525),(57728497,107990940)],[(1796974,138699485)],[(1664574,165425518)],[(1625470,191404016)],[(1737921,215934597)],[(2020438,238407849)],[(2258117,219113409),(225157381,260224992)],[(2625876,240930552),(264136347,280159786)],[(3211149,260865346)],[(3819727,279042306)],[(4550860,295580331)],[(5247412,309636175)],[(6470462,323231211)],[(7595736,335511609)],[(8837457,346970186)],[(10198523,358033677)],[(11975044,368337733)],[(14091985,376596564)],[(16392152,383130894)],[(19087753,389406471)],[(22837521,395187671)],[(27808395,400158545)],[(33589595,403908313)],[(39865172,406603914)],[(46399502,408904081)],[(54658333,411021022)],[(64962389,412797543)],[(76025880,414158609)],[(87484457,415400330)],[(99764855,416525604)],[(113359891,417748654)],[(127415735,418445206)],[(143953760,419176339)],[(162130720,419784917)],[(142836280,158859719),(182065514,420370190)],[(162771074,197838685),(203882657,420737949)],[(184588217,420975628)],[(207061469,421258145)],[(231592050,421370596)],[(257570548,421331492)],[(284296581,421199092)],[(315005126,365267569),(371311541,420901749)],[(352017101,387084712),(410290507,418870892),(419111602,419425670)],[(390996067,407019506)]]
def w61 := 38978966::w60
set_option maxRecDepth 14000 in
private def test61 : check 38978966 band60 [] band61=true := by decide +kernel
theorem good61 : Valid w61 band61 := next_valid _ _ good60 (empty_valid _) test61
def band62 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,71991353)],[(2094317,52696913),(57728497,110970319)],[(1796974,147982294)],[(1664574,178690839)],[(1625470,205416872)],[(1737921,231395370)],[(2020438,255925951)],[(2258117,278399203)],[(2625876,259104763),(264136347,300216346)],[(3211149,280921906),(304127701,320151140)],[(3819727,300856700)],[(4550860,319033660)],[(5247412,335571685)],[(6470462,349627529)],[(7595736,363222565)],[(8837457,375502963)],[(10198523,386961540)],[(11975044,398025031)],[(14091985,408329087)],[(16392152,416587918)],[(19087753,423122248)],[(22837521,429397825)],[(27808395,435179025)],[(33589595,440149899)],[(39865172,443899667)],[(46399502,446595268)],[(54658333,448895435)],[(64962389,451012376)],[(76025880,452788897)],[(87484457,454149963)],[(99764855,455391684)],[(113359891,456516958)],[(127415735,457740008)],[(143953760,458436560)],[(162130720,459167693)],[(142836280,158859719),(182065514,459776271)],[(162771074,198851073),(203882657,460361544)],[(184588217,460729303)],[(207061469,460966982)],[(231592050,461249499)],[(257570548,461361950)],[(284296581,461322846)],[(315005126,461190446)],[(352017101,405258923),(410290507,460893103)],[(390996067,427076066),(450281861,458862246),(459102956,459417024)],[(430987421,447010860)]]
def w62 := 39991354::w61
set_option maxRecDepth 14000 in
private def test62 : check 39991354 band61 [] band62=true := by decide +kernel
theorem good62 : Valid w62 band62 := next_valid _ _ good61 (empty_valid _) test62
def band63 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,74075162)],[(2094317,54780722),(57728497,114066516)],[(1796974,153045482)],[(1664574,190057457)],[(1625470,220766002)],[(1737921,247492035)],[(2020438,273470533)],[(2258117,298001114)],[(2625876,320474366)],[(3211149,301179926),(304127701,342291509)],[(3819727,322997069),(346202864,362226303)],[(4550860,342931863)],[(5247412,361108823)],[(6470462,377646848)],[(7595736,391702692)],[(8837457,405297728)],[(10198523,417578126)],[(11975044,429036703)],[(14091985,440100194)],[(16392152,450404250)],[(19087753,458663081)],[(22837521,465197411)],[(27808395,471472988)],[(33589595,477254188)],[(39865172,482225062)],[(46399502,485974830)],[(54658333,488670431)],[(64962389,490970598)],[(76025880,493087539)],[(87484457,494864060)],[(99764855,496225126)],[(113359891,497466847)],[(127415735,498592121)],[(143953760,499815171)],[(162130720,500511723)],[(142836280,158859719),(182065514,501242856)],[(162771074,200934882),(203882657,501851434)],[(184588217,502436707)],[(207061469,502804466)],[(231592050,503042145)],[(257570548,503324662)],[(284296581,503437113)],[(315005126,503398009)],[(352017101,503265609)],[(390996067,447334086),(450281861,502968266)],[(430987421,469151229),(492357024,500937409),(501178119,501492187)],[(473062584,489086023)]]
def w63 := 42075163::w62
set_option maxRecDepth 14000 in
private def test63 : check 42075163 band62 [] band63=true := by decide +kernel
theorem good63 : Valid w63 band63 := next_valid _ _ good62 (empty_valid _) test63
def band64 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,82015052)],[(2094317,124090215)],[(1796974,164081569)],[(1664574,203060535)],[(1625470,240072510)],[(1737921,270781055)],[(2020438,297507088)],[(2258117,323485586)],[(2625876,348016167)],[(3211149,370489419)],[(3819727,392306562)],[(4550860,373012122),(396217917,412241356)],[(5247412,392946916)],[(6470462,411123876)],[(7595736,427661901)],[(8837457,441717745)],[(10198523,455312781)],[(11975044,467593179)],[(14091985,479051756)],[(16392152,490115247)],[(19087753,500419303)],[(22837521,508678134)],[(27808395,515212464)],[(33589595,521488041)],[(39865172,527269241)],[(46399502,532240115)],[(54658333,535989883)],[(64962389,538685484)],[(76025880,540985651)],[(87484457,543102592)],[(99764855,544879113)],[(113359891,546240179)],[(127415735,547481900)],[(143953760,548607174)],[(162130720,549830224)],[(142836280,158859719),(182065514,550526776)],[(162771074,551257909)],[(184588217,551866487)],[(207061469,552451760)],[(231592050,552819519)],[(257570548,553057198)],[(284296581,553339715)],[(315005126,553452166)],[(352017101,553413062)],[(390996067,553280662)],[(430987421,552983319)],[(473062584,519166282),(542372077,550952462),(551193172,551507240)],[(523077637,539101076)]]
set_option maxRecDepth 14000 in
private def test64 : check 50015053 band63 [] band64=true := by decide +kernel
theorem good64 : Valid w64 band64 := next_valid _ _ good63 (empty_valid _) test64
def band65 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,85741323)],[(2094317,135756376)],[(1796974,177831539)],[(1664574,217822893)],[(1625470,256801859)],[(1737921,293813834)],[(2020438,324522379)],[(2258117,351248412)],[(2625876,377226910)],[(3211149,401757491)],[(3819727,424230743)],[(4550860,446047886)],[(5247412,426753446),(449959241,465982680)],[(6470462,446688240)],[(7595736,464865200)],[(8837457,481403225)],[(10198523,495459069)],[(11975044,509054105)],[(14091985,521334503)],[(16392152,532793080)],[(19087753,543856571)],[(22837521,554160627)],[(27808395,562419458)],[(33589595,568953788)],[(39865172,575229365)],[(46399502,581010565)],[(54658333,585981439)],[(64962389,589731207)],[(76025880,592426808)],[(87484457,594726975)],[(99764855,596843916)],[(113359891,598620437)],[(127415735,599981503)],[(143953760,601223224)],[(162130720,602348498)],[(142836280,158859719),(182065514,603571548)],[(162771074,604268100)],[(184588217,604999233)],[(207061469,605607811)],[(231592050,606193084)],[(257570548,606560843)],[(284296581,606798522)],[(315005126,607081039)],[(352017101,607193490)],[(390996067,607154386)],[(430987421,607021986)],[(473062584,606724643)],[(523077637,572907606),(596113401,604693786),(604934496,605248564)],[(576818961,592842400)]]
def w65 := 53741324::w64
set_option maxRecDepth 14000 in
private def test65 : check 53741324 band64 [] band65=true := by decide +kernel
theorem good65 : Valid w65 band65 := next_valid _ _ good64 (empty_valid _) test65
def band66 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,92409696)],[(2094317,146151020)],[(1796974,196166073)],[(1664574,238241236)],[(1625470,278232590)],[(1737921,317211556)],[(2020438,354223531)],[(2258117,384932076)],[(2625876,411658109)],[(3211149,437636607)],[(3819727,462167188)],[(4550860,484640440)],[(5247412,506457583)],[(6470462,487163143),(510368938,526392377)],[(7595736,507097937)],[(8837457,525274897)],[(10198523,541812922)],[(11975044,555868766)],[(14091985,569463802)],[(16392152,581744200)],[(19087753,593202777)],[(22837521,604266268)],[(27808395,614570324)],[(33589595,622829155)],[(39865172,629363485)],[(46399502,635639062)],[(54658333,641420262)],[(64962389,646391136)],[(76025880,650140904)],[(87484457,652836505)],[(99764855,655136672)],[(113359891,657253613)],[(127415735,659030134)],[(143953760,660391200)],[(162130720,661632921)],[(142836280,158859719),(182065514,662758195)],[(162771074,663981245)],[(184588217,664677797)],[(207061469,665408930)],[(231592050,666017508)],[(257570548,666602781)],[(284296581,666970540)],[(315005126,667208219)],[(352017101,667490736)],[(390996067,667603187)],[(430987421,667564083)],[(473062584,667431683)],[(523077637,667134340)],[(576818961,633317303),(656523098,665103483),(665344193,665658261)],[(637228658,653252097)]]
def w66 := 60409697::w65
set_option maxRecDepth 14000 in
private def test66 : check 60409697 band65 [] band66=true := by decide +kernel
theorem good66 : Valid w66 band66 := next_valid _ _ good65 (empty_valid _) test66
def band67 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,93814514)],[(2094317,154224211)],[(1796974,207965535)],[(1664574,257980588)],[(1625470,300055751)],[(1737921,340047105)],[(2020438,379026071)],[(2258117,416038046)],[(2625876,446746591)],[(3211149,473472624)],[(3819727,499451122)],[(4550860,523981703)],[(5247412,546454955)],[(6470462,568272098)],[(7595736,548977658),(572183453,588206892)],[(8837457,568912452)],[(10198523,587089412)],[(11975044,603627437)],[(14091985,617683281)],[(16392152,631278317)],[(19087753,643558715)],[(22837521,655017292)],[(27808395,666080783)],[(33589595,676384839)],[(39865172,684643670)],[(46399502,691178000)],[(54658333,697453577)],[(64962389,703234777)],[(76025880,708205651)],[(87484457,711955419)],[(99764855,714651020)],[(113359891,716951187)],[(127415735,719068128)],[(143953760,720844649)],[(162130720,722205715)],[(142836280,158859719),(182065514,723447436)],[(162771074,724572710)],[(184588217,725795760)],[(207061469,726492312)],[(231592050,727223445)],[(257570548,727832023)],[(284296581,728417296)],[(315005126,728785055)],[(352017101,729022734)],[(390996067,729305251)],[(430987421,729417702)],[(473062584,729378598)],[(523077637,729246198)],[(576818961,728948855)],[(637228658,695131818),(718337613,726917998),(727158708,727472776)],[(699043173,715066612)]]
def w67 := 61814515::w66
set_option maxRecDepth 14000 in
private def test67 : check 61814515 band66 [] band67=true := by decide +kernel
theorem good67 : Valid w67 band67 := next_valid _ _ good66 (empty_valid _) test67
def band68 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,96697511)],[(2094317,158512026)],[(1796974,218921723)],[(1664574,272663047)],[(1625470,322678100)],[(1737921,364753263)],[(2020438,404744617)],[(2258117,443723583)],[(2625876,480735558)],[(3211149,511444103)],[(3819727,538170136)],[(4550860,564148634)],[(5247412,588679215)],[(6470462,611152467)],[(7595736,632969610)],[(8837457,613675170),(636880965,652904404)],[(10198523,633609964)],[(11975044,651786924)],[(14091985,668324949)],[(16392152,682380793)],[(19087753,695975829)],[(22837521,708256227)],[(27808395,719714804)],[(33589595,730778295)],[(39865172,741082351)],[(46399502,749341182)],[(54658333,755875512)],[(64962389,762151089)],[(76025880,767932289)],[(87484457,772903163)],[(99764855,776652931)],[(113359891,779348532)],[(127415735,781648699)],[(143953760,783765640)],[(162130720,785542161)],[(142836280,158859719),(182065514,786903227)],[(162771074,788144948)],[(184588217,789270222)],[(207061469,790493272)],[(231592050,791189824)],[(257570548,791920957)],[(284296581,792529535)],[(315005126,793114808)],[(352017101,793482567)],[(390996067,793720246)],[(430987421,794002763)],[(473062584,794115214)],[(523077637,794076110)],[(576818961,793943710)],[(637228658,793646367)],[(699043173,759829330),(783035125,791615510),(791856220,792170288)],[(763740685,779764124)]]
def w68 := 64697512::w67
set_option maxRecDepth 14000 in
private def test68 : check 64697512 band67 [] band68=true := by decide +kernel
theorem good68 : Valid w68 band68 := next_valid _ _ good67 (empty_valid _) test68
def band69 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,101209633)],[(2094317,165907145)],[(1796974,227721660)],[(1664574,288131357)],[(1625470,341872681)],[(1737921,391887734)],[(2020438,433962897)],[(2258117,473954251)],[(2625876,512933217)],[(3211149,549945192)],[(3819727,580653737)],[(4550860,607379770)],[(5247412,633358268)],[(6470462,657888849)],[(7595736,680362101)],[(8837457,702179244)],[(10198523,682884804),(706090599,722114038)],[(11975044,702819598)],[(14091985,720996558)],[(16392152,737534583)],[(19087753,751590427)],[(22837521,765185463)],[(27808395,777465861)],[(33589595,788924438)],[(39865172,799987929)],[(46399502,810291985)],[(54658333,818550816)],[(64962389,825085146)],[(76025880,831360723)],[(87484457,837141923)],[(99764855,842112797)],[(113359891,845862565)],[(127415735,848558166)],[(143953760,850858333)],[(162130720,852975274)],[(142836280,158859719),(182065514,854751795)],[(162771074,856112861)],[(184588217,857354582)],[(207061469,858479856)],[(231592050,859702906)],[(257570548,860399458)],[(284296581,861130591)],[(315005126,861739169)],[(352017101,862324442)],[(390996067,862692201)],[(430987421,862929880)],[(473062584,863212397)],[(523077637,863324848)],[(576818961,863285744)],[(637228658,863153344)],[(699043173,862856001)],[(763740685,829038964),(852244759,860825144),(861065854,861379922)],[(832950319,848973758)]]
def w69 := 69209634::w68
set_option maxRecDepth 14000 in
private def test69 : check 69209634 band68 [] band69=true := by decide +kernel
theorem good69 : Valid w69 band69 := next_valid _ _ good68 (empty_valid _) test69
def band70 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,107588027)],[(2094317,176797661)],[(1796974,241495173)],[(1664574,303309688)],[(1625470,363719385)],[(1737921,417460709)],[(2020438,467475762)],[(2258117,509550925)],[(2625876,549542279)],[(3211149,588521245)],[(3819727,625533220)],[(4550860,656241765)],[(5247412,682967798)],[(6470462,708946296)],[(7595736,733476877)],[(8837457,755950129)],[(10198523,777767272)],[(11975044,758472832),(781678627,797702066)],[(14091985,778407626)],[(16392152,796584586)],[(19087753,813122611)],[(22837521,827178455)],[(27808395,840773491)],[(33589595,853053889)],[(39865172,864512466)],[(46399502,875575957)],[(54658333,885880013)],[(64962389,894138844)],[(76025880,900673174)],[(87484457,906948751)],[(99764855,912729951)],[(113359891,917700825)],[(127415735,921450593)],[(143953760,924146194)],[(162130720,926446361)],[(142836280,158859719),(182065514,928563302)],[(162771074,930339823)],[(184588217,931700889)],[(207061469,932942610)],[(231592050,934067884)],[(257570548,935290934)],[(284296581,935987486)],[(315005126,936718619)],[(352017101,937327197)],[(390996067,937912470)],[(430987421,938280229)],[(473062584,938517908)],[(523077637,938800425)],[(576818961,938912876)],[(637228658,938873772)],[(699043173,938741372)],[(763740685,938444029)],[(832950319,904626992),(927832787,936413172),(936653882,936967950)],[(908538347,924561786)]]
def w70 := 75588028::w69
set_option maxRecDepth 14000 in
private def test70 : check 75588028 band69 [] band70=true := by decide +kernel
theorem good70 : Valid w70 band70 := next_valid _ _ good69 (empty_valid _) test70
def band71 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,112653660)],[(2094317,188241688)],[(1796974,257451322)],[(1664574,322148834)],[(1625470,383963349)],[(1737921,444373046)],[(2020438,498114370)],[(2258117,548129423)],[(2625876,590204586)],[(3211149,630195940)],[(3819727,669174906)],[(4550860,706186881)],[(5247412,736895426)],[(6470462,763621459)],[(7595736,789599957)],[(8837457,814130538)],[(10198523,836603790)],[(11975044,858420933)],[(14091985,839126493),(862332288,878355727)],[(16392152,859061287)],[(19087753,877238247)],[(22837521,893776272)],[(27808395,907832116)],[(33589595,921427152)],[(39865172,933707550)],[(46399502,945166127)],[(54658333,956229618)],[(64962389,966533674)],[(76025880,974792505)],[(87484457,981326835)],[(99764855,987602412)],[(113359891,993383612)],[(127415735,998354486)],[(143953760,1002104254)],[(162130720,1004799855)],[(142836280,158859719),(182065514,1007100022)],[(162771074,1009216963)],[(184588217,1010993484)],[(207061469,1012354550)],[(231592050,1013596271)],[(257570548,1014721545)],[(284296581,1015944595)],[(315005126,1016641147)],[(352017101,1017372280)],[(390996067,1017980858)],[(430987421,1018566131)],[(473062584,1018933890)],[(523077637,1019171569)],[(576818961,1019454086)],[(637228658,1019566537)],[(699043173,1019527433)],[(763740685,1019395033)],[(832950319,1019097690)],[(908538347,985280653),(1008486448,1017066833),(1017307543,1017621611)],[(989192008,1005215447)]]
def w71 := 80653661::w70
set_option maxRecDepth 14000 in
private def test71 : check 80653661 band70 [] band71=true := by decide +kernel
theorem good71 : Valid w71 band71 := next_valid _ _ good70 (empty_valid _) test71
def band72 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,117969736)],[(2094317,198623397)],[(1796974,274211425)],[(1664574,343421059)],[(1625470,408118571)],[(1737921,469933086)],[(2020438,530342783)],[(2258117,584084107)],[(2625876,634099160)],[(3211149,676174323)],[(3819727,716165677)],[(4550860,755144643)],[(5247412,792156618)],[(6470462,822865163)],[(7595736,849591196)],[(8837457,875569694)],[(10198523,900100275)],[(11975044,922573527)],[(14091985,944390670)],[(16392152,925096230),(948302025,964325464)],[(19087753,945031024)],[(22837521,963207984)],[(27808395,979746009)],[(33589595,993801853)],[(39865172,1007396889)],[(46399502,1019677287)],[(54658333,1031135864)],[(64962389,1042199355)],[(76025880,1052503411)],[(87484457,1060762242)],[(99764855,1067296572)],[(113359891,1073572149)],[(127415735,1079353349)],[(143953760,1084324223)],[(162130720,1088073991)],[(142836280,158859719),(182065514,1090769592)],[(162771074,1093069759)],[(184588217,1095186700)],[(207061469,1096963221)],[(231592050,1098324287)],[(257570548,1099566008)],[(284296581,1100691282)],[(315005126,1101914332)],[(352017101,1102610884)],[(390996067,1103342017)],[(430987421,1103950595)],[(473062584,1104535868)],[(523077637,1104903627)],[(576818961,1105141306)],[(637228658,1105423823)],[(699043173,1105536274)],[(763740685,1105497170)],[(832950319,1105364770)],[(908538347,1105067427)],[(989192008,1071250390),(1094456185,1103036570),(1103277280,1103591348)],[(1075161745,1091185184)]]
def w72 := 85969737::w71
set_option maxRecDepth 14000 in
private def test72 : check 85969737 band71 [] band72=true := by decide +kernel
theorem good72 : Valid w72 band72 := next_valid _ _ good71 (empty_valid _) test72
end PrimeFourthCover.Grow

namespace PrimeFourthCover.Grow
def band73 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,121656927)],[(2094317,207626664)],[(1796974,288280325)],[(1664574,363868353)],[(1625470,433077987)],[(1737921,497775499)],[(2020438,559590014)],[(2258117,619999711)],[(2625876,673741035)],[(3211149,723756088)],[(3819727,765831251)],[(4550860,805822605)],[(5247412,844801571)],[(6470462,881813546)],[(7595736,912522091)],[(8837457,939248124)],[(10198523,965226622)],[(11975044,989757203)],[(14091985,1012230455)],[(16392152,1034047598)],[(19087753,1014753158),(1037958953,1053982392)],[(22837521,1034687952)],[(27808395,1052864912)],[(33589595,1069402937)],[(39865172,1083458781)],[(46399502,1097053817)],[(54658333,1109334215)],[(64962389,1120792792)],[(76025880,1131856283)],[(87484457,1142160339)],[(99764855,1150419170)],[(113359891,1156953500)],[(127415735,1163229077)],[(143953760,1169010277)],[(162130720,1173981151)],[(142836280,158859719),(182065514,1177730919)],[(162771074,1180426520)],[(184588217,1182726687)],[(207061469,1184843628)],[(231592050,1186620149)],[(257570548,1187981215)],[(284296581,1189222936)],[(315005126,1190348210)],[(352017101,1191571260)],[(390996067,1192267812)],[(430987421,1192998945)],[(473062584,1193607523)],[(523077637,1194192796)],[(576818961,1194560555)],[(637228658,1194798234)],[(699043173,1195080751)],[(763740685,1195193202)],[(832950319,1195154098)],[(908538347,1195021698)],[(989192008,1194724355)],[(1075161745,1160907318),(1184113113,1192693498),(1192934208,1193248276)],[(1164818673,1180842112)]]
def w73 := 89656928::w72
set_option maxRecDepth 14000 in
private def test73 : check 89656928 band72 [] band73=true := by decide +kernel
theorem good73 : Valid w73 band73 := next_valid _ _ good72 (empty_valid _) test73
def band74 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,127408520)],[(2094317,217065448)],[(1796974,303035185)],[(1664574,383688846)],[(1625470,459276874)],[(1737921,528486508)],[(2020438,593184020)],[(2258117,654998535)],[(2625876,715408232)],[(3211149,769149556)],[(3819727,819164609)],[(4550860,861239772)],[(5247412,901231126)],[(6470462,940210092)],[(7595736,977222067)],[(8837457,1007930612)],[(10198523,1034656645)],[(11975044,1060635143)],[(14091985,1085165724)],[(16392152,1107638976)],[(19087753,1129456119)],[(22837521,1110161679),(1133367474,1149390913)],[(27808395,1130096473)],[(33589595,1148273433)],[(39865172,1164811458)],[(46399502,1178867302)],[(54658333,1192462338)],[(64962389,1204742736)],[(76025880,1216201313)],[(87484457,1227264804)],[(99764855,1237568860)],[(113359891,1245827691)],[(127415735,1252362021)],[(143953760,1258637598)],[(162130720,1264418798)],[(142836280,158859719),(182065514,1269389672)],[(162771074,1273139440)],[(184588217,1275835041)],[(207061469,1278135208)],[(231592050,1280252149)],[(257570548,1282028670)],[(284296581,1283389736)],[(315005126,1284631457)],[(352017101,1285756731)],[(390996067,1286979781)],[(430987421,1287676333)],[(473062584,1288407466)],[(523077637,1289016044)],[(576818961,1289601317)],[(637228658,1289969076)],[(699043173,1290206755)],[(763740685,1290489272)],[(832950319,1290601723)],[(908538347,1290562619)],[(989192008,1290430219)],[(1075161745,1290132876)],[(1164818673,1256315839),(1279521634,1288102019),(1288342729,1288656797)],[(1260227194,1276250633)]]
def w74 := 95408521::w73
set_option maxRecDepth 14000 in
private def test74 : check 95408521 band73 [] band74=true := by decide +kernel
theorem good74 : Valid w74 band74 := next_valid _ _ good73 (empty_valid _) test74
def band75 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,135502486)],[(2094317,230911007)],[(1796974,320567935)],[(1664574,406537672)],[(1625470,487191333)],[(1737921,562779361)],[(2020438,631988995)],[(2258117,696686507)],[(2625876,758501022)],[(3211149,818910719)],[(3819727,872652043)],[(4550860,922667096)],[(5247412,964742259)],[(6470462,1004733613)],[(7595736,1043712579)],[(8837457,1080724554)],[(10198523,1111433099)],[(11975044,1138159132)],[(14091985,1164137630)],[(16392152,1188668211)],[(19087753,1211141463)],[(22837521,1232958606)],[(27808395,1213664166),(1236869961,1252893400)],[(33589595,1233598960)],[(39865172,1251775920)],[(46399502,1268313945)],[(54658333,1282369789)],[(64962389,1295964825)],[(76025880,1308245223)],[(87484457,1319703800)],[(99764855,1330767291)],[(113359891,1341071347)],[(127415735,1349330178)],[(143953760,1355864508)],[(162130720,1362140085)],[(142836280,158859719),(182065514,1367921285)],[(162771074,1372892159)],[(184588217,1376641927)],[(207061469,1379337528)],[(231592050,1381637695)],[(257570548,1383754636)],[(284296581,1385531157)],[(315005126,1386892223)],[(352017101,1388133944)],[(390996067,1389259218)],[(430987421,1390482268)],[(473062584,1391178820)],[(523077637,1391909953)],[(576818961,1392518531)],[(637228658,1393103804)],[(699043173,1393471563)],[(763740685,1393709242)],[(832950319,1393991759)],[(908538347,1394104210)],[(989192008,1394065106)],[(1075161745,1393932706)],[(1164818673,1393635363)],[(1260227194,1359818326),(1383024121,1391604506),(1391845216,1392159284)],[(1363729681,1379753120)]]
def w75 := 103502487::w74
set_option maxRecDepth 14000 in
private def test75 : check 103502487 band74 [] band75=true := by decide +kernel
theorem good75 : Valid w75 band75 := next_valid _ _ good74 (empty_valid _) test75
def band76 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,139737339)],[(2094317,243239826)],[(1796974,338648347)],[(1664574,428305275)],[(1625470,514275012)],[(1737921,594928673)],[(2020438,670516701)],[(2258117,739726335)],[(2625876,804423847)],[(3211149,866238362)],[(3819727,926648059)],[(4550860,980389383)],[(5247412,1030404436)],[(6470462,1072479599)],[(7595736,1112470953)],[(8837457,1151449919)],[(10198523,1188461894)],[(11975044,1219170439)],[(14091985,1245896472)],[(16392152,1271874970)],[(19087753,1296405551)],[(22837521,1318878803)],[(27808395,1340695946)],[(33589595,1321401506),(1344607301,1360630740)],[(39865172,1341336300)],[(46399502,1359513260)],[(54658333,1376051285)],[(64962389,1390107129)],[(76025880,1403702165)],[(87484457,1415982563)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w76 := 107737340::w75
set_option maxRecDepth 14000 in
private def test76 : check 107737340 band75 [] band76=true := by decide +kernel
theorem good76 : Valid w76 band76 := next_valid _ _ good75 (empty_valid _) test76
def band77 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,148595553)],[(2094317,256332893)],[(1796974,359835380)],[(1664574,455243901)],[(1625470,544900829)],[(1737921,630870566)],[(2020438,711524227)],[(2258117,787112255)],[(2625876,856321889)],[(3211149,921019401)],[(3819727,982833916)],[(4550860,1043243613)],[(5247412,1096984937)],[(6470462,1146999990)],[(7595736,1189075153)],[(8837457,1229066507)],[(10198523,1268045473)],[(11975044,1305057448)],[(14091985,1335765993)],[(16392152,1362492026)],[(19087753,1388470524)],[(22837521,1413001105)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w77 := 116595554::w76
set_option maxRecDepth 14000 in
private def test77 : check 116595554 band76 [] band77=true := by decide +kernel
theorem good77 : Valid w77 band77 := next_valid _ _ good76 (empty_valid _) test77
def band78 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,160423602)],[(2094317,277019156)],[(1796974,384756496)],[(1664574,488258983)],[(1625470,583667504)],[(1737921,673324432)],[(2020438,759294169)],[(2258117,839947830)],[(2625876,915535858)],[(3211149,984745492)],[(3819727,1049443004)],[(4550860,1111257519)],[(5247412,1171667216)],[(6470462,1225408540)],[(7595736,1275423593)],[(8837457,1317498756)],[(10198523,1357490110)],[(11975044,1396469076)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w78 := 128423603::w77
set_option maxRecDepth 14000 in
private def test78 : check 128423603 band77 [] band78=true := by decide +kernel
theorem good78 : Valid w78 band78 := next_valid _ _ good77 (empty_valid _) test78
def band79 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,162893216)],[(2094317,291316819)],[(1796974,407912373)],[(1664574,515649713)],[(1625470,619152200)],[(1737921,714560721)],[(2020438,804217649)],[(2258117,890187386)],[(2625876,970841047)],[(3211149,1046429075)],[(3819727,1115638709)],[(4550860,1180336221)],[(5247412,1242150736)],[(6470462,1302560433)],[(7595736,1356301757)],[(8837457,1406316810)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w79 := 130893217::w78
set_option maxRecDepth 14000 in
private def test79 : check 130893217 band78 [] band79=true := by decide +kernel
theorem good79 : Valid w79 band79 := next_valid _ _ good78 (empty_valid _) test79
def band80 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,175779787)],[(2094317,306673004)],[(1796974,435096607)],[(1664574,551692161)],[(1625470,659429501)],[(1737921,762931988)],[(2020438,858340509)],[(2258117,947997437)],[(2625876,1033967174)],[(3211149,1114620835)],[(3819727,1190208863)],[(4550860,1259418497)],[(5247412,1324116009)],[(6470462,1385930524)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
set_option maxRecDepth 14000 in
private def test80 : check 143779788 band79 [] band80=true := by decide +kernel
theorem good80 : Valid w80 band80 := next_valid _ _ good79 (empty_valid _) test80
def band81 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,178467187)],[(2094317,322246975)],[(1796974,453140192)],[(1664574,581563795)],[(1625470,698159349)],[(1737921,805896689)],[(2020438,909399176)],[(2258117,1004807697)],[(2625876,1094464625)],[(3211149,1180434362)],[(3819727,1261088023)],[(4550860,1336676051)],[(5247412,1405885685)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w81 := 146467188::w80
set_option maxRecDepth 14000 in
private def test81 : check 146467188 band80 [] band81=true := by decide +kernel
theorem good81 : Valid w81 band81 := next_valid _ _ good80 (empty_valid _) test81
def band82 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,186755765)],[(2094317,333222953)],[(1796974,477002741)],[(1664574,607895958)],[(1625470,736319561)],[(1737921,852915115)],[(2020438,960652455)],[(2258117,1064154942)],[(2625876,1159563463)],[(3211149,1249220391)],[(3819727,1335190128)],[(4550860,1415843789)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w82 := 154755766::w81
set_option maxRecDepth 14000 in
private def test82 : check 154755766 band81 [] band82=true := by decide +kernel
theorem good82 : Valid w82 band82 := next_valid _ _ good81 (empty_valid _) test82
def band83 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,192473624)],[(2094317,347229390)],[(1796974,493696578)],[(1664574,637476366)],[(1625470,768369583)],[(1737921,896793186)],[(2020438,1013388740)],[(2258117,1121126080)],[(2625876,1224628567)],[(3211149,1320037088)],[(3819727,1409694016)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w83 := 160473625::w82
set_option maxRecDepth 14000 in
private def test83 : check 160473625 band82 [] band83=true := by decide +kernel
theorem good83 : Valid w83 band83 := next_valid _ _ good82 (empty_valid _) test83
def band84 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,201345679)],[(2094317,361819304)],[(1796974,516575070)],[(1664574,663042258)],[(1625470,806822046)],[(1737921,937715263)],[(2020438,1066138866)],[(2258117,1182734420)],[(2625876,1290471760)],[(3211149,1393974247)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w84 := 169345680::w83
set_option maxRecDepth 14000 in
private def test84 : check 169345680 band83 [] band84=true := by decide +kernel
theorem good84 : Valid w84 band84 := next_valid _ _ good83 (empty_valid _) test84
def band85 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,213741269)],[(2094317,383086949)],[(1796974,543560574)],[(1664574,698316340)],[(1625470,844783528)],[(1737921,988563316)],[(2020438,1119456533)],[(2258117,1247880136)],[(2625876,1364475690)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w85 := 181741270::w84
set_option maxRecDepth 14000 in
private def test85 : check 181741270 band84 [] band85=true := by decide +kernel
theorem good85 : Valid w85 band85 := next_valid _ _ good84 (empty_valid _) test85
def band86 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,220188230)],[(2094317,401929500)],[(1796974,571275180)],[(1664574,731748805)],[(1625470,886504571)],[(1737921,1032971759)],[(2020438,1176751547)],[(2258117,1307644764)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w86 := 188188231::w85
set_option maxRecDepth 14000 in
private def test86 : check 188188231 band85 [] band86=true := by decide +kernel
theorem good86 : Valid w86 band86 := next_valid _ _ good85 (empty_valid _) test86
def band87 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,223475283)],[(2094317,411663514)],[(1796974,593404784)],[(1664574,762750464)],[(1625470,923224089)],[(1737921,1077979855)],[(2020438,1224447043)],[(2258117,1368226831)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w87 := 191475284::w86
set_option maxRecDepth 14000 in
private def test87 : check 191475284 band86 [] band87=true := by decide +kernel
theorem good87 : Valid w87 band87 := next_valid _ _ good86 (empty_valid _) test87
def band88 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382)],[(2094317,421653666)],[(1796974,609841897)],[(1664574,791583167)],[(1625470,960928847)],[(1737921,1121402472)],[(2020438,1276158238)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w88 := 198178383::w87
set_option maxRecDepth 14000 in
private def test88 : check 198178383 band87 [] band88=true := by decide +kernel
theorem good88 : Valid w88 band88 := next_valid _ _ good87 (empty_valid _) test88
end PrimeFourthCover.Grow

namespace PrimeFourthCover.Grow
def band89 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,251346551)],[(2094317,449524934)],[(1796974,641000218)],[(1664574,829188449)],[(1625470,1010929719)],[(1737921,1180275399)],[(2020438,1340749024)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w89 := 219346552::w88
set_option maxRecDepth 14000 in
private def test89 : check 219346552 band88 [] band89=true := by decide +kernel
theorem good89 : Valid w89 band89 := next_valid _ _ good88 (empty_valid _) test89
def band90 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,266371393)],[(2094317,464549776),(469694506,485717945)],[(1796974,683896328)],[(1664574,875371612)],[(1625470,1063559843)],[(1737921,1245301113)],[(2020438,1414646793)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w90 := 234371394::w89
set_option maxRecDepth 14000 in
private def test90 : check 234371394 band89 [] band90=true := by decide +kernel
theorem good90 : Valid w90 band90 := next_valid _ _ good89 (empty_valid _) test90
def band91 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868)],[(2094317,508538262)],[(1796974,706716645),(711861375,727884814)],[(1664574,926063197)],[(1625470,1117538481)],[(1737921,1305726712)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w91 := 242166869::w90
set_option maxRecDepth 14000 in
private def test91 : check 242166869 band90 [] band91=true := by decide +kernel
theorem good91 : Valid w91 band91 := next_valid _ _ good90 (empty_valid _) test91
def band92 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,290339574)],[(2094317,532506443)],[(1796974,766877837)],[(1664574,965056220),(970200950,986224389)],[(1625470,1184402772)],[(1737921,1375878056)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w92 := 258339575::w91
set_option maxRecDepth 14000 in
private def test92 : check 258339575 band91 [] band92=true := by decide +kernel
theorem good92 : Valid w92 band92 := next_valid _ _ good91 (empty_valid _) test92
def band93 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,298723141)],[(2094317,540890010),(541039277,557062716)],[(1796974,799229585)],[(1664574,1033600979)],[(1625470,1231779362),(1236924092,1252947531)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w93 := 266723142::w92
set_option maxRecDepth 14000 in
private def test93 : check 266723142 band92 [] band93=true := by decide +kernel
theorem good93 : Valid w93 band93 := next_valid _ _ good92 (empty_valid _) test93
def band94 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018)],[(2094317,578402160)],[(1796974,820569029),(820718296,836741735)],[(1664574,1078908604)],[(1625470,1313279998)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w94 := 279679019::w93
set_option maxRecDepth 14000 in
private def test94 : check 279679019 band93 [] band94=true := by decide +kernel
theorem good94 : Valid w94 band94 := next_valid _ _ good93 (empty_valid _) test94
def band95 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,339000901)],[(2094317,581167770),(581317037,618679920)],[(1796974,885403062)],[(1664574,1127569931),(1127719198,1143742637)],[(1625470,1385909506)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w95 := 307000902::w94
set_option maxRecDepth 14000 in
private def test95 : check 307000902 band94 [] band95=true := by decide +kernel
theorem good95 : Valid w95 band95 := next_valid _ _ good94 (empty_valid _) test95
def band96 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140)],[(2094317,623421159),(634719603,650743042)],[(1796974,892909911),(893059178,930422061)],[(1664574,1197145203)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w96 := 311742141::w95
set_option maxRecDepth 14000 in
private def test96 : check 311742141 band95 [] band96=true := by decide +kernel
theorem good96 : Valid w96 band96 := next_valid _ _ good95 (empty_valid _) test96
def band97 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140),(372902259,388925698)],[(2094317,631092567),(631241834,668604717),(679903161,700667839)],[(1796974,980346858),(991645302,1007668741)],[(1664574,1249835610),(1249984877,1287347760)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w97 := 356925699::w96
set_option maxRecDepth 14000 in
private def test97 : check 356925699 band96 [] band97=true := by decide +kernel
theorem good97 : Valid w97 band97 := next_valid _ _ good96 (empty_valid _) test97
def band98 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140),(372902259,388925698),(389001667,405025106)],[(2094317,716767247),(745927366,761950805)],[(1796974,1041629824),(1052928268,1073692946)],[(1664574,1353371965),(1364670409,1380693848)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w98 := 373025107::w97
set_option maxRecDepth 14000 in
private def test98 : check 373025107 band97 [] band98=true := by decide +kernel
theorem good98 : Valid w98 band98 := next_valid _ _ good97 (empty_valid _) test98
def band99 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140),(372902259,388925698),(389001667,405025106),(417036735,433060174)],[(2094317,716767247),(724037637,744802315),(745927366,761950805),(773962434,789985873),(790061842,806085281)],[(1796974,1117827422),(1146987541,1163010980)],[(1664574,1417710523)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w99 := 401060175::w98
set_option maxRecDepth 14000 in
private def test99 : check 401060175 band98 [] band99=true := by decide +kernel
theorem good99 : Valid w99 band99 := next_valid _ _ good98 (empty_valid _) test99
def band100 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140),(372902259,388925698),(389001667,405025106),(417036735,433060174),(434598839,450622278)],[(2094317,762364419),(773962434,789985873),(790061842,807547977),(807623946,823647385),(835659014,851682453)],[(1796974,1135389526),(1142659916,1163424594),(1164549645,1180573084),(1192584713,1208608152),(1208684121,1224707560)],[(1664574,1417710523)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w100 := 418622279::w99
set_option maxRecDepth 14000 in
private def test100 : check 418622279 band99 [] band100=true := by decide +kernel
theorem good100 : Valid w100 band100 := next_valid _ _ good99 (empty_valid _) test100
def band101 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140),(372902259,388925698),(389001667,405025106),(417036735,433060174),(434598839,450622278),(452731498,468754937)],[(2094317,789985873),(790061842,807547977),(807623946,825680636),(825756605,851682453),(853791673,869815112),(871353777,887377216)],[(1796974,1208608152),(1208684121,1226740811),(1226816780,1244302915),(1244378884,1260402323),(1272413952,1288437391)],[(1664574,1417710523)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w101 := 436754938::w100
set_option maxRecDepth 14000 in
private def test101 : check 436754938 band100 [] band101=true := by decide +kernel
theorem good101 : Valid w101 band101 := next_valid _ _ good100 (empty_valid _) test101
def band102 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140),(372902259,388925698),(389001667,405025106),(417036735,433060174),(434598839,450622278),(452731498,474928056)],[(2094317,789985873),(790061842,807547977),(807623946,851682453),(853791673,893550335),(895659555,911682994)],[(1796974,1268608693),(1268684662,1294610510),(1296719730,1312743169),(1314281834,1330305273)],[(1664574,1417710523)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w102 := 442928057::w101
set_option maxRecDepth 14000 in
private def test102 : check 442928057 band101 [] band102=true := by decide +kernel
theorem good102 : Valid w102 band102 := next_valid _ _ good101 (empty_valid _) test102
def band103 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140),(372902259,388925698),(389001667,405025106),(417036735,433060174),(434598839,450622278),(452731498,474928056),(477817056,493840495)],[(2094317,807547977),(807623946,894900670),(895659555,912462774),(914571994,936768552)],[(1796974,1313522949),(1314281834,1355390831),(1357500051,1373523490)],[(1664574,1417710523)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w103 := 461840496::w102
set_option maxRecDepth 14000 in
private def test103 : check 461840496 band102 [] band103=true := by decide +kernel
theorem good103 : Valid w103 band103 := next_valid _ _ good102 (empty_valid _) test103
def band104 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140),(372902259,388925698),(389001667,405025106),(417036735,433060174),(434598839,450622278),(452731498,474928056),(477817056,493840495),(510675709,526699148)],[(2094317,807547977),(807623946,945321427),(947430647,969627205),(972516205,988539644)],[(1796974,1389599819),(1390358704,1407161923),(1409271143,1417710523)],[(1664574,1417710523)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w104 := 494699149::w103
set_option maxRecDepth 14000 in
private def test104 : check 494699149 band103 [] band104=true := by decide +kernel
theorem good104 : Valid w104 band104 := next_valid _ _ good103 (empty_valid _) test104
end PrimeFourthCover.Grow

namespace PrimeFourthCover.Grow
def band105 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140),(372902259,388925698),(389001667,405025106),(417036735,433060174),(434598839,450622278),(452731498,474928056),(477817056,493840495),(510675709,526699148),(531214140,547237579)],[(2094317,990165636),(993054636,1009078075),(1025913289,1041936728)],[(1796974,1417710523)],[(1664574,1417710523)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w105 := 515237580::w104
set_option maxRecDepth 14000 in
private def test105 : check 515237580 band104 [] band105=true := by decide +kernel
theorem good105 : Valid w105 band105 := next_valid _ _ good104 (empty_valid _) test105
def band106 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140),(372902259,388925698),(389001667,405025106),(417036735,433060174),(434598839,450622278),(452731498,474928056),(477817056,493840495),(510675709,526699148),(531214140,547237579),(552385550,568408989)],[(2094317,1011337046),(1014226046,1041936728),(1047084699,1063108138),(1067623130,1083646569)],[(1796974,1417710523)],[(1664574,1417710523)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w106 := 536408990::w105
set_option maxRecDepth 14000 in
private def test106 : check 536408990 band105 [] band106=true := by decide +kernel
theorem good106 : Valid w106 band106 := next_valid _ _ good105 (empty_valid _) test106
def band107 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140),(372902259,388925698),(389001667,405025106),(417036735,433060174),(434598839,450622278),(452731498,474928056),(477817056,493840495),(510675709,526699148),(531214140,547237579),(552385550,575609009)],[(2094317,1041936728),(1047084699,1090846589),(1095994560,1112017999)],[(1796974,1417710523)],[(1664574,1417710523)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w107 := 543609010::w106
set_option maxRecDepth 14000 in
private def test107 : check 543609010 band106 [] band107=true := by decide +kernel
theorem good107 : Valid w107 band107 := next_valid _ _ good106 (empty_valid _) test107
def band108 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140),(372902259,388925698),(389001667,405025106),(417036735,433060174),(434598839,450622278),(452731498,474928056),(477817056,493840495),(510675709,526699148),(531214140,547237579),(552385550,575609009),(581621000,597644439)],[(2094317,1041936728),(1043461496,1092343588),(1095994560,1112882019),(1118029990,1141253449)],[(1796974,1417710523)],[(1664574,1417710523)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w108 := 565644440::w107
set_option maxRecDepth 14000 in
private def test108 : check 565644440 band107 [] band108=true := by decide +kernel
theorem good108 : Valid w108 band108 := next_valid _ _ good107 (empty_valid _) test108
def band109 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140),(372902259,388925698),(389001667,405025106),(417036735,433060174),(434598839,450622278),(452731498,474928056),(477817056,493840495),(510675709,526699148),(531214140,547237579),(552385550,575609009),(581621000,597644439),(604319649,620343088)],[(2094317,1092343588),(1095994560,1115042237),(1118029990,1163952098),(1169964089,1185987528)],[(1796974,1417710523)],[(1664574,1417710523)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w109 := 588343089::w108
set_option maxRecDepth 14000 in
private def test109 : check 588343089 band108 [] band109=true := by decide +kernel
theorem good109 : Valid w109 band109 := next_valid _ _ good108 (empty_valid _) test109
def band110 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140),(372902259,388925698),(389001667,405025106),(417036735,433060174),(434598839,450622278),(452731498,474928056),(477817056,493840495),(510675709,526699148),(531214140,547237579),(552385550,575609009),(581621000,597644439),(604319649,635850477)],[(2094317,1201494917),(1208170127,1224193566)],[(1796974,1417710523)],[(1664574,1417710523)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w110 := 603850478::w109
set_option maxRecDepth 14000 in
private def test110 : check 603850478 band109 [] band110=true := by decide +kernel
theorem good110 : Valid w110 band110 := next_valid _ _ good109 (empty_valid _) test110
def band111 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140),(372902259,388925698),(389001667,405025106),(417036735,433060174),(434598839,450622278),(452731498,474928056),(477817056,493840495),(510675709,526699148),(531214140,547237579),(552385550,575609009),(581621000,597644439),(604319649,643718132)],[(2094317,1247568610)],[(1796974,1417710523)],[(1664574,1417710523)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w111 := 611718133::w110
set_option maxRecDepth 14000 in
private def test111 : check 611718133 band110 [] band111=true := by decide +kernel
theorem good111 : Valid w111 band111 := next_valid _ _ good110 (empty_valid _) test111
def band112 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140),(372902259,388925698),(389001667,405025106),(417036735,433060174),(434598839,450622278),(452731498,474928056),(477817056,493840495),(510675709,526699148),(531214140,547237579),(552385550,575609009),(581621000,597644439),(604319649,643718132),(676527318,692550757)],[(2094317,1258195197),(1264870407,1304268890)],[(1796974,1417710523)],[(1664574,1417710523)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w112 := 660550758::w111
set_option maxRecDepth 14000 in
private def test112 : check 660550758 band111 [] band112=true := by decide +kernel
theorem good112 : Valid w112 band112 := next_valid _ _ good111 (empty_valid _) test112
def band113 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140),(372902259,388925698),(389001667,405025106),(417036735,433060174),(434598839,450622278),(452731498,474928056),(477817056,493840495),(510675709,526699148),(531214140,547237579),(552385550,575609009),(581621000,597644439),(604319649,643718132),(676527318,692550757),(719406544,735429983)],[(2094317,1304268890),(1307749633,1347148116),(1379957302,1395980741)],[(1796974,1417710523)],[(1664574,1417710523)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w113 := 703429984::w112
set_option maxRecDepth 14000 in
private def test113 : check 703429984 band112 [] band113=true := by decide +kernel
theorem good113 : Valid w113 band113 := next_valid _ _ good112 (empty_valid _) test113
def band114 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140),(372902259,388925698),(389001667,405025106),(417036735,433060174),(434598839,450622278),(452731498,474928056),(477817056,493840495),(510675709,526699148),(531214140,547237579),(552385550,575609009),(581621000,597644439),(604319649,643718132),(676527318,692550757),(719406544,744250314)],[(2094317,1355968447),(1379957302,1404801072)],[(1796974,1417710523)],[(1664574,1417710523)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w114 := 712250315::w113
set_option maxRecDepth 14000 in
private def test114 : check 712250315 band113 [] band114=true := by decide +kernel
theorem good114 : Valid w114 band114 := next_valid _ _ good113 (empty_valid _) test114
def band115 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140),(372902259,388925698),(389001667,405025106),(417036735,433060174),(434598839,450622278),(452731498,474928056),(477817056,493840495),(510675709,526699148),(531214140,547237579),(552385550,575609009),(581621000,597644439),(604319649,643718132),(676527318,692550757),(719406544,744250314),(746116122,762139561)],[(2094317,1373857694),(1379957302,1404801072),(1406666880,1417710523)],[(1796974,1417710523)],[(1664574,1417710523)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w115 := 730139562::w114
set_option maxRecDepth 14000 in
private def test115 : check 730139562 band114 [] band115=true := by decide +kernel
theorem good115 : Valid w115 band115 := next_valid _ _ good114 (empty_valid _) test115
def band116 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140),(372902259,388925698),(389001667,405025106),(417036735,433060174),(434598839,450622278),(452731498,474928056),(477817056,493840495),(510675709,526699148),(531214140,547237579),(552385550,575609009),(581621000,597644439),(604319649,643718132),(676527318,692550757),(719406544,744250314),(746116122,762139561),(773579207,789602646)],[(2094317,1404801072),(1406666880,1417710523)],[(1796974,1417710523)],[(1664574,1417710523)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w116 := 757602647::w115
set_option maxRecDepth 14000 in
private def test116 : check 757602647 band115 [] band116=true := by decide +kernel
theorem good116 : Valid w116 band116 := next_valid _ _ good115 (empty_valid _) test116
def band117 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140),(372902259,388925698),(389001667,405025106),(417036735,433060174),(434598839,450622278),(452731498,474928056),(477817056,493840495),(510675709,526699148),(531214140,547237579),(552385550,575609009),(581621000,597644439),(604319649,643718132),(676527318,692550757),(719406544,744250314),(746116122,762139561),(773579207,789602646),(801809839,817833278)],[(2094317,1417710523)],[(1796974,1417710523)],[(1664574,1417710523)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w117 := 785833279::w116
set_option maxRecDepth 14000 in
private def test117 : check 785833279 band116 [] band117=true := by decide +kernel
theorem good117 : Valid w117 band117 := next_valid _ _ good116 (empty_valid _) test117
def band118 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140),(372902259,388925698),(389001667,405025106),(417036735,433060174),(434598839,450622278),(452731498,474928056),(477817056,493840495),(510675709,526699148),(531214140,547237579),(552385550,575609009),(581621000,597644439),(604319649,643718132),(676527318,692550757),(719406544,744250314),(746116122,762139561),(773579207,789602646),(801809839,827416500)],[(2094317,1417710523)],[(1796974,1417710523)],[(1664574,1417710523)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w118 := 795416501::w117
set_option maxRecDepth 14000 in
private def test118 : check 795416501 band117 [] band118=true := by decide +kernel
theorem good118 : Valid w118 band118 := next_valid _ _ good117 (empty_valid _) test118
def band119 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140),(372902259,388925698),(389001667,405025106),(417036735,433060174),(434598839,450622278),(452731498,474928056),(477817056,493840495),(510675709,526699148),(531214140,547237579),(552385550,575609009),(581621000,597644439),(604319649,643718132),(676527318,692550757),(719406544,744250314),(746116122,762139561),(773579207,789602646),(801809839,827416500),(870746056,886769495)],[(2094317,1417710523)],[(1796974,1417710523)],[(1664574,1417710523)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w119 := 854769496::w118
set_option maxRecDepth 14000 in
private def test119 : check 854769496 band118 [] band119=true := by decide +kernel
theorem good119 : Valid w119 band119 := next_valid _ _ good118 (empty_valid _) test119
def band120 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140),(372902259,388925698),(389001667,405025106),(417036735,433060174),(434598839,450622278),(452731498,474928056),(477817056,493840495),(510675709,526699148),(531214140,547237579),(552385550,575609009),(581621000,597644439),(604319649,643718132),(676527318,692550757),(719406544,744250314),(746116122,762139561),(773579207,789602646),(801809839,827416500),(870746056,886769495),(891249361,907272800)],[(2094317,1417710523)],[(1796974,1417710523)],[(1664574,1417710523)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w120 := 875272801::w119
set_option maxRecDepth 14000 in
private def test120 : check 875272801 band119 [] band120=true := by decide +kernel
theorem good120 : Valid w120 band120 := next_valid _ _ good119 (empty_valid _) test120
end PrimeFourthCover.Grow

namespace PrimeFourthCover.Grow
def band121 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140),(372902259,388925698),(389001667,405025106),(417036735,433060174),(434598839,450622278),(452731498,474928056),(477817056,493840495),(510675709,526699148),(531214140,547237579),(552385550,575609009),(581621000,597644439),(604319649,643718132),(676527318,692550757),(719406544,744250314),(746116122,762139561),(773579207,789602646),(801809839,827416500),(870746056,886769495),(891249361,907272800),(922693173,938716612)],[(2094317,1417710523)],[(1796974,1417710523)],[(1664574,1417710523)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w121 := 906716613::w120
set_option maxRecDepth 14000 in
private def test121 : check 906716613 band120 [] band121=true := by decide +kernel
theorem good121 : Valid w121 band121 := next_valid _ _ good120 (empty_valid _) test121
def band122 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140),(372902259,388925698),(389001667,405025106),(417036735,433060174),(434598839,450622278),(452731498,474928056),(477817056,493840495),(510675709,526699148),(531214140,547237579),(552385550,575609009),(581621000,597644439),(604319649,643718132),(676527318,692550757),(719406544,744250314),(746116122,762139561),(773579207,789602646),(801809839,827416500),(870746056,886769495),(891249361,907272800),(922693173,938716612),(965926999,981950438)],[(2094317,1417710523)],[(1796974,1417710523)],[(1664574,1417710523)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w122 := 949950439::w121
set_option maxRecDepth 14000 in
private def test122 : check 949950439 band121 [] band122=true := by decide +kernel
theorem good122 : Valid w122 band122 := next_valid _ _ good121 (empty_valid _) test122
def band123 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140),(372902259,388925698),(389001667,405025106),(417036735,433060174),(434598839,450622278),(452731498,474928056),(477817056,493840495),(510675709,526699148),(531214140,547237579),(552385550,575609009),(581621000,597644439),(604319649,643718132),(676527318,692550757),(719406544,744250314),(746116122,762139561),(773579207,789602646),(801809839,827416500),(870746056,886769495),(891249361,907272800),(922693173,938716612),(965926999,981950438),(1022122155,1038145594)],[(2094317,1417710523)],[(1796974,1417710523)],[(1664574,1417710523)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w123 := 1006145595::w122
set_option maxRecDepth 14000 in
private def test123 : check 1006145595 band122 [] band123=true := by decide +kernel
theorem good123 : Valid w123 band123 := next_valid _ _ good122 (empty_valid _) test123
def band124 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140),(372902259,388925698),(389001667,405025106),(417036735,433060174),(434598839,450622278),(452731498,474928056),(477817056,493840495),(510675709,526699148),(531214140,547237579),(552385550,575609009),(581621000,597644439),(604319649,643718132),(676527318,692550757),(719406544,744250314),(746116122,762139561),(773579207,789602646),(801809839,827416500),(870746056,886769495),(891249361,907272800),(922693173,938716612),(965926999,981950438),(1022122155,1038145594),(1068844009,1084867448)],[(2094317,1417710523)],[(1796974,1417710523)],[(1664574,1417710523)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w124 := 1052867449::w123
set_option maxRecDepth 14000 in
private def test124 : check 1052867449 band123 [] band124=true := by decide +kernel
theorem good124 : Valid w124 band124 := next_valid _ _ good123 (empty_valid _) test124
def band125 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140),(372902259,388925698),(389001667,405025106),(417036735,433060174),(434598839,450622278),(452731498,474928056),(477817056,493840495),(510675709,526699148),(531214140,547237579),(552385550,575609009),(581621000,597644439),(604319649,643718132),(676527318,692550757),(719406544,744250314),(746116122,762139561),(773579207,789602646),(801809839,827416500),(870746056,886769495),(891249361,907272800),(922693173,938716612),(965926999,981950438),(1022122155,1038145594),(1068844009,1084867448),(1129512708,1145536147)],[(2094317,1417710523)],[(1796974,1417710523)],[(1664574,1417710523)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w125 := 1113536148::w124
set_option maxRecDepth 14000 in
private def test125 : check 1113536148 band124 [] band125=true := by decide +kernel
theorem good125 : Valid w125 band125 := next_valid _ _ good124 (empty_valid _) test125
def band126 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140),(372902259,388925698),(389001667,405025106),(417036735,433060174),(434598839,450622278),(452731498,474928056),(477817056,493840495),(510675709,526699148),(531214140,547237579),(552385550,575609009),(581621000,597644439),(604319649,643718132),(676527318,692550757),(719406544,744250314),(746116122,762139561),(773579207,789602646),(801809839,827416500),(870746056,886769495),(891249361,907272800),(922693173,938716612),(965926999,981950438),(1022122155,1038145594),(1068844009,1084867448),(1129512708,1145536147),(1179905326,1195928765)],[(2094317,1417710523)],[(1796974,1417710523)],[(1664574,1417710523)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w126 := 1163928766::w125
set_option maxRecDepth 14000 in
private def test126 : check 1163928766 band125 [] band126=true := by decide +kernel
theorem good126 : Valid w126 band126 := next_valid _ _ good125 (empty_valid _) test126
def band127 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140),(372902259,388925698),(389001667,405025106),(417036735,433060174),(434598839,450622278),(452731498,474928056),(477817056,493840495),(510675709,526699148),(531214140,547237579),(552385550,575609009),(581621000,597644439),(604319649,643718132),(676527318,692550757),(719406544,744250314),(746116122,762139561),(773579207,789602646),(801809839,827416500),(870746056,886769495),(891249361,907272800),(922693173,938716612),(965926999,981950438),(1022122155,1038145594),(1068844009,1084867448),(1129512708,1145536147),(1179905326,1195928765),(1218807683,1234831122)],[(2094317,1417710523)],[(1796974,1417710523)],[(1664574,1417710523)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w127 := 1202831123::w126
set_option maxRecDepth 14000 in
private def test127 : check 1202831123 band126 [] band127=true := by decide +kernel
theorem good127 : Valid w127 band127 := next_valid _ _ good126 (empty_valid _) test127
def band128 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140),(372902259,388925698),(389001667,405025106),(417036735,433060174),(434598839,450622278),(452731498,474928056),(477817056,493840495),(510675709,526699148),(531214140,547237579),(552385550,575609009),(581621000,597644439),(604319649,643718132),(676527318,692550757),(719406544,744250314),(746116122,762139561),(773579207,789602646),(801809839,827416500),(870746056,886769495),(891249361,907272800),(922693173,938716612),(965926999,981950438),(1022122155,1038145594),(1068844009,1084867448),(1129512708,1145536147),(1179905326,1195928765),(1218807683,1234831122),(1258677171,1274700610)],[(2094317,1417710523)],[(1796974,1417710523)],[(1664574,1417710523)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w128 := 1242700611::w127
set_option maxRecDepth 14000 in
private def test128 : check 1242700611 band127 [] band128=true := by decide +kernel
theorem good128 : Valid w128 band128 := next_valid _ _ good127 (empty_valid _) test128
def band129 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140),(372902259,388925698),(389001667,405025106),(417036735,433060174),(434598839,450622278),(452731498,474928056),(477817056,493840495),(510675709,526699148),(531214140,547237579),(552385550,575609009),(581621000,597644439),(604319649,643718132),(676527318,692550757),(719406544,744250314),(746116122,762139561),(773579207,789602646),(801809839,827416500),(870746056,886769495),(891249361,907272800),(922693173,938716612),(965926999,981950438),(1022122155,1038145594),(1068844009,1084867448),(1129512708,1145536147),(1179905326,1195928765),(1218807683,1234831122),(1258677171,1274700610),(1285801970,1301825409)],[(2094317,1417710523)],[(1796974,1417710523)],[(1664574,1417710523)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w129 := 1269825410::w128
set_option maxRecDepth 14000 in
private def test129 : check 1269825410 band128 [] band129=true := by decide +kernel
theorem good129 : Valid w129 band129 := next_valid _ _ good128 (empty_valid _) test129
def band130 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140),(372902259,388925698),(389001667,405025106),(417036735,433060174),(434598839,450622278),(452731498,474928056),(477817056,493840495),(510675709,526699148),(531214140,547237579),(552385550,575609009),(581621000,597644439),(604319649,643718132),(676527318,692550757),(719406544,744250314),(746116122,762139561),(773579207,789602646),(801809839,827416500),(870746056,886769495),(891249361,907272800),(922693173,938716612),(965926999,981950438),(1022122155,1038145594),(1068844009,1084867448),(1129512708,1145536147),(1179905326,1195928765),(1218807683,1234831122),(1258677171,1274700610),(1285801970,1301825409),(1341381260,1357404699)],[(2094317,1417710523)],[(1796974,1417710523)],[(1664574,1417710523)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w130 := 1325404700::w129
set_option maxRecDepth 14000 in
private def test130 : check 1325404700 band129 [] band130=true := by decide +kernel
theorem good130 : Valid w130 band130 := next_valid _ _ good129 (empty_valid _) test130
def band131 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140),(372902259,388925698),(389001667,405025106),(417036735,433060174),(434598839,450622278),(452731498,474928056),(477817056,493840495),(510675709,526699148),(531214140,547237579),(552385550,575609009),(581621000,597644439),(604319649,643718132),(676527318,692550757),(719406544,744250314),(746116122,762139561),(773579207,789602646),(801809839,827416500),(870746056,886769495),(891249361,907272800),(922693173,938716612),(965926999,981950438),(1022122155,1038145594),(1068844009,1084867448),(1129512708,1145536147),(1179905326,1195928765),(1218807683,1234831122),(1258677171,1274700610),(1285801970,1301825409),(1341381260,1357404699),(1384248045,1400271484)],[(2094317,1417710523)],[(1796974,1417710523)],[(1664574,1417710523)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w131 := 1368271485::w130
set_option maxRecDepth 14000 in
private def test131 : check 1368271485 band130 [] band131=true := by decide +kernel
theorem good131 : Valid w131 band131 := next_valid _ _ good130 (empty_valid _) test131
def band132 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[(3570396,3884464),(4125174,12705559),(35911354,230178382),(235323112,274166868),(274316135,311679018),(322977462,343742140),(372902259,388925698),(389001667,405025106),(417036735,433060174),(434598839,450622278),(452731498,474928056),(477817056,493840495),(510675709,526699148),(531214140,547237579),(552385550,575609009),(581621000,597644439),(604319649,643718132),(676527318,692550757),(719406544,744250314),(746116122,762139561),(773579207,789602646),(801809839,827416500),(870746056,886769495),(891249361,907272800),(922693173,938716612),(965926999,981950438),(1022122155,1038145594),(1068844009,1084867448),(1129512708,1145536147),(1179905326,1195928765),(1218807683,1234831122),(1258677171,1274700610),(1285801970,1301825409),(1341381260,1357404699),(1384248045,1400271484),(1413397946,1417710523)],[(2094317,1417710523)],[(1796974,1417710523)],[(1664574,1417710523)],[(1625470,1417710523)],[(1737921,1417710523)],[(2020438,1417710523)],[(2258117,1417710523)],[(2625876,1417710523)],[(3211149,1417710523)],[(3819727,1417710523)],[(4550860,1417710523)],[(5247412,1417710523)],[(6470462,1417710523)],[(7595736,1417710523)],[(8837457,1417710523)],[(10198523,1417710523)],[(11975044,1417710523)],[(14091985,1417710523)],[(16392152,1417710523)],[(19087753,1417710523)],[(22837521,1417710523)],[(27808395,1417710523)],[(33589595,1417710523)],[(39865172,1417710523)],[(46399502,1417710523)],[(54658333,1417710523)],[(64962389,1417710523)],[(76025880,1417710523)],[(87484457,1417710523)],[(99764855,1417710523)],[(113359891,1417710523)],[(127415735,1417710523)],[(143953760,1417710523)],[(162130720,1417710523)],[(142836280,158859719),(182065514,1417710523)],[(162771074,1417710523)],[(184588217,1417710523)],[(207061469,1417710523)],[(231592050,1417710523)],[(257570548,1417710523)],[(284296581,1417710523)],[(315005126,1417710523)],[(352017101,1417710523)],[(390996067,1417710523)],[(430987421,1417710523)],[(473062584,1417710523)],[(523077637,1417710523)],[(576818961,1417710523)],[(637228658,1417710523)],[(699043173,1417710523)],[(763740685,1417710523)],[(832950319,1417710523)],[(908538347,1417710523)],[(989192008,1417710523)],[(1075161745,1417710523)],[(1164818673,1417710523)],[(1260227194,1417710523)],[(1363729681,1417710523)]]
def w132 := 1397421386::w131
set_option maxRecDepth 14000 in
private def test132 : check 1397421386 band131 [] band132=true := by decide +kernel
theorem good132 : Valid w132 band132 := next_valid _ _ good131 (empty_valid _) test132
end PrimeFourthCover.Grow

namespace PrimeFourthCover.Grow
open PrimeFourthBand PrimeFourthRows
private theorem end_weights : weights=w132 := by rw [weights,primes_explicit];decide +kernel
private theorem last_ok : Valid weights band132 := end_weights.symm ▸ good132
theorem upper10 (q : ℕ) (lo : 2094317≤q) (hi : q≤1417710523) : Reach 10 q := finish _ last_ok _ 2094317 1417710523 (by decide +kernel) q lo hi hi
theorem upper11 (q : ℕ) (lo : 1796974≤q) (hi : q≤1417710523) : Reach 11 q := finish _ last_ok _ 1796974 1417710523 (by decide +kernel) q lo hi hi
theorem upper12 (q : ℕ) (lo : 1664574≤q) (hi : q≤1417710523) : Reach 12 q := finish _ last_ok _ 1664574 1417710523 (by decide +kernel) q lo hi hi
theorem upper13 (q : ℕ) (lo : 1625470≤q) (hi : q≤1417710523) : Reach 13 q := finish _ last_ok _ 1625470 1417710523 (by decide +kernel) q lo hi hi
theorem upper14 (q : ℕ) (lo : 1737921≤q) (hi : q≤1417710523) : Reach 14 q := finish _ last_ok _ 1737921 1417710523 (by decide +kernel) q lo hi hi
theorem upper15 (q : ℕ) (lo : 2020438≤q) (hi : q≤1417710523) : Reach 15 q := finish _ last_ok _ 2020438 1417710523 (by decide +kernel) q lo hi hi
theorem upper16 (q : ℕ) (lo : 2258117≤q) (hi : q≤1417710523) : Reach 16 q := finish _ last_ok _ 2258117 1417710523 (by decide +kernel) q lo hi hi
theorem upper17 (q : ℕ) (lo : 2625876≤q) (hi : q≤1417710523) : Reach 17 q := finish _ last_ok _ 2625876 1417710523 (by decide +kernel) q lo hi hi
theorem upper18 (q : ℕ) (lo : 3211149≤q) (hi : q≤1417710523) : Reach 18 q := finish _ last_ok _ 3211149 1417710523 (by decide +kernel) q lo hi hi
theorem upper19 (q : ℕ) (lo : 3819727≤q) (hi : q≤1417710523) : Reach 19 q := finish _ last_ok _ 3819727 1417710523 (by decide +kernel) q lo hi hi
theorem upper20 (q : ℕ) (lo : 4550860≤q) (hi : q≤1417710523) : Reach 20 q := finish _ last_ok _ 4550860 1417710523 (by decide +kernel) q lo hi hi
theorem upper21 (q : ℕ) (lo : 5247412≤q) (hi : q≤1417710523) : Reach 21 q := finish _ last_ok _ 5247412 1417710523 (by decide +kernel) q lo hi hi
theorem upper22 (q : ℕ) (lo : 6470462≤q) (hi : q≤1417710523) : Reach 22 q := finish _ last_ok _ 6470462 1417710523 (by decide +kernel) q lo hi hi
theorem upper23 (q : ℕ) (lo : 7595736≤q) (hi : q≤1417710523) : Reach 23 q := finish _ last_ok _ 7595736 1417710523 (by decide +kernel) q lo hi hi
theorem upper24 (q : ℕ) (lo : 8837457≤q) (hi : q≤1417710523) : Reach 24 q := finish _ last_ok _ 8837457 1417710523 (by decide +kernel) q lo hi hi
theorem upper25 (q : ℕ) (lo : 10198523≤q) (hi : q≤1417710523) : Reach 25 q := finish _ last_ok _ 10198523 1417710523 (by decide +kernel) q lo hi hi
end PrimeFourthCover.Grow

namespace PrimeFourthUniversal.Mixed
open Finset PrimeFourthCover PrimeFourthRows PrimeFourthWindows PrimeFourthWide PrimeFourthBand PrimeFourthChunks FullCountInput
open scoped Classical

private theorem trim_inputs (b : ℕ) (ds : List ℕ) (k q : ℕ) (small : q<b) :
    (whole (ds.filter (fun d => decide (d<b))) k).testBit q=(whole ds k).testBit q := by
  induction ds generalizing k q with
  | nil => rfl
  | cons d ds ih =>
    by_cases use : d<b
    · simp only [List.filter_cons,decide_eq_true use,if_true]
      cases k with
      | zero => exact ih 0 q small
      | succ k =>
        simp only [whole,Nat.testBit_or,Nat.testBit_shiftLeft,ih _ _ small,ih _ _ (lt_of_le_of_lt (Nat.sub_le _ _) small)]
    · simp only [List.filter_cons,decide_eq_false use,Bool.false_eq_true,if_false]
      cases k with
      | zero => exact ih 0 q small
      | succ k =>
        simp only [whole,Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_false (show ¬d≤q by omega),Bool.false_and,Bool.or_false]
        exact ih _ _ small

def baseTable (b : ℕ) := tableWide b 75 (inputs.reverse.filter (fun d => decide (d<b)))
def unite (tbl : List ℕ) : List (ℕ×ℕ) → ℕ
  | [] => 0
  | (k,h)::ss => (tbl[k]?.getD 0 <<< h) ||| unite tbl ss

theorem combined_bits (tbl : List ℕ) (ss : List (ℕ×ℕ)) (q : ℕ) :
    (unite tbl ss).testBit q=true ↔ ∃ k h,(k,h)∈ss ∧ h≤q ∧ (tbl[k]?.getD 0).testBit (q-h)=true := by
  induction ss with
  | nil => simp [unite]
  | cons a ss ih =>
    rcases a with ⟨j,s⟩
    simp only [unite,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,ih,List.mem_cons,Prod.mk.injEq]
    constructor
    · rintro (⟨lo,hit⟩|⟨k,h,mem,fit,bit⟩)
      · exact ⟨j,s,Or.inl ⟨rfl,rfl⟩,lo,hit⟩
      · exact ⟨k,h,Or.inr mem,fit,bit⟩
    · rintro ⟨k,h,(⟨rfl,rfl⟩|mem),fit,bit⟩
      · exact Or.inl ⟨fit,bit⟩
      · exact Or.inr ⟨k,h,mem,fit,bit⟩

def lowWord (b r : ℕ) := capWord (unite (baseTable b) (options r)) b
theorem low_bits {b r q : ℕ} (pos : 0<b) (qr : q<b) (small : r<240) (lim : 240*q+r≤340250525752) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔ (lowWord b r).testBit q=true := by
  rw [lowWord,cap_mask,Nat.testBit_and,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true qr,Bool.and_true,combined_bits,option_whole small lim]
  have bit (k h : ℕ) (inOpts : (k,h)∈options r) :
      ((baseTable b)[k]?.getD 0).testBit (q-h)=(whole weights k).testBit (q-h) := by
    have le := (options_mem.mp inOpts).1
    have qh : q-h<b := (Nat.sub_le _ _).trans_lt qr
    rw [baseTable,table_correct _ _ _ pos le,segment_bit]
    simp only [zero_mul,zero_add,decide_eq_true qh,Bool.true_and]
    rw [same]
    exact trim_inputs _ _ _ _ qh
  constructor <;> rintro ⟨k,h,mem,le,hit⟩ <;> refine ⟨k,h,mem,le,?_⟩
  · rwa [bit k h mem]
  · rwa [←bit k h mem]

private theorem zero_rep : OMA.S_oeis_a121571.Rep 0 := ⟨∅,by simp,by simp⟩
theorem counted {r b k h start : ℕ} (pos : 0<b) (small : r<240) (lim : 240*b+r≤340250525752)
    (opt : (k,h)∈options r) (low : start+h≤b) (above : ∀ q,start≤q → q≤1417710523 → Reach k q) :
    missed r=b-ones b (lowWord b r) := by
  have size : lowWord b r<2^b := by
    rw [lowWord,cap_mask,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have tally := count_word (P:=fun q => OMA.S_oeis_a121571.Rep (240*q+r)) b 0 (lowWord b r)
    (by simpa using size) (by omega) (fun q qr => by simpa using low_bits pos qr small (by omega))
  have eq : ((range (340250525752/240+1)).filter (fun q => 240*q+r≤340250525752 ∧ 0<240*q+r ∧
      ¬OMA.S_oeis_a121571.Rep (240*q+r)))=(range b).filter (fun q => ¬OMA.S_oeis_a121571.Rep (240*q+r)) := by
    ext q; simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨_,cap,_,no⟩
      refine ⟨?_,no⟩
      by_contra! high
      exact no (from_reach small cap opt (by omega) (above (q-h) (by omega) (by omega)))
    · rintro ⟨lo,no⟩
      have nz : 240*q+r≠0 := fun z => no (z ▸ zero_rep)
      exact ⟨by omega,by omega,by omega,no⟩
  unfold missed
  rw [eq]
  simpa only [Nat.sub_zero] using tally
end PrimeFourthUniversal.Mixed

namespace PrimeFourthUniversal.Mixed
open PrimeFourthCover PrimeFourthWide
structure Item where
  r : ℕ
  k : ℕ
  h : ℕ
  start : ℕ
  missing : ℕ
  deriving DecidableEq
def itemCheck (b : ℕ) (e : Item) : Bool :=
  decide (0<b ∧ e.r<240 ∧ 240*b+e.r≤340250525752 ∧ (e.k,e.h)∈options e.r ∧ e.start+e.h≤b) &&
    decide (b-ones b (lowWord b e.r)=e.missing)
theorem item_sound (b : ℕ) (e : Item) (test : itemCheck b e=true)
    (above : ∀ q,e.start≤q → q≤1417710523 → Reach e.k q) : missed e.r=e.missing := by
  obtain ⟨conds,result⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨bp,small,limit,opt,low⟩ := of_decide_eq_true conds
  exact (counted bp small limit opt low above).trans (of_decide_eq_true result)
end PrimeFourthUniversal.Mixed

namespace PrimeFourthUniversal.Mixed.Block8
open PrimeFourthCover
def e113 : Item := ⟨113,16,0,2258117,1239746⟩
def e114 : Item := ⟨114,17,0,2625876,1513969⟩
def e115 : Item := ⟨115,18,0,3211149,1851044⟩
def e116 : Item := ⟨116,19,0,3819727,2268893⟩
def e117 : Item := ⟨117,20,0,4550860,2787641⟩
def e118 : Item := ⟨118,21,0,5247412,3414468⟩
def e119 : Item := ⟨119,22,0,6470462,4161824⟩
def e120 : Item := ⟨120,23,0,7595736,5053681⟩
def cases_ : List Item := [e113,e114,e115,e116,e117,e118,e119,e120]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
def passed : cases_.all (itemCheck 10200000)=true := by decide +kernel
theorem count113 : missed 113=1239746 := item_sound 10200000 e113 (List.all_eq_true.mp passed e113 (by decide)) Grow.upper16
theorem count114 : missed 114=1513969 := item_sound 10200000 e114 (List.all_eq_true.mp passed e114 (by decide)) Grow.upper17
theorem count115 : missed 115=1851044 := item_sound 10200000 e115 (List.all_eq_true.mp passed e115 (by decide)) Grow.upper18
theorem count116 : missed 116=2268893 := item_sound 10200000 e116 (List.all_eq_true.mp passed e116 (by decide)) Grow.upper19
theorem count117 : missed 117=2787641 := item_sound 10200000 e117 (List.all_eq_true.mp passed e117 (by decide)) Grow.upper20
theorem count118 : missed 118=3414468 := item_sound 10200000 e118 (List.all_eq_true.mp passed e118 (by decide)) Grow.upper21
theorem count119 : missed 119=4161824 := item_sound 10200000 e119 (List.all_eq_true.mp passed e119 (by decide)) Grow.upper22
theorem count120 : missed 120=5053681 := item_sound 10200000 e120 (List.all_eq_true.mp passed e120 (by decide)) Grow.upper23
end PrimeFourthUniversal.Mixed.Block8
namespace PrimeFourthUniversal.Mixed.Block9
open PrimeFourthCover
def e121 : Item := ⟨121,24,0,8837457,6102217⟩
def e122 : Item := ⟨122,25,0,10198523,7324707⟩
def e155 : Item := ⟨155,10,2,2094317,467604⟩
def e156 : Item := ⟨156,11,2,1796974,505363⟩
def e157 : Item := ⟨157,12,2,1664574,581866⟩
def e158 : Item := ⟨158,13,2,1625470,691956⟩
def e159 : Item := ⟨159,14,2,1737921,835468⟩
def e160 : Item := ⟨160,15,2,2020438,1016156⟩
def cases_ : List Item := [e121,e122,e155,e156,e157,e158,e159,e160]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
def passed : cases_.all (itemCheck 10200000)=true := by decide +kernel
theorem count121 : missed 121=6102217 := item_sound 10200000 e121 (List.all_eq_true.mp passed e121 (by decide)) Grow.upper24
theorem count122 : missed 122=7324707 := item_sound 10200000 e122 (List.all_eq_true.mp passed e122 (by decide)) Grow.upper25
theorem count155 : missed 155=467604 := item_sound 10200000 e155 (List.all_eq_true.mp passed e155 (by decide)) Grow.upper10
theorem count156 : missed 156=505363 := item_sound 10200000 e156 (List.all_eq_true.mp passed e156 (by decide)) Grow.upper11
theorem count157 : missed 157=581866 := item_sound 10200000 e157 (List.all_eq_true.mp passed e157 (by decide)) Grow.upper12
theorem count158 : missed 158=691956 := item_sound 10200000 e158 (List.all_eq_true.mp passed e158 (by decide)) Grow.upper13
theorem count159 : missed 159=835468 := item_sound 10200000 e159 (List.all_eq_true.mp passed e159 (by decide)) Grow.upper14
theorem count160 : missed 160=1016156 := item_sound 10200000 e160 (List.all_eq_true.mp passed e160 (by decide)) Grow.upper15
end PrimeFourthUniversal.Mixed.Block9
namespace PrimeFourthUniversal.Mixed.Block10
open PrimeFourthCover
def e161 : Item := ⟨161,16,2,2258117,1239747⟩
def e162 : Item := ⟨162,17,2,2625876,1513943⟩
def e163 : Item := ⟨163,18,2,3211149,1850614⟩
def e164 : Item := ⟨164,19,2,3819727,2264496⟩
def e165 : Item := ⟨165,20,2,4550860,2753512⟩
def e166 : Item := ⟨166,21,2,5247412,3202114⟩
def e167 : Item := ⟨167,22,2,6470462,3139322⟩
def e168 : Item := ⟨168,23,2,7595736,1888052⟩
def cases_ : List Item := [e161,e162,e163,e164,e165,e166,e167,e168]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
def passed : cases_.all (itemCheck 10200000)=true := by decide +kernel
theorem count161 : missed 161=1239747 := item_sound 10200000 e161 (List.all_eq_true.mp passed e161 (by decide)) Grow.upper16
theorem count162 : missed 162=1513943 := item_sound 10200000 e162 (List.all_eq_true.mp passed e162 (by decide)) Grow.upper17
theorem count163 : missed 163=1850614 := item_sound 10200000 e163 (List.all_eq_true.mp passed e163 (by decide)) Grow.upper18
theorem count164 : missed 164=2264496 := item_sound 10200000 e164 (List.all_eq_true.mp passed e164 (by decide)) Grow.upper19
theorem count165 : missed 165=2753512 := item_sound 10200000 e165 (List.all_eq_true.mp passed e165 (by decide)) Grow.upper20
theorem count166 : missed 166=3202114 := item_sound 10200000 e166 (List.all_eq_true.mp passed e166 (by decide)) Grow.upper21
theorem count167 : missed 167=3139322 := item_sound 10200000 e167 (List.all_eq_true.mp passed e167 (by decide)) Grow.upper22
theorem count168 : missed 168=1888052 := item_sound 10200000 e168 (List.all_eq_true.mp passed e168 (by decide)) Grow.upper23
end PrimeFourthUniversal.Mixed.Block10
namespace PrimeFourthUniversal.Mixed.Block11
open PrimeFourthCover
def e169 : Item := ⟨169,24,2,8837457,748066⟩
def e170 : Item := ⟨170,25,2,10198523,495111⟩
def e171 : Item := ⟨171,10,2,2094317,467604⟩
def e172 : Item := ⟨172,11,2,1796974,505363⟩
def e173 : Item := ⟨173,12,2,1664574,581866⟩
def e174 : Item := ⟨174,13,2,1625470,691956⟩
def e175 : Item := ⟨175,14,2,1737921,835468⟩
def e176 : Item := ⟨176,15,2,2020438,1016156⟩
def cases_ : List Item := [e169,e170,e171,e172,e173,e174,e175,e176]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
def passed : cases_.all (itemCheck 10200000)=true := by decide +kernel
theorem count169 : missed 169=748066 := item_sound 10200000 e169 (List.all_eq_true.mp passed e169 (by decide)) Grow.upper24
theorem count170 : missed 170=495111 := item_sound 10200000 e170 (List.all_eq_true.mp passed e170 (by decide)) Grow.upper25
theorem count171 : missed 171=467604 := item_sound 10200000 e171 (List.all_eq_true.mp passed e171 (by decide)) Grow.upper10
theorem count172 : missed 172=505363 := item_sound 10200000 e172 (List.all_eq_true.mp passed e172 (by decide)) Grow.upper11
theorem count173 : missed 173=581866 := item_sound 10200000 e173 (List.all_eq_true.mp passed e173 (by decide)) Grow.upper12
theorem count174 : missed 174=691956 := item_sound 10200000 e174 (List.all_eq_true.mp passed e174 (by decide)) Grow.upper13
theorem count175 : missed 175=835468 := item_sound 10200000 e175 (List.all_eq_true.mp passed e175 (by decide)) Grow.upper14
theorem count176 : missed 176=1016156 := item_sound 10200000 e176 (List.all_eq_true.mp passed e176 (by decide)) Grow.upper15
end PrimeFourthUniversal.Mixed.Block11
open PrimeFourthCover Finset
private theorem scalar (r : ℕ)
    [d : DecidablePred (fun q : ℕ => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬OMA.S_oeis_a121571.Rep (240*q+r))] :
    (@Finset.filter ℕ (fun q => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬OMA.S_oeis_a121571.Rep (240*q+r))
      d (Finset.range (340250525752/240+1))).card=missed r := by
  unfold missed
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem add_part (f : ℕ → ℕ)
    (h113 : f 113=1239746)
    (h114 : f 114=1513969)
    (h115 : f 115=1851044)
    (h116 : f 116=2268893)
    (h117 : f 117=2787641)
    (h118 : f 118=3414468)
    (h119 : f 119=4161824)
    (h120 : f 120=5053681)
    (h121 : f 121=6102217)
    (h122 : f 122=7324707)
    (h155 : f 155=467604)
    (h156 : f 156=505363)
    (h157 : f 157=581866)
    (h158 : f 158=691956)
    (h159 : f 159=835468)
    (h160 : f 160=1016156)
    (h161 : f 161=1239747)
    (h162 : f 162=1513943)
    (h163 : f 163=1850614)
    (h164 : f 164=2264496)
    (h165 : f 165=2753512)
    (h166 : f 166=3202114)
    (h167 : f 167=3139322)
    (h168 : f 168=1888052)
    (h169 : f 169=748066)
    (h170 : f 170=495111)
    (h171 : f 171=467604)
    (h172 : f 172=505363)
    (h173 : f 173=581866)
    (h174 : f 174=691956)
    (h175 : f 175=835468)
    (h176 : f 176=1016156)
    : (([113,114,115,116,117,118,119,120,121,122,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176] : List ℕ).map f).sum=63009993 := by
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,h113,h114,h115,h116,h117,h118,h119,h120,h121,h122,h155,h156,h157,h158,h159,h160,h161,h162,h163,h164,h165,h166,h167,h168,h169,h170,h171,h172,h173,h174,h175,h176,Nat.reduceAdd]

set_option maxRecDepth 16000 in
open scoped Classical in
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H1_R1_H1_R1.H3 := by
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  have eq (r : ℕ) : f r=missed r := @scalar r _
  change (([113,114,115,116,117,118,119,120,121,122,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176] : List ℕ).map f).sum=63009993
  exact add_part f
    ((eq 113).trans PrimeFourthUniversal.Mixed.Block8.count113)
    ((eq 114).trans PrimeFourthUniversal.Mixed.Block8.count114)
    ((eq 115).trans PrimeFourthUniversal.Mixed.Block8.count115)
    ((eq 116).trans PrimeFourthUniversal.Mixed.Block8.count116)
    ((eq 117).trans PrimeFourthUniversal.Mixed.Block8.count117)
    ((eq 118).trans PrimeFourthUniversal.Mixed.Block8.count118)
    ((eq 119).trans PrimeFourthUniversal.Mixed.Block8.count119)
    ((eq 120).trans PrimeFourthUniversal.Mixed.Block8.count120)
    ((eq 121).trans PrimeFourthUniversal.Mixed.Block9.count121)
    ((eq 122).trans PrimeFourthUniversal.Mixed.Block9.count122)
    ((eq 155).trans PrimeFourthUniversal.Mixed.Block9.count155)
    ((eq 156).trans PrimeFourthUniversal.Mixed.Block9.count156)
    ((eq 157).trans PrimeFourthUniversal.Mixed.Block9.count157)
    ((eq 158).trans PrimeFourthUniversal.Mixed.Block9.count158)
    ((eq 159).trans PrimeFourthUniversal.Mixed.Block9.count159)
    ((eq 160).trans PrimeFourthUniversal.Mixed.Block9.count160)
    ((eq 161).trans PrimeFourthUniversal.Mixed.Block10.count161)
    ((eq 162).trans PrimeFourthUniversal.Mixed.Block10.count162)
    ((eq 163).trans PrimeFourthUniversal.Mixed.Block10.count163)
    ((eq 164).trans PrimeFourthUniversal.Mixed.Block10.count164)
    ((eq 165).trans PrimeFourthUniversal.Mixed.Block10.count165)
    ((eq 166).trans PrimeFourthUniversal.Mixed.Block10.count166)
    ((eq 167).trans PrimeFourthUniversal.Mixed.Block10.count167)
    ((eq 168).trans PrimeFourthUniversal.Mixed.Block10.count168)
    ((eq 169).trans PrimeFourthUniversal.Mixed.Block11.count169)
    ((eq 170).trans PrimeFourthUniversal.Mixed.Block11.count170)
    ((eq 171).trans PrimeFourthUniversal.Mixed.Block11.count171)
    ((eq 172).trans PrimeFourthUniversal.Mixed.Block11.count172)
    ((eq 173).trans PrimeFourthUniversal.Mixed.Block11.count173)
    ((eq 174).trans PrimeFourthUniversal.Mixed.Block11.count174)
    ((eq 175).trans PrimeFourthUniversal.Mixed.Block11.count175)
    ((eq 176).trans PrimeFourthUniversal.Mixed.Block11.count176)
