import OMAStatements.S_oeis_a357880

/-!
# From two- and three-point counts to occurrences in A357880

By @moussan with OpenAI Codex. Scott R. Shannon's OEIS A357880,
https://oeis.org/A357880, Lean statement by jarrettbranch.

For a prefix of n+2 terms write S(n) for its sum and W(n) for its decimal
word. Restrict to the band (S(n), S(2n)]. Count distinct integer starts
of patterns in the band, irrespective of the number of substring matches.

The finite transfer inequalities below bound the count G of increments
equal to m starting at sums strictly inside this band. Write P for the
number of pairs x,x+m visible in W(n), Q for the same count in W(2n),
and T(j) for the count of triples x,x+j,x+m in W(2n). Then

    G ≤ Q,     P ≤ G + ∑_{0<j<m} T(j).

Thus a missing value forces a concentration of three-point patterns.
The two open estimates address only decimal words, with no adjacency
condition. Together they would even force occurrences arbitrarily far
out. No distribution estimate is assumed in the finite bounds.

The candidate and visibility arguments through visible_hits adapt
Ho2ru's notes #2658848–2658867, building on jh005479-sudo (#892467)
and walterreade (#641540), with definitions expanded for reductions.
-/
namespace OMA.R_oeis_a357880_R1
open OMA.S_oeis_a357880 Nat Finset
open scoped Classical

/-- Nonvanishing pair counts along a subsequence for each fixed shift,
on the scale n² divided by the width of the band. -/
def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ C : ℕ, 0 < C ∧ ∀ K : ℕ, ∃ n : ℕ, K ≤ n ∧
    let S := fun i => (terms i).sum
    let A := (Ioc (S n) (S (2*n))).filter fun x =>
      List.IsInfix (digitsMSF x) (concatDigits (terms n))
    n*n ≤ C * (S (2*n) - S n) * (A.filter fun x => x+m ∈ A).card

/-- Every fixed triple of distinct offsets in the longer word has
count little-o of the same scale, in a denominator-free form. -/
def H2 : Prop :=
  ∀ j m : ℕ, 0 < j → j < m → ∀ D : ℕ, ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
    let S := fun i => (terms i).sum
    let B := (Ioc (S n) (S (2*n))).filter fun x =>
      List.IsInfix (digitsMSF x) (concatDigits (terms (2*n)))
    D * (S (2*n) - S n) * (B.filter fun x => x+j ∈ B ∧ x+m ∈ B).card < n*n

lemma concat_cons (x:ℕ) (xs:List ℕ) : concatDigits (x::xs)=digitsMSF x++concatDigits xs := rfl

lemma concat_append (xs ys:List ℕ) : concatDigits (xs++ys)=concatDigits xs++concatDigits ys := by
  simp [concatDigits]

lemma whole_cons (x:ℕ) (xs:List ℕ) : (Nat.ofDigits 10 (concatDigits (x::xs)).reverse)=(Nat.ofDigits 10 (concatDigits xs).reverse)+10^(concatDigits xs).length*x := by
  simp only [concat_cons,List.reverse_append,Nat.ofDigits_append,List.length_reverse,digitsMSF,List.reverse_reverse,Nat.ofDigits_digits]

lemma whole_digits (l:List ℕ) : digitsMSF ((Nat.ofDigits 10 (concatDigits l).reverse))=concatDigits l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have len:(Nat.digits 10 ((Nat.ofDigits 10 (concatDigits xs).reverse))).length=(concatDigits xs).length := by
      simpa only [digitsMSF, List.length_reverse] using congrArg List.length ih
    rw [whole_cons,←len]
    unfold digitsMSF
    rw [←Nat.digits_append_digits (by decide : 0<10),List.reverse_append]
    exact congrArg (fun z => digitsMSF x++z) ih

lemma whole_ge (xs:List ℕ) : xs.sum≤ (Nat.ofDigits 10 (concatDigits xs).reverse) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have p:0<(10:ℕ)^(concatDigits xs).length := by positivity
    have b:=Nat.le_mul_of_pos_left x p
    rw [whole_cons,List.sum_cons];omega

lemma full_candidate (l:List ℕ) (pos:∀x∈l,0< x) (len:2≤ l.length) :
    ∃m:ℕ,1≤ m ∧ List.IsInfix (digitsMSF (m+l.sum)) (concatDigits l) := by
  obtain ⟨x,y,l,rfl⟩ : ∃x y t,l=x::y::t := by
    cases l with
    | nil => simp at len
    | cons x xs => cases xs with
                   | nil => simp at len
                   | cons y t => exact ⟨x,y,t,rfl⟩
  have xx:=pos x (by simp)
  have yy:=pos y (by simp)
  have nonempty:digitsMSF y≠[] := by simpa [digitsMSF] using (Nat.digits_ne_nil_iff_ne_zero.mpr yy.ne' : Nat.digits 10 y≠[])
  have size:0<(concatDigits (y::l)).length := by
    rw [concat_cons,List.length_append]
    have := List.length_pos_iff.mpr nonempty
    omega
  have pow:1<(10:ℕ)^(concatDigits (y::l)).length := one_lt_pow₀ (by decide) size.ne'
  have prior:=whole_ge (y::l)
  have larger:(x::y::l).sum< (Nat.ofDigits 10 (concatDigits (x::y::l)).reverse) := by
    rw [List.sum_cons,whole_cons]
    nlinarith [Nat.mul_le_mul (show 2≤(10:ℕ)^(concatDigits (y::l)).length by omega) (show 1≤ x by omega)]
  let m:=(Nat.ofDigits 10 (concatDigits (x::y::l)).reverse)-(x::y::l).sum
  have equal:m+(x::y::l).sum=(Nat.ofDigits 10 (concatDigits (x::y::l)).reverse) := Nat.sub_add_cancel larger.le
  exact ⟨m,Nat.sub_pos_of_lt larger,by rw [equal,whole_digits]⟩


lemma step_hist (n:ℕ) : terms (n+1)=terms n++[(sInf {m : ℕ | 1 ≤ m ∧ List.IsInfix (digitsMSF (m+(terms n).sum)) (concatDigits (terms n))})] := rfl

lemma length_hist (n:ℕ) : (terms n).length=n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [step_hist,List.length_append,ih];rfl

lemma members_pos (n:ℕ) : ∀x∈terms n,0< x := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    have ex:=full_candidate (terms n) ih (by rw [length_hist];omega)
    have h:1≤ (sInf {m : ℕ | 1 ≤ m ∧ List.IsInfix (digitsMSF (m+(terms n).sum)) (concatDigits (terms n))}) ∧ List.IsInfix (digitsMSF ((sInf {m : ℕ | 1 ≤ m ∧ List.IsInfix (digitsMSF (m+(terms n).sum)) (concatDigits (terms n))})+(terms n).sum)) (concatDigits (terms n)) := Nat.sInf_mem ex
    intro x hx
    rw [step_hist,List.mem_append,List.mem_singleton] at hx
    rcases hx with m|rfl
    · exact ih x m
    · exact h.1

lemma selected (n:ℕ) :
    1≤ (sInf {m : ℕ | 1 ≤ m ∧ List.IsInfix (digitsMSF (m+(terms n).sum)) (concatDigits (terms n))}) ∧ List.IsInfix (digitsMSF ((sInf {m : ℕ | 1 ≤ m ∧ List.IsInfix (digitsMSF (m+(terms n).sum)) (concatDigits (terms n))})+(terms n).sum)) (concatDigits (terms n)) :=
  Nat.sInf_mem (full_candidate (terms n) (members_pos n) (by rw [length_hist];omega))

lemma least_step {n m:ℕ} (mp:1≤ m) (mem:List.IsInfix (digitsMSF (m+(terms n).sum)) (concatDigits (terms n))) :
    (sInf {m : ℕ | 1 ≤ m ∧ List.IsInfix (digitsMSF (m+(terms n).sum)) (concatDigits (terms n))})≤ m := Nat.sInf_le (show 1≤ m ∧ List.IsInfix (digitsMSF (m+(terms n).sum)) (concatDigits (terms n)) from ⟨mp,mem⟩)

lemma hist_prefix {i j:ℕ} (ij:i≤ j) : List.IsPrefix (terms i) (terms j) := by
  induction j,ij using Nat.le_induction with
  | base => exact ⟨[],by simp⟩
  | succ j _ ih => obtain ⟨s,e⟩:=ih;exact ⟨s++[(sInf {m : ℕ | 1 ≤ m ∧ List.IsInfix (digitsMSF (m+(terms j).sum)) (concatDigits (terms j))})],by rw [step_hist,←e,List.append_assoc]⟩

lemma word_prefix {i j:ℕ} (ij:i≤ j) : List.IsPrefix (concatDigits (terms i)) (concatDigits (terms j)) := by
  obtain ⟨s,e⟩:=hist_prefix ij
  exact ⟨concatDigits s,by rw [←e,concat_append]⟩

lemma sum_step (n:ℕ) : (terms (n+1)).sum=(terms n).sum+(sInf {m : ℕ | 1 ≤ m ∧ List.IsInfix (digitsMSF (m+(terms n).sum)) (concatDigits (terms n))}) := by simp [step_hist]
lemma sum_inc : StrictMono (fun n:ℕ => (terms n).sum) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [sum_step]
  have h:=(selected n).1;omega

lemma sum_lower (n:ℕ) : n+2≤(terms n).sum := by
  induction n with
  | zero => rfl
  | succ n ih => have h:=sum_inc (Nat.lt_succ_self n);change (terms n).sum<(terms (n+1)).sum at h;omega

lemma visible_hits (n x:ℕ) (ahead:(terms n).sum≤ x)
    (visible:List.IsInfix (digitsMSF x) (concatDigits (terms n))) : ∃j≥ n,(terms j).sum=x := by
  have ex:∃j:ℕ,n≤ j ∧ x≤(terms j).sum := ⟨x+n,by omega,by have:=sum_lower (x+n);omega⟩
  let j:=Nat.find ex
  obtain ⟨lo,hi⟩:=Nat.find_spec ex
  change n≤ j at lo
  change x≤(terms j).sum at hi
  by_cases same:j=n
  · exact ⟨n,le_rfl,by rw [same] at hi;omega⟩
  obtain ⟨i,succ⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  have early:(terms i).sum< x := by
    by_contra! reached
    exact Nat.find_min ex (by change i< j;omega) ⟨by omega,reached⟩
  have word:=visible.trans (word_prefix (show n≤ i by omega)).isInfix
  have sel:=least_step (m:=x-(terms i).sum) (by omega) (by rw [Nat.sub_add_cancel early.le];exact word)
  rw [succ,sum_step] at hi
  exact ⟨j,lo,by rw [succ,sum_step];omega⟩

/-- The new running sum is visible already before appending its increment. -/
lemma next_visible (i : ℕ) :
    List.IsInfix (digitsMSF (terms (i+1)).sum) (concatDigits (terms i)) := by
  rw [sum_step, Nat.add_comm]
  exact (selected i).2

lemma paid (i m : ℕ) (h : (terms (i+1)).sum = (terms i).sum + m) :
    m ∈ terms (i+1) := by
  rw [sum_step] at h
  rw [step_hist, Nat.add_left_cancel h]
  simp

/-- Every point in the running sum band already occurs in the late
word if it is a running sum. -/
lemma late_visible {n i : ℕ} (lo : n < i) (hi : i ≤ 2*n) :
    List.IsInfix (digitsMSF (terms i).sum) (concatDigits (terms (2*n))) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  exact (next_visible k).trans (word_prefix (show k ≤ 2*n by omega)).isInfix

/-- Abstract counting lemma. The intermediate point may depend on the
pair. No disjointness assumption on the intervals is needed. -/
theorem count_pairs (A B G : Finset ℕ) (m : ℕ) (ab : A ⊆ B)
    (block : ∀ x ∈ A, x+m ∈ A → x ∈ G ∨ ∃ j ∈ Ico 1 m, x+j ∈ B) :
    (A.filter fun x => x+m ∈ A).card ≤
      G.card + ∑ j ∈ Ico 1 m, (B.filter fun x => x+j ∈ B ∧ x+m ∈ B).card := by
  let U := fun j => B.filter fun x => x+j ∈ B ∧ x+m ∈ B
  have cover : (A.filter fun x => x+m ∈ A) ⊆ G ∪ (Ico 1 m).biUnion U := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    rcases block x a b with g|⟨j,hj,c⟩
    · exact mem_union_left _ g
    · exact mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨ab a,c,ab b⟩⟩)
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))

/-- Finite transfer, independent of both conjectural estimates. -/
theorem transfer (n m : ℕ) (hm : 0 < m) :
    let S := fun i => (terms i).sum
    let A := (Ioc (S n) (S (2*n))).filter fun x =>
      List.IsInfix (digitsMSF x) (concatDigits (terms n))
    let B := (Ioc (S n) (S (2*n))).filter fun x =>
      List.IsInfix (digitsMSF x) (concatDigits (terms (2*n)))
    let G := (Ioo n (2*n)).filter fun i => S (i+1) = S i + m
    G.card ≤ (B.filter fun x => x+m ∈ B).card ∧
      (A.filter fun x => x+m ∈ A).card ≤
        G.card + ∑ j ∈ Ico 1 m, (B.filter fun x => x+j ∈ B ∧ x+m ∈ B).card := by
  intro S A B G
  have mono : StrictMono S := sum_inc
  have late : ∀ i, n < i → i ≤ 2*n → S i ∈ B := by
    intro i a b
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨mono a,mono.monotone b⟩,late_visible a b⟩
  have ab : A ⊆ B := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨a,b.trans (word_prefix (show n ≤ 2*n by omega)).isInfix⟩
  constructor
  · refine card_le_card_of_injOn S ?_ mono.injective.injOn
    intro i hi
    obtain ⟨a,h⟩ := mem_filter.mp hi
    obtain ⟨l,r⟩ := mem_Ioo.mp a
    exact mem_filter.mpr ⟨late i l r.le,h ▸ late (i+1) (by omega) r⟩
  · have eq : (G.image S).card = G.card := card_image_of_injective G mono.injective
    rw [← eq]
    apply count_pairs A B (G.image S) m ab
    intro x ax bx
    obtain ⟨range_x,word_x⟩ := mem_filter.mp ax
    obtain ⟨range_y,word_y⟩ := mem_filter.mp bx
    obtain ⟨lo,_⟩ := mem_Ioc.mp range_x
    have hi : x+m ≤ S (2*n) := (mem_Ioc.mp range_y).2
    obtain ⟨i,ni,hit⟩ := visible_hits n x lo.le word_x
    change S i = x at hit
    have lt : n < i := mono.lt_iff_lt.mp (by rw [hit]; exact lo)
    have bound : i < 2*n := mono.lt_iff_lt.mp (by omega)
    have vis := word_y.trans (word_prefix ni).isInfix
    have step : S (i+1) ≤ x+m := by
      have sel := least_step (n:=i) (m:=m) hm (by
        change List.IsInfix (digitsMSF (m+S i)) _
        rw [hit,Nat.add_comm]
        exact vis)
      change (terms (i+1)).sum ≤ x+m
      change (terms i).sum = x at hit
      rw [sum_step,← hit]
      exact Nat.add_le_add_left sel _
    rcases step.eq_or_lt with eq'|mid
    · left
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_Ioo.mpr ⟨lt,bound⟩,by rw [hit,eq']⟩,hit⟩
    · right
      have pos : S i < S (i+1) := mono (Nat.lt_succ_self i)
      refine ⟨S (i+1)-x,mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
      rw [Nat.add_sub_of_le (by omega : x ≤ S (i+1))]
      exact late _ (by omega) bound

/-- A common cutoff for finitely many offsets. -/
lemma common_bound (s : Finset ℕ) (P : ℕ → ℕ → Prop)
    (h : ∀ j ∈ s, ∃ K, ∀ n ≥ K, P j n) :
    ∃ K, ∀ n ≥ K, ∀ j ∈ s, P j n := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨u,hu⟩ := h a (mem_insert_self _ _)
    obtain ⟨v,hv⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    refine ⟨max u v,?_⟩
    intro n hn j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact hu n ((le_max_left _ _).trans hn)
    · exact hv n ((le_max_right _ _).trans hn) j hj

/-- A first and second moment bound with no real-valued limits. -/
lemma counting (m C w p g X : ℕ) (T : ℕ → ℕ) (hm : 2 ≤ m) (hx : 0 < X)
    (cover : p ≤ g + ∑ j ∈ Ico 1 m, T j)
    (many : X ≤ C*w*p)
    (few : ∀ j ∈ Ico 1 m, (m*(2*C))*w*T j < X) :
    X < 2*C*w*g := by
  have small : m * (2*C*w * ∑ j ∈ Ico 1 m, T j) < m * X := by
    calc
      _ = ∑ j ∈ Ico 1 m, m*(2*C)*w*T j := by
        rw [← Finset.mul_sum]; ring
      _ ≤ ∑ _j ∈ Ico 1 m, X := sum_le_sum fun j hj => (few j hj).le
      _ = (m-1)*X := by simp
      _ < m*X := Nat.mul_lt_mul_of_pos_right (by omega) hx
  have e := Nat.lt_of_mul_lt_mul_left small
  have t : 2*X ≤ 2*C*w*g + 2*C*w*(∑ j ∈ Ico 1 m, T j) := by
    rw [← Nat.mul_add]
    calc
      _ ≤ 2*(C*w*(g+∑ j ∈ Ico 1 m, T j)) :=
        Nat.mul_le_mul_left 2 (many.trans (Nat.mul_le_mul_left _ cover))
      _ = _ := by ring
  omega

/-- Under the two pattern estimates, the number of occurrences in
arbitrarily late bands has a quantitative lower bound. -/
theorem recurrent (hp : H1) (ht : H2) (m : ℕ) (hm : 2 ≤ m) :
    ∃ C : ℕ, 0 < C ∧ ∀ L : ℕ, ∃ n : ℕ, L ≤ n ∧
      let S := fun i => (terms i).sum
      let G := (Ioo n (2*n)).filter fun i => S (i+1) = S i + m
      n*n < 2*C*(S (2*n)-S n)*G.card := by
  obtain ⟨C,hC,hp'⟩ := hp m hm
  let S := fun i => (terms i).sum
  let B := fun n => (Ioc (S n) (S (2*n))).filter fun x =>
    List.IsInfix (digitsMSF x) (concatDigits (terms (2*n)))
  let T := fun n j => ((B n).filter fun x => x+j ∈ B n ∧ x+m ∈ B n).card
  obtain ⟨K,hK⟩ := common_bound (Ico 1 m)
    (fun j n => m*(2*C)*(S (2*n)-S n)*T n j < n*n)
    (fun j hj => ht j m (mem_Ico.mp hj).1 (mem_Ico.mp hj).2 (m*(2*C)))
  refine ⟨C,hC,?_⟩
  intro L
  obtain ⟨n,hn,big⟩ := hp' (max L K + 1)
  have pos : 0 < n := by omega
  refine ⟨n,by omega,?_⟩
  exact counting m C (S (2*n)-S n) _ _ (n*n) (T n) hm (Nat.mul_pos pos pos)
    (transfer n m (by omega)).2 big (hK n (by omega))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357880.main := by
  intro hp ht m hm
  by_cases h : m = 1
  · exact ⟨0,by simp [terms,h]⟩
  obtain ⟨C,_,freq⟩ := recurrent hp ht m (by omega)
  obtain ⟨n,_,bound⟩ := freq 1
  let S := fun i => (terms i).sum
  let G := (Ioo n (2*n)).filter fun i => S (i+1) = S i + m
  change n*n < 2*C*(S (2*n)-S n)*G.card at bound
  have pos : 0 < G.card := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, Nat.mul_zero] at bound
    omega
  obtain ⟨i,hi⟩ := card_pos.mp pos
  exact ⟨i+1,paid i m (mem_filter.mp hi).2⟩

end OMA.R_oeis_a357880_R1
