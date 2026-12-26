import OMAReductions.R_oeis_a359256_R1

/-!
# A two-stage counting criterion for the surjectivity of A359256

For even m consider rows i ≤ t with y = 2^i − m > 1. In column j > t,
mark row i if 2^j − y occurs in the walk. One such hit need not force
a visit to y. For example, 42 can bypass 22 by going to 7.

The key bound below is uniform over *all* omitted parents up to B.
Each of their visited neighbors after the seed 1 has a distinct, fresh
successor ≤ B. If m is missed, at most m of the row parents are seen.
Hence each column with more than m marks hits an omitted parent.
The hits chosen from different columns lie in disjoint dyadic intervals.
Charging again with B = 2^t bounds the number of these columns by 2^t.

This leaves two distribution questions for the same finite rectangle.
H1 asks for many occupied columns, H2 limits the number with few marks.
Neither assumes that any specific row is visited or that a visit propagates
to the smaller neighbor. The existence of the marked terms is still open.

The dyadic bypass example and the idea of pooling charges come from the
A359256 root failure log. The initial lemmas through cover_iff are from
@Deldor14, in the unfolded form used in the second reduction.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/277a11d27f27c44fb0971174970eb9aba4aec562/reductions/oeis-a359256.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b26f1a9ae76ee5be68b3131bb791d9b85888f257/reductions/oeis-a359256.R1.H2.R2.lean
namespace OMA.R_oeis_a359256_R1_H2_R3
open OMA.S_oeis_a359256
open OMA.R_oeis_a359256_R1 (length_terms terms_succ a_eq mem_terms a_add_three a_one)

private theorem from_mem {k v : ℕ} (h : v ∈ terms k) : (∃ n : ℕ, 1 ≤ n ∧ a n = v) := by
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem h
  have b : i < k+2 := by simpa only [length_terms] using hi
  refine ⟨i+1,by omega,?_⟩
  rw [a_eq k (i+1) (by omega) (by omega)]
  simpa only [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi] using he

private theorem persist {u v x : ℕ} (hu : u ≤ v) (hx : x ∈ terms u) : x ∈ terms v := by
  induction v,hu using Nat.le_induction with
  | base => exact hx
  | succ v h ih => exact List.mem_append_left _ ih

private theorem stable_prefix (m : ℕ) : ∃ K : ℕ, ∀ v ≤ m, (∃ n : ℕ, 1 ≤ n ∧ a n = v) → v ∈ terms K := by
  induction m with
  | zero =>
    by_cases h : (∃ n : ℕ, 1 ≤ n ∧ a n = 0)
    · obtain ⟨n,hn,he⟩ := h
      exact ⟨n,fun v hv _ => by
        obtain rfl : v=0 := by omega
        exact he ▸ mem_terms n n hn (by omega)⟩
    · refine ⟨0,fun v hv hs => ?_⟩
      obtain rfl : v=0 := by omega
      exact (h hs).elim
  | succ m ih =>
    obtain ⟨K,hK⟩ := ih
    by_cases h : (∃ n : ℕ, 1 ≤ n ∧ a n = (m+1))
    · obtain ⟨n,hn,he⟩ := h
      refine ⟨max K n,fun v hv hs => ?_⟩
      rcases eq_or_lt_of_le hv with eq|lt
      · subst v
        exact he ▸ mem_terms (max K n) n hn (by omega)
      · exact persist (le_max_left _ _) (hK v (by omega) hs)
    · refine ⟨K,fun v hv hs => hK v ?_ hs⟩
      by_contra! hh
      obtain rfl : v=m+1 := by omega
      exact h hs

private theorem last_eq (k : ℕ) : (terms k).getLastD 0 = a (k+2) := by
  cases k with
  | zero => rfl
  | succ k => rw [show k+1+2=k+3 by omega, a_add_three, terms_succ]; simp

/-- An omitted positive value has only bounded admissible predecessors among all values ever seen. -/
theorem forcing {m : ℕ} (hm : 0 < m) (visits : ∀ B : ℕ, ∃ x : ℕ, B < x ∧ (∃ n : ℕ, 1 ≤ n ∧ a n = x) ∧ (∀ p : ℕ, p.Prime → p ∣ x + m → p ∣ m)) :
    (∃ n : ℕ, 1 ≤ n ∧ a n = m) := by
  by_contra missing
  obtain ⟨K,hK⟩ := stable_prefix m
  obtain ⟨x,hx,⟨n,hn,he⟩,ok⟩ := visits ((terms K).toFinset.sup id)
  have late : K+2 < n := by
    by_contra! small
    have mem : x ∈ (terms K).toFinset := List.mem_toFinset.mpr (he ▸ mem_terms K n hn small)
    have le := Finset.le_sup (f:=id) mem
    change x ≤ _ at le
    omega
  obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  have admissible : m ∈ {v : ℕ | 0 < v ∧ v ∉ terms k ∧ (∀ p : ℕ, p.Prime → p ∣ ((terms k).getLastD 0) + v → p ∣ v)} := by
    exact ⟨hm,fun h => missing (from_mem h), by rwa [last_eq,he]⟩
  have bound : next (terms k) ≤ m := Nat.sInf_le admissible
  have fresh : next (terms k) ∉ terms k :=
    (Nat.sInf_mem (Set.nonempty_of_mem admissible)).2.1
  have occurs : (∃ n : ℕ, 1 ≤ n ∧ a n = (next (terms k))) := ⟨k+3,by omega,a_add_three k⟩
  exact fresh (persist (by omega : K ≤ k) (hK _ bound occurs))

/-- Multiplying m by q^e-1 gives an admissible predecessor whenever q divides m. -/
theorem powers_allowed {m q e : ℕ} (hq : 0 < q) (div : q ∣ m) :
    (∀ p : ℕ, p.Prime → p ∣ (m*(q^e-1)) + m → p ∣ m) := by
  have pos : 1 ≤ q^e := Nat.pow_pos hq
  have sum : m*(q^e-1)+m=m*q^e := by
    conv_rhs => rw [← Nat.sub_add_cancel pos]
    rw [Nat.mul_add,Nat.mul_one]
  intro p hp h
  rw [sum] at h
  exact (hp.dvd_mul.mp h).elim id (fun d => dvd_trans (hp.dvd_of_dvd_pow d) div)

/-- Coverage of large multiples of d forces the appearance of every target m
having a divisor q > 1 coprime to d. -/
theorem lift_multiple {d T m q : ℕ} (hd : 0 < d) (hm : 0 < m) (hq : 1 < q)
    (div : q ∣ m) (cop : q.Coprime d)
    (cover : ∀ x : ℕ, T < x → d ∣ x → (∃ n : ℕ, 1 ≤ n ∧ a n = x)) : (∃ n : ℕ, 1 ≤ n ∧ a n = m) := by
  apply forcing hm
  intro B
  let k := T+B+2
  let e := d.totient*k
  have hp : 1 ≤ d.totient := Nat.totient_pos.mpr hd
  have high : k ≤ e := Nat.le_mul_of_pos_left k hp
  have bigger : e < q^e := Nat.lt_pow_self hq
  have hm1 : q^e-1 ≤ m*(q^e-1) := Nat.le_mul_of_pos_left _ hm
  have expmod : q^e ≡ 1 [MOD d] := by
    simpa only [e,pow_mul,one_pow] using (Nat.ModEq.pow_totient cop).pow k
  have dvd : d ∣ q^e-1 := expmod.symm.dvd'
  refine ⟨m*(q^e-1),?_,cover _ ?_ (dvd_mul_of_dvd_right dvd m),powers_allowed (by omega) div⟩ <;>
    dsimp [k] at high <;> omega

/-- It suffices to visit the tail of the multiples of any single positive d.
The auxiliary modulus d*m+1 allows every target m to be reached in two applications. -/
theorem cover_iff (d : ℕ) (hd : 0 < d) :
    OMA.R_oeis_a359256_R1.H2 ↔ ∃ T : ℕ, ∀ x : ℕ, T < x → d ∣ x → (∃ n : ℕ, 1 ≤ n ∧ a n = x) := by
  constructor
  · intro all
    exact ⟨0,fun x hx _ => all x hx⟩
  rintro ⟨T,cover⟩ m hm
  rcases eq_or_lt_of_le hm with eq | big
  · subst m
    exact ⟨1,by omega,a_one⟩
  let r := d*m+1
  have hr : 1 < r := by dsimp [r]; nlinarith
  have rcop : r.Coprime d := (Nat.coprime_mul_left_add_left 1 d m).2 (Nat.coprime_one_left _)
  have mcop : m.Coprime r := (Nat.coprime_mul_right_add_right m 1 d).2 (Nat.coprime_one_right _)
  have second : ∀ y : ℕ, 0 < y → r ∣ y → (∃ n : ℕ, 1 ≤ n ∧ a n = y) :=
    fun y hy hdiv => lift_multiple hd hy hr hdiv rcop cover
  exact lift_multiple (by omega : 0 < r) hm big (dvd_refl m) mcop second


open Finset
open scoped Classical

/-- Pool all skipped values up to B, allowing a different skipped value per hit.
Indexing the hits by I lets us charge a whole selection of columns at once. -/
private lemma charge (I : Finset ℕ) (B : ℕ) (x : ℕ → ℕ)
    (inj : Set.InjOn x I)
    (hit : ∀ i ∈ I, 1 < x i ∧ (∃ n : ℕ, 1 ≤ n ∧ a n = x i) ∧
      ∃ y : ℕ, 0 < y ∧ y ≤ B ∧ (¬ ∃ n : ℕ, 1 ≤ n ∧ a n = y) ∧
        ∀ p : ℕ, p.Prime → p ∣ x i + y → p ∣ y) :
    I.card ≤ B := by
  have atIndex (i) (hi : i ∈ I) : ∃ k, a (k+2) = x i := by
    obtain ⟨big,⟨n,hn,e⟩,_⟩ := hit i hi
    have : n ≠ 1 := by rintro rfl; rw [a_one] at e; omega
    exact ⟨n-2,by rwa [show n-2+2=n by omega]⟩
  choose! k hk using atIndex
  let f (i : ℕ) := next (terms (k i))
  have data (i) (hi : i ∈ I) : 0 < f i ∧ f i ≤ B ∧ f i ∉ terms (k i) := by
    obtain ⟨_,_,y,pos,le,miss,allowed⟩ := hit i hi
    have ad : y ∈ {v : ℕ | 0 < v ∧ v ∉ terms (k i) ∧
        ∀ p : ℕ, p.Prime → p ∣ (terms (k i)).getLastD 0 + v → p ∣ v} :=
      ⟨pos,fun h => miss (from_mem h),by rwa [last_eq,hk i hi]⟩
    have spec := Nat.sInf_mem (Set.nonempty_of_mem ad)
    exact ⟨spec.1,(Nat.sInf_le ad).trans le,spec.2.1⟩
  have diff (i) (j) (hj : j∈I) (lt : k i < k j) : f i ≠ f j := by
    intro eq
    apply (data j hj).2.2
    rw [←eq]
    change next (terms (k i)) ∈ terms (k j)
    rw [← a_add_three]
    exact mem_terms _ _ (by omega) (by omega)
  have fi : Set.InjOn f I := by
    intro i hi j hj eq
    rcases lt_trichotomy (k i) (k j) with lt|e|gt
    · exact (diff i j hj lt eq).elim
    · apply inj hi hj
      rw [← hk i hi,← hk j hj,e]
    · exact (diff j i hi gt eq.symm).elim
  have b : I.card ≤ (Icc 1 B).card := card_le_card_of_injOn f
    (fun i hi => mem_Icc.mpr ⟨(data i hi).1,(data i hi).2.1⟩) fi
  simpa using b

private lemma power_edge {x y e : ℕ} (hy : 2 ∣ y) (eq : x+y=2^e) :
    ∀ p : ℕ, p.Prime → p ∣ x+y → p ∣ y := by
  intro p hp h
  rw [eq] at h
  exact (hp.dvd_of_dvd_pow h).trans hy

/-- A missing even value bounds the number of columns with more
than m marks, independently of the number of columns sampled. -/
private lemma crowded (m t : ℕ) (hm : 0 < m) (even : 2 ∣ m)
    (miss : ¬ ∃ n : ℕ, 1 ≤ n ∧ a n = m)
    (C : Finset ℕ) (hc : ∀ j ∈ C, t < j) :
    let marks (j : ℕ) := (Icc 1 t).filter fun i =>
      m+1 < 2^i ∧ ∃ n : ℕ, 1 ≤ n ∧ a n = 2^j - (2^i - m)
    (C.filter fun j => m < (marks j).card).card ≤ 2^t := by
  intro marks
  let y (i : ℕ) := 2^i - m
  let J := C.filter fun j => m < (marks j).card
  have pw {i j : ℕ} (h : i < j) : (2:ℕ)^i < 2^j := Nat.pow_lt_pow_right (by decide) h
  have row (j) (hj : j ∈ J) : ∃ i ∈ marks j, ¬ ∃ n : ℕ, 1 ≤ n ∧ a n = y i := by
    by_contra! all
    apply (Nat.not_le_of_gt (mem_filter.mp hj).2)
    apply charge (marks j) m y
    · intro i hi r hr e
      have u := (mem_filter.mp hi).2.1
      have v := (mem_filter.mp hr).2.1
      dsimp only [y] at e
      rcases lt_trichotomy i r with lt|eq|gt
      · have := pw lt; omega
      · exact eq
      · have := pw gt; omega
    · intro i hi
      have u := (mem_filter.mp hi).2.1
      exact ⟨by dsimp only [y]; omega,all i hi,m,hm,le_rfl,miss,
        power_edge (e := i) even (Nat.sub_add_cancel (by omega))⟩
  choose! i im missing using row
  let x (j : ℕ) := 2^j - y (i j)
  have bounds (j) (hj : j ∈ J) :
      1 < y (i j) ∧ y (i j) ≤ 2^t ∧ 2^t < x j ∧ x j < 2^j := by
    obtain ⟨hi,lt,_⟩ := mem_filter.mp (im j hj)
    have u := Nat.pow_le_pow_right (n := 2) (by decide) (mem_Icc.mp hi).2
    have v := Nat.pow_le_pow_right (n := 2) (by decide)
      (show t+1 ≤ j from hc _ (mem_filter.mp hj).1)
    rw [pow_succ] at v
    dsimp only [x,y]
    omega
  have ordered (j k) (hj : j ∈ J) (hk : k ∈ J) (lt : j < k) : x j < x k := by
    have v := Nat.pow_le_pow_right (n := 2) (by decide) (show j+1 ≤ k from lt)
    rw [pow_succ] at v
    have u := pw (hc j (mem_filter.mp hj).1)
    have w := (bounds k hk).2.1
    have z := (bounds j hj).2.2.2
    change x j < 2^k - y (i k)
    omega
  apply charge J (2^t) x
  · intro j hj k hk e
    rcases lt_trichotomy j k with lt|eq|gt
    · exact ((ordered j k hj hk lt).ne e).elim
    · exact eq
    · exact ((ordered k j hk hj gt).ne e.symm).elim
  · intro j hj
    obtain ⟨lo,up,gt,lt⟩ := bounds j hj
    obtain ⟨hi,_,seen⟩ := mem_filter.mp (im j hj)
    have pos : 0 < (2:ℕ)^t := by positivity
    have ev : 2 ∣ y (i j) :=
      Nat.dvd_sub (dvd_pow_self 2 (show i j ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hi).1)) even
    refine ⟨by omega,seen,y (i j),by omega,up,missing j hj,power_edge (e := j) ev ?_⟩
    exact Nat.sub_add_cancel (by omega)

/-- For arbitrarily large widths t, more than two thirds of the
columns contain a hit. No multiplicity is required. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → 2 ∣ m → ∀ T : ℕ, ∃ t ≥ T,
    let marks (j : ℕ) := (Icc 1 t).filter fun i =>
      m+1 < 2^i ∧ ∃ n : ℕ, 1 ≤ n ∧ a n = 2^j - (2^i - m)
    2 * 2^t < ((Ioc t (t + 3 * 2^t)).filter fun j => 0 < (marks j).card).card

/-- Eventually at most a third of the columns have between one and m
marks. Empty columns are unrestricted. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → 2 ∣ m → ∃ T : ℕ, ∀ t ≥ T,
    let marks (j : ℕ) := (Icc 1 t).filter fun i =>
      m+1 < 2^i ∧ ∃ n : ℕ, 1 ≤ n ∧ a n = 2^j - (2^i - m)
    ((Ioc t (t + 3 * 2^t)).filter fun j =>
      0 < (marks j).card ∧ (marks j).card ≤ m).card ≤ 2^t

theorem main : H1 → H2 → OMA.R_oeis_a359256_R1.H2 := by
  intro cover sparse
  apply (cover_iff 2 (by decide)).mpr
  refine ⟨0,?_⟩
  intro m hm even
  by_contra miss
  obtain ⟨T,hT⟩ := sparse m hm even
  obtain ⟨t,ht,lower⟩ := cover m hm even T
  let C := Ioc t (t + 3 * 2^t)
  let marks (j : ℕ) := (Icc 1 t).filter fun i =>
    m+1 < 2^i ∧ ∃ n : ℕ, 1 ≤ n ∧ a n = 2^j - (2^i - m)
  have small := hT t ht
  have big := crowded m t hm even miss C (fun _ h => (mem_Ioc.mp h).1)
  let S := C.filter fun j => 0 < (marks j).card ∧ (marks j).card ≤ m
  let D := C.filter fun j => m < (marks j).card
  change S.card ≤ 2^t at small
  change D.card ≤ 2^t at big
  have sub : (C.filter fun j => 0 < (marks j).card) ⊆ S ∪ D := by
    intro j hj
    obtain ⟨h,p⟩ := mem_filter.mp hj
    rcases le_or_gt (marks j).card m with le|gt
    · exact mem_union_left _ (mem_filter.mpr ⟨h,p,le⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h,gt⟩)
  have lim := (card_le_card sub).trans (card_union_le S D)
  change 2 * 2^t < (C.filter fun j => 0 < (marks j).card).card at lower
  omega

end OMA.R_oeis_a359256_R1_H2_R3
