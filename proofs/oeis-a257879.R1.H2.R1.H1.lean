import OMAReductions.R_oeis_a257879_R1_H2_R1
import Mathlib

/-!
Suppose the label -b has not occurred. Whenever a point y > b is reached with
y-b still unused, the next jump must have label -i for some 0 < i < b.
The induction deadlines bound the heights of all such points. By counting down
from them in steps of b we bound the number of sources with a previously
visited point above them in their residue class. All other sources have a
common bound on their rises. Distinct jumps then force a negative final height.
-/

open OMA.S_oeis_a257879 OMA.R_oeis_a257879_R1 OMA.R_oeis_a257879_R1_H2_R1
open Finset

namespace NegativeCoverage

private def deadline (a i : ℕ) := (i+1)^3 * 5^i * (a+1)

-- Time t denotes the position after t jumps. The jump from time t to t+1
-- has label J t, distinct from the initial seed d.
private noncomputable def X (a : ℕ) (d : ℤ) (t : ℕ) :=
  (state a d t).1.getD 0 0

private noncomputable def J (a : ℕ) (d : ℤ) (t : ℕ) :=
  (state a d (t+1)).2.getD 0 0

variable (a : ℕ) (d : ℤ)

private lemma extend (t : ℕ) :
    state a d (t+1) =
      (X a d (t+1) :: (state a d t).1, J a d t :: (state a d t).2) ∧
    X a d (t+1) ∉ (state a d t).1 ∧ J a d t ∉ (state a d t).2 := by
  obtain ⟨v,e,h,hv,he,_⟩ := step_spec (state a d t).1 (state a d t).2
  change state a d (t+1) = _ at h
  unfold X J
  rw [h]
  exact ⟨rfl,hv,he⟩

private lemma seen (t v : ℕ) :
    v ∈ (state a d t).1 ↔ ∃ i ≤ t, X a d i = v := by
  induction t with
  | zero => simp [X, state, eq_comm]
  | succ t ih =>
    rw [(extend a d t).1, List.mem_cons, ih]
    constructor
    · rintro (he | ⟨i,hi,he⟩)
      · exact ⟨t+1, le_rfl, he.symm⟩
      · exact ⟨i,by omega,he⟩
    · rintro ⟨i,hi,he⟩
      rcases Nat.eq_or_lt_of_le hi with rfl | h
      · exact .inl he.symm
      · exact .inr ⟨i,by omega,he⟩

private lemma used (t : ℕ) (z : ℤ) :
    z ∈ (state a d t).2 ↔ z = d ∨ ∃ i < t, J a d i = z := by
  induction t with
  | zero => simp [state]
  | succ t ih =>
    rw [(extend a d t).1, List.mem_cons, ih]
    constructor
    · rintro (he | he | ⟨i,hi,he⟩)
      · exact .inr ⟨t,by omega,he.symm⟩
      · exact .inl he
      · exact .inr ⟨i,by omega,he⟩
    · rintro (he | ⟨i,hi,he⟩)
      · exact .inr (.inl he)
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | h
      · exact .inl he.symm
      · exact .inr (.inr ⟨i,h,he⟩)

private lemma X_inj : Function.Injective (X a d) := by
  have h : ∀ i j, i < j → X a d i ≠ X a d j := by
    rintro i (_ | j) hlt he
    · omega
    exact (extend a d j).2.1 ((seen a d j _).mpr ⟨i,by omega,he⟩)
  intro i j he
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact (h i j hlt he).elim
  · exact heq
  · exact (h j i hgt he.symm).elim

private lemma J_inj : Function.Injective (J a d) := by
  have h : ∀ i j, i < j → J a d i ≠ J a d j := by
    intro i j hlt he
    exact (extend a d j).2.2 ((used a d j _).mpr (.inr ⟨i,hlt,he⟩))
  intro i j he
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact (h i j hlt he).elim
  · exact heq
  · exact (h j i hgt he.symm).elim

private lemma greedy (t : ℕ) :
    J a d t = (X a d (t+1) : ℤ) - X a d t ∧
    (∀ v : ℕ, 1 ≤ v → v < X a d t → v ∉ (state a d t).1 →
      (v : ℤ) - X a d t ∉ (state a d t).2 →
      v ≤ X a d (t+1) ∧ X a d (t+1) < X a d t) ∧
    (∀ u : ℕ, 0 < u → X a d t + u ∉ (state a d t).1 →
      (u : ℤ) ∉ (state a d t).2 → X a d (t+1) ≤ X a d t + u) := by
  unfold X J
  rw [state]
  unfold step
  simp only
  set A := (state a d t).1
  set D := (state a d t).2
  set x := A.getD 0 0
  set g := Nat.findGreatest (fun v => 1 ≤ v ∧ (v : ℤ) - x ∉ D ∧ v ∉ A) (x-1)
  have low : ∀ v : ℕ, 1 ≤ v → v < x → v ∉ A → (v : ℤ) - x ∉ D → v ≤ g := by
    intro v hv hlt hA hD
    exact Nat.le_findGreatest (by omega) ⟨hv,hD,hA⟩
  by_cases hg : g ≠ 0
  · rw [if_pos hg]
    simp only [List.getD_cons_zero]
    have hg' : g ≤ x-1 := Nat.findGreatest_le _
    refine ⟨trivial,fun v hv hl hA hD => ⟨low v hv hl hA hD, by omega⟩,?_⟩
    intro u _ _ _
    omega
  · rw [if_neg hg]
    simp only [List.getD_cons_zero]
    refine ⟨by omega,?_,?_⟩
    · intro v hv hl hA hD
      have := low v hv hl hA hD
      omega
    · intro u hu hA hD
      apply Nat.add_le_add_left
      exact Nat.sInf_le (show u ∈ {u : ℕ | 0 < u ∧ (u:ℤ) ∉ D ∧ x+u ∉ A} from ⟨hu,hD,hA⟩)

-- On a rise, every smaller positive value is blocked by a value or a label.
private lemma rise_bound (t : ℕ) (hr : X a d t < X a d (t+1)) :
    X a d (t+1) ≤ 2*t + 3 := by
  let A := (state a d t).1.toFinset
  let D := (state a d t).2.toFinset
  let f := fun z : ℤ => (z + X a d t).toNat
  have sub : Ico 1 (X a d (t+1)) ⊆ A ∪ D.image f := by
    intro v hv
    obtain ⟨hv1,hv2⟩ := mem_Ico.mp hv
    by_cases hA : v ∈ (state a d t).1
    · exact mem_union_left _ (List.mem_toFinset.mpr hA)
    have hD : (v : ℤ) - X a d t ∈ (state a d t).2 := by
      by_contra hn
      rcases lt_trichotomy v (X a d t) with hl | he | hg
      · have := (greedy a d t).2.1 v hv1 hl hA hn
        omega
      · exact hA ((seen a d t v).mpr ⟨t,le_rfl,he.symm⟩)
      · have hu : X a d t + (v - X a d t) = v := by omega
        have he : ((v - X a d t : ℕ) : ℤ) = (v : ℤ) - X a d t := by omega
        have := (greedy a d t).2.2 (v - X a d t) (by omega) (by rwa [hu]) (by rwa [he])
        omega
    exact mem_union_right _ (mem_image.mpr ⟨_,List.mem_toFinset.mpr hD,by simp [f]⟩)
  have h := (card_le_card sub).trans (card_union_le _ _)
  have ha : A.card ≤ t+1 := (List.toFinset_card_le _).trans_eq (inv a d t).2.2.1
  have hd : (D.image f).card ≤ t+1 :=
    card_image_le.trans ((List.toFinset_card_le _).trans_eq (inv a d t).2.2.2.1)
  rw [Nat.card_Ico] at h
  omega

private lemma height (t : ℕ) : X a d t ≤ a + 2*t + 1 := by
  induction t with
  | zero => simp [X,state]
  | succ t ih =>
    by_cases h : X a d t < X a d (t+1)
    · have := rise_bound a d t h
      omega
    · omega

private lemma jump_bound (N t : ℕ) (ht : t < N) : J a d t ≤ 2*(N:ℤ)+1 := by
  have he := (greedy a d t).1
  by_cases h : X a d t < X a d (t+1)
  · have := rise_bound a d t h
    omega
  · omega

private def obstructed (b t : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ X a d t + m*b ∈ (state a d t).1

-- Each gap just below a source requires a smaller negative label.
private def gaps (b N : ℕ) : Prop :=
  ∀ t < N, b < X a d t → X a d t - b ∉ (state a d t).1 →
    ∃ i : ℕ, 1 ≤ i ∧ i < b ∧ J a d t = -(i:ℤ) ∧ X a d t ≤ a + 2*deadline a i + 1

variable {a d} {b N : ℕ}

private lemma fill_gaps (hd : 0 ≤ d) (hb : 1 ≤ b)
    (hn : -(b:ℤ) ∉ (state a d N).2)
    (ih : ∀ i < b, 1 ≤ i → -(i:ℤ) ∈ (state a d (deadline a i)).2) :
    gaps a d b N := by
  intro t ht hy hg
  have hnb : ((X a d t - b : ℕ) : ℤ) - X a d t ∉ (state a d t).2 := by
    rw [show ((X a d t - b : ℕ) : ℤ) - X a d t = -(b:ℤ) by omega]
    intro hm
    apply hn
    rcases (used a d t _).mp hm with he | ⟨u,hu,he⟩
    · omega
    · exact (used a d N _).mpr (.inr ⟨u,by omega,he⟩)
  have hlt := (greedy a d t).2.1 (X a d t - b) (by omega) (by omega) hg hnb
  have hne : J a d t ≠ -(b:ℤ) := fun he => hn ((used a d N _).mpr (.inr ⟨t,ht,he⟩))
  have hj := (greedy a d t).1
  let i := X a d t - X a d (t+1)
  have hi : 1 ≤ i := by omega
  have hib : i < b := by omega
  have he : J a d t = -(i:ℤ) := by omega
  refine ⟨i,hi,hib,he,?_⟩
  rcases (used a d _ _).mp (ih i hib hi) with h | ⟨u,hu,he'⟩
  · omega
  · have := J_inj a d (he.trans he'.symm)
    have := height a d t
    omega

-- Associate each obstructed source to a gap of the same residue class
-- by taking the nearest previously visited point strictly above it.
private lemma charge (hb : 1 ≤ b) (hg : gaps a d b N) (t : ℕ) (ht : t < N)
    (ho : obstructed a d b t) :
    ∃ i m : ℕ, i < b ∧ m < (a+2*deadline a i+1)/b ∧
      ∃ u : ℕ, J a d u = -(i:ℤ) ∧ X a d u = X a d t + (m+1)*b := by
  classical
  unfold obstructed at ho
  let k := Nat.find ho
  obtain ⟨hk,hm⟩ := Nat.find_spec ho
  change 0 < k at hk
  change X a d t + k*b ∈ (state a d t).1 at hm
  obtain ⟨u,hu,he⟩ := (seen a d t _).mp hm
  have hkb := Nat.mul_pos hk hb
  have hut : u < t := by
    by_contra! h
    have : u = t := by omega
    subst u
    omega
  have hprev : X a d u - b ∉ (state a d u).1 := by
    intro hm'
    obtain ⟨v,hv,hv'⟩ := (seen a d u _).mp hm'
    have hsub : X a d u - b = X a d t + (k-1)*b := by
      rw [Nat.sub_mul,one_mul]
      have := Nat.mul_le_mul_right b hk
      omega
    by_cases h1 : k = 1
    · have hev : X a d v = X a d t := by rw [hv',hsub,h1]; simp
      have := X_inj a d hev
      omega
    · apply Nat.find_min ho (show k-1 < k by omega)
      exact ⟨by omega,(seen a d t _).mpr ⟨v,by omega,hv'.trans hsub⟩⟩
  have hpos : b < X a d u := by
    have hmul := Nat.mul_le_mul_right b hk
    have hne : X a d u ≠ b := by
      intro heq
      have htx : X a d t = 0 := by omega
      have htz : 0 < t := by omega
      obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      obtain ⟨v,e,hs,_,_,hv,_⟩ := step_spec (state a d s).1 (state a d s).2
      change state a d (s+1) = _ at hs
      unfold X at htx
      rw [hs,List.getD_cons_zero] at htx
      omega
    omega
  obtain ⟨i,_,hi,hj,hbound⟩ := hg u (by omega) hpos hprev
  refine ⟨i,k-1,hi,?_,u,hj,?_⟩
  · have : k ≤ (a+2*deadline a i+1)/b :=
      (Nat.le_div_iff_mul_le hb).mpr (by omega)
    omega
  · rwa [Nat.sub_add_cancel hk]

private lemma count_obstructed (hb : 1 ≤ b) (hg : gaps a d b N)
    (B : Finset ℕ) (hB : ∀ t ∈ B, t < N ∧ obstructed a d b t) :
    B.card ≤ ∑ i ∈ range b, (a+2*deadline a i+1)/b := by
  classical
  let pairs : Finset (Σ _ : ℕ, ℕ) :=
    (range b).sigma fun i => range ((a+2*deadline a i+1)/b)
  have hex : ∀ t ∈ B, ∃ p ∈ pairs, ∃ u : ℕ, J a d u = -(p.1:ℤ) ∧
      X a d u = X a d t + (p.2+1)*b := by
    intro t ht
    obtain ⟨hlt,ho⟩ := hB t ht
    obtain ⟨i,m,hi,hm,h⟩ := charge hb hg t hlt ho
    exact ⟨⟨i,m⟩,mem_sigma.mpr ⟨mem_range.mpr hi,mem_range.mpr hm⟩,h⟩
  choose! f hf hf' using hex
  have hcard : B.card ≤ pairs.card := by
    refine card_le_card_of_injOn f (fun t ht => hf t ht) ?_
    intro t ht s hs he
    obtain ⟨u,hu,hu'⟩ := hf' t ht
    obtain ⟨v,hv,hv'⟩ := hf' s hs
    rw [he] at hu hu'
    have huv := J_inj a d (hu.trans hv.symm)
    subst v
    exact X_inj a d (by omega)
  simpa [pairs,card_sigma] using hcard

-- From an unobstructed source a jump by m*b, m ≥ 2, leaves a gap just
-- below its target. Its next jump must therefore use a small negative label.
private lemma after_multiple (hb : 1 ≤ b) (hg : gaps a d b N)
    (u m : ℕ) (hu : u+1 < N) (ho : ¬obstructed a d b u)
    (hm : 2 ≤ m) (hj : J a d u = ((m*b : ℕ) : ℤ)) :
    ∃ i : ℕ, 1 ≤ i ∧ i < b ∧ J a d (u+1) = -(i:ℤ) := by
  have he := (greedy a d u).1
  have hm' : 2*b ≤ m*b := Nat.mul_le_mul_right _ hm
  have hy : X a d (u+1) = X a d u + m*b := by omega
  have hprev : X a d (u+1) - b ∉ (state a d (u+1)).1 := by
    rw [(extend a d u).1,List.mem_cons]
    rintro (heq | hmem)
    · omega
    · apply ho
      refine ⟨m-1,by omega,?_⟩
      rwa [Nat.sub_mul,one_mul,← Nat.add_sub_assoc (by omega : b ≤ m*b),← hy]
  obtain ⟨i,hi,hib,hji,_⟩ := hg (u+1) hu (by omega) hprev
  exact ⟨i,hi,hib,hji⟩

-- Apart from the seed, at most |B|+b of these multiples can have been used
-- before the last step. One free multiple bounds all the other jumps.
private lemma free_multiple (hb : 1 ≤ b) (hg : gaps a d b N)
    (B : Finset ℕ) (hB : ∀ t < N, obstructed a d b t → t ∈ B) :
    ∃ m : ℕ, 2 ≤ m ∧ m < B.card+b+4 ∧ ∀ t < N, ((m*b : ℕ) : ℤ) ∉ (state a d t).2 := by
  classical
  let E := (range N).filter fun u => ∃ i : ℕ, 1 ≤ i ∧ i < b ∧ J a d u = -(i:ℤ)
  have hE : E.card ≤ b := by
    rw [← card_range b]
    refine card_le_card_of_injOn (fun u => (-J a d u).toNat) ?_ ?_
    · intro u hu
      obtain ⟨_,i,hi,hib,hj⟩ := mem_filter.mp hu
      apply mem_range.mpr
      change (-J a d u).toNat < b
      omega
    · intro u hu v hv he
      change (-J a d u).toNat = (-J a d v).toNat at he
      obtain ⟨_,i,hi,hib,hj⟩ := mem_filter.mp hu
      obtain ⟨_,k,hk,hkb,hj'⟩ := mem_filter.mp hv
      exact J_inj a d (by omega)
  let S := insert d (B.image (J a d) ∪ E.image (fun u => J a d (u-1)))
  have hS : S.card ≤ B.card + b + 1 := by
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le (card_image_le.trans hE))
  let f := fun m : ℕ => ((m*b : ℕ) : ℤ)
  have hf : Function.Injective f := by
    intro i j he
    exact Nat.eq_of_mul_eq_mul_right hb (Int.ofNat_inj.mp he)
  have hlt : S.card < ((Ico 2 (B.card+b+4)).image f).card := by
    rw [card_image_of_injective _ hf,Nat.card_Ico]
    omega
  obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hz
  obtain ⟨hm1,hm2⟩ := mem_Ico.mp hm
  refine ⟨m,hm1,hm2,?_⟩
  intro t ht hm
  apply hz'
  rcases (used a d _ _).mp hm with he | ⟨u,hu,he⟩
  · exact mem_insert.mpr (.inl he)
  apply mem_insert_of_mem
  by_cases ho : obstructed a d b u
  · exact mem_union_left _ (mem_image.mpr ⟨u,hB u (by omega) ho,he⟩)
  · have hnext := after_multiple hb hg u m (by omega) ho hm1 he
    exact mem_union_right _ (mem_image.mpr
      ⟨u+1,mem_filter.mpr ⟨mem_range.mpr (by omega),hnext⟩,he⟩)

private lemma regular_bound (hb : 1 ≤ b) (hg : gaps a d b N)
    (B : Finset ℕ) (hB : ∀ t < N, obstructed a d b t → t ∈ B) :
    ∀ t ∈ range N \ B, J a d t ≤ ((b*(B.card+b+4) : ℕ) : ℤ) := by
  obtain ⟨m,hm1,hm2,hm⟩ := free_multiple hb hg B hB
  intro t ht
  obtain ⟨ht',hn⟩ := mem_sdiff.mp ht
  have hlt := mem_range.mp ht'
  have hfree : X a d t + m*b ∉ (state a d t).1 :=
    fun h => hn (hB t hlt ⟨m,by omega,h⟩)
  have hy := (greedy a d t).2.2 (m*b) (Nat.mul_pos (by omega) hb) hfree (hm t hlt)
  have he := (greedy a d t).1
  have hle : m*b ≤ b*(B.card+b+4) := by
    rw [Nat.mul_comm m b]
    exact Nat.mul_le_mul_left _ hm2.le
  omega

private lemma twice_sum_range (m : ℕ) :
    2 * ∑ i ∈ range m, (i:ℤ) = (m:ℤ) * (m-1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

-- Sum the distinct regular labels directly, including the negative ones.
private lemma regular_sum (U : Finset ℕ) (L : ℕ)
    (hu : ∀ t ∈ U, J a d t ≤ (L:ℤ)) :
    2 * ∑ t ∈ U, J a d t ≤ 2*(U.card:ℤ)*L - U.card*(U.card-1 : ℤ) := by
  have h := sum_le_sum_range (s := U.image (J a d)) (c := (L:ℤ)) (by
    intro y hy
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    exact hu t ht)
  rw [sum_image (J_inj a d).injOn,card_image_of_injective _ (J_inj a d),
    sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at h
  linarith only [h,twice_sum_range U.card]

private lemma too_many (a B L N M : ℤ) (ha : 0 ≤ a) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hN : 2*L+6*B+a+2 ≤ N) (hM : N = M+B) :
    2*M*L - M*(M-1) + 2*B*(2*N+1) < -2*a := by
  have h1 : 5*B+a+2 ≤ M := by omega
  have h2 : B+a+1 ≤ M-1-2*L-4*B := by omega
  have h := mul_le_mul h1 h2 (by omega) (by omega)
  have h' : 4*B*B+2*B+2*a < (5*B+a+2)*(B+a+1) := by
    nlinarith [sq_nonneg B,sq_nonneg a,mul_nonneg hB ha]
  rw [hM]
  linarith only [h,h']

private lemma displacement (B : Finset ℕ) (L : ℕ) (hs : B ⊆ range N)
    (hl : ∀ t ∈ range N \ B, J a d t ≤ (L:ℤ))
    (hN : 2*L+6*B.card+a+2 ≤ N) : False := by
  let U := range N \ B
  have hU : N = U.card + B.card := by
    have := card_le_card hs
    rw [card_range] at this
    unfold U
    rw [card_sdiff_of_subset hs,card_range]
    omega
  have hbad := sum_le_card_nsmul B (J a d) (2*(N:ℤ)+1)
    (fun t ht => jump_bound a d N t (mem_range.mp (hs ht)))
  rw [nsmul_eq_mul] at hbad
  have hreg := regular_sum U L hl
  have hsum : (∑ t ∈ U, J a d t) + (∑ t ∈ B, J a d t) = (X a d N:ℤ) - a := by
    rw [sum_sdiff hs]
    calc
      _ = ∑ t ∈ range N, ((X a d (t+1):ℤ) - X a d t) :=
        sum_congr rfl fun t _ => (greedy a d t).1
      _ = _ := by rw [sum_range_sub (fun t => (X a d t:ℤ))]; rfl
  have hneg := too_many a B.card L N U.card (by omega) (by omega) (by omega)
    (by exact_mod_cast hN) (by exact_mod_cast hU)
  linarith only [hbad,hreg,hsum,hneg,Int.natCast_nonneg (X a d N)]

-- Summing the induction deadlines costs a geometric series. Counting
-- obstructions residue by residue supplies the division by b.
private lemma deadline_bound (hb : 1 ≤ b) (B : ℕ)
    (hB : B ≤ ∑ i ∈ range b, (a+2*deadline a i+1)/b) :
    2*(b*(B+b+4))+6*B+a+2 ≤ deadline a b := by
  have htotal : b*B ≤ b*(a+1) + 2*b^3*(a+1)*(∑ i ∈ range b, 5^i) := by
    calc
      _ ≤ b * ∑ i ∈ range b, (a+2*deadline a i+1)/b := Nat.mul_le_mul_left _ hB
      _ ≤ ∑ i ∈ range b, ((a+1) + 2*b^3*(a+1)*5^i) := by
        rw [mul_sum]
        refine sum_le_sum ?_
        intro i hi
        apply (Nat.mul_div_le _ _).trans
        have hle : i+1 ≤ b := mem_range.mp hi
        calc
          _ = (a+1) + 2*(i+1)^3*(a+1)*5^i := by unfold deadline; ring
          _ ≤ _ := by gcongr
      _ = _ := by rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,← mul_sum]
  have hgeo : (∑ i ∈ range b, 5^i)*4 ≤ (5:ℕ)^b :=
    (Nat.le_succ _).trans_eq (geom_sum_mul_add (4:ℕ) b)
  have hcount : 2*B ≤ 2*(a+1) + b^2*5^b*(a+1) := by
    apply Nat.le_of_mul_le_mul_left _ hb
    linarith only [htotal,Nat.mul_le_mul_left (b^3*(a+1)) hgeo]
  have hpow : 4*b+1 ≤ (5:ℕ)^b := by
    clear htotal hgeo hcount hB hb
    induction b with
    | zero => norm_num
    | succ b ih => rw [pow_succ]; omega
  have hpoly : 2*b^2+10*b+8 ≤ (3*b+1)*(4*b+1) := by
    nlinarith [Nat.mul_le_mul_left b hb]
  have hslack := Nat.mul_le_mul_right (a+1) (hpoly.trans (Nat.mul_le_mul_left _ hpow))
  unfold deadline
  linarith only [Nat.mul_le_mul_left (b+3) hcount, hslack, Nat.zero_le ((2*b^2+8*b+1)*a)]

private lemma covered (a : ℕ) (d : ℤ) (hd : 0 ≤ d) (b : ℕ) (hb : 1 ≤ b) :
    -(b:ℤ) ∈ (state a d (deadline a b)).2 := by
  classical
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_contra hn
    have hg := fill_gaps hd hb hn ih
    let B := (range (deadline a b)).filter (obstructed a d b)
    have hc := count_obstructed hb hg B fun t ht =>
      ⟨mem_range.mp (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
    have hl := regular_bound hb hg B fun t ht ho => mem_filter.mpr ⟨mem_range.mpr ht,ho⟩
    exact displacement B _ (filter_subset _ _) hl (deadline_bound hb B.card hc)

end NegativeCoverage

theorem OMA.solution : OMA.R_oeis_a257879_R1_H2_R1.H1 := by
  intro a d b hd hb
  exact pointIndex a d _ _ (NegativeCoverage.covered a d hd b hb)
