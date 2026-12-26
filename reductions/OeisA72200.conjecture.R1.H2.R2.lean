import OMAReductions.R_OeisA72200_conjecture_R1

-- Reduction OeisA72200.conjecture.R1.H2.R2 of step OeisA72200.conjecture.R1.H2
-- Credit: @marksbuild

/-!
# Sparse factorials, growing gaps and five pairs of digits

Unconditionally, the estimate below bounds the square of the number of
indices in [N,2N) whose factorial has at most r sixes by
110823 * 100^r * (901/1000)^d * N² for every 10^(2d) ≤ N.
For fixed shift h, two equal prefixes force the intervening product to
be close to a power of ten. Its growth rate bounds the number of such
pairs. Cauchy and a weighted count of decimal strings finish the estimate.

As a result, if even one index has at most 24 sixes, some such index m
at least as large immediately precedes a run of floor((A*m)^(1/100))
factorials with more than 24 sixes, for any prescribed multiplier A. Each test can choose its own A.
Only at these run boundaries do we ask for the two distribution tests.

H1 counts collisions modulo five. H2 bounds the imbalances of the two
digits in each residue class. Together the tests force all ten digits to
occur more than 24 times by the parallelogram identity and Cauchy.
Both tests include trailing zeros. Their conjunction is sufficient.
-/

namespace OMA.R_OeisA72200_conjecture_R1_H2_R2

open Finset

/-- Immediately before a long run, bound concentration in the five residue classes. -/
def H1 : Prop :=
  ∃ A : ℕ, 0 < A ∧ ∀ k : ℕ, 10000 < k →
    (∀ j : ℕ, 0 < j → j^100 ≤ A*k → 24 < (Nat.digits 10 (k+j).factorial).count 6) →
    let L := Nat.digits 10 k.factorial
    let D (i : ℕ) : ℤ := L.count i
    100 * (∑ i ∈ range 5, (D i + D (i+5))^2) ≤ 21 * (L.length : ℤ)^2

/-- At the same boundaries, bound the squared imbalances within the five classes. -/
def H2 : Prop :=
  ∃ A : ℕ, 0 < A ∧ ∀ k : ℕ, 10000 < k →
    (∀ j : ℕ, 0 < j → j^100 ≤ A*k → 24 < (Nat.digits 10 (k+j).factorial).count 6) →
    let L := Nat.digits 10 k.factorial
    let D (i : ℕ) : ℤ := L.count i
    1000 * (∑ i ∈ range 5, (D i - D (i+5))^2) ≤ 9 * (L.length : ℤ)^2

lemma width (S : Finset ℕ) (W M : ℕ)
    (bound : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → W*(j-i) ≤ M) :
    W*S.card ≤ M+W := by
  by_cases hs : S.Nonempty
  · have hlo := min'_mem S hs
    have hhi := max'_mem S hs
    have hle := min'_le S _ hhi
    have w := bound _ hlo _ hhi hle
    have inc : S ⊆ Icc (min' S hs) (max' S hs) :=
      fun x hx => mem_Icc.mpr ⟨min'_le S _ hx,le_max' S _ hx⟩
    have cap := card_le_card inc
    rw [Nat.card_Icc] at cap
    exact (Nat.mul_le_mul_left W (show S.card ≤ max' S hs - min' S hs + 1 by omega)).trans
      (by rw [mul_add,mul_one]; omega)
  · simp [not_nonempty_iff_eq_empty.mp hs]

lemma fiber_bound {α β : Type} [DecidableEq β] (S : Finset α) (T : Finset β)
    (f : α → β) (W M : ℕ) (maps : ∀ i ∈ S, f i ∈ T)
    (cap : ∀ b ∈ T, W*(S.filter fun i => f i = b).card ≤ M) :
    W*S.card ≤ T.card * M := by
  have count : S.card = ∑ b ∈ T, (S.filter fun i => f i = b).card :=
    card_eq_sum_card_fiberwise (f := f) (s := S) (t := T) maps
  rw [count,mul_sum]
  exact (sum_le_card_nsmul _ _ _ cap).trans (by simp)

lemma weaken_ratio (B p a b : ℕ) (hp : B ≤ p) (h : p*a ≤ (p+1)*b) :
    B*a ≤ (B+1)*b := by
  rcases le_total a b with hab|hab
  · exact Nat.mul_le_mul (by omega) hab
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hp
    nlinarith only [h, Nat.mul_le_mul_left t hab]

lemma spacing_aux (M B a b c t : ℕ) (ha : 0 < a) (hb : 0 < B)
    (hs : (M+t)*a ≤ M*b) (hx : B*b ≤ (B+1)*c) (hy : B*c ≤ (B+1)*a) :
    B*t ≤ 3*M := by
  have hh : B^2 * ((M+t)*a) ≤ (B+1)^2 * (M*a) := by
    calc
      _ ≤ B^2 * (M*b) := Nat.mul_le_mul_left _ hs
      _ = M*B * (B*b) := by ring
      _ ≤ M*B * ((B+1)*c) := Nat.mul_le_mul_left _ hx
      _ = M*(B+1) * (B*c) := by ring
      _ ≤ M*(B+1) * ((B+1)*a) := Nat.mul_le_mul_left _ hy
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left (c := a*B) _ (by positivity)
  have := Nat.mul_le_mul_left (M*a) hb
  nlinarith only [hh, this]

lemma span_aux (a b N h : ℕ) (ha : N^h ≤ 2*10^a)
    (hb : 10^b ≤ 2*(3*N)^h) : b ≤ a+h := by
  have u : 10^b < 10^(a+h+1) := by
    apply Nat.lt_of_le_of_lt hb
    calc
      _ = 2*3^h * N^h := by rw [mul_pow]; ring
      _ ≤ 2*10^h * (2*10^a) := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)) ha
      _ = 4*10^(a+h) := by rw [pow_add]; ring
      _ < 10^(a+h+1) := by rw [pow_succ, mul_comm _ 10]; gcongr; norm_num
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp u
  omega

/- At each positive shift h ≤ B, only O(N/B) pairs in [N,2N) can share
their leading d+1 digits, where B = 10^d and B² ≤ N. -/
set_option maxHeartbeats 3600000 in
lemma counts (N d h : ℕ) (hd : 10^d*10^d ≤ N) (hh : 1 ≤ h) (hu : h ≤ 10^d) :
    10^d * ((Ico N (2*N)).filter fun i =>
      i.factorial / 10^(Nat.log 10 i.factorial - d) =
      (i+h).factorial / 10^(Nat.log 10 (i+h).factorial - d)).card ≤ 20*N := by

  let seg (i h : ℕ) := (i+1).ascFactorial h
  have seg_zero (i : ℕ) : seg i 0 = 1 := rfl
  have seg_step (i h : ℕ) : seg i (h+1) = seg i h * (i+h+1) := by
    unfold seg
    rw [Nat.ascFactorial_succ, mul_comm, show i+1+h=i+h+1 by omega]

  have seg_fac (i h : ℕ) : i.factorial * seg i h = (i+h).factorial := by
    induction h with
    | zero => simp [seg_zero]
    | succ h ih =>
      rw [seg_step, ← mul_assoc, ih, ← Nat.add_assoc i h 1, Nat.factorial_succ, mul_comm]

  have seg_pos (i h : ℕ) : 0 < seg i h := by
    induction h with
    | zero => simp [seg_zero]
    | succ h ih => rw [seg_step]; positivity

  have seg_bounds (N i h : ℕ) (hi : N ≤ i) (hu : i+h ≤ 3*N) :
      N^h ≤ seg i h ∧ seg i h ≤ (3*N)^h := by
    induction h with
    | zero => simp [seg_zero]
    | succ h ih =>
      obtain ⟨hl,hh⟩ := ih (by omega)
      rw [seg_step,pow_succ,pow_succ]
      exact ⟨Nat.mul_le_mul hl (by omega), Nat.mul_le_mul hh hu⟩

  have slope (M i j h : ℕ) (hij : i ≤ j) (hu : j+h ≤ M) :
      (M + h*(j-i)) * seg i h ≤ M * seg j h := by
    induction h with
    | zero => simp [seg_zero]
    | succ h ih =>
      have step := ih (by omega)
      rw [seg_step,seg_step]
      calc
        _ = (M + h*(j-i)) * seg i h * (i+h+1) +
            (i+h+1) * ((j-i) * seg i h) := by ring
        _ ≤ M * seg j h * (i+h+1) + M * ((j-i) * seg j h) := by
          have mono : seg i h ≤ seg j h := by
            apply Nat.le_of_mul_le_mul_left (c := M) _ (by omega)
            exact (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans step
          exact Nat.add_le_add (Nat.mul_le_mul_right _ step)
            (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ mono))
        _ = M * seg j h * (i+h+1 + (j-i)) := by ring
        _ = _ := by rw [show i+h+1+(j-i)=j+h+1 by omega, mul_assoc]

  let cut (d i : ℕ) := Nat.log 10 i.factorial - d
  let head (d i : ℕ) := i.factorial / 10 ^ cut d i
  let jump (d h i : ℕ) := cut d (i+h) - cut d i

  have head_range (d i : ℕ) (hi : 10^d ≤ i) :
      10^d ≤ head d i ∧ head d i < 10^(d+1) := by
    have hh : d ≤ Nat.log 10 i.factorial :=
      Nat.le_log_of_pow_le (by decide) (hi.trans (Nat.self_le_factorial i))
    have he : d + cut d i = Nat.log 10 i.factorial := by unfold cut; omega
    unfold head
    constructor
    · rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add, he]
      exact Nat.pow_log_le_self _ (Nat.factorial_ne_zero i)
    · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show d+1+cut d i =
          (Nat.log 10 i.factorial).succ by omega]
      exact Nat.lt_pow_succ_log_self (by decide) _

  have envelope (d i : ℕ) :
      head d i * 10^cut d i ≤ i.factorial ∧
      i.factorial ≤ (head d i + 1) * 10^cut d i := by
    exact ⟨Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul
      (by positivity : 0 < 10 ^ cut d i)).mp (Nat.lt_succ_self _) |>.le⟩

  have close (d i h : ℕ) (hi : 10^d ≤ i) (hs : head d i = head d (i+h)) :
      10^d * seg i h ≤ (10^d+1) * 10^jump d h i ∧
      10^d * 10^jump d h i ≤ (10^d+1) * seg i h := by
    have mono : cut d i ≤ cut d (i+h) :=
      Nat.sub_le_sub_right (Nat.log_mono_right (Nat.factorial_le (by omega))) _
    have split : 10 ^ cut d (i+h) = 10 ^ cut d i * 10 ^ jump d h i := by
      rw [← pow_add]; unfold jump; rw [Nat.add_sub_of_le mono]
    obtain ⟨a,b⟩ := envelope d i
    obtain ⟨c,e⟩ := envelope d (i+h)
    rw [← hs, split, ← seg_fac] at c e
    have hp := (head_range d i hi).1
    constructor
    · apply weaken_ratio _ _ _ _ hp
      apply Nat.le_of_mul_le_mul_left (c := 10^cut d i) _ (by positivity)
      calc
        _ = (head d i * 10^cut d i) * seg i h := by ring
        _ ≤ _ := (Nat.mul_le_mul_right _ a).trans e
        _ = _ := by ring
    · apply weaken_ratio _ _ _ _ hp
      apply Nat.le_of_mul_le_mul_left (c := 10^cut d i) _ (by positivity)
      calc
        _ = head d i * (10^cut d i * 10^jump d h i) := by ring
        _ ≤ _ := c.trans (Nat.mul_le_mul_right _ b)
        _ = _ := by ring

  have spacing (N d h i j : ℕ) (hij : i ≤ j) (hi : 10^d ≤ i) (hj : j+h ≤ 3*N)
      (h₁ : head d i = head d (i+h)) (h₂ : head d j = head d (j+h))
      (he : jump d h i = jump d h j) :
      10^d * h * (j-i) ≤ 9*N := by
    have p := (close d i h hi h₁).2
    rw [he] at p
    have bound := spacing_aux _ _ _ _ _ _ (seg_pos i h) (by positivity : 0 < 10^d)
      (slope (3*N) i j h hij hj) (close d j h (hi.trans hij) h₂).1 p
    rw [mul_assoc]
    exact bound.trans (by omega)

  have span (N d h i j : ℕ) (hd : 10^d ≤ N)
      (hi : N ≤ i) (hj : N ≤ j) (hiu : i+h ≤ 3*N) (hju : j+h ≤ 3*N)
      (h₁ : head d i = head d (i+h)) (h₂ : head d j = head d (j+h)) :
      jump d h j ≤ jump d h i + h := by
    have pos : 0 < 10^d := by positivity
    have cmp : 10^d+1 ≤ 10^d*2 := by omega
    apply span_aux _ _ N h
    · apply Nat.le_of_mul_le_mul_left (c := 10^d) _ pos
      calc
        _ ≤ 10^d * seg i h := Nat.mul_le_mul_left _ (seg_bounds N i h hi hiu).1
        _ ≤ _ := (close d i h (hd.trans hi) h₁).1
        _ ≤ 10^d*2 * 10^jump d h i := Nat.mul_le_mul_right _ cmp
        _ = _ := by ring
    · apply Nat.le_of_mul_le_mul_left (c := 10^d) _ pos
      calc
        _ ≤ _ := (close d j h (hd.trans hj) h₂).2
        _ ≤ 10^d*2 * (3*N)^h := Nat.mul_le_mul cmp (seg_bounds N j h hj hju).2
        _ = _ := by ring

  let matchesAt (N d h : ℕ) : Finset ℕ :=
    (Ico N (2*N)).filter fun i => head d i = head d (i+h)
  let S := matchesAt N d h
  let T := S.image (jump d h)
  have pos : 0 < 10^d := by positivity
  have cap : 10^d ≤ N := (Nat.le_mul_of_pos_right _ pos).trans hd
  have hp : ∀ i ∈ S, N ≤ i ∧ i+h ≤ 3*N ∧ head d i = head d (i+h) := by
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    obtain ⟨hl,hu'⟩ := mem_Ico.mp hi
    exact ⟨hl,by omega,he⟩
  have ct : T.card ≤ 2*h := by
    have w : 1*T.card ≤ h+1 := by
      apply width
      intro a ha b hb hab
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
      obtain ⟨hil,hiu,he⟩ := hp i hi
      obtain ⟨hjl,hju,hf⟩ := hp j hj
      have := span N d h i j cap hil hjl hiu hju he hf
      omega
    omega
  have cf : 10^d*h*S.card ≤ T.card * (10*N) := by
    apply fiber_bound S T (jump d h) _ _ (fun i hi => mem_image_of_mem _ hi)
    intro b _
    have hb : 10^d * h ≤ N := (Nat.mul_le_mul_left _ hu).trans hd
    apply le_trans _ (show 9*N+10^d*h ≤ 10*N by omega)
    apply width
    intro i hi j hj hij
    obtain ⟨hi,ei⟩ := mem_filter.mp hi
    obtain ⟨hj,ej⟩ := mem_filter.mp hj
    obtain ⟨hil,_,he⟩ := hp i hi
    obtain ⟨_,hju,hf⟩ := hp j hj
    exact spacing N d h i j hij (cap.trans hil) hju he hf (ei.trans ej.symm)
  apply Nat.le_of_mul_le_mul_left (c := h) _ hh
  calc
    _ = 10^d*h*S.card := by dsimp [S]; ring
    _ ≤ _ := cf
    _ ≤ 2*h*(10*N) := Nat.mul_le_mul_right _ ct
    _ = _ := by ring
set_option maxHeartbeats 2600000 in
lemma sparse_prefix (N d : ℕ) (hd : 10^d*10^d ≤ N)
    (S T : Finset ℕ) (hs : S ⊆ Ico N (2*N))
    (ht : ∀ i ∈ S, i.factorial / 10^(Nat.log 10 i.factorial - d) ∈ T) :
    10^d * S.card^2 ≤ 123*T.card*N^2 := by
  let cut (d i : ℕ) := Nat.log 10 i.factorial - d
  let head (d i : ℕ) := i.factorial / 10 ^ cut d i
  let matchesAt (N d h : ℕ) : Finset ℕ :=
    (Ico N (2*N)).filter fun i => head d i = head d (i+h)

  let edges (S : Finset ℕ) (f : ℕ → ℕ × ℕ) : Finset (ℕ × ℕ) :=
    (S ×ˢ S).filter fun z => f z.1 = f z.2

  have linear (S : Finset ℕ) (T : Finset (ℕ × ℕ)) (f : ℕ → ℕ × ℕ)
      (maps : ∀ i ∈ S, f i ∈ T) : S.card^2 ≤ T.card * (edges S f).card := by
    let C (b : ℕ × ℕ) := S.filter fun i => f i = b
    have count : S.card = ∑ b ∈ T, (C b).card :=
      card_eq_sum_card_fiberwise (f := f) (s := S) (t := T) maps
    have he : (edges S f).card = ∑ b ∈ T, (C b).card^2 := by
      have em : Set.MapsTo (fun z : ℕ × ℕ => f z.1) ↑(edges S f) ↑T := by
        intro z hz
        exact maps _ (mem_product.mp (mem_filter.mp hz).1).1
      rw [card_eq_sum_card_fiberwise em]
      refine sum_congr rfl ?_
      intro b _
      have eq : ((edges S f).filter fun z => f z.1 = b) = C b ×ˢ C b := by
        ext z
        simp only [C,edges,mem_filter,mem_product]
        constructor
        · rintro ⟨⟨⟨hi,hj⟩,hij⟩,he⟩
          exact ⟨⟨hi,he⟩,hj,hij.symm.trans he⟩
        · rintro ⟨⟨hi,he⟩,hj,hf⟩
          exact ⟨⟨⟨hi,hj⟩,he.trans hf.symm⟩,he⟩
      rw [eq,card_product,sq]
    rw [count,he]
    simpa using sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℕ)) (fun b => (C b).card)

  let pairs (S : Finset ℕ) (f : ℕ → ℕ × ℕ) : Finset (ℕ × ℕ) :=
    (edges S f).filter fun z => z.1 < z.2

  have upper (S : Finset ℕ) (f : ℕ → ℕ × ℕ) :
      (edges S f).card ≤ S.card + 2 * (pairs S f).card := by
    let P := pairs S f
    let D := S.image (fun i => (i,i))
    have sub : edges S f ⊆ D ∪ (P ∪ P.image Prod.swap) := by
      rintro ⟨a,b⟩ hab
      obtain ⟨hp,he⟩ := mem_filter.mp hab
      obtain ⟨ha,hb⟩ := mem_product.mp hp
      change f a = f b at he
      rcases lt_trichotomy a b with h|rfl|h
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hab,h⟩))
      · exact mem_union_left _ (mem_image.mpr ⟨a,ha,rfl⟩)
      · refine mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨(b,a),?_,rfl⟩))
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,he.symm⟩,h⟩
    have h := (card_le_card sub).trans (card_union_le _ _)
    have h₁ : D.card ≤ S.card := card_image_le
    have h₂ : (P ∪ P.image Prod.swap).card ≤ P.card + P.card :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    exact h.trans ((Nat.add_le_add h₁ h₂).trans (by rw [two_mul]))

  let key (d i : ℕ) := (i / 10^d, head d i)

  have short (d a b : ℕ) (hab : a < b) (he : key d a = key d b) :
      b-a ∈ Icc 1 (10^d) := by
    have h : a / 10^d = b / 10^d := congrArg Prod.fst he
    have hu := Nat.div_add_mod b (10^d)
    rw [← h] at hu
    have := Nat.div_add_mod a (10^d)
    have := Nat.mod_lt b (by positivity : 0 < 10^d)
    exact mem_Icc.mpr ⟨by omega,by omega⟩

  have pair_count (N d : ℕ) (hd : 10^d*10^d ≤ N)
      (S : Finset ℕ) (hs : S ⊆ Ico N (2*N)) :
      (pairs S (key d)).card ≤ 20*N := by
    let P := pairs S (key d)
    let gap (z : ℕ × ℕ) := z.2-z.1
    have mem : ∀ z ∈ P, z.1 ∈ S ∧ key d z.1 = key d z.2 ∧ z.1 < z.2 := by
      intro z hz
      obtain ⟨hz,lt⟩ := mem_filter.mp hz
      obtain ⟨hp,he⟩ := mem_filter.mp hz
      exact ⟨(mem_product.mp hp).1, he, lt⟩
    apply Nat.le_of_mul_le_mul_left (c := 10^d) _ (by positivity)
    have card : (Icc 1 (10^d)).card = 10^d := by simp [Nat.card_Icc]
    refine le_trans (fiber_bound P (Icc 1 (10^d)) gap _ (20*N) ?_ ?_) (by rw [card])
    · intro z hz
      obtain ⟨_,he,hlt⟩ := mem z hz
      exact short _ _ _ hlt he
    · intro h hh
      obtain ⟨hl,hu⟩ := mem_Icc.mp hh
      have cb : 10^d * (matchesAt N d h).card ≤ 20*N := counts N d h hd hl hu
      apply le_trans _ cb
      apply Nat.mul_le_mul_left
      apply card_le_card_of_injOn Prod.fst
      · intro z hz
        obtain ⟨hz,hg⟩ := mem_filter.mp hz
        obtain ⟨ha,he,hlt⟩ := mem z hz
        change z.2-z.1=h at hg
        refine mem_filter.mpr ⟨hs ha, ?_⟩
        rw [show z.1 + h = z.2 by omega]
        exact congrArg Prod.snd he
      · intro a ha b hb he
        obtain ⟨ha,ea⟩ := mem_filter.mp ha
        obtain ⟨hb,eb⟩ := mem_filter.mp hb
        have := (mem a ha).2.2
        have := (mem b hb).2.2
        unfold gap at ea eb
        exact Prod.ext he (by omega)
  let W := range (2*N / 10^d + 1)
  have wp : 10^d * W.card ≤ 3*N := by
    have dN : 10^d ≤ N := (Nat.le_mul_of_pos_right _ (by positivity)).trans hd
    dsimp [W]
    rw [card_range,mul_add,mul_one]
    have := Nat.div_add_mod (2*N) (10^d)
    omega
  have maps : ∀ i ∈ S, key d i ∈ W ×ˢ T := by
    intro i hi
    have hi' := (mem_Ico.mp (hs hi)).2
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right hi'.le)),ht i hi⟩
  have c := linear S (W ×ˢ T) (key d) maps
  rw [card_product] at c
  have count : (edges S (key d)).card ≤ 41*N := by
    have h := card_le_card hs
    rw [Nat.card_Ico] at h
    have := pair_count N d hd S hs
    exact (upper S (key d)).trans (by omega)
  calc
    _ ≤ _ := Nat.mul_le_mul_left _ c
    _ = (10^d * W.card) * T.card * (edges S (key d)).card := by ring
    _ ≤ 3*N * T.card * (41*N) := Nat.mul_le_mul (Nat.mul_le_mul_right _ wp) count
    _ = _ := by ring
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/27372216853668a7e6a30ba4643e64e848147300/reductions/OeisA72200.conjecture.R1.H2.R1.lean#L153-L157 (via LTS Wiki)
lemma digit_step (x : ℕ) :
    (Nat.digits 10 x).count 6 = (if x % 10 = 6 then 1 else 0) + (Nat.digits 10 (x / 10)).count 6 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hx, List.count_cons]; simp [Nat.add_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fe22134b06f8af1f04e427da35e1772c470bdc2d/reductions/OeisA72200.conjecture.R1.H2.R1.lean#L159-L175 (via LTS Wiki)
lemma digit_split (w : ℕ) : ∀ x : ℕ, (Nat.digits 10 x).count 6 =
    (Nat.digits 10 (x % 10 ^ w)).count 6 + (Nat.digits 10 (x / 10 ^ w)).count 6 := by
  induction w with
  | zero => intro x; simp [Nat.mod_one]
  | succ w ih =>
    intro x
    have hmod : x % 10 ^ (w + 1) = x % 10 + 10 * (x / 10 % 10 ^ w) := by
      rw [pow_succ']; exact Nat.mod_mul
    have hm : (x % 10 ^ (w + 1)) % 10 = x % 10 := by rw [hmod]; omega
    have hd : (x % 10 ^ (w + 1)) / 10 = x / 10 % 10 ^ w := by rw [hmod]; omega
    have hq : x / 10 ^ (w + 1) = (x / 10) / 10 ^ w := by rw [Nat.div_div_eq_div_mul, pow_succ']
    have hx := digit_step x
    have hr := digit_step (x % 10 ^ (w + 1))
    rw [hm, hd] at hr
    rw [hq]
    have := ih (x / 10)
    omega

/- An exponential bound for decimal strings with at most r sixes. -/
set_option maxHeartbeats 1200000 in
lemma word_count (d r : ℕ) :
    100^d * ((range (10^d)).filter fun i => (Nat.digits 10 i).count 6 ≤ r).card ≤
      100^r * 901^d := by
  let wt : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ f n => (if n%10 = 6 then 1 else 100) * f (n/10))
  have wt_zero (n : ℕ) : wt 0 n = 1 := rfl
  have wt_step (d n : ℕ) : wt (d+1) n = (if n%10 = 6 then 1 else 100)*wt d (n/10) := rfl
  have majorant (d n : ℕ) :
      100^d ≤ 100^(Nat.digits 10 n).count 6 * wt d n := by
    induction d generalizing n with
    | zero => rw [pow_zero,wt_zero,mul_one]; exact Nat.one_le_pow _ _ (by decide)
    | succ d ih =>
      rw [wt_step,digit_step n,pow_succ' 100 d,pow_add]
      split <;> simp only [pow_one,pow_zero,one_mul,mul_assoc]
      · exact Nat.mul_le_mul_left 100 (ih _)
      · rw [mul_left_comm]; exact Nat.mul_le_mul_left 100 (ih _)

  have group_ten (d n : ℕ) :
      ∑ i ∈ range 10, wt (d+1) (n*10+i) = 901*wt d n := by
    have eq : ∀ i ∈ range 10, wt (d+1) (n*10+i) = (if i=6 then 1 else 100)*wt d n := by
      intro i hi
      have := mem_range.mp hi
      rw [wt_step,show (n*10+i)%10=i by omega,show (n*10+i)/10=n by omega]
    rw [sum_congr rfl eq, ← sum_mul]
    have h : (∑ i ∈ range 10, if i=6 then (1:ℕ) else 100) = 901 := by decide
    rw [h]

  have blocks (d n : ℕ) :
      ∑ i ∈ range (n*10), wt (d+1) i = 901 * ∑ i ∈ range n, wt d i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul,sum_range_add,ih,group_ten,sum_range_succ,mul_add]

  have total (d : ℕ) : ∑ i ∈ range (10^d), wt d i = 901^d := by
    induction d with
    | zero => simp [wt_zero]
    | succ d ih => rw [pow_succ 10,blocks,ih,pow_succ' 901]

  let words (d r : ℕ) := (range (10^d)).filter fun i => (Nat.digits 10 i).count 6 ≤ r
  calc
    _ = ∑ _i ∈ words d r, 100^d := by simp [words,mul_comm]
    _ ≤ ∑ i ∈ words d r, 100^r * wt d i := by
      refine sum_le_sum ?_
      intro i hi
      have h := (mem_filter.mp hi).2
      exact (majorant d i).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h))
    _ ≤ ∑ i ∈ range (10^d), 100^r * wt d i :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := by rw [← mul_sum,total]
/-- A finite exceptional-set inequality, valid for every digit budget r. -/
theorem estimate (N d r : ℕ) (hd : 10^d*10^d ≤ N) :
    1000^d * ((Ico N (2*N)).filter fun i => (Nat.digits 10 i.factorial).count 6 ≤ r).card^2 ≤ 110823 * 100^r * 901^d * N^2 := by
  let block (N r : ℕ) := ((Ico N (2*N)).filter fun i => (Nat.digits 10 i.factorial).count 6 ≤ r)
  let cut (d i : ℕ) := Nat.log 10 i.factorial - d
  let head (d i : ℕ) := i.factorial / 10 ^ cut d i
  have head_range (d i : ℕ) (hi : 10^d ≤ i) :
      10^d ≤ head d i ∧ head d i < 10^(d+1) := by
    have hh : d ≤ Nat.log 10 i.factorial :=
      Nat.le_log_of_pow_le (by decide) (hi.trans (Nat.self_le_factorial i))
    have he : d + cut d i = Nat.log 10 i.factorial := by unfold cut; omega
    unfold head
    constructor
    · rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add, he]
      exact Nat.pow_log_le_self _ (Nat.factorial_ne_zero i)
    · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show d+1+cut d i =
          (Nat.log 10 i.factorial).succ by omega]
      exact Nat.lt_pow_succ_log_self (by decide) _

  have envelope (d i : ℕ) :
      head d i * 10^cut d i ≤ i.factorial ∧
      i.factorial ≤ (head d i + 1) * 10^cut d i := by
    exact ⟨Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul
      (by positivity : 0 < 10 ^ cut d i)).mp (Nat.lt_succ_self _) |>.le⟩
  let words (d r : ℕ) := (range (10^d)).filter fun i => (Nat.digits 10 i).count 6 ≤ r
  have maps : ∀ i ∈ block N r, head d i ∈ words (d+1) r := by
    intro i hi
    obtain ⟨hl,hr⟩ := mem_filter.mp hi
    have low := (mem_Ico.mp hl).1
    have cap : 10^d ≤ N := (Nat.le_mul_of_pos_right _ (by positivity)).trans hd
    refine mem_filter.mpr ⟨mem_range.mpr (head_range d i (cap.trans low)).2,?_⟩
    have hh := digit_split (cut d i) i.factorial
    unfold head
    omega
  have sparse := sparse_prefix N d hd (block N r) (words (d+1) r) (filter_subset _ _) maps
  have cost : 100^d * (words (d+1) r).card ≤ 100^r * 901^(d+1) :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 100)
      (Nat.le_succ d))).trans (word_count (d+1) r)
  calc
    _ = 100^d * (10^d * (block N r).card^2) := by rw [← mul_assoc,← mul_pow]; rfl
    _ ≤ _ := Nat.mul_le_mul_left _ sparse
    _ = 123*(100^d * (words (d+1) r).card)*N^2 := by ring
    _ ≤ 123*(100^r * 901^(d+1))*N^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cost)
    _ = _ := by ring

theorem dyadic (N r a : ℕ) (hn : 10^(14*(7*r+17+2*a)) ≤ N) :
    2^a * ((Ico N (2*N)).filter fun i => (Nat.digits 10 i.factorial).count 6 ≤ r).card ≤ N := by
  let block (N r : ℕ) := ((Ico N (2*N)).filter fun i => (Nat.digits 10 i.factorial).count 6 ≤ r)
  let depth (r a : ℕ) := 7 * (7*r + 17 + 2*a)
  have grow (k : ℕ) : 2^k * 901^(7*k) ≤ 1000^(7*k) := by
    rw [pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _

  have ratio (r a : ℕ) :
      (2^a)^2 * (110823 * 100^r * 901^depth r a) ≤ 1000^depth r a := by
    calc
      _ ≤ (2^a)^2 * (2^17 * (2^7)^r * 901^depth r a) := by gcongr <;> norm_num
      _ = 2^(7*r + 17 + 2*a) * 901^depth r a := by
        rw [pow_add,pow_add,mul_comm 2 a,pow_mul 2 7 r,pow_mul 2 a 2]; ring
      _ ≤ _ := grow _
  have hd : 10^depth r a * 10^depth r a ≤ N := by
    rw [← pow_add,show depth r a + depth r a = 14*(7*r+17+2*a) by unfold depth; ring]
    exact hn
  have cap := estimate N (depth r a) r hd
  have bound : (2^a * (block N r).card)^2 ≤ N^2 := by
    apply Nat.le_of_mul_le_mul_left (c := 1000^depth r a) _ (by positivity)
    calc
      _ = (2^a)^2 * (1000^depth r a * (block N r).card^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ cap
      _ = ((2^a)^2 * (110823 * 100^r * 901^depth r a)) * N^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (ratio r a)
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp bound

/-- A sparse block forces a last occurrence before a power-length gap. -/
lemma gap_from_count (P : ℕ → Prop) [DecidablePred P] (k N B A : ℕ)
    (hk : P k) (start_le : k ≤ N) (size : 4*B ≤ N) (limit : A*(2*N) ≤ B^100)
    (hN : 0 < N) (cap : 4*B*((Ico N (2*N)).filter P).card ≤ N) :
    ∃ m ≥ k, P m ∧ ∀ j : ℕ, 0 < j → j^100 ≤ A*m → ¬ P (m+j) := by
  let S := (Ico N (2*N)).filter P
  by_contra! h
  have inc : Ico (N+B) (2*N) ⊆ (S ×ˢ range B).image (fun z => z.1+z.2) := by
    intro t ht
    obtain ⟨hl,hu⟩ := mem_Ico.mp ht
    let V := (Icc k t).filter P
    have nonempty : V.Nonempty := ⟨k,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,hk⟩⟩
    let m := V.max' nonempty
    have hm : m ∈ V := max'_mem _ _
    obtain ⟨hm,hp⟩ := mem_filter.mp hm
    obtain ⟨lo,hi⟩ := mem_Icc.mp hm
    obtain ⟨j,hj,hpow,p⟩ := h m lo hp
    have jB : j ≤ B := (Nat.pow_le_pow_iff_left (by decide : 100 ≠ 0)).mp
      (hpow.trans ((Nat.mul_le_mul_left A (by omega : m ≤ 2*N)).trans limit))
    have skip : t < m+j := by
      by_contra! no
      have hh : m+j ∈ V := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,no⟩,p⟩
      have : m+j ≤ m := le_max' V _ hh
      omega
    refine mem_image.mpr ⟨(m,t-m),mem_product.mpr ⟨?_,mem_range.mpr (by dsimp; omega)⟩,?_⟩
    · exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by dsimp; omega,by dsimp; omega⟩,hp⟩
    · exact Nat.add_sub_of_le hi
  have ct := (card_le_card inc).trans card_image_le
  rw [card_product,card_range,Nat.card_Ico] at ct
  change 4*B*S.card ≤ N at cap
  rw [mul_assoc,mul_comm B] at cap
  omega

lemma scale (k r A : ℕ) :
    ∃ a N : ℕ, k ≤ N ∧ 4*2^a ≤ N ∧ A*(2*N) ≤ (2^a)^100 ∧
      0 < N ∧ 10^(14*(7*r+17+2*(a+2))) ≤ N := by
  let a := k + 66*(r+3) + A
  let N := 10^(14*(7*r+17+2*(a+2)))
  have big : 4*2^a ≤ N := by
    calc
      _ = 2^(a+2) := by rw [pow_add 2 a 2,show (2:ℕ)^2=4 by decide,mul_comm 4]
      _ ≤ 10^(a+2) := Nat.pow_le_pow_left (by decide) _
      _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega)
  have gr : A*(2*N) ≤ (2^a)^100 := by
    have hs : N ≤ 2^(392*(r+3)) * 2^(94*a) := by
      dsimp [N]
      rw [show 14*(7*r+17+2*(a+2))=98*(r+3)+28*a by ring,pow_add,
        show 392*(r+3)=4*(98*(r+3)) by ring,pow_mul 2 4, pow_mul 10 28, pow_mul 2 94]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
    apply le_trans (Nat.mul_le_mul (Nat.lt_two_pow_self (n := A)).le (Nat.mul_le_mul_left 2 hs))
    rw [← pow_add 2 (392*(r+3)),← pow_succ',← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [a]; omega)
  have ka : k ≤ a := by dsimp [a]; omega
  have := Nat.lt_two_pow_self (n := a)
  exact ⟨a,N,by omega,big,gr,by omega,le_rfl⟩

lemma isolated (k r A : ℕ) (hk : (Nat.digits 10 k.factorial).count 6 ≤ r) :
    ∃ m ≥ k, (Nat.digits 10 m.factorial).count 6 ≤ r ∧
      ∀ j : ℕ, 0 < j → j^100 ≤ A*m → ¬ (Nat.digits 10 (m+j).factorial).count 6 ≤ r := by
  obtain ⟨a,N,kn,size,lim,pos,threshold⟩ := scale k r A
  have count := dyadic N r (a+2) threshold
  rw [pow_add,mul_comm (2^a)] at count
  exact gap_from_count (fun i => (Nat.digits 10 i.factorial).count 6 ≤ r) k N (2^a) A hk kn size lim pos count

lemma mass (l : List ℕ) (hl : ∀ i ∈ l, i < 10) :
    ∑ i ∈ range 10, (l.count i : ℤ) = (l.length : ℤ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a ∈ range 10 := mem_range.mpr (hl _ (by simp))
    have ht := ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))
    simp [List.count_cons,sum_add_distrib,ht,ha,beq_iff_eq]

lemma long (k : ℕ) (hk : 10000 < k) : 9990 ≤ (Nat.digits 10 k.factorial).length := by
  have grow : ∀ n : ℕ, 10^n ≤ (10+n).factorial := by
    intro n
    induction n with
    | zero => exact Nat.factorial_pos _
    | succ n ih =>
      rw [pow_succ',← add_assoc, Nat.factorial_succ]
      exact Nat.mul_le_mul (by omega) ih
  have h := (grow (k-10))
  rw [Nat.add_sub_of_le (by omega : 10 ≤ k)] at h
  have bd := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp
    (h.trans_lt (Nat.lt_base_pow_length_digits (by decide : 1 < 10)))
  omega

lemma spread_digits (D : ℕ → ℤ) (L : ℤ) (hl : 9990 ≤ L)
    (hm : ∑ i ∈ range 10, D i = L)
    (hc : 100 * (∑ i ∈ range 5, (D i + D (i+5))^2) ≤ 21 * L^2)
    (hd : 1000 * (∑ i ∈ range 5, (D i - D (i+5))^2) ≤ 9 * L^2) :
    24 < D 6 := by
  let T := (range 10).erase 6
  have h6 : 6 ∈ range 10 := by decide
  have size : T.card = 9 := by decide
  have energy :
      (∑ i ∈ range 5, (D i + D (i+5))^2) + (∑ i ∈ range 5, (D i - D (i+5))^2) =
      2 * ∑ i ∈ range 10, (D i)^2 := by
    rw [show (10:ℕ) = 5+5 by decide, sum_range_add (fun i => (D i)^2),
      ← sum_add_distrib, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [add_comm 5 i]
    ring
  have low : (L-D 6)^2 ≤ 9 * ∑ i ∈ range 10, (D i)^2 := by
    have eq : ∑ i ∈ T, D i = L-D 6 := by
      rw [← hm]; exact (sub_eq_iff_eq_add'.mpr (add_sum_erase _ _ h6).symm).symm
    have cs := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℤ)) D
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,size,mul_one,Nat.cast_ofNat] at cs
    rw [← eq]
    exact cs.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun i _ _ => sq_nonneg _)) (by decide))
  by_contra! h
  have lpos : 0 ≤ L := by omega
  nlinarith only [energy, low, hc, hd, mul_le_mul_of_nonneg_left h lpos,
    sq_nonneg (D 6), mul_le_mul_of_nonneg_left hl lpos, hl]

theorem main : H1 → H2 → OMA.R_OeisA72200_conjecture_R1.H2 := by
  intro h₁ h₂ k hk heq
  obtain ⟨A,_,hc⟩ := h₁
  obtain ⟨B,_,hd⟩ := h₂
  obtain ⟨m,hm,hl,hr⟩ := isolated k 24 (A+B) heq.le
  have big := hk.trans_le hm
  have after : ∀ F ≤ A+B, ∀ j : ℕ, 0 < j → j^100 ≤ F*m →
      24 < (Nat.digits 10 (m+j).factorial).count 6 :=
    fun F hf j hj hp => lt_of_not_ge (hr j hj (hp.trans (Nat.mul_le_mul_right _ hf)))
  let l := Nat.digits 10 m.factorial
  have total := mass l (fun _ h => Nat.digits_lt_base (by decide : 1 < 10) h)
  have size : (9990:ℤ) ≤ l.length := by exact_mod_cast long m big
  have impossible := spread_digits _ _ size total
    (hc m big (after A (by omega))) (hd m big (after B (by omega)))
  change 24 < (l.count 6 : ℤ) at impossible
  change l.count 6 ≤ 24 at hl
  omega

end OMA.R_OeisA72200_conjecture_R1_H2_R2
