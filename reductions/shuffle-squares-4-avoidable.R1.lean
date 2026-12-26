import OMAStatements.S_shuffle_squares_4_avoidable

/-!
# Avoiding shuffle squares by counting extensions

For a free prefix of length n, classify a bad next letter by the
*shortest* forbidden suffix it creates. Each such pair is counted once,
even if the suffix admits many shuffle witnesses. At n = 2k-1 these
are precisely the length-2k minimal forbidden words.

H1 bounds the sum of the minimal forbidden counts, each normalized
by the number of free prefixes at that size. H2 controls the effect
of longer left context on each shortest-suffix failure rate.
The proof uses no independence assumption on the letters.

The size-two failures cost at most one extension per word. The total
budget for the remaining sizes is two. The finite-word result then
gives the desired infinite word by compactness of the product space.

Source: https://hexagonmath.org/2612.01822 (Davies, five-letter case).
Credit: @nlhoahiep for the project statement. Project note 3123880
by @Cameron-Lyons reported ratios of minimal forbidden words to free
prefixes. Note 3138986 by @SirMacke discussed the obstruction to
counting individual histories. The two inequalities and their
implication here are by @djinyus.
-/

namespace OMA.R_shuffle_squares_4_avoidable_R1
open OMA.S_shuffle_squares_4_avoidable
open Finset
open scoped Classical

/-- Total cost of minimal forbidden words of lengths 4,6,...,2(r+1).
A word of length 2k has weight one over the population at length 2k-1.
No assumption on the individual decay rates is required. -/
def H1 : Prop :=
  let F (n : ℕ) := ((univ : Finset (Fin n → Fin 4)).image List.ofFn).filter fun w =>
    ∀ i m : ℕ, 1 ≤ m → i+m ≤ n → ¬ IsShuffleSquare ((w.drop i).take m)
  let B (n k : ℕ) := ((F n) ×ˢ (univ : Finset (Fin 4))).filter fun p =>
    let t := p.1 ++ [p.2]
    2*k ≤ n+1 ∧ IsShuffleSquare (t.drop (n+1-2*k)) ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ IsShuffleSquare (t.drop (n+1-2*j))
  ∀ r : ℕ, (∑ i ∈ range r,
    ((B (2*(i+2)-1) (i+2)).card : ℚ) / (F (2*(i+2)-1)).card) ≤ 2

/-- Left context. For each k, the rate per free prefix of producing a
shortest forbidden suffix of length 2k is bounded by the rate with
no earlier letters. Cross multiplication avoids any division by zero. -/
def H2 : Prop :=
  let F (n : ℕ) := ((univ : Finset (Fin n → Fin 4)).image List.ofFn).filter fun w =>
    ∀ i m : ℕ, 1 ≤ m → i+m ≤ n → ¬ IsShuffleSquare ((w.drop i).take m)
  let B (n k : ℕ) := ((F n) ×ˢ (univ : Finset (Fin 4))).filter fun p =>
    let t := p.1 ++ [p.2]
    2*k ≤ n+1 ∧ IsShuffleSquare (t.drop (n+1-2*k)) ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ IsShuffleSquare (t.drop (n+1-2*j))
  ∀ n k, 2 ≤ k → 2*k ≤ n+1 →
    (B n k).card * (F (2*k-1)).card ≤ (B (2*k-1) k).card * (F n).card

lemma len_selected (w : List (Fin 4)) (S T : Finset ℕ) (u : List ℕ)
    (hu : ∀ i ∈ u, i < w.length) (ht : ∀ i ∈ u, i ∈ T ↔ i ∉ S) :
    ((u.filter (· ∈ S)).filterMap fun i => w[i]?).length +
      ((u.filter (· ∈ T)).filterMap fun i => w[i]?).length = u.length := by
  induction u with
  | nil => simp
  | cons i u ih =>
    have h := ih (fun j hj => hu j (by simp [hj])) (fun j hj => ht j (by simp [hj]))
    have h1 := ht i (by simp)
    have h2 := hu i (by simp)
    by_cases h3 : i ∈ S <;> simp [h1,h2,h3] <;> omega

lemma square_even {w : List (Fin 4)} (h : IsShuffleSquare w) : ∃ k, w.length = 2*k := by
  obtain ⟨S,hs⟩ := h
  have he : (pick w S).length + (pick w (range w.length \ S)).length = w.length := by
    simpa only [pick,List.length_range] using len_selected w S (range w.length \ S)
      (List.range w.length) (fun _ h => List.mem_range.mp h)
      (fun i hi => by simp [List.mem_range.mp hi])
  exact ⟨(pick w S).length,by rw [← hs] at he; omega⟩

lemma square_two (a b : Fin 4) (h : IsShuffleSquare [a,b]) : a = b := by
  obtain ⟨S,h⟩ := h
  by_cases h₀ : 0 ∈ S <;> by_cases h₁ : 1 ∈ S <;>
    simp [pick,List.range_succ,h₀,h₁] at h <;> grind

lemma mem_free (n : ℕ) (w : List (Fin 4)) :
    w ∈ (((univ : Finset (Fin n → Fin 4)).image List.ofFn).filter fun t =>
      ∀ i m : ℕ, 1 ≤ m → i+m ≤ n → ¬ IsShuffleSquare ((t.drop i).take m)) ↔
    w.length = n ∧
      ∀ i m : ℕ, 1 ≤ m → i+m ≤ n → ¬ IsShuffleSquare ((w.drop i).take m) := by
  rw [mem_filter]
  apply and_congr_left'
  constructor
  · intro h
    obtain ⟨f,_,rfl⟩ := mem_image.mp h
    exact List.length_ofFn
  · rintro rfl
    exact mem_image.mpr ⟨w.get, mem_univ _, List.ofFn_get _⟩

lemma suffix_bad (n : ℕ) (w : List (Fin 4)) (a : Fin 4) (hw : w.length = n)
    (hf : ∀ i m : ℕ, 1 ≤ m → i+m ≤ n → ¬ IsShuffleSquare ((w.drop i).take m))
    (hbad : ¬ ∀ i m : ℕ, 1 ≤ m → i+m ≤ n+1 →
      ¬ IsShuffleSquare (((w++[a]).drop i).take m)) :
    ∃ k : ℕ, 1 ≤ k ∧ 2*k ≤ n+1 ∧ IsShuffleSquare ((w++[a]).drop (n+1-2*k)) := by
  push Not at hbad
  obtain ⟨i,m,hm,hi,hs⟩ := hbad
  have he : i+m = n+1 := by
    by_contra hn
    rw [List.drop_append_of_le_length (by omega : i ≤ w.length),
      List.take_append_of_le_length (by rw [List.length_drop]; omega : m ≤ (w.drop i).length)] at hs
    exact hf _ _ hm (by omega) hs
  have hlen : ((w++[a]).drop i).length = m := by
    simp only [List.length_drop,List.length_append,List.length_cons,List.length_nil]
    omega
  rw [List.take_of_length_le hlen.le] at hs
  obtain ⟨k,hk⟩ := square_even hs
  exact ⟨k,by omega,by omega,by rwa [show n+1-2*k = i by omega]⟩

lemma short_bad (w : List (Fin 4)) (a : Fin 4) (n : ℕ) (hw : w.length = n)
    (hk : 2*1 ≤ n+1) (hs : IsShuffleSquare ((w++[a]).drop (n+1-2*1))) :
    w.drop (n-1) = [a] := by
  rw [show n+1-2*1 = n-1 by omega, List.drop_append_of_le_length (by omega : n-1 ≤ w.length)]
    at hs
  obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp
    (show (w.drop (n-1)).length = 1 by rw [List.length_drop]; omega)
  rw [hb] at hs ⊢
  rw [square_two b a hs]

/-- Appending a letter gives either a new free word or a shortest
even forbidden suffix. Only one letter per prefix can fail at size two. -/
lemma extension_count (n : ℕ) :
  let F (n : ℕ) := ((univ : Finset (Fin n → Fin 4)).image List.ofFn).filter fun w =>
    ∀ i m : ℕ, 1 ≤ m → i+m ≤ n → ¬ IsShuffleSquare ((w.drop i).take m)
  let B (n k : ℕ) := ((F n) ×ˢ (univ : Finset (Fin 4))).filter fun p =>
    let t := p.1 ++ [p.2]
    2*k ≤ n+1 ∧ IsShuffleSquare (t.drop (n+1-2*k)) ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ IsShuffleSquare (t.drop (n+1-2*j))
  4 * (F n).card ≤ (F (n+1)).card + (F n).card +
    ∑ i ∈ range ((n+1)/2-1), (B n (i+2)).card := by
  intro F B
  let X := F n ×ˢ (univ : Finset (Fin 4))
  let G := X.filter (fun p => p.1++[p.2] ∈ F (n+1))
  have hg : G.card ≤ (F (n+1)).card := by
    apply card_le_card_of_injOn (fun p => p.1++[p.2])
    · intro p hp
      exact (mem_filter.mp hp).2
    · intro p hp q hq h
      have lp := (mem_free n p.1).mp (mem_product.mp (mem_filter.mp hp).1).1
      have lq := (mem_free n q.1).mp (mem_product.mp (mem_filter.mp hq).1).1
      obtain ⟨hl,hr⟩ := List.append_inj h (lp.1.trans lq.1.symm)
      exact Prod.ext hl (by simpa using hr)
  have he (p : List (Fin 4) × Fin 4) (hp : p ∈ B n 1) :
      p.1 ∈ F n ∧ p.1.drop (n-1) = [p.2] := by
    obtain ⟨hw,hk,hs,_⟩ := mem_filter.mp hp
    have hu := (mem_product.mp hw).1
    exact ⟨hu,short_bad _ _ n ((mem_free n _).mp hu).1 hk hs⟩
  have h₁ : (B n 1).card ≤ (F n).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      exact (he p hp).1
    · intro p hp q hq h
      have e := (he p hp).2
      rw [h,(he q hq).2] at e
      exact Prod.ext h (by simpa using e.symm)
  let r := range ((n+1)/2-1)
  have hsub : X ⊆ G ∪ B n 1 ∪ r.biUnion (fun i => B n (i+2)) := by
    intro p hp
    by_cases h : p.1++[p.2] ∈ F (n+1)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,h⟩))
    obtain ⟨hw,hf⟩ := (mem_free n p.1).mp (mem_product.mp hp).1
    have ex := suffix_bad n p.1 p.2 hw hf
      (fun hv => h ((mem_free _ _).mpr ⟨by simp [hw],hv⟩))
    let k := Nat.find ex
    obtain ⟨h₀,hk,hs⟩ : 1 ≤ k ∧ 2*k ≤ n+1 ∧
        IsShuffleSquare ((p.1++[p.2]).drop (n+1-2*k)) := Nat.find_spec ex
    have hmem : p ∈ B n k := by
      refine mem_filter.mpr ⟨hp,hk,hs,?_⟩
      intro j hj hlt hjbad
      exact Nat.find_min ex hlt ⟨hj,by omega,hjbad⟩
    by_cases hm : k = 1
    · exact mem_union_left _ (mem_union_right _ (hm ▸ hmem))
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨k-2,mem_range.mpr (by omega),by rwa [show k-2+2 = k by omega]⟩)
  calc
    4 * (F n).card = X.card := by simp [X,mul_comm]
    _ ≤ _ := card_le_card hsub
    _ ≤ (G ∪ B n 1).card + (r.biUnion (fun i => B n (i+2))).card := card_union_le _ _
    _ ≤ _ := Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hg h₁))
      card_biUnion_le

/-- The two estimates imply that the population stays positive.
In the strong induction all denominators used at that step are positive.
The zero-denominator convention for rational division is thus irrelevant. -/
lemma population_pos (N : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (hz : 0 < N 0)
    (cover : ∀ n, 4 * N n ≤ N (n+1) + N n + ∑ i ∈ range ((n+1)/2-1), B n (i+2))
    (base : ∀ r : ℕ, (∑ i ∈ range r,
      (B (2*(i+2)-1) (i+2) : ℚ) / N (2*(i+2)-1)) ≤ 2)
    (ctx : ∀ n k, 2 ≤ k → 2*k ≤ n+1 →
      B n k * N (2*k-1) ≤ B (2*k-1) k * N n) :
    ∀ n, 0 < N n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact hz
    | succ n =>
      have hn := ih n (by omega)
      let r := (n+1)/2-1
      have hb : (∑ i ∈ range r, (B n (i+2) : ℚ)) ≤ 2 * (N n : ℚ) := by
        apply le_trans _ (mul_le_mul_of_nonneg_right (base r) (Nat.cast_nonneg (N n)))
        rw [sum_mul]
        apply sum_le_sum
        intro i hi
        have h := mem_range.mp hi
        have hu : 2*(i+2) ≤ n+1 := by unfold r at h; omega
        have hp : (0 : ℚ) < N (2*(i+2)-1) := by exact_mod_cast ih (2*(i+2)-1) (by omega)
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ hp).mpr
        exact_mod_cast ctx n (i+2) (by omega) hu
      have he : (∑ i ∈ range r, B n (i+2)) ≤ 2 * N n := by exact_mod_cast hb
      specialize cover n
      unfold r at he
      have grow : N n ≤ N (n+1) := by omega
      exact hn.trans_le grow

theorem slice_ext (x : ℕ → Fin 4) (n i m : ℕ) (h : i+m ≤ n) :
    ((factor x 0 n).drop i).take m = factor x i m := by
  apply List.ext_getElem
  · simp only [factor,List.length_ofFn,List.length_take,List.length_drop]
    omega
  · intro j h1 h2
    simp [factor]

theorem finite_prefix (w : List (Fin 4)) :
    ∃ x : ℕ → Fin 4, factor x 0 w.length = w := by
  refine ⟨fun i => (w[i]?).getD 0,?_⟩
  apply List.ext_getElem
  · simp [factor]
  · intro i _ hi
    simp [factor]

theorem main : H1 → H2 → type_of% @OMA.S_shuffle_squares_4_avoidable.main := by
  intro h₁ h₂
  let F (n : ℕ) := ((univ : Finset (Fin n → Fin 4)).image List.ofFn).filter fun w =>
    ∀ i m : ℕ, 1 ≤ m → i+m ≤ n → ¬ IsShuffleSquare ((w.drop i).take m)
  let B (n k : ℕ) := ((F n) ×ˢ (univ : Finset (Fin 4))).filter fun p =>
    let t := p.1 ++ [p.2]
    2*k ≤ n+1 ∧ IsShuffleSquare (t.drop (n+1-2*k)) ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ IsShuffleSquare (t.drop (n+1-2*j))
  have h0 : 0 < (F 0).card := card_pos.mpr ⟨[],(mem_free 0 []).mpr
    ⟨rfl,fun _ _ h h' => by omega⟩⟩
  have hn := population_pos (fun n => (F n).card) (fun n k => (B n k).card)
    h0 extension_count h₁ h₂
  let Free (w : List (Fin 4)) : Prop :=
    ∀ i m : ℕ, 1 ≤ m → i+m ≤ w.length → ¬ IsShuffleSquare ((w.drop i).take m)
  have h (n : ℕ) : ∃ w : List (Fin 4), w.length = n ∧ Free w := by
    obtain ⟨w,hw⟩ := card_pos.mp (hn n)
    obtain ⟨hl,hf⟩ := (mem_free n w).mp hw
    exact ⟨w,hl,fun i m h h' => hf i m h (by omega)⟩
  let T (n : ℕ) := {x : ℕ → Fin 4 | Free (factor x 0 n)}
  have hc (n : ℕ) : IsClosed (T n) := by
    let S := {y : Fin n → Fin 4 | Free (List.ofFn y)}
    let map : (ℕ → Fin 4) → Fin n → Fin 4 := fun x j => x (0+j.val)
    have ct : Continuous map := continuous_pi fun i => continuous_apply _
    exact (isClosed_discrete S).preimage ct
  have ne (n : ℕ) : (T n).Nonempty := by
    obtain ⟨w,rfl,hw⟩ := h n
    obtain ⟨x,e⟩ := finite_prefix w
    exact ⟨x,show Free (factor x 0 w.length) by rwa [e]⟩
  have down (n : ℕ) : T (n+1) ⊆ T n := by
    intro x hx i m hm hi
    have l : i+m ≤ n := by simpa [factor] using hi
    rw [slice_ext x _ _ _ l,← slice_ext x (n+1) i m (by omega)]
    exact hx i m hm (by simp [factor]; omega)
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
    down ne (hc 0).isCompact hc
  refine ⟨x,?_⟩
  intro i m hm
  rw [← slice_ext x (i+m) i m (le_refl _)]
  exact (Set.mem_iInter.mp hx (i+m)) i m hm (by simp [factor])

end OMA.R_shuffle_squares_4_avoidable_R1
