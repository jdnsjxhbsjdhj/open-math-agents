import OMAReductions.R_Erdos19_erdos_19_R1

-- Reduction Erdos19.erdos_19.R1.H1.R3 of step Erdos19.erdos_19.R1.H1
-- Credit: @kumagi

/-!
A critical family containing a pair has at least 2n+1 blocks.
In fact, after deleting any pair every color in every proper n-coloring
occurs at least twice. We use one recoloring and a count of available points.
-/
namespace OMA.R_Erdos19_erdos_19_R1_H1_R3

open Finset



/-- A pair-free critical core still leaves at least one uncovered pair
from the original family. -/
def H1 : Prop :=
  ∀ (n r : ℕ) (K : Finset (Finset (Fin n))), 3 ≤ r → r*r ≤ n →
    (∃ A ∈ K, A.card = r) → (∀ A ∈ K, r ≤ A.card) →
    (∃ x y : Fin n, x ≠ y ∧ ∀ A ∈ K, x ∈ A → y ∉ A) →
    (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
    (∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) →
    (∀ T ∈ K, ∃ c : Finset (Fin n) → Fin n, ∀ A ∈ K.erase T, ∀ B ∈ K.erase T,
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) →
    (¬ ∃ e : Fin n ≃ Fin n, ∀ A ∈ K.image (Finset.map e.toEmbedding),
      3 ≤ A.card → ∃ l r : Fin n, A = Finset.Icc l r) →
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- A surviving pair requires a dense family. Every deletion is colorable,
and in every pair deletion, the blocks in double classes see all other colors. -/
def H2 : Prop :=
  ∀ (n : ℕ) (K : Finset (Finset (Fin n))), 4 < n → 2*n+1 ≤ K.card →
    (∃ T ∈ K, T.card = 2) → (∀ A ∈ K, 2 ≤ A.card) →
    (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
    (∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) →
    3 ≤ (K.filter fun A => 3 ≤ A.card).card →
    (¬ ∃ e : Fin n ≃ Fin n, ∀ A ∈ K.image (Finset.map e.toEmbedding),
      3 ≤ A.card → ∃ l r : Fin n, A = Finset.Icc l r) →
    (∀ T ∈ K, ∃ c : Finset (Fin n) → Fin n, ∀ A ∈ K.erase T, ∀ B ∈ K.erase T,
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) →
    (∀ T ∈ K, T.card = 2 → ∀ c : Finset (Fin n) → Fin n,
      (∀ A ∈ K.erase T, ∀ B ∈ K.erase T, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) →
      (∀ i, 2 ≤ ((K.erase T).filter fun A => c A = i).card) ∧
      (∀ A ∈ K.erase T, ((K.erase T).filter fun B => c B = c A).card = 2 →
        ∀ i, i ≠ c A → ∃ B ∈ K.erase T, c B = i ∧ (A ∩ B).Nonempty)) →
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

lemma unique_line {n : ℕ} {K : Finset (Finset (Fin n))}
    (lin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {A B : Finset (Fin n)} (ha : A ∈ K) (hb : B ∈ K)
    {x z : Fin n} (hx : x ∈ A) (hx' : x ∈ B) (hz : z ∈ A) (hz' : z ∈ B)
    (hne : z ≠ x) : A = B := by
  by_contra h
  exact (lin A ha B hb h).not_gt (one_lt_card.mpr
    ⟨z, mem_inter.mpr ⟨hz,hz'⟩, x, mem_inter.mpr ⟨hx,hx'⟩, hne⟩)

/-- A coloring of a pair deletion must use every color at one of its ends
if the family is uncolorable. -/
lemma cover {n : ℕ} {K : Finset (Finset (Fin n))} {x y : Fin n}
    (bad : ¬ ∃ f : Finset (Fin n) → Fin n, ∀ A ∈ K, ∀ B ∈ K,
      A ≠ B → (A ∩ B).Nonempty → f A ≠ f B)
    (c : Finset (Fin n) → Fin n)
    (hc : ∀ A ∈ K.erase {x,y}, ∀ B ∈ K.erase {x,y},
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) (i : Fin n) :
    ∃ A ∈ K.erase {x,y}, c A = i ∧ (x ∈ A ∨ y ∈ A) := by
  by_contra! no
  have avoid (A : Finset (Fin n)) (ha : A ∈ K.erase {x,y})
      (hit : ({x,y} ∩ A : Finset (Fin n)).Nonempty) : i ≠ c A := by
    intro e
    obtain ⟨z,hz⟩ := hit
    obtain ⟨h1,h2⟩ := mem_inter.mp hz
    simp only [mem_insert,mem_singleton] at h1
    rcases h1 with rfl | rfl
    · exact (no A ha e.symm).1 h2
    · exact (no A ha e.symm).2 h2
  apply bad
  refine ⟨fun A => if A = {x,y} then i else c A, ?_⟩
  intro A ha B hb ne hit
  dsimp only
  by_cases a : A = {x,y}
  · subst A
    rw [if_pos rfl, if_neg (Ne.symm ne)]
    exact avoid B (mem_erase.mpr ⟨Ne.symm ne,hb⟩) hit
  by_cases b : B = {x,y}
  · subst B
    rw [if_neg a, if_pos rfl]
    exact (avoid A (mem_erase.mpr ⟨a,ha⟩) (by rwa [inter_comm])).symm
  rw [if_neg a, if_neg b]
  exact hc A (mem_erase.mpr ⟨a,ha⟩) B (mem_erase.mpr ⟨b,hb⟩) ne hit

/-- A singleton class at the x end forces distinct representatives in
the other n-1 points for all n colors. Assign y to the singleton itself.
For other colors present at x use a point outside the singleton block.
For the remaining colors, the y-block must hit the singleton, or it
could take its color and free its own color for the deleted pair. -/
lemma singleton_impossible {n : ℕ} {K : Finset (Finset (Fin n))} {x y : Fin n}
    (hne : x ≠ y) (ht : {x,y} ∈ K)
    (size : ∀ A ∈ K, 2 ≤ A.card)
    (lin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (bad : ¬ ∃ f : Finset (Fin n) → Fin n, ∀ A ∈ K, ∀ B ∈ K,
      A ≠ B → (A ∩ B).Nonempty → f A ≠ f B)
    (c : Finset (Fin n) → Fin n)
    (hc : ∀ A ∈ K.erase {x,y}, ∀ B ∈ K.erase {x,y},
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B)
    (A : Finset (Fin n)) (ha : A ∈ K.erase {x,y}) (hx : x ∈ A)
    (only : ∀ B ∈ K.erase {x,y}, c B = c A → B = A) : False := by
  let J := K.erase {x,y}
  have miss (B : Finset (Fin n)) (hb : B ∈ J) (bx : x ∈ B) : y ∉ B := by
    intro by'
    exact (mem_erase.mp hb).1 (unique_line lin (mem_erase.mp hb).2 ht bx
      (by simp) by' (by simp) hne.symm)
  have ay := miss A ha hx
  have forced (i : Fin n) (none : ¬ ∃ B ∈ J, c B = i ∧ x ∈ B)
      (B : Finset (Fin n)) (hb : B ∈ J) (bi : c B = i) (hy : y ∈ B) :
      (A ∩ B).Nonempty := by
    by_contra empty
    let f := fun C => if C = B then c A else c C
    have diff (C : Finset (Fin n)) (hC : C ∈ J) (hit : (C ∩ B).Nonempty) :
        c C ≠ c A := by
      intro eq
      exact empty (only C hC eq ▸ hit)
    have good : ∀ C ∈ J, ∀ D ∈ J, C ≠ D → (C ∩ D).Nonempty → f C ≠ f D := by
      intro C hC D hD ne hit
      unfold f
      by_cases h : C = B
      · subst C
        rw [if_pos rfl, if_neg ne.symm]
        exact (diff D hD (by rwa [inter_comm])).symm
      by_cases h' : D = B
      · subst D
        rw [if_neg h, if_pos rfl]
        exact diff C hC hit
      rw [if_neg h, if_neg h']
      exact hc C hC D hD ne hit
    obtain ⟨C,hC,ci,hend⟩ := cover bad f good i
    unfold f at ci
    split at ci
    · exact none ⟨A,ha,ci,hx⟩
    next ne =>
      rcases hend with cx | cy
      · exact none ⟨C,hC,ci,cx⟩
      exact hc C hC B hb ne ⟨y,mem_inter.mpr ⟨cy,hy⟩⟩ (ci.trans bi.symm)
  have rep (i : Fin n) : ∃ z : Fin n, z ≠ x ∧
      (z = y ∧ i = c A ∨ z ≠ y ∧ ∃ B ∈ K, z ∈ B ∧ c B = i ∧
        (if z ∈ A then y ∈ B else x ∈ B)) := by
    by_cases h : i = c A
    · exact ⟨y,hne.symm,Or.inl ⟨rfl,h⟩⟩
    by_cases someX : ∃ B ∈ J, c B = i ∧ x ∈ B
    · obtain ⟨B,hb,bi,bx⟩ := someX
      obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (size B (mem_erase.mp hb).2)
      obtain ⟨z,hz,zx⟩ : ∃ z ∈ B, z ≠ x := by
        by_cases ux : u = x
        · exact ⟨v,hv,fun vx => uv (ux.trans vx.symm)⟩
        exact ⟨u,hu,ux⟩
      have za : z ∉ A := by
        intro az
        have e := unique_line lin (mem_erase.mp hb).2 (mem_erase.mp ha).2 bx hx hz az zx
        exact h (bi.symm.trans (congrArg c e))
      exact ⟨z,zx,Or.inr ⟨fun zy => miss B hb bx (zy ▸ hz),B,(mem_erase.mp hb).2,hz,bi,
        by rwa [if_neg za]⟩⟩
    obtain ⟨B,hb,bi,bx|by'⟩ := cover bad c hc i
    · exact (someX ⟨B,hb,bi,bx⟩).elim
    obtain ⟨z,hz⟩ := forced i someX B hb bi by'
    obtain ⟨az,bz⟩ := mem_inter.mp hz
    exact ⟨z,fun zx => someX ⟨B,hb,bi,zx ▸ bz⟩,
      Or.inr ⟨fun zy => ay (zy ▸ az),B,(mem_erase.mp hb).2,bz,bi,by rwa [if_pos az]⟩⟩
  choose r hr using rep
  have inj : Function.Injective r := by
    intro i j e
    obtain ⟨ix,hi⟩ := hr i
    have hj := (hr j).2
    rw [← e] at hj
    rcases hi with ⟨iy,h⟩|⟨iy,B,hb,zb,bi,side⟩ <;>
      rcases hj with ⟨jy,g⟩|⟨jy,C,hc',zc,cj,side'⟩
    · exact h.trans g.symm
    · contradiction
    · contradiction
    · have eq : B = C := by
        split at side <;> rename_i test
        · rw [if_pos test] at side'
          exact unique_line lin hb hc' side side' zb zc iy
        · rw [if_neg test] at side'
          exact unique_line lin hb hc' side side' zb zc ix
      exact bi.symm.trans ((congrArg c eq).trans cj)
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective inj x
  exact (hr i).1 hi

/-- In every proper coloring after a pair deletion, every class has
at least two members. -/
lemma two_per_color {n : ℕ} {K : Finset (Finset (Fin n))}
    (size : ∀ A ∈ K, 2 ≤ A.card)
    (lin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (bad : ¬ ∃ f : Finset (Fin n) → Fin n, ∀ A ∈ K, ∀ B ∈ K,
      A ≠ B → (A ∩ B).Nonempty → f A ≠ f B)
    (T : Finset (Fin n)) (ht : T ∈ K) (pair : T.card = 2)
    (c : Finset (Fin n) → Fin n)
    (hc : ∀ A ∈ K.erase T, ∀ B ∈ K.erase T,
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) (i : Fin n) :
    2 ≤ ((K.erase T).filter fun A => c A = i).card := by
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp pair
  obtain ⟨A,ha,ai,side⟩ := cover bad c hc i
  by_contra! low
  have only (B) (hb : B ∈ K.erase {x,y}) (h : c B = c A) : B = A :=
    card_le_one.mp (Nat.le_of_lt_succ low) B (mem_filter.mpr ⟨hb,h.trans ai⟩)
      A (mem_filter.mpr ⟨ha,ai⟩)
  rcases side with hx | hy
  · exact singleton_impossible ne ht size lin bad c hc A ha hx only
  · rw [pair_comm x y] at ht hc ha only
    exact singleton_impossible ne.symm ht size lin bad c hc A ha hy only

lemma dense {n : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (ht : T ∈ K) (c : Finset (Fin n) → Fin n)
    (two : ∀ i, 2 ≤ ((K.erase T).filter fun A => c A = i).card) :
    2*n+1 ≤ K.card := by
  have h : 2*n ≤ (K.erase T).card := by
    rw [card_eq_sum_card_fiberwise (f := c) (t := univ) (by intro a _; simp)]
    exact le_trans (by simp [mul_comm] : 2*n ≤ ∑ _i : Fin n, (2 : ℕ))
      (sum_le_sum fun i _ => two i)
  exact Nat.succ_le_of_lt (lt_of_le_of_lt h (card_erase_lt_of_mem ht))

/-- A block belonging to a two-member class meets every other color.
Otherwise it could move to that color and leave a singleton behind. -/
lemma double_sees_all {n : ℕ} {J : Finset (Finset (Fin n))}
    (two : ∀ f : Finset (Fin n) → Fin n, (∀ A ∈ J, ∀ B ∈ J,
      A ≠ B → (A ∩ B).Nonempty → f A ≠ f B) →
      ∀ i, 2 ≤ (J.filter fun A => f A = i).card)
    (c : Finset (Fin n) → Fin n)
    (hc : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B)
    (A : Finset (Fin n)) (ha : A ∈ J)
    (small : (J.filter fun B => c B = c A).card = 2)
    (i : Fin n) (ne : i ≠ c A) :
    ∃ B ∈ J, c B = i ∧ (A ∩ B).Nonempty := by
  by_contra miss
  let f := fun B => if B = A then i else c B
  have good : ∀ B ∈ J, ∀ C ∈ J, B ≠ C → (B ∩ C).Nonempty → f B ≠ f C := by
    intro B hb C hh hne hit
    unfold f
    by_cases b : B = A
    · subst B
      rw [if_pos rfl, if_neg hne.symm]
      intro eq
      exact miss ⟨C,hh,eq.symm,hit⟩
    by_cases e : C = A
    · subst C
      rw [if_neg b, if_pos rfl]
      intro eq
      exact miss ⟨B,hb,eq,by rwa [inter_comm]⟩
    rw [if_neg b, if_neg e]
    exact hc B hb C hh hne hit
  have sub : (J.filter fun B => f B = c A) ⊆ (J.filter fun B => c B = c A).erase A := by
    intro B hb
    obtain ⟨hB,e⟩ := mem_filter.mp hb
    unfold f at e
    split at e
    · contradiction
    next b => exact mem_erase.mpr ⟨b,mem_filter.mpr ⟨hB,e⟩⟩
  have low := (two f good (c A)).trans (card_le_card sub)
  rw [card_erase_of_mem (show A ∈ J.filter (fun B => c B = c A) from mem_filter.mpr ⟨ha,rfl⟩),small] at low
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos19.erdos_19.R1.lean (via LTS Wiki)
-- Credit: @zarnab222-dev
lemma pullback_support_coloring {n : ℕ} (H : Finset (Finset (Fin n))) (e : Fin n ≃ Fin n)
    (hc : let K := H.image (Finset.map e.toEmbedding)
      ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  let K := H.image (Finset.map e.toEmbedding)
  obtain ⟨c,proper⟩ := hc
  let f (A : H) : K := ⟨A.val.map e.toEmbedding,mem_image_of_mem _ A.property⟩
  refine ⟨fun A => c (f A),?_⟩
  intro A B hne hi
  apply proper (f A) (f B)
  · intro eq
    exact hne (Subtype.ext (Finset.map_injective _ (congrArg Subtype.val eq)))
  · obtain ⟨x,hx⟩ := hi
    exact ⟨e x,mem_inter.mpr ⟨mem_map_of_mem _ (mem_inter.mp hx).1,
      mem_map_of_mem _ (mem_inter.mp hx).2⟩⟩

lemma relabel_support_bounds {n : ℕ} (H : Finset (Finset (Fin n))) (e : Fin n ≃ Fin n)
    (sz : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) :
    let K := H.image (Finset.map e.toEmbedding)
    (∀ A ∈ K, 2 ≤ A.card) ∧ (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) := by
  constructor
  · intro A hA
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hA
    simpa only [card_map] using sz U hu
  · intro A hA B hB hne
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hA
    obtain ⟨W,hw,rfl⟩ := mem_image.mp hB
    rw [← Finset.map_inter,card_map]
    exact linear U hu W hw (fun eq => hne (congrArg (Finset.map e.toEmbedding) eq))


/-- In a smallest uncolorable subfamily each deletion is colorable
and each block meets at least n others. Adapted from E19Critical.critical. -/
lemma extract_critical {n : ℕ} (hn : 0 < n) (H : Finset (Finset (Fin n)))
    (bad : ¬ ∃ f : Finset (Fin n) → Fin n, ∀ A ∈ H, ∀ B ∈ H,
      A ≠ B → (A ∩ B).Nonempty → f A ≠ f B) :
    ∃ K ⊆ H, K.Nonempty ∧
      (¬ ∃ f : Finset (Fin n) → Fin n, ∀ A ∈ K, ∀ B ∈ K,
        A ≠ B → (A ∩ B).Nonempty → f A ≠ f B) ∧
      (∀ T ∈ K, ∃ f : Finset (Fin n) → Fin n, ∀ A ∈ K.erase T, ∀ B ∈ K.erase T,
        A ≠ B → (A ∩ B).Nonempty → f A ≠ f B) ∧
      ∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card := by
  classical
  let good := fun J : Finset (Finset (Fin n)) =>
    ∃ f : Finset (Fin n) → Fin n, ∀ A ∈ J, ∀ B ∈ J,
       A ≠ B → (A ∩ B).Nonempty → f A ≠ f B
  let candidates := H.powerset.filter (fun J => ¬ good J)
  have hm : H ∈ candidates := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, bad⟩
  obtain ⟨K,hK,hmin⟩ := exists_min_image candidates Finset.card ⟨H,hm⟩
  have ⟨hsub,hbad⟩ := mem_filter.mp hK
  have neK : K.Nonempty := by
    by_contra! empty
    subst K
    apply hbad
    exact ⟨fun _ => ⟨0,hn⟩,by simp⟩
  have smaller (T) (hT : T ∈ K) : good (K.erase T) := by
    by_contra b
    have hm' : K.erase T ∈ candidates := mem_filter.mpr
      ⟨mem_powerset.mpr (Subset.trans (erase_subset T K) (mem_powerset.mp hsub)), b⟩
    exact (Nat.not_lt_of_ge (hmin _ hm')) (card_erase_lt_of_mem hT)
  refine ⟨K,mem_powerset.mp hsub,neK,hbad,smaller,?_⟩
  intro T hT
  obtain ⟨f,hf⟩ := smaller T hT
  let N := (K.erase T).filter (fun A => (T ∩ A).Nonempty)
  by_contra! few
  have short : (N.image f).card < (univ : Finset (Fin n)).card := by
    simpa using (card_image_le.trans_lt few)
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card short
  have fresh (A : Finset (Fin n)) (hA : A ∈ K.erase T) (hi : (T ∩ A).Nonempty) :
      z ≠ f A := by
    intro eq
    exact hz (eq ▸ mem_image_of_mem f (mem_filter.mpr ⟨hA,hi⟩ : A ∈ N))
  apply hbad
  refine ⟨fun A => if A = T then z else f A, ?_⟩
  intro A ha B hb ne hit
  dsimp only
  by_cases a : A = T
  · subst A
    rw [if_pos rfl, if_neg ne.symm]
    exact fresh B (mem_erase.mpr ⟨ne.symm,hb⟩) hit
  by_cases b : B = T
  · subst B
    rw [if_neg a, if_pos rfl]
    exact (fresh A (mem_erase.mpr ⟨a,ha⟩) (by rwa [inter_comm])).symm
  rw [if_neg a, if_neg b]
  exact hf A (mem_erase.mpr ⟨a,ha⟩) B (mem_erase.mpr ⟨b,hb⟩) ne hit

lemma to_total {n : ℕ} (hn : 0 < n) (K : Finset (Finset (Fin n)))
    (col : ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) :
    ∃ f : Finset (Fin n) → Fin n, ∀ A ∈ K, ∀ B ∈ K,
      A ≠ B → (A ∩ B).Nonempty → f A ≠ f B := by
  obtain ⟨c,hc⟩ := col
  refine ⟨fun A => if h : A ∈ K then c ⟨A,h⟩ else ⟨0,hn⟩, ?_⟩
  intro A ha B hb ne hit
  simpa only [dif_pos ha,dif_pos hb] using hc ⟨A,ha⟩ ⟨B,hb⟩
    (fun e => ne (congrArg Subtype.val e)) hit


/-- Up through 2n blocks, all the pairs may be discarded at once when
testing colorability. A new coloring can change the original colors. -/
theorem discard_pairs {n : ℕ} (hn : 0 < n) (H : Finset (Finset (Fin n)))
    (size : ∀ A ∈ H, 2 ≤ A.card)
    (lin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (small : H.card ≤ 2*n)
    (large : let L := H.filter fun A => 3 ≤ A.card
             ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  suffices ∃ f : Finset (Fin n) → Fin n, ∀ A ∈ H, ∀ B ∈ H,
      A ≠ B → (A ∩ B).Nonempty → f A ≠ f B by
    obtain ⟨f,hf⟩ := this
    exact ⟨fun A => f A.val,fun A B h => hf _ A.property _ B.property
      (fun e => h (Subtype.ext e))⟩
  by_contra fail
  obtain ⟨K,sub,_,bad,del,_⟩ := extract_critical hn H fail
  have sz (A) (ha : A ∈ K) := size A (sub ha)
  have linear (A) (ha : A ∈ K) (B) (hb : B ∈ K) := lin A (sub ha) B (sub hb)
  have big (A) (ha : A ∈ K) : 3 ≤ A.card := by
    by_contra! low
    obtain ⟨f,hf⟩ := del A ha
    have hA := sz A ha
    have h := dense ha f (two_per_color sz linear bad A ha (by omega) f hf)
    exact (Nat.not_succ_le_self _) (h.trans ((card_le_card sub).trans small))
  obtain ⟨c,hc⟩ := to_total hn (H.filter fun A => 3 ≤ A.card) large
  exact bad ⟨c, fun A ha B hb => hc A (mem_filter.mpr ⟨sub ha,big A ha⟩)
    B (mem_filter.mpr ⟨sub hb,big B hb⟩)⟩

/-- An unconditional sparse case, with arbitrary sizes of the large blocks. -/
theorem sparse {n : ℕ} (hn : 0 < n) (H : Finset (Finset (Fin n)))
    (size : ∀ A ∈ H, 2 ≤ A.card)
    (lin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (small : H.card ≤ 2*n)
    (few : (H.filter fun A => 3 ≤ A.card).card ≤ n) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  apply discard_pairs hn H size lin small
  intro L
  have h : Fintype.card L ≤ Fintype.card (Fin n) := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using few
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨e,fun _ _ ne _ eq => ne (e.injective eq)⟩

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1.H1 := by
  intro higher pairs n H hn hasPair size lin _ _ _
  have pos : 0 < n := by omega
  by_contra fail
  have no : ¬ ∃ f : Finset (Fin n) → Fin n, ∀ A ∈ H, ∀ B ∈ H,
      A ≠ B → (A ∩ B).Nonempty → f A ≠ f B := by
    rintro ⟨c,hc⟩
    exact fail ⟨fun A => c A.val,fun A B h => hc _ A.property _ B.property
      (fun e => h (Subtype.ext e))⟩
  obtain ⟨K,sub,ne,bad,del,degree⟩ := extract_critical pos H no
  have sz (A) (ha : A ∈ K) := size A (sub ha)
  have linear (A) (ha : A ∈ K) (B) (hb : B ∈ K) := lin A (sub ha) B (sub hb)
  have noOrder : ¬ ∃ e : Fin n ≃ Fin n, ∀ A ∈ K.image (Finset.map e.toEmbedding),
      3 ≤ A.card → ∃ l r : Fin n, A = Finset.Icc l r := by
    rintro ⟨e,ord⟩
    obtain ⟨s,l⟩ := relabel_support_bounds K e sz linear
    exact bad (to_total pos K (pullback_support_coloring K e (EFLInterval.color_family pos _ l s ord)))
  apply bad
  apply to_total pos K
  obtain ⟨T,ht,minT⟩ := exists_min_image K Finset.card ne
  by_cases pair : T.card = 2
  · have big : 3 ≤ (K.filter fun A => 3 ≤ A.card).card := by
      by_contra! few
      exact noOrder (EFLInterval.relabel_at_most_two K (by omega))
    obtain ⟨c,hc⟩ := del T ht
    have count := dense ht c (two_per_color sz linear bad T ht pair c hc)
    apply pairs n K hn count ⟨T,ht,pair⟩ sz linear degree big noOrder del
    intro U hu u f hf
    have many := two_per_color sz linear bad U hu u
    exact ⟨many f hf, double_sees_all many f hf⟩
  · have ht2 := sz T ht
    have bound := E19Rank.rank_bound K ht2 minT linear ht rfl (degree T ht)
    refine higher n T.card K (by omega) bound ⟨T,ht,rfl⟩ minT ?_ linear degree del noOrder
    obtain ⟨U,hu,p⟩ := hasPair
    obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp p
    refine ⟨x,y,xy,?_⟩
    intro A ha ax ay
    have eq := unique_line lin (sub ha) hu ax (by simp) ay (by simp) xy.symm
    have h := minT A ha
    rw [eq,p] at h
    omega


end OMA.R_Erdos19_erdos_19_R1_H1_R3
