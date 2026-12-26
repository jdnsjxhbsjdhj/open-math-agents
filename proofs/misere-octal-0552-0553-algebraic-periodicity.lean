import OMAStatements.S_misere_octal_0552_0553_algebraic_periodicity
import Mathlib.Tactic.IntervalCases

-- Problem: Algebraic periodicity of misère octal games 0.552 and 0.553
-- Credit: @yxchen-leo
-- Source: https://arxiv.org/abs/2608.13273v2
-- Source: https://lefttosolve.com/p/misere-octal-0552-0553-algebraic-periodicity
-- An earlier submission by @Briggs599 in PR 324767 uses a quotient table.
-- This proof uses heap statistics. Octal55.parameters also classifies all
-- parameter quadruples under the stated convention for heaps reduced to zero.

/-!
An outcome classifier for all positive positions in both misère games.
The counters are the number of B heaps and the number of C heaps plus
twice the number of D heaps. The four types occur in these places.
A = 1, 2, 3, 7, 8. B = 4, 5, 0 modulo 6. C = 9, 13, 15.
D = the remaining positive sizes.
-/

open OMA.S_misere_octal_0552_0553_algebraic_periodicity
namespace Octal55

def B (h : ℕ) : ℕ := if 3 ≤ (h-1) % 6 then 1 else 0

def W (h : ℕ) : ℕ :=
  if B h = 1 ∨ h ≤ 8 then 0
  else if h = 9 ∨ h = 13 ∨ h = 15 then 1 else 2

def total (f : ℕ → ℕ) (u : List ℕ) : ℕ := (u.map f).sum

def P (n b w : ℕ) : Prop :=
  (b = 0 ∧ w = 0 ∧ n % 2 = 1) ∨
  (b % 2 = 0 ∧ n % 2 = 0 ∧ (0 < b ∨ 2 ≤ w))

def marked (u : List ℕ) : Prop := P u.length (total B u) (total W u)

theorem basic (h : ℕ) :
    B h ≤ 1 ∧ (B h = 1 → W h = 0) ∧
    (W h = 1 ↔ h = 9 ∨ h = 13 ∨ h = 15) ∧
    (W h = 2 ↔ B h = 0 ∧ (h = 14 ∨ 19 ≤ h)) ∧
    (B h = 0 → W h = 0 → h ≤ 3 ∨ h = 7 ∨ h = 8) := by
  by_cases le : h ≤ 18
  · interval_cases h <;> decide
  unfold W
  have : B h = 0 ∨ B h = 1 := by unfold B; split <;> omega
  have hh : 19 ≤ h := by omega
  have sm : ¬ h ≤ 8 := by omega
  have lo : ¬(h = 9 ∨ h = 13 ∨ h = 15) := by omega
  rcases this with e|e <;> simp [e, sm, lo, hh]

theorem switch (h : ℕ) (hh : 0 < h) : B (h+3) + B h = 1 := by
  unfold B
  split_ifs <;> omega

theorem small_split (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (r : ℕ) (hr : r = 1 ∨ r = 2) :
    (B (a+b+r) = 0 → W (a+b+r) = 0 →
      W a = 0 ∧ W b = 0 ∧ B a + B b ≤ 1) ∧
    (B a + B b = 0 → W a + W b = 0 → W (a+b+r) ≠ 2) := by
  have u := basic a
  have v := basic b
  have t := basic (a+b+r)
  have s : ∀ h, 0 < h → h ≤ 8 →
      W h = 0 ∧ (B h = 1 ↔ 4 ≤ h ∧ h ≤ 6) := by
    intro h h1 h2
    interval_cases h <;> decide
  have p := s a ha
  have q := s b hb
  omega

theorem two_safe {n b w h a c r : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hr : r = 1 ∨ r = 2) (e : h = a+c+r)
    (old : P (n+1) (b+B h) (w+W h)) :
    ¬ P (n+2) (b+(B a+B c)) (w+(W a+W c)) := by
  subst h
  have sp := small_split a c ha hc r hr
  have t := basic (a+c+r)
  have bound : W (a+c+r) ≤ 2 := by unfold W; split_ifs <;> omega
  unfold P at *
  omega

theorem safe_one {g : Bool} {h : ℕ} {t : List ℕ} (hm : HeapMove g h t)
    (n b w : ℕ) (old : P (n+1) (b+B h) (w+W h)) :
    ¬ P (n+t.length) (b+total B t) (w+total W t) := by
  cases hm with
  | takeOne | takeTwo | takeThree =>
    simp [P, total, B, W] at old ⊢
    all_goals omega
  | splitOne _ a c ha hc =>
    simpa [total] using two_safe ha hc (r := 1) (Or.inl rfl) rfl old
  | splitTwo _ a c ha hc =>
    simpa [total] using two_safe ha hc (r := 2) (Or.inr rfl) rfl old
  | keepAfterThree _ a ha =>
    have sw := switch a ha
    simp [P, total] at old ⊢
    omega

theorem context (f : ℕ → ℕ) (s t v : List ℕ) :
    total f (s ++ v ++ t) = total f s + total f t + total f v := by
  simp [total, List.sum_append]
  omega

theorem parts (s t v : List ℕ) :
    marked (s ++ v ++ t) ↔ P (s.length+t.length+v.length)
      (total B s+total B t+total B v) (total W s+total W t+total W v) := by
  unfold marked
  rw [context, context, List.length_append, List.length_append,
    Nat.add_right_comm s.length v.length t.length]

theorem singleton (s t : List ℕ) (h : ℕ) :
    marked (s ++ h :: t) ↔ P (s.length+t.length+1)
      (total B s+total B t+B h) (total W s+total W t+W h) := by
  have e : s ++ h :: t = s ++ [h] ++ t := by simp
  rw [e, parts]
  simp [total]

theorem safe {g : Bool} {u v : List ℕ} (p : marked u) (m : Move g u v) : ¬ marked v := by
  obtain ⟨s,t,r,h,rfl,rfl,hm⟩ := m
  rw [singleton] at p
  rw [parts]
  exact safe_one hm _ _ _ p

def Hit (g : Bool) (h n b w : ℕ) : Prop :=
  ∃ t, HeapMove g h t ∧ P (n+t.length) (b+total B t) (w+total W t)

theorem hit_split {g : Bool} {h n b w : ℕ} (a c : ℕ) (ha : 0 < a) (hc : 0 < c)
    (eq : h = a+c+1 ∨ h = a+c+2)
    (good : P (n+2) (b+(B a+B c)) (w+(W a+W c))) : Hit g h n b w := by
  refine ⟨[a,c], ?_, by simpa [total] using good⟩
  rcases eq with e|e
  · rw [e]; exact .splitOne _ _ _ ha hc
  · rw [e]; exact .splitTwo _ _ _ ha hc

theorem hit_single {g : Bool} {h n b w : ℕ} (hh : 4 ≤ h)
    (good : P (n+1) (b+B (h-3)) (w+W (h-3))) : Hit g h n b w := by
  refine ⟨[h-3], ?_, by simpa [total] using good⟩
  have e : h = (h-3)+3 := by omega
  exact e.symm ▸ HeapMove.keepAfterThree g (h-3) (by omega)

theorem below9 {h : ℕ} (hh : 0 < h) (h8 : h ≤ 8) :
    W h = 0 ∧ (B h = 1 ↔ 4 ≤ h ∧ h ≤ 6) := by
  interval_cases h <;> decide

theorem hit_A {g : Bool} {h n b w : ℕ} (hh : 0 < h) (z : B h = 0) (e : W h = 0)
    (good : P n b w) : Hit g h n b w := by
  have bh := basic h
  have eq : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 7 ∨ h = 8 := by omega
  rcases eq with rfl|rfl|rfl|rfl|rfl
  · exact ⟨[], .takeOne g, good⟩
  · exact ⟨[], .takeTwo g, good⟩
  · apply hit_split 1 1 (by decide) (by decide) (by omega)
    simp [P, B, W] at good ⊢
    omega
  · apply hit_split 3 3 (by decide) (by decide) (by omega)
    simp [P, B, W] at good ⊢
    omega
  · apply hit_split 3 3 (by decide) (by decide) (by omega)
    simp [P, B, W] at good ⊢
    omega
 
/-- Every B of size at least 10, and every C or D, can split to two B heaps. -/
theorem to_BB (h : ℕ) (hh : 9 ≤ h) :
    ∃ a c, 0 < a ∧ 0 < c ∧ (h = a+c+1 ∨ h = a+c+2) ∧ B a = 1 ∧ B c = 1 := by
  by_cases e : h = 9
  · subst h; exact ⟨4,4,by decide⟩
  by_cases t : B h = 1
  · refine ⟨4,h-6,by decide,by omega,by omega,rfl,?_⟩
    unfold B at *
    split_ifs at * <;> omega
  by_cases f : (h-1)%6 = 2
  · refine ⟨4,h-5,by decide,by omega,by omega,rfl,?_⟩
    unfold B
    split <;> omega
  refine ⟨6,h-8,by decide,by omega,by omega,rfl,?_⟩
  unfold B at *
  split_ifs at * <;> omega

theorem hit_BB {g : Bool} {h n b w : ℕ}
    (hh : 9 ≤ h) (hn : n%2 = 0) (hb : b%2 = 0) : Hit g h n b w := by
  obtain ⟨a,c,ha,hc,e,ba,bc⟩ := to_BB h hh
  apply hit_split a c ha hc e
  unfold P
  omega

theorem to_AA (h : ℕ) (hh : 4 ≤ h) (lt : h ≤ 18) (exc : B h = 1 ∨ W h = 1) :
    ∃ a c, 0 < a ∧ 0 < c ∧ (h = a+c+1 ∨ h = a+c+2) ∧
      B a = 0 ∧ W a = 0 ∧ B c = 0 ∧ W c = 0 := by
  interval_cases h <;> first
    | exact ⟨1,1,by decide⟩
    | exact ⟨2,2,by decide⟩
    | exact ⟨1,7,by decide⟩
    | exact ⟨3,7,by decide⟩
    | exact ⟨3,8,by decide⟩
    | exact ⟨7,7,by decide⟩
    | exact ⟨8,8,by decide⟩
    | simp [B, W] at exc

theorem hit_AA {g : Bool} {h n b w : ℕ} (hh : 4 ≤ h) (lt : h ≤ 18)
    (exc : B h = 1 ∨ W h = 1) (good : P n b w) : Hit g h n b w := by
  obtain ⟨a,c,ha,hc,e,ba,wa,bc,wc⟩ := to_AA h hh lt exc
  apply hit_split a c ha hc e
  unfold P at *
  omega

theorem hit_special {g : Bool} {h n b w : ℕ} (hw : 0 < W h)
    (bad : ¬ P (n+1) (b+B h) (w+W h)) : Hit g h n b w := by
  have bas := basic h
  have hh : 9 ≤ h := by
    by_contra! le
    simp [W, show h ≤ 8 by omega] at hw
  have z : B h = 0 := by omega
  have sw := switch (h-3) (by omega)
  rw [Nat.sub_add_cancel (show 3 ≤ h by omega)] at sw
  unfold P at bad
  by_cases eb : b%2 = 0
  · by_cases en : n%2 = 0
    · exact hit_BB hh en eb
    · apply hit_AA (by omega) (by omega) (Or.inr (by omega))
      unfold P; omega
  · by_cases en : n%2 = 0
    · have ab : ∃ c, 0 < c ∧ (h = 1+c+1 ∨ h = 1+c+2) ∧ B c = 1 := by
        by_cases r : (h-1)%6 = 2
        · exact ⟨h-3,by omega,by omega,by omega⟩
        refine ⟨h-2,by omega,by omega,?_⟩
        unfold B at z ⊢
        split_ifs at z ⊢ <;> omega
      obtain ⟨c,hc,e,bc⟩ := ab
      apply hit_split 1 c (by decide) hc e
      rw [show B 1 = 0 from rfl]; unfold P; omega
    · apply hit_single (by omega)
      unfold P; omega

theorem hit_B {g : Bool} {h n b : ℕ} (bh : B h = 1) (eb : b%2 = 0) :
    Hit g h n b 0 := by
  have hh : 4 ≤ h := by unfold B at bh; split at bh <;> omega
  have sw := switch (h-3) (by omega)
  rw [Nat.sub_add_cancel (show 3 ≤ h by omega)] at sw
  by_cases big : 9 ≤ h
  · by_cases en : n%2 = 0
    · exact hit_BB big en eb
    · by_cases reg : 0 < b ∨ 19 ≤ h-3
      · apply hit_single hh
        have bm := basic (h-3)
        unfold P; omega
      · have small : h ≤ 18 := by
          unfold B at bh
          split at bh <;> omega
        apply hit_AA hh small (Or.inl bh)
        unfold P; omega
  · by_cases p : P n b 0
    · exact hit_AA hh (by omega) (Or.inl bh) p
    · apply hit_single hh
      have e := (below9 (h := h-3) (by omega) (by omega)).1
      unfold P at *
      omega
 
theorem via {g : Bool} {u : List ℕ} {h : ℕ} (mem : h ∈ u)
    (prove : ∀ n b w, u.length = n+1 → total B u = b+B h → total W u = w+W h →
      Hit g h n b w) : ∃ v, Move g u v ∧ marked v := by
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp mem
  obtain ⟨r,m,p⟩ := prove (s.length+t.length) (total B s+total B t)
    (total W s+total W t) (by simp [Nat.add_assoc])
    (by simp [total, List.sum_append]; omega)
    (by simp [total, List.sum_append]; omega)
  exact ⟨s++r++t, ⟨s,t,r,h,rfl,rfl,m⟩, (parts s t r).mpr p⟩

theorem pick (f : ℕ → ℕ) {u : List ℕ} (pos : 0 < total f u) :
    ∃ h ∈ u, 0 < f h := by
  induction u with
  | nil => simp [total] at pos
  | cons x s ih =>
    by_cases p : 0 < f x
    · exact ⟨x,by simp,p⟩
    have ps : 0 < total f s := by
      simp [total] at *
      omega
    obtain ⟨y,m,e⟩ := ih ps
    exact ⟨y,by simp [m],e⟩

theorem pick_A {u : List ℕ} (ne : total B u ≠ u.length) : ∃ h ∈ u, B h = 0 := by
  induction u with
  | nil => simp [total] at ne
  | cons x s ih =>
    by_cases p : B x = 0
    · exact ⟨x,by simp,p⟩
    have e : B x = 1 := by have := basic x; omega
    have ps : total B s ≠ s.length := by
      simp [total, e] at ne ⊢
      omega
    obtain ⟨y,m,z⟩ := ih ps
    exact ⟨y,by simp [m],z⟩

theorem reaches {g : Bool} {u : List ℕ} (valid : ∀ h ∈ u, 0 < h)
    (nonempty : u ≠ []) (bad : ¬marked u) : ∃ v, Move g u v ∧ marked v := by
  by_cases wpos : 0 < total W u
  · obtain ⟨h,m,e⟩ := pick W wpos
    apply via m
    intro n b w en eb ew
    apply hit_special e
    unfold marked at bad
    rwa [en,eb,ew] at bad
  by_cases odd : total B u % 2 = 1
  · obtain ⟨h,m,e⟩ := pick B (u := u) (by omega)
    apply via m
    intro n b w _en eb ew
    have bo := basic h
    have zw : w = 0 := by omega
    subst w
    exact hit_B (by omega) (by omega)
  have pos : 0 < u.length := List.length_pos_iff.mpr nonempty
  unfold marked P at bad
  obtain ⟨h,m,e⟩ := pick_A (u := u) (by omega)
  apply via m
  intro n b w en eb ew
  apply hit_A (valid h m) e (by omega)
  unfold P
  omega

theorem decreases {g : Bool} {u v : List ℕ} (valid : ∀ h ∈ u, 0 < h) (m : Move g u v) :
    v.sum < u.sum ∧ ∀ h ∈ v, 0 < h := by
  obtain ⟨s,t,r,h,rfl,rfl,m⟩ := m
  simp only [List.forall_mem_append, List.forall_mem_cons] at valid
  have de : r.sum < h ∧ ∀ k ∈ r, 0 < k := by
    cases m <;> simp only [List.sum_cons, List.sum_nil, List.forall_mem_cons,
      List.not_mem_nil, false_implies, implies_true, and_true] <;> omega
  constructor
  · simp only [List.sum_append, List.sum_cons]
    omega
  · simp only [List.forall_mem_append]
    exact ⟨⟨valid.1, de.2⟩,valid.2.2⟩

theorem hasMove {u : List ℕ} (g : Bool) (valid : ∀ h ∈ u, 0 < h)
    (ne : u ≠ []) : ∃ v, Move g u v := by
  cases u with
  | nil => contradiction
  | cons h t =>
    have p := valid h (by simp)
    have base : ∃ r, HeapMove g h r := by
      match h with
      | 0 => omega
      | 1 => exact ⟨[], .takeOne _⟩
      | 2 => exact ⟨[], .takeTwo _⟩
      | 3 => exact ⟨[1,1], .splitOne g 1 1 (by decide) (by decide)⟩
      | k+4 => exact ⟨[k+1], .keepAfterThree _ _ (by omega)⟩
    obtain ⟨r,m⟩ := base
    exact ⟨r++t, [],t,r,h,rfl,rfl,m⟩

theorem classify (g : Bool) (u : List ℕ) (valid : ∀ h ∈ u, 0 < h) :
    (Losing g u ↔ marked u) ∧ (Winning g u ↔ ¬marked u) := by
  induction u using WellFounded.induction (measure (fun v : List ℕ => v.sum)).wf with
  | h u ih =>
    have child (v) (m : Move g u v) := ih v (decreases valid m).1 (decreases valid m).2
    have ne (p : marked u) : u ≠ [] := by
      intro e; subst u; simp [marked, P, total] at p
    constructor
    · constructor
      · intro l
        by_contra neg
        have nz : u ≠ [] := by
          intro e; subst u
          cases l with
          | ofAll _ has _ =>
            obtain ⟨v,m⟩ := has
            have := (decreases valid m).1
            simp at this
        obtain ⟨w,t,p⟩ := reaches (g := g) valid nz neg
        cases l with
        | ofAll _ _ win => exact (child w t).2.mp (win w t) p
      · intro p
        exact .ofAll u (hasMove g valid (ne p)) fun v m => (child v m).2.mpr (safe p m)
    · constructor
      · intro win p
        cases win with
        | terminal _ none =>
          obtain ⟨v,m⟩ := hasMove g valid (ne p)
          exact none v m
        | ofMove _ v m l => exact safe p m ((child v m).1.mp l)
      · intro neg
        by_cases nz : u = []
        · subst u
          exact .terminal [] (by
            intro v m
            have := (decreases valid m).1
            simp at this)
        obtain ⟨v,m,p⟩ := reaches (g := g) valid nz neg
        exact .ofMove u v m ((child v m).1.mpr p)

theorem large (h : ℕ) (hh : 16 ≤ h) : B h = 1 ∨ (B h = 0 ∧ W h = 2) := by
  have a := basic h
  by_cases x : 19 ≤ h
  · omega
  · have hle : h ≤ 18 := by omega
    interval_cases h <;> decide

theorem regular (h : ℕ) (hh : 16 ≤ h) (s : List ℕ) :
    marked (h::s) ↔ (B h + total B s) % 2 = 0 ∧ (s.length+1)%2 = 0 := by
  have := large h hh
  simp [marked,P,total]
  omega

theorem period (h : ℕ) (hh : 22 ≤ h) (s : List ℕ) :
    marked (h::s) ↔ marked ((h-6)::s) := by
  rw [regular h (by omega),regular (h-6) (by omega)]
  have : B (h-6) = B h := by unfold B; split_ifs <;> omega
  rw [this]

theorem pair (h k : ℕ) (hh : 19 ≤ h) (hk : 4 ≤ k) (s : List ℕ) :
    marked (h::k::s) ↔ marked ((h-3)::(k-3)::s) := by
  rw [regular h (by omega),regular (h-3) (by omega)]
  have a := switch (h-3) (by omega)
  have b := switch (k-3) (by omega)
  rw [Nat.sub_add_cancel (show 3 ≤ h by omega)] at a
  rw [Nat.sub_add_cancel (show 3 ≤ k by omega)] at b
  simp [total]
  omega

theorem preserve (g : Bool) (h : ℕ) (s : List ℕ) (hh : 22 ≤ h)
    (v : ∀ k ∈ h::s, 0 < k) :
    Losing g (h::s) ↔ Losing g (reduce (h::s)) := by
  rw [(classify g _ v).1]
  cases s with
  | nil =>
    rw [reduce, (classify g _ (by simp; omega)).1]
    exact period h hh []
  | cons k t =>
    simp only [List.forall_mem_cons] at v
    rw [reduce]
    split
    · rw [(classify g _ (by simp only [List.forall_mem_cons]; exact ⟨by omega,v.2⟩)).1]
      exact period h hh _
    · rw [(classify g _ (by simp only [List.forall_mem_cons]; exact ⟨by omega,by omega,v.2.2⟩)).1]
      exact pair h k (by omega) (by omega) _

end Octal55

/-!
Complete classification of natural parameter quadruples for 0.552 and 0.553.
The input is a decreasing (weakly) list of positive heap sizes. A heap
reduced to zero disappears. The output need not be sorted.
-/
open OMA.S_misere_octal_0552_0553_algebraic_periodicity
namespace Octal55

def addHeap (a : ℕ) (s : List ℕ) : List ℕ := if 0 < a then a::s else s

def lower (t q r : ℕ) : List ℕ → List ℕ
  | [] => []
  | [a] => addHeap (a-t) []
  | a::b::s => if b < q+r then addHeap (a-t) (b::s)
              else addHeap (a-r) (addHeap (b-r) s)

def Works (g : Bool) (p t q r : ℕ) : Prop :=
  0 < t ∧ 0 < r ∧ ∀ (a : ℕ) (s : List ℕ), p+t ≤ a → (∀ h ∈ a::s, 0 < h) →
    (a::s).Pairwise (fun x y => y ≤ x) →
    (Losing g (a::s) ↔ Losing g (lower t q r (a::s)))

theorem addHeap_pos (a : ℕ) (s : List ℕ) (v : ∀ h ∈ s, 0 < h) :
    ∀ h ∈ addHeap a s, 0 < h := by
  unfold addHeap
  split
  · simp only [List.forall_mem_cons]
    exact ⟨by omega,v⟩
  · exact v

theorem lower_pos (t q r a : ℕ) (s : List ℕ) (v : ∀ h ∈ s, 0 < h) :
    ∀ h ∈ lower t q r (a::s), 0 < h := by
  cases s with
  | nil => exact addHeap_pos _ _ v
  | cons b s =>
    rw [lower]
    split
    · exact addHeap_pos _ _ v
    · exact addHeap_pos _ _ (addHeap_pos _ _ (List.forall_mem_cons.mp v).2)

theorem useWorks {g : Bool} {p t q r : ℕ} (w : Works g p t q r)
    (a b : ℕ) (ha : p+t ≤ a) (hb : 0 < b) (le : b ≤ a) :
    marked [a,b] ↔ marked (lower t q r [a,b]) := by
  have v : ∀ h ∈ [a,b], 0 < h := by simp; omega
  have x := w.2.2 a [b] ha v (by simp [List.pairwise_cons,le])
  rw [(classify g _ v).1,(classify g _
    (lower_pos t q r a [b] (by simp [hb]))).1] at x
  exact x

theorem pairTest (a b : ℕ) (ha : 16 ≤ a) :
    marked [a,b] ↔ B a = B b := by
  rw [regular a ha]
  have u := (basic a).1
  have v := (basic b).1
  simp [total]
  omega

theorem qPos {g : Bool} {p t q r : ℕ} (w : Works g p t q r) : 1 ≤ q := by
  have rp := w.2.1
  by_contra hq
  have hz : q = 0 := by omega
  let a := r+6*(p+t+r+4)
  have e : a = r+6*(p+t+r+4) := rfl
  have h := useWorks w a r (by omega) rp (by omega)
  rw [pairTest a r (by omega),lower,if_neg (by omega),addHeap,if_pos (by omega),
      addHeap,if_neg (by omega),regular (a-r) (by omega)] at h
  have same : B a = B r := by
    have sub : a-1 = r-1 + 6*(p+t+r+4) := by omega
    unfold B
    rw [sub, Nat.add_mul_mod_self_left]
  simpa using (h.mp same).2

theorem tPeriod {g : Bool} {p t q r : ℕ} (w : Works g p t q r) :
    t%6 = 0 := by
  have hq := qPos w
  have hr := w.2.1
  let a := 6*(p+t+4)
  have e : a = 6*(p+t+4) := rfl
  have aux : ∀ i, i = 1 ∨ i = 3 → B (a+i-t) = 0 := by
    intro i hi
    have h := useWorks w (a+i) 1 (by omega) (by decide) (by omega)
    rw [pairTest _ _ (by omega),lower,if_pos (by omega),
        addHeap,if_pos (by omega),pairTest _ _ (by omega)] at h
    change (B (a+i) = 0 ↔ B (a+i-t) = 0) at h
    exact h.mp (by unfold B; split_ifs <;> omega)
  have h1 := aux 1 (by simp)
  have h3 := aux 3 (by simp)
  have e1 : ((a+1-t-1)%6+t%6)%6 = 0 := by
    rw [← Nat.add_mod, show a+1-t-1+t = a by omega]
    simp [a]
  have e3 : ((a+3-t-1)%6+t%6)%6 = 2 := by
    rw [← Nat.add_mod, show a+3-t-1+t = a+2 by omega]
    simp [a, Nat.add_mod]
  unfold B at h1 h3
  split_ifs at *; omega

theorem pBound {g : Bool} {p t q r : ℕ} (w : Works g p t q r) :
    16 ≤ p := by
  have hq := qPos w
  have hr := w.2.1
  have ht := w.1
  have div := tPeriod w
  by_contra e
  have h := useWorks w (t+15) 1 (by omega) (by decide) (by omega)
  rw [pairTest _ _ (by omega),lower,if_pos (by omega),addHeap,if_pos (by omega),
      show t+15-t=15 by omega] at h
  have bad : ¬ marked [15,1] := by simp [marked,P,B,W,total]
  apply bad
  apply h.mp
  unfold B
  split_ifs <;> omega

theorem rPeriod {g : Bool} {p t q r : ℕ} (w : Works g p t q r) :
    r%3 = 0 := by
  let a := 6*(p+t+q+r+4)
  have e : a = 6*(p+t+q+r+4) := rfl
  have h := useWorks w (a+3) (a+1) (by omega) (by omega) (by omega)
  rw [pairTest _ _ (by omega),lower,if_neg (by omega),addHeap,if_pos (by omega),
      addHeap,if_pos (by omega),pairTest _ _ (by omega)] at h
  have same : B (a+3) = B (a+1) := by unfold B; split_ifs <;> omega
  have f := h.mp same
  have e1 : ((a+1-r-1)%6+r%6)%6 = 0 := by
    rw [← Nat.add_mod, show a+1-r-1+r = a by omega]
    simp [a]
  have e3 : ((a+3-r-1)%6+r%6)%6 = 2 := by
    rw [← Nat.add_mod, show a+3-r-1+r = a+2 by omega]
    simp [a, Nat.add_mod]
  have e6 := Nat.mod_mod_of_dvd r (show 3 ∣ 6 by decide)
  unfold B at f
  split_ifs at f <;> omega

theorem threshold {g : Bool} {p t q r : ℕ} (w : Works g p t q r) :
    9 ≤ q ∨ r+16 ≤ p+t := by
  have hr := w.2.1
  have div := rPeriod w
  by_contra e
  have h := useWorks w (r+15) (r+8) (by omega) (by omega) (by omega)
  rw [pairTest _ _ (by omega),lower,if_neg (by omega),addHeap,if_pos (by omega),
      addHeap,if_pos (by omega),show r+15-r=15 by omega,show r+8-r=8 by omega] at h
  have bad : ¬ marked [15,8] := by simp [marked,P,B,W,total]
  apply bad
  apply h.mp
  unfold B
  split_ifs <;> omega

theorem regularPair (a b : ℕ) (s : List ℕ) (le : b ≤ a) (big : 16 ≤ a ∨ 9 ≤ b) :
    marked (a::b::s) ↔ (B a+B b+total B s)%2 = 0 ∧ (s.length+2)%2 = 0 := by
  rcases big with h|h
  · rw [regular a h]
    simp [total,Nat.add_assoc]
  · have u := basic a
    have v := basic b
    simp [marked,P,total]
    omega

theorem firstBranch (a t : ℕ) (s : List ℕ) (ha : 16+t ≤ a) (ht : t%6 = 0) :
    marked (a::s) ↔ marked (addHeap (a-t) s) := by
  rw [addHeap,if_pos (by omega),regular _ (by omega),regular _ (by omega)]
  have : B a = B (a-t) := by unfold B; split_ifs <;> omega
  rw [this]

theorem secondBranch (a b r : ℕ) (s : List ℕ) (le : b ≤ a)
    (ha : 16 ≤ a) (hb : r < b) (hr : r%3 = 0)
    (largeNew : 16 ≤ a-r ∨ 9 ≤ b-r) :
    marked (a::b::s) ↔ marked (addHeap (a-r) (addHeap (b-r) s)) := by
  rw [addHeap,if_pos (by omega),addHeap,if_pos (by omega),
    regularPair _ _ _ le (.inl ha),regularPair _ _ _ (by omega) largeNew]
  have e : B a + B b = B (a-r) + B (b-r) ∨
      (B a + B (a-r) = 1 ∧ B b + B (b-r) = 1) := by
    unfold B
    split_ifs <;> omega
  omega

theorem parameters (g : Bool) (p t q r : ℕ) :
    Works g p t q r ↔ 16 ≤ p ∧ 0 < t ∧ t%6 = 0 ∧ 1 ≤ q ∧ 0 < r ∧
      r%3 = 0 ∧ (9 ≤ q ∨ r+16 ≤ p+t) := by
  constructor
  · intro w
    exact ⟨pBound w,w.1,tPeriod w,qPos w,w.2.1,rPeriod w,threshold w⟩
  rintro ⟨hp,ht,divt,hq,hr,divr,hi⟩
  refine ⟨ht,hr,?_⟩
  intro a s ha v sorted
  rw [(classify g _ v).1,(classify g _
    (lower_pos t q r a s (List.forall_mem_cons.mp v).2)).1]
  cases s with
  | nil => exact firstBranch _ _ _ (by omega) divt
  | cons b s =>
    have le := (List.pairwise_cons.mp sorted).1 b (by simp)
    rw [lower]
    split
    · exact firstBranch _ _ _ (by omega) divt
    · exact secondBranch _ _ _ _ le (by omega) (by omega) divr (by omega)

end Octal55

theorem OMA.solution : type_of% @OMA.S_misere_octal_0552_0553_algebraic_periodicity.main := by
  intro g h s hh v _
  exact Octal55.preserve g h s hh v
