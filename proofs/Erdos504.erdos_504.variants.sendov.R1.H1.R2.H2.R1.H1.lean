import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1
import Mathlib

/-!
Grade three, n = 5: there is no labelling of 12 points.

Each point has one of the 60 grade-three sign words.  A class is a slot t together with the values of
the word at the ticks t+1, t+3, .., t+2n-1, for the words that do not change at t.  Two words of one
class cannot be joined, and each word lies in 6 classes.  So at most 0 of the 72 classes are empty.
The kernel searches all sets of pairwise joinable words with at most 0 empty classes
(249 nodes).  Each set that remains contains one of 2 five-word cores, and no choice of the ten
directions of a core satisfies its ten triangles.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H1

/-- Bit `i` of `m`, written with kernel-accelerated operations only. -/
def tb (m i : ℕ) : Bool := Nat.beq (Nat.mod (Nat.shiftRight m i) 2) 1

lemma tb_eq (m i : ℕ) : tb m i = m.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h : Nat.shiftRight m i = m / 2 ^ i := Nat.shiftRight_eq_div_pow m i
  unfold tb
  rw [h]
  change Nat.beq (m / 2 ^ i % 2) 1 = _
  rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_eq]

/-- Entry `i` of a packed table with `w` bits per entry. -/
def gt (T w i : ℕ) : ℕ := Nat.mod (Nat.shiftRight T (Nat.mul w i)) (Nat.pow 2 w)

def allR (n : ℕ) (f : ℕ → Bool) : Bool := (List.range n).all f

lemma allR_spec {n : ℕ} {f : ℕ → Bool} (h : allR n f = true) {i : ℕ} (hi : i < n) :
    f i = true := by
  unfold allR at h
  rw [List.all_eq_true] at h
  exact h i (List.mem_range.mpr hi)

/-- Remove set bits of `X`, at most `b` of them, then continue with the rest of the budget. -/
def pc : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, X, k => cond (Nat.beq X 0) (k 0) true
  | b + 1, X, k => cond (Nat.beq X 0) (k (b + 1)) (pc b (Nat.mod X (Nat.pow 2 (Nat.log2 X))) k)

def cnt (P X : ℕ) : ℕ := ((Finset.range P).filter (fun g => X.testBit g = true)).card

lemma cnt_drop {P X : ℕ} (hX : X < 2 ^ P) (h0 : X ≠ 0) :
    cnt P (X % 2 ^ Nat.log2 X) + 1 ≤ cnt P X := by
  unfold cnt
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨Nat.log2 X, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨(Nat.log2_lt h0).mpr hX, Nat.testBit_log2 h0⟩
    · rw [Finset.mem_filter, Nat.testBit_mod_two_pow]
      simp
  · intro g
    rw [Finset.mem_filter, Finset.mem_filter, Nat.testBit_mod_two_pow]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    tauto

lemma pc_sound {P : ℕ} : ∀ (b X : ℕ) (k : ℕ → Bool), pc b X k = true → X < 2 ^ P →
    ∀ m, m + cnt P X ≤ b → ∃ b', m ≤ b' ∧ k b' = true := by
  intro b
  induction b with
  | zero =>
    intro X k h hX m hm
    unfold pc at h
    by_cases h0 : X = 0
    · subst h0
      exact ⟨0, by omega, by simpa using h⟩
    · have := cnt_drop hX h0
      omega
  | succ b ih =>
    intro X k h hX m hm
    unfold pc at h
    by_cases h0 : X = 0
    · subst h0
      exact ⟨b + 1, by omega, by simpa using h⟩
    · have hb : Nat.beq X 0 = false := by
        rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact h0
      rw [hb, cond_false] at h
      have := cnt_drop hX h0
      exact ih _ k h (lt_of_le_of_lt (Nat.mod_le _ _) hX) m (by
        change m + cnt P (X % 2 ^ Nat.log2 X) ≤ b
        omega)

/-- The word to branch on: from a class with one candidate, else two, else any. -/
def pick (FB G LO : ℕ) (wd : ℕ → ℕ) (S O : ℕ) : ℕ :=
  let R := Nat.land S (Nat.sub (Nat.lor S G) LO)
  let s1 := Nat.xor O (Nat.land O (Nat.add R FB))
  let R2 := Nat.land R (Nat.sub (Nat.lor R G) LO)
  let s2 := Nat.xor O (Nat.land O (Nat.add R2 FB))
  let g := cond (Nat.beq s1 0) (cond (Nat.beq s2 0) (Nat.log2 O) (Nat.log2 s2)) (Nat.log2 s1)
  wd (Nat.log2 (Nat.mod S (Nat.pow 2 g)))

/-- Exhaustive search.  `S` holds the candidate positions, `O` the open classes, `b` the number of
classes that may stay empty, `C` the chosen words. -/
def run (FB G LO L : ℕ) (M NS PS wd : ℕ → ℕ) (ct : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, S, O, b, C =>
    pc b (Nat.xor O (Nat.land O (Nat.add S FB))) fun b' =>
      cond (Nat.beq (Nat.land O (Nat.add S FB)) 0) (ct C)
        (and (Nat.blt (pick FB G LO wd S (Nat.land O (Nat.add S FB))) L)
          (and
            (run FB G LO L M NS PS wd ct f
              (Nat.land S (M (pick FB G LO wd S (Nat.land O (Nat.add S FB)))))
              (Nat.land (Nat.land O (Nat.add S FB))
                (NS (pick FB G LO wd S (Nat.land O (Nat.add S FB))))) b'
              (Nat.lor C (Nat.pow 2 (pick FB G LO wd S (Nat.land O (Nat.add S FB))))))
            (run FB G LO L M NS PS wd ct f
              (Nat.xor S (Nat.land S (PS (pick FB G LO wd S (Nat.land O (Nat.add S FB))))))
              (Nat.land O (Nat.add S FB)) b' C)))

lemma run_succ (FB G LO L : ℕ) (M NS PS wd : ℕ → ℕ) (ct : ℕ → Bool) (f S O b C : ℕ) :
    ∃ i, run FB G LO L M NS PS wd ct (f + 1) S O b C =
    pc b (O ^^^ (O &&& (S + FB))) fun b' =>
      cond (Nat.beq (O &&& (S + FB)) 0) (ct C)
        (and (Nat.blt i L) (and
          (run FB G LO L M NS PS wd ct f (S &&& M i) ((O &&& (S + FB)) &&& NS i) b' (C ||| 2 ^ i))
          (run FB G LO L M NS PS wd ct f (S ^^^ (S &&& PS i)) (O &&& (S + FB)) b' C))) :=
  ⟨pick FB G LO wd S (Nat.land O (Nat.add S FB)), rfl⟩

def miss {N : ℕ} (P : ℕ) (NS : ℕ → ℕ) (idx : Fin N → ℕ) (O : ℕ) : ℕ :=
  ((Finset.range P).filter
    (fun g => O.testBit g = true ∧ ∀ x, (NS (idx x)).testBit g = true)).card

lemma run_sound {N P L : ℕ} (idx : Fin N → ℕ) (FB G LO : ℕ) (M NS PS wd lo : ℕ → ℕ)
    (ct : ℕ → Bool) (hG : G < 2 ^ P)
    (carry : ∀ S, (∀ p, S.testBit p = true → FB.testBit p = true) → ∀ g, G.testBit g = true →
      ∀ p, lo g ≤ p → p < g → S.testBit p = true → (S + FB).testBit g = true)
    (T1 : ∀ x y, x ≠ y → ∀ p, FB.testBit p = true → wd p = idx y → (M (idx x)).testBit p = true)
    (T3 : ∀ i < L, ∀ p, (PS i).testBit p = true → wd p = i)
    (hct : ∀ C, ct C = true → (∀ i, C.testBit i = true → ∃ x, idx x = i) → False) :
    ∀ f S O b C, run FB G LO L M NS PS wd ct f S O b C = true →
      (∀ p, S.testBit p = true → FB.testBit p = true) →
      (∀ g, O.testBit g = true → G.testBit g = true) → O < 2 ^ P →
      (∀ g, O.testBit g = true → ∀ x, (NS (idx x)).testBit g = false →
        ∃ p, lo g ≤ p ∧ p < g ∧ wd p = idx x ∧ S.testBit p = true) →
      miss P NS idx O ≤ b → (∀ i, C.testBit i = true → ∃ x, idx x = i) → False := by
  intro f
  induction f with
  | zero => intro S O b C h; simp [run] at h
  | succ f ih =>
    intro S O b C h hS hO hOP inv hm hC
    obtain ⟨i, e⟩ := run_succ FB G LO L M NS PS wd ct f S O b C
    rw [e] at h
    clear e
    have emp : ∀ g, O.testBit g = true → (S + FB).testBit g = false →
        ∀ x, (NS (idx x)).testBit g = true := by
      intro g hg hE x
      by_contra hx
      obtain ⟨p, h1, h2, _, h4⟩ := inv g hg x (by simpa using hx)
      rw [carry S hS g (hO g hg) p h1 h2 h4] at hE
      simp at hE
    have hXP : O ^^^ (O &&& (S + FB)) < 2 ^ P :=
      Nat.xor_lt_two_pow hOP (lt_of_le_of_lt Nat.and_le_left hOP)
    have hsplit : miss P NS idx (O &&& (S + FB)) + cnt P (O ^^^ (O &&& (S + FB))) ≤ b := by
      refine le_trans ?_ hm
      unfold miss cnt
      rw [← Finset.card_union_of_disjoint]
      · apply Finset.card_le_card
        intro g
        simp only [Finset.mem_union, Finset.mem_filter, Nat.testBit_and, Nat.testBit_xor]
        rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, by simp at h2; exact h2.1, h3⟩
        · have h4 : O.testBit g = true ∧ (S + FB).testBit g = false := by
            revert h2; cases O.testBit g <;> cases (S + FB).testBit g <;> simp
          exact ⟨h1, h4.1, emp g h4.1 h4.2⟩
      · rw [Finset.disjoint_left]
        intro g
        simp only [Finset.mem_filter, Nat.testBit_and, Nat.testBit_xor]
        rintro ⟨_, h2, _⟩ ⟨_, h3⟩
        revert h2 h3; cases O.testBit g <;> cases (S + FB).testBit g <;> simp
    obtain ⟨b', hb', h⟩ := pc_sound b _ _ h hXP _ hsplit
    have subO : ∀ g, (O &&& (S + FB)).testBit g = true → O.testBit g = true := by
      intro g hg; rw [Nat.testBit_and, Bool.and_eq_true] at hg; exact hg.1
    by_cases h0 : O &&& (S + FB) = 0
    · rw [h0] at h
      exact hct C (by simpa using h) hC
    · have hb : Nat.beq (O &&& (S + FB)) 0 = false := by
        rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact h0
      simp only [hb, cond_false, Bool.and_eq_true] at h
      obtain ⟨hi, h1, h2⟩ := h
      have hi : i < L := by simpa using hi
      have hOP' : O &&& (S + FB) < 2 ^ P := lt_of_le_of_lt Nat.and_le_left hOP
      by_cases hx : ∃ x0, idx x0 = i
      · obtain ⟨x0, rfl⟩ := hx
        refine ih _ _ _ _ h1 ?_ ?_ (lt_of_le_of_lt Nat.and_le_left hOP') ?_ ?_ ?_
        · intro p hp
          rw [Nat.testBit_and, Bool.and_eq_true] at hp
          exact hS p hp.1
        · intro g hg
          rw [Nat.testBit_and, Bool.and_eq_true] at hg
          exact hO g (subO g hg.1)
        · intro g hg x hxg
          rw [Nat.testBit_and, Bool.and_eq_true] at hg
          have hne : x0 ≠ x := by
            rintro rfl
            rw [hg.2] at hxg
            simp at hxg
          obtain ⟨p, p1, p2, p3, p4⟩ := inv g (subO g hg.1) x hxg
          refine ⟨p, p1, p2, p3, ?_⟩
          rw [Nat.testBit_and, p4, T1 x0 x hne p (hS p p4) p3]
          rfl
        · refine le_trans (Finset.card_le_card ?_) hb'
          intro g
          simp only [Finset.mem_filter]
          rintro ⟨g1, g2, g3⟩
          rw [Nat.testBit_and, Bool.and_eq_true] at g2
          exact ⟨g1, g2.1, g3⟩
        · intro j hj
          rw [Nat.testBit_or, Bool.or_eq_true] at hj
          rcases hj with hj | hj
          · exact hC j hj
          · rw [Nat.testBit_two_pow, decide_eq_true_eq] at hj
            exact ⟨x0, hj⟩
      · refine ih _ _ _ _ h2 ?_ (fun g hg => hO g (subO g hg)) hOP' ?_ hb' hC
        · intro p hp
          apply hS p
          rw [Nat.testBit_xor, Nat.testBit_and] at hp
          revert hp; cases S.testBit p <;> simp
        · intro g hg x hxg
          obtain ⟨p, p1, p2, p3, p4⟩ := inv g (subO g hg) x hxg
          refine ⟨p, p1, p2, p3, ?_⟩
          have : (PS i).testBit p = false := by
            by_contra hh
            exact hx ⟨x, by rw [← p3]; exact T3 i hi p (by simpa using hh)⟩
          rw [Nat.testBit_xor, Nat.testBit_and, p4, this]
          rfl

lemma bits_le {a c : ℕ} (h : ∀ p, a.testBit p = true → c.testBit p = true) : a ≤ c := by
  have : a = a &&& c := by
    apply Nat.eq_of_testBit_eq
    intro p
    rw [Nat.testBit_and]
    have := h p
    revert this
    cases a.testBit p <;> cases c.testBit p <;> simp
  rw [this]
  exact Nat.and_le_right

/-- Adding the full mask of a block moves a nonzero block value into the guard bit. -/
lemma carry_aux {S FB lo k p : ℕ} (sub : ∀ p, S.testBit p = true → FB.testBit p = true)
    (h1 : 2 * (FB % 2 ^ lo) < 2 ^ lo) (h2 : FB / 2 ^ lo % 2 ^ (k + 1) = 2 ^ k - 1)
    (hp : lo ≤ p) (hp' : p < lo + k) (h : S.testBit p = true) :
    (S + FB).testBit (lo + k) = true := by
  have s1 : S % 2 ^ lo ≤ FB % 2 ^ lo := by
    apply bits_le
    intro q
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Bool.and_eq_true, Bool.and_eq_true]
    exact fun hh => ⟨hh.1, sub q hh.2⟩
  have s2 : S / 2 ^ lo % 2 ^ (k + 1) ≤ FB / 2 ^ lo % 2 ^ (k + 1) := by
    apply bits_le
    intro q
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Bool.and_eq_true, Bool.and_eq_true,
      Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    exact fun hh => ⟨hh.1, sub _ hh.2⟩
  have s3 : S / 2 ^ lo % 2 ^ (k + 1) ≠ 0 := by
    intro h0
    have : (S / 2 ^ lo % 2 ^ (k + 1)).testBit (p - lo) = true := by
      rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Bool.and_eq_true, decide_eq_true_eq,
        show p - lo + lo = p by omega]
      exact ⟨by omega, h⟩
    rw [h0] at this
    simp at this
  have hd : (S + FB) / 2 ^ lo = S / 2 ^ lo + FB / 2 ^ lo := by
    rw [Nat.add_div (by positivity), if_neg (by omega), add_zero]
  rw [add_comm lo k, ← Nat.testBit_div_two_pow, Nat.testBit_eq_decide_div_mod_eq, hd,
    decide_eq_true_eq]
  have e1 := Nat.div_add_mod (S / 2 ^ lo) (2 ^ (k + 1))
  have e2 := Nat.div_add_mod (FB / 2 ^ lo) (2 ^ (k + 1))
  rw [h2] at e2 s2
  generalize S / 2 ^ lo % 2 ^ (k + 1) = r at *
  generalize S / 2 ^ lo / 2 ^ (k + 1) = q1 at *
  generalize FB / 2 ^ lo / 2 ^ (k + 1) = q2 at *
  have ha : 0 < 2 ^ k := by positivity
  have e3 : S / 2 ^ lo + FB / 2 ^ lo = (r - 1) + 2 ^ k * (2 * (q1 + q2) + 1) := by
    rw [← e1, ← e2]
    have : 2 ^ k * (2 * (q1 + q2) + 1) = 2 ^ (k + 1) * q1 + 2 ^ (k + 1) * q2 + 2 ^ k := by ring
    rw [this]
    omega
  rw [e3, Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (by omega)]
  omega

/-- First position of the block below guard `g`. -/
def lo (G g : ℕ) : ℕ :=
  cond (Nat.beq (Nat.mod G (Nat.pow 2 g)) 0) 0 (Nat.log2 (Nat.mod G (Nat.pow 2 g)) + 1)

def trn (K p q : ℕ) : ℕ := if p ≤ q then q - p else q + 2 * K - p

def okB (K p q s : ℕ) : Bool :=
  decide ((2 ≤ trn K p q ∧ trn K p q ≤ K ∧ 2 ≤ trn K q s ∧ trn K q s ≤ K ∧
      2 ≤ trn K s p ∧ trn K s p ≤ K) ∨
    (K ≤ trn K p q ∧ trn K p q + 2 ≤ 2 * K ∧ K ≤ trn K q s ∧ trn K q s + 2 ≤ 2 * K ∧
      K ≤ trn K s p ∧ trn K s p + 2 ≤ 2 * K))

def rv (K p : ℕ) : ℕ := cond (Nat.blt p K) (p + K) (p - K)

/-- No choice of directions for the ten edges on these five words satisfies all ten triangles. -/
def core5 (K : ℕ) (U V : ℕ → ℕ) (a b c d e : ℕ) : Bool :=
  allR (2 * K) fun p12 => !(tb (Nat.land (U a) (V b)) p12) ||
  allR (2 * K) fun p23 => !(tb (Nat.land (U b) (V c)) p23) ||
  allR (2 * K) fun p13 => !(tb (Nat.land (U a) (V c)) p13) ||
  (!(okB K p12 p23 (rv K p13)) ||
  allR (2 * K) fun p14 => !(tb (Nat.land (U a) (V d)) p14) ||
  allR (2 * K) fun p24 => !(tb (Nat.land (U b) (V d)) p24) ||
  (!(okB K p12 p24 (rv K p14)) ||
  allR (2 * K) fun p34 => !(tb (Nat.land (U c) (V d)) p34) ||
  (!(okB K p23 p34 (rv K p24)) || (!(okB K p13 p34 (rv K p14)) ||
  allR (2 * K) fun p15 => !(tb (Nat.land (U a) (V e)) p15) ||
  allR (2 * K) fun p25 => !(tb (Nat.land (U b) (V e)) p25) ||
  (!(okB K p12 p25 (rv K p15)) ||
  allR (2 * K) fun p35 => !(tb (Nat.land (U c) (V e)) p35) ||
  (!(okB K p23 p35 (rv K p25)) || (!(okB K p13 p35 (rv K p15)) ||
  allR (2 * K) fun p45 => !(tb (Nat.land (U d) (V e)) p45) ||
  (!(okB K p34 p45 (rv K p35)) || (!(okB K p24 p45 (rv K p25)) ||
    !(okB K p14 p45 (rv K p15)))))))))))

lemma use_edge {F D p : ℕ} {f : ℕ → Bool} (h : allR F (fun p => !(tb D p) || f p) = true)
    (hp : p < F) (hD : D.testBit p = true) : f p = true := by
  have := allR_spec h hp
  rw [tb_eq, hD] at this
  simpa using this

lemma use_ok {a r : Bool} (h : (!a || r) = true) (ha : a = true) : r = true := by
  rw [ha] at h; simpa using h

lemma core5_sound {K N : ℕ} {U V : ℕ → ℕ} {a b c d e : ℕ} (h : core5 K U V a b c d e = true)
    (dr : Fin N → Fin N → ℕ) (idx : Fin N → ℕ)
    (bd : ∀ x y, x ≠ y → dr x y < 2 * K)
    (rev : ∀ x y, x ≠ y → dr y x = rv K (dr x y))
    (tri : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → okB K (dr x y) (dr y z) (dr z x) = true)
    (edge : ∀ x y, x ≠ y → (Nat.land (U (idx x)) (V (idx y))).testBit (dr x y) = true)
    (x1 x2 x3 x4 x5 : Fin N) (h1 : idx x1 = a) (h2 : idx x2 = b) (h3 : idx x3 = c)
    (h4 : idx x4 = d) (h5 : idx x5 = e) (n12 : x1 ≠ x2) (n13 : x1 ≠ x3) (n14 : x1 ≠ x4)
    (n15 : x1 ≠ x5) (n23 : x2 ≠ x3) (n24 : x2 ≠ x4) (n25 : x2 ≠ x5) (n34 : x3 ≠ x4)
    (n35 : x3 ≠ x5) (n45 : x4 ≠ x5) : False := by
  subst h1 h2 h3 h4 h5
  have t : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → okB K (dr x y) (dr y z) (rv K (dr x z)) = true := by
    intro x y z a b c
    rw [← rev x z c]
    exact tri x y z a b c
  unfold core5 at h
  have h := use_edge h (bd _ _ n12) (edge _ _ n12)
  have h := use_edge h (bd _ _ n23) (edge _ _ n23)
  have h := use_edge h (bd _ _ n13) (edge _ _ n13)
  have h := use_ok h (t _ _ _ n12 n23 n13)
  have h := use_edge h (bd _ _ n14) (edge _ _ n14)
  have h := use_edge h (bd _ _ n24) (edge _ _ n24)
  have h := use_ok h (t _ _ _ n12 n24 n14)
  have h := use_edge h (bd _ _ n34) (edge _ _ n34)
  have h := use_ok h (t _ _ _ n23 n34 n24)
  have h := use_ok h (t _ _ _ n13 n34 n14)
  have h := use_edge h (bd _ _ n15) (edge _ _ n15)
  have h := use_edge h (bd _ _ n25) (edge _ _ n25)
  have h := use_ok h (t _ _ _ n12 n25 n15)
  have h := use_edge h (bd _ _ n35) (edge _ _ n35)
  have h := use_ok h (t _ _ _ n23 n35 n25)
  have h := use_ok h (t _ _ _ n13 n35 n15)
  have h := use_edge h (bd _ _ n45) (edge _ _ n45)
  have h := use_ok h (t _ _ _ n34 n45 n35)
  have h := use_ok h (t _ _ _ n24 n45 n25)
  rw [t _ _ _ n14 n45 n15] at h
  simp at h

/-- Tick `t` of the antiperiodic word with code `m`. -/
def bt (K m t : ℕ) : Bool :=
  cond (Nat.blt t K) (tb m t) (cond (Nat.blt t (2 * K)) (!(tb m (t - K))) (tb m (t - 2 * K)))

def valid (K m : ℕ) : Bool :=
  allR K (fun t => (bt K m t == bt K m (t + 1)) || (bt K m (t + 1) == bt K m (t + 2))) &&
  Nat.beq (Nat.count (fun t => bt K m t ≠ bt K m (t + 1)) K) 3

def cores5 (cs : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (C : ℕ) : Bool :=
  cs.any fun c => tb C c.1 && (tb C c.2.1 && (tb C c.2.2.1 && (tb C c.2.2.2.1 && tb C c.2.2.2.2)))

lemma ne_zero_bit {a : ℕ} (h : Nat.beq a 0 = false) : a ≠ 0 := by
  rintro rfl
  simp at h

lemma engine {K N P L q β f FB G LO : ℕ} (WT U V M NS PS wd : ℕ → ℕ)
    (cs : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (hK : 2 ≤ K)
    (c_word : allR (2 ^ K) (fun m => !(valid K m) || (List.range L).any (fun i => Nat.beq (WT i) m))
      = true)
    (c_uv : allR L (fun i => allR (2 * K) (fun t =>
      (tb (U i) t == (bt K (WT i) t && bt K (WT i) (t + 1))) &&
      (tb (V i) t == (!(bt K (WT i) t) && !(bt K (WT i) (t + 1)))))) = true)
    (c_G : Nat.blt G (2 ^ P) = true)
    (c_FB : Nat.blt FB (2 ^ P) = true)
    (c_blk : allR P (fun g => !(tb G g) || (Nat.blt (lo G g) g &&
      (Nat.blt (2 * (FB % 2 ^ lo G g)) (2 ^ lo G g) &&
        Nat.beq (FB / 2 ^ lo G g % 2 ^ (g - lo G g + 1)) (2 ^ (g - lo G g) - 1)))) = true)
    (c_pos : allR P (fun p => !(tb FB p) || (Nat.blt (wd p) L && tb (PS (wd p)) p)) = true)
    (c_sub : allR L (fun i => Nat.beq (Nat.land (PS i) FB) (PS i)) = true)
    (c_dis : allR L (fun i => allR L (fun j => Nat.beq i j ||
      Nat.beq (Nat.land (PS i) (PS j)) 0)) = true)
    (c_M : allR L (fun i => allR L (fun j => Nat.beq (Nat.land (U i) (V j)) 0 ||
      Nat.beq (Nat.land (PS j) (M i)) (PS j))) = true)
    (c_mem : allR P (fun g => !(tb G g) || allR L (fun i => tb (NS i) g ||
      !(Nat.beq (PS i % 2 ^ g / 2 ^ lo G g) 0))) = true)
    (c_clq : allR P (fun g => !(tb G g) || allR (g - lo G g) (fun a => allR (g - lo G g) (fun b =>
      Nat.beq (Nat.land (U (wd (lo G g + a))) (V (wd (lo G g + b)))) 0))) = true)
    (c_q : allR L (fun i => pc (q - 1) (Nat.xor G (Nat.land G (NS i))) (fun _ => false)) = true)
    (c_cnt : Nat.ble (Nat.count (fun g => tb G g = true) P) (β + N * q) = true)
    (c_core : cs.all (fun c => core5 K U V c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 &&
      decide ([c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2].Nodup)) = true)
    (c_run : run FB G LO L M NS PS wd (cores5 cs) f FB G β 0 = true)
    (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
    (bd : ∀ x y, x ≠ y → d x y < 2 * K)
    (rev : ∀ x y, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x)
    (tri : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → okB K (d x y) (d y z) (d z x) = true)
    (anti : ∀ x t, b x (t + K) = !(b x t))
    (isl : ∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true)
    (gr : ∀ x, ((Finset.range K).filter (fun t => b x t ≠ b x (t + 1))).card = 3) : False := by
  -- the word table
  have hidx : ∀ x, ∃ i < L, ∀ t < 3 * K, bt K (WT i) t = b x t := by
    intro x
    obtain ⟨m, hm⟩ : ∃ m, m = Nat.ofBits (fun t : Fin K => b x t) := ⟨_, rfl⟩
    have mlt : m < 2 ^ K := by rw [hm]; exact Nat.ofBits_lt_two_pow _
    have mb : ∀ t < K, tb m t = b x t := by
      intro t ht
      rw [tb_eq, hm, Nat.testBit_ofBits_lt _ _ ht]
    have hbt : ∀ t < 3 * K, bt K m t = b x t := by
      intro t ht
      unfold bt
      by_cases h1 : t < K
      · rw [show Nat.blt t K = true by simpa using h1, cond_true, mb t h1]
      · rw [show Nat.blt t K = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; exact h1, cond_false]
        by_cases h2 : t < 2 * K
        · rw [show Nat.blt t (2 * K) = true by simpa using h2, cond_true, mb _ (by omega), ← anti,
            show t - K + K = t by omega]
        · rw [show Nat.blt t (2 * K) = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; exact h2, cond_false, mb _ (by omega),
            ← Bool.not_not (b x (t - 2 * K)), ← anti, ← anti,
            show t - 2 * K + K + K = t by omega]
    have hv : valid K m = true := by
      unfold valid
      rw [Bool.and_eq_true]
      constructor
      · unfold allR
        rw [List.all_eq_true]
        intro t ht
        rw [List.mem_range] at ht
        rw [hbt t (by omega), hbt (t + 1) (by omega), hbt (t + 2) (by omega)]
        have := isl x t
        revert this
        cases b x t <;> cases b x (t + 1) <;> cases b x (t + 2) <;> simp
      · rw [Nat.beq_eq, Nat.count_eq_card_filter_range, ← gr x]
        congr 1
        apply Finset.filter_congr
        intro t ht
        rw [Finset.mem_range] at ht
        rw [hbt t (by omega), hbt (t + 1) (by omega)]
    have h := use_ok (allR_spec c_word mlt) hv
    rw [List.any_eq_true] at h
    obtain ⟨i, hi, he⟩ := h
    rw [List.mem_range] at hi
    rw [Nat.beq_eq] at he
    exact ⟨i, hi, by rw [he]; exact hbt⟩
  choose idx iL ibt using hidx
  have edge : ∀ x y, x ≠ y → (Nat.land (U (idx x)) (V (idx y))).testBit (d x y) = true := by
    intro x y hne
    have hb := bd x y hne
    have hx := allR_spec (allR_spec c_uv (iL x)) hb
    have hy := allR_spec (allR_spec c_uv (iL y)) hb
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hx hy
    obtain ⟨x1, x2⟩ := fit x y hne
    have y12 : b y (d x y) = false ∧ b y (d x y + 1) = false := by
      obtain ⟨y1, y2⟩ := fit y x (Ne.symm hne)
      rcases rev x y hne with e | e
      · rw [← e, show d y x + K + 1 = d y x + 1 + K by ring, anti, anti, y1, y2]; simp
      · rw [← e, anti] at y1
        rw [← e, show d x y + K + 1 = d x y + 1 + K by ring, anti] at y2
        simpa using And.intro y1 y2
    have ux := hx.1
    have vy := hy.2
    rw [ibt x _ (by omega), ibt x _ (by omega), x1, x2, tb_eq] at ux
    rw [ibt y _ (by omega), ibt y _ (by omega), y12.1, y12.2, tb_eq] at vy
    change (U (idx x) &&& V (idx y)).testBit (d x y) = true
    rw [Nat.testBit_and, ux, vy]
    rfl
  have comp : ∀ x y, x ≠ y → Nat.beq (Nat.land (U (idx x)) (V (idx y))) 0 = false := by
    intro x y hne
    rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]
    intro h0
    have := edge x y hne
    rw [h0] at this
    simp at this
  have hG : G < 2 ^ P := by simpa using c_G
  have hFB : FB < 2 ^ P := by simpa using c_FB
  have ltP : ∀ {X g : ℕ}, X < 2 ^ P → X.testBit g = true → g < P := by
    intro X g hX hg
    by_contra h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hX (Nat.pow_le_pow_right (by norm_num)
      (not_lt.mp h)))] at hg
    simp at hg
  have posFB : ∀ i < L, ∀ p, (PS i).testBit p = true → FB.testBit p = true := by
    intro i hi p hp
    have h := allR_spec c_sub hi
    rw [Nat.beq_eq] at h
    change PS i &&& FB = PS i at h
    rw [← h, Nat.testBit_and, Bool.and_eq_true] at hp
    exact hp.2
  have pos : ∀ p, FB.testBit p = true → wd p < L ∧ (PS (wd p)).testBit p = true := by
    intro p hp
    have h := use_ok (allR_spec c_pos (ltP hFB hp)) (by rw [tb_eq]; exact hp)
    rw [Bool.and_eq_true, tb_eq] at h
    exact ⟨by simpa using h.1, h.2⟩
  have T3 : ∀ i < L, ∀ p, (PS i).testBit p = true → wd p = i := by
    intro i hi p hp
    obtain ⟨h1, h2⟩ := pos p (posFB i hi p hp)
    have h := allR_spec (allR_spec c_dis h1) hi
    rw [Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq] at h
    rcases h with h | h
    · exact h
    · exfalso
      change PS (wd p) &&& PS i = 0 at h
      have : (PS (wd p) &&& PS i).testBit p = true := by rw [Nat.testBit_and, h2, hp]; rfl
      rw [h] at this
      simp at this
  have T1 : ∀ x y, x ≠ y → ∀ p, FB.testBit p = true → wd p = idx y →
      (M (idx x)).testBit p = true := by
    intro x y hne p hp hw
    have h := allR_spec (allR_spec c_M (iL x)) (iL y)
    rw [comp x y hne, Bool.false_or, Nat.beq_eq] at h
    change PS (idx y) &&& M (idx x) = PS (idx y) at h
    have h2 := (pos p hp).2
    rw [hw, ← h, Nat.testBit_and, Bool.and_eq_true] at h2
    exact h2.2
  have blk : ∀ g, G.testBit g = true → lo G g < g ∧ 2 * (FB % 2 ^ lo G g) < 2 ^ lo G g ∧
      FB / 2 ^ lo G g % 2 ^ (g - lo G g + 1) = 2 ^ (g - lo G g) - 1 := by
    intro g hg
    have h := use_ok (allR_spec c_blk (ltP hG hg)) (by rw [tb_eq]; exact hg)
    rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
    exact ⟨by simpa using h.1, by simpa using h.2.1, h.2.2⟩
  have carry : ∀ S, (∀ p, S.testBit p = true → FB.testBit p = true) → ∀ g, G.testBit g = true →
      ∀ p, lo G g ≤ p → p < g → S.testBit p = true → (S + FB).testBit g = true := by
    intro S hS g hg p h1 h2 h3
    obtain ⟨b1, b2, b3⟩ := blk g hg
    have := carry_aux (k := g - lo G g) hS b2 b3 h1 (by omega) h3
    rwa [show lo G g + (g - lo G g) = g by omega] at this
  have mem : ∀ g, G.testBit g = true → ∀ x, (NS (idx x)).testBit g = false →
      ∃ p, lo G g ≤ p ∧ p < g ∧ wd p = idx x ∧ FB.testBit p = true := by
    intro g hg x hx
    have h := allR_spec (use_ok (allR_spec c_mem (ltP hG hg)) (by rw [tb_eq]; exact hg)) (iL x)
    rw [tb_eq, hx, Bool.false_or, Bool.not_eq_true'] at h
    have h0 := ne_zero_bit h
    have ht := Nat.testBit_log2 h0
    generalize Nat.log2 (PS (idx x) % 2 ^ g / 2 ^ lo G g) = r at ht
    rw [Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq] at ht
    exact ⟨r + lo G g, by omega, ht.1, T3 _ (iL x) _ ht.2, posFB _ (iL x) _ ht.2⟩
  have clq : ∀ g, G.testBit g = true → ∀ x y, (NS (idx x)).testBit g = false →
      (NS (idx y)).testBit g = false → x = y := by
    intro g hg x y hx hy
    by_contra hne
    obtain ⟨p, p1, p2, p3, _⟩ := mem g hg x hx
    obtain ⟨r, r1, r2, r3, _⟩ := mem g hg y hy
    have h := use_ok (allR_spec c_clq (ltP hG hg)) (by rw [tb_eq]; exact hg)
    have h := allR_spec (allR_spec h (show p - lo G g < g - lo G g by omega))
      (show r - lo G g < g - lo G g by omega)
    rw [show lo G g + (p - lo G g) = p by omega, show lo G g + (r - lo G g) = r by omega, p3, r3,
      comp x y hne] at h
    simp at h
  -- the double count
  have hmiss : miss P NS idx G ≤ β := by
    let A : Fin N → Finset ℕ := fun x => (Finset.range P).filter
      (fun g => (G ^^^ (G &&& NS (idx x))).testBit g = true)
    have hA : ∀ x g, g ∈ A x ↔ g < P ∧ G.testBit g = true ∧ (NS (idx x)).testBit g = false := by
      intro x g
      simp only [A, Finset.mem_filter, Finset.mem_range, Nat.testBit_xor, Nat.testBit_and]
      cases G.testBit g <;> cases (NS (idx x)).testBit g <;> simp
    have hq : ∀ x, q ≤ (A x).card := by
      intro x
      by_contra hlt
      have h := allR_spec c_q (iL x)
      obtain ⟨_, _, h⟩ := pc_sound (P := P) _ _ _ h
        (Nat.xor_lt_two_pow hG (lt_of_le_of_lt Nat.and_le_left hG)) 0 (by
          change 0 + (A x).card ≤ q - 1
          omega)
      simp at h
    have hsum : N * q ≤ (Finset.univ.biUnion A).card := by
      rw [Finset.card_biUnion]
      · calc N * q = ∑ _x : Fin N, q := by simp
          _ ≤ _ := Finset.sum_le_sum (fun x _ => hq x)
      · intro x _ y _ hne
        change Disjoint (A x) (A y)
        rw [Finset.disjoint_left]
        intro g h1 h2
        rw [hA] at h1 h2
        exact hne (clq g h1.2.1 x y h1.2.2 h2.2.2)
    have hc : cnt P G ≤ β + N * q := by
      have := Nat.le_of_ble_eq_true c_cnt
      rw [Nat.count_eq_card_filter_range] at this
      simpa only [cnt, tb_eq] using this
    have hu : miss P NS idx G + (Finset.univ.biUnion A).card ≤ cnt P G := by
      unfold miss cnt
      rw [← Finset.card_union_of_disjoint]
      · apply Finset.card_le_card
        intro g
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_biUnion]
        rintro (⟨h1, h2, _⟩ | ⟨x, _, hx⟩)
        · exact ⟨h1, h2⟩
        · rw [hA] at hx
          exact ⟨Finset.mem_range.mpr hx.1, hx.2.1⟩
      · rw [Finset.disjoint_left]
        intro g h1 h2
        rw [Finset.mem_filter] at h1
        rw [Finset.mem_biUnion] at h2
        obtain ⟨x, _, hx⟩ := h2
        rw [hA, h1.2.2 x] at hx
        simp at hx
    omega
  have rev' : ∀ x y, x ≠ y → d y x = rv K (d x y) := by
    intro x y hne
    have h1 := bd x y hne
    have h2 := bd y x (Ne.symm hne)
    unfold rv
    rcases rev x y hne with e | e
    · rw [show Nat.blt (d x y) K = false by
        rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega, cond_false]
      omega
    · rw [show Nat.blt (d x y) K = true by rw [Nat.blt_eq]; omega, cond_true]
      omega
  have hct : ∀ C, cores5 cs C = true → (∀ i, C.testBit i = true → ∃ x, idx x = i) → False := by
    intro C hC hx
    unfold cores5 at hC
    rw [List.any_eq_true] at hC
    obtain ⟨⟨a1, a2, a3, a4, a5⟩, hmem, h⟩ := hC
    simp only [Bool.and_eq_true, tb_eq] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    obtain ⟨x1, rfl⟩ := hx _ h1
    obtain ⟨x2, rfl⟩ := hx _ h2
    obtain ⟨x3, rfl⟩ := hx _ h3
    obtain ⟨x4, rfl⟩ := hx _ h4
    obtain ⟨x5, rfl⟩ := hx _ h5
    rw [List.all_eq_true] at c_core
    have hc := c_core _ hmem
    rw [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hc, nd⟩ := hc
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true] at nd
    obtain ⟨⟨n12, n13, n14, n15⟩, ⟨n23, n24, n25⟩, ⟨n34, n35⟩, n45⟩ := nd
    have ne : ∀ {x y : Fin N}, idx x ≠ idx y → x ≠ y := fun h e => h (congrArg idx e)
    exact core5_sound hc d idx bd rev' tri edge x1 x2 x3 x4 x5 rfl rfl rfl rfl rfl
      (ne n12) (ne n13) (ne n14) (ne n15) (ne n23) (ne n24) (ne n25) (ne n34) (ne n35) (ne n45)
  exact run_sound idx FB G LO M NS PS wd (lo G) (cores5 cs) hG carry T1 T3 hct f FB G β 0 c_run
    (fun _ h => h) (fun _ h => h) hG mem hmiss (by simp)

def tFB : ℕ := 0x7bf7bf7ef7ef7bf7bf7ef7ef7bdfbf7ef7ef7bf7ef7bf7ef7ef7ef7bf7ef7ef7ef7bf7bf7efdef7bf7bf7ef7bf7ef7bf7bf7bf7ef7bf
def tG : ℕ := 0x840840810810840840810810842040810810840810840810810810840810810810840840810210840840810840810840840840810840
def tLO : ℕ := 0x81081021021081081021021084081021021081021081021021021081021021021081081020421081081021081021081081081021081
def tWT : ℕ := 0xf9f9fcde3e7f3b99c7e370f3f9ece6631f8ec661f0d839f4f271308f472310e86419f2f378b9dc6e167b1d86c13e1e4f073389c0ce633098078391c0cc62300e064300c
def WT (i : ℕ) : ℕ := gt tWT 9 i
def tU : ℕ := 0x23c410e30478818e10831c21c608f1030c30c70838c11023c418e10e3047881821c618618e1070831c608788120478831c21c608f1030438c30c31c20e10638c10f102811e20871831c21063861861c608811e30438e1063c40408f30438418e30831c30c10e30c408f1821c70811e20608738418618638811e30418e1070833c40871821e204
def U (i : ℕ) : ℕ := gt tU 18 i
def tV : ℕ := 0x78811c608f1021c20c638438c10e20458618e1061821c478831c20c60871023438c30c30c20c50638c10e1023c8f10238418c10e20478718218618418e0c70821c604783c408e30438418c70830c30c10e23c40871820c70811e1e20471821c20c638418618608711e20438c10638408f0e30431c20c30c23c40871820c70638411e20438c08f1
def V (i : ℕ) : ℕ := gt tV 18 i
def tM : ℕ := 0x3bf7bf0e71ef03f7bf7ef7ef380d937ef7ef03f7ef3871ef7e07ef7bf7ef0ef7ef38f3bf7e01ef7bf7bf1ef7bf1e73bf7807bf7ef7bf13f7bf5e12ef00f7877ef7ef1140057ef7ef03f7ef7877ef2e51857bf7ef00f7ef7837bf3e14c57bf7bf00f7bf7e17bf78030c7ef7bf03f7bf7ef7ef00f3877ef7ef01c38f7ef7ef03f7ef7bf7ef0e71e77bf7ef00f7ef7bf7bf1e3ce77bf7bf00f7bf7ef7bf38738f7ef7bf33f7bf4e506f03f7877ef7ef3109007ef7ef03f7ef7871ef6e45c47bf7ef00f7ef7831bf7e01e47bf7bf18f7bf5e51bf78078c7ef7bf11f7977e17ef4807897ef7ef13c03f7ef7ef4837e37af7ef24f00f7bf7ef1237e37977bf2afc0f7bf7bf0037837e17bf7ad0157ef7bf00f7877ef7ef4801097ef7ef03c3bf7ef7ef4832e37bf7ef00f06f7bf7ef1233e37bf7bf00fc2f7bf7bf0037837ef7bf12f0977ef7bf00f3877ef7ef6aa02d7ef7ef03dfbf7ef7ef6ab0eb7bf7ef00f7ef7bf7ef5ab1eb7bf7bf00fdef7bf7bf54b3ab7ef7bf03f7bf7ef7bf13f7977e12ef40c7807ef7ef13c0057ef7ef4337e17a77ef24f0017bf7ef00f7e17837bf3ab4817bf7bf00f7837e17bf7a42007ef7bf03f7877ef7ef40c3007ef7ef03c38f7ef7ef4336e17bf7ef00f0637bf7ef00f7e17bf7bf18bca37bf7bf00f7837ef7bf3272837ef7bf33f7b77e506f43f7807ef7ef33c9007ef7ef43f7e17a75ef6cf5407bf7ef00f7e17831bf7eb1e07bf7bf18f7b37e51bf7a47807ef7bf59579b7eb7ef7807bf7ef7ef5bd6bf2ef7e77807ef7bf7ef36f2af3bf7e77e07ef7bf7bf2afc0f3bf79766078d7eb7bf7bf03f7ef7bf4807897ef7ef78013f7ef7ef4bd7bf06f7e378024f7bf7ef12f2ef1bf7e37e02af7bf7bf00fc2f1bf78366078d7ef7bf13f0bf3ef7974801097ef7ef7aa03f7ef7ef4bdfbf06f2e37a800f7bf7ef12f7ef1bf3e37e800f7bf7bf00fdef1bf78376812d7ef7bf03f7bf1ef7876aa02d7ef7ef7bf03f7ef7ef6bdfbf56f0eb7bf00f7bf7ef5af7ef5bf1eb7ef00f7bf7bf54fdef5bf3ab7ef03f7ef7bf03f7bf1ef38751d7927e97ef7807897ef7ef53d23f6ef7e57807e27bf7ef24f00f7bf7e57227e27b77bf2afc0f7bf7976027807e97bf7bf0157ef7bf40c7807ef7ef7801097ef7ef43d3bf66f7e17802427bf7ef00f06f7bf7e17223a27bf7bf00fc2f7bf7836027807ef7bf13f0977ef79740c3007ef7ef7aa02d7ef7ef43dfbf66f6e17a800a7bf7ef00f7ef7bf7e17aa18a7bf7bf00fdef7bf78374a3287ef7bf03f7bf7ef78753f7927e96ef78c7807ef7ef53d22d7ef7e57b27e07bf7ef24f0017bf7e570f7e07b37bf3afc817bf7b760f7807e97bf7bf2007ef7bf43f7807ef7ef78c3007ef7ef43d3af7ef7e17b26c07bf7ef00f0637bf7e170f7e07bf7bf18fca37bf7b360f7807ef7bf33f2837ef7b773f7b67ed66f7bf7807ef7ef73db2c7ef7ed7bf7e07bf7ef6cf5407bf7ed70f7e07b35bf7efde07bf7bf78f7b27ed5bf7bf7807ef7bf7807bf7ef7ef7b35bf36f7e77bdfbf00f7ef78d36f5bf7e77ef7ef03f7ef7e02af5bf79b66fd6f03f78d7e07bf7ef7bf5bf5bf2af79b78013f7ef7ef7bb4bf24f7e57bdfbf00f24f7ad12f53f7e57ef7ef03f2af7e800f53f79266fdef03f78d7e813f76f7ae4bf7bf00f7897aa03f7ef7ef7bf4bf24f5c57bdfbf50f00f7bf12f53f7657ef7ef43f00f7ef00f53f79276fdef43f12d7ef03f74f7aa4bf7bf00f1097bf03f7ef7ef7bf6bf6cf54d7bdfbf7ef00f7bf5af73f74d7ef7ef7bf00f7ef54f73f7367efdef7bf03f7ef03f74f72a6bf7bf54f02d7807897ef7ef7b053f76f7e67bdfbf00f7e278024f7bf7e672f6ef13f7e27e02af7bf79b60fd2f13f7807e078d7ef7bf53f4bf3af7927801097ef7ef7ba43f74f7e47bdfbf00f2427a800f7bf7e472f7ef13f3a27e800f7bf79260fdef13f7807e812d7ef7ae43f7bf18f7807aa02d7ef7ef7bf43f74f7c47bdfbf50f00a7bf00f7bf7e47af7ef53f18a7ef00f7bf79274fdef53f3287ef03f7ef7aa43f7bf18f30078c7807ef7ef7b05397ef7e67bdfbf64f7e07802427bf7e670f66f7bf7e07e23a27bf7bb60fd2f7bf7807e27807ef7bf53f4b77ef79278c3007ef7ef7ba43d7ef7e47bdfbf64f6c07a800a7bf7e470f7ef7bf7e07ea18a7bf7ba60fdef7bf7807ea3287ef7be43f7bf7ef7807bf7807ef7ef7bc7387ef7ee7bdfbf7ef7e07b26c07bf7ee70f66b7bf7e07ef7e07bf7bf78fdab7bf7b27ef7807ef7bf73f6b37ef7b67bf7bf00f7ef3bf7bf0e71ef781fbf7ef7ef3bf7ef01b26f7e07ef68766f7ef7ef03f7bf7e4def68f5bf7ef7bf00f7bf79b7bf6675bf7bf7bf00618f13f7bf5e12ef780d937ef7ef13f7ef2800af7e07ef7877ef2ef7ef28c2bf7e01ef7837bf3ef7bf0a62bf7807bf7e17bf7bf7bf00f18f33f7bf4e506f781f937ef7ef33f7ef21200f7e07ef78766f6ef7ef22e23f7e01ef7834bf7ef7bf00f23f7927bf7654bf7bf7bf5a02af11f7977e17ef7940057ef7ef13f7ef7807ef7e51857af7ef24f7ef7807bf7e14c57977bf2af7bf7e07bf78030c7e17bf7bf7bf48400f13f7977e12ef7909007ef7ef13f7ef7800af7e45c47a77ef24f7ef7800bf7e01e47837bf3af7bf5a40bf78078c7e17bf7bf7bf48f00f33f7b77e506f791f807ef7ef33f7ef79200f7e47e47a776f6cf7ef7aa03f7e01e47834bf7ef7bf58f03f7927ae7e54bf7bf7bf7e07ef59579b7eb7ef7bc03f7ef7ef5977e77ad7ef7ef00f7bf7ef3677e77957bf7efc0f7bf7bf2a77977e07bf7ad0157eb7bf7bf7bf7e02af51d7927e97ef7bc0057ef7ef5377e57a47ef7ef0017bf7ef24f7e57807bf7eb4817b77bf2af7977e07bf7a42007e97bf7bf7bf7e400f53f7927e96ef7bc9007ef7ef53f7e57a45af7ef5407bf7ef24f7e57800bf7eb1e07b37bf3af7b77e40bf7a47807e97bf7bf7bf7ef00f73f7b67ed66f7bdf807ef7ef73f7ed7b658f7ef7e07bf7ef6cf7ed7aa03f7eb1e07b36bf7ef7bf7ef03f7b67aa7ed6bf7b35bf36f7e77bf7bf00f7ef7adfbf1a736f7bf7ef03f7ef7eb7ef01b2af7ed66f03f7877efdef03f7bf7ed5bf26f78f7bf7bf00f7bf7bf7bf00f7e17bf7bf00618f7a1fbf7a172f7bf7ef01b26f7e87ef60060f7ef7ef03f7877ecdef60c53f7ef7bf00f7837bb7bf60653f7bb4bf24f7e57bf7bf00f18f7a9fbf5a512f7bf7ef03f26f7ea7ef41200f7ef66f03f7877eedef42e13f7ef4bf00f7837bf7bf00f13f7bf7bf0061817bf7bf5a02af7a1db37e17ef7bf7ef2800af7e87ef7807ef7ef7ef28c2af7ec1ef7807bf7ef7bf0a62977b87bf7e07bf7bf7bf00f1817bf7bf48400f7a1fb37e172f7bf7ef21200f7e87ef78060f7ef7ef22e2277ec1ef78043f7ef7bf00f2037ba7bf74443f7bf4bf24f5c57bf7bf48f00f7a9fbb7e512f7bf7ef23f00f7ea7ef79200f7ef76f23f2277ee9ef7aa03f7ef4bf00f2037bf7bf54f03f7bf7bf5a02ab7bf7bf7e07ef7b5c357eb7ef7bf7ef7807ef7ed78d7ad7ef7ef7ef7807bf7ed5cd7957bf7ef7bf7e07bf7b873c7e07bf7bf7bf4840097bf7bf7e02af7b1d307e97ef7bf7ef7800af7ec7cc7a47ef7ef7ef7800bf7ec1ec7807bf7ef7bf5a40b77b87bc7e07bf7bf7bf48f0097bf7bf7e400f7b1fb07e97af7bf7ef79200f7ec7ec7a474f7ef7ef7aa03f7ec1ec78043f7ef7bf58f0337ba7be7e443f7bf6bf6cf54d7bf7bf7ef00f7b9fba7ed5af7bf7ef7bf00f7ee7ee7b654f7ef7ef7bf03f7ee9ee7aa03f7ef6bf58f0337bf7bf7ef03f7b053f76f7e67bf7bf00f7e17bdfbf00624f7bd72f43f7e17ef7ef01b2af7ec60f43f7807efdef03f78d7ec53f66f78c7bf7bf00f7897bf7bf70f7e07bf7bf0061817bdfbf78070f7bf7ef43b6617ef7ef60060f7ef7ef43f7807efdef60c53d7ef7bf60f7807bf7bf6065397ba43f74f7e47bf7bf00f1817bdfbf50400f7bf72f43f6617ef7ef41200f7ef60f43f7807efdef42e12d7ef43f60f7807bf7bf00f1097bf7bf70e7807bf7bf5a02ab7bdfbf7e07ef7bf7ef6b86ab7ef7ef7807ef7ef7ef6bc6ad7efdef7807bf7ef7bf6ae6957bf7bf7e07bf7bf7bf70f7807bf7bf4840097bdfbf7e070f7bf7ef63a6097ef7ef78060f7ef7ef63e6247efdef78043f7ef7bf60f6007bf7bf74443d7bf43f74f7c47bf7bf48f0097bdfbf7e400f7bf7af63f6097ef7ef79200f7ef74f63f6247efdef7aa03f7ef43f60f6007bf7bf54f02d7b05397ef7e67bf7bf70f7e07bdfbf0062427bc70f7bf7e07ef7ef13b3a27ec60f7bf7807efdef13f7807ec53d7ef78c7bf7bf18f7807bf7bf7ef7e07bf7bf70e7807bdfbf78070e7bf7ef7bf7e07ef7ef73878e7ef7ef7bf7807efdef73c73c7ef7bf7ef7807bf7bf78e7387ba43d7ef7e47bf7bf70f7807bdfbf50400a7bf70f7bf7e07ef7ef53a18a7ef60f7bf7807efdef53e3287ef43f7ef7807bf7bf18f3007bc7387ef7ee7bf7bf7ef7e07bdfbf64e6c07bc70e7bf7e07ef7ef7bf7e07ee78e7bf7b87efdef7bf7807ee73c7ef7bc7bf7bf7ef780
def M (i : ℕ) : ℕ := gt tM 432 i
def tNS : ℕ := 0x840840810810040840810810802040810810040810840810800810840810810810840840800210840840810840810840800840810840840840810810040840810810840040810810040810840810810810840810010810840840810210840840010840810840800840810840040840810810040840810810042040810810040810840810810810840810010810840840810210840840010840810840840840810840840840810810040840810810842000810810040810840810810810840810010810840840800210840840810840810840800840810840840840810810800840810810840040810810840810840810810010840810810810840840810010840840010840810840840040810840040840810810800840810810042040810810840810840810010810840810810810840840010210840840010840810840840840810840040840810810840040810810042040810810840810840810010810840810810810840840010210840840810840810840040840810840840840810810840800810810840040810810840810840810810010840810010810840840810210840840010840810840840800810840040840810810840800810810042040810810840810840810010810840810010810840840810210840840010840810840840840810840840840810810840800810810842000810810840810840810810800840810010810840840810200840840810840810840840800810840840840810810800840810810842040810810800810840810810810840810800810840840810010840840800840810840840040810840800840810810800840810810842040810810800810840810810810840810800810840840010210840840800840810840840840810840800840810810840040810810842040810810840010840810810810840810810010840840010210840840810840810840040840810840840040810810840040810810842040810810840010840810810810840810810010840840810210840840810040810840040840810840840840810810800840810810842040810810800810840810810010840810810810840840810010840840810800810840840040810840840800810810800840810810842040810810800810840810010810840810810810840840010210840840810800810840840840810840840800810810840040810810842040810810840010840810010810840810810810840840010210840840810840810840040840810840840840810810840800810810842040810810840800840810810010840810810800840840810210840840810800810840840800810840840800810810840800810810842040810810840800840810010810840810810800840840810210840840810800810840840840810840840840810810840800810810842040810810840800840810810800840810810800840840810200840840810840810840840800810840800840810810840840810810842040010810840810840810810810040810800810840840810210040840800840810840840840810840800840810810840840810810842040010810840810840810810810040810810010840840810210040840810840810840840840010840840040810810840840810810842040810010840810840810810810840010810010840840810210840840810040810840840840010840840040810810840840810810842040810010840810840810810810840010810810840840810210840040810040810840840840810040800840810810840840810810842040010810800810840810810810840810800810840840810210840800800840810840840840810840800840810810840840810810842040010810840010840810810810840810810010840840810210840800810840810840840840810800840040810810840840810810842040810010840010840810810810840810810010840840810210840840810040810840840840810800840800810810840840810810842040810800800810840810810810840800810810840840810210840800810800810840840840810840840800810810840840810810842040810800840010840810810810840800810810840840810210840800810840810840840840810800840800810810840840810810842040810800840800840810810810840800810800840840810210840840810800810840840840810840840840010810840840810810802040810810840810040810800810840810810810040840810210840840810840010840840840810840840840010810840840810810802040810810840810800810800810840810810810840840800210840840810840810840800840810840840840010810840840810810802040810810840810840010800810840810810810840840800210840840810840010840840840810840840840800810840840810810840040810810840810800810810810840810810810800840810210840840810840800840800840810840840840810010840840810810842000810810840810800810810810840810810810800840800210840840810840810840800840810840840840810010840840810810842000810810840810840010810810840810810810840040800210840840810840810040840840810840840840800810840840810810840040810810840810840810810010840810810810840840810010840840810840800840840040810840840840800810840840810810840040810810840810840810810010840810810810800840810210840840810840800840840800810840840840810010840840810810842000810810840810840810810800840810810810800840810200840840810840810840840800810840840840810010840840810810842000810810840810840810810800840810810810840040810200840840810840810040840840810840840840810810840840010810842040810810840810040810810810040810810810040840810210040840810840810840840840010840840840010810840840010810842040810810840810040810810810800810810810040840810210840840810840010840840840810840840840810810840840010810842040810810840810040810810810840010810810040840810210840840810840010840840840010840840840010810840840800810842040810810840810800810810810800810810810840840810210800840810840810840840840800840840840010810840840810010842040810810840810840010810810800810810810840840810210800840810840010840840840810840840840810810840840810010842040810810840810840010810810840010810810840840810210840040810840010840840840810040840840800810840840800810842040810810840810800810810810840810810810800840810210840840810840800840840840800840840840810010840840800810842040810810840810800810810810840810810810800840810210800840810840810840840840800840840840810010840840810010842040810810840810840010810810840810810810840040810210800840810840810040840840810840840840810810840840810010842040810810840810840010810810840810810810840040810210840040810840810040840840810040840840810810840840010810842040010810840810840810810810040810810810840800810210040840810840810840840840010840840840810800840840010810842040800810840810840810810810800810810810840800810210840840810840810800840840810840840840810810840840010810842040810010840810840810810810840010810810840800810210840840810840810800840840010840840840810800840840800810842040800810840810840810810810800810810810840840810210800840810840810840840840800840840840810800840840810010842040800810840810840810810810800810810810840840810210800840810840810800840840810840840840810810840840810010842040810010840810840810810810840010810810840840810210840040810840810800840840810040840840810810840840810800842040010810840810840800810810840810810810840800810210840800810840810840840840810800840840810800840840810800842040800810840810840800810810840810810810840800810210840840810840810800840840810840840840810810840840810800842040810010840810840800810810840810810810840800810210840840810840810800840840810800840840810810840840810800842040810800840810840800810810840800810810840840810210840800810840810840840840810800
def NS (i : ℕ) : ℕ := gt tNS 432 i
def tPS : ℕ := 0x400000000000020000000000400000000000008000000000000000000000008000000000000000000000020000000000000000000000200000000000001000000000200000000000000000000000400000000000000000000000400000000000010000000000400000000000100000000000400000000000100000000000000000000000200000000000000000000000200000000000000000000000000000000000080000000000000020000000080000000000000000000000100000000000004000000000000000000000008000000000000000000000020000000000000800000000000000000000000400000000000000000000000100000000100000000000000400000000200000000000010000000000200000000000000000000000400000000000000000000000400000000000080000000000000000000000100000000000000400000000100000000000000000000000200000000000000000000000200000000000000000000000400000000000000000000000000020000000000400000000000000000000000200000000080000000000000000000000040000000000000020000000080000000000000010000000080000000000000000000000100000000000040000000000000000000000020000000000000000000000000000000000000008000000000010000000000000000000000008000000020000000000000008000000000000000000000010000000000000000000008000000000000000000000020000000000000000000000008000000000000080000000008000000000000200000000020000000000004000000000000000000000010000000000000000000000004000000000100000000000004000000000000000000000010000000000000200000000000000000000000400000000000000000000000400000000080000000000000000000000200000000000000400000000000100000000000000000000000200000000000000000000000200000000000000000000000400000000100000000000000000000000002000000000000000000000008000000000000100000000000000000000000040000000000020000000000100000000000020000000001000000000000000000000004000000000080000000000000000000000040000000000000010000000000000000000000010000000000080000000000000000000000100000000040000000000000000000000020000000000000000000000080000000000000000000000000004000000000000000000000008000000000080000000000008000000000000000000000008000000000008000000000008000000000002000000000000000000000004000000020000000000000004000000000000000000000004000000000000000000000000000000000001000000000000000000000002000000000004000000000002000000000004000000000000000000000004000000008000000000000000000000000000400000000000000000000000400000002000000000000000400000002000000000000000000000004000000000000000000000000000200000000000000000000000200000000100000000000000200000000000000000000000400000000200000000000000000000000000000400000000000000000000000400000080000000000000000000000200000000000000200000000100000000000000000000000000000200000000000000000000000200000000000000000000000400000100000000000000000400002000000000000000000000000000100000002000000000000000000000001000000000000000000020001000000000000000000000001000000000000000000000000000080000000080000000000000000000000040000000000000000010000000000000000000000020000080000000000000000000000000000100000040000000000000000000000020000000000000000000000080000000000000000010000004000000000000000000000000000008001000000000000000000008000000000000000000000008000002000000000000000000000002000000000000000000000000000004000020000000000000000004000000000000000000000004000000000000000000000008000001000000000000000000000000000002000001000000000000000002000001000000000000000000000001000000000000000000000000400000000000000000010000000000000000400000004000000000000000400000000000000000000000400000000000000000000000200000000000000000008000000000000000020000002000000000000000000000002000000000000000000000004000000000000000100000000000000000004000000000000000000400001000000000000000000000001000000000000000200000000000000000000000008000000000000000000200000000000000010000000000000000000000020000000000000000000000008000002000000000000000000400000000000000000008000000000000008000000000000000000000010000000800000000000000000000001000000000000000000200000000000000000004000000000000000200000000000000000000000400000400000000000000000400000000000000000000004000000000000000000100000000000000000000000040000000000000000000000020000000000000004000000080000000000000002000000000000000000080000000000000000000000020000000000000008000000000000000000000002000000002000000000000000100000000000000000002000000000000000000000002000000000000004000000002000000000000000000000001000000000000000080000000000000000001000000000000000000000001000000000000000200000001000000000000000200000000000000000000000000000000400000000000000000000000200000000000100000000000200000000000100000000000000000000000100000000000080000000000200000000000000000000000100000000000020000000000100000000000000000000000100000000000000000000000000000000000100000000000000000000000080000000000000100000000080000000000000000000000080000000000080000000000040000000000008000000000000000000000004000000000010000000000000000000000020000000000000000000000008000000000020000000000000400000000000000000000000100000000008000000000000000000000010000000000040000000000000000000000000000000000000200000000000000000000000080000000000080000000000000000000000200000000020000000000000200000000001000000000004000000000000000000000002000000000000000000000002000000000000000000000001000000000004000000000000040000000002000000000000000000000001000000000000000000000001000000000008000000000000000000000002000000000000020000000000100000000000000000000000040000000000000000000000100000000004000000000000100000000000000000000000000000000000080000000000000000000000020000000000000000000000080000000000100000000000080000000000100000000000000000000080000000000040000000000000000000000080000000000000020000000080000000000000000000000040000000000000008000000040000000000008000000000000000000000004000000000000010000000000000000000000020000000000000000000000000000000020000000000000080000000000000000000000040000000000008000000000000000000000010000000020000000000000004000000001000000000004000000000000000000000002000000000000000000000002000000000000000000000001000000000000002000000000040000000002000000000000000000000001000000000000000000000001000000000000008000000000000000000000000000000000020000000000040000000000000000000000020000000000000000000000080000000000004000000000080000000000000000000000008000000020000000000000008000000000000000000000004000000000002000000000000000000000004000000000001000000000004000000001000000000000004000000000000000000000002000000000000000000000002000000000000000000000000000000000002000000000020000000000002000000000000000000000001000000000000000000000001000000000002000000000000000000000001000000000001000000000001000000000001000000000000000000000001000000000000000000000001
def PS (i : ℕ) : ℕ := gt tPS 432 i
def twd : ℕ := 0x39db5cc0c2f9e68e202e964840b2ba607de01d71b4903c069758d01961550c2c020614203beb9e00df6c70b6c035beeac0d33caaa680134912481c040d30600f38b2851000c2040039db5cc0edd71b03adf4697580e326585540279a38890c02061420259211c404081f78003beb9e00c70b6c8e002fbab8a17c0aa9a1e01d4d244071a65034c01b60f38b2800c2040036d73b2ba40edd71b037d2da97580ca85540279932404903c818502591138710081f78003ae78d33c80c709e302fba6962840aa9a1e01d4d244069959534c01850b2802481c3081036d70becac0ef871b658037c6d5c0ca855402799324040f30b18502438a1008e281f0c003ae77db4cc0c709e302e964840b6caa981e01d6d244f38069758d01850b280207144081035beeac0efae1c699037c6d5c0d32aa85950269534491c040d30602438a1008a17c3040
def wd (i : ℕ) : ℕ := gt twd 6 i
def cs : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(36, 34, 19, 2, 15), (10, 7, 29, 6, 25)]

set_option maxRecDepth 100000 in
lemma c_word : allR (2 ^ 9) (fun m => !(valid 9 m) || (List.range 60).any (fun i => Nat.beq (WT i) m))
      = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c_uv : allR 60 (fun i => allR (2 * 9) (fun t =>
      (tb (U i) t == (bt 9 (WT i) t && bt 9 (WT i) (t + 1))) &&
      (tb (V i) t == (!(bt 9 (WT i) t) && !(bt 9 (WT i) (t + 1)))))) = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c_G : Nat.blt tG (2 ^ 432) = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c_FB : Nat.blt tFB (2 ^ 432) = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c_blk : allR 432 (fun g => !(tb tG g) || (Nat.blt (lo tG g) g &&
      (Nat.blt (2 * (tFB % 2 ^ lo tG g)) (2 ^ lo tG g) &&
        Nat.beq (tFB / 2 ^ lo tG g % 2 ^ (g - lo tG g + 1)) (2 ^ (g - lo tG g) - 1)))) = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c_pos : allR 432 (fun p => !(tb tFB p) || (Nat.blt (wd p) 60 && tb (PS (wd p)) p)) = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c_sub : allR 60 (fun i => Nat.beq (Nat.land (PS i) tFB) (PS i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c_dis : allR 60 (fun i => allR 60 (fun j => Nat.beq i j ||
      Nat.beq (Nat.land (PS i) (PS j)) 0)) = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c_M : allR 60 (fun i => allR 60 (fun j => Nat.beq (Nat.land (U i) (V j)) 0 ||
      Nat.beq (Nat.land (PS j) (M i)) (PS j))) = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c_mem : allR 432 (fun g => !(tb tG g) || allR 60 (fun i => tb (NS i) g ||
      !(Nat.beq (PS i % 2 ^ g / 2 ^ lo tG g) 0))) = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c_clq : allR 432 (fun g => !(tb tG g) || allR (g - lo tG g) (fun a => allR (g - lo tG g) (fun b =>
      Nat.beq (Nat.land (U (wd (lo tG g + a))) (V (wd (lo tG g + b)))) 0))) = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c_q : allR 60 (fun i => pc (6 - 1) (Nat.xor tG (Nat.land tG (NS i))) (fun _ => false)) = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c_cnt : Nat.ble (Nat.count (fun g => tb tG g = true) 432) (0 + 12 * 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c_core : cs.all (fun c => core5 9 U V c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 &&
      decide ([c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2].Nodup)) = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c_run : run tFB tG tLO 60 M NS PS wd (cores5 cs) 18 tFB tG 0 0 = true := by decide +kernel

end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H1

open OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H1 in
theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1.H1 := by
  intro d b bd rev tri anti isl fit gr _ _
  refine engine (K := 9) (N := 12) (P := 432) (L := 60) (q := 6) (β := 0) (f := 18)
    (FB := tFB) (G := tG) (LO := tLO) WT U V M NS PS wd cs (by norm_num)
    c_word c_uv c_G c_FB c_blk c_pos c_sub c_dis c_M c_mem c_clq c_q c_cnt c_core c_run
    d b bd rev ?_ anti isl fit gr
  intro x y z h1 h2 h3
  exact decide_eq_true (tri x y z h1 h2 h3)
