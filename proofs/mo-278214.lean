import OMAStatements.S_mo_278214

/-!
All functions in this proof are functions on ordinals.  The main step is `Rl.ker`: the kernel of a primitive recursive relation H,
the set of the q such that no v < q with H(q, v) belongs to it, is primitive recursive.  It is decided by a depth-first search.  The stack
q0 > q1 > ... > qk of the search is stored as one ordinal, the sum of the powers 3^qi, and the search always increases this ordinal,
also at limit times, where the supremum is the correct state.  The evaluation of terms, with all values bounded by an ordinal z, is
then written as such a kernel, and z is the witness of the normal form.
-/

namespace OMA.P_mo_278214

open OMA.S_mo_278214 Set Order

abbrev Or : Type 1 := Ordinal.{0}

/-! ### Recursion -/

lemma recF_eq (G : Or → Or → Or) (z : Or) : recF G z = G (⨆ u : Iio z, recF G u.1) z := by
  conv_lhs => rw [recF]

lemma le_sup {z w : Or} (f : Or → Or) (h : w < z) : f w ≤ ⨆ u : Iio z, f u.1 :=
  Ordinal.le_iSup (fun u : Iio z => f u.1) ⟨w, h⟩

lemma sup_le {z a : Or} {f : Or → Or} (h : ∀ w < z, f w ≤ a) : ⨆ u : Iio z, f u.1 ≤ a :=
  Ordinal.iSup_le fun u => h u.1 u.2

lemma lt_sup {z a : Or} {f : Or → Or} : a < ⨆ u : Iio z, f u.1 ↔ ∃ w < z, a < f w := by
  rw [Ordinal.lt_iSup_iff]
  exact ⟨fun ⟨u, h⟩ => ⟨u.1, u.2, h⟩, fun ⟨w, hw, h⟩ => ⟨⟨w, hw⟩, h⟩⟩

lemma sup_congr {z : Or} {f g : Or → Or} (h : ∀ w < z, f w = g w) : ⨆ u : Iio z, f u.1 = ⨆ u : Iio z, g u.1 :=
  iSup_congr fun u => h u.1 u.2

lemma sup_id_succ (z : Or) : ⨆ w : Iio (z + 1), w.1 = z :=
  le_antisymm (sup_le (f := fun w => w) fun _ hw => lt_add_one_iff.1 hw) (le_sup (fun w => w) (lt_add_one z))

lemma sup_id_lim {z : Or} (hz : IsSuccLimit z) : ⨆ w : Iio z, w.1 = z := by
  refine le_antisymm (sup_le (f := fun w => w) fun _ hw => hw.le) (le_of_forall_lt fun w hw => ?_)
  exact (lt_succ w).trans_le (le_sup (fun w => w) (hz.succ_lt hw))

open Classical in
/-- Iteration of a function B with s ≤ B s, continuous at limits. -/
noncomputable def tr (A : Or) (B : Or → Or) (z : Or) : Or :=
  recF (fun s u => if 0 < u then (if (⨆ w : Iio u, w.1) < u then B s else s) else A) z

section Tr
variable {A : Or} {B : Or → Or}

lemma tr_zero : tr A B 0 = A := by
  rw [tr, recF_eq]; simp

lemma tr_mono (hB : ∀ s, s ≤ B s) {w z : Or} (h : w ≤ z) : tr A B w ≤ tr A B z := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  have h0 : 0 < z := lt_of_le_of_lt (zero_le) h
  have h1 : tr A B w ≤ ⨆ u : Iio z, tr A B u.1 := le_sup (tr A B) h
  rw [tr, tr, recF_eq _ z, if_pos h0]
  split_ifs
  · exact h1.trans (hB _)
  · exact h1

lemma tr_succ (hB : ∀ s, s ≤ B s) (z : Or) : tr A B (z + 1) = B (tr A B z) := by
  have h1 : ⨆ u : Iio (z + 1), tr A B u.1 = tr A B z :=
    le_antisymm (sup_le fun w hw => tr_mono hB (lt_add_one_iff.1 hw)) (le_sup (tr A B) (lt_add_one z))
  have h0 : (0 : Or) < z + 1 := lt_of_le_of_lt (zero_le) (lt_add_one z)
  have h2 : (⨆ w : Iio (z + 1), w.1) < z + 1 := by rw [sup_id_succ]; exact lt_add_one z
  rw [← h1]
  conv_lhs => rw [tr, recF_eq, if_pos h0, if_pos h2]
  rfl

lemma tr_lim {z : Or} (hz : IsSuccLimit z) : tr A B z = ⨆ u : Iio z, tr A B u.1 := by
  have h0 : (0 : Or) < z := hz.bot_lt
  have h2 : ¬ (⨆ w : Iio z, w.1) < z := by rw [sup_id_lim hz]; exact lt_irrefl z
  conv_lhs => rw [tr, recF_eq, if_pos h0, if_neg h2]
  rfl

end Tr

lemma ind (p : Or → Prop) (z : Or) (h0 : p 0) (hs : ∀ z, p z → p (z + 1)) (hl : ∀ z, IsSuccLimit z → (∀ w < z, p w) → p z) :
    p z := Ordinal.limitRecOn z h0 hs hl

lemma add_tr (a z : Or) : tr a (fun s => s + 1) z = a + z := by
  have hB : ∀ s : Or, s ≤ s + 1 := fun s => (lt_add_one s).le
  refine ind (fun z => tr a (fun s => s + 1) z = a + z) z ?_ ?_ ?_
  · rw [tr_zero, add_zero]
  · intro z ih; rw [tr_succ hB, ih, add_assoc]
  · intro z hz ih
    rw [tr_lim hz, (Ordinal.isNormal_add_right a).apply_of_isSuccLimit hz]
    exact sup_congr ih

lemma mul_tr (a z : Or) : tr 0 (fun s => s + a) z = a * z := by
  have hB : ∀ s : Or, s ≤ s + a := fun s => le_self_add
  refine ind (fun z => tr 0 (fun s => s + a) z = a * z) z ?_ ?_ ?_
  · rw [tr_zero, mul_zero]
  · intro z ih; rw [tr_succ hB, ih, mul_add_one]
  · intro z hz ih
    rw [tr_lim hz]
    rcases eq_or_ne a 0 with rfl | ha
    · rw [zero_mul]
      refine le_antisymm (sup_le fun w hw => ?_) (zero_le)
      rw [ih w hw, zero_mul]
    · rw [(Ordinal.isNormal_mul_right (pos_iff_ne_zero.2 ha)).apply_of_isSuccLimit hz]
      exact sup_congr ih

lemma pow_tr {a : Or} (ha : 1 < a) (z : Or) : tr 1 (fun s => s * a) z = a ^ z := by
  have hB : ∀ s : Or, s ≤ s * a := fun s => by
    calc s = s * 1 := (mul_one s).symm
      _ ≤ s * a := mul_le_mul' le_rfl ha.le
  refine ind (fun z => tr 1 (fun s => s * a) z = a ^ z) z ?_ ?_ ?_
  · rw [tr_zero, Ordinal.opow_zero]
  · intro z ih; rw [tr_succ hB, ih, Ordinal.opow_add_one]
  · intro z hz ih
    rw [tr_lim hz, (Ordinal.isNormal_opow ha).apply_of_isSuccLimit hz]
    exact sup_congr ih

/-! ### Functions given by terms -/

/-- f is the value of a term. -/
def Pr (f : (ℕ → Or) → Or) : Prop := ∃ t, ∀ v, eval t v = f v

lemma Pr.congr {f g : (ℕ → Or) → Or} (h : Pr f) (h' : ∀ v, f v = g v) : Pr g := by
  obtain ⟨t, ht⟩ := h; exact ⟨t, fun v => (ht v).trans (h' v)⟩

lemma Pr.shift {f : (ℕ → Or) → Or} (h : Pr f) : Pr fun v => f fun n => v (n + 1) := by
  obtain ⟨t, ht⟩ := h; exact ⟨.sh t, fun v => ht _⟩

lemma pv (n : ℕ) : Pr fun v => v n := by
  induction n with
  | zero => exact ⟨.vz, fun _ => rfl⟩
  | succ n ih => exact ih.shift

lemma Pr.zero : Pr fun _ => 0 := ⟨.zero, fun _ => rfl⟩

lemma Pr.succ {f : (ℕ → Or) → Or} (h : Pr f) : Pr fun v => f v + 1 := by
  obtain ⟨t, ht⟩ := h; exact ⟨.succ t, fun v => by rw [eval, ht]⟩

open Classical in
lemma Pr.cas {a b c d : (ℕ → Or) → Or} (ha : Pr a) (hb : Pr b) (hc : Pr c) (hd : Pr d) :
    Pr fun v => if c v < d v then a v else b v := by
  obtain ⟨a', ha⟩ := ha
  obtain ⟨b', hb⟩ := hb
  obtain ⟨c', hc⟩ := hc
  obtain ⟨d', hd⟩ := hd
  exact ⟨.cas a' b' c' d', fun v => by rw [eval, ha, hb, hc, hd]⟩

lemma Pr.prec {g z : (ℕ → Or) → Or} (hg : Pr g) (hz : Pr z) :
    Pr fun v => recF (fun s u => g (cons s (cons u v))) (z v) := by
  obtain ⟨g', hg⟩ := hg
  obtain ⟨z', hz⟩ := hz
  exact ⟨.prec g' z', fun v => by rw [eval, hz]; simp only [hg]⟩

/-- Substitution. -/
lemma Pr.sub {f : (ℕ → Or) → Or} (h : Pr f) : ∀ {g : ℕ → (ℕ → Or) → Or}, (∀ n, Pr (g n)) → Pr fun v => f fun n => g n v := by
  obtain ⟨t, ht⟩ := h
  suffices key : ∀ g : ℕ → (ℕ → Or) → Or, (∀ n, Pr (g n)) → Pr fun v => eval t fun n => g n v by
    intro g hg
    exact (key g hg).congr fun v => ht _
  clear ht
  induction t with
  | vz => intro g hg; exact hg 0
  | sh t ih => intro g hg; exact ih (fun n => g (n + 1)) fun n => hg _
  | zero => intro g _; exact Pr.zero
  | succ t ih => intro g hg; exact (ih g hg).succ
  | cas a b c d ha hb hc hd => intro g hg; exact (ha g hg).cas (hb g hg) (hc g hg) (hd g hg)
  | prec s z hs hz =>
    intro g hg
    have h1 := hs (fun n => match n with
      | 0 => fun w => w 0
      | 1 => fun w => w 1
      | n + 2 => fun w => g n fun k => w (k + 2)) (fun n => match n with
      | 0 => pv 0
      | 1 => pv 1
      | n + 2 => (hg n).shift.shift)
    refine (h1.prec (hz g hg)).congr fun v => ?_
    show recF _ _ = recF _ _
    congr 1
    funext s' u
    congr 1
    funext n
    rcases n with _ | _ | n <;> rfl

lemma Pr.ren {f : (ℕ → Or) → Or} (h : Pr f) (s : ℕ → ℕ) : Pr fun v => f fun n => v (s n) := h.sub fun n => pv (s n)

lemma Pr.one : Pr fun _ => 1 := Pr.zero.succ.congr fun _ => zero_add 1
lemma Pr.two : Pr fun _ => 2 := Pr.one.succ.congr fun _ => one_add_one_eq_two
lemma Pr.three : Pr fun _ => 3 := Pr.two.succ.congr fun _ => two_add_one_eq_three
lemma Pr.nat (n : ℕ) : Pr fun _ => (n : Or) := by
  induction n with
  | zero => exact Pr.zero.congr fun _ => Nat.cast_zero.symm
  | succ n ih => exact ih.succ.congr fun _ => (Nat.cast_succ n).symm

open Classical in
/-- The supremum of the values below a bound. -/
lemma Pr.sup {h b : (ℕ → Or) → Or} (hh : Pr h) (hb : Pr b) : Pr fun v => ⨆ u : Iio (b v), h (cons u.1 v) := by
  have h1 : Pr fun w => if w 1 < b (fun n => w (n + 2)) then h (cons (w 1) fun n => w (n + 2)) else w 0 := by
    refine Pr.cas ?_ (pv 0) (pv 1) hb.shift.shift
    refine (hh.ren fun n => match n with | 0 => 1 | n + 1 => n + 2).congr fun w => ?_
    congr 1
    funext n
    cases n <;> rfl
  refine (h1.prec hb).congr fun v => ?_
  show recF (fun s u => if u < b v then h (cons u v) else s) (b v) = _
  rw [recF_eq]
  simp only [lt_irrefl, if_false]
  refine sup_congr (f := recF (fun s u => if u < b v then h (cons u v) else s)) (g := fun u => h (cons u v)) fun w hw => ?_
  rw [recF_eq, if_pos hw]

open Classical in
lemma Pr.tr {A z : (ℕ → Or) → Or} {B : Or → (ℕ → Or) → Or} (hA : Pr A) (hB : Pr fun w => B (w 0) fun n => w (n + 1)) (hz : Pr z) :
    Pr fun v => tr (A v) (fun s => B s v) (z v) := by
  have h0 : Pr fun w => ⨆ u : Iio (w 1), (cons u.1 w) 0 := (pv 0).sup (pv 1)
  have hB' : Pr fun w => B (w 0) fun n => w (n + 2) :=
    (hB.ren fun n => match n with | 0 => 0 | n + 1 => n + 2).congr fun w => rfl
  exact ((((hB'.cas (pv 0) h0 (pv 1)).cas hA.shift.shift Pr.zero (pv 1))).prec hz)

lemma Pr.add {a b : (ℕ → Or) → Or} (ha : Pr a) (hb : Pr b) : Pr fun v => a v + b v :=
  (Pr.tr (B := fun s _ => s + 1) ha (pv 0).succ hb).congr fun v => add_tr _ _

lemma Pr.mul {a b : (ℕ → Or) → Or} (ha : Pr a) (hb : Pr b) : Pr fun v => a v * b v :=
  (Pr.tr (B := fun s v => s + a v) Pr.zero ((pv 0).add ha.shift) hb).congr fun v => mul_tr _ _

lemma one_lt_two' : (1 : Or) < 2 := by exact_mod_cast (by norm_num : (1 : ℕ) < 2)
lemma one_lt_three' : (1 : Or) < 3 := by exact_mod_cast (by norm_num : (1 : ℕ) < 3)
lemma two_lt_three' : (2 : Or) < 3 := by exact_mod_cast (by norm_num : (2 : ℕ) < 3)
lemma zero_lt_two' : (0 : Or) < 2 := zero_lt_one.trans one_lt_two'

lemma Pr.pow2 {b : (ℕ → Or) → Or} (hb : Pr b) : Pr fun v => (2 : Or) ^ b v :=
  (Pr.tr (B := fun s _ => s * 2) Pr.one ((pv 0).mul Pr.two) hb).congr fun v => pow_tr one_lt_two' _

lemma Pr.pow3 {b : (ℕ → Or) → Or} (hb : Pr b) : Pr fun v => (3 : Or) ^ b v :=
  (Pr.tr (B := fun s _ => s * 3) Pr.one ((pv 0).mul Pr.three) hb).congr fun v => pow_tr one_lt_three' _

/-! ### Relations -/

open Classical in
/-- The characteristic function of p is given by a term. -/
def Rl (p : (ℕ → Or) → Prop) : Prop := Pr fun v => if p v then 1 else 0

lemma Rl.congr {p q : (ℕ → Or) → Prop} (h : Rl p) (h' : ∀ v, p v ↔ q v) : Rl q := by
  obtain rfl : p = q := funext fun v => propext (h' v)
  exact h

lemma Rl.sub {p : (ℕ → Or) → Prop} (h : Rl p) {g : ℕ → (ℕ → Or) → Or} (hg : ∀ n, Pr (g n)) : Rl fun v => p fun n => g n v :=
  Pr.sub h hg

lemma Rl.ren {p : (ℕ → Or) → Prop} (h : Rl p) (s : ℕ → ℕ) : Rl fun v => p fun n => v (s n) := Pr.ren h s

lemma Rl.lt {a b : (ℕ → Or) → Or} (ha : Pr a) (hb : Pr b) : Rl fun v => a v < b v :=
  (Pr.one.cas Pr.zero ha hb).congr fun v => by by_cases h : a v < b v <;> simp [h]

open Classical in
lemma Pr.ite {a b : (ℕ → Or) → Or} {p : (ℕ → Or) → Prop} (ha : Pr a) (hb : Pr b) (hp : Rl p) :
    Pr fun v => if p v then a v else b v := by
  refine (ha.cas hb Pr.zero hp).congr fun v => ?_
  by_cases h : p v <;> simp [h]

lemma Rl.not {p : (ℕ → Or) → Prop} (h : Rl p) : Rl fun v => ¬ p v :=
  (Pr.zero.ite Pr.one h).congr fun v => by by_cases h : p v <;> simp [h]

lemma Rl.and {p q : (ℕ → Or) → Prop} (h : Rl p) (h' : Rl q) : Rl fun v => p v ∧ q v :=
  (Pr.ite h' Pr.zero h).congr fun v => by by_cases h : p v <;> by_cases h2 : q v <;> simp [h, h2]

lemma Rl.or {p q : (ℕ → Or) → Prop} (h : Rl p) (h' : Rl q) : Rl fun v => p v ∨ q v :=
  (h.not.and h'.not).not.congr fun v => by tauto

lemma Rl.imp {p q : (ℕ → Or) → Prop} (h : Rl p) (h' : Rl q) : Rl fun v => p v → q v :=
  (h.not.or h').congr fun v => by tauto

lemma Rl.eq {a b : (ℕ → Or) → Or} (ha : Pr a) (hb : Pr b) : Rl fun v => a v = b v :=
  ((Rl.lt ha hb).not.and (Rl.lt hb ha).not).congr fun v =>
    ⟨fun h => le_antisymm (not_lt.1 h.2) (not_lt.1 h.1), fun h => by rw [h]; exact ⟨lt_irrefl _, lt_irrefl _⟩⟩

lemma Rl.ex {p : (ℕ → Or) → Prop} {b : (ℕ → Or) → Or} (hp : Rl p) (hb : Pr b) : Rl fun v => ∃ u < b v, p (cons u v) := by
  classical
  refine (Rl.lt Pr.zero (Pr.sup hp hb)).congr fun v => ?_
  rw [lt_sup (f := fun u => if p (cons u v) then 1 else 0)]
  refine exists_congr fun u => and_congr_right fun _ => ?_
  by_cases h : p (cons u v) <;> simp [h]

lemma Rl.all {p : (ℕ → Or) → Prop} {b : (ℕ → Or) → Or} (hp : Rl p) (hb : Pr b) : Rl fun v => ∀ u < b v, p (cons u v) :=
  (hp.not.ex hb).not.congr fun v => by push Not; rfl

/-! ### Base 3 -/

/-- The ordinal with last digits d at r and 0 below r, and higher digits m. -/
noncomputable def st (r m d : Or) : Or := 3 ^ (r + 1) * m + 3 ^ r * d

lemma Pr.st {r m d : (ℕ → Or) → Or} (hr : Pr r) (hm : Pr m) (hd : Pr d) : Pr fun v => st (r v) (m v) (d v) :=
  (hr.succ.pow3.mul hm).add (hr.pow3.mul hd)

lemma p3 (r : Or) : (0 : Or) < 3 ^ r := Ordinal.opow_pos r (zero_lt_one.trans one_lt_three')

lemma le_mul_l {a : Or} (m : Or) (ha : 0 < a) : m ≤ a * m := by
  calc m = 1 * m := (one_mul m).symm
    _ ≤ a * m := mul_le_mul' (Order.one_le_iff_pos.2 ha) le_rfl

lemma le_mul_r {d : Or} (a : Or) (hd : 0 < d) : a ≤ a * d := by
  calc a = a * 1 := (mul_one a).symm
    _ ≤ a * d := mul_le_mul' le_rfl (Order.one_le_iff_pos.2 hd)

lemma le_add_l' (a b : Or) : b ≤ a + b := le_add_self

lemma mul_inj {a b c : Or} (ha : 0 < a) (h : a * b = a * c) : b = c := (Ordinal.isNormal_mul_right ha).strictMono.injective h

lemma mul_lt {a b c : Or} (ha : 0 < a) (h : b < c) : a * b < a * c := (Ordinal.isNormal_mul_right ha).strictMono h

lemma st_pos {r m d : Or} (hd : 0 < d) : 0 < st r m d :=
  (p3 r).trans_le ((le_mul_r _ hd).trans (le_add_l' _ _))

lemma r_le_st {r m d : Or} (hd : 0 < d) : r ≤ st r m d :=
  (Ordinal.right_le_opow r one_lt_three').trans ((le_mul_r _ hd).trans (le_add_l' _ _))

lemma m_le_st {r m d : Or} : m ≤ st r m d := (le_mul_l m (p3 _)).trans le_self_add

lemma digit_lt {r d : Or} (hd : d < 3) : 3 ^ r * d < 3 ^ (r + 1) := by
  rw [Ordinal.opow_add_one]; exact mul_lt (p3 r) hd

lemma st_mul {ν r : Or} (h : ν < r) (m d : Or) : ∃ k, 3 ^ (ν + 1) * k = st r m d := by
  obtain ⟨k, rfl⟩ : ∃ k, r = ν + 1 + k := ⟨r - (ν + 1), (Ordinal.add_sub_cancel_of_le (Order.add_one_le_of_lt h)).symm⟩
  refine ⟨3 ^ (k + 1) * m + 3 ^ k * d, ?_⟩
  rw [st, mul_add, ← mul_assoc, ← mul_assoc, ← Ordinal.opow_add, ← Ordinal.opow_add, ← add_assoc]

lemma st_ne {r s m n d e : Or} (hd : 0 < d) (hd3 : d < 3) (h : r < s) : st r m d ≠ st s n e := by
  intro h1
  obtain ⟨k, hk⟩ := st_mul h n e
  have h2 : st r m d % 3 ^ (r + 1) = 3 ^ r * d := by
    rw [st, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt (digit_lt hd3)]
  rw [h1, ← hk, Ordinal.mul_mod] at h2
  exact ((p3 r).trans_le (le_mul_r _ hd)).ne h2

lemma st_inj {r s m n d e : Or} (hd : 0 < d) (hd3 : d < 3) (he : 0 < e) (he3 : e < 3) (h : st r m d = st s n e) :
    r = s ∧ m = n ∧ d = e := by
  rcases lt_trichotomy r s with h1 | rfl | h1
  · exact absurd h (st_ne hd hd3 h1)
  · have h2 : ∀ {m d : Or}, d < 3 → st r m d % 3 ^ (r + 1) = 3 ^ r * d ∧ st r m d / 3 ^ (r + 1) = m := by
      intro m d hd
      rw [st, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt (digit_lt hd), Ordinal.mul_add_div _ (p3 _).ne',
        Ordinal.div_eq_zero_of_lt (digit_lt hd), add_zero]
      exact ⟨rfl, rfl⟩
    have h3 := h2 (m := m) hd3
    have h4 := h2 (m := n) he3
    rw [h] at h3
    exact ⟨rfl, h3.2.symm.trans h4.2, mul_inj (p3 r) (h3.1.symm.trans h4.1)⟩
  · exact absurd h.symm (st_ne he he3 h1)

/-! ### The search -/

section Search
variable (H : Or → Or → Prop)

/-- One step of the search. -/
def RR (c y : Or) : Prop :=
  ∃ r < c + 1, ∃ m < c + 1,
    (c = st r m 1 ∧ ((m = 0 ∧ y = c + 1) ∨ ∃ q < c + 1, ∃ n < c + 1, 3 ^ (r + 1) * m = st q n 1 ∧
      ((H q r ∧ y = c + 1) ∨ (¬ H q r ∧ y = 3 ^ (r + 1) * m + 3 ^ (r + 1))))) ∨
    (c = st r m 2 ∧ ((m = 0 ∧ y = c) ∨ ∃ q < c + 1, ∃ n < c + 1, 3 ^ (r + 1) * m = st q n 1 ∧
      ((n = 0 ∧ y = c) ∨ (¬ n = 0 ∧ y = 3 ^ (q + 1) * n + 3 ^ (q + 1)))))

open Classical in
noncomputable def Nx (c : Or) : Or := max c (⨆ y : Iio (c + c * 3 + 2), if RR H c y.1 then y.1 else 0)

/-- The state of the search at the time t. -/
noncomputable def It (c t : Or) : Or := tr c (Nx H) t

/-- The kernel of the relation H. -/
def Ker (q : Or) : Prop := ∀ v, ∀ _ : v < q, H q v → ¬ Ker v
termination_by q

variable {H}

lemma ker_eq (q : Or) : Ker H q ↔ ∀ v < q, H q v → ¬ Ker H v := by
  rw [Ker]

lemma RR_uniq {c y y' : Or} (h : RR H c y) (h' : RR H c y') : y = y' := by
  have h12 : (1 : Or) ≠ 2 := one_lt_two'.ne
  have z1 : (0 : Or) < 1 := zero_lt_one
  have h0 : ∀ {r q n : Or}, ¬ (3 : Or) ^ (r + 1) * 0 = st q n 1 := fun h => by
    rw [mul_zero] at h; exact (st_pos z1).ne h
  obtain ⟨r, _, m, _, h⟩ := h
  obtain ⟨r', _, m', _, h'⟩ := h'
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rcases h' with ⟨e, h'⟩ | ⟨e, h'⟩
  · obtain ⟨rfl, rfl, _⟩ := st_inj z1 one_lt_three' z1 one_lt_three' e
    rcases h with ⟨rfl, h⟩ | ⟨q, _, n, _, h1, h⟩ <;> rcases h' with ⟨hm, h'⟩ | ⟨q', _, n', _, h1', h'⟩
    · rw [h, h']
    · exact absurd h1' h0
    · subst hm; exact absurd h1 h0
    · obtain ⟨rfl, rfl, _⟩ := st_inj z1 one_lt_three' z1 one_lt_three' (h1.symm.trans h1')
      rcases h with ⟨h2, h⟩ | ⟨h2, h⟩ <;> rcases h' with ⟨h2', h'⟩ | ⟨h2', h'⟩
      · rw [h, h']
      · exact absurd h2 h2'
      · exact absurd h2' h2
      · rw [h, h']
  · exact absurd (st_inj z1 one_lt_three' zero_lt_two' two_lt_three' e).2.2 h12
  · exact absurd (st_inj zero_lt_two' two_lt_three' z1 one_lt_three' e).2.2 h12.symm
  · obtain ⟨rfl, rfl, _⟩ := st_inj zero_lt_two' two_lt_three' zero_lt_two' two_lt_three' e
    rcases h with ⟨rfl, h⟩ | ⟨q, _, n, _, h1, h⟩ <;> rcases h' with ⟨hm, h'⟩ | ⟨q', _, n', _, h1', h'⟩
    · rw [h, h']
    · exact absurd h1' h0
    · subst hm; exact absurd h1 h0
    · obtain ⟨rfl, rfl, _⟩ := st_inj z1 one_lt_three' z1 one_lt_three' (h1.symm.trans h1')
      rcases h with ⟨h2, h⟩ | ⟨h2, h⟩ <;> rcases h' with ⟨h2', h'⟩ | ⟨h2', h'⟩
      · rw [h, h']
      · exact absurd h2 h2'
      · exact absurd h2' h2
      · rw [h, h']

lemma nx_eq {c y : Or} (h : RR H c y) (h1 : c ≤ y) (h2 : y < c + c * 3 + 2) : Nx H c = y := by
  classical
  have h3 : ⨆ y : Iio (c + c * 3 + 2), (if RR H c y.1 then y.1 else 0) = y := by
    refine le_antisymm (sup_le (f := fun y => if RR H c y then y else 0) fun w _ => ?_) ?_
    · by_cases h4 : RR H c w
      · simp only [h4, if_true]; exact (RR_uniq h4 h).le
      · simp only [h4, if_false]; exact zero_le
    · have h5 := le_sup (fun y => if RR H c y then y else 0) h2
      simp only [h, if_true] at h5
      exact h5
  rw [Nx, h3, max_eq_right h1]

lemma nx_ge (c : Or) : c ≤ Nx H c := le_max_left _ _

lemma bd1 (c : Or) : c + 1 < c + c * 3 + 2 :=
  (add_le_add (le_self_add : c ≤ c + c * 3) le_rfl).trans_lt ((Ordinal.isNormal_add_right _).strictMono one_lt_two')

lemma bd2 {c y : Or} (h : y ≤ c + c * 3) : y < c + c * 3 + 2 :=
  h.trans_lt (lt_add_of_pos_right _ zero_lt_two')

lemma lt1 {a c : Or} (h : a ≤ c) : a < c + 1 := lt_add_one_iff.2 h

lemma nx_down {r m : Or} (h : m = 0 ∨ ∃ q n, 3 ^ (r + 1) * m = st q n 1 ∧ H q r) : Nx H (st r m 1) = st r m 1 + 1 := by
  have z1 : (0 : Or) < 1 := zero_lt_one
  refine nx_eq ⟨r, lt1 (r_le_st z1), m, lt1 m_le_st, Or.inl ⟨rfl, ?_⟩⟩ (lt_add_one _).le (bd1 _)
  rcases h with h | ⟨q, n, h1, h2⟩
  · exact Or.inl ⟨h, rfl⟩
  · have h3 : 3 ^ (r + 1) * m ≤ st r m 1 := le_self_add
    rw [h1] at h3
    exact Or.inr ⟨q, lt1 ((r_le_st z1).trans h3), n, lt1 (m_le_st.trans h3), h1, Or.inl ⟨h2, rfl⟩⟩

lemma nx_skip {r m q n : Or} (h1 : 3 ^ (r + 1) * m = st q n 1) (h2 : ¬ H q r) :
    Nx H (st r m 1) = 3 ^ (r + 1) * m + 3 ^ (r + 1) := by
  have z1 : (0 : Or) < 1 := zero_lt_one
  have h3 : 3 ^ (r + 1) * m ≤ st r m 1 := le_self_add
  have h4 := h3
  rw [h1] at h3
  refine nx_eq ⟨r, lt1 (r_le_st z1), m, lt1 m_le_st, Or.inl ⟨rfl, Or.inr ⟨q, lt1 ((r_le_st z1).trans h3), n,
    lt1 (m_le_st.trans h3), h1, Or.inr ⟨h2, rfl⟩⟩⟩⟩ (add_le_add le_rfl (digit_lt one_lt_three').le) (bd2 ?_)
  refine add_le_add h4 ?_
  rw [Ordinal.opow_add_one]
  refine mul_le_mul' ?_ le_rfl
  rw [st, mul_one]; exact le_add_l' _ _

lemma two_digits {ν r : Or} (h : ν < r) : (3 : Or) ^ r * 1 + 3 ^ ν * 2 ≤ 3 ^ (r + 1) := by
  have h1 : (3 : Or) ^ ν * 2 ≤ 3 ^ r :=
    (digit_lt two_lt_three').le.trans (Ordinal.opow_le_opow_right (zero_lt_one.trans one_lt_three') (Order.add_one_le_of_lt h))
  calc (3 : Or) ^ r * 1 + 3 ^ ν * 2 ≤ 3 ^ r * 1 + 3 ^ r * 1 := add_le_add le_rfl (by rw [mul_one]; exact h1)
    _ = 3 ^ r * 2 := by rw [← mul_add, one_add_one_eq_two]
    _ ≤ 3 ^ (r + 1) := (digit_lt two_lt_three').le

lemma nx_up {r m q n : Or} (hr : r < q) (h1 : 3 ^ (r + 1) * m = st q n 1) (h2 : n ≠ 0) :
    Nx H (st r m 2) = 3 ^ (q + 1) * n + 3 ^ (q + 1) := by
  have z1 : (0 : Or) < 1 := zero_lt_one
  have h3 : 3 ^ (r + 1) * m ≤ st r m 2 := le_self_add
  have h4 := h3
  rw [h1] at h3
  refine nx_eq ⟨r, lt1 (r_le_st zero_lt_two'), m, lt1 m_le_st, Or.inr ⟨rfl, Or.inr ⟨q, lt1 ((r_le_st z1).trans h3), n,
    lt1 (m_le_st.trans h3), h1, Or.inr ⟨h2, rfl⟩⟩⟩⟩ ?_ (bd2 ?_)
  · rw [st, h1, st, add_assoc]
    exact add_le_add le_rfl (two_digits hr)
  · refine add_le_add ((le_self_add : _ ≤ st q n 1).trans h3) ?_
    rw [Ordinal.opow_add_one]
    refine mul_le_mul' (le_trans ?_ h3) le_rfl
    rw [st, mul_one]; exact le_add_l' _ _

lemma nx_halt {r m : Or} (h : m = 0 ∨ ∃ q, 3 ^ (r + 1) * m = st q 0 1) : Nx H (st r m 2) = st r m 2 := by
  have z1 : (0 : Or) < 1 := zero_lt_one
  refine nx_eq ⟨r, lt1 (r_le_st zero_lt_two'), m, lt1 m_le_st, Or.inr ⟨rfl, ?_⟩⟩ le_rfl (bd2 le_self_add)
  rcases h with h | ⟨q, h1⟩
  · exact Or.inl ⟨h, rfl⟩
  · have h3 : 3 ^ (r + 1) * m ≤ st r m 2 := le_self_add
    rw [h1] at h3
    exact Or.inr ⟨q, lt1 ((r_le_st z1).trans h3), 0, lt1 (zero_le), h1, Or.inl ⟨rfl, rfl⟩⟩

lemma it_zero (c : Or) : It H c 0 = c := tr_zero
lemma it_succ (c t : Or) : It H c (t + 1) = Nx H (It H c t) := tr_succ nx_ge t
lemma it_mono (c : Or) {t t' : Or} (h : t ≤ t') : It H c t ≤ It H c t' := tr_mono nx_ge h
lemma it_lim (c : Or) {t : Or} (h : IsSuccLimit t) : It H c t = ⨆ u : Iio t, It H c u.1 := tr_lim h

lemma it_add (c t u : Or) : It H c (t + u) = It H (It H c t) u := by
  refine ind (fun u => It H c (t + u) = It H (It H c t) u) u ?_ ?_ ?_
  · rw [add_zero, it_zero]
  · intro u ih; rw [← add_assoc, it_succ, it_succ, ih]
  · intro u hu ih
    rw [it_lim _ (Ordinal.isSuccLimit_add t hu), it_lim _ hu]
    refine le_antisymm (sup_le fun w hw => ?_) (sup_le fun w hw => ?_)
    · rcases le_total t w with h | h
      · obtain ⟨k, rfl⟩ : ∃ k, w = t + k := ⟨w - t, (Ordinal.add_sub_cancel_of_le h).symm⟩
        have hk : k < u := lt_of_add_lt_add_left hw
        rw [ih k hk]; exact le_sup (It H (It H c t)) hk
      · refine (it_mono c h).trans ?_
        have := le_sup (It H (It H c t)) (z := u) (w := 0) hu.bot_lt
        rwa [it_zero] at this
    · rw [← ih w hw]
      exact le_sup (It H c) ((Ordinal.isNormal_add_right t).strictMono hw)

variable (H) in
/-- The search passes from the state c to the state x. -/
def Rch (c x : Or) : Prop := ∃ t, It H c t = x

lemma Rch.refl (c : Or) : Rch H c c := ⟨0, it_zero c⟩

lemma Rch.trans {a b c : Or} (h : Rch H a b) (h' : Rch H b c) : Rch H a c := by
  obtain ⟨t, rfl⟩ := h
  obtain ⟨u, rfl⟩ := h'
  exact ⟨t + u, it_add _ _ _⟩

lemma Rch.step {a b c : Or} (h : Rch H a b) (h' : Nx H b = c) : Rch H a c := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t + 1, by rw [it_succ, h']⟩

lemma Rch.lim {c ν : Or} {S : Or → Or} (hS : IsNormal S) (hν : IsSuccLimit ν) (h : ∀ w < ν, Rch H c (S w)) : Rch H c (S ν) := by
  choose! t ht using h
  have h1 : ∀ w < ν, ∀ w' < ν, w < w' → t w < t w' := by
    intro w hw w' hw' hlt
    by_contra h2
    have h3 := it_mono (H := H) c (not_lt.1 h2)
    rw [ht w hw, ht w' hw'] at h3
    exact absurd (hS.strictMono hlt) h3.not_gt
  have h2 : ∀ w < ν, t w < ⨆ u : Iio ν, t u.1 := fun w hw =>
    (h1 w hw _ (hν.succ_lt hw) (lt_succ w)).trans_le (le_sup t (hν.succ_lt hw))
  have hT : IsSuccLimit (⨆ u : Iio ν, t u.1) := by
    rw [Ordinal.isSuccLimit_iff]
    refine ⟨(lt_of_le_of_lt (zero_le) (h2 0 hν.bot_lt)).ne', isSuccPrelimit_of_succ_lt fun a ha => ?_⟩
    obtain ⟨w, hw, h3⟩ := lt_sup.1 ha
    exact (succ_le_of_lt h3).trans_lt (h2 w hw)
  refine ⟨⨆ u : Iio ν, t u.1, ?_⟩
  rw [it_lim _ hT, hS.apply_of_isSuccLimit hν]
  refine le_antisymm (sup_le fun w hw => ?_) (sup_le fun w hw => ?_)
  · obtain ⟨w', hw', h3⟩ := lt_sup.1 hw
    refine (it_mono c h3.le).trans ?_
    rw [ht w' hw']; exact le_sup S hw'
  · rw [← ht w hw]; exact le_sup (It H c) (h2 w hw)

lemma st_two (r m : Or) : st r m 1 + 3 ^ r = st r m 2 := by
  rw [st, st, add_assoc, ← (one_add_one_eq_two : (1 : Or) + 1 = 2), mul_add, mul_one]

/-- The search evaluates the kernel at r. -/
theorem search (r : Or) : ∀ m, (m = 0 ∨ ∃ q n, 3 ^ (r + 1) * m = st q n 1 ∧ H q r) →
    (Ker H r → Rch H (st r m 1) (st r m 2)) ∧
    (¬ Ker H r → ∃ μ < r, ∃ k, 3 ^ (μ + 1) * k = st r m 1 ∧ Rch H (st r m 1) (st μ k 2)) := by
  have z1 : (0 : Or) < 1 := zero_lt_one
  induction r using WellFoundedLT.induction with
  | ind r ih =>
    intro m hm
    have hS : IsNormal fun ν : Or => st r m 1 + 3 ^ ν := (Ordinal.isNormal_add_right _).comp (Ordinal.isNormal_opow one_lt_three')
    have hk : ∀ ν < r, ∃ k, 3 ^ (ν + 1) * k = st r m 1 ∧ k ≠ 0 ∧ st r m 1 + 3 ^ ν = st ν k 1 := by
      intro ν hν
      obtain ⟨k, hk⟩ := st_mul hν m 1
      refine ⟨k, hk, ?_, by rw [show st ν k 1 = 3 ^ (ν + 1) * k + 3 ^ ν * 1 from rfl, hk, mul_one]⟩
      rintro rfl
      rw [mul_zero] at hk; exact (st_pos z1).ne hk
    have cand : ∀ ν, ν ≤ r → (∀ w < ν, ¬ (H r w ∧ Ker H w)) → Rch H (st r m 1) (st r m 1 + 3 ^ ν) := by
      intro ν
      refine ind (fun ν => ν ≤ r → (∀ w < ν, ¬ (H r w ∧ Ker H w)) → Rch H (st r m 1) (st r m 1 + 3 ^ ν)) ν ?_ ?_ ?_
      · intro _ _
        exact (Rch.refl _).step (by rw [nx_down hm, Ordinal.opow_zero])
      · intro ν ih' hν hw
        have hνr : ν < r := (lt_add_one ν).trans_le hν
        have h1 := ih' hνr.le fun w h => hw w (h.trans (lt_add_one ν))
        obtain ⟨k, hk1, hk2, hk3⟩ := hk ν hνr
        rw [hk3] at h1
        by_cases h2 : H r ν
        · have h3 : ¬ Ker H ν := fun h => hw ν (lt_add_one ν) ⟨h2, h⟩
          obtain ⟨μ, hμ, k', hk', h4⟩ := (ih ν hνr k (Or.inr ⟨r, m, hk1, h2⟩)).2 h3
          refine (h1.trans h4).step ?_
          rw [nx_up hμ hk' hk2, hk1]
        · refine h1.step ?_
          rw [nx_skip hk1 h2, hk1]
      · intro ν hν ih' hνr hw
        exact Rch.lim (S := fun ν => st r m 1 + 3 ^ ν) hS hν fun w h => ih' w h (h.le.trans hνr) fun w' h' => hw w' (h'.trans h)
    constructor
    · intro h
      rw [ker_eq] at h
      have := cand r le_rfl fun w hw h1 => h w hw h1.1 h1.2
      rwa [st_two] at this
    · intro h
      rw [ker_eq] at h
      push Not at h
      obtain ⟨ν, ⟨hν, h1⟩, h2⟩ := WellFounded.has_min (wellFounded_lt (α := Or)) {w | w < r ∧ H r w ∧ Ker H w} h
      obtain ⟨k, hk1, hk2, hk3⟩ := hk ν hν
      have h3 := cand ν hν.le fun w hw h4 => h2 w ⟨hw.trans hν, h4⟩ hw
      rw [hk3] at h3
      exact ⟨ν, hν, k, hk1, h3.trans ((ih ν hν k (Or.inr ⟨r, m, hk1, h1.1⟩)).1 h1.2)⟩

lemma it_fix {x : Or} (h : Nx H x = x) (t : Or) : It H x t = x := by
  refine ind (fun t => It H x t = x) t (it_zero x) ?_ ?_
  · intro t ih; rw [it_succ, ih, h]
  · intro t ht ih
    rw [it_lim _ ht]
    refine le_antisymm (sup_le fun w hw => (ih w hw).le) ?_
    have := le_sup (It H x) (z := t) (w := 0) ht.bot_lt
    rwa [it_zero] at this

/-- A halting state is reached at a time bounded by the state. -/
lemma it_stop {c x T : Or} (h : Rch H c x) (hx : Nx H x = x) (hT : x ≤ T) : It H c T = x := by
  obtain ⟨t0, h1, h2⟩ := WellFounded.has_min (wellFounded_lt (α := Or)) {t | It H c t = x} h
  replace h1 : It H c t0 = x := h1
  have h3 : ∀ t, t ≤ t0 → t ≤ It H c t := by
    intro t
    refine ind (fun t => t ≤ t0 → t ≤ It H c t) t (fun _ => zero_le) ?_ ?_
    · intro t ih ht
      have ht0 : t < t0 := (lt_add_one t).trans_le ht
      refine Order.add_one_le_of_lt ((ih ht0.le).trans_lt ?_)
      rw [it_succ]
      refine lt_of_le_of_ne (nx_ge _) fun h4 => h2 t ?_ ht0
      obtain ⟨k, rfl⟩ : ∃ k, t0 = t + k := ⟨t0 - t, (Ordinal.add_sub_cancel_of_le ht0.le).symm⟩
      rw [it_add, it_fix h4.symm] at h1
      exact h1
    · intro t ht ih htt
      refine le_of_forall_lt fun w hw => ?_
      exact (lt_succ w).trans_le ((ih _ (ht.succ_lt hw) ((ht.succ_lt hw).le.trans htt)).trans (it_mono c (ht.succ_lt hw).le))
  have h4 : t0 ≤ T := (h3 t0 le_rfl).trans (h1.le.trans hT)
  obtain ⟨k, rfl⟩ : ∃ k, T = t0 + k := ⟨T - t0, (Ordinal.add_sub_cancel_of_le h4).symm⟩
  rw [it_add, h1, it_fix hx]

theorem ker_iff (q : Or) : Ker H q ↔ It H (st q 0 1) (st q 0 2) = st q 0 2 := by
  constructor
  · intro h
    exact it_stop ((search q 0 (Or.inl rfl)).1 h) (nx_halt (Or.inl rfl)) le_rfl
  · intro h
    by_contra h1
    obtain ⟨μ, hμ, k, hk, h2⟩ := (search q 0 (Or.inl rfl)).2 h1
    have h3 : st μ k 2 ≤ st q 0 2 := by
      rw [st, hk, st, st, mul_zero, zero_add, zero_add]
      calc (3 : Or) ^ q * 1 + 3 ^ μ * 2 ≤ 3 ^ q * 1 + 3 ^ q * 1 := add_le_add le_rfl (by
            rw [mul_one]
            exact (digit_lt two_lt_three').le.trans
              (Ordinal.opow_le_opow_right (zero_lt_one.trans one_lt_three') (Order.add_one_le_of_lt hμ)))
        _ = 3 ^ q * 2 := by rw [← mul_add, one_add_one_eq_two]
    have h4 := it_stop h2 (nx_halt (Or.inr ⟨q, hk⟩)) h3
    rw [h] at h4
    exact st_ne zero_lt_two' two_lt_three' hμ h4.symm

end Search

/-- The kernel of a primitive recursive relation with parameters is primitive recursive. -/
theorem Rl.ker {H : Or → Or → (ℕ → Or) → Prop} (hH : Rl fun w => H (w 0) (w 1) fun n => w (n + 2)) {q : (ℕ → Or) → Or}
    (hq : Pr q) : Rl fun v => Ker (fun a b => H a b v) (q v) := by
  classical
  -- variables: y, c, v
  have h1 : Rl fun w => RR (fun a b => H a b fun n => w (n + 2)) (w 1) (w 0) := by
    have hH' : Rl fun w => H (w 1) (w 3) fun n => w (n + 6) :=
      (hH.ren fun n => match n with | 0 => 1 | 1 => 3 | n + 2 => n + 6).congr fun w => Iff.rfl
    have hc : Pr fun w => w 1 + 1 := (pv 1).succ
    have a1 := (Rl.eq (pv 3) ((pv 1).st (pv 0) Pr.one)).and (((Rl.eq (pv 0) Pr.zero).and (Rl.eq (pv 2) (pv 3).succ)).or
        (Rl.ex (Rl.ex ((Rl.eq ((pv 3).succ.pow3.mul (pv 2)) ((pv 1).st (pv 0) Pr.one)).and
          ((hH'.and (Rl.eq (pv 4) (pv 5).succ)).or
            (hH'.not.and (Rl.eq (pv 4) (((pv 3).succ.pow3.mul (pv 2)).add (pv 3).succ.pow3))))) (pv 4).succ) (pv 3).succ))
    have a2 := (Rl.eq (pv 3) ((pv 1).st (pv 0) Pr.two)).and (((Rl.eq (pv 0) Pr.zero).and (Rl.eq (pv 2) (pv 3))).or
        (Rl.ex (Rl.ex ((Rl.eq ((pv 3).succ.pow3.mul (pv 2)) ((pv 1).st (pv 0) Pr.one)).and
          (((Rl.eq (pv 0) Pr.zero).and (Rl.eq (pv 4) (pv 5))).or
            ((Rl.eq (pv 0) Pr.zero).not.and (Rl.eq (pv 4) (((pv 1).succ.pow3.mul (pv 0)).add (pv 1).succ.pow3)))))
              (pv 4).succ) (pv 3).succ))
    exact (Rl.ex (Rl.ex (a1.or a2) (pv 2).succ) (pv 1).succ).congr fun w => Iff.rfl
  have h2 : Pr fun w => Nx (fun a b => H a b fun n => w (n + 1)) (w 0) := by
    have h3 : Pr fun w => ⨆ y : Iio (w 0 + w 0 * 3 + 2), if RR (fun a b => H a b fun n => w (n + 1)) (w 0) y.1 then y.1 else 0 :=
      Pr.sup (h := fun w => if RR (fun a b => H a b fun n => w (n + 2)) (w 1) (w 0) then w 0 else 0)
        ((pv 0).ite Pr.zero h1) (((pv 0).add ((pv 0).mul Pr.three)).add Pr.two)
    refine (h3.cas (pv 0) (pv 0) h3).congr fun w => ?_
    rw [Nx, max_def_lt]
  have h4 : Pr fun v => It (fun a b => H a b v) (st (q v) 0 1) (st (q v) 0 2) :=
    Pr.tr (B := fun s v => Nx (fun a b => H a b v) s) (hq.st Pr.zero Pr.one) h2 (hq.st Pr.zero Pr.two)
  exact (Rl.eq h4 (hq.st Pr.zero Pr.two)).congr fun v => (ker_iff _).symm

/-! ### Pairs -/

noncomputable def pr (a b : Or) : Or := st (a + 1) b 1

lemma pr_inj {a b c d : Or} (h : pr a b = pr c d) : a = c ∧ b = d := by
  obtain ⟨h1, h2, _⟩ := st_inj zero_lt_one one_lt_three' zero_lt_one one_lt_three' h
  exact ⟨le_antisymm (lt_add_one_iff.1 ((lt_add_one a).trans_eq h1)) (lt_add_one_iff.1 ((lt_add_one c).trans_eq h1.symm)), h2⟩

lemma lt_pr1 (a b : Or) : a < pr a b := (lt_add_one a).trans_le (r_le_st zero_lt_one)

lemma lt_pr2 (a b : Or) : b < pr a b :=
  (le_mul_l b (p3 _)).trans_lt (lt_add_of_pos_right _ (by rw [mul_one]; exact p3 _))

lemma pr_mono {a b c d : Or} (h : a ≤ c) (h' : b ≤ d) : pr a b ≤ pr c d := by
  have p : ∀ {x y : Or}, x ≤ y → (3 : Or) ^ x ≤ 3 ^ y :=
    fun h => Ordinal.opow_le_opow_right (zero_lt_one.trans one_lt_three') h
  have h1 : a + 1 ≤ c + 1 := add_le_add h le_rfl
  exact add_le_add (mul_le_mul' (p (add_le_add h1 le_rfl)) h') (mul_le_mul' (p h1) le_rfl)

lemma pr_lt {a b d : Or} (h : b < d) : pr a b < pr a d := by
  calc pr a b < 3 ^ (a + 1 + 1) * b + 3 ^ (a + 1 + 1) * 1 :=
        (Ordinal.isNormal_add_right _).strictMono (by
          have h1 := digit_lt (r := a + 1) one_lt_three'
          rw [mul_one] at h1; rwa [mul_one, mul_one])
    _ = 3 ^ (a + 1 + 1) * (b + 1) := (mul_add _ _ _).symm
    _ ≤ 3 ^ (a + 1 + 1) * d := mul_le_mul' le_rfl (Order.add_one_le_of_lt h)
    _ ≤ pr a d := le_self_add

open Classical in
noncomputable def fs (q : Or) : Or := ⨆ a : Iio q, if ∃ b < q, q = pr a.1 b then a.1 else 0

open Classical in
noncomputable def sn (q : Or) : Or := ⨆ b : Iio q, if ∃ a < q, q = pr a b.1 then b.1 else 0

lemma fs_pr (a b : Or) : fs (pr a b) = a := by
  classical
  refine le_antisymm (sup_le (f := fun c => if ∃ d < pr a b, pr a b = pr c d then c else 0) fun c _ => ?_) ?_
  · by_cases h : ∃ d < pr a b, pr a b = pr c d
    · simp only [h, if_true]; obtain ⟨d, _, h⟩ := h; exact (pr_inj h).1.ge
    · simp only [h, if_false]; exact zero_le
  · have h := le_sup (fun c => if ∃ d < pr a b, pr a b = pr c d then c else 0) (lt_pr1 a b)
    have h2 : ∃ d < pr a b, pr a b = pr a d := ⟨b, lt_pr2 a b, rfl⟩
    simp only [h2, if_true] at h
    exact h

lemma sn_pr (a b : Or) : sn (pr a b) = b := by
  classical
  refine le_antisymm (sup_le (f := fun c => if ∃ d < pr a b, pr a b = pr d c then c else 0) fun c _ => ?_) ?_
  · by_cases h : ∃ d < pr a b, pr a b = pr d c
    · simp only [h, if_true]; obtain ⟨d, _, h⟩ := h; exact (pr_inj h).2.ge
    · simp only [h, if_false]; exact zero_le
  · have h := le_sup (fun c => if ∃ d < pr a b, pr a b = pr d c then c else 0) (lt_pr2 a b)
    have h2 : ∃ d < pr a b, pr a b = pr d b := ⟨a, lt_pr1 a b, rfl⟩
    simp only [h2, if_true] at h
    exact h

lemma fs_le (q : Or) : fs q ≤ q := by
  classical
  refine sup_le (f := fun c => if ∃ d < q, q = pr c d then c else 0) fun c hc => ?_
  split_ifs
  · exact hc.le
  · exact zero_le

lemma sn_le (q : Or) : sn q ≤ q := by
  classical
  refine sup_le (f := fun c => if ∃ d < q, q = pr d c then c else 0) fun c hc => ?_
  split_ifs
  · exact hc.le
  · exact zero_le

lemma fs_zero : fs 0 = 0 := le_antisymm (fs_le 0) zero_le
lemma sn_zero : sn 0 = 0 := le_antisymm (sn_le 0) zero_le

lemma Pr.pr {a b : (ℕ → Or) → Or} (ha : Pr a) (hb : Pr b) : Pr fun v => pr (a v) (b v) := ha.succ.st hb Pr.one

lemma Pr.fs {f : (ℕ → Or) → Or} (h : Pr f) : Pr fun v => fs (f v) := by
  classical
  have h1 : Pr fun v => P_mo_278214.fs (v 0) :=
    (Pr.sup ((pv 0).ite Pr.zero (Rl.ex (Rl.eq (pv 2) ((pv 1).pr (pv 0))) (pv 1))) (pv 0)).congr fun v => rfl
  exact h1.sub (g := fun _ => f) fun _ => h

lemma Pr.sn {f : (ℕ → Or) → Or} (h : Pr f) : Pr fun v => sn (f v) := by
  classical
  have h1 : Pr fun v => P_mo_278214.sn (v 0) :=
    (Pr.sup ((pv 0).ite Pr.zero (Rl.ex (Rl.eq (pv 2) ((pv 0).pr (pv 1))) (pv 1))) (pv 0)).congr fun v => rfl
  exact h1.sub (g := fun _ => f) fun _ => h

/-- The assignment coded by an ordinal. -/
noncomputable def dec : Or → ℕ → Or
  | E, 0 => fs E
  | E, n + 1 => dec (sn E) n

lemma dec_pr (a E : Or) : dec (pr a E) = cons a (dec E) := by
  funext n
  cases n with
  | zero => exact fs_pr a E
  | succ n => show dec (sn (pr a E)) n = dec E n; rw [sn_pr]

lemma dec_zero : dec 0 = fun _ => 0 := by
  funext n
  induction n with
  | zero => exact fs_zero
  | succ n ih => show dec (sn 0) n = 0; rw [sn_zero, ih]

lemma Pr.dec {f : (ℕ → Or) → Or} (h : Pr f) (n : ℕ) : Pr fun v => dec (f v) n := by
  induction n generalizing f with
  | zero => exact h.fs
  | succ n ih => exact ih h.sn

lemma Pr.evd (c : Tm) {f : (ℕ → Or) → Or} (h : Pr f) : Pr fun v => eval c (P_mo_278214.dec (f v)) :=
  Pr.sub (f := eval c) ⟨c, fun _ => rfl⟩ (g := fun n v => P_mo_278214.dec (f v) n) fun n => h.dec n

/-! ### Numbers of terms -/

lemma npair_cast (a b : ℕ) : ((npair a b : ℕ) : Or) = pr a b := by
  rw [npair, pr, st, Ordinal.natCast_mul, Ordinal.opow_add_one _ ((a : Or) + 1), mul_assoc, ← mul_add]
  congr 1
  · rw [Ordinal.natCast_opow]; push_cast; rfl
  · push_cast; rfl

lemma nvz : ((num .vz : ℕ) : Or) = pr 0 0 := by rw [num, npair_cast]; simp
lemma nsh (t : Tm) : ((num (.sh t) : ℕ) : Or) = pr 1 (num t) := by rw [num, npair_cast]; simp
lemma nzero : ((num .zero : ℕ) : Or) = pr 2 0 := by rw [num, npair_cast]; simp
lemma nsucc (t : Tm) : ((num (.succ t) : ℕ) : Or) = pr 3 (num t) := by rw [num, npair_cast]; simp
lemma ncas (a b c d : Tm) : ((num (.cas a b c d) : ℕ) : Or) = pr 4 (pr (num a) (pr (num b) (pr (num c) (num d)))) := by
  rw [num, npair_cast, npair_cast, npair_cast, npair_cast]; simp
lemma nprec (g z : Tm) : ((num (.prec g z) : ℕ) : Or) = pr 5 (pr (num g) (num z)) := by
  rw [num, npair_cast, npair_cast]; simp

lemma npair_inj {a b c d : ℕ} (h : npair a b = npair c d) : a = c ∧ b = d := by
  have h1 := congrArg (Nat.cast : ℕ → Or) h
  rw [npair_cast, npair_cast] at h1
  exact ⟨Nat.cast_injective (pr_inj h1).1, Nat.cast_injective (pr_inj h1).2⟩

lemma num_inj : Function.Injective num := by
  intro s
  induction s with
  | vz => intro t h; cases t <;> first | rfl | exact absurd (npair_inj h).1 (by decide)
  | zero => intro t h; cases t <;> first | rfl | exact absurd (npair_inj h).1 (by decide)
  | sh s ih =>
    intro t h
    cases t with
    | sh t => rw [ih (npair_inj h).2]
    | _ => exact absurd (npair_inj h).1 (by decide)
  | succ s ih =>
    intro t h
    cases t with
    | succ t => rw [ih (npair_inj h).2]
    | _ => exact absurd (npair_inj h).1 (by decide)
  | cas a b c d ha hb hc hd =>
    intro t h
    cases t with
    | cas a' b' c' d' =>
      have h1 := npair_inj (npair_inj h).2
      have h2 := npair_inj h1.2
      have h3 := npair_inj h2.2
      rw [ha h1.1, hb h2.1, hc h3.1, hd h3.2]
    | _ => exact absurd (npair_inj h).1 (by decide)
  | prec g z hg hz =>
    intro t h
    cases t with
    | prec g' z' =>
      have h1 := npair_inj (npair_inj h).2
      rw [hg h1.1, hz h1.2]
    | _ => exact absurd (npair_inj h).1 (by decide)

/-! ### Nodes of evaluation trees -/

noncomputable def tup (g e E u y : Or) : Or := pr g (pr e (pr E (pr u y)))
noncomputable def tg (t : Or) : Or := fs t
noncomputable def te (t : Or) : Or := fs (sn t)
noncomputable def tE (t : Or) : Or := fs (sn (sn t))
noncomputable def tu (t : Or) : Or := fs (sn (sn (sn t)))
noncomputable def ty (t : Or) : Or := sn (sn (sn (sn t)))

section
variable (g e E u y : Or)
lemma tg_tup : tg (tup g e E u y) = g := by simp only [tg, tup, fs_pr]
lemma te_tup : te (tup g e E u y) = e := by simp only [te, tup, fs_pr, sn_pr]
lemma tE_tup : tE (tup g e E u y) = E := by simp only [tE, tup, fs_pr, sn_pr]
lemma tu_tup : tu (tup g e E u y) = u := by simp only [tu, tup, fs_pr, sn_pr]
lemma ty_tup : ty (tup g e E u y) = y := by simp only [ty, tup, sn_pr]
end

lemma tup_mono {g e E u y g' e' E' u' y' : Or} (h1 : g ≤ g') (h2 : e ≤ e') (h3 : E ≤ E') (h4 : u ≤ u') (h5 : y ≤ y') :
    tup g e E u y ≤ tup g' e' E' u' y' := pr_mono h1 (pr_mono h2 (pr_mono h3 (pr_mono h4 h5)))

lemma uy_lt (g e E u y : Or) : pr u y < tup g e E u y := (lt_pr2 _ _).trans ((lt_pr2 _ _).trans (lt_pr2 _ _))
lemma y_lt (g e E u y : Or) : y < tup g e E u y := (lt_pr2 _ _).trans (uy_lt g e E u y)
lemma u_lt (g e E u y : Or) : u < tup g e E u y := (lt_pr1 _ _).trans (uy_lt g e E u y)
lemma tu_le (t : Or) : tu t ≤ t := (fs_le _).trans ((sn_le _).trans ((sn_le _).trans (sn_le _)))

section
variable {a b c d e : (ℕ → Or) → Or}
lemma Pr.tup (ha : Pr a) (hb : Pr b) (hc : Pr c) (hd : Pr d) (he : Pr e) : Pr fun v => tup (a v) (b v) (c v) (d v) (e v) :=
  ha.pr (hb.pr (hc.pr (hd.pr he)))
lemma Pr.tg (h : Pr a) : Pr fun v => tg (a v) := h.fs
lemma Pr.te (h : Pr a) : Pr fun v => te (a v) := h.sn.fs
lemma Pr.tE (h : Pr a) : Pr fun v => tE (a v) := h.sn.sn.fs
lemma Pr.tu (h : Pr a) : Pr fun v => tu (a v) := h.sn.sn.sn.fs
lemma Pr.ty (h : Pr a) : Pr fun v => ty (a v) := h.sn.sn.sn.sn
lemma Pr.four : Pr fun _ => 4 := (Pr.nat 4).congr fun _ => by push_cast; rfl
lemma Pr.five : Pr fun _ => 5 := (Pr.nat 5).congr fun _ => by push_cast; rfl
end

/-
A node (g, e, E, u, y) states, for the term e under the assignment E:
g = 3: the value is y.  For a recursion e, with F the function defined by it:
g = 1: F(u) = y.   g = 2: F(u) ≤ y.   g = 0: y < F(w) for some w < u.
D t w: w can be a witness for the node t.  C t w k: the k-th premise is needed.  ch t w k: the k-th premise.
-/

def D (t w : Or) : Prop :=
  (tg t = 3 ∧ ((fs (te t) = 0 ∧ ty t = fs (tE t)) ∨ fs (te t) = 1 ∨ (fs (te t) = 2 ∧ ty t = 0) ∨
    (fs (te t) = 3 ∧ ty t = w + 1) ∨ fs (te t) = 4 ∨ fs (te t) = 5)) ∨
  tg t = 1 ∨ (tg t = 2 ∧ w < ty t + 1) ∨ (tg t = 0 ∧ fs w < tu t ∧ ty t < sn w)

def C (t w k : Or) : Prop :=
  (tg t = 3 ∧ ¬ (fs (te t) = 0 ∨ fs (te t) = 2)) ∨
  (tg t = 1 ∧ (fs k = 0 ∨ (fs k = 1 ∧ sn k < tu t) ∨ (fs k = 2 ∧ sn k < w))) ∨ tg t = 2 ∨ tg t = 0

open Classical in
noncomputable def cif (p : Prop) (a b : Or) : Or := if p then a else b

noncomputable def ch (t w k : Or) : Or :=
  cif (tg t = 3)
    (cif (fs (te t) = 1) (tup 3 (sn (te t)) (sn (tE t)) 0 (ty t))
    (cif (fs (te t) = 3) (tup 3 (sn (te t)) (tE t) 0 w)
    (cif (fs (te t) = 4)
      (cif (k = 0) (tup 3 (fs (sn (sn (sn (te t))))) (tE t) 0 (fs w))
      (cif (k = 1) (tup 3 (sn (sn (sn (sn (te t))))) (tE t) 0 (sn w))
      (cif (fs w < sn w) (tup 3 (fs (sn (te t))) (tE t) 0 (ty t))
        (tup 3 (fs (sn (sn (te t)))) (tE t) 0 (ty t)))))
    (cif (k = 0) (tup 3 (sn (sn (te t))) (tE t) 0 w)
      (tup 1 (te t) (tE t) w (ty t))))))
  (cif (tg t = 1)
    (cif (fs k = 0) (tup 3 (fs (sn (te t))) (pr w (pr (tu t) (tE t))) 0 (ty t))
    (cif (fs k = 1) (tup 2 (te t) (tE t) (sn k) w)
      (tup 0 (te t) (tE t) (tu t) (sn k))))
  (cif (tg t = 2) (tup 1 (te t) (tE t) (tu t) w)
    (tup 1 (te t) (tE t) (fs w) (sn w))))

/-- The rank of a node, for nodes below M. -/
noncomputable def rk (M t : Or) : Or := 4 * ((M + 1) * te t + cif (tg t = 3) M (tu t)) + tg t

section
variable {t w k M : (ℕ → Or) → Or}

lemma rlD (ht : Pr t) (hw : Pr w) : Rl fun v => D (t v) (w v) :=
  ((Rl.eq ht.tg Pr.three).and (((Rl.eq ht.te.fs Pr.zero).and (Rl.eq ht.ty ht.tE.fs)).or ((Rl.eq ht.te.fs Pr.one).or
    (((Rl.eq ht.te.fs Pr.two).and (Rl.eq ht.ty Pr.zero)).or (((Rl.eq ht.te.fs Pr.three).and (Rl.eq ht.ty hw.succ)).or
      ((Rl.eq ht.te.fs Pr.four).or (Rl.eq ht.te.fs Pr.five))))))).or
  ((Rl.eq ht.tg Pr.one).or (((Rl.eq ht.tg Pr.two).and (Rl.lt hw ht.ty.succ)).or
    ((Rl.eq ht.tg Pr.zero).and ((Rl.lt hw.fs ht.tu).and (Rl.lt ht.ty hw.sn)))))

lemma rlC (ht : Pr t) (hw : Pr w) (hk : Pr k) : Rl fun v => C (t v) (w v) (k v) :=
  ((Rl.eq ht.tg Pr.three).and ((Rl.eq ht.te.fs Pr.zero).or (Rl.eq ht.te.fs Pr.two)).not).or
  (((Rl.eq ht.tg Pr.one).and ((Rl.eq hk.fs Pr.zero).or (((Rl.eq hk.fs Pr.one).and (Rl.lt hk.sn ht.tu)).or
    ((Rl.eq hk.fs Pr.two).and (Rl.lt hk.sn hw))))).or ((Rl.eq ht.tg Pr.two).or (Rl.eq ht.tg Pr.zero)))

lemma prch (ht : Pr t) (hw : Pr w) (hk : Pr k) : Pr fun v => ch (t v) (w v) (k v) :=
  Pr.ite
    (Pr.ite (Pr.three.tup ht.te.sn ht.tE.sn Pr.zero ht.ty)
      (Pr.ite (Pr.three.tup ht.te.sn ht.tE Pr.zero hw)
        (Pr.ite
          (Pr.ite (Pr.three.tup ht.te.sn.sn.sn.fs ht.tE Pr.zero hw.fs)
            (Pr.ite (Pr.three.tup ht.te.sn.sn.sn.sn ht.tE Pr.zero hw.sn)
              (Pr.ite (Pr.three.tup ht.te.sn.fs ht.tE Pr.zero ht.ty) (Pr.three.tup ht.te.sn.sn.fs ht.tE Pr.zero ht.ty)
                (Rl.lt hw.fs hw.sn))
              (Rl.eq hk Pr.one))
            (Rl.eq hk Pr.zero))
          (Pr.ite (Pr.three.tup ht.te.sn.sn ht.tE Pr.zero hw) (Pr.one.tup ht.te ht.tE hw ht.ty) (Rl.eq hk Pr.zero))
          (Rl.eq ht.te.fs Pr.four))
        (Rl.eq ht.te.fs Pr.three))
      (Rl.eq ht.te.fs Pr.one))
    (Pr.ite
      (Pr.ite (Pr.three.tup ht.te.sn.fs (hw.pr (ht.tu.pr ht.tE)) Pr.zero ht.ty)
        (Pr.ite (Pr.two.tup ht.te ht.tE hk.sn hw) (Pr.zero.tup ht.te ht.tE ht.tu hk.sn) (Rl.eq hk.fs Pr.one))
        (Rl.eq hk.fs Pr.zero))
      (Pr.ite (Pr.one.tup ht.te ht.tE ht.tu hw) (Pr.one.tup ht.te ht.tE hw.fs hw.sn) (Rl.eq ht.tg Pr.two))
      (Rl.eq ht.tg Pr.one))
    (Rl.eq ht.tg Pr.three)

lemma prrk (hM : Pr M) (ht : Pr t) : Pr fun v => rk (M v) (t v) :=
  (Pr.four.mul ((hM.succ.mul ht.te).add (Pr.ite hM ht.tu (Rl.eq ht.tg Pr.three)))).add ht.tg
end

/-! ### Truth of nodes as a kernel -/

lemma dg {b m d m' d' : Or} (hd : d < b) (hd' : d' < b) (h : b * m + d = b * m' + d') : m = m' ∧ d = d' := by
  have hb : b ≠ 0 := (lt_of_le_of_lt zero_le hd).ne'
  have h1 : ∀ {m d : Or}, d < b → (b * m + d) / b = m ∧ (b * m + d) % b = d := by
    intro m d hd
    rw [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hd, Ordinal.mul_add_div _ hb, Ordinal.div_eq_zero_of_lt hd, add_zero]
    exact ⟨rfl, rfl⟩
  have h2 := h1 (m := m) hd
  have h3 := h1 (m := m') hd'
  rw [h] at h2
  exact ⟨h2.1.symm.trans h3.1, h2.2.symm.trans h3.2⟩

lemma lx {b m m' d : Or} (hd : d < b) (h : m < m') : b * m + d < b * m' := by
  calc b * m + d < b * m + b * 1 := (Ordinal.isNormal_add_right _).strictMono (by rwa [mul_one])
    _ = b * (m + 1) := (mul_add _ _ _).symm
    _ ≤ b * m' := mul_le_mul' le_rfl (Order.add_one_le_of_lt h)

noncomputable def Nc (M t : Or) : Or := (pr M M + 1) * (2 * rk M t + 1) + t
noncomputable def Jc (M t w : Or) : Or := (pr M M + 1) * (2 * rk M t + 0) + pr t w

lemma tP {M t : Or} (ht : t < M) : t < pr M M + 1 := ht.trans ((lt_pr1 M M).trans (lt_add_one _))
lemma twP {M t w : Or} (ht : t < M) (hw : w < M) : pr t w < pr M M + 1 := (pr_mono ht.le hw.le).trans_lt (lt_add_one _)

lemma Nc_inj {M t t' : Or} (ht : t < M) (ht' : t' < M) (h : Nc M t = Nc M t') : t = t' := (dg (tP ht) (tP ht') h).2
lemma Jc_inj {M t w t' w' : Or} (ht : t < M) (hw : w < M) (ht' : t' < M) (hw' : w' < M) (h : Jc M t w = Jc M t' w') :
    t = t' ∧ w = w' := pr_inj (dg (twP ht hw) (twP ht' hw') h).2
lemma Nc_ne_Jc {M t t' w : Or} (ht : t < M) (ht' : t' < M) (hw : w < M) : Nc M t ≠ Jc M t' w := fun h =>
  one_ne_zero (dg one_lt_two' zero_lt_two' (dg (tP ht) (twP ht' hw) h).1).2
lemma Jc_lt_Nc {M t w : Or} (ht : t < M) (hw : w < M) : Jc M t w < Nc M t :=
  (lx (twP ht hw) (by rw [add_zero]; exact lt_add_one _)).trans_le le_self_add
lemma Nc_lt_Jc {M t t' w : Or} (ht' : t' < M) (h : rk M t' < rk M t) : Nc M t' < Jc M t w :=
  (lx (tP ht') (by rw [add_zero]; exact lx one_lt_two' h)).trans_le le_self_add

def Dp (M t w : Or) : Prop := D t w ∧ ∀ k < pr 2 M, C t w k → ch t w k < M ∧ rk M (ch t w k) < rk M t

def HH (M q ν : Or) : Prop :=
  (∃ t < M, ∃ w < M, q = Nc M t ∧ ν = Jc M t w ∧ Dp M t w) ∨
  (∃ t < M, ∃ w < M, ∃ k < pr 2 M, q = Jc M t w ∧ ν = Nc M (ch t w k) ∧ C t w k ∧ ch t w k < M ∧ rk M (ch t w k) < rk M t)

/-- The node t has an evaluation tree below M. -/
def KK (M t : Or) : Prop := ¬ Ker (HH M) (Nc M t)

lemma jk {M t w : Or} (ht : t < M) (hw : w < M) (hD : Dp M t w) :
    Ker (HH M) (Jc M t w) ↔ ∀ k < pr 2 M, C t w k → ¬ Ker (HH M) (Nc M (ch t w k)) := by
  rw [ker_eq]
  constructor
  · intro h k hk hC
    have h1 := hD.2 k hk hC
    exact h _ (Nc_lt_Jc h1.1 h1.2) (Or.inr ⟨t, ht, w, hw, k, hk, rfl, rfl, hC, h1⟩)
  · rintro h ν _ (⟨t', ht', w', _, h1, _⟩ | ⟨t', ht', w', hw', k, hk, h1, rfl, hC, _⟩)
    · exact absurd h1.symm (Nc_ne_Jc ht' ht hw)
    · obtain ⟨rfl, rfl⟩ := Jc_inj ht hw ht' hw' h1
      exact h k hk hC

lemma kk {M t : Or} (ht : t < M) : KK M t ↔ ∃ w < M, Dp M t w ∧ ∀ k < pr 2 M, C t w k → KK M (ch t w k) := by
  constructor
  · intro h
    rw [KK, ker_eq] at h
    push Not at h
    obtain ⟨ν, _, h2, h3⟩ := h
    rcases h2 with ⟨t', ht', w, hw, h1, rfl, hD⟩ | ⟨t', ht', w, hw, k, hk, h1, _⟩
    · obtain rfl := Nc_inj ht ht' h1
      exact ⟨w, hw, hD, (jk ht hw hD).1 h3⟩
    · exact absurd h1 (Nc_ne_Jc ht ht' hw)
  · rintro ⟨w, hw, hD, h⟩ h1
    rw [ker_eq] at h1
    exact h1 _ (Jc_lt_Nc ht hw) (Or.inl ⟨t, ht, w, hw, rfl, rfl, hD⟩) ((jk ht hw hD).2 h)

lemma rlKK : Rl fun v => KK (v 0) (v 1) := by
  have hN : ∀ {M t : (ℕ → Or) → Or}, Pr M → Pr t → Pr fun v => Nc (M v) (t v) := fun hM ht =>
    ((hM.pr hM).succ.mul (Pr.two.mul (prrk hM ht)).succ).add ht
  have hJ : ∀ {M t w : (ℕ → Or) → Or}, Pr M → Pr t → Pr w → Pr fun v => Jc (M v) (t v) (w v) := fun hM ht hw =>
    ((hM.pr hM).succ.mul ((Pr.two.mul (prrk hM ht)).add Pr.zero)).add (ht.pr hw)
  have hS : ∀ {M t w k : (ℕ → Or) → Or}, Pr M → Pr t → Pr w → Pr k →
      Rl fun v => ch (t v) (w v) (k v) < M v ∧ rk (M v) (ch (t v) (w v) (k v)) < rk (M v) (t v) := fun hM ht hw hk =>
    (Rl.lt (prch ht hw hk) hM).and (Rl.lt (prrk hM (prch ht hw hk)) (prrk hM ht))
  have hD : Rl fun v => Dp (v 4) (v 1) (v 0) :=
    ((rlD (pv 1) (pv 0)).and (Rl.all ((rlC (pv 2) (pv 1) (pv 0)).imp (hS (pv 5) (pv 2) (pv 1) (pv 0))) (Pr.two.pr (pv 4)))).congr
      fun v => Iff.rfl
  have h1 := Rl.ex (Rl.ex ((Rl.eq (pv 2) (hN (pv 4) (pv 1))).and ((Rl.eq (pv 3) (hJ (pv 4) (pv 1) (pv 0))).and hD)) (pv 3)) (pv 2)
  have h2 := Rl.ex (Rl.ex (Rl.ex ((Rl.eq (pv 3) (hJ (pv 5) (pv 2) (pv 1))).and ((Rl.eq (pv 4) (hN (pv 5) (prch (pv 2) (pv 1) (pv 0)))).and
    ((rlC (pv 2) (pv 1) (pv 0)).and (hS (pv 5) (pv 2) (pv 1) (pv 0))))) (Pr.two.pr (pv 4))) (pv 3)) (pv 2)
  have h3 : Rl fun w => HH (w 2) (w 0) (w 1) := (h1.or h2).congr fun v => Iff.rfl
  exact (Rl.ker (H := fun a b v => HH (v 0) a b) h3 (hN (pv 0) (pv 1))).not

/-! ### Soundness -/

/-- The function defined by the recursion from g, under the assignment coded by E. -/
noncomputable def FF (g : Tm) (E u : Or) : Or := recF (fun s u => eval g (cons s (cons u (dec E)))) u

lemma FF_eq (g : Tm) (E u : Or) : FF g E u = eval g (dec (pr (⨆ w : Iio u, FF g E w.1) (pr u E))) := by
  rw [dec_pr, dec_pr, FF, recF_eq]; rfl

def Sm (g e E u y : Or) : Prop :=
  (g = 3 → ∀ c : Tm, e = num c → eval c (dec E) = y) ∧
  (g = 1 → ∀ a z : Tm, e = num (.prec a z) → FF a E u = y) ∧
  (g = 2 → ∀ a z : Tm, e = num (.prec a z) → FF a E u ≤ y) ∧
  (g = 0 → ∀ a z : Tm, e = num (.prec a z) → ∃ w < u, y < FF a E w)

def S (t : Or) : Prop := Sm (tg t) (te t) (tE t) (tu t) (ty t)

lemma S_tup (g e E u y : Or) : S (tup g e E u y) = Sm g e E u y := by
  rw [S, tg_tup, te_tup, tE_tup, tu_tup, ty_tup]

lemma prec_parts {t : Or} {a z : Tm} (h : te t = num (.prec a z)) :
    fs (te t) = 5 ∧ fs (sn (te t)) = num a ∧ sn (sn (te t)) = num z := by
  rw [h, nprec]; simp only [fs_pr, sn_pr, and_self]

lemma sound_step {M t w : Or} (ht : t < M) (hw : w < M) (hD : D t w) (h : ∀ k < pr 2 M, C t w k → S (ch t w k)) : S t := by
  have k1 : (1 : Or) < pr 2 M := one_lt_two'.trans (lt_pr1 _ _)
  have k0 : (0 : Or) < pr 2 M := zero_lt_one.trans k1
  have k2 : (2 : Or) < pr 2 M := lt_pr1 _ _
  refine ⟨fun h3 c hc => ?_, fun h3 a z hc => ?_, fun h3 a z hc => ?_, fun h3 a z hc => ?_⟩
  · cases c with
    | vz =>
      have e0 : fs (te t) = 0 := by rw [hc, nvz, fs_pr]
      simp [D, h3, e0] at hD
      exact hD.symm
    | zero =>
      have e0 : fs (te t) = 2 := by rw [hc, nzero, fs_pr]
      simp [D, h3, e0] at hD
      exact hD.symm
    | sh c =>
      have e0 : fs (te t) = 1 := by rw [hc, nsh, fs_pr]
      have e1 : sn (te t) = num c := by rw [hc, nsh, sn_pr]
      have h1 := h 0 k0 (by simp [C, h3, e0])
      rw [show ch t w 0 = tup 3 (num c) (sn (tE t)) 0 (ty t) by simp [ch, cif, h3, e0, e1], S_tup] at h1
      exact h1.1 rfl c rfl
    | succ c =>
      have e0 : fs (te t) = 3 := by rw [hc, nsucc, fs_pr]
      have e1 : sn (te t) = num c := by rw [hc, nsucc, sn_pr]
      have h1 := h 0 k0 (by simp [C, h3, e0])
      rw [show ch t w 0 = tup 3 (num c) (tE t) 0 w by simp [ch, cif, h3, e0, e1], S_tup] at h1
      simp [D, h3, e0] at hD
      rw [eval, h1.1 rfl c rfl, hD]
    | cas a b c d =>
      have e0 : fs (te t) = 4 := by rw [hc, ncas, fs_pr]
      have e1 : fs (sn (te t)) = num a := by rw [hc, ncas, sn_pr, fs_pr]
      have e2 : fs (sn (sn (te t))) = num b := by rw [hc, ncas, sn_pr, sn_pr, fs_pr]
      have e3 : fs (sn (sn (sn (te t)))) = num c := by rw [hc, ncas, sn_pr, sn_pr, sn_pr, fs_pr]
      have e4 : sn (sn (sn (sn (te t)))) = num d := by rw [hc, ncas, sn_pr, sn_pr, sn_pr, sn_pr]
      have h1 := h 0 k0 (by simp [C, h3, e0])
      have h2 := h 1 k1 (by simp [C, h3, e0])
      have h4 := h 2 k2 (by simp [C, h3, e0])
      rw [show ch t w 0 = tup 3 (num c) (tE t) 0 (fs w) by simp [ch, cif, h3, e0, e3], S_tup] at h1
      rw [show ch t w 1 = tup 3 (num d) (tE t) 0 (sn w) by simp [ch, cif, h3, e0, e4], S_tup] at h2
      rw [eval, h1.1 rfl c rfl, h2.1 rfl d rfl]
      by_cases hlt : fs w < sn w
      · rw [show ch t w 2 = tup 3 (num a) (tE t) 0 (ty t) by simp [ch, cif, h3, e0, e1, hlt], S_tup] at h4
        rw [if_pos hlt]; exact h4.1 rfl a rfl
      · rw [show ch t w 2 = tup 3 (num b) (tE t) 0 (ty t) by simp [ch, cif, h3, e0, e2, hlt], S_tup] at h4
        rw [if_neg hlt]; exact h4.1 rfl b rfl
    | prec a z =>
      obtain ⟨e0, e1, e2⟩ := prec_parts hc
      have h1 := h 0 k0 (by simp [C, h3, e0])
      have h2 := h 1 k1 (by simp [C, h3, e0])
      rw [show ch t w 0 = tup 3 (num z) (tE t) 0 w by simp [ch, cif, h3, e0, e2], S_tup] at h1
      rw [show ch t w 1 = tup 1 (te t) (tE t) w (ty t) by simp [ch, cif, h3, e0], S_tup] at h2
      show FF a (tE t) (eval z (dec (tE t))) = ty t
      rw [h1.1 rfl z rfl]; exact h2.2.1 rfl a z hc
  · obtain ⟨e0, e1, e2⟩ := prec_parts hc
    have h1 := h 0 k0 (by simp [C, h3, fs_zero])
    rw [show ch t w 0 = tup 3 (num a) (pr w (pr (tu t) (tE t))) 0 (ty t) by simp [ch, cif, h3, e1, fs_zero], S_tup] at h1
    have h2 : ∀ x < tu t, FF a (tE t) x ≤ w := by
      intro x hx
      have h4 := h (pr 1 x) ((pr_mono one_lt_two'.le le_rfl).trans_lt (pr_lt ((hx.trans_le (tu_le t)).trans ht)))
        (by simp [C, h3, fs_pr, sn_pr, hx])
      rw [show ch t w (pr 1 x) = tup 2 (te t) (tE t) x w by simp [ch, cif, h3, fs_pr, sn_pr], S_tup] at h4
      exact h4.2.2.1 rfl a z hc
    have h5 : ∀ x < w, ∃ w' < tu t, x < FF a (tE t) w' := by
      intro x hx
      have h4 := h (pr 2 x) (pr_lt (hx.trans hw)) (by simp [C, h3, fs_pr, sn_pr, hx])
      rw [show ch t w (pr 2 x) = tup 0 (te t) (tE t) (tu t) x by simp [ch, cif, h3, fs_pr, sn_pr], S_tup] at h4
      exact h4.2.2.2 rfl a z hc
    have h6 : ⨆ x : Iio (tu t), FF a (tE t) x.1 = w :=
      le_antisymm (sup_le h2) (le_of_forall_lt fun x hx => lt_sup.2 (h5 x hx))
    rw [FF_eq, h6]
    exact h1.1 rfl a rfl
  · have h1 := h 0 k0 (by simp [C, h3])
    rw [show ch t w 0 = tup 1 (te t) (tE t) (tu t) w by simp [ch, cif, h3], S_tup] at h1
    have hD' : w < ty t + 1 := by simpa [D, h3] using hD
    rw [h1.2.1 rfl a z hc]
    exact lt_add_one_iff.1 hD'
  · have h1 := h 0 k0 (by simp [C, h3])
    rw [show ch t w 0 = tup 1 (te t) (tE t) (fs w) (sn w) by simp [ch, cif, h3], S_tup] at h1
    have hD' : fs w < tu t ∧ ty t < sn w := by simpa [D, h3] using hD
    exact ⟨fs w, hD'.1, by rw [h1.2.1 rfl a z hc]; exact hD'.2⟩

lemma sound {M : Or} : ∀ t < M, KK M t → S t := by
  suffices h : ∀ r t, rk M t = r → t < M → KK M t → S t from fun t => h _ t rfl
  intro r
  induction r using WellFoundedLT.induction with
  | ind r ih =>
    rintro t rfl ht hK
    obtain ⟨w, hw, hD, h⟩ := (kk ht).1 hK
    exact sound_step ht hw hD.1 fun k hk hC => ih _ (hD.2 k hk hC).2 _ rfl (hD.2 k hk hC).1 (h k hk hC)

/-! ### Completeness -/

lemma rk_tup (M g e E u y : Or) : rk M (tup g e E u y) = 4 * ((M + 1) * e + cif (g = 3) M u) + g := by
  rw [rk, tg_tup, te_tup, tu_tup]

lemma l4 {g g' a a' : Or} (h : a < a') (hg : g < 4) : 4 * a + g < 4 * a' + g' := (lx hg h).trans_le le_self_add

lemma cif_le {p : Prop} {M u : Or} (h : u ≤ M) : cif p M u < M + 1 := by
  unfold cif; split_ifs
  · exact lt_add_one M
  · exact lt1 h

lemma rkA {M g e E u y g' e' E' u' y' : Or} (h : e' < e) (hu : u' ≤ M) (hg : g' < 4) :
    rk M (tup g' e' E' u' y') < rk M (tup g e E u y) := by
  rw [rk_tup, rk_tup]
  exact l4 ((lx (cif_le hu) h).trans_le le_self_add) hg

lemma rkB {M e E u y E' u' y' : Or} (h : u' < M) : rk M (tup 1 e E' u' y') < rk M (tup 3 e E u y) := by
  rw [rk_tup, rk_tup]
  refine l4 ((Ordinal.isNormal_add_right _).strictMono ?_) (by exact_mod_cast (by norm_num : (1 : ℕ) < 4))
  simpa [cif] using h

lemma rkC {M g g' e E u y E' u' y' : Or} (h : u' < u) (h1 : g ≠ 3) (h2 : g' ≠ 3) (h3 : g' < 4) :
    rk M (tup g' e E' u' y') < rk M (tup g e E u y) := by
  rw [rk_tup, rk_tup]
  refine l4 ((Ordinal.isNormal_add_right _).strictMono ?_) h3
  simpa [cif, h1, h2] using h

lemma rkD {M g g' e E u y E' y' : Or} (h : g' < g) (h1 : g ≠ 3) (h2 : g' ≠ 3) :
    rk M (tup g' e E' u y') < rk M (tup g e E u y) := by
  rw [rk_tup, rk_tup]
  simp only [cif, h1, h2, if_false]
  exact (Ordinal.isNormal_add_right _).strictMono h

def Nd (M t : Or) : Prop := t < M ∧ KK M t

lemma Nd.intro {M t w : Or} (ht : t < M) (hw : w < M) (hD : D t w)
    (h : ∀ k < pr 2 M, C t w k → rk M (ch t w k) < rk M t ∧ Nd M (ch t w k)) : Nd M t :=
  ⟨ht, (kk ht).2 ⟨w, hw, ⟨hD, fun k hk hC => ⟨(h k hk hC).2.1, (h k hk hC).1⟩⟩, fun k hk hC => (h k hk hC).2.2⟩⟩

lemma n34 : (3 : Or) < 4 := by exact_mod_cast (by norm_num : (3 : ℕ) < 4)

/-- The nodes for the values of a recursive function. -/
lemma compl_F {M : Or} {a z : Tm} {E i V : Or} (hV : ∀ u ≤ i, FF a E u ≤ V)
    (hM : tup 3 (num (.prec a z)) E i V + 1 ≤ M) (hP : pr i V + 1 ≤ M)
    (h : ∀ u ≤ i, Nd M (tup 3 (num a) (pr (⨆ w : Iio u, FF a E w.1) (pr u E)) 0 (FF a E u))) :
    ∀ u ≤ i, Nd M (tup 1 (num (.prec a z)) E u (FF a E u)) := by
  have n10 : (1 : Or) ≠ 0 := one_ne_zero
  have n13 : (1 : Or) < 3 := one_lt_three'
  have n23 : (2 : Or) < 3 := two_lt_three'
  have n03 : (0 : Or) < 3 := zero_lt_one.trans n13
  have ha : ((num a : ℕ) : Or) < num (.prec a z) := by
    rw [nprec]; exact (lt_pr1 _ _).trans (lt_pr2 _ _)
  have hT : ∀ {g u y : Or}, g ≤ 3 → u ≤ i → y ≤ V → tup g (num (.prec a z)) E u y < M := fun hg hu hy =>
    (lt_add_one_iff.2 (tup_mono hg le_rfl le_rfl hu hy)).trans_le hM
  have hVM : V < M := (y_lt _ _ _ _ _).trans (hT le_rfl le_rfl le_rfl)
  intro u
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    intro hu
    have hs : ⨆ w : Iio u, FF a E w.1 ≤ V := sup_le fun w hw => hV w (hw.le.trans hu)
    have e0 : fs ((num (.prec a z) : ℕ) : Or) = 5 := by rw [nprec, fs_pr]
    have e1 : fs (sn ((num (.prec a z) : ℕ) : Or)) = num a := by rw [nprec, sn_pr, fs_pr]
    refine Nd.intro (w := ⨆ w : Iio u, FF a E w.1) (hT n13.le hu (hV u hu)) (hs.trans_lt hVM) (by simp [D, tg_tup]) ?_
    intro k _ hC
    simp only [C, tg_tup, tu_tup] at hC
    have hC' : fs k = 0 ∨ (fs k = 1 ∧ sn k < u) ∨ (fs k = 2 ∧ sn k < ⨆ w : Iio u, FF a E w.1) := by
      simpa using hC
    rcases hC' with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [show ch (tup 1 (num (.prec a z)) E u (FF a E u)) (⨆ w : Iio u, FF a E w.1) k =
        tup 3 (num a) (pr (⨆ w : Iio u, FF a E w.1) (pr u E)) 0 (FF a E u) by
          simp [ch, cif, tg_tup, te_tup, tE_tup, tu_tup, ty_tup, h1, e1]]
      exact ⟨rkA ha zero_le n34, h u hu⟩
    · rw [show ch (tup 1 (num (.prec a z)) E u (FF a E u)) (⨆ w : Iio u, FF a E w.1) k =
        tup 2 (num (.prec a z)) E (sn k) (⨆ w : Iio u, FF a E w.1) by
          simp [ch, cif, tg_tup, te_tup, tE_tup, tu_tup, ty_tup, h1]]
      have h3 : sn k ≤ i := h2.le.trans hu
      refine ⟨rkC h2 n13.ne n23.ne (n23.trans n34), Nd.intro (w := FF a E (sn k)) (hT n23.le h3 hs) ((hV _ h3).trans_lt hVM) ?_ ?_⟩
      · have h4 : FF a E (sn k) < (⨆ w : Iio u, FF a E w.1) + 1 := lt1 (le_sup (FF a E) h2)
        exact Or.inr (Or.inr (Or.inl ⟨tg_tup _ _ _ _ _, by rw [ty_tup]; exact h4⟩))
      · intro k' _ _
        rw [show ch (tup 2 (num (.prec a z)) E (sn k) (⨆ w : Iio u, FF a E w.1)) (FF a E (sn k)) k' =
          tup 1 (num (.prec a z)) E (sn k) (FF a E (sn k)) by simp [ch, cif, tg_tup, te_tup, tE_tup, tu_tup]]
        exact ⟨rkD one_lt_two' n23.ne n13.ne, ih _ h2 h3⟩
    · rw [show ch (tup 1 (num (.prec a z)) E u (FF a E u)) (⨆ w : Iio u, FF a E w.1) k =
        tup 0 (num (.prec a z)) E u (sn k) by
          simp [ch, cif, tg_tup, te_tup, tE_tup, tu_tup, ty_tup, h1]]
      obtain ⟨w', hw', h3⟩ := lt_sup.1 h2
      have h4 : w' ≤ i := hw'.le.trans hu
      refine ⟨rkD zero_lt_one n13.ne n03.ne, Nd.intro (w := pr w' (FF a E w')) (hT zero_le hu (h2.le.trans hs))
        ((lt_add_one_iff.2 (pr_mono h4 (hV _ h4))).trans_le hP) ?_ ?_⟩
      · exact Or.inr (Or.inr (Or.inr ⟨tg_tup _ _ _ _ _, by rw [tu_tup, fs_pr]; exact hw', by rw [ty_tup, sn_pr]; exact h3⟩))
      · intro k' _ _
        rw [show ch (tup 0 (num (.prec a z)) E u (sn k)) (pr w' (FF a E w')) k' =
          tup 1 (num (.prec a z)) E w' (FF a E w') by simp [ch, cif, tg_tup, te_tup, tE_tup, fs_pr, sn_pr]]
        exact ⟨rkC hw' n03.ne n13.ne (n13.trans n34), ih _ hw' h4⟩

/-- A bound for the node of the value of c. -/
noncomputable def Bd (c : Tm) (E : Or) : Or := tup 3 (num c) E 0 (eval c (dec E)) + 1

/-- A bound for the evaluation tree is primitive recursive. -/
lemma compl (c : Tm) : ∃ β : Or → Or, (Pr fun v => β (v 0)) ∧ ∀ E M, β E ≤ M → Nd M (tup 3 (num c) E 0 (eval c (dec E))) := by
  have hB : ∀ c : Tm, Pr fun v => Bd c (v 0) := fun c =>
    (Pr.three.tup (Pr.nat _) (pv 0) Pr.zero (Pr.evd c (pv 0))).succ
  have lt' : ∀ {x M : Or}, x + 1 ≤ M → x < M := fun h => (lt_add_one _).trans_le h
  induction c with
  | vz =>
    refine ⟨Bd .vz, hB .vz, fun E M h => ?_⟩
    have e0 : fs ((num .vz : ℕ) : Or) = 0 := by rw [nvz, fs_pr]
    refine Nd.intro (w := 0) (lt' h) (lt_of_le_of_lt zero_le (lt' h)) ?_ ?_
    · exact Or.inl ⟨tg_tup _ _ _ _ _, Or.inl ⟨by rw [te_tup]; exact e0, by rw [ty_tup, tE_tup]; rfl⟩⟩
    · intro k _ hC
      simp [C, tg_tup, te_tup, e0] at hC
  | zero =>
    refine ⟨Bd .zero, hB .zero, fun E M h => ?_⟩
    have e0 : fs ((num .zero : ℕ) : Or) = 2 := by rw [nzero, fs_pr]
    refine Nd.intro (w := 0) (lt' h) (lt_of_le_of_lt zero_le (lt' h)) ?_ ?_
    · exact Or.inl ⟨tg_tup _ _ _ _ _, Or.inr (Or.inr (Or.inl ⟨by rw [te_tup]; exact e0, by rw [ty_tup]; rfl⟩))⟩
    · intro k _ hC
      simp [C, tg_tup, te_tup, e0] at hC
  | sh c ih =>
    obtain ⟨β, h1, h2⟩ := ih
    refine ⟨fun E => β (sn E) + Bd (.sh c) E, (h1.sub (g := fun _ v => sn (v 0)) fun _ => (pv 0).sn).add (hB (.sh c)), fun E M h => ?_⟩
    have h3 := lt' (le_add_self.trans h)
    have e0 : fs ((num (.sh c) : ℕ) : Or) = 1 := by rw [nsh, fs_pr]
    have e1 : sn ((num (.sh c) : ℕ) : Or) = num c := by rw [nsh, sn_pr]
    refine Nd.intro (w := 0) h3 (lt_of_le_of_lt zero_le h3) (by simp [D, tg_tup, te_tup, e0]) ?_
    intro k _ _
    rw [show ch (tup 3 (num (.sh c)) E 0 (eval (.sh c) (dec E))) 0 k = tup 3 (num c) (sn E) 0 (eval c (dec (sn E))) by
      simp [ch, cif, tg_tup, te_tup, tE_tup, ty_tup, e0, e1]; rfl]
    exact ⟨rkA (by rw [nsh]; exact lt_pr2 _ _) zero_le n34, h2 _ _ (le_self_add.trans h)⟩
  | succ c ih =>
    obtain ⟨β, h1, h2⟩ := ih
    refine ⟨fun E => β E + Bd (.succ c) E, h1.add (hB (.succ c)), fun E M h => ?_⟩
    have h3 := lt' (le_add_self.trans h)
    have e0 : fs ((num (.succ c) : ℕ) : Or) = 3 := by rw [nsucc, fs_pr]
    have e1 : sn ((num (.succ c) : ℕ) : Or) = num c := by rw [nsucc, sn_pr]
    refine Nd.intro (w := eval c (dec E)) h3 (((lt_add_one _).trans (y_lt _ _ _ _ _)).trans h3) ?_ ?_
    · exact Or.inl ⟨tg_tup _ _ _ _ _, Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [te_tup]; exact e0, by rw [ty_tup]; rfl⟩)))⟩
    intro k _ _
    rw [show ch (tup 3 (num (.succ c)) E 0 (eval (.succ c) (dec E))) (eval c (dec E)) k = tup 3 (num c) E 0 (eval c (dec E)) by
      simp [ch, cif, tg_tup, te_tup, tE_tup, e0, e1]]
    exact ⟨rkA (by rw [nsucc]; exact lt_pr2 _ _) zero_le n34, h2 _ _ (le_self_add.trans h)⟩
  | cas a b c d ha hb hc hd =>
    obtain ⟨βa, a1, a2⟩ := ha
    obtain ⟨βb, b1, b2⟩ := hb
    obtain ⟨βc, c1, c2⟩ := hc
    obtain ⟨βd, d1, d2⟩ := hd
    refine ⟨fun E => βa E + (βb E + (βc E + (βd E + ((pr (eval c (dec E)) (eval d (dec E)) + 1) + Bd (.cas a b c d) E)))),
      a1.add (b1.add (c1.add (d1.add (((Pr.evd c (pv 0)).pr (Pr.evd d (pv 0))).succ.add (hB (.cas a b c d)))))), fun E M h => ?_⟩
    have ka := a2 E M (le_self_add.trans h)
    replace h := le_add_self.trans h
    have kb := b2 E M (le_self_add.trans h)
    replace h := le_add_self.trans h
    have kc := c2 E M (le_self_add.trans h)
    replace h := le_add_self.trans h
    have kd := d2 E M (le_self_add.trans h)
    replace h := le_add_self.trans h
    have hw := lt' (le_self_add.trans h)
    have h3 := lt' (le_add_self.trans h)
    have e0 : fs ((num (.cas a b c d) : ℕ) : Or) = 4 := by rw [ncas, fs_pr]
    have e1 : fs (sn ((num (.cas a b c d) : ℕ) : Or)) = num a := by rw [ncas, sn_pr, fs_pr]
    have e2 : fs (sn (sn ((num (.cas a b c d) : ℕ) : Or))) = num b := by rw [ncas, sn_pr, sn_pr, fs_pr]
    have e3 : fs (sn (sn (sn ((num (.cas a b c d) : ℕ) : Or)))) = num c := by rw [ncas, sn_pr, sn_pr, sn_pr, fs_pr]
    have e4 : sn (sn (sn (sn ((num (.cas a b c d) : ℕ) : Or)))) = num d := by rw [ncas, sn_pr, sn_pr, sn_pr, sn_pr]
    have la : ((num a : ℕ) : Or) < num (.cas a b c d) := by rw [ncas]; exact (lt_pr1 _ _).trans (lt_pr2 _ _)
    have lb : ((num b : ℕ) : Or) < num (.cas a b c d) := by
      rw [ncas]; exact (lt_pr1 _ _).trans ((lt_pr2 _ _).trans (lt_pr2 _ _))
    have lc : ((num c : ℕ) : Or) < num (.cas a b c d) := by
      rw [ncas]; exact (lt_pr1 _ _).trans ((lt_pr2 _ _).trans ((lt_pr2 _ _).trans (lt_pr2 _ _)))
    have ld : ((num d : ℕ) : Or) < num (.cas a b c d) := by
      rw [ncas]; exact (lt_pr2 _ _).trans ((lt_pr2 _ _).trans ((lt_pr2 _ _).trans (lt_pr2 _ _)))
    refine Nd.intro h3 hw (by simp [D, tg_tup, te_tup, e0]) ?_
    intro k _ _
    by_cases k0 : k = 0
    · rw [show ch (tup 3 (num (.cas a b c d)) E 0 (eval (.cas a b c d) (dec E))) (pr (eval c (dec E)) (eval d (dec E))) k =
        tup 3 (num c) E 0 (eval c (dec E)) by simp [ch, cif, tg_tup, te_tup, tE_tup, e0, e3, k0, fs_pr]]
      exact ⟨rkA lc zero_le n34, kc⟩
    by_cases k1 : k = 1
    · rw [show ch (tup 3 (num (.cas a b c d)) E 0 (eval (.cas a b c d) (dec E))) (pr (eval c (dec E)) (eval d (dec E))) k =
        tup 3 (num d) E 0 (eval d (dec E)) by simp [ch, cif, tg_tup, te_tup, tE_tup, e0, e4, k1, sn_pr]]
      exact ⟨rkA ld zero_le n34, kd⟩
    by_cases hlt : eval c (dec E) < eval d (dec E)
    · rw [show ch (tup 3 (num (.cas a b c d)) E 0 (eval (.cas a b c d) (dec E))) (pr (eval c (dec E)) (eval d (dec E))) k =
        tup 3 (num a) E 0 (eval a (dec E)) by
          simp [ch, cif, tg_tup, te_tup, tE_tup, ty_tup, e0, e1, k0, k1, fs_pr, sn_pr, hlt, eval]]
      exact ⟨rkA la zero_le n34, ka⟩
    · rw [show ch (tup 3 (num (.cas a b c d)) E 0 (eval (.cas a b c d) (dec E))) (pr (eval c (dec E)) (eval d (dec E))) k =
        tup 3 (num b) E 0 (eval b (dec E)) by
          simp [ch, cif, tg_tup, te_tup, tE_tup, ty_tup, e0, e2, k0, k1, fs_pr, sn_pr, hlt, eval]]
      exact ⟨rkA lb zero_le n34, kb⟩
  | prec a z ha hz =>
    obtain ⟨βa, a1, a2⟩ := ha
    obtain ⟨βz, z1, z2⟩ := hz
    have pF : ∀ {E u : (ℕ → Or) → Or}, Pr E → Pr u → Pr fun v => FF a (E v) (u v) := by
      intro E u hE hu
      have h1 : Pr fun v => FF a (v 0) (v 1) := by
        refine Pr.prec (g := fun w => eval a (cons (w 0) (cons (w 1) (dec (w 2))))) (z := fun v => v 1) ?_ (pv 1)
        exact Pr.sub (f := eval a) ⟨a, fun _ => rfl⟩ (g := fun n w => cons (w 0) (cons (w 1) (dec (w 2))) n) fun n =>
          match n with
          | 0 => pv 0
          | 1 => pv 1
          | n + 2 => (pv 2).dec n
      exact h1.sub (g := fun n => match n with | 0 => E | _ => u) fun n => by cases n; exacts [hE, hu]
    have pi := Pr.evd z (pv 0)
    have pV : Pr fun v => ⨆ u : Iio (eval z (dec (v 0)) + 1), FF a (v 0) u.1 :=
      Pr.sup (h := fun w => FF a (w 1) (w 0)) (pF (pv 1) (pv 0)) pi.succ
    have pA : Pr fun v => ⨆ u : Iio (eval z (dec (v 0)) + 1), βa (pr (⨆ w : Iio u.1, FF a (v 0) w.1) (pr u.1 (v 0))) :=
      Pr.sup (h := fun w => βa (pr (⨆ x : Iio (w 0), FF a (w 1) x.1) (pr (w 0) (w 1))))
        (a1.sub (g := fun _ w => pr (⨆ x : Iio (w 0), FF a (w 1) x.1) (pr (w 0) (w 1))) fun _ =>
          (Pr.sup (h := fun w => FF a (w 2) (w 0)) (pF (pv 2) (pv 0)) (pv 0)).pr ((pv 0).pr (pv 1))) pi.succ
    refine ⟨fun E => βz E + ((⨆ u : Iio (eval z (dec E) + 1), βa (pr (⨆ w : Iio u.1, FF a E w.1) (pr u.1 E))) +
      ((pr (eval z (dec E)) (⨆ u : Iio (eval z (dec E) + 1), FF a E u.1) + 1) +
        (tup 3 (num (.prec a z)) E (eval z (dec E)) (⨆ u : Iio (eval z (dec E) + 1), FF a E u.1) + 1))),
      z1.add (pA.add ((pi.pr pV).succ.add (Pr.three.tup (Pr.nat _) (pv 0) pi pV).succ)), fun E M h => ?_⟩
    have kz := z2 E M (le_self_add.trans h)
    replace h := le_add_self.trans h
    have kA := le_self_add.trans h
    replace h := le_add_self.trans h
    have kP := le_self_add.trans h
    have kT := le_add_self.trans h
    have hV : ∀ u ≤ eval z (dec E), FF a E u ≤ ⨆ u : Iio (eval z (dec E) + 1), FF a E u.1 := fun u hu =>
      le_sup (FF a E) (lt1 hu)
    have kF := compl_F hV kT kP fun u hu => by
      have h1 := a2 (pr (⨆ w : Iio u, FF a E w.1) (pr u E)) M
        ((le_sup (fun u => βa (pr (⨆ w : Iio u, FF a E w.1) (pr u E))) (lt1 hu)).trans kA)
      rwa [← FF_eq] at h1
    have e0 : fs ((num (.prec a z) : ℕ) : Or) = 5 := by rw [nprec, fs_pr]
    have e2 : sn (sn ((num (.prec a z) : ℕ) : Or)) = num z := by rw [nprec, sn_pr, sn_pr]
    have hi : eval z (dec E) < M := (u_lt _ _ _ _ _).trans (lt' kT)
    refine Nd.intro (w := eval z (dec E)) ((tup_mono le_rfl le_rfl le_rfl zero_le (hV _ le_rfl)).trans_lt (lt' kT)) hi
      (by simp [D, tg_tup, te_tup, e0]) ?_
    intro k _ _
    by_cases k0 : k = 0
    · rw [show ch (tup 3 (num (.prec a z)) E 0 (eval (.prec a z) (dec E))) (eval z (dec E)) k =
        tup 3 (num z) E 0 (eval z (dec E)) by simp [ch, cif, tg_tup, te_tup, tE_tup, e0, e2, k0]]
      exact ⟨rkA (by rw [nprec]; exact (lt_pr2 _ _).trans (lt_pr2 _ _)) zero_le n34, kz⟩
    · rw [show ch (tup 3 (num (.prec a z)) E 0 (eval (.prec a z) (dec E))) (eval z (dec E)) k =
        tup 1 (num (.prec a z)) E (eval z (dec E)) (FF a E (eval z (dec E))) by
          simp [ch, cif, tg_tup, te_tup, tE_tup, ty_tup, e0, k0]; rfl]
      exact ⟨rkB hi, kF _ le_rfl⟩

/-! ### Terms and primitive recursive functions -/

lemma PR.toPr {n : ℕ} {f : (Fin n → Or) → Or} (h : PR f) : Pr fun v => f fun i => v i := by
  induction h with
  | zero n => exact Pr.zero
  | proj i => exact pv i
  | succ => exact (pv 0).succ
  | cond => exact (pv 0).cas (pv 1) (pv 2) (pv 3)
  | @comp m n f g _ _ ihf ihg =>
    have h1 := ihf.sub (g := fun k v => if h : k < m then g ⟨k, h⟩ fun i => v i else 0) fun k => by
      by_cases h : k < m
      · simp only [h, dif_pos]; exact ihg ⟨k, h⟩
      · simp only [h, dif_neg, not_false_iff]; exact Pr.zero
    refine h1.congr fun v => ?_
    congr 1
    funext i
    simp only [i.2, dif_pos]
  | @recu n g _ ih =>
    refine ((ih.ren fun k => match k with | 0 => 0 | 1 => 1 | k + 2 => k + 3).prec (pv 0)).congr fun v => ?_
    show recF _ _ = recF _ _
    congr 1
    funext s u
    congr 1
    funext i
    refine Fin.cases rfl (fun i => Fin.cases rfl (fun i => ?_) i) i
    rfl

/-- The assignment given by a choice of arguments. -/
def asg {n : ℕ} (σ : ℕ → Option (Fin n)) (v : Fin n → Or) (k : ℕ) : Or :=
  match σ k with
  | none => 0
  | some i => v i

lemma eval_PR (t : Tm) : ∀ (n : ℕ) (σ : ℕ → Option (Fin n)), PR fun v : Fin n → Or => eval t (asg σ v) := by
  induction t with
  | vz =>
    intro n σ
    show PR fun v => asg σ v 0
    unfold asg
    cases σ 0 with
    | none => exact PR.zero n
    | some i => exact PR.proj i
  | sh t ih => intro n σ; exact ih n fun k => σ (k + 1)
  | zero => intro n σ; exact PR.zero n
  | succ t ih => intro n σ; exact PR.comp (g := fun _ => _) PR.succ fun _ => ih n σ
  | cas a b c d ha hb hc hd =>
    intro n σ
    have h := PR.comp (g := ![fun v : Fin n → Or => eval a (asg σ v), fun v => eval b (asg σ v), fun v => eval c (asg σ v),
      fun v => eval d (asg σ v)]) PR.cond (fun i => by fin_cases i; exacts [ha n σ, hb n σ, hc n σ, hd n σ])
    exact h
  | prec g z hg hz =>
    intro n σ
    have h1 := (hg (n + 2) fun k => match k with
      | 0 => some 0
      | 1 => some 1
      | k + 2 => (σ k).map fun i => i.succ.succ).recu
    have h2 := PR.comp (g := fun i : Fin (n + 1) => Fin.cases (motive := fun _ => (Fin n → Or) → Or)
      (fun v => eval z (asg σ v)) (fun i v => v i) i) h1 (fun i => by
        refine Fin.cases ?_ (fun i => ?_) i
        · exact hz n σ
        · exact PR.proj i)
    convert h2 using 1
    funext v
    show recF _ _ = recF _ _
    congr 1
    funext s u
    congr 1
    funext k
    rcases k with _ | _ | k
    · rfl
    · rfl
    · show asg σ v k = _
      unfold asg
      simp only
      cases σ k <;> rfl

lemma Pr.toPR {f : (ℕ → Or) → Or} (h : Pr f) (n : ℕ) : PR fun v : Fin n → Or => f fun k => if h : k < n then v ⟨k, h⟩ else 0 := by
  obtain ⟨t, ht⟩ := h
  have h1 := eval_PR t n fun k => if h : k < n then some ⟨k, h⟩ else none
  convert h1 using 1
  funext v
  rw [ht]
  congr 1
  funext k
  unfold asg
  by_cases h : k < n <;> simp [h]

theorem main :
    -- the numbering gives exactly the primitive recursive functions of one variable
    (∀ f : Ordinal.{0} → Ordinal.{0}, PR (fun v : Fin 1 → Ordinal.{0} => f (v 0)) ↔ ∃ c, fn c = f) ∧
    Function.Injective num ∧
    -- the normal form theorem
    ∃ T : (Fin 4 → Ordinal.{0}) → Ordinal.{0}, PR T ∧ ∀ c x y,
      (fn c x = y ↔ ∃ z, T ![(num c : Ordinal.{0}), x, y, z] ≠ 0) ∧
      ∀ a, Closed a → x < a → fn c x = y → ∃ z < a, T ![(num c : Ordinal.{0}), x, y, z] ≠ 0 := by
  classical
  have hd : ∀ x : Or, dec (pr x 0) = cons x fun _ => 0 := fun x => by rw [dec_pr, dec_zero]
  have hT : Rl fun v => tup 3 (v 0) (pr (v 1) 0) 0 (v 2) < v 3 ∧ KK (v 3) (tup 3 (v 0) (pr (v 1) 0) 0 (v 2)) := by
    have h1 := Pr.three.tup (pv 0) ((pv 1).pr Pr.zero) Pr.zero (pv 2)
    exact (Rl.lt h1 (pv 3)).and (rlKK.sub (g := fun n v => match n with
      | 0 => v 3
      | _ => tup 3 (v 0) (pr (v 1) 0) 0 (v 2)) fun n => by cases n; exacts [pv 3, h1])
  have key : ∀ c x, ∃ β : Or → Or, (Pr fun v => β (v 0)) ∧
      Nd (β x) (tup 3 (num c) (pr x 0) 0 (fn c x)) := by
    intro c x
    obtain ⟨β, h1, h2⟩ := compl c
    refine ⟨fun x => β (pr x 0), h1.sub (g := fun _ v => pr (v 0) 0) fun _ => (pv 0).pr Pr.zero, ?_⟩
    have h3 := h2 (pr x 0) _ le_rfl
    rwa [hd] at h3
  refine ⟨fun f => ⟨fun h => ?_, ?_⟩, num_inj, _, hT.toPR 4, fun c x y => ?_⟩
  · obtain ⟨t, ht⟩ := PR.toPr h
    exact ⟨t, funext fun x => ht _⟩
  · rintro ⟨c, rfl⟩
    have h := eval_PR c 1 fun k => match k with
      | 0 => some 0
      | _ => none
    convert h using 1
    funext v
    unfold fn
    congr 1
    funext k
    cases k <;> rfl
  · have hz : ∀ z : Or, (if Nd z (tup 3 (num c) (pr x 0) 0 y) then (1 : Or) else 0) ≠ 0 ↔ Nd z (tup 3 (num c) (pr x 0) 0 y) := by
      intro z; split_ifs with h <;> simp [h]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro rfl
      obtain ⟨β, _, h⟩ := key c x
      exact ⟨β x, (hz _).2 h⟩
    · rintro ⟨z, h⟩
      have h1 := (hz z).1 h
      have h2 := sound _ h1.1 h1.2
      rw [S_tup] at h2
      have h3 := h2.1 rfl c rfl
      rwa [hd] at h3
    · rintro a ha hx rfl
      obtain ⟨β, h1, h⟩ := key c x
      refine ⟨β x, ?_, (hz _).2 h⟩
      exact ha 1 _ (h1.toPR 1) (fun _ => x) fun _ => hx

end OMA.P_mo_278214

theorem OMA.solution : type_of% @OMA.S_mo_278214.main := by
  exact OMA.P_mo_278214.main
