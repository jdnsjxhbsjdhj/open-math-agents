import OMAStatements.S_mo_504279
open OMA.S_mo_504279
namespace OMA_Helpers
lemma threshold (m d : ℕ) : km m ≤ d ↔ 3^m < 2^d := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : 0 < Real.log 3 := Real.log_pos (by norm_num)
  unfold km
  rw [← Nat.lt_succ_iff, Nat.floor_lt (by positivity)]
  have e : (3:ℕ)^m < 2^d ↔ (3:ℝ)^m < 2^d := by norm_cast
  rw [e]
  symm
  rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow,
    Real.log_pow, Nat.cast_succ, add_comm (1:ℝ), add_lt_add_iff_right, div_lt_iff₀ hp]

lemma before {m d : ℕ} (h : d < km m) : 2^d ≤ 3^m :=
  le_of_not_gt fun e => (threshold m d).mpr e |>.not_gt h

lemma grow (m : ℕ) : km m < km (m+1) := by
  by_contra! h
  have a := (threshold _ _).mp h
  have b : 0 < km m := by
    by_contra! e
    have := (threshold _ _).mp e
    simp at this
  have c := before (m := m) (d := km m - 1) (by omega)
  rw [show km m = km m - 1 + 1 by omega, pow_succ, pow_succ] at a
  omega

lemma stepK (m : ℕ) : km m + incr m (km m) = km (m+1) := by
  have a := grow m
  have b : km (m+1) ≤ km m + 2 := by
    apply (threshold _ _).mpr
    have c := (threshold m (km m)).mp le_rfl
    rw [pow_succ, pow_add]
    omega
  unfold incr
  split <;> rename_i h <;> rw [← threshold] at h <;> omega

lemma k0 : km 0 = 1 := by simp [km]
lemma k1 : km 1 = 2 := by rw [← stepK 0, k0]; decide

inductive Shape : ℕ → ℕ → ℕ → Prop
  | one : Shape 0 1 1
  | cons {t r l g} : Shape t r l → 0 < g →
      Shape (t+1) (3^(t+1) + 2^g*r) (g+l)

lemma odd3 (t : ℕ) : 3^t % 2 = 1 := by
  induction t with
  | zero => decide
  | succ t ih => rw [pow_succ, Nat.mul_mod, ih]

lemma Shape.odd {t r l} (h : Shape t r l) : r % 2 = 1 := by
  cases h with
  | one => decide
  | @cons t r l g _ hg =>
    obtain ⟨g,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
    rw [pow_succ 2, Nat.mul_right_comm, Nat.add_mul_mod_self_right, odd3]

lemma Shape.extend {t r l} (h : Shape t r l) {d : ℕ} (hd : l ≤ d) :
    Shape (t+1) (3*r+2^d) (d+1) := by
  induction h generalizing d with
  | one =>
    simpa using Shape.cons Shape.one hd
  | @cons t r l g h hg ih =>
    have e := Shape.cons (ih (d := d-g) (by omega)) hg
    rw [← add_assoc, Nat.add_sub_of_le (show g ≤ d by omega), mul_add (2^g),
      ← pow_add, Nat.add_sub_of_le (show g ≤ d by omega)] at e
    convert e using 1
    ring

lemma Shape.calcPeel {t r l} (h : Shape t r l) (k : ℕ) :
    peel t r k = k - (l-1) ∧ 0 < l := by
  induction h generalizing k with
  | one => simp [peel]
  | @cons t r l g h hg ih =>
    have hr := h.odd
    have v : padicValNat 2 (2^g*r) = g := by
      rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (by omega), add_zero]
    rw [peel, Nat.add_sub_cancel_left, v, Nat.mul_div_cancel_left _ (by positivity)]
    obtain ⟨e,b⟩ := ih (k-g)
    rw [e]
    omega

inductive Path : ℕ → ℕ → ℕ → Prop
  | start : Path 0 0 0
  | next {m r l d} : Path m r l → l ≤ d → d < km m →
      Path (m+1) (3*r+2^d) (d+1)

lemma Path.bound {m r l} (h : Path m r l) : l ≤ km m := by
  cases h with
  | start => omega
  | @next m r l d _ _ hd => exact le_trans hd (grow m).le

lemma Path.shape {m r l} (h : Path (m+1) r l) : Shape m r l := by
  induction m generalizing r l with
  | zero =>
    cases h with
    | @next _ r l d p _ hd =>
      cases p
      rw [k0] at hd
      obtain rfl : d = 0 := by omega
      exact Shape.one
  | succ m ih =>
    cases h with
    | next p a _ => exact (ih p).extend a

lemma stages (t : ℕ) : (stage t).2 = km (t+1) ∧
    ∀ x, x ∈ (stage t).1 ↔ ∃ l, Path (t+1) x l := by
  induction t with
  | zero =>
    refine ⟨k1.symm, fun x => ?_⟩
    simp only [stage, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨1, Path.next (d := 0) Path.start le_rfl (by rw [k0]; decide)⟩
    · rintro ⟨l,h⟩
      cases h.shape
      rfl
  | succ t ih =>
    rw [stage]
    refine ⟨by dsimp only; rw [ih.1, stepK], fun x => ?_⟩
    simp only [List.mem_flatMap, ih.1, ih.2, children, Nat.add_sub_cancel,
      List.mem_map, List.mem_range', one_mul]
    constructor
    · rintro ⟨r,⟨l,h⟩,j,⟨i,hi,rfl⟩,rfl⟩
      obtain ⟨e,b⟩ := h.shape.calcPeel (km (t+1))
      have c := h.bound
      rw [e] at hi ⊢
      exact ⟨_, Path.next h (by omega) (by omega)⟩
    · rintro ⟨l,h⟩
      cases h with
      | @next _ r l d p a b =>
        obtain ⟨e,c⟩ := p.shape.calcPeel (km (t+1))
        refine ⟨r,⟨l,p⟩,1+(d-l),⟨d-l,?_,rfl⟩,?_⟩
        · rw [e]; omega
        · rw [e, show km (t+1) - (km (t+1) - (l-1)) + (1+(d-l)) = d by omega]

lemma residue (m d r n : ℕ) :
    ((-(r : ZMod (2^d))) * ((3 : ZMod (2^d))^m)⁻¹).val = n % 2^d ↔
      2^d ∣ 3^m*n+r := by
  have inv := ZMod.coe_mul_inv_eq_one (3^m) ((show Nat.Coprime 3 2 by decide).pow m d)
  push_cast at inv
  rw [← ZMod.val_natCast, (ZMod.val_injective _).eq_iff, ← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor
  · intro h
    rw [← h, mul_left_comm, inv, mul_one, neg_add_cancel]
  · intro h
    rw [← eq_neg_of_add_eq_zero_left h, mul_comm ((3 : ZMod (2^d))^m), mul_assoc,
      inv, mul_one]

lemma rows (m a : ℕ) : a ∈ row m ↔ a < 2^km m ∧
    ∃ r l, Path m r l ∧ 2^km m ∣ 3^m*a+r := by
  cases m with
  | zero =>
    simp only [row, if_pos (show 0 < 1 by decide), List.mem_singleton, k0, pow_one, pow_zero, one_mul]
    constructor
    · rintro rfl
      exact ⟨by decide,0,0,Path.start,by decide⟩
    · rintro ⟨h,r,l,p,b⟩
      cases p
      omega
  | succ t =>
    unfold row
    rw [if_neg (Nat.not_lt_of_ge (Nat.succ_pos t)), Nat.add_sub_cancel, (stages t).1]
    simp only [List.mem_mergeSort, List.mem_map, (stages t).2]
    constructor
    · rintro ⟨r,⟨l,h⟩,e⟩
      have ha : a < 2^km (t+1) := by rw [← e]; exact ZMod.val_lt _
      refine ⟨ha,r,l,h,(residue _ _ _ _).mp ?_⟩
      rwa [Nat.mod_eq_of_lt ha]
    · rintro ⟨ha,r,l,h,e⟩
      exact ⟨r,⟨l,h⟩,by simpa [Nat.mod_eq_of_lt ha] using (residue _ _ _ _).mpr e⟩

lemma modrow (m n : ℕ) : n % 2^km m ∈ row m ↔
    ∃ r l, Path m r l ∧ 2^km m ∣ 3^m*n+r := by
  rw [rows, and_iff_right (Nat.mod_lt _ (by positivity))]
  simp only [← residue, Nat.mod_mod]

def Run (n m d r : ℕ) : Prop :=
  3^m*n+r = 2^d*s^[d+m] n ∧ ∀ j < d+m, 0 < j → n < s^[j] n

lemma higher {n m d r : ℕ} (h : Run n m d r) (hd : d < km m)
    (hp : 0 < r) : n < s^[d+m] n := by
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^d))
  rw [← h.1]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (before hd)) (by omega)

lemma halve {n m d r : ℕ} (h : Run n m d r) (hd : d < km m)
    (hp : 0 < r) (dv : 2^(d+1) ∣ 3^m*n+r) : Run n m (d+1) r := by
  have b := h.1
  rw [b, pow_succ] at dv
  have e := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^d) dv
  rw [Run, show d+1+m = d+m+1 by omega, Function.iterate_succ_apply', s,
    if_pos (Nat.mod_eq_zero_of_dvd e), pow_succ, mul_assoc, Nat.mul_div_cancel' e]
  refine ⟨b, fun j hj hj' => ?_⟩
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|a
  · exact higher h hd hp
  · exact h.2 j a hj'

lemma realize {m r l : ℕ} (p : Path m r l) (n d : ℕ) (a : l ≤ d) (b : d ≤ km m)
    (dv : 2^d ∣ 3^m*n+r) : Run n m d r := by
  induction p generalizing d with
  | start =>
    rw [k0] at b
    interval_cases d
    · simp [Run]
    · simp only [pow_one, pow_zero, one_mul, add_zero] at dv
      simp [Run, s, Nat.mod_eq_zero_of_dvd dv, Nat.mul_div_cancel' dv]
  | @next m r l e p hl he ih =>
    have eq : 3^(m+1)*n+(3*r+2^e) = 3*(3^m*n+r)+2^e := by ring
    have base : Run n (m+1) e (3*r+2^e) := by
      have v := dvd_trans (pow_dvd_pow 2 (show e ≤ d by omega)) dv
      rw [eq, Nat.dvd_add_left (dvd_refl _)] at v
      have u := ih e hl he.le (((show Nat.Coprime 2 3 by decide).pow_left e).dvd_of_dvd_mul_left v)
      have v' := dvd_trans (pow_dvd_pow 2 a) dv
      rw [eq, u.1, pow_succ, mul_left_comm, ← mul_add_one] at v'
      have w := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^e) v'
      unfold Run
      rw [← add_assoc e m, Function.iterate_succ_apply', s, if_neg (by omega),
        eq, u.1, mul_left_comm 3, mul_add_one]
      refine ⟨rfl, fun j hj hj' => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|z
      · apply higher u he
        cases p with
        | start => rw [k0] at he; omega
        | next => positivity
      · exact u.2 j z hj'
    clear ih
    have aux : ∀ i, e ≤ i → i ≤ d → Run n (m+1) i (3*r+2^e) := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact fun _ => base
      | succ i _ ind =>
        intro h
        exact halve (ind (by omega)) (by omega) (by positivity)
          (dvd_trans (pow_dvd_pow 2 h) dv)
    exact aux d (by omega) le_rfl

lemma drop {m r n y : ℕ} (a : r < n) (b : 3^m*n+r = 2^km m*y) : y < n := by
  have h := (threshold m (km m)).mp le_rfl
  have c := Nat.mul_le_mul_right n h
  rw [Nat.succ_mul] at c
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^km m))
  omega

lemma trace {n T : ℕ} (hn : 4^T < n) (ht : IsStoppingTime n T) (j : ℕ) (hj : j ≤ T) :
    ∃ m d r l, Path m r l ∧ d+m = j ∧ d ≤ km m ∧
      l ≤ d+1 ∧ (l ≤ d ∨ s^[j] n % 2 = 0) ∧ r < 4^j ∧ 3^m*n+r = 2^d*s^[j] n := by
  induction j with
  | zero => exact ⟨0,0,0,0,Path.start,rfl,Nat.zero_le _,by decide,Or.inl le_rfl,by decide,by simp⟩
  | succ j ih =>
    obtain ⟨m,d,r,l,p,t,b,q,c,v,e⟩ := ih (by omega)
    have h : d < km m := by
      by_contra! h
      obtain rfl := le_antisymm b h
      exact ht.2 j hj (drop (v.trans_le ((Nat.pow_le_pow_right (by decide) (by omega : j ≤ T)).trans hn.le)) e)
    rw [Function.iterate_succ_apply', s]
    split
    · rename_i ev
      refine ⟨m,d+1,r,l,p,by omega,h,by omega,Or.inl q,by rw [pow_succ]; omega,?_⟩
      · rw [pow_succ, mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ev), e]
    · rename_i od
      refine ⟨m+1,d,3*r+2^d,d+1,p.next (c.resolve_right od) h,by omega,
        (h.trans (grow m)).le,le_rfl,Or.inr (by omega),?_,?_⟩
      · have u : 2^d ≤ 4^j := (Nat.pow_le_pow_right (by decide : 0 < 2)
          (by omega : d ≤ j)).trans (Nat.pow_le_pow_left (by decide) j)
        rw [pow_succ]
        omega
      · rw [show 3^(m+1)*n+(3*r+2^d) = 3*(3^m*n+r)+2^d by ring,e]
        ring

lemma recover {m n : ℕ} (hn : 4^(km m+m) < n) (ht : IsStoppingTime n (km m+m)) :
    n % 2^km m ∈ row m := by
  obtain ⟨i,d,r,l,p,t,b,_,_,_,e⟩ := trace hn ht _ le_rfl
  have hd : d = km i := by
    by_contra h
    have u := Nat.mul_le_mul_right n (before (lt_of_le_of_ne b h))
    have v := Nat.mul_lt_mul_of_pos_left ht.1 (by positivity : 0 < 2^d)
    omega
  subst d
  have mono : StrictMono (fun k => km k + k) :=
    strictMono_nat_of_lt_succ fun k => by have := grow k; omega
  obtain rfl : i = m := mono.injective t
  exact (modrow _ _).mpr ⟨r,l,p,_,e⟩

lemma transfer {m a : ℕ} (ha : a ∈ row m) :
    ∃ r, ∀ n : ℕ, n % 2^km m = a → Run n m (km m) r := by
  obtain ⟨b,r,l,p,dv⟩ := (rows _ _).mp ha
  refine ⟨r, fun n h => realize p n _ p.bound le_rfl ?_⟩
  rw [← residue, h, ← Nat.mod_eq_of_lt b, residue]
  exact dv

end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_504279.main := by
  constructor
  · intro m a
    constructor
    · intro ha
      obtain ⟨r,h⟩ := transfer ha
      refine ⟨((rows _ _).mp ha).1,r+1,fun n hn e => ?_⟩
      have u := h n e
      refine ⟨drop hn u.1,fun j hj => ?_⟩
      by_cases z : j = 0
      · simp [z]
      · exact (u.2 j hj (by omega)).not_gt
    · rintro ⟨b,N,h⟩
      let k := N + 4^(km m+m) + 1
      let n := a + k * 2^km m
      have e : n % 2^km m = a := by
        rw [show n = a + k * 2^km m from rfl, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b]
      have v : k ≤ n := le_trans (Nat.le_mul_of_pos_right k (by positivity)) (Nat.le_add_left _ _)
      have hn : N ≤ n := (show N ≤ k from Nat.le_succ_of_le (Nat.le_add_right _ _)).trans v
      have hn' : 4^(km m+m) < n := lt_of_lt_of_le (by unfold k; omega : 4^(km m+m) < k) v
      rw [← e]
      exact recover hn' (h n hn e)
  · intro m n _ ha j hj ht
    obtain ⟨r,h⟩ := transfer ha
    exact (h n rfl).2 j ht hj
