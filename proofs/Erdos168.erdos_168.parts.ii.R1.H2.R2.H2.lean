import OMAReductions.R_Erdos168_erdos_168_parts_ii_R1_H2_R2

/-! Count the increases of the local maximum in each class with fixed part coprime to six. -/
open Finset Erdos168
open scoped Classical
noncomputable section
namespace Cells

def D (a b : ℕ) := 2^a * 3^b
def Smooth (x : ℕ) := ∃ a b, x = D a b
def Root (r : ℕ) := ¬ 2 ∣ r ∧ ¬ 3 ∣ r
instance (r : ℕ) : Decidable (Root r) := by unfold Root; infer_instance
def roots (n : ℕ) := (Icc 1 n).filter Root
def family (n : ℕ) := (IntervalNonTernarySets n).filter (fun S => ∀ x ∈ S, Smooth x)
def L (n : ℕ) := (family n).sup card
def J (n : ℕ) := (Icc 1 n).filter (fun x => L (x-1) < L x)

lemma opt (n : ℕ) : ∃ S ∈ family n, S.card = L n := by
  have h : ∅ ∈ family n := by
    simp [family, mem_IntervalNonTernarySets_iff, NonTernary]
  obtain ⟨s,hs,e⟩ := exists_mem_eq_sup (s := family n) ⟨_,h⟩ card
  exact ⟨s,hs,e.symm⟩


lemma step (n : ℕ) : L n ≤ L (n+1) ∧ L (n+1) ≤ L n + 1 ∧
    (L n < L (n+1) → Smooth (n+1)) := by
  obtain ⟨s,hs,es⟩ := opt n
  obtain ⟨t,ht,et⟩ := opt (n+1)
  simp only [family, mem_filter, mem_IntervalNonTernarySets_iff] at hs ht
  have lo : s ∈ family (n+1) := by
    exact mem_filter.mpr ⟨(mem_IntervalNonTernarySets_iff ..).mpr
      ⟨hs.1.1, hs.1.2.trans (Icc_subset_Icc_right (by omega))⟩,hs.2⟩
  have hi : t.erase (n+1) ∈ family n := by
    refine mem_filter.mpr ⟨(mem_IntervalNonTernarySets_iff ..).mpr ⟨?_,?_⟩,
      fun x hx => ht.2 x (mem_of_mem_erase hx)⟩
    · intro x
      have h := ht.1.1 x
      simp only [mem_erase] 
      tauto
    · intro x hx
      obtain ⟨hne,hx⟩ := mem_erase.mp hx
      have := mem_Icc.mp (ht.1.2 hx)
      exact mem_Icc.mpr (by omega)
  have he : (t.erase (n+1)).card ≤ L n := le_sup hi
  refine ⟨es ▸ (show s.card ≤ L (n+1) from le_sup lo), ?_⟩
  by_cases h : n+1 ∈ t
  · have := card_erase_add_one h
    exact ⟨by omega,fun _ => ht.2 _ h⟩
  · rw [erase_eq_of_notMem h] at he
    omega

lemma jc (n : ℕ) : (J n).card = L n := by
  induction n with
  | zero =>
    obtain ⟨s,h,e⟩ := opt 0
    simp [family, mem_IntervalNonTernarySets_iff] at h
    have hs : s = ∅ := by aesop
    simp [J, ← e, hs]
  | succ n ih =>
    have h := step n
    by_cases e : L n < L (n+1)
    · have eq : J (n+1) = insert (n+1) (J n) := by
        ext x
        simp only [J, mem_filter, mem_Icc, mem_insert]
        by_cases hx : x = n+1
        · subst x; simp [e]
        omega
      rw [eq, card_insert_of_notMem (by simp [J])]
      omega
    · have eq : J (n+1) = J n := by
        ext x
        simp only [J, mem_filter, mem_Icc]
        by_cases hx : x = n+1
        · subst x; simp [e]
        omega
      rw [eq]; omega


lemma rp {r : ℕ} (h : Root r) : 0 < r := Nat.pos_of_ne_zero (by
  intro e; exact h.1 (by simp [e]))

lemma dp (a b : ℕ) : 0 < D a b := by unfold D; positivity

lemma decomp {x : ℕ} (h : 0 < x) : ∃ r d, Root r ∧ Smooth d ∧ r*d = x := by
  obtain ⟨a,y,hy,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd h.ne' 2 (by decide)
  obtain ⟨b,r,hr,f⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show y ≠ 0 by intro g; simp [g] at e; omega) 3 (by decide)
  refine ⟨r,D a b,⟨fun g => hy (f.symm ▸ dvd_mul_of_dvd_right g _),hr⟩,⟨a,b,rfl⟩,?_⟩
  rw [e,f]; unfold D; ring

lemma unique {r s x y : ℕ} (hr : Root r) (hs : Root s)
    (hx : Smooth x) (hy : Smooth y) (e : r*x = s*y) : r = s := by
  have co (u v : ℕ) (hu : Root u) (hv : Smooth v) : u.Coprime v := by
    obtain ⟨a,b,rfl⟩ := hv
    exact (((Nat.prime_two.coprime_iff_not_dvd.mpr hu.1).symm).pow_right a).mul_right
      (((Nat.prime_three.coprime_iff_not_dvd.mpr hu.2).symm).pow_right b)
  exact Nat.dvd_antisymm ((co r y hr hy).dvd_of_dvd_mul_right (e ▸ dvd_mul_right r x))
    ((co s x hs hx).dvd_of_dvd_mul_right (e.symm ▸ dvd_mul_right s y))

def scale (r : ℕ) (s : Finset ℕ) := s.image (r * ·)

lemma sc {r : ℕ} (hr : 0 < r) (s : Finset ℕ) : (scale r s).card = s.card :=
  card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hr h)

def combine (n : ℕ) (f : ℕ → Finset ℕ) :=
  (roots n).biUnion (fun r => scale r (f r))

lemma cc (n : ℕ) (f : ℕ → Finset ℕ) (hf : ∀ r, ∀ x ∈ f r, Smooth x) :
    (combine n f).card = ∑ r ∈ roots n, (f r).card := by
  unfold combine
  rw [card_biUnion]
  · exact sum_congr rfl fun r hr => sc (rp (mem_filter.mp hr).2) _
  intro r hr s hs ne
  apply disjoint_left.mpr
  intro z hz hw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨y,hy,e⟩ := mem_image.mp hw
  exact ne (unique (mem_filter.mp hr).2 (mem_filter.mp hs).2 (hf _ _ hx) (hf _ _ hy) e.symm)


lemma global_eq (n : ℕ) : F n = ∑ r ∈ roots n, L (n/r) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro s hs
    obtain ⟨nt,sub⟩ := (mem_IntervalNonTernarySets_iff ..).mp hs
    let f := fun r => (Icc 1 (n/r)).filter (fun x => Smooth x ∧ r*x ∈ s)
    have hf : ∀ r, ∀ x ∈ f r, Smooth x := fun _ _ h => (mem_filter.mp h).2.1
    apply le_trans (b := (combine n f).card)
    · apply card_le_card
      intro z hz
      obtain ⟨hz1,hzn⟩ := mem_Icc.mp (sub hz)
      obtain ⟨r,x,hr,hx,rfl⟩ := decomp hz1
      have xp : 0 < x := by obtain ⟨a,b,rfl⟩ := hx; exact dp _ _
      refine mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨mem_Icc.mpr
        ⟨rp hr,(Nat.le_mul_of_pos_right _ xp).trans hzn⟩,hr⟩,mem_image.mpr ⟨x,?_,rfl⟩⟩
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨xp,(Nat.le_div_iff_mul_le (rp hr)).mpr
        (by rwa [mul_comm])⟩,hx,hz⟩
    rw [cc n f hf]
    apply sum_le_sum
    intro r _
    apply le_sup (f := card)
    refine mem_filter.mpr ⟨(mem_IntervalNonTernarySets_iff ..).mpr ⟨?_,filter_subset ..⟩,hf r⟩
    intro x
    have h := nt (r*x)
    rw [mul_left_comm 2 r, mul_left_comm 3 r] at h
    simp only [f, mem_filter]
    tauto
  · choose f hf ef using fun r : ℕ => opt (n/r)
    simp only [family,mem_filter,mem_IntervalNonTernarySets_iff] at hf
    rw [← sum_congr (s₁ := roots n) rfl (fun r _ => ef r), ← cc n f (fun r => (hf r).2)]
    apply le_sup (f := card)
    rw [mem_IntervalNonTernarySets_iff]
    constructor
    · intro z
      by_contra! h
      obtain ⟨r,hr,hz0⟩ := mem_biUnion.mp h.1
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz0
      have aux (k : ℕ) (hk : k*(r*x) ∈ combine n f) (sm : Smooth (k*x)) : k*x ∈ f r := by
        obtain ⟨s,hs,hy⟩ := mem_biUnion.mp hk
        obtain ⟨y,hy,e⟩ := mem_image.mp hy
        rw [mul_left_comm k r] at e
        have er := unique (mem_filter.mp hs).2 (mem_filter.mp hr).2 ((hf s).2 _ hy) sm e
        subst s
        rwa [← Nat.eq_of_mul_eq_mul_left (rp (mem_filter.mp hr).2) e]
      obtain ⟨a,b,e⟩ := (hf r).2 _ hx
      have h2 := aux 2 h.2.1 ⟨a+1,b,by rw [e]; unfold D; rw [pow_succ]; ring⟩
      have h3 := aux 3 h.2.2 ⟨a,b+1,by rw [e]; unfold D; rw [pow_succ]; ring⟩
      exact ((hf r).1.1 x).elim (· hx) (fun g => g.elim (· h2) (· h3))
    · intro z hz
      obtain ⟨r,hr,hz0⟩ := mem_biUnion.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz0
      obtain ⟨xp,xb⟩ := mem_Icc.mp ((hf r).1.2 hx)
      have p := rp (mem_filter.mp hr).2
      exact mem_Icc.mpr ⟨Nat.mul_pos p xp,by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le p).mp xb⟩


lemma root_step (n : ℕ) : (roots (n+1)).card =
    (roots n).card + if Root (n+1) then 1 else 0 := by
  have eq : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext; simp; omega
  unfold roots
  rw [eq,filter_insert]
  split <;> simp_all

lemma root_bound (n : ℕ) :
    n ≤ 3 * (roots n).card + 2 ∧ 3 * (roots n).card ≤ n + 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 6
    · interval_cases n <;> decide
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 6 ≤ n by omega)
    rw [add_comm 6]
    have ht := ih k (by omega)
    have period (t : ℕ) : (roots (t+6)).card = (roots t).card + 2 := by
      induction t with
      | zero => decide
      | succ t he =>
        rw [show t+1+6 = t+6+1 by omega,root_step,he,root_step t]
        have eq : Root (t+6+1) ↔ Root (t+1) := by unfold Root; omega
        simp only [eq]
        omega
    rw [period]; omega

def allJ (n : ℕ) := combine n (fun r => J (n/r))

lemma all_card (n : ℕ) : (allJ n).card = F n := by
  unfold allJ
  rw [global_eq,cc]
  · simp [jc]
  intro r x hx
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  cases x with
  | zero => simp at hx
  | succ x => exact (step x).2.2 h

def cell (n : ℕ) (p : ℕ × ℕ) :=
  let d := D p.1 p.2
  if L (d-1) < L d then scale d (roots (n/d)) else ∅

def box (m n : ℕ) := (range m ×ˢ range m).biUnion (cell n)

lemma cm (n a b z : ℕ) : z ∈ cell n (a,b) ↔
    L (D a b-1) < L (D a b) ∧ ∃ r, Root r ∧ r*D a b ≤ n ∧ r*D a b = z := by
  simp only [cell,scale]
  split
  next h =>
    simp only [h,true_and,mem_image,roots,mem_filter,mem_Icc,Nat.le_div_iff_mul_le (dp a b)]
    constructor
    · rintro ⟨r,⟨⟨_,u⟩,v⟩,e⟩
      exact ⟨r,v,u,by rwa [mul_comm]⟩
    · rintro ⟨r,v,u,e⟩
      exact ⟨r,⟨⟨rp v,u⟩,v⟩,by rwa [mul_comm]⟩
  next h => simp [h]


lemma Dinj {a b c d : ℕ} (e : D a b = D c d) : a = c ∧ b = d := by
  have h := congrArg (fun x : ℕ => x.factorization 2) e
  have g := congrArg (fun x : ℕ => x.factorization 3) e
  simp [D,Nat.factorization_mul, Nat.factorization_pow, Nat.prime_two.factorization_self,
    Nat.prime_three.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3),
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)] at h g
  exact ⟨h,g⟩

lemma box_card (m n : ℕ) : (box m n).card =
    ∑ a ∈ range m, ∑ b ∈ range m, (cell n (a,b)).card := by
  unfold box
  rw [card_biUnion,sum_product]
  intro ⟨a,b⟩ _ ⟨c,d⟩ _ ne
  apply disjoint_left.mpr
  intro z h g
  obtain ⟨_,r,hr,_,rfl⟩ := (cm ..).mp h
  obtain ⟨_,s,hs,_,e⟩ := (cm ..).mp g
  have er := unique hs hr ⟨c,d,rfl⟩ ⟨a,b,rfl⟩ e
  subst s
  obtain ⟨rfl,rfl⟩ := Dinj (Nat.eq_of_mul_eq_mul_left (rp hr) e)
  exact ne rfl

def mults (n k : ℕ) := scale k (Icc 1 (n/k))

lemma mm {x k n : ℕ} (h : 0 < x) (u : x ≤ n) (d : k ∣ x) : x ∈ mults n k := by
  obtain ⟨y,rfl⟩ := d
  have p : 0 < k := Nat.pos_of_ne_zero (by intro e; simp [e] at h)
  have q : 0 < y := Nat.pos_of_ne_zero (by intro e; simp [e] at h)
  exact mem_image.mpr ⟨y,mem_Icc.mpr ⟨q,(Nat.le_div_iff_mul_le p).mpr
    (by rwa [mul_comm])⟩,rfl⟩

lemma bounds (m n : ℕ) : (box m n).card ≤ F n ∧
    F n ≤ (box m n).card + (n/2^m + n/3^m) := by
  rw [← all_card]
  constructor
  · apply card_le_card
    intro z hz
    obtain ⟨⟨a,b⟩,_,hc⟩ := mem_biUnion.mp hz
    obtain ⟨hj,r,hr,u,rfl⟩ := (cm ..).mp hc
    exact mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨mem_Icc.mpr
      ⟨rp hr,(Nat.le_mul_of_pos_right _ (dp a b)).trans u⟩,hr⟩,
      mem_image.mpr ⟨D a b,mem_filter.mpr ⟨mem_Icc.mpr ⟨dp a b,
      (Nat.le_div_iff_mul_le (rp hr)).mpr (by rwa [mul_comm])⟩,hj⟩,rfl⟩⟩
  have sub : allJ n ⊆ box m n ∪ (mults n (2^m) ∪ mults n (3^m)) := by
    intro z hz
    obtain ⟨r,hr,hw⟩ := mem_biUnion.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    obtain ⟨hx0,hj⟩ := mem_filter.mp hx
    obtain ⟨xp,xu⟩ := mem_Icc.mp hx0
    have p := rp (mem_filter.mp hr).2
    have u : r*x ≤ n := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le p).mp xu
    have v := Nat.mul_pos p xp
    have sm : Smooth x := by
      cases x with
      | zero => omega
      | succ x => exact (step x).2.2 hj
    obtain ⟨a,b,rfl⟩ := sm
    rw [mem_union,mem_union]
    by_cases ha : a < m
    · by_cases hb : b < m
      · exact Or.inl (mem_biUnion.mpr ⟨(a,b),mem_product.mpr
          ⟨mem_range.mpr ha,mem_range.mpr hb⟩,(cm ..).mpr
          ⟨hj,r,(mem_filter.mp hr).2,u,rfl⟩⟩)
      exact Or.inr (Or.inr (mm v u (dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_right (pow_dvd_pow 3 (le_of_not_gt hb)) _) _)))
    exact Or.inr (Or.inl (mm v u (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (pow_dvd_pow 2 (le_of_not_gt ha)) _) _)))
  refine (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left ?_ _))
  apply (card_union_le ..).trans
  simp [mults,sc (by positivity : 0 < (2:ℕ)^m),sc (by positivity : 0 < (3:ℕ)^m),Nat.card_Icc]


def W (m a b : ℕ) :=
  (L (D a b) - L (D a b - 1)) * 2^(m-a) * 3^(m-b)

lemma estimate (m n a b : ℕ) (ha : a < m) (hb : b < m) :
    3*6^m*(cell n (a,b)).card ≤ n*W m a b + 6*6^m ∧
    n*W m a b ≤ 3*6^m*(cell n (a,b)).card + 6*6^m := by
  let d := D a b
  let t := 2^(m-a)*3^(m-b)
  have p : 0 < d := dp .. 
  have eq : d*t = 6^m := by
    unfold d t D
    rw [show (6:ℕ) = 2*3 by decide,mul_pow]
    rw [mul_mul_mul_comm,← pow_add,← pow_add,Nat.add_sub_of_le ha.le,Nat.add_sub_of_le hb.le]
  by_cases h : L (d-1) < L d
  · have we : W m a b = t := by
      have ht := (step (d-1)).2.1
      rw [Nat.sub_add_cancel p] at ht
      change (L d - L (d-1)) * _ * _ = _
      rw [show L d - L (d-1) = 1 by omega,one_mul]
    have ce : (cell n (a,b)).card = (roots (n/d)).card := by
      change (if L (d-1) < L d then scale d (roots (n/d)) else ∅).card = _
      rw [if_pos h,sc p]
    rw [we,ce,← eq]
    obtain ⟨u,v⟩ := root_bound (n/d)
    have x := Nat.mul_div_le n d
    have y := Nat.mod_add_div n d
    have z := Nat.mod_lt n p
    have lo : 3*(roots (n/d)).card*d ≤ n+6*d := by
      have e := Nat.mul_le_mul_right d v
      nlinarith
    have hi : n ≤ 3*(roots (n/d)).card*d + 6*d := by
      have e := Nat.mul_le_mul_right d u
      nlinarith
    constructor
    · nlinarith only [Nat.mul_le_mul_right t lo]
    · nlinarith only [Nat.mul_le_mul_right t hi]
  · have we : W m a b = 0 := by
      change (L d - L (d-1)) * _ * _ = _
      simp [Nat.sub_eq_zero_of_le (le_of_not_gt h)]
    have ce : cell n (a,b) = ∅ := if_neg h
    simp [we,ce]

def weight (m : ℕ) := ∑ a ∈ range m, ∑ b ∈ range m, W m a b

lemma total (m n : ℕ) :
    3*6^m*(box m n).card ≤ n*weight m + 6*6^m*m^2 ∧
    n*weight m ≤ 3*6^m*(box m n).card + 6*6^m*m^2 := by
  have sumAux (f g : ℕ → ℕ → ℕ) (h : ∀ a b, a < m → b < m → f a b ≤ g a b + 6*6^m) :
      (∑ a ∈ range m, ∑ b ∈ range m, f a b) ≤
      (∑ a ∈ range m, ∑ b ∈ range m, g a b) + 6*6^m*m^2 := by
    calc
      _ ≤ ∑ a ∈ range m, ∑ b ∈ range m, (g a b + 6*6^m) :=
        sum_le_sum fun a ha => sum_le_sum fun b hb => h a b (mem_range.mp ha) (mem_range.mp hb)
      _ = _ := by simp [sum_add_distrib]; ring
  rw [box_card]
  unfold weight
  simp only [mul_sum]
  exact ⟨sumAux _ _ (fun a b ha hb => (estimate m n a b ha hb).1),
    sumAux _ _ (fun a b ha hb => (estimate m n a b ha hb).2)⟩


lemma tail (m n : ℕ) : 3*6^m*(n/2^m + n/3^m) ≤ 6*3^m*n := by
  have u := Nat.mul_le_mul_left (3^m) (Nat.mul_div_le n (2^m))
  have v := Nat.mul_le_mul_left (2^m) (Nat.mul_div_le n (3^m))
  have w := Nat.mul_le_mul_right n (Nat.pow_le_pow_left (by decide : 2 ≤ 3) m)
  rw [show (6:ℕ)^m = 2^m*3^m by rw [← mul_pow]; rfl]
  nlinarith only [u,v,w]

end Cells
open Cells

theorem OMA.solution : OMA.R_Erdos168_erdos_168_parts_ii_R1_H2_R2.H2 := by
  intro m n hn
  change |(3 * 6 ^ m : ℝ) * ((F n : ℝ) / n) - weight m| ≤
    6 * 3 ^ m + (6 * 6 ^ m * (m : ℝ) ^ 2) / n
  obtain ⟨u,v⟩ := total m n
  obtain ⟨x,y⟩ := bounds m n
  have a : 3*6^m*F n ≤ n*weight m + 6*6^m*m^2 + 6*3^m*n := by
    have e := Nat.mul_le_mul_left (3*6^m) y
    rw [mul_add] at e
    exact e.trans (Nat.add_le_add u (Cells.tail m n))
  have b : n*weight m ≤ 3*6^m*F n + 6*6^m*m^2 :=
    v.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ x) _)
  have ar : (3:ℝ)*6^m*F n ≤ (n:ℝ)*weight m + 6*6^m*(m:ℝ)^2 + 6*3^m*n := by
    exact_mod_cast a
  have br : (n:ℝ)*weight m ≤ (3:ℝ)*6^m*F n + 6*6^m*(m:ℝ)^2 := by exact_mod_cast b
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  rw [abs_le]
  constructor
  · field_simp
    linarith [show (0:ℝ) ≤ 6*3^m*n by positivity]
  · field_simp
    linarith


end
