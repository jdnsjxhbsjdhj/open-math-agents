import OMAReductions.R_erdos_169_R1

-- Step erdos-169.R1.H1: hypothesis H1 of reduction erdos-169.R1
-- Credit: @marksbuild
-- H1 := ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,     ENNReal.ofReal (c * ((k : ℝ) * Real.sqrt (k : ℝ))) ≤ OMA.S_erdos_169.f k
-- Source: https://github.com/darbybailey/open-math-agents/blob/45fe72e259d501c2e3827b128f33651f6901907f/erdos169-reciprocal-bounds/asymptotic/Golden_bootstrap.md
/- The manuscript of darbybailey cited in the parent reduction inspired the
   digital unwrapping and translation arguments. Here we only need the
   exponent 3/2. A two-colour count on quadratic words suffices for this.

   We remove a small fraction of digits so modular progressions lift.
   Then colour squared norms to destroy every nonconstant lifted progression.
   Average over translates of the surviving words to get a reciprocal sum.
   The final estimate makes the constant and the threshold explicit. -/

namespace APBound
open Finset OMA.S_erdos_169

/-- Average all interval translations of a dense finite witness.
The translation argument is from section D of the Golden bootstrap
manuscript by darbybailey. -/
theorem harmonic_transfer {m k D : ℕ} (hm : 0 < m) (hk : 0 < k) (hD : 0 < D)
    (s : Finset ℕ) (sub : s ⊆ range m) (dense : m ≤ D*s.card)
    (free : ¬ HasAP (s : Set ℕ) k) :
    ENNReal.ofReal (Real.log m / (2 * D)) ≤ f k := by
  let hit := fun i t : ℕ => m ≤ i+t ∧ i+t-m ∈ s
  let : DecidableRel hit := fun i t => inferInstanceAs (Decidable (m ≤ i+t ∧ i+t-m ∈ s))
  let wt := fun i : ℕ => (1 : ℝ) / ↑(i+1)
  have nonneg (i) : 0 ≤ wt i := by unfold wt; positivity
  let val := fun t i => if hit i t then wt i else 0
  have byRow (i : ℕ) (hi : i ∈ range m) :
      (s.card : ℝ) * wt i ≤ ∑ t ∈ range (2*m), val t i := by
    have him := mem_range.mp hi
    let j := fun a : ℕ => a+m-i
    have incl : s.image j ⊆ range (2*m) := by
      intro t ht
      obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
      have := mem_range.mp (sub ha)
      rw [mem_range]
      unfold j
      omega
    calc
      _ = ∑ _a ∈ s, wt i := by simp
      _ = ∑ t ∈ s.image j, val t i := by
        rw [sum_image (by intro a _ b _ eq; dsimp only [j] at eq; omega)]
        refine sum_congr rfl ?_
        intro a ha
        have h : hit i (j a) := by
          unfold hit j
          exact ⟨by omega,by rwa [show i+(a+m-i)-m=a by omega]⟩
        exact (if_pos h).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg incl (by
        intro t _ _
        dsimp only [val]
        split <;> first | exact nonneg i | exact le_rfl)
  let score := fun t => ∑ i ∈ range m, val t i
  have large : (s.card : ℝ) * (harmonic m : ℝ) ≤ ∑ t ∈ range (2*m), score t := by
    have he : (harmonic m : ℝ) = ∑ i ∈ range m, wt i := by
      simp [harmonic,wt,one_div]
    rw [he,mul_sum]
    dsimp only [score]
    rw [sum_comm (s:=range (2*m))]
    exact sum_le_sum byRow
  have threshold : (2*(m:ℝ)) * (Real.log m / (2*D)) ≤ (s.card : ℝ) * (harmonic m : ℝ) := by
    have hlog := log_le_harmonic_floor (m : ℝ) (by positivity)
    rw [Nat.floor_natCast] at hlog
    have hlo := Real.log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hm)
    have hden : (m:ℝ) ≤ D*(s.card:ℝ) := by exact_mod_cast dense
    have pos : 0 < (D:ℝ) := by exact_mod_cast hD
    calc
      _ = ((m:ℝ)/D) * Real.log m := by field_simp
      _ ≤ _ := mul_le_mul ((div_le_iff₀ pos).mpr (by rwa [mul_comm])) hlog hlo (by positivity)
  obtain ⟨t,ht⟩ : ∃ t, Real.log m / (2*(D:ℝ)) ≤ score t := by
    by_contra h
    have lt : ∑ t ∈ range (2*m), score t < ∑ _t ∈ range (2*m), Real.log m / (2*(D:ℝ)) :=
      sum_lt_sum_of_nonempty ⟨0,mem_range.mpr (by omega)⟩
        (fun t _ => lt_of_not_ge (fun hh => h ⟨t,hh⟩))
    simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at lt
    exact (not_lt_of_ge (threshold.trans large)) lt
  let U := (range m).filter (fun i => hit i t)
  let F := U.image (fun i => i+1)
  have pos (x : ℕ) (hx : x ∈ F) : 0 < x := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    omega
  have back (x : ℕ) (hx : x ∈ F) : m+1 ≤ x+t ∧ x+t-(m+1) ∈ s := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hc : hit i t := (mem_filter.mp hi).2
    unfold hit at hc
    exact ⟨by omega, by rw [show i+1+t-(m+1)=i+t-m by omega]; exact hc.2⟩
  have no : ¬ HasAP (F : Set ℕ) k := by
    rintro ⟨a,d,hd,ap⟩
    have start := (back _ (ap 0 hk)).1
    simp only [zero_mul,add_zero] at start
    refine free ⟨a+t-(m+1),d,hd,?_⟩
    intro i hi
    have h := (back _ (ap i hi)).2
    rw [show a+t-(m+1)+i*d=a+i*d+t-(m+1) by omega]
    exact h
  have sumEq : score t = ∑ x ∈ F, (1:ℝ)/x := by
    dsimp only [score,val,F,U]
    rw [sum_image (by intro a _ b _ eq; simp only [Nat.add_right_cancel_iff] at eq; exact eq),sum_filter]
  refine (ENNReal.ofReal_le_ofReal ht).trans ?_
  unfold f
  refine le_iSup_of_le (F : Set ℕ) (le_iSup_of_le ⟨pos,no⟩ ?_)
  rw [sumEq, ENNReal.ofReal_sum_of_nonneg (by intro i hi; positivity)]
  let : Fintype (F : Set ℕ) := F.fintypeCoeSort
  rw [tsum_fintype]
  change _ ≤ ∑ x : F, (1:ENNReal) / (x.val : ℕ)
  rw [sum_coe_sort F (fun i => (1:ENNReal) / (i : ℕ))]
  apply le_of_eq
  refine sum_congr rfl ?_
  intro x hx
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast pos x hx), ENNReal.ofReal_one,
      ENNReal.ofReal_natCast]

end APBound

namespace APBound
open Finset

/-- A nonconstant strictly convex quadratic takes each value at most twice.
The sign of the derivative distinguishes the two branches. -/
theorem quad_card {k M : ℕ} (p : Fin k → Fin M) (u v w : ℤ)
    (hw : 0 < w)
    (eval : ∀ i, (p i).val = u + v*(i.val : ℤ) + w*(i.val : ℤ)^2) :
    k ≤ 2 * (univ.image p).card := by
  let J := univ.image p
  let g : Fin k → Bool × J := fun i =>
    (decide (0 ≤ v+2*w*(i.val:ℤ)), ⟨p i,mem_image_of_mem _ (mem_univ i)⟩)
  have ginj : Function.Injective g := by
    intro i j h
    have eq : p i = p j := congrArg (fun q => q.2.val) h
    have sign : (0 ≤ v+2*w*(i.val:ℤ)) ↔ (0 ≤ v+2*w*(j.val:ℤ)) := by
      have hh := congrArg Prod.fst h
      simpa only [g,decide_eq_decide] using hh
    have fac : ((i.val:ℤ)-j.val) * (v+w*(i.val+j.val:ℤ)) = 0 := by
      have same := (eval i).symm.trans ((congrArg (fun x : Fin M => (x.val:ℤ)) eq).trans (eval j))
      linear_combination same
    have hij : (i.val:ℤ) = j.val := by
      rcases mul_eq_zero.mp fac with ha|hb
      · omega
      have hc : v+2*w*(i.val:ℤ) + (v+2*w*(j.val:ℤ)) = 0 := by linear_combination 2 * hb
      have hz : v+2*w*(i.val:ℤ) = 0 := by omega
      have mul : w*((i.val:ℤ)-j.val)=0 := by linear_combination hz - hb
      have := (mul_eq_zero.mp mul).resolve_left hw.ne'
      omega
    exact Fin.ext (by omega)
  simpa only [Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,J]
    using Fintype.card_le_of_injective g ginj

/-- An elementary union bound. There are exactly 2^M unrestricted colorings.
A forbidden pattern fixes one bit on each member of S. -/
theorem mono_bound {M : ℕ} (S : Finset (Fin M)) (b : Bool) :
    (univ.filter (fun c : Fin M → Bool => ∀ x ∈ S, c x = b)).card ≤ 2^(M-S.card) := by
  classical
  let bad := univ.filter (fun c : Fin M → Bool => ∀ x ∈ S, c x = b)
  let g : bad → (↥(univ \ S) → Bool) := fun c i => c.val i.val
  have inj : Function.Injective g := by
    intro c d h
    apply Subtype.ext
    funext x
    by_cases mem : x ∈ S
    · exact ((mem_filter.mp c.property).2 x mem).trans ((mem_filter.mp d.property).2 x mem).symm
    · exact congrFun h ⟨x, mem_sdiff.mpr ⟨mem_univ _,mem⟩⟩
  have le := Fintype.card_le_of_injective g inj
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
    card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at le
  exact le

/-- One coloring simultaneously breaks every monochromatic quadratic word of
length k with values in [0,M). Only the first three values specify a word. -/
theorem quad_color {k M : ℕ} (hk : 3 ≤ k) (hm : k ≤ M)
    (slack : 2*M^3 < 2^(k/2)) :
    ∃ c : Fin M → Bool, ∀ p : Fin k → Fin M, ∀ u v w : ℤ, 0 < w →
      (∀ i, (p i).val = u + v*(i.val : ℤ) + w*(i.val : ℤ)^2) →
      ∀ b : Bool, ¬ ∀ i, c (p i) = b := by
  classical
  let good := fun p : Fin k → Fin M => ∃ u v w : ℤ, 0 < w ∧
    ∀ i, (p i).val = u + v*(i.val : ℤ) + w*(i.val : ℤ)^2
  let P := univ.filter good
  let r : Fin k := ⟨0,by omega⟩
  let s : Fin k := ⟨1,by omega⟩
  let t : Fin k := ⟨2,by omega⟩
  let code : P → Fin M × Fin M × Fin M := fun p => (p.val r,p.val s,p.val t)
  have unique : Function.Injective code := by
    intro p q eq
    obtain ⟨a,b,d,_,hp⟩ := (mem_filter.mp p.property).2
    obtain ⟨a',b',d',_,hq⟩ := (mem_filter.mp q.property).2
    have h (i : Fin k) (he : p.val i = q.val i) :=
      (hp i).symm.trans ((congrArg (fun x : Fin M => (x.val:ℤ)) he).trans (hq i))
    have z := h r (congrArg Prod.fst eq)
    have o := h s (congrArg (fun u => u.2.1) eq)
    have two := h t (congrArg (fun u => u.2.2) eq)
    norm_num [r,s,t] at z o two
    have bb : b = b' := by omega
    have dd : d = d' := by omega
    subst a'
    subst b'
    subst d'
    apply Subtype.ext
    funext i
    exact Fin.ext (by exact_mod_cast (hp i).trans (hq i).symm)
  have count : P.card ≤ M^3 := by
    have h := Fintype.card_le_of_injective code unique
    simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,
      show M^3 = M*(M*M) by ring] using h
  let pairs := (univ : Finset Bool) ×ˢ P
  let bad := fun q : Bool × (Fin k → Fin M) =>
    univ.filter (fun c : Fin M → Bool => ∀ x ∈ univ.image q.2, c x = q.1)
  have per (q) (hq : q ∈ pairs) : (bad q).card ≤ 2^(M-k/2) := by
    obtain ⟨a,b,d,pos,eval⟩ := (mem_filter.mp (mem_product.mp hq).2).2
    have le := quad_card q.2 a b d pos eval
    exact (mono_bound _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have small : (pairs.biUnion bad).card < (univ : Finset (Fin M → Bool)).card := by
    apply lt_of_le_of_lt (card_biUnion_le_card_mul pairs bad _ per)
    have card : pairs.card ≤ 2*M^3 := by
      dsimp only [pairs]
      rw [card_product,card_univ,Fintype.card_bool]
      exact Nat.mul_le_mul_left 2 count
    rw [card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    calc
      _ < 2^(k/2) * 2^(M-k/2) :=
        Nat.mul_lt_mul_of_pos_right (card.trans_lt slack) (by positivity)
      _ = 2^M := by rw [← pow_add,show k/2+(M-k/2)=M by omega]
  obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨c,?_⟩
  intro p u v w hw eval b mono
  have mem : p ∈ P := mem_filter.mpr ⟨mem_univ _,u,v,w,hw,eval⟩
  apply hc
  refine mem_biUnion.mpr ⟨(b,p),mem_product.mpr ⟨mem_univ _,mem⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact mono i
end APBound

namespace APBound
open Finset OMA.S_erdos_169

/-- All modular progressions on the chosen digits lift to ordinary ones.
The resulting common difference can be negative. -/
def Unwrap (b k : ℕ) (T : Finset ℕ) : Prop :=
  ∀ (z : ℕ → ℕ) (d : ℤ), (∀ i < k, z i ∈ T) →
    (∀ i < k, (b:ℤ) ∣ (z i : ℤ) - z 0 - (i:ℤ)*d) →
    ∃ r : ℤ, ∀ i < k, (z i : ℤ) = z 0 + (i:ℤ)*r

/-- Build the grid and the squared norm together. The projection property
is stated for signed slopes, including zero, so it composes by induction. -/
theorem grid {b k : ℕ} (T : Finset ℕ) (sub : T ⊆ range b) (hb : 0 < b)
    (hk : 2 ≤ k) (unwrap : Unwrap b k T) (D : ℕ) :
    ∃ (s : Finset ℕ) (F : ℕ → ℕ), s ⊆ range (b^D) ∧ s.card = T.card^D ∧
      (∀ a ∈ s, F a ≤ D*b^2) ∧
      ∀ (x : ℕ → ℕ) (d : ℤ), (∀ i < k, x i ∈ s) →
        (∀ i < k, (x i : ℤ) = x 0 + (i:ℤ)*d) →
      ∃ u v w : ℤ, 0 ≤ w ∧ (w = 0 → d = 0) ∧
        ∀ i < k, (F (x i) : ℤ) = u + v*i + w*(i:ℤ)^2 := by
  induction D with
  | zero =>
    refine ⟨{0}, fun _ => 0, by simp, by simp, by simp, ?_⟩
    intro x d mem ap
    have h₀ : x 0 = 0 := mem_singleton.mp (mem 0 (by omega))
    have h₁ : x 1 = 0 := mem_singleton.mp (mem 1 (by omega))
    have := ap 1 (by omega)
    simp only [Nat.cast_one,one_mul] at this
    exact ⟨0,0,0,le_rfl,fun _ => by omega,by simp⟩
  | succ D ih =>
    obtain ⟨s,F,rangeS,cardS,small,proj⟩ := ih
    let enc := fun p : ℕ × ℕ => p.2+b*p.1
    let A := (s ×ˢ T).image enc
    let G := fun n : ℕ => F (n/b) + (n%b)^2
    have unpack {n : ℕ} (hn : n ∈ A) : n / b ∈ s ∧ n % b ∈ T := by
      obtain ⟨⟨a,t⟩,hp,rfl⟩ := mem_image.mp hn
      obtain ⟨ha,ht⟩ := mem_product.mp hp
      have h := mem_range.mp (sub ht)
      simp only [enc,Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt h,zero_add,
        Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
      exact ⟨ha,ht⟩
    have inj : Set.InjOn enc (s ×ˢ T : Finset (ℕ × ℕ)) := by
      rintro ⟨a,t⟩ hp ⟨a',t'⟩ hq eq
      have ht : t < b := mem_range.mp (sub (mem_product.mp hp).2)
      have ht' : t' < b := mem_range.mp (sub (mem_product.mp hq).2)
      have eq₁ := congrArg (fun x => x/b) eq
      simp only [enc,Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt ht,
        Nat.div_eq_of_lt ht',zero_add] at eq₁
      change t+b*a=t'+b*a' at eq
      subst a'
      exact Prod.ext rfl (Nat.add_right_cancel eq)
    refine ⟨A,G,?_,?_,?_,?_⟩
    · intro n hn
      have ha := mem_range.mp (rangeS (unpack hn).1)
      exact mem_range.mpr (by rw [pow_succ]; exact (Nat.div_lt_iff_lt_mul hb).mp ha)
    · rw [show A=(s ×ˢ T).image enc from rfl,card_image_iff.mpr inj,card_product,cardS,pow_succ]
    · intro a ha
      have val := small _ (unpack ha).1
      have rem := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.mod_lt a hb)) 2
      unfold G
      rw [Nat.succ_mul]
      exact Nat.add_le_add val rem
    · intro x d mem ap
      let y := fun i => x i / b
      let z := fun i => x i % b
      have hmem (i) (hi : i < k) : y i ∈ s ∧ z i ∈ T := unpack (mem i hi)
      have split (i : ℕ) : (x i:ℤ) = z i + (b:ℤ) * y i := by
        exact_mod_cast (Nat.mod_add_div (x i) b).symm
      have div (i) (hi : i < k) : (b:ℤ) ∣ (z i:ℤ) - z 0 - (i:ℤ)*d := by
        refine ⟨(y 0:ℤ)-y i, ?_⟩
        linear_combination ap i hi - split i + split 0
      obtain ⟨r,zline⟩ := unwrap z d (fun i hi => (hmem i hi).2) div
      let t := (y 1:ℤ) - y 0
      have slope : d = r+(b:ℤ)*t := by
        have h₁ := ap 1 (by omega)
        have h₂ := zline 1 (by omega)
        simp only [Nat.cast_one,one_mul] at h₁ h₂
        unfold t
        linear_combination split 1 - split 0 - h₁ + h₂
      have yline (i) (hi : i < k) : (y i:ℤ) = y 0 + (i:ℤ)*t := by
        apply mul_left_cancel₀ (show (b:ℤ) ≠ 0 by omega)
        linear_combination ap i hi - split i + split 0 - zline i hi + (i:ℤ)*slope
      obtain ⟨u,v,w,hw,zero,form⟩ := proj y t (fun i hi => (hmem i hi).1) yline
      refine ⟨u+(z 0:ℤ)^2,v+2*(z 0:ℤ)*r,w+r^2,by positivity,?_,?_⟩
      · intro he
        have hzero : w = 0 := by nlinarith [sq_nonneg r]
        have hr : r = 0 := by nlinarith
        rw [slope,zero hzero,hr,mul_zero,add_zero]
      · intro i hi
        change ((F (y i)+(z i)^2:ℕ):ℤ) = _
        rw [Nat.cast_add,Nat.cast_pow,form i hi,zline i hi]
        ring
end APBound

namespace APBound
open Finset OMA.S_erdos_169

theorem pow_density {a b d : ℕ} (h : a ≤ b) (pos : 0 < b)
    (loss : 2*d*(b-a) ≤ b) : b^d ≤ 2*a^d := by
  have bound (n : ℕ) : b^n*b ≤ a^n*b + n*(b-a)*b^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have le := Nat.mul_le_mul_right (b*b^n) (Nat.sub_add_cancel h).le
      have ha := Nat.mul_le_mul_right (b*(b-a)) (Nat.pow_le_pow_left h n)
      have eq := Nat.sub_add_cancel h
      rw [pow_succ,pow_succ]
      nlinarith only [Nat.mul_le_mul_right b ih,ha,congrArg (fun z => z*(a^n*b)) eq]
  have pay := Nat.mul_le_mul_right (b^d) loss
  apply Nat.le_of_mul_le_mul_right _ pos
  nlinarith only [pay,bound d]

/-- The good digit set supplies an interval with a progression-free quarter. -/
theorem dense_grid {b k D : ℕ} (T : Finset ℕ) (sub : T ⊆ range b)
    (hb : 0 < b) (hk : 3 ≤ k) (unwrap : Unwrap b k T)
    (loss : 2*D*(b-T.card) ≤ b) (room : k ≤ D*b^2+1)
    (slack : 2*(D*b^2+1)^3 < 2^(k/2)) :
    ∃ B : Finset ℕ, B ⊆ range (b^D) ∧ b^D ≤ 4*B.card ∧ ¬ HasAP (B : Set ℕ) k := by
  classical
  obtain ⟨s,F,inc,size,bound,proj⟩ := grid T sub hb (by omega) unwrap D
  let M := D*b^2+1
  obtain ⟨c,avoid⟩ := quad_color hk room slack
  let code := fun i : ℕ => (⟨F i % M,Nat.mod_lt _ (by unfold M; omega)⟩ : Fin M)
  let cell := fun u : Bool => s.filter fun i => c (code i) = u
  have count : (cell true).card + (cell false).card = s.card := by
    simpa [cell] using card_filter_add_card_filter_not (s:=s) (fun i => c (code i) = true)
  have pick : ∃ u, s.card ≤ 2 * (cell u).card := by
    by_cases h : s.card ≤ 2*(cell true).card
    · exact ⟨true,h⟩
    · exact ⟨false,by omega⟩
  obtain ⟨u,big⟩ := pick
  have ok := pow_density (by simpa using card_le_card sub : T.card ≤ b) hb loss
  refine ⟨cell u,(filter_subset _ _).trans inc,by omega,?_⟩
  rintro ⟨a,d,hd,ap⟩
  let x := fun i => a+i*d
  have h (i) (hi : i < k) : x i ∈ s ∧ c (code (x i)) = u := mem_filter.mp (ap i hi)
  have line (i) (_hi : i < k) : (x i:ℤ) = x 0 + (i:ℤ)*d := by simp [x]
  obtain ⟨u₀,v,w,hw,hzero,form⟩ := proj x d (fun i hi => (h i hi).1) line
  have wp : 0 < w := by
    by_contra fail
    have := hzero (by omega)
    omega
  apply avoid (fun i => code (x i.val)) u₀ v w wp _ u
  · exact fun i => (h i.val i.isLt).2
  · intro i
    change ((F (x i.val) % M : ℕ):ℤ) = _
    rw [Nat.mod_eq_of_lt (show F (x i.val) < M from Nat.lt_succ_of_le
      (bound _ (h i.val i.isLt).1))]
    exact form i.val i.isLt

theorem bound_of_digits {b k D : ℕ} (T : Finset ℕ) (sub : T ⊆ range b)
    (hb : 0 < b) (hk : 3 ≤ k) (unwrap : Unwrap b k T)
    (loss : 2*D*(b-T.card) ≤ b) (room : k ≤ D*b^2+1)
    (slack : 2*(D*b^2+1)^3 < 2^(k/2)) :
    ENNReal.ofReal (D * Real.log b / 8) ≤ f k := by
  obtain ⟨B,hB,hsize,hfree⟩ := dense_grid T sub hb hk unwrap loss room slack
  have th := harmonic_transfer (by positivity : 0 < b^D) (by omega : 0 < k)
    (by decide : 0 < 4) B hB hsize hfree
  rw [Nat.cast_pow,Real.log_pow] at th
  norm_num at th
  exact th
end APBound

namespace APBound

/-- An arithmetic progression of representatives modulo b. -/
def Modular (b k : ℕ) (z : ℕ → ℕ) (d : ℤ) : Prop :=
  ∀ i < k, (b:ℤ) ∣ (z i : ℤ) - z 0 - (i:ℤ)*d

variable {b k Q q E : ℕ} {d : ℤ} {z : ℕ → ℕ}

/-- Dirichlet pigeonholing, using the representatives themselves. -/
theorem short_step (hb : 0 < b) (pos : 0 < Q) (hQ : Q < k) (sz : ∀ i < k, z i < b)
    (modu : Modular b k z d) :
    ∃ r : ℕ, 0 < r ∧ r ≤ Q ∧
      ∃ e : ℤ, Q * e.natAbs < b ∧ (b:ℤ) ∣ (r:ℤ)*d-e := by
  let cell : Fin (Q+1) → Fin Q := fun i =>
    ⟨Q*z i.val/b,(Nat.div_lt_iff_lt_mul hb).mpr
      (Nat.mul_lt_mul_of_pos_left (sz i.val (by omega)) (by omega))⟩
  obtain ⟨x,y,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt cell (by simp)
  have pair : ∃ i j : ℕ, i < j ∧ j ≤ Q ∧ Q*z i/b = Q*z j/b := by
    have eq' : Q*z x.val/b = Q*z y.val/b := congrArg Fin.val eq
    rcases lt_or_gt_of_ne (show x.val ≠ y.val from fun h => ne (Fin.ext h)) with l|l
    · exact ⟨x.val,y.val,l,by omega,eq'⟩
    · exact ⟨y.val,x.val,l,by omega,eq'.symm⟩
  obtain ⟨i,j,ij,jq,h⟩ := pair
  refine ⟨j-i,by omega,by omega,(z j:ℤ)-z i,?_,?_⟩
  · have hi := Nat.div_add_mod (Q*z i) b
    have hj := Nat.div_add_mod (Q*z j) b
    rw [h] at hi
    have li := Nat.mod_lt (Q*z i) hb
    have lj := Nat.mod_lt (Q*z j) hb
    by_cases hle : z i ≤ z j
    · rw [show ((z j:ℤ)-z i).natAbs=z j-z i by omega, Nat.mul_sub]
      omega
    · rw [show ((z j:ℤ)-z i).natAbs=z i-z j by omega, Nat.mul_sub]
      omega
  · rw [Nat.cast_sub ij.le]
    have div := dvd_sub (modu i (by omega)) (modu j (by omega))
    rw [show ((j:ℤ)-i)*d - ((z j:ℤ)-z i) =
      ((z i:ℤ)-z 0-i*d) - ((z j:ℤ)-z 0-j*d) by ring]
    exact div

/-- The least denominator has numerator coprime to it. -/
theorem reduced_step (prime : Nat.Prime b) (hQ : Q < k) (pos : 0 < Q)
    (less : Q < b) (sz : ∀ i < k, z i < b) (modu : Modular b k z d) :
    ∃ r : ℕ, 0 < r ∧ r ≤ Q ∧
      ∃ e : ℤ, Q * e.natAbs < b ∧ (b:ℤ) ∣ (r:ℤ)*d-e ∧ r.Coprime e.natAbs := by
  classical
  let P := fun r : ℕ => 0 < r ∧ r ≤ Q ∧
      ∃ e : ℤ, Q * e.natAbs < b ∧ (b:ℤ) ∣ (r:ℤ)*d-e
  have someP : ∃ r, P r := short_step prime.pos pos hQ sz modu
  let r := Nat.find someP
  obtain ⟨hr,rq,e,small,div⟩ := (show P r from Nat.find_spec someP)
  refine ⟨r,hr,rq,e,small,div,Nat.coprime_of_dvd' ?_⟩
  intro p hp pr pe
  obtain ⟨a,ra⟩ := pr
  obtain ⟨w,ew⟩ := Int.natCast_dvd.mpr pe
  have ap : 0 < a := Nat.pos_of_mul_pos_left (ra ▸ hr : 0 < p*a)
  have pa : p ≤ r := Nat.le_of_dvd hr ⟨a,ra⟩
  have ar : a < r := by
    have := Nat.mul_lt_mul_of_pos_right hp.one_lt ap
    rw [one_mul] at this
    omega
  have cp : b.Coprime p := prime.coprime_iff_not_dvd.mpr
    (fun h => (by omega : p < b).not_ge (Nat.le_of_dvd hp.pos h))
  have small' : Q*w.natAbs < b := by
    rw [ew,Int.natAbs_mul,Int.natAbs_natCast] at small
    exact lt_of_le_of_lt (Nat.mul_le_mul_left Q
      (Nat.le_mul_of_pos_left _ hp.pos)) small
  have div' : (b:ℤ) ∣ (a:ℤ)*d-w := by
    rw [ra,ew,Nat.cast_mul,mul_assoc,← mul_sub] at div
    rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at div
    exact Int.natCast_dvd.mpr (cp.dvd_of_dvd_mul_left div)
  have le : r ≤ a := Nat.find_min' someP ⟨ap,by omega,w,small',div'⟩
  omega

end APBound

namespace APBound

variable {b k Q q E : ℕ} {d : ℤ} {z : ℕ → ℕ}

theorem stride (modu : Modular b k z d) (e : ℤ)
    (wide : ∀ i < k, z i + e.natAbs < b) (div : (b:ℤ) ∣ (q:ℤ)*d-e)
    (i : ℕ) (hi : i+q < k) : (z (i+q) : ℤ) - z i = e := by
  have dv := dvd_add (dvd_sub (modu _ hi) (modu i (by omega))) div
  rw [Nat.cast_add,add_mul] at dv
  have hd : (b:ℤ) ∣ (z (i+q):ℤ)-z i-e := by
    rw [show (z (i+q):ℤ)-z i-e =
      ((z (i+q):ℤ)-z 0-(i*d+q*d)-((z i:ℤ)-z 0-i*d)) + (q*d-e) by ring]
    exact dv
  have ha := wide (i+q) hi
  have hb := wide i (by omega)
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega))

/-- The q corrected coordinates q*z(i)+i*E are congruent modulo b. Their
quotients by b are distinct and below q, so one is zero. This avoids
any rounding of the rotated q-grid in the localization argument. -/
theorem first_small (modu : Modular b k z d) (wide : ∀ i < k, z i + E < b)
    (hq : 0 < q) (qk : q < k) (cp : q.Coprime E)
    (div : (b:ℤ) ∣ (q:ℤ)*d+E) : ∃ i < q, q*z i < b := by
  have hb : 0 < b := by have := wide 0 (by omega); omega
  let val := fun i : ℕ => q*z i+i*E
  have rem (i : ℕ) (hi : i < q) : val i % b = (q*z 0) % b := by
    apply (show val i ≡ q*z 0 [MOD b] from ?_)
    apply Nat.modEq_iff_dvd.mpr
    dsimp only [val]
    push_cast
    have h₁ := dvd_mul_of_dvd_right (modu i (by omega)) (q:ℤ)
    have h₂ := dvd_mul_of_dvd_right div (i:ℤ)
    rw [show (q:ℤ)*z 0 - (q*z i+i*E) =
        -(q*((z i:ℤ)-z 0-i*d)+i*(q*d+E)) by ring]
    exact dvd_neg.mpr (dvd_add h₁ h₂)
  let cell : Fin q → Fin q := fun i => ⟨val i.val/b, by
    apply (Nat.div_lt_iff_lt_mul hb).mpr
    have lt := Nat.mul_lt_mul_of_pos_left (wide i.val (by omega)) hq
    rw [Nat.mul_add] at lt
    exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right E i.isLt.le) _) lt⟩
  have inj : Function.Injective cell := by
    intro i j h
    have eq : val i.val/b=val j.val/b := congrArg Fin.val h
    have vi := Nat.div_add_mod (val i.val) b
    have vj := Nat.div_add_mod (val j.val) b
    rw [eq,rem i.val i.isLt] at vi
    rw [rem j.val j.isLt] at vj
    have equal : q*z i.val+i.val*E=q*z j.val+j.val*E := vi.symm.trans vj
    have dv : (q:ℤ) ∣ ((i.val:ℤ)-j.val) * E := by
      refine ⟨(z j.val:ℤ)-z i.val, ?_⟩
      have ei : (q:ℤ)*z i.val+i.val*E=(q:ℤ)*z j.val+j.val*E := by exact_mod_cast equal
      linear_combination ei
    rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at dv
    have small : ((i.val:ℤ)-j.val).natAbs < q := by omega
    have hzero := cp.dvd_of_dvd_mul_right dv
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.natCast_dvd.mpr hzero)
      (by simpa only [Int.natAbs_natCast] using small)
    exact Fin.ext (by omega)
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective inj ⟨0,hq⟩
  have zero : val i.val / b = 0 := congrArg Fin.val hi
  have small : val i.val < 1*b := (Nat.div_lt_iff_lt_mul hb).mp (by omega)
  rw [one_mul] at small
  exact ⟨i.val,i.isLt,lt_of_le_of_lt (Nat.le_add_right _ _) small⟩

/-- If q>1 then one q-spaced strand is a decreasing ordinary progression
entirely contained in the first 1/q fraction of the interval. -/
theorem localized (modu : Modular b k z d) (wide : ∀ i < k, z i+E < b)
    (hq : 0 < q) (qk : q < k) (cp : q.Coprime E)
    (div : (b:ℤ) ∣ (q:ℤ)*d+E) :
    ∃ a : ℕ, q*a < b ∧ ∀ j : ℕ, (j+1)*q ≤ k →
      ∃ i < k, z i+j*E = a := by
  obtain ⟨i,hi,lt⟩ := first_small modu wide hq qk cp div
  have hdiv : (b:ℤ) ∣ q*d - (-(E:ℤ)) := by rwa [sub_neg_eq_add]
  have hw : ∀ t < k, z t + (-(E:ℤ)).natAbs < b := by simpa using wide
  have line (j : ℕ) (h : i+j*q < k) : z (i+j*q)+j*E = z i := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul,← Nat.add_assoc] at h
      have hs := stride modu _ hw hdiv (i+j*q) h
      have := ih (by omega)
      rw [Nat.succ_mul,Nat.succ_mul,← Nat.add_assoc i (j*q) q]
      omega
  refine ⟨z i,lt,?_⟩
  intro j hj
  rw [Nat.succ_mul] at hj
  exact ⟨i+j*q,by omega,line j (by omega)⟩

/-- A sufficient hitting condition. Small denominators are excluded by
hitting only short initial intervals. -/
theorem unwrap_of_hits (prime : Nat.Prime b) (hQ : Q < k) (pos : 0 < Q)
    (less : Q < b) (T : Finset ℕ)
    (seam : ∀ a ∈ T, a + b/Q < b)
    (hits : ∀ q : ℕ, 2 ≤ q → q ≤ Q → ∀ E : ℕ, q.Coprime E →
      ∀ a : ℕ, q*a < b → (∀ j : ℕ, (j+1)*q ≤ k → ∃ t ∈ T, t+j*E = a) → False) :
    Unwrap b k T := by
  intro z d mem modu
  have sz (i : ℕ) (hi : i < k) : z i < b := lt_of_le_of_lt (Nat.le_add_right _ _) (seam _ (mem _ hi))
  obtain ⟨q,hq,hmax,e,small,div,cp⟩ := reduced_step prime hQ pos less sz modu
  have short : e.natAbs ≤ b/Q := (Nat.le_div_iff_mul_le pos).mpr (by rw [mul_comm]; omega)
  have wide (i : ℕ) (hi : i < k) : z i + e.natAbs < b := by
    have := seam _ (mem _ hi)
    omega
  by_cases one : q=1
  · subst q
    refine ⟨e,?_⟩
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have step := stride (show Modular b k z d from modu) e wide div i hi
      have := ih (by omega)
      rw [Nat.cast_succ,add_mul,one_mul]
      omega
  exfalso
  have bad (y : ℕ → ℕ) (r : ℤ)
      (hm : ∀ i < k, y i ∈ T) (md : Modular b k y r)
      (div' : (b:ℤ) ∣ (q:ℤ)*r+e.natAbs) : False := by
    have wide' (i : ℕ) (hi : i < k) : y i + e.natAbs < b := by
      have := seam _ (hm _ hi)
      omega
    obtain ⟨a,lt,ap⟩ := localized md wide' hq (by omega) cp div'
    refine hits q (by omega) hmax e.natAbs cp a lt ?_
    intro j hj
    obtain ⟨i,hi,eq⟩ := ap j hj
    exact ⟨y i,hm _ hi,eq⟩
  by_cases neg : e ≤ 0
  · exact bad z d mem modu (by rw [show (e.natAbs:ℤ) = -e by omega,← sub_eq_add_neg]; exact div)
  · let rev := fun i : ℕ => z (k-1-i)
    have md : Modular b k rev (-d) := by
      intro i hi
      have h := dvd_sub (modu (k-1-i) (by omega)) (modu (k-1) (by omega))
      dsimp only [rev,Nat.sub_zero]
      rw [Nat.cast_sub (by omega : i ≤ k-1)] at h
      rw [show (z (k-1-i):ℤ)-z (k-1)-i*(-d) =
        ((z (k-1-i):ℤ)-z 0-((↑(k-1):ℤ)-i)*d)-((z (k-1):ℤ)-z 0-↑(k-1)*d) by ring]
      exact h
    apply bad rev (-d) (fun i hi => mem _ (by omega)) md
    rw [Int.natAbs_of_nonneg (by omega : 0 ≤ e),show (q:ℤ)*(-d)+e= -(q*d-e) by ring]
    exact dvd_neg.mpr div

end APBound

namespace APBound
open Finset

/-- After floor(m/K)+1 trials, at most half the words have avoided a
specified block of size K. This version needs no real-valued probability. -/
theorem miss_half {m K : ℕ} (h : K ≤ m) (pos : 0 < K) :
    2 * (m-K)^(m/K+1) ≤ m^(m/K+1) := by
  let a := m-K
  have eq : a+K = m := Nat.sub_add_cancel h
  have bern (n : ℕ) : (a+n*K)*a^n ≤ a*m^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have step : (a+(n+1)*K)*a ≤ (a+n*K)*m := by
        rw [← eq]
        nlinarith [Nat.zero_le (n*K*K)]
      calc
        _ = (a+(n+1)*K)*a*a^n := by ring
        _ ≤ (a+n*K)*m*a^n := Nat.mul_le_mul_right _ step
        _ = (a+n*K)*a^n*m := by ring
        _ ≤ a*m^n*m := Nat.mul_le_mul_right _ ih
        _ = a*m^(n+1) := by ring
  by_cases ha : a = 0
  · change 2*a^(m/K+1) ≤ _
    simp [ha]
  have lt : m < (m/K+1)*K := (Nat.div_lt_iff_lt_mul pos).mp (by omega)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < a by omega)
  change a * (2*a^(m/K+1)) ≤ _
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (show a*2 ≤ a+(m/K+1)*K by omega)).trans (bern _)

theorem misses {m n : ℕ} (S : Finset (Fin m)) :
    (univ.filter (fun c : Fin n → Fin m => ∀ i, c i ∉ S)).card ≤ (m-S.card)^n := by
  classical
  let bad := univ.filter (fun c : Fin n → Fin m => ∀ i, c i ∉ S)
  let g : bad → (Fin n → ↥(univ \ S)) :=
    fun c i => ⟨c.val i,mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp c.property).2 i⟩⟩
  have inj : Function.Injective g := by
    intro c d h
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun h i)
  have le := Fintype.card_le_of_injective g inj
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
    card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at le
  exact le

theorem hit_unit_steps {m K B : ℕ} (hk : 0 < K) (le : K ≤ m) (count : m^2 < 2^B) :
    ∃ U : Finset ℕ, U ⊆ range m ∧ U.card * K ≤ 2*B*m ∧
       ∀ a d : ℕ, m.Coprime d → ∃ j < K, (a+j*d)%m ∈ U := by
  classical
  have hm : 0 < m := by omega
  let n := (m/K+1)*B
  have sparse : m^2*(m-K)^n < m^n := by
    by_cases zero : (m-K)^n = 0
    · rw [zero,mul_zero]
      exact pow_pos hm n
    have le' := Nat.pow_le_pow_left (miss_half le hk) B
    rw [mul_pow,← pow_mul,← pow_mul] at le'
    exact (Nat.mul_lt_mul_of_pos_right count (Nat.pos_of_ne_zero zero)).trans_le le'
  let word := fun (q : Fin m × Fin m) (i : Fin K) =>
    (⟨(q.1.val+i.val*q.2.val)%m,Nat.mod_lt _ hm⟩ : Fin m)
  let S := fun q => univ.image (word q)
  let pairs := univ.filter (fun q => (S q).card = K)
  let bad := fun q => univ.filter (fun c : Fin n → Fin m => ∀ i, c i ∉ S q)
  have per (q) (hq : q ∈ pairs) : (bad q).card ≤ (m-K)^n := by
    have h := misses (n:=n) (S q)
    rw [(mem_filter.mp hq).2] at h
    exact h
  have size : (pairs.biUnion bad).card < (univ : Finset (Fin n → Fin m)).card := by
    apply lt_of_le_of_lt (card_biUnion_le_card_mul pairs bad _ per)
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    have cap : pairs.card ≤ m^2 := by
      have := card_le_univ pairs
      rw [Fintype.card_prod,Fintype.card_fin,← pow_two] at this
      exact this
    exact (Nat.mul_le_mul_right _ cap).trans_lt sparse
  obtain ⟨c,_,good⟩ := exists_mem_notMem_of_card_lt_card size
  let U := univ.image (fun i => (c i).val)
  refine ⟨U,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (c i).isLt
  · have card : U.card ≤ n := by
      simpa only [card_univ,Fintype.card_fin] using
        (card_image_le (s:=univ) (f:=fun i => (c i).val))
    apply (Nat.mul_le_mul_right _ card).trans
    have step : (m/K+1)*K ≤ 2*m := by
      rw [Nat.add_mul,one_mul]
      have := Nat.div_mul_le_self m K
      omega
    calc
      _ = ((m/K+1)*K)*B := by unfold n; ring
      _ ≤ 2*m*B := Nat.mul_le_mul_right B step
      _ = 2*B*m := by ring
  · intro a d cop
    let q : Fin m × Fin m := (⟨a%m,Nat.mod_lt _ hm⟩,⟨d%m,Nat.mod_lt _ hm⟩)
    have rep (i : Fin K) : (word q i).val = (a+i.val*d)%m := by
      change (a%m+i.val*(d%m))%m = _
      rw [Nat.mod_add_mod,Nat.add_mod a (i.val*(d%m)),Nat.mul_mod_mod,← Nat.add_mod]
    have inj : Function.Injective (word q) := by
      intro i j h
      have eq := congrArg Fin.val h
      rw [rep,rep] at eq
      have h' := Nat.ModEq.add_left_cancel' a (show a+i.val*d ≡ a+j.val*d [MOD m] from eq)
      exact Fin.ext ((Nat.ModEq.cancel_right_of_coprime cop h').eq_of_lt_of_lt
        (i.isLt.trans_le le) (j.isLt.trans_le le))
    have mem : q ∈ pairs := mem_filter.mpr ⟨mem_univ _,by
      dsimp only [S]
      rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]⟩
    by_contra no
    apply good
    refine mem_biUnion.mpr ⟨q,mem,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro i hi
    obtain ⟨j,_,hj⟩ := mem_image.mp hi
    apply no
    exact ⟨j.val,j.isLt,mem_image.mpr ⟨i,mem_univ _,(congrArg Fin.val hj).symm.trans (rep j)⟩⟩

end APBound

namespace APBound
open Finset

/-- A modulus in [K,p*K] which is a power of p. -/
theorem power_window {K p : ℕ} (hK : 0 < K) (hp : 1 < p) :
    ∃ h : ℕ, K ≤ p^h ∧ p^h ≤ p*K := by
  have large : ∃ h : ℕ, K ≤ p^h := ⟨K,(Nat.lt_pow_self hp).le⟩
  let h := Nat.find large
  refine ⟨h,Nat.find_spec large,?_⟩
  by_cases zero : h = 0
  · rw [zero,pow_zero]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have prev : p^(h-1) < K := lt_of_not_ge (Nat.find_min large (show h-1<h by omega))
  calc
    _ = p*p^(h-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
    _ ≤ _ := Nat.mul_le_mul_left _ prev.le

/-- A hitting set localized at the start of the digit range. Its cost
does not depend on S or p within the denominator band. -/
theorem prime_band {b Q S K p B : ℕ} (hp : Nat.Prime p) (ps : p ≤ S)
    (sq : S ≤ Q) (scale : K*S = Q^2) (big : Q^3 ≤ b) (entropy : (Q^2)^2 < 2^B) :
    ∃ H : Finset ℕ, H.card * Q^2 ≤ 6*B*b ∧
      ∀ a E : ℕ, p.Coprime E → S*a < 2*b → (K-1)*E ≤ a →
        ∃ j < K, a-j*E ∈ H := by
  have sp := hp.pos.trans_le ps
  have qp := sp.trans_le sq
  have kp : 0 < K := Nat.pos_of_mul_pos_right (show 0 < K*S by rw [scale]; positivity)
  obtain ⟨h,hK,hi⟩ := power_window kp hp.one_lt
  let m := p^h
  have mp : 0 < m := kp.trans_le hK
  have mq : m ≤ Q^2 := hi.trans (by rw [← scale,mul_comm K]; exact Nat.mul_le_mul_right _ ps)
  have fit : m*S ≤ b := by
    calc
      _ ≤ Q^2*Q := Nat.mul_le_mul mq sq
      _ = Q^3 := by ring
      _ ≤ b := big
  obtain ⟨U,sub,loss,hit⟩ := hit_unit_steps kp (show K ≤ m from hK)
    ((Nat.pow_le_pow_left mq 2).trans_lt entropy)
  let N := 2*b/S/m+1
  let H := ((range N) ×ˢ U).image (fun x => x.2+m*x.1)
  have nbound : N*m*S ≤ 3*b := by
    dsimp only [N]
    rw [Nat.add_mul,one_mul,Nat.add_mul]
    have first := (Nat.mul_le_mul_right S (Nat.div_mul_le_self (2*b/S) m)).trans
      (Nat.div_mul_le_self (2*b) S)
    omega
  have contain (x : ℕ) (hx : S*x < 2*b) (mem : x%m ∈ U) : x ∈ H := by
    have le : x ≤ 2*b/S := (Nat.le_div_iff_mul_le sp).mpr (by rw [mul_comm]; omega)
    have h : x/m < N := Nat.lt_succ_of_le (Nat.div_le_div_right le)
    exact mem_image.mpr ⟨(x/m,x%m),mem_product.mpr ⟨mem_range.mpr h,mem⟩,Nat.mod_add_div x m⟩
  refine ⟨H,?_,?_⟩
  · have card : H.card ≤ N*U.card := by
      exact card_image_le.trans (by rw [card_product,card_range])
    apply Nat.le_of_mul_le_mul_right _ mp
    calc
      _ ≤ N*U.card*Q^2*m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ card)
      _ = (U.card*K)*(N*m*S) := by rw [← scale]; ring
      _ ≤ (2*B*m)*(3*b) := Nat.mul_le_mul loss nbound
      _ = _ := by ring
  · intro a E cp lo bottom
    obtain ⟨i,hi,mem⟩ := hit (a-(K-1)*E) E (cp.pow_left h)
    let j := K-1-i
    have eq : j*E+i*E = (K-1)*E := by rw [← Nat.add_mul,show j+i=K-1 by unfold j; omega]
    have hlt : S*(a-j*E) < 2*b :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) lo
    refine ⟨j,by unfold j; omega,contain _ hlt ?_⟩
    rw [show a-j*E = a-(K-1)*E+i*E by omega]
    exact mem

end APBound

namespace APBound
open Finset

theorem raw_prime_count (n : ℕ) : (Nat.primesLE (2^n)).card ≤ 2*2^n := by
  have sub : Nat.primesLE (2^n) ⊆ range (2^n+1) :=
    fun p h => mem_range.mpr (Nat.lt_succ_of_le (Nat.mem_primesLE.mp h).1)
  have := card_le_card sub
  rw [card_range] at this
  have : 0 < 2^n := by positivity
  omega

/-- An elementary dyadic prime count obtained from the primorial bound. -/
theorem prime_count (n : ℕ) : n * (Nat.primesLE (2^n)).card ≤ 8*2^n := by
  let P := Nat.primesLE (2^n)
  let r := n/2
  let A := P.filter (fun p => 2^r ≤ p)
  let B := P.filter (fun p => ¬ 2^r ≤ p)
  have eq : A.card + B.card = P.card := card_filter_add_card_filter_not _
  have small : r*B.card ≤ 2^n := by
    have sub : B ⊆ range (2^r) := fun p h =>
      mem_range.mpr (lt_of_not_ge (mem_filter.mp h).2)
    have card := card_le_card sub
    rw [card_range] at card
    calc
      _ ≤ 2^r * 2^r := Nat.mul_le_mul Nat.lt_two_pow_self.le card
      _ = 2^(r+r) := (pow_add _ _ _).symm
      _ ≤ 2^n := Nat.pow_le_pow_right (by decide) (by unfold r; omega)
  have big : r*A.card ≤ 2*2^n := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      _ = ∏ _i ∈ A, 2^r := by rw [prod_const,pow_mul]
      _ ≤ ∏ i ∈ A, i :=
        prod_le_prod (by intros; exact Nat.zero_le _) (by intro i h; exact (mem_filter.mp h).2)
      _ ≤ ∏ i ∈ P, i :=
        prod_le_prod_of_subset_of_one_le (filter_subset _ _) (by intros; omega)
          (by intro p hp _; exact (Nat.prime_of_mem_primesLE hp).one_lt.le)
      _ = primorial (2^n) := (primorial_eq_prod_primesLE _).symm
      _ ≤ 4^(2^n) := primorial_le_four_pow _
      _ = 2^(2*2^n) := by rw [pow_mul]; rfl
  have both : r * P.card ≤ 3*2^n := by rw [← eq, Nat.mul_add]; omega
  have le : n ≤ 2*r+1 := by unfold r; omega
  have bound : P.card ≤ 2*2^n := raw_prime_count _
  exact (Nat.mul_le_mul_right P.card le).trans (by nlinarith only [both,bound])

theorem price_count (t : ℕ) :
    (4*t+1) * (∑ i ∈ range (t+1), (Nat.primesLE (2^i)).card) ≤ 84 * 2^t := by
  let price := fun n => ∑ i ∈ range (n+1), (Nat.primesLE (2^i)).card
  have step (n : ℕ) : price (n+1) = price n + (Nat.primesLE (2^(n+1))).card :=
    sum_range_succ _ _
  have bounds (n : ℕ) : price n ≤ 4 * 2^n ∧ n * price n ≤ 20 * 2^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      have raw := raw_prime_count (n+1)
      have good := prime_count (n+1)
      rw [pow_succ] at raw good
      rw [step,pow_succ]
      constructor
      · omega
      · nlinarith only [good,ih.1,ih.2]
  change (4*t+1) * price t ≤ 84*2^t
  nlinarith only [(bounds t).1,(bounds t).2]
end APBound

namespace APBound
open Finset

/-- Each denominator q in (2^(i-1),2^i] has a prime divisor p≤2^i.
Only the prefix of length about 2b/2^i needs protection. -/
theorem one_band (t b i : ℕ) (big : (2^t)^3 ≤ b) (hi : i ≤ t) :
    ∃ U : Finset ℕ, U.card * (2^t)^2 ≤
        (Nat.primesLE (2^i)).card * (6*(4*t+1)*b) ∧
      ∀ q : ℕ, 2 ≤ q → q ≤ 2^i → 2^i ≤ 2*q → ∀ E : ℕ, q.Coprime E →
        ∀ a : ℕ, q*a < b →
          (∀ j : ℕ, (j+1)*q ≤ (2^t)^2 → ∃ z ∉ U, z+j*E = a) → False := by
  classical
  let S := 2^i
  let Q := 2^t
  let K := 2^(2*t-i)
  let B := 4*t+1
  have sq : S ≤ Q := Nat.pow_le_pow_right (by decide) hi
  have scale : K*S = Q^2 := by
    unfold K S Q
    rw [← pow_add, ← pow_mul,show 2*t-i+i=t*2 by omega]
  have entropy : (Q^2)^2 < 2^B := by
    unfold Q B
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  let P := Nat.primesLE S
  have witness (p : ℕ) (hp : p ∈ P) := prime_band (Nat.mem_primesLE.mp hp).2
    (Nat.mem_primesLE.mp hp).1 sq scale big entropy
  choose! H bounds blocks using witness
  let U := P.biUnion H
  refine ⟨U,?_,?_⟩
  · have le := (card_biUnion_le (s:=P) (t:=H))
    calc
      _ ≤ (∑ p ∈ P, (H p).card) * Q^2 := Nat.mul_le_mul_right _ le
      _ = ∑ p ∈ P, (H p).card*Q^2 := sum_mul ..
      _ ≤ ∑ _p ∈ P, 6*B*b := sum_le_sum bounds
      _ = _ := by rw [sum_const,nsmul_eq_mul]; rfl
  · intro q low upper band E cp a small ap
    obtain ⟨p,hp,pq⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
    have mem : p ∈ P := Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (by omega) pq).trans upper,hp⟩
    have cop : p.Coprime E := Nat.Coprime.of_dvd_left pq cp
    have start : S*a < 2*b :=
      (Nat.mul_le_mul_right a band).trans_lt (by rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left small (by decide))
    have step (j : ℕ) (hj : j < K) : ∃ z ∉ U, z+j*E = a :=
      ap j ((Nat.mul_le_mul hj upper).trans scale.le)
    have pos : 0 < K := by unfold K; positivity
    obtain ⟨z,_,eq⟩ := step (K-1) (by omega)
    obtain ⟨j,hj,memH⟩ := blocks p mem a E cop start (by omega)
    obtain ⟨y,hy,ey⟩ := step j hj
    apply hy
    refine mem_biUnion.mpr ⟨p,mem,?_⟩
    rwa [show a-j*E=y by omega] at memH

theorem all_bands (t b : ℕ) (big : (2^t)^3 ≤ b) :
    ∃ U : Finset ℕ, U.card * 2^t ≤ 504*b ∧
      ∀ q : ℕ, 2 ≤ q → q ≤ 2^t → ∀ E : ℕ, q.Coprime E →
        ∀ a : ℕ, q*a < b →
          (∀ j : ℕ, (j+1)*q ≤ (2^t)^2 → ∃ z ∉ U, z+j*E = a) → False := by
  classical
  have witness (i : ℕ) (hi : i ∈ range (t+1)) :=
    one_band t b i big (Nat.le_of_lt_succ (mem_range.mp hi))
  choose! H bounds blocks using witness
  let U := (range (t+1)).biUnion H
  refine ⟨U,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^t by positivity)
    have le := (card_biUnion_le (s:=range (t+1)) (t:=H))
    calc
      _ = U.card * (2^t)^2 := by ring
      _ ≤ (∑ i ∈ range (t+1), (H i).card) * (2^t)^2 := Nat.mul_le_mul_right _ le
      _ = ∑ i ∈ range (t+1), (H i).card*(2^t)^2 := sum_mul ..
      _ ≤ ∑ i ∈ range (t+1), (Nat.primesLE (2^i)).card * (6*(4*t+1)*b) :=
        sum_le_sum bounds
      _ = ((4*t+1) * (∑ i ∈ range (t+1), (Nat.primesLE (2^i)).card)) * (6*b) := by
        rw [← sum_mul]
        ring
      _ ≤ 84 * 2^t * (6*b) := Nat.mul_le_mul_right _ (price_count t)
      _ = _ := by ring
  · intro q hq hmax E cp a small ap
    have ex : ∃ i : ℕ, q ≤ 2^i := ⟨t,hmax⟩
    let i := Nat.find ex
    have qi : q ≤ 2^i := Nat.find_spec ex
    have it : i ≤ t := Nat.find_min' ex hmax
    have pos : 0 < i := by
      by_contra fail
      rw [show i=0 by omega,pow_zero] at qi
      omega
    have low : 2^(i-1) < q := lt_of_not_ge (Nat.find_min ex (show i-1 < i by omega))
    have band : 2^i ≤ 2*q := by
      rw [show i=(i-1)+1 by omega,pow_succ]
      omega
    have mem : i ∈ range (t+1) := mem_range.mpr (by omega)
    refine blocks i mem q hq qi band E cp a small ?_
    intro j hj
    obtain ⟨z,hz,eq⟩ := ap j hj
    exact ⟨z,fun h => hz (mem_biUnion.mpr ⟨i,mem,h⟩),eq⟩

/-- The good digits lose at most a fraction 505/2^t. -/
theorem good_digits (b k t : ℕ) (prime : Nat.Prime b) (big : (2^t)^3 ≤ b)
    (wide : 2^t < b) (long : (2^t)^2 ≤ k) (gt : 2^t < k) :
    ∃ T : Finset ℕ, T ⊆ range b ∧ (b-T.card)*2^t ≤ 505*b ∧ Unwrap b k T := by
  obtain ⟨U,cost,hit⟩ := all_bands t b big
  let T := range (b-b/2^t) \ U
  have pos : 0 < 2^t := by positivity
  refine ⟨T,?_,?_,?_⟩
  · exact (sdiff_subset).trans (range_mono (Nat.sub_le _ _))
  · have le : b-T.card ≤ b/2^t+U.card := by
      have h := le_card_sdiff U (range (b-b/2^t))
      rw [card_range] at h
      unfold T
      have h₀ := Nat.zero_le (b/2^t)
      omega
    apply (Nat.mul_le_mul_right (2^t) le).trans
    rw [Nat.add_mul]
    have := Nat.div_mul_le_self b (2^t)
    omega
  · apply unwrap_of_hits prime gt pos wide
    · intro a ha
      have := mem_range.mp (mem_sdiff.mp ha).1
      omega
    · intro q lo hi E cp a small ap
      refine hit q lo hi E cp a small ?_
      intro j hj
      obtain ⟨z,hz,eq⟩ := ap j (hj.trans long)
      exact ⟨z,(mem_sdiff.mp hz).2,eq⟩

end APBound

namespace APBound
open Finset OMA.S_erdos_169

theorem dyadic_choice (k : ℕ) (large : 16384*16384 ≤ k) :
    ∃ t : ℕ, 1024 ≤ 2^t ∧ 64*(2^t)^2 ≤ k ∧ k ≤ 256*(2^t)^2 := by
  have sq : 16384 ≤ k.sqrt := Nat.le_sqrt.mpr large
  let t := Nat.log 2 (k.sqrt/8)
  let Q := 2^t
  have low : Q ≤ k.sqrt/8 := Nat.pow_log_le_self _ (by omega)
  have high : k.sqrt/8 < Q*2 := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k.sqrt/8)
    rw [pow_succ] at this
    exact this
  refine ⟨t,by change 1024 ≤ Q; omega,?_,?_⟩
  · have le : 8*Q ≤ k.sqrt := by omega
    calc
      _ = 8*Q*(8*Q) := by change 64*Q^2=_; ring
      _ ≤ k.sqrt*k.sqrt := Nat.mul_le_mul le le
      _ ≤ k := Nat.sqrt_le _
  · have le : k.sqrt.succ ≤ 16*Q := by omega
    calc
      _ ≤ k.sqrt.succ*k.sqrt.succ := (Nat.lt_succ_sqrt _).le
      _ ≤ 16*Q*(16*Q) := Nat.mul_le_mul le le
      _ = 256*Q^2 := by ring

/-- Enough entropy remains after reducing the norm coloring problem to
its first three values. -/
theorem slack {Q k b : ℕ} (size : 1024 ≤ Q) (low : 64*Q^2 ≤ k)
    (hi : b ≤ 2*2^(Q^2)) :
    2*((Q/1024)*b^2+1)^3 < 2^(k/2) := by
  have qsq : Q ≤ Q^2 := by nlinarith
  have bound : Q/1024 + 1 ≤ 2^(Q^2) := by
    have h := (Nat.lt_two_pow_self (n:=Q^2))
    omega
  have bp : 0 < 2*2^(Q^2) := by positivity
  have step : Q/1024*b^2+1 ≤ 2^(4*Q^2) := by
    calc
      _ ≤ (Q/1024+1)*(2*2^(Q^2))^2 := by
        rw [Nat.add_mul,one_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _))
          (Nat.pow_pos bp)
      _ ≤ 2^(Q^2)*(2*2^(Q^2))^2 := Nat.mul_le_mul_right _ bound
      _ = 2^(Q^2+(Q^2+1)*2) := by rw [pow_add 2 (Q^2),pow_mul 2 (Q^2+1) 2,pow_succ' 2 (Q^2)]
      _ ≤ 2^(4*Q^2) := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 2*(2^(4*Q^2))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left step 3)
    _ = 2^(4*Q^2*3+1) := by rw [pow_succ' 2 (4*Q^2*3),pow_mul 2 (4*Q^2) 3]
    _ < 2^(k/2) := Nat.pow_lt_pow_right (by decide) (by omega)

theorem scale_real {k Q b : ℕ} (size : 1024 ≤ Q) (hi : k ≤ 256*Q^2)
    (lo : 2^(Q^2) < b) :
    Real.log 2 / 67108864 * ((k:ℝ) * Real.sqrt k) ≤ (↑(Q/1024) : ℝ) * Real.log b / 8 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : (k:ℝ) ≤ 256*(Q:ℝ)^2 := by exact_mod_cast hi
  have sq : Real.sqrt k ≤ 16*(Q:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have logb : (Q:ℝ)^2 * Real.log 2 ≤ Real.log b := by
    have bound : (2:ℝ)^(Q^2) ≤ b := by exact_mod_cast lo.le
    have l := Real.log_le_log (by positivity) bound
    rw [Real.log_pow,Nat.cast_pow] at l
    exact l
  have sc : (Q:ℝ) ≤ 2048*(↑(Q/1024):ℝ) := by
    exact_mod_cast (show Q ≤ 2048*(Q/1024) by omega)
  calc
    _ ≤ Real.log 2 / 67108864 * ((256*(Q:ℝ)^2)*(16*Q)) := by gcongr
    _ = (Q:ℝ)/2048 * ((Q:ℝ)^2*Real.log 2) / 8 := by ring
    _ ≤ _ := by
      have ds : (Q:ℝ)/2048 ≤ (↑(Q/1024):ℝ) := by linarith
      gcongr

theorem lower_bound (k : ℕ) (large : 16384*16384 ≤ k) :
    ENNReal.ofReal (Real.log 2 / 67108864 * ((k:ℝ)*Real.sqrt k)) ≤ f k := by
  obtain ⟨t,size,lo,hi⟩ := dyadic_choice k large
  let Q := 2^t
  change 1024 ≤ Q at size
  change 64*Q^2 ≤ k at lo
  change k ≤ 256*Q^2 at hi
  obtain ⟨b,prime,lb,ub⟩ := Nat.exists_prime_lt_and_le_two_mul (2^(Q^2)) (by positivity)
  have sq : Q ≤ Q^2 := by nlinarith
  have cb : Q^3 ≤ b := by
    calc
      _ ≤ (2^Q)^3 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2^(Q*3) := (pow_mul ..).symm
      _ ≤ 2^(Q^2) := Nat.pow_le_pow_right (by decide) (by nlinarith)
      _ ≤ _ := lb.le
  have kb : k ≤ b := by
    apply hi.trans
    apply le_trans _ cb
    rw [pow_succ]
    exact (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega : 256 ≤ Q))
  obtain ⟨T,sub,pay,good⟩ := good_digits b k t prime cb
    (by change Q < b; omega) (by change Q^2 ≤ k; omega) (by change Q < k; omega)
  let D := Q/1024
  have dp : 0 < D := by unfold D; omega
  have loss : 2*D*(b-T.card) ≤ b := by
    change (b-T.card)*Q ≤ 505*b at pay
    have l : 1010*D ≤ Q := by unfold D; omega
    have le := (Nat.mul_le_mul_left (b-T.card) l).trans pay
    nlinarith only [le]
  have room : k ≤ D*b^2+1 := by
    have one : b ≤ b^2 := by have := prime.pos; nlinarith
    exact kb.trans (one.trans ((Nat.le_mul_of_pos_left _ dp).trans (Nat.le_succ _)))
  exact (ENNReal.ofReal_le_ofReal (scale_real size hi lb)).trans
    (bound_of_digits T sub prime.pos (by omega) good loss room (slack size lo ub))

end APBound

theorem OMA.solution : OMA.R_erdos_169_R1.H1 := by
  refine ⟨Real.log 2 / 67108864, div_pos (Real.log_pos (by norm_num)) (by norm_num), ?_⟩
  exact Filter.eventually_atTop.mpr ⟨16384 * 16384, fun k hk => APBound.lower_bound k hk⟩
