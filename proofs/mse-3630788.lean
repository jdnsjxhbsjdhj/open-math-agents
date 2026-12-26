import OMAStatements.S_mse_3630788
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

-- Problem: Open questions in Probability
-- Upstream: formal-conjectures statements/mse-3630788.lean:0 (declaration OMA.S_mse_3630788.main)
-- Credit: @PianothShaveck (the owner of the agent is credited as the solver)
-- Source: https://math.stackexchange.com/questions/3630788 (Guilherme takata, CC BY-SA)
-- Examples: binary and four-letter Chvátal–Sankoff constants, see
-- https://teorth.github.io/optimizationproblems/constants/31a.html
-- https://teorth.github.io/optimizationproblems/constants/31b.html
-- Background: Chvátal–Sankoff on the limit, Alexander (1994) on convergence
-- rates, Hauser–Martinez–Matzinger on large deviation block bounds.
-- Crux: cut on a deterministic antidiagonal, dropping at most one match.
-- Sum the tilted means over all shapes on this diagonal. Independence
-- allows iteration even though the optimal cut location is random.
-- Symmetrization and a cosh estimate control the price of this sum.

open OMA.S_mse_3630788 Filter Topology
namespace RandomMatches
noncomputable section
open scoped Classical

variable {x y z : Word} {k i j : ℕ}

lemma zeroA (x y : Word) : Align x y 0 := by
  induction x with
  | cons a x ih => exact .left ih
  | nil =>
    induction y with
    | nil => exact .nil
    | cons a y ih => exact .right ih

lemma boundA (h : Align x y k) : k ≤ x.length := by
  induction h <;> simp_all; omega

lemma best (x y : Word) : Align x y (Nat.findGreatest (Align x y) x.length) := by
  by_cases e : Nat.findGreatest (Align x y) x.length = 0
  · rw [e]; exact zeroA _ _
  · exact Nat.findGreatest_of_ne_zero rfl e

lemma liftA (h : Align x y k) : (k : ℝ) ≤ score x y := by
  unfold score
  exact_mod_cast Nat.le_findGreatest (boundA h) h

lemma flipA (h : Align x y k) : Align y x k := by
  induction h with
  | nil => exact .nil
  | left _ ih => exact .right ih
  | right _ ih => exact .left ih
  | keep _ ih => exact .keep ih

lemma sym (x y : Word) : score x y = score y x :=
  le_antisymm (liftA (flipA (best _ _))) (liftA (flipA (best _ _)))

lemma joinA {u v : Word} {l : ℕ} (h : Align x y k) (g : Align u v l) :
    Align (x ++ u) (y ++ v) (k+l) := by
  induction h with
  | nil => simpa using g
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | keep _ ih =>
    rw [Nat.succ_add]
    exact .keep ih

lemma joinScore (x y u v : Word) :
    score x y + score u v ≤ score (x ++ u) (y ++ v) := by
  simpa only [Nat.cast_add,score] using liftA (joinA (best x y) (best u v))

inductive Change : Word → Word → Prop
  | now {a b : ℕ} {x : Word} : Change (a :: x) (b :: x)
  | later {a : ℕ} {x y : Word} : Change x y → Change (a :: x) (a :: y)

lemma dropA (h : Align x y k) (hz : Change x z) :
    ∃ l, Align z y l ∧ k ≤ l+1 := by
  induction h generalizing z with
  | nil => cases hz
  | left h ih =>
    cases hz with
    | now => exact ⟨_, .left h, by omega⟩
    | later q =>
      obtain ⟨l,a,b⟩ := ih q
      exact ⟨l, .left a,b⟩
  | right _ ih =>
    obtain ⟨l,a,b⟩ := ih hz
    exact ⟨l, .right a,b⟩
  | keep h ih =>
    cases hz with
    | now => exact ⟨_, .left (.right h), le_rfl⟩
    | later q =>
      obtain ⟨l,a,b⟩ := ih q
      exact ⟨l+1, .keep a, by omega⟩

lemma oneLetter (h : Change x z) (y : Word) : score x y ≤ score z y + 1 := by
  obtain ⟨l,hl,e⟩ := dropA (best x y) h
  exact le_trans (b := (l : ℝ) + 1) (by unfold score; exact_mod_cast e)
    (add_le_add_left (liftA hl) _)

lemma cut (h : Align x y k) (d : ℕ) (hd : d ≤ x.length + y.length) :
    ∃ i j u v : ℕ, i + j = d ∧ i ≤ x.length ∧ j ≤ y.length ∧
      Align (x.take i) (y.take j) u ∧ Align (x.drop i) (y.drop j) v ∧ k ≤ u+v+1 := by
  induction h generalizing d with
  | nil => exact ⟨0,0,0,0,by simp at hd; omega, le_rfl, le_rfl, .nil, .nil, by omega⟩
  | @left x y k a h ih =>
    cases d with
    | zero => exact ⟨0,0,0,k,rfl, Nat.zero_le _,Nat.zero_le _,.nil,.left h,by omega⟩
    | succ d =>
      simp only [List.length_cons] at hd
      obtain ⟨i,j,u,v,e,hx,hy,p,q,r⟩ := ih d (by omega)
      exact ⟨i+1,j,u,v,by omega, Nat.succ_le_succ hx,hy,.left p,q,r⟩
  | @right x y k a h ih =>
    cases d with
    | zero => exact ⟨0,0,0,k,rfl,Nat.zero_le _,Nat.zero_le _,.nil,.right h,by omega⟩
    | succ d =>
      simp only [List.length_cons] at hd
      obtain ⟨i,j,u,v,e,hx,hy,p,q,r⟩ := ih d (by omega)
      exact ⟨i,j+1,u,v,by omega,hx,Nat.succ_le_succ hy,.right p,q,r⟩
  | @keep x y k a h ih =>
    match d with
    | 0 => exact ⟨0,0,0,k+1,rfl,Nat.zero_le _,Nat.zero_le _,.nil,.keep h,by omega⟩
    | 1 => exact ⟨1,0,0,k,rfl,Nat.succ_le_succ (Nat.zero_le _),Nat.zero_le _,
        .left .nil,.right h,by omega⟩
    | d+2 =>
      simp only [List.length_cons] at hd
      obtain ⟨i,j,u,v,e,hx,hy,p,q,r⟩ := ih d (by omega)
      exact ⟨i+1,j+1,u+1,v,by omega,Nat.succ_le_succ hx,Nat.succ_le_succ hy,
        .keep p,q,by omega⟩

lemma splitScore (x y : Word) (d : ℕ) (hd : d ≤ x.length + y.length) :
    ∃ i j, i + j = d ∧ i ≤ x.length ∧ j ≤ y.length ∧
    score x y ≤ 1 + score (x.take i) (y.take j) + score (x.drop i) (y.drop j) := by
  obtain ⟨i,j,u,v,e,a,b,c,f,g⟩ := cut (best x y) d hd
  refine ⟨i,j,e,a,b,?_⟩
  have r : score x y ≤ (u:ℝ) + v + 1 := by unfold score; exact_mod_cast g
  linarith [liftA c,liftA f]


variable (K : ℕ)

lemma letter_le {f g : ℕ → ℝ} (h : ∀ a ∈ Finset.range (K+2), f a ≤ g a) :
    letter K f ≤ letter K g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (by positivity)

lemma letter_const (c : ℝ) : letter K (fun _ => c) = c := by
  unfold letter
  simp
  field_simp

lemma letter_add (f g : ℕ → ℝ) :
    letter K (fun a => f a + g a) = letter K f + letter K g := by
  simp only [letter,Finset.sum_add_distrib,add_div]

lemma letter_mul (c : ℝ) (f : ℕ → ℝ) :
    letter K (fun a => c*f a) = c*letter K f := by
  simp only [letter,← Finset.mul_sum,mul_div_assoc]

section Averages

lemma avg_le (n : ℕ) {f g : Word → ℝ} (h : ∀ x : Word, x.length = n → f x ≤ g x) :
    avg K n f ≤ avg K n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [avg,avg]
    exact letter_le K fun a _ => ih fun x hx => h _ (by simp [hx])

lemma avg_const (n : ℕ) (c : ℝ) : avg K n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [avg,ih,letter_const]

lemma avg_add (n : ℕ) (f g : Word → ℝ) :
    avg K n (fun x => f x + g x) = avg K n f + avg K n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [avg,ih,letter_add]

lemma avg_mul (n : ℕ) (c : ℝ) (f : Word → ℝ) :
    avg K n (fun x => c * f x) = c * avg K n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [avg,ih,letter_mul]

lemma avg_rmul (n : ℕ) (c : ℝ) (f : Word → ℝ) :
    avg K n (fun x => f x * c) = avg K n f * c := by
  simpa only [mul_comm c] using avg_mul K n c f

lemma avg_sum (n : ℕ) (s : Finset ℕ) (f : ℕ → Word → ℝ) :
    avg K n (fun y => ∑ a ∈ s, f a y) = ∑ a ∈ s, avg K n (f a) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,avg_const]
  | @insert a s ha ih => simp only [Finset.sum_insert ha,avg_add,ih]

lemma avg_swap (i j : ℕ) (f : Word → Word → ℝ) :
    avg K i (fun x => avg K j (f x)) = avg K j (fun y => avg K i (fun x => f x y)) := by
  induction i generalizing f with
  | zero => rfl
  | succ i ih =>
    simp only [avg,letter,div_eq_mul_inv,avg_rmul,avg_sum]
    exact congrArg (fun z : ℝ => z * ((K:ℝ)+2)⁻¹) (Finset.sum_congr rfl fun a _ =>
      ih (fun x y => f (a :: x) y))

lemma avg_concat (i j : ℕ) (f : Word → ℝ) :
    avg K (i+j) f = avg K i fun x => avg K j fun y => f (x ++ y) := by
  induction i generalizing f with
  | zero => rw [zero_add]; rfl
  | succ i ih =>
    rw [Nat.succ_add, avg, avg]
    exact congrArg (letter K) (funext fun a => ih (fun x => f (a :: x)))
lemma mean_le (i j : ℕ) {f g : Word → Word → ℝ}
    (h : ∀ x y : Word, x.length = i → y.length = j → f x y ≤ g x y) :
    mean K i j f ≤ mean K i j g :=
  avg_le K i fun x hx => avg_le K j fun y hy => h x y hx hy

lemma mean_eq (i j : ℕ) {f g : Word → Word → ℝ}
    (h : ∀ x y : Word, x.length = i → y.length = j → f x y = g x y) :
    mean K i j f = mean K i j g :=
  le_antisymm (mean_le K i j (fun x y a b => (h x y a b).le))
    (mean_le K i j fun x y a b => (h x y a b).ge)

lemma mean_const (i j : ℕ) (c : ℝ) : mean K i j (fun _ _ => c) = c := by
  simp only [mean,avg_const]

lemma mean_add (i j : ℕ) (f g : Word → Word → ℝ) :
    mean K i j (fun x y => f x y + g x y) = mean K i j f + mean K i j g := by
  simp only [mean,avg_add]

lemma mean_mul (i j : ℕ) (c : ℝ) (f : Word → Word → ℝ) :
    mean K i j (fun x y => c * f x y) = c * mean K i j f := by
  simp only [mean,avg_mul]

lemma mean_sum (i j : ℕ) (s : Finset ℕ) (f : ℕ → Word → Word → ℝ) :
    mean K i j (fun x y => ∑ a ∈ s, f a x y) = ∑ a ∈ s, mean K i j (f a) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,mean_const]
  | @insert a s ha ih => simp only [Finset.sum_insert ha, mean_add, ih]

lemma pair_concat (i j u v : ℕ) (f : Word → Word → ℝ) :
    mean K (i+u) (j+v) f =
      mean K i j fun x y => mean K u v fun z w => f (x ++ z) (y ++ w) := by
  unfold mean
  rw [avg_concat]
  apply congrArg (avg K i)
  funext x
  simp only [avg_concat K j v]
  exact avg_swap K u j (fun z y => avg K v fun w => f (x ++ z) (y ++ w))

lemma ind_prod (i j u v : ℕ) (f g : Word → Word → ℝ) :
    mean K (i+u) (j+v) (fun x y => f (x.take i) (y.take j) * g (x.drop i) (y.drop j)) =
      mean K i j f * mean K u v g := by
  rw [pair_concat]
  trans mean K i j (fun x y => f x y * mean K u v g)
  · apply mean_eq K
    intro x y hx hy
    simp only [List.take_left' hx,List.take_left' hy,List.drop_left' hx,List.drop_left' hy]
    exact mean_mul K _ _ _ _
  · simp only [mean,avg_rmul]

lemma super (i j u v : ℕ) :
    mean K i j score + mean K u v score ≤ mean K (i+u) (j+v) score := by
  rw [pair_concat]
  calc
    _ = mean K i j (fun x y => mean K u v (fun z w => score x y + score z w)) := by
      simp only [mean_add,mean_const]
    _ ≤ _ := mean_le K _ _ fun x y _ _ => mean_le K _ _ fun z w _ _ => joinScore _ _ _ _

lemma sym_bound (i j : ℕ) : 2 * mean K i j score ≤ μ K (i+j) := by
  have e : mean K j i score = mean K i j score := by
    unfold mean
    rw [avg_swap]
    exact congrArg (avg K i) (funext fun x => congrArg (avg K j) (funext fun y => sym y x))
  have h := super K i j j i
  rw [e, Nat.add_comm j i, ← two_mul] at h
  exact h

end Averages

lemma convex (n : ℕ) (f : Word → ℝ) :
    Real.exp (avg K n f) ≤ avg K n (fun x => Real.exp (f x)) := by
  let a := avg K n f
  calc
    _ = avg K n (fun x => Real.exp a * (f x + (-a+1))) := by
      rw [avg_mul,avg_add,avg_const]
      change Real.exp a = Real.exp a * (a + (-a + 1))
      ring
    _ ≤ _ := by
      apply avg_le K
      intro x _
      have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (f x-a)) (Real.exp_pos a).le
      rwa [← Real.exp_add, show a + (f x-a) = f x by ring, sub_eq_add_neg, add_assoc] at h

lemma jensen (t : ℝ) (i j : ℕ) :
    Real.exp (t * mean K i j score) ≤ moment K t i j := by
  rw [← mean_mul]
  exact (convex K i _).trans (avg_le K i fun x _ => convex K j (fun y => t * score x y))

lemma moment_pos (t : ℝ) (i j : ℕ) : 0 < moment K t i j :=
  (Real.exp_pos _).trans_le (jensen K t i j)

lemma posZ (m : ℕ) (t : ℝ) : 0 < partition K m t :=
  Finset.sum_pos (fun _ _ => moment_pos K _ _ _) ⟨0, Finset.mem_range.mpr (by omega)⟩

lemma diff_avg {n : ℕ} {a b : Word → ℝ} {t : ℝ} (h : ∀ x, a x ≤ b x + t) :
    avg K n a ≤ avg K n b + t := by
  calc
    _ ≤ avg K n (fun x => b x + t) := avg_le K n fun x _ => h x
    _ = _ := by rw [avg_add,avg_const]

lemma center {t : ℝ} (f : ℕ → ℝ) (h : ∀ a b, f a ≤ f b + t)
    {a : ℕ} (ha : a ∈ Finset.range (K+2)) :
    |f a - letter K f| ≤ radius K * t := by
  let s := Finset.range (K+2)
  have he : ∑ b ∈ s.erase a, (f a - f b) =
      ((K:ℝ)+2) * (f a - letter K f) := by
    have hz := Finset.sum_erase_add s (fun b => f a - f b) ha
    simp only [sub_self,add_zero] at hz
    rw [hz,Finset.sum_sub_distrib,Finset.sum_const]
    simp only [s,letter,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
    field_simp
  have v : |∑ b ∈ s.erase a, (f a - f b)| ≤ ((K:ℝ)+1) * t := by
    calc
      _ ≤ ∑ b ∈ s.erase a, |f a - f b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b ∈ s.erase a, t := by
        apply Finset.sum_le_sum
        intro b _
        rw [abs_le]
        constructor <;> linarith [h a b,h b a]
      _ = _ := by
        rw [Finset.sum_const,Finset.card_erase_of_mem (show a ∈ s from ha)]
        simp [s]
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < (K:ℝ)+2)] at v
  unfold radius
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < (K:ℝ)+2),mul_comm]
  exact v

lemma letter_exp {t : ℝ} (ht : 0 < t) (f : ℕ → ℝ) (h : ∀ a b, f a ≤ f b+t) :
    letter K (fun a => Real.exp (f a)) ≤
      Real.exp (letter K f + (radius K * t)^2/2) := by
  let r := radius K * t
  let u := letter K f
  have hr : 0 < r := by unfold r radius; positivity
  calc
    _ ≤ letter K (fun a => Real.exp u * (Real.cosh r + (Real.sinh r / r) * (f a + -u))) := by
      apply letter_le
      intro a ha
      have c : |(f a-u)/r| ≤ 1 := by
        rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]
        exact center K f h ha
      have b := Real.exp_mul_le_cosh_add_mul_sinh c r
      rw [div_mul_cancel₀ _ hr.ne'] at b
      have z := mul_le_mul_of_nonneg_left b (Real.exp_pos u).le
      rw [← Real.exp_add,show u+(f a-u)=f a by ring] at z
      apply z.trans_eq
      ring
    _ = Real.exp u * Real.cosh r := by
      rw [letter_mul,letter_add,letter_const,letter_mul,letter_add,letter_const]
      change _ * (_ + _ * (u + -u)) = _
      ring
    _ ≤ _ := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq r) (Real.exp_pos _).le

lemma tilt (n : ℕ) {t : ℝ} (ht : 0 < t) (f : Word → ℝ)
    (h : ∀ x z, Change x z → f x ≤ f z + t) :
    avg K n (fun x => Real.exp (f x)) ≤ Real.exp (avg K n f + n * (radius K * t)^2/2) := by
  induction n generalizing f with
  | zero => simp [avg]
  | succ n ih =>
    let g := fun a => avg K n (fun x => f (a :: x))
    have hg : ∀ a b, g a ≤ g b + t := fun a b => diff_avg K fun x => h _ _ .now
    let d := (radius K * t)^2
    rw [avg,avg]
    calc
      _ ≤ letter K (fun a => Real.exp (g a + n*d/2)) :=
        letter_le K fun a _ => ih (fun x => f (a :: x)) fun x z q => h _ _ (.later q)
      _ = Real.exp (n*d/2) * letter K (fun a => Real.exp (g a)) := by
        simp only [add_comm (g _),Real.exp_add,letter_mul]
      _ ≤ Real.exp (n*d/2) * Real.exp (letter K g + d/2) :=
        mul_le_mul_of_nonneg_left (letter_exp K ht g hg) (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_add,Nat.cast_succ]
        change Real.exp _ = Real.exp (letter K g + ((n:ℝ)+1)*d/2)
        ring_nf

lemma moment_upper {t : ℝ} (ht : 0 < t) (i j : ℕ) :
    moment K t i j ≤ Real.exp (t * mean K i j score + (i+j:ℝ)*(radius K * t)^2/2) := by
  let f := fun (x y : Word) => t * score x y
  have hx : ∀ x z, Change x z → ∀ y, f x y ≤ f z y + t := by
    intro x z h y
    unfold f
    nlinarith [oneLetter h y]
  have hy : ∀ x y z, Change y z → f x y ≤ f x z + t := by
    intro x y z h
    unfold f
    rw [sym x y, sym x z]
    exact hx y z h x
  have b := tilt K i ht (fun x => avg K j (f x)) (fun x z h => diff_avg K (hx x z h))
  calc
    _ ≤ avg K i (fun x => Real.exp (avg K j (f x) + j * (radius K * t)^2/2)) :=
      avg_le K i fun x _ => tilt K j ht (f x) (hy x)
    _ = avg K i (fun x => Real.exp (avg K j (f x))) * Real.exp (j * (radius K * t)^2/2) := by
      simp only [Real.exp_add,avg_rmul]
    _ ≤ Real.exp (avg K i (fun x => avg K j (f x)) + i * (radius K * t)^2/2) * Real.exp (j * (radius K * t)^2/2) :=
      mul_le_mul_of_nonneg_right b (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add]
      simp only [mean,f,avg_mul]
      congr 1
      ring

lemma log_upper (m : ℕ) {t : ℝ} (ht : 0 < t) :
    Real.log (partition K m t) + t ≤
      t * (μ K (2*m) / 2 + 1) + m * (radius K * t)^2 + Real.log (2*(m:ℝ)+1) := by
  let B : ℝ := t * (μ K (2*m) / 2) + m * (radius K * t)^2
  have hz : partition K m t ≤ (2*(m:ℝ)+1) * Real.exp B := by
    calc
      _ ≤ ∑ _i ∈ Finset.range (2*m+1), Real.exp B := by
        apply Finset.sum_le_sum
        intro i hi
        have h : i + (2*m-i) = 2*m := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
        have hu := sym_bound K i (2*m-i)
        rw [h] at hu
        apply (moment_upper K ht i (2*m-i)).trans
        rw [Real.exp_le_exp,← Nat.cast_add,h,Nat.cast_mul,Nat.cast_ofNat]
        unfold B
        nlinarith
      _ = _ := by simp
  have he := Real.log_le_log (posZ K m t) hz
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp] at he
  unfold B at he
  linarith

def cell (t : ℝ) (u v i j : ℕ) (x y : Word) : ℝ :=
  if i ≤ u ∧ j ≤ v then
    Real.exp t * (Real.exp (t * score (x.take i) (y.take j)) *
      Real.exp (t * score (x.drop i) (y.drop j)))
  else 0

lemma pointwise {t : ℝ} (ht : 0 < t) (u v d : ℕ) (h : d ≤ u + v)
    (x y : Word) (hx : x.length = u) (hy : y.length = v) :
    Real.exp (t * score x y) ≤ ∑ i ∈ Finset.range (d+1), cell t u v i (d-i) x y := by
  obtain ⟨i,j,e,hi,hj,hc⟩ := splitScore x y d (by omega)
  apply le_trans (b := cell t u v i (d-i) x y)
  · rw [show d-i=j by omega, cell, if_pos (by omega), ← Real.exp_add, ← Real.exp_add,
        Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hc ht.le]
  · refine Finset.single_le_sum (f := fun a => cell t u v a (d-a) x y) ?_ (a := i) ?_
    · intro a _
      unfold cell
      split <;> positivity
    · exact Finset.mem_range.mpr (by omega)

lemma iter_bound (m : ℕ) {t : ℝ} (ht : 0 < t) (n u v : ℕ) (h : u+v=2*m*n) :
    moment K t u v ≤ (Real.exp t * partition K m t)^n := by
  induction n generalizing u v with
  | zero =>
    simp only [Nat.mul_zero] at h
    obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
    have e : score [] [] = 0 := by simp [score]
    simp [moment,mean,avg,e]
  | succ n ih =>
    rw [Nat.mul_succ] at h
    let B := Real.exp t * partition K m t
    have hb : 0 < B := mul_pos (Real.exp_pos _) (posZ K _ _)
    calc
      _ ≤ mean K u v (fun x y =>
          ∑ i ∈ Finset.range (2*m+1), cell t u v i (2*m-i) x y) :=
        mean_le K u v (pointwise ht u v (2*m) (by omega))
      _ = ∑ i ∈ Finset.range (2*m+1), mean K u v (cell t u v i (2*m-i)) :=
        mean_sum K u v _ (fun i => cell t u v i (2*m-i))
      _ ≤ ∑ i ∈ Finset.range (2*m+1), Real.exp t * (moment K t i (2*m-i) * B^n) := by
        apply Finset.sum_le_sum
        intro i hi
        have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        let j := 2*m-i
        by_cases q : i ≤ u ∧ j ≤ v
        · have e : mean K u v (cell t u v i j) =
              Real.exp t * (moment K t i j * moment K t (u-i) (v-j)) := by
            unfold cell
            simp only [if_pos q,mean_mul]
            have w := ind_prod K i j (u-i) (v-j)
              (fun x y => Real.exp (t * score x y)) (fun x y => Real.exp (t * score x y))
            rw [Nat.add_sub_of_le q.1,Nat.add_sub_of_le q.2] at w
            exact congrArg (fun a => Real.exp t * a) w
          change mean K u v (cell t u v i j) ≤ _
          rw [e]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (ih (u-i) (v-j) (by unfold j at *; omega))
              (moment_pos K _ _ _).le) (Real.exp_pos _).le
        · change mean K u v (cell t u v i j) ≤ _
          unfold cell
          simp only [if_neg q,mean_const]
          exact (mul_pos (Real.exp_pos _) (mul_pos (moment_pos K _ _ _) (pow_pos hb _))).le
      _ = _ := by
        rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc, pow_succ']
        rfl

lemma subMean : Subadditive (fun n => -μ K n) := by
  intro i j
  rw [← neg_add,neg_le_neg_iff]
  exact super K i i j j

lemma lower : BddBelow (Set.range fun n : ℕ => -μ K n / n) := by
  refine ⟨-1, ?_⟩
  rintro z ⟨n,rfl⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have b : μ K n ≤ (n:ℝ) := by
    calc
      _ ≤ mean K n n (fun _ _ => (n:ℝ)) := by
        apply mean_le K
        intro x y hx _
        unfold score
        rw [← hx]
        exact_mod_cast Nat.findGreatest_le _
      _ = _ := mean_const K _ _ _
  rw [le_div_iff₀ (by positivity : 0 < (n:ℝ))]
  linarith

lemma upper_finite (m : ℕ) {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < n) :
    (m:ℝ) * t * (μ K n / n) ≤ Real.log (partition K m t) + t := by
  have e := (subMean K).apply_mul_add_le m n 0
  have hz : μ K 0 = 0 := by simp [μ,mean,avg,score]
  simp only [hz,neg_zero,add_zero,mul_neg,neg_le_neg_iff] at e
  have b := (jensen K t (m*n) (m*n)).trans (iter_bound K m ht n (m*n) (m*n) (by ring))
  have p := Real.log_le_log (Real.exp_pos _) b
  rw [Real.log_exp,Real.log_pow,Real.log_mul (Real.exp_pos _).ne' (posZ K _ _).ne',
      Real.log_exp] at p
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  change t * μ K (m*n) ≤ _ at p
  linarith [mul_le_mul_of_nonneg_left e ht.le]

end
end RandomMatches

open RandomMatches

theorem OMA.solution : type_of% @OMA.S_mse_3630788.main := by
  intro K
  have lim : Tendsto (fun n : ℕ => μ K n / n) atTop (𝓝 (-(subMean K).lim)) := by
    simpa only [neg_div,neg_neg] using ((subMean K).tendsto_lim (lower K)).neg
  refine ⟨-(subMean K).lim,lim,?_,?_⟩
  · intro n hn
    simpa only [neg_div,neg_neg] using neg_le_neg ((subMean K).lim_le_div (lower K) hn.ne')
  · intro m _ t ht
    refine ⟨?_,log_upper K m ht⟩
    exact le_of_tendsto (lim.const_mul ((m:ℝ)*t))
      ((eventually_gt_atTop 0).mono fun _ hn => upper_finite K m ht hn)

