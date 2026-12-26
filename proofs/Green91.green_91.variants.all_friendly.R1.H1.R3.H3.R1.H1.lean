import OMAReductions.R_Green91_green_91_variants_all_friendly_R1_H1_R3_H3_R1
import Mathlib.Combinatorics.SetFamily.FourFunctions

-- Credit: @wholien
/-! Tilt only the edges inside one block. Each internal edge contributes half
its log likelihood ratio at each endpoint. The external degrees are independent
binomials, so Jensen reduces the count to a one-vertex log-tail estimate.

Translate a window of fair binomial masses and bound the change of their
logarithms by a quadratic. The first two tilted moments then give a base
of 0.5001 per vertex. FKG combines 80 blocks, allowing overlap for rounding. -/
namespace Coins
open Finset SimpleGraph
open scoped Classical
noncomputable section

def B (q : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | n+1, f => (1-q)*B q n f + q*B q n (fun j => f (j+1))

variable {V : Type} [Fintype V] [DecidableEq V]
abbrev Graph (V : Type) := SimpleGraph V
def flipEdge (x y : V) (g : Graph V) := (g \ edge x y) ⊔ (edge x y \ g)

omit [Fintype V] in
lemma flip_twice (x y : V) (g : Graph V) : flipEdge x y (flipEdge x y g) = g := by
  ext a b
  simp only [flipEdge,sup_adj,sdiff_adj]
  tauto

omit [Fintype V] [DecidableEq V] in
lemma flip_at {x y : V} (h : x ≠ y) (g : Graph V) :
    (flipEdge x y g).Adj x y ↔ ¬g.Adj x y := by
  simp [flipEdge,edge_adj,h]

omit [Fintype V] [DecidableEq V] in
lemma flip_else {x y u v : V} (g : Graph V) (a : u ≠ x ∨ v ≠ y) (b : u ≠ y ∨ v ≠ x) :
    (flipEdge x y g).Adj u v ↔ g.Adj u v := by
  have h : ¬(edge x y).Adj u v := by rw [edge_adj]; tauto
  simp [flipEdge,h]

def deg (g : Graph V) (x : V) (S : Finset V) := (S.filter (g.Adj x)).card

omit [Fintype V] in
lemma deg_eq (g : Graph V) (x : V) (S : Finset V) {y : V} (hy : y ∉ S) :
    deg g x (insert y S) = if g.Adj x y then deg g x S + 1 else deg g x S := by
  unfold deg; rw [filter_insert]; split <;> simp [*]

lemma deg_flip (g : Graph V) {x y u : V} {S : Finset V}
    (a : u ≠ x ∨ y ∉ S) (b : u ≠ y ∨ x ∉ S) : deg (flipEdge x y g) u S = deg g u S := by
  unfold deg; congr 1; ext v
  simp only [mem_filter]
  apply and_congr_right; intro hv
  apply flip_else g <;> grind

lemma marginal (W : Graph V → ℝ) (q : ℝ) (x : V) (S : Finset V) (hx : x ∉ S)
    (bal : ∀ y ∈ S, ∀ g : Graph V, g.Adj x y → (1-q)*W g = q*W (flipEdge x y g))
    (f : ℕ → ℝ) : (∑ g, W g * f (deg g x S)) = (∑ g, W g) * B q S.card f := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [deg,B,sum_mul]
  | @insert y S hy ih =>
    simp only [mem_insert,not_or] at hx
    obtain ⟨ne,hx⟩ := hx
    specialize ih hx (fun z hz => bal z (mem_insert_of_mem hz))
    rw [card_insert_of_notMem hy,B,mul_add,mul_left_comm _ (1-q),mul_left_comm _ q,
      ← ih,← ih,mul_sum,mul_sum,← sum_add_distrib]
    let D (g : Graph V) := W g * f (deg g x (insert y S)) -
      ((1-q)*(W g * f (deg g x S)) + q*(W g * f (deg g x S + 1)))
    have neg (g : Graph V) : D (flipEdge x y g) = -D g := by
      have h := bal y (mem_insert_self _ _)
      unfold D
      rw [deg_eq _ _ S hy,deg_eq _ _ S hy,deg_flip _ (.inr hy) (.inl ne)]
      simp only [flip_at ne]
      by_cases hg : g.Adj x y
      · simp only [hg,not_true_eq_false,if_false,if_true]
        linear_combination (f (deg g x S + 1) - f (deg g x S)) * h g hg
      · specialize h (flipEdge x y g) ((flip_at ne g).mpr hg)
        rw [flip_twice] at h
        simp only [hg,not_false_eq_true,if_false,if_true]
        linear_combination (f (deg g x S + 1) - f (deg g x S)) * h
    have r := Equiv.sum_comp (⟨flipEdge x y, flipEdge x y, flip_twice x y, flip_twice x y⟩ : Graph V ≃ Graph V) D
    change ∑ g, D (flipEdge x y g) = ∑ g, D g at r
    simp only [neg,sum_neg_distrib] at r
    apply sub_eq_zero.mp
    rw [← sum_sub_distrib]
    change ∑ g, D g = 0
    linarith

def L (q : ℝ) (n j : ℕ) : ℝ :=
  (j * Real.log (2*q) + ((n:ℝ)-j) * Real.log (2*(1-q))) / 2

def W (q : ℝ) (S : Finset V) (g : Graph V) :=
  Real.exp (∑ x ∈ S, L q (S.card-1) (deg g x S))

lemma W_same (q : ℝ) (S : Finset V) (g : Graph V) {x y : V} (h : x ∉ S ∨ y ∉ S) :
    W q S (flipEdge x y g) = W q S g := by
  unfold W; congr 1; apply sum_congr rfl; intro u hu
  rw [deg_flip g (by grind) (by grind)]

lemma B_exp (q a b : ℝ) (n : ℕ) :
    B q n (fun j => Real.exp (a*j+b)) = ((1-q)+q*Real.exp a)^n * Real.exp b := by
  induction n generalizing b with
  | zero => simp [B]
  | succ n ih =>
    rw [B,ih,show (fun j : ℕ => Real.exp (a*↑(j+1)+b)) = (fun j : ℕ => Real.exp (a*j+(a+b))) by
      funext j; push_cast; congr 1; ring, ih,Real.exp_add,pow_succ]; ring

omit [Fintype V] in
lemma deg_erase (g : Graph V) (x : V) (S : Finset V) : deg g x (S.erase x) = deg g x S := by
  unfold deg; congr 1; ext y; simp; grind [SimpleGraph.irrefl]

lemma W_ins {q : ℝ} (S : Finset V) (g : Graph V) {x : V} (hx : x ∉ S) :
    W q (insert x S) g = W q S g * Real.exp (2*L q S.card (deg g x S)) := by
  unfold W
  rw [← Real.exp_add, sum_insert hx, card_insert_of_notMem hx, Nat.add_sub_cancel,
    deg_eq g x S hx, if_neg (g.loopless.irrefl x)]
  congr 1
  have step (y : V) (hy : y ∈ S) : L q S.card (deg g y (insert x S)) =
      L q (S.card-1) (deg g y S) + (if g.Adj x y then Real.log (2*q)/2 else Real.log (2*(1-q))/2) := by
    rw [deg_eq g y S hx, adj_comm (G := g) (u := y) (v := x)]
    unfold L; rw [Nat.cast_sub (card_pos.mpr ⟨y,hy⟩)]
    split <;> push_cast <;> ring
  rw [sum_congr rfl step,sum_add_distrib]
  unfold L deg
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have c := card_filter_add_card_filter_not (s := S) (g.Adj x)
  have c' : (((S.filter fun y => ¬g.Adj x y).card : ℕ) : ℝ) = S.card - ((S.filter (g.Adj x)).card:ℝ) := by
    rw [eq_sub_iff_add_eq, add_comm, ← Nat.cast_add]; exact_mod_cast c
  rw [c']; ring

lemma W_norm {q : ℝ} (hq : 0 < q) (hq' : q < 1) (S : Finset V) :
    ∑ g, W q S g = (Fintype.card (Graph V) : ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp [W]
  | @insert x S hx ih =>
    have h := marginal (W q S) (1/2) x S hx
      (fun y _ g _ => by rw [W_same _ _ _ (.inl hx)]; ring) (fun j => Real.exp (2*L q S.card j))
    simp_rw [W_ins S _ hx]
    rw [h,ih]
    have e : (fun j => Real.exp (2*L q S.card j)) = (fun j : ℕ =>
        Real.exp ((Real.log (2*q)-Real.log (2*(1-q)))*j + S.card*Real.log (2*(1-q)))) := by
      funext j; unfold L; congr 1; ring
    rw [e,B_exp,Real.exp_sub,Real.exp_nat_mul,Real.exp_log (by positivity : 0 < 2*q),
      Real.exp_log (by linarith : 0 < 2*(1-q)), ← mul_pow]
    have hp : 0 < 1-q := by linarith
    rw [show (1-1/2+1/2*(2*q/(2*(1-q))))*(2*(1-q)) = 1 by field_simp; ring,one_pow,mul_one]

lemma W_bal {q : ℝ} (hq : 0 < q) (hq' : q < 1) {S : Finset V} {x y : V} (hx : x ∈ S)
    (hy : y ∈ S.erase x) (g : Graph V) (he : g.Adj x y) :
    (1-q)*W q S g = q*W q S (flipEdge x y g) := by
  let T := S.erase x
  have hn : x ∉ T := notMem_erase _ _
  have step (k : Graph V) : W q S k = W q T k * Real.exp (2*L q T.card (deg k x T)) := by
    simpa only [T,insert_erase hx] using W_ins (q := q) T k hn
  have dd : deg g x T = deg (flipEdge x y g) x T + 1 := by
    have m : y ∈ T := hy
    conv_lhs => rw [← insert_erase m,deg_eq _ _ _ (notMem_erase _ _),if_pos he]
    conv_rhs => rw [← insert_erase m,deg_eq _ _ _ (notMem_erase _ _),if_neg (by simpa [flip_at he.ne] using he)]
    rw [deg_flip _ (.inr (notMem_erase _ _)) (.inl he.ne)]
  rw [step, step, W_same _ _ _ (.inl hn), dd]
  generalize deg (flipEdge x y g) x T = j
  rw [show 2*L q T.card (j+1) = 2*L q T.card j + (Real.log (2*q)-Real.log (2*(1-q))) by unfold L; push_cast; ring,
    Real.exp_add,Real.exp_sub,Real.exp_log (by positivity : 0 < 2*q),Real.exp_log (by linarith : 0 < 2*(1-q))]
  have hp : 0 < 1-q := by linarith
  field_simp

def P (n t j : ℕ) := B (1/2) n (fun k => if t ≤ j+k then 1 else 0)

lemma integrate (S : Finset V) {x : V} (hx : x ∈ S) (t : ℕ) (w : Graph V → ℝ)
    (hw : ∀ y ∉ S, ∀ g, w (flipEdge x y g) = w g) :
    ∑ g, w g * (if t ≤ g.degree x then 1 else 0) =
    ∑ g, w g * P Sᶜ.card t (deg g x S) := by
  let R := range (S.card+1)
  have split (f : Graph V → ℝ) : ∑ g, w g * f g =
      ∑ j ∈ R, ∑ g, (if deg g x S = j then w g else 0) * f g := by
    rw [sum_comm]; apply sum_congr rfl; intro g _
    have d : deg g x S ∈ R := mem_range.mpr (Nat.lt_succ_of_le (card_filter_le _ _))
    simp [ite_mul,d]
  rw [split,split (fun g => P Sᶜ.card t (deg g x S))]
  apply sum_congr rfl; intro j _
  let z (g : Graph V) := if deg g x S = j then w g else 0
  have h := marginal z (1/2) x Sᶜ (by simpa using hx) (by
    intro y hy g _
    have n := mem_compl.mp hy
    have ne : x ≠ y := by grind
    unfold z; rw [deg_flip _ (.inr n) (.inl ne),hw _ n]; ring) (fun k => if t ≤ j+k then 1 else 0)
  rw [sum_mul] at h
  refine Eq.trans ?_ (h.trans ?_) <;> apply sum_congr rfl <;> intro g _ <;> unfold z
  · have d : g.degree x = deg g x S + deg g x Sᶜ := by
      rw [← card_neighborFinset_eq_degree]; unfold deg
      rw [← card_union_of_disjoint (show Disjoint (S.filter (g.Adj x)) (Sᶜ.filter (g.Adj x)) by
            simp [Finset.disjoint_left]; grind),
        ← filter_union,union_compl]
      congr 1; ext; simp
    split <;> simp_all only [zero_mul]
  · split <;> simp_all only [zero_mul,P]

lemma block_count (S : Finset V) (t : ℕ) :
    (((univ : Finset (Graph V)).filter (fun g => ∀ x ∈ S, t ≤ g.degree x)).card : ℝ) =
      ∑ g : Graph V, ∏ x ∈ S, P Sᶜ.card t (deg g x S) := by
  let f (g : Graph V) (x : V) := if t ≤ g.degree x then (1:ℝ) else 0
  let p (g : Graph V) (x : V) := P Sᶜ.card t (deg g x S)
  suffices ∀ A B : Finset V, A ⊆ S → B ⊆ S → Disjoint A B →
      (∑ g, (∏ x ∈ A, f g x) * ∏ x ∈ B, p g x) = ∑ g, ∏ x ∈ A ∪ B, p g x by
    have h := this S ∅ Subset.rfl (empty_subset _) (disjoint_empty_right _)
    simp only [prod_empty,mul_one,union_empty] at h
    rw [← h,← sum_boole]
    apply sum_congr rfl; intro g _
    split
    · rename_i h; symm; apply prod_eq_one; intro i hi; simp [f,h i hi]
    · rename_i h; push Not at h; obtain ⟨i,hi,he⟩ := h
      symm; exact prod_eq_zero hi (by simp [f,he])
  intro A
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih =>
    intro B ha hb hd
    obtain ⟨xs,as⟩ := insert_subset_iff.mp ha
    obtain ⟨xb,d⟩ := disjoint_insert_left.mp hd
    let w (g : Graph V) := (∏ i ∈ A, f g i) * ∏ i ∈ B, p g i
    have hw : ∀ y ∉ S, ∀ g, w (flipEdge x y g) = w g := by
      intro y hy g; unfold w; congr 1
      · apply prod_congr rfl; intro i hi
        have e : (flipEdge x y g).degree i = g.degree i := by
          rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
          congr 1; ext v; simp only [mem_neighborFinset]; apply flip_else <;> grind
        simp [f,e]
      · apply prod_congr rfl; intro i hi
        unfold p; rw [deg_flip _ (.inr hy) (.inl (by grind))]
    have h := ih (insert x B) as (insert_subset xs hb) (disjoint_insert_right.mpr ⟨hx,d⟩)
    rw [union_insert] at h
    rw [insert_union, ← h]
    simp_rw [prod_insert hx,prod_insert xb]
    convert integrate S xs t w hw using 1 <;> apply sum_congr rfl <;> intro g _ <;> unfold w f p <;> ring

lemma block_bound (S : Finset V) (t : ℕ) {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (f : ℕ → ℝ) (low : ∀ j ≤ S.card-1, Real.exp (f j) ≤ P Sᶜ.card t j) :
    Real.exp (S.card * B q (S.card-1) (fun j => f j - L q (S.card-1) j)) * Fintype.card (Graph V) ≤
      (((univ : Finset (Graph V)).filter (fun g => ∀ x ∈ S, t ≤ g.degree x)).card : ℝ) := by
  let r := fun j => f j - L q (S.card-1) j
  let a := S.card * B q (S.card-1) r
  let D (g : Graph V) := ∑ x ∈ S, r (deg g x S)
  have avg : ∑ g, W q S g * D g = (∑ g, W q S g) * a := by
    unfold D; simp_rw [mul_sum]; rw [sum_comm]
    have step (x : V) (hx : x ∈ S) : ∑ g, W q S g * r (deg g x S) =
        (∑ g, W q S g) * B q (S.card-1) r := by
      have h := marginal (W q S) q x (S.erase x) (notMem_erase _ _)
        (fun _ hy => W_bal hq hq' hx hy) r
      simpa only [deg_erase,card_erase_of_mem hx] using h
    rw [sum_congr rfl step,sum_const,nsmul_eq_mul]; unfold a; ring
  rw [block_count]
  calc
    _ = ∑ g, (W q S g * (D g - a + 1)) * Real.exp a := by
      rw [← sum_mul]; simp_rw [mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib]
      rw [avg,← sum_mul, sub_self,zero_add,W_norm hq hq',mul_comm]
    _ ≤ _ := by
      apply sum_le_sum; intro g _
      have hp : 0 < W q S g := Real.exp_pos _
      calc
        _ ≤ W q S g * Real.exp (D g - a) * Real.exp a := by
          gcongr; exact Real.add_one_le_exp _
        _ = ∏ x ∈ S, Real.exp (f (deg g x S)) := by
          rw [mul_assoc,← Real.exp_add,sub_add_cancel,← Real.exp_sum]
          unfold W D r; rw [← Real.exp_add,sum_sub_distrib,add_sub_cancel]
        _ ≤ _ := by
          apply prod_le_prod (fun _ _ => (Real.exp_pos _).le)
          intro x hx; apply low
          rw [← deg_erase g x S,← card_erase_of_mem hx]; exact card_filter_le _ _

def mass (n j : ℕ) : ℝ := (n.choose j : ℝ) / 2^n

lemma fair (n : ℕ) (f : ℕ → ℝ) : B (1/2) n f = ∑ j ∈ range (n+1), mass n j * f j := by
  induction n generalizing f with
  | zero => simp [B,mass]
  | succ n ih =>
    rw [B,ih,ih,sum_range_succ' (fun j => mass (n+1) j * f j),
      sum_range_succ' (fun j => mass n j * f j),sum_range_succ (fun j => mass n j * f (j+1)),
      sum_range_succ (fun j => mass (n+1) (j+1)*f (j+1))]
    have e (i : ℕ) : mass (n+1) (i+1) * f (i+1) =
        1/2*(mass n i * f (i+1)) + 1/2*(mass n (i+1) * f (i+1)) := by
      simp only [mass,Nat.choose_succ_succ',Nat.cast_add,pow_succ]; ring
    simp_rw [e,sum_add_distrib,← mul_sum]
    have z : mass n (n+1) = 0 := by simp [mass]
    have o : mass (n+1) 0 = 1/2*mass n 0 := by simp [mass,pow_succ]
    rw [z,o]; ring

lemma norm_mass (n : ℕ) : ∑ j ∈ range (n+1), mass n j = 1 := by
  simp only [mass,← sum_div,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
  exact div_self (by positivity)

def p (N i : ℕ) := mass (2*N) (N+i)
lemma p_nonneg (N i : ℕ) : 0 ≤ p N i := by unfold p mass; positivity

lemma half_mass (N : ℕ) : 2 * (∑ i ∈ range (N+1), p N i) = 1 + p N 0 := by
  have e := norm_mass (2*N)
  rw [show 2*N+1=N+(N+1) by omega, sum_range_add] at e
  have a : ∑ i ∈ range N, mass (2*N) i = ∑ i ∈ range N, p N (i+1) := by
    rw [← sum_range_reflect (fun i => mass (2*N) i)]
    apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
    unfold p mass; rw [Nat.choose_symm_of_eq_add (show 2*N = N-1-i + (N+(i+1)) by omega)]
  rw [a] at e
  change (∑ i ∈ range N, p N (i+1)) + (∑ i ∈ range (N+1), p N i) = 1 at e
  rw [sum_range_succ' (p N)] at e ⊢; linarith

lemma central_rec (N : ℕ) : 2*((N:ℝ)+1)*p (N+1) 0 = (2*(N:ℝ)+1)*p N 0 := by
  have e : ((N:ℝ)+1) * (Nat.centralBinom (N+1) : ℝ) = 2*(2*(N:ℝ)+1)*Nat.centralBinom N := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ N
  simp only [p,mass,add_zero,← Nat.centralBinom_eq_two_mul_choose]
  rw [show 2*(N+1)=2*N+2 by omega,pow_add]
  field_simp; linarith

lemma central_low (N : ℕ) (hn : 1 ≤ N) : 5 ≤ (16*(N:ℝ)+4)*p N 0 ^ 2 := by
  induction N, hn using Nat.le_induction with
  | base => norm_num [p,mass,Nat.choose]
  | succ n hn ih =>
    have e := congrArg (fun a : ℝ => a^2) (central_rec n)
    push_cast
    apply le_of_mul_le_mul_left _ (show 0 < (2*((n:ℝ)+1))^2 by positivity)
    calc
      _ ≤ (2*((n:ℝ)+1))^2 * ((16*(n:ℝ)+4)*p n 0 ^ 2) := by gcongr
      _ ≤ _ := by nlinarith only [congrArg (fun a : ℝ => (16*((n:ℝ)+1)+4)*a) e, sq_nonneg (p n 0)]

lemma p_rec (N i : ℕ) (hi : i ≤ N) : ((N:ℝ)+i+1)*p N (i+1) = ((N:ℝ)-i)*p N i := by
  have e := Nat.choose_succ_right_eq (2*N) (N+i)
  rw [show 2*N-(N+i)=N-i by omega] at e
  have h := congrArg (fun n : ℕ => (n:ℝ)) e
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hi,Nat.cast_one] at h
  unfold p mass; rw [← add_assoc,← mul_div_assoc,← mul_div_assoc,mul_comm,mul_comm ((N:ℝ)-i)]; exact congrArg (fun a : ℝ => a / 2^(2*N)) h

lemma p_antitone (N : ℕ) : Antitone (p N) := by
  apply antitone_nat_of_succ_le; intro i
  by_cases hi : i ≤ N
  · apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ)+i+1 by positivity)
    rw [p_rec _ _ hi]; exact mul_le_mul_of_nonneg_right (by linarith) (p_nonneg _ _)
  · simp [p,mass,Nat.choose_eq_zero_of_lt (show 2*N < N+i by omega),Nat.choose_eq_zero_of_lt (show 2*N < N+(i+1) by omega)]

lemma window (N K : ℕ) (hn : 10^12 ≤ N) (hk : K = N/40) :
    1/2 ≤ ∑ i ∈ range K, p N i ∧ 84*p N K ≤ p N 0 := by
  have kl : K ≤ N := by omega
  have lower : (N:ℝ) ≤ 41*K := by exact_mod_cast (show N ≤ 41*K by omega)
  have pos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have cp : p N K * K ≤ 1 := by
    calc
      _ = ∑ _i ∈ range K, p N K := by simp [mul_comm]
      _ ≤ ∑ i ∈ range K, p N i := by apply sum_le_sum; intro i hi; exact p_antitone N (mem_range.mp hi).le
      _ ≤ ∑ i ∈ range (N+1), p N i := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => p_nonneg _ _)
      _ ≤ 1 := by
        have w := half_mass N
        have l : p N 0 ≤ ∑ i ∈ range (N+1), p N i := single_le_sum (fun i _ => p_nonneg N i) (by simp)
        linarith
  have tail (i : ℕ) (hi : i ∈ range (N+1-K)) : p N (K+i) ≤ 42 * (p N (K+i)-p N (K+i+1)) := by
    have le : K+i ≤ N := by simp at hi; omega
    have e := p_rec N (K+i) le
    push_cast at e
    apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ)+K+i+1 by positivity)
    nlinarith only [e,mul_nonneg (show 0 ≤ 83*(K:ℝ)-(N:ℝ)+83*i+41 by linarith) (p_nonneg N (K+i))]
  have r := sum_le_sum tail
  rw [← mul_sum,show (∑ i ∈ range (N+1-K), (p N (K+i)-p N (K+i+1))) = p N K - p N (K+(N+1-K)) by
    simpa [add_assoc] using sum_range_sub' (fun i => p N (K+i)) (N+1-K)] at r
  have pc := central_low N (by omega)
  have big : (10:ℝ)^12 ≤ N := by exact_mod_cast hn
  have bound : 84*p N K ≤ p N 0 := by
    have u : p N K * N ≤ 41 := by nlinarith [mul_le_mul_of_nonneg_left lower (p_nonneg N K)]
    have l : 3444 ≤ p N 0 * N := by
      by_contra! bad
      have pn := p_nonneg N 0
      nlinarith only [mul_le_mul_of_nonneg_left pc (show 0 ≤ (N:ℝ) by positivity),
        mul_nonneg (show 0 ≤ (N:ℝ)-1 by linarith) (sq_nonneg (p N 0)),
        mul_lt_mul_of_pos_right bad (show 0 < 3444 + p N 0 * N by positivity),big]
    apply le_of_mul_le_mul_right _ pos; linarith
  have h := half_mass N
  rw [show N+1 = K+(N+1-K) by omega, sum_range_add] at h
  exact ⟨by linarith [p_nonneg N (K+(N+1-K))],bound⟩
lemma valley (g : ℕ → ℝ) (a b k x : ℕ) (hk : a ≤ k) (kb : k ≤ b)
    (hx : a ≤ x) (xb : x ≤ b) (eq : g k = g (k+1))
    (h : ∀ i, a ≤ i → i < b → 2*g (i+1) ≤ g i + g (i+2)) : g k ≤ g x := by
  have slope (i j : ℕ) (ai : a ≤ i) (ij : i ≤ j) (jb : j ≤ b) :
      g (i+1)-g i ≤ g (j+1)-g j := by
    induction j, ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => linarith [ih (by omega), h j (by omega) (by omega)]
  rcases le_total k x with e|e
  · induction x, e using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => linarith [ih (by omega) (by omega),slope k i hk hi (by omega)]
  · have aux (i : ℕ) (xi : x ≤ i) (ik : i ≤ k) : g i ≤ g x := by
      induction i, xi using Nat.le_induction with
      | base => exact le_rfl
      | succ i hi ih => linarith [ih (by omega),slope i k (by omega) (by omega) kb]
    exact aux k e le_rfl

lemma mass_pos {n j : ℕ} (h : j ≤ n) : 0 < mass n j := by
  unfold mass; exact div_pos (by exact_mod_cast Nat.choose_pos h) (by positivity)

lemma log_step {n i : ℕ} (hi : i < n) :
    Real.log (mass n (i+1)) - Real.log (mass n i) = Real.log ((n:ℝ)-i) - Real.log ((i:ℝ)+1) := by
  have e : mass n (i+1)*((i:ℝ)+1) = mass n i*((n:ℝ)-i) := by
    unfold mass; rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    congr 1
    rw [← Nat.cast_sub hi.le]; exact_mod_cast Nat.choose_succ_right_eq n i
  have h := congrArg Real.log e
  rw [Real.log_mul (mass_pos hi).ne' (by positivity),Real.log_mul (mass_pos hi.le).ne'
    (by exact (sub_pos.mpr (by exact_mod_cast hi : (i:ℝ)<n)).ne')] at h
  linarith

lemma log_unit {x n : ℝ} (hn : 0 < n) (h : 19*n ≤ 20*x) :
    n * (Real.log (x+1) - Real.log x) ≤ 1.06 := by
  have hx : 0 < x := by linarith
  rw [← Real.log_div (by positivity) hx.ne']
  apply le_trans (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity : 0 < (x+1)/x)) hn.le)
  field_simp; linarith

def slopeAt (N i : ℕ) := (N:ℝ)*(Real.log (p N i)-Real.log (p N (i+1))) - 1.06

lemma shifted (N i x : ℕ) (hn : 10^12 ≤ N) (hi : i < N/40)
    (hx : 19*N ≤ 20*x) (hx' : 20*x ≤ 21*N) :
    let d := (N:ℝ)+i-x
    slopeAt N i * d - 1.06*d^2 ≤ N * (Real.log (mass (2*N) x) - Real.log (p N i)) := by
  let k := N+i
  let g := fun j : ℕ => (N:ℝ)*Real.log (mass (2*N) j) + slopeAt N i * j + 1.06*((k:ℝ)-j)^2
  have eq : g k = g (k+1) := by
    unfold g slopeAt p k; rw [← add_assoc N i 1]; push_cast; ring
  have h := valley g ((19*N+19)/20) (21*N/20) k x (by unfold k; omega) (by unfold k; omega)
    (by omega) (by omega) eq (by
      intro j hj hj'
      have pos : (0:ℝ)<N := by exact_mod_cast (show 0 < N by omega)
      have a := log_unit (x := (j:ℝ)+1) pos (by exact_mod_cast (show 19*N ≤ 20*(j+1) by omega))
      have b := log_unit (x := ((2*N:ℕ):ℝ)-↑(j+1 : ℕ)) pos (by
        rw [← Nat.cast_sub (by omega : j+1 ≤ 2*N)]; exact_mod_cast (show 19*N ≤ 20*(2*N-(j+1)) by omega))
      have u := log_step (show j < 2*N by omega)
      have v := log_step (show j+1 < 2*N by omega)
      rw [show ((2*N:ℕ):ℝ)-↑(j+1 : ℕ)+1 = ((2*N:ℕ):ℝ)-j by push_cast; ring] at b
      have uv := congrArg (fun z : ℝ => (N:ℝ)*z) (congrArg₂ (· - ·) u v)
      unfold g; push_cast at *
      nlinarith only [a,b,uv])
  unfold g k at h; dsimp only [p]; push_cast at h; nlinarith only [h]

def M (N : ℕ) := ∑ i ∈ range (N/40), p N i
def A (N : ℕ) := (∑ i ∈ range (N/40), p N i * slopeAt N i) / M N

lemma slope_low (N : ℕ) (hn : 10^12 ≤ N) : 1.09 * Real.sqrt N ≤ A N := by
  let K := N/40
  have hh := window N K hn rfl
  have pos : (0:ℝ)<N := by exact_mod_cast (show 0 < N by omega)
  have big : (10:ℝ)^12 ≤ N := by exact_mod_cast hn
  have rt : (10:ℝ)^6 ≤ Real.sqrt N := by nlinarith [Real.sq_sqrt pos.le,Real.sqrt_nonneg (N:ℝ)]
  have mpos : 0 < M N := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hh.1
  have hsum : 2*M N ≤ 1+p N 0 := by
    rw [← half_mass]; unfold M; gcongr
    · exact fun i _ _ => p_nonneg N i
    · omega
  have h0 : 0.558 ≤ p N 0 * Real.sqrt N := by
    have u := central_low N (by omega)
    have z : 0.558^2 ≤ (p N 0 * Real.sqrt N)^2 := by
      rw [mul_pow,Real.sq_sqrt pos.le]
      nlinarith only [u,mul_nonneg (show 0 ≤ (N:ℝ)-1000 by linarith) (sq_nonneg (p N 0))]
    nlinarith [mul_nonneg (p_nonneg N 0) (Real.sqrt_nonneg (N:ℝ))]
  have term (i : ℕ) (hi : i ∈ range K) : (N:ℝ)*(p N i-p N (i+1)) - 1.06*p N i ≤ p N i*slopeAt N i := by
    simp [K] at hi
    have a : 0 < p N i := mass_pos (by omega)
    have b : 0 < p N (i+1) := mass_pos (by omega)
    have e := Real.log_le_sub_one_of_pos (div_pos b a)
    rw [Real.log_div b.ne' a.ne'] at e
    have u := mul_le_mul_of_nonneg_right e a.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ a.ne'] at u
    unfold slopeAt; nlinarith only [mul_le_mul_of_nonneg_left u pos.le]
  have sum := sum_le_sum term
  rw [sum_sub_distrib,← mul_sum,← mul_sum,sum_range_sub'] at sum
  unfold A; apply (le_div_iff₀ mpos).mpr
  apply le_trans _ sum
  change _ ≤ (N:ℝ)*(p N 0-p N K) - 1.06*M N
  have w : 1.091*M N ≤ Real.sqrt N*(p N 0-p N K) := by
    have e := mul_le_mul_of_nonneg_left hh.2 (Real.sqrt_nonneg (N:ℝ))
    nlinarith only [e,hsum,h0,mul_le_mul_of_nonneg_left rt (p_nonneg N 0)]
  have y := mul_le_mul_of_nonneg_left w (Real.sqrt_nonneg (N:ℝ))
  rw [← mul_assoc (Real.sqrt N) (Real.sqrt N),Real.mul_self_sqrt pos.le] at y
  nlinarith [mul_le_mul_of_nonneg_right rt mpos.le]
def par (N : ℕ) (d : ℝ) := Real.log (1/2) + (A N*d - 1.06*d^2)/N

lemma lower_tail (N t j : ℕ) (hn : 10^12 ≤ N) (hj : j ≤ t)
    (lo : 19*N ≤ 20*(t-j)) (hi : 40*(t-j) ≤ 41*N) :
    Real.exp (par N ((N:ℝ)+j-t)) ≤ P (2*N) t j := by
  let d := (N:ℝ)+j-t
  let a := (A N*d-1.06*d^2)/N
  let K := N/40
  have np : (0:ℝ)<N := by exact_mod_cast (show 0 < N by omega)
  have m := (window N K hn rfl).1
  have mp : 0 < M N := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) m
  let z (i : ℕ) := (slopeAt N i - A N)*(d/N)
  have point (i : ℕ) (h : i ∈ range K) :
      p N i*(z i+1)*Real.exp a ≤ mass (2*N) (t-j+i) := by
    have ik : i < N/40 := mem_range.mp h
    have e := shifted N i (t-j+i) hn ik (by omega) (by omega)
    have de : (N:ℝ)+i-↑(t-j+i : ℕ) = d := by rw [Nat.cast_add,Nat.cast_sub hj]; unfold d; ring
    dsimp only at e; rw [de] at e
    have hlog : z i + a ≤ Real.log (mass (2*N) (t-j+i)) - Real.log (p N i) := by
      unfold z a; field_simp; linarith
    have pp : 0 < p N i := mass_pos (by omega)
    calc
      _ ≤ p N i*Real.exp (z i)*Real.exp a := by gcongr; exact Real.add_one_le_exp _
      _ = Real.exp (Real.log (p N i)+(z i+a)) := by rw [Real.exp_add, Real.exp_log pp, Real.exp_add,mul_assoc]
      _ ≤ _ := by
        apply (Real.le_log_iff_exp_le (mass_pos (by omega : t-j+i ≤ 2*N))).mp
        linarith
  have zero : ∑ i ∈ range K, p N i*z i = 0 := by
    unfold z; simp_rw [← mul_assoc,← sum_mul,mul_sub,sum_sub_distrib]
    rw [← sum_mul]
    change ((∑ i ∈ range K, p N i*slopeAt N i) - M N*A N)*(d/N) = 0
    unfold A; rw [mul_div_cancel₀ _ mp.ne',sub_self,zero_mul]
  unfold P; rw [fair]
  calc
    _ = 1/2 * Real.exp a := by unfold par; rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<1/2)]
    _ ≤ M N * Real.exp a := mul_le_mul_of_nonneg_right m (Real.exp_pos _).le
    _ = ∑ i ∈ range K, p N i*(z i+1)*Real.exp a := by
      rw [← sum_mul]; simp_rw [mul_add,mul_one,sum_add_distrib,zero,zero_add]; rfl
    _ ≤ ∑ i ∈ range K, mass (2*N) (t-j+i) := sum_le_sum point
    _ ≤ _ := by
      let F (k : ℕ) := mass (2*N) k * (if t ≤ j+k then 1 else 0)
      have nn (k : ℕ) : 0 ≤ F k := by unfold F mass; split <;> positivity
      have sub : range (t-j+K) ⊆ range (2*N+1) := range_mono (by unfold K; omega)
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => nn k))
      rw [sum_range_add]; apply le_add_of_nonneg_of_le (sum_nonneg (fun k _ => nn k))
      apply sum_le_sum; intro i _; simp [F,show t ≤ j+(t-j+i) by omega]

lemma moment (q a b c : ℝ) (n : ℕ) :
    B q n (fun j => a*(j:ℝ)^2+b*j+c) = a*((n*q)^2+n*q*(1-q)) + b*(n*q)+c := by
  induction n generalizing b c with
  | zero => simp [B]
  | succ n ih =>
    rw [B,ih,show (fun j : ℕ => a*(↑(j+1):ℝ)^2+b*↑(j+1)+c) =
      (fun j : ℕ => a*(j:ℝ)^2+(2*a+b)*j+(a+b+c)) by funext; push_cast; ring,ih]
    push_cast; ring

def cost (q : ℝ) := (q*Real.log (2*q)+(1-q)*Real.log (2*(1-q)))/2

lemma average (N n : ℕ) (q u : ℝ) :
    B q n (fun j => par N (j-u) - L q n j) =
      Real.log (1/2) + (A N*(n*q-u)-1.06*((n*q-u)^2+n*q*(1-q)))/N - n*cost q := by
  let a := -1.06/(N:ℝ)
  let b := (A N + 2.12*u)/N - (Real.log (2*q)-Real.log (2*(1-q)))/2
  let c := par N (-u) - L q n 0
  rw [show (fun j : ℕ => par N (j-u) - L q n j) = (fun j : ℕ => a*(j:ℝ)^2+b*j+c) by
    funext j; unfold a b c par L; push_cast; ring, moment]
  unfold a b c par L cost; push_cast; ring

lemma entropy (x : ℝ) (hx : 10^6 ≤ x) :
    cost (1/2+1/(2*x)) * x^2 ≤ 0.251 := by
  let d := 1/x
  have xp : 0 < x := by linarith
  have pd : 0 < d := by unfold d; positivity
  have sd : d ≤ 0.001 := by unfold d; field_simp; linarith
  have l : 0 < 1-d := by linarith
  have r : 0 < 1+d := by linarith
  have e := Real.log_le_sub_one_of_pos (mul_pos l r)
  rw [Real.log_mul l.ne' r.ne'] at e
  have h := Real.log_le_sub_one_of_pos (div_pos r l)
  rw [Real.log_div r.ne' l.ne'] at h
  have u : Real.log (1+d) - Real.log (1-d) ≤ 2.004*d := by
    apply le_trans h; field_simp; nlinarith
  have bound : cost (1/2+1/(2*x)) ≤ 0.251*d^2 := by
    unfold cost
    rw [show 1/2+1/(2*x) = (1+d)/2 by unfold d; ring,show 1-(1+d)/2 = (1-d)/2 by ring,
      mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    nlinarith only [e,mul_le_mul_of_nonneg_left u pd.le]
  apply le_trans (mul_le_mul_of_nonneg_right bound (sq_nonneg _))
  unfold d; field_simp; norm_num

lemma gain (N n : ℕ) (u : ℝ) (hn : 10^12 ≤ N) (sm : 35*n ≤ N) (lg : N ≤ 41*n)
    (hu : n/2 ≤ u) (hu' : (u-n/2)*Real.sqrt N ≤ 0.001*n) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ Real.log 0.5001 ≤ B q n (fun j => par N (j-u) - L q n j) := by
  let x := Real.sqrt N
  have xs : x^2 = N := Real.sq_sqrt (by positivity)
  have big : (10:ℝ)^12 ≤ N := by exact_mod_cast hn
  have hx : 10^6 ≤ x := by nlinarith [show 0 ≤ x by unfold x; positivity]
  have xp : 0 < x := by linarith
  have np : (0:ℝ) < N := by linarith
  have nn : (0:ℝ) ≤ n := by positivity
  have sm' : 35*(n:ℝ) ≤ N := by exact_mod_cast sm
  have lg' : (N:ℝ) ≤ 41*n := by exact_mod_cast lg
  let q := 1/2+1/(2*x)
  let D := n*q-u
  have eq : x*D = n/2-(u-n/2)*x := by unfold D q; field_simp; ring
  have dl : 0.499*n ≤ x*D := by change (u-n/2)*x ≤ _ at hu'; linarith
  have dr : x*D ≤ n/2 := by nlinarith
  have dp : 0 ≤ D := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ x*D) xp
  have ds : D^2 ≤ 0.008*n := by
    have h := pow_le_pow_left₀ (mul_nonneg xp.le dp) dr 2
    rw [mul_pow,xs] at h
    apply le_of_mul_le_mul_left _ np
    nlinarith only [h,mul_le_mul_of_nonneg_right sm' nn,sq_nonneg (n:ℝ)]
  have var : n*q*(1-q) ≤ 0.25*n := by nlinarith only [mul_nonneg nn (sq_nonneg (q-1/2))]
  have ad : 1.09*(0.499*n) ≤ A N*D := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (slope_low N hn) dp)
    change _ ≤ 1.09*x*D; linarith
  have ce : cost q*N ≤ 0.251 := by rw [← xs]; exact entropy x hx
  refine ⟨q,by unfold q; positivity,by unfold q; field_simp; linarith,?_⟩
  rw [average,show (0.5001:ℝ) = 1/2*1.0002 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have log : Real.log 1.0002 ≤ 0.0002 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.0002)]
  have key : 0.0002 + n*cost q ≤ (A N*D-1.06*(D^2+n*q*(1-q)))/N := by
    apply (le_div_iff₀ np).mpr
    nlinarith only [ad,ds,var,mul_le_mul_of_nonneg_left ce nn,lg',nn]
  unfold D at key; linarith only [log,key]

lemma parameters (m r N n : ℕ) (c : ℝ) (hm : 10^16 ≤ m) (hc : 0 < c) (hle : c ≤ 1/10^6)
    (hr : r = ⌈c * Real.sqrt m⌉₊) (hN : N = m - (m+79)/80) (h : n = 2*((m+79)/80)-1) :
    1000*r ≤ N ∧ ((↑(m+r) : ℝ)-N-n/2)*Real.sqrt N ≤ 0.001*n := by
  have big : (10:ℝ)^12 ≤ N := by exact_mod_cast (show 10^12 ≤ N by omega)
  have lg : (N:ℝ) ≤ 41*n := by exact_mod_cast (show N ≤ 41*n by omega)
  have eq : (2:ℝ)*N+n+1 = 2*m := by exact_mod_cast (show 2*N+n+1 = 2*m by omega)
  have sq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N)
  have rt : (10:ℝ)^6 ≤ Real.sqrt N := by nlinarith [Real.sqrt_nonneg (N:ℝ)]
  have cmp : (m:ℝ) ≤ 4*N := by exact_mod_cast (show m ≤ 4*N by omega)
  have rm : Real.sqrt m ≤ 2*Real.sqrt N := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m),Real.sqrt_nonneg (m:ℝ)]
  have rc : (r:ℝ) < c*Real.sqrt m+1 := hr ▸ Nat.ceil_lt_add_one (by positivity)
  have rr : (r:ℝ)+0.5 ≤ 0.000004*Real.sqrt N := by
    linarith [mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg (m:ℝ))]
  constructor
  · have z : 1000*(r:ℝ) ≤ N := by nlinarith
    exact_mod_cast z
  · push_cast; nlinarith only [mul_le_mul_of_nonneg_right rr (Real.sqrt_nonneg (N:ℝ)),
      congrArg (fun a : ℝ => a*Real.sqrt N) eq,sq,lg,big]
variable {m : ℕ}
lemma corr (P Q : SimpleGraph (Fin (2*m)) → Prop) (hp : Monotone P) (hq : Monotone Q) :
    (univ.filter P).card * (univ.filter Q).card ≤ Fintype.card (SimpleGraph (Fin (2*m))) * (univ.filter (fun g => P g ∧ Q g)).card := by
  let f (p : SimpleGraph (Fin (2*m)) → Prop) (g : SimpleGraph (Fin (2*m))) : ℕ := if p g then 1 else 0
  have mono (p : SimpleGraph (Fin (2*m)) → Prop) (h : Monotone p) : Monotone (f p) := by
    intro g k le
    have imp : p g → p k := h le
    unfold f; split_ifs <;> simp_all
  have h := fkg (μ := fun _ : SimpleGraph (Fin (2*m)) => (1 : ℕ)) (f := f P) (g := f Q)
    (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _)
    (mono P hp) (mono Q hq) (fun _ _ => le_rfl)
  simp [f,← ite_and] at h
  simpa only [and_comm] using h

lemma rising (v : Fin (2*m)) (t : ℕ) : Monotone (fun g : SimpleGraph (Fin (2*m)) => t ≤ g.degree v) := by
  intro g k le ht
  apply ht.trans
  rw [← SimpleGraph.card_neighborFinset_eq_degree,← SimpleGraph.card_neighborFinset_eq_degree]
  apply card_le_card
  exact fun x hx => (k.mem_neighborFinset v x).mpr (le ((g.mem_neighborFinset v x).mp hx))

-- Adapted from Green91.green_91.variants.all_friendly.R1.H1.R3.
private lemma graphEquivFinsetEdges (n : ℕ) : Nonempty (
    SimpleGraph (Fin n) ≃ Finset {e : Sym2 (Fin n) // e ∈ Sym2.diagSetᶜ}) := ⟨{
  toFun G := Finset.univ.filter fun e => e.1 ∈ G.edgeSet
  invFun S := SimpleGraph.fromEdgeSet
    (Subtype.val '' (S : Set {e : Sym2 (Fin n) // e ∈ Sym2.diagSetᶜ}))
  left_inv G := by
    have hset : Subtype.val '' ((Finset.univ.filter fun e : {e : Sym2 (Fin n) // e ∈ Sym2.diagSetᶜ} =>
        e.1 ∈ G.edgeSet) : Set {e : Sym2 (Fin n) // e ∈ Sym2.diagSetᶜ}) = G.edgeSet := by
      ext e
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨e', _⟩, he', rfl⟩
        exact he'
      · intro he
        exact ⟨⟨e, G.not_isDiag_of_mem_edgeSet he⟩, he, rfl⟩
    change SimpleGraph.fromEdgeSet
      (Subtype.val '' ((Finset.univ.filter fun e : {e : Sym2 (Fin n) // e ∈ Sym2.diagSetᶜ} =>
        e.1 ∈ G.edgeSet) : Set {e : Sym2 (Fin n) // e ∈ Sym2.diagSetᶜ})) = G
    rw [hset, SimpleGraph.fromEdgeSet_edgeSet]
  right_inv S := by
    ext ⟨e, he⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.edgeSet_fromEdgeSet,
      Set.mem_sdiff, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨⟨⟨e', he'⟩, hS, hEq⟩, _⟩
      have hsub : (⟨e', he'⟩ : {x : Sym2 (Fin n) // x ∈ Sym2.diagSetᶜ}) = ⟨e, he⟩ :=
        Subtype.ext hEq
      rwa [← hsub]
    · intro hS
      exact ⟨⟨⟨e, he⟩, hS, rfl⟩, he⟩
}⟩


lemma combine (t : ℕ) (S T : Finset (Fin (2*m))) (a b : ℝ)
    (ha : a * Fintype.card (SimpleGraph (Fin (2*m))) ≤ (((univ : Finset (SimpleGraph (Fin (2*m)))).filter (fun g => ∀ v ∈ S, t ≤ g.degree v)).card : ℝ))
    (hb : b * Fintype.card (SimpleGraph (Fin (2*m))) ≤ (((univ : Finset (SimpleGraph (Fin (2*m)))).filter (fun g => ∀ v ∈ T, t ≤ g.degree v)).card : ℝ)) (pa : 0 ≤ a) :
    (a*b) * Fintype.card (SimpleGraph (Fin (2*m))) ≤ (((univ : Finset (SimpleGraph (Fin (2*m)))).filter (fun g => ∀ v ∈ (S ∪ T), t ≤ g.degree v)).card : ℝ) := by
  let good (t : ℕ) (U : Finset (Fin (2*m))) (g : SimpleGraph (Fin (2*m))) := ∀ v ∈ U, t ≤ g.degree v
  have mono (U : Finset (Fin (2*m))) : Monotone (good t U) :=
    fun _ _ le h v hv => rising v t le (h v hv)
  have pc : (0 : ℝ) < Fintype.card (SimpleGraph (Fin (2*m))) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ pc
  simp only [forall_mem_union]
  calc
    _ = (a * Fintype.card (SimpleGraph (Fin (2*m)))) * (b * Fintype.card (SimpleGraph (Fin (2*m)))) := by ring
    _ ≤ (((univ : Finset (SimpleGraph (Fin (2*m)))).filter (fun g => ∀ v ∈ S, t ≤ g.degree v)).card : ℝ) * ((univ : Finset (SimpleGraph (Fin (2*m)))).filter (fun g => ∀ v ∈ T, t ≤ g.degree v)).card := mul_le_mul_of_nonneg_left hb (by positivity) |>.trans
      (mul_le_mul_of_nonneg_right ha (by positivity))
    _ ≤ _ := by
      norm_cast
      convert corr _ _ (mono S) (mono T) using 1 <;> congr 3


lemma cover (t s : ℕ) (hs : s ≤ 2*m)
    (block : ∀ S : Finset (Fin (2*m)), S.card = s →
      (0.5001:ℝ)^s * Fintype.card (Graph (Fin (2*m))) ≤
      (((univ : Finset (Graph (Fin (2*m)))).filter (fun g => ∀ v ∈ S, t ≤ g.degree v)).card : ℝ))
    (k : ℕ) (S : Finset (Fin (2*m))) (size : S.card ≤ k*s) :
    (0.5001:ℝ)^(k*s) * Fintype.card (Graph (Fin (2*m))) ≤
      (((univ : Finset (Graph (Fin (2*m)))).filter (fun g => ∀ v ∈ S, t ≤ g.degree v)).card : ℝ) := by
  induction k generalizing S with
  | zero => simp at size; simp [size]
  | succ k ih =>
    rw [Nat.succ_mul k s] at size ⊢
    obtain ⟨U,sub,hu⟩ := exists_subset_card_eq (min_le_right s S.card)
    obtain ⟨T,ut,_,ht⟩ := exists_subsuperset_card_eq (subset_univ U) (show U.card ≤ s by omega)
      (by simpa using hs)
    have rem := ih (S \ U) (by rw [card_sdiff_of_subset sub]; omega)
    rw [pow_add]
    apply (combine t _ _ _ _ rem (block T ht) (by positivity)).trans
    apply Nat.cast_le.mpr; apply card_le_card
    intro g h
    simp only [mem_filter,mem_univ,true_and] at h ⊢
    intro v hv
    apply h; by_cases e : v ∈ U
    · exact mem_union_right _ (ut e)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hv,e⟩)

lemma all_vertices (c : ℝ) (hc : 0 < c) (hle : c ≤ 1/10^6) (hm : 10^16 ≤ m) :
    (0.5001:ℝ)^(2*m+160) * Fintype.card (Graph (Fin (2*m))) ≤
      (((univ : Finset (Graph (Fin (2*m)))).filter (fun g => ∀ v ∈ univ, m + ⌈c * Real.sqrt m⌉₊ ≤ g.degree v)).card : ℝ) := by
  let s := 2*((m+79)/80)
  let n := s-1
  let N := m-(m+79)/80
  let r := ⌈c * Real.sqrt m⌉₊
  let t := m+r
  let u : ℝ := (t:ℝ)-N
  obtain ⟨hr,hu⟩ := parameters m r N n c hm hc hle rfl rfl rfl
  have hn : 10^12 ≤ N := by omega
  have low : n/2 ≤ u := by
    have e : (n:ℝ)+2*N ≤ 2*t := by exact_mod_cast (show n+2*N ≤ 2*t by omega)
    unfold u; linarith
  obtain ⟨q,hq,hq',gain'⟩ := gain N n u hn (by omega) (by omega) low hu
  apply le_trans _ (cover (m := m) t s (by omega) ?_ 80 univ (by simp; omega))
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
  intro S hs
  have tail (j : ℕ) (hj : j ≤ S.card-1) : Real.exp (par N (j-u)) ≤ P Sᶜ.card t j := by
    rw [card_compl,Fintype.card_fin,show 2*m-S.card = 2*N by omega,show (j:ℝ)-u = N+j-t by unfold u; ring]
    exact lower_tail N t j hn (by omega) (by omega) (by omega)
  have h := block_bound S t hq hq' (fun j => par N (j-u)) tail
  rw [hs] at h
  refine le_trans (le_trans ?_ h) ?_
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    have e := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left gain' (Nat.cast_nonneg s))
    rwa [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<0.5001)] at e
  apply Nat.cast_le.mpr; apply card_le_card; intro g hg
  simp only [mem_filter,mem_univ,true_and] at hg ⊢; exact hg

end
end Coins
open Coins Finset Filter
open scoped Classical

theorem OMA.solution : OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R3_H3_R1.H1 := by
  refine ⟨1/10^6,by norm_num,?_⟩
  intro c hc hle
  let b : ℝ := 0.5001
  have bp : 0 < b := by unfold b; norm_num
  have growth := (isLittleO_coe_const_pow_of_one_lt (R := ℝ)
    (show 1 < (4:ℝ)*b^2 by unfold b; norm_num)).bound (show 0 < b^160 by positivity)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (growth.and (eventually_ge_atTop (10^16)))
  refine ⟨M,?_⟩
  intro m hm
  obtain ⟨hg,hm2⟩ := hM m hm
  let t := m + ⌈c * Real.sqrt m⌉₊
  have h := all_vertices c hc hle hm2
  have total : Fintype.card (Graph (Fin (2*m))) = 2 ^ ((2*m).choose 2) := by
    rw [Fintype.card_congr (graphEquivFinsetEdges (2*m)).some, Fintype.card_finset, Sym2.card_diagSet_compl, Fintype.card_fin]
  rw [total, Nat.cast_pow, Nat.cast_ofNat] at h
  have hg' : (m:ℝ) ≤ 4^m*b^(2*m+160) := by
    have g : (m:ℝ) ≤ b^160*(4*b^2)^m := by
      simpa only [Real.norm_of_nonneg (Nat.cast_nonneg m),Real.norm_of_nonneg (show 0 ≤ (4*b^2)^m by positivity)] using hg
    rwa [mul_pow,← pow_mul,mul_comm (b^160),mul_assoc,← pow_add] at g
  have result := (mul_le_mul_of_nonneg_right hg' (show (0:ℝ) ≤ 2^((2*m).choose 2) by positivity)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h (by positivity) : _ ≤ 4^m * (((univ : Finset (SimpleGraph (Fin (2*m)))).filter (fun g => ∀ v ∈ univ, t ≤ g.degree v)).card : ℝ))
  apply result.trans_eq
  apply congrArg (fun n : ℕ => (4:ℝ)^m * n)
  apply congrArg Finset.card
  ext g
  simp only [mem_filter, mem_univ, true_and, forall_const, t]
  exact forall_congr' fun v => by omega
