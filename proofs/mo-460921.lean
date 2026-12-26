import OMAStatements.S_mo_460921
import Mathlib

/-!
# An unbounded saving in the domination bound

Credit: @mjkang-estrella

Zach Hunter's question, https://mathoverflow.net/questions/460921
The Left to Solve statement credits Sudharsan Rajendiran.

In fact, for each fixed a ≥ 0 and all sufficiently large k, any n indexed
k-subsets of n points have a transversal of size at most
(log k - a) n/(k+1). Repeated sets are allowed. Apply this to k neighbors
of each vertex. The resulting set even dominates by open neighborhoods.
We take a = 10^10 and the additive error zero.

The starting point is the classical alteration argument. See Alon and
Spencer, The Probabilistic Method, Theorem 1.2.2, and N. Alon, Transversal
numbers of uniform hypergraphs, Proposition 2.1. See also the harmonic
bounds of Arnautov and Payan. On Left to Solve, @Deldor14 gave a
fractional alteration and a disjoint-copy argument (PR 249712).
@bigdegenenergy treated the complete bipartite special case (R2).
Earlier reductions by @dzako (PR 275146) and @Falcury (PR 299846)
identified residual packing estimates as sufficient. @isaiahadams7 and
@perturbedmuffin discussed the asymptotic scope and obstructions in the
problem notes. The proof below is self-contained.

We probe a random point, or do nothing with probability one half. A
probe deletes all sets containing that point. The key conclusion
(universal) controls the mean residual transversal number after r probes
at any sufficiently large fixed multiple of n/k.

To see why, approximate a bounded-degree packing after the probes by
clipped gradient updates. Take conditional expectations of its weights.
At a point count products of the weights on ordered stars whose sets
meet pairwise in at most δk points. Deduct penalties for overload and
for the raw degree. Two estimates on this potential use the same
convex energy. The first controls loss in one step by the energy
increment. The second forces energy growth when the transversal number
is large and the potential small.

For a bound uniform over all states, penalize the transversal number
by residual size and add a small multiple of the energy. Near a common
upper bound, trimming high degrees now costs little. At the initial
time cutoff the trimmed degrees are bounded, so choosing δ small makes
the potential small. Propagate this estimate using the first inequality.
By the second inequality the penalized quantity then has positive
drift near its upper bound. This lowers the uniform bound by a fixed
amount on increasing the cutoff. A finite iteration suffices.
-/

/-! ## Indexed uniform set systems and the packing rule -/

noncomputable section
open Finset
namespace SparseCover
structure Sys where
  n : ℕ
  k : ℕ
  hk : 0 < k
  hkn : k ≤ n
  edge : Fin n → Finset (Fin n)
  size : ∀ i, (edge i).card = k
namespace Sys
abbrev V (H : Sys) := Fin H.n
abbrev Fam (H : Sys) := Finset H.V
abbrev Vec (H : Sys) := H.V → ℝ
abbrev Move (H : Sys) := Option H.V
variable (H : Sys)
def m : ℝ := (H.n : ℝ) / H.k
def p : ℝ := 1 - 1 / (2 * H.m)
def nb (x : H.V) : H.Fam := univ.filter fun i => x ∈ H.edge i
def load (v : H.V) (w : H.Vec) : ℝ := ∑ i ∈ H.nb v, w i
def deg (S : H.Fam) (v : H.V) : ℝ := ((S ∩ H.nb v).card : ℝ)
def ov (i j : H.V) : ℝ := ((H.edge i ∩ H.edge j).card : ℝ) / H.k
def hit (S : H.Fam) : H.Move → H.Fam
  | none => S
  | some x => S \ H.nb x
def av (f : H.Move → ℝ) : ℝ :=
  f none / 2 + (∑ v : H.V, f (some v)) / (2 * H.n)
def run : ℕ → (H.Fam → ℝ) → H.Fam → ℝ
  | 0, f, S => f S
  | r+1, f, S => H.av fun a => run r f (H.hit S a)
def mass (r : ℕ) (S : H.Fam) : ℝ := H.k * H.p ^ r * S.card
def raw (r : ℕ) (S : H.Fam) (v : H.V) : ℝ := H.p ^ r * H.deg S v
def Covers (S Z : H.Fam) : Prop := ∀ i ∈ S, ∃ v ∈ Z, v ∈ H.edge i
theorem tau_exists (S : H.Fam) :
    ∃ Z : H.Fam, H.Covers S Z ∧ ∀ U, H.Covers S U → Z.card ≤ U.card := by
  classical
  have hu : H.Covers S univ := by
    intro i _
    obtain ⟨v,hv⟩ := card_pos.mp (H.hk.trans_eq (H.size i).symm)
    exact ⟨v, mem_univ _, hv⟩
  obtain ⟨Z,hZ,h⟩ := exists_min_image (univ.filter (H.Covers S)) card
    ⟨univ,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  exact ⟨Z,(mem_filter.mp hZ).2, fun U hU => h U (mem_filter.mpr ⟨mem_univ _,hU⟩)⟩
def tau (S : H.Fam) : ℝ := ((H.tau_exists S).choose.card : ℝ)
def gain (r : ℕ) (S : H.Fam) : ℝ := H.k * H.run r H.tau S

lemma kpos : (0:ℝ) < H.k := by exact_mod_cast H.hk
lemma npos : (0:ℝ) < H.n := by exact_mod_cast H.hk.trans_le H.hkn
lemma m_ge : 1 ≤ H.m := (one_le_div H.kpos).2 (by exact_mod_cast H.hkn)
lemma mpos : 0 < H.m := zero_lt_one.trans_le H.m_ge
lemma km : (H.k:ℝ) * H.m = H.n := mul_div_cancel₀ _ H.kpos.ne'
lemma p_ge : (1:ℝ)/2 ≤ H.p := by
  unfold p
  linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ 2 * H.m by linarith [H.m_ge])]
lemma p_le : H.p ≤ 1 := sub_le_self _ (by have := H.mpos; positivity)
lemma ppos : 0 < H.p := lt_of_lt_of_le (by norm_num) H.p_ge
@[simp] lemma mem_nb (x i : H.V) : i ∈ H.nb x ↔ x ∈ H.edge i := by simp [nb]
lemma hit_sub (S : H.Fam) (a : H.Move) : H.hit S a ⊆ S := by cases a <;> simp [hit]
lemma edge_sum (f : H.V → H.V → ℝ) :
    ∑ v, ∑ i ∈ H.nb v, f v i = ∑ i, ∑ v ∈ H.edge i, f v i := by
  unfold nb
  simp_rw [sum_filter]
  rw [sum_comm]
  simp
lemma sum_load (w : H.Vec) : ∑ v, H.load v w = (H.k:ℝ) * ∑ i, w i := by
  rw [show (∑ v, H.load v w) = ∑ i, ∑ _v ∈ H.edge i, w i from H.edge_sum (fun _ i => w i)]
  simp [H.size, mul_sum]
lemma deg_eq (S : H.Fam) (v : H.V) :
    H.deg S v = ∑ i ∈ H.nb v, if i ∈ S then (1:ℝ) else 0 := by
  rw [← sum_filter, show (H.nb v).filter (· ∈ S) = S ∩ H.nb v by ext; simp [and_comm]]
  simp [deg]
lemma sum_deg (S : H.Fam) : ∑ v, H.deg S v = (H.k:ℝ) * S.card := by
  simp_rw [H.deg_eq]
  rw [H.edge_sum (fun _ i => if i ∈ S then (1:ℝ) else 0)]
  simp [H.size, mul_comm]
lemma sum_raw (r : ℕ) (S : H.Fam) : ∑ v, H.raw r S v = H.mass r S := by
  simp only [raw, ← mul_sum, H.sum_deg, mass]; ring

/-- Local maps used to approximate a packing of bounded degree. -/
structure Rule (η ε R K : ℝ) where
  u : H.Fam → H.Vec
  w : H.Fam → H.Vec
  plus : H.Fam → H.Vec
  minus : H.Fam → H.Vec
  u0 : ∀ S i, 0 ≤ u S i
  u1 : ∀ S i, u S i ≤ if i ∈ S then (1:ℝ) else 0
  weight : ∀ S i, w S i = max (u S i - η/2) 0
  approx : ∀ S G : H.Fam, G ⊆ S → (∀ v, H.deg G v ≤ R) →
    (G.card : ℝ) - η * S.card ≤ ∑ i, w S i
  tail : ∀ S, (∑ v, max (H.load v (u S) - (R+1)) 0) ≤ ε * H.k * S.card
  lip : ∀ (S U : H.Fam), U ⊆ S →
    ∑ i, |w S i - w U i| ≤ K * ((S.card:ℝ) - U.card)
  split : ∀ S i, w S i = plus S i - minus S i
  p0 : ∀ S i, 0 ≤ plus S i
  p1 : ∀ S i, plus S i ≤ if i ∈ S then K else 0
  pm : ∀ (S U : H.Fam), U ⊆ S → ∀ i, plus U i ≤ plus S i
  n0 : ∀ S i, 0 ≤ minus S i
  n1 : ∀ S i, minus S i ≤ if i ∈ S then K else 0
  nm : ∀ (S U : H.Fam), U ⊆ S → ∀ i, minus U i ≤ minus S i

end Sys
end SparseCover
end

/-! ## A lazy uniform probe -/

noncomputable section
open Finset
namespace SparseCover.Sys

variable (H : Sys)
@[simp] lemma cardV : Fintype.card H.V = H.n := Fintype.card_fin H.n
lemma p_eq : H.p = 1 - H.k / (2 * (H.n:ℝ)) := by
  have := H.kpos
  have := H.npos
  unfold p m
  field_simp
lemma hit_mono {S U : H.Fam} (hu : U ⊆ S) (a : H.Move) : H.hit U a ⊆ H.hit S a := by
  cases a with
  | none => exact hu
  | some x => exact sdiff_subset_sdiff hu (Subset.refl _)
lemma deg_nonneg (S : H.Fam) (x : H.V) : 0 ≤ H.deg S x := by unfold deg; positivity
lemma deg_mono {S U : H.Fam} (h : U ⊆ S) (v : H.V) : H.deg U v ≤ H.deg S v := by
  unfold deg
  exact_mod_cast card_le_card (inter_subset_inter_right h)
lemma mass_nn (r : ℕ) (S : H.Fam) : 0 ≤ H.mass r S := by
  have := H.ppos; unfold mass; positivity
lemma mass_mono (r : ℕ) {S U : H.Fam} (h : U ⊆ S) : H.mass r U ≤ H.mass r S :=
  mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card h)
    (mul_nonneg H.kpos.le (pow_nonneg H.ppos.le _))
lemma raw_nn (r : ℕ) (S : H.Fam) (v : H.V) : 0 ≤ H.raw r S v :=
  mul_nonneg (pow_nonneg H.ppos.le _) (H.deg_nonneg _ _)
lemma raw_mono (r : ℕ) {S U : H.Fam} (h : U ⊆ S) (v : H.V) :
    H.raw r U v ≤ H.raw r S v :=
  mul_le_mul_of_nonneg_left (H.deg_mono h v) (pow_nonneg H.ppos.le _)
lemma raw_step (r : ℕ) (S : H.Fam) (v : H.V) (a : H.Move) :
    H.raw r (H.hit S a) v ≤ 2 * H.raw (r+1) S v := by
  refine (H.raw_mono r (H.hit_sub S a) v).trans ?_
  have hh : H.raw (r+1) S v = H.p * H.raw r S v := by simp only [raw, pow_succ];ring
  rw [hh]; nlinarith [H.p_ge, H.raw_nn r S v]
lemma ov_nn (i j : H.V) : 0 ≤ H.ov i j := by unfold ov; positivity
@[simp] lemma ov_self (i : H.V) : H.ov i i = 1 := by
  simp [ov, H.size, H.kpos.ne']

section Av
variable {f g : H.Move → ℝ}
lemma av_mono (h : ∀ a, f a ≤ g a) : H.av f ≤ H.av g :=
  add_le_add (by gcongr; apply h)
    (div_le_div_of_nonneg_right (sum_le_sum fun v _ => h (some v)) (by positivity))
lemma av_congr (h : ∀ a, f a = g a) : H.av f = H.av g := congrArg _ (funext h)
@[simp] lemma av_const (c : ℝ) : H.av (fun _ => c) = c := by
  have := H.npos
  simp only [av, sum_const, card_univ, cardV, nsmul_eq_mul]
  field_simp; ring
lemma av_nn (h : ∀ a, 0 ≤ f a) : 0 ≤ H.av f := (H.av_const 0).symm.le.trans (H.av_mono h)
lemma av_le (c : ℝ) (h : ∀ a, f a ≤ c) : H.av f ≤ c := (H.av_mono h).trans_eq (H.av_const c)
lemma le_av (c : ℝ) (h : ∀ a, c ≤ f a) : c ≤ H.av f :=
  (H.av_const c).symm.le.trans (H.av_mono h)
lemma av_add (f g : H.Move → ℝ) :
    H.av (fun a => f a + g a) = H.av f + H.av g := by simp only [av,sum_add_distrib]; ring
lemma av_sub (f g : H.Move → ℝ) :
    H.av (fun a => f a - g a) = H.av f - H.av g := by simp only [av,sum_sub_distrib]; ring
lemma av_mul (c : ℝ) (f : H.Move → ℝ) :
    H.av (fun a => c * f a) = c * H.av f := by simp only [av, ← mul_sum]; ring
lemma av_mul' (f : H.Move → ℝ) (c : ℝ) :
    H.av (fun a => f a * c) = H.av f * c := by simp only [av, ← sum_mul]; ring
lemma av_sum {ι : Type} (s : Finset ι) (F : H.Move → ι → ℝ) :
    H.av (fun a => ∑ i ∈ s, F a i) = ∑ i ∈ s, H.av (fun a => F a i) := by
  simp only [av, sum_add_distrib, ← Finset.sum_div]
  rw [sum_comm (s := univ)]
lemma av_abs (f : H.Move → ℝ) : |H.av f| ≤ H.av (fun a => |f a|) := by
  apply abs_le.mpr
  refine ⟨?_, H.av_mono fun a => le_abs_self _⟩
  have h := H.av_mono (f := fun a => (-1) * |f a|) (g := f) fun a => by
    simpa using neg_abs_le (f a)
  rw [H.av_mul, neg_one_mul] at h
  exact h
end Av

section Run
variable {f g : H.Fam → ℝ}
@[simp] lemma run_zero (f : H.Fam → ℝ) (S : H.Fam) : H.run 0 f S = f S := rfl
lemma run_succ (r : ℕ) (f : H.Fam → ℝ) (S : H.Fam) :
    H.run (r+1) f S = H.av (fun a => H.run r f (H.hit S a)) := rfl
lemma run_mono (r : ℕ) (S : H.Fam) (h : ∀ U, f U ≤ g U) : H.run r f S ≤ H.run r g S := by
  induction r generalizing S with
  | zero => exact h S
  | succ r ih => exact H.av_mono fun _ => ih _
lemma run_mono_set (r : ℕ) {S U : H.Fam} (h : U ⊆ S)
    (hf : ∀ V W, V ⊆ W → f V ≤ f W) : H.run r f U ≤ H.run r f S := by
  induction r generalizing S U with
  | zero => exact hf _ _ h
  | succ r ih => exact H.av_mono fun _ => ih (H.hit_mono h _)
@[simp] lemma run_const (r : ℕ) (c : ℝ) (S : H.Fam) : H.run r (fun _ => c) S = c := by
  induction r generalizing S with
  | zero => rfl
  | succ r ih => simp only [run_succ, ih, av_const]
lemma run_nn (r : ℕ) (S : H.Fam) (h : ∀ U, 0 ≤ f U) : 0 ≤ H.run r f S :=
  (H.run_const r 0 S).symm.le.trans (H.run_mono _ _ h)
lemma run_add (r : ℕ) (f g : H.Fam → ℝ) (S : H.Fam) :
    H.run r (fun U => f U + g U) S = H.run r f S + H.run r g S := by
  induction r generalizing S with
  | zero => rfl
  | succ r ih => simp only [run_succ, ih, av_add]
lemma run_sub (r : ℕ) (f g : H.Fam → ℝ) (S : H.Fam) :
    H.run r (fun U => f U - g U) S = H.run r f S - H.run r g S := by
  induction r generalizing S with
  | zero => rfl
  | succ r ih => simp only [run_succ, ih, av_sub]
lemma run_mul (r : ℕ) (c : ℝ) (f : H.Fam → ℝ) (S : H.Fam) :
    H.run r (fun U => c * f U) S = c * H.run r f S := by
  induction r generalizing S with
  | zero => rfl
  | succ r ih => simp only [run_succ, ih, av_mul]
lemma run_sum {ι : Type} (r : ℕ) (s : Finset ι) (F : H.Fam → ι → ℝ) (S : H.Fam) :
    H.run r (fun U => ∑ i ∈ s, F U i) S = ∑ i ∈ s, H.run r (fun U => F U i) S := by
  induction r generalizing S with
  | zero => rfl
  | succ r ih => simp only [run_succ, ih, av_sum]
end Run

def ind (i : H.V) (S : H.Fam) : ℝ := if i ∈ S then 1 else 0
lemma hit_av (S : H.Fam) (i : H.V) : H.av (fun a => H.ind i (H.hit S a)) = H.p * H.ind i S := by
  classical
  by_cases hi : i ∈ S
  · have hh (v : H.V) : H.ind i (H.hit S (some v)) =
        (1:ℝ) - (if v ∈ H.edge i then 1 else 0) := by
      by_cases h : v ∈ H.edge i <;> simp [ind,hit,hi,h]
    have := H.npos
    simp only [av, hh, sum_sub_distrib, H.p_eq]
    simp [ind, hit, hi, H.size]
    field_simp
    ring
  · simp [av, ind, hit, hi]

lemma run_ind (r : ℕ) (S : H.Fam) (i : H.V) :
    H.run r (H.ind i) S = H.p ^ r * H.ind i S := by
  induction r generalizing S with
  | zero => simp
  | succ r ih => simp only [run_succ,ih,av_mul,hit_av,pow_succ, mul_assoc]

lemma run_card (r : ℕ) (S : H.Fam) :
    H.run r (fun U => (U.card:ℝ)) S = H.p ^ r * S.card := by
  have h (U : H.Fam) : (U.card:ℝ) = ∑ i, H.ind i U := by simp [ind]
  calc
    _ = H.run r (fun U => ∑ i, H.ind i U) S := by rw [← funext h]
    _ = _ := by rw [H.run_sum r univ (fun U i => H.ind i U)];simp only [run_ind, ← mul_sum, ← h]

lemma run_deg (r : ℕ) (S : H.Fam) (v : H.V) :
    H.run r (fun U => H.deg U v) S = H.raw r S v := by
  have h (U : H.Fam) : H.deg U v = ∑ i ∈ H.nb v, H.ind i U := H.deg_eq _ _
  calc
    _ = H.run r (fun U => ∑ i ∈ H.nb v, H.ind i U) S := by rw [← funext h]
    _ = _ := by
      rw [H.run_sum r (H.nb v) (fun U i => H.ind i U)]
      simp only [raw, run_ind, ← mul_sum, ← h]

lemma av_raw (r : ℕ) (S : H.Fam) (v : H.V) :
    H.av (fun a => H.raw r (H.hit S a) v) = H.raw (r+1) S v := by
  simp only [← H.run_deg,run_succ]
lemma av_mass (r : ℕ) (S : H.Fam) :
    H.av (fun a => H.mass r (H.hit S a)) = H.mass (r+1) S := by
  simp only [← H.sum_raw, av_sum, av_raw]
lemma av_gain (r : ℕ) (S : H.Fam) :
    H.av (fun a => H.gain r (H.hit S a)) = H.gain (r+1) S := by
  simp only [gain, run_succ, av_mul]
lemma run_ind_bound (r : ℕ) (S : H.Fam) {i : H.V} {c : ℝ} {f : H.Fam → ℝ}
    (hf : ∀ U, f U ≤ if i ∈ U then c else 0) :
    H.run r f S ≤ c * (H.p ^ r * H.ind i S) := by
  rw [← H.run_ind, ← H.run_mul]
  apply H.run_mono
  intro U
  simpa [ind, mul_ite] using hf U
end SparseCover.Sys
end

/-! ## Transversals, sparse subfamilies and trimming -/

noncomputable section
open Finset
namespace SparseCover.Sys
variable (H : Sys)
lemma tau_le {S Z : H.Fam} (h : H.Covers S Z) : H.tau S ≤ Z.card := by
  unfold tau
  exact_mod_cast (H.tau_exists S).choose_spec.2 Z h
lemma tau_del (S : H.Fam) (x : H.V) :
    H.tau S ≤ H.tau (S \ H.nb x) + 1 := by
  let U := S \ H.nb x
  let Z := (H.tau_exists U).choose
  have hc : H.Covers S (insert x Z) := by
    intro i hi
    by_cases h : i ∈ H.nb x
    · exact ⟨x, mem_insert_self _ _, (H.mem_nb _ _).mp h⟩
    · obtain ⟨y,hy,he⟩ := (H.tau_exists U).choose_spec.1 i (mem_sdiff.mpr ⟨hi,h⟩)
      exact ⟨y, mem_insert_of_mem hy,he⟩
  refine (H.tau_le hc).trans ?_
  change ((insert x Z).card:ℝ) ≤ (Z.card:ℝ) + 1
  exact_mod_cast card_insert_le x Z

lemma tau_card (S : H.Fam) : H.tau S ≤ S.card := by
  classical
  choose f hf using fun i => card_pos.mp (H.hk.trans_eq (H.size i).symm)
  exact (H.tau_le (Z := S.image f) (fun i hi => ⟨f i,mem_image_of_mem _ hi,hf i⟩)).trans
    (by exact_mod_cast card_image_le)

lemma tau_bound (S : H.Fam) (r : ℕ) : H.tau S ≤ (r:ℝ)/2 + H.run r H.tau S := by
  induction r generalizing S with
  | zero => simp
  | succ r ih =>
    have aux (v : H.V) : H.tau S - 1 ≤ H.tau (S \ H.nb v) := by linarith [H.tau_del S v]
    have h : H.tau S ≤ 1/2 + H.av (fun a => H.tau (H.hit S a)) := by
      have e := sum_le_sum (s := (univ : H.Fam)) fun v _ => aux v
      simp only [sum_const, card_univ, cardV, nsmul_eq_mul] at e
      have hn := H.npos
      simp only [av,hit]
      field_simp
      linarith
    have g := H.av_mono fun a => ih (H.hit S a)
    rw [av_add, av_const] at g
    rw [run_succ,Nat.cast_succ]
    linarith

lemma run_del (S : H.Fam) (x : H.V) (r : ℕ) :
    H.run r H.tau S ≤ H.run r H.tau (S \ H.nb x) + 1 := by
  induction r generalizing S with
  | zero => exact H.tau_del _ _
  | succ r ih =>
    have h (a : H.Move) : H.hit S a \ H.nb x = H.hit (S \ H.nb x) a := by
      cases a with
      | none => rfl
      | some v => ext; simp [hit,and_assoc,and_left_comm,and_comm]
    have g := H.av_mono fun a => ih (H.hit S a)
    simp only [h, av_add, av_const] at g
    exact g

lemma erase_card (S : H.Fam) (x : H.V) :
    ((S \ H.nb x).card:ℝ) + H.deg S x = S.card := by
  unfold deg
  exact_mod_cast card_sdiff_add_card_inter S (H.nb x)
lemma erase_lt {S : H.Fam} {x : H.V} (h : 0 < H.deg S x) : (S \ H.nb x).card < S.card := by
  have g : ((S \ H.nb x).card:ℝ) < S.card := by linarith [H.erase_card S x]
  exact_mod_cast g

variable {η R : ℝ}
lemma sparse (he : 0 < η) (hR : 1 ≤ η * R) (S : H.Fam) :
    ∃ G : H.Fam, G ⊆ S ∧ (∀ v, H.deg G v ≤ R) ∧ H.tau S ≤ G.card + η * S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∀ v, H.deg S v ≤ R
    · exact ⟨S, Subset.rfl, h, (H.tau_card _).trans (le_add_of_nonneg_right (by positivity))⟩
    push Not at h
    obtain ⟨x,hx⟩ := h
    have hd : 1 ≤ η * H.deg S x := hR.trans (by gcongr)
    have hn : 0 < H.deg S x := pos_of_mul_pos_right (by linarith : 0 < η * H.deg S x) he.le
    have hs : S \ H.nb x ⊂ S := ⟨sdiff_subset,by
      intro g
      exact (H.erase_lt hn).not_ge (card_le_card g)⟩
    obtain ⟨G,hG,hdG,ht⟩ := ih _ hs
    refine ⟨G,hG.trans sdiff_subset,hdG,?_⟩
    linarith [H.tau_del S x, congrArg (η * ·) (H.erase_card S x)]

lemma gain_le (he : 0 < η) (hR : 1 ≤ η * R) (r : ℕ) (S : H.Fam) :
    H.gain r S ≤ R * H.n + η * H.mass r S := by
  have h (U : H.Fam) : (H.k:ℝ) * H.tau U ≤ R * H.n + η * (H.k * (U.card:ℝ)) := by
    obtain ⟨G,_,hd,ht⟩ := H.sparse he hR U
    have hf := sum_le_sum (s := (univ : H.Fam)) fun v _ => hd v
    simp only [sum_deg,sum_const,card_univ,cardV,nsmul_eq_mul] at hf
    linarith [mul_le_mul_of_nonneg_left ht H.kpos.le]
  have z := H.run_mono r S h
  rw [H.run_mul, H.run_add, H.run_const, H.run_mul, H.run_mul, H.run_card] at z
  unfold gain mass
  linarith

lemma trim (he : 0 < η) (hR : 1 ≤ η * R) (r : ℕ) (S : H.Fam) :
    ∃ U : H.Fam, U ⊆ S ∧ (∀ v, H.raw r U v ≤ R) ∧
      H.gain r S - H.gain r U ≤ η * (H.mass r S - H.mass r U) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∀ v, H.raw r S v ≤ R
    · exact ⟨S, Subset.rfl,h,by simp⟩
    push Not at h
    obtain ⟨x,hx⟩ := h
    have hd : 1 ≤ η * H.raw r S x := hR.trans (by gcongr)
    have hn : 0 < H.raw r S x := pos_of_mul_pos_right (by linarith : 0 < η * H.raw r S x) he.le
    have d := pos_of_mul_pos_right hn (pow_nonneg H.ppos.le r)
    have hs : S \ H.nb x ⊂ S := ⟨sdiff_subset,by
      intro g
      exact (H.erase_lt d).not_ge (card_le_card g)⟩
    obtain ⟨U,hU,hr,ht⟩ := ih _ hs
    refine ⟨U,hU.trans sdiff_subset,hr,?_⟩
    have hdel : H.gain r S - H.gain r (S \ H.nb x) ≤ η * (H.mass r S - H.mass r (S \ H.nb x)) := by
      unfold gain mass
      unfold raw at hd
      linarith [mul_le_mul_of_nonneg_left (H.run_del S x r) H.kpos.le,
        mul_le_mul_of_nonneg_left hd H.kpos.le,
        congrArg ((η * H.k * H.p ^ r) * ·) (H.erase_card S x)]
    linarith
end SparseCover.Sys
end

/-! ## A stable approximate packing by clipped gradient steps -/

noncomputable section
open Finset
namespace SparseCover.Sys
namespace LocalApprox

def clip (x : ℝ) := min (max x 0) 1

lemma clip_zero (x : ℝ) : 0 ≤ clip x := le_min (le_max_right _ _) zero_le_one
lemma clip_one (x : ℝ) : clip x ≤ 1 := min_le_right _ _
lemma clip_fixed {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) : clip x = x := by
  rw [clip, max_eq_left hx, min_eq_left hy]

lemma clip_lip (x y : ℝ) : |clip x - clip y| ≤ |x-y| := by
  have aux (a b : ℝ) : min a 1 - min b 1 ≤ |a-b| := by
    rcases le_total b 1 with hb|hb
    · rw [min_eq_left hb]
      exact (sub_le_sub (min_le_left a (1:ℝ)) (le_refl b)).trans (le_abs_self _)
    · rw [min_eq_right hb]
      exact (sub_nonpos.mpr (min_le_right _ _)).trans (abs_nonneg _)
  apply le_trans _ (abs_max_sub_max_le_abs x y 0)
  exact abs_sub_le_iff.mpr ⟨aux _ _, (aux _ _).trans_eq (abs_sub_comm _ _)⟩

variable (H : Sys)

def ind (S : H.Fam) (i : H.V) : ℝ := if i ∈ S then 1 else 0
lemma ind0 (S : H.Fam) (i : H.V) : 0 ≤ ind H S i := by simp [ind, apply_ite]
lemma ind1 (S : H.Fam) (i : H.V) : ind H S i ≤ 1 := by unfold ind; split <;> norm_num
lemma ind_sum (S : H.Fam) : ∑ i, ind H S i = (S.card:ℝ) := by simp [ind]
lemma ind_load (S : H.Fam) (v : H.V) : H.load v (ind H S) = H.deg S v :=
  (H.deg_eq S v).symm

lemma transpose (x y : H.Vec) :
    ∑ i, (∑ v ∈ H.edge i, y v) * x i = ∑ v, y v * H.load v x := by
  simp only [sum_mul, load, mul_sum]
  exact (H.edge_sum fun v i => y v * x i).symm

lemma cost_bound (x : H.Vec) (S : H.Fam) {C : ℝ}
    (hx : ∀ i, x i ≤ C * ind H S i) (v : H.V) :
    H.load v x ≤ C * H.deg S v := by
  rw [← ind_load, load, load, mul_sum]
  exact sum_le_sum fun i _ => hx i

def Feasible (S : H.Fam) (x : H.Vec) : Prop := ∀ i, 0 ≤ x i ∧ x i ≤ ind H S i

variable (R B M h : ℝ)

def price (S : H.Fam) (x : H.Vec) (v : H.V) : ℝ :=
  if H.deg S v ≤ B then clip (H.load v x - R) else 1

def grad (S : H.Fam) (x : H.Vec) (i : H.V) : ℝ :=
  1 - M / H.k * ∑ v ∈ H.edge i, price H R B S x v

def step (S : H.Fam) (x : H.Vec) (i : H.V) : ℝ :=
  if i ∈ S then clip (x i + h * grad H R B M S x i) else 0

def iter (S : H.Fam) : ℕ → H.Vec
  | 0 => fun _ => 0
  | j+1 => step H R B M h S (iter S j)

lemma iter_ok (S : H.Fam) (j : ℕ) : Feasible H S (iter H R B M h S j) := by
  intro i
  cases j with
  | zero => exact ⟨le_rfl, ind0 _ _ _⟩
  | succ j =>
    by_cases hi : i ∈ S
    · simp only [iter, step, ind, if_pos hi]
      exact ⟨clip_zero _, clip_one _⟩
    · simp [iter, step, ind, hi]

lemma grad_sq (hM : 0 ≤ M) (S : H.Fam) (x : H.Vec) (i : H.V) :
    grad H R B M S x i ^ 2 ≤ (1+M)^2 := by
  have hq := div_nonneg hM H.kpos.le
  have hb : ∀ v, 0 ≤ price H R B S x v ∧ price H R B S x v ≤ 1 := by
    intro v
    unfold price
    split
    · exact ⟨clip_zero _, clip_one _⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hs := sum_nonneg (s := H.edge i) fun v _ => (hb v).1
  have ht : (∑ v ∈ H.edge i, price H R B S x v) ≤ H.k := by
    simpa [H.size] using sum_le_sum (s := H.edge i) (fun v _ => (hb v).2)
  have hu := mul_le_mul_of_nonneg_left ht hq
  rw [div_mul_cancel₀ _ H.kpos.ne'] at hu
  unfold grad
  exact sq_le_sq' (by linarith) (by linarith [mul_nonneg hq hs])

def energy (G : H.Fam) (x : H.Vec) : ℝ := ∑ i, (x i - ind H G i)^2

lemma step_energy (hM : 0 ≤ M) {S G : H.Fam} (hG : G ⊆ S)
    {x : H.Vec} (hx : Feasible H S x) :
    2*h * (∑ i, grad H R B M S x i * (ind H G i - x i)) ≤
      energy H G x - energy H G (step H R B M h S x) + h^2*(1+M)^2*S.card := by
  rw [← ind_sum H S, energy, energy, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ S
  · have hp := clip_lip (x i + h * grad H R B M S x i) (ind H G i)
    rw [clip_fixed (ind0 H G i) (ind1 H G i)] at hp
    have hg := mul_le_mul_of_nonneg_left (grad_sq H R B M hM S x i) (sq_nonneg h)
    rw [step, if_pos hi, show ind H S i = 1 by simp [ind, hi]]
    linarith only [sq_le_sq.mpr hp, hg]
  · have hg : i ∉ G := fun h => hi (hG h)
    have hz := (hx i).1.antisymm (show x i ≤ 0 by simpa [ind, hi] using (hx i).2)
    simp [step, hi, ind, hg, ← hz]

def excess (x : H.Vec) := ∑ v, max (H.load v x - (R+1)) 0

lemma price_bound (hR : 0 ≤ R) (hB : 0 < B) (S G : H.Fam) (x : H.Vec)
    (v : H.V) (hd : H.deg G v ≤ R) (hx : 0 ≤ H.load v x) :
    max (H.load v x - (R+1)) 0 ≤
      price H R B S x v * (H.load v x - H.deg G v) + R / B * H.deg S v := by
  have hn : 0 ≤ H.deg S v := by unfold deg; positivity
  have hp := mul_nonneg (div_nonneg hR hB.le) hn
  unfold price
  split
  · rcases le_total (H.load v x) R with h|h
    · rw [clip, max_eq_right (sub_nonpos.mpr h), min_eq_left zero_le_one, zero_mul]
      exact max_le (by linarith) (by linarith)
    rcases le_total (H.load v x) (R+1) with ha|ha
    · have hc := mul_nonneg (clip_zero (H.load v x - R)) (sub_nonneg.mpr (hd.trans h))
      exact max_le (by linarith) (by linarith)
    · rw [clip, min_eq_right (le_max_of_le_left (by linarith : 1 ≤ H.load v x - R)), one_mul]
      exact max_le (by linarith) (by linarith)
  · rename_i h
    have he := mul_le_mul_of_nonneg_left (le_of_not_ge h) (div_nonneg hR hB.le)
    rw [div_mul_cancel₀ _ hB.ne'] at he
    rw [one_mul]
    exact max_le (by linarith) (by linarith)

lemma grad_bound (hR : 0 ≤ R) (hB : 0 < B) (hM : 0 ≤ M) (S G : H.Fam)
    (hd : ∀ v, H.deg G v ≤ R) {x : H.Vec} (hx : Feasible H S x) :
    (G.card : ℝ) + M / H.k * excess H R x - (∑ i, x i) - M * (R/B) * S.card ≤
    ∑ i, grad H R B M S x i * (ind H G i - x i) := by
  let y := price H R B S x
  have hp := sum_le_sum (s := univ) fun v _ =>
    price_bound H R B hR hB S G x v (hd v) (sum_nonneg fun i _ => (hx i).1)
  change excess H R x ≤ ∑ v, (y v * (H.load v x - H.deg G v) + R/B * H.deg S v) at hp
  rw [sum_add_distrib, ← mul_sum, H.sum_deg] at hp
  have hq := mul_le_mul_of_nonneg_left hp (div_nonneg hM H.kpos.le)
  rw [mul_add, show M / H.k * (R / B * (H.k * (S.card:ℝ))) = M * (R/B) * S.card by
    rw [← mul_assoc (R/B), mul_comm (R/B), ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ H.kpos.ne']] at hq
  have he : (∑ i, (∑ v ∈ H.edge i, y v) * (ind H G i - x i)) =
      -(∑ v, y v * (H.load v x - H.deg G v)) := by
    rw [transpose H (fun i => ind H G i - x i) y, ← sum_neg_distrib]
    apply sum_congr rfl
    intro v _
    rw [load, sum_sub_distrib, ← ind_load, load, load]
    ring
  change _ ≤ ∑ i, (1 - M / H.k * ∑ v ∈ H.edge i, y v) * (ind H G i - x i)
  simp only [sub_mul, one_mul, mul_assoc, sum_sub_distrib, ind_sum, ← mul_sum, he]
  linarith only [hq]

def mean (L : ℕ) (f : ℕ → ℝ) : ℝ := (∑ j ∈ range L, f j) / L

section Mean
variable {L : ℕ} {f g : ℕ → ℝ}
lemma mean_le (h : ∀ j, f j ≤ g j) : mean L f ≤ mean L g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)
lemma mean_const (hL : 0 < L) (a : ℝ) : mean L (fun _ => a) = a := by
  simp only [mean, sum_const, card_range, nsmul_eq_mul]
  exact mul_div_cancel_left₀ a (by positivity)
lemma mean_add (L : ℕ) (f g : ℕ → ℝ) :
    mean L (fun j => f j + g j) = mean L f + mean L g := by
  rw [mean, sum_add_distrib, add_div]; rfl
lemma mean_sub (L : ℕ) (f g : ℕ → ℝ) :
    mean L (fun j => f j - g j) = mean L f - mean L g := by
  rw [mean, sum_sub_distrib, sub_div]; rfl
lemma mean_mul (L : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    mean L (fun j => a * f j) = a * mean L f := by
  rw [mean, ← mul_sum, mul_div_assoc]; rfl
lemma mean_sum {ι : Type} (L : ℕ) (s : Finset ι) (f : ℕ → ι → ℝ) :
    mean L (fun j => ∑ i ∈ s, f j i) = ∑ i ∈ s, mean L (fun j => f j i) := by
  simp only [mean]
  rw [sum_comm, sum_div]
lemma mean_abs (L : ℕ) (f : ℕ → ℝ) :
    |mean L f| ≤ mean L (fun j => |f j|) := by
  rw [mean, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
lemma mean_max (hL : 0 < L) (f : ℕ → ℝ) :
    max (mean L f) 0 ≤ mean L (fun j => max (f j) 0) := by
  refine max_le (mean_le fun j => le_max_left _ _) ?_
  exact (mean_const hL 0).symm.le.trans (mean_le fun j => le_max_right _ _)
end Mean

def output (L : ℕ) (S : H.Fam) (i : H.V) :=
  mean L fun j => iter H R B M h S j i

lemma output_ok {L : ℕ} (hL : 0 < L) (S : H.Fam) :
    Feasible H S (output H R B M h L S) := by
  intro i
  constructor
  · exact (mean_const hL 0).symm.le.trans (mean_le fun j => (iter_ok H R B M h S j i).1)
  · exact (mean_le fun j => (iter_ok H R B M h S j i).2).trans_eq (mean_const hL _)

lemma output_excess {L : ℕ} (hL : 0 < L) (S : H.Fam) :
    excess H R (output H R B M h L S) ≤
    mean L (fun j => excess H R (iter H R B M h S j)) := by
  unfold excess
  rw [mean_sum]
  apply sum_le_sum
  intro v _
  apply le_trans _ (mean_max hL _)
  rw [mean_sub, mean_const hL]
  simp only [load, output, mean_sum, le_refl]

lemma energy_drop {L : ℕ} (hL : 0 < L) {S G : H.Fam} (hG : G ⊆ S) :
    mean L (fun j => energy H G (iter H R B M h S j) -
      energy H G (step H R B M h S (iter H R B M h S j))) ≤ (S.card:ℝ) / L := by
  let E := fun j => energy H G (iter H R B M h S j)
  change (∑ j ∈ range L, (E j - E (j+1))) / (L:ℝ) ≤ _
  rw [sum_range_sub' E L]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hn : 0 ≤ E L := sum_nonneg fun _ _ => sq_nonneg _
  refine (sub_le_self _ hn).trans ?_
  have hi : E 0 = (G.card:ℝ) := by
    simp [E, energy, iter, ind, ite_pow]
  rw [hi]
  exact_mod_cast card_le_card hG

lemma regret (hR : 0 ≤ R) (hB : 0 < B) (hM : 0 ≤ M) (hh : 0 < h)
    {L : ℕ} (hL : 0 < L) {S G : H.Fam} (hG : G ⊆ S) (hd : ∀ v, H.deg G v ≤ R) :
    2*h * ((G.card:ℝ) + M / H.k * excess H R (output H R B M h L S) -
        (∑ i, output H R B M h L S i) - M * (R/B) * S.card) ≤
      (S.card:ℝ) / L + h^2*(1+M)^2*S.card := by
  have hstep (j : ℕ) := (mul_le_mul_of_nonneg_left
    (grad_bound H R B M hR hB hM S G hd (iter_ok H R B M h S j))
    (show 0 ≤ 2*h by positivity)).trans
      (step_energy H R B M h hM hG (iter_ok H R B M h S j))
  have hp := mean_le (L := L) hstep
  rw [mean_mul, mean_sub, mean_sub, mean_add, mean_const hL, mean_mul, mean_sum,
      mean_const hL, mean_add, mean_const hL] at hp
  apply le_trans _ (hp.trans (add_le_add_left (energy_drop H R B M h hL hG) _))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sub_le_sub (sub_le_sub (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (output_excess H R B M h hL S) (div_nonneg hM H.kpos.le)))
    le_rfl) le_rfl

/-- Numerical conditions on the cut-off, penalty, step size and iteration count. -/
structure Bounds (R ε B M h : ℝ) (L : ℕ) : Prop where
  r : 0 ≤ R
  b : 0 < B
  m : 0 < M
  s : 0 < h
  l : 0 < L
  penalty : M * ε = 1 + ε
  cutoff : M * (R/B) = ε/2
  small : (1:ℝ)/L + h^2*(1+M)^2 ≤ h*ε

lemma parameters {R ε : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) :
    ∃ B M h L, Bounds R ε B M h L := by
  let M := (1+ε)/ε
  have hm : 0 < M := by unfold M; positivity
  obtain ⟨l,hl⟩ := exists_nat_gt ((1+(1+M)^2)/ε)
  have hl' : (0:ℝ) < l := lt_trans (by positivity) hl
  have hr : 0 < R := by linarith
  refine ⟨2*M*R/ε, M, 1/l, l*l, hr.le, by positivity, hm, by positivity,
    by exact_mod_cast mul_pos hl' hl', div_mul_cancel₀ _ hε.ne', ?_, ?_⟩
  · field_simp
  · rw [Nat.cast_mul]
    have ht := (div_lt_iff₀ hε).mp hl
    field_simp
    linarith

variable {R B M h} {ε : ℝ} {L : ℕ}

lemma score (b : Bounds R ε B M h L) {S G : H.Fam} (hG : G ⊆ S)
    (hd : ∀ v, H.deg G v ≤ R) :
    (G.card:ℝ) + M / H.k * excess H R (output H R B M h L S) ≤
      (∑ i, output H R B M h L S i) + ε*S.card := by
  have hp := regret H R B M h b.r b.b b.m.le b.s b.l hG hd
  rw [b.cutoff] at hp
  have hs := mul_le_mul_of_nonneg_right b.small (Nat.cast_nonneg (α := ℝ) S.card)
  rw [add_mul, one_div, inv_mul_eq_div] at hs
  apply le_of_mul_le_mul_left _ (show 0 < 2*h from mul_pos (by norm_num) b.s)
  linarith only [hp, hs]

lemma output_tail (b : Bounds R ε B M h L) (S : H.Fam) :
    excess H R (output H R B M h L S) ≤ ε*H.k*S.card := by
  have hp := score H b (empty_subset S) (fun v => by simpa [deg] using b.r)
  rw [card_empty, Nat.cast_zero, zero_add] at hp
  have hs := sum_le_sum (s := univ) fun i _ => (output_ok H R B M h b.l S i).2
  rw [ind_sum] at hs
  apply le_of_mul_le_mul_left _ (div_pos b.m H.kpos)
  calc
    _ ≤ (S.card:ℝ) + ε*S.card := hp.trans (add_le_add hs le_rfl)
    _ = M / H.k * (ε * H.k * S.card) := by
      rw [← one_add_mul, ← b.penalty]
      field_simp [H.kpos.ne']

def threshold (a : ℝ) (x : H.Vec) (i : H.V) := max (x i - a) 0

lemma threshold_sum {η : ℝ} (hεe : ε ≤ η / 2)
    (b : Bounds R ε B M h L) {S G : H.Fam} (hG : G ⊆ S) (hd : ∀ v, H.deg G v ≤ R) :
    (G.card:ℝ) - η*S.card ≤ ∑ i, threshold H (η/2) (output H R B M h L S) i := by
  let x := output H R B M h L S
  have hp : (G.card:ℝ) ≤ (∑ i, x i) + ε*S.card :=
    (le_add_of_nonneg_right (mul_nonneg (div_nonneg b.m.le H.kpos.le)
      (sum_nonneg fun _ _ => le_max_right _ _))).trans (score H b hG hd)
  have hl (i : H.V) : x i - η/2 * ind H S i ≤ threshold H (η/2) x i := by
    by_cases hi : i ∈ S
    · simp [ind, hi, threshold]
    · have hx : x i ≤ 0 := by simpa [ind, hi, x] using (output_ok H R B M h b.l S i).2
      simp only [threshold, ind, if_neg hi, mul_zero, sub_zero]
      exact hx.trans (le_max_right _ _)
  have ha := sum_le_sum (s := univ) fun i _ => hl i
  rw [sum_sub_distrib, ← mul_sum, ind_sum] at ha
  have hs := mul_le_mul_of_nonneg_right hεe (Nat.cast_nonneg (α := ℝ) S.card)
  exact le_trans (by linarith only [hp, hs]) ha

/-- The increment of c controls the absolute increment of x in each coordinate.
The total increment also controls the Lipschitz constant with respect to deletions. -/
structure Cert (x c : H.Fam → H.Vec) (C : ℝ) : Prop where
  nonneg : ∀ S i, 0 ≤ c S i
  bound : ∀ S i, c S i ≤ C * ind H S i
  change : ∀ {U S : H.Fam}, U ⊆ S → ∀ i, |x S i - x U i| ≤ c S i - c U i
  total : ∀ {U S : H.Fam}, U ⊆ S →
    (∑ i, (c S i - c U i)) ≤ C * ((S.card:ℝ) - U.card)

variable {H} {x c : H.Fam → H.Vec} {C : ℝ} {S U : H.Fam}

lemma Cert.mono (a : Cert H x c C) (hu : U ⊆ S) (i : H.V) : c U i ≤ c S i :=
  sub_nonneg.mp ((abs_nonneg _).trans (a.change hu i))

lemma Cert.local_change (a : Cert H x c C) (hu : U ⊆ S) (v : H.V) :
    |H.load v (x S) - H.load v (x U)| ≤ H.load v (c S) - H.load v (c U) := by
  unfold load
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => a.change hu i)

lemma degree_mono (hu : U ⊆ S) (v : H.V) : H.deg U v ≤ H.deg S v := by
  unfold deg
  exact_mod_cast card_le_card (inter_subset_inter hu (Subset.refl _))

/-- Freeze the incident sum above the degree cutoff. The unit of slack pays
for any jump in the price when the cutoff is first crossed. -/
def cap (H : Sys) (B C : ℝ) (S : H.Fam) (z : H.Vec) (v : H.V) : ℝ :=
  if H.deg S v ≤ B then H.load v z else B*C+1

lemma Cert.cap0 (a : Cert H x c C) (hB : 0 < B) (hC : 0 ≤ C) (S : H.Fam) (v : H.V) :
    0 ≤ cap H B C S (c S) v := by
  unfold cap
  split
  · exact sum_nonneg fun i _ => a.nonneg S i
  · positivity

lemma Cert.low (a : Cert H x c C) (hC : 0 ≤ C) {v : H.V} (hl : H.deg S v ≤ B) :
    H.load v (c S) ≤ B*C := by
  rw [mul_comm]
  exact (cost_bound H _ _ (a.bound S) v).trans (mul_le_mul_of_nonneg_left hl hC)

lemma Cert.cap1 (a : Cert H x c C) (hC : 0 ≤ C) (B : ℝ) (S : H.Fam) (v : H.V) :
    cap H B C S (c S) v ≤ B*C+1 := by
  unfold cap
  split
  · rename_i hl
    exact (a.low hC hl).trans (le_add_of_nonneg_right zero_le_one)
  · exact le_rfl

lemma Cert.price_change (a : Cert H x c C) (hC : 0 ≤ C) (R B : ℝ) (hu : U ⊆ S) (v : H.V) :
    |price H R B S (x S) v - price H R B U (x U) v| ≤
      cap H B C S (c S) v - cap H B C U (c U) v := by
  unfold price cap
  by_cases hs : H.deg S v ≤ B
  · simp only [if_pos hs, if_pos ((degree_mono hu v).trans hs)]
    apply le_trans (clip_lip _ _)
    rw [sub_sub_sub_cancel_right]
    exact a.local_change hu v
  simp only [if_neg hs]
  by_cases ht : H.deg U v ≤ B
  · simp only [if_pos ht]
    rw [abs_of_nonneg (sub_nonneg.mpr (clip_one _))]
    linarith only [a.low hC ht, clip_zero (H.load v (x U) - R)]
  · simp [ht]

lemma Cert.cap_change (a : Cert H x c C) (hB : 0 < B) (hC : 0 ≤ C) (hu : U ⊆ S)
    (v : H.V) : (cap H B C S (c S) v - cap H B C U (c U) v) * H.deg U v ≤
      B * ((H.load v (c S) - H.load v (c U)) + (B*C+1) * (H.deg S v - H.deg U v)) := by
  have hd := degree_mono hu v
  have hp := (abs_nonneg _).trans (a.local_change hu v)
  have hn := mul_nonneg (show 0 ≤ B*C+1 by positivity) (sub_nonneg.mpr hd)
  by_cases ht : H.deg U v ≤ B
  · rw [mul_comm]
    refine mul_le_mul ht ?_ ((abs_nonneg _).trans (a.price_change hC 0 B hu v)) hB.le
    by_cases hs : H.deg S v ≤ B
    · simp only [cap, if_pos hs, if_pos ht]
      exact le_add_of_nonneg_right hn
    have he : 1 ≤ H.deg S v - H.deg U v := by
      have hlt := ht.trans_lt (lt_of_not_ge hs)
      unfold deg at hlt ⊢
      rw [le_sub_iff_add_le, add_comm]
      exact_mod_cast (show (U ∩ H.nb v).card < (S ∩ H.nb v).card by exact_mod_cast hlt)
    have hw := mul_le_mul_of_nonneg_left he (show 0 ≤ B*C+1 by positivity)
    linarith only [hp, hw, a.cap0 hB hC U v, a.cap1 hC B S v]
  · have hs : ¬ H.deg S v ≤ B := fun h => ht (hd.trans h)
    simp only [cap, if_neg hs, if_neg ht, sub_self, zero_mul]
    exact mul_nonneg hB.le (add_nonneg hp hn)

def inc (H : Sys) (B C M h : ℝ) (S : H.Fam) (z : H.Vec) (i : H.V) :=
  h * (M / H.k * ∑ v ∈ H.edge i, cap H B C S z v)

def advance (H : Sys) (B C M h : ℝ) (c : H.Fam → H.Vec) (S : H.Fam) (i : H.V) :=
  if i ∈ S then 1 + c S i + inc H B C M h S (c S) i else 0

lemma Cert.inc0 (a : Cert H x c C) (b : Bounds R ε B M h L) (hC : 0 ≤ C) (S : H.Fam)
    (i : H.V) : 0 ≤ inc H B C M h S (c S) i :=
  mul_nonneg b.s.le (mul_nonneg (div_nonneg b.m.le H.kpos.le)
    (sum_nonneg fun v _ => a.cap0 b.b hC S v))

lemma Cert.inc1 (a : Cert H x c C) (b : Bounds R ε B M h L) (hC : 0 ≤ C) (S : H.Fam)
    (i : H.V) : inc H B C M h S (c S) i ≤ h * (M * (B*C+1)) := by
  unfold inc
  apply mul_le_mul_of_nonneg_left _ b.s.le
  have hs := sum_le_sum (s := H.edge i) fun v _ => a.cap1 hC B S v
  rw [sum_const, H.size, nsmul_eq_mul] at hs
  refine (mul_le_mul_of_nonneg_left hs (div_nonneg b.m.le H.kpos.le)).trans_eq ?_
  rw [← mul_assoc, div_mul_cancel₀ _ H.kpos.ne']

lemma Cert.grad_change (a : Cert H x c C) (b : Bounds R ε B M h L) (hC : 0 ≤ C)
    (hu : U ⊆ S) (i : H.V) :
    |h * grad H R B M S (x S) i - h * grad H R B M U (x U) i| ≤
      inc H B C M h S (c S) i - inc H B C M h U (c U) i := by
  unfold inc grad
  rw [← mul_sub, abs_mul, abs_of_pos b.s, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ b.s.le
  rw [sub_sub_sub_cancel_left, abs_sub_comm, ← mul_sub, abs_mul,
      abs_of_pos (div_pos b.m H.kpos), ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg b.m.le H.kpos.le)
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => a.price_change hC R B hu v)

lemma Cert.advance_change (a : Cert H x c C) (b : Bounds R ε B M h L) (hC : 0 ≤ C)
    (hu : U ⊆ S) (i : H.V) :
    |step H R B M h S (x S) i - step H R B M h U (x U) i| ≤
      advance H B C M h c S i - advance H B C M h c U i := by
  unfold step advance
  by_cases hi : i ∈ U
  · simp only [if_pos hi, if_pos (hu hi)]
    apply le_trans (clip_lip _ _)
    rw [add_sub_add_comm, add_sub_add_comm (1 + c S i), add_sub_add_left_eq_sub]
    exact (abs_add_le _ _).trans (add_le_add (a.change hu i) (a.grad_change b hC hu i))
  simp only [if_neg hi, sub_zero]
  by_cases hs : i ∈ S
  · simp only [if_pos hs, abs_of_nonneg (clip_zero _)]
    exact (clip_one _).trans ((le_add_of_nonneg_right (a.nonneg S i)).trans
      (le_add_of_nonneg_right (a.inc0 b hC S i)))
  · simp [hs]

lemma Cert.cap_sum (a : Cert H x c C) (hB : 0 < B) (hC : 0 ≤ C) (hu : U ⊆ S) :
    (∑ v, (cap H B C S (c S) v - cap H B C U (c U) v) * H.deg U v) ≤
      H.k * (B * (C + (B*C+1)) * ((S.card:ℝ) - U.card)) := by
  have hp := sum_le_sum (s := univ) fun v _ => a.cap_change hB hC hu v
  rw [← mul_sum, sum_add_distrib, sum_sub_distrib, H.sum_load, H.sum_load,
      ← mul_sum, sum_sub_distrib, H.sum_deg, H.sum_deg, ← mul_sub] at hp
  have ht := a.total hu
  rw [sum_sub_distrib] at ht
  refine hp.trans ?_
  calc
    _ ≤ B * (H.k * (C * ((S.card:ℝ) - U.card)) +
        (B*C+1) * (H.k * (S.card:ℝ) - H.k * (U.card:ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left ht H.kpos.le) le_rfl) hB.le
    _ = _ := by ring

lemma Cert.inc_sum (a : Cert H x c C) (b : Bounds R ε B M h L) (hC : 0 ≤ C)
    (hu : U ⊆ S) :
    (∑ i, (inc H B C M h S (c S) i - inc H B C M h U (c U) i) * ind H U i) ≤
      h * (M * (B * (C + (B*C+1)) * ((S.card:ℝ) - U.card))) := by
  let y := fun v => cap H B C S (c S) v - cap H B C U (c U) v
  have he (i : H.V) :
      (inc H B C M h S (c S) i - inc H B C M h U (c U) i) * ind H U i =
      h * (M / H.k * ((∑ v ∈ H.edge i, y v) * ind H U i)) := by
    unfold inc y
    rw [sum_sub_distrib, ← mul_sub, ← mul_sub, mul_assoc, mul_assoc]
  simp_rw [he]
  rw [← mul_sum, ← mul_sum, transpose]
  simp_rw [ind_load]
  apply mul_le_mul_of_nonneg_left _ b.s.le
  refine (mul_le_mul_of_nonneg_left (a.cap_sum b.b hC hu)
    (div_nonneg b.m.le H.kpos.le)).trans_eq ?_
  rw [← mul_assoc, div_mul_cancel₀ _ H.kpos.ne']

def nextC (B C M h : ℝ) : ℝ :=
  1 + h * (M * (B*C+1)) + C + h * (M * (B * (C + (B*C+1))))

lemma Cert.advance_total (a : Cert H x c C) (b : Bounds R ε B M h L) (hC : 0 ≤ C)
    (hu : U ⊆ S) :
    (∑ i, (advance H B C M h c S i - advance H B C M h c U i)) ≤
      nextC B C M h * ((S.card:ℝ) - U.card) := by
  have hp (i : H.V) :
      advance H B C M h c S i - advance H B C M h c U i ≤
      (1 + h * (M * (B*C+1))) * (ind H S i - ind H U i) + (c S i - c U i) +
        (inc H B C M h S (c S) i - inc H B C M h U (c U) i) * ind H U i := by
    unfold advance ind
    by_cases hi : i ∈ U
    · simp only [if_pos hi, if_pos (hu hi)]
      exact le_of_eq (by ring)
    by_cases hs : i ∈ S
    · have hz : c U i ≤ 0 := by simpa [ind, hi] using a.bound U i
      simp only [if_neg hi, if_pos hs]
      linarith only [hz, a.inc1 b hC S i]
    · simp only [if_neg hi, if_neg hs, sub_self, mul_zero, zero_add, add_zero]
      exact sub_nonneg.mpr (a.mono hu i)
  apply le_trans (sum_le_sum fun i _ => hp i)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_sub_distrib, ind_sum, ind_sum]
  exact (add_le_add (add_le_add le_rfl (a.total hu)) (a.inc_sum b hC hu)).trans_eq
    (by unfold nextC; ring)

lemma Cert.advance_cert (a : Cert H x c C) (b : Bounds R ε B M h L) (hC : 0 ≤ C) :
    Cert H (fun S => step H R B M h S (x S)) (advance H B C M h c) (nextC B C M h) := by
  refine ⟨?_, ?_, fun hu => a.advance_change b hC hu, fun hu => a.advance_total b hC hu⟩
  · intro S i
    unfold advance
    split
    · exact add_nonneg (add_nonneg zero_le_one (a.nonneg S i)) (a.inc0 b hC S i)
    · exact le_rfl
  · intro S i
    unfold advance ind
    split
    · have hn : 0 ≤ h * (M * (B * (C + (B*C+1)))) := by
        have := b.s
        have := b.m
        have := b.b
        positivity
      have hc : c S i ≤ C := by simpa [ind, *] using a.bound S i
      unfold nextC
      linarith only [hn, hc, a.inc1 b hC S i]
    · simp

lemma iter_cert (b : Bounds R ε B M h L) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : Sys, ∃ c, Cert H (fun S => iter H R B M h S j) c C := by
  induction j with
  | zero =>
    refine ⟨0, le_rfl, fun H => ⟨fun _ _ => 0, ?_⟩⟩
    constructor <;> intros <;> simp [iter]
  | succ j ih =>
    obtain ⟨C, hC, hc⟩ := ih
    have := b.s
    have := b.m
    have := b.b
    refine ⟨nextC B C M h, by unfold nextC; positivity, fun H => ?_⟩
    obtain ⟨c, ha⟩ := hc H
    exact ⟨_, ha.advance_cert b hC⟩

lemma mean_mul_right (L : ℕ) (f : ℕ → ℝ) (a : ℝ) :
    mean L (fun j => f j * a) = mean L f * a := by
  simp_rw [mul_comm _ a, mean_mul]

lemma output_cert (b : Bounds R ε B M h L) :
    ∃ C : ℝ, ∀ H : Sys, ∃ c, Cert H (output H R B M h L) c C := by
  choose C _ hc using iter_cert b
  refine ⟨mean L C, fun H => ?_⟩
  choose c ha using fun j => hc j H
  refine ⟨fun S i => mean L fun j => c j S i, ?_, ?_, ?_, ?_⟩
  · intro S i
    exact (mean_const b.l 0).symm.le.trans (mean_le fun j => (ha j).nonneg S i)
  · intro S i
    rw [← mean_mul_right]
    exact mean_le fun j => (ha j).bound S i
  · intro U S hu i
    unfold output
    rw [← mean_sub, ← mean_sub]
    exact (mean_abs _ _).trans (mean_le fun j => (ha j).change hu i)
  · intro U S hu
    simp_rw [← mean_sub]
    rw [← mean_sum, ← mean_mul_right]
    exact mean_le fun j => (ha j).total hu

lemma Cert.threshold_cert (a : Cert H x c C) (t : ℝ) :
    Cert H (fun S => threshold H t (x S)) c C := by
  refine ⟨a.nonneg, a.bound, ?_, a.total⟩
  intro U S hu i
  apply le_trans (abs_max_sub_max_le_abs _ _ 0)
  rw [sub_sub_sub_cancel_right]
  exact a.change hu i

lemma Cert.upper (a : Cert H x c C) (S : H.Fam) (i : H.V) :
    c S i ≤ if i ∈ S then max 1 C else 0 := by
  have hc := a.bound S i
  by_cases hi : i ∈ S
  · simp only [ind, if_pos hi, mul_one] at hc ⊢
    exact hc.trans (le_max_right _ _)
  · simpa [ind, hi] using hc

lemma Cert.dominates (a : Cert H x c C) (hz : ∀ i, x ∅ i = 0) (S : H.Fam) (i : H.V) :
    x S i ≤ c S i := by
  have hp := a.change (empty_subset S) i
  rw [hz, sub_zero] at hp
  exact (le_abs_self _).trans (hp.trans (sub_le_self _ (a.nonneg ∅ i)))

lemma Cert.lipschitz (a : Cert H x c C) (hu : U ⊆ S) :
    ∑ i, |x S i - x U i| ≤ max 1 C * ((S.card:ℝ) - U.card) := by
  have hs : (U.card:ℝ) ≤ S.card := by exact_mod_cast card_le_card hu
  exact (sum_le_sum fun i _ => a.change hu i).trans ((a.total hu).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hs)))

lemma Cert.minus_mono (a : Cert H x c C) (hu : U ⊆ S) (i : H.V) :
    c U i - x U i ≤ c S i - x S i := by
  linarith only [(le_abs_self _).trans (a.change hu i)]

lemma assemble {η : ℝ} (he : 0 < η) (hεe : ε ≤ η / 2)
    (b : Bounds R ε B M h L) (a : Cert H (output H R B M h L) c C) :
    Nonempty (H.Rule η ε R (max 1 C)) := by
  let u := output H R B M h L
  let w := fun S => threshold H (η/2) (u S)
  have hw : Cert H w c C := a.threshold_cert (η/2)
  have hz (i : H.V) : w ∅ i = 0 := by
    have hu : u ∅ i ≤ 0 := by simpa [u, ind] using (output_ok H R B M h b.l ∅ i).2
    exact max_eq_right (by linarith)
  refine ⟨{
    u := u
    w := w
    plus := c
    minus := fun S i => c S i - w S i
    u0 := fun S i => (output_ok H R B M h b.l S i).1
    u1 := fun S i => (output_ok H R B M h b.l S i).2
    weight := fun _ _ => rfl
    approx := fun _ _ hG hd => threshold_sum H hεe b hG hd
    tail := output_tail H b
    lip := fun _ _ hu => hw.lipschitz hu
    split := fun _ _ => (sub_sub_cancel _ _).symm
    p0 := hw.nonneg
    p1 := hw.upper
    pm := fun _ _ hu => hw.mono hu
    n0 := fun S i => sub_nonneg.mpr (hw.dominates hz S i)
    n1 := fun S i => (sub_le_self _ (le_max_right _ _)).trans (hw.upper S i)
    nm := fun _ _ hu => hw.minus_mono hu
  }⟩

end LocalApprox

theorem make_rule {η ε R : ℝ} (he : 0 < η) (hε : 0 < ε) (hεe : ε ≤ η / 2) (hR : 1 ≤ R) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ H : Sys, Nonempty (H.Rule η ε R K) := by
  obtain ⟨B, M, h, L, b⟩ := LocalApprox.parameters hR hε
  obtain ⟨C, hc⟩ := LocalApprox.output_cert b
  refine ⟨max 1 C, le_max_left _ _, fun H => ?_⟩
  obtain ⟨c, a⟩ := hc H
  exact LocalApprox.assemble he hεe b a

end SparseCover.Sys
end

/-! ## Conditional packing weights -/

noncomputable section
open Finset
namespace SparseCover.Sys
variable {H : Sys} {η ε R K : ℝ}
namespace Rule
variable (W : H.Rule η ε R K)
def q (r : ℕ) (S : H.Fam) (i : H.V) := H.run r (fun U => W.w U i) S
def plusQ (r : ℕ) (S : H.Fam) (i : H.V) := H.run r (fun U => W.plus U i) S
def minusQ (r : ℕ) (S : H.Fam) (i : H.V) := H.run r (fun U => W.minus U i) S
def D (r : ℕ) (S : H.Fam) (v : H.V) :=
  H.run r (fun U => max (H.load v (W.u U) - (R+1)) 0) S

lemma w_nn (S : H.Fam) (i : H.V) : 0 ≤ W.w S i := by rw [W.weight];exact le_max_right _ _
lemma w_le (he : 0 < η) (S : H.Fam) (i : H.V) : W.w S i ≤ W.u S i := by
  rw [W.weight]; exact max_le (by linarith) (W.u0 S i)
lemma q_nn (r : ℕ) (S : H.Fam) (i : H.V) : 0 ≤ W.q r S i := H.run_nn r _ fun _ => W.w_nn _ _
lemma q_le (he : 0 < η) (r : ℕ) (S : H.Fam) (i : H.V) :
    W.q r S i ≤ H.p ^ r * H.ind i S := by
  simpa [q] using H.run_ind_bound r S (i := i) (c := 1) (f := fun U => W.w U i)
    (fun U => (W.w_le he U i).trans (W.u1 U i))
lemma av_q (r : ℕ) (S : H.Fam) (i : H.V) :
    H.av (fun a => W.q r (H.hit S a) i) = W.q (r+1) S i := rfl
lemma av_D (r : ℕ) (S : H.Fam) (x : H.V) :
    H.av (fun a => W.D r (H.hit S a) x) = W.D (r+1) S x := rfl
lemma D_nn (r : ℕ) (S : H.Fam) (x : H.V) : 0 ≤ W.D r S x :=
  H.run_nn r _ fun _ => le_max_right _ _
lemma q_split (r : ℕ) (S : H.Fam) (i : H.V) :
    W.q r S i = W.plusQ r S i - W.minusQ r S i := by
  simp only [q,W.split,H.run_sub,plusQ,minusQ]
lemma sum_D (r : ℕ) (S : H.Fam) :
    (∑ v, W.D r S v) ≤ ε * H.mass r S := by
  have h := H.run_mono r S W.tail
  rw [H.run_sum r univ (fun U v => max (H.load v (W.u U) - (R+1)) 0),
    H.run_mul r (ε * H.k),H.run_card] at h
  refine h.trans_eq ?_; unfold mass; ring
lemma load_D (he : 0 < η) (r : ℕ) (S : H.Fam) (v : H.V) :
    H.load v (W.q r S) ≤ (R+1) + W.D r S v := by
  have h (U : H.Fam) : H.load v (W.w U) ≤ (R+1) + max (H.load v (W.u U) - (R+1)) 0 := by
    have g : H.load v (W.w U) ≤ H.load v (W.u U) := sum_le_sum fun i _ => W.w_le he _ _
    linarith [le_max_left (H.load v (W.u U) - (R+1)) (0:ℝ)]
  have z := H.run_mono r S h
  simp only [load, H.run_sum, H.run_add, H.run_const] at z
  exact z
lemma load_raw (he : 0 < η) (r : ℕ) (S : H.Fam) (v : H.V) :
    H.load v (W.q r S) ≤ H.raw r S v := by
  have h := sum_le_sum (s := H.nb v) fun i _ => W.q_le he r S i
  rw [← mul_sum] at h
  rw [raw, H.deg_eq]
  exact h
lemma sum_q_lower (he : 0 < η) (hR : 1 ≤ η * R) (r : ℕ) (S : H.Fam) :
    H.gain r S - 2*η*H.mass r S ≤ ∑ v, H.load v (W.q r S) := by
  have h (U : H.Fam) : H.tau U - 2 * η * U.card ≤ ∑ i, W.w U i := by
    obtain ⟨G,hg,hd,ht⟩ := H.sparse he hR U
    exact le_trans (by linarith) (W.approx U G hg hd)
  have z := H.run_mono r S h
  rw [H.run_sub,H.run_mul,H.run_card,H.run_sum r univ W.w] at z
  rw [H.sum_load]
  unfold gain mass q
  linarith [mul_le_mul_of_nonneg_left z H.kpos.le]
lemma q_lip' (r : ℕ) {S U : H.Fam} (h : U ⊆ S) :
    ∑ i, |W.q r S i - W.q r U i| ≤ K * (H.p ^ r * ((S.card:ℝ) - U.card)) := by
  induction r generalizing S U with
  | zero => simpa [q] using W.lip S U h
  | succ r ih =>
    have g := H.av_mono fun a => ih (H.hit_mono h a)
    rw [H.av_mul,H.av_mul,H.av_sub] at g
    have e (B : H.Fam) :
        H.p ^ r * H.av (fun a => ((H.hit B a).card:ℝ)) = H.p ^ (r+1) * B.card := by
      rw [← H.run_card,run_succ]
      simp only [H.run_card,H.av_mul]
    have z : (∑ i, |W.q (r+1) S i - W.q (r+1) U i|) ≤
        ∑ i, H.av (fun a => |W.q r (H.hit S a) i - W.q r (H.hit U a) i|) := by
      refine sum_le_sum fun i _ => ?_
      have u := H.av_abs fun a => W.q r (H.hit S a) i - W.q r (H.hit U a) i
      rw [H.av_sub,W.av_q,W.av_q] at u; exact u
    rw [H.av_sum univ (fun a i => |W.q r (H.hit S a) i - W.q r (H.hit U a) i|)] at g
    refine z.trans (g.trans_eq ?_)
    rw [mul_sub (H.p^r),e,e,mul_sub (H.p^(r+1))]
lemma q_lip (r : ℕ) {S U : H.Fam} (h : U ⊆ S) :
    H.k * (∑ i, |W.q r S i - W.q r U i|) ≤ K * (H.mass r S - H.mass r U) := by
  refine (mul_le_mul_of_nonneg_left (W.q_lip' r h) H.kpos.le).trans_eq ?_
  unfold mass; ring
end Rule
end SparseCover.Sys
end

/-! ## Truncated quadratic energy and the null outcome -/

noncomputable section
open Finset
namespace SparseCover.Sys
def quad (A z : ℝ) : ℝ := z^2 - (max (z-A) 0)^2
lemma quad_low {A z : ℝ} (h : z ≤ A) : quad A z = z^2 := by
  simp [quad,max_eq_right (sub_nonpos.mpr h)]
lemma quad_high {A z : ℝ} (h : A ≤ z) : quad A z = 2*A*z-A^2 := by
  rw [quad,max_eq_left (sub_nonneg.mpr h)];ring
lemma quad_nn {A z : ℝ} (ha : 0 ≤ A) (hz : 0 ≤ z) : 0 ≤ quad A z := by
  rcases le_total z A with h|h
  · rw [quad_low h]; positivity
  rw [quad_high h];nlinarith
lemma quad_le {A z : ℝ} (hz : 0 ≤ z) : quad A z ≤ 2*A*z := by
  rcases le_total z A with h|h
  · rw [quad_low h];nlinarith
  rw [quad_high h];nlinarith
lemma quad_tangent (A z w : ℝ) : quad A z + 2 * min z A * (w-z) ≤ quad A w := by
  rcases le_total z A with h|h <;> rcases le_total w A with g|g
  · rw [quad_low h,quad_low g,min_eq_left h]; nlinarith [sq_nonneg (w-z)]
  · rw [quad_low h,quad_high g,min_eq_left h]
    nlinarith [sq_nonneg (A-z), mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr g)]
  · rw [quad_high h,quad_low g,min_eq_right h]; nlinarith [sq_nonneg (w-A)]
  rw [quad_high h,quad_high g,min_eq_right h]; linarith

variable (H : Sys)
def gap (A : ℝ) (f : H.Move → ℝ) :=
  H.av (fun a => quad A (f a)) - quad A (H.av f)
lemma gap_nn (A : ℝ) (f : H.Move → ℝ) : 0 ≤ H.gap A f := by
  have h := H.av_mono fun a => quad_tangent A (H.av f) (f a)
  rw [H.av_add, H.av_const, H.av_mul, H.av_sub, H.av_const] at h
  unfold gap; linarith
lemma gap_eq {A : ℝ} (f : H.Move → ℝ) (h : ∀ a, f a ≤ A) :
    H.gap A f = H.av (fun a => (f a - H.av f)^2) := by
  have hx : (fun a => quad A (f a)) = (fun a => (f a)^2) := funext fun a => quad_low (h a)
  have hy (a : H.Move) : (f a - H.av f)^2 =
      (f a)^2 - (2*H.av f)*f a + (H.av f)^2 := by ring
  unfold gap
  rw [hx,quad_low (H.av_le _ h)]
  conv_rhs => arg 2; ext a; rw [hy]
  rw [H.av_add,H.av_sub,H.av_mul,H.av_const];ring

lemma av_none {f : H.Move → ℝ} (h : ∀ a, 0 ≤ f a) : f none ≤ 2*H.av f := by
  have g := sum_nonneg (s := (univ : H.Fam)) fun x _ => h (some x)
  have t := div_nonneg g (show 0 ≤ 2*(H.n:ℝ) by positivity)
  unfold av; linarith
lemma av_diff {A : ℝ} (f : H.Move → ℝ) (hf : ∀ a, f a ≤ A) :
    H.av (fun a => (f none - f a)^2) ≤ 3*H.gap A f := by
  have h : (f none-H.av f)^2 ≤ 2*H.gap A f := by
    rw [H.gap_eq f hf]
    exact H.av_none (f := fun a => (f a-H.av f)^2) fun _ => sq_nonneg _
  have he (a : H.Move) : (f none-f a)^2 =
      (f a-H.av f)^2 - (2*(f none-H.av f))*(f a-H.av f) + (f none-H.av f)^2 := by ring
  conv_lhs => arg 2;ext a;rw [he]
  rw [H.av_add,H.av_sub,H.av_mul,H.av_sub,H.av_const,H.av_const,← H.gap_eq f hf]
  linarith

/-- Absolute increments of coordinates which are all maximal at the null probe. -/
lemma mono_gap (v : H.V) (w : H.Move → H.Vec) {A : ℝ}
    (h : ∀ a i, w a i ≤ w none i) (hu : ∀ a, H.load v (w a) ≤ A) :
    H.av (fun a => (∑ i ∈ H.nb v, |w a i-H.av (fun b => w b i)|)^2)
      ≤ 16 * H.gap A (fun a => H.load v (w a)) := by
  let f := fun a => H.load v (w a)
  have h1 (a : H.Move) :
      (∑ i ∈ H.nb v, |w a i-H.av (fun b => w b i)|) ≤ (f none-f a)+(f none-H.av f) := by
    have hf : H.av f = ∑ i ∈ H.nb v, H.av (fun b => w b i) := H.av_sum _ w
    rw [hf]
    simp only [f,load,←sum_sub_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hd : H.av (fun b => w b i) ≤ w none i := H.av_le _ fun b => h b i
    exact abs_le.mpr ⟨by linarith [h a i], by linarith [h a i]⟩
  have h2 (a : H.Move) :
      (∑ i ∈ H.nb v, |w a i-H.av (fun b => w b i)|)^2 ≤
        2*(f none-f a)^2 + 2*(f none-H.av f)^2 := by
    refine (pow_le_pow_left₀ (sum_nonneg fun i _ => abs_nonneg _) (h1 a) 2).trans ?_
    nlinarith [sq_nonneg ((f none-f a)-(f none-H.av f))]
  have he : (f none-H.av f)^2 ≤ 2*H.gap A f := by
    rw [H.gap_eq f hu]
    exact H.av_none (f := fun a => (f a-H.av f)^2) fun _ => sq_nonneg _
  refine (H.av_mono h2).trans ?_
  rw [H.av_add,H.av_mul,H.av_const]
  change _ ≤ 16 * H.gap A f
  linarith [H.av_diff f hu,H.gap_nn A f]
end SparseCover.Sys
end

/-! ## Pair overlaps and raw degree variance -/

noncomputable section
open Finset
namespace SparseCover.Sys
variable (H : Sys)

def corr (v : H.V) (w : H.Vec) : ℝ :=
  ∑ i ∈ H.nb v, ∑ j ∈ H.nb v, H.ov i j * w i * w j
lemma corr_nn (v : H.V) (w : H.Vec) (hw : ∀ i, 0 ≤ w i) : 0 ≤ H.corr v w :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (mul_nonneg (H.ov_nn _ _) (hw i)) (hw j)
lemma pair_sum (f : H.V → H.V → ℝ) :
    ∑ v, ∑ i ∈ H.nb v, ∑ j ∈ H.nb v, f i j =
    ∑ i, ∑ j, (H.k:ℝ) * H.ov i j * f i j := by
  rw [H.edge_sum (fun v i => ∑ j ∈ H.nb v, f i j)]
  refine sum_congr rfl fun i _ => ?_
  simp only [nb,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter, show (H.edge i).filter (· ∈ H.edge j) = H.edge i ∩ H.edge j by ext; simp]
  simp only [sum_const,nsmul_eq_mul,ov,mul_div_cancel₀ _ H.kpos.ne']
lemma corr_sum (v : H.V) (w : H.Vec) :
    (H.k:ℝ) * H.corr v w =
      ∑ x, (∑ i ∈ H.nb v, if x ∈ H.edge i then w i else 0)^2 := by
  simp only [corr, sq, mul_sum, sum_mul]
  rw [sum_comm (s := (univ : H.Fam))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have h (x : H.V) :
      (if x ∈ H.edge j then w j else 0) * (if x ∈ H.edge i then w i else 0) =
      if x ∈ H.edge i ∩ H.edge j then w i * w j else 0 := by
    by_cases hi : x ∈ H.edge i <;> by_cases hj : x ∈ H.edge j <;> simp [hi,hj,mul_comm]
  simp only [h]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simp [ov,← mul_assoc,mul_div_cancel₀ _ H.kpos.ne']
lemma corr_control (v : H.V) (r : ℕ) (S : H.Fam) {A : ℝ}
    (hA : 2 * H.raw (r+1) S v ≤ A) (w : H.Vec)
    (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, w i ≤ H.p ^ (r+1) * H.ind i S) :
    H.corr v w ≤ 6 * H.m * H.gap A (fun a => H.raw r (H.hit S a) v) := by
  let f := fun a => H.raw r (H.hit S a) v
  have hf (a : H.Move) : f a ≤ A := (H.raw_step _ _ _ a).trans hA
  have h (x : H.V) :
      (∑ i ∈ H.nb v, if x ∈ H.edge i then w i else 0) ≤ f none - f (some x) := by
    simp only [f,raw, hit, deg_eq, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases h : x ∈ H.edge i
    · rw [if_pos h]
      refine (hb i).trans ?_
      by_cases hi : i ∈ S
      · simpa [ind,h,hi] using (pow_le_pow_of_le_one H.ppos.le H.p_le (Nat.le_succ r))
      simp [ind,h,hi]
    simp [h]
  have le1 : H.k * H.corr v w ≤ ∑ x, (f none-f (some x))^2 := by
    rw [H.corr_sum]
    exact sum_le_sum fun x _ => pow_le_pow_left₀
      (sum_nonneg fun i _ => by split <;> simp [hw]) (h x) _
  have le2 := H.av_diff f hf
  rw [av,sub_self,zero_pow (by decide : 2 ≠ 0),zero_div,zero_add,
    div_le_iff₀ (by have := H.npos; positivity)] at le2
  apply le_of_mul_le_mul_left _ H.kpos
  refine (le1.trans le2).trans_eq ?_
  change _ = (H.k:ℝ) * (6 * H.m * H.gap A f)
  rw [← H.km]
  ring
end SparseCover.Sys
end

/-! ## The inequalities needed of the star polynomial -/

noncomputable section
open Finset
namespace SparseCover.Sys
variable (H : Sys)
/-- Pair contribution to the second-order error on the thin pairs. -/
def cross (δ : ℝ) (v : H.V) (g : H.Vec) : ℝ :=
  ∑ i ∈ H.nb v, ∑ j ∈ H.nb v, if H.ov i j ≤ δ then |g i| * |g j| else 0
/-- Bounds for the weighted count of ordered stars. -/
structure Poly (T : ℕ) (L C δ : ℝ) where
  val : H.V → H.Vec → ℝ
  line : H.V → H.Vec → H.Vec → ℝ
  nn : ∀ v w, (∀ i, 0 ≤ w i) → 0 ≤ val v w
  upper : ∀ v w, (∀ i, 0 ≤ w i) → H.load v w ≤ L → val v w ≤ C
  power : ∀ v w, (∀ i, 0 ≤ w i) → H.load v w ≤ L →
    (H.load v w)^T ≤ val v w + C/δ * H.corr v w
  many : ∀ v w, (∀ i, 0 ≤ w i) → 0 < val v w →
    T ≤ ((H.nb v).filter (fun i => 0 < w i)).card
  lip : ∀ v w z, (∀ i, 0 ≤ w i) → (∀ i, 0 ≤ z i) → H.load v w ≤ L → H.load v z ≤ L →
    val v w ≤ val v z + C * H.load v (fun i => |w i - z i|)
  bound : ∀ v w g, (∀ i, 0 ≤ w i) → H.load v w ≤ L →
    |line v w g| ≤ C * H.load v (fun i => |g i|)
  mean : ∀ (v : H.V) (w : H.Vec) (g : H.Move → H.Vec),
    (∀ i, H.av (fun a => g a i) = 0) → H.av (fun a => line v w (g a)) = 0
  taylor : ∀ v w z, (∀ i, 0 ≤ w i) → (∀ i, 0 ≤ z i) → H.load v w ≤ L → H.load v z ≤ L →
    val v w + line v w (fun i => z i - w i) ≤ val v z + C * H.cross δ v (fun i => z i - w i)
end SparseCover.Sys
end

/-! ## Construction of the weighted star polynomial -/

noncomputable section
open Finset
namespace SparseCover.Sys
namespace PolyProof

variable {H : Sys} {δ L : ℝ}

/-- After choosing i all remaining indices must be thin with i. -/
def thin (δ : ℝ) (B : H.Fam) (i : H.V) : H.Fam :=
  B.filter fun j => H.ov i j ≤ δ

lemma thin_sub (δ : ℝ) (B : H.Fam) (i : H.V) : thin δ B i ⊆ B :=
  filter_subset _ _

def phi (δ : ℝ) : ℕ → H.Fam → H.Vec → ℝ
  | 0, _, _ => 1
  | t+1, B, w => ∑ i ∈ B, w i * phi δ t (thin δ B i) w

def lin (δ : ℝ) : ℕ → H.Fam → H.Vec → H.Vec → ℝ
  | 0, _, _, _ => 0
  | t+1, B, w, g => ∑ i ∈ B,
      (g i * phi δ t (thin δ B i) w + w i * lin δ t (thin δ B i) w g)

lemma lin_mean (δ : ℝ) (t : ℕ) (B : H.Fam) (w : H.Vec) (g : H.Move → H.Vec)
    (hg : ∀ i, H.av (fun a => g a i) = 0) :
    H.av (fun a => lin δ t B w (g a)) = 0 := by
  induction t generalizing B with
  | zero => simp [lin]
  | succ t ih =>
    simp only [lin, av_sum, av_add, av_mul', av_mul, hg, ih, zero_mul, mul_zero, add_zero, sum_const_zero]

lemma nn (δ : ℝ) (t : ℕ) (B : H.Fam) (w : H.Vec) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ phi δ t B w := by
  induction t generalizing B with
  | zero => simp [phi]
  | succ t ih =>
    rw [phi]
    exact sum_nonneg fun i _ => mul_nonneg (hw i) (ih _)

lemma many (hd : δ < 1) (t : ℕ) (B : H.Fam) (w : H.Vec) (hw : ∀ i, 0 ≤ w i)
    (hp : 0 < phi δ t B w) : t ≤ (B.filter fun i => 0 < w i).card := by
  induction t generalizing B with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rw [phi] at hp
    have hpos : ∃ i ∈ B, 0 < w i * phi δ t (thin δ B i) w := by
      by_contra! h
      exact hp.not_ge (sum_nonpos h)
    obtain ⟨i,hi,h⟩ := hpos
    have hiw := pos_of_mul_pos_left h (nn δ t (thin δ B i) w hw)
    have hit := ih _ (pos_of_mul_pos_right h (hw i))
    have hs : ((thin δ B i).filter fun j => 0 < w j) ⊂ (B.filter fun j => 0 < w j) := by
      refine ⟨filter_subset_filter _ (thin_sub _ _ _), fun hsub => ?_⟩
      have hii := (mem_filter.mp (mem_filter.mp (hsub (mem_filter.mpr ⟨hi,hiw⟩))).1).2
      exact hd.not_ge (by simpa using hii)
    exact Nat.succ_le_of_lt (hit.trans_lt (card_lt_card hs))

lemma sub_sum {B S : H.Fam} (h : B ⊆ S) {w : H.Vec} (hw : ∀ i, 0 ≤ w i) :
    ∑ i ∈ B, w i ≤ ∑ i ∈ S, w i :=
  sum_le_sum_of_subset_of_nonneg h fun i _ _ => hw i

lemma upper (δ : ℝ) (hL : 1 ≤ L) (t : ℕ) (B : H.Fam) (w : H.Vec)
    (hw : ∀ i, 0 ≤ w i) (hl : ∑ i ∈ B, w i ≤ L) : phi δ t B w ≤ (1+L)^t := by
  have h0 : 0 ≤ L := zero_le_one.trans hL
  induction t generalizing B with
  | zero => simp [phi]
  | succ t ih =>
    rw [phi, pow_succ']
    calc
      _ ≤ ∑ i ∈ B, w i * (1+L)^t := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (ih _ ((sub_sum (thin_sub _ _ _) hw).trans hl)) (hw i)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hl.trans (le_add_of_nonneg_left zero_le_one)) (by positivity)

def size (B : H.Fam) (g : H.Vec) := ∑ i ∈ B, |g i|

lemma size_nn (B : H.Fam) (g : H.Vec) : 0 ≤ size B g :=
  sum_nonneg fun _ _ => abs_nonneg _

lemma size_sub {B S : H.Fam} (h : B ⊆ S) (g : H.Vec) : size B g ≤ size S g :=
  sub_sum h fun _ => abs_nonneg _

/-- At each step one cost is summed directly, and the recursive cost is
weighted by at most the whole load. -/
lemma step (hL : 1 ≤ L) (t : ℕ) (B : H.Fam) (w : H.Vec)
    (hl : ∑ i ∈ B, w i ≤ L) {D : ℝ} (hD : 0 ≤ D)
    {d e : H.Vec} (hd : ∑ i ∈ B, d i ≤ D)
    (he : ∀ i ∈ B, e i ≤ d i * (1+L)^t + w i * ((1+L)^t * D)) :
    ∑ i ∈ B, e i ≤ (1+L)^(t+1) * D := by
  have h0 : 0 ≤ L := zero_le_one.trans hL
  refine (sum_le_sum he).trans ?_
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, pow_succ']
  calc
    _ ≤ D * (1+L)^t + L * ((1+L)^t * D) :=
      add_le_add (mul_le_mul_of_nonneg_right hd (by positivity))
        (mul_le_mul_of_nonneg_right hl (by positivity))
    _ = _ := by ring

lemma abs_product (δ : ℝ) (hL : 1 ≤ L) (t : ℕ) (B : H.Fam) (w : H.Vec)
    (hw : ∀ i, 0 ≤ w i) (hl : ∑ i ∈ B, w i ≤ L) (x : ℝ) :
    |x * phi δ t B w| ≤ |x| * (1+L)^t := by
  rw [abs_mul, abs_of_nonneg (nn δ t B w hw)]
  exact mul_le_mul_of_nonneg_left (upper δ hL t B w hw hl) (abs_nonneg _)

lemma bound (δ : ℝ) (hL : 1 ≤ L) (t : ℕ) (B : H.Fam) (w g : H.Vec)
    (hw : ∀ i, 0 ≤ w i) (hl : ∑ i ∈ B, w i ≤ L) :
    |lin δ t B w g| ≤ (1+L)^t * size B g := by
  have h0 : 0 ≤ L := zero_le_one.trans hL
  induction t generalizing B with
  | zero => simpa [lin] using size_nn B g
  | succ t ih =>
    rw [lin]
    refine (abs_sum_le_sum_abs _ _).trans (step hL t B w hl (size_nn B g)
      (d := fun i => |g i|) le_rfl ?_)
    intro i _
    have hb := (sub_sum (thin_sub δ B i) hw).trans hl
    refine (abs_add_le _ _).trans (add_le_add (abs_product δ hL t _ w hw hb (g i)) ?_)
    rw [abs_mul, abs_of_nonneg (hw i)]
    exact mul_le_mul_of_nonneg_left ((ih _ hb).trans
      (mul_le_mul_of_nonneg_left (size_sub (thin_sub _ _ _) g) (by positivity))) (hw i)

lemma lip (δ : ℝ) (hL : 1 ≤ L) (t : ℕ) (B : H.Fam) (w z : H.Vec)
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 ≤ z i)
    (hl : ∑ i ∈ B, w i ≤ L) (hm : ∑ i ∈ B, z i ≤ L) :
    |phi δ t B w - phi δ t B z| ≤ (1+L)^t * size B (fun i => w i - z i) := by
  have h0 : 0 ≤ L := zero_le_one.trans hL
  induction t generalizing B with
  | zero => simpa [phi] using size_nn B (fun i => w i - z i)
  | succ t ih =>
    rw [phi, phi, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (step hL t B w hl (size_nn _ _)
      (d := fun i => |w i - z i|) le_rfl ?_)
    intro i _
    have hb := (sub_sum (thin_sub δ B i) hw).trans hl
    have hc := (sub_sum (thin_sub δ B i) hz).trans hm
    rw [show w i * phi δ t (thin δ B i) w - z i * phi δ t (thin δ B i) z =
      (w i - z i) * phi δ t (thin δ B i) z +
      w i * (phi δ t (thin δ B i) w - phi δ t (thin δ B i) z) by ring]
    refine (abs_add_le _ _).trans (add_le_add (abs_product δ hL t _ z hz hc _) ?_)
    rw [abs_mul, abs_of_nonneg (hw i)]
    exact mul_le_mul_of_nonneg_left ((ih _ hb hc).trans
      (mul_le_mul_of_nonneg_left (size_sub (thin_sub _ _ _) _) (by positivity))) (hw i)

lemma cross_le (δ : ℝ) (v : H.V) (g : H.Vec) (B : H.Fam) (hb : B ⊆ H.nb v) :
    ∑ i ∈ B, |g i| * size (thin δ B i) g ≤ H.cross δ v g := by
  calc
    _ ≤ ∑ i ∈ B, |g i| * size (thin δ (H.nb v) i) g :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (size_sub (filter_subset_filter _ hb) g) (abs_nonneg _)
    _ ≤ ∑ i ∈ H.nb v, |g i| * size (thin δ (H.nb v) i) g :=
      sub_sum hb fun i => mul_nonneg (abs_nonneg _) (size_nn _ _)
    _ = _ := by simp only [size, thin, mul_sum, sum_filter, mul_ite, mul_zero, cross]

lemma taylor_term {x y a b l c d r : ℝ} (hx : 0 ≤ x)
    (h : a + l ≤ b + c * r) (hd : |b-a| ≤ c * d) :
    x*a + ((y-x)*a + x*l) - y*b ≤ |y-x| * d * c + x * (c*r) := by
  have hu := (le_abs_self ((y-x)*(a-b)))
  rw [abs_mul, abs_sub_comm a b] at hu
  linarith only [hu.trans (mul_le_mul_of_nonneg_left hd (abs_nonneg _)),
    mul_le_mul_of_nonneg_left h hx]

lemma taylor (δ : ℝ) (hL : 1 ≤ L) (t : ℕ) (v : H.V) (B : H.Fam) (hb : B ⊆ H.nb v)
    (w z : H.Vec) (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 ≤ z i)
    (hl : ∑ i ∈ B, w i ≤ L) (hm : ∑ i ∈ B, z i ≤ L) :
    phi δ t B w + lin δ t B w (fun i => z i - w i) ≤
      phi δ t B z + (1+L)^t * H.cross δ v (fun i => z i - w i) := by
  let g : H.Vec := fun i => z i - w i
  have h0 : 0 ≤ H.cross δ v g :=
    (sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (size_nn _ _)).trans
      (cross_le δ v g B hb)
  induction t generalizing B with
  | zero => simpa [phi, lin, g] using h0
  | succ t ih =>
    rw [phi, lin, phi, ← sum_add_distrib, add_comm (∑ i ∈ B, z i * _), ← sub_le_iff_le_add,
      ← sum_sub_distrib]
    apply step hL t B w hl h0 (cross_le δ v g B hb)
    intro i _
    have hs := thin_sub δ B i
    have hc := (sub_sum hs hw).trans hl
    have hd := (sub_sum hs hz).trans hm
    exact taylor_term (hw i) (ih _ (hs.trans hb) hc hd)
      (lip δ hL t _ z w hz hw hd hc)

/-- When i is chosen, the newly excluded mass is controlled by row i
of the overlap sum. -/
lemma row (δ : ℝ) (v : H.V) (w : H.Vec) (hw : ∀ i, 0 ≤ w i)
    (B : H.Fam) (hb : B ⊆ H.nb v) (i : H.V) :
    w i * (δ * ((∑ j ∈ B, w j) - ∑ j ∈ thin δ B i, w j)) ≤
      ∑ j ∈ H.nb v, H.ov i j * w i * w j := by
  refine le_trans ?_ (sub_sum hb (w := fun j => H.ov i j * w i * w j)
    fun j => mul_nonneg (mul_nonneg (H.ov_nn _ _) (hw i)) (hw j))
  simp only [thin, sum_filter, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun j _ => ?_
  split
  · simp only [sub_self, mul_zero]
    exact mul_nonneg (mul_nonneg (H.ov_nn _ _) (hw i)) (hw j)
  · rename_i h
    rw [sub_zero, ← mul_assoc, mul_comm (w i)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_of_not_ge h) (hw i)) (hw j)

lemma power_term {M b s r x δ c u a : ℝ} (hx : 0 ≤ x)
    (hh : δ * (u - a) ≤ c * (δ * (M - s) + r)) :
    x * (δ * (u - a)) ≤ x * (δ * (b - s)) * c + x * (c * (δ * (M - b) + r)) := by
  exact (mul_le_mul_of_nonneg_left hh hx).trans_eq (by ring)

/-- Charge the missing mass of B as well as all overlaps in the original
neighborhood. This keeps the comparison power unchanged in recursive calls. -/
lemma power_aux (hd : 0 < δ) (hL : 1 ≤ L) (t : ℕ) (v : H.V) (w : H.Vec)
    (hw : ∀ i, 0 ≤ w i) (hl : H.load v w ≤ L) (B : H.Fam) (hb : B ⊆ H.nb v) :
    δ * (H.load v w ^ t - phi δ t B w) ≤
      (1+L)^t * (δ * (H.load v w - ∑ i ∈ B, w i) + H.corr v w) := by
  have h0 : 0 ≤ L := zero_le_one.trans hL
  have hM : 0 ≤ H.load v w := sum_nonneg fun i _ => hw i
  have hr := H.corr_nn v w hw
  induction t generalizing B with
  | zero =>
    simp only [pow_zero, phi, sub_self, mul_zero, one_mul]
    exact add_nonneg (mul_nonneg hd.le (sub_nonneg.mpr (sub_sum hb hw))) hr
  | succ t ih =>
    let M := H.load v w
    let b := ∑ i ∈ B, w i
    let D := δ * (M - b) + H.corr v w
    let C := (1+L)^t
    have hC : 0 ≤ C := by unfold C; positivity
    have hbM : b ≤ M := sub_sum hb hw
    have hmb := mul_nonneg hd.le (sub_nonneg.mpr hbM)
    have hD : 0 ≤ D := add_nonneg hmb hr
    have he (i : H.V) (_ : i ∈ B) :
        w i * (δ * (M^t - phi δ t (thin δ B i) w)) ≤
          (∑ j ∈ H.nb v, H.ov i j * w i * w j) * C + w i * (C * D) := by
      refine (power_term (b := b) (hw i) (ih _ ((thin_sub δ B i).trans hb))).trans ?_
      exact add_le_add_left (mul_le_mul_of_nonneg_right (row δ v w hw B hb i) hC) _
    have hs := sum_le_sum he
    rw [sum_add_distrib, ← sum_mul, ← sum_mul] at hs
    have hc : (∑ i ∈ B, ∑ j ∈ H.nb v, H.ov i j * w i * w j) ≤ H.corr v w :=
      sub_sum hb fun i => sum_nonneg fun j _ => mul_nonneg (mul_nonneg (H.ov_nn _ _) (hw i)) (hw j)
    have hrest := hs.trans (add_le_add (mul_le_mul_of_nonneg_right hc hC)
      (mul_le_mul_of_nonneg_right (hbM.trans hl) (mul_nonneg hC hD)))
    have hpow : M^t ≤ C := pow_le_pow_left₀ hM (hl.trans (le_add_of_nonneg_left zero_le_one)) _
    calc
      _ = δ * (M - b) * M^t +
          ∑ i ∈ B, w i * (δ * (M^t - phi δ t (thin δ B i) w)) := by
        simp only [phi, M, b, pow_succ', mul_sub, mul_left_comm (w _) δ, sum_sub_distrib,
          ← sum_mul, ← mul_sum]
        ring
      _ ≤ δ * (M - b) * C + (H.corr v w * C + L * (C * D)) :=
        add_le_add (mul_le_mul_of_nonneg_left hpow hmb) hrest
      _ = (1+L)^(t+1) * D := by rw [pow_succ']; unfold C D; ring

lemma power (hd : 0 < δ) (hL : 1 ≤ L) (t : ℕ) (v : H.V) (w : H.Vec)
    (hw : ∀ i, 0 ≤ w i) (hl : H.load v w ≤ L) :
    H.load v w ^ t ≤ phi δ t (H.nb v) w + (1+L)^t / δ * H.corr v w := by
  have h := power_aux hd hL t v w hw hl (H.nb v) (Subset.refl _)
  rw [show (∑ i ∈ H.nb v, w i) = H.load v w from rfl, sub_self, mul_zero, zero_add] at h
  rw [add_comm, ← sub_le_iff_le_add, div_mul_eq_mul_div, le_div_iff₀ hd, mul_comm]
  exact h

end PolyProof

theorem make_poly (T : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (H : Sys) (δ : ℝ), 0 < δ → δ < 1 → Nonempty (H.Poly T L C δ) := by
  refine ⟨(1+L)^T, one_le_pow₀ (by linarith), ?_⟩
  intro H δ hd hd'
  exact ⟨{
    val := fun v => PolyProof.phi δ T (H.nb v)
    line := fun v => PolyProof.lin δ T (H.nb v)
    nn := fun v => PolyProof.nn δ T (H.nb v)
    upper := fun v => PolyProof.upper δ hL T (H.nb v)
    power := PolyProof.power hd hL T
    many := fun v => PolyProof.many hd' T (H.nb v)
    lip := fun v w z hw hz hl hm => by
      rw [add_comm, ← sub_le_iff_le_add]
      exact (le_abs_self _).trans (PolyProof.lip δ hL T (H.nb v) w z hw hz hl hm)
    bound := fun v => PolyProof.bound δ hL T (H.nb v)
    mean := fun v => PolyProof.lin_mean δ T (H.nb v)
    taylor := fun v => PolyProof.taylor δ hL T v (H.nb v) (Subset.refl _)
  }⟩

end SparseCover.Sys
end

/-! ## The common energy and its increment -/

noncomputable section
open Finset
namespace SparseCover.Sys
variable {H : Sys} {η ε R K B : ℝ}

lemma qload_le {f : H.Fam → H.Vec}
    (hf : ∀ U i, f U i ≤ if i ∈ U then K else 0)
    (r : ℕ) (S : H.Fam) (v : H.V) :
    H.load v (fun i => H.run r (fun U => f U i) S) ≤ K * H.raw r S v := by
  have h := sum_le_sum (s := H.nb v) fun i _ =>
    H.run_ind_bound r S (i := i) (c := K) (f := fun U => f U i) fun U => hf U i
  rw [← mul_sum,← mul_sum] at h
  rw [raw,H.deg_eq]
  exact h

namespace Rule
variable (W : H.Rule η ε R K)
def Ept (B : ℝ) (r : ℕ) (S : H.Fam) (v : H.V) : ℝ :=
  quad (2*K*B) (H.raw r S v) + quad (2*K*B) (H.load v (W.plusQ r S)) +
    quad (2*K*B) (H.load v (W.minusQ r S))
def energy (B : ℝ) (r : ℕ) (S : H.Fam) : ℝ := ∑ v, W.Ept B r S v
def diss (B : ℝ) (r : ℕ) (S : H.Fam) (v : H.V) : ℝ :=
  H.av (fun a => W.Ept B r (H.hit S a) v) - W.Ept B (r+1) S v
def jump (r : ℕ) (S : H.Fam) (a : H.Move) (i : H.V) : ℝ :=
  W.q r (H.hit S a) i - W.q (r+1) S i
def eBound (K B : ℝ) : ℝ := 4*K*B*(1+2*K)
lemma plus_nn (r : ℕ) (S : H.Fam) (v : H.V) :
    0 ≤ H.load v (W.plusQ r S) := sum_nonneg fun _ _ => H.run_nn r S fun _ => W.p0 _ _
lemma minus_nn (r : ℕ) (S : H.Fam) (v : H.V) :
    0 ≤ H.load v (W.minusQ r S) := sum_nonneg fun _ _ => H.run_nn r S fun _ => W.n0 _ _
lemma energy_nn (hK : 1 ≤ K) (hB : 0 ≤ B) (r : ℕ) (S : H.Fam) :
    0 ≤ W.energy B r S := by
  have h : 0 ≤ 2*K*B := by positivity
  exact sum_nonneg fun v _ => add_nonneg (add_nonneg (quad_nn h (H.raw_nn _ _ _))
    (quad_nn h (W.plus_nn r S v))) (quad_nn h (W.minus_nn r S v))
lemma energy_le (hK : 1 ≤ K) (hB : 0 ≤ B) (r : ℕ) (S : H.Fam) :
    W.energy B r S ≤ eBound K B * H.mass r S := by
  rw [← H.sum_raw, mul_sum]
  have h : 0 ≤ 2*(2*K*B) := by positivity
  refine sum_le_sum fun v _ => ?_
  have hp := (quad_le (A := 2*K*B) (W.plus_nn r S v)).trans
    (mul_le_mul_of_nonneg_left (qload_le W.p1 r S v) h)
  have hn := (quad_le (A := 2*K*B) (W.minus_nn r S v)).trans
    (mul_le_mul_of_nonneg_left (qload_le W.n1 r S v) h)
  have hraw := quad_le (A := 2*K*B) (H.raw_nn r S v)
  refine (add_le_add (add_le_add hraw hp) hn).trans_eq ?_
  unfold eBound; ring

lemma diss_eq (B : ℝ) (r : ℕ) (S : H.Fam) (v : H.V) :
    W.diss B r S v =
      H.gap (2*K*B) (fun a => H.raw r (H.hit S a) v) +
      H.gap (2*K*B) (fun a => H.load v (W.plusQ r (H.hit S a))) +
      H.gap (2*K*B) (fun a => H.load v (W.minusQ r (H.hit S a))) := by
  have hp : H.av (fun a => H.load v (W.plusQ r (H.hit S a))) = H.load v (W.plusQ (r+1) S) :=
    H.av_sum _ (fun a => W.plusQ r (H.hit S a))
  have hn : H.av (fun a => H.load v (W.minusQ r (H.hit S a))) = H.load v (W.minusQ (r+1) S) :=
    H.av_sum _ (fun a => W.minusQ r (H.hit S a))
  simp only [diss,Ept,gap,H.av_add,H.av_raw,hp,hn]
  ring
lemma diss_nn (B : ℝ) (r : ℕ) (S : H.Fam) (v : H.V) : 0 ≤ W.diss B r S v := by
  rw [W.diss_eq]
  exact add_nonneg (add_nonneg (H.gap_nn _ _) (H.gap_nn _ _)) (H.gap_nn _ _)
lemma sum_diss (B : ℝ) (r : ℕ) (S : H.Fam) :
    (∑ v, W.diss B r S v) =
      H.av (fun a => W.energy B r (H.hit S a)) - W.energy B (r+1) S := by
  simp only [diss,energy,sum_sub_distrib,H.av_sum]
lemma energy_up (B : ℝ) (r : ℕ) (S : H.Fam) :
    W.energy B (r+1) S ≤ H.av (fun a => W.energy B r (H.hit S a)) := by
  rw [← sub_nonneg, ← W.sum_diss]
  exact sum_nonneg fun _ _ => W.diss_nn _ _ _ _
lemma corr_diss (he : 0 < η) (hK : 1 ≤ K) (r : ℕ) (S : H.Fam) (v : H.V)
    (hq : H.raw (r+1) S v ≤ B) :
    H.corr v (W.q (r+1) S) ≤ 6 * H.m * W.diss B r S v := by
  have hu : 2 * H.raw (r+1) S v ≤ 2*K*B := by nlinarith [H.raw_nn (r+1) S v]
  refine (H.corr_control v r S hu _ (W.q_nn _ _) (W.q_le he _ _)).trans ?_
  rw [W.diss_eq]
  apply mul_le_mul_of_nonneg_left _ (by have := H.mpos; positivity)
  exact le_trans (le_add_of_nonneg_right (H.gap_nn _ _)) (le_add_of_nonneg_right (H.gap_nn _ _))

lemma cross_diss (hK : 1 ≤ K) (r : ℕ) (S : H.Fam) (v : H.V) (δ : ℝ)
    (hq : H.raw (r+1) S v ≤ B) :
    H.av (fun a => H.cross δ v (W.jump r S a)) ≤ 32 * W.diss B r S v := by
  let p := fun a => W.plusQ r (H.hit S a)
  let n := fun a => W.minusQ r (H.hit S a)
  have hk : 0 ≤ K := by linarith
  have hb (a : H.Move) : K * H.raw r (H.hit S a) v ≤ 2*K*B := by
    have h := (H.raw_step r S v a).trans (mul_le_mul_of_nonneg_left hq (by norm_num))
    linarith [mul_le_mul_of_nonneg_left h hk]
  have hp (a : H.Move) (i : H.V) : p a i ≤ p none i :=
    H.run_mono_set r (H.hit_sub _ _) fun U V h => W.pm V U h i
  have hn (a : H.Move) (i : H.V) : n a i ≤ n none i :=
    H.run_mono_set r (H.hit_sub _ _) fun U V h => W.nm V U h i
  have gp := H.mono_gap v p hp (fun a => (qload_le W.p1 _ _ v).trans (hb a))
  have gn := H.mono_gap v n hn (fun a => (qload_le W.n1 _ _ v).trans (hb a))
  let t := fun (g : H.Move → H.Vec) (a : H.Move) =>
    ∑ i ∈ H.nb v, |g a i - H.av fun b => g b i|
  have hcross (a : H.Move) : H.cross δ v (W.jump r S a) ≤ 2 * (t p a)^2 + 2 * (t n a)^2 := by
    let d := W.jump r S a
    have h₁ : H.cross δ v d ≤ (∑ i ∈ H.nb v, |d i|)^2 := by
      simp only [cross,sq,mul_sum,sum_mul]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      split <;> first | exact le_of_eq (mul_comm _ _) | positivity
    have h₂ : (∑ i ∈ H.nb v, |d i|) ≤ t p a + t n a := by
      unfold t
      rw [←sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have he : d i = (p a i-H.av (fun b => p b i)) - (n a i-H.av (fun b => n b i)) := by
        change W.q _ _ _ - W.q _ _ _ =
          (W.plusQ _ _ _ - W.plusQ (r+1) S i) - (W.minusQ _ _ _ - W.minusQ (r+1) S i)
        rw [W.q_split,W.q_split];ring
      rw [he];exact abs_sub _ _
    refine h₁.trans ((pow_le_pow_left₀ (by positivity) h₂ 2).trans ?_)
    nlinarith [sq_nonneg (t p a-t n a)]
  refine (H.av_mono hcross).trans ?_
  rw [H.av_add,H.av_mul,H.av_mul,W.diss_eq]
  dsimp [t,p,n] at *
  linarith only [gp,gn,H.gap_nn (2*K*B) (fun a => H.raw r (H.hit S a) v)]
end Rule
end SparseCover.Sys
end

/-! ## Penalized star counts and comparison under deletion -/

noncomputable section
open Finset
namespace SparseCover.Sys
def level (R : ℝ) := 2*(R+2)
def fee (R C : ℝ) : ℝ := 4*(level R+2)*C
def tiny (T : ℕ) : ℝ := (1/4:ℝ)^T

lemma level_one {R : ℝ} (hR : 1 ≤ R) : 1 ≤ level R := by unfold level;linarith
lemma fee_lb {R C : ℝ} (hR : 1 ≤ R) (hC : 1 ≤ C) : 2*C*(level R+2) ≤ fee R C := by
  unfold fee; nlinarith [level_one hR]
lemma fee_one {R C : ℝ} (hR : 1 ≤ R) (hC : 1 ≤ C) : C ≤ fee R C := by
  unfold fee; nlinarith [level_one hR]
lemma fee_nn {R C : ℝ} (hR : 1 ≤ R) (hC : 1 ≤ C) : 0 ≤ fee R C :=
  le_trans (by linarith) (fee_one hR hC)
lemma tiny_pos (T : ℕ) : 0 < tiny T := by unfold tiny;positivity
lemma tiny_le (T : ℕ) : tiny T ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
lemma tiny_power {T : ℕ} (ht : 0 < T) {z : ℝ} (hz : 0 ≤ z) : tiny T * (z-1/4) ≤ z^T := by
  cases T with
  | zero => omega
  | succ t =>
    rcases le_total z (1/4) with h|h
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (tiny_pos _).le (by linarith)) (by positivity)
    unfold tiny
    rw [pow_succ z]
    have h1 : (1/4:ℝ)^(t+1) ≤ z^t :=
      le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ t))
        (pow_le_pow_left₀ (by norm_num) h t)
    exact mul_le_mul h1 (by linarith) (by linarith) (by positivity)

variable {H : Sys} {η ε R K B C κ δ : ℝ} {T : ℕ}
namespace Rule
variable (W : H.Rule η ε R K) (P : H.Poly T (level R) C δ)
def pt (κ : ℝ) (r : ℕ) (S : H.Fam) (v : H.V) : ℝ :=
  if H.load v (W.q r S) ≤ level R then
    max (P.val v (W.q r S) - fee R C * W.D r S v - κ * H.raw r S v) 0 else 0
def pot (κ : ℝ) (r : ℕ) (S : H.Fam) : ℝ := ∑ v, W.pt P κ r S v
lemma pt_nn (κ : ℝ) (r : ℕ) (S : H.Fam) (v : H.V) : 0 ≤ W.pt P κ r S v := by
  unfold pt;split
  · exact le_max_right _ _
  exact le_rfl
lemma pt_low (κ : ℝ) (r : ℕ) (S : H.Fam) (v : H.V)
    (h : H.load v (W.q r S) ≤ level R) :
    P.val v (W.q r S) ≤ W.pt P κ r S v + fee R C * W.D r S v + κ * H.raw r S v := by
  rw [pt, if_pos h]; linarith [le_max_left
    (P.val v (W.q r S) - fee R C * W.D r S v - κ * H.raw r S v) (0:ℝ)]
lemma pt_upper (hR : 1 ≤ R) (hC : 1 ≤ C) (hk : 0 ≤ κ)
    (r : ℕ) (S : H.Fam) (v : H.V) :
    W.pt P κ r S v ≤ P.val v (W.q r S) := by
  have h := P.nn v _ (W.q_nn r S)
  rw [pt];split
  · exact max_le (by linarith [mul_nonneg (fee_nn hR hC) (W.D_nn r S v), mul_nonneg hk (H.raw_nn r S v)]) h
  exact h
lemma pt_raw (hR : 1 ≤ R) (hC : 1 ≤ C) (hk : 0 ≤ κ) (hb : C ≤ κ*B)
    (r : ℕ) (S : H.Fam) (v : H.V) (h : B < H.raw r S v) : W.pt P κ r S v = 0 := by
  rw [pt];split
  next hl =>
    exact max_eq_right (by linarith [P.upper v _ (W.q_nn r S) hl, mul_nonneg (fee_nn hR hC) (W.D_nn r S v), mul_le_mul_of_nonneg_left h.le hk])
  rfl
lemma pay_high (he : 0 < η) (hR : 1 ≤ R) (hC : 1 ≤ C)
    (r : ℕ) (S : H.Fam) (v : H.V) (h : ¬ H.load v (W.q r S) ≤ level R) :
    C + C * (H.load v (W.q r S) + level R) ≤ fee R C * W.D r S v := by
  have hl := level_one hR
  have hx := W.load_D he r S v
  have h1 : 1 ≤ W.D r S v := by unfold level at h; linarith
  have h2 : H.load v (W.q r S) ≤ 2*W.D r S v := by unfold level at h;linarith
  have h3 : (level R+2) * W.D r S v ≥ (level R+2) * 1 := by gcongr
  have hc : 0 ≤ C := by linarith
  have h4 : 1+(H.load v (W.q r S) + level R) ≤ 4*(level R+2)*W.D r S v := by
    nlinarith
  unfold fee;linarith [mul_le_mul_of_nonneg_left h4 hc]

lemma pt_zero (hR : 1 ≤ R) (hC : 1 ≤ C) (hk : 0 ≤ κ)
    (hT : level R ≤ η/2 * T) (S : H.Fam) (v : H.V) : W.pt P κ 0 S v = 0 := by
  rw [pt];split
  next hl =>
    apply max_eq_right
    have hraw := mul_nonneg hk (H.raw_nn 0 S v)
    by_cases h : 0 < P.val v (W.q 0 S)
    · let F := (H.nb v).filter (fun i => 0 < W.q 0 S i)
      have hm : T ≤ F.card := P.many v _ (W.q_nn 0 S) h
      have hs : (F.card:ℝ) * (η/2) ≤ H.load v (W.u S) := by
        have hf : (F.card:ℝ)*(η/2) = ∑ _i ∈ F, η/2 := by simp
        rw [hf]
        refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show F ⊆ H.nb v from filter_subset _ _)
          (fun i _ _ => W.u0 S i))
        apply sum_le_sum
        intro i hi
        have hw : 0 < W.w S i := (mem_filter.mp hi).2
        rw [W.weight,lt_max_iff] at hw; rcases hw with he|he <;> linarith
      have hη : 0 < η/2 := pos_of_mul_pos_left
        (show 0 < η/2*(T:ℝ) from lt_of_lt_of_le (by linarith [level_one hR]) hT)
        (by positivity)
      have hh : level R ≤ H.load v (W.u S) :=
        hT.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast hm) hη.le).trans
          ((mul_comm _ _).le.trans hs))
      have hg : 1 ≤ W.D 0 S v := by
        change 1 ≤ max (H.load v (W.u S) - (R+1)) 0
        unfold level at hh
        exact le_trans (by linarith) (le_max_left _ _)
      linarith [P.upper v _ (W.q_nn 0 S) hl,fee_one hR hC,
        mul_le_mul_of_nonneg_left hg (fee_nn hR hC)]
    linarith [mul_nonneg (fee_nn hR hC) (W.D_nn 0 S v)]
  rfl

lemma pot_zero (hR : 1 ≤ R) (hC : 1 ≤ C) (hk : 0 ≤ κ)
    (hT : level R ≤ η/2 * T) (S : H.Fam) : W.pot P κ 0 S = 0 :=
  sum_eq_zero fun v _ => W.pt_zero P hR hC hk hT S v

lemma pt_transfer (he : 0 < η) (hR : 1 ≤ R) (hC : 1 ≤ C) (hk : 0 ≤ κ)
    (r : ℕ) {S U : H.Fam} (h : U ⊆ S) (v : H.V) :
    W.pt P κ r S v ≤ W.pt P κ r U v +
      C * H.load v (fun i => |W.q r S i - W.q r U i|) + fee R C * W.D r U v := by
  have z := W.pt_nn P κ r U v
  have hf := mul_nonneg (fee_nn hR hC) (W.D_nn r U v)
  have hd : 0 ≤ H.load v (fun i => |W.q r S i - W.q r U i|) := sum_nonneg fun _ _ => abs_nonneg _
  have hz := mul_nonneg (show 0 ≤ C by linarith) hd
  have hl : 0 ≤ H.load v (W.q r U) := sum_nonneg fun _ _ => W.q_nn _ _ _
  have hn := mul_nonneg (fee_nn hR hC) (W.D_nn r S v)
  rw [pt];split
  next hs =>
    refine max_le ?_ (by linarith)
    by_cases hu : H.load v (W.q r U) ≤ level R
    · have hp := P.lip v _ _ (W.q_nn r S) (W.q_nn r U) hs hu
      linarith only [hp, W.pt_low P κ r U v hu, hn, mul_le_mul_of_nonneg_left (H.raw_mono r h v) hk]
    have hpay := W.pay_high he hR hC r U v hu
    have hz' := mul_nonneg (show 0 ≤ C by linarith) (add_nonneg hl (show 0 ≤ level R by linarith [level_one hR]))
    linarith [P.upper v _ (W.q_nn r S) hs, mul_nonneg hk (H.raw_nn r S v)]
  linarith

lemma transfer (he : 0 < η) (hR : 1 ≤ R) (hC : 1 ≤ C) (hk : 0 ≤ κ) (hε : 0 ≤ ε)
    (r : ℕ) {S U : H.Fam} (h : U ⊆ S) :
    W.pot P κ r S ≤ W.pot P κ r U + C * K * (H.mass r S - H.mass r U)
      + fee R C * ε * H.mass r S := by
  have hz := sum_le_sum (s := (univ : H.Fam)) fun v _ => W.pt_transfer P he hR hC hk r h v
  simp only [sum_add_distrib,←mul_sum,H.sum_load] at hz
  unfold pot
  refine hz.trans (add_le_add (add_le_add le_rfl ?_) ?_)
  · rw [mul_assoc C K];exact mul_le_mul_of_nonneg_left (W.q_lip r h) (by linarith)
  rw [mul_assoc (fee R C)]
  exact mul_le_mul_of_nonneg_left ((W.sum_D r U).trans
    (mul_le_mul_of_nonneg_left (H.mass_mono r h) hε)) (fee_nn hR hC)
end Rule
end SparseCover.Sys
end

/-! ## The two drift inequalities and the bounded-degree estimate -/

noncomputable section
open Finset
namespace SparseCover.Sys

lemma cross_nn (H : Sys) (δ : ℝ) (v : H.V) (g : H.Vec) : 0 ≤ H.cross δ v g :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => by split <;> positivity
lemma cross_sum (H : Sys) (δ : ℝ) (hd : 0 ≤ δ) (g : H.Vec) :
    (∑ v, H.cross δ v g) ≤ δ * H.k * (∑ i, |g i|)^2 := by
  rw [show (∑ v, H.cross δ v g) = _ from
    H.pair_sum (fun i j => if H.ov i j ≤ δ then |g i| * |g j| else 0)]
  simp only [sq, mul_sum, sum_mul]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split
  next h =>
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h H.kpos.le) (by positivity : 0 ≤ |g i| * |g j|)) ?_
    exact le_of_eq (by ring)
  rw [mul_zero]; positivity

namespace Rule
variable {H : Sys} {η ε R K B C κ δ : ℝ} {T : ℕ}
variable (W : H.Rule η ε R K) (P : H.Poly T (level R) C δ)
lemma qload_nn (r : ℕ) (S : H.Fam) (v : H.V) : 0 ≤ H.load v (W.q r S) :=
  sum_nonneg fun _ _ => W.q_nn _ _ _
lemma tangent (he : 0 < η) (hR : 1 ≤ R) (hC : 1 ≤ C) (hk : 0 ≤ κ)
    (r : ℕ) (S : H.Fam) (v : H.V) (hl : H.load v (W.q (r+1) S) ≤ level R) (a : H.Move) :
    P.val v (W.q (r+1) S) + P.line v (W.q (r+1) S) (W.jump r S a) ≤
      W.pt P κ r (H.hit S a) v + fee R C * W.D r (H.hit S a) v +
        κ * H.raw r (H.hit S a) v + C * H.cross δ v (W.jump r S a) := by
  by_cases h : H.load v (W.q r (H.hit S a)) ≤ level R
  · exact (P.taylor v _ _ (W.q_nn _ _) (W.q_nn _ _) hl h).trans
      (add_le_add_left (W.pt_low P κ r (H.hit S a) v h) _)
  have hc : 0 ≤ C := by linarith
  have hz : H.load v (fun i => |W.jump r S a i|) ≤ H.load v (W.q r (H.hit S a)) + level R := by
    refine le_trans ?_ (add_le_add le_rfl hl)
    unfold load
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    exact (abs_sub _ _).trans_eq (congrArg₂ (· + ·) (abs_of_nonneg (W.q_nn _ _ _))
      (abs_of_nonneg (W.q_nn _ _ _)))
  have hg := (le_abs_self _).trans ((P.bound v _ (W.jump r S a) (W.q_nn _ _) hl).trans
    (mul_le_mul_of_nonneg_left hz hc))
  refine (add_le_add (P.upper v _ (W.q_nn _ _) hl) hg).trans ?_
  linarith only [W.pay_high he hR hC r (H.hit S a) v h, W.pt_nn P κ r (H.hit S a) v,
    mul_nonneg hk (H.raw_nn r (H.hit S a) v), mul_nonneg hc (H.cross_nn δ v (W.jump r S a))]

lemma local_drift (he : 0 < η) (hR : 1 ≤ R) (hC : 1 ≤ C) (hk : 0 ≤ κ)
    (r : ℕ) (S : H.Fam) (v : H.V) :
    W.pt P κ (r+1) S v ≤
      H.av (fun a => W.pt P κ r (H.hit S a) v) +
        C * H.av (fun a => H.cross δ v (W.jump r S a)) := by
  have ha := H.av_nn (f := fun a => W.pt P κ r (H.hit S a) v) fun _ => W.pt_nn _ _ _ _ _
  have hh := H.av_nn (f := fun a => H.cross δ v (W.jump r S a)) fun _ => H.cross_nn _ _ _
  have hz := add_nonneg ha (mul_nonneg (show 0 ≤ C by linarith) hh)
  rw [pt];split
  next h =>
    apply max_le _ hz
    have hm : H.av (fun a => P.line v (W.q (r+1) S) (W.jump r S a)) = 0 := by
      apply P.mean
      intro i
      simp only [jump,H.av_sub,H.av_const,W.av_q,sub_self]
    have h₁ := H.av_mono (W.tangent P he hR hC hk r S v h)
    rw [H.av_add,H.av_const,hm,add_zero,H.av_add,H.av_add,H.av_add,
      H.av_mul,W.av_D,H.av_mul,H.av_raw,H.av_mul] at h₁
    linarith only [h₁]
  exact hz

lemma pot_drift (he : 0 < η) (hR : 1 ≤ R) (hC : 1 ≤ C) (hk : 0 ≤ κ) (hb : C ≤ κ*B)
    (hK : 1 ≤ K) (r : ℕ) (S : H.Fam) :
    W.pot P κ (r+1) S ≤ H.av (fun a => W.pot P κ r (H.hit S a)) +
      32*C*(H.av (fun a => W.energy B r (H.hit S a)) - W.energy B (r+1) S) := by
  have h (v : H.V) : W.pt P κ (r+1) S v ≤
      H.av (fun a => W.pt P κ r (H.hit S a) v) + 32*C*W.diss B r S v := by
    rcases le_or_gt (H.raw (r+1) S v) B with hl|hl
    · refine (W.local_drift P he hR hC hk r S v).trans (add_le_add le_rfl ?_)
      exact (mul_le_mul_of_nonneg_left (W.cross_diss hK r S v δ hl)
        (show 0 ≤ C by linarith)).trans_eq (by ring)
    rw [W.pt_raw P hR hC hk hb _ _ _ hl]
    exact add_nonneg (H.av_nn fun a => W.pt_nn _ _ _ _ _)
      (mul_nonneg (by positivity) (W.diss_nn _ _ _ _))
  have hg := sum_le_sum (s := (univ : H.Fam)) fun v _ => h v
  simp only [pot, H.av_sum]
  rwa [sum_add_distrib,← mul_sum,W.sum_diss] at hg

lemma jump_bound (hK : 1 ≤ K) (r : ℕ) (S : H.Fam) {J : ℝ} (hj : ∀ v, H.deg S v ≤ J)
    (a : H.Move) : ∑ i, |W.jump r S a i| ≤ 2 * K * J := by
  have hk : 0 ≤ K := by linarith
  have h (b : H.Move) : ∑ i, |W.q r S i - W.q r (H.hit S b) i| ≤ K * J := by
    refine (W.q_lip' r (H.hit_sub S b)).trans (mul_le_mul_of_nonneg_left ?_ hk)
    have hn : 0 ≤ J := (H.deg_nonneg S ⟨0,H.hk.trans_le H.hkn⟩).trans (hj _)
    cases b with
    | none => simpa [hit] using hn
    | some x =>
      have e : (S.card:ℝ) - (H.hit S (some x)).card = H.deg S x := by
        change (S.card:ℝ) - (S \ H.nb x).card = H.deg S x
        linarith [H.erase_card S x]
      rw [e]
      exact (mul_le_of_le_one_left (H.deg_nonneg _ _) (pow_le_one₀ H.ppos.le H.p_le)).trans (hj x)
  have hm : ∑ i, |W.q r S i - W.q (r+1) S i| ≤ K * J := by
    have hm' := H.av_le (K*J) h
    rw [H.av_sum univ (fun b i => |W.q r S i - W.q r (H.hit S b) i|)] at hm'
    refine le_trans (sum_le_sum ?_) hm'
    intro i _
    have z := H.av_abs fun b => W.q r S i - W.q r (H.hit S b) i
    rwa [H.av_sub,H.av_const,W.av_q] at z
  have e := add_le_add (h a) hm
  rw [← sum_add_distrib] at e
  refine le_trans (sum_le_sum ?_) (e.trans_eq (by ring))
  intro i _
  rw [abs_sub_comm (W.q r S i) (W.q r (H.hit S a) i)]
  exact abs_sub_le _ _ _

lemma pot_sparse (he : 0 < η) (hR : 1 ≤ R) (hC : 1 ≤ C) (hk : 0 ≤ κ)
    (hK : 1 ≤ K) (hT : level R ≤ η/2*T) (hd : 0 ≤ δ)
    (r : ℕ) (S : H.Fam) {J : ℝ} (hj : ∀ v, H.deg S v ≤ J) :
    W.pot P κ r S ≤ r * (C * (δ * H.k * (2 * K * J)^2)) := by
  induction r generalizing S with
  | zero => rw [W.pot_zero P hR hC hk hT, Nat.cast_zero,zero_mul]
  | succ r ih =>
    have hu := sum_le_sum (s := (univ : H.Fam)) fun v _ => W.local_drift P he hR hC hk r S v
    rw [sum_add_distrib,← mul_sum,← H.av_sum univ (fun a v => W.pt P κ r (H.hit S a) v),
      ← H.av_sum univ (fun a v => H.cross δ v (W.jump r S a))] at hu
    rw [Nat.cast_succ,add_mul,one_mul]
    refine hu.trans (add_le_add (H.av_le _ fun a => ih _ fun v =>
      (H.deg_mono (H.hit_sub S a) v).trans (hj v)) (mul_le_mul_of_nonneg_left ?_ (by linarith)))
    apply H.av_le
    intro a
    refine (H.cross_sum δ hd _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (W.jump_bound hK r S hj a) _

lemma pt_lower (he : 0 < η) (hR : 1 ≤ R) (hC : 1 ≤ C) (hk : 0 ≤ κ)
    (hK : 1 ≤ K) (hT : 0 < T) (hd : 0 < δ) (hB : level R ≤ κ * B)
    (r : ℕ) (S : H.Fam) (v : H.V) :
    tiny T * (H.load v (W.q (r+1) S) - 1/4) ≤
      W.pt P κ (r+1) S v + fee R C * W.D (r+1) S v + κ * H.raw (r+1) S v +
        (C/δ * (6 * H.m)) * W.diss B r S v := by
  have hp := W.pt_nn P κ (r+1) S v
  have hd' := mul_nonneg (fee_nn hR hC) (W.D_nn (r+1) S v)
  have hq := mul_nonneg hk (H.raw_nn (r+1) S v)
  have hz := W.diss_nn B r S v
  have hn := W.qload_nn (r+1) S v
  have hm := H.mpos
  have hcf : 0 ≤ C/δ := by positivity
  have h₀ := mul_nonneg (mul_nonneg hcf (show 0 ≤ 6*H.m by positivity)) hz
  have hs : tiny T * (H.load v (W.q (r+1) S) - 1/4) ≤ H.load v (W.q (r+1) S) := by
    linarith only [mul_le_mul_of_nonneg_right (tiny_le T) hn, tiny_pos T]
  by_cases hl : H.load v (W.q (r+1) S) ≤ level R
  · rcases le_total (H.raw (r+1) S v) B with hb|hb
    · refine (tiny_power hT hn).trans ((P.power v _ (W.q_nn _ _) hl).trans
        (add_le_add (W.pt_low P κ (r+1) S v hl) ?_))
      rw [mul_assoc (C / δ)]
      exact mul_le_mul_of_nonneg_left (W.corr_diss he hK r S v hb) hcf
    linarith only [hs, hl, hp, hd', h₀, hB, mul_le_mul_of_nonneg_left hb hk]
  have hhi := W.pay_high he hR hC (r+1) S v hl
  have h₁ := mul_le_mul_of_nonneg_right hC (add_nonneg hn (show 0 ≤ level R by linarith [level_one hR]))
  linarith only [hs,hhi,h₁,hC,level_one hR,hp,hq,h₀]

lemma pot_lower (he : 0 < η) (hR : 1 ≤ R) (hηR : 1 ≤ η * R) (hC : 1 ≤ C)
    (hk : 0 ≤ κ) (hK : 1 ≤ K) (hT : 0 < T) (hd : 0 < δ) (hB : level R ≤ κ * B)
    (r : ℕ) (S : H.Fam) :
    tiny T * (H.gain (r+1) S - 2*η * H.mass (r+1) S - H.n/4) ≤
      W.pot P κ (r+1) S + (fee R C * ε + κ) * H.mass (r+1) S +
      (C/δ * (6 * H.m)) * (H.av (fun a => W.energy B r (H.hit S a)) - W.energy B (r+1) S) := by
  have hq := W.sum_q_lower he hηR (r+1) S
  have hs := sum_le_sum (s := (univ : H.Fam)) fun v _ => W.pt_lower P he hR hC hk hK hT hd hB r S v
  simp only [← mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,H.sum_raw,W.sum_diss] at hs
  have hf := mul_le_mul_of_nonneg_left (W.sum_D (r+1) S) (fee_nn hR hC)
  unfold pot
  linarith only [hs, hf, mul_le_mul_of_nonneg_left hq (tiny_pos T).le]
end Rule
end SparseCover.Sys
end

/-! ## Uniform constants and penalized transversal score -/

noncomputable section
open Finset
namespace SparseCover.Sys

/-- All scales here are independent of n and k, and of the time horizon. -/
structure Scales (η : ℝ) where
  he : 0 < η
  R : ℝ
  hR : 1 ≤ R
  hηR : 1 ≤ η * R
  M : ℝ
  hM : 0 < M
  hM' : R ≤ η * M
  T : ℕ
  hT : 0 < T
  hL : level R ≤ η / 2 * T
  C : ℝ
  hC : 1 ≤ C
  poly : ∀ (H : Sys) (δ : ℝ), 0 < δ → δ < 1 → Nonempty (H.Poly T (level R) C δ)
  ε : ℝ
  hε : 0 < ε
  K : ℝ
  hK : 1 ≤ K
  rule : ∀ H : Sys, Nonempty (H.Rule η ε R K)
  κ : ℝ
  hk : 0 < κ
  B : ℝ
  hB : 0 < B
  hB₁ : C ≤ κ * B
  hB₂ : level R ≤ κ * B
  X : ℝ
  hX : 0 < X
  hX' : C * K = X * η
  θ : ℝ
  ht : 0 < θ
  ht' : θ * Rule.eBound K B ≤ η
  D : ℝ
  hD : 0 < D
  hD₁ : X ≤ D
  hD₂ : 32 * C ≤ D * θ
  small :
    (X * θ * Rule.eBound K B + fee R C * ε + (fee R C * ε + κ)) * M ≤ tiny T / 8

lemma scales_exist {η : ℝ} (he : 0 < η) (he1 : η < 1) : Nonempty (Scales η) := by
  let R := 1/η
  have hr : 1 ≤ R := (one_le_div he).2 he1.le
  have hr' : 1 ≤ η * R := by unfold R; field_simp;exact le_rfl
  let M := R/η
  have hm : 0 < M := by unfold M;positivity
  have hm' : R ≤ η * M := by unfold M; field_simp;exact le_rfl
  obtain ⟨T,hT⟩ := exists_nat_gt (level R / (η/2))
  have hl : level R ≤ η / 2 * T := by
    rw [mul_comm]; exact ((div_lt_iff₀ (by positivity)).1 hT).le
  have ht : 0 < T := Nat.pos_of_ne_zero fun h => by
    rw [h,Nat.cast_zero,mul_zero] at hl
    linarith [level_one hr]
  obtain ⟨C,hc,hp⟩ := make_poly T (level_one hr)
  let κ := tiny T / 32 / M
  have hk : 0 < κ := by unfold κ; have := tiny_pos T;positivity
  have hfi : 0 < fee R C := lt_of_lt_of_le (by linarith) (fee_one hr hc)
  let ε := min (η/2) (κ / fee R C)
  have hε : 0 < ε := by unfold ε;positivity
  have hε' : fee R C * ε ≤ κ := by
    rw [mul_comm]; exact (le_div_iff₀ hfi).mp (min_le_right _ _)
  obtain ⟨K,hK,hw⟩ := make_rule he hε (min_le_left _ _) hr
  let B := (C + level R)/κ
  have hl' := level_one hr
  have hb : 0 < B := by unfold B;positivity
  have hb' : κ * B = C + level R := by unfold B;field_simp
  let X := C*K/η
  have hx : 0 < X := by unfold X;positivity
  have hx' : C*K = X*η := by unfold X;field_simp
  have hj : 0 < Rule.eBound K B := by unfold Rule.eBound;positivity
  let θ := min (η / Rule.eBound K B) ((κ / X) / Rule.eBound K B)
  have hθ : 0 < θ := by unfold θ;positivity
  have hθ₁ : θ * Rule.eBound K B ≤ η := (le_div_iff₀ hj).mp (min_le_left _ _)
  have hθ₂ : X * θ * Rule.eBound K B ≤ κ := by
    rw [mul_assoc,mul_comm X]
    exact (le_div_iff₀ hx).mp ((le_div_iff₀ hj).mp (min_le_right _ _))
  let D := max X (32*C/θ)
  have hd : 0 < D := hx.trans_le (le_max_left _ _)
  refine ⟨⟨he,R,hr,hr',M,hm,hm',T,ht,hl,C,hc,hp,ε,hε,K,hK,hw,κ,hk,B,hb,by linarith,by linarith,
    X,hx,hx',θ,hθ,hθ₁,D,hd,le_max_left _ _, (div_le_iff₀ hθ).mp (le_max_right _ _),?_⟩⟩
  refine (mul_le_mul_of_nonneg_right (show X * θ * Rule.eBound K B + fee R C * ε +
    (fee R C * ε + κ) ≤ 4 * κ by linarith only [hθ₂,hε']) hm.le).trans_eq ?_
  unfold κ
  field_simp
  ring

namespace Scales
variable {η : ℝ} (A : Scales η) {H : Sys} (W : H.Rule η A.ε A.R A.K)
def score (r : ℕ) (S : H.Fam) : ℝ :=
  H.gain r S - 4 * η * H.mass r S + A.θ * W.energy A.B r S
def waste := A.X * A.θ * Rule.eBound A.K A.B + fee A.R A.C * A.ε
def Ceiling (U d : ℝ) : Prop := ∀ (H : Sys) (W : H.Rule η A.ε A.R A.K)
  (r : ℕ) (S : H.Fam), d * H.m ≤ (r:ℝ) → A.score W r S ≤ U * H.n

lemma score_up (r : ℕ) (S : H.Fam) :
    H.av (fun a => A.score W r (H.hit S a)) = A.score W (r+1) S +
      A.θ * (H.av (fun a => W.energy A.B r (H.hit S a)) - W.energy A.B (r+1) S) := by
  unfold score
  rw [H.av_add,H.av_sub,H.av_mul,H.av_mul,H.av_gain,H.av_mass]
  ring
lemma score_le (r : ℕ) (S : H.Fam) :
    A.score W r S ≤ H.gain r S - 3 * η * H.mass r S := by
  have he := mul_le_mul_of_nonneg_left (W.energy_le A.hK A.hB.le r S) A.ht.le
  unfold score
  linarith only [he, mul_le_mul_of_nonneg_right A.ht' (H.mass_nn r S)]
lemma first_bound (r : ℕ) (S : H.Fam) :
    A.score W r S + η * H.mass r S ≤ A.R * H.n := by
  linarith only [A.score_le W r S,H.gain_le A.he A.hηR r S,mul_nonneg A.he.le (H.mass_nn r S)]
lemma initial (d : ℝ) : A.Ceiling A.R d := by
  intro H W r S _
  linarith only [A.first_bound W r S,mul_nonneg A.he.le (H.mass_nn r S)]
lemma mass_control (r : ℕ) (S : H.Fam) (hs : H.n ≤ A.score W r S) :
    H.mass r S ≤ A.M * H.n := by
  apply le_of_mul_le_mul_left _ A.he
  linarith only [hs,A.first_bound W r S,H.npos,mul_le_mul_of_nonneg_right A.hM' H.npos.le]

lemma trim_gap {U d : ℝ} (hu : A.Ceiling U d) {r : ℕ} (hr : d * H.m ≤ (r:ℝ)) (S : H.Fam) :
    ∃ G : H.Fam, G ⊆ S ∧ (∀ v, H.raw r G v ≤ A.R) ∧
      A.C * A.K * (H.mass r S - H.mass r G) ≤
        A.D * (U * H.n - A.score W r S) + A.X * A.θ * Rule.eBound A.K A.B * H.mass r S := by
  obtain ⟨G,hg,hb,hl⟩ := H.trim A.he A.hηR r S
  refine ⟨G,hg,hb,?_⟩
  have hs := hu H W r G hr
  have h₁ := mul_le_mul_of_nonneg_left (W.energy_le A.hK A.hB.le r S) A.ht.le
  have h₂ := mul_nonneg A.ht.le (W.energy_nn A.hK A.hB.le r G)
  have h₃ := mul_le_mul_of_nonneg_left (H.mass_mono r hg) A.he.le
  have h₄ : η * (H.mass r S - H.mass r G) ≤ U * H.n - A.score W r S +
      A.θ * Rule.eBound A.K A.B * H.mass r S := by
    unfold score at hs ⊢
    linarith only [hs,hl,h₁,h₂,h₃]
  rw [A.hX']
  linarith only [mul_le_mul_of_nonneg_left h₄ A.hX.le, mul_le_mul_of_nonneg_right A.hD₁
    (sub_nonneg.mpr (hu H W r S hr))]
end Scales
end SparseCover.Sys
end

/-! ## From the initial time cutoff to all longer horizons -/

noncomputable section
open Finset
namespace SparseCover.Sys

lemma horizon_raw (H : Sys) {R d : ℝ} {r : ℕ}
    (hr : (r:ℝ) ≤ (d+1) * H.m) {G : H.Fam} (hG : ∀ v, H.raw r G v ≤ R)
    (v : H.V) : H.deg G v ≤ R * Real.exp (d+1) := by
  have hp := H.ppos
  have hm := H.mpos
  have hl : 1 ≤ H.p * Real.exp (1/H.m) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hp.le)
    have hz : 1 / (2 * H.m) ≤ H.p * (1/H.m) :=
      calc
        _ = 1 / 2 * (1/H.m) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right H.p_ge (by positivity)
    rw [mul_add,mul_one]
    linarith only [hz,show H.p = 1 - 1 / (2 * H.m) from rfl]
  have hu : 1 ≤ H.p ^ r * Real.exp (d+1) := by
    refine (one_le_pow₀ hl (n := r)).trans ?_
    rw [mul_pow,← Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [← mul_div_assoc,mul_one]
    exact (div_le_iff₀ hm).mpr hr
  calc
    H.deg G v ≤ H.deg G v * (H.p ^ r * Real.exp (d+1)) :=
      le_mul_of_one_le_right (H.deg_nonneg G v) hu
    _ = H.raw r G v * Real.exp (d+1) := by unfold raw;ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hG v) (Real.exp_pos _).le

namespace Scales
variable {η : ℝ} (A : Scales η) {H : Sys} (W : H.Rule η A.ε A.R A.K)
  {U d δ : ℝ} (P : H.Poly A.T (level A.R) A.C δ)

def cost (d : ℝ) := (d+1) * A.C * (2 * A.K * (A.R * Real.exp (d+1)))^2
lemma choose_delta (hd : 1 ≤ d) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ A.cost d * δ ≤ tiny A.T / 16 := by
  have hc : 0 < A.cost d := by
    have := A.hC;have := A.hK;have := A.hR;unfold cost;positivity
  let δ := min (1/2) (tiny A.T / 16 / A.cost d)
  refine ⟨δ, ?_, lt_of_le_of_lt (min_le_left _ _) (by norm_num),?_⟩
  · have := tiny_pos A.T
    unfold δ;positivity
  rw [mul_comm];exact (le_div_iff₀ hc).mp (min_le_right _ _)

lemma sparse_horizon (hδ : 0 < δ) (hc : A.cost d * δ ≤ tiny A.T / 16)
    {r : ℕ} (hr : (r:ℝ) ≤ (d+1) * H.m) {G : H.Fam} (hG : ∀ v, H.raw r G v ≤ A.R) :
    W.pot P A.κ r G ≤ tiny A.T / 16 * H.n := by
  have hr' := H.horizon_raw hr hG
  have hC := A.hC
  have h₁ := W.pot_sparse P A.he A.hR A.hC A.hk.le A.hK A.hL hδ.le r G hr'
  refine h₁.trans ((mul_le_mul_of_nonneg_right hr (by positivity)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc H.npos.le)
  unfold cost
  nth_rw 1 [← H.km]
  exact le_of_eq (by ring)

lemma cost_bound (hu : A.Ceiling U d) (hδ : 0 < δ) (hc : A.cost d * δ ≤ tiny A.T / 16)
    (r : ℕ) (S : H.Fam) (hr : d * H.m ≤ (r:ℝ)) :
    W.pot P A.κ r S ≤ tiny A.T / 16 * H.n + A.waste * H.mass r S +
      A.D * (U * H.n - A.score W r S) := by
  induction r generalizing S with
  | zero =>
    rw [W.pot_zero P A.hR A.hC A.hk.le A.hL]
    have hx := A.hX
    have hy := A.ht
    have hz := A.hK
    have hb := A.hB
    have hf := fee_nn A.hR A.hC
    have he := A.hε
    have hn : 0 ≤ A.waste := by unfold waste Rule.eBound; positivity
    exact add_nonneg (add_nonneg (mul_nonneg (div_nonneg (tiny_pos _).le (by norm_num)) H.npos.le)
      (mul_nonneg hn (H.mass_nn _ _))) (mul_nonneg A.hD.le (sub_nonneg.mpr (hu H W _ _ hr)))
  | succ r ih =>
    rcases le_or_gt (d*H.m) (r:ℝ) with h|h
    · have hi := H.av_mono fun a => ih (H.hit S a) h
      rw [H.av_add,H.av_add,H.av_const,H.av_mul,H.av_mass,H.av_mul,H.av_sub,H.av_const,
        A.score_up] at hi
      have hp := W.pot_drift P A.he A.hR A.hC A.hk.le A.hB₁ A.hK r S
      linarith only [hi,hp,mul_le_mul_of_nonneg_right A.hD₂ (sub_nonneg.mpr (W.energy_up A.B r S))]
    obtain ⟨G,hg,hq,hb⟩ := A.trim_gap W hu hr S
    have hr' : ((r+1:ℕ):ℝ) ≤ (d+1) * H.m := by push_cast;linarith [H.m_ge]
    have hv := A.sparse_horizon W P hδ hc hr' hq
    have hf := W.transfer P A.he A.hR A.hC A.hk.le A.hε.le (r+1) hg
    unfold waste
    linarith only [hf,hb,hv]
end Scales
end SparseCover.Sys
end

/-! ## A uniform improvement of the score bound -/

noncomputable section
open Finset
namespace SparseCover.Sys.Scales

variable {η : ℝ} (A : Scales η) {H : Sys} (W : H.Rule η A.ε A.R A.K)
  {U d δ : ℝ}

def dropBy := tiny A.T / 16 / A.D
lemma drop_pos : 0 < A.dropBy := div_pos (div_pos (tiny_pos _) (by norm_num)) A.hD
def slope (δ : ℝ) := A.θ * (tiny A.T / 2) / (A.C/δ * 6)
lemma slope_pos (hδ : 0 < δ) : 0 < A.slope δ := by
  have := A.hC;have := A.ht;have := tiny_pos A.T;unfold slope;positivity

lemma forcing (hu : A.Ceiling U d) (hδ : 0 < δ) (hδ' : δ < 1)
    (hc : A.cost d * δ ≤ tiny A.T / 16)
    (r : ℕ) (S : H.Fam) (hr : d * H.m ≤ ((r+1:ℕ):ℝ))
    (hs : max 1 (U - A.dropBy) * H.n ≤ A.score W (r+1) S) :
    tiny A.T / 2 * H.n ≤ (A.C/δ * (6 * H.m)) *
      (H.av (fun a => W.energy A.B r (H.hit S a)) - W.energy A.B (r+1) S) := by
  obtain ⟨P⟩ := A.poly H δ hδ hδ'
  have h1 : H.n ≤ A.score W (r+1) S := by
    linarith only [hs,mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) (U - A.dropBy)) H.npos.le]
  have h2 : (U - A.dropBy) * H.n ≤ A.score W (r+1) S :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) H.npos.le) hs
  have h3 : A.D * (U * H.n - A.score W (r+1) S) ≤ tiny A.T / 16 * H.n := by
    refine (mul_le_mul_of_nonneg_left (show U * H.n - A.score W (r+1) S ≤ A.dropBy * H.n by
      linarith only [h2]) A.hD.le).trans_eq ?_
    rw [← mul_assoc,dropBy,mul_div_cancel₀ _ A.hD.ne']
  have h4 : H.n ≤ H.gain (r+1) S - 2 * η * H.mass (r+1) S := by
    linarith only [h1,A.score_le W (r+1) S,mul_nonneg A.he.le (H.mass_nn (r+1) S)]
  have hp := A.cost_bound W P hu hδ hc (r+1) S hr
  have hq := W.pot_lower P A.he A.hR A.hηR A.hC A.hk.le A.hK A.hT hδ A.hB₂ r S
  have hw : 0 ≤ A.waste + (fee A.R A.C * A.ε + A.κ) := by
    have := A.hK;have := A.hB;have := A.hX;have := A.ht
    have := A.hk;have := A.hε;have := fee_nn A.hR A.hC
    unfold waste Rule.eBound;positivity
  have h5 : (A.waste + (fee A.R A.C * A.ε + A.κ)) * H.mass (r+1) S ≤ tiny A.T / 8 * H.n := by
    refine (mul_le_mul_of_nonneg_left (A.mass_control W (r+1) S h1) hw).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right A.small H.npos.le
  linarith only [h3,h5,hp,hq,mul_le_mul_of_nonneg_left h4 (tiny_pos A.T).le]

lemma fast_drift (hu : A.Ceiling U d) (hδ : 0 < δ) (hδ' : δ < 1)
    (hc : A.cost d * δ ≤ tiny A.T / 16)
    (r : ℕ) (S : H.Fam) (hr : d * H.m ≤ ((r+1:ℕ):ℝ))
    (hs : max 1 (U - A.dropBy) * H.n ≤ A.score W (r+1) S) :
    A.score W (r+1) S + A.slope δ / H.m * H.n ≤
      H.av (fun a => A.score W r (H.hit S a)) := by
  rw [A.score_up]
  refine add_le_add le_rfl ?_
  have hpos := A.hC
  have hm := H.mpos
  unfold slope
  rw [div_mul_eq_mul_div, div_le_iff₀ hm,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have hw := A.forcing W hu hδ hδ' hc r S hr hs
  have hf := mul_le_mul_of_nonneg_left hw A.ht.le
  linarith only [hf]

lemma envelope (hd₀ : 1 ≤ d) (hu : A.Ceiling U d) (hδ : 0 < δ) (hδ' : δ < 1)
    (hc : A.cost d * δ ≤ tiny A.T / 16) (r : ℕ) (S : H.Fam) (hr : d * H.m ≤ (r:ℝ)) :
    A.score W r S ≤ max (max 1 (U - A.dropBy) * H.n)
      (U * H.n - ((r:ℝ) - (d+1) * H.m) * (A.slope δ / H.m * H.n)) := by
  have hh := (A.slope_pos hδ).le
  have hm := H.mpos
  have hp : 0 ≤ A.slope δ / H.m * H.n := by positivity
  induction r generalizing S with
  | zero =>
    simp only [Nat.cast_zero] at hr
    exact False.elim ((by positivity : 0 < d * H.m).not_ge hr)
  | succ r ih =>
    rcases lt_or_ge (r:ℝ) (d * H.m) with h|h
    · refine le_max_of_le_right ?_
      have hq : ((r+1:ℕ):ℝ) - (d+1) * H.m ≤ 0 := by push_cast;linarith [H.m_ge]
      linarith only [hu H W _ S hr, mul_nonpos_of_nonpos_of_nonneg hq hp]
    rcases le_total (A.score W (r+1) S) (max 1 (U - A.dropBy) * H.n) with h'|h'
    · exact le_max_of_le_left h'
    have hd := A.fast_drift W hu hδ hδ' hc r S hr h'
    have hv := H.av_le _ fun a => ih (H.hit S a) h
    rcases le_max_iff.mp (hd.trans hv) with ha|ha
    · exact le_max_of_le_left (by linarith only [ha,hp])
    exact le_max_of_le_right (by push_cast;linarith only [ha])

/-- Increasing the minimum number of rounds improves the ceiling by a fixed amount,
    down to coefficient one. Use the same cutoff for all sizes. -/
lemma improve (hd : 1 ≤ d) (hu : A.Ceiling U d) :
    ∃ d' : ℝ, 1 ≤ d' ∧ A.Ceiling (max 1 (U - A.dropBy)) d' := by
  obtain ⟨δ,hδ,hδ',hc⟩ := A.choose_delta hd
  have hv := A.slope_pos hδ
  have hz := A.drop_pos
  refine ⟨d+1 + A.dropBy / A.slope δ, le_trans hd ?_,?_⟩
  · linarith only [div_pos hz hv]
  intro H W r S hr
  have hm := H.mpos
  have hl : A.dropBy / A.slope δ * H.m ≤ (r:ℝ) - (d+1)*H.m := by linarith only [hr]
  have hp : 0 ≤ A.slope δ / H.m * H.n := by positivity
  have h1 : d * H.m ≤ (r:ℝ) := by
    linarith only [hm,hl,mul_pos (div_pos hz hv) hm]
  refine (A.envelope W hd hu hδ hδ' hc r S h1).trans (max_le le_rfl ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) (U-A.dropBy)) H.npos.le)
  have h₂ := mul_le_mul_of_nonneg_right hl hp
  have h₃ : A.dropBy / A.slope δ * H.m * (A.slope δ / H.m * H.n) = A.dropBy * H.n := by
    field_simp
  linarith only [h₂,h₃]

lemma iterate (j : ℕ) :
    ∃ d : ℝ, 1 ≤ d ∧ A.Ceiling (max 1 (A.R - j * A.dropBy)) d := by
  induction j with
  | zero =>
    rw [Nat.cast_zero,zero_mul,sub_zero,max_eq_right A.hR]
    exact ⟨1, le_rfl, A.initial _⟩
  | succ j ih =>
    obtain ⟨d,hd,hu⟩ := ih
    obtain ⟨d',hd',hu'⟩ := A.improve hd hu
    have h : max 1 (max 1 (A.R - j * A.dropBy) - A.dropBy) =
        max 1 (A.R - (↑(j+1):ℝ)*A.dropBy) := by
      rw [← max_sub_sub_right, ← max_assoc,max_eq_left (sub_le_self _ A.drop_pos.le)]
      push_cast
      ring_nf
    exact ⟨d',hd',h ▸ hu'⟩

theorem final_ceiling : ∃ d : ℝ, 1 ≤ d ∧ A.Ceiling 1 d := by
  obtain ⟨j,hj⟩ := exists_nat_gt (A.R / A.dropBy)
  have hl : A.R - j * A.dropBy ≤ 1 := by linarith only [(div_lt_iff₀ A.drop_pos).mp hj]
  simpa only [max_eq_left hl] using A.iterate j

end SparseCover.Sys.Scales
end

/-! ## From a uniform mean estimate to the domination bound -/

noncomputable section
open Finset
namespace SparseCover.Sys
def Universal : Prop := ∀ η : ℝ, 0 < η → η < 1 →
  ∃ d : ℝ, 1 ≤ d ∧ ∀ (H : Sys) (r : ℕ) (S : H.Fam), d * H.m ≤ (r:ℝ) →
    H.gain r S ≤ (H.n:ℝ) + 4 * η * H.mass r S

/-- Rounding the number of probes up costs at most half a vertex. -/
lemma tau_large (u : Universal) (a : ℝ) (ha : 0 ≤ a) :
    ∃ K : ℕ, 0 < K ∧ ∀ H : Sys, K ≤ H.k →
      H.tau univ ≤ (Real.log H.k - a) * H.n / (H.k + 1) := by
  let b := a + 4
  let η := 1 / (4 * Real.exp b)
  have he : 0 < η := by unfold η; positivity
  have he' : η < 1 := by
    apply (div_lt_one (by positivity : 0 < 4 * Real.exp b)).2
    linarith [Real.one_le_exp_iff.mpr (show 0 ≤ b by unfold b; linarith)]
  obtain ⟨d, hd, hu⟩ := u η he he'
  obtain ⟨K, hK⟩ := exists_nat_gt (Real.exp (b + d))
  refine ⟨K, by exact_mod_cast (Real.exp_pos _).trans hK, ?_⟩
  intro H hk
  have hl := (Real.le_log_iff_exp_le H.kpos).2
    (hK.le.trans (show (K : ℝ) ≤ H.k by exact_mod_cast hk))
  let x := (Real.log H.k - b) * (2 * H.m)
  let r := ⌈x⌉₊
  have hm := H.mpos
  have hx : d * H.m ≤ x := by
    unfold x
    linarith only [mul_le_mul_of_nonneg_right
      (show d ≤ 2 * (Real.log H.k - b) by linarith) hm.le]
  have hr : x ≤ (r : ℝ) := Nat.le_ceil x
  have hr' : (r : ℝ) < x + 1 :=
    Nat.ceil_lt_add_one ((mul_nonneg (zero_le_one.trans hd) hm.le).trans hx)
  have hs : (H.k : ℝ) * H.p ^ r ≤ Real.exp b := by
    apply (Real.log_le_iff_le_exp (mul_pos H.kpos (pow_pos H.ppos r))).mp
    rw [Real.log_mul H.kpos.ne' (pow_pos H.ppos r).ne', Real.log_pow]
    have hp : Real.log H.p ≤ -(1 / (2 * H.m)) := by
      refine (Real.log_le_sub_one_of_pos H.ppos).trans ?_
      unfold p
      linarith
    have hdiv : Real.log H.k - b ≤ (r : ℝ) / (2 * H.m) :=
      (le_div_iff₀ (by positivity)).2 hr
    have hp' := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg r)
    rw [mul_neg, ← mul_div_assoc, mul_one] at hp'
    linarith only [hdiv, hp']
  have hg := hu H r univ (hx.trans hr)
  have hmass : 4 * η * H.mass r univ ≤ H.n := by
    rw [mass, card_univ, cardV, ← mul_assoc]
    calc
      _ ≤ 4 * η * Real.exp b * H.n := by gcongr
      _ = _ := by unfold η; field_simp
  have hrun : H.run r H.tau univ ≤ 2 * H.m := by
    apply le_of_mul_le_mul_left _ H.kpos
    unfold gain at hg
    linarith only [hg, hmass, H.km]
  calc
    _ ≤ (Real.log H.k - a - 1) * H.m := by
      unfold x b at hr'
      linarith only [H.tau_bound univ r, hr', hrun, H.m_ge]
    _ ≤ _ := by
      rw [le_div_iff₀ (by positivity), ← H.km]
      linarith only [mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos H.kpos) hm.le,
        mul_nonneg ha hm.le, hm]

theorem finish (u : Universal) : type_of% @OMA.S_mo_460921.main := by
  obtain ⟨K,hK,ht⟩ := tau_large u ((10 : ℝ) ^ 10) (by positivity)
  refine ⟨K, fun k hk => ⟨0, ?_⟩⟩
  intro n G _ hG
  have hkn : k ≤ n := by
    rw [← hG]
    cases isEmpty_or_nonempty (Fin n) with
    | inl h => simp
    | inr h => simpa using G.minDegree_lt_card.le
  choose e he hsize using fun v : Fin n =>
    exists_subset_card_eq (show k ≤ (G.neighborFinset v).card by
      rw [G.card_neighborFinset_eq_degree, ← hG]
      exact G.minDegree_le_degree v)
  let H : Sys := ⟨n, k, hK.trans_le hk, hkn, e, hsize⟩
  refine ⟨(H.tau_exists univ).choose, ?_, ?_⟩
  · intro v
    obtain ⟨w,hw,he'⟩ := (H.tau_exists univ).choose_spec.1 v (mem_univ _)
    exact Or.inr ⟨w, hw, ((G.mem_neighborFinset v w).mp (he v he')).symm⟩
  · rw [add_zero]
    exact ht H hk

end SparseCover.Sys
end

/-! ## Assembly -/

noncomputable section
namespace SparseCover.Sys
/-- Long enough thinning makes the expected remaining transversal cost
    negligible, apart from one unit per n/k. -/
theorem universal : Universal := by
  intro η he he1
  obtain ⟨A⟩ := scales_exist he he1
  obtain ⟨d,hd,hu⟩ := A.final_ceiling
  refine ⟨d,hd,?_⟩
  intro H r S hr
  obtain ⟨W⟩ := A.rule H
  have h := hu H W r S hr
  have hn := mul_nonneg A.ht.le (W.energy_nn A.hK A.hB.le r S)
  unfold Scales.score at h
  linarith only [h,hn]

end SparseCover.Sys
theorem OMA.solution : type_of% @OMA.S_mo_460921.main :=
  SparseCover.Sys.finish SparseCover.Sys.universal
end
