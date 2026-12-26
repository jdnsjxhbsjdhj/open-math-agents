import OMAStatements.S_mo_328671

/-!
Source: https://mathoverflow.net/questions/328671
Credit: @Cameron-Lyons (Codex)

We compute the integral dual explicitly. In the first coordinate
a period and its quarter-turn can only map to even square periods.
The other coordinates of their images vanish by irrationality of √2.
A parity argument supplies an explicit kernel point of order two.
The two derivatives of the point blow-up eliminate the other factor
of the connected group in Rouquier's theorem.
-/

namespace OMA.S_mo_328671
noncomputable section
open Complex Finset
open scoped Classical

variable {n : ℕ}

theorem w0 : whole 0 := ⟨0, by simp⟩
theorem w1 : whole 1 := ⟨1, by simp⟩
theorem w2 : whole 2 := ⟨2, by simp⟩
theorem whole.neg {a : ℝ} : whole a → whole (-a)
  | ⟨i,h⟩ => ⟨-i, by simp [h]⟩
theorem whole.add {a b : ℝ} : whole a → whole b → whole (a + b)
  | ⟨i,h⟩, ⟨j,k⟩ => ⟨i+j, by simp [h,k]⟩
theorem whole.sub {a b : ℝ} : whole a → whole b → whole (a - b)
  | ⟨i,h⟩, ⟨j,k⟩ => ⟨i-j, by simp [h,k]⟩
theorem whole.mul {a b : ℝ} : whole a → whole b → whole (a * b)
  | ⟨i,h⟩, ⟨j,k⟩ => ⟨i*j, by simp [h,k]⟩

theorem whole_sum (f : Fin n → ℝ) (h : ∀ j, whole (f j)) : whole (∑ j, f j) :=
  sum_induction f whole (fun _ _ => whole.add) w0 fun j _ => h j

theorem root_pos : 0 < √2 := by positivity
def tau := (√2 : ℂ) * I

@[simp] theorem y_zero : y 0 = 0 := by simp [y]
@[simp] theorem y_one : y 1 = 0 := by simp [y]
@[simp] theorem y_tau : y tau = 1 := by simp [y,tau,root_pos.ne']
@[simp] theorem tau_re : tau.re = 0 := by simp [tau]
@[simp] theorem y_add (a b : ℂ) : y (a+b) = y a + y b := by simp [y,add_div]
@[simp] theorem y_sub (a b : ℂ) : y (a-b) = y a - y b := by simp [y,sub_div]
theorem r0 : rect 0 := by simp [rect, w0]
theorem r1 : rect 1 := by simp [rect, w0, w1]
theorem rt : rect tau := by simp [rect, w0, w1]

theorem rect.sub {a b : ℂ} (ha : rect a) (hb : rect b) : rect (a-b) :=
  ⟨ha.1.sub hb.1, by simpa using ha.2.sub hb.2⟩

theorem rect.add {a b : ℂ} (ha : rect a) (hb : rect b) : rect (a+b) :=
  ⟨ha.1.add hb.1, by simpa using ha.2.add hb.2⟩

theorem grid_in {v : V n} (h : grid v) : periods v :=
  ⟨w2.mul h.1, h.2.1, h.2.2.1.1.sub h.1, h.2.2.1.2, h.2.2.2⟩

theorem E_swap (u v : V n) : E u v = - E v u := by
  have e (x y : ℂ) : area x y = -area y x := by unfold area; ring
  simp only [E, e u.2.1, e (u.2.2 _), sum_neg_distrib]
  ring

theorem E_sub (u v w : V n) : E u (v-w) = E u v - E u w := by
  have e (x z t : ℂ) : area x (z-t) = area x z - area x t := by simp [area]; ring
  simp only [E,Prod.fst_sub,Prod.snd_sub,sub_im,sub_re,Pi.sub_apply,e,sum_sub_distrib]
  ring

theorem E_neg (u v : V n) : E u (-v) = -E u v := by
  rw [neg_eq_zero_sub v, E_sub, ← sub_self v, E_sub]
  ring

theorem E_double (u v : V n) : E u (v + v) = 2 * E u v := by
  rw [← sub_neg_eq_add, E_sub, E_neg]
  ring

/-- Coordinate description of the dual lattice. -/
def other (v : V n) : Prop :=
  whole v.1.re ∧ whole v.2.1.re ∧ whole ((v.1.im + y v.2.1)/2) ∧ whole (y v.2.1) ∧
    ∀ j, rect (v.2.2 j)

theorem other_dual {v : V n} (h : other v) : dual periods v := by
  rintro u ⟨a,b,c,d,f⟩
  obtain ⟨a',b',c',d',f'⟩ := h
  convert (((a.mul c').sub (b.mul a')).add ((c.mul d').sub (d.mul b'))).add
    (whole_sum _ fun j => ((f j).1.mul (f' j).2).sub ((f j).2.mul (f' j).1)) using 1
  unfold E area
  ring

theorem E_first (c d : ℂ) (v : V n) :
    E (c,d,0) v = c.re * v.1.im - c.im * v.1.re + area d v.2.1 := by
  simp [E,area]

def extra (j : Fin n) (c : ℂ) : V n := (0,0,fun k => if k = j then c else 0)

theorem E_extra (j : Fin n) (c : ℂ) (v : V n) :
    E (extra j c) v = area c (v.2.2 j) := by
  unfold E extra
  rw [sum_eq_single_of_mem j (mem_univ j)]
  · simp [area]
  · intro k _ hk
    simp [hk,area]

theorem extra_rect {P : V n → Prop}
    (he : ∀ j c, rect c → P (extra j c)) {v : V n} (h : dual P v) (j : Fin n) :
    rect (v.2.2 j) := by
  have h1 := h _ (he j 1 r1)
  have h2 := (h _ (he j tau rt)).neg
  rw [E_extra] at h1 h2
  exact ⟨by simpa [area] using h2, by simpa [area] using h1⟩

theorem extra_mem (j : Fin n) {c : ℂ} (h : rect c) (k : Fin n) : rect ((extra j c).2.2 k) := by
  by_cases he : k = j <;> simp [extra,he,h,r0]

theorem dual_other {v : V n} (h : dual periods v) : other v := by
  have hx := (h (I,0,0) (grid_in (by simp [grid,r0,w0,w1]))).neg
  have hy := (h (0,tau,0) (grid_in (by simp [grid,r0,rt,w0]))).neg
  have hd := h (0,1,0) (grid_in (by simp [grid,r0,r1,w0]))
  have hs := h (1/2,1/2,0) (by norm_num [periods,y,r0,rect,w1,w0])
  rw [E_first] at hx hy hd hs
  refine ⟨by simpa [area] using hx, by simpa [area] using hy, ?_, by simpa [area] using hd,
    extra_rect (fun j c hC => grid_in (by simpa [grid,extra,w0,r0] using extra_mem j hC)) h⟩
  convert hs using 1
  norm_num [area,y]
  ring

theorem dual_grid {v : V n} (h : dual periods v) : grid v := by
  obtain ⟨a,b,c,d,f⟩ := dual_other h
  refine ⟨a,?_,⟨b,d⟩,f⟩
  convert (w2.mul c).sub d using 1
  ring

theorem bidual (v : V n) : dual (dual periods) v ↔ periods v := by
  constructor
  · intro h
    have h1 := (h (I+I,0,0) (other_dual (by norm_num [other,r0,w0,w1]))).neg
    have h2 := h (1,0,0) (other_dual (by simp [other,w0,w1,r0]))
    have h3 := (h (-I,tau,0) (other_dual (by simp [other,w0,w1,r0]))).neg
    have h4 := h (0,1,0) (other_dual (by simp [other,w0,w1,r0]))
    rw [E_first] at h1 h2 h3 h4
    refine ⟨?_,by simpa [area] using h2,?_,by simpa [area] using h4,
      extra_rect (fun j c hC => other_dual (by simpa [other,extra,w0] using extra_mem j hC)) h⟩
    · convert h1 using 1
      norm_num [area]
    · convert h3 using 1
      simp [area]; ring
  · intro h u hu
    rw [E_swap]
    exact (hu v h).neg

theorem twice_other {v : V n} : periods v → dual periods (v+v)
  | ⟨a,b,c,d,f⟩ => other_dual ⟨by simpa [← two_mul] using a,
    by convert (w2.mul c).add a using 1; simp; ring,
    by convert b.add d using 1; simp; ring, by simpa using d.add d, fun j => (f j).add (f j)⟩

theorem dual_sub {P : V n → Prop} {u v : V n} (hu : dual P u) (hv : dual P v) :
    dual P (u - v) :=
  fun w hw => by rw [E_sub]; exact (hu w hw).sub (hv w hw)

theorem per_full : full (periods (n := n)) :=
  ⟨grid_in (by simp [grid,r0,w0]),
    fun u v hu hv => (bidual _).1 (dual_sub ((bidual u).2 hu) ((bidual v).2 hv)),
    fun _ h => grid_in (dual_grid (twice_other (grid_in h))), fun _ h => dual_grid (twice_other h)⟩

theorem E_invariant (u v : V n) : E (I • u) (I • v) = E u v := by
  have e (a b : ℂ) : area (I * a) (I * b) = area a b := by simp [area,y]; ring
  simp only [E,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,I_mul_im,I_mul_re,e]
  ring

theorem normE (v : V n) :
    E v (I • v) = ‖v.1‖ ^ 2 + ‖v.2.1‖ ^ 2 / √2 + ∑ j, ‖v.2.2 j‖ ^ 2 / √2 := by
  have e (a : ℂ) : area a (I * a) = ‖a‖ ^ 2 / √2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp [area,y]; ring
  simp only [E,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,I_mul_im,I_mul_re,e]
  rw [← normSq_eq_norm_sq v.1, normSq_apply]
  ring

theorem positive (v : V n) (hn : v ≠ 0) : 0 < E v (I • v) := by
  rw [normE]
  by_cases h : v.1 = 0
  · by_cases k : v.2.1 = 0
    · obtain ⟨j,hj⟩ := Function.ne_iff.1 fun f => hn (Prod.ext h (Prod.ext k f))
      exact add_pos_of_nonneg_of_pos (by positivity)
        (sum_pos' (fun _ _ => by positivity) ⟨j,mem_univ _,by positivity⟩)
    positivity
  positivity

theorem df_first (a : V n) : fderiv ℂ first (0 : V n) a = (a.1,0,0) := by
  have hf := hasFDerivAt_fst (𝕜 := ℂ) (p := (0 : V n))
  have hg := hasFDerivAt_snd (𝕜 := ℂ) (p := (0 : V n))
  have hd := hf.prodMk ((hf.mul hg.fst).prodMk (hf.fun_smul hg.snd))
  have e := DFunLike.congr_fun hd.fderiv a
  unfold first
  simpa [Pi.mul_def] using! e

theorem df_second (a : V n) : fderiv ℂ second (0 : V n) a = (0,a.2.1,0) := by
  have hf := hasFDerivAt_fst (𝕜 := ℂ) (p := (0 : V n))
  have hg := hasFDerivAt_snd (𝕜 := ℂ) (p := (0 : V n))
  have hd := (hf.mul hg.fst).prodMk (hg.fst.prodMk (hg.fst.fun_smul hg.snd))
  have e := DFunLike.congr_fun hd.fderiv a
  unfold second
  simpa [Pi.mul_def] using! e

theorem lifts_iff (a : V n) : lifts a ↔ a = 0 := by
  constructor
  · rintro ⟨⟨u,rfl⟩,⟨v,hv⟩⟩
    rw [df_second, df_first] at hv
    rw [df_first, ← show 0 = u.1 from congrArg Prod.fst hv]
    rfl
  · rintro rfl
    exact ⟨⟨0, map_zero _⟩,⟨0,map_zero _⟩⟩

/-- No nonzero square period and its quarter-turn both belong to the
rectangular lattice. -/
theorem rect_zero (c : ℂ) (h : rect c) (k : rect (I*c)) : c = 0 := by
  have h0 (x : ℝ) : whole x → whole (x / √2) → x = 0 := fun ⟨a,ha⟩ ⟨b,hb⟩ => by
    rw [div_eq_iff root_pos.ne'] at hb
    by_cases hn : b = 0
    · simpa [hn] using hb
    exact ((irrational_sqrt_two.intCast_mul hn).ne_int a (hb.symm.trans ha)).elim
  exact Complex.ext (h0 _ h.1 (by simpa [y] using k.2)) (h0 _ (by simpa using k.1.neg) h.2)

def axis (c : ℂ) : V n := (c,0,0)

theorem axis_mem (c : ℂ) : periods (axis c : V n) ↔ whole c.re ∧ whole c.im :=
  ⟨fun h => ⟨by simpa [axis] using h.2.2.1.neg, h.2.1⟩, fun h => grid_in ⟨h.1,h.2,r0,fun _ => r0⟩⟩

theorem axis_dual (c : ℂ) : dual periods (axis c : V n) ↔ whole c.re ∧ whole (c.im/2) :=
  (Iff.intro dual_other other_dual).trans (by simp [other,axis,r0,w0])

theorem axis_smul (a b : ℂ) : a • (axis b : V n) = axis (a*b) := by
  simp [axis]

theorem square_image (u : V n) (hu : dual periods u) (hi : dual periods (I • u)) :
    ∃ c : ℂ, u = axis c ∧ whole (c.re/2) ∧ whole (c.im/2) := by
  have h1 := dual_grid hu
  have h2 := dual_grid hi
  have he : u = axis u.1 := Prod.ext rfl (Prod.ext (rect_zero _ h1.2.2.1 h2.2.2.1)
    (funext fun j => rect_zero _ (h1.2.2.2 j) (h2.2.2.2 j)))
  rw [he, axis_smul, axis_dual] at hi
  rw [he, axis_dual] at hu
  exact ⟨u.1, he, by simpa using hi.2, hu.2⟩

theorem nonintegral : ¬whole (1/2) := fun ⟨m, hm⟩ => by
  have : (1 : ℤ) = 2*m := by exact_mod_cast (by linarith : (1 : ℝ) = 2*m)
  omega

theorem split_parity {x z : ℝ} (hx : whole x) (hz : whole z) :
    whole (x/2) ∨ whole (z/2) ∨ whole ((x+z)/2) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hz
  have h (u : ℤ) (he : u%2 = 0) : whole ((u : ℝ)/2) :=
    ⟨u/2, by rw [div_eq_iff two_ne_zero]; exact_mod_cast (by omega : u = u/2*2)⟩
  by_cases ha : a%2 = 0
  · exact .inl (h _ ha)
  by_cases hb : b%2 = 0
  · exact .inr (.inl (h _ hb))
  exact .inr (.inr (by simpa using h (a+b) (by omega)))

/-- Within the four points of order dividing two on the first
elliptic curve, at least one nonzero class lies in the kernel. -/
theorem half_kernel (c : ℂ) (hr : whole (c.re/2)) (hi : whole (c.im/2)) :
    ∃ a : ℂ, ¬periods (axis a : V n) ∧ periods (axis a + axis a : V n) ∧
      dual periods (axis (a*c) : V n) := by
  have dbl (a : ℂ) : (axis a + axis a : V n) = axis (a+a) := by simp [axis]
  simp only [dbl, axis_mem, axis_dual]
  rcases split_parity hi hr with h | h | h <;>
    [refine ⟨1/2, ?_⟩; refine ⟨I/2, ?_⟩; refine ⟨(1+I)/2, ?_⟩] <;>
    refine ⟨by norm_num [nonintegral], by norm_num [w1,w0], ?_⟩ <;>
    [convert And.intro hr h using 2; convert And.intro hi.neg h using 2;
      convert And.intro (hr.sub hi) h using 2] <;>
    norm_num [mul_re,mul_im] <;> ring

theorem torsion (F : V n →ₗ[ℂ] V n) (h : ∀ v, periods v → dual periods (F v)) :
    ∃ v, ¬periods v ∧ periods (v+v) ∧ dual periods (F v) := by
  obtain ⟨c,he,hr,hi⟩ := square_image _ (h (axis 1) ((axis_mem _).2 (by simp [w0,w1])))
    (by simpa using h (I • axis 1) (by rw [axis_smul,mul_one,axis_mem]; simp [w0,w1]))
  obtain ⟨a,hn,hd,hc⟩ := half_kernel (n := n) c hr hi
  refine ⟨a • axis 1, by rwa [axis_smul,mul_one], by rwa [axis_smul,mul_one], ?_⟩
  rwa [map_smul,he,axis_smul]

end
end OMA.S_mo_328671

open OMA.S_mo_328671 in
theorem OMA.solution : type_of% @OMA.S_mo_328671.main := by
  exact fun _ => ⟨per_full, ⟨other_dual (by simp [other,r0,w0]), fun _ _ => dual_sub,
      fun _ h => twice_other (grid_in h), fun _ h => dual_grid (twice_other (grid_in (dual_grid h)))⟩,
    bidual, fun u v => ⟨E_swap u v,E_invariant u v⟩,
    positive, fun u v hu hv => E_double u v ▸ twice_other hv u hu,
    fun u _ hu hv => hv u (grid_in (dual_grid hu)),
    ⟨(LinearEquiv.prodComm ℂ _ _).trans ((LinearEquiv.refl ℂ _).prodCongr (LinearEquiv.neg ℂ)),
      fun v => by
        change _ ↔ dual periods v.2 ∧ dual (dual periods) (-v.1)
        rw [bidual, and_comm]
        refine and_congr_right' ⟨fun hx => ?_, fun hx => ?_⟩ <;> simpa using per_full.2.1 0 _ per_full.1 hx,
      fun v w => by
        change E v.2 (-w.1) + E w.2 (-v.1) = _
        rw [E_neg,E_neg,E_swap v.2,E_swap w.2]
        unfold hyperbolic
        ring⟩,
    lifts_iff, torsion, by
      rintro ⟨F,G,hF,hinj⟩
      obtain ⟨v,hn,_,hk⟩ := torsion G fun v hv => ((hinj v).1 ((bidual v).2 hv)).2
      exact hn ((bidual v).1 ((hinj v).2 ⟨(lifts_iff _).1 (hF v) ▸ per_full.1, hk⟩))⟩
