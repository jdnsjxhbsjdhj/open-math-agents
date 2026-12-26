import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R2

theorem orbit_step :
  let orbit (w k : ℕ) : ℕ × ℕ :=
    Nat.rec (1, 2*w-2) (fun _ p =>
      (p.1+p.2, p.2+(w-4)*(p.1+p.2)+w)) k
  let component (w k : ℕ) := (orbit w k).1
  ∀ (w k : ℕ),
    orbit w (k+1) =
      (component w k + (orbit w k).2,
        (orbit w k).2 + (w - 4) * (component w k + (orbit w k).2) + w) := by
  intro orbit component w k
  simp [orbit, component]

theorem recurrence :
  let orbit (w k : ℕ) : ℕ × ℕ :=
    Nat.rec (1, 2*w-2) (fun _ p =>
      (p.1+p.2, p.2+(w-4)*(p.1+p.2)+w)) k
  let component (w k : ℕ) := (orbit w k).1
  ∀ {w : ℕ} (hw : 4 ≤ w) (k : ℕ),
    component w (k + 2) + component w k = (w - 2) * component w (k + 1) + w := by
  intro orbit component w hw k
  have hnext (i : ℕ) : component w (i+1) = component w i + (orbit w i).2 :=
    congrArg Prod.fst (orbit_step w i)
  have hd : (orbit w (k+1)).2 =
      (orbit w k).2 + (w - 4) * component w (k+1) + w := by
    exact congrArg Prod.snd (orbit_step w k)
  rw [show k + 2 = (k+1)+1 by omega, hnext (k+1), hd]
  have hbase := hnext k
  have hsub : w - 2 = (w - 4) + 2 := by omega
  rw [hsub, Nat.add_mul]
  omega

theorem jump {w a b : ℕ} (ha : 1 < a) (hab : a ≤ b)
    (h : (a+b)^2 = w*(a+1)*(b+1)) :
    ∃ c : ℕ, 1 ≤ c ∧ c < a ∧ (c+a)^2 = w*(c+1)*(a+1) ∧
      c + b + 2*a = w*(a+1) ∧ (b+1)*(c+1) = (a-1)^2 := by
  have hz : ((a : ℤ)+b)^2 = w*((a : ℤ)+1)*((b : ℤ)+1) := by exact_mod_cast h
  let t : ℤ := (w : ℤ) * (a+1) - 2*a - b
  have hp : ((b : ℤ)+1)*(t+1) = ((a : ℤ)-1)^2 := by
    dsimp [t]
    linear_combination -hz
  have hj : (t+a)^2 = (w : ℤ)*(t+1)*(a+1) := by
    dsimp [t]
    linear_combination hz
  have hapos : (1 : ℤ) < a := by exact_mod_cast ha
  have hbpos : (0 : ℤ) < (b : ℤ)+1 := by positivity
  have htpos : 0 < t+1 := by
    by_contra! ht
    have hm := mul_nonpos_of_nonneg_of_nonpos hbpos.le ht
    have hs : 0 < ((a : ℤ)-1)^2 := sq_pos_of_ne_zero (by omega)
    omega
  have htne : t ≠ 0 := by
    intro ht
    rw [ht] at hj
    have he : ((a : ℤ)+1) * ((w : ℤ) - a + 1) = 1 := by
      linear_combination -hj
    have hz : ((a : ℤ)+1) ∣ 1 := ⟨_, he.symm⟩
    have hnat : a+1 ∣ 1 := by exact_mod_cast hz
    have := Nat.dvd_one.mp hnat
    omega
  have htab : t < a := by
    by_contra! ht
    have habz : (a : ℤ) ≤ b := by exact_mod_cast hab
    have hm : ((a : ℤ)+1)^2 ≤ ((b : ℤ)+1)*(t+1) := by
      rw [pow_two]
      exact mul_le_mul (by omega) (by omega) (by positivity) hbpos.le
    nlinarith
  have hcast : (t.toNat : ℤ) = t := Int.toNat_of_nonneg (by omega)
  refine ⟨t.toNat, by omega, by omega, ?_, ?_, ?_⟩
  · rw [← hcast] at hj
    exact_mod_cast hj
  · have ht : (t.toNat : ℤ) + b + 2*a = (w : ℤ)*(a+1) := by
      rw [hcast]
      dsimp [t]
      ring
    exact_mod_cast ht
  · have ha' : (a : ℤ) - 1 = ((a-1 : ℕ) : ℤ) := by omega
    rw [← hcast, ha'] at hp
    exact_mod_cast hp

theorem gap_pos :
  let orbit (w k : ℕ) : ℕ × ℕ :=
    Nat.rec (1, 2*w-2) (fun _ p =>
      (p.1+p.2, p.2+(w-4)*(p.1+p.2)+w)) k
  ∀ {w : ℕ} (hw : 4 ≤ w) (k : ℕ),
    0 < (orbit w k).2 := by
  intro orbit w hw k
  let component (w k : ℕ) := (orbit w k).1
  have hstep (u k : ℕ) : orbit u (k+1) =
      (component u k + (orbit u k).2,
        (orbit u k).2 + (u-4)*(component u k+(orbit u k).2)+u) :=
    orbit_step u k
  cases k with
  | zero =>
    change 0 < 2*w-2
    omega
  | succ k =>
    rw [hstep w k]
    simp only
    omega

theorem component_strict_index :
  let orbit (w k : ℕ) : ℕ × ℕ :=
    Nat.rec (1, 2*w-2) (fun _ p =>
      (p.1+p.2, p.2+(w-4)*(p.1+p.2)+w)) k
  let component (w k : ℕ) := (orbit w k).1
  ∀ {w : ℕ} (hw : 4 ≤ w),
    StrictMono (component w) := by
  intro orbit component w hw
  have hstep (u k : ℕ) : orbit u (k+1) =
      (component u k + (orbit u k).2,
        (orbit u k).2 + (u-4)*(component u k+(orbit u k).2)+u) :=
    orbit_step u k
  apply strictMono_nat_of_lt_succ
  intro k
  change component w k < (orbit w (k+1)).1
  rw [hstep w k]
  exact Nat.lt_add_of_pos_right (gap_pos hw k)

theorem component_pos :
  let orbit (w k : ℕ) : ℕ × ℕ :=
    Nat.rec (1, 2*w-2) (fun _ p =>
      (p.1+p.2, p.2+(w-4)*(p.1+p.2)+w)) k
  let component (w k : ℕ) := (orbit w k).1
  ∀ {w : ℕ} (hw : 4 ≤ w) (k : ℕ),
    0 < component w k := by
  intro orbit component w hw k
  have h := (component_strict_index hw).monotone (Nat.zero_le k)
  change 1 ≤ component w k at h
  omega

theorem product_strict_index :
  let orbit (w k : ℕ) : ℕ × ℕ :=
    Nat.rec (1, 2*w-2) (fun _ p =>
      (p.1+p.2, p.2+(w-4)*(p.1+p.2)+w)) k
  let component (w k : ℕ) := (orbit w k).1
  let product (w k : ℕ) := component w k * component w (k+1)
  ∀ {w : ℕ} (hw : 4 ≤ w),
    StrictMono (product w) := by
  intro orbit component product w hw
  intro i j hij
  have h₁ := component_strict_index hw hij
  have h₂ := component_strict_index hw (Nat.succ_lt_succ hij)
  have hp := component_pos hw (i+1)
  simp only [product]
  exact mul_lt_mul_of_lt_of_le_of_pos_of_nonneg h₁ h₂.le hp (Nat.zero_le _)

theorem orbit_mono_param :
  let orbit (w k : ℕ) : ℕ × ℕ :=
    Nat.rec (1, 2*w-2) (fun _ p =>
      (p.1+p.2, p.2+(w-4)*(p.1+p.2)+w)) k
  let component (w k : ℕ) := (orbit w k).1
  ∀ {w v : ℕ} (hw : 4 ≤ w) (hwv : w < v) (k : ℕ),
    component w k ≤ component v k ∧ (orbit w k).2 < (orbit v k).2 := by
  intro orbit component w v hw hwv k
  have hstep (u k : ℕ) : orbit u (k+1) =
      (component u k + (orbit u k).2,
        (orbit u k).2 + (u-4)*(component u k+(orbit u k).2)+u) :=
    orbit_step u k
  induction k with
  | zero =>
    change 1 ≤ 1 ∧ 2*w-2 < 2*v-2
    omega
  | succ k ih =>
    change (orbit w (k+1)).1 ≤ (orbit v (k+1)).1 ∧
      (orbit w (k+1)).2 < (orbit v (k+1)).2
    rw [hstep w k, hstep v k]
    rcases ih with ⟨ha, hd⟩
    have hn := Nat.add_le_add ha hd.le
    have hm := Nat.mul_le_mul (Nat.sub_le_sub_right hwv.le 4) hn
    exact ⟨hn, by dsimp; omega⟩

theorem component_strict_param :
  let orbit (w k : ℕ) : ℕ × ℕ :=
    Nat.rec (1, 2*w-2) (fun _ p =>
      (p.1+p.2, p.2+(w-4)*(p.1+p.2)+w)) k
  let component (w k : ℕ) := (orbit w k).1
  ∀ {w v : ℕ} (hw : 4 ≤ w) (hwv : w < v) (k : ℕ),
    component w (k+1) < component v (k+1) := by
  intro orbit component w v hw hwv k
  have hstep (u k : ℕ) : orbit u (k+1) =
      (component u k + (orbit u k).2,
        (orbit u k).2 + (u-4)*(component u k+(orbit u k).2)+u) :=
    orbit_step u k
  change (orbit w (k+1)).1 < (orbit v (k+1)).1
  rw [hstep w k, hstep v k]
  have ⟨ha, hd⟩ := orbit_mono_param hw hwv k
  exact Nat.add_lt_add_of_le_of_lt ha hd

theorem product_strict_param :
  let orbit (w k : ℕ) : ℕ × ℕ :=
    Nat.rec (1, 2*w-2) (fun _ p =>
      (p.1+p.2, p.2+(w-4)*(p.1+p.2)+w)) k
  let component (w k : ℕ) := (orbit w k).1
  let product (w k : ℕ) := component w k * component w (k+1)
  ∀ {w v : ℕ} (hw : 4 ≤ w) (hwv : w < v) (k : ℕ),
    product w k < product v k := by
  intro orbit component product w v hw hwv k
  have ha := (orbit_mono_param hw hwv k).1
  have hb := component_strict_param hw hwv k
  have hp := component_pos (w := v) (by omega : 4 ≤ v) k
  simp only [product]
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos ha hb (Nat.zero_le _) hp

theorem index_reverse :
  let orbit (w k : ℕ) : ℕ × ℕ :=
    Nat.rec (1, 2*w-2) (fun _ p =>
      (p.1+p.2, p.2+(w-4)*(p.1+p.2)+w)) k
  let component (w k : ℕ) := (orbit w k).1
  let product (w k : ℕ) := component w k * component w (k+1)
  ∀ {w v i j : ℕ} (hw : 4 ≤ w) (hwv : w < v)
    (he : product w i = product v j),
    j < i := by
  intro orbit component product w v i j hw hwv he
  by_contra! h
  have hn : product w i ≤ product w j := (product_strict_index hw).monotone h
  have hp : product w j < product v j := product_strict_param hw hwv j
  omega

theorem low_parameter {w a b : ℕ} (hw : w < 4) (ha : 1 < a) (hab : a ≤ b)
    (h : (a+b)^2 = w*(a+1)*(b+1)) : a = 5 ∧ b = 7 := by
  have hza : (1 : ℤ) < a := by exact_mod_cast ha
  have hzb : (a : ℤ) ≤ b := by exact_mod_cast hab
  have hz : ((a : ℤ)+b)^2 ≤ 3*((a : ℤ)+1)*((b : ℤ)+1) := by
    exact_mod_cast h.le.trans (Nat.mul_le_mul_right (b+1)
      (Nat.mul_le_mul_right (a+1) (show w ≤ 3 by omega)))
  have ha6 : a ≤ 6 := by
    by_contra! hh
    have hz₁ : (7 : ℤ) ≤ a := by exact_mod_cast hh
    have hp : 0 ≤ ((a : ℤ)-7)*((b : ℤ)-7) := mul_nonneg (by omega) (by omega)
    nlinarith [sq_nonneg ((a : ℤ)-b)]
  obtain ⟨c, hc, _, _, _, hcb⟩ := jump ha hab h
  have hb25 : b < 25 := by
    have hle : b+1 ≤ (b+1)*(c+1) := by
      exact Nat.le_mul_of_pos_right (b+1) (Nat.succ_pos c)
    have hsq : (a-1)^2 ≤ 25 := by
      have hsub : a-1 ≤ 5 := by omega
      simpa using Nat.pow_le_pow_left hsub 2
    omega
  have check : ∀ (x : Fin 7) (y : Fin 25) (v : Fin 4),
      1 < x.val → x.val ≤ 6 → x.val ≤ y.val →
      (x.val + y.val)^2 = v.val * (x.val+1) * (y.val+1) →
      x.val = 5 ∧ y.val = 7 := by decide +kernel
  exact check ⟨a, by omega⟩ ⟨b, hb25⟩ ⟨w, hw⟩ ha ha6 hab h

theorem pair_of_product_35 {a b : ℕ} (ha : 1 < a) (hab : a ≤ b)
    (h : a*b = 35) : a = 5 ∧ b = 7 := by
  have hasq : a*a ≤ 35 := (Nat.mul_le_mul_left a hab).trans_eq h
  have ha6 : a < 6 := by
    by_contra! h6
    have hm : 6*6 ≤ a*a := Nat.mul_le_mul h6 h6
    omega
  have check : ∀ x : Fin 6, 1 < x.val → x.val ∣ 35 → x.val = 5 := by decide +kernel
  have hae := check ⟨a, ha6⟩ ha ⟨b, h.symm⟩
  change a = 5 at hae
  subst a
  exact ⟨rfl, by omega⟩

theorem small_reverse {w v a b c d : ℕ}
    (ha : 0 < a) (hcd : c ≤ d) (hwv : w < v)
    (h₁ : (a+b)^2 = w*(a+1)*(b+1)) (h₂ : (c+d)^2 = v*(c+1)*(d+1))
    (he : a*b = c*d) : c < a := by
  by_contra! hac
  have haZ : (0 : ℤ) < a := by exact_mod_cast ha
  have hacZ : (a : ℤ) ≤ c := by exact_mod_cast hac
  have hcdZ : (c : ℤ) ≤ d := by exact_mod_cast hcd
  have hwvZ : (w : ℤ) < v := by exact_mod_cast hwv
  have heZ : (a : ℤ)*b = (c : ℤ)*d := by exact_mod_cast he
  let n : ℤ := (a : ℤ)*b
  let s : ℤ := (a : ℤ)+b
  let t : ℤ := (c : ℤ)+d
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have hst : t ≤ s := by
    have hmul : (a : ℤ)*(s-t) = ((c : ℤ)-a)*((d : ℤ)-a) := by
      dsimp [s, t]
      linear_combination heZ
    have hnon := mul_nonneg (sub_nonneg.mpr hacZ) (sub_nonneg.mpr (hacZ.trans hcdZ))
    by_contra! hlt
    have hneg := mul_neg_of_pos_of_neg haZ (sub_neg.mpr hlt)
    omega
  have h₁Z : ((a : ℤ)+b)^2 = w*((a : ℤ)+1)*((b : ℤ)+1) := by exact_mod_cast h₁
  have h₂Z : ((c : ℤ)+d)^2 = v*((c : ℤ)+1)*((d : ℤ)+1) := by exact_mod_cast h₂
  have hsrc : s^2 = (w : ℤ)*(n+s+1) := by dsimp [s, n]; linear_combination h₁Z
  have hdst : t^2 = (v : ℤ)*(n+t+1) := by
    dsimp [t, n]
    linear_combination h₂Z - (v : ℤ)*heZ
  have hcross : (s-t)*((s+t)*(n+1)+s*t) = ((w : ℤ)-v)*((n+s+1)*(n+t+1)) := by
    linear_combination (n+t+1)*hsrc - (n+s+1)*hdst
  have hl := mul_nonneg (sub_nonneg.mpr hst) (show 0 ≤ (s+t)*(n+1)+s*t by positivity)
  have hr := mul_neg_of_neg_of_pos (sub_neg.mpr hwvZ)
    (show 0 < (n+s+1)*(n+t+1) by positivity)
  omega

theorem component_parabolic :
  let orbit (w k : ℕ) : ℕ × ℕ :=
    Nat.rec (1, 2*w-2) (fun _ p =>
      (p.1+p.2, p.2+(w-4)*(p.1+p.2)+w)) k
  let component (w k : ℕ) := (orbit w k).1
  ∀ (i : ℕ),
    component 4 i = 2*i^2+4*i+1 := by
  intro orbit component i
  have hstep (u k : ℕ) : orbit u (k+1) =
      (component u k + (orbit u k).2,
        (orbit u k).2 + (u-4)*(component u k+(orbit u k).2)+u) :=
    orbit_step u k
  have h : component 4 i = 2*i^2+4*i+1 ∧ (orbit 4 i).2 = 4*i+6 := by
    induction i with
    | zero => decide
    | succ i ih =>
      change (orbit 4 (i+1)).1 = _ ∧ (orbit 4 (i+1)).2 = _
      rw [hstep 4 i]
      simp only [ih.1, ih.2, Nat.sub_self, zero_mul, add_zero]
      constructor <;> ring
  exact h.1

theorem cubic_components :
  let orbit (w k : ℕ) : ℕ × ℕ :=
    Nat.rec (1, 2*w-2) (fun _ p =>
      (p.1+p.2, p.2+(w-4)*(p.1+p.2)+w)) k
  let component (w k : ℕ) := (orbit w k).1
  ∀ (u : ℕ),
    component (u+4) 1 = 2*u+7 ∧ component (u+4) 2 = 2*u^2+12*u+17 := by
  intro orbit component u
  have h₁ : component (u+4) 1 = 2*u+7 := by
    change 1 + (2*(u+4)-2) = _
    omega
  refine ⟨h₁, ?_⟩
  have hrec := recurrence (show 4 ≤ u+4 by omega) 0
  have hsub : u+4-2 = u+2 := by omega
  change component (u+4) 2 + 1 = (u+4-2)*component (u+4) 1+(u+4) at hrec
  rw [hsub, h₁] at hrec
  nlinarith

theorem cubic_formula :
  let orbit (w k : ℕ) : ℕ × ℕ :=
    Nat.rec (1, 2*w-2) (fun _ p =>
      (p.1+p.2, p.2+(w-4)*(p.1+p.2)+w)) k
  let component (w k : ℕ) := (orbit w k).1
  let product (w k : ℕ) := component w k * component w (k+1)
  ∀ (u : ℕ),
    product (u+4) 1 = (2*u+7)*(2*u^2+12*u+17) := by
  intro orbit component product u
  simp only [product]
  have h₁ : component (u+4) 1 = 2*u+7 := (cubic_components u).1
  have h₂ : component (u+4) 2 = 2*u^2+12*u+17 := (cubic_components u).2
  rw [h₁, show 1+1=2 by decide, h₂]

private theorem third_component :
  let orbit (w k : ℕ) : ℕ × ℕ :=
    Nat.rec (1, 2*w-2) (fun _ p =>
      (p.1+p.2, p.2+(w-4)*(p.1+p.2)+w)) k
  let component (w k : ℕ) := (orbit w k).1
  ∀ (u : ℕ),
    component (u+5) 3 = 2*u^3+22*u^2+78*u+89 := by
  intro orbit component u
  have hrec := recurrence (show 4 ≤ u+5 by omega) 1
  have hsub : u+5-2 = u+3 := by omega
  have h₁ : component (u+5) 1 = 2*(u+1)+7 := (cubic_components (u+1)).1
  have h₂ : component (u+5) 2 = 2*(u+1)^2+12*(u+1)+17 := (cubic_components (u+1)).2
  change component (u+5) 3 + component (u+5) 1 =
    (u+5-2)*component (u+5) 2+(u+5) at hrec
  rw [hsub, h₁, h₂] at hrec
  nlinarith

theorem second_beats_cubic :
  let orbit (w k : ℕ) : ℕ × ℕ :=
    Nat.rec (1, 2*w-2) (fun _ p =>
      (p.1+p.2, p.2+(w-4)*(p.1+p.2)+w)) k
  let component (w k : ℕ) := (orbit w k).1
  let product (w k : ℕ) := component w k * component w (k+1)
  ∀ (u : ℕ),
    product (2*u+9) 1 < product (u+5) 2 := by
  intro orbit component product u
  have hc := cubic_formula (2*u+5)
  change product (2*u+9) 1 = _ at hc
  rw [hc]
  simp only [product]
  have h₂ : component (u+5) 2 = 2*(u+1)^2+12*(u+1)+17 := (cubic_components (u+1)).2
  have h₃ : component (u+5) 3 = 2*u^3+22*u^2+78*u+89 := third_component u
  rw [h₂, show 2+1=3 by decide, h₃]
  have he : (2*(u+1)^2+12*(u+1)+17)*(2*u^3+22*u^2+78*u+89) =
      (2*(2*u+5)+7)*(2*(2*u+5)^2+12*(2*u+5)+17) +
      (4*u^5+76*u^4+538*u^3+1716*u^2+2246*u+600) := by ring
  rw [he]
  exact Nat.lt_add_of_pos_right (by omega)

theorem cubic_parameter_gap :
  let orbit (w k : ℕ) : ℕ × ℕ :=
    Nat.rec (1, 2*w-2) (fun _ p =>
      (p.1+p.2, p.2+(w-4)*(p.1+p.2)+w)) k
  let component (w k : ℕ) := (orbit w k).1
  let product (w k : ℕ) := component w k * component w (k+1)
  ∀ {w v i : ℕ} (hw : 5 ≤ w) (hwv : w < v) (hi : 1 < i)
    (he : product w i = product v 1),
    2*w ≤ v := by
  intro orbit component product w v i hw hwv hi he
  by_contra! h
  obtain ⟨u, rfl⟩ : ∃ u : ℕ, w = u+5 := ⟨w-5, by omega⟩
  have hvl : v ≤ 2*u+9 := by omega
  have h₁ : product v 1 ≤ product (2*u+9) 1 := by
    rcases hvl.eq_or_lt with h' | h'
    · rw [h']
    · exact (product_strict_param (by omega) h' 1).le
  have h₂ : product (2*u+9) 1 < product (u+5) 2 := second_beats_cubic u
  have h₃ : product (u+5) 2 ≤ product (u+5) i :=
    (product_strict_index (show 4 ≤ u+5 by omega)).monotone (show 2 ≤ i by omega)
  omega

theorem orbit_sum_dvd :
  let orbit (w k : ℕ) : ℕ × ℕ :=
    Nat.rec (1, 2*w-2) (fun _ p =>
      (p.1+p.2, p.2+(w-4)*(p.1+p.2)+w)) k
  let component (w k : ℕ) := (orbit w k).1
  ∀ {w : ℕ} (hw : 4 ≤ w) (i : ℕ),
    w ∣ component w i + component w (i+1) := by
  intro orbit component w hw i
  induction i with
  | zero =>
    change w ∣ 1 + (1 + (2*w-2))
    have he : 1 + (1 + (2*w-2)) = w*2 := by omega
    rw [he]
    exact dvd_mul_right w 2
  | succ i ih =>
    change w ∣ component w (i+1) + component w (i+2)
    have hrec : component w (i+2)+component w i = (w-2)*component w (i+1)+w :=
      recurrence hw i
    have he : (component w (i+1) + component w (i+2)) +
        (component w i + component w (i+1)) = w*(component w (i+1)+1) := by
      have hmul : (w-2)*component w (i+1)+2*component w (i+1) = w*component w (i+1) := by
        rw [← Nat.add_mul, show w-2+2=w by omega]
      have hwr : w*(component w (i+1)+1) = w*component w (i+1)+w := by ring
      omega
    apply (Nat.dvd_add_iff_left ih).mpr
    rw [he]
    exact dvd_mul_right _ _

theorem triangular_index {w a b : ℕ} (hw : 0 < w) (ha : 0 < a)
    (hs : w ∣ a+b) (h : (a+b)^2 = w*(a+1)*(b+1)) :
    ∃ t : ℕ, 0 < t ∧ a+b = w*t ∧ a*b+1 = w*t*(t-1) := by
  obtain ⟨t, ht⟩ := hs
  have htpos : 0 < t := by
    by_contra! ht0
    have : t = 0 := by omega
    simp [this] at ht
    omega
  have hprod : w*((a+b)*t) = w*((a+1)*(b+1)) := by
    calc
      _ = (a+b)*(w*t) := by ring
      _ = (a+b)^2 := by rw [← ht]; ring
      _ = _ := by rw [h, Nat.mul_assoc]
  have hcancel := Nat.eq_of_mul_eq_mul_left hw hprod
  have hstep : (a+b)*(t-1) + (a+b) = (a+b)*t := by
    rw [← Nat.mul_succ]
    change (a+b)*(t-1+1) = _
    rw [show t-1+1=t by omega]
  have hexpand : (a+1)*(b+1) = a*b+a+b+1 := by ring
  rw [hexpand] at hcancel
  refine ⟨t, htpos, ht, ?_⟩
  rw [← ht]
  omega

theorem sum_lower :
  let orbit (w k : ℕ) : ℕ × ℕ :=
    Nat.rec (1, 2*w-2) (fun _ p =>
      (p.1+p.2, p.2+(w-4)*(p.1+p.2)+w)) k
  let component (w k : ℕ) := (orbit w k).1
  ∀ {w j : ℕ} (hw : 4 ≤ w) (hj : 0 < j),
    w*w ≤ component w j + component w (j+1) := by
  intro orbit component w j hw hj
  have hmon := (component_strict_index hw).monotone
  apply le_trans _ (Nat.add_le_add (hmon (show 1 ≤ j by omega)) (hmon (show 2 ≤ j+1 by omega)))
  obtain ⟨u, rfl⟩ : ∃ u : ℕ, w = u+4 := ⟨w-4, by omega⟩
  rw [(cubic_components u).1, (cubic_components u).2]
  nlinarith

theorem distinct_square_class {w v t u : ℕ} (hw : 0 < w) (hwv : w < v)
    (ht : 0 < t) (hu : v ≤ u)
    (h : w*t*(t-1) = v*u*(u-1)) : ∀ p : ℕ, w*v ≠ p^2 := by
  intro p hp
  have hup : 0 < u := by omega
  have hpw : w < p := by
    by_contra! hh
    have hmul := Nat.mul_le_mul hh hh
    have hl := Nat.mul_lt_mul_of_pos_left hwv hw
    rw [pow_two] at hp
    omega
  have hpv : p ≤ v := by
    by_contra! hh
    have hmul := Nat.mul_lt_mul_of_pos_left hh (show 0 < p by omega)
    have hl := Nat.mul_le_mul_right v (show w ≤ p by omega)
    rw [pow_two] at hp
    omega
  have hwZ : (0 : ℤ) < w := by exact_mod_cast hw
  have hpZ : ((p : ℤ)^2) = w*v := by exact_mod_cast hp.symm
  have htZ : (1 : ℤ) ≤ t := by exact_mod_cast ht
  have huZ : (p : ℤ) ≤ u := by exact_mod_cast hpv.trans hu
  have huuZ : (1 : ℤ) ≤ u := by exact_mod_cast hup
  have hpwZ : (w : ℤ) < p := by exact_mod_cast hpw
  have heZ : (w : ℤ)*t*((t : ℤ)-1) = (v : ℤ)*u*((u : ℤ)-1) := by
    have htcast : ((t-1 : ℕ) : ℤ) = (t : ℤ)-1 := by omega
    have hucast : ((u-1 : ℕ) : ℤ) = (u : ℤ)-1 := by omega
    rw [← htcast, ← hucast]
    exact_mod_cast h
  let A : ℤ := (w : ℤ)*(2*t-1)
  let B : ℤ := (p : ℤ)*(2*u-1)
  have hA : 0 ≤ A := by dsimp [A]; exact mul_nonneg hwZ.le (by omega)
  have hB : (p : ℤ)^2 ≤ B := by
    dsimp [B]
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hdiff : (B-A)*(B+A) = (p : ℤ)^2-(w : ℤ)^2 := by
    dsimp [A, B]
    linear_combination -4*(w : ℤ)*heZ + 4*(u : ℤ)*((u : ℤ)-1)*hpZ
  have hsq : (w : ℤ)^2 < (p : ℤ)^2 := by
    exact_mod_cast Nat.pow_lt_pow_left hpw (by decide : 2 ≠ 0)
  have hpos : 0 < B-A := by
    by_contra! hn
    have hh := mul_nonpos_of_nonpos_of_nonneg hn (show 0 ≤ B+A by nlinarith)
    omega
  have hh : B+A ≤ (B-A)*(B+A) := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (show 1 ≤ B-A by omega) (show 0 ≤ B+A by nlinarith)
  have hw_sq : 0 < (w : ℤ)^2 := sq_pos_of_pos hwZ
  omega

theorem orbit_valid :
  let orbit (w k : ℕ) : ℕ × ℕ :=
    Nat.rec (1, 2*w-2) (fun _ p =>
      (p.1+p.2, p.2+(w-4)*(p.1+p.2)+w)) k
  let component (w k : ℕ) := (orbit w k).1
  ∀ {w : ℕ} (hw : 4 ≤ w) (i : ℕ),
    (component w i + component w (i+1))^2 =
      w*(component w i+1)*(component w (i+1)+1) := by
  intro orbit component w hw i
  induction i with
  | zero =>
    have hb : component w 1 + 1 = 2*w := by
      change 1 + (2*w-2) + 1 = _
      omega
    change (1 + component w 1)^2 = w*(1+1)*(component w 1+1)
    rw [Nat.add_comm 1, hb]
    ring
  | succ i ih =>
    let a := component w i
    let b := component w (i+1)
    let c := component w (i+2)
    have hrec : c + a = (w-2)*b+w := recurrence hw i
    have hrecZ : (c : ℤ)+a = ((w-2 : ℕ) : ℤ)*b+w := by exact_mod_cast hrec
    have hsub : ((w-2 : ℕ) : ℤ) = (w : ℤ)-2 := by omega
    rw [hsub] at hrecZ
    have hc : (c : ℤ) = (w : ℤ)*(b+1)-2*b-a := by linear_combination hrecZ
    have hbase : (a+b)^2 = w*(a+1)*(b+1) := ih
    have hbaseZ : ((a : ℤ)+b)^2 = (w : ℤ)*(a+1)*(b+1) := by exact_mod_cast hbase
    have hnew : ((b : ℤ)+c)^2 = (w : ℤ)*(b+1)*(c+1) := by
      rw [hc]
      linear_combination hbaseZ
    change (b+c)^2 = w*(b+1)*(c+1)
    exact_mod_cast hnew

theorem orbit_triangular :
  let orbit (w k : ℕ) : ℕ × ℕ :=
    Nat.rec (1, 2*w-2) (fun _ p =>
      (p.1+p.2, p.2+(w-4)*(p.1+p.2)+w)) k
  let component (w k : ℕ) := (orbit w k).1
  let product (w k : ℕ) := component w k * component w (k+1)
  ∀ {w : ℕ} (hw : 4 ≤ w) (i : ℕ),
    ∃ t : ℕ, 0 < t ∧ component w i + component w (i+1) = w*t ∧
      product w i+1 = w*t*(t-1) := by
  intro orbit component product w hw i
  exact triangular_index (by omega) (component_pos hw i) (orbit_sum_dvd hw i) (orbit_valid hw i)

theorem collision_square_class :
  let orbit (w k : ℕ) : ℕ × ℕ :=
    Nat.rec (1, 2*w-2) (fun _ p =>
      (p.1+p.2, p.2+(w-4)*(p.1+p.2)+w)) k
  let component (w k : ℕ) := (orbit w k).1
  let product (w k : ℕ) := component w k * component w (k+1)
  ∀ {w v i j : ℕ} (hw : 4 ≤ w) (hwv : w < v) (hj : 0 < j)
    (he : product w i = product v j),
    ∀ p : ℕ, w*v ≠ p^2 := by
  intro orbit component product w v i j hw hwv hj he
  have hv : 4 ≤ v := by omega
  obtain ⟨t, htpos, _, ht⟩ := orbit_triangular hw i
  obtain ⟨u, _, hsum, hu⟩ := orbit_triangular hv j
  have hb := sum_lower hv hj
  rw [hsum] at hb
  change product w i+1 = w*t*(t-1) at ht
  change product v j+1 = v*u*(u-1) at hu
  have hbound := Nat.le_of_mul_le_mul_left hb (by omega : 0 < v)
  have htri : w*t*(t-1) = v*u*(u-1) := by rw [← ht, ← hu, he]
  exact distinct_square_class (by omega) hwv htpos hbound htri

private theorem lower_sum_after_cubic :
  let orbit (w k : ℕ) : ℕ × ℕ :=
    Nat.rec (1, 2*w-2) (fun _ p =>
      (p.1+p.2, p.2+(w-4)*(p.1+p.2)+w)) k
  let component (w k : ℕ) := (orbit w k).1
  ∀ {w i : ℕ} (hw : 4 ≤ w) (hi : 1 < i),
    w*(2*w+2) < component w i + component w (i+1) := by
  intro orbit component w i hw hi
  have hmon : Monotone (component w) := (component_strict_index hw).monotone
  apply lt_of_lt_of_le _ (Nat.add_le_add (hmon (show 2 ≤ i by omega)) (hmon (show 3 ≤ i+1 by omega)))
  obtain ⟨u, rfl⟩ : ∃ u : ℕ, w = u+4 := ⟨w-4, by omega⟩
  have h₁ : component (u+4) 1 = 2*u+7 := (cubic_components u).1
  have h₂ : component (u+4) 2 = 2*u^2+12*u+17 := (cubic_components u).2
  have hrec : component (u+4) 3 + component (u+4) 1 =
      (u+4-2)*component (u+4) 2+(u+4) := recurrence (show 4 ≤ u+4 by omega) 1
  have hsub : u+4-2 = u+2 := by omega
  rw [hsub, h₁, h₂] at hrec
  rw [h₂]
  nlinarith [sq_nonneg u, Nat.zero_le (u^3)]

theorem collision_cofactor_composite :
  let orbit (w k : ℕ) : ℕ × ℕ :=
    Nat.rec (1, 2*w-2) (fun _ p =>
      (p.1+p.2, p.2+(w-4)*(p.1+p.2)+w)) k
  let component (w k : ℕ) := (orbit w k).1
  let product (w k : ℕ) := component w k * component w (k+1)
  let sumQuotient (w k : ℕ) := (component w k + component w (k+1)) / w
  ∀ {w v i j : ℕ} (hw : 4 ≤ w) (hwv : w < v)
    (hj : 0 < j) (hji : j < i) (he : product w i = product v j),
    ¬ Nat.Prime (sumQuotient w i-1) := by
  intro orbit component product sumQuotient w v i j hw hwv hj hji he
  have h4 : 4 ≤ v := by omega
  obtain ⟨t, _, hts, hNt⟩ := orbit_triangular hw i
  obtain ⟨u, hu, hus, hNu⟩ := orbit_triangular h4 j
  have hT := lower_sum_after_cubic hw (show 1 < i by omega)
  rw [hts] at hT
  have ht : 2*w+2 < t := lt_of_mul_lt_mul_left hT (Nat.zero_le _)
  have hb := sum_lower h4 hj
  rw [hus] at hb
  have hbound := Nat.le_of_mul_le_mul_left hb (by omega : 0 < v)
  change product w i+1 = w*t*(t-1) at hNt
  change product v j+1 = v*u*(u-1) at hNu
  have hN : w*t*(t-1) = v*u*(u-1) := by rw [← hNt, ← hNu, he]
  have hlt : u < t-1 := by
    by_contra! hn
    have hle : v*(t-1)*(t-2) ≤ v*u*(u-1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left v hn) (by omega)
    have hwt : w*t < v*(t-2) := by
      calc
        _ = w*(t-2)+2*w := by
          have ht' : t-2+2 = t := by omega
          conv_lhs => rw [← ht']
          ring
        _ < w*(t-2)+(t-2) := by omega
        _ = (w+1)*(t-2) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    have hgt : w*t*(t-1) < v*(t-1)*(t-2) := by
      calc
        _ < (v*(t-2))*(t-1) := Nat.mul_lt_mul_of_pos_right hwt (by omega)
        _ = _ := by ring
    omega
  have hq : sumQuotient w i = t := by
    simp only [sumQuotient]
    rw [hts, Nat.mul_div_cancel_left _ (show 0 < w by omega)]
  rw [hq]
  intro hp
  have hd : t-1 ∣ v*u*(u-1) := by rw [← hN]; exact dvd_mul_left _ _
  rcases hp.dvd_mul.mp hd with hdiv | hdiv
  · rcases hp.dvd_mul.mp hdiv with hdiv' | hdiv'
    · have hh := Nat.le_of_dvd (by omega : 0 < v) hdiv'
      omega
    · have hh := Nat.le_of_dvd hu hdiv'
      omega
  · have hh := Nat.le_of_dvd (by omega : 0 < u-1) hdiv
    omega

private theorem parabolic_sum_quotient :
  let orbit (w k : ℕ) : ℕ × ℕ :=
    Nat.rec (1, 2*w-2) (fun _ p =>
      (p.1+p.2, p.2+(w-4)*(p.1+p.2)+w)) k
  let component (w k : ℕ) := (orbit w k).1
  let sumQuotient (w k : ℕ) := (component w k + component w (k+1)) / w
  ∀ (i : ℕ),
    sumQuotient 4 i - 1 = i^2+3*i+1 := by
  intro orbit component sumQuotient i
  have hs : component 4 i + component 4 (i+1) = 4*(i^2+3*i+1+1) := by
    have h₁ : component 4 i = 2*i^2+4*i+1 := component_parabolic i
    have h₂ : component 4 (i+1) = 2*(i+1)^2+4*(i+1)+1 := component_parabolic (i+1)
    rw [h₁, h₂]
    ring
  simp only [sumQuotient]
  rw [hs, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
  omega

-- Vieta descent places each ordered pair on the orbit of its parameter.
def H1 : Prop :=
  let orbit (w k : ℕ) : ℕ × ℕ :=
    Nat.rec (1, 2*w-2) (fun _ p =>
      (p.1+p.2, p.2+(w-4)*(p.1+p.2)+w)) k
  let component (w k : ℕ) := (orbit w k).1
  ∀ w a b : ℕ, 4 ≤ w → 1 ≤ a → a ≤ b →
    (a+b)^2 = w*(a+1)*(b+1) →
    ∃ k : ℕ, component w k = a ∧ component w (k+1) = b

-- Parameter four gives a parabolic orbit.
def H2 : Prop :=
  let orbit (w k : ℕ) : ℕ × ℕ :=
    Nat.rec (1, 2*w-2) (fun _ p =>
      (p.1+p.2, p.2+(w-4)*(p.1+p.2)+w)) k
  let component (w k : ℕ) := (orbit w k).1
  let product (w k : ℕ) := component w k * component w (k+1)
  ∀ v i j : ℕ, 5 ≤ v → 0 < j → j < i →
    (∀ p : ℕ, 4*v ≠ p^2) → ¬ Nat.Prime (i^2+3*i+1) →
    component v j < 2*i^2+4*i+1 →
    1 < Nat.gcd (2*i^2+4*i+1) (component v j) →
    (2*i^2+4*i+1)*(2*(i+1)^2+4*(i+1)+1) ≠ product v j

-- The first nontrivial pair of the larger parameter gives a cubic product.
def H3 : Prop :=
  let orbit (w k : ℕ) : ℕ × ℕ :=
    Nat.rec (1, 2*w-2) (fun _ p =>
      (p.1+p.2, p.2+(w-4)*(p.1+p.2)+w)) k
  let component (w k : ℕ) := (orbit w k).1
  let product (w k : ℕ) := component w k * component w (k+1)
  let sumQuotient (w k : ℕ) := (component w k + component w (k+1)) / w
  ∀ w v i : ℕ, 5 ≤ w → 2*w ≤ v → 1 < i →
    (∀ p : ℕ, w*v ≠ p^2) → ¬ Nat.Prime (sumQuotient w i-1) →
    component v 1 < component w i →
    1 < Nat.gcd (component w i) (component v 1) →
    product w i ≠ product v 1

-- Both pairs lie beyond the first nontrivial pair of their orbits.
def H4 : Prop :=
  let orbit (w k : ℕ) : ℕ × ℕ :=
    Nat.rec (1, 2*w-2) (fun _ p =>
      (p.1+p.2, p.2+(w-4)*(p.1+p.2)+w)) k
  let component (w k : ℕ) := (orbit w k).1
  let product (w k : ℕ) := component w k * component w (k+1)
  let sumQuotient (w k : ℕ) := (component w k + component w (k+1)) / w
  ∀ w v i j : ℕ, 5 ≤ w → w < v → 1 < j → j < i →
    (∀ p : ℕ, w*v ≠ p^2) → ¬ Nat.Prime (sumQuotient w i-1) →
    component v j < component w i →
    1 < Nat.gcd (component w i) (component v j) →
    product w i ≠ product v j

section Proof

private theorem no_distinct_parameter :
  let orbit (w k : ℕ) : ℕ × ℕ :=
    Nat.rec (1, 2*w-2) (fun _ p =>
      (p.1+p.2, p.2+(w-4)*(p.1+p.2)+w)) k
  let component (w k : ℕ) := (orbit w k).1
  let product (w k : ℕ) := component w k * component w (k+1)
  ∀ (hpara : H2) (hcubic : H3) (hsparse : H4)
    {w v i j : ℕ} (hw : 4 ≤ w) (hvw : w < v) (hj : 0 < j)
    (hsmall : component v j < component w i)
    (hgcd : 1 < Nat.gcd (component w i) (component v j))
    (he : product w i = product v j),
    False := by
  intro orbit component product hpara hcubic hsparse w v i j hw hvw hj hsmall hgcd he
  have hji := index_reverse hw hvw he
  have hsq := collision_square_class hw hvw hj he
  have hprime := collision_cofactor_composite hw hvw hj hji he
  by_cases hwsmall : w = 4
  · subst w
    rw [parabolic_sum_quotient] at hprime
    have h₁ : component 4 i = 2*i^2+4*i+1 := component_parabolic i
    have h₂ : component 4 (i+1) = 2*(i+1)^2+4*(i+1)+1 := component_parabolic (i+1)
    rw [h₁] at hsmall hgcd
    change component 4 i * component 4 (i+1) = product v j at he
    rw [h₁, h₂] at he
    exact hpara v i j (by omega) hj hji hsq hprime hsmall hgcd he
  by_cases hjone : j = 1
  · subst j
    have hgap := cubic_parameter_gap (by omega : 5 ≤ w) hvw hji he
    exact hcubic w v i (by omega) hgap hji hsq hprime hsmall hgcd he
  exact hsparse w v i j (by omega) hvw (by omega) hji hsq hprime hsmall hgcd he

private theorem same_small :
  ∀ (hrep : H1) (hpara : H2) (hcubic : H3) (hsparse : H4)
    {w v a b c d : ℕ} (ha : 1 < a) (hc : 1 < c) (hab : a ≤ b) (hcd : c ≤ d)
    (h₁ : (a+b)^2 = w*(a+1)*(b+1)) (h₂ : (c+d)^2 = v*(c+1)*(d+1))
    (he : a*b = c*d) (hgcd : 1 < Nat.gcd a c),
    a = c := by
  intro hrep hpara hcubic hsparse w v a b c d ha hc hab hcd h₁ h₂ he hgcd
  let orbit (w k : ℕ) : ℕ × ℕ :=
    Nat.rec (1, 2*w-2) (fun _ p =>
      (p.1+p.2, p.2+(w-4)*(p.1+p.2)+w)) k
  let component (w k : ℕ) := (orbit w k).1
  let product (w k : ℕ) := component w k * component w (k+1)
  by_cases hw : w < 4
  · obtain ⟨rfl, rfl⟩ := low_parameter hw ha hab h₁
    exact (pair_of_product_35 hc hcd he.symm).1.symm
  by_cases hv : v < 4
  · obtain ⟨rfl, rfl⟩ := low_parameter hv hc hcd h₂
    exact (pair_of_product_35 ha hab he).1
  obtain ⟨i, hi, hi'⟩ := hrep w a b (by omega) (by omega) hab h₁
  obtain ⟨j, hj, hj'⟩ := hrep v c d (by omega) (by omega) hcd h₂
  change component w i = a at hi
  change component w (i+1) = b at hi'
  change component v j = c at hj
  change component v (j+1) = d at hj'
  have hpos {k u e : ℕ} (h : 1 < e) (hk : component u k = e) : 0 < k := by
    cases k with
    | zero =>
      change 1 = e at hk
      omega
    | succ k => exact Nat.succ_pos k
  have hi_pos := hpos ha hi
  have hj_pos := hpos hc hj
  have heq : product w i = product v j := by simpa [product, hi, hi', hj, hj'] using he
  have hg : 1 < Nat.gcd (component w i) (component v j) := by simpa [hi, hj] using hgcd
  rcases lt_trichotomy w v with hlt | heqwv | hgt
  · have hgood := small_reverse (by omega : 0 < a) hcd hlt h₁ h₂ he
    have hsmall : component v j < component w i := by simpa [hi, hj] using hgood
    exact (no_distinct_parameter hpara hcubic hsparse (by omega) hlt hj_pos hsmall hg heq).elim
  · subst v
    have hij := (product_strict_index (by omega : 4 ≤ w)).injective heq
    exact hi.symm.trans (hij ▸ hj)
  · rw [Nat.gcd_comm] at hg
    have hgood := small_reverse (by omega : 0 < c) hab hgt h₂ h₁ he.symm
    have hsmall : component w i < component v j := by simpa [hi, hj] using hgood
    exact (no_distinct_parameter hpara hcubic hsparse (by omega) hgt hi_pos hsmall hg heq.symm).elim

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1.H2 := by
  intro hrep hpara hcubic hsparse g x y z hg hx hy _ hne hab hcd _ hd₁ hd₂
  obtain ⟨w, hw⟩ := hd₁
  obtain ⟨v, hv⟩ := hd₂
  have hw' : (g*x+y*z)^2 = w*(g*x+1)*(y*z+1) := by rw [hw]; ring
  have hv' : (g*y+x*z)^2 = v*(g*y+1)*(x*z+1) := by rw [hv]; ring
  have hmul (u : ℕ) (hu : 0 < u) : 1 < g*u := by
    have hle := Nat.mul_le_mul_left g (show 1 ≤ u by omega)
    simp only [Nat.mul_one] at hle
    omega
  have hdvd : g ∣ Nat.gcd (g*x) (g*y) :=
    Nat.dvd_gcd (dvd_mul_right g x) (dvd_mul_right g y)
  have hgcd := hg.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by positivity)) hdvd)
  have he : g*x*(y*z) = g*y*(x*z) := by ring
  have hsame := same_small hrep hpara hcubic hsparse (hmul x hx) (hmul y hy)
    hab hcd hw' hv' he hgcd
  exact (hne (Nat.eq_of_mul_eq_mul_left (by omega) hsame)).elim

end Proof

end OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R2
