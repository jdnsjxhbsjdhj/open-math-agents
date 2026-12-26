import OMAReductions.R_oeis_a048820_R1_H3_R13

/-! Two distinct crossings force a discarded dyadic interval that survives all later Farey subdivisions. Credit: @Oceanswave. -/
open private OMA.R_oeis_a048820_R1.right_branch OMA.R_oeis_a048820_R1.branch_value from OMAReductions.R_oeis_a048820_R1
-- Credit: @Oceanswave.
-- The compactness argument for the range comes from the project's proof of R1.H2.
namespace CapturedTuple
open Set OMA.S_oeis_a048820
private lemma minkRange {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) :
    ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1 := by
  have low (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
      ∃ t ∈ Icc (0 : ℝ) 1, f x = f t / 2 := by
    have hd : 0 < 1 - x := by linarith
    let t := x / (1 - x)
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hx0 hd.le, (div_le_iff₀ hd).2 (by linarith)⟩
    refine ⟨t, ht, ?_⟩
    have he : t / (1 + t) = x := by
      apply (div_eq_iff (by linarith [ht.1] : 1 + t ≠ 0)).2
      dsimp [t]; field_simp; ring
    simpa only [he] using hf.2.2.2.2 t ht
  obtain ⟨m, hm, hm'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by norm_num)) hf.1
  have mx := isMaxOn_iff.mp hm'
  have hle1 : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ 1 := by
    suffices h : f m ≤ 1 from fun x hx => (mx x hx).trans h
    by_cases hh : m ≤ 1 / 2
    · obtain ⟨t, ht, he⟩ := low m hm.1 hh
      linarith [mx t ht]
    · obtain ⟨t, ht, he⟩ := low (1 - m) (by linarith [hm.2]) (by linarith)
      have hmst := mx (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      linarith [hf.2.2.2.1 m hm, hf.2.2.2.1 t ht]
  intro x hx
  have h1 := hle1 x hx
  have h2 := hle1 (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hs := hf.2.2.2.1 x hx
  exact ⟨by linarith, h1⟩


abbrev Cell := ℕ × ℕ × ℕ × ℕ × ℕ

def left (u : Cell) : Cell := ⟨u.1,u.2.1,u.1+u.2.2.1,u.2.1+u.2.2.2.1,2*u.2.2.2.2⟩
def right (u : Cell) : Cell := ⟨u.1+u.2.2.1,u.2.1+u.2.2.2.1,u.2.2.1,u.2.2.2.1,2*u.2.2.2.2+1⟩
def possible (n : ℕ) (u : Cell) : Bool :=
  decide (u.2.2.2.2*(12*u.2.2.2.1-5*u.2.2.1) ≤ 2^n*(4*u.2.2.2.1+u.2.2.1) ∧
    2^n*(4*u.2.1+u.1) ≤ (u.2.2.2.2+1)*(12*u.2.1-5*u.1))

def live : ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    Nat.rec [(0,1,1,1,0)] fun n prev =>
      (prev.flatMap fun (a,b,c,d,j) =>
        [(a,b,a+c,b+d,2*j),(a+c,b+d,c,d,2*j+1)]).filter fun (a,b,c,d,j) =>
        decide (j*(12*d-5*c) ≤ 2^(n+1)*(4*d+c) ∧
          2^(n+1)*(4*b+a) ≤ (j+1)*(12*b-5*a))

def encodes (f : ℝ → ℝ) (x : ℝ) (n : ℕ) (u : Cell) : Prop :=
  0<u.2.1 ∧ 0<u.2.2.2.1 ∧ u.1≤u.2.1 ∧ u.2.2.1≤u.2.2.2.1 ∧ u.1*u.2.2.2.1≤u.2.1*u.2.2.1 ∧
  ∃ z ∈ Icc (0:ℝ) 1,
    (1-z)*((u.1:ℝ)-x*u.2.1)+z*((u.2.2.1:ℝ)-x*u.2.2.2.1)=0 ∧
    (2:ℝ)^n*f x = u.2.2.2.2 + f z

private theorem splitParam (f : ℝ → ℝ) (hf : IsMinkowskiQuestionMark f)
    (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) :
    (∃ t ∈ Icc (0:ℝ) 1, z*(1+t)=t ∧ 2*f z=f t) ∨
    (∃ t ∈ Icc (0:ℝ) 1, z*(2-t)=1 ∧ 2*f z=1+f t) := by
  have lower (v : ℝ) (h : v ∈ Icc (0:ℝ) (1/2)) :
      ∃ t ∈ Icc (0:ℝ) 1, v*(1+t)=t ∧ 2*f v=f t := by
    have hpos : 0<1-v := by linarith [h.2]
    let t := v/(1-v)
    have ht : t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg h.1 hpos.le,
      (div_le_one hpos).2 (by linarith [h.2])⟩
    have mult : t*(1-v)=v := div_mul_cancel₀ _ hpos.ne'
    have prod : v*(1+t)=t := by nlinarith
    have back : t/(1+t)=v := (div_eq_iff (by linarith [ht.1])).2 prod.symm
    have hv := hf.2.2.2.2 t ht
    rw [back] at hv
    exact ⟨t,ht,prod,by linarith⟩
  by_cases h : z≤1/2
  · exact Or.inl (lower z ⟨hz.1,h⟩)
  · obtain ⟨t,ht,prod,value⟩ := lower (1-z) ⟨by linarith [hz.2],by linarith⟩
    exact Or.inr ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,
      by nlinarith,by linarith [hf.2.2.2.1 z hz,hf.2.2.2.1 t ht]⟩

private theorem refineCell {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {x : ℝ} {n : ℕ} {u : Cell} (h : encodes f x n u) :
    encodes f x (n+1) (left u) ∨ encodes f x (n+1) (right u) := by
  obtain ⟨hb,hd,ha,hc,ordered,z,hz,bal,value⟩ := h
  rcases splitParam f hf z hz with ⟨t,ht,prod,out⟩|⟨t,ht,prod,out⟩
  · left
    refine ⟨hb,by dsimp [left];omega,ha,Nat.add_le_add ha hc,?_,t,ht,?_,?_⟩
    · dsimp [left]; nlinarith
    · dsimp [left]; push_cast
      linear_combination (1+t)*bal + ((u.1:ℝ)-x*u.2.1-((u.2.2.1:ℝ)-x*u.2.2.2.1))*prod
    · dsimp [left]; push_cast; rw [pow_succ]
      linear_combination 2*value + out
  · right
    refine ⟨by dsimp [right];omega,hd,Nat.add_le_add ha hc,hc,?_,t,ht,?_,?_⟩
    · dsimp [right]; nlinarith
    · dsimp [right]; push_cast
      linear_combination (2-t)*bal + ((u.1:ℝ)-x*u.2.1-((u.2.2.1:ℝ)-x*u.2.2.2.1))*prod
    · dsimp [right]; push_cast; rw [pow_succ]
      linear_combination 2*value + out

private theorem bounds {f : ℝ → ℝ} {x : ℝ} {n : ℕ} {u : Cell}
    (h : encodes f x n u) : (u.1:ℝ) ≤ x*u.2.1 ∧ x*u.2.2.2.1 ≤ u.2.2.1 := by
  obtain ⟨hb,hd,_,_,order,z,hz,eq,_⟩ := h
  have bp : 0 < (u.2.1:ℝ) := by exact_mod_cast hb
  have dp : 0 < (u.2.2.2.1:ℝ) := by exact_mod_cast hd
  have ord : (u.1:ℝ)*u.2.2.2.1 ≤ (u.2.1:ℝ)*u.2.2.1 := by exact_mod_cast order
  let l : ℝ := u.1-x*u.2.1
  let r : ℝ := u.2.2.1-x*u.2.2.2.1
  have ord' : u.2.2.2.1*l ≤ u.2.1*r := by dsimp [l,r]; nlinarith
  have avg : (1-z)*l+z*r=0 := eq
  have z0 := hz.1
  have z1 := hz.2
  constructor
  · by_contra! lt
    have lp : 0<l := sub_pos.mpr lt
    have rp : 0<r := pos_of_mul_pos_right ((mul_pos dp lp).trans_le ord') bp.le
    by_cases zero : z=0
    · subst z; simp at avg; linarith
    · nlinarith [mul_pos (lt_of_le_of_ne z0 (Ne.symm zero)) rp, mul_nonneg (sub_nonneg.mpr z1) lp.le]
  · by_contra! lt
    have rn : r<0 := sub_neg.mpr lt
    have ln : l<0 := neg_of_mul_neg_right (ord'.trans_lt (mul_neg_of_pos_of_neg bp rn)) dp.le
    by_cases one : z=1
    · subst z; simp at avg; linarith
    · nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr (lt_of_le_of_ne z1 one)) ln,
        mul_nonpos_of_nonneg_of_nonpos z0 rn.le]

private theorem checkPossible {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (cross : f x = (4+x)/(12-5*x))
    {n : ℕ} {u : Cell} (h : encodes f x n u) : possible n u = true := by
  obtain ⟨blo,dhi⟩ := bounds h
  obtain ⟨hb,hd,ha,hc,_,z,hz,_,val⟩ := h
  have pos := (minkRange hf x hx).1
  obtain ⟨flo,fhi⟩ := minkRange hf z hz
  have eq : f x*(12-5*x) = 4+x := (eq_div_iff (show (12:ℝ)-5*x ≠ 0 by linarith [hx.2])).mp cross
  have lb : 4*u.2.1+(u.1:ℝ) ≤ f x*(12*u.2.1-5*u.1) := by
    nlinarith [mul_nonneg pos (sub_nonneg.mpr blo),congrArg (· * (u.2.1:ℝ)) eq]
  have ub : f x*(12*u.2.2.2.1-5*u.2.2.1) ≤ 4*u.2.2.2.1+(u.2.2.1:ℝ) := by
    nlinarith [mul_nonneg pos (sub_nonneg.mpr dhi),congrArg (· * (u.2.2.2.1:ℝ)) eq]
  have ba : 5*u.1 ≤ 12*u.2.1 := by omega
  have dc : 5*u.2.2.1 ≤ 12*u.2.2.2.1 := by omega
  have ba' : (0:ℝ) ≤ 12*u.2.1-5*u.1 := sub_nonneg.mpr (by exact_mod_cast ba)
  have dc' : (0:ℝ) ≤ 12*u.2.2.2.1-5*u.2.2.1 := sub_nonneg.mpr (by exact_mod_cast dc)
  have p : (0:ℝ) ≤ 2^n := by positivity
  have low : (u.2.2.2.2:ℝ)*(12*u.2.2.2.1-5*u.2.2.1) ≤ 2^n*(4*u.2.2.2.1+u.2.2.1) := calc
    _ ≤ (2^n*f x)*(12*u.2.2.2.1-5*u.2.2.1) := mul_le_mul_of_nonneg_right (by linarith) dc'
    _ = 2^n*(f x*(12*u.2.2.2.1-5*u.2.2.1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ub p
  have high : (2:ℝ)^n*(4*u.2.1+u.1) ≤ (u.2.2.2.2+1)*(12*u.2.1-5*u.1) := calc
    _ ≤ 2^n*(f x*(12*u.2.1-5*u.1)) := mul_le_mul_of_nonneg_left lb p
    _ = (2^n*f x)*(12*u.2.1-5*u.1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) ba'
  unfold possible
  apply decide_eq_true
  constructor
  · exact_mod_cast (show (u.2.2.2.2:ℝ)*((12*u.2.2.2.1-5*u.2.2.1 : ℕ):ℝ) ≤ 2^n*(4*u.2.2.2.1+u.2.2.1) by
      push_cast [Nat.cast_sub dc];exact low)
  · exact_mod_cast (show (2:ℝ)^n*(4*u.2.1+u.1) ≤ ((u.2.2.2.2:ℝ)+1)*((12*u.2.1-5*u.1 : ℕ):ℝ) by
      push_cast [Nat.cast_sub ba];exact high)

theorem crossing_survives {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (cross : f x = (4+x)/(12-5*x)) (n : ℕ) :
    ∃ u ∈ live n, encodes f x n u := by
  induction n with
  | zero =>
    exact ⟨⟨0,1,1,1,0⟩,by simp [live],by
      refine ⟨by decide,by decide,by decide,by decide,by decide,x,hx,?_,?_⟩ <;> simp <;> ring⟩
  | succ n ih =>
    obtain ⟨u,hu,h⟩ := ih
    rcases u with ⟨a,b,c,d,j⟩
    rcases refineCell hf h with hl|hr
    · exact ⟨left (a,b,c,d,j),List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨(a,b,c,d,j),hu,by simp [left,right]⟩,checkPossible hf hx cross hl⟩,hl⟩
    · exact ⟨right (a,b,c,d,j),List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨(a,b,c,d,j),hu,by simp [left,right]⟩,checkPossible hf hx cross hr⟩,hr⟩

end CapturedTuple

open CapturedTuple OMA.S_oeis_a048820

theorem CapturedTuple.cover {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ} (hx : x∈Set.Icc 0 1) (hit : f x=(4+x)/(12-5*x)) (n : ℕ) :
    ∃ u∈live n,(u.2.2.2.2:ℝ)≤2^n*f x ∧ 2^n*f x≤u.2.2.2.2+1 := by
  change ∃ u ∈ live n, (u.2.2.2.2:ℝ) ≤ 2^n*f x ∧ 2^n*f x ≤ u.2.2.2.2+1
  obtain ⟨u,hu,_,_,_,_,_,z,hz,_,eq⟩ := crossing_survives hf hx hit n
  have bound := minkRange hf z hz
  exact ⟨u,hu,by linarith [bound.1],by linarith [bound.2]⟩
namespace MinkowskiLocalSlopes.Mesh
open Set OMA.S_oeis_a048820
abbrev Frac := ℕ×ℕ
def add (v w : Frac) : Frac := (v.1+w.1,v.2+w.2)
def vertex : ℕ→ℕ→Frac
  | 0,j=>if j=0 then (0,1) else (1,1)
  | n+1,j=>if j%2=0 then vertex n (j/2) else add (vertex n (j/2)) (vertex n (j/2+1))
theorem even_vertex (n j : ℕ) : vertex (n+1) (2*j)=vertex n j := by simp [vertex]
theorem odd_vertex (n j : ℕ) : vertex (n+1) (2*j+1)=add (vertex n j) (vertex n (j+1)) := by
  have div : (2*j+1)/2=j := by omega
  simp [vertex,div,Nat.add_mod]
def cell (n j : ℕ) : CapturedTuple.Cell :=
  ((vertex n j).1,(vertex n j).2,(vertex n (j+1)).1,(vertex n (j+1)).2,j)
private theorem left_child (n j : ℕ) : CapturedTuple.left (cell n j)=cell (n+1) (2*j) := by
  simp [cell,CapturedTuple.left,even_vertex,odd_vertex,add]
private theorem right_child (n j : ℕ) : CapturedTuple.right (cell n j)=cell (n+1) (2*j+1) := by
  have id : 2*j+1+1=2*(j+1) := by omega
  simp [cell,CapturedTuple.right,even_vertex,odd_vertex,id,add]

theorem cover {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) (n : ℕ) :
    ∃ j<2^n,CapturedTuple.encodes f x n (cell n j) := by
  induction n with
  | zero =>
    refine ⟨0,by decide,by
      change CapturedTuple.encodes f x 0 (0,1,1,1,0)
      refine ⟨by decide,by decide,by decide,by decide,by decide,x,hx,?_,?_⟩ <;> simp <;> ring⟩
  | succ n ih =>
    obtain ⟨j,lt,enc⟩:=ih
    rcases CapturedTuple.refineCell hf enc with lo|hi
    · exact ⟨2*j,by rw [pow_succ];omega,left_child n j ▸ lo⟩
    · exact ⟨2*j+1,by rw [pow_succ];omega,right_child n j ▸ hi⟩

theorem positive (n j : ℕ) : 0<(vertex n j).2 := by
  induction n generalizing j with
  | zero=>simp [vertex];split <;> decide
  | succ n ih=>
    rw [vertex];split
    · exact ih _
    · exact add_pos (ih _) (ih _)

theorem oriented (n j : ℕ) (lt : j<2^n) :
    (vertex n j).2*(vertex n (j+1)).1=(vertex n j).1*(vertex n (j+1)).2+1 := by
  induction n generalizing j with
  | zero=>have z : j=0 := by simpa using lt
          subst j;decide
  | succ n ih=>
    have bound : j/2<2^n := by rw [pow_succ] at lt;omega
    have det:=ih (j/2) bound
    rcases Nat.mod_two_eq_zero_or_one j with even|odd
    · have j0 : j=2*(j/2) := by omega
      have j1 : j+1=2*(j/2)+1 := by omega
      rw [(congrArg (vertex (n+1)) j1).trans (odd_vertex n _),(congrArg (vertex (n+1)) j0).trans (even_vertex n _)]
      simp only [add];nlinarith only [det]
    · have j0 : j=2*(j/2)+1 := by omega
      have j1 : j+1=2*(j/2+1) := by omega
      rw [(congrArg (vertex (n+1)) j1).trans (even_vertex n _),(congrArg (vertex (n+1)) j0).trans (odd_vertex n _)]
      simp only [add];nlinarith only [det]

noncomputable def point (n j : ℕ) : ℝ := (vertex n j).1/(vertex n j).2
theorem width (n j : ℕ) (lt : j<2^n) :
    point n (j+1)-point n j=1/((vertex n j).2*(vertex n (j+1)).2:ℝ) := by
  have h : ((vertex n j).2:ℝ)*(vertex n (j+1)).1=(vertex n j).1*(vertex n (j+1)).2+1 := by exact_mod_cast oriented n j lt
  have a : ((vertex n j).2:ℝ)≠0 := by exact_mod_cast (positive n j).ne'
  have b : ((vertex n (j+1)).2:ℝ)≠0 := by exact_mod_cast (positive n (j+1)).ne'
  unfold point
  field_simp [a,b]
  linarith

theorem locate {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) (n : ℕ) :
    ∃ j<2^n,point n j≤x ∧ x≤point n (j+1) ∧ (j:ℝ)≤(2:ℝ)^n*f x ∧ (2:ℝ)^n*f x≤j+1 := by
  obtain ⟨j,lt,enc⟩:=cover hf hx n
  obtain ⟨lo,hi⟩:=CapturedTuple.bounds enc
  obtain ⟨_,_,_,_,_,w,hw,_,e⟩:=enc
  obtain ⟨wl,wr⟩:=CapturedTuple.minkRange hf w hw
  change (2:ℝ)^n*f x=j+f w at e
  have bp : 0<((vertex n j).2:ℝ) := by exact_mod_cast positive n j
  have dp : 0<((vertex n (j+1)).2:ℝ) := by exact_mod_cast positive n (j+1)
  exact ⟨j,lt,(div_le_iff₀ bp).mpr lo,(le_div_iff₀ dp).mpr hi,by linarith,by linarith⟩
end MinkowskiLocalSlopes.Mesh
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820

private theorem ordered (n : ℕ) {j k : ℕ} (jk : j≤k) (kb : k≤2^n) : point n j≤point n k := by
  induction k with
  | zero=>have h : j=0 := by omega
          simp [h]
  | succ k ih=>
    rcases Nat.eq_or_lt_of_le jk with rfl|lt
    · rfl
    · have pos : 0<(1:ℝ)/((vertex n k).2*(vertex n (k+1)).2:ℝ) := by
        have a : (0:ℝ)<(vertex n k).2 := by exact_mod_cast positive n k
        have b : (0:ℝ)<(vertex n (k+1)).2 := by exact_mod_cast positive n (k+1)
        exact div_pos zero_lt_one (mul_pos a b)
      have w:=width n k (by omega)
      exact (ih (by omega) (by omega)).trans (by linarith)

theorem increasing {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) : MonotoneOn f (Icc (0:ℝ) 1) := by
  intro a ha b hb le
  rcases le.eq_or_lt with rfl|lt
  · rfl
  by_contra! down
  obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt (2/(f a-f b)) (show (1:ℝ)<2 by norm_num)
  have gap:= (div_lt_iff₀ (sub_pos.mpr down)).mp hn
  obtain ⟨j,jb,aj,_,_,high⟩:=locate hf ha n
  obtain ⟨k,_,_,bk,low,_⟩:=locate hf hb n
  have ranks : (k:ℝ)+1<j := by linarith
  have ord : k+1≤j := by exact_mod_cast ranks.le
  exact (not_le.mpr lt) (bk.trans ((ordered n ord jb.le).trans aj))

end MinkowskiLocalSlopes.Mesh.Orbit
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820

private theorem den_sum (n j : ℕ) (jb : j<2^n) : n+2≤(vertex n j).2+(vertex n (j+1)).2 := by
  induction n generalizing j with
  | zero=>have z : j=0 := by simpa using jb
          subst j;decide
  | succ n ih=>
    have under : j/2<2^n := by rw [pow_succ] at jb;omega
    have prev:=ih (j/2) under
    have pl:=positive n (j/2)
    have pr:=positive n (j/2+1)
    rcases Nat.mod_two_eq_zero_or_one j with h|h
    · have z : j=2*(j/2) := by omega
      have z' : j+1=2*(j/2)+1 := by omega
      rw [(congrArg (vertex (n+1)) z').trans (odd_vertex n _),(congrArg (vertex (n+1)) z).trans (even_vertex n _)]
      dsimp [add];omega
    · have z : j=2*(j/2)+1 := by omega
      have z' : j+1=2*(j/2+1) := by omega
      rw [(congrArg (vertex (n+1)) z').trans (even_vertex n _),(congrArg (vertex (n+1)) z).trans (odd_vertex n _)]
      dsimp [add];omega

private theorem narrow (n j : ℕ) (jb : j<2^n) : point n (j+1)-point n j≤1/((n:ℝ)+1) := by
  have a:=positive n j
  have b:=positive n (j+1)
  have s:=den_sum n j jb
  have h : n+1≤(vertex n j).2*(vertex n (j+1)).2 := by
    have p:=Nat.zero_le (((vertex n j).2-1)*((vertex n (j+1)).2-1))
    have eq1 : (vertex n j).2=(vertex n j).2-1+1 := by omega
    have eq2 : (vertex n (j+1)).2=(vertex n (j+1)).2-1+1 := by omega
    calc
      n+1 ≤ ((vertex n j).2-1)+((vertex n (j+1)).2-1)+1 := by omega
      _ ≤ ((vertex n j).2-1+1)*((vertex n (j+1)).2-1+1) := by nlinarith only [p]
      _ = _ := congrArg₂ Nat.mul eq1.symm eq2.symm
  rw [width n j jb]
  gcongr
  exact_mod_cast h

private theorem inherited (m k t : ℕ) : point (m+t) (2^t*k)=point m k := by
  induction t with
  | zero=>simp
  | succ t ih=>
    have eq : 2^(t+1)*k=2*(2^t*k) := by ring
    change point (m+t+1) (2^(t+1)*k)=_
    rw [eq]
    simpa only [point,even_vertex] using ih

theorem dyadic_fiber {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ} (hx : x∈Icc (0:ℝ) 1)
    (m k : ℕ) (val : f x=(k:ℝ)/2^m) : x=point m k := by
  have all (s : ℕ) : |x-point m k|≤1/((m+s:ℕ)+1:ℝ) := by
    obtain ⟨j,jb,low,hi,yl,yr⟩:=locate hf hx (m+s)
    have scale : (2:ℝ)^(m+s)*f x=(2^s*k:ℕ) := by rw [val,pow_add];push_cast;field_simp
    rw [scale] at yl yr
    have p : j≤2^s*k := by exact_mod_cast yl
    have q : 2^s*k≤j+1 := by exact_mod_cast yr
    have w:=narrow (m+s) j jb
    rw [←inherited m k s]
    rcases (show 2^s*k=j ∨ 2^s*k=j+1 by omega) with eq|eq
    · rw [eq,abs_of_nonneg (sub_nonneg.mpr low)];linarith
    · rw [eq,abs_of_nonpos (sub_nonpos.mpr hi)];linarith
  by_contra ne
  have pos : 0 < |x-point m k| := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨s,lt⟩:=exists_nat_gt (1 / |x-point m k|)
  have sep:=(div_lt_iff₀ pos).mp lt
  have den : 0<((m+s:ℕ):ℝ)+1 := by positivity
  have small:=(le_div_iff₀ den).mp (all s)
  push_cast at small
  nlinarith only [small,sep,mul_nonneg (Nat.cast_nonneg m) pos.le,pos]

private theorem small_denom (n j : ℕ) (lim : j≤2^(n+2)) : (vertex (n+2) j).2<2^(n+2) := by
  induction n generalizing j with
  | zero=>have hj : j≤4 := lim
          interval_cases j <;> decide
  | succ n ih=>
    have lim' : j≤2^(n+2)*2 := by simpa only [show n+1+2=n+2+1 by omega,pow_succ (n:=n+2)] using lim
    have a:=ih (j/2) (by omega)
    change (vertex (n+2+1) j).2<2^(n+2+1)
    rw [vertex,pow_succ]
    split
    · omega
    · rename_i h
      have b:=ih (j/2+1) (by omega)
      dsimp [add];omega

theorem no_dyadic_fixed {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {m k : ℕ} (two : 2 ≤ m)
    (odd : k%2=1) (lim : k≤2^m) : f ((k:ℝ)/2^m)≠(k:ℝ)/2^m := by
  intro fixed
  have den : (0:ℝ)<2^m := by positivity
  have mem : (k:ℝ)/2^m∈Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one den).mpr (by exact_mod_cast lim)⟩
  have eq:=dyadic_fiber hf mem m k fixed
  have vp : (0:ℝ)<(vertex m k).2 := by exact_mod_cast positive m k
  have cross:= (div_eq_div_iff den.ne' vp.ne').mp eq
  have integral : k*(vertex m k).2=(vertex m k).1*2^m := by exact_mod_cast cross
  have cop : Nat.Coprime (2^m) k := (Nat.coprime_two_left.mpr (by exact Nat.odd_iff.mpr odd)).pow_left m
  have dvd : 2^m∣k*(vertex m k).2 := integral ▸ dvd_mul_left _ _
  have lead := Nat.le_of_dvd (positive m k) (cop.dvd_of_dvd_mul_left dvd)
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le two
  have hi:=small_denom n k (by simpa only [Nat.add_comm n 2] using lim)
  rw [Nat.add_comm n 2] at hi
  omega
end MinkowskiLocalSlopes.Mesh.Orbit
namespace MinkowskiSeparation
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh
structure Box where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  j : ℕ
  m : ℕ
deriving Repr, DecidableEq

def root : Box := ⟨0,1,1,1,0,1⟩
def Box.left (s : Box) : Box := ⟨s.a,s.b,s.a+s.c,s.b+s.d,2*s.j,2*s.m⟩
def Box.right (s : Box) : Box := ⟨s.a+s.c,s.b+s.d,s.c,s.d,2*s.j+1,2*s.m⟩
def mesh (n i : ℕ) : Box := ⟨(vertex n i).1,(vertex n i).2,(vertex n (i+1)).1,
  (vertex n (i+1)).2,i,2^n⟩
theorem mesh_zero : mesh 0 0=root := rfl
theorem mesh_left (n i : ℕ) : mesh (n+1) (2*i)=(mesh n i).left := by
  simp [mesh,Box.left,even_vertex,odd_vertex,add,pow_succ,Nat.mul_comm 2 (2^n)]
theorem mesh_right (n i : ℕ) : mesh (n+1) (2*i+1)=(mesh n i).right := by
  have e : 2*i+1+1=2*(i+1):=by omega
  simp [mesh,Box.right,e,even_vertex,odd_vertex,add,pow_succ,Nat.mul_comm 2 (2^n)]
theorem mesh_value {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {n i : ℕ} (hi : i≤2^n) :
    point n i∈Icc (0:ℝ) 1 ∧ f (point n i)=(i:ℝ)/2^n := by
  have bound : (i:ℝ)≤2^n:=by exact_mod_cast hi
  have ordinate : (i:ℝ)/2^n∈Icc (f 0) (f 1):=by
    rw [hf.2.1,hf.2.2.1]
    exact ⟨by positivity,(div_le_one (by positivity)).mpr bound⟩
  obtain ⟨z,hz,h⟩:=intermediate_value_Icc (show (0:ℝ)≤1 by norm_num) hf.1 ordinate
  have e:=Orbit.dyadic_fiber hf hz n i h
  rw [e] at hz h
  exact ⟨hz,h⟩

end MinkowskiSeparation
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820

theorem no_left_dyadic {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ}
    (hx : x∈Ioo (0:ℝ) (1/2)) (fx : f x=x) (m k : ℕ) : x≠(k:ℝ)/2^m := by
  induction m generalizing k with
  | zero=>
    intro h
    have eq : x=(k:ℝ):=by simpa using h
    have a : (0:ℝ)<k:=eq ▸ hx.1
    have b : (k:ℝ)<1:=by linarith [hx.2]
    have a' : 0<k:=by exact_mod_cast a
    have b' : k<1:=by exact_mod_cast b
    omega
  | succ m ih=>
    intro h
    rcases Nat.mod_two_eq_zero_or_one k with even|odd
    · apply ih (k/2)
      have twice : k=2*(k/2):=by omega
      have cast : (k:ℝ)=2*(k/2:ℕ):=by exact_mod_cast twice
      rw [h,cast,pow_succ]
      field_simp
    · have lim : k≤2^(m+1) := by
        have less : (k:ℝ)/2^(m+1)<1 := h ▸ (show x<1 by linarith [hx.2])
        exact_mod_cast ((div_lt_one (by positivity)).mp less).le
      have two : 2 ≤ m+1 := by
        by_contra! bad
        have z : m=0:=by omega
        rw [z] at h
        norm_num at h
        have low : (0:ℝ)<k:=by linarith [hx.1]
        have high : (k:ℝ)<1:=by linarith [hx.2]
        have low' : 0<k:=by exact_mod_cast low
        have high' : k<1:=by exact_mod_cast high
        omega
      exact no_dyadic_fixed hf two odd lim (h ▸ fx)

end MinkowskiLocalSlopes.Mesh.Orbit
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh
def Located (n i:ℕ) (z:ℝ) := (i:ℝ) ≤ (2:ℝ)^n*z ∧ (2:ℝ)^n*z ≤ i+1

def Track (s:Box) (x:ℝ) := (s.a:ℝ) ≤ x*s.b ∧ x*s.d ≤ s.c ∧ (s.j:ℝ) ≤ s.m*x ∧ (s.m:ℝ)*x ≤ s.j+1
def Touch (s:Box) := 27549*s.m ≤ 65536*(s.j+1) ∧ 65536*s.j ≤ 27550*s.m
def Live (s:Box) := Touch s ∧ s.a*s.m ≤ (s.j+1)*s.b ∧ s.j*s.d ≤ s.c*s.m
instance (s:Box) : Decidable (Live s):=by unfold Live Touch;infer_instance

theorem live_of_track {s:Box} {x:ℝ} (h:Track s x ∧ Touch s) : Live s := by
  obtain ⟨⟨a,c,l,r⟩,win⟩:=h
  refine ⟨win,?_,?_⟩
  · exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) s.m),
        mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α:=ℝ) s.b)] : (s.a:ℝ)*s.m ≤ ((s.j:ℝ)+1)*s.b)
  · exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_right c (Nat.cast_nonneg (α:=ℝ) s.m),
        mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α:=ℝ) s.d)] : (s.j:ℝ)*s.d ≤ (s.c:ℝ)*s.m)


end MinkowskiSeparation.CenterGrowth
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set
def cell (n i:ℕ) : Set ℝ := Icc ((i:ℝ)/2^n) (((i:ℝ)+1)/2^n)

theorem mem_cell {n i:ℕ} {z:ℝ} : z∈cell n i ↔ Located n i z:=by
  have pos:0<(2:ℝ)^n:=by positivity
  change _ ≤ z ∧ z ≤ _ ↔ _ ≤ _ ∧ _ ≤ _
  rw [div_le_iff₀ pos,le_div_iff₀ pos,mul_comm z]

theorem fixed_live {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {z:ℝ} (hz:z∈cell 16 27549)
    (fixed:f z=z) (n:ℕ) : ∃ i:ℕ,i<2^n ∧ z∈cell n i ∧ Live (mesh n i):=by
  have win:=mem_cell.mp hz
  norm_num [Located] at win
  have domain:z∈Icc (0:ℝ) 1:=⟨by linarith [win.1],by linarith [win.2]⟩
  obtain ⟨i,hi,l,r,L,R⟩:=locate hf domain n
  rw [fixed] at L R
  refine ⟨i,hi,mem_cell.mpr ⟨L,R⟩,live_of_track (x:=z) ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩⟩
  · exact (div_le_iff₀ (by exact_mod_cast positive n i : (0:ℝ)<(vertex n i).2)).mp l
  · exact (le_div_iff₀ (by exact_mod_cast positive n (i+1) : (0:ℝ)<(vertex n (i+1)).2)).mp r
  · exact_mod_cast L
  · exact_mod_cast R
  · change 27549*2^n ≤ 65536*(i+1)
    exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_right win.1 (by positivity : 0 ≤ (2:ℝ)^n),R] :
      (27549:ℝ)*2^n≤65536*((i:ℝ)+1))
  · change 65536*i ≤ 27550*2^n
    exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_right win.2 (by positivity : 0 ≤ (2:ℝ)^n),L] :
      (65536:ℝ)*i≤27550*2^n)


end MinkowskiSeparation.Bisection
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set
def takeLeft (s:Box) : Prop := 2*s.m*(s.a+s.c) ≤ (2*s.j+1)*(s.b+s.d)
instance (s:Box) : Decidable (takeLeft s):=by unfold takeLeft;infer_instance

def path : ℕ→Box
  | 0=>⟨520,1237,293,697,27549,65536⟩
  | n+1=>let s:=path n; if takeLeft s then s.left else s.right

def sibling (n:ℕ) := let s:=path n; if takeLeft s then 2*s.j+1 else 2*s.j
def bracket (n:ℕ) := cell (16+n) (path n).j
def discarded (n:ℕ) := cell (16+n+1) (sibling n)

theorem shape (n:ℕ) : path n=mesh (16+n) (path n).j ∧ (path n).j<2^(16+n):=by
  induction n with
  | zero=>exact ⟨by decide +kernel,by decide⟩
  | succ n ih=>
    let s:=path n
    have eq:s=mesh (16+n) s.j:=ih.1
    have size:s.j<2^(16+n):=ih.2
    change (if takeLeft s then s.left else s.right)=mesh (16+n+1) (if takeLeft s then s.left else s.right).j ∧
      (if takeLeft s then s.left else s.right).j<2^(16+n+1)
    split
    · change s.left=mesh (16+n+1) (2*s.j) ∧ 2*s.j<2^(16+n+1)
      rw [mesh_left,←eq,pow_succ];exact ⟨rfl,by omega⟩
    · change s.right=mesh (16+n+1) (2*s.j+1) ∧ 2*s.j+1<2^(16+n+1)
      rw [mesh_right,←eq,pow_succ];exact ⟨rfl,by omega⟩

theorem children (n i:ℕ) : cell (n+1) (2*i) ∪ cell (n+1) (2*i+1)=cell n i:=by
  ext z
  simp only [mem_union,mem_cell,Located,pow_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  constructor
  · rintro (⟨l,r⟩|⟨l,r⟩) <;> constructor <;> nlinarith only [l,r]
  · rintro ⟨l,r⟩
    by_cases mid:2*((2:ℝ)^n*z) ≤ 2*i+1
    · left;constructor <;> nlinarith only [l,r,mid]
    · right;constructor <;> nlinarith only [l,r,mid]

theorem split_union (n:ℕ):bracket (n+1) ∪ discarded n=bracket n:=by
  change cell (16+n+1) (if takeLeft (path n) then (path n).left else (path n).right).j ∪
    cell (16+n+1) (if takeLeft (path n) then 2*(path n).j+1 else 2*(path n).j)=_
  by_cases h:takeLeft (path n)
  · simpa only [if_pos h,Box.left,bracket] using children (16+n) (path n).j
  · simpa only [if_neg h,Box.right,bracket,union_comm] using children (16+n) (path n).j

theorem nested (n:ℕ) : bracket (n+1)⊆bracket n:=fun _ hz=>split_union n ▸ Or.inl hz
theorem seed (n:ℕ) : bracket n⊆cell 16 27549:=
  (antitone_nat_of_succ_le (f:=bracket) nested) (Nat.zero_le n)
theorem discarded_seed (n:ℕ) : discarded n⊆cell 16 27549:=
  fun _ hz=>seed n (split_union n ▸ Or.inr hz)

theorem unit {z:ℝ} (win:z∈cell 16 27549) : z∈Ioo (0:ℝ) (1/2):=by
  have h:=mem_cell.mp win;norm_num [Located] at h
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

theorem path_unique {x y:ℝ} (bx:∀ n,x∈bracket n) (by_:∀ n,y∈bracket n) : x=y:=by
  by_contra ne
  have p:0 < |x-y|:=abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n,large⟩:=pow_unbounded_of_one_lt (1/|x-y|) (by norm_num : (1:ℝ)<2)
  have mp:0<(2:ℝ)^(16+n):=by positivity
  obtain ⟨l,r⟩:=mem_cell.mp (bx n)
  obtain ⟨u,v⟩:=mem_cell.mp (by_ n)
  have lim:(2:ℝ)^(16+n)*|x-y|≤1:=by
    rw [←abs_of_nonneg mp.le,←abs_mul,mul_sub]
    apply abs_le.mpr
    exact ⟨by linarith only [l,v],by linarith only [r,u]⟩
  have grow:(2:ℝ)^n ≤ 2^(16+n):=pow_le_pow_right₀ (by norm_num) (by omega)
  exact (not_lt_of_ge lim) ((div_lt_iff₀ p).mp (large.trans_le grow))


end MinkowskiSeparation.Bisection
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set
abbrev Registers := ℤ×ℤ×ℤ×ℤ
def encode (s:Box):Registers:=((s.b:ℤ),(s.d:ℤ),(s.m:ℤ)*s.a-(s.j:ℤ)*s.b,((s.j:ℤ)+1)*s.d-(s.m:ℤ)*s.c)
def midpoint (v:Registers):ℤ:= 2*v.2.2.1-2*v.2.2.2+v.2.1-v.1
def left (v:Registers):Registers:=(v.1,v.1+v.2.1,2*v.2.2.1,-midpoint v)
def right (v:Registers):Registers:=(v.1+v.2.1,v.2.1,midpoint v,2*v.2.2.2)
def next (v:Registers) := if midpoint v ≤ 0 then left v else right v
def other (v:Registers) := if midpoint v ≤ 0 then right v else left v
def start:Registers:=(1237,697,607,302)
def registers:ℕ→Registers := Nat.rec start (fun _ v=>next v)
def possible (v:Registers):Prop:=v.2.2.1 ≤ v.1 ∧ v.2.2.2 ≤ v.2.1
instance (v:Registers):Decidable (possible v):=by unfold possible;infer_instance

theorem encode_left (s:Box):encode s.left=left (encode s):=by
  simp only [encode,Box.left,left,midpoint,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,Prod.mk.injEq]
  exact ⟨trivial,trivial,by ring,by ring⟩
theorem encode_right (s:Box):encode s.right=right (encode s):=by
  simp only [encode,Box.right,right,midpoint,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,Prod.mk.injEq]
  exact ⟨trivial,trivial,by ring,by ring⟩
theorem signed_decision (s:Box):midpoint (encode s) ≤ 0 ↔ takeLeft s:=by
  have id:midpoint (encode s) = (2:ℤ)*s.m*((s.a:ℤ)+s.c)-(2*(s.j:ℤ)+1)*((s.b:ℤ)+s.d):=by
    simp only [encode,midpoint];ring
  rw [id,sub_nonpos];unfold takeLeft;norm_cast

theorem encode_path (n:ℕ):encode (path n)=registers n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change encode (if takeLeft (path n) then _ else _) = next (registers n)
    rw [←ih];unfold next
    simp only [signed_decision]
    split <;> first | exact encode_left _ | exact encode_right _

def siblingBox (n:ℕ) := if takeLeft (path n) then (path n).right else (path n).left
theorem encode_sibling (n:ℕ):encode (siblingBox n)=other (registers n):=by
  rw [←encode_path];unfold other siblingBox;simp only [signed_decision]
  split <;> first | exact encode_left _ | exact encode_right _
theorem sibling_shape (n:ℕ):siblingBox n=mesh (16+n+1) (sibling n) ∧ sibling n < 2^(16+n+1):=by
  obtain ⟨eq,hi⟩:=shape n
  dsimp only [siblingBox,sibling]
  split
  · rw [mesh_right,←eq,pow_succ];exact ⟨rfl,by omega⟩
  · rw [mesh_left,←eq,pow_succ];exact ⟨rfl,by omega⟩

theorem possible_iff (s:Box):possible (encode s) ↔ s.a*s.m ≤ (s.j+1)*s.b ∧ s.j*s.d ≤ s.m*s.c:=by
  have eq:possible (encode s) ↔ (s.a:ℤ)*s.m ≤ ((s.j:ℤ)+1)*s.b ∧ (s.j:ℤ)*s.d ≤ (s.m:ℤ)*s.c:=by
    unfold possible encode
    simp only
    constructor <;> rintro ⟨l,r⟩ <;> constructor <;> nlinarith only [l,r]
  rw [eq];norm_cast

end MinkowskiSeparation.Bisection
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set

def extinct : ℕ→Registers→Bool := Nat.rec (fun v=> !decide (possible v))
  (fun _ prev v=> !decide (possible v) || (prev (left v) && prev (right v)))

@[simp] theorem extinct_zero (v:Registers):extinct 0 v= !decide (possible v):=rfl
@[simp] theorem extinct_succ (t:ℕ) (v:Registers):extinct (t+1) v=(!decide (possible v) || (extinct t (left v) && extinct t (right v))):=rfl

theorem cell_ne (n i j:ℕ) {x:ℝ} (nd:∀ k a:ℕ,x≠(a:ℝ)/2^k)
    (a:x∈cell n i) (b:x∈cell n j) : i=j:=by
  obtain ⟨l,r⟩:=mem_cell.mp a
  obtain ⟨u,v⟩:=mem_cell.mp b
  have strict (s t:ℕ) (sm:s < t) (R:(2:ℝ)^n*x ≤ (s:ℝ)+1) (L:(t:ℝ) ≤ (2:ℝ)^n*x) : False:=by
    have step:(s:ℝ)+1 ≤ t:=by exact_mod_cast (show s+1 ≤ t from sm)
    apply nd n t
    apply (eq_div_iff (by positivity : (2:ℝ)^n≠0)).mpr
    rw [mul_comm];linarith only [R,L,step]
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (strict i j lt r u).elim
  · exact eq
  · exact (strict j i gt v l).elim

private theorem possible_fixed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈cell 16 27549) (fx:f x=x) (n i:ℕ) (hit:x∈cell n i):possible (encode (mesh n i)):=by
  obtain ⟨j,_,c,live⟩:=fixed_live hf win fx n
  have eq:=cell_ne n i j (Orbit.no_left_dyadic hf (unit win) fx) hit c
  rw [eq]
  exact (possible_iff _).mpr ⟨live.2.1,by simpa only [Nat.mul_comm (mesh n j).m] using live.2.2⟩

theorem survives_fixed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈cell 16 27549) (fx:f x=x) (n i t:ℕ) (hit:x∈cell n i) :
    extinct t (encode (mesh n i))=false:=by
  induction t generalizing n i with
  | zero=>simp only [extinct_zero,extinct_succ,decide_eq_true (possible_fixed hf win fx n i hit),Bool.not_true]
  | succ t ih=>
    simp only [extinct_zero,extinct_succ,decide_eq_true (possible_fixed hf win fx n i hit),Bool.not_true,Bool.false_or]
    rw [←children n i] at hit
    rcases hit with l|r
    · rw [←encode_left,←mesh_left,ih _ _ l];rfl
    · rw [←encode_right,←mesh_right,ih _ _ r,Bool.and_false]

end MinkowskiSeparation.Bisection
namespace MinkowskiSeparation.Witnesses
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh.Orbit
private noncomputable def pre (s : ℝ) := (5-2*s)/(12-5*s)
private theorem precell {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {s : ℝ}
    (hs : s∈Ioo (0:ℝ) 1) (hit : f s=(4+s)/(12-5*s)) :
    pre s∈Ioo (0:ℝ) (1/2) ∧ f (pre s)=pre s ∧ 27549≤65536*pre s ∧ 65536*pre s≤27550 := by
  have den : 0<12-5*s:=by linarith [hs.2]
  have mem : pre s∈Ioo (0:ℝ) (1/2):=⟨div_pos (by linarith [hs.2]) den,(div_lt_iff₀ den).mpr (by linarith [hs.2])⟩
  have val_:=OMA.R_oeis_a048820_R1.branch_value hf ⟨hs.1.le,hs.2.le⟩
  change f (pre s)=(13+f s)/32 at val_
  have fixed : f (pre s)=pre s:=by
    rw [val_,hit,pre]
    apply (div_eq_div_iff (by norm_num : (32:ℝ)≠0) den.ne').mpr
    rw [add_mul,div_mul_cancel₀ _ den.ne'];ring
  have rows : (CapturedTuple.live 20).all (fun v=>decide (925*512≤v.2.2.2.2 ∧ v.2.2.2.2+1≤926*512))=true:=by decide +kernel
  obtain ⟨v,membership,lo,hi⟩:=CapturedTuple.cover hf ⟨hs.1.le,hs.2.le⟩ hit 20
  obtain ⟨left,right⟩:=of_decide_eq_true (List.all_eq_true.mp rows v membership)
  have l : (925:ℝ)*512≤v.2.2.2.2:=by exact_mod_cast left
  have r : (v.2.2.2.2:ℝ)+1≤926*512:=by exact_mod_cast right
  rw [fixed] at val_
  norm_num at lo hi
  exact ⟨mem,fixed,by linarith only [l,lo,val_],by linarith only [r,hi,val_]⟩

end MinkowskiSeparation.Witnesses
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set

private theorem lost_root {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y:ℝ}
    (hx:x∈cell 16 27549) (hy:y∈cell 16 27549) (fx:f x=x) (fy:f y=y) (diff:x≠y):
    ∃ n:ℕ,∀ d:ℕ,extinct d (other (registers n))=false:=by
  by_contra! clears
  have follow {z:ℝ} (hz:z∈cell 16 27549) (fz:f z=z) (n:ℕ):z∈bracket n:=by
    induction n with
    | zero=>exact hz
    | succ n ih=>
      rw [←split_union n] at ih
      rcases ih with keep|off
      · exact keep
      · obtain ⟨d,dead⟩:=clears n
        have h:=survives_fixed hf hz fz (16+n+1) (sibling n) d off
        rw [←(sibling_shape n).1,encode_sibling] at h
        exact (dead h).elim
  exact diff (path_unique (follow hx fx) (follow hy fy))

theorem competing_sibling : OMA.R_oeis_a048820_R1_H3_R13.H3:=by
  change ∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∀ s∈Ioo (0:ℝ) 1,f s=(4+s)/(12-5*s) →
    ∀ t∈Ioo (0:ℝ) 1,f t=(4+t)/(12-5*t) → s<t → ∃ n:ℕ,∀ d:ℕ,extinct d (other (registers n))=false
  intro f hf s hs fs t ht ft st
  obtain ⟨_,as_,sl,sr⟩:=MinkowskiSeparation.Witnesses.precell hf hs fs
  obtain ⟨_,at_,tl,tr⟩:=MinkowskiSeparation.Witnesses.precell hf ht ft
  have law (v:ℝ) (l:27549 ≤ 65536*v) (r:65536*v ≤ 27550):v∈cell 16 27549:=by
    apply mem_cell.mpr
    norm_num [Located]
    exact ⟨l,r⟩
  apply lost_root hf (law _ sl sr) (law _ tl tr) as_ at_
  apply ne_of_lt
  apply (div_lt_div_iff₀ (by linarith [hs.2]) (by linarith [ht.2])).mpr
  nlinarith only [st]
end MinkowskiSeparation.Bisection
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R13.H3:=MinkowskiSeparation.Bisection.competing_sibling
