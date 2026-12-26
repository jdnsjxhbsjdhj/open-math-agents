import OMAReductions.R_oeis_a048820_R1_H3_R3

/-! Integer-coordinate certificates for the surviving Stern–Brocot intervals. Credit: @Oceanswave. -/


namespace MinkowskiMidpoints

structure Cell where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  j : ℕ
  deriving DecidableEq, Repr

def left (u : Cell) : Cell := ⟨u.a,u.b,u.a+u.c,u.b+u.d,2*u.j⟩
def right (u : Cell) : Cell := ⟨u.a+u.c,u.b+u.d,u.c,u.d,2*u.j+1⟩
def possible (n : ℕ) (u : Cell) : Bool :=
  decide (u.j*(12*u.d-5*u.c) ≤ 2^n*(4*u.d+u.c) ∧
    2^n*(4*u.b+u.a) ≤ (u.j+1)*(12*u.b-5*u.a))

def live : ℕ → List Cell
  | 0 => [⟨0,1,1,1,0⟩]
  | n+1 => ((live n).flatMap fun u => [left u,right u]).filter (possible (n+1))


private theorem shape (n : ℕ) {u : Cell} (hu : u∈live n) :
    u.b ≤ Nat.fib (n+2) ∧ u.d ≤ Nat.fib (n+2) ∧
    u.b+u.d ≤ Nat.fib (n+3) ∧ 0<u.b ∧ 0<u.d ∧ u.a≤u.b ∧ u.c≤u.d := by
  induction n generalizing u with
  | zero =>
    simp [live] at hu
    subst u
    decide
  | succ n ih =>
    obtain ⟨v,hv,child⟩ := List.mem_flatMap.mp (List.mem_filter.mp hu).1
    obtain ⟨hb,hd,hs,bp,dp,ab,cd⟩ := ih hv
    have fib : Nat.fib (n+1+3)=Nat.fib (n+2)+Nat.fib (n+3) := Nat.fib_add_two
    have grow : Nat.fib (n+2)≤Nat.fib (n+3) := Nat.fib_le_fib_succ
    simp only [List.mem_cons,List.not_mem_nil,or_false] at child
    rcases child with rfl|rfl <;> dsimp [left,right] <;> simp only [show n+1+2=n+3 by omega] <;> omega

private theorem gap (n : ℕ) (hn : 12≤n) : 12*Nat.fib (n+3)<2^(n+1) := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n lo ih =>
    have fib : Nat.fib (n+1+3)=Nat.fib (n+2)+Nat.fib (n+3) := Nat.fib_add_two
    have grow : Nat.fib (n+2)≤Nat.fib (n+3) := Nat.fib_le_fib_succ
    rw [pow_succ]
    omega

/-- At the mediant of each surviving cell the dyadic midpoint differs
from the target curve, at every depth. -/
theorem no_mediant_cross (n : ℕ) {u : Cell} (hu : u∈live n) :
    (2*u.j+1)*(12*(u.b+u.d)-5*(u.a+u.c)) ≠ 2^(n+1)*(4*(u.b+u.d)+(u.a+u.c)) := by
  by_cases small : n<12
  · have check : ∀ i : Fin 12, (live i.val).all (fun z =>
        (2*z.j+1)*(12*(z.b+z.d)-5*(z.a+z.c)) !=
        2^(i.val+1)*(4*(z.b+z.d)+(z.a+z.c)))=true := by decide +kernel
    exact bne_iff_ne.mp (List.all_eq_true.mp (check ⟨n,small⟩) u hu)
  · obtain ⟨_,_,hs,bp,dp,ab,cd⟩ := shape n hu
    have pos : 0<12*(u.b+u.d)-5*(u.a+u.c) := by omega
    intro eq
    have cop : (2^(n+1)).Coprime (2*u.j+1) :=
      (Nat.coprime_two_left.mpr (show Odd (2*u.j+1) from ⟨u.j,rfl⟩)).pow_left _
    have dvd : 2^(n+1) ∣ 12*(u.b+u.d)-5*(u.a+u.c) :=
      cop.dvd_mul_left.mp (eq ▸ dvd_mul_right _ _)
    have big := Nat.le_of_dvd pos dvd
    have lt := gap n (by omega)
    omega


/-- If both cells stay alive at successively finer levels around the same
dyadic boundary, the two outer endpoint discrepancies retain opposite
signs. Both discrepancies gain the midpoint discrepancy at each step. -/
private theorem fixed_boundary_dies (L M R : ℤ) (nz : M≠0) :
    ∃ k : ℕ, ¬(0≤L+(k:ℤ)*M ∧ R+(k:ℤ)*M≤0) := by
  by_cases positive : 0<M
  · refine ⟨R.natAbs+1,?_⟩
    rintro ⟨_,hi⟩
    have size : -R≤(R.natAbs:ℤ) := by simpa only [Int.natAbs_neg] using (show -R≤((-R).natAbs:ℤ) from Int.le_natAbs)
    have step : (1:ℤ)≤M := by omega
    have le := mul_le_mul_of_nonneg_left step (show 0≤((R.natAbs+1:ℕ):ℤ) by positivity)
    push_cast at le hi size
    omega
  · refine ⟨L.natAbs+1,?_⟩
    rintro ⟨lo,_⟩
    have size : L≤(L.natAbs:ℤ) := Int.le_natAbs
    have step : M≤(-1:ℤ) := by omega
    have le := mul_le_mul_of_nonneg_left step (show 0≤((L.natAbs+1:ℕ):ℤ) by positivity)
    push_cast at le lo size
    omega

theorem central_children_separate (n : ℕ) {u : Cell} (hu : u∈live n) :
    let J : ℤ := 2*(u.j:ℤ)+1
    let S : ℤ := 2^(n+1)
    let diff (a b : ℤ) := J*(12*b-5*a)-S*(4*b+a)
    ∃ k : ℕ,
      ¬ (0≤diff ((u.a:ℤ)+k*(u.a+u.c:ℤ)) ((u.b:ℤ)+k*(u.b+u.d:ℤ)) ∧
           diff ((u.c:ℤ)+k*(u.a+u.c:ℤ)) ((u.d:ℤ)+k*(u.b+u.d:ℤ))≤0) := by
  dsimp only
  let J : ℤ := 2*(u.j:ℤ)+1
  let S : ℤ := 2^(n+1)
  let F (a b : ℤ) := J*(12*b-5*a)-S*(4*b+a)
  have ne : F (u.a+u.c) (u.b+u.d)≠0 := by
    obtain ⟨_,_,_,_,_,ab,cd⟩ := shape n hu
    have h := no_mediant_cross n hu
    have pos : 5*(u.a+u.c) ≤ 12*(u.b+u.d) := by omega
    intro z
    apply h
    dsimp [F,J,S] at z
    zify [pos]
    linarith
  obtain ⟨k,h⟩ := fixed_boundary_dies (F u.a u.b) (F (u.a+u.c) (u.b+u.d)) (F u.c u.d) ne
  refine ⟨k,?_⟩
  have add (a b : ℤ) :
      F (a+k*(u.a+u.c:ℤ)) (b+k*(u.b+u.d:ℤ)) =
        F a b+k*F (u.a+u.c) (u.b+u.d) := by dsimp [F];ring
  change ¬(0≤F _ _ ∧ F _ _ ≤0)
  rw [add,add]
  exact h


/-- Exact target ordinates at the Stern–Brocot endpoints. -/
def ordinate (a b : ℕ) : ℚ := (4*(b:ℚ)+a)/(12*b-5*a)

private theorem ordinate_le {a b c d : ℕ} (hb : 0<b) (hd : 0<d)
    (ab : a≤b) (cd : c≤d) (ac : a*d≤b*c) : ordinate a b≤ordinate c d := by
  have bd : (0:ℚ)<12*b-5*a := sub_pos.mpr (by exact_mod_cast (show 5*a<12*b by omega))
  have dd : (0:ℚ)<12*d-5*c := sub_pos.mpr (by exact_mod_cast (show 5*c<12*d by omega))
  apply (div_le_div_iff₀ bd dd).mpr
  have h : (a:ℚ)*d≤b*c := by exact_mod_cast ac
  nlinarith

private theorem ordered (n : ℕ) {u : Cell} (hu : u∈live n) : u.a*u.d≤u.b*u.c := by
  induction n generalizing u with
  | zero => simp [live] at hu;subst u;decide
  | succ n ih =>
    obtain ⟨v,hv,child⟩ := List.mem_flatMap.mp (List.mem_filter.mp hu).1
    have ord := ih hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at child
    rcases child with rfl|rfl <;> dsimp [left,right] <;> nlinarith

def band (n : ℕ) (u : Cell) : Prop :=
  (u.j:ℚ)≤2^n*ordinate u.a u.b ∧ 2^n*ordinate u.c u.d≤u.j+1

private theorem band_possible {n : ℕ} {u : Cell} (ord : u.a*u.d≤u.b*u.c)
    (hb : 0<u.b) (hd : 0<u.d) (ab : u.a≤u.b) (cd : u.c≤u.d)
    (h : band n u) : possible n u=true := by
  have m := mul_le_mul_of_nonneg_left (ordinate_le hb hd ab cd ord) (show (0:ℚ)≤2^n by positivity)
  obtain ⟨hl,hr⟩ := h
  simp only [possible,decide_eq_true_eq]
  have d1 : (0:ℚ)<12*u.d-5*u.c := sub_pos.mpr (by exact_mod_cast (show 5*u.c<12*u.d by omega))
  have b1 : (0:ℚ)<12*u.b-5*u.a := sub_pos.mpr (by exact_mod_cast (show 5*u.a<12*u.b by omega))
  have ub := hl.trans m
  have lb := m.trans hr
  dsimp only [ordinate] at ub lb
  rw [← mul_div_assoc] at ub lb
  have ub' := (le_div_iff₀ d1).mp ub
  have lb' := (div_le_iff₀ b1).mp lb
  constructor
  · zify [show 5*u.c≤12*u.d by omega]
    exact_mod_cast ub'
  · zify [show 5*u.a≤12*u.b by omega]
    exact_mod_cast lb'

/-- At least one surviving cell encloses the curve between its bottom and top
ordinates. Select the child dictated by the target value at the mediant. -/
theorem live_has_band (n : ℕ) : ∃ u∈live n, band n u := by
  induction n with
  | zero => exact ⟨⟨0,1,1,1,0⟩,by simp [live],by norm_num [band,ordinate]⟩
  | succ n ih =>
    obtain ⟨u,hu,h⟩ := ih
    obtain ⟨_,_,_,bp,dp,ab,cd⟩ := shape n hu
    have ord := ordered n hu
    have append {v : Cell} (child : v=left u ∨ v=right u) (good : band (n+1) v) : v∈live (n+1) := by
      apply List.mem_filter.mpr
      refine ⟨List.mem_flatMap.mpr ⟨u,hu,?_⟩,?_⟩
      · simpa only [List.mem_cons,List.not_mem_nil,or_false] using child
      · apply band_possible _ _ _ _ _ good
        all_goals rcases child with rfl|rfl <;> dsimp [left,right] <;> first | omega | nlinarith
    obtain ⟨hl,hr⟩ := h
    by_cases cut : 2^(n+1)*ordinate (u.a+u.c) (u.b+u.d)≤2*(u.j:ℚ)+1
    · have b : band (n+1) (left u) := by
        dsimp [band,left];push_cast
        rw [pow_succ] at cut ⊢
        constructor <;> linarith
      exact ⟨left u,append (Or.inl rfl) b,b⟩
    · have b : band (n+1) (right u) := by
        dsimp [band,right];push_cast
        rw [pow_succ] at cut ⊢
        constructor <;> linarith
      exact ⟨right u,append (Or.inr rfl) b,b⟩


/-- The descendants directly on either side of the original mediant. -/
def adjacentLeft (u : Cell) (k : ℕ) : Cell :=
  ⟨u.a+k*(u.a+u.c),u.b+k*(u.b+u.d),u.a+u.c,u.b+u.d,2^k*(2*u.j+1)-1⟩
def adjacentRight (u : Cell) (k : ℕ) : Cell :=
  ⟨u.a+u.c,u.b+u.d,u.c+k*(u.a+u.c),u.d+k*(u.b+u.d),2^k*(2*u.j+1)⟩

theorem left_zero (u : Cell) : adjacentLeft u 0=left u := by
  simp [adjacentLeft,left]
theorem right_zero (u : Cell) : adjacentRight u 0=right u := by
  simp [adjacentRight,right]

theorem next_inward (u : Cell) (k : ℕ) :
    right (adjacentLeft u k)=adjacentLeft u (k+1) ∧
    left (adjacentRight u k)=adjacentRight u (k+1) := by
  have pos : 0<2^k*(2*u.j+1) := by positivity
  have ordinal : 2*(2^k*(2*u.j+1)-1)+1=2^(k+1)*(2*u.j+1)-1 := by
    rw [pow_succ,show 2^k*2*(2*u.j+1)=2*(2^k*(2*u.j+1)) by ring];omega
  simp only [right,left,adjacentLeft,adjacentRight,Cell.mk.injEq,ordinal]
  constructor <;> repeat' apply And.intro
  all_goals first | trivial | rfl | (rw [pow_succ];ring) | ring

private theorem members_possible {n : ℕ} {z : Cell} (h : z∈live (n+1)) :
    possible (n+1) z=true := (List.mem_filter.mp h).2

/-- A split can never persist for all subsequent refinements at one and the
same boundary, regardless of how many other cells survive elsewhere. -/
theorem pair_eventually_removed (n : ℕ) {u : Cell} (hu : u∈live n) :
    ∃ k : ℕ, ¬(adjacentLeft u k∈live (n+1+k) ∧ adjacentRight u k∈live (n+1+k)) := by
  obtain ⟨k,excluded⟩ := central_children_separate n hu
  obtain ⟨_,_,_,_,_,ab,cd⟩ := shape n hu
  have subs : k*(u.a+u.c) ≤ k*(u.b+u.d) := Nat.mul_le_mul_left _ (Nat.add_le_add ab cd)
  have low : 5*(u.a+k*(u.a+u.c)) ≤ 12*(u.b+k*(u.b+u.d)) := by omega
  have high : 5*(u.c+k*(u.a+u.c)) ≤ 12*(u.d+k*(u.b+u.d)) := by omega
  have pos : 0<2^k*(2*u.j+1):=by positivity
  have scale : 0<2^k := Nat.two_pow_pos k
  refine ⟨k,?_⟩
  rintro ⟨l,r⟩
  rw [show n+1+k=n+k+1 by omega] at l r
  have hl := (members_possible l)
  have hr := (members_possible r)
  simp only [possible,adjacentLeft] at hl
  simp only [possible,adjacentRight] at hr
  have il:=(of_decide_eq_true hl).2
  have ir:=(of_decide_eq_true hr).1
  rw [Nat.sub_add_cancel pos] at il
  have scaling : (2:ℕ)^(n+k+1)=2^k*2^(n+1) := by rw [← pow_add];congr 1;omega
  rw [scaling,mul_assoc,mul_assoc] at il ir
  have kl := Nat.le_of_mul_le_mul_left il scale
  have kr := Nat.le_of_mul_le_mul_left ir scale
  zify [low] at kl
  zify [high] at kr
  apply excluded
  constructor <;> linarith



private theorem necessary {n : ℕ} {u : Cell} (h : u∈live n) (hn : 0<n) :
    (u.j:ℚ)≤2^n*ordinate u.c u.d ∧ 2^n*ordinate u.a u.b≤u.j+1 := by
  obtain ⟨_,_,_,bp,dp,ab,cd⟩ := shape n h
  have hp : possible n u=true := by
    cases n with
    | zero => omega
    | succ n => exact members_possible h
  have ret := of_decide_eq_true hp
  change _ ∧ _ at ret
  obtain ⟨lc,rc⟩ := ret
  dsimp only [ordinate]
  rw [← mul_div_assoc,← mul_div_assoc]
  constructor
  · apply (le_div_iff₀ (sub_pos.mpr (by exact_mod_cast (show 5*u.c<12*u.d by omega)))).mpr
    zify [show 5*u.c≤12*u.d by omega] at lc
    exact_mod_cast lc
  · apply (div_le_iff₀ (sub_pos.mpr (by exact_mod_cast (show 5*u.a<12*u.b by omega)))).mpr
    zify [show 5*u.a≤12*u.b by omega] at rc
    exact_mod_cast rc

private theorem exterior_removed {n : ℕ} {l r : Cell} (hn : 0<n) (hl : l∈live n)
    (hr : r∈live n) (next : l.j+1=r.j)
    (thin : 2^(n+1)*(ordinate r.c r.d-ordinate l.a l.b)<1) :
    left l ∉live (n+1) ∧ right r ∉live (n+1) := by
  have low := (necessary hl hn).2
  have high := (necessary hr hn).1
  have index : (l.j:ℚ)+1=r.j := by exact_mod_cast next
  rw [pow_succ,mul_sub] at thin
  constructor
  · intro bad
    have bound := (necessary bad (by omega)).2
    dsimp only [left] at bound
    push_cast at bound
    rw [pow_succ] at bound
    linarith
  · intro bad
    have bound := (necessary bad (by omega)).1
    dsimp only [right] at bound
    push_cast at bound
    rw [pow_succ] at bound
    linarith


private theorem nonempty_front (n : ℕ) : live n≠[] := by
  obtain ⟨u,hu,_⟩ := live_has_band n
  intro e
  simp [e] at hu

private theorem two_filter {α : Type*} (a b : α) (p : α → Bool)
    (ne : [a,b].filter p≠[]) (one : ([a,b].filter p).length≠1) :
    [a,b].filter p=[a,b] := by
  cases ha : p a <;> cases hb : p b <;> simp_all

/-- The remaining infinite-depth claim follows from a local upper bound
on the target's variation across a competing pair. -/
theorem returns_of_thin (thin : ∀ m : ℕ, 90 ≤ m → ∀ l r : Cell, live m=[l,r] →
    l.j+1=r.j → 2^(m+1)*(ordinate r.c r.d-ordinate l.a l.b)<1)
    (n : ℕ) (base : 90≤n) (one : (live n).length=1) :
    ∃ m : ℕ, n < m ∧ (live m).length=1 := by
  by_contra! stuck
  obtain ⟨u,atn⟩ := List.length_eq_one_iff.mp one
  have member : u∈live n := by simp [atn]
  have start : live (n+1)=[left u,right u] := by
    have form : live (n+1)=[left u,right u].filter (possible (n+1)) := by simp [live,atn]
    apply form.trans
    apply two_filter
    · rw [←form];exact nonempty_front _
    · rw [←form];exact stuck _ (by omega)
  have fixed : ∀ k : ℕ, live (n+1+k)=[adjacentLeft u k,adjacentRight u k] := by
    intro k
    induction k with
    | zero => simpa [left_zero,right_zero] using start
    | succ k ih =>
      let m:=n+1+k
      let l:=adjacentLeft u k
      let r:=adjacentRight u k
      change live m=[l,r] at ih
      have hl : l∈live m := by simp [ih]
      have hr : r∈live m := by simp [ih]
      have next : l.j+1=r.j := by
        dsimp [l,r,adjacentLeft,adjacentRight]
        exact Nat.sub_add_cancel (show 0 < 2^k*(2*u.j+1) by positivity)
      have bound := thin m (by dsimp [m];omega) l r ih next
      obtain ⟨exl,exr⟩ := exterior_removed (by dsimp [m];omega) hl hr next bound
      have form : live (m+1)=[left l,right l,left r,right r].filter (possible (m+1)) := by
        simp [live,ih]
      have noleft : possible (m+1) (left l)=false := by
        by_contra! bad
        apply exl
        rw [form,List.mem_filter]
        exact ⟨by simp,by simpa using bad⟩
      have noright : possible (m+1) (right r)=false := by
        by_contra! bad
        apply exr
        rw [form,List.mem_filter]
        exact ⟨by simp,by simpa using bad⟩
      have middle : live (m+1)=[right l,left r].filter (possible (m+1)) := by
        rw [form]
        cases a : possible (m+1) (right l) <;> cases b : possible (m+1) (left r) <;>
          simp [noleft,noright,a,b]
      obtain ⟨le,ri⟩ := next_inward u k
      change right l=_ at le
      change left r=_ at ri
      change live (m+1)=_
      rw [←le,←ri,middle]
      apply two_filter
      · rw [←middle];exact nonempty_front _
      · rw [←middle];exact stuck _ (by dsimp [m];omega)
  obtain ⟨k,removed⟩ := pair_eventually_removed n member
  exact removed ⟨by simp [fixed],by simp [fixed]⟩

end MinkowskiMidpoints


namespace MinkowskiMidpoints

structure Residual where
  t : ℤ
  u : ℤ
  d : ℤ
  e : ℤ
  deriving DecidableEq, Repr

def coordinates (n : ℕ) (v : Cell) : Residual :=
  let t : ℤ := 12*v.b-5*v.a
  let u : ℤ := 12*v.d-5*v.c
  ⟨t,u,v.j*t-2^n*(4*v.b+v.a),v.j*u-2^n*(4*v.d+v.c)⟩

def leftR (v : Residual) : Residual := ⟨v.t,v.t+v.u,2*v.d,2*(v.d+v.e)⟩
def rightR (v : Residual) : Residual := ⟨v.t+v.u,v.u,2*(v.d+v.e)+v.t+v.u,2*v.e+v.u⟩
def keepR (v : Residual) := decide (v.e≤0 ∧ 0≤v.d+v.t)

theorem left_coords (n : ℕ) (v : Cell) : coordinates (n+1) (left v)=leftR (coordinates n v) := by
  dsimp [coordinates,left,leftR];push_cast;rw [pow_succ]
  congr 1 <;> ring

theorem right_coords (n : ℕ) (v : Cell) : coordinates (n+1) (right v)=rightR (coordinates n v) := by
  dsimp [coordinates,right,rightR];push_cast;rw [pow_succ]
  congr 1 <;> ring

theorem possible_coords (n : ℕ) (v : Cell) (ab : v.a≤v.b) (cd : v.c≤v.d) :
    possible n v=keepR (coordinates n v) := by
  dsimp [possible,coordinates,keepR]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  zify [show 5*v.c≤12*v.d by omega,show 5*v.a≤12*v.b by omega]
  constructor <;> rintro ⟨lo,hi⟩ <;> constructor <;> nlinarith

def tickR (xs : List Residual) :=
  (xs.flatMap fun v =>[leftR v,rightR v]).filter keepR

def rowsR : ℕ → List Residual
  | 0 => [⟨12,7,-4,-5⟩]
  | n+1 => tickR (rowsR n)


private theorem one_coords (n : ℕ) {v : Cell} (hv : v∈live n) :
    (([left v,right v].filter (possible (n+1))).map (coordinates (n+1)))=
    [leftR (coordinates n v),rightR (coordinates n v)].filter keepR := by
  obtain ⟨_,_,_,_,_,ab,cd⟩ := MinkowskiMidpoints.shape n hv
  have l := possible_coords (n+1) (left v) (by simpa [left] using ab)
    (by dsimp [left];omega)
  have r := possible_coords (n+1) (right v) (by dsimp [right];omega)
    (by simpa [right] using cd)
  rw [left_coords] at l;rw [right_coords] at r
  cases hl : possible (n+1) (left v) <;> cases hr : possible (n+1) (right v) <;>
    simp only [List.filter_cons,List.filter_nil,←l,←r,hl,hr,Bool.false_eq_true,if_false,if_true,
      List.map_cons,List.map_nil,left_coords,right_coords]

theorem residual_eq (n : ℕ) : (live n).map (coordinates n)=rowsR n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have push (xs : List Cell) (sub : ∀ x∈xs, x∈live n) :
        (((xs.flatMap (fun v => [left v,right v])).filter (possible (n+1))).map (coordinates (n+1)))=
          tickR (xs.map (coordinates n)) := by
      induction xs with
      | nil => rfl
      | cons v vs rest =>
        have entry := one_coords n (sub _ List.mem_cons_self)
        have tail := rest (fun t ht => sub t (List.mem_cons_of_mem _ ht))
        simpa only [tickR,List.flatMap_cons,List.filter_append,List.map_append,List.map_cons] using
          (congrArg₂ (·++·) entry tail)
    change _=tickR (rowsR n)
    rw [←ih]
    exact push (live n) (fun _ h => h)

end MinkowskiMidpoints

namespace MinkowskiMidpoints

/-- L, M and R are signed endpoint discrepancies from the dyadic ordinate
through the parent-cell midpoint, before the later binary refinements. -/
def leftGap (v : Residual) := 2*v.d+v.t
def rightGap (v : Residual) := 2*v.e+v.u
def midGap (v : Residual) := leftGap v+rightGap v

def inwardLeft (v : Residual) (k : ℕ) : Residual :=
  let w:=v.t+v.u
  let t:=v.t+k*w
  ⟨t,w,2^k*(leftGap v+k*midGap v)-t,2^k*midGap v-w⟩

def inwardRight (v : Residual) (k : ℕ) : Residual :=
  let w:=v.t+v.u
  ⟨w,v.u+k*w,2^k*midGap v,2^k*(rightGap v+k*midGap v)⟩

theorem inward_zero (v : Residual) : inwardLeft v 0=leftR v ∧ inwardRight v 0=rightR v := by
  constructor <;> simp only [inwardLeft,inwardRight,leftR,rightR,midGap,leftGap,rightGap] <;> congr 1 <;> push_cast <;> ring

theorem inward_next (v : Residual) (k : ℕ) :
    inwardLeft v (k+1)=rightR (inwardLeft v k) ∧ inwardRight v (k+1)=leftR (inwardRight v k) := by
  constructor <;> dsimp [inwardLeft,inwardRight,leftR,rightR] <;> push_cast <;> rw [pow_succ] <;> congr 1 <;> ring

/-- The last possible inward generation is bounded by a single integer quotient. -/
def life (v : Residual) : ℕ :=
  if 0< midGap v then ((-rightGap v)/midGap v).toNat
  else (leftGap v/(-midGap v)).toNat

theorem last_inward (v : Residual) (nonzero : midGap v≠0) (k : ℕ)
    (liveL : keepR (inwardLeft v k)=true) (liveR : keepR (inwardRight v k)=true) :
    k≤life v := by
  obtain ⟨_,a⟩ := of_decide_eq_true liveL
  obtain ⟨b,_⟩ := of_decide_eq_true liveR
  change 0≤2^k*(leftGap v+k*midGap v)-(v.t+k*(v.t+v.u))+(v.t+k*(v.t+v.u)) at a
  change (2:ℤ)^k*(rightGap v+k*midGap v)≤0 at b
  have powpos : (0:ℤ)<2^k := by positivity
  have l : 0≤leftGap v+k*midGap v := nonneg_of_mul_nonneg_right (by linarith only [a]) powpos
  have r : rightGap v+k*midGap v≤0 := nonpos_of_mul_nonpos_right b powpos
  unfold life
  split
  next pos =>
    have q := (Int.le_ediv_iff_mul_le pos).mpr (show (k:ℤ)*midGap v≤ -rightGap v by linarith)
    omega
  next neg =>
    have pos : 0< -midGap v := by omega
    have q := (Int.le_ediv_iff_mul_le pos).mpr (show (k:ℤ)*(-midGap v)≤leftGap v by linarith)
    omega

/-- For generations k≥1, the scaled width of the two inward cells increases
with k. The two endpoint generations therefore control the intervening widths. -/
theorem width_step (t u k : ℚ) (tp : 0<t) (up : 0<u) (kp : 1≤k) :
    (2*k+1)/((t+k*(t+u))*(u+k*(t+u))) ≤
      2*(2*(k+1)+1)/((t+(k+1)*(t+u))*(u+(k+1)*(t+u))) := by
  have k0 : 0<k := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h : 0≤(k-1)*(4*k^2+6*k+2)*(t+u)^2 := by positivity
  have v : 0≤(2*k+5)*t*u := by positivity
  nlinarith only [h,v,sq_nonneg (t+u),mul_nonneg (sub_nonneg.mpr kp) (sq_nonneg (t+u))]

end MinkowskiMidpoints

namespace MinkowskiMidpoints

def spread (v : Residual) (k : ℕ) : ℚ :=
  let t:ℚ:=v.t
  let u:ℚ:=v.u
  (2:ℚ)^k*((2*k+1:ℕ):ℚ)/((t+k*(t+u))*(u+k*(t+u))) *
    (2*((leftGap v:ℚ)*u-(rightGap v:ℚ)*t))

theorem outside_clear (v : Residual) (k : ℕ) (tp : 0<v.t) (up : 0<v.u)
    (liveL : keepR (inwardLeft v k)=true) (liveR : keepR (inwardRight v k)=true)
    (thin : spread v k<1) :
    keepR (leftR (inwardLeft v k))=false ∧ keepR (rightR (inwardRight v k))=false := by
  let t : ℚ := v.t
  let u : ℚ := v.u
  let l : ℚ := leftGap v
  let r : ℚ := rightGap v
  let g : ℚ := midGap v
  let a := t+k*(t+u)
  let b := u+k*(t+u)
  have pt : 0<t := by dsimp only [t]; exact_mod_cast tp
  have pu : 0<u := by dsimp only [u]; exact_mod_cast up
  have pa : 0<a := by dsimp [a];positivity
  have pb : 0<b := by dsimp [b];positivity
  have eq : g=l+r := by simp [g,l,r,midGap]
  have powPos : (0:ℚ)<2^k := by positivity
  obtain ⟨_,left⟩ := of_decide_eq_true liveL
  obtain ⟨right,_⟩ := of_decide_eq_true liveR
  have leftQ : 0≤(2:ℚ)^k*(l+k*g) := by
    change 0≤2^k*(leftGap v+k*midGap v)-(v.t+k*(v.t+v.u))+(v.t+k*(v.t+v.u)) at left
    dsimp only [l,g]; exact_mod_cast (show 0≤(2:ℤ)^k*(leftGap v+k*midGap v) by linarith only [left])
  have rightQ : (2:ℚ)^k*(r+k*g)≤0 := by
    dsimp only [r,g]; exact_mod_cast (show (2:ℤ)^k*(rightGap v+k*midGap v)≤0 from right)
  have decomp : spread v k = 2*((2:ℚ)^k*(l+k*g)/a-(2:ℚ)^k*(r+k*g)/b) := by
    change (2:ℚ)^k*((2*k+1:ℕ):ℚ)/(a*b)*(2*(l*u-r*t))=_
    push_cast
    field_simp
    dsimp only [a,b]
    rw [eq]
    ring
  rw [decomp] at thin
  have nonneg := div_nonneg leftQ pa.le
  have nonpos := div_nonpos_of_nonpos_of_nonneg rightQ pb.le
  have less : 2*((2:ℚ)^k*(l+k*g))<a := by
    have z : (2:ℚ)^k*(l+k*g)/a<1/2 := by linarith
    have := (div_lt_iff₀ pa).mp z
    linarith
  have more : -b<2*((2:ℚ)^k*(r+k*g)) := by
    have z : -(1/2:ℚ)<(2:ℚ)^k*(r+k*g)/b := by linarith
    have := (lt_div_iff₀ pb).mp z
    linarith
  have li : 2*((2:ℤ)^k*(leftGap v+k*midGap v))<v.t+k*(v.t+v.u) := by dsimp only [a,t,u,l,g] at less; exact_mod_cast less
  have ri : -(v.u+k*(v.t+v.u))<2*((2:ℤ)^k*(rightGap v+k*midGap v)) := by dsimp only [b,t,u,r,g] at more; exact_mod_cast more
  constructor
  · apply decide_eq_false; intro h; change _ ∧ 0≤2*(2^k*(leftGap v+k*midGap v)-(v.t+k*(v.t+v.u)))+(v.t+k*(v.t+v.u)) at h
    omega
  · apply decide_eq_false; intro h; change 2*(2^k*(rightGap v+k*midGap v))+(v.u+k*(v.t+v.u))≤0 ∧ _ at h
    omega

theorem spread_mono (v : Residual) (tp : 0<v.t) (up : 0<v.u)
    (sign : 0≤leftGap v*v.u-rightGap v*v.t) {k n : ℕ} (kp : 1≤k) (kn : k≤n) :
    spread v k≤ spread v n := by
  induction n,kn using Nat.le_induction with
  | base => rfl
  | succ j ge ih =>
    apply ih.trans
    let t:ℚ:=v.t
    let u:ℚ:=v.u
    have pt : 0<t := by dsimp only [t]; exact_mod_cast tp
    have pu : 0<u := by dsimp only [u]; exact_mod_cast up
    have sig : (0:ℚ)≤2*((leftGap v:ℚ)*u-(rightGap v:ℚ)*t) := by
      have h : (0:ℚ)≤(leftGap v:ℚ)*u-(rightGap v:ℚ)*t := by dsimp only [u,t]; exact_mod_cast sign
      linarith
    have step := width_step t u j pt pu (by exact_mod_cast kp.trans ge)
    have q := mul_le_mul_of_nonneg_left step (show 0≤(2:ℚ)^j by positivity)
    dsimp only [spread]
    apply mul_le_mul_of_nonneg_right _ sig
    push_cast
    rw [pow_succ]
    dsimp only [t,u] at q
    convert q using 1 <;> ring
end MinkowskiMidpoints

namespace MinkowskiMidpoints

theorem parameters {v : Residual} (hv : v∈rowsR n) : 0<v.t ∧ 0<v.u ∧ midGap v≠0 := by
  rw [←residual_eq] at hv
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv
  obtain ⟨_,_,_,bp,dp,ab,cd⟩ := MinkowskiMidpoints.shape n hc
  have pos : 5*(c.a+c.c)≤12*(c.b+c.d) := by omega
  constructor
  · dsimp [coordinates]; omega
  constructor
  · dsimp [coordinates]; omega
  · intro zero
    apply no_mediant_cross n hc
    dsimp [midGap,leftGap,rightGap,coordinates] at zero
    zify [pos]
    rw [pow_succ]
    linear_combination zero

theorem alive (n : ℕ) : rowsR n≠[] := by
  obtain ⟨u,mem,_⟩ := live_has_band n
  have h : coordinates n u∈rowsR n := by rw [←residual_eq]; exact List.mem_map_of_mem mem
  intro dead
  simp [dead] at h

private theorem pair_filter (a b : Residual) (some : [a,b].filter keepR≠[])
    (two : ([a,b].filter keepR).length≠1) :
    keepR a=true ∧ keepR b=true ∧ [a,b].filter keepR=[a,b] := by
  cases A : keepR a <;> cases B : keepR b <;> simp_all

theorem later_singleton {v : Residual} (one : rowsR n=[v])
    (guards : keepR (leftR v)=true → keepR (rightR v)=true →
      spread v 0<1 ∧ spread v (life v)<1) :
    ∃ m : ℕ, n < m ∧ (rowsR m).length=1 := by
  by_contra! stuck
  have nextRows : rowsR (n+1)=[leftR v,rightR v].filter keepR := by rw [rowsR,one];simp [tickR]
  obtain ⟨ll,rr,origin⟩ := pair_filter (leftR v) (rightR v)
    (by rw [←nextRows];exact alive _) (by rw [←nextRows];exact stuck _ (by omega))
  obtain ⟨thin0,thinLast⟩ := guards ll rr
  obtain ⟨tp,up,nz⟩ := parameters (n:=n) (v:=v) (by simp [one])
  have lsign : 0≤leftGap v := (of_decide_eq_true ll).2
  have rsign : rightGap v≤0 := (of_decide_eq_true rr).1
  have pos : 0≤leftGap v*v.u-rightGap v*v.t :=
    sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg rsign tp.le).trans (mul_nonneg lsign up.le))
  have persist (k : ℕ) : rowsR (n+1+k)=[inwardLeft v k,inwardRight v k] ∧
      keepR (inwardLeft v k)=true ∧ keepR (inwardRight v k)=true := by
    induction k with
    | zero => simp only [Nat.add_zero,(inward_zero v).1,(inward_zero v).2];exact ⟨nextRows.trans origin,ll,rr⟩
    | succ k ih =>
      obtain ⟨cells,hL,hR⟩ := ih
      have within := last_inward v nz k hL hR
      have thin : spread v k<1 := by
        by_cases z : k=0
        · simpa [z] using thin0
        · exact lt_of_le_of_lt (spread_mono v tp up pos (by omega) within) thinLast
      obtain ⟨noL,noR⟩ := outside_clear v k tp up hL hR thin
      let L:=inwardLeft v k
      let R:=inwardRight v k
      have form : rowsR (n+1+k+1)=[rightR L,leftR R].filter keepR := by
        rw [rowsR,cells]
        change [leftR L,rightR L,leftR R,rightR R].filter keepR=_
        change keepR (leftR L)=false at noL
        change keepR (rightR R)=false at noR
        cases a : keepR (rightR L) <;> cases b : keepR (leftR R) <;> simp [noL,noR,a,b]
      obtain ⟨p,q,full⟩ := pair_filter (rightR L) (leftR R)
        (by rw [←form];exact alive _) (by rw [←form];exact stuck _ (by omega))
      rw [(inward_next v k).1,(inward_next v k).2]
      exact ⟨form.trans full,p,q⟩
  obtain ⟨_,l,r⟩ := persist (life v+1)
  have := last_inward v nz _ l r
  omega
end MinkowskiMidpoints

namespace MinkowskiMidpoints
def packR (v : Residual) : ℤ×ℤ×ℤ×ℤ := (v.t,v.u,v.d,v.e)
def packedRows : ℕ → List (ℤ×ℤ×ℤ×ℤ) := Nat.rec [(12,7,-4,-5)] fun _ xs =>
    (xs.flatMap fun (t,u,d,e) => [(t,t+u,2*d,2*(d+e)),(t+u,u,2*(d+e)+t+u,2*e+u)]).filter
      fun (t,_,d,e) => decide (e≤0 ∧ 0≤d+t)
theorem packed_eq (n : ℕ) : (rowsR n).map packR=packedRows n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let children : ℤ×ℤ×ℤ×ℤ → List (ℤ×ℤ×ℤ×ℤ) := fun (t,u,d,e) =>
      [(t,t+u,2*d,2*(d+e)),(t+u,u,2*(d+e)+t+u,2*e+u)]
    let keep : ℤ×ℤ×ℤ×ℤ → Bool := fun (t,_,d,e) => decide (e≤0 ∧ 0≤d+t)
    change (tickR (rowsR n)).map packR=((packedRows n).flatMap children).filter keep
    rw [←ih]
    generalize rowsR n=vs
    induction vs with
    | nil => rfl
    | cons v vs tail =>
      simp only [tickR,List.flatMap_cons,List.filter_append,List.map_append,List.map_cons] at tail ⊢
      rw [tail]
      congr 1
      let l:=leftR v
      let r:=rightR v
      have lhs : keep (packR l)=keepR l := rfl
      have rhs : keep (packR r)=keepR r := rfl
      change ([l,r].filter keepR).map packR=[packR l,packR r].filter keep
      cases a : keepR l <;> cases b : keepR r <;>
        simp only [List.filter_cons,List.filter_nil,lhs,rhs,a,b,Bool.false_eq_true,if_false,if_true,List.map_cons,List.map_nil]
end MinkowskiMidpoints

namespace MinkowskiMidpoints

abbrev Tup := ℕ × ℕ × ℕ × ℕ × ℕ

def pack (u : Cell) : Tup := (u.a,u.b,u.c,u.d,u.j)

theorem pack_inj : Function.Injective pack := by
  intro u v h;cases u;cases v;simp_all [pack]

def children : Tup → List Tup := fun (a,b,c,d,j) =>
  [(a,b,a+c,b+d,2*j),(a+c,b+d,c,d,2*j+1)]
def keep (n : ℕ) : Tup → Bool := fun (a,b,c,d,j) =>
  decide (j*(12*d-5*c) ≤ 2^n*(4*d+c) ∧ 2^n*(4*b+a) ≤ (j+1)*(12*b-5*a))
def tupleLayer : ℕ → List Tup := Nat.rec [(0,1,1,1,0)]
  (fun n prev => (prev.flatMap children).filter (keep (n+1)))

private theorem map_step (n : ℕ) (xs : List Cell) :
    (((xs.flatMap fun u => [left u,right u]).filter (possible n)).map pack)=
      ((xs.map pack).flatMap children).filter (keep n) := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    simp only [List.flatMap_cons,List.filter_append,List.map_append,List.map_cons,ih]
    congr 1
    change ([left u,right u].filter (possible n)).map pack=[pack (left u),pack (right u)].filter (keep n)
    have eq (v : Cell) : keep n (pack v)=possible n v := rfl
    cases x : possible n (left u) <;> cases y : possible n (right u) <;>
      simp only [List.filter_cons,List.filter_nil,eq,x,y,Bool.false_eq_true,if_false,if_true,List.map_nil,List.map_cons]


theorem tuple_layer_eq (n : ℕ) : (live n).map pack=tupleLayer n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (((live n).flatMap fun u => [left u,right u]).filter (possible (n+1))).map pack=
      ((tupleLayer n).flatMap children).filter (keep (n+1))
    rw [←ih,map_step]

theorem member_pack {n : ℕ} {u : Cell} : pack u∈tupleLayer n ↔ u∈live n := by
  rw [←tuple_layer_eq,List.mem_map]
  exact ⟨fun ⟨v,h,e⟩ => pack_inj e ▸ h,fun h => ⟨u,h,rfl⟩⟩

end MinkowskiMidpoints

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

namespace MinkowskiMidpoints.Precision
open OMA.S_oeis_a048820 Set

theorem image_gap {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {s t : ℝ}
    (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1)
    (cs : f s=(4+s)/(12-5*s)) (ct : f t=(4+t)/(12-5*t)) (n : ℕ)
    (single : (rowsR n).length=1) : (2:ℝ)^n*|f s-f t|≤1 := by
  rw [←residual_eq,List.length_map] at single
  have card : (CapturedTuple.live n).length=1 := by
    change (tupleLayer n).length=1
    rwa [←tuple_layer_eq,List.length_map]
  obtain ⟨u,one⟩ := List.length_eq_one_iff.mp card
  obtain ⟨v,memv,sv,vs⟩ := CapturedTuple.cover hf hs cs n
  obtain ⟨w,memw,tw,wt⟩ := CapturedTuple.cover hf ht ct n
  rw [one,List.mem_singleton] at memv memw
  subst v
  subst w
  by_cases le : f t≤f s
  · rw [abs_of_nonneg (sub_nonneg.mpr le),mul_sub];linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge le)),mul_neg,mul_sub];linarith

end MinkowskiMidpoints.Precision
namespace MinkowskiMidpoints

theorem inward_mid_bound (v : Residual) (k : ℕ)
    (a : keepR (inwardLeft v k)=true) (b : keepR (inwardRight v k)=true) :
    (2:ℤ)^k*|midGap v|≤v.t+v.u := by
  obtain ⟨p,_⟩ := of_decide_eq_true a
  obtain ⟨_,q⟩ := of_decide_eq_true b
  change 2^k*midGap v-(v.t+v.u)≤0 at p
  change 0≤2^k*midGap v+(v.t+v.u) at q
  rcases le_total 0 (midGap v) with h|h
  · rw [abs_of_nonneg h];omega
  · rw [abs_of_nonpos h,mul_neg];omega

theorem logarithmic_lifetime (v : Residual) (k : ℕ) (nz : midGap v≠0)
    (a : keepR (inwardLeft v k)=true) (b : keepR (inwardRight v k)=true) :
    k≤Nat.log2 ((v.t+v.u).toNat/(midGap v).natAbs) := by
  have bound := inward_mid_bound v k a b
  have m : 0<(midGap v).natAbs := Int.natAbs_pos.mpr nz
  have w : 0≤v.t+v.u := (mul_nonneg (by positivity) (abs_nonneg _)).trans bound
  have z : (((2^k*(midGap v).natAbs:ℕ):ℤ))≤(((v.t+v.u).toNat:ℕ):ℤ) := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Int.natCast_natAbs,Int.toNat_of_nonneg w] using bound
  have n : 2^k*(midGap v).natAbs≤(v.t+v.u).toNat := by exact_mod_cast z
  have e := (Nat.le_div_iff_mul_le m).mpr n
  exact (Nat.le_log2 (Nat.ne_of_gt (lt_of_lt_of_le (Nat.two_pow_pos k) e))).mpr e

theorem determinant (n : ℕ) {v : Residual} (mem : v∈rowsR n) :
    leftGap v*v.u-rightGap v*v.t=(2:ℤ)^n*64 := by
  induction n generalizing v with
  | zero =>
    change v∈[⟨12,7,-4,-5⟩] at mem
    obtain rfl := List.mem_singleton.mp mem
    decide
  | succ n ih =>
    obtain ⟨u,hu,child⟩ := List.mem_flatMap.mp (List.mem_filter.mp mem).1
    have h := ih hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at child
    dsimp only [leftGap,rightGap] at h
    rcases child with rfl|rfl <;> dsimp [leftGap,rightGap,leftR,rightR] <;> rw [pow_succ] <;> linear_combination 2*h

theorem birth_width_zero (n : ℕ) {v : Residual} (mem : v∈rowsR n) :
    spread v 0=((2:ℚ)^n*128)/((v.t:ℚ)*v.u) := by
  have det := determinant n mem
  have q : (leftGap v:ℚ)*v.u-(rightGap v:ℚ)*v.t=(2:ℚ)^n*64 := by exact_mod_cast det
  simp only [spread,pow_zero,Nat.mul_zero,Nat.zero_add,Nat.cast_one,one_mul,Nat.cast_zero,zero_mul,add_zero,q]
  ring
end MinkowskiMidpoints

namespace MinkowskiMidpoints

theorem denominators_coprime (n : ℕ) {v : Residual} (mem : v∈rowsR n) : IsCoprime v.t v.u := by
  induction n generalizing v with
  | zero =>
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨3,-5,by decide⟩
  | succ n ih =>
    obtain ⟨p,hp,child⟩ := List.mem_flatMap.mp (List.mem_filter.mp mem).1
    obtain ⟨x,y,bez⟩ := ih hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at child
    rcases child with rfl|rfl
    · exact ⟨x-y,y,by dsimp [leftR]; linear_combination bez⟩
    · exact ⟨x,y-x,by dsimp [rightR]; linear_combination bez⟩

theorem central_identity (n : ℕ) {v : Residual} (mem : v∈rowsR n) :
    leftGap v*(v.t+v.u)-midGap v*v.t=(2:ℤ)^n*64 ∧
    midGap v*v.u-rightGap v*(v.t+v.u)=(2:ℤ)^n*64 := by
  have h := determinant n mem
  dsimp [midGap]
  constructor <;> linear_combination h

theorem central_common_divisor (n : ℕ) {v : Residual} (mem : v∈rowsR n) {d : ℤ}
    (a : d∣midGap v) (b : d∣v.t+v.u) : d∣(2:ℤ)^(n+6) := by
  rw [pow_add,show (2:ℤ)^6=64 by decide,←(central_identity n mem).1]
  exact dvd_sub (dvd_mul_of_dvd_right b _) (dvd_mul_of_dvd_left a _)

theorem live_linear_limit (n : ℕ) {v : Residual} (mem : v∈rowsR n) (k : ℕ)
    (liveL : keepR (inwardLeft v k)=true) (liveR : keepR (inwardRight v k)=true) :
    (k:ℤ)*(abs (midGap v))*(v.t+v.u) ≤ (2:ℤ)^n*64 := by
  obtain ⟨tp,up,_⟩ := parameters mem
  obtain ⟨_,a⟩ := of_decide_eq_true liveL
  obtain ⟨b,_⟩ := of_decide_eq_true liveR
  change 0≤2^k*(leftGap v+k*midGap v)-(v.t+k*(v.t+v.u))+(v.t+k*(v.t+v.u)) at a
  change (2:ℤ)^k*(rightGap v+k*midGap v)≤0 at b
  have pp : (0:ℤ)<2^k := by positivity
  have ll := nonneg_of_mul_nonneg_right (show (0:ℤ)≤2^k*(leftGap v+k*midGap v) by linarith only [a]) pp
  have rr := nonpos_of_mul_nonpos_right b pp
  have sp : 0≤v.t+v.u := by omega
  rcases le_total 0 (midGap v) with pos|neg
  · rw [abs_of_nonneg pos,←(central_identity n mem).2]
    have h := mul_nonpos_of_nonpos_of_nonneg rr sp
    nlinarith only [h,mul_nonneg pos up.le]
  · rw [abs_of_nonpos neg,←(central_identity n mem).1]
    have h := mul_nonneg ll sp
    nlinarith only [h,mul_nonpos_of_nonpos_of_nonneg neg tp.le]
end MinkowskiMidpoints

namespace MinkowskiMidpoints
theorem returns_if_thin {v : Residual} (one : rowsR n=[v])
    (thin_when : ∀ k,keepR (inwardLeft v k)=true → keepR (inwardRight v k)=true → spread v k<1) :
    ∃ m : ℕ, n < m ∧ (rowsR m).length=1 := by
  by_contra! stuck
  have nextRows : rowsR (n+1)=[leftR v,rightR v].filter keepR := by rw [rowsR,one];simp [tickR]
  obtain ⟨ll,rr,origin⟩ := MinkowskiMidpoints.pair_filter (leftR v) (rightR v)
    (by rw [←nextRows];exact alive _) (by rw [←nextRows];exact stuck _ (by omega))
  obtain ⟨tp,up,nz⟩ := parameters (n:=n) (v:=v) (by simp [one])
  have persist (k : ℕ) : rowsR (n+1+k)=[inwardLeft v k,inwardRight v k] ∧
      keepR (inwardLeft v k)=true ∧ keepR (inwardRight v k)=true := by
    induction k with
    | zero => simp only [Nat.add_zero,(inward_zero v).1,(inward_zero v).2];exact ⟨nextRows.trans origin,ll,rr⟩
    | succ k ih =>
      obtain ⟨cells,hL,hR⟩ := ih
      have thin := thin_when k hL hR
      obtain ⟨noL,noR⟩ := outside_clear v k tp up hL hR thin
      let L:=inwardLeft v k
      let R:=inwardRight v k
      have form : rowsR (n+1+k+1)=[rightR L,leftR R].filter keepR := by
        rw [rowsR,cells]
        change [leftR L,rightR L,leftR R,rightR R].filter keepR=_
        change keepR (leftR L)=false at noL
        change keepR (rightR R)=false at noR
        cases a : keepR (rightR L) <;> cases b : keepR (leftR R) <;> simp [noL,noR,a,b]
      obtain ⟨p,q,full⟩ := MinkowskiMidpoints.pair_filter (rightR L) (leftR R)
        (by rw [←form];exact alive _) (by rw [←form];exact stuck _ (by omega))
      rw [(inward_next v k).1,(inward_next v k).2]
      exact ⟨form.trans full,p,q⟩
  obtain ⟨_,l,r⟩ := persist (life v+1)
  have := last_inward v nz _ l r
  omega

theorem spread_small {v : Residual} {n K k : ℕ} (mem : v∈rowsR n) (limit : k≤K)
    (big : (2:ℤ)^(n+K)*128<v.t*v.u) : spread v k<1 := by
  obtain ⟨tp,up,_⟩ := parameters mem
  have pp : 0<(v.t:ℚ) := by exact_mod_cast tp
  have qq : 0<(v.u:ℚ) := by exact_mod_cast up
  have cap : (2:ℚ)^(n+K)*128 < (v.t:ℚ)*v.u := by exact_mod_cast big
  have le : (2:ℚ)^k≤2^K := pow_le_pow_right₀ (by norm_num) limit
  have det : (leftGap v:ℚ)*v.u-(rightGap v:ℚ)*v.t=(2:ℚ)^n*64 := by exact_mod_cast determinant n mem
  have less : (2:ℚ)^k*(2^n*128)<(v.t:ℚ)*v.u := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right le (by positivity)) _
    rw [pow_add] at cap
    linarith only [cap]
  have width : (2*(k:ℚ)+1)*((v.t:ℚ)*v.u)≤
      ((v.t:ℚ)+k*((v.t:ℚ)+v.u))*((v.u:ℚ)+k*((v.t:ℚ)+v.u)) := by
    have h : 0≤(k:ℚ)*((v.t:ℚ)^2+v.u^2) := by positivity
    have h2 : 0≤(k:ℚ)^2*((v.t:ℚ)+v.u)^2 := by positivity
    nlinarith only [h,h2]
  dsimp only [spread]
  rw [det,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  push_cast
  have peak := mul_lt_mul_of_pos_left less (show 0<2*(k:ℚ)+1 by positivity)
  nlinarith only [peak,width]

theorem uncertainty_at_fork {v : Residual} {n : ℕ} (one : rowsR n=[v])
    (never : ∀ m : ℕ, n < m → (rowsR m).length≠1) (K : ℕ)
    (big : (2:ℤ)^(n+K)*128<v.t*v.u) :
    ((K:ℤ)+1)*abs (midGap v)*(v.t+v.u)≤(2:ℤ)^n*64 := by
  have mem : v∈rowsR n := by simp [one]
  obtain ⟨tp,up,nz⟩ := parameters mem
  by_contra! small
  obtain ⟨m,advance,unique⟩ := returns_if_thin one (fun k l r => by
    have linear := live_linear_limit n mem k l r
    have within : k≤K := by
      by_contra! bad
      have order : (K:ℤ)+1≤k := by exact_mod_cast bad
      have bound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right order (abs_nonneg (midGap v))) (show 0≤v.t+v.u by omega)
      linarith only [small,bound,linear]
    exact spread_small mem within big)
  exact never m advance unique
end MinkowskiMidpoints

namespace MinkowskiMidpoints

theorem common_exact (n : ℕ) {v : Residual} (mem : v∈rowsR n) {d : ℤ} (sum : d∣v.t+v.u) :
    d∣midGap v ↔ d∣(2:ℤ)^(n+6) := by
  refine ⟨fun h => central_common_divisor n mem h sum,?_⟩
  intro pow
  rw [pow_add,show (2:ℤ)^6=64 by decide] at pow
  obtain ⟨A,B⟩ := central_identity n mem
  have p : d∣midGap v*v.t := by
    have diff := dvd_sub (dvd_mul_of_dvd_right sum (leftGap v)) pow
    exact (show leftGap v*(v.t+v.u)-2^n*64=midGap v*v.t by linarith only [A]) ▸ diff
  have q : d∣midGap v*v.u := by
    have add := dvd_add pow (dvd_mul_of_dvd_right sum (rightGap v))
    exact (show 2^n*64+rightGap v*(v.t+v.u)=midGap v*v.u by linarith only [B]) ▸ add
  obtain ⟨a,b,one⟩ := denominators_coprime n mem
  have mix := dvd_add (dvd_mul_of_dvd_right p a) (dvd_mul_of_dvd_right q b)
  exact (show a*(midGap v*v.t)+b*(midGap v*v.u)=midGap v by linear_combination midGap v*one) ▸ mix

theorem denominator_size (n : ℕ) {v : Residual} (mem : v∈rowsR n) : v.t+v.u ≤ (2:ℤ)^n*19 := by
  induction n generalizing v with
  | zero => obtain rfl := List.mem_singleton.mp mem;decide
  | succ n ih =>
    obtain ⟨p,hp,child⟩ := List.mem_flatMap.mp (List.mem_filter.mp mem).1
    obtain ⟨tp,up,_⟩ := parameters hp
    have h := ih hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at child
    rcases child with rfl|rfl <;> dsimp [leftR,rightR] <;> rw [pow_succ] <;> linarith

theorem common_lifetime (n : ℕ) {v : Residual} (mem : v∈rowsR n) {d : ℤ} (pos : 0<d)
    (sum : d∣v.t+v.u) (power : d∣(2:ℤ)^(n+6)) (k : ℕ)
    (l : keepR (inwardLeft v k)=true) (r : keepR (inwardRight v k)=true) :
    (2:ℤ)^k*d ≤ v.t+v.u := by
  have dv := (common_exact n mem sum).mpr power
  obtain ⟨_,_,nz⟩ := parameters mem
  have mag : 0<abs (midGap v) := abs_pos.mpr nz
  have dv' : d∣abs (midGap v) := by
    rcases le_total 0 (midGap v) with h|h
    · simpa [abs_of_nonneg h] using dv
    · simpa [abs_of_nonpos h] using (dvd_neg.mpr dv)
  have lower := Int.le_of_dvd mag dv'
  exact (mul_le_mul_of_nonneg_left lower (by positivity)).trans (inward_mid_bound v k l r)
end MinkowskiMidpoints

namespace MinkowskiMidpoints

theorem return_of_divisor {n K : ℕ} {v : Residual} (one : rowsR n=[v]) {d : ℤ}
    (pos : 0 < d) (sum : d ∣ v.t+v.u) (pow : d ∣ (2:ℤ)^(n+6))
    (cut : v.t+v.u < (2:ℤ)^(K+1)*d) (width : (2:ℤ)^(n+K)*128 < v.t*v.u) :
    ∃ m : ℕ, n < m ∧ (rowsR m).length=1 := by
  have mem : v ∈ rowsR n := by simp [one]
  apply returns_if_thin one
  intro k l r
  apply spread_small mem _ width
  by_contra! bad
  have lower : (2:ℤ)^(K+1) ≤ 2^k := pow_le_pow_right₀ (by norm_num) bad
  exact (not_le_of_gt cut) ((mul_le_mul_of_nonneg_right lower pos.le).trans (common_lifetime n mem pos sum pow k l r))

theorem return_of_dyadic_sum {n : ℕ} {v : Residual} (one : rowsR n=[v])
    (dyadic : v.t+v.u ∣ (2:ℤ)^(n+6)) (width : (2:ℤ)^n*128 < v.t*v.u) :
    ∃ m : ℕ, n < m ∧ (rowsR m).length=1 := by
  have mem : v ∈ rowsR n := by simp [one]
  obtain ⟨tp,up,_⟩ := parameters mem
  exact return_of_divisor (K:=0) one (show 0 < v.t+v.u by omega) dvd_rfl dyadic
    (by norm_num; omega) (by simpa using width)
end MinkowskiMidpoints

namespace MinkowskiMidpoints

theorem live_iff (v : Residual) (k : ℕ) :
    (keepR (inwardLeft v k)=true ∧ keepR (inwardRight v k)=true) ↔
    (2:ℤ)^k*abs (midGap v) ≤ v.t+v.u ∧ 0 ≤ leftGap v+k*midGap v ∧ rightGap v+k*midGap v ≤ 0 := by
  have positive : (0:ℤ)<2^k := by positivity
  constructor
  · rintro ⟨left,right⟩
    have a := inward_mid_bound v k left right
    obtain ⟨_,l⟩ := of_decide_eq_true left
    obtain ⟨r,_⟩ := of_decide_eq_true right
    change 0 ≤ 2^k*(leftGap v+k*midGap v)-(v.t+k*(v.t+v.u))+(v.t+k*(v.t+v.u)) at l
    change (2:ℤ)^k*(rightGap v+k*midGap v) ≤ 0 at r
    exact ⟨a,nonneg_of_mul_nonneg_right (by linarith only [l]) positive,nonpos_of_mul_nonpos_right r positive⟩
  · rintro ⟨bound,ll,rr⟩
    have up := mul_le_mul_of_nonneg_left (le_abs_self (midGap v)) positive.le
    have lo := mul_le_mul_of_nonneg_left (neg_le_abs (midGap v)) positive.le
    rw [mul_neg] at lo
    constructor
    · apply decide_eq_true
      change 2^k*midGap v-(v.t+v.u) ≤ 0 ∧ 0 ≤ 2^k*(leftGap v+k*midGap v)-(v.t+k*(v.t+v.u))+(v.t+k*(v.t+v.u))
      exact ⟨by linarith,(by have := mul_nonneg positive.le ll;linarith)⟩
    · apply decide_eq_true
      change (2:ℤ)^k*(rightGap v+k*midGap v) ≤ 0 ∧ 0 ≤ 2^k*midGap v+(v.t+v.u)
      exact ⟨mul_nonpos_of_nonneg_of_nonpos positive.le rr,by linarith⟩

theorem earlier_live (v : Residual) {k j : ℕ} (order : j ≤ k)
    (zero : keepR (inwardLeft v 0)=true ∧ keepR (inwardRight v 0)=true)
    (atK : keepR (inwardLeft v k)=true ∧ keepR (inwardRight v k)=true) :
    keepR (inwardLeft v j)=true ∧ keepR (inwardRight v j)=true := by
  obtain ⟨_,l0,r0⟩ := (live_iff v 0).mp zero
  obtain ⟨cap,lk,rk⟩ := (live_iff v k).mp atK
  simp only [Nat.cast_zero,zero_mul,add_zero] at l0 r0
  apply (live_iff v j).mpr
  refine ⟨(mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) order) (abs_nonneg (midGap v))).trans cap,?_⟩
  have jk : (j:ℤ) ≤ k := by exact_mod_cast order
  by_cases plus : 0 ≤ midGap v
  · exact ⟨add_nonneg l0 (mul_nonneg (by positivity) plus),by have := mul_le_mul_of_nonneg_right jk plus;omega⟩
  · have neg : midGap v ≤ 0 := by omega
    exact ⟨by have := mul_le_mul_of_nonpos_right jk neg;omega,add_nonpos r0 (mul_nonpos_of_nonneg_of_nonpos (by positivity) neg)⟩
end MinkowskiMidpoints

namespace MinkowskiMidpoints
def horizon (v : Residual) : ℕ := min (life v) (Nat.log2 ((v.t+v.u).toNat/(midGap v).natAbs))

theorem horizon_spec {n : ℕ} {v : Residual} (mem : v ∈ rowsR n) (k : ℕ)
    (start : keepR (inwardLeft v 0)=true ∧ keepR (inwardRight v 0)=true) :
    keepR (inwardLeft v k)=true ∧ keepR (inwardRight v k)=true ↔ k ≤ horizon v := by
  obtain ⟨tp,up,nz⟩ := parameters mem
  constructor
  · intro z
    exact le_min (last_inward v nz k z.1 z.2) (logarithmic_lifetime v k nz z.1 z.2)
  · intro h
    have numeric := (le_min_iff.mp h).2
    have lin := (le_min_iff.mp h).1
    obtain ⟨base,left,right⟩ := (live_iff v 0).mp start
    simp only [pow_zero,one_mul,Nat.cast_zero,zero_mul,add_zero] at base left right
    have sz : 0 ≤ v.t+v.u := by omega
    have cn : 0 < (midGap v).natAbs := Int.natAbs_pos.mpr nz
    have ab : (midGap v).natAbs ≤ (v.t+v.u).toNat := by
      exact_mod_cast (show (((midGap v).natAbs:ℕ):ℤ) ≤ (((v.t+v.u).toNat:ℕ):ℤ) by simpa only [Int.natCast_natAbs,Int.toNat_of_nonneg sz] using base)
    have nonzero : (v.t+v.u).toNat/(midGap v).natAbs ≠ 0 := Nat.ne_of_gt (Nat.div_pos ab cn)
    have th := (Nat.le_div_iff_mul_le cn).mp ((Nat.le_log2 nonzero).mp numeric)
    have dy : (2:ℤ)^k*abs (midGap v) ≤ v.t+v.u := by
      have c := (show (((2^k*(midGap v).natAbs:ℕ):ℤ)) ≤ (((v.t+v.u).toNat:ℕ):ℤ) by exact_mod_cast th)
      simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Int.natCast_natAbs,Int.toNat_of_nonneg sz] using c
    apply (live_iff v k).mpr
    refine ⟨dy,?_⟩
    by_cases plus : 0 < midGap v
    · simp only [life,if_pos plus] at lin
      have pos : 0 ≤ (-rightGap v)/midGap v := Int.ediv_nonneg (by omega) plus.le
      have order : (k:ℤ) ≤ (-rightGap v)/midGap v := by exact_mod_cast (show (k:ℤ) ≤ (((-rightGap v)/midGap v).toNat:ℕ) by exact_mod_cast lin) |>.trans_eq (Int.toNat_of_nonneg pos)
      have lim := (Int.le_ediv_iff_mul_le plus).mp order
      exact ⟨add_nonneg left (mul_nonneg (by positivity) plus.le),by linarith⟩
    · have neg : 0 < -midGap v := by omega
      simp only [life,if_neg plus] at lin
      have pos : 0 ≤ leftGap v/(-midGap v) := Int.ediv_nonneg left neg.le
      have c : (k:ℤ) ≤ ((leftGap v/(-midGap v)).toNat:ℕ) := by exact_mod_cast lin
      rw [Int.toNat_of_nonneg pos] at c
      have lim := (Int.le_ediv_iff_mul_le neg).mp c
      exact ⟨by linarith,add_nonpos right (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega))⟩

theorem return_of_exact_time {n : ℕ} {v : Residual} (one : rowsR n=[v])
    (zero : spread v 0 < 1) (last : spread v (horizon v) < 1) :
    ∃ m : ℕ, n < m ∧ (rowsR m).length=1 := by
  have mem : v ∈ rowsR n := by simp [one]
  obtain ⟨tp,up,nz⟩ := parameters mem
  have det : 0 ≤ leftGap v*v.u-rightGap v*v.t := by rw [determinant n mem];positivity
  apply returns_if_thin one
  intro k l r
  have le : k ≤ horizon v := le_min (last_inward v nz k l r) (logarithmic_lifetime v k nz l r)
  rcases k with _|k
  · exact zero
  · exact (spread_mono v tp up det (by omega) le).trans_lt last
end MinkowskiMidpoints

namespace MinkowskiMidpoints
theorem returns_if_no_exterior {v : Residual} (one : rowsR n=[v])
    (clear : ∀ k,rowsR (n+1+k)=[inwardLeft v k,inwardRight v k] →
      keepR (inwardLeft v k)=true → keepR (inwardRight v k)=true →
      keepR (leftR (inwardLeft v k))=false ∧ keepR (rightR (inwardRight v k))=false) :
    ∃ m : ℕ, n < m ∧ (rowsR m).length=1 := by
  by_contra! stuck
  have nextRows : rowsR (n+1)=[leftR v,rightR v].filter keepR := by rw [rowsR,one];simp [tickR]
  obtain ⟨ll,rr,origin⟩ := MinkowskiMidpoints.pair_filter (leftR v) (rightR v)
    (by rw [←nextRows];exact alive _) (by rw [←nextRows];exact stuck _ (by omega))
  obtain ⟨tp,up,nz⟩ := parameters (n:=n) (v:=v) (by simp [one])
  have persist (k : ℕ) : rowsR (n+1+k)=[inwardLeft v k,inwardRight v k] ∧
      keepR (inwardLeft v k)=true ∧ keepR (inwardRight v k)=true := by
    induction k with
    | zero => simp only [Nat.add_zero,(inward_zero v).1,(inward_zero v).2];exact ⟨nextRows.trans origin,ll,rr⟩
    | succ k ih =>
      obtain ⟨cells,hL,hR⟩ := ih
      obtain ⟨noL,noR⟩ := clear k cells hL hR
      let L:=inwardLeft v k
      let R:=inwardRight v k
      have form : rowsR (n+1+k+1)=[rightR L,leftR R].filter keepR := by
        rw [rowsR,cells]
        change [leftR L,rightR L,leftR R,rightR R].filter keepR=_
        change keepR (leftR L)=false at noL
        change keepR (rightR R)=false at noR
        cases a : keepR (rightR L) <;> cases b : keepR (leftR R) <;> simp [noL,noR,a,b]
      obtain ⟨p,q,full⟩ := MinkowskiMidpoints.pair_filter (rightR L) (leftR R)
        (by rw [←form];exact alive _) (by rw [←form];exact stuck _ (by omega))
      rw [(inward_next v k).1,(inward_next v k).2]
      exact ⟨form.trans full,p,q⟩
  obtain ⟨_,l,r⟩ := persist (life v+1)
  have := last_inward v nz _ l r
  omega


def outside (v : Residual) (k : ℕ) : Prop :=
  let s:=v.t+v.u
  let l:=leftGap v
  let r:=rightGap v
  let g:=midGap v
  let p:ℤ:=2^k
  (p*(l+(k+1)*g) ≤ v.t+(k+1)*s ∧ v.t+k*s ≤ 2*p*(l+k*g)) ∨
  (2*p*(r+k*g) ≤ -(v.u+k*s) ∧ -(v.u+(k+1)*s) ≤ p*(r+(k+1)*g))

theorem exact_exterior (v : Residual) (k : ℕ) :
    outside v k ↔ keepR (leftR (inwardLeft v k))=true ∨ keepR (rightR (inwardRight v k))=true := by
  have alive_ (w : Residual) : keepR w=true ↔ w.e≤0 ∧ 0≤w.d+w.t := ⟨of_decide_eq_true,decide_eq_true⟩
  rw [alive_,alive_]
  dsimp only [outside,leftR,rightR,inwardLeft,inwardRight]
  constructor <;> rintro (⟨a,b⟩|⟨a,b⟩)
  · left;constructor <;> push_cast at * <;> nlinarith only [a,b]
  · right;constructor <;> push_cast at * <;> nlinarith only [a,b]
  · left;constructor <;> push_cast at * <;> nlinarith only [a,b]
  · right;constructor <;> push_cast at * <;> nlinarith only [a,b]

theorem obstructed_exterior {v : Residual} {n : ℕ} (one : rowsR n=[v])
    (never : ∀ m : ℕ, n < m → (rowsR m).length≠1) :
    ∃ k ≤ horizon v, rowsR (n+1+k)=[inwardLeft v k,inwardRight v k] ∧ outside v k := by
  have mem : v ∈ rowsR n := by simp [one]
  obtain ⟨_,_,nz⟩ := parameters mem
  by_contra! no
  obtain ⟨m,later,single⟩ := returns_if_no_exterior one (fun k cells l r => by
    have bound : k ≤ horizon v := le_min (last_inward v nz k l r) (logarithmic_lifetime v k nz l r)
    have absent := no k bound cells
    rw [exact_exterior] at absent
    exact ⟨Bool.eq_false_iff.mpr (fun h => absent (Or.inl h)),Bool.eq_false_iff.mpr (fun h => absent (Or.inr h))⟩)
  exact never m later single
end MinkowskiMidpoints

namespace MinkowskiMidpoints
open Set OMA.S_oeis_a048820

theorem last_fork {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {x y : ℝ}
    (hx : x ∈ Ioo (0:ℝ) 1) (cx : f x=(4+x)/(12-5*x)) (hy : y ∈ Ioo (0:ℝ) 1)
    (cy : f y=(4+y)/(12-5*y)) (different : x≠y) (base : ℕ) (one : (rowsR base).length=1) :
    ∃ n ≥ base, ∃ v : Residual, rowsR n=[v] ∧
      (∀ m : ℕ,n < m → (rowsR m).length≠1) ∧
      ∃ k ≤ horizon v, rowsR (n+1+k)=[inwardLeft v k,inwardRight v k] ∧ outside v k := by
  have im : f x≠f y := by
    intro same;rw [cx,cy] at same
    have cross := (div_eq_div_iff (show 12-5*x≠0 by linarith [hx.2]) (show 12-5*y≠0 by linarith [hy.2])).mp same
    exact different (by nlinarith)
  have gap : 0 < |f x-f y| := abs_pos.mpr (sub_ne_zero.mpr im)
  obtain ⟨A,big⟩ := exists_nat_gt (1/|f x-f y|)
  let N:=max A base
  have bounded (m : ℕ) (hm : (rowsR m).length=1) : m ≤ N := by
    by_contra! larger
    have order : A ≤ m := (le_max_left A base).trans larger.le
    have far : (1:ℝ)/|f x-f y| < 2^m := big.trans_le (by exact_mod_cast order.trans (Nat.lt_two_pow_self.le))
    have close_ := Precision.image_gap hf ⟨hx.1.le,hx.2.le⟩ ⟨hy.1.le,hy.2.le⟩ cx cy m hm
    exact (not_lt_of_ge close_) ((div_lt_iff₀ gap).mp far)
  let n:=Nat.findGreatest (fun i => (rowsR i).length=1) N
  have bn : base ≤ n := Nat.le_findGreatest (le_max_right A base) one
  have sing : (rowsR n).length=1 := Nat.findGreatest_spec (P:=fun i => (rowsR i).length=1) (le_max_right A base) one
  have never (m : ℕ) (greater : n < m) : (rowsR m).length≠1 := by
    intro h
    exact (not_le_of_gt greater) (Nat.le_findGreatest (bounded m h) h)
  obtain ⟨v,atn⟩ := List.length_eq_one_iff.mp sing
  exact ⟨n,bn,v,atn,never,obstructed_exterior atn never⟩
end MinkowskiMidpoints

namespace MinkowskiMidpoints.ExteriorEvidence
open Set OMA.S_oeis_a048820
theorem obstruction : OMA.R_oeis_a048820_R1_H3_R3.H2 := by
  intro f hf x hx cx y hy cy ne base level seed
  change (packedRows base).length=1 at seed
  rw [←packed_eq,List.length_map] at seed
  obtain ⟨n,lo,v,one,never,k,limit,pair,outer⟩ := last_fork hf hx cx hy cy ne base seed
  refine ⟨n,by omega,v.t,v.u,v.d,v.e,?_,?_,k,limit,?_,outer⟩
  · change packedRows n=[packR v];rw [←packed_eq,one];rfl
  · intro m later
    change (packedRows m).length≠1;rw [←packed_eq,List.length_map];exact never m later
  · change packedRows (n+1+k)=[packR (inwardLeft v k),packR (inwardRight v k)]
    rw [←packed_eq,pair];rfl
end MinkowskiMidpoints.ExteriorEvidence

theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R3.H2 := MinkowskiMidpoints.ExteriorEvidence.obstruction
