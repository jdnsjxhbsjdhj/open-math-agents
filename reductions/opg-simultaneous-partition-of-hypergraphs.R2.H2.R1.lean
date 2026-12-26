import OMAReductions.R_opg_simultaneous_partition_of_hypergraphs_R2

/-!
# Simultaneous partitions via weighted traces

Use the smaller family with m edges to select vertices of degree above
m^(1−2/(2r+1)). Freeze colours on those vertices. At most O_r(m^(2r/(2r+1)))
edges of either family are wholly frozen. Each other edge contributes to its
conditional mean a fixed weight times the indicator of an injective trace.
The finite questions below ask for both weighted scores to meet their means.

After freezing, the larger family has a positive fraction of completions at
its mean, by a fourth-moment bound for sums of local functions. For the
smaller family, the variance is controlled by incidences outside the frozen
set. This gives one common error function even for unrelated edge counts.

Sources: Kühn and Osthus, Simultaneous partition of hypergraphs.
The average, product-space exchange and selection calculations adapt
@Deldor14's https://github.com/lefttosolve2/open-math-agents/pull/275603 .
The local fourth-moment inequality and quartic minorant adapt @Deldor14's
https://github.com/lefttosolve2/open-math-agents/pull/285481 .
-/
namespace OMA.R_opg_simultaneous_partition_of_hypergraphs_R2_H2_R1
open Finset Filter Asymptotics OMA.S_opg_simultaneous_partition_of_hypergraphs
open scoped Classical
noncomputable section

/-- Simultaneous three-colour cuts in two weighted graphs. Empty and singleton
edges add constants only. Repeated edges are represented by distinct indices. -/
def H1 : Prop :=
    ∀ (V I : Type) [Fintype V] [DecidableEq V] (H K : Finset I) (A : I → Finset V) (w : I → ℕ),
      (∀ e ∈ H, (A e).card < 3) → (∀ e ∈ K, (A e).card < 3) →
      let score := fun (S : Finset I) (b : V → Fin 3) =>
        ∑ i ∈ S, if Set.InjOn b (A i) then w i else 0
      ∃ a : V → Fin 3,
        (∑ b, score H b) ≤ Fintype.card (V → Fin 3) * score H a ∧
        (∑ b, score K b) ≤ Fintype.card (V → Fin 3) * score K a

/-- The higher-colour finite question. Edge sizes can be mixed but all
are strictly below the palette size. The targets are exact uniform means. -/
def H2 : Prop :=
  ∀ r : ℕ, 4 ≤ r →
    ∀ (V I : Type) [Fintype V] [DecidableEq V] (H K : Finset I) (A : I → Finset V) (w : I → ℕ),
      (∀ e ∈ H, (A e).card < r) → (∀ e ∈ K, (A e).card < r) →
      let score := fun (S : Finset I) (b : V → Fin r) =>
        ∑ i ∈ S, if Set.InjOn b (A i) then w i else 0
      ∃ a : V → Fin r,
        (∑ b, score H b) ≤ Fintype.card (V → Fin r) * score H a ∧
        (∑ b, score K b) ≤ Fintype.card (V → Fin r) * score K a

variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} [NeZero r]

private theorem finite_case (graphs : H1) (higher : H2) (r : ℕ) (hr : 2 ≤ r) :
    ∀ (V I : Type) [Fintype V] [DecidableEq V] (H K : Finset I) (A : I → Finset V) (w : I → ℕ),
      (∀ e ∈ H, (A e).card < r) → (∀ e ∈ K, (A e).card < r) →
      let score := fun (S : Finset I) (b : V → Fin r) =>
        ∑ i ∈ S, if Set.InjOn b (A i) then w i else 0
      ∃ a : V → Fin r,
        (∑ b, score H b) ≤ Fintype.card (V → Fin r) * score H a ∧
        (∑ b, score K b) ≤ Fintype.card (V → Fin r) * score K a := by
  rcases hr.eq_or_lt with h|h
  · subst r
    intro V I _ _ H K A w h k score
    have eq (S : Finset I) (hs : ∀ e ∈ S, (A e).card < 2) (b : V → Fin 2) :
        score S b = ∑ e ∈ S, w e := by
      apply sum_congr rfl
      intro e he
      have inj : Set.InjOn b (A e) := fun x hx y hy _ =>
        card_le_one.mp (Nat.le_of_lt_succ (hs e he)) x hx y hy
      exact if_pos inj
    exact ⟨fun _ => 0, by simp [eq H h], by simp [eq K k]⟩
  rcases (show 3 ≤ r by omega).eq_or_lt with e|e
  · subst r; exact graphs
  · exact higher r e


/- The fourth-moment bound applies after *any* partial colouring is fixed.
The random summands may depend arbitrarily on their own edge.  Adapted from
@Deldor14's single-family estimate, including the quartic minorant.
Source: https://github.com/lefttosolve2/open-math-agents/pull/285481 -/
set_option maxHeartbeats 2400000 in
private theorem local_mass (hr : 2 ≤ r) (K0 : Finset (Finset V)) (hk0 : ∀ e ∈ K0, e.card = r)
    (X0 : Finset V → (V → Fin r) → ℝ)
    (loc0 : ∀ e ∈ K0, ∀ c b, (∀ v ∈ e, c v = b v) → X0 e c = X0 e b)
    (z0 : ∀ e ∈ K0, ∑ c, X0 e c = 0) :
    (Fintype.card (V → Fin r) : ℝ) ≤
      (#{c | 0 ≤ ∑ e ∈ K0, X0 e c} : ℝ) * (8*(16*(r:ℝ))^r) := by
  let av {I : Type} [Fintype I] (f : I → ℝ) : ℝ := (∑ i, f i) / Fintype.card I
  have av_def {I : Type} [Fintype I] (f : I → ℝ) : av f = (∑ i, f i) / Fintype.card I := rfl
  have mono {I : Type} [Fintype I] {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : av f ≤ av g :=
    div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)
  have nn {I : Type} [Fintype I] {f : I → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ av f :=
    div_nonneg (sum_nonneg fun i _ => h i) (by positivity)
  have con {I : Type} [Fintype I] [Nonempty I] (x : ℝ) : av (fun _ : I => x) = x := by
    have t : (Fintype.card I : ℝ) ≠ 0 := by positivity
    simp only [av,sum_const,card_univ,nsmul_eq_mul]
    field_simp
  have add {I : Type} [Fintype I] (f g : I → ℝ) :
      av (fun i => f i + g i) = av f + av g := by rw [av_def,sum_add_distrib,add_div]
  have sub {I : Type} [Fintype I] (f g : I → ℝ) :
      av (fun i => f i - g i) = av f - av g := by rw [av_def,sum_sub_distrib,sub_div]
  have mul {I : Type} [Fintype I] (a : ℝ) (g : I → ℝ) :
      av (fun i => a * g i) = a * av g := by rw [av_def,← mul_sum,mul_div_assoc]
  have commute {I J : Type} [Fintype I] [Fintype J] (f : I → J → ℝ) :
      av (fun i => av (f i)) = av (fun j => av fun i => f i j) := by
    simp only [av,div_eq_mul_inv,← sum_mul]
    rw [sum_comm,mul_right_comm]
  have avsum {I : Type} [Fintype I] {A : Type} (s : Finset A) (f : A → I → ℝ) :
      av (fun i => ∑ a ∈ s, f a i) = ∑ a ∈ s, av (f a) := by
    simp only [av,div_eq_mul_inv,← sum_mul]
    rw [sum_comm]

  let m2 {I : Type} [Fintype I] (f : I → ℝ) := av fun i => f i ^ 2
  let m4 {I : Type} [Fintype I] (f : I → ℝ) := av fun i => f i ^ 4
  have pos2 {I : Type} [Fintype I] (f : I → ℝ) : 0 ≤ m2 f := nn fun _ => sq_nonneg _
  have cross {I : Type} [Fintype I] (a b : I → ℝ) :
      (av fun i => a i ^ 2 * b i ^ 2)^2 ≤ m4 a * m4 b := by
    have h := sum_mul_sq_le_sq_mul_sq univ (fun i => a i ^ 2) (fun i => b i ^ 2)
    simp only [← pow_mul] at h
    unfold m4 av
    rw [div_pow,div_mul_div_comm, sq (Fintype.card I : ℝ)]
    exact div_le_div_of_nonneg_right h (by positivity)

  have mixed {I : Type} [Fintype I] (a b : I → ℝ) (L K : ℝ) (hL : 0 ≤ L) (hk : 16*L ≤ K)
      (ha : m4 a ≤ K * m2 a ^ 2) (hb : m4 b ≤ L * m2 b ^ 2) :
      4 * (av fun i => a i ^ 2 * b i ^ 2) ≤ K * m2 a * m2 b := by
    have hn : 0 ≤ K := by linarith
    have u := pos2 a
    have v := pos2 b
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ = 16 * (av fun i => a i ^ 2 * b i ^ 2)^2 := by ring
      _ ≤ 16 * (m4 a * m4 b) := by gcongr; exact cross a b
      _ ≤ 16 * (K * m2 a ^ 2 * (L * m2 b ^ 2)) := by
        have h : 0 ≤ m4 b := nn fun i => by positivity
        gcongr
      _ = 16*L * (K * m2 a ^ 2 * m2 b ^ 2) := by ring
      _ ≤ K * (K * m2 a ^ 2 * m2 b ^ 2) := by gcongr
      _ = _ := by ring

  have bound {J : Type} [Fintype J] [Nonempty J] (g : J → ℝ) (h : ∀ j, 0 ≤ g j) (j : J) :
      g j ≤ Fintype.card J * av g := by
    have hn : (Fintype.card J:ℝ) ≠ 0 := by positivity
    rw [av_def,mul_div_cancel₀ _ hn]
    exact single_le_sum (fun i _ => h i) (mem_univ j)

  have resample {J : Type} [Fintype J] [Nonempty J] (v : V)
      (f : (V → J) → ℝ) :
      av (fun c : V → J => av fun j => f (Function.update c v j)) = av f := by
    let T : ((V → J) × J) → ((V → J) × J) := fun p => (Function.update p.1 v p.2,p.1 v)
    have ht : Function.Involutive T := by
      rintro ⟨c,j⟩
      simp [T, Function.update_idem,Function.update_eq_self]
    have h := Fintype.sum_equiv (Function.Involutive.toPerm T ht)
      (fun p => f (Function.update p.1 v p.2)) (fun p => f p.1) (fun _ => rfl)
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
    suffices av (fun c : V → J => av fun j => f (Function.update c v j)) =
        av (fun c : V → J => av fun _ : J => f c) by simpa only [con] using this
    simp only [av,div_eq_mul_inv,← sum_mul,h]

  have second {J : Type} [Fintype J] [Nonempty J] (x : ℝ) (b : J → ℝ) (h : av b = 0) :
      (av fun j => (x + b j)^2) = x^2 + av fun j => b j ^ 2 := by
    simp only [add_sq,add,con,mul (2*x),h,mul_zero,add_zero]

  have fourth {J : Type} [Fintype J] [Nonempty J] (x : ℝ) (b : J → ℝ) (h : av b = 0) :
      (av fun j => (x + b j)^4) ≤
        x^4 + 8 * (av fun j => x^2 * b j ^ 2) + 3 * av fun j => b j ^ 4 := by
    calc
      _ ≤ av fun j => x^4 + 4*x^3*b j + 8 * (x^2 * b j^2) + 3 * b j^4 := by
        apply mono
        intro j
        nlinarith only [sq_nonneg (x*b j-b j^2)]
      _ = _ := by simp only [add,con,mul (4*x^3),mul 8,mul 3,h,mul_zero,add_zero]

  have combine {I J : Type} [Fintype I] [Fintype J] [Nonempty J] (a : I → ℝ) (b : J → I → ℝ) (z : ∀ i, (av fun j => b j i) = 0)
      (L K : ℝ) (hL : 0 ≤ L) (hk : 16 * L ≤ K) (hr : 3 * L * Fintype.card J ≤ K)
      (ha : m4 a ≤ K * m2 a ^ 2) (hb : ∀ j, m4 (b j) ≤ L * m2 (b j) ^ 2) :
      (av fun i => av fun j => (a i + b j i)^4) ≤
        K * (av fun i => av fun j => (a i + b j i)^2)^2 := by
    let W := av fun j => m2 (b j)
    have w : 0 ≤ W := nn fun j => pos2 (b j)
    have k : 0 ≤ K := by linarith
    have e2 : (av fun i => av fun j => (a i + b j i)^2) = m2 a + W := by
      simp only [second _ _ (z _),add]
      rw [commute (fun i j => b j i ^ 2)]
    have hm : 4 * (av fun i => av fun j => a i ^ 2 * b j i ^ 2) ≤ K * m2 a * W := by
      rw [commute,← mul]
      unfold W
      rw [← mul]
      exact mono fun j => mixed a (b j) L K hL hk ha (hb j)
    have hq : 3 * (av fun i => av fun j => b j i ^ 4) ≤ K * W * W := by
      rw [commute,← mul]
      change _ ≤ K * W * av (fun j => m2 (b j))
      rw [← mul]
      apply mono
      intro j
      have uj := pos2 (b j)
      calc
        3 * m4 (b j) ≤ 3 * (L * m2 (b j)^2) := by gcongr; exact hb j
        _ = 3 * L * m2 (b j) * m2 (b j) := by ring
        _ ≤ 3 * L * (Fintype.card J * W) * m2 (b j) := by
          gcongr
          exact bound _ (fun j => pos2 (b j)) j
        _ = 3 * L * Fintype.card J * W * m2 (b j) := by ring
        _ ≤ _ := by gcongr
    rw [e2]
    refine le_trans (mono (fun i => fourth (a i) (fun j => b j i) (z i))) ?_
    rw [add,add,mul 8,mul 3]
    unfold m4 at ha
    linarith only [ha,hm,hq]

  let localSum (H : Finset (Finset V)) (T : Finset V) (d : ℕ)
      (X : Finset V → (V → Fin r) → ℝ) : Prop :=
    ∀ e ∈ H, (∀ c b, (∀ v ∈ e ∩ T, c v = b v) → X e c = X e b) ∧
      (d < (e ∩ T).card → ∀ c, X e c = 0)

  have flat (H : Finset (Finset V)) (T : Finset V) (d : ℕ)
      (X : Finset V → (V → Fin r) → ℝ) (h : localSum H T d X) (h0 : T = ∅ ∨ d = 0) :
      m4 (fun c => ∑ e ∈ H, X e c) ≤ (16*(r:ℝ))^d * m2 (fun c => ∑ e ∈ H, X e c)^2 := by
    let c₀ : V → Fin r := fun _ => 0
    have eq (c) : (∑ e ∈ H, X e c) = ∑ e ∈ H, X e c₀ := by
      refine sum_congr rfl fun e he => ?_
      by_cases hz : d < (e ∩ T).card
      · rw [(h e he).2 hz,(h e he).2 hz]
      apply (h e he).1
      intro v hv
      have := card_pos.mpr ⟨v,hv⟩
      rcases h0 with h0|h0
      · simp [h0] at hv
      · omega
    have hr : (1:ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
    have hl : (1:ℝ) ≤ (16*(r:ℝ))^d := one_le_pow₀ (by linarith)
    change m4 (fun c => ∑ e ∈ H, X e c) ≤ _
    rw [show (fun c => ∑ e ∈ H, X e c) = (fun _ : V → Fin r => ∑ e ∈ H, X e c₀) from funext eq]
    simp only [m2,m4,con,← pow_mul]
    exact le_mul_of_one_le_left (by positivity) hl

  have pieces (H : Finset (Finset V)) (S : Finset V) (v : V) (hv : v ∉ S) (d : ℕ)
      (X : Finset V → (V → Fin r) → ℝ) (h : localSum H (insert v S) (d+1) X) :
      let Y := fun e c => av fun j => X e (Function.update c v j)
      localSum H S (d+1) Y ∧
      ∀ j, localSum H S d (fun e c => X e (Function.update c v j) - Y e c) := by
    intro Y
    have eq (e) (he : e ∈ H) (c b : V → Fin r) (u : ∀ w ∈ e ∩ S, c w = b w) (j : Fin r) :
        X e (Function.update c v j) = X e (Function.update b v j) := by
      apply (h e he).1
      intro w hw
      obtain ⟨hw1,hw2⟩ := mem_inter.mp hw
      rcases mem_insert.mp hw2 with rfl|hw2
      · simp
      · have hne : w ≠ v := by rintro rfl; contradiction
        simp only [Function.update_of_ne hne, u w (mem_inter.mpr ⟨hw1,hw2⟩)]
    have ey (e) (he : e ∈ H) (c b : V → Fin r) (u : ∀ w ∈ e ∩ S, c w = b w) :
        Y e c = Y e b := congrArg av (funext (eq e he c b u))
    have vanish (e) (he : e ∈ H) (hd : d+1 < (e ∩ insert v S).card) (c) : Y e c = 0 := by
      simp only [Y,(h e he).2 hd,con]
    constructor
    · intro e he
      refine ⟨ey e he,fun hd => vanish e he (lt_of_lt_of_le hd (card_le_card ?_))⟩
      exact inter_subset_inter (Subset.refl _) (subset_insert _ _)
    · intro j e he
      refine ⟨fun c b u => by simp only [eq e he c b u,ey e he c b u],?_⟩
      intro hd c
      by_cases u : v ∈ e
      · have hs : v ∉ e ∩ S := fun q => hv (mem_inter.mp q).2
        have hh : d+1 < (e ∩ insert v S).card := by
          rw [inter_insert_of_mem u,card_insert_of_notMem hs]
          omega
        simp only [vanish e he hh,(h e he).2 hh,sub_zero]
      · have same (k : Fin r) : X e (Function.update c v k) = X e c := by
          apply (h e he).1
          intro w hw
          have hn : w ≠ v := fun h' => u (h' ▸ (mem_inter.mp hw).1)
          exact Function.update_of_ne hn _ _
        simp only [Y,same,con,sub_self]

  /- Fourth moment of a sum of arbitrary real observables of at most d coordinates. -/
  have tensor (H : Finset (Finset V)) (T : Finset V) (d : ℕ)
      (X : Finset V → (V → Fin r) → ℝ) (h : localSum H T d X) :
      m4 (fun c => ∑ e ∈ H, X e c) ≤ (16*(r:ℝ))^d * m2 (fun c => ∑ e ∈ H, X e c)^2 := by
    induction T using Finset.induction_on generalizing d X with
    | empty => exact flat H ∅ d X h (.inl rfl)
    | @insert v S hv ih =>
      cases d with
      | zero => exact flat H _ 0 X h (.inr rfl)
      | succ d =>
        let Y := fun e c => av fun j => X e (Function.update c v j)
        let Z := fun j e c => X e (Function.update c v j) - Y e c
        let F := fun c => ∑ e ∈ H, X e c
        let A := fun c => ∑ e ∈ H, Y e c
        let B := fun j c => ∑ e ∈ H, Z j e c
        obtain ⟨hy,hz⟩ := pieces H S v hv d X h
        have eq (c) (j) : A c + B j c = F (Function.update c v j) := by
          simp only [A,B,F,Z,sum_sub_distrib,add_sub_cancel]
        have hB (c) : (av fun j => B j c) = 0 := by
          unfold B
          rw [avsum H (fun e j => Z j e c)]
          exact sum_eq_zero fun e _ => by simp only [Z,sub,con,Y,sub_self]
        have hr : (1:ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
        have hk : 16 * (16*(r:ℝ))^d ≤ (16*(r:ℝ))^(d+1) := by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have hj : 3 * (16*(r:ℝ))^d * Fintype.card (Fin r) ≤ (16*(r:ℝ))^(d+1) := by
          rw [Fintype.card_fin,pow_succ]
          nlinarith only [show 0 ≤ (16*(r:ℝ))^d * r by positivity]
        have t := combine A B hB _ _ (by positivity) hk hj (ih _ Y hy) (fun j => ih _ (Z j) (hz j))
        simp only [eq] at t
        rw [resample v (fun c => F c ^ 4),resample v (fun c => F c ^ 2)] at t
        exact t

  have minor (x s : ℝ) (hs : 0 ≤ s) :
      s^2*x^2 - x^4 + 2*s^3*x ≤ 2*s^4*(if 0 ≤ x then 1 else 0) := by
    split
    · nlinarith only [sq_nonneg (s^2-s*x),sq_nonneg (s^2-x^2)]
    · rename_i h
      have hx : x < 0 := lt_of_not_ge h
      have hn := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hs 3) hx.le
      rcases le_total x (-s) with u|u
      · have hq : s^2 ≤ x^2 := by nlinarith
        nlinarith only [hn,mul_le_mul_of_nonneg_right hq (sq_nonneg x)]
      · have hq : x^2 ≤ -(s*x) := by nlinarith
        nlinarith only [hn,mul_le_mul_of_nonneg_left hq (sq_nonneg s),sq_nonneg (x^2)]

  have tailBound {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) (L : ℝ) (hl : 1 ≤ L)
      (h : av f = 0) (h4 : m4 f ≤ L * m2 f ^ 2) :
      (Fintype.card I : ℝ) ≤ (#{i | 0 ≤ f i} : ℝ) * (8*L) := by
    have hn : (0:ℝ) < Fintype.card I := by positivity
    rcases (pos2 f).eq_or_lt with hz|hp
    · have eq : (∑ i, f i ^ 2) = 0 := by
        exact (div_eq_zero_iff.mp (show (∑ i, f i ^ 2) / Fintype.card I = 0 from hz.symm)).resolve_right hn.ne'
      have hz' (i) : f i = 0 := by
        have hh := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (f j))).mp eq i (mem_univ i)
        simpa using hh
      simp only [hz',le_refl,filter_true,card_univ]
      exact le_mul_of_one_le_right hn.le (by linarith)
    have hl' : 0 < L := by linarith
    let s := Real.sqrt (2*L*m2 f)
    let p := av (fun i => if 0 ≤ f i then (1:ℝ) else 0)
    have hs : s^2 = 2*L*m2 f := Real.sq_sqrt (by positivity)
    have hs' : s^4 = (2*L*m2 f)^2 := by rw [← hs,← pow_mul]
    have hw := mono (fun i => minor (f i) s (Real.sqrt_nonneg _))
    rw [add,sub,mul (s^2),mul (2*s^3),h,mul (2*s^4)] at hw
    change s^2*m2 f - m4 f + 2*s^3*0 ≤ 2*s^4*p at hw
    rw [hs,hs'] at hw
    have h1 : 1 ≤ p * (8*L) := by
      apply le_of_mul_le_mul_left _ (show 0 < L * m2 f ^ 2 by positivity)
      linarith only [hw,h4]
    simp only [p,av_def,sum_boole] at h1
    rw [div_mul_eq_mul_div,le_div_iff₀ hn,one_mul] at h1
    exact h1
  let F := fun c => ∑ e ∈ K0, X0 e c
  have cent : av F = 0 := by
    unfold F
    rw [avsum]
    exact sum_eq_zero fun e he => by rw [av_def,z0 e he,zero_div]
  have loc : localSum K0 univ r X0 := by
    intro e he
    rw [inter_univ,hk0 e he]
    exact ⟨loc0 e he, fun h => (lt_irrefl _ h).elim⟩
  have hrr : (2:ℝ) ≤ r := by exact_mod_cast hr
  exact tailBound F _ (one_le_pow₀ (by linarith)) cent (tensor K0 univ r X0 loc)

private theorem select_near {A : Type} [Fintype A] [Nonempty A] (X : A → ℝ)
    (B : Finset A) (μ s C : ℝ) (ns : 0 ≤ s) (nc : 0 ≤ C)
    (mass : (Fintype.card A : ℝ) ≤ B.card * C^2)
    (var : ∑ a, (X a - μ)^2 ≤ (Fintype.card A : ℝ) * s^2) :
    ∃ a ∈ B, μ - C*s ≤ X a := by
  have bn : B.Nonempty := by
    by_contra hb
    rw [not_nonempty_iff_eq_empty.mp hb,card_empty,Nat.cast_zero,zero_mul] at mass
    exact (by positivity : 0 < (Fintype.card A : ℝ)).not_ge mass
  by_contra bad
  have strict : (∑ _a ∈ B, (C*s)^2) < ∑ a ∈ B, (X a - μ)^2 := by
    refine sum_lt_sum_of_nonempty bn fun a ha => ?_
    have h := lt_of_not_ge (fun hh => bad ⟨a,ha,hh⟩)
    nlinarith [mul_nonneg nc ns]
  have sub : ∑ a ∈ B, (X a - μ)^2 ≤ ∑ a, (X a - μ)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ => sq_nonneg _)
  rw [sum_const,nsmul_eq_mul,mul_pow,← mul_assoc] at strict
  exact strict.not_ge (sub.trans (var.trans (mul_le_mul_of_nonneg_right mass (sq_nonneg _))))


/-- Exchange the two random completions on one edge outside the frozen set. -/
private theorem orthogonal (W : Finset V) (X Y : (V → Fin r) → ℝ)
    (hx : ∀ c d, (∀ v ∈ W, c v = d v) → X c = X d)
    (hy : ∀ c d, (∀ v ∉ W, c v = d v) → Y c = Y d)
    (zero : ∑ c, Y c = 0) : ∑ c, X c * Y c = 0 := by
  let A := V → Fin r
  let mix := fun (c d : A) v => if v ∈ W then c v else d v
  let F : A × A → A × A := fun u => (mix u.1 u.2, mix u.2 u.1)
  have undo (c d) : mix (mix c d) (mix d c) = c := by
    funext v
    by_cases h : v ∈ W <;> simp [mix,h]
  have inv : Function.Involutive F := fun u => Prod.ext (undo u.1 u.2) (undo u.2 u.1)
  have t := Fintype.sum_equiv (Equiv.ofBijective F inv.bijective)
    (fun u => X u.1 * Y u.2) (fun u => X u.1 * Y u.1) (by
      rintro ⟨c,d⟩
      change X c * Y d = X (mix c d) * Y (mix c d)
      rw [hx c (mix c d) (fun v hv => (if_pos hv).symm),
          hy d (mix c d) (fun v hv => (if_neg hv).symm)])
  unfold A at t
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at t
  simp only [← mul_sum,zero,mul_zero,sum_const_zero,sum_const,card_univ,nsmul_eq_mul] at t
  have pos : (0:ℝ) < Fintype.card (V → Fin r) := by positivity
  apply (mul_eq_zero.mp (show (Fintype.card (V → Fin r) : ℝ) * (∑ c, X c * Y c) = 0 from ?_)).resolve_left pos.ne'
  rw [mul_sum,t]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Only shared **unfrozen** vertices contribute covariance. -/
private theorem variance (H : Finset (Finset V)) (h : ∀ e ∈ H, e.card = r)
    (U : Finset V) (t : ℝ) (ht : 0 ≤ t)
    (low : ∀ v ∉ U, (#{e ∈ H | v ∈ e} : ℝ) ≤ t)
    (X : Finset V → (V → Fin r) → ℝ)
    (loc : ∀ e ∈ H, ∀ c b, (∀ v ∈ e \ U, c v = b v) → X e c = X e b)
    (cent : ∀ e ∈ H, ∑ c, X e c = 0) (bd : ∀ e c, |X e c| ≤ 1) :
    (∑ c, (∑ e ∈ H, X e c)^2) ≤ (Fintype.card (V → Fin r) : ℝ) * (H.card * (r*t)) := by
  let A := V → Fin r
  let D := (Fintype.card A : ℝ)
  have nn : 0 ≤ D := by unfold D; positivity
  have step (e) (he : e ∈ H) (f) (hf : f ∈ H) :
      ∑ c, X e c * X f c ≤ D * ∑ v ∈ e \ U, (if v ∈ f then (1:ℝ) else 0) := by
    by_cases hv : ∃ v ∈ e \ U, v ∈ f
    · obtain ⟨v,hv,hw⟩ := hv
      calc
        _ ≤ ∑ _c : A, (1:ℝ) := by
          apply sum_le_sum
          intro c _
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact (mul_le_mul (bd e c) (bd f c) (abs_nonneg _) zero_le_one).trans (by norm_num)
        _ = D * 1 := by simp [D]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ nn
          simpa only [if_pos hw] using single_le_sum (f := fun w => if w ∈ f then (1:ℝ) else 0)
            (s := e \ U) (fun _ _ => by split <;> norm_num) hv
    · have hy : ∀ c b, (∀ v ∉ e \ U, c v = b v) → X f c = X f b := by
        intro c b eq
        apply loc f hf
        exact fun v h => eq v fun k => hv ⟨v,k,(mem_sdiff.mp h).1⟩
      rw [orthogonal (e \ U) (X e) (X f) (loc e he) hy (cent f hf)]
      exact mul_nonneg nn (sum_nonneg fun _ _ => by split <;> norm_num)
  simp_rw [sq,sum_mul_sum]
  rw [sum_comm, ← nsmul_eq_mul H.card, ← sum_const, mul_sum]
  apply sum_le_sum
  intro e he
  rw [sum_comm]
  refine (sum_le_sum (step e he)).trans ?_
  rw [← mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ nn
  calc
    _ ≤ ∑ _ ∈ e \ U, t := by
      apply sum_le_sum
      intro v hv
      rw [sum_boole]
      exact low v (mem_sdiff.mp hv).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have l : (e \ U).card ≤ r := (card_le_card sdiff_subset).trans (h e he).le
      gcongr

private theorem average (e : Finset V) (he : e.card = r) :
    (∑ c : V → Fin r, if (∀ j, ∃ v ∈ e, c v = j) then (1:ℝ) else 0) =
      (Fintype.card (V → Fin r) : ℝ) * ((r.factorial : ℝ) / (r : ℝ)^r) := by
  let a := Fintype.equivFinOfCardEq (α := ↥e) (by simpa using he)
  let Y := {v : V // v ∉ e} → Fin r
  let E : (V → Fin r) ≃ (Fin r → Fin r) × Y :=
    (Equiv.piEquivPiSubtypeProd (fun x => x ∈ e) (fun _ => Fin r)).trans
      (Equiv.prodCongr (Equiv.arrowCongr a (Equiv.refl _)) (Equiv.refl _))
  have ok (c : V → Fin r) :
      (∀ j, ∃ v ∈ e, c v = j) ↔ Function.Bijective (E c).1 := by
    rw [← Finite.surjective_iff_bijective]
    constructor
    · intro h j
      obtain ⟨v,hv,eq⟩ := h j
      refine ⟨a ⟨v,hv⟩,?_⟩
      change c (a.symm (a ⟨v,hv⟩)).val = j
      rwa [a.symm_apply_apply]
    · intro h j
      obtain ⟨t,ht⟩ := h j
      exact ⟨_,(a.symm t).property,ht⟩
  let B := {f : Fin r → Fin r // Function.Bijective f}
  let D : B ≃ Equiv.Perm (Fin r) := {
    toFun := fun f => Equiv.ofBijective f.val f.property
    invFun := fun f => ⟨f,f.bijective⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => Equiv.ext (fun _ => rfl) }
  have n : #{f : Fin r → Fin r | Function.Bijective f} = r.factorial := by
    rw [← Fintype.card_subtype]
    simpa only [Fintype.card_perm, Fintype.card_fin] using Fintype.card_congr D
  have sm := Fintype.sum_equiv E
    (fun c => if (∀ j, ∃ v ∈ e, c v = j) then (1:ℝ) else 0)
    (fun t => if Function.Bijective t.1 then (1:ℝ) else 0)
    (fun c => by simp only [ok c])
  rw [sm,Fintype.sum_prod_type, Fintype.card_congr E,Fintype.card_prod,sum_comm]
  simp only [sum_const,card_univ,nsmul_eq_mul,sum_boole,n,
    Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
  have hr := NeZero.ne r
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast hr
  field_simp


omit [Fintype V] [NeZero r] in
private theorem change_names (s : Finset V) (c b : V → Fin r)
    (hc : Set.InjOn c s) (hb : Set.InjOn b s) :
    ∃ p : Equiv.Perm (Fin r), ∀ v ∈ s, p (c v) = b v := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _,by simp⟩
  | @insert v s hv ih =>
    have sub : (s:Set V) ⊆ ↑(insert v s : Finset V) := fun _ hx => mem_insert_of_mem hx
    obtain ⟨p,hp⟩ := ih (hc.mono sub) (hb.mono sub)
    refine ⟨p.trans (Equiv.swap (p (c v)) (b v)),?_⟩
    intro u hu
    rw [Equiv.trans_apply]
    rcases mem_insert.mp hu with rfl|hu
    · exact Equiv.swap_apply_left _ _
    have mn : u ≠ v := by rintro rfl; contradiction
    have h1 : p (c u) ≠ p (c v) := fun k => mn (hc (sub hu) (mem_insert_self _ _) (p.injective k))
    have h2 : p (c u) ≠ b v := fun k => mn (hb (sub hu) (mem_insert_self _ _) ((hp u hu).symm.trans k))
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2,hp u hu]

omit [NeZero r] in
/-- For a fixed trace the names of the distinct colours do not affect the
number of completions, and any collision makes the count zero. -/
private theorem trace_count (e U : Finset V) (he : e.card = r)
    (mix : (V → Fin r) → (V → Fin r) → V → Fin r)
    (hm : ∀ a d v, mix a d v = if v ∈ U then a v else d v) :
    ∃ w : ℕ, ∀ a, (∑ d, if ∀ j, ∃ v ∈ e, mix a d v = j then (1:ℝ) else 0) =
      ((if Set.InjOn a (e ∩ U : Finset V) then w else 0 : ℕ) : ℝ) := by
  let P := fun a d => ∀ j, ∃ v ∈ e, mix a d v = j
  have inj (a d) (h : P a d) : Set.InjOn a (e ∩ U : Finset V) := by
    let f := fun u : ↥e => mix a d u
    have onto : Function.Surjective f := by
      intro j
      obtain ⟨v,hv,hj⟩ := h j
      exact ⟨⟨v,hv⟩,hj⟩
    have one := ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨onto, by simp [he]⟩).1
    intro u hu v hv eq
    obtain ⟨ue,uu⟩ := mem_inter.mp hu
    obtain ⟨ve,vu⟩ := mem_inter.mp hv
    have g : (⟨u,ue⟩ : ↥e) = ⟨v,ve⟩ := one (by simp [f,hm,uu,vu,eq])
    exact congrArg Subtype.val g
  by_cases ok : ∃ a : V → Fin r, Set.InjOn a (e ∩ U : Finset V)
  · obtain ⟨b,hb⟩ := ok
    refine ⟨#{d | P b d}, fun a => ?_⟩
    split
    · next ha =>
      obtain ⟨p,hp⟩ := change_names (e ∩ U) a b ha hb
      have same (d : V → Fin r) : P a d ↔ P b (p ∘ d) := by
        have eq (v) (hv : v ∈ e) : mix b (p ∘ d) v = p (mix a d v) := by
          by_cases h : v ∈ U
          · simp only [hm,if_pos h,hp v (mem_inter.mpr ⟨hv,h⟩)]
          · simp [hm,h]
        constructor
        · intro h j
          obtain ⟨v,hv,hj⟩ := h (p.symm j)
          exact ⟨v,hv,by rw [eq v hv,hj,p.apply_symm_apply]⟩
        · intro h j
          obtain ⟨v,hv,hj⟩ := h (p j)
          exact ⟨v,hv,p.injective ((eq v hv).symm.trans hj)⟩
      rw [← show (∑ d, if P b d then (1:ℝ) else 0) = (#{d | P b d} : ℝ) by rw [sum_boole]]
      refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl V) p) _ _ ?_
      intro d
      change (if P a d then (1:ℝ) else 0) = if P b (p ∘ d) then 1 else 0
      simp only [same]
    · next ha =>
      rw [Nat.cast_zero]
      exact sum_eq_zero fun d _ => if_neg fun hd => ha (inj a d hd)
  · refine ⟨0,fun a => ?_⟩
    rw [ite_self,Nat.cast_zero]
    exact sum_eq_zero fun d _ => if_neg fun hd => ok ⟨a,inj a d hd⟩


/-- Averaging over frozen assignments recovers the usual rainbow probability. -/
private theorem recover_mean (e U : Finset V) (he : e.card = r)
    (mix : (V → Fin r) → (V → Fin r) → V → Fin r)
    (hm : ∀ a d v, mix a d v = if v ∈ U then a v else d v) :
    let D := (Fintype.card (V → Fin r) : ℝ)
    ∑ a, (∑ d, if ∀ j, ∃ v ∈ e, mix a d v = j then (1:ℝ) else 0) / D =
      D * ((r.factorial:ℝ) / (r:ℝ)^r) := by
  intro D
  let A := V → Fin r
  let P := fun c : A => if ∀ j, ∃ v ∈ e, c v = j then (1:ℝ) else 0
  let F := fun u : A × A => (mix u.1 u.2,mix u.2 u.1)
  have undo (a b) : mix (mix a b) (mix b a) = a := by
    funext v
    by_cases hv : v ∈ U <;> simp [hm,hv]
  have inv : Function.Involutive F := fun u => Prod.ext (undo u.1 u.2) (undo u.2 u.1)
  have t := Fintype.sum_equiv (Equiv.ofBijective F inv.bijective)
    (fun u => P (mix u.1 u.2)) (fun u => P u.1) (fun _ => rfl)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at t
  change (∑ a : A, ∑ d : A, P (mix a d)) = ∑ a : A, ∑ _d : A, P a at t
  have av : ∑ a : A, P a = D * ((r.factorial:ℝ) / (r:ℝ)^r) := average e he
  rw [← sum_div,t]
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,av]
  have hD : D ≠ 0 := by unfold D; positivity
  exact mul_div_cancel_left₀ _ hD


/-- Drop only edges wholly in U. All other traces are smaller than the
palette, so one finite weighted instance controls both conditional means. -/
private theorem freeze (graphs : H1) (higher : H2) (hr : 2 ≤ r)
    (U : Finset V) (H K : Finset (Finset V))
    (h : ∀ e ∈ H, e.card = r) (k : ∀ e ∈ K, e.card = r)
    (mix : (V → Fin r) → (V → Fin r) → V → Fin r)
    (hm : ∀ a d v, mix a d v = if v ∈ U then a v else d v) :
    let D := (Fintype.card (V → Fin r) : ℝ)
    let p := (r.factorial:ℝ) / (r:ℝ)^r
    let μ := fun (e : Finset V) a =>
      (∑ d, if ∀ j, ∃ v ∈ e, mix a d v = j then (1:ℝ) else 0) / D
    ∃ a, p * H.card - (U.card:ℝ)^r ≤ ∑ e ∈ H, μ e a ∧
         p * K.card - (U.card:ℝ)^r ≤ ∑ e ∈ K, μ e a := by
  intro D p μ
  have hd : 0 < D := by unfold D; positivity
  have hp : p ≤ 1 := by
    apply (div_le_one (by positivity : 0 < (r:ℝ)^r)).mpr
    exact_mod_cast Nat.factorial_le_pow r
  let A := fun e : Finset V => e ∩ U
  have wt (e : Finset V) : ∃ w : ℕ, e.card = r → ∀ a,
      μ e a = ((if Set.InjOn a (A e) then w else 0 : ℕ) : ℝ) / D := by
    by_cases he : e.card = r
    · obtain ⟨w,hw⟩ := trace_count e U he mix hm
      exact ⟨w,fun _ a => congrArg (· / D) (hw a)⟩
    · exact ⟨0,fun h => (he h).elim⟩
  choose w hw using wt
  let T := fun S : Finset (Finset V) => S \ U.powersetCard r
  have sm (S : Finset (Finset V)) (u : ∀ e ∈ S, e.card = r) (e) (he : e ∈ T S) :
      (A e).card < r := by
    obtain ⟨hs,hn⟩ := mem_sdiff.mp he
    rw [← u e hs]
    apply card_lt_card
    refine ⟨inter_subset_left, fun heq => hn (mem_powersetCard.mpr ⟨?_,u e hs⟩)⟩
    exact heq.trans inter_subset_right
  let score := fun (S : Finset (Finset V)) (a : V → Fin r) =>
    ∑ e ∈ T S, if Set.InjOn a (A e) then w e else 0
  obtain ⟨a,ah,ak⟩ := finite_case graphs higher r hr V (Finset V)
    (T H) (T K) A w (sm H h) (sm K k)
  have lift (S : Finset (Finset V)) (u : ∀ e ∈ S, e.card = r)
      (good : (∑ b, score S b) ≤ Fintype.card (V → Fin r) * score S a) :
      p * S.card - (U.card:ℝ)^r ≤ ∑ e ∈ S, μ e a := by
    have eq (b) : ∑ e ∈ T S, μ e b = (score S b:ℝ) / D := by
      unfold score
      rw [Nat.cast_sum,sum_div]
      exact sum_congr rfl fun e he => hw e (u e (mem_sdiff.mp he).1) b
    have gd : ∑ b, ∑ e ∈ T S, μ e b ≤ D * ∑ e ∈ T S, μ e a := by
      simp only [eq, ← sum_div, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hd.le
      unfold D
      exact_mod_cast good
    rw [sum_comm] at gd
    have lb : p * (T S).card ≤ ∑ e ∈ T S, μ e a := by
      apply le_of_mul_le_mul_left _ hd
      refine le_of_eq_of_le ?_ gd
      calc
        _ = ∑ _e ∈ T S, D * p := by rw [sum_const,nsmul_eq_mul]; ring
        _ = _ := sum_congr rfl fun e he => (recover_mean e U (u e (mem_sdiff.mp he).1) mix hm).symm
    have sub : T S ⊆ S := sdiff_subset
    have few : (S.card:ℝ) ≤ (T S).card + (U.card:ℝ)^r := by
      have hs : S ⊆ T S ∪ U.powersetCard r := by
        intro e he
        by_cases h : e ∈ U.powersetCard r
        · exact mem_union_right _ h
        · exact mem_union_left _ (mem_sdiff.mpr ⟨he,h⟩)
      have h1 := (card_le_card hs).trans (card_union_le _ _)
      rw [card_powersetCard] at h1
      exact_mod_cast h1.trans (Nat.add_le_add_left (Nat.choose_le_pow U.card r) _)
    have le : ((T S).card:ℝ) ≤ S.card := by exact_mod_cast card_le_card sub
    refine le_trans ?_ (lb.trans (sum_le_sum_of_subset_of_nonneg sub ?_))
    · nlinarith [mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr le)]
    · intro e _ _
      exact div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) hd.le
  exact ⟨a,lift H h ah,lift K k ak⟩


/-- No maximum-degree bound on K is used. Its conditional count attains
its own mean on a constant fraction of completions. -/
private theorem complete (graphs : H1) (higher : H2) (hr : 2 ≤ r)
    (U : Finset V) (H K : Finset (Finset V))
    (h : ∀ e ∈ H, e.card = r) (k : ∀ e ∈ K, e.card = r)
    (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) (hsq : H.card * (r*t) ≤ s^2)
    (low : ∀ v ∉ U, (#{e ∈ H | v ∈ e} : ℝ) ≤ t) :
    let p := (r.factorial:ℝ) / (r:ℝ)^r
    let C := Real.sqrt (8*(16*(r:ℝ))^r)
    ∃ c : V → Fin r,
      p * H.card - (U.card:ℝ)^r - C*s ≤ numMeetingAll c H ∧
      p * K.card - (U.card:ℝ)^r ≤ numMeetingAll c K := by
  intro p C
  let mix := fun (a d : V → Fin r) (v : V) => if v ∈ U then a v else d v
  obtain ⟨a,ah,ak⟩ := freeze graphs higher hr U H K h k mix (fun _ _ _ => rfl)
  let D := (Fintype.card (V → Fin r) : ℝ)
  have hd : 0 < D := by unfold D; positivity
  let I := fun (e : Finset V) d => if ∀ j, ∃ v ∈ e, mix a d v = j then (1:ℝ) else 0
  let μ := fun e => (∑ d, I e d) / D
  let X := fun e d => I e d - μ e
  have bd (e d) : |X e d| ≤ 1 := by
    have il (e d) : 0 ≤ I e d := by unfold I; split <;> norm_num
    have iu (e d) : I e d ≤ 1 := by unfold I; split <;> norm_num
    have hl : 0 ≤ μ e := div_nonneg (sum_nonneg fun _ _ => il _ _) hd.le
    have hu : μ e ≤ 1 := by
      apply (div_le_one hd).mpr
      exact (sum_le_sum (s := univ) fun d _ => iu e d).trans (by simp [D])
    rw [abs_le]
    unfold X
    constructor <;> linarith [il e d,iu e d]
  have cent (e) : ∑ d, X e d = 0 := by
    simp only [X,μ,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ hd.ne').symm
  have loc (e : Finset V) (c b : V → Fin r) (eq : ∀ v ∈ e \ U, c v = b v) :
      X e c = X e b := by
    have eq' (v) (hv : v ∈ e) : mix a c v = mix a b v := by
      by_cases h : v ∈ U
      · simp [mix,h]
      · simp [mix,h,eq v (mem_sdiff.mpr ⟨hv,h⟩)]
    have iso : (∀ j, ∃ v ∈ e, mix a c v = j) ↔ (∀ j, ∃ v ∈ e, mix a b v = j) := by
      constructor
      · intro h j
        obtain ⟨v,hv,hj⟩ := h j
        exact ⟨v,hv,(eq' v hv).symm.trans hj⟩
      · intro h j
        obtain ⟨v,hv,hj⟩ := h j
        exact ⟨v,hv,(eq' v hv).trans hj⟩
    simp only [X,I,iso]
  let B := univ.filter fun d => 0 ≤ ∑ e ∈ K, X e d
  have mass : D ≤ B.card * C^2 := by
    dsimp only [C]
    rw [Real.sq_sqrt (by positivity)]
    exact local_mass hr K k X (fun e _ c b eq => loc e c b (fun v hv => eq v (mem_sdiff.mp hv).1))
      (fun e _ => cent e)
  have v := variance H h U t ht low X (fun e _ => loc e) (fun e _ => cent e) bd
  obtain ⟨d,hdB,gd⟩ := select_near (fun d => ∑ e ∈ H, X e d) B 0 s C hs
    (Real.sqrt_nonneg _) mass (by
      simp only [sub_zero]
      exact v.trans (mul_le_mul_of_nonneg_left hsq hd.le))
  have kd := (mem_filter.mp hdB).2
  have eq (S) : ∑ e ∈ S, X e d = (numMeetingAll (mix a d) S : ℝ) - ∑ e ∈ S, μ e := by
    simp only [X,I,sum_sub_distrib,sum_boole,numMeetingAll]
  change p * H.card - (U.card:ℝ)^r ≤ ∑ e ∈ H, μ e at ah
  change p * K.card - (U.card:ℝ)^r ≤ ∑ e ∈ K, μ e at ak
  rw [eq] at gd kd
  exact ⟨mix a d, by linarith, by linarith⟩


/-- Freeze vertices above the incidence threshold m^(1-δ). At the choice
δ = 2/(2r+1) the upper bound on all-frozen edges and the square root of
the variance both have exponent 2r/(2r+1). -/
private theorem cutoff (r : ℕ) (H : Finset (Finset V))
    (h : ∀ e ∈ H, e.card = r) (hn : 0 < H.card) :
    let a := 2*(r:ℝ)/(2*r+1)
    let s := Real.sqrt r * (H.card:ℝ)^a
    ∃ (U : Finset V) (t : ℝ), 0 ≤ t ∧
      (U.card:ℝ)^r ≤ (r:ℝ)^r * (H.card:ℝ)^a ∧ H.card * (r*t) ≤ s^2 ∧
      ∀ v ∉ U, (#{e ∈ H | v ∈ e} : ℝ) ≤ t := by
  intro a s
  let δ := (2:ℝ)/(2*r+1)
  let m := (H.card:ℝ)
  have hm : 0 < m := by unfold m; positivity
  let t := m ^ (1-δ)
  have ht : 0 < t := by unfold t; positivity
  let d : V → ℝ := fun v => (#{e ∈ H | v ∈ e} : ℝ)
  let U := univ.filter fun v => t < d v
  have sm : ∑ v, d v = r*m := by
    unfold d
    simp_rw [← sum_boole]
    rw [sum_comm]
    have eq (e) (he : e ∈ H) : (∑ v, if v ∈ e then (1:ℝ) else 0) = r := by
      rw [sum_boole]
      simpa using congrArg (Nat.cast : ℕ → ℝ) (h e he)
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,mul_comm]
  have bd : (U.card:ℝ) ≤ (r:ℝ)*m^δ := by
    apply le_of_mul_le_mul_right _ ht
    calc
      _ = ∑ _v ∈ U, t := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ v ∈ U, d v := sum_le_sum fun _ hv => ((mem_filter.mp hv).2).le
      _ ≤ ∑ v, d v := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => by unfold d; positivity)
      _ = (r:ℝ)*m^δ*t := by
        rw [sm,mul_assoc]
        unfold t
        rw [← Real.rpow_add hm,show δ+(1-δ) = 1 by ring,Real.rpow_one]
  have a1 : a = δ*r := by unfold a δ; ring
  have a2 : a*2 = 1 + (1-δ) := by
    unfold a δ
    have hp : 0 < 2 * (r:ℝ) + 1 := by positivity
    field_simp
    ring
  refine ⟨U,t,ht.le,?_,?_,?_⟩
  · calc
      _ ≤ ((r:ℝ)*m^δ)^r := by gcongr
      _ = _ := by rw [mul_pow,← Real.rpow_mul_natCast hm.le,← a1]
  · unfold s
    rw [mul_pow,Real.sq_sqrt (by positivity),← Real.rpow_mul_natCast hm.le]
    rw [Nat.cast_ofNat,a2,Real.rpow_add hm,Real.rpow_one]
    exact le_of_eq (mul_left_comm _ _ _)
  · intro v hv
    exact le_of_not_gt fun h => hv (mem_filter.mpr ⟨mem_univ _,h⟩)


/-- It suffices to freeze high-degree vertices of the *smaller* family. -/
private theorem ordered (graphs : H1) (higher : H2) (hr : 2 ≤ r)
    (H K : Finset (Finset V)) (h : ∀ e ∈ H, e.card = r) (k : ∀ e ∈ K, e.card = r)
    (hn : 0 < H.card) (le : H.card ≤ K.card) :
    let a := 2*(r:ℝ)/(2*r+1)
    let C := Real.sqrt (8*(16*(r:ℝ))^r)
    let g := fun m : ℕ => ((r:ℝ)^r + C * Real.sqrt r) * (m:ℝ)^a
    ∃ c : V → Fin r,
      (r.factorial:ℝ) * H.card / (r:ℝ)^r - g H.card ≤ numMeetingAll c H ∧
      (r.factorial:ℝ) * K.card / (r:ℝ)^r - g K.card ≤ numMeetingAll c K := by
  intro a C g
  obtain ⟨U,t,ht,small,hsq,low⟩ := cutoff r H h hn
  obtain ⟨c,ch,ck⟩ := complete graphs higher hr U H K h k t
    (Real.sqrt r * (H.card:ℝ)^a) ht (by positivity) hsq low
  refine ⟨c,?_,?_⟩
  · refine le_trans ?_ ch
    rw [mul_div_right_comm]
    change _ - g H.card ≤ _ - C * _
    change (U.card:ℝ)^r ≤ (r:ℝ)^r * (H.card:ℝ)^a at small
    unfold g
    linarith only [small]
  · refine le_trans ?_ ck
    rw [mul_div_right_comm]
    apply sub_le_sub_left
    change (U.card:ℝ)^r ≤ (r:ℝ)^r * (H.card:ℝ)^a at small
    refine le_trans small ?_
    have ha : 0 ≤ a := by unfold a; positivity
    have hc : 0 ≤ C := Real.sqrt_nonneg _
    unfold g
    exact mul_le_mul (le_add_of_nonneg_right (by positivity))
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast le) ha) (by positivity) (by positivity)

end

theorem main : H1 → H2 → OMA.R_opg_simultaneous_partition_of_hypergraphs_R2.H2 := by
  intro graphs higher r hr
  let : NeZero r := ⟨by omega⟩
  let a := 2*(r:ℝ)/(2*r+1)
  let C := Real.sqrt (8*(16*(r:ℝ))^r)
  let g := fun m : ℕ => ((r:ℝ)^r + C * Real.sqrt r) * (m:ℝ)^a
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < 1 := (div_lt_one (by positivity : 0 < 2*(r:ℝ)+1)).mpr (by linarith)
  have saving : (fun m : ℕ => (m:ℝ)^a) =o[atTop] (fun m : ℕ => (m:ℝ)) := by
    apply (isLittleO_iff_tendsto (fun m h => by rw [h, Real.zero_rpow ha.ne'])).mpr
    refine ((tendsto_rpow_neg_atTop (sub_pos.mpr ha')).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    change (m:ℝ)^(-(1-a)) = _
    rw [neg_sub,Real.rpow_sub (by positivity),Real.rpow_one]
  refine ⟨g,saving.const_mul_left _,?_⟩
  intro V _ _ H K h k highH highK
  have ne (S : Finset (Finset V))
      (hs : ((S.card:ℝ) ^ (3/4:ℝ))^2 < (∑ e ∈ S, (#{f ∈ S | 2 ≤ (e ∩ f).card} : ℝ))) :
      0 < S.card := by
    by_contra! hn
    have hs' := card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    rw [hs',sum_empty] at hs
    exact (sq_nonneg _).not_gt hs
  rcases le_total H.card K.card with l|l
  · exact ordered graphs higher hr H K h k (ne H highH) l
  · obtain ⟨c,hc,kc⟩ := ordered graphs higher hr K H k h (ne K highK) l
    exact ⟨c,kc,hc⟩

end OMA.R_opg_simultaneous_partition_of_hypergraphs_R2_H2_R1
