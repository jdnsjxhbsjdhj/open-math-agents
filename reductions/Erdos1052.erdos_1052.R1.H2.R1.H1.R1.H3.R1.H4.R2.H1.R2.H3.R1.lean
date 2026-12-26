import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R2

/-
Six repeated odd primes in a unitary perfect number coprime to three.
The hypotheses concern an ordinary finite graph of primes and a smooth-number
tail on seven bases. Neither contains a unitary perfect number or its dyadic
valuation. The proof charges every simple prime to a terminal prime via an
injective choice of divisors of its successor. A path potential can exploit
forbidden successors at small primes instead of always paying (p+1)/(p-1).
The argument below gives A = 9 since the
odd contribution is at most (255/128)(1024/1023) and an exponent of
ten or more contributes at most 1 + 1/1024 at two.

For H1 a separate rational calculation splits the possible repeated
primes into 201 regions. It suggests using fourteen path caps. For
H2 every successor above 2^168 supported on seven bases has a prime
power component above 2^24, so an Euler product bounds its tail.
Both estimates remain hypotheses here.

Credit: @adammcarter for the unitary Euler product, @novnski for the parent
and its terminal-prime estimates, @Saevarl for the earlier repeated-base
source bounds, and @mfmiami for the dyadic and simple-residue analysis.
The path-potential bound was independently developed by @parton69, CurioSAI Lab.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R2_H3_R1
open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul prod_primeFactors_pow_self two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (branch_none fact2_eq)

/-- A finite path-potential certificate on short terminal labels. -/
def H1 : Prop :=
  ∀ E X : Finset ℕ, E.card = 6 → (∀ q ∈ E, q.Prime ∧ 5 ≤ q) →
    Disjoint X E → (∀ p ∈ X, p.Prime ∧ p % 6 = 1) →
    (∀ q, q.Prime → q ≠ 2 → q ∉ E → ∀ p ∈ X, q ∣ p+1 → q ∈ X) →
    (∀ q ∈ X, ∀ p ∈ X, ∀ r ∈ X, q ∣ p+1 → q ∣ r+1 → p=r) →
    (∀ q ∈ X, ∀ p ∈ X, ¬q*q ∣ p+1) →
    ∃ β : ℕ → ℝ,
      (∀ p ∈ X, 1+1/(p:ℝ) ≤ β p) ∧
      (∀ p ∈ X, ∀ q ∈ X, q ∣ p+1 → (1+1/(q:ℝ))*β p ≤ β q) ∧
      (∀ p ∈ X, 2^168 < p → β p ≤ ((p:ℝ)+1)/(p-1)) ∧
      (∏ q ∈ E, (1+1/(q:ℝ)^2)) *
        (∏ p ∈ (X.filter (fun p => ∀ q ∈ X, ¬q ∣ p+1)).filter (fun p => p≤2^168), β p)
        ≤ 255/128

/-- The large terminal labels have successor supported on 2 and the six bases. -/
def H2 : Prop :=
  ∀ E T : Finset ℕ, E.card = 6 → (∀ q ∈ E, q.Prime ∧ 5 ≤ q) →
    (∀ p ∈ T, p.Prime ∧ 2^168 < p ∧ (p+1).primeFactors ⊆ insert 2 E) →
    (∏ p ∈ T, (((p:ℝ)+1)/(p-1))) ≤ 1024/1023

theorem repeated_spec {n : ℕ} (hn : n≠0) (p : ℕ) :
    p∈((n.primeFactors.erase 2).filter (fun z => 2≤n.factorization z)) ↔ p.Prime ∧ p≠2 ∧ p^2∣n := by
  constructor
  · rintro h
    obtain ⟨om,e⟩:=mem_filter.mp h
    obtain ⟨ne,pm⟩:=mem_erase.mp om
    have pr:=Nat.prime_of_mem_primeFactors pm
    exact ⟨pr,ne,(pr.pow_dvd_iff_le_factorization hn).mpr e⟩
  · rintro ⟨pr,ne,sq⟩
    have hi:=(pr.pow_dvd_iff_le_factorization hn).mp sq
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self p (by decide : 2≠0)).trans sq,hn⟩⟩,hi⟩

private theorem simple_data {n p : ℕ} (h : p∈((n.primeFactors.erase 2).filter (fun z => n.factorization z=1))) :
    p∈n.primeFactors ∧ p≠2 ∧ n.factorization p=1 := by
  obtain ⟨m,e⟩:=mem_filter.mp h
  exact ⟨(mem_erase.mp m).2,(mem_erase.mp m).1,e⟩

theorem simple_base_graph {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∀p∈((n.primeFactors.erase 2).filter (fun z => n.factorization z=1)),p.Prime ∧ Odd p) ∧
    (∀q,q.Prime → q≠2 → q∉((n.primeFactors.erase 2).filter (fun z => 2≤n.factorization z)) → ∀p∈((n.primeFactors.erase 2).filter (fun z => n.factorization z=1)),q∣p+1 → q∈((n.primeFactors.erase 2).filter (fun z => n.factorization z=1))) ∧
    (∀q∈((n.primeFactors.erase 2).filter (fun z => n.factorization z=1)),∀p∈((n.primeFactors.erase 2).filter (fun z => n.factorization z=1)),∀r∈((n.primeFactors.erase 2).filter (fun z => n.factorization z=1)),q∣p+1 → q∣r+1 → p=r) ∧
    (∀c∈((n.primeFactors.erase 2).filter (fun z => n.factorization z=1)),∀p∈((n.primeFactors.erase 2).filter (fun z => n.factorization z=1)),¬c*c∣p+1) := by
  have order (c : ℕ) (cm : c∈((n.primeFactors.erase 2).filter (fun z => n.factorization z=1))) :
      (∑p∈n.primeFactors,(1+p^n.factorization p).factorization c)=1 := by
    obtain ⟨_,c2,ce⟩:=simple_data cm
    rw [←Nat.factorization_prod_apply (fun p _ => by positivity),prod_eq_two_mul hn,
      Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,Nat.prime_two.factorization,
      Finsupp.single_apply,if_neg (Ne.symm c2),zero_add,ce]
  have term {p c : ℕ} (hp : p∈((n.primeFactors.erase 2).filter (fun z => n.factorization z=1))) :
      (1+p^n.factorization p).factorization c=(p+1).factorization c := by
    rw [(simple_data hp).2.2,pow_one,add_comm]
  have succdiv {p : ℕ} (hp : p∈((n.primeFactors.erase 2).filter (fun z => n.factorization z=1))) : p+1∣2*n := by
    rw [←prod_eq_two_mul hn]
    have dv:=Finset.dvd_prod_of_mem (fun q : ℕ => 1+q^n.factorization q) (simple_data hp).1
    simpa only [(simple_data hp).2.2,pow_one,Nat.add_comm 1 p] using dv
  refine ⟨fun p m => ?_, ?_, ?_, ?_⟩
  · obtain ⟨pm,p2,_⟩:=simple_data m
    have pr:=Nat.prime_of_mem_primeFactors pm
    exact ⟨pr,pr.odd_of_ne_two p2⟩
  · intro q qp q2 qc p pm dv
    have qn:= (qp.odd_of_ne_two q2).coprime_two_left.symm.dvd_of_dvd_mul_left (dv.trans (succdiv pm))
    have mem:=Nat.mem_primeFactors.mpr ⟨qp,qn,hn.2.ne'⟩
    have val:=qp.factorization_pos_of_dvd hn.2.ne' qn
    have no : ¬2≤n.factorization q := fun h => qc (mem_filter.mpr ⟨mem_erase.mpr ⟨q2,mem⟩,h⟩)
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨q2,mem⟩,by omega⟩
  · intro c cm p pm q qm cp cq
    by_contra ne
    have sub : ({p,q}:Finset ℕ)⊆n.primeFactors := by simp [insert_subset_iff,(simple_data pm).1,(simple_data qm).1]
    let f:=fun p : ℕ => (1+p^n.factorization p).factorization c
    have le:=sum_le_sum_of_subset_of_nonneg (f:=f) sub (fun _ _ _ => Nat.zero_le _)
    simp [ne,f,order c cm,term pm,term qm] at le
    have pr:=Nat.prime_of_mem_primeFactors (simple_data cm).1
    have a : 0<(p+1).factorization c := pr.factorization_pos_of_dvd (Nat.succ_ne_zero _) cp
    have b : 0<(q+1).factorization c := pr.factorization_pos_of_dvd (Nat.succ_ne_zero _) cq
    omega
  · intro c cm p pm dvd
    have pr:=Nat.prime_of_mem_primeFactors (simple_data cm).1
    have two : 2≤(p+1).factorization c := (pr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mp (show c^2∣p+1 by simpa [pow_two] using dvd)
    have le:=single_le_sum (f:=fun q : ℕ => (1+q^n.factorization q).factorization c)
      (fun _ _ => Nat.zero_le _) (simple_data pm).1
    rw [term pm,order c cm] at le
    omega


theorem general_leaf_budget {X : Finset ℕ} (unique : ∀ q ∈ X, ∀ p ∈ X, ∀ r ∈ X, q ∣ p+1 → q ∣ r+1 → p=r)
    (cost P : ℕ → ℝ) (positive : ∀q∈X,0≤P q)
    (edge : ∀p∈X,∀q∈X,q∣p+1 → cost p+P p≤P q) :
    (∑p∈X,cost p)≤∑p∈(X.filter (fun p => ∀ q ∈ X, ¬q ∣ p+1)),(cost p+P p) := by
  classical
  let L := (X.filter (fun p => ∀ q ∈ X, ¬q ∣ p+1))
  let Y := X\L
  have incl : L⊆X := filter_subset _ _
  have children (p : ℕ) (m : p∈Y) : ∃q∈X,q∣p+1 := by
    obtain ⟨pm,notL⟩:=Finset.mem_sdiff.mp m
    by_contra! no
    exact notL (mem_filter.mpr ⟨pm,no⟩)
  let child (p : ℕ) := if h : p∈Y then (children p h).choose else 0
  have defn (p : ℕ) (m : p∈Y) : child p∈X ∧ child p∣p+1 := by
    simp only [child,dif_pos m];exact (children p m).choose_spec
  have inject : Set.InjOn child Y := by
    intro p pm q qm eq
    exact unique _ (defn p pm).1 p (Finset.mem_sdiff.mp pm).1 q (Finset.mem_sdiff.mp qm).1
      (defn p pm).2 (eq ▸ (defn q qm).2)
  have bound : (∑p∈Y,(cost p+P p))≤∑p∈X,P p := calc
    _ ≤ ∑p∈Y,P (child p) := sum_le_sum (fun p pm => edge p (Finset.mem_sdiff.mp pm).1
      _ (defn p pm).1 (defn p pm).2)
    _ = ∑q∈Y.image child,P q := (sum_image inject).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (by
      intro q qm;obtain ⟨p,pm,rfl⟩:=mem_image.mp qm;exact (defn p pm).1)
      (fun i h _ => positive i h)
  rw [sum_add_distrib] at bound
  rw [←sum_sdiff (f:=P) incl] at bound
  change _≤∑p∈L,(cost p+P p)
  rw [sum_add_distrib,←sum_sdiff (f:=cost) incl]
  change (∑p∈Y,cost p)+(∑p∈L,cost p)≤_
  dsimp only [Y] at *
  linarith


theorem cap_product {X : Finset ℕ} (unique : ∀ q ∈ X, ∀ p ∈ X, ∀ r ∈ X, q ∣ p+1 → q ∣ r+1 → p=r)
    (β : ℕ → ℝ) (base : ∀p∈X,1+1/(p:ℝ)≤β p)
    (step : ∀p∈X,∀q∈X,q∣p+1 → (1+1/(q:ℝ))*β p≤β q) :
    (∏p∈X,(1+1/(p:ℝ))) ≤ ∏p∈(X.filter (fun p => ∀ q ∈ X, ¬q ∣ p+1)),β p := by
  let c (p : ℕ) := 1+1/(p:ℝ)
  have pos (p : ℕ) : 0<c p := by dsimp [c];positivity
  have bp (p : ℕ) (m : p∈X) : 0<β p := (pos p).trans_le (base p m)
  have le:=general_leaf_budget unique (fun p => Real.log (c p)) (fun p => Real.log (β p)-Real.log (c p)) (by
    intro p pm
    exact sub_nonneg.mpr (Real.log_le_log (pos p) (base p pm))) (by
    intro p pm q qm div
    have h:=Real.log_le_log (mul_pos (pos q) (bp p pm)) (step p pm q qm div)
    change Real.log (c q*β p)≤_ at h
    rw [Real.log_mul (pos q).ne' (bp p pm).ne'] at h
    linarith)
  have eq : (∑p∈(X.filter (fun p => ∀ q ∈ X, ¬q ∣ p+1)),(Real.log (c p)+(Real.log (β p)-Real.log (c p))))=∑p∈(X.filter (fun p => ∀ q ∈ X, ¬q ∣ p+1)),Real.log (β p) := by
    apply sum_congr rfl;intro p _;ring
  rw [eq,←Real.log_prod (fun p _ => (pos p).ne'),←Real.log_prod (s:=(X.filter (fun p => ∀ q ∈ X, ¬q ∣ p+1)))
    (fun p m => (bp p (mem_filter.mp m).1).ne')] at le
  exact (Real.log_le_log_iff (prod_pos (fun p _ => pos p))
    (prod_pos (fun p m => bp p (mem_filter.mp m).1))).mp le


theorem weight_eq {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (1 + 1 / (2 : ℝ) ^ n.factorization 2) *
      ∏ q ∈ n.primeFactors.erase 2, (1 + 1 / (q : ℝ) ^ n.factorization q) = 2 := by
  have hn : n ≠ 0 := h.2.ne'
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn⟩
  have hE : ((∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) : ℕ) : ℝ) = 2 * (n : ℝ) := by
    exact_mod_cast prod_eq_two_mul h
  have hN : ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast prod_primeFactors_pow_self hn
  push_cast at hE hN
  have hpos : ∀ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ≠ 0 := fun p hp =>
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have key : ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℝ) ^ n.factorization p) = 2 := by
    calc ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℝ) ^ n.factorization p)
        = ∏ p ∈ n.primeFactors, ((1 + (p : ℝ) ^ n.factorization p) / (p : ℝ) ^ n.factorization p) :=
          Finset.prod_congr rfl fun p hp => by rw [add_div, div_self (hpos p hp), add_comm]
      _ = (∏ p ∈ n.primeFactors, (1 + (p : ℝ) ^ n.factorization p)) /
            ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by rw [Finset.prod_div_distrib]
      _ = 2 := by rw [hE, hN, mul_div_assoc, div_self hn', mul_one]
  rwa [← Finset.mul_prod_erase _ _ h2pf] at key


theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R2.H3 := by
  classical
  intro finiteBounds tailBound
  refine ⟨9, ?_⟩
  intro n hn h3 E hE hcard
  let X := (n.primeFactors.erase 2).filter (fun p => n.factorization p=1)
  have eqE : E = (n.primeFactors.erase 2).filter (fun p => 2≤n.factorization p) :=
    Finset.ext fun p => (hE p).trans (repeated_spec hn.2.ne' p).symm
  obtain ⟨xp,closed,unique,sqfree⟩ := simple_base_graph hn
  have ep : ∀ q ∈ E, q.Prime ∧ 5 ≤ q := by
    intro q hq
    obtain ⟨pr, n2, dv⟩ := (hE q).mp hq
    refine ⟨pr,?_⟩
    have n3 : q ≠ 3 := by
      rintro rfl
      exact h3 ((dvd_pow_self 3 (by decide : 2≠0)).trans dv)
    have ge := pr.two_le
    have odd := pr.odd_of_ne_two n2
    obtain ⟨z,hz⟩:=odd
    omega
  have sep : Disjoint X E := Finset.disjoint_left.mpr (by
    intro p hx he
    rw [eqE] at he
    have a := (Finset.mem_filter.mp hx).2
    have b := (Finset.mem_filter.mp he).2
    omega)
  have reg : ∀ p ∈ X, p.Prime ∧ p % 6 = 1 := by
    intro p hp
    obtain ⟨pr,odd⟩:=xp p hp
    obtain ⟨pf,p2,ex⟩:=simple_data hp
    have r := (branch_none hn hE h3).2.2.1 p pf p2 ex
    obtain ⟨t,ht⟩:=odd
    exact ⟨pr,by omega⟩
  rw [←eqE] at closed
  obtain ⟨β,base,step,large,short⟩:=finiteBounds E X hcard ep sep reg closed unique sqfree
  let L := X.filter (fun p => ∀q∈X,¬q∣p+1)
  let T := L.filter (fun p => ¬ p≤2^168)
  have sources : ∀ p ∈ T, p.Prime ∧ 2^168 < p ∧ (p+1).primeFactors ⊆ insert 2 E := by
    intro p hpt
    obtain ⟨hl,cut⟩:=Finset.mem_filter.mp hpt
    obtain ⟨hx,leaf⟩:=Finset.mem_filter.mp hl
    refine ⟨(xp p hx).1,by omega,?_⟩
    intro q hq
    by_contra miss
    obtain ⟨q2,qe⟩:=not_or.mp (mt Finset.mem_insert.mpr miss)
    have dv:=Nat.dvd_of_mem_primeFactors hq
    exact leaf q (closed q (Nat.prime_of_mem_primeFactors hq) q2 qe p hx dv) dv
  have pos (p : ℕ) (hp : p ∈ X) : 0 ≤ β p := by
    exact (show (0:ℝ) ≤ 1+1/(p:ℝ) by positivity).trans (base p hp)
  have high : (∏ p ∈ T, β p) ≤ 1024/1023 := by
    apply le_trans _ (tailBound E T hcard ep sources)
    apply Finset.prod_le_prod
    · intro p hp; exact pos p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    · intro p hp
      exact large p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1 (sources p hp).2.1
  let R : ℝ := ∏ q ∈ E, (1+1/(q:ℝ)^2)
  have rpos : 0 ≤ R := Finset.prod_nonneg (fun _ _ => by positivity)
  have budget : R*(∏ p ∈ X,(1+1/(p:ℝ))) ≤ (255/128)*(1024/1023) := by
    have caps := cap_product unique β base step
    have split := Finset.prod_filter_mul_prod_filter_not L (fun p => p≤2^168) β
    calc R*(∏ p ∈ X,(1+1/(p:ℝ))) ≤ R*(∏ p ∈ L,β p) := mul_le_mul_of_nonneg_left caps rpos
         _ = (R*(∏ p ∈ L.filter (fun p => p≤2^168),β p))*(∏ p ∈ T,β p) := by
           dsimp only [T]; rw [mul_assoc,split]
         _ ≤ _ := mul_le_mul short high
           (Finset.prod_nonneg fun p hp => pos p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
           (by norm_num)
  let f (p : ℕ) : ℝ := 1+1/(p:ℝ)^n.factorization p
  have cover : E ∪ X = n.primeFactors.erase 2 := by
    ext p
    constructor
    · intro hj; rcases Finset.mem_union.mp hj with h|h
      · rw [eqE] at h; exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
    · intro h
      have pf:= (Finset.mem_erase.mp h).2
      have pr:=Nat.prime_of_mem_primeFactors pf
      have e:=pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pf)
      rw [Finset.mem_union,eqE]
      by_cases he : n.factorization p=1
      · exact Or.inr (Finset.mem_filter.mpr ⟨h,he⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨h,by omega⟩)
  have repeatBound : (∏ p ∈ E, f p) ≤ R := by
    apply Finset.prod_le_prod (fun p _ => by dsimp [f]; positivity)
    intro p hp
    have he := hp
    rw [eqE] at he
    have ex := (Finset.mem_filter.mp he).2
    have p5 := (ep p hp).2
    dsimp [f]
    have pp : (0:ℝ) < p := by exact_mod_cast (show 0<p by omega)
    have pp1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1≤p by omega)
    have powers : (p:ℝ)^2 ≤ (p:ℝ)^(n.factorization p) := pow_le_pow_right₀ pp1 ex
    exact add_le_add_right (one_div_le_one_div_of_le (pow_pos pp 2) powers) 1
  have simpPart : (∏ p ∈ X, f p) = ∏ p ∈ X,(1+1/(p:ℝ)) := by
    apply Finset.prod_congr rfl
    intro p hp
    dsimp [f];rw [(Finset.mem_filter.mp hp).2,pow_one]
  have oddBound : (∏ p ∈ n.primeFactors.erase 2, f p) ≤ (255/128)*(1024/1023) := by
    rw [←cover,Finset.prod_union sep.symm,simpPart]
    exact le_trans (mul_le_mul_of_nonneg_right repeatBound (Finset.prod_nonneg fun p _ => by positivity)) budget
  by_contra! fail
  have e : 10 ≤ n.factorization 2 := by rw [fact2_eq]; omega
  have powBound : (1024:ℝ) ≤ 2 ^ n.factorization 2 := by
    calc (1024:ℝ) = 2^10 := by norm_num
         _ ≤ 2^n.factorization 2 := pow_le_pow_right₀ (by norm_num) e
  have dy : 1+1/(2:ℝ)^n.factorization 2 ≤ 1+1/1024 :=
    add_le_add_right (one_div_le_one_div_of_le (by norm_num) powBound) 1
  have eq := weight_eq hn
  change (1+1/(2:ℝ)^n.factorization 2)*(∏ p ∈ n.primeFactors.erase 2, f p) = 2 at eq
  have bad := mul_le_mul dy oddBound (Finset.prod_nonneg (fun p _ => by dsimp [f];positivity)) (by norm_num)
  rw [eq] at bad
  norm_num at bad

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R2_H3_R1
