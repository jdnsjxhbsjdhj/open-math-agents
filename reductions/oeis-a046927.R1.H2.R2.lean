import OMAReductions.R_oeis_a046927_R1
import Mathlib

/-!
# A uniform three-residue sieve and a prime triple problem from A046927

For every sufficiently large odd n, at least
n / (9 floor(log_2 n)^3) choices of q in (floor(n/8),2 floor(n/8)]
make all three numbers q, n-2q and 3n-4q products of at most
512 primes each, counted with multiplicity. See almost_primes.
This theorem is unconditional. The sufficient threshold is enormous.

The underlying sieve permits up to three forbidden classes per prime
and has relative error at most 2^(-r-1) when all primes are at most
2^h and the progression has at least 2^(C+h(512+r)) terms, where
C = 5*2^512+1. The proof inducts on height plus prime set size.
In the last block of primes the total local loss is at most 1/16.
An elementary reciprocal moment proves the needed product lower
bound. I consulted the one-class Brun lemma in the Erdos 687 work
of carterleffen. The present induction works directly with three
classes; the primorial and harmonic estimates adapt my PR 281307.

Theorem million separately proves the original claim through
1000000. Bit position 3n tests both extensions by shifting two
masks, one indexed by x and the other by 3x. A geometric quotient
marks multiples of each d from 2 to 1740. The trial list only needs
to cover each odd n once; its entries are tested by the same sieve.
All mask evaluations use the kernel.

H1 asks for relative survival at a deeper cutoff. H2 limits the
total incidence of semiprimes in the three positions. These are
unproved here. Together they imply many actual prime triples in
the first branch above 1000000.
-/

-- Credit: @vovakirdan
namespace OMA.R_oeis_a046927_R1_H2_R2
open Nat Finset
open scoped Classical


/-
For a fixed list of forbidden residues R p at each prime p, let S(T,N,m,a)
count 0 ≤ i < N such that m+a*i avoids all the forbidden residues for T.
After imposing one additional prime p, the loss lies between two sums
of sifted counts on the new progressions of step ap.
-/



lemma rotate {p m a : ℕ} (h : Nat.Coprime p a) :
    Set.InjOn (fun u => (m+a*u)%p) ↑(range p) := by
  intro u hu v hv e
  have ea : a*u ≡ a*v [MOD p] := Nat.ModEq.add_left_cancel' m e
  exact (Nat.ModEq.cancel_left_of_coprime h ea).eq_of_lt_of_lt (mem_range.mp hu) (mem_range.mp hv)

lemma residue_count {p m a : ℕ} (h : Nat.Coprime p a) (pos : 0 < p)
    (R : Finset ℕ) (sub : R ⊆ range p) :
    ((range p).filter fun u => (m+a*u)%p ∈ R).card=R.card := by
  let f := fun u => (m+a*u)%p
  have inj := rotate (m:=m) h
  have all : (range p).image f = range p := by
    refine eq_of_subset_of_card_le ?_ (by simpa only [f] using (Finset.card_image_of_injOn inj).ge)
    exact image_subset_iff.mpr (fun _ _ => mem_range.mpr (Nat.mod_lt _ pos))
  have eq : ((range p).filter fun u => f u ∈ R).image f = R := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hy).2
    · intro hx
      have := sub hx
      rw [← all] at this
      obtain ⟨u,hp,rfl⟩ := mem_image.mp this
      exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hp,hx⟩,rfl⟩
  have inj' : Set.InjOn f ↑((range p).filter fun u => f u ∈ R) :=
    inj.mono (by intro i hi;exact (mem_filter.mp hi).1)
  exact (Finset.card_image_of_injOn inj').symm.trans (congrArg Finset.card eq)

lemma sum_filter_card {α β : Type*} (A : Finset α) (B : Finset β)
    (Q : α → β → Prop) [∀ x y, Decidable (Q x y)] :
    ((A ×ˢ B).filter fun z => Q z.1 z.2).card =
      ∑ x ∈ A, (B.filter fun y => Q x y).card := by
  rw [← Nat.cast_id (((A ×ˢ B).filter fun z => Q z.1 z.2).card),← sum_boole,sum_product]
  simp only [sum_boole,Nat.cast_id]

lemma division_pair (p i : ℕ) (hp : 0 < p) (u v : ℕ) (hu : u < p) (e : i=u+p*v) :
    i%p=u ∧ i/p=v := by
  rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hu,Nat.add_mul_div_left _ _ hp,
    Nat.div_eq_of_lt hu,zero_add]
  exact ⟨rfl,rfl⟩

lemma progression_loss
    (R : ℕ → Finset ℕ) (S : Finset ℕ → ℕ → ℕ → ℕ → ℕ)
    (hs : ∀ T N m a, S T N m a =
      ((range N).filter fun i => ∀ q ∈ T, (m+a*i)%q ∉ R q).card)
    (p : ℕ) (hp : 0 < p) (T : Finset ℕ) (N m a : ℕ) :
    let U := (range p).filter fun u => (m+a*u)%p ∈ R p
    (∑ u ∈ U, S T (N/p) (m+a*u) (a*p)) + S (insert p T) N m a ≤ S T N m a ∧
    S T N m a ≤ (∑ u ∈ U, S T (N/p+1) (m+a*u) (a*p)) + S (insert p T) N m a := by
  intro U
  let J := (range N).filter fun i => ∀ q ∈ T, (m+a*i)%q ∉ R q
  let D := J.filter fun i => (m+a*i)%p ∈ R p
  let C := fun M => (U ×ˢ range M).filter fun z =>
    ∀ q ∈ T, (m+a*z.1+a*p*z.2)%q ∉ R q
  have eq (M : ℕ) : (C M).card = ∑ u ∈ U,S T M (m+a*u) (a*p) := by
    unfold C
    rw [sum_filter_card U (range M) (fun u v =>
      ∀ q ∈ T, (m+a*u+a*p*v)%q ∉ R q)]
    simp_rw [hs]
  have partition : D.card + S (insert p T) N m a = S T N m a := by
    have e : S (insert p T) N m a =
        (J.filter fun i => (m+a*i)%p ∉ R p).card := by
      unfold J
      rw [hs,filter_filter]
      congr 1
      apply filter_congr
      intro i _
      simp [and_comm]
    rw [e,hs]
    exact Finset.card_filter_add_card_filter_not (s:=J) _
  have mod (u v : ℕ) : (m+a*(u+p*v))%p=(m+a*u)%p := by
    rw [show m+a*(u+p*v)=m+a*u+p*(a*v) by ring,Nat.add_mul_mod_self_left]
  have lo : (C (N/p)).card ≤ D.card := by
    apply Finset.card_le_card_of_injOn (fun z => z.1+p*z.2)
    · rintro ⟨u,v⟩ h
      obtain ⟨e,g⟩ := mem_filter.mp h
      obtain ⟨z,l⟩ := mem_product.mp e
      obtain ⟨ut,hit⟩ := mem_filter.mp z
      have up : u<p := mem_range.mp ut
      have vle : v+1 ≤ N/p := mem_range.mp l
      have size := (Nat.le_div_iff_mul_le hp).mp vle
      rw [add_mul,one_mul,Nat.mul_comm v p] at size
      change u+p*v ∈ D
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,?_⟩
      · rw [show m+a*(u+p*v)=m+a*u+a*p*v by ring]
        exact g
      · rwa [mod]
    · rintro ⟨u,v⟩ hu ⟨x,y⟩ hx e
      have ut : u<p := mem_range.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hu).1).1).1
      have xt : x<p := mem_range.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hx).1).1).1
      obtain ⟨u1,v1⟩ := division_pair p (u+p*v) hp u v ut rfl
      obtain ⟨x1,y1⟩ := division_pair p (u+p*v) hp x y xt e
      exact Prod.ext (u1.symm.trans x1) (v1.symm.trans y1)
  have hi : D.card ≤ (C (N/p+1)).card := by
    apply card_le_card_of_injOn (fun i => (i%p,i/p))
    · intro i h
      obtain ⟨mem,hit⟩ := mem_filter.mp h
      obtain ⟨le,g⟩ := mem_filter.mp mem
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),?_⟩,
        mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp le).le))⟩,?_⟩
      · rw [← mod (i%p) (i/p),Nat.mod_add_div]
        exact hit
      · change ∀ q ∈ T, (m+a*(i%p)+a*p*(i/p))%q ∉ R q
        rw [show m+a*(i%p)+a*p*(i/p)=m+a*(i%p+p*(i/p)) by ring,Nat.mod_add_div]
        exact g
    · intro i _ j _ e
      obtain ⟨u,v⟩ := Prod.mk.inj e
      exact Nat.ext_div_modEq v u
  rw [← eq,← eq]
  exact ⟨(Nat.add_le_add_right lo _).trans_eq partition,partition.ge.trans (Nat.add_le_add_right hi _)⟩




lemma density (R : ℕ → Finset ℕ) {p : ℕ} (pos : 0 < p)
    (lt : (R p).card < p) (few : (R p).card ≤ 3) :
    (1:ℚ)/4 ≤ 1 - ((R p).card:ℚ)/p ∧ 1 - ((R p).card:ℚ)/p ≤ 1 := by
  have cmp : 4*(R p).card ≤ 3*p := by omega
  have pp : (0:ℚ) < p := by exact_mod_cast pos
  have e : (4:ℚ)*(R p).card ≤ 3*p := by exact_mod_cast cmp
  constructor
  · have f : ((R p).card : ℚ)/p ≤ 3/4 := (div_le_iff₀ pp).mpr (by linarith)
    linarith
  · exact sub_le_self _ (by positivity)

lemma product_range (T : Finset ℕ) (w : ℕ → ℚ)
    (bounds : ∀ p ∈ T, (1:ℚ)/4 ≤ 1-w p ∧ 1-w p ≤ 1) :
    (1:ℚ)/4^T.card ≤ ∏ p ∈ T, (1-w p) ∧ ∏ p ∈ T, (1-w p) ≤ 1 := by
  constructor
  · calc
      _ = ∏ _p ∈ T, (1:ℚ)/4 := by rw [prod_const,div_pow,one_pow]
      _ ≤ _ := prod_le_prod (fun _ _ => by norm_num) (fun p hp => (bounds p hp).1)
  · exact prod_le_one (fun p hp => le_trans (by norm_num) (bounds p hp).1)
      (fun p hp => (bounds p hp).2)

lemma floor_gap (N p : ℕ) (pos : 0 < p) :
    ((N/p:ℕ):ℚ) ≤ (N:ℚ)/p ∧ (N:ℚ)/p ≤ ((N/p:ℕ):ℚ)+1 := by
  have pp : (0:ℚ) < p := by exact_mod_cast pos
  refine ⟨(le_div_iff₀ pp).mpr ?_,(div_le_iff₀ pp).mpr ?_⟩
  · exact_mod_cast Nat.div_mul_le_self N p
  · have v := Nat.div_add_mod N p
    have := Nat.mod_lt N pos
    have h : N ≤ (N/p+1)*p := by rw [Nat.add_mul,one_mul,Nat.mul_comm (N/p) p];omega
    exact_mod_cast h

lemma loss_bound (R : ℕ → Finset ℕ) (S : Finset ℕ → ℕ → ℕ → ℕ → ℕ)
    (hs : ∀ T N m a, S T N m a =
      ((range N).filter fun i => ∀ q ∈ T, (m+a*i)%q ∉ R q).card)
    (p : ℕ) (hp : 0 < p) (T : Finset ℕ) (N m a : ℕ)
    (sub : R p ⊆ range p) (hpa : Nat.Coprime p a) (V E : ℚ)
    (lo : ∀ u, (N:ℚ)/p*V-E ≤ (S T (N/p) u (a*p):ℚ))
    (hi : ∀ u, (S T (N/p+1) u (a*p):ℚ) ≤ (N:ℚ)/p*V+E) :
    |((S (insert p T) N m a:ℚ) - N*((1-((R p).card:ℚ)/p)*V)) -
      ((S T N m a:ℚ) - N*V)| ≤ (R p).card * E := by
  let U := (range p).filter fun u => (m+a*u)%p ∈ R p
  have sz : U.card = (R p).card := residue_count hpa hp (R p) sub
  obtain ⟨lower,upper⟩ := progression_loss R S hs p hp T N m a
  change (∑ u ∈ U, S T (N/p) (m+a*u) (a*p)) + _ ≤ _ at lower
  change _ ≤ (∑ u ∈ U, S T (N/p+1) (m+a*u) (a*p)) + _ at upper
  have e : (R p).card * ((N:ℚ)/p*V-E) + (S (insert p T) N m a:ℚ) ≤ S T N m a := by
    calc
      _ = (∑ _u ∈ U,((N:ℚ)/p*V-E))+(S (insert p T) N m a:ℚ) := by
        rw [sum_const,nsmul_eq_mul,sz]
      _ ≤ (∑ u ∈ U,(S T (N/p) (m+a*u) (a*p):ℚ)) + S (insert p T) N m a :=
        add_le_add_left (Finset.sum_le_sum fun u _ => lo (m+a*u)) _
      _ ≤ _ := by exact_mod_cast lower
  have f : (S T N m a:ℚ) ≤ (R p).card * ((N:ℚ)/p*V+E) + S (insert p T) N m a := by
    calc
      _ ≤ (∑ u ∈ U,(S T (N/p+1) (m+a*u) (a*p):ℚ)) + S (insert p T) N m a := by
        exact_mod_cast upper
      _ ≤ (∑ _u ∈ U,((N:ℚ)/p*V+E))+(S (insert p T) N m a:ℚ) :=
        add_le_add_left (Finset.sum_le_sum fun u _ => hi (m+a*u)) _
      _ = _ := by rw [sum_const,nsmul_eq_mul,sz]
  rw [abs_le]
  simp only [div_eq_mul_inv] at e f ⊢
  constructor <;> linarith only [e,f]

lemma crude (R : ℕ → Finset ℕ) (S : Finset ℕ → ℕ → ℕ → ℕ → ℕ)
    (hs : ∀ T N m a, S T N m a =
      ((range N).filter fun i => ∀ q ∈ T, (m+a*i)%q ∉ R q).card)
    (T : Finset ℕ) (data : ∀ p ∈ T, p.Prime ∧ R p ⊆ range p ∧ (R p).card < p ∧ (R p).card ≤ 3)
    (N m a : ℕ) (co : ∀ p ∈ T, Nat.Coprime p a) :
    |(S T N m a:ℚ) - N * ∏ p ∈ T, (1-((R p).card:ℚ)/p)| ≤ (7:ℚ)^T.card := by
  induction T using Finset.induction_on generalizing N m a with
  | empty => simp [hs]
  | @insert p T fresh ih =>
    let V := ∏ q ∈ T,(1-((R q).card:ℚ)/q)
    let e := (7:ℚ)^T.card
    have dt := fun q h => data q (mem_insert_of_mem h)
    obtain ⟨pr,sub,lt,few⟩ := data p (mem_insert_self _ _)
    have cop (q : ℕ) (h : q ∈ T) := co q (mem_insert_of_mem h)
    have cop' (q : ℕ) (h : q ∈ T) : Nat.Coprime q (a*p) := by
      have ne : q ≠ p := by intro eq;exact fresh (eq ▸ h)
      exact (cop q h).mul_right ((Nat.coprime_primes (dt q h).1 pr).mpr ne)
    have bd : (1:ℚ)/4^T.card ≤ V ∧ V ≤ 1 :=
      product_range T (fun q => ((R q).card:ℚ)/q)
        (fun q h => density R (dt q h).1.pos (dt q h).2.2.1 (dt q h).2.2.2)
    have v0 : 0 ≤ V := (show (0:ℚ) ≤ 1/4^T.card by positivity).trans bd.1
    have e1 : 1 ≤ e := one_le_pow₀ (by norm_num : (1:ℚ) ≤ 7)
    have f := floor_gap N p pr.pos
    have loss := loss_bound R S hs p pr.pos T N m a sub (co p (mem_insert_self _ _)) V (2*e)
      (by
        intro u
        have low := (abs_le.mp (ih dt (N/p) u (a*p) cop')).1
        change -e ≤ _ - _ * V at low
        linarith only [low,e1,bd.2,mul_le_mul_of_nonneg_right f.2 v0])
      (by
        intro u
        have high := (abs_le.mp (ih dt (N/p+1) u (a*p) cop')).2
        push_cast at high
        change _ - _ * V ≤ e at high
        linarith only [high,e1,bd.2,mul_le_mul_of_nonneg_right f.1 v0])
    have old := ih dt N m a cop
    change |(S T N m a:ℚ) - N*V| ≤ e at old
    have le : ((R p).card:ℚ) ≤ 3 := by exact_mod_cast few
    rw [prod_insert fresh,card_insert_of_notMem fresh,pow_succ]
    change |(S (insert p T) N m a:ℚ)-N*((1-((R p).card:ℚ)/p)*V)| ≤ e*7
    rw [abs_le] at loss old ⊢
    constructor <;> nlinarith only [loss.1,loss.2,old.1,old.2,le,e1]




/- The elementary primorial argument is reused from my proof in PR 281307. -/
lemma large_primes (P : Finset ℕ) (X h : ℕ)
    (data : ∀ p ∈ P, p.Prime ∧ p ≤ X ∧ 2^h < p) :
    h * P.card ≤ 2*X := by
  have sub : P ⊆ (range (X+1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨pr,le,_⟩ := data p hp
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),pr⟩
  have a : 2^(h*P.card) ≤ 2^(2*X) := by
    calc
      _ = ∏ _p ∈ P, (2:ℕ)^h := by rw [prod_const,pow_mul]
      _ ≤ ∏ p ∈ P,p := Finset.prod_le_prod' (fun p hp => (data p hp).2.2.le)
      _ ≤ primorial X := Nat.le_of_dvd (primorial_pos X)
        (Finset.prod_dvd_prod_of_subset _ _ _ sub)
      _ ≤ 4^X := primorial_le_four_pow _
      _ = _ := by rw [pow_mul];rfl
  by_contra! h
  exact Nat.not_lt_of_ge a (Nat.pow_lt_pow_of_lt (by decide) h)

lemma shell_bound (R : ℕ → Finset ℕ) (T : Finset ℕ) (h c : ℕ) (ch : c ≤ h)
    (data : ∀ p ∈ T, p.Prime ∧ (R p).card ≤ 3 ∧ 2^h < p ∧ p ≤ 2^(h+1)) :
    (c:ℚ)*(∑ p ∈ T, ((R p).card:ℚ)/p) ≤ 12 := by
  have b := large_primes T (2^(h+1)) h
    (fun p hp => ⟨(data p hp).1,(data p hp).2.2.2,(data p hp).2.2.1⟩)
  have bd : c*T.card ≤ 4*2^h := by
    apply (Nat.mul_le_mul_right _ ch).trans
    rw [pow_succ] at b
    omega
  have bq : (c:ℚ)*T.card ≤ 4*2^h := by exact_mod_cast bd
  have z : (0:ℚ) < 2^h := by positivity
  calc
    _ ≤ (c:ℚ)*∑ _p ∈ T, (3:ℚ)/2^h := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro p hp
      obtain ⟨_,few,gt,_⟩ := data p hp
      exact div_le_div₀ (by norm_num) (by exact_mod_cast few) z (by exact_mod_cast gt.le)
    _ = (c:ℚ)*T.card*3/2^h := by rw [sum_const,nsmul_eq_mul];ring
    _ ≤ _ := (div_le_iff₀ z).mpr (by linarith)

lemma shells (R : ℕ → Finset ℕ) (T : Finset ℕ) (h c : ℕ) (ch : c ≤ h)
    (data : ∀ p ∈ T, p.Prime ∧ (R p).card ≤ 3 ∧ 2^c < p ∧ p ≤ 2^h) :
    (c:ℚ)*(∑ p ∈ T, ((R p).card:ℚ)/p) ≤ 12*((h:ℚ)-c) := by
  induction h, ch using Nat.le_induction generalizing T with
  | base =>
    have e : T=∅ := eq_empty_iff_forall_notMem.mpr fun p hp =>
      (Nat.not_lt_of_ge (data p hp).2.2.2) (data p hp).2.2.1
    simp [e]
  | succ h le ih =>
    have old := ih (T.filter fun p => p ≤ 2^h) (by
      intro p hp
      obtain ⟨mem,s⟩ := mem_filter.mp hp
      obtain ⟨pr,f,l,_⟩ := data p mem
      exact ⟨pr,f,l,s⟩)
    have new := shell_bound R (T.filter fun p => ¬ p ≤ 2^h) h c le (by
      intro p hp
      obtain ⟨mem,s⟩ := mem_filter.mp hp
      obtain ⟨pr,f,_,t⟩ := data p mem
      exact ⟨pr,f,lt_of_not_ge s,t⟩)
    rw [← Finset.sum_filter_add_sum_filter_not T (fun p => p ≤ 2^h)]
    push_cast
    linarith only [old,new]

lemma small_mass (R : ℕ → Finset ℕ) (T : Finset ℕ) (h c : ℕ)
    (c0 : 0 < c) (ch : c ≤ h) (le : 192*(h-c) ≤ c)
    (data : ∀ p ∈ T, p.Prime ∧ (R p).card ≤ 3 ∧ 2^c < p ∧ p ≤ 2^h) :
    ∑ p ∈ T, ((R p).card:ℚ)/p ≤ 1/16 := by
  have t := shells R T h c ch data
  have cmp : (192:ℚ) * (h-c:ℕ) ≤ c := by exact_mod_cast le
  rw [Nat.cast_sub ch] at cmp
  apply le_of_mul_le_mul_left _ (show (0:ℚ)<c by exact_mod_cast c0)
  linarith only [t,cmp]

lemma prod_drop (w : ℕ → ℚ) (T : Finset ℕ)
    (data : ∀ p ∈ T, 0 ≤ w p ∧ w p ≤ 1) :
    1-∑ p ∈ T,w p ≤ ∏ p ∈ T, (1-w p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T fresh ih =>
    have old := ih (fun q hq => data q (mem_insert_of_mem hq))
    obtain ⟨a,b⟩ := data _ (mem_insert_self _ _)
    have nonneg : 0 ≤ ∑ q ∈ T,w q := sum_nonneg (fun q hq => (data q (mem_insert_of_mem hq)).1)
    rw [sum_insert fresh,prod_insert fresh]
    nlinarith only [old,nonneg,a,b,mul_nonneg a nonneg,
      mul_le_mul_of_nonneg_left old (sub_nonneg.mpr b)]

lemma prod_dec (R : ℕ → Finset ℕ) {A T : Finset ℕ} (sub : A ⊆ T)
    (data : ∀ p ∈ T, p.Prime ∧ R p ⊆ range p ∧ (R p).card < p ∧ (R p).card ≤ 3) :
    (∏ q ∈ T, (1-((R q).card:ℚ)/q)) ≤ ∏ q ∈ A, (1-((R q).card:ℚ)/q) := by
  have good (q : ℕ) (hq : q ∈ T) := density R (data q hq).1.pos
    (data q hq).2.2.1 (data q hq).2.2.2
  have a := product_range A (fun q => ((R q).card:ℚ)/q) (fun q h => good q (sub h))
  have b := product_range (T \ A) (fun q => ((R q).card:ℚ)/q)
    (fun q h => good q (mem_sdiff.mp h).1)
  rw [← prod_sdiff sub]
  exact mul_le_of_le_one_left ((show (0:ℚ)≤1/4^A.card by positivity).trans a.1) b.2




lemma product_positive (R : ℕ → Finset ℕ) {T : Finset ℕ}
    (data : ∀ p ∈ T, p.Prime ∧ R p ⊆ range p ∧ (R p).card < p ∧ (R p).card ≤ 3) :
    0 < ∏ q ∈ T, (1-((R q).card:ℚ)/q) := by
  refine Finset.prod_pos ?_
  intro p hp
  obtain ⟨pr,_,lt,f⟩ := data p hp
  exact lt_of_lt_of_le (by norm_num : (0:ℚ)<1/4) (density R pr.pos lt f).1

lemma upper_rounding {x y V W E : ℚ}
    (ey : y ≤ x) (ex : x ≤ y+1)
    (v : 0 ≤ V) (w : V ≤ W) (e0 : 0 ≤ E) (e : E ≤ 1/2) (big : 1 ≤ E*x) :
    x*V - 6*E*x*W ≤ y*V - 2*E*y*W ∧
    (y+1)*V + 3*E*(y+1)*W ≤ x*V + 6*E*x*W := by
  have w0 := v.trans w
  have m := mul_le_mul_of_nonneg_right big w0
  have c := mul_le_mul_of_nonneg_right e w0
  have a := mul_le_mul_of_nonneg_right ey (mul_nonneg e0 w0)
  have f := mul_le_mul_of_nonneg_right ey v
  have g := mul_le_mul_of_nonneg_right ex v
  constructor <;> linarith only [w0,w,m,c,a,f,g]

lemma sum_errors (A P : Finset ℕ) (sub : A ⊆ P) (w : ℕ → ℚ) (F : Finset ℕ → ℚ)
    (H : ℚ)
    (step : ∀ p ∈ P \ A, ∀ T : Finset ℕ, A ⊆ T → T ⊆ P → p ∉ T →
      |F (insert p T)-F T| ≤ H*w p) :
    |F P| ≤ |F A| + H*∑ p ∈ P \ A,w p := by
  have aux (D : Finset ℕ) (inc : D ⊆ P \ A) :
      |F (A ∪ D)| ≤ |F A| + H*∑ p ∈ D,w p := by
    induction D using Finset.induction_on with
    | empty => simp
    | @insert p D fresh ih =>
      have mem : p ∈ P \ A := inc (mem_insert_self _ _)
      have rest : D ⊆ P \ A := fun _ h => inc (mem_insert_of_mem h)
      have le : A ∪ D ⊆ P := union_subset sub (fun _ h => (mem_sdiff.mp (rest h)).1)
      have h := step p mem (A ∪ D) subset_union_left le
        (by simp [fresh,(mem_sdiff.mp mem).2])
      have eq : A ∪ insert p D = insert p (A ∪ D) := by ext; simp
      rw [eq,sum_insert fresh]
      have tri := abs_add_le (F (insert p (A ∪ D))-F (A ∪ D)) (F (A ∪ D))
      rw [sub_add_cancel] at tri
      linarith only [tri,h,ih rest]
  simpa only [Finset.union_sdiff_of_subset sub] using aux (P \ A) (by exact Subset.rfl)

/-- The upper block costs at most 1/16 of the local density.
A factor two improvement on the smaller block absorbs the accumulated error. -/
lemma glue_errors (R : ℕ → Finset ℕ) (P A : Finset ℕ) (sub : A ⊆ P)
    (S : Finset ℕ → ℕ → ℕ → ℕ → ℕ)
    (data : ∀ p ∈ P, p.Prime ∧ R p ⊆ range p ∧ (R p).card < p ∧ (R p).card ≤ 3)
    (N m a : ℕ) (E : ℚ) (e0 : 0 ≤ E)
    (mass : ∑ p ∈ P \ A, ((R p).card:ℚ)/p ≤ 1/16)
    (base : |(S A N m a:ℚ) - N * ∏ p ∈ A, (1-((R p).card:ℚ)/p)| ≤
      E/2*N*∏ p ∈ A, (1-((R p).card:ℚ)/p))
    (step : ∀ p ∈ P \ A, ∀ T : Finset ℕ, A ⊆ T → T ⊆ P → p ∉ T →
      |((S (insert p T) N m a:ℚ)-N * ∏ q ∈ insert p T,(1-((R q).card:ℚ)/q)) -
        ((S T N m a:ℚ)-N * ∏ q ∈ T,(1-((R q).card:ℚ)/q))| ≤
        (6*E*N*(∏ q ∈ A,(1-((R q).card:ℚ)/q))) * (((R p).card:ℚ)/p)) :
    |(S P N m a:ℚ) - N * ∏ p ∈ P,(1-((R p).card:ℚ)/p)| ≤
      E*N*∏ p ∈ P,(1-((R p).card:ℚ)/p) := by
  let w := fun p : ℕ => ((R p).card:ℚ)/p
  let V := fun T : Finset ℕ => ∏ q ∈ T,(1-w q)
  let F := fun T : Finset ℕ => (S T N m a:ℚ)-N*V T
  have va : 0 < V A := product_positive R (fun p h => data p (sub h))
  have va0 : 0 ≤ E*N*V A := by positivity
  have low : (1-∑ p ∈ P \ A,w p)*V A ≤ V P := by
    have drop := prod_drop w (P \ A) (by
      intro p hp
      obtain ⟨pr,_,lt,_⟩ := data _ (mem_sdiff.mp hp).1
      unfold w
      exact ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast lt.le) (by positivity)⟩)
    have tmp := mul_le_mul_of_nonneg_right drop va.le
    unfold V
    rw [← prod_sdiff sub]
    exact tmp
  change |F A| ≤ E/2*N*V A at base
  change (∑ p ∈ P \ A,w p) ≤ 1/16 at mass
  change |F P| ≤ E*N*V P
  have bd := sum_errors A P sub w F (6*E*N*V A) step
  linarith only [bd,base,va0,mul_le_mul_of_nonneg_left mass va0,
    mul_le_mul_of_nonneg_left low (show 0 ≤ E*N by positivity)]




lemma raw_to_relative {N r t : ℕ} (size : 2^(5*t+r+1) ≤ N)
    (V : ℚ) (low : 1/(4:ℚ)^t ≤ V) :
    (7:ℚ)^t ≤ 1/(2:ℚ)^(r+1)*N*V := by
  apply le_trans _ (mul_le_mul_of_nonneg_left low (show (0:ℚ) ≤ 1/2^(r+1)*N by positivity))
  have p : 7^t*(2^(r+1)*4^t) ≤ N := by
    calc
      _ ≤ 8^t*(2^(r+1)*4^t) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) t)
      _ = 2^(5*t+r+1) := by
        rw [show 5*t+r+1=t*3+(r+1+t*2) by ring,pow_add (2:ℕ) (t*3),pow_add (2:ℕ) (r+1) (t*2),
          Nat.mul_comm t 3, Nat.mul_comm t 2,pow_mul 2 3,pow_mul 2 2]
        rfl
      _ ≤ _ := size
  have pq : (7:ℚ)^t*(2^(r+1)*4^t) ≤ N := by exact_mod_cast p
  field_simp
  linarith only [pq]

lemma tiny_primes (R : ℕ → Finset ℕ) (S : Finset ℕ → ℕ → ℕ → ℕ → ℕ)
    (hs : ∀ T N m a, S T N m a =
      ((range N).filter fun i => ∀ q ∈ T, (m+a*i)%q ∉ R q).card)
    (P : Finset ℕ)
    (data : ∀ p ∈ P, p.Prime ∧ R p ⊆ range p ∧ (R p).card < p ∧ (R p).card ≤ 3)
    (h r C N m a : ℕ) (co : ∀ p ∈ P, Nat.Coprime p a)
    (cap : ∀ p ∈ P, p ≤ 2^h) (small : h ≤ 512)
    (c0 : 5*2^512+1 ≤ C) (size : 2^(C+h*(512+r)) ≤ N) :
    |(S P N m a:ℚ)-N * ∏ p ∈ P, (1-((R p).card:ℚ)/p)| ≤
      1/(2:ℚ)^(r+1)*N*∏ p ∈ P, (1-((R p).card:ℚ)/p) := by
  by_cases z : h=0
  · have e : P=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have b := cap _ hp
      rw [z,pow_zero] at b
      exact Nat.not_lt_of_ge b (data _ hp).1.one_lt
    rw [e,hs]
    simp
  have sub : P ⊆ Icc 1 (2^h) := fun p hp => mem_Icc.mpr ⟨(data p hp).1.pos,cap p hp⟩
  have card : P.card ≤ 2^512 := by
    have d := card_le_card sub
    rw [Nat.card_Icc,Nat.add_sub_cancel] at d
    exact d.trans (Nat.pow_le_pow_right (by decide) small)
  have bd : 5*P.card+r+1 ≤ C+h*(512+r) := by
    have := Nat.le_mul_of_pos_left (512+r) (show 0<h by omega)
    omega
  apply (crude R S hs P data N m a co).trans
  apply raw_to_relative ((Nat.pow_le_pow_right (by decide) bd).trans size)
  exact (product_range P (fun p => ((R p).card:ℚ)/p) (fun p hp =>
    density R (data _ hp).1.pos (data _ hp).2.2.1 (data _ hp).2.2.2)).1

lemma floor_size {C h k p N : ℕ} (pos : 0 < p) (le : p ≤ 2^h)
    (large : 2^(C+h*(k+1)) ≤ N) : 2^(C+h*k) ≤ N/p := by
  apply (Nat.le_div_iff_mul_le pos).mpr
  exact (Nat.mul_le_mul_left _ le).trans (by
    rw [← pow_add,show C+h*k+h=C+h*(k+1) by ring];exact large)

lemma divide_cost {C h r N p : ℕ} (h0 : 0 < h) (pos : 0 < p) (le : p ≤ 2^h)
    (size : 2^(C+h*(512+r)) ≤ N) :
    (1:ℚ) ≤ 1/2^(r+1)*((N:ℚ)/p) := by
  have e : 2^(r+1) ≤ N/p := by
    rw [show 512+r=511+r+1 by omega] at size
    refine le_trans (b:=2^(C+h*(511+r))) ?_ (floor_size pos le size)
    exact Nat.pow_le_pow_right (by decide) (by
      have := Nat.le_mul_of_pos_left (511+r) h0
      omega)
  have big : (2:ℚ)^(r+1) ≤ (N:ℚ)/p := le_trans (by exact_mod_cast e : (2:ℚ)^(r+1) ≤ ↑(N/p)) (floor_gap N p pos).1
  exact le_trans (by rw [one_div, inv_mul_cancel₀ (by positivity)] : (1:ℚ) ≤ 1/2^(r+1)*2^(r+1))
    (mul_le_mul_of_nonneg_left big (by positivity))




lemma acc {r : ℕ} : 0 ≤ (1:ℚ)/2^(r+1) ∧ (1:ℚ)/2^(r+1) ≤ 1/2 := by
  refine ⟨by positivity,one_div_le_one_div_of_le (by norm_num) ?_⟩
  rw [pow_succ]
  linarith only [one_le_pow₀ (n:=r) (by norm_num : (1:ℚ) ≤ 2)]

lemma twice (r : ℕ) : (1:ℚ)/2^(r+1) = 2*(1/2^(r+1+1)) := by
  rw [pow_succ (2:ℚ) (r+1)]
  field_simp

lemma insertion (R : ℕ → Finset ℕ) (S : Finset ℕ → ℕ → ℕ → ℕ → ℕ)
    (hs : ∀ T N m a, S T N m a =
      ((range N).filter fun i => ∀ q ∈ T, (m+a*i)%q ∉ R q).card)
    (p : ℕ) (hp : 0 < p) (T : Finset ℕ) (N m a : ℕ)
    (sub : R p ⊆ range p) (hpa : Nat.Coprime p a) (fresh : p ∉ T)
    (W E : ℚ) (v0 : 0 ≤ ∏ q ∈ T,(1-((R q).card:ℚ)/q))
    (vw : ∏ q ∈ T,(1-((R q).card:ℚ)/q) ≤ W)
    (e0 : 0 ≤ E) (e : E ≤ 1/2) (big : 1 ≤ E*((N:ℚ)/p))
    (lo : ∀ u, ((N/p:ℕ):ℚ)*(∏ q ∈ T,(1-((R q).card:ℚ)/q)) -
      2*E*((N/p:ℕ):ℚ)*W ≤ (S T (N/p) u (a*p):ℚ))
    (hi : ∀ u, (S T (N/p+1) u (a*p):ℚ) ≤
      (((N/p:ℕ):ℚ)+1)*(∏ q ∈ T,(1-((R q).card:ℚ)/q)) +
      3*E*(((N/p:ℕ):ℚ)+1)*W) :
    |((S (insert p T) N m a:ℚ)-N * ∏ q ∈ insert p T,(1-((R q).card:ℚ)/q)) -
        ((S T N m a:ℚ)-N * ∏ q ∈ T,(1-((R q).card:ℚ)/q))| ≤
        (6*E*N*W) * (((R p).card:ℚ)/p) := by
  have b := floor_gap N p hp
  have c := upper_rounding b.1 b.2 v0 vw e0 e big
  rw [prod_insert fresh]
  have h := loss_bound R S hs p hp T N m a sub hpa _ _ (fun u => c.1.trans (lo u))
    (fun u => (hi u).trans c.2)
  exact h.trans_eq (by ring)

lemma sift_mono (R : ℕ → Finset ℕ) (S : Finset ℕ → ℕ → ℕ → ℕ → ℕ)
    (hs : ∀ T N m a, S T N m a =
      ((range N).filter fun i => ∀ q ∈ T, (m+a*i)%q ∉ R q).card)
    (A T : Finset ℕ) (sub : A ⊆ T) (N m a : ℕ) :
    S T N m a ≤ S A N m a := by
  rw [hs,hs]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨mem,ok⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem,fun q hq => ok q (sub hq)⟩

lemma renewed {x y V W E : ℚ} (e0 : 0 ≤ E) (y0 : 0 ≤ y) (v0 : 0 ≤ V) (vw : V ≤ W)
    (h : |x - y*V| ≤ 2*E*y*V) :
    y*V-2*E*y*W ≤ x ∧ x ≤ y*V+3*E*y*W := by
  obtain ⟨l,u⟩ := abs_le.mp h
  have e := mul_nonneg e0 y0
  have w := mul_le_mul_of_nonneg_left vw e
  have p := mul_nonneg e (v0.trans vw)
  constructor <;> linarith only [l,u,w,p]


/-
A short induction on the dyadic scale and the number of primes. At most
three residues per prime may be removed. The smaller primes have an
improved error budget. The thin top block is processed one prime at a
time. At the endpoint of the induction the upper bound follows by
discarding all other top-block restrictions.
-/


theorem fundamental (R : ℕ → Finset ℕ) (S : Finset ℕ → ℕ → ℕ → ℕ → ℕ)
    (hs : ∀ T N m a, S T N m a =
      ((range N).filter fun i => ∀ q ∈ T, (m+a*i)%q ∉ R q).card)
    (C : ℕ) (c0 : 5*2^512+1 ≤ C)
    (t : ℕ) : ∀ (P : Finset ℕ) (h r N m a : ℕ),
    h + P.card < t →
    (∀ p ∈ P, p.Prime ∧ R p ⊆ range p ∧ (R p).card < p ∧ (R p).card ≤ 3) →
    (∀ p ∈ P, Nat.Coprime p a) →
    (∀ p ∈ P, p ≤ 2^h) → 2^(C+h*(512+r)) ≤ N →
    |(S P N m a:ℚ)-N * ∏ p ∈ P,(1-((R p).card:ℚ)/p)| ≤
      1/(2:ℚ)^(r+1)*N*∏ p ∈ P,(1-((R p).card:ℚ)/p) := by
  induction t with
  | zero => intro P h r N m a b;omega
  | succ t ih =>
    intro P h r N m a ht data co cap size
    by_cases small : h ≤ 512
    · exact tiny_primes R S hs P data h r C N m a co cap small c0 size
    let c := h-(h/512+1)
    have cpos : 0 < c := by unfold c;omega
    have ch : c < h := by unfold c;omega
    have thin : 192*(h-c) ≤ c := by unfold c;omega
    have shrink : (513+r)*c ≤ (512+r)*h := by
      have g : 513*c ≤ 512*h := by unfold c;omega
      nlinarith only [g,Nat.mul_le_mul_left r ch.le]
    have shrink0 : c*512 ≤ h*511 := by unfold c;omega
    let A := P.filter fun q => q ≤ 2^c
    let V := fun T : Finset ℕ => ∏ q ∈ T, (1-((R q).card:ℚ)/q)
    have sub : A ⊆ P := filter_subset _ _
    have bd (q : ℕ) (mem : q ∈ A) := (mem_filter.mp mem).2
    have da (q : ℕ) (mem : q ∈ A) := data q (sub mem)
    have ha : c+A.card < t := by have := card_le_card sub;omega
    have nonneg : 0 < V A := product_positive R da
    apply glue_errors R P A sub S data N m a _ (by positivity)
    · apply small_mass R _ h c cpos ch.le thin
      intro p hp
      obtain ⟨mem,notmem⟩ := mem_sdiff.mp hp
      exact ⟨(data p mem).1,(data p mem).2.2.2,lt_of_not_ge
        (fun e => notmem (mem_filter.mpr ⟨mem,e⟩)),cap p mem⟩
    · have red : 2^(C+c*(512+(r+1))) ≤ N := by
        apply le_trans _ size
        apply Nat.pow_le_pow_right (by decide)
        rw [show 512+(r+1)=513+r by omega,Nat.mul_comm c,Nat.mul_comm h]
        exact Nat.add_le_add_left shrink _
      have main := ih A c (r+1) N m a ha da (fun q mem => co _ (sub mem)) bd red
      rw [show (1:ℚ)/2^(r+1)/2=1/2^(r+1+1) by linarith only [twice r]]
      exact main
    · intro p hp T at' tp fresh
      have mem := (mem_sdiff.mp hp).1
      have pr := (data _ mem).1
      have csize : h+T.card < t := by
        have lt := card_lt_card (show T ⊂ P from ⟨tp,fun rev => fresh (rev mem)⟩)
        omega
      have dt (q : ℕ) (hq : q ∈ T) := data q (tp hq)
      have good (q : ℕ) (hq : q ∈ T) : Nat.Coprime q (a*p) := by
        have ne : q ≠ p := by intro e;exact fresh (e ▸ hq)
        exact (co q (tp hq)).mul_right ((Nat.coprime_primes (dt q hq).1 pr).mpr ne)
      have v0 : 0 < V T := product_positive R dt
      have vw : V T ≤ V A := prod_dec R at' dt
      have pc := divide_cost (by omega : 0<h) pr.pos (cap _ mem) size
      have eps := acc (r:=r)
      let E := (1:ℚ)/2^(r+1)
      have inner (u : ℕ) (Y : ℕ) (hy : N/p ≤ Y) :
          (Y:ℚ)*V T - 2*E*Y*V A ≤ (S T Y u (a*p):ℚ) ∧
          (S T Y u (a*p):ℚ) ≤ (Y:ℚ)*V T + 3*E*Y*V A := by
        by_cases boundary : r=0
        · have length : 2^(C+c*(512+0)) ≤ Y := by
            apply le_trans _ hy
            rw [boundary] at size
            have down := floor_size (C:=C) (h:=h) (k:=511) pr.pos (cap _ mem) size
            exact le_trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left shrink0 _)) down
          have low := ih A c 0 Y u (a*p) ha da (fun q hq => good q (at' hq)) bd length
          have mono : (S T Y u (a*p):ℚ) ≤ S A Y u (a*p) := by
            exact_mod_cast sift_mono R S hs A T at' Y u (a*p)
          have val : E = 1/2 := by unfold E;rw [boundary];norm_num
          rw [val]
          have up : (S A Y u (a*p):ℚ)-Y*V A ≤ 1/2*Y*V A := (abs_le.mp low).2
          have lt := mul_le_mul_of_nonneg_left vw (Nat.cast_nonneg (α:=ℚ) Y)
          have z := mul_nonneg (Nat.cast_nonneg (α:=ℚ) Y) v0.le
          constructor <;> linarith only [mono,up,lt,z,Nat.cast_nonneg (α:=ℚ) (S T Y u (a*p))]
        · have len : 2^(C+h*(512+(r-1))) ≤ Y := by
            rw [show 512+r=512+(r-1)+1 by omega] at size
            exact (floor_size pr.pos (cap _ mem) size).trans hy
          have old := ih T h (r-1) Y u (a*p) csize dt good (fun q e => cap q (tp e)) len
          have identity : (1:ℚ)/2^(r-1+1)=2*E := by
            unfold E
            rw [Nat.sub_add_cancel (by omega : 1 ≤ r),pow_succ (2:ℚ) r]
            field_simp
          rw [identity] at old
          exact renewed eps.1 (Nat.cast_nonneg _) v0.le vw old
      apply insertion R S hs p pr.pos T N m a (data _ mem).2.1 (co p mem) fresh
        (V A) E v0.le vw eps.1 eps.2 pc (fun u => (inner u _ le_rfl).1)
      intro u
      have hi := (inner u (N/p+1) (Nat.le_succ _)).2
      rw [Nat.cast_add,Nat.cast_one] at hi
      exact hi


/-
An elementary upper estimate for the reciprocal product over squarefree
divisors. Weight each prime by its binary length. The primorial bound
controls its first moment on each dyadic shell. A positive proportion
of the reciprocal mass then lies below a fixed power of the cutoff.
-/



lemma grade_shell (P : Finset ℕ) (h : ℕ)
    (data : ∀ p ∈ P, p.Prime ∧ 2^h < p ∧ p ≤ 2^(h+1)) :
    ∑ p ∈ P, ((Nat.log 2 p+1:ℕ):ℚ)/p ≤ 12 := by
  have b := large_primes P (2^(h+1)) h
    (fun p hp => ⟨(data p hp).1,(data p hp).2.2,(data p hp).2.1⟩)
  have bd : P.card * (h+2) ≤ 12*2^h := by
    by_cases z : h=0
    · have sub : P ⊆ range 3 := by
        intro p hp
        have := (data _ hp).2.2
        rw [z] at this
        exact mem_range.mpr (by omega)
      have := Finset.card_le_card sub
      rw [card_range] at this
      subst h
      omega
    · rw [pow_succ] at b
      have := Nat.mul_le_mul_right P.card (show h+2 ≤ 3*h by omega)
      nlinarith only [this,b]
  have z : (0:ℚ)<2^h := by positivity
  calc
    _ ≤ ∑ _p ∈ P, ((h+2:ℕ):ℚ)/2^h := by
      apply sum_le_sum
      intro p hp
      obtain ⟨pr,lo,hi⟩ := data p hp
      have log : Nat.log 2 p ≤ h+1 :=
        (Nat.log_mono_right hi).trans_eq (Nat.log_pow (by decide : 1<(2:ℕ)) _)
      exact div_le_div₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ log) z (by exact_mod_cast lo.le)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc]
      exact (div_le_iff₀ z).mpr (by exact_mod_cast bd)

lemma grade_sum (P : Finset ℕ) (h : ℕ)
    (data : ∀ p ∈ P, p.Prime ∧ p ≤ 2^h) :
    ∑ p ∈ P, ((Nat.log 2 p+1:ℕ):ℚ)/p ≤ 12*(h:ℚ) := by
  induction h generalizing P with
  | zero =>
    have e : P=∅ := eq_empty_iff_forall_notMem.mpr fun p hp =>
      (Nat.not_lt_of_ge (data _ hp).2) (data _ hp).1.one_lt
    simp [e]
  | succ h ih =>
    have a := ih (P.filter fun p => p ≤ 2^h) (by
      intro p hp
      obtain ⟨mem,s⟩ := mem_filter.mp hp
      exact ⟨(data p mem).1,s⟩)
    have b := grade_shell (P.filter fun p => ¬p ≤ 2^h) h (by
      intro p hp
      obtain ⟨mem,s⟩ := mem_filter.mp hp
      exact ⟨(data p mem).1,lt_of_not_ge s,(data p mem).2⟩)
    rw [← Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ 2^h)]
    push_cast at a b ⊢
    linarith only [a,b]

lemma moment (P : Finset ℕ) (w : ℕ → ℕ) :
    (∑ T ∈ P.powerset, (∑ t ∈ T, (w t:ℚ))*(∏ p ∈ T,(1:ℚ)/p)) ≤
    (∑ p ∈ P, (w p:ℚ)/p)*(∏ p ∈ P, (1+(1:ℚ)/p)) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P fresh ih =>
    let W := ∑ T ∈ P.powerset, (∑ t ∈ T, (w t:ℚ))*(∏ q ∈ T,(1:ℚ)/q)
    let L := ∑ q ∈ P, (w q:ℚ)/q
    let V := ∏ q ∈ P, (1+(1:ℚ)/q)
    let x := (1:ℚ)/p
    have e : (∑ T ∈ P.powerset, (∑ t ∈ insert p T,(w t:ℚ))*(∏ q ∈ insert p T,(1:ℚ)/q))
        = (w p:ℚ)*x*V + x*W := by
      unfold V W
      rw [prod_one_add,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
      apply Finset.sum_congr rfl
      intro T hT
      have nt : p ∉ T := fun mem => fresh ((mem_powerset.mp hT) mem)
      rw [sum_insert nt,prod_insert nt]
      unfold x
      ring
    rw [sum_powerset_insert fresh,e,sum_insert fresh,prod_insert fresh]
    have z : (w p:ℚ)/p = w p*x := by unfold x;ring
    rw [z]
    change W + (w p*x*V+x*W) ≤ ((w p:ℚ)*x+L)*((1+x)*V)
    have hx : 0 ≤ x := by unfold x;positivity
    have v0 : 0 ≤ V := by unfold V;exact prod_nonneg (fun _ _ => by positivity)
    change W ≤ L*V at ih
    linarith only [ih,mul_le_mul_of_nonneg_left ih hx,
      show 0 ≤ (w p:ℚ)*x*x*V from by positivity]

/-- Dyadic harmonic bounds, also used in my proof for Erdos 711(i), PR 281307. -/
lemma harmonic_pow (k : ℕ) :
    ((k:ℚ)+1)/2 ≤ ∑ t ∈ Icc (1:ℕ) (2^k), (1:ℚ)/t ∧
    (∑ t ∈ Icc (1:ℕ) (2^k), (1:ℚ)/t) ≤ k+1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    let N := 2^k
    have pos : 0 < N := by unfold N;positivity
    have p : 0 < (N : ℚ) := by exact_mod_cast pos
    have eq : Icc (1:ℕ) (2^(k+1)) = Icc 1 N ∪ Ioc N (N+N) := by
      rw [pow_succ]
      change Icc 1 (N*2) = _
      ext i
      simp only [mem_union,mem_Icc,mem_Ioc]
      omega
    have disj : Disjoint (Icc 1 N) (Ioc N (N+N)) := by
      rw [disjoint_left]
      exact fun _ a b => (not_lt_of_ge (mem_Icc.mp a).2) (mem_Ioc.mp b).1
    have low : 1/2 ≤ ∑ t ∈ Ioc N (N+N), (1:ℚ)/t := by
      calc
        (1:ℚ)/2 = ∑ _t ∈ Ioc N (N+N), (1:ℚ)/(N+N) := by
          rw [sum_const,Nat.card_Ioc,Nat.add_sub_cancel_left,nsmul_eq_mul]
          field_simp
          ring
        _ ≤ _ := by
          apply sum_le_sum
          intro t ht
          obtain ⟨le,lt⟩ := mem_Ioc.mp ht
          exact one_div_le_one_div_of_le (by exact_mod_cast (pos.trans le)) (by exact_mod_cast lt)
    have high : (∑ t ∈ Ioc N (N+N), (1:ℚ)/t) ≤ 1 := by
      calc
        _ ≤ ∑ _t ∈ Ioc N (N+N), (1:ℚ)/N := by
          apply sum_le_sum
          intro t ht
          exact one_div_le_one_div_of_le p (by exact_mod_cast (mem_Ioc.mp ht).1.le)
        _ = _ := by
          rw [sum_const,Nat.card_Ioc,Nat.add_sub_cancel_left,nsmul_eq_mul]
          field_simp
    rw [eq,sum_union disj]
    unfold N at *
    push_cast
    constructor <;> linarith





lemma squarefree_mass (P : Finset ℕ) (h : ℕ)
    (data : ∀ p ∈ P, p.Prime ∧ p ≤ 2^h) :
    ∏ q ∈ P, (1+(1:ℚ)/q) ≤ 50*((h:ℚ)+1) := by
  let V := ∏ q ∈ P, (1+(1:ℚ)/q)
  let w := fun p : ℕ => Nat.log 2 p+1
  let b := 24*(h+1)
  let small := P.powerset.filter fun T => (∑ p ∈ T,w p) ≤ b
  let large := P.powerset.filter fun T => ¬(∑ p ∈ T,w p) ≤ b
  let val := fun T : Finset ℕ => ∏ q ∈ T, (1:ℚ)/q
  let weight := fun T : Finset ℕ => (∑ t ∈ T,(w t:ℚ))*val T
  have v0 : 0 ≤ V := Finset.prod_nonneg (fun _ _ => by positivity)
  have nonneg (T) : 0 ≤ val T := Finset.prod_nonneg fun _ _ => by positivity
  have wh (T) : 0 ≤ weight T := mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (nonneg T)
  have total : ∑ T ∈ P.powerset, weight T ≤ 12*(h:ℚ)*V :=
    (moment P w).trans (mul_le_mul_of_nonneg_right (grade_sum P h data) v0)
  have tail : ∑ T ∈ large, val T ≤ V/2 := by
    have z : (0:ℚ)<b := by unfold b;positivity
    apply le_of_mul_le_mul_left _ z
    calc
      _ = ∑ T ∈ large, (b:ℚ)*val T := Finset.mul_sum _ _ _
      _ ≤ ∑ T ∈ large, weight T := by
        apply Finset.sum_le_sum
        intro T hT
        have low := Nat.le_of_not_ge (mem_filter.mp hT).2
        apply mul_le_mul_of_nonneg_right _ (nonneg T)
        exact_mod_cast low
      _ ≤ ∑ T ∈ P.powerset, weight T :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun T _ _ => wh T)
      _ ≤ 12*(h:ℚ)*V := total
      _ ≤ (b:ℚ)*(V/2) := by unfold b;push_cast;linarith
  let f := fun T : Finset ℕ => ∏ p ∈ T,p
  have primes (T) (hT : T ∈ small) (p : ℕ) (hp : p ∈ T) : p.Prime :=
    (data p (mem_powerset.mp (mem_filter.mp hT).1 hp)).1
  have inj : Set.InjOn f ↑small := by
    intro T ht U hu eq
    calc
      T = (f T).primeFactors := (Nat.primeFactors_prod (primes T ht)).symm
      _ = (f U).primeFactors := by rw [eq]
      _ = U := Nat.primeFactors_prod (primes U hu)
  have sub : small.image f ⊆ Icc (1:ℕ) (2^b) := by
    intro x hx
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hx
    apply mem_Icc.mpr
    refine ⟨Finset.prod_pos (fun p hp => (primes T ht p hp).pos),?_⟩
    calc
      _ ≤ ∏ p ∈ T,2^(w p) := Finset.prod_le_prod'
        fun p _ => (Nat.lt_pow_succ_log_self (by decide : 1<(2:ℕ)) p).le
      _ = 2^(∑ p ∈ T,w p) := by rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (mem_filter.mp ht).2
  have main : ∑ T ∈ small,val T ≤ (b:ℚ)+1 := by
    calc
      _ = ∑ d ∈ small.image f,(1:ℚ)/d := by
        rw [sum_image inj]
        apply sum_congr rfl
        intro T _
        simp [val, f]
      _ ≤ ∑ d ∈ Icc (1:ℕ) (2^b),(1:ℚ)/d :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
      _ ≤ _ := (harmonic_pow b).2
  have e : (∑ T ∈ small,val T) + ∑ T ∈ large,val T = V :=
    (Finset.sum_filter_add_sum_filter_not P.powerset _ val).trans (Finset.prod_one_add P).symm
  change V ≤ _
  unfold b at main
  push_cast at main
  linarith only [e,main,tail,Nat.cast_nonneg (α:=ℚ) h]




lemma correction {f : ℕ → ℚ} (spec : ∀ i, f i =
    if i < 4 then 1/4 else (1-3/(i:ℚ))*(1+1/(i:ℚ))^3) (i : ℕ) :
    0 ≤ f i ∧ f i ≤ 1 := by
  rw [spec]
  split
  · norm_num
  · rename_i h
    have le : (4:ℚ) ≤ i := by exact_mod_cast le_of_not_gt h
    have a : (0:ℚ) ≤ 1 / i := by positivity
    have b : (3:ℚ) / i ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    refine ⟨mul_nonneg (sub_nonneg.mpr b) (by positivity),?_⟩
    rw [show (3:ℚ)/i = 3*(1/i) by ring]
    linarith only [sq_nonneg ((1:ℚ)/i),pow_nonneg a 3,pow_nonneg a 4]

lemma telescoping {f : ℕ → ℚ} (spec : ∀ i, f i =
    if i < 4 then 1/4 else (1-3/(i:ℚ))*(1+1/(i:ℚ))^3) (z : ℕ) (hz : 3 ≤ z) :
    (∏ i ∈ Icc 2 z, f i) =
      (3:ℚ)/512 * ((z:ℚ)+1)^3 / (z*((z:ℚ)-1)*((z:ℚ)-2)) := by
  induction z, hz using Nat.le_induction with
  | base =>
    rw [show Icc 2 3 = ({2,3} : Finset ℕ) by decide]
    norm_num [spec]
  | succ z hz ih =>
    have e : Icc 2 (z+1) = insert (z+1) (Icc 2 z) := by
      ext i
      simp only [mem_Icc,mem_insert]
      omega
    rw [e,prod_insert (by simp),ih,spec,if_neg (by omega)]
    push_cast
    have le : (3:ℚ) ≤ z := by exact_mod_cast hz
    have a : (0:ℚ)<z := by linarith
    have b : (0:ℚ)<z-1 := by linarith
    have c : (0:ℚ)<z-2 := by linarith
    have w : (0:ℚ)<z+1 := by positivity
    rw [show (z:ℚ)+1-1=z by ring,show (z:ℚ)+1-2=z-1 by ring]
    field_simp
    ring

lemma product_floor (P : Finset ℕ) (R : ℕ → Finset ℕ) (z : ℕ)
    (data : ∀ p ∈ P, p.Prime ∧ (R p).card < p ∧ (R p).card ≤ 3 ∧ p ≤ z) :
    (1:ℚ)/256 ≤ (∏ p ∈ P, (1-((R p).card:ℚ)/p)) *
      (∏ p ∈ P, (1+(1:ℚ)/p))^3 := by
  let f := fun i : ℕ => if i < 4 then (1:ℚ)/4 else (1-3/(i:ℚ))*(1+1/(i:ℚ))^3
  let Z := max z 3
  have sub : P ⊆ Icc 2 Z := by
    intro p hp
    obtain ⟨pr,_,_,le⟩ := data p hp
    exact mem_Icc.mpr ⟨pr.two_le,le.trans (le_max_left _ _)⟩
  have hz : (3:ℚ) ≤ Z := by exact_mod_cast (le_max_right z 3)
  have a : (0:ℚ)<Z := by linarith
  have b : (0:ℚ)<Z-1 := by linarith
  have c : (0:ℚ)<Z-2 := by linarith
  have le : (Z:ℚ)*(Z-1:ℚ)*(Z-2:ℚ) ≤ ((Z:ℚ)+1)^3 := by
    rw [pow_succ,sq]
    gcongr <;> linarith
  have hf := correction (f:=f) (fun _ => rfl)
  calc
    _ ≤ ∏ i ∈ Icc 2 Z, f i := by
      rw [telescoping (fun _ => rfl) _ (le_max_right _ _)]
      apply (le_div_iff₀ (mul_pos (mul_pos a b) c)).mpr
      linarith only [le,pow_nonneg (show (0:ℚ)≤Z+1 by positivity) 3]
    _ ≤ ∏ i ∈ P, f i := Finset.prod_le_prod_of_subset_of_le_one sub (fun i _ => (hf i).1)
        (fun i _ _ => (hf i).2)
    _ ≤ _ := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      apply prod_le_prod (fun p _ => (hf p).1)
      intro p hp
      obtain ⟨pr,lt,few,_⟩ := data p hp
      have u : (0:ℚ)<p := by exact_mod_cast pr.pos
      unfold f
      split
      · have d := (density R pr.pos lt few).1
        exact le_trans d (le_mul_of_one_le_right (by linarith)
          (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))
      · apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact sub_le_sub_left (div_le_div_of_nonneg_right (by exact_mod_cast few) u.le) _

/-- Uniform cubic logarithmic lower bound for the product of the
proportions remaining after at most three forbidden residues per prime. -/
theorem density_floor (P : Finset ℕ) (h : ℕ) (R : ℕ → Finset ℕ)
    (data : ∀ p ∈ P, p.Prime ∧ (R p).card < p ∧ (R p).card ≤ 3 ∧ p ≤ 2^h) :
    (1:ℚ) ≤ (32000000*((h:ℚ)+1)^3) * ∏ p ∈ P, (1-((R p).card:ℚ)/p) := by
  have bd := squarefree_mass P h (fun p hp => ⟨(data p hp).1,(data p hp).2.2.2⟩)
  have raw := product_floor P R _ data
  have pos : 0 ≤ ∏ p ∈ P, (1-((R p).card:ℚ)/p) := by
    refine prod_nonneg ?_
    intro p hp
    obtain ⟨pr,lt,few,_⟩ := data p hp
    exact le_trans (by norm_num) (density R pr.pos lt few).1
  have v0 : 0 ≤ ∏ p ∈ P, (1+(1:ℚ)/p) := prod_nonneg (fun _ _ => by positivity)
  have inc := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v0 bd 3) pos
  linarith only [raw,inc]




/-- At each odd prime the three forbidden linear congruences have at
most one root each. At 3 two roots coincide and at 2 only zero is bad. -/
lemma admissible {n : ℕ} (odd : Odd n) {p : ℕ} (hp : p.Prime) :
    let R := (range p).filter fun t =>
      t=0 ∨ (2*t)%p=n%p ∨ (4*t)%p=(3*n)%p
    R.card < p ∧ R.card ≤ 3 := by
  intro R
  rw [Nat.odd_iff] at odd
  by_cases two : p=2
  · have sub : R ⊆ {0} := by
      intro t ht
      obtain ⟨le,h⟩ := mem_filter.mp ht
      rw [mem_singleton]
      rw [two] at h
      omega
    have d := card_le_card sub
    rw [card_singleton] at d
    omega
  have cop : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr fun h =>
    two ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  let A := (range p).filter fun t => (2*t)%p=n%p
  let B := (range p).filter fun t => (4*t)%p=(3*n)%p
  have single (a c : ℕ) (co : p.Coprime a) :
      ((range p).filter fun t => (a*t)%p=c%p).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨mi,ei⟩ := mem_filter.mp hi
    obtain ⟨mj,ej⟩ := mem_filter.mp hj
    exact (Nat.ModEq.cancel_left_of_coprime co (ei.trans ej.symm)).eq_of_lt_of_lt
      (mem_range.mp mi) (mem_range.mp mj)
  have a : A.card ≤ 1 := single 2 n cop
  by_cases three : p=3
  · have sub : R ⊆ insert 0 A := by
      intro t ht
      obtain ⟨mem,h⟩ := mem_filter.mp ht
      rcases h with z|u|v
      · exact mem_insert.mpr (Or.inl z)
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem,u⟩)
      · rw [three] at v
        have := mem_range.mp mem
        exact mem_insert.mpr (Or.inl (by omega))
    have d := (card_le_card sub).trans (Finset.card_insert_le _ _)
    omega
  have b : B.card ≤ 1 := single 4 (3*n) (cop.pow_right 2)
  have sub : R ⊆ insert 0 (A ∪ B) := by
    intro t ht
    obtain ⟨mem,h⟩ := mem_filter.mp ht
    rcases h with z|u|v
    · exact mem_insert.mpr (Or.inl z)
    · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨mem,u⟩))
    · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨mem,v⟩))
  have d := (card_le_card sub).trans (Finset.card_insert_le _ _)
  have e := Finset.card_union_le A B
  have := hp.two_le
  omega

lemma many_avoiding (R : ℕ → Finset ℕ) (P : Finset ℕ)
    (h C N m : ℕ) (c0 : 5*2^512+1 ≤ C) (size : 2^(C+h*512) ≤ N)
    (data : ∀ p ∈ P, p.Prime ∧ R p ⊆ range p ∧
      (R p).card < p ∧ (R p).card ≤ 3 ∧ p ≤ 2^h) :
    N ≤ 64000000*(h+1)^3*((range N).filter fun i => ∀ p ∈ P, (m+i)%p ∉ R p).card := by
  let S := fun (T : Finset ℕ) (n b a : ℕ) =>
    ((range n).filter fun i => ∀ q ∈ T, (b+a*i)%q ∉ R q).card
  let V := ∏ p ∈ P,(1-((R p).card:ℚ)/p)
  have raw := fundamental R S (fun _ _ _ _ => rfl) C c0 (h+P.card+1) P h 0 N m 1
    (by omega)
    (fun p hp => ⟨(data p hp).1,(data p hp).2.1,(data p hp).2.2.1,(data p hp).2.2.2.1⟩)
    (fun _ _ => Nat.coprime_one_right _) (fun _ hp => (data _ hp).2.2.2.2) size
  have floor : (1:ℚ) ≤ (32000000*((h:ℚ)+1)^3)*V :=
    density_floor P h R (fun p hp => ⟨(data p hp).1,(data p hp).2.2⟩)
  have lower : (N:ℚ)*V ≤ 2*S P N m 1 := by
    have e : -((1:ℚ)/2*N*V) ≤ (S P N m 1:ℚ)-N*V := (abs_le.mp raw).1
    linarith only [e]
  have result : (N:ℚ) ≤ 64000000*((h:ℚ)+1)^3*(S P N m 1) := by
    have a := mul_le_mul_of_nonneg_left floor (Nat.cast_nonneg (α:=ℚ) N)
    have b := mul_le_mul_of_nonneg_left lower
      (show (0:ℚ) ≤ 32000000*((h:ℚ)+1)^3 by positivity)
    linarith only [a,b]
  have d : N ≤ 64000000*(h+1)^3*S P N m 1 := by exact_mod_cast result
  simpa only [S,one_mul] using d

theorem rough_supply {n : ℕ} (odd : Odd n) (h C : ℕ)
    (c0 : 5*2^512+1 ≤ C) (size : 2^(C+h*512) ≤ n/8) :
    n/8 ≤ 64000000*(h+1)^3*
      ((Ioc (n/8) (2*(n/8))).filter fun q =>
        ∀ p : ℕ, p.Prime → p ≤ 2^h →
          ¬p ∣ q ∧ ¬p ∣ (n-2*q) ∧ ¬p ∣ (3*n-4*q)).card := by
  let P := (range (2^h+1)).filter Nat.Prime
  let R := fun p => (range p).filter fun t =>
    t=0 ∨ (2*t)%p=n%p ∨ (4*t)%p=(3*n)%p
  have data (p : ℕ) (hp : p ∈ P) : p.Prime ∧ R p ⊆ range p ∧
      (R p).card < p ∧ (R p).card ≤ 3 ∧ p ≤ 2^h := by
    obtain ⟨le,pr⟩ := mem_filter.mp hp
    obtain ⟨lt,few⟩ := admissible odd pr
    exact ⟨pr,filter_subset _ _,lt,few,Nat.le_of_lt_succ (mem_range.mp le)⟩
  let m := n/8+1
  apply (many_avoiding R P h C (n/8) m c0 size data).trans
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card_of_injOn (fun i => m+i)
  · intro i hi
    obtain ⟨mem,hit⟩ := mem_filter.mp hi
    have lt := mem_range.mp mem
    have top : m+i ≤ 2*(n/8) := by unfold m;omega
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by change n/8 < m+i;unfold m;omega,top⟩,?_⟩
    intro p hp le
    have ban := hit p (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le le),hp⟩)
    have zero := Nat.mod_lt (m+i) hp.pos
    refine ⟨fun d => ?_,fun d => ?_,fun d => ?_⟩
    · exact ban (mem_filter.mpr ⟨mem_range.mpr zero,Or.inl (Nat.mod_eq_zero_of_dvd d)⟩)
    · have e := (Nat.modEq_iff_dvd' (show 2*(m+i) ≤ n by omega)).mpr d
      exact ban (mem_filter.mpr ⟨mem_range.mpr zero,Or.inr (Or.inl
        ((Nat.mul_mod_mod _ _ _).trans e))⟩)
    · have e := (Nat.modEq_iff_dvd' (show 4*(m+i) ≤ 3*n by omega)).mpr d
      exact ban (mem_filter.mpr ⟨mem_range.mpr zero,Or.inr (Or.inr
        ((Nat.mul_mod_mod _ _ _).trans e))⟩)
  · intro i _ j _ e
    exact Nat.add_left_cancel e




lemma product_lower (z : ℕ) (l : List ℕ) (h : ∀ a ∈ l, z ≤ a) : z^l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons,List.prod_cons,pow_succ,Nat.mul_comm _ z]
    exact Nat.mul_le_mul (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

lemma few_factors {w h : ℕ} (size : w < 2^(513*h)) (pos : 0 < w)
    (rough : ∀ p : ℕ, p.Prime → p ≤ 2^h → ¬ p ∣ w) :
    w.primeFactorsList.length ≤ 512 := by
  have b := product_lower (2^h) (w.primeFactorsList) (by
    intro p hp
    exact le_of_not_gt (fun e => rough p (Nat.prime_of_mem_primeFactorsList hp) e.le
      (Nat.dvd_of_mem_primeFactorsList hp)))
  rw [Nat.prod_primeFactorsList pos.ne'] at b
  by_contra! hbad
  rw [Nat.mul_comm 513 h,pow_mul] at size
  exact Nat.not_lt_of_ge ((Nat.pow_le_pow_right (by positivity : 0< (2^h:ℕ))
    (show 513 ≤ w.primeFactorsList.length by omega)).trans b) size

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- At every n of the indicated size one can choose a cutoff simultaneously
small enough for the sieve and large enough to control factor counts. -/
theorem choose_height (C n : ℕ)
    (size : 8*2^(C+(C+520)*512) ≤ n) :
    ∃ h : ℕ, 2^(C+h*512) ≤ n/8 ∧ 3*n < 2^(513*h) ∧
      400*(h+1) ≤ Nat.log 2 n ∧ n ≤ 9*(n/8) := by
  let k := Nat.log 2 (n/8)
  have low : 2^(C+(C+520)*512) ≤ n/8 :=
    (Nat.le_div_iff_mul_le (by decide : 0<8)).mpr (by rwa [Nat.mul_comm])
  have e : C+(C+520)*512 ≤ k := Nat.le_log_of_pow_le (by decide) low
  let h := (k-C)/512
  have lowk : C ≤ k := by omega
  have le : h*512 ≤ k-C := Nat.div_mul_le_self _ _
  have lt : k-C < (h+1)*512 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 512)).mp (Nat.lt_succ_self h)
  have scale : C+h*512 ≤ k := by omega
  have high : k+6 ≤ 513*h := by omega
  have len : 3*n < 2^(513*h) := by
    have d : n/8 < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) high)
    rw [show k+6=k+1+5 by omega,pow_add]
    omega
  have pos := (Nat.two_pow_pos _).trans_le low
  have cmp : 400*(h+1) ≤ k := by omega
  have small := Nat.pow_log_le_self 2 pos.ne'
  refine ⟨h,(Nat.pow_le_pow_right (by decide) scale).trans small,len,
    cmp.trans (Nat.log_mono_right (Nat.div_le_self _ _)),?_⟩
  have lg : 2^4 ≤ n/8 := (Nat.pow_le_pow_right (by decide) (by omega)).trans low
  omega

lemma supply_count {n h C : ℕ} (odd : Odd n)
    (c0 : 5*2^512+1 ≤ C) (size : 2^(C+h*512) ≤ n/8)
    (log : 400*(h+1) ≤ Nat.log 2 n) (le : n ≤ 9*(n/8)) :
    n ≤ 9*(Nat.log 2 n)^3*
      ((Ioc (n/8) (2*(n/8))).filter fun q =>
        ∀ p : ℕ, p.Prime → p ≤ 2^h →
          ¬p ∣ q ∧ ¬p ∣ (n-2*q) ∧ ¬p ∣ (3*n-4*q)).card := by
  have b := rough_supply odd h C c0 size
  have cube := Nat.pow_le_pow_left log 3
  rw [mul_pow] at cube
  rw [Nat.mul_assoc]
  exact le.trans (Nat.mul_le_mul_left 9 (b.trans (Nat.mul_le_mul_right _ cube)))

lemma almost_from (C : ℕ) (c0 : 5*2^512+1 ≤ C) :
    ∃ N : ℕ, ∀ n ≥ N, Odd n →
      n ≤ 9*(Nat.log 2 n)^3*
        ((Ioc (n/8) (2*(n/8))).filter fun q =>
          q.primeFactorsList.length ≤ 512 ∧
          (n-2*q).primeFactorsList.length ≤ 512 ∧
          (3*n-4*q).primeFactorsList.length ≤ 512).card := by
  refine ⟨8*2^(C+(C+520)*512),?_⟩
  intro n hn odd
  obtain ⟨h,small,high,log,bound⟩ := choose_height C n hn
  apply (supply_count odd c0 small log bound).trans
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro q hq
  obtain ⟨mem,all⟩ := mem_filter.mp hq
  obtain ⟨lo,hi⟩ := mem_Ioc.mp mem
  refine mem_filter.mpr ⟨mem,?_,?_,?_⟩
  · exact few_factors (h:=h) (by omega) (by omega) (fun p hp le => (all p hp le).1)
  · exact few_factors (h:=h) (by omega) (by omega) (fun p hp le => (all p hp le).2.1)
  · exact few_factors (h:=h) (by omega) (by omega) (fun p hp le => (all p hp le).2.2)

theorem almost_primes :
    ∃ N : ℕ, ∀ n ≥ N, Odd n →
      n ≤ 9*(Nat.log 2 n)^3*
        ((Ioc (n/8) (2*(n/8))).filter fun q =>
          q.primeFactorsList.length ≤ 512 ∧
          (n-2*q).primeFactorsList.length ≤ 512 ∧
          (3*n-4*q).primeFactorsList.length ≤ 512).card := by
  exact almost_from _ le_rfl




/-- A repunit in base 2^d, with all exponents multiples of d. -/
lemma comb_step (d t : ℕ) (pos : 0 < d) :
    (2^(d*(t+1))-1)/(2^d-1) =
      2^d*((2^(d*t)-1)/(2^d-1))+1 := by
  let b := 2^d
  have b1 : 1 < b := Nat.one_lt_two_pow pos.ne'
  have e (k : ℕ) : (b^k-1)/(b-1)*(b-1) = b^k-1 := by
    apply Nat.div_mul_cancel
    exact Nat.sub_one_dvd_pow_sub_one b k
  rw [pow_mul,pow_mul]
  change (b^(t+1)-1)/(b-1)=b*((b^t-1)/(b-1))+1
  apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < b-1)
  rw [e,add_mul,mul_assoc,e,one_mul,pow_succ]
  have bt : 1 ≤ b^t := Nat.one_le_pow _ _ (by omega)
  rw [Nat.mul_sub_left_distrib,mul_one,Nat.mul_comm b (b^t)]
  have := Nat.mul_le_mul_right b bt
  rw [one_mul] at this
  omega

lemma comb_bit {d k i : ℕ} (pos : 0 < d) (lt : i < k) :
    Nat.testBit ((2^(d*k)-1)/(2^d-1)) (d*i) = true := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [comb_step d k pos]
    have h := Nat.one_lt_two_pow pos.ne'
    rw [Nat.testBit_two_pow_mul_add _ h]
    cases i with
    | zero => simp [pos]
    | succ i =>
      have e : d*(i+1) ≥ d := by rw [Nat.mul_succ];omega
      rw [if_neg (not_lt_of_ge e),Nat.mul_succ,Nat.add_sub_cancel]
      exact ih (by omega)

lemma sieve_sound (s B : ℕ) (pos : 0 < s) (bad : ℕ → ℕ)
    (start : bad 0 = 1 ||| (1 <<< s))
    (step : ∀ k, let d := s*(k+2)
                 bad (k+1) = bad k ||| (((2^(d*(B/d+1))-1)/(2^d-1)) <<< (2*d)))
    (k x : ℕ) (cap : s*x ≤ B) :
    (x=0 ∨ x=1 ∨ (¬x.Prime ∧ x.minFac ≤ k+1)) →
    (bad k).testBit (s*x) = true := by
  induction k with
  | zero =>
    intro h
    rw [start,Nat.testBit_or,Nat.testBit_shiftLeft]
    rcases h with z|z|⟨np,e⟩
    · simp [z]
    · simp [z]
    · by_cases eq : x=1
      · simp [eq]
      have := (Nat.minFac_prime eq).two_le
      omega
  | succ k ih =>
    intro h
    rw [step,Nat.testBit_or,Bool.or_eq_true]
    by_cases small : x=0 ∨ x=1 ∨ (¬ x.Prime ∧ x.minFac ≤ k+1)
    · exact Or.inl (ih small)
    right
    have ne0 : x ≠ 0 := fun e => small (.inl e)
    have ne1 : x ≠ 1 := fun e => small (.inr (.inl e))
    have np : ¬ x.Prime := by tauto
    have fac : x.minFac = k+2 := by
      have l : ¬ x.minFac ≤ k+1 := fun t => small (.inr (.inr ⟨np,t⟩))
      have u := (h.resolve_left ne0).resolve_left ne1
      omega
    obtain ⟨v,e⟩ := Nat.minFac_dvd x
    rw [fac] at e
    have v2 : 2 ≤ v := by
      have sq := Nat.minFac_sq_le_self (Nat.pos_of_ne_zero ne0) np
      rw [fac,e,pow_two] at sq
      exact (show 2 ≤ k+2 by omega).trans
        (Nat.le_of_mul_le_mul_left sq (by omega))
    let d := s*(k+2)
    have d0 : 0<d := by unfold d;positivity
    have eq : s*x = d*v := by unfold d; rw [e,mul_assoc]
    have enough : 2*d ≤ s*x := by rw [eq,mul_comm 2];exact Nat.mul_le_mul_left _ v2
    have le : v ≤ B/d := (Nat.le_div_iff_mul_le d0).mpr (by rwa [Nat.mul_comm,← eq])
    rw [Nat.testBit_shiftLeft,decide_eq_true enough,Bool.true_and]
    rw [show s*x - 2*d = d*(v-2) by rw [eq,Nat.mul_sub,Nat.mul_comm 2]]
    exact comb_bit d0 (by omega : v-2 < B/d+1)




lemma mask_prime {s B : ℕ} (ub : B ≤ 3011000) (pos : 0 < s) (bad : ℕ → ℕ)
    (start : bad 0 = 1 ||| (1 <<< s))
    (step : ∀ k, let d := s*(k+2)
                 bad (k+1) = bad k ||| (((2^(d*(B/d+1))-1)/(2^d-1)) <<< (2*d)))
    (x : ℕ) (hit : ((2^B-1) &&& ((2^B-1) ^^^ bad 1739)).testBit (s*x) = true) :
    x.Prime := by
  rw [Nat.testBit_and,Bool.and_eq_true] at hit
  obtain ⟨le,miss⟩ := hit
  rw [Nat.testBit_xor,le] at miss
  rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at le
  have cap : x < B := (Nat.le_mul_of_pos_left x pos).trans_lt le
  by_contra np
  have badbit := sieve_sound s B pos bad start step 1739 x le.le (by
    rcases Nat.eq_zero_or_pos x with z|xp
    · exact Or.inl z
    refine Or.inr (Or.inr ⟨np,?_⟩)
    have sq := Nat.minFac_sq_le_self xp np
    by_contra! h
    have e := Nat.pow_le_pow_left (show 1741 ≤ x.minFac by omega) 2
    omega)
  rw [badbit] at miss
  contradiction

lemma bit_union (i : ℕ) (qs : List ℕ) (trial : ℕ → ℕ)
    (h : Nat.testBit (List.foldr (fun q mask => Nat.lor (trial q) mask) 0 qs) i = true) :
    ∃ q, Nat.testBit (trial q) i = true := by
  induction qs with
  | nil => simp at h
  | cons a t ih =>
    change ((trial a) ||| List.foldr (fun q mask => Nat.lor (trial q) mask) 0 t).testBit i = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    exact h.elim (fun h => ⟨a,h⟩) ih

lemma extract_prime_pair (p t : ℕ) (hp : ∀ x, Nat.testBit p x = true → Nat.Prime x)
    (ht : ∀ x, Nat.testBit t (3*x) = true → Nat.Prime x)
    (n q : ℕ)
    (hit : Nat.testBit
      (if (Nat.mod (Nat.shiftRight p q) 2 == 1) then
        Nat.land (Nat.shiftLeft t (Nat.mul 6 q))
          (Nat.lor (Nat.shiftLeft p (Nat.mul 4 q)) (Nat.shiftRight t (Nat.mul 6 q)))
       else 0) (3*n) = true) :
    ∃ x y : ℕ, Nat.Prime x ∧ Nat.Prime y ∧ n=x+2*y ∧
      (Nat.Prime (n+2*x) ∨ Nat.Prime (n+2*y)) := by
  split at hit
  swap
  · simp at hit
  rename_i e
  have qp : q.Prime := by
    apply hp
    rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
    change (p >>> q)%2 == 1 at e
    rw [Nat.shiftRight_eq_div_pow] at e
    exact beq_iff_eq.mp e
  change Nat.testBit ((t <<< (6*q)) &&& ((p <<< (4*q)) ||| (t >>> (6*q)))) (3*n) = true at hit
  rw [Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight,Bool.and_eq_true,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq] at hit
  obtain ⟨⟨le,a⟩,b⟩ := hit
  refine ⟨n-2*q,q,ht _ ?_,qp,by omega,?_⟩
  · rwa [show 3*(n-2*q)=3*n-6*q by omega]
  · rcases b with b|b
    · left
      apply hp
      rw [Bool.and_eq_true] at b
      have := b.2
      rwa [show n+2*(n-2*q)=3*n-4*q by omega]
    · right
      apply ht
      rwa [show 3*(n+2*q)=6*q+3*n by omega]

lemma need_bit (n : ℕ) (hn : 151 < n) (top : n ≤ 1000000) (odd : Odd n) :
    Nat.testBit (((2^(6*499924)-1)/(2^6-1)) <<< 459) (3*n) = true := by
  rw [Nat.odd_iff] at odd
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨by omega,?_⟩
  rw [show 3*n-459=6*((n-153)/2) by omega]
  exact comb_bit (by decide) (by omega)

lemma finite_implication (comb : ℕ → ℕ → ℕ) (bad : ℕ → ℕ → ℕ) (prime : ℕ → ℕ)
    (trial : ℕ → ℕ) (qs : List ℕ)
    (eq : ∀ d k, comb d k = (2^(d*k)-1)/(2^d-1))
    (start : ∀ s, bad s 0 = 1 ||| (1 <<< s))
    (step : ∀ s k, let d := s*(k+2)
                   bad s (k+1) = bad s k ||| (comb d (3011000/d+1) <<< (2*d)))
    (unmark : ∀ s, prime s=(2^3011000-1) &&& ((2^3011000-1) ^^^ bad s 1739))
    (test : ∀ q, trial q =
      if (Nat.mod (Nat.shiftRight (prime 1) q) 2 == 1) then
        Nat.land (Nat.shiftLeft (prime 3) (Nat.mul 6 q))
          (Nat.lor (Nat.shiftLeft (prime 1) (Nat.mul 4 q)) (Nat.shiftRight (prime 3) (Nat.mul 6 q)))
       else 0)
    (checked : let need := (comb 6 499924) <<< 459
               Nat.land (List.foldr (fun q mask => Nat.lor (trial q) mask) 0 qs) need = need)
    (n : ℕ) (hn : 151 < n) (top : n ≤ 1000000) (odd : Odd n) :
    ∃ x y : ℕ, Nat.Prime x ∧ Nat.Prime y ∧ n=x+2*y ∧
      (Nat.Prime (n+2*x) ∨ Nat.Prime (n+2*y)) := by
  have mk (s x : ℕ) (pos : 0 < s) (hx : Nat.testBit (prime s) (s*x) = true) : x.Prime := by
    rw [unmark] at hx
    apply mask_prime (B:=3011000) le_rfl pos (bad s) (start s) _ x hx
    intro k
    simpa only [eq] using step s k
  let need := (comb 6 499924) <<< 459
  let mask := List.foldr (fun q mask => Nat.lor (trial q) mask) 0 qs
  have used : Nat.testBit need (3*n) = true := by
    unfold need
    rw [eq]
    exact need_bit n hn top odd
  have both : Nat.testBit (mask &&& need) (3*n) = true := by
    change mask &&& need = need at checked
    rwa [checked]
  rw [Nat.testBit_and,Bool.and_eq_true] at both
  obtain ⟨q,hq⟩ := bit_union (3*n) qs trial both.1
  rw [test] at hq
  exact extract_prime_pair (prime 1) (prime 3)
    (fun x e => mk 1 x (by decide) (by simpa only [one_mul] using e))
    (fun x e => mk 3 x (by decide) e) n q hq



lemma left_one (k : ℕ) : Nat.shiftLeft 1 k = 2^k := by
  change 1 <<< k = _
  rw [Nat.shiftLeft_eq,one_mul]

lemma mask_eq (B v : ℕ) :
    let M := Nat.sub (Nat.shiftLeft 1 B) 1
    Nat.land M (Nat.xor M v) = (2^B-1) &&& ((2^B-1) ^^^ v) := by
  rw [left_one]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem million (n : ℕ) (hn : 151 < n) (top : n ≤ 1000000) (odd : Odd n) :
    ∃ x y : ℕ, Nat.Prime x ∧ Nat.Prime y ∧ n=x+2*y ∧
      (Nat.Prime (n+2*x) ∨ Nat.Prime (n+2*y)) := by
  let qs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2861, 2879, 2887, 2903, 2909, 2917, 2927, 2969, 2971, 2999, 3001, 3019, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3163, 3167, 3169, 3181, 3191, 3203, 3209, 3229, 3251, 3253, 3259, 3271, 3301, 3307, 3313, 3319, 3323, 3331, 3361, 3371, 3373, 3407, 3449, 3461, 3469, 3511, 3517, 3527, 3529, 3541, 3557, 3559, 3571, 3583, 3617, 3701, 3709, 3719, 3821, 3847, 3853, 3889, 3919, 3929, 4001, 4013, 4021, 4027, 4051, 4079, 4111, 4127, 4201, 4243, 4259, 4271, 4337, 4349, 4391, 4759, 5059, 5261, 5297]
  let comb := fun d k => Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul d k)) 1) (Nat.sub (Nat.shiftLeft 1 d) 1)
  let bad := fun s : ℕ => Nat.rec (motive:=fun _ => ℕ)
    (Nat.lor 1 (Nat.shiftLeft 1 s))
    (fun k old =>
      let d := Nat.mul s (Nat.add k 2)
      Nat.lor old (Nat.shiftLeft (comb d (Nat.add (Nat.div 3011000 d) 1)) (Nat.mul 2 d)))
  let capMask := Nat.sub (Nat.shiftLeft 1 3011000) 1
  let prime := fun s => Nat.land capMask (Nat.xor capMask (bad s 1739))
  let p := prime 1
  let t := prime 3
  let trial := fun q =>
    if (Nat.mod (Nat.shiftRight p q) 2 == 1) then
      Nat.land (Nat.shiftLeft t (Nat.mul 6 q))
        (Nat.lor (Nat.shiftLeft p (Nat.mul 4 q)) (Nat.shiftRight t (Nat.mul 6 q)))
    else 0
  have eq (d k : ℕ) : comb d k = (2^(d*k)-1)/(2^d-1) := by
    unfold comb
    rw [left_one,left_one]
    rfl
  refine finite_implication comb bad prime trial qs eq (fun _ => rfl) (fun _ _ => rfl)
    (fun s => mask_eq 3011000 (bad s 1739)) (fun _ => rfl) ?_ n hn top odd
  · unfold trial p t prime capMask bad comb qs
    decide +kernel


/- Sifting to the cutoff p^7 ≤ (3n)^3 leaves at most two prime
factors in each form. A candidate of the wrong parity is semiprime. -/


lemma prime_or_two {n x : ℕ} (gt : 1 < x) (le : x ≤ 3*n)
    (rough : ∀ p : ℕ, p.Prime → p^7 ≤ (3*n)^3 → ¬p ∣ x)
    (np : ¬ x.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ x=a*b := by
  let p := x.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨b,e⟩ := Nat.minFac_dvd x
  change x=p*b at e
  have b2 : 1 < b := by
    by_contra! h
    rcases (show b=0 ∨ b=1 by omega) with z|z
    · simp [z] at e;omega
    · apply np
      rw [e,z,mul_one]
      exact hp
  refine ⟨p,b,hp,?_,e⟩
  by_contra bad
  have ub := Nat.minFac_sq_le_self (show 0<b by omega) bad
  have lb : p ≤ b.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : b≠1)).two_le
      ((Nat.minFac_dvd b).trans (show b ∣ x by rw [e];exact dvd_mul_left _ _))
  have small : p^3 ≤ 3*n := by
    apply le_trans _ le
    rw [e,show p^3=p*p^2 by ring]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left lb _).trans ub)
  have size : p^7 ≤ (3*n)^3 := calc
    _ ≤ p^9 := Nat.pow_le_pow_right hp.pos (by decide)
    _ = (p^3)^3 := pow_mul p 3 3
    _ ≤ _ := Nat.pow_le_pow_left small 3
  exact rough p hp size (Nat.minFac_dvd _)

lemma uniform_count {n h C : ℕ} (odd : Odd n)
    (c0 : 5*2^512+1 ≤ C) (hh : h = (Nat.log 2 (n/8)-C)/512) :
    n/8 ≤ 64000000*(h+1)^3*
      ((Ioc (n/8) (2*(n/8))).filter fun q =>
        ∀ p : ℕ, p.Prime → p ≤ 2^h →
          ¬p ∣ q ∧ ¬p ∣ (n-2*q) ∧ ¬p ∣ (3*n-4*q)).card := by
  by_cases z : h=0
  · have eq : ((Ioc (n/8) (2*(n/8))).filter fun q =>
        ∀ p : ℕ, p.Prime → p ≤ 2^h →
          ¬p ∣ q ∧ ¬p ∣ (n-2*q) ∧ ¬p ∣ (3*n-4*q)) = Ioc (n/8) (2*(n/8)) := by
      apply Finset.filter_true_of_mem
      intro q _ p hp small
      rw [z,pow_zero] at small
      exact False.elim (Nat.not_lt_of_ge small hp.one_lt)
    rw [eq,Nat.card_Ioc,show 2*(n/8)-n/8=n/8 by omega]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have l : C ≤ Nat.log 2 (n/8) := by omega
  have e : C+h*512 ≤ Nat.log 2 (n/8) := by
    have d := Nat.div_mul_le_self (Nat.log 2 (n/8)-C) 512
    rw [hh]
    omega
  have pos : n/8 ≠ 0 := by
    intro h0
    rw [h0,show Nat.log 2 0 = 0 by decide] at l
    omega
  exact rough_supply odd h C c0 ((Nat.le_log_iff_pow_le (by decide) pos).mp e)

lemma incidence_count (T : Finset ℕ) (g a b c : ℕ → Prop) [DecidablePred g]
    (cover : ∀ q ∈ T, ¬g q → a q ∨ b q ∨ c q)
    (cap : 16*((T.filter a).card + (T.filter b).card + (T.filter c).card) ≤ 15*T.card) :
    T.card ≤ 16*(T.filter g).card := by
  classical
  have sub : (T.filter fun q => ¬g q) ⊆ (T.filter a ∪ T.filter b) ∪ T.filter c := by
    intro q hq
    obtain ⟨mem,ng⟩ := mem_filter.mp hq
    rcases cover _ mem ng with h|h|h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem,h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem,h⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,h⟩)
  have p := Finset.card_filter_add_card_filter_not (s:=T) g
  have a1 := card_le_card sub
  have a2 := Finset.card_union_le (T.filter a ∪ T.filter b) (T.filter c)
  have a3 := Finset.card_union_le (T.filter a) (T.filter b)
  omega




/-- Relative survival from the proven sieve to the depth p^7 ≤ (3n)^3.
The shallow cutoff is one until the explicit error estimate becomes useful. -/
def H1 : Prop := by
  classical
  exact ∀ n : ℕ, 1000000 < n → Odd n →
    let h := (Nat.log 2 (n/8)-(5*2^512+1))/512
    let I := Ioc (n/8) (2*(n/8))
    let S := I.filter fun q => ∀ p : ℕ, p.Prime → p ≤ 2^h →
      ¬p ∣ q ∧ ¬p ∣ (n-2*q) ∧ ¬p ∣ (3*n-4*q)
    let T := I.filter fun q => ∀ p : ℕ, p.Prime → p^7 ≤ (3*n)^3 →
      ¬p ∣ q ∧ ¬p ∣ (n-2*q) ∧ ¬p ∣ (3*n-4*q)
    (h+1)^3*S.card ≤ 64*(Nat.log 2 n)^3*T.card

/-- Total semiprime incidence on the deeper set. Multiplicity across
the three positions is intentional. This allows T to be empty. -/
def H2 : Prop := by
  classical
  exact ∀ n : ℕ, 1000000 < n → Odd n →
    let I := Ioc (n/8) (2*(n/8))
    let T := I.filter fun q => ∀ p : ℕ, p.Prime → p^7 ≤ (3*n)^3 →
      ¬p ∣ q ∧ ¬p ∣ (n-2*q) ∧ ¬p ∣ (3*n-4*q)
    let two := fun x : ℕ => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ x=a*b
    16*((T.filter two).card+(T.filter fun q => two (n-2*q)).card+
      (T.filter fun q => two (3*n-4*q)).card) ≤ 15*T.card

theorem many_triples (bridge : H1) (pairs : H2) {n : ℕ} (big : 1000000 < n) (odd : Odd n) :
    n ≤ 589824000000*(Nat.log 2 n)^3*
      ((Ioc (n/8) (2*(n/8))).filter fun q =>
        q.Prime ∧ (n-2*q).Prime ∧ (3*n-4*q).Prime).card := by
  classical
  let C := 5*2^512+1
  let h := (Nat.log 2 (n/8)-C)/512
  let I := Ioc (n/8) (2*(n/8))
  let S := I.filter fun q => ∀ p : ℕ, p.Prime → p ≤ 2^h →
      ¬p ∣ q ∧ ¬p ∣ (n-2*q) ∧ ¬p ∣ (3*n-4*q)
  let T := I.filter fun q => ∀ p : ℕ, p.Prime → p^7 ≤ (3*n)^3 →
      ¬p ∣ q ∧ ¬p ∣ (n-2*q) ∧ ¬p ∣ (3*n-4*q)
  let two := fun x : ℕ => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ x=a*b
  let g := fun q : ℕ => q.Prime ∧ (n-2*q).Prime ∧ (3*n-4*q).Prime
  have supply : n/8 ≤ 64000000*(h+1)^3*S.card :=
    uniform_count (h:=h) (C:=C) odd le_rfl rfl
  have mid : (h+1)^3*S.card ≤ 64*(Nat.log 2 n)^3*T.card := bridge n big odd
  have dvd : T.card ≤ 16*(T.filter g).card := by
    apply incidence_count T g two (fun q => two (n-2*q)) (fun q => two (3*n-4*q))
      _ (pairs n big odd)
    intro q hq ng
    obtain ⟨mem,all⟩ := mem_filter.mp hq
    obtain ⟨lo,hi⟩ := mem_Ioc.mp mem
    by_cases q1 : q.Prime
    swap
    · exact Or.inl (prime_or_two (n:=n) (by omega) (by omega) (fun p hp le =>
        (all p hp le).1) q1)
    by_cases q2 : (n-2*q).Prime
    swap
    · exact Or.inr (Or.inl (prime_or_two (n:=n) (by omega) (by omega) (fun p hp le =>
        (all p hp le).2.1) q2))
    exact Or.inr (Or.inr (prime_or_two (n:=n) (by omega) (by omega) (fun p hp le =>
      (all p hp le).2.2) (fun q3 => ng ⟨q1,q2,q3⟩)))
  have incl : T.filter g ⊆ I.filter g :=
    Finset.filter_subset_filter _ (filter_subset _ _)
  have last : T.card ≤ 16*(I.filter g).card :=
    dvd.trans (Nat.mul_le_mul_left _ (card_le_card incl))
  have start : n ≤ 9*(n/8) := by omega
  calc
    _ ≤ 9*(64000000*(h+1)^3*S.card) := start.trans (Nat.mul_le_mul_left 9 supply)
    _ = (9*64000000)*((h+1)^3*S.card) := by ring
    _ ≤ (9*64000000)*(64*(Nat.log 2 n)^3*T.card) := Nat.mul_le_mul_left _ mid
    _ ≤ (9*64000000)*(64*(Nat.log 2 n)^3*(16*(I.filter g).card)) := by gcongr
    _ = _ := by ring

theorem result (bridge : H1) (pairs : H2) (n : ℕ) (hn : 151 < n) (odd : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n=p+2*q ∧
      ((n+2*p).Prime ∨ (n+2*q).Prime) := by
  by_cases small : n ≤ 1000000
  · exact million n hn small odd
  have h := many_triples bridge pairs (lt_of_not_ge small) odd
  obtain ⟨q,hq⟩ := Finset.card_pos.mp
    (Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le (by omega : 0<n) h))
  obtain ⟨mem,q1,q2,q3⟩ := mem_filter.mp hq
  obtain ⟨lo,hi⟩ := mem_Ioc.mp mem
  exact ⟨n-2*q,q,q2,q1,by omega,Or.inl (by rwa [show n+2*(n-2*q)=3*n-4*q by omega])⟩


theorem main : H1 → H2 → OMA.R_oeis_a046927_R1.H2 := by
  intro h1 h2 n hn odd all
  obtain ⟨p,q,hp,hq,e,h⟩ := result h1 h2 n hn odd
  obtain ⟨a,b⟩ := all p q hp hq e
  exact h.elim a b

end OMA.R_oeis_a046927_R1_H2_R2
