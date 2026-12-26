import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin

/-! Four original frontier states suffice for the prime-383 child. TheBarLab
provided the registered recurrence, W43 and W36 developed the search, and W114
encoded the exact price rows. The 102 local states below use explicit proper factors
to certify every disallowed composite. The retained states preserve fuel,
multiplicity of three, scale and the full set of prime factors. -/

open Finset
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1

/-- The exact level-39 witness at 751. -/
def H1 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 39 751 0 9007199254740992 {13,43,127,151,383,487,751} ∧
  (∀ b c D X, ¬W 0 b c D X) ∧ ∀ l b c D X, W (l+1) b c D X →
  let K := 3^(c+1)*(∏f∈X,f)
  2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
   1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=v k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
   W l y (c-j.val) (D*2^k.val) (insert y (X \ U))

/-- The exact level-39 witness at 1531. -/
def H2 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 39 1531 0 2251799813685248 {13,43,47,127,151,487,1531} ∧
  (∀ b c D X, ¬W 0 b c D X) ∧ ∀ l b c D X, W (l+1) b c D X →
  let K := 3^(c+1)*(∏f∈X,f)
  2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
   1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=v k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
   W l y (c-j.val) (D*2^k.val) (insert y (X \ U))

/-- The exact level-39 witness at 1117. -/
def H3 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 39 1117 0 2251799813685248 {61,127,151,383,751,1117} ∧
  (∀ b c D X, ¬W 0 b c D X) ∧ ∀ l b c D X, W (l+1) b c D X →
  let K := 3^(c+1)*(∏f∈X,f)
  2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
   1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=v k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
   W l y (c-j.val) (D*2^k.val) (insert y (X \ U))

/-- The exact level-39 witness at 1531. -/
def H4 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 39 1531 0 4503599627370496 {13,43,61,127,151,751,1531} ∧
  (∀ b c D X, ¬W 0 b c D X) ∧ ∀ l b c D X, W (l+1) b c D X →
  let K := 3^(c+1)*(∏f∈X,f)
  2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
   1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=v k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
   W l y (c-j.val) (D*2^k.val) (insert y (X \ U))

section

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
    have fromFinite {m n : ℕ} (S : Finset (Finset ℕ))
        (P : Fin m → Fin n → Finset ℕ → Prop)
        (d : ∀ k j U, Decidable (P k j U))
        (empty : ((((Finset.univ : Finset (Fin m)).product
          (Finset.univ : Finset (Fin n))).product S).filter
            (fun t => @decide (P t.1.1 t.1.2 t.2) (d t.1.1 t.1.2 t.2) = false)).card = 0) :
        ∀ k j U, U ∈ S → P k j U := by
      intro k j U member
      haveI : Decidable (P k j U) := d k j U
      by_cases good : P k j U
      · exact good
      · have failed : @decide (P k j U) (d k j U) = false := by simp [good]
        have found : ((k,j),U) ∈ (((Finset.univ : Finset (Fin m)).product
            (Finset.univ : Finset (Fin n))).product S).filter
              (fun t => @decide (P t.1.1 t.1.2 t.2) (d t.1.1 t.1.2 t.2) = false) :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩,member⟩,failed⟩
        exact False.elim ((Nat.ne_of_gt (Finset.card_pos.mpr ⟨_,found⟩)) empty)
    let Family := ℕ → ℕ → ℕ → ℕ → Finset ℕ → Prop
    let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
    let step (W : Family) (l b c D : ℕ) (X : Finset ℕ) : Prop :=
      let K := 3^(c+1)*(∏f∈X,f)
      2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
      2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
      (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
      (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
      (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
       1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
      (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
       1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
       2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
      (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
       ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
      ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=v k j U
       1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
       W l y (c-j.val) (D*2^k.val) (insert y (X \ U))
    let valid (W : Family) : Prop :=
      (∀ b c D X, ¬W 0 b c D X) ∧ ∀ l b c D X, W (l+1) b c D X → step W l b c D X
    let has : Family := fun l b c D X => ∃ W : Family, W l b c D X ∧ valid W
    have transport {A B : Family}
        (inside : ∀ l b c D X, A l b c D X → B l b c D X)
        {l b c D : ℕ} {X : Finset ℕ} (h : step A l b c D X) : step B l b c D X := by
      rcases h with ht | ⟨z,H,e,cost,rate,he,hH,hD,hr,hc,hm,hs,hp,hb,edges⟩
      · exact Or.inl ht
      · refine Or.inr ⟨z,H,e,cost,rate,he,hH,hD,hr,hc,hm,hs,hp,hb,?_⟩
        intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hprime hx
        exact inside _ _ _ _ _ (edges k j U hU hk hlo hhi hprime hx)
    have unfoldWitness {l b c D : ℕ} {X : Finset ℕ}
        (h : has (l+1) b c D X) : step has l b c D X := by
      obtain ⟨W, hw, hclosed⟩ := h
      exact transport (fun _ _ _ _ _ ht => ⟨W, ht, hclosed⟩) (hclosed.2 l b c D X hw)
    have extend {l b c D : ℕ} {X : Finset ℕ} (row : step has l b c D X) :
        has (l+1) b c D X := by
      let W : Family := fun t p j n S =>
        (t=l+1 ∧ p=b ∧ j=c ∧ n=D ∧ S=X) ∨ has t p j n S
      have includeOld : ∀ t p j n S, has t p j n S → W t p j n S :=
        fun _ _ _ _ _ h => Or.inr h
      refine ⟨W, Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩, ?_, ?_⟩
      · intro p j n S h
        rcases h with ⟨h,_,_,_,_⟩ | ⟨Q,hq,hz,_⟩
        · omega
        · exact hz p j n S hq
      · intro t p j n S h
        rcases h with ⟨ht,rfl,rfl,rfl,rfl⟩ | h
        · obtain rfl : t=l := by omega
          exact transport includeOld row
        · exact transport includeOld (unfoldWitness h)
    let composite (ds : List ℕ) (q : ℕ) : Bool :=
      ds.any fun d => decide (1<d ∧ d<q ∧ q%d=0)
    have soundFactor {ds : List ℕ} {q : ℕ} (h : composite ds q = true) : ¬q.Prime := by
      change (ds.any fun d => decide (1<d ∧ d<q ∧ q%d=0)) = true at h
      obtain ⟨d,_,hd⟩ := List.any_eq_true.mp h
      obtain ⟨big,small,divides⟩ : 1<d ∧ d<q ∧ q%d=0 := of_decide_eq_true hd
      intro prime
      have hdq : d ∣ q := Nat.dvd_of_mod_eq_zero divides
      rcases (Nat.dvd_prime prime).1 hdq with h | h <;> omega
    have checked (l b c D : ℕ) (X : Finset ℕ) (z H e : ℕ) (cost : ℕ → ℚ)
        (rate : ℚ) (ds : List ℕ) (cs : Finset (ℕ × ℕ × ℕ × Finset ℕ))
        (scalars :
          2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/(3^(c+1)*(∏f∈X,f):ℕ))/2 ≤ 1 ∧
          2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
          (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
            ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/(3^(c+1)*(∏f∈X,f):ℕ))/2-1/(2:ℚ)^100)
        (mersenne : ∀ k : Fin e, let q := 2^k.val-1
          q < z ∨ q∈({23,137,547}:Finset ℕ) ∨ composite ds q = true)
        (special : ∀ _ : Fin 1, ∀ j : Fin (c+2), ∀ U∈X.powerset, let q := v 1 j U
          1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152≠1)
        (prices : ∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset,
          let q := v k j U
          1 ≤ k.val → z ≤ q → q ≤ H → j.val≠0 ∨ U.Nonempty →
          2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate + ∑f∈U,cost f ∨ composite ds q = true)
        (edges : ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset,
          let y := v k j U
          1 ≤ k.val → b < y → y < z → y∉({23,137,547}:Finset ℕ) →
          (y,c-j.val,D*2^k.val,insert y (X \ U)) ∈ cs ∨ composite ds y = true)
        (sub : ∀ t∈cs, has l t.1 t.2.1 t.2.2.1 t.2.2.2) :
        has (l+1) b c D X := by
      apply extend
      obtain ⟨he,hH,hD,hr,hc,hb⟩ := scalars
      refine Or.inr ⟨z,H,e,cost,rate,he,hH,hD,hr,hc,?_,?_,?_,hb,?_⟩
      · intro k
        rcases mersenne k with small | exc | bad
        · exact Or.inl small
        · exact Or.inr (Or.inr exc)
        · exact Or.inr (Or.inl (soundFactor bad))
      · intro j U hU
        dsimp only [v]
        intro hj hlo hhi eq1
        exact False.elim (special (0:Fin 1) j U hU hj hlo hhi eq1)
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi prime used
        rcases prices k j U hU hk hlo hhi used with paid | bad
        · exact paid
        · exact False.elim (soundFactor bad prime)
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi prime exc
        rcases edges k j U hU hk hlo hhi exc with member | bad
        · exact sub _ member
        · exact False.elim (soundFactor bad prime)
    change has 39 751 0 9007199254740992 {13,43,127,151,383,487,751} →
      has 39 1531 0 2251799813685248 {13,43,47,127,151,487,1531} →
      has 39 1117 0 2251799813685248 {61,127,151,383,751,1117} →
      has 39 1531 0 4503599627370496 {13,43,61,127,151,751,1531} →
      has 41 383 0 70368744177664 {13,43,47,61,127,151,383}
    intro h1 h2 h3 h4
    have n369350 : has 37 3301 0 36028797018963968 {43,47,151,1951,3061,3301} := by
      refine checked 36 3301 0 36028797018963968 {43,47,151,1951,3061,3301} 3302 14660 13
        (fun f => ((if f=43 then 48 else if f=151 then 55 else if f=3061 then 43 else 18) : ℚ)/131072) (18/131072 : ℚ)
        [3,7,47,53] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369349 : has 38 3061 0 18014398509481984 {13,43,47,127,151,1951,3061} := by
      refine checked 37 3061 0 18014398509481984 {13,43,47,127,151,1951,3061} 3302 11532 13
        (fun f => ((if f=43 then 48 else if f=151 then 55 else if f=3061 then 43 else 23) : ℚ)/131072) (23/131072 : ℚ)
        [3,5,17,47] {(3301,0,36028797018963968,{43,47,151,1951,3061,3301})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369350
    have n369348 : has 39 1951 0 9007199254740992 {13,43,47,127,151,1531,1951} := by
      refine checked 38 1951 0 9007199254740992 {13,43,47,127,151,1531,1951} 3062 8135 13
        (fun f => ((if f=13 then 40 else if f=43 then 48 else if f=127 then 40 else if f=151 then 55 else 33) : ℚ)/131072) (33/131072 : ℚ)
        [3,7,17,23,31,47] {(3061,0,18014398509481984,{13,43,47,127,151,1951,3061})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369349
    have n369347 : has 36 4831 0 73786976294838206464 {43,47,127,1663,1951,3061,4831} := by
      refine checked 35 4831 0 73786976294838206464 {43,47,127,1663,1951,3061,4831} 4832 712866 13
        (fun f => ((if f=43 then 12198 else if f=127 then 95 else if f=1951 then 4301 else if f=3061 then 10966 else if f=4831 then 6948 else 108) : ℚ)/33554432) (95/33554432 : ℚ)
        [3,5,7,11,17,43,53] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369346 : has 37 3061 0 2305843009213693952 {43,47,127,151,1663,1951,3061} := by
      refine checked 36 3061 0 2305843009213693952 {43,47,127,151,1663,1951,3061} 4832 20091 13
        (fun f => ((if f=43 then 96 else if f=1951 then 34 else if f=3061 then 86 else 27) : ℚ)/262144) (27/262144 : ℚ)
        [3,5,7,17,47,53] {(4831,0,73786976294838206464,{43,47,127,1663,1951,3061,4831})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369347
    have n369345 : has 38 1951 0 1152921504606846976 {43,47,127,151,1531,1663,1951} := by
      refine checked 37 1951 0 1152921504606846976 {43,47,127,151,1531,1663,1951} 3062 13450 13
        (fun f => ((if f=43 then 12 else if f=151 then 14 else 5) : ℚ)/32768) (5/32768 : ℚ)
        [3,5,17,23,31,37,47,53] {(3061,0,2305843009213693952,{43,47,127,151,1663,1951,3061})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369346
    have n369344 : has 39 1663 0 36028797018963968 {43,47,61,127,151,1531,1663} := by
      refine checked 38 1663 0 36028797018963968 {43,47,61,127,151,1531,1663} 1952 13124 13
        (fun f => ((if f=43 then 12 else if f=151 then 14 else if f=1531 then 22 else 5) : ℚ)/32768) (5/32768 : ℚ)
        [3,5,17,23,31,37,53] {(1951,0,1152921504606846976,{43,47,127,151,1531,1663,1951})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369345
    have n369343 : has 40 1531 0 281474976710656 {13,43,47,61,127,151,1531} := by
      refine checked 39 1531 0 281474976710656 {13,43,47,61,127,151,1531} 1952 6815 13
        (fun f => ((if f=43 then 24 else if f=151 then 28 else if f=1531 then 43 else 20) : ℚ)/65536) (20/65536 : ℚ)
        [3,5,7,17,23,31] {(1663,0,36028797018963968,{43,47,61,127,151,1531,1663}),(1951,0,9007199254740992,{13,43,47,127,151,1531,1951})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n369344
        · exact n369348
    have n369342 : has 38 1951 0 18014398509481984 {47,127,151,1117,1531,1951} := by
      refine checked 37 1951 0 18014398509481984 {47,127,151,1117,1531,1951} 1952 81118 13
        (fun f => ((if f=151 then 218 else if f=1531 then 343 else if f=1951 then 68 else 13) : ℚ)/524288) (13/524288 : ℚ)
        [3,5,7,17,23,31,47,53] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369341 : has 39 1531 0 562949953421312 {47,61,127,151,1117,1531} := by
      refine checked 38 1531 0 562949953421312 {47,61,127,151,1117,1531} 1952 11836 13
        (fun f => ((if f=151 then 55 else if f=1531 then 86 else 23) : ℚ)/131072) (23/131072 : ℚ)
        [3,5,7,17,23,31,37] {(1951,0,18014398509481984,{47,127,151,1117,1531,1951})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369342
    have n369340 : has 40 1117 0 140737488355328 {47,61,127,151,383,1117} := by
      refine checked 39 1117 0 140737488355328 {47,61,127,151,383,1117} 1532 8522 13
        (fun f => ((if f=61 then 135 else if f=151 then 55 else 31) : ℚ)/131072) (31/131072 : ℚ)
        [3,7,11,17,23,31] {(1531,0,562949953421312,{47,61,127,151,1117,1531})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369341
    have n369339 : has 36 5503 0 295147905179352825856 {383,751,1951,3301,4831,5503} := by
      refine checked 35 5503 0 295147905179352825856 {383,751,1951,3301,4831,5503} 5504 74960 13
        (fun f => ((if f=751 then 350 else if f=1951 then 135 else if f=3301 then 80 else if f=4831 then 218 else 28) : ℚ)/1048576) (28/1048576 : ℚ)
        [3,5,7,11,127] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369338 : has 37 4831 0 2305843009213693952 {43,383,751,1951,3301,4831} := by
      refine checked 36 4831 0 2305843009213693952 {43,383,751,1951,3301,4831} 5504 20309 13
        (fun f => ((if f=751 then 44 else if f=1951 then 17 else if f=4831 then 28 else 13) : ℚ)/131072) (13/131072 : ℚ)
        [3,7,11] {(5503,0,295147905179352825856,{383,751,1951,3301,4831,5503})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369339
    have n369337 : has 38 3301 0 72057594037927936 {43,151,383,751,1951,3301} := by
      refine checked 37 3301 0 72057594037927936 {43,151,383,751,1951,3301} 4832 17508 13
        (fun f => ((if f=43 then 48 else if f=751 then 44 else if f=1951 then 17 else 15) : ℚ)/131072) (15/131072 : ℚ)
        [3,7,11,47] {(4831,0,2305843009213693952,{43,383,751,1951,3301,4831})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369338
    have n369336 : has 39 1951 0 36028797018963968 {13,43,127,151,383,751,1951} := by
      refine checked 38 1951 0 36028797018963968 {13,43,127,151,383,751,1951} 3302 25254 13
        (fun f => ((if f=43 then 96 else if f=151 then 109 else if f=751 then 88 else if f=1951 then 34 else 21) : ℚ)/262144) (21/262144 : ℚ)
        [3,5,11,17,23,47,127] {(3301,0,72057594037927936,{43,151,383,751,1951,3301})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369337
    have n369335 : has 36 6007 0 1180591620717411303424 {43,127,383,1663,1951,4831,6007} := by
      refine checked 35 6007 0 1180591620717411303424 {43,127,383,1663,1951,4831,6007} 6008 58152 13
        (fun f => ((if f=1951 then 135 else if f=4831 then 218 else 37) : ℚ)/1048576) (37/1048576 : ℚ)
        [3,5,11,41,53,67,127] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369334 : has 34 8191 0 1237940039285380274899124224 {127,383,1663,1951,4831,5503,6007,8191} := by
      refine checked 33 8191 0 1237940039285380274899124224 {127,383,1663,1951,4831,5503,6007,8191} 8192 202875 17
        (fun f => ((if f=383 then 43 else if f=1951 then 269 else if f=4831 then 435 else if f=8191 then 257 else 21) : ℚ)/2097152) (21/2097152 : ℚ)
        [3,5,7,19,41,53,127] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369333 : has 35 6007 0 151115727451828646838272 {127,383,1663,1951,4831,5503,6007} := by
      refine checked 34 6007 0 151115727451828646838272 {127,383,1663,1951,4831,5503,6007} 8192 34677 17
        (fun f => ((if f=1951 then 68 else if f=4831 then 109 else 31) : ℚ)/524288) (31/524288 : ℚ)
        [3,5,7,11,41,53,127] {(8191,0,1237940039285380274899124224,{127,383,1663,1951,4831,5503,6007,8191})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369334
    have n369332 : has 36 5503 0 18889465931478580854784 {127,383,751,1663,1951,4831,5503} := by
      refine checked 35 5503 0 18889465931478580854784 {127,383,751,1663,1951,4831,5503} 6008 63441 13
        (fun f => ((if f=1951 then 68 else if f=4831 then 109 else 17) : ℚ)/524288) (17/524288 : ℚ)
        [3,5,7,11,53,127] {(6007,0,151115727451828646838272,{127,383,1663,1951,4831,5503,6007})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369333
    have n369331 : has 37 4831 0 147573952589676412928 {43,127,383,751,1663,1951,4831} := by
      refine checked 36 4831 0 147573952589676412928 {43,127,383,751,1663,1951,4831} 6008 30444 13
        (fun f => ((if f=1951 then 34 else if f=4831 then 55 else 18) : ℚ)/262144) (18/262144 : ℚ)
        [3,5,7,11,53,67,127] {(5503,0,18889465931478580854784,{127,383,751,1663,1951,4831,5503}),(6007,0,1180591620717411303424,{43,127,383,1663,1951,4831,6007})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n369332
        · exact n369335
    have n369330 : has 38 1951 0 4611686018427387904 {43,127,151,383,751,1663,1951} := by
      refine checked 37 1951 0 4611686018427387904 {43,127,151,383,751,1663,1951} 4832 138900 13
        (fun f => ((if f=43 then 763 else if f=383 then 43 else if f=751 then 699 else if f=1951 then 269 else 31) : ℚ)/2097152) (31/2097152 : ℚ)
        [3,5,7,11,13,17,23,47,53,127] {(4831,0,147573952589676412928,{43,127,383,751,1663,1951,4831})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369331
    have n369329 : has 39 1663 0 144115188075855872 {43,61,127,151,383,751,1663} := by
      refine checked 38 1663 0 144115188075855872 {43,61,127,151,383,751,1663} 1952 29107 13
        (fun f => ((if f=43 then 191 else if f=151 then 218 else if f=751 then 175 else 37) : ℚ)/524288) (37/524288 : ℚ)
        [3,5,11,17,23,37,53,127] {(1951,0,4611686018427387904,{43,127,151,383,751,1663,1951})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369330
    have n258587 : has 40 751 0 1125899906842624 {13,43,61,127,151,383,751} := by
      refine checked 39 751 0 1125899906842624 {13,43,61,127,151,383,751} 1952 16573 13
        (fun f => ((if f=43 then 191 else if f=61 then 83 else if f=151 then 218 else if f=383 then 64 else if f=751 then 175 else 159) : ℚ)/524288) (64/524288 : ℚ)
        [3,5,11,17,19,23,37] {(1117,0,2251799813685248,{61,127,151,383,751,1117}),(1531,0,4503599627370496,{13,43,61,127,151,751,1531}),(1663,0,144115188075855872,{43,61,127,151,383,751,1663}),(1951,0,36028797018963968,{13,43,127,151,383,751,1951})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl | rfl
        · exact h3
        · exact h4
        · exact n369329
        · exact n369336
    have n258586 : has 37 5503 0 4611686018427387904 {47,383,487,3301,4831,5503} := by
      refine checked 36 5503 0 4611686018427387904 {47,383,487,3301,4831,5503} 5504 35119 13
        (fun f => ((if f=487 then 34 else if f=3301 then 20 else if f=4831 then 55 else 15) : ℚ)/262144) (15/262144 : ℚ)
        [3,5,7,11,53,127] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n258585 : has 38 4831 0 36028797018963968 {43,47,383,487,3301,4831} := by
      refine checked 37 4831 0 36028797018963968 {43,47,383,487,3301,4831} 5504 19373 13
        (fun f => ((if f=487 then 17 else if f=4831 then 28 else 14) : ℚ)/131072) (14/131072 : ℚ)
        [3,7,11,53,59] {(5503,0,4611686018427387904,{47,383,487,3301,4831,5503})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n258586
    have n258584 : has 39 3301 0 1125899906842624 {43,47,151,383,487,3301} := by
      refine checked 38 3301 0 1125899906842624 {43,47,151,383,487,3301} 4832 17382 13
        (fun f => ((if f=43 then 96 else if f=487 then 34 else 31) : ℚ)/262144) (31/262144 : ℚ)
        [3,5,7,11,53] {(4831,0,36028797018963968,{43,47,383,487,3301,4831})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n258585
    have n258583 : has 35 9661 0 4835703278458516698824704 {47,127,383,487,1663,5503,8191,9661} := by
      refine checked 34 9661 0 4835703278458516698824704 {47,127,383,487,1663,5503,8191,9661} 9662 102842 17
        (fun f => ((if f=383 then 22 else if f=487 then 135 else if f=8191 then 129 else 21) : ℚ)/1048576) (21/1048576 : ℚ)
        [3,5,7,17,53,127,139] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n258582 : has 36 8191 0 2417851639229258349412352 {47,127,383,487,1663,4831,5503,8191} := by
      refine checked 35 8191 0 2417851639229258349412352 {47,127,383,487,1663,4831,5503,8191} 9662 56061 17
        (fun f => ((if f=487 then 68 else if f=8191 then 65 else 19) : ℚ)/524288) (19/524288 : ℚ)
        [3,5,7,17,53,127] {(9661,0,4835703278458516698824704,{47,127,383,487,1663,5503,8191,9661})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n258583
    have n258581 : has 37 5503 0 295147905179352825856 {47,127,383,487,1663,4831,5503} := by
      refine checked 36 5503 0 295147905179352825856 {47,127,383,487,1663,4831,5503} 8192 40171 17
        (fun f => ((if f=487 then 68 else if f=4831 then 109 else 27) : ℚ)/524288) (27/524288 : ℚ)
        [3,5,7,11,53,127] {(8191,0,2417851639229258349412352,{47,127,383,487,1663,4831,5503,8191})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n258582
    have n258580 : has 38 4831 0 2305843009213693952 {43,47,127,383,487,1663,4831} := by
      refine checked 37 4831 0 2305843009213693952 {43,47,127,383,487,1663,4831} 5504 75451 13
        (fun f => ((if f=487 then 34 else if f=4831 then 55 else 7) : ℚ)/262144) (7/262144 : ℚ)
        [3,5,7,11,17,53,59,67,127] {(5503,0,295147905179352825856,{47,127,383,487,1663,4831,5503})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n258581
    have n258579 : has 39 1663 0 72057594037927936 {43,47,127,151,383,487,1663} := by
      refine checked 38 1663 0 72057594037927936 {43,47,127,151,383,487,1663} 4832 55587 13
        (fun f => ((if f=43 then 191 else if f=487 then 68 else 19) : ℚ)/524288) (19/524288 : ℚ)
        [3,5,7,11,17,23,31,53,127] {(4831,0,2305843009213693952,{43,47,127,383,487,1663,4831})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n258580
    have n218711 : has 35 15583 0 18889465931478580854784 {47,127,383,1117,8191,9661,15583} := by
      refine checked 34 15583 0 18889465931478580854784 {47,127,383,1117,8191,9661,15583} 15584 190394 17
        (fun f => ((if f=383 then 43 else if f=8191 then 257 else 23) : ℚ)/2097152) (23/2097152 : ℚ)
        [3,5,7,17,31,127,139] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n218710 : has 36 9661 0 590295810358705651712 {47,127,383,487,1117,8191,9661} := by
      refine checked 35 9661 0 590295810358705651712 {47,127,383,487,1117,8191,9661} 15584 90840 17
        (fun f => ((if f=8191 then 65 else 12) : ℚ)/524288) (12/524288 : ℚ)
        [3,5,7,17,31,53,127,139] {(15583,0,18889465931478580854784,{47,127,383,1117,8191,9661,15583})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n218711
    have n218709 : has 37 8191 0 295147905179352825856 {47,127,383,487,1117,4831,8191} := by
      refine checked 36 8191 0 295147905179352825856 {47,127,383,487,1117,4831,8191} 9662 92013 17
        (fun f => ((if f=487 then 135 else if f=8191 then 129 else 23) : ℚ)/1048576) (23/1048576 : ℚ)
        [3,5,7,17,31,53,127] {(9661,0,590295810358705651712,{47,127,383,487,1117,8191,9661})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n218710
    have n218708 : has 38 4831 0 36028797018963968 {47,127,383,487,1117,4831} := by
      refine checked 37 4831 0 36028797018963968 {47,127,383,487,1117,4831} 8192 55718 17
        (fun f => ((if f=487 then 68 else if f=4831 then 109 else 19) : ℚ)/524288) (19/524288 : ℚ)
        [3,5,7,11,17,31,53,127] {(8191,0,295147905179352825856,{47,127,383,487,1117,4831,8191})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n218709
    have n218707 : has 37 48991 0 144115188075855872 {47,127,151,487,1117,48991} := by
      refine checked 36 48991 0 144115188075855872 {47,127,151,487,1117,48991} 48992 2130379 17
        (fun f => ((if f=47 then 175 else if f=151 then 457 else if f=487 then 457 else if f=1117 then 235 else 64) : ℚ)/67108864) (64/67108864 : ℚ)
        [3,5,7,11,13,17,23,29,43,349] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n218706 : has 36 131071 0 2361183241434822606848 {127,487,1117,1531,28387,131071} := by
      refine checked 35 131071 0 2361183241434822606848 {127,487,1117,1531,28387,131071} 131072 44651519 19
        (fun f => ((if f=487 then 97 else if f=1117 then 7510 else if f=1531 then 21917 else if f=131071 then 1025 else 298) : ℚ)/2147483648) (97/2147483648 : ℚ)
        [3,5,7,11,13,17,23,37] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n218705 : has 33 571903 0 77371252455336267181195264 {127,487,1531,454183,524287,571903} := by
      refine checked 32 571903 0 77371252455336267181195264 {127,487,1531,454183,524287,571903} 571904 6129496 31
        (fun f => ((if f=1531 then 22 else if f=524287 then 65 else 11) : ℚ)/33554432) (11/33554432 : ℚ)
        [3,5,7,11,17,31,37,47,89,233,977] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n218704 : has 34 524287 0 151115727451828646838272 {127,487,1117,1531,454183,524287} := by
      refine checked 33 524287 0 151115727451828646838272 {127,487,1117,1531,454183,524287} 571904 3230546 31
        (fun f => ((if f=487 then 21 else if f=1531 then 22 else if f=454183 then 21 else if f=524287 then 65 else 30) : ℚ)/33554432) (21/33554432 : ℚ)
        [3,5,7,11,13,17,31,47,233] {(571903,0,77371252455336267181195264,{127,487,1531,454183,524287,571903})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n218705
    have n218703 : has 35 454183 0 288230376151711744 {127,487,1117,1531,454183} := by
      refine checked 34 454183 0 288230376151711744 {127,487,1117,1531,454183} 524288 2176523 31
        (fun f => ((if f=1117 then 15 else 4) : ℚ)/4194304) (4/4194304 : ℚ)
        [3,5,7,11,17,31,47,233] {(524287,0,151115727451828646838272,{127,487,1117,1531,454183,524287})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n218704
    have n218702 : has 33 1048573 0 4835703278458516698824704 {127,487,1117,56773,195967,1048573} := by
      refine checked 32 1048573 0 4835703278458516698824704 {127,487,1117,56773,195967,1048573} 1048574 43398618 31
        (fun f => ((if f=127 then 474 else if f=1117 then 474 else 25) : ℚ)/536870912) (25/536870912 : ℚ)
        [3,5,7,13,31,37,47,233,1621] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n218701 : has 32 1048573 0 2475880078570760549798248448 {127,487,56773,195967,571903,1048573} := by
      refine checked 31 1048573 0 2475880078570760549798248448 {127,487,56773,195967,571903,1048573} 1048574 60821068 31
        (fun _ => (9/268435456 : ℚ)) (9/268435456 : ℚ)
        [3,5,7,13,31,37,47,89,113,233,1621] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n218700 : has 33 571903 0 1237940039285380274899124224 {127,487,56773,195967,524287,571903} := by
      refine checked 32 571903 0 1237940039285380274899124224 {127,487,56773,195967,524287,571903} 1048574 10960135 31
        (fun _ => (13/67108864 : ℚ)) (13/67108864 : ℚ)
        [3,5,7,17,31,37,47,89,233,1621] {(1048573,0,2475880078570760549798248448,{127,487,56773,195967,571903,1048573})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n218701
    have n218699 : has 34 524287 0 2417851639229258349412352 {127,487,1117,56773,195967,524287} := by
      refine checked 33 524287 0 2417851639229258349412352 {127,487,1117,56773,195967,524287} 1048574 7394308 31
        (fun f => ((if f=127 then 119 else if f=1117 then 119 else 37) : ℚ)/134217728) (37/134217728 : ℚ)
        [3,5,7,13,17,31,47,233] {(571903,0,1237940039285380274899124224,{127,487,56773,195967,524287,571903}),(1048573,0,4835703278458516698824704,{127,487,1117,56773,195967,1048573})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n218700
        · exact n218702
    have n218698 : has 33 571903 0 18889465931478580854784 {127,487,195967,454183,571903} := by
      refine checked 32 571903 0 18889465931478580854784 {127,487,195967,454183,571903} 571904 14427784 31
        (fun _ => (19/134217728 : ℚ)) (19/134217728 : ℚ)
        [3,5,7,17,31,37,47,89,233,977] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n218697 : has 32 1134871 0 154742504910672534362390528 {487,195967,454183,524287,1134871} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n218696 : has 32 1048573 0 38685626227668133590597632 {127,487,1117,195967,454183,1048573} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n218695 : has 32 571903 0 9903520314283042199192993792 {127,487,195967,454183,524287,571903} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n218694 : has 33 524287 0 19342813113834066795298816 {127,487,1117,195967,454183,524287} := by
      refine checked 32 524287 0 19342813113834066795298816 {127,487,1117,195967,454183,524287} 1134872 17654689 31
        (fun f => ((if f=524287 then 33 else 31) : ℚ)/268435456) (31/268435456 : ℚ)
        [3,5,7,11,13,17,23,31,37,47,113,233,977] {(571903,0,9903520314283042199192993792,{127,487,195967,454183,524287,571903}),(1048573,0,38685626227668133590597632,{127,487,1117,195967,454183,1048573}),(1134871,0,154742504910672534362390528,{487,195967,454183,524287,1134871})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl
        · exact n218695
        · exact n218696
        · exact n218697
    have n218693 : has 34 454183 0 36893488147419103232 {127,487,1117,195967,454183} := by
      refine checked 33 454183 0 36893488147419103232 {127,487,1117,195967,454183} 571904 8821659 31
        (fun f => ((if f=127 then 119 else if f=1117 then 119 else 31) : ℚ)/134217728) (31/134217728 : ℚ)
        [3,5,7,11,13,17,31,47,233,977] {(524287,0,19342813113834066795298816,{127,487,1117,195967,454183,524287}),(571903,0,18889465931478580854784,{127,487,195967,454183,571903})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n218694
        · exact n218698
    have n218692 : has 35 195967 0 4611686018427387904 {127,487,1117,56773,195967} := by
      refine checked 34 195967 0 4611686018427387904 {127,487,1117,56773,195967} 524288 7307783 31
        (fun f => ((if f=1117 then 235 else 19) : ℚ)/67108864) (19/67108864 : ℚ)
        [3,5,7,11,17,23,31,37,47,233] {(454183,0,36893488147419103232,{127,487,1117,195967,454183}),(524287,0,2417851639229258349412352,{127,487,1117,56773,195967,524287})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n218693
        · exact n218699
    have n218691 : has 34 1134871 0 37778931862957161709568 {487,1531,56773,131071,1134871} := by
      refine checked 33 1134871 0 37778931862957161709568 {487,1531,56773,131071,1134871} 1134872 20638007 31
        (fun f => ((if f=1531 then 172 else if f=131071 then 129 else 27) : ℚ)/268435456) (27/268435456 : ℚ)
        [3,5,7,11,31,47,233,463,569,1621] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n218690 : has 31 33554167 0 1267650600228229401496703205376 {127,487,56773,571903,3135487,33554167} := by
      refine checked 30 33554167 0 1267650600228229401496703205376 {127,487,56773,571903,3135487,33554167} 33554168 139271047 31
        (fun f => ((if f=571903 then 15 else if f=3135487 then 11 else 8) : ℚ)/536870912) (8/536870912 : ℚ)
        [3,5,7,11,13,17,31,47,233,2693] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n218689 : has 32 4194271 0 158456325028528675187087900672 {127,487,56773,571903,3135487,4194271} := by
      refine checked 31 4194271 0 158456325028528675187087900672 {127,487,56773,571903,3135487,4194271} 33554168 98714741 31
        (fun f => ((if f=571903 then 15 else 11) : ℚ)/536870912) (11/536870912 : ℚ)
        [3,5,7,13,23,31,47,89,113,233,1621] {(33554167,0,1267650600228229401496703205376,{127,487,56773,571903,3135487,33554167})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n218690
    have n218688 : has 33 3135487 0 4951760157141521099596496896 {127,487,56773,131071,571903,3135487} := by
      refine checked 32 3135487 0 4951760157141521099596496896 {127,487,56773,131071,571903,3135487} 4194272 37020759 31
        (fun _ => (15/268435456 : ℚ)) (15/268435456 : ℚ)
        [3,5,7,13,23,31,47,71,89,113,233,1621] {(4194271,0,158456325028528675187087900672,{127,487,56773,571903,3135487,4194271})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n218689
    have n218687 : has 34 571903 0 2417851639229258349412352 {127,487,1531,56773,131071,571903} := by
      refine checked 33 571903 0 2417851639229258349412352 {127,487,1531,56773,131071,571903} 3135488 71431784 31
        (fun f => ((if f=487 then 91 else if f=1531 then 91 else if f=131071 then 1025 else 61) : ℚ)/2147483648) (61/2147483648 : ℚ)
        [3,5,7,11,13,17,31,37,47,89,113,233,563,1621] {(3135487,0,4951760157141521099596496896,{127,487,56773,131071,571903,3135487})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n218688
    have n218686 : has 32 16777183 0 2535301200456458802993406410752 {127,487,1117,1531,56773,4194271,16777183} := by
      refine checked 31 16777183 0 2535301200456458802993406410752 {127,487,1117,1531,56773,4194271,16777183} 16777184 93012842 31
        (fun f => ((if f=487 then 91 else if f=1531 then 91 else if f=4194271 then 129 else 47) : ℚ)/2147483648) (47/2147483648 : ℚ)
        [3,5,7,31,233] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n218685 : has 33 4194271 0 79228162514264337593543950336 {127,487,1117,1531,56773,524287,4194271} := by
      refine checked 32 4194271 0 79228162514264337593543950336 {127,487,1117,1531,56773,524287,4194271} 16777184 58877656 31
        (fun f => ((if f=487 then 23 else if f=1531 then 23 else if f=4194271 then 33 else 19) : ℚ)/536870912) (19/536870912 : ℚ)
        [3,5,7,11,13,17,23,31,47,113,233,563,1621] {(16777183,0,2535301200456458802993406410752,{127,487,1117,1531,56773,4194271,16777183})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n218686
    have n218684 : has 31 230725471 0 5070602400912917605986812821504 {487,524287,3420253,4194271,230725471} := by
      refine checked 30 230725471 0 5070602400912917605986812821504 {487,524287,3420253,4194271,230725471} 230725472 1279610311 31
        (fun _ => (7/4294967296 : ℚ)) (7/4294967296 : ℚ)
        [3,5,7,19,233] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n218683 : has 31 33554167 0 1267650600228229401496703205376 {127,487,56773,524287,3420253,33554167} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n218682 : has 31 16777183 0 5070602400912917605986812821504 {127,487,56773,3420253,4194271,16777183} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n218681 : has 32 4194271 0 158456325028528675187087900672 {127,487,56773,524287,3420253,4194271} := by
      refine checked 31 4194271 0 158456325028528675187087900672 {127,487,56773,524287,3420253,4194271} 230725472 1025594806 31
        (fun _ => (17/8589934592 : ℚ)) (17/8589934592 : ℚ)
        [3,5,7,11,13,19,29,31,47,109,113,229,233,1621,2693] {(16777183,0,5070602400912917605986812821504,{127,487,56773,3420253,4194271,16777183}),(33554167,0,1267650600228229401496703205376,{127,487,56773,524287,3420253,33554167}),(230725471,0,5070602400912917605986812821504,{487,524287,3420253,4194271,230725471})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl
        · exact n218682
        · exact n218683
        · exact n218684
    have n218680 : has 33 3420253 0 4951760157141521099596496896 {127,487,56773,131071,524287,3420253} := by
      refine checked 32 3420253 0 4951760157141521099596496896 {127,487,56773,131071,524287,3420253} 4194272 193961163 31
        (fun f => ((if f=127 then 130 else if f=131071 then 130 else if f=524287 then 513 else 45) : ℚ)/4294967296) (45/4294967296 : ℚ)
        [3,5,7,11,13,31,47,71,113,233,1621] {(4194271,0,158456325028528675187087900672,{127,487,56773,524287,3420253,4194271})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n218681
    have n218679 : has 32 16777183 0 162259276829213363391578010288128 {127,487,1117,56773,131071,3135487,16777183} := by
      refine checked 31 16777183 0 162259276829213363391578010288128 {127,487,1117,56773,131071,3135487,16777183} 16777184 112154926 31
        (fun f => ((if f=127 then 65 else if f=131071 then 65 else if f=3135487 then 43 else 39) : ℚ)/2147483648) (39/2147483648 : ℚ)
        [3,5,7,13,31,47,233] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n218678 : has 32 4194271 0 162259276829213363391578010288128 {127,487,1117,56773,524287,3135487,4194271} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n218677 : has 33 3135487 0 5070602400912917605986812821504 {127,487,1117,56773,131071,524287,3135487} := by
      refine checked 32 3135487 0 5070602400912917605986812821504 {127,487,1117,56773,131071,524287,3135487} 16777184 70728211 31
        (fun f => ((if f=127 then 33 else if f=131071 then 33 else 31) : ℚ)/1073741824) (31/1073741824 : ℚ)
        [3,5,7,11,13,23,31,47,71,113,233,1621] {(4194271,0,162259276829213363391578010288128,{127,487,1117,56773,524287,3135487,4194271}),(16777183,0,162259276829213363391578010288128,{127,487,1117,56773,131071,3135487,16777183})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n218678
        · exact n218679
    have n218676 : has 33 1134871 0 19807040628566084398385987584 {487,1531,56773,131071,524287,1134871} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n218675 : has 33 1048573 0 4951760157141521099596496896 {127,487,1117,1531,56773,131071,1048573} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n218674 : has 33 571903 0 1267650600228229401496703205376 {127,487,1531,56773,131071,524287,571903} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n218673 : has 34 524287 0 2475880078570760549798248448 {127,487,1117,1531,56773,131071,524287} := by
      refine checked 33 524287 0 2475880078570760549798248448 {127,487,1117,1531,56773,131071,524287} 4194272 33089592 31
        (fun f => ((if f=524287 then 33 else 17) : ℚ)/268435456) (17/268435456 : ℚ)
        [3,5,7,11,13,17,23,31,37,47,71,113,233,563,1621] {(571903,0,1267650600228229401496703205376,{127,487,1531,56773,131071,524287,571903}),(1048573,0,4951760157141521099596496896,{127,487,1117,1531,56773,131071,1048573}),(1134871,0,19807040628566084398385987584,{487,1531,56773,131071,524287,1134871}),(3135487,0,5070602400912917605986812821504,{127,487,1117,56773,131071,524287,3135487}),(3420253,0,4951760157141521099596496896,{127,487,56773,131071,524287,3420253}),(4194271,0,79228162514264337593543950336,{127,487,1117,1531,56773,524287,4194271})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl
        · exact n218674
        · exact n218675
        · exact n218676
        · exact n218677
        · exact n218680
        · exact n218685
    have n218672 : has 31 461449927 0 1267650600228229401496703205376 {487,1531,4194271,146407423,461449927} := by
      refine checked 30 461449927 0 1267650600228229401496703205376 {487,1531,4194271,146407423,461449927} 461449928 5823695810 31
        (fun f => ((if f=1531 then 11 else 6) : ℚ)/17179869184) (6/17179869184 : ℚ)
        [3,5,7,11,19,31,233] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n218671 : has 32 146407423 0 158456325028528675187087900672 {127,487,1531,454183,4194271,146407423} := by
      refine checked 31 146407423 0 158456325028528675187087900672 {127,487,1531,454183,4194271,146407423} 461449928 3000321412 31
        (fun _ => (3/4294967296 : ℚ)) (3/4294967296 : ℚ)
        [3,5,7,11,13,19,23,31,61,67,233,5077] {(461449927,0,1267650600228229401496703205376,{487,1531,4194271,146407423,461449927})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n218672
    have n218670 : has 31 2147483647 0 1329227995784915872903807060280344576 {487,1117,454183,4194271,99551743,2147483647} := by
      refine checked 30 2147483647 0 1329227995784915872903807060280344576 {487,1117,454183,4194271,99551743,2147483647} 2147483648 6359182004 61
        (fun _ => (11/34359738368 : ℚ)) (11/34359738368 : ℚ)
        [3,5,7,11,23,31,127,223,431,2351,6361,9241,13367,179951] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n218669 : has 31 146407423 0 81129638414606681695789005144064 {487,454183,4194271,99551743,146407423} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n218668 : has 32 99551743 0 618970019642690137449562112 {487,1117,454183,4194271,99551743} := by
      refine checked 31 99551743 0 618970019642690137449562112 {487,1117,454183,4194271,99551743} 2147483648 4430913875 61
        (fun _ => (1/2147483648 : ℚ)) (1/2147483648 : ℚ)
        [3,5,7,11,13,19,23,29,31,127,223,229,233,431,2351,5077,6361,13367,179951] {(146407423,0,81129638414606681695789005144064,{487,454183,4194271,99551743,146407423}),(2147483647,0,1329227995784915872903807060280344576,{487,1117,454183,4194271,99551743,2147483647})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n218669
        · exact n218670
    have n218667 : has 32 69629311 0 154742504910672534362390528 {127,1531,454183,4194271,69629311} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n218666 : has 32 33554167 0 9671406556917033397649408 {127,487,1117,1531,454183,33554167} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n218665 : has 32 23859103 0 38685626227668133590597632 {127,1117,454183,4194271,23859103} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n218664 : has 33 4194271 0 1208925819614629174706176 {127,487,1117,1531,454183,4194271} := by
      refine checked 32 4194271 0 1208925819614629174706176 {127,487,1117,1531,454183,4194271} 146407424 6761311215 31
        (fun f => ((if f=487 then 41 else if f=1531 then 86 else if f=454183 then 298 else if f=4194271 then 41 else 474) : ℚ)/137438953472) (41/137438953472 : ℚ)
        [3,5,7,11,13,17,19,23,29,31,47,61,67,89,113,167,229,233,563,5077] {(23859103,0,38685626227668133590597632,{127,1117,454183,4194271,23859103}),(33554167,0,9671406556917033397649408,{127,487,1117,1531,454183,33554167}),(69629311,0,154742504910672534362390528,{127,1531,454183,4194271,69629311}),(99551743,0,618970019642690137449562112,{487,1117,454183,4194271,99551743}),(146407423,0,158456325028528675187087900672,{127,487,1531,454183,4194271,146407423})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl | rfl | rfl
        · exact n218665
        · exact n218666
        · exact n218667
        · exact n218668
        · exact n218671
    have n218663 : has 33 3420253 0 75557863725914323419136 {127,487,131071,454183,3420253} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n218662 : has 33 3135487 0 77371252455336267181195264 {127,487,1117,131071,454183,3135487} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n218661 : has 33 1134871 0 302231454903657293676544 {487,1531,131071,454183,1134871} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n218660 : has 33 571903 0 19342813113834066795298816 {127,487,1531,131071,454183,571903} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n218659 : has 33 524287 0 19807040628566084398385987584 {127,487,1117,1531,131071,454183,524287} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n218658 : has 34 454183 0 37778931862957161709568 {127,487,1117,1531,131071,454183} := by
      refine checked 33 454183 0 37778931862957161709568 {127,487,1117,1531,131071,454183} 4194272 67300538 31
        (fun f => ((if f=487 then 23 else if f=1117 then 16 else if f=1531 then 23 else if f=454183 then 16 else 17) : ℚ)/536870912) (16/536870912 : ℚ)
        [3,5,7,11,13,17,23,31,37,47,71,89,113,233,563,977] {(524287,0,19807040628566084398385987584,{127,487,1117,1531,131071,454183,524287}),(571903,0,19342813113834066795298816,{127,487,1531,131071,454183,571903}),(1134871,0,302231454903657293676544,{487,1531,131071,454183,1134871}),(3135487,0,77371252455336267181195264,{127,487,1117,131071,454183,3135487}),(3420253,0,75557863725914323419136,{127,487,131071,454183,3420253}),(4194271,0,1208925819614629174706176,{127,487,1117,1531,454183,4194271})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl
        · exact n218659
        · exact n218660
        · exact n218661
        · exact n218662
        · exact n218663
        · exact n218664
    have n218657 : has 34 195967 0 604462909807314587353088 {127,487,1117,56773,131071,195967} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n218656 : has 35 131071 0 4722366482869645213696 {127,487,1117,1531,56773,131071} := by
      refine checked 34 131071 0 4722366482869645213696 {127,487,1117,1531,56773,131071} 1134872 7152687 31
        (fun f => ((if f=1531 then 43 else if f=131071 then 33 else 19) : ℚ)/67108864) (19/67108864 : ℚ)
        [3,5,7,11,13,17,19,23,31,37,47,233] {(195967,0,604462909807314587353088,{127,487,1117,56773,131071,195967}),(454183,0,37778931862957161709568,{127,487,1117,1531,131071,454183}),(524287,0,2475880078570760549798248448,{127,487,1117,1531,56773,131071,524287}),(571903,0,2417851639229258349412352,{127,487,1531,56773,131071,571903}),(1134871,0,37778931862957161709568,{487,1531,56773,131071,1134871})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl | rfl | rfl
        · exact n218657
        · exact n218658
        · exact n218673
        · exact n218687
        · exact n218691
    have n218655 : has 36 56773 0 36028797018963968 {127,487,1117,1531,56773} := by
      refine checked 35 56773 0 36028797018963968 {127,487,1117,1531,56773} 454184 12904283 19
        (fun f => ((if f=1117 then 470 else if f=1531 then 86 else 21) : ℚ)/134217728) (21/134217728 : ℚ)
        [3,5,7,11,17,19,23,37,1621] {(131071,0,4722366482869645213696,{127,487,1117,1531,56773,131071}),(195967,0,4611686018427387904,{127,487,1117,56773,195967}),(454183,0,288230376151711744,{127,487,1117,1531,454183})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl
        · exact n218656
        · exact n218692
        · exact n218703
    have n218654 : has 34 571903 0 154742504910672534362390528 {127,487,28387,48991,524287,571903} := by
      refine checked 33 571903 0 154742504910672534362390528 {127,487,28387,48991,524287,571903} 571904 7437866 31
        (fun f => ((if f=524287 then 257 else 37) : ℚ)/134217728) (37/134217728 : ℚ)
        [3,5,7,11,17,29,31,37,47,89,233] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n218653 : has 35 524287 0 302231454903657293676544 {127,487,1117,28387,48991,524287} := by
      refine checked 34 524287 0 302231454903657293676544 {127,487,1117,28387,48991,524287} 571904 4506183 31
        (fun f => ((if f=127 then 30 else if f=1117 then 30 else if f=524287 then 65 else 15) : ℚ)/33554432) (15/33554432 : ℚ)
        [3,5,7,13,17,29,31,47,233] {(571903,0,154742504910672534362390528,{127,487,28387,48991,524287,571903})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n218654
    have n218652 : has 35 131071 0 75557863725914323419136 {127,487,1117,28387,48991,131071} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n218651 : has 35 56773 0 1152921504606846976 {127,487,1117,48991,56773} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n218650 : has 36 48991 0 576460752303423488 {127,487,1117,28387,48991} := by
      refine checked 35 48991 0 576460752303423488 {127,487,1117,28387,48991} 524288 2525716 31
        (fun f => ((if f=1117 then 59 else 14) : ℚ)/16777216) (14/16777216 : ℚ)
        [3,5,7,11,13,17,23,29,31,47,233,349] {(56773,0,1152921504606846976,{127,487,1117,48991,56773}),(131071,0,75557863725914323419136,{127,487,1117,28387,48991,131071}),(524287,0,302231454903657293676544,{127,487,1117,28387,48991,524287})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl
        · exact n218651
        · exact n218652
        · exact n218653
    have n218649 : has 37 28387 0 18014398509481984 {127,487,1117,1531,28387} := by
      refine checked 36 28387 0 18014398509481984 {127,487,1117,1531,28387} 131072 756258 19
        (fun f => ((if f=1117 then 30 else if f=1531 then 86 else 23) : ℚ)/8388608) (23/8388608 : ℚ)
        [3,5,7,23,31] {(48991,0,576460752303423488,{127,487,1117,28387,48991}),(56773,0,36028797018963968,{127,487,1117,1531,56773}),(131071,0,2361183241434822606848,{127,487,1117,1531,28387,131071})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl
        · exact n218650
        · exact n218655
        · exact n218706
    have n218648 : has 37 15583 0 144115188075855872 {47,127,151,1117,1531,15583} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n218647 : has 37 8191 0 36893488147419103232 {47,127,151,487,1117,1531,8191} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n218646 : has 37 4831 0 144115188075855872 {47,127,487,1117,1531,4831} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n218645 : has 37 3061 0 9007199254740992 {47,127,151,487,1117,3061} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n218644 : has 38 1531 0 4503599627370496 {47,127,151,487,1117,1531} := by
      refine checked 37 1531 0 4503599627370496 {47,127,151,487,1117,1531} 48992 348475 17
        (fun f => ((if f=151 then 29 else if f=487 then 29 else if f=1531 then 43 else 25) : ℚ)/4194304) (25/4194304 : ℚ)
        [3,5,7,11,13,17,23,31,37,43,53] {(3061,0,9007199254740992,{47,127,151,487,1117,3061}),(4831,0,144115188075855872,{47,127,487,1117,1531,4831}),(8191,0,36893488147419103232,{47,127,151,487,1117,1531,8191}),(15583,0,144115188075855872,{47,127,151,1117,1531,15583}),(28387,0,18014398509481984,{127,487,1117,1531,28387}),(48991,0,144115188075855872,{47,127,151,487,1117,48991})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl
        · exact n218645
        · exact n218646
        · exact n218647
        · exact n218648
        · exact n218649
        · exact n218707
    have n218643 : has 39 1117 0 1125899906842624 {47,127,151,383,487,1117} := by
      refine checked 38 1117 0 1125899906842624 {47,127,151,383,487,1117} 4832 40681 13
        (fun f => ((if f=487 then 34 else 13) : ℚ)/262144) (13/262144 : ℚ)
        [3,5,7,11,17,23,31,53,127] {(1531,0,4503599627370496,{47,127,151,487,1117,1531}),(4831,0,36028797018963968,{47,127,383,487,1117,4831})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n218644
        · exact n218708
    have n217268 : has 40 487 0 562949953421312 {13,43,47,127,151,383,487} := by
      refine checked 39 487 0 562949953421312 {13,43,47,127,151,383,487} 3302 22522 13
        (fun f => ((if f=43 then 48 else if f=151 then 55 else if f=487 then 17 else 12) : ℚ)/131072) (12/131072 : ℚ)
        [3,5,7,11,17,23,31,53] {(751,0,9007199254740992,{13,43,127,151,383,487,751}),(1117,0,1125899906842624,{47,127,151,383,487,1117}),(1531,0,2251799813685248,{13,43,47,127,151,487,1531}),(1663,0,72057594037927936,{43,47,127,151,383,487,1663}),(3301,0,1125899906842624,{43,47,151,383,487,3301})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl | rfl | rfl
        · exact h1
        · exact n218643
        · exact h2
        · exact n258579
        · exact n258584
    have n217267 : has 41 383 0 70368744177664 {13,43,47,61,127,151,383} := by
      refine checked 40 383 0 70368744177664 {13,43,47,61,127,151,383} 1532 18598 13
        (fun f => ((if f=13 then 42491510425 else if f=43 then 12835494425 else if f=61 then 36215841193 else if f=151 then 14621302345 else 3797434550) : ℚ)/35310445163175) (3797434550/35310445163175 : ℚ)
        [3,5,7,11,17,23,31,53] {(487,0,562949953421312,{13,43,47,127,151,383,487}),(751,0,1125899906842624,{13,43,61,127,151,383,751}),(1117,0,140737488355328,{47,61,127,151,383,1117}),(1531,0,281474976710656,{13,43,47,61,127,151,1531})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl | rfl
        · exact n217268
        · exact n258587
        · exact n369340
        · exact n369343
    exact n217267

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
