import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
open Bool renaming and_eq_true_iff → 𝒞,not_eq_false → 𝒽,false_eq_true → 𝓉,or_eq_true_iff → 𝓮
open Finset renaming mem_filter → 𝒬,filter_subset → 𝒯,card_insert_of_notMem → 𝒰,mem_sdiff → 𝒹,insert_subset → 𝒻,coe_insert → 𝓀,mem_insert → 𝓊,univ → 𝓏,card_sdiff_add_card_eq_card → 𝓒,card → 𝓘,mem_map → 𝓚,mem_coe → 𝓛,mem_insert_of_mem → 𝓠,sdiff_subset → 𝓨,mem_union → 𝓰,mem_erase → 𝓱,card_pos → 𝓳,union_subset → 𝔏,subset_empty → 𝔐,nodup_toList → 𝔑,erase_subset → 𝔒,empty_subset → 𝔓,disjoint_left → 𝔔,coe_union → 𝔖,coe_subset → 𝔗,card_union_of_disjoint → 𝔘,card_map → 𝔙,card_le_univ → 𝔚,card_erase_add_one → 𝔛,card_eq_zero → 𝔜
open Fintype renaming card_fin → 𝒾,ofFinite → 𝓋,card_coe → 𝓔,equivFinOfCardEq → 𝓜,card → 𝓢,card_sigma → 𝔈,card_prod → 𝔉,card_congr → 𝔊,card_bool → 𝔍
open Function renaming comp_def → 𝓆,Surjective → 𝔄,Involutive → 𝔅,Injective → 𝔇
open List renaming mem_toFinset → 𝒜,all_eq_true → 𝒢,mem_filter → 𝒥,toFinset_card_of_nodup → 𝒦,mem_map → 𝒩,pairwise_cons → 𝒪,nodup_cons → 𝒱,mem_filterMap → 𝒲,mem_append → 𝒳,nodup_append → 𝒴,map_congr_left → 𝒷,length_cons → 𝒸,map_cons → 𝒿,mem_cons → 𝓁,mem_flatMap → 𝓂,any_eq_true → 𝓃,replicate → 𝓇,length_append → 𝓈,sum_cons → 𝓌,eq_replicate_iff → 𝓐,mem_eraseDups → 𝓓,sum_toFinset → 𝓖,length_map → 𝓙,map_map → 𝓥,length_replicate → 𝓦,contains_iff_mem → 𝓧,toFinset_append → 𝓩,replicate_succ → 𝓬,toFinset_cons → 𝓯,take_sublist → 𝓲,cons_append → 𝓴,map_append → 𝓵,length_nil → 𝓶,filter_map → 𝓷,zipWith → 𝓻,sum_nil → 𝓼,map_nil → 𝓽,zipWith_cons_cons → 𝔞,take_left → 𝔟,sublist_append_left → 𝔡,reverse_cons → 𝔢,reverseRecOn → 𝔣,range → 𝔤,perm_ext_iff_of_nodup → 𝔥,pairwise_mergeSort → 𝔦,pairwise_map → 𝔧,pairwise_append → 𝔨,not_mem_nil → 𝔩,nodup_nil → 𝔪,mergeSort_perm → 𝔫,mem_range → 𝔬,mem_of_getLast? → 𝔭,mem_append_right → 𝔮,map_take → 𝔯,length_singleton → 𝔰,forall_mem_cons → 𝔱,foldl_nil → 𝔲,foldl_cons → 𝔳,foldl_append → 𝔴,filter_cons → 𝔵,filterMap_cons → 𝔶
open List.Perm renaming cons → 𝓅,swap → 𝓭
open Nat renaming blt_eq → 𝒵,ble_eq → 𝒶,le_of_lt_succ → 𝓍,zero_add → 𝓎,mul_le_mul_right → 𝓑,le_trans → 𝓗,card_eq_fintype_card → 𝓣,card → 𝓫,two_pow_pos → 𝓸,le_antisymm → 𝓹,add_assoc → 𝓺,succ_mul → 𝓾,succ_add → 𝓿,mul_comm → 𝔀,le_refl → 𝔁

/-! R(3,7) <= 23 -/
namespace OMA_E151_R37
open Finset SimpleGraph
abbrev γ {α : Sort*} := @DecidableRel α α
abbrev δ := DecidableEq
abbrev ε := List Nat
lemma ζ {n k : ℕ} (G : SimpleGraph (Fin n)) [γ G.Adj]
    (a : G.CliqueFree 3) (b : Gᶜ.CliqueFree k) (v : Fin n) : G.degree v < k := by
  by_contra! h
  exact b.mono h (G.neighborFinset v) ⟨by rw [G.coe_neighborFinset, G.isClique_compl]; exact G.isIndepSet_neighborSet_of_triangleFree a v, rfl⟩
lemma η {n : ℕ} (G : SimpleGraph (Fin n)) [γ G.Adj] (v : Fin n) :
    (Gᶜ.neighborFinset v).card + G.degree v + 1 = n := by
  have h : (Gᶜ.neighborFinset v).card = Gᶜ.degree v := rfl
  rw [h, G.degree_compl, 𝒾               ]
  have a := G.degree_lt_card_verts v; simp only [𝒾               ] at a
  have hp := Fin.pos v; omega
lemma θ {n k : ℕ} (G : SimpleGraph (Fin n)) [γ G.Adj]
    (a : Gᶜ.CliqueFree (k + 1)) (v : Fin n) :
    ∀ s : Finset (Fin n), s ⊆ Gᶜ.neighborFinset v → ¬ Gᶜ.IsNClique k s := fun s b c =>
  a (insert v s) (c.insert fun w d => (Gᶜ.mem_neighborFinset v w).mp (b d))
lemma ι {V : Type*} [δ V] {m k : ℕ} (G : SimpleGraph V) [γ G.Adj]
    (a : G.CliqueFree 3) (B : Finset V) (b : B.card = m)
    (c : ∀ s : Finset V, s ⊆ B → ¬ Gᶜ.IsNClique k s) :
    ∃ (H : SimpleGraph (Fin m)) (_ : γ H.Adj), H.CliqueFree 3 ∧ Hᶜ.CliqueFree k := by
  have d : 𝓢            B = m := by simpa [𝓔               ] using b
  let e : Fin m ≃ B := (𝓜                        d).symm
  let f : Fin m ↪ V := ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h)⟩
  let : γ (G.comap f).Adj := fun i j => inferInstanceAs (Decidable (G.Adj (f i) (f j)))
  let H : SimpleGraph (Fin m) := G.comap f
  refine ⟨H, inferInstance, CliqueFree.comap (SimpleGraph.Embedding.comap f G).isContained a, fun s g => ?_⟩
  apply c (s.map f)
  · intro x l; obtain ⟨i, _, rfl⟩ := 𝓚.mp              l; exact (e i).property
  · refine ⟨fun x l y n o => ?_, (𝔙               _).trans g.card_eq⟩
    obtain ⟨i, p, rfl⟩ := 𝓚.mp              l
    obtain ⟨j, q, rfl⟩ := 𝓚.mp              n
    exact ⟨o, (g.isClique p q (fun h => o (congrArg f h))).2⟩
lemma κ {n m k : ℕ} (G : SimpleGraph (Fin n)) [γ G.Adj]
    (a : G.CliqueFree 3) (b : Gᶜ.CliqueFree (k + 1)) (v : Fin n)
    (c : ∀ (H : SimpleGraph (Fin m)) [γ H.Adj], ¬ (H.CliqueFree 3 ∧ Hᶜ.CliqueFree k)) :
    (Gᶜ.neighborFinset v).card < m := by
  by_contra! i
  obtain ⟨B, e, f⟩ := exists_subset_card_eq i
  obtain ⟨H, _, g, h⟩ := ι G a B f (fun s d => θ G b v s (d.trans e))
  exact c H ⟨g, h⟩
lemma μ (G : SimpleGraph (Fin 3)) [γ G.Adj] : ¬ (G.CliqueFree 3 ∧ Gᶜ.CliqueFree 2) := by
  rintro ⟨g, h⟩
  have h1 := ζ G g h 0; have h2 := η G 0
  obtain ⟨w, i⟩ := card_pos.mp (show 0 < (Gᶜ.neighborFinset 0).card by omega)
  have c := (Gᶜ.mem_neighborFinset 0 w).mp i
  refine h {0, w} ⟨fun a d b e f => ?_, by simp [c.ne]⟩
  simp only [mem_coe, mem_insert, mem_singleton] at d e
  rcases d with rfl | rfl <;> rcases e with rfl | rfl
  · exact (f rfl).elim
  · exact c
  · exact c.symm
  · exact (f rfl).elim
lemma ν (G : SimpleGraph (Fin 6)) [γ G.Adj] : ¬ (G.CliqueFree 3 ∧ Gᶜ.CliqueFree 3) := by
  rintro ⟨a, b⟩
  have := ζ G a b 0; have := κ G a b 0 μ; have := η G 0; omega
lemma ξ (G : SimpleGraph (Fin 9)) [γ G.Adj] : ¬ (G.CliqueFree 3 ∧ Gᶜ.CliqueFree 4) := by
  rintro ⟨c, d⟩
  have a : ∀ v : Fin 9, G.degree v = 3 := fun v => by
    have := ζ G c d v; have := κ G c d v ν; have := η G v; omega
  have b := G.sum_degrees_eq_twice_card_edges; simp [a] at b; omega
lemma ρ (G : SimpleGraph (Fin 14)) [γ G.Adj] : ¬ (G.CliqueFree 3 ∧ Gᶜ.CliqueFree 5) := by
  rintro ⟨a, b⟩
  have := ζ G a b 0; have := κ G a b 0 ξ; have := η G 0; omega
def σ {V : Type*} (G : SimpleGraph V) (A : Finset V) (k : Nat) : Prop :=
  ∀ S : Finset V, S ⊆ A → Gᶜ.IsClique (S : Set V) → S.card < k
lemma τ {V : Type*} [δ V] (G : SimpleGraph V) [γ G.Adj]
    (a : G.CliqueFree 3) (S : Finset V) (b : σ G S 5) : S.card ≤ 13 := by
  by_contra! h
  obtain ⟨B, e, f⟩ := exists_subset_card_eq (show 14 ≤ S.card by omega)
  obtain ⟨H, _, g, i⟩ := ι (k := 5) G a B f (fun s c d => by
    have := b s (c.trans e) d.isClique; rw [d.card_eq] at this; omega)
  exact ρ H ⟨g, i⟩
def υ : List Bool → Nat
  | [] => 0
  | b :: bs => 2 * υ bs + b.toNat
def φ {V : Type*} (G : SimpleGraph V) [γ G.Adj] : List V → ε
  | [] => []
  | v :: vs => υ (vs.map fun w => decide (G.Adj v w)) :: φ G vs
def χ : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, m => m % 2 + χ n (m / 2)
def ψ : Nat → ε → ε
  | _, [] => []
  | m, d :: ds => (d + m % 2) :: ψ (m / 2) ds
def ω : ε → ε
  | [] => []
  | m :: t => χ t.length m :: ψ m (ω t)
def Γ : ε → List (Nat × Nat)
  | [] => [(0, 0)]
  | m :: t =>
    let a := Γ t
    a.map (fun p => (2 * p.1, p.2)) ++
      (a.filter fun p => p.1 &&& m == 0).map (fun p => (2 * p.1 + 1, p.2 + 1))
def Δ (k : Nat) (a : List (Nat × Nat)) (b : ε) : Bool :=
  a.all fun p => Nat.blt ((b.filter fun x => x &&& p.1 == 0).length + p.2) k
def Θ (k d : Nat) (b : ε) : ε :=
  ((Γ b).filter fun p => Nat.ble d (p.2 + 1) && Nat.blt (p.2 + 1) k).map Prod.fst
def Λ : ε → ε
  | [] => []
  | a :: t => (2 ^ t.length * a) :: Λ t
def Ξ (xs b : ε) : ε := (2 ^ xs.length - 1) :: Λ xs ++ b
def Φ (k : Nat) (b : ε) (a : List (Nat × Nat)) (c : ε) : Bool :=
  Δ k a c && (ω (Λ c ++ b)).all fun t => Nat.blt t k
def Ψ (k d : Nat) (b : ε) (c : List (Nat × Nat)) (e : ε) : Nat → List (ε)
  | 0 => [[]]
  | j + 1 =>
    (Ψ k d b c e j).flatMap fun g =>
      let f := g.getLast?.getD 0
      (e.filter fun a => Nat.ble f a && Φ k b c (g ++ [a])).map fun a => g ++ [a]
def Ω (k d : Nat) (b : ε) : List (ε) :=
  let a := Γ b
  let c := Θ k d b
  ((Ψ k d b a c d).map fun e => Ξ e b).filter fun r =>
    (ω r).all fun t => Nat.ble d t && Nat.blt t k
def À (a : ε → ε) : Nat → Nat → Nat → List (ε)
  | 0, _, _ => []
  | k + 1, n, cap => if n = 0 then [[]] else
    ((𝔤          (min cap (min k (n - 1)) + 1)).flatMap fun d =>
      (À a k (n - 1 - d) (k - 1)).flatMap fun b =>
        (Ω (k + 1) d b).map a).eraseDups
def Á {V : Type*} (G : SimpleGraph V) [γ G.Adj] (a b : List V) : ε :=
  b.map fun x => υ (a.map fun y => decide (G.Adj x y))
def Â {V : Type*} (G : SimpleGraph V) [γ G.Adj] (l : List V) (v : V) : Nat :=
  (l.filter fun w => decide (G.Adj v w)).length
def Ã {V : Type*} [δ V] (a : List V) (S : Finset V) : Nat :=
  υ (a.map fun x => decide (x ∈ S))
lemma Ä {V : Type*} (G : SimpleGraph V) [γ G.Adj] (l : List V) :
    (φ G l).length = l.length := by
  induction l with | nil => rfl | cons _ _ a => simp [φ, a]
lemma Å (b : Bool) (n : Nat) : (2 * n + b.toNat) / 2 = n := by cases b <;> (simp; try omega)
lemma Æ (b : Bool) (n : Nat) : (2 * n + b.toNat) % 2 = b.toNat := by cases b <;> simp
lemma Ç (b : Bool) (n : Nat) : Nat.bit b n = 2 * n + b.toNat := by cases b <;> simp [Nat.bit, Nat.two_mul]
lemma È (l : List Bool) : χ l.length (υ l) = (l.filter id).length := by
  induction l with
  | nil => rfl
  | cons b l a => cases b <;> simp [χ, υ, a, show (2 * υ l + 1) / 2 = υ l by omega]; omega
lemma É {V : Type*} (l : List V) (p : V → Bool) :
    χ l.length (υ (l.map p)) = (l.filter p).length := by
  have h := È (l.map p); rw [𝓙              , 𝓷              ] at h; simpa [𝓆                ] using h
lemma Ê (l : List Bool) (a : ε) (h : l.length = a.length) :
    ψ (υ l) a = 𝓻            (fun b d => d + b.toNat) l a := by
  induction l generalizing a with
  | nil => cases a <;> simp at h ⊢; rfl
  | cons b l c =>
    cases a with | nil => simp at h | cons x a =>
      simp only [𝒸               , Nat.succ.injEq] at h
      cases b <;> simp [ψ, υ, c a h, show (2 * υ l + 1) / 2 = υ l by omega]
lemma Ë {V : Type*} (G : SimpleGraph V) [γ G.Adj] (l : List V) :
    ω (φ G l) = l.map (Â G l) := by
  induction l with
  | nil => rfl
  | cons v e f =>
    have a : ψ (υ (e.map fun w => decide (G.Adj v w))) (ω (φ G e)) =
        e.map (Â G (v :: e)) := by
      rw [f, Ê _ _ (by simp)]
      clear f
      have c : ∀ u : List V, 𝓻            (fun b d => d + b.toNat) (u.map fun w => decide (G.Adj v w)) (u.map (Â G e)) = u.map (Â G (v :: e)) := by
        intro u; induction u with
        | nil => rfl
        | cons w ws g =>
          simp only [𝒿            , 𝔞                     , List.cons.injEq]
          refine ⟨?_, g⟩
          by_cases h : G.Adj v w <;> simp [Â, h, G.adj_comm w v, Nat.add_comm]
      exact c e
    simp [φ, ω, Ä, É, Â, a]
lemma Ì {V : Type*} [δ V] (G : SimpleGraph V) [γ G.Adj]
    {l : List V} (a : l.Nodup) (v : V) : Â G l v = (l.toFinset.filter (G.Adj v)).card := by
  rw [Â, ← 𝒦                           (a.filter _)]
  congr 1; ext x; simp
lemma Í {V : Type*} (b : List V) (f g : V → Bool) :
    υ (b.map f) &&& υ (b.map g) = 0 ↔ ∀ x ∈ b, f x = true → g x = false := by
  induction b with
  | nil => simp [υ]
  | cons a l c =>
    simp only [𝒿            , υ, ← Ç, Nat.land_bit, 𝔱                   ]
    rw [Ç]; cases f a <;> cases g a <;> simp [c]
lemma Î {V : Type*} [δ V] (l : List V) (S : Finset V) (p : V → Bool) :
    Ã l S &&& υ (l.map p) = 0 ↔ ∀ x ∈ l, x ∈ S → p x = false := by
  simpa [Ã] using Í l (fun x => decide (x ∈ S)) p
lemma Ï {V : Type*} [δ V] (a : List V) (s t : Finset V)
    (h : ∀ x ∈ a, x ∈ s ↔ x ∈ t) : Ã a s = Ã a t := by
  unfold Ã; congr 1; exact 𝒷                   (fun x b => by simp only [h x b])
lemma Ð {V : Type*} [δ V] (G : SimpleGraph V) [γ G.Adj]
    (l : List V) (v : V) :
    υ (l.map fun w => decide (G.Adj v w)) = Ã l (l.toFinset.filter (G.Adj v)) := by
  unfold Ã; congr 1; exact 𝒷                   fun x a => by simp [a]
lemma Ñ {V : Type*} [δ V] (G : SimpleGraph V) [γ G.Adj]
    (l : List V) (a : l.Nodup) (S : Finset V) (b : S ⊆ l.toFinset)
    (c : Gᶜ.IsClique (S : Set V)) : (Ã l S, S.card) ∈ Γ (φ G l) := by
  induction l generalizing S with
  | nil =>
    have : S = ∅ := 𝔐.mp                   (by simpa using b)
    subst this; simp [Ã, υ, Γ, φ]
  | cons v s t =>
    have d := 𝒱.mp               a
    by_cases u : v ∈ S
    · let T := S.erase v
      have f : T ⊆ s.toFinset := by
        intro x q; have g := 𝓱.mp                q
        have := b g.2; simp [g.1] at this; exact 𝒜.mpr                 this
      have i : Gᶜ.IsClique (T : Set V) := c.subset (𝔗.mpr                 (𝔒                   ..))
      have j := t d.2 T f i
      have k : Ã s S = Ã s T := Ï s S T (fun x q => by simp [T, show x ≠ v from fun e => d.1 (e ▸ q)])
      have m : Ã s T &&& υ (s.map fun w => decide (G.Adj v w)) = 0 := by
        rw [Î]; intro x _ r
        have n := 𝓱.mp                r
        exact decide_eq_false (c u n.2 n.1.symm).2
      have o : S.card = T.card + 1 := by have := 𝔛                         u; change T.card + 1 = S.card at this; omega
      simp only [φ, Γ, 𝒳              , 𝒩           , 𝒥              ]
      exact Or.inr ⟨(Ã s T, T.card), ⟨j, by simp [m]⟩, by simp [Ã, υ, u, o] at k ⊢; exact k.symm⟩
    · have p : S ⊆ s.toFinset := by
        intro x q; have := b q; simp at this
        rcases this with rfl | h; exact (u q).elim; exact 𝒜.mpr                 h
      simp only [φ, Γ, 𝒳              , 𝒩           ]
      exact Or.inl ⟨(Ã s S, S.card), t d.2 S p c, by simp [Ã, υ, u]⟩
lemma Ò (b : ε) : ∀ p ∈ Γ b, χ b.length p.1 = p.2 := by
  induction b with
  | nil => intro p a; simp [Γ] at a; subst a; rfl
  | cons m t c =>
    intro p a; simp only [Γ, 𝒳              , 𝒩           , 𝒥              ] at a
    rcases a with ⟨q, hq, rfl⟩ | ⟨q, ⟨hq, _⟩, rfl⟩
    · simp [χ, c q hq]
    · simp only [𝒸               , χ, show (2 * q.1 + 1) % 2 = 1 by omega, show (2 * q.1 + 1) / 2 = q.1 by omega, c q hq]; omega
lemma Ó {V : Type*} [δ V] (G : SimpleGraph V) [γ G.Adj]
    (a : G.CliqueFree 3) (A : Finset V) (v : V) : Gᶜ.IsClique ((A.filter (G.Adj v) : Finset V) : Set V) := by
  rw [G.isClique_compl]; intro x b y c d
  exact G.isIndepSet_neighborSet_of_triangleFree a v
    (𝒬.mp                 (𝓛.mp              b)).2 (𝒬.mp                 (𝓛.mp              c)).2 d
lemma Ô {V : Type*} [δ V] (G : SimpleGraph V) [γ G.Adj]
    (A : Finset V) (k : Nat) (a : σ G A k) (b c : List V)
    (d : (b ++ c).Nodup) (f : (b ++ c).toFinset ⊆ A)
    (g : Gᶜ.IsClique (b.toFinset : Set V)) :
    Δ k (Γ (φ G c)) (Á G c b) = true := by
  have i : c.Nodup := (𝒴.mp                 d).2.1
  have j : b.Nodup := (𝒴.mp                 d).1
  have l : ∀ x ∈ b, ∀ y ∈ c, x ≠ y := (𝒴.mp                 d).2.2
  have m : ∀ p ∈ Γ (φ G c),
      ∃ S : Finset V, S ⊆ c.toFinset ∧ Gᶜ.IsClique (S : Set V) ∧ p = (Ã c S, S.card) := by
    clear d f g a j l
    induction c with
    | nil => intro p M; simp [φ, Γ] at M; subst M; exact ⟨∅, by simp, by simp, rfl⟩
    | cons v X Y =>
      have n := 𝒱.mp               i
      intro p M
      simp only [φ, Γ, 𝒳              , 𝒩           , 𝒥              ] at M
      rcases M with ⟨q, hq, rfl⟩ | ⟨q, ⟨hq, hd⟩, rfl⟩
      · obtain ⟨S, U, W, rfl⟩ := Y n.2 q hq
        have o : v ∉ S := fun h => n.1 (𝒜.mp                 (U h))
        exact ⟨S, U.trans (by simp), W, by simp [Ã, υ, o]⟩
      · obtain ⟨S, U, W, rfl⟩ := Y n.2 q hq
        have o : v ∉ S := fun h => n.1 (𝒜.mp                 (U h))
        have r : ∀ x ∈ X, x ∈ S → ¬ G.Adj v x := fun x N O =>
          of_decide_eq_false ((Î X S _).mp (beq_iff_eq.mp hd) x N O)
        refine ⟨insert v S, 𝒻                    (by simp) (U.trans (by simp)), ?_, ?_⟩
        · rw [𝓀                , SimpleGraph.isClique_insert_of_notMem o]
          exact ⟨W, fun x N => ⟨fun e => o (e ▸ N), r x (𝒜.mp                 (U N)) N⟩⟩
        · have s := Ï X (insert v S) S (fun x N => by simp [show x ≠ v from fun e => n.1 (e ▸ N)])
          simp [Ã, υ, o, 𝒰                            o] at s ⊢; omega
  rw [Δ, 𝒢               ]
  intro p M
  obtain ⟨S, U, W, rfl⟩ := m p M
  let F := b.filter fun x => υ (c.map fun y => decide (G.Adj x y)) &&& Ã c S == 0
  have t : ((Á G c b).filter fun x => x &&& Ã c S == 0).length = F.length := by
    simp [Á, F, 𝓷              , 𝓆                ]
  rw [t, 𝒵         ]
  have z : F.Nodup := j.filter _
  have B : Disjoint F.toFinset S := by
    rw [𝔔                   ]; intro x P O
    exact l x (𝒥.mp               (𝒜.mp                 P)).1 x (𝒜.mp                 (U O)) rfl
  have C : Gᶜ.IsClique ((F.toFinset ∪ S : Finset V) : Set V) := by
    intro x N y Q R
    simp only [𝔖               , Set.mem_union, 𝓛             ] at N Q
    have D : ∀ u ∈ F.toFinset, ∀ v ∈ S, Gᶜ.Adj u v := by
      intro u T v o
      have E := 𝒥.mp               (𝒜.mp                 T)
      have I := (Î c S (fun w => decide (G.Adj u w))).mp (by rw [Nat.and_comm]; exact beq_iff_eq.mp E.2)
      have J := 𝒜.mp                 (U o)
      exact ⟨l u E.1 v J, of_decide_eq_false (I v J o)⟩
    rcases N with N | N <;> rcases Q with Q | Q
    · exact g (𝒜.mpr                 (𝒥.mp               (𝒜.mp                 N)).1)
        (𝒜.mpr                 (𝒥.mp               (𝒜.mp                 Q)).1) R
    · exact D x N y Q
    · exact (D y Q x N).symm
    · exact W N Q R
  have K : F.toFinset ∪ S ⊆ A := by
    refine 𝔏                   (fun x N => f (by simp [(𝒥.mp               (𝒜.mp                 N)).1]))
      (fun x N => f (by simp [𝒜.mp                 (U N)]))
  have L := a (F.toFinset ∪ S) K C
  rw [𝔘                             B, 𝒦                           z] at L
  exact L
lemma Õ (a b : List Bool) : υ (a ++ b) = υ a + 2 ^ a.length * υ b := by
  induction a with
  | nil => simp [υ]
  | cons x xs c => simp [υ, c, pow_succ]; ring
lemma Ö (n : Nat) : υ (𝓇              n false) = 0 := by
  induction n with | zero => rfl | succ n a => simp [𝓬                  , υ, a]
lemma Ø (n : Nat) : υ (𝓇              n true) = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n a =>
    have hp : 0 < 2 ^ n := 𝓸               n
    simp [𝓬                  , υ, a, pow_succ]; omega
lemma Ù {V : Type*} (G : SimpleGraph V) [γ G.Adj] (c d : List V)
    (e : ∀ x ∈ c, ∀ y ∈ c, ¬ G.Adj x y) :
    φ G (c ++ d) = Λ (Á G d c) ++ φ G d := by
  induction c with
  | nil => rfl
  | cons x j k =>
    have f : j.map (fun w => decide (G.Adj x w)) = 𝓇              j.length false := by
      apply 𝓐.mpr                    
      refine ⟨by simp, fun b g => ?_⟩
      obtain ⟨y, i, rfl⟩ := 𝒩.mp            g
      exact decide_eq_false (e x (.head _) y (.tail _ i))
    simp only [𝓴               , φ, 𝓵              , Õ, f, 𝓦                    ,
      Ö, 𝓎           , Á, 𝒿            , Λ, 𝓙              ,
      k (fun a h b g => e a (.tail _ h) b (.tail _ g))]
lemma Ú {V : Type*} (G : SimpleGraph V) [γ G.Adj]
    (r : V) (a c : List V) (d : ∀ x ∈ a, G.Adj r x) (e : ∀ x ∈ c, ¬ G.Adj r x)
    (f : G.CliqueFree 3) :
    φ G (r :: a ++ c) = Ξ (Á G c a) (φ G c) := by
  have g : a.map (fun w => decide (G.Adj r w)) = 𝓇              a.length true := by
    apply 𝓐.mpr                    ; refine ⟨by simp, fun b j => ?_⟩
    obtain ⟨x, k, rfl⟩ := 𝒩.mp            j; exact decide_eq_true (d x k)
  have h : c.map (fun w => decide (G.Adj r w)) = 𝓇              c.length false := by
    apply 𝓐.mpr                    ; refine ⟨by simp, fun b j => ?_⟩
    obtain ⟨x, k, rfl⟩ := 𝒩.mp            j; exact decide_eq_false (e x k)
  have i : ∀ x ∈ a, ∀ y ∈ a, ¬ G.Adj x y := fun x k y l m =>
    G.isIndepSet_neighborSet_of_triangleFree f r (d x k) (d y l) m.ne m
  simp only [𝓴               , φ, 𝓵              , Õ, g, h,
    𝓦                    , Ø, Ö, Nat.mul_zero, Nat.add_zero,
    Ù G a c i, Ξ, Á, 𝓙              ]
lemma Û {V : Type*} [δ V] (G : SimpleGraph V) [γ G.Adj]
    (N : Finset V) (c : List V) :
    ∃ front : List V, front.Nodup ∧ front.toFinset = N ∧ (Á G c front).Pairwise (· ≤ ·) := by
  let f : V → Nat := fun x => υ (c.map fun y => decide (G.Adj x y))
  let l := N.toList.mergeSort (fun a b => decide (f a ≤ f b))
  have d : l.Perm N.toList := 𝔫                   _ _
  refine ⟨l, d.nodup_iff.mpr (𝔑                   N), by ext x; simp [d.mem_iff], ?_⟩
  rw [Á, 𝔧                ]
  have e := 𝔦                       (le := fun a b => decide (f a ≤ f b))
    (fun _ _ _ g i => decide_eq_true (𝓗            (of_decide_eq_true g) (of_decide_eq_true i)))
    (fun a b => by simp [Nat.le_total]) N.toList
  exact e.imp (fun h => of_decide_eq_true h)
lemma Ü {V : Type*} [δ V] (G : SimpleGraph V) [γ G.Adj]
    (a : G.CliqueFree 3) (A : Finset V) (k : Nat) (b : σ G A k) (l : List V)
    (c : l.Nodup) (e : l.toFinset ⊆ A) :
    (ω (φ G l)).all (fun t => Nat.blt t k) = true := by
  rw [Ë, 𝒢               ]
  intro d f; obtain ⟨v, _, rfl⟩ := 𝒩.mp            f
  rw [Ì G c, 𝒵         ]
  exact b _ ((𝒯                    ..).trans e) (Ó G a _ v)
lemma Ý (k d : Nat) (b : ε) (c : List (Nat × Nat)) (e : ε)
    (f : ε) (g : ∀ x ∈ f, x ∈ e) (i : f.Pairwise (· ≤ ·))
    (j : ∀ u w, f = u ++ w → Φ k b c u = true) :
    f ∈ Ψ k d b c e f.length := by
  induction f using 𝔣                 with
  | nil => simp [Ψ]
  | append_singleton f a n =>
    have l : f ∈ Ψ k d b c e f.length :=
      n (fun x m => g x (by simp [m])) (i.sublist (𝔡                        ..))
        (fun u w h => j u (w ++ [a]) (by simp [h]))
    simp only [𝓈                 , 𝔰                    , Ψ, 𝓂               , 𝒩           , 𝒥              ]
    refine ⟨f, l, a, ⟨g a (by simp), ?_⟩, rfl⟩
    apply 𝒞.mpr                   
    refine ⟨𝒶.mpr          ?_, j (f ++ [a]) [] (by simp)⟩
    cases hlast : f.getLast? with
    | none => simp
    | some p =>
      simp only [Option.getD_some]
      exact (𝔨.mp                    i).2.2 p (𝔭                    hlast) a (by simp)
lemma Þ {V : Type*} [δ V] (G : SimpleGraph V) [γ G.Adj]
    (a : G.CliqueFree 3) (b : ε → ε)
    (c : ∀ l : List V, ∃ l' : List V, l'.Perm l ∧ φ G l' = b (φ G l))
    (k : Nat) (A : Finset V) (f : Nat) (g : σ G A k)
    (i : A.Nonempty → ∃ x ∈ A, (A.filter (G.Adj x)).card ≤ f) :
    ∃ l : List V, l.Nodup ∧ l.toFinset = A ∧ φ G l ∈ À b k A.card f := by
  induction k generalizing A f with
  | zero =>
    have := g ∅ (𝔓                   _) (by simp); simp at this
  | succ k ż =>
    by_cases Ž : A.card = 0
    · have : A = ∅ := 𝔜.mp                   Ž; subst this
      exact ⟨[], 𝔪             , rfl, by simp [À, φ]⟩
    · have j : A.Nonempty := 𝓳.mp               (by omega)
      obtain ⟨r, ŭ, Ů⟩ := A.exists_min_image (fun x => (A.filter (G.Adj x)).card) j
      let N := A.filter (G.Adj r)
      let B := A \ insert r N
      let d := N.card
      have m : r ∉ N := by simp [N]
      have n : N ⊆ A := 𝒯                    ..
      have o : B ⊆ A := 𝓨                  
      have hu' : d ≤ f := by obtain ⟨x, ť, p⟩ := i j; exact (Ů x ť).trans p
      have hdk : d ≤ k := 𝓍                 (g N n (Ó G a A r))
      have hBcard : B.card + d + 1 = A.card := by
        have p := 𝓒                                  (𝒻                    ŭ n)
        rw [𝒰                            m] at p; change B.card + (d + 1) = A.card at p; omega
      have q : r ∉ B := by simp [B]
      have z : ∀ x ∈ B, ¬ G.Adj r x := fun x ť F =>
        (𝒹.mp                ť).2 (𝓠                        (𝒬.mpr                 ⟨(𝒹.mp                ť).1, F⟩))
      have C : σ G B k := by
        intro S Ŧ ŧ
        have D : r ∉ S := fun h => q (Ŧ h)
        have E : Gᶜ.IsClique (insert r S : Finset V) := by
          rw [𝓀                , SimpleGraph.isClique_insert_of_notMem D]
          exact ⟨ŧ, fun x ť => ⟨fun e => D (e ▸ ť), z x (Ŧ ť)⟩⟩
        have p := g (insert r S) (𝒻                    ŭ (Ŧ.trans o)) E
        rw [𝒰                            D] at p; omega
      obtain ⟨ů, Ű, ű, Ų⟩ := ż B (k - 1) C
        (by rintro ⟨x, ť⟩; have := C (B.filter (G.Adj x)) (𝒯                    ..) (Ó G a B x); exact ⟨x, ť, by omega⟩)
      obtain ⟨ų, Ŵ, ŵ, Ŷ⟩ := Û G N ů
      have F : ∀ x ∈ ų, G.Adj r x := fun x ť => (𝒬.mp                 (ŵ ▸ 𝒜.mpr                 ť)).2
      have I : ∀ x ∈ ů, ¬ G.Adj r x := fun x ť => z x (ű ▸ 𝒜.mpr                 ť)
      have J : ų.length = d := by rw [← 𝒦                           Ŵ, ŵ]
      have K : (r :: ų ++ ů).Nodup := by
        apply 𝒱.mpr              ; refine ⟨?_, 𝒴.mpr                 ⟨Ŵ, Ű, fun x ť y Ũ e => I y Ũ (e ▸ F x ť)⟩⟩
        change r ∉ ų ++ ů; rw [𝒳              , not_or]
        exact ⟨fun h => m (ŵ ▸ 𝒜.mpr                 h), fun h => q (ű ▸ 𝒜.mpr                 h)⟩
      have L : (r :: ų ++ ů).toFinset = A := by
        ext x; simp only [𝓯                 , 𝓩                   , ŵ, ű, B, N, 𝓊                , 𝓰               , 𝒹               , 𝒬                ]
        by_cases ž : x = r
        · subst ž; simp [ŭ]
        · by_cases ſ : x ∈ A <;> by_cases hrx : G.Adj r x <;> simp [ž, ſ, hrx]
      let M := Á G ů ų
      have O : φ G (r :: ų ++ ů) = Ξ M (φ G ů) := Ú G r ų ů F I a
      have P : ∀ x ∈ M, x ∈ Θ (k + 1) d (φ G ů) := by
        intro s ũ; obtain ⟨x, ť, rfl⟩ := 𝒩.mp            ũ
        have Q : x ∈ N := ŵ ▸ 𝒜.mpr                 ť
        have R : A.filter (G.Adj x) = insert r (B.filter (G.Adj x)) := by
          ext y; simp only [𝒬                , 𝓊                , 𝒹               , B, N]
          constructor
          · rintro ⟨ŷ, Ÿ⟩; by_cases yr : y = r
            · exact Or.inl yr
            · exact Or.inr ⟨⟨ŷ, not_or.mpr ⟨yr, fun Ū => G.isIndepSet_neighborSet_of_triangleFree a r (F x ť) Ū.2 Ÿ.ne Ÿ⟩⟩, Ÿ⟩
          · rintro (rfl | ⟨⟨ŷ, _⟩, Ÿ⟩); exact ⟨ŭ, (F x ť).symm⟩; exact ⟨ŷ, Ÿ⟩
        have D : r ∉ B.filter (G.Adj x) := fun h => q (𝒬.mp                 h).1
        have T := Ů x (n Q); have U := g (A.filter (G.Adj x)) (𝒯                    ..) (Ó G a A x)
        rw [R, 𝒰                            D] at T U
        have W := Ñ G ů Ű (ů.toFinset.filter (G.Adj x)) (𝒯                    ..) (Ó G a _ x)
        change υ (ů.map fun y => decide (G.Adj x y)) ∈ _; rw [Ð]
        exact 𝒩.mpr            ⟨_, 𝒥.mpr               ⟨W, by simp [ű, 𝒶         , 𝒵         ]; dsimp only [d, N] at *; omega⟩, rfl⟩
      have X : ∀ u w, M = u ++ w → Φ (k + 1) (φ G ů) (Γ (φ G ů)) u = true := by
        intro u w h
        let Y := ų.take u.length
        have hu' : Á G ů Y = u := by
          change (ų.take u.length).map _ = u
          rw [𝔯            , show ų.map _ = u ++ w from h, 𝔟             ]
        have Z := (𝓲                 u.length ų).append (List.Sublist.refl ů)
        have snd : (Y ++ ů).Nodup := (𝒱.mp               K).2.sublist Z
        have Š : (Y ++ ů).toFinset ⊆ A := fun x ť => L ▸ 𝒜.mpr                 (.tail _ (Z.subset (𝒜.mp                 ť)))
        have ha' : ∀ x ∈ Y, G.Adj r x := fun x ť => F x ((𝓲                 u.length ų).subset ť)
        have š : Gᶜ.IsClique (Y.toFinset : Set V) := by
          rw [G.isClique_compl]; intro x ť y Ũ ū
          exact G.isIndepSet_neighborSet_of_triangleFree a r (ha' x (𝒜.mp                 ť)) (ha' y (𝒜.mp                 Ũ)) ū
        have Ţ := Ù G Y ů (fun x ť y Ũ ū => G.isIndepSet_neighborSet_of_triangleFree a r (ha' x ť) (ha' y Ũ) ū.ne ū)
        rw [Φ, ← hu', 𝒞                   ]
        exact ⟨Ô G A (k + 1) g Y ů snd Š š, by rw [← Ţ]; exact Ü G a A (k + 1) g _ snd Š⟩
      have ţ : Ξ M (φ G ů) ∈ Ω (k + 1) d (φ G ů) := by
        rw [Ω, 𝒥              ]
        refine ⟨𝒩.mpr            ⟨M, ?_, rfl⟩, ?_⟩
        · have := Ý (k + 1) d (φ G ů) (Γ (φ G ů)) (Θ (k + 1) d (φ G ů)) M P Ŷ X
          simpa [M, Á, J] using this
        · rw [← O, Ë, 𝒢               ]; intro t Ŭ
          obtain ⟨v, Ź, rfl⟩ := 𝒩.mp            Ŭ
          rw [Ì G K, L]
          have Ť : v ∈ A := L ▸ 𝒜.mpr                 Ź
          have := Ů v Ť; have := g (A.filter (G.Adj v)) (𝒯                    ..) (Ó G a A v)
          simp [𝒶         , 𝒵         ]; dsimp only [d, N] at *; omega
      obtain ⟨l, ź, Ż⟩ := c (r :: ų ++ ů)
      refine ⟨l, ź.nodup_iff.mpr K, by rw [← L]; ext x; exact 𝒜.trans                 (ź.mem_iff.trans 𝒜.symm                ), ?_⟩
      rw [Ż, O, À, if_neg Ž]
      apply 𝓓.mpr                 ; apply 𝓂.mpr               
      refine ⟨d, 𝔬.mpr              (by omega), 𝓂.mpr                ⟨φ G ů, ?_, 𝒩.mpr            ⟨_, ţ, rfl⟩⟩⟩
      simpa only [show A.card - 1 - d = B.card by omega] using Ų
def ß {α : Type*} : Nat → List α → List α
  | 0, x :: y :: xs => y :: x :: xs
  | i + 1, x :: xs => x :: ß i xs
  | _, l => l
lemma à {α : Type*} (i : Nat) (l : List α) : (ß i l).Perm l := by
  induction i generalizing l with
  | zero => cases l with | nil => rfl | cons a l => cases l with | nil => rfl | cons b l => exact 𝓭              a b l
  | succ i c => cases l with | nil => rfl | cons a l => exact 𝓅              a (c l)
def á : Nat → Nat → Nat
  | 0, x => 4 * (x / 4) + 2 * (x % 2) + (x / 2) % 2
  | i + 1, x => 2 * á i (x / 2) + x % 2
lemma â (i x : Nat) : á i (á i x) = x := by
  induction i generalizing x with
  | zero =>
    simp only [á]
    have a : (4 * (x / 4) + 2 * (x % 2) + x / 2 % 2) / 4 = x / 4 := by omega
    have b : (4 * (x / 4) + 2 * (x % 2) + x / 2 % 2) % 2 = x / 2 % 2 := by omega
    have c : (4 * (x / 4) + 2 * (x % 2) + x / 2 % 2) / 2 % 2 = x % 2 := by omega
    rw [a, b, c]; omega
  | succ i f =>
    simp only [á]
    have d : (2 * á i (x / 2) + x % 2) / 2 = á i (x / 2) := by omega
    have e : (2 * á i (x / 2) + x % 2) % 2 = x % 2 := by omega
    rw [d, e, f]; omega
lemma ã (i : Nat) (l : List Bool) (h : i + 2 ≤ l.length) :
    υ (ß i l) = á i (υ l) := by
  induction i generalizing l with
  | zero =>
    obtain ⟨a, b, t, rfl⟩ : ∃ a b t, l = a :: b :: t := by
      cases l with | nil => simp at h | cons a l => cases l with | nil => simp at h | cons b t => exact ⟨_, _, _, rfl⟩
    cases a <;> cases b <;> simp [ß, υ, á] <;> omega
  | succ i c =>
    cases l with
    | nil => simp at h
    | cons a t =>
      have e := c t (by simp at h; omega)
      cases a <;> simp [ß, υ, á, e, show (2 * υ t + 1) / 2 = υ t by omega]
lemma ä {α β : Type*} (f : α → β) (i : Nat) (l : List α) :
    (ß i l).map f = ß i (l.map f) := by
  induction i generalizing l with
  | zero => cases l with | nil => rfl | cons a l => cases l <;> rfl
  | succ i b => cases l with | nil => rfl | cons a l => simp [ß, b]
def å : Nat → ε → ε
  | 0, p :: q :: rs => (p % 2 + 2 * q) :: (p / 2) :: rs
  | i + 1, p :: rs => á i p :: å i rs
  | _, l => l
lemma æ {V : Type*} (G : SimpleGraph V) [γ G.Adj]
    (i : Nat) (l : List V) (h : i + 2 ≤ l.length) : φ G (ß i l) = å i (φ G l) := by
  induction i generalizing l with
  | zero =>
    obtain ⟨a, b, t, rfl⟩ : ∃ a b t, l = a :: b :: t := by
      cases l with | nil => simp at h | cons a l => cases l with | nil => simp at h | cons b t => exact ⟨_, _, _, rfl⟩
    by_cases e : G.Adj a b <;> simp [ß, å, φ, υ, e, G.adj_comm b a]
    omega
  | succ i d =>
    cases l with
    | nil => simp at h
    | cons a t =>
      have c : i + 2 ≤ t.length := by simp at h; omega
      simp only [ß, φ, ä, å, List.cons.injEq]
      exact ⟨ã i _ (by simpa using c), d t c⟩
def ç (a b : ε) : ε :=
  a.foldl (fun l i => if i + 2 ≤ l.length then å i l else l) b
def è (n : Nat) (a : ε) (m : Nat) : Nat :=
  a.foldl (fun x i => if i + 2 ≤ n then á i x else x) m
lemma é (n : Nat) (a : ε) (m : Nat) :
    è n a.reverse (è n a m) = m := by
  induction a generalizing m with
  | nil => rfl
  | cons i b c =>
    simp only [𝔢                , è, 𝔳              , 𝔴                , 𝔲             ]
    change (if i + 2 ≤ n then á i (è n b.reverse (è n b _))
      else è n b.reverse (è n b _)) = m
    rw [c]
    split_ifs <;> simp [â]
lemma ê {V : Type*} (G : SimpleGraph V) [γ G.Adj]
    (a : ε) (b c : List V) :
    ∃ base' : List V, base'.Perm b ∧
      φ G base' = ç a (φ G b) ∧
      Á G base' c = (Á G b c).map (è b.length a) := by
  induction a generalizing b with
  | nil => exact ⟨b, .refl _, rfl, by change _ = (Á G b c).map id; simp⟩
  | cons i is k =>
    by_cases l : i + 2 ≤ b.length
    · obtain ⟨f, g, h, j⟩ := k (ß i b)
      have d : (ß i b).length = b.length := (à i b).length_eq
      refine ⟨f, g.trans (à ..), ?_, ?_⟩
      · simpa [ç, Ä, l, æ G i b l] using h
      · rw [j, d]
        have e : Á G (ß i b) c = (Á G b c).map (á i) := by
          simp only [Á, 𝓥           ]
          apply 𝒷                  ; intro u _
          simp only [𝓆                , ä]; exact ã i _ (by simpa using l)
        rw [e, 𝓥           ]
        apply 𝒷                  ; intro x _; simp [è, l]
    · obtain ⟨f, g, h, j⟩ := k b
      refine ⟨f, g, by simpa [ç, Ä, l] using h, ?_⟩
      rw [j]; apply 𝒷                  ; intro x _; simp [è, l]
lemma ë {V : Type*} (G : SimpleGraph V) [γ G.Adj]
    (a : ε) (l : List V) : ∃ b, b.Perm l ∧ φ G b = ç a (φ G l) := by
  obtain ⟨b, c, d, _⟩ := ê G a l []; exact ⟨b, c, d⟩
lemma ì (g : ε) : (ω g).length = g.length := by
  have b (a : ε) (m : Nat) : (ψ m a).length = a.length := by
    induction a generalizing m with | nil => rfl | cons _ _ c => simp [ψ, c]
  induction g with | nil => rfl | cons _ _ c => simp [ω, b, c]
lemma í (a : ε) (m : Nat) : (ψ m a).sum = a.sum + χ a.length m := by
  induction a generalizing m with | nil => rfl | cons _ _ b => simp [ψ, χ, b]; omega
def î : ε → Nat
  | [] => 0
  | m :: t => χ t.length m + î t
lemma ï (a : ε) : (ω a).sum = 2 * î a := by
  induction a with | nil => rfl | cons m t b => simp [ω, î, í, ì, b]; omega
lemma ð (n a j : Nat) : χ (j + n) (2 ^ j * a) = χ n a := by
  induction j with
  | zero => simp
  | succ j b =>
    have e : 2 ^ (j + 1) * a = 2 * (2 ^ j * a) := by rw [pow_succ]; ring
    rw [𝓿           , χ, e]; simp [b]
lemma ñ (d n : Nat) : χ (d + n) (2 ^ d - 1) = d := by
  induction d with
  | zero =>
    have h (t : Nat) : χ t 0 = 0 := by induction t with | zero => rfl | succ _ a => simp [χ, a]
    simp [h]
  | succ d a =>
    have hp : 0 < 2 ^ d := 𝓸               _
    have split : 2 ^ (d + 1) - 1 = 2 * (2 ^ d - 1) + 1 := by rw [pow_succ]; omega
    rw [𝓿           , χ, split, show (2 * (2 ^ d - 1) + 1) / 2 = 2 ^ d - 1 by omega, a]; omega
lemma ò (a : ε) : (Λ a).length = a.length := by
  induction a with | nil => rfl | cons _ _ b => simp [Λ, b]
lemma ó (c b : ε) :
    î (Ξ c b) = c.length + (c.map (χ b.length)).sum + î b := by
  have h (d : ε) : î (Λ d ++ b) = (d.map (χ b.length)).sum + î b := by
    induction d with
    | nil => simp [Λ]
    | cons a d e => simp [Λ, î, ò, ð, e, 𝓺            ]
  simp [Ξ, î, ò, ñ, h, 𝓺            ]
def ô : Nat → Nat → ε
  | 0, _ => []
  | k + 1, v => (v % 16) :: ô k (v / 16)
def õ : ε := [3, 2, 6, 3, 2, 2, 1, 0]
def ö : ε := [3, 12, 9, 3, 2, 2, 1, 0]
def ø : ε := [3, 2, 2, 1, 0]
def ù : List (ε × ε) := [([1,2,1,0],ô 1 0x2),(1::2::ø,ô 2 0x42),(1::4::ø,ô 4 0x4523),(1::8::ø,ô 6 0x453234),(1::9::ø,ô 2 0x42),(1::12::ø,ô 8 0x45342345),(1::16::ø,ô 8 0x45342345),(1::17::ø,ô 4 0x4523),(1::18::ø,ô 6 0x453234),([3,2,2,3,2,1,0],ô 19 0x4345234512345012345),([3,2,4,3,2,1,0],ô 18 0x434523451234012345),([3,2,6,3,2,1,0],ô 16 0x3423451234012345),([3,2,10,1,1,1,0],ô 16 0x3423451234501234),([3,4,8,3,2,1,0],ô 16 0x4345234512301234),([3,4,9,1,1,1,0],ô 8 0x52312012),([3,4,9,3,2,1,0],ô 14 0x34234512301234),(3::4::9::ø,ô 2 0x53),([3,8,8,3,2,1,0],ô 15 0x434523451230123),([3,8,9,1,1,1,0],ô 12 0x234512012345),([3,8,9,3,2,1,0],ô 13 0x3423451230123),(3::8::17::ø,ô 4 0x5634),([3,10,8,1,1,1,0],ô 11 0x32341230123),([3,10,10,1,1,1,0],ô 12 0x545342123012),([3,12,8,3,2,1,0],ô 10 0x3234123012),([3,12,9,1,0,1,0],ô 2 0x51),(3::12::17::ø,ô 2 0x64),([3,16,9,1,1,1,0],ô 5 0x23450),(3::16::18::ø,ô 6 0x564345),([3,18,10,1,1,1,0],ô 7 0x5453451),(3::18::18::ø,ô 4 0x6453),(3::24::16::ø,ô 9 0x564534561),(3::24::17::ø,ô 8 0x56453456),(3::24::18::ø,ô 10 0x6564563456),(7::24::66::137::ö,ô 13 0x9a78453452340),(7::24::130::145::ö,ô 16 0x9a87894534523450),(7::24::146::145::ö,ô 3 0x975),(7::24::194::129::õ,ô 3 0xa82),(7::24::194::129::ö,ô 19 0x9a89789a54534523450),(7::24::194::137::õ,ô 3 0xa82),(7::24::194::137::ö,ô 48 0xa89786756789a45678934567234567812345678901234567),(7::24::194::145::ö,ô 47 0xa89786756789a4567893456782345678123456780123456),(7::36::132::146::õ,ô 2 0x64),(7::36::140::146::õ,ô 2 0x64),(7::36::196::130::õ,ô 5 0xa8642),(7::36::196::134::õ,ô 5 0xa8642),(7::36::196::146::õ,ô 2 0x64),(7::260::140::144::õ,ô 26 0x9a89789a678956789a45678912),(7::260::140::145::õ,ô 34 0x9a89789a67856784563452312345601234),(7::260::140::146::õ,ô 19 0x9a86789434523410123),(7::260::268::145::õ,ô 32 0xa8645345678923456789a10123456789),(7::260::268::145::ö,ô 3 0x975),(7::264::146::144::õ,ô 28 0xa9a89a789a678956789a45678912),(7::264::146::145::õ,ô 21 0x9a8678943456234101234),(7::264::146::146::õ,ô 32 0x9a89789a678567845634523123450123),(7::264::274::146::õ,ô 34 0xa896745345678923456789a10123456789),(7::280::146::144::õ,ô 27 0x9a89789a678956789a456789212),(7::280::146::146::õ,ô 3 0x641),(7::280::194::129::õ,ô 36 0xa86453456789a23456789a1230123456789a),(7::280::194::144::õ,ô 27 0x9a89789a678956789a456789212),(7::280::194::145::õ,ô 36 0xa86453456789a23456789a1230123456789a),(7::280::194::146::õ,ô 28 0xa9a89a789a678956789a45678912),(7::280::274::146::õ,ô 6 0xa86421),(7::292::196::130::õ,ô 38 0xa8967453456789a23456789a1230123456789a),(7::292::196::134::õ,ô 2 0x64),(7::292::196::144::õ,ô 29 0xa9a89a789a678956789a456789212),(7::292::196::145::õ,ô 26 0x9a89789a678956789a45678912),(7::292::196::146::õ,ô 38 0xa8967453456789a23456789a1230123456789a),(7::292::268::145::õ,ô 4 0xa821),(7::292::268::145::ö,ô 3 0x975),(7::384::258::134::õ,ô 26 0x9a89789a6789a56789a456789a),(7::384::258::134::ö,ô 23 0x8456789a345678923456780),(7::384::260::137::õ,ô 28 0xa9a89a789a6789a56789a456789a),(7::384::260::145::ö,ô 27 0xa89a7456789a345678923456780),(7::384::264::137::ö,ô 28 0xa8978456789a3456789234567890),(7::384::268::137::õ,ô 27 0x9a89789a6789a56789a456789a2),(7::384::268::137::ö,ô 43 0xa89a786756784567834567892345671234501234567),(7::384::268::145::õ,ô 27 0x9a89789a6789a56789a456789a2),(7::384::268::145::ö,ô 42 0xa89a78675678456783456782345671234560123456),(7::384::274::146::õ,ô 29 0xa9a89a789a6789a56789a456789a2),(7::384::274::148::ö,ô 28 0xa9a89a7896789a56789a456789a2),(7::384::276::145::ö,ô 26 0xa989a789a6789a56789456789a),(7::388::258::134::õ,ô 32 0x9a878967856745634523412345601234),(7::388::260::137::õ,ô 25 0x9a896789a4534562341201234),(7::388::260::145::ö,ô 27 0xa989a789a6789a56789456789a1),(7::388::264::137::ö,ô 28 0xa9a89a7896789a56789a456789a1),(7::388::268::137::õ,ô 4 0xa821),(7::388::268::145::õ,ô 32 0xa8645345678923456789a10123456789),(7::388::268::145::ö,ô 3 0x975),(7::388::274::146::õ,ô 26 0x9a89789a6789a56789a456789a),(7::388::274::148::ö,ô 29 0xa9a89a7896789a56789a456789a12),(7::388::276::145::ö,ô 27 0xa989a789a6789a56789456789a1),(7::392::258::134::õ,ô 23 0x9a896789a45345234120123),(7::392::260::137::õ,ô 30 0x9a8789678567456345234123450123),(7::392::268::137::õ,ô 7 0xa864212),(7::392::268::145::õ,ô 28 0xa9a89a789a6789a56789a456789a),(7::392::274::146::õ,ô 34 0xa896745345678923456789a10123456789),([15,304,164,162,82,3,2,9,1,1,1,0],ô 33 0xa9786756345623456789123456789a012),(15::304::196::138::73::1::6::ø,ô 6 0xa82312),(15::584::392::268::145::õ,ô 2 0x75)]
def ú (g : ε) : ε := (ù.find? (fun p => p.1 == g)).map Prod.snd |>.getD []
def û (g : ε) : ε := ç (ú g) g
lemma ü {V : Type*} (G : SimpleGraph V) [γ G.Adj] (l : List V) :
    ∃ l', l'.Perm l ∧ φ G l' = û (φ G l) := ë G _ l
def ý (k d : Nat) (b cs : ε) : Prop :=
  cs.length = d ∧ (∀ x ∈ cs, x ∈ Θ k d b) ∧ Δ k (Γ b) cs = true
lemma þ {V : Type*} [δ V] (G : SimpleGraph V) [γ G.Adj]
    (a : G.CliqueFree 3) (A : Finset V) (b : A.Nonempty) (c : Nat) (f : σ G A 6)
    (g : A.Nonempty → ∃ x ∈ A, (A.filter (G.Adj x)).card ≤ c) :
    ∃ (r : V) (i j : List V) (d : Nat),
      (r :: i ++ j).Nodup ∧ (r :: i ++ j).toFinset = A ∧
      (∀ x ∈ i, G.Adj r x) ∧ (∀ x ∈ j, ¬ G.Adj r x) ∧
      i.length = d ∧ d ≤ c ∧
      (Á G j i).Pairwise (· ≤ ·) ∧
      φ G j ∈ À û 5 (A.card - 1 - d) 4 ∧
      ý 6 d (φ G j) (Á G j i) ∧
      φ G (r :: i ++ j) = Ξ (Á G j i) (φ G j) := by
  obtain ⟨r, Y, Z⟩ := A.exists_min_image (fun x => (A.filter (G.Adj x)).card) b
  let N := A.filter (G.Adj r); let B := A \ insert r N; let d := N.card
  have k : r ∉ N := by simp [N]
  have l : N ⊆ A := 𝒯                    ..
  have m : B ⊆ A := 𝓨                  
  have hu' : d ≤ c := by obtain ⟨x, P, n⟩ := g b; exact (Z x P).trans n
  have hBcard : B.card + d + 1 = A.card := by
    have n := 𝓒                                  (𝒻                    Y l)
    rw [𝒰                            k] at n; change B.card + (d + 1) = A.card at n; omega
  have o : r ∉ B := by simp [B]
  have p : ∀ x ∈ B, ¬ G.Adj r x := fun x P v =>
    (𝒹.mp                P).2 (𝓠                        (𝒬.mpr                 ⟨(𝒹.mp                P).1, v⟩))
  have q : σ G B 5 := by
    intro S Q R
    have t : r ∉ S := fun h => o (Q h)
    have u : Gᶜ.IsClique (insert r S : Finset V) := by
      rw [𝓀                , SimpleGraph.isClique_insert_of_notMem t]
      exact ⟨R, fun x P => ⟨fun e => t (e ▸ P), p x (Q P)⟩⟩
    have n := f (insert r S) (𝒻                    Y (Q.trans m)) u
    rw [𝒰                            t] at n; omega
  obtain ⟨j, Š, š, Ţ⟩ := Þ G a û (ü G) 5 B 4 q
    (by rintro ⟨x, P⟩; have := q (B.filter (G.Adj x)) (𝒯                    ..) (Ó G a B x); exact ⟨x, P, by omega⟩)
  obtain ⟨i, ţ, Ť, ť⟩ := Û G N j
  have v : ∀ x ∈ i, G.Adj r x := fun x P => (𝒬.mp                 (Ť ▸ 𝒜.mpr                 P)).2
  have w : ∀ x ∈ j, ¬ G.Adj r x := fun x P => p x (š ▸ 𝒜.mpr                 P)
  have z : i.length = d := by rw [← 𝒦                           ţ, Ť]
  have C : (r :: i ++ j).Nodup := by
    apply 𝒱.mpr              ; refine ⟨?_, 𝒴.mpr                 ⟨ţ, Š, fun x P y T e => w y T (e ▸ v x P)⟩⟩
    change r ∉ i ++ j; rw [𝒳              , not_or]
    exact ⟨fun h => k (Ť ▸ 𝒜.mpr                 h), fun h => o (š ▸ 𝒜.mpr                 h)⟩
  have D : (r :: i ++ j).toFinset = A := by
    ext x; simp only [𝓯                 , 𝓩                   , Ť, š, B, N, 𝓊                , 𝓰               , 𝒹               , 𝒬                ]
    by_cases Ũ : x = r
    · subst Ũ; simp [Y]
    · by_cases ũ : x ∈ A <;> by_cases Ū : G.Adj r x <;> simp [Ũ, ũ, Ū]
  have E : Gᶜ.IsClique (i.toFinset : Set V) := by
    rw [G.isClique_compl]; intro x P y T U
    exact G.isIndepSet_neighborSet_of_triangleFree a r (v x (𝒜.mp                 P)) (v y (𝒜.mp                 T)) U
  have F : ∀ s ∈ Á G j i, s ∈ Θ 6 d (φ G j) := by
    intro s W; obtain ⟨x, P, rfl⟩ := 𝒩.mp            W
    have I : x ∈ N := Ť ▸ 𝒜.mpr                 P
    have J : A.filter (G.Adj x) = insert r (B.filter (G.Adj x)) := by
      ext y; simp only [𝒬                , 𝓊                , 𝒹               , B, N]
      constructor
      · rintro ⟨Ŧ, ŧ⟩; by_cases ū : y = r
        · exact Or.inl ū
        · exact Or.inr ⟨⟨Ŧ, not_or.mpr ⟨ū, fun X => G.isIndepSet_neighborSet_of_triangleFree a r (v x P) X.2 ŧ.ne ŧ⟩⟩, ŧ⟩
      · rintro (rfl | ⟨⟨Ŧ, _⟩, ŧ⟩); exact ⟨Y, (v x P).symm⟩; exact ⟨Ŧ, ŧ⟩
    have t : r ∉ B.filter (G.Adj x) := fun h => o (𝒬.mp                 h).1
    have K := Z x (l I); have L := f (A.filter (G.Adj x)) (𝒯                    ..) (Ó G a A x)
    rw [J, 𝒰                            t] at K L
    have M := Ñ G j Š (j.toFinset.filter (G.Adj x)) (𝒯                    ..) (Ó G a _ x)
    change υ (j.map fun y => decide (G.Adj x y)) ∈ _; rw [Ð]
    exact 𝒩.mpr            ⟨_, 𝒥.mpr               ⟨M, by simp [š, 𝒶         , 𝒵         ]; dsimp only [d, N] at *; omega⟩, rfl⟩
  have O := Ô G A 6 f i j (𝒱.mp               C).2
    (fun x P => D ▸ 𝒜.mpr                 (.tail _ (𝒜.mp                 P))) E
  exact ⟨r, i, j, d, C, D, v, w, z, hu', ť,
    by simpa only [show A.card - 1 - d = B.card by omega] using Ţ,
    ⟨by simp [Á, z], F, O⟩, Ú G r i j v w a⟩
def ÿ : ε := [15, 560, 388, 274, 146, 3, 2, 6, 3, 2, 2, 1, 0]
def Ā : ε := [7, 24, 130, 145, 3, 2, 6, 3, 2, 2, 1, 0]
def ā : ε := [7, 24, 146, 145, 3, 2, 6, 3, 2, 2, 1, 0]
def Ă : ε := [7, 24, 194, 145, 3, 2, 6, 3, 2, 2, 1, 0]
def ă : ε := [7, 280, 146, 145, 3, 2, 6, 3, 2, 2, 1, 0]
def Ą : ε := [7, 280, 194, 137, 3, 2, 6, 3, 2, 2, 1, 0]
def ą : ε := [7, 24, 98, 137, 3, 12, 9, 3, 2, 2, 1, 0]
def Ć : ε := [7, 132, 268, 137, 3, 12, 9, 3, 2, 2, 1, 0]
def ć : ε := [7, 196, 268, 137, 3, 12, 9, 3, 2, 2, 1, 0]
def Ĉ : ε := [7, 388, 258, 134, 3, 12, 9, 3, 2, 2, 1, 0]
def ĉ : ε := [7, 388, 268, 137, 3, 12, 9, 3, 2, 2, 1, 0]
def Ċ : ε := [15, 296, 196, 140, 73, 1, 6, 3, 2, 2, 1, 0]
def ċ : ε := [15, 352, 196, 146, 82, 3, 10, 10, 1, 0, 1, 0]
def Č : List (ε) := [Ā, ā, Ă, ă, Ą, ą, Ć, ć, Ĉ, ĉ, Ċ, ċ]
set_option maxRecDepth 24000 in set_option maxHeartbeats 30000000 in
theorem č : (À û 5 13 4).all (fun b => decide (b = ÿ)) = true := by decide +kernel
set_option maxRecDepth 24000 in set_option maxHeartbeats 30000000 in
theorem Ď : (À û 5 12 4).all (fun b => decide (b ∈ Č)) = true := by decide +kernel
def ď : Nat → Nat → List (Nat × Nat) → List ((Nat × Nat) × Nat)
  | _, _, [] => []
  | 0, _, p :: ps => (p, 1) :: ď 0 0 ps
  | base, v, p :: ps =>
    let w := v % base
    let rest := ď base (v / base) ps
    if w == 0 then rest else (p, w) :: rest
lemma Đ (a v : Nat) (c : List (Nat × Nat)) :
    ∀ w ∈ ď a v c, w.1 ∈ c := by
  induction c generalizing v with
  | nil => intro _ h; cases a <;> simp [ď] at h
  | cons p c e =>
    cases a with
    | zero =>
      intro w d; simp [ď] at d
      rcases d with rfl | h; exact .head _; exact .tail _ (e 0 w h)
    | succ b =>
      intro w d; simp only [ď] at d
      split at d
      · exact .tail _ (e (v / (b + 1)) w d)
      · rcases 𝓁.mp             d with rfl | h; exact .head _; exact .tail _ (e (v / (b + 1)) w h)
def đ : List ((Nat × Nat) × Nat) → Nat → Nat → Nat
  | [], _, acc => acc
  | (p, w) :: ws, x, acc => đ ws x (if x &&& p.1 == 0 then acc + w else acc)
def Ē (k : Nat) : List ((Nat × Nat) × Nat) → Nat → Nat
  | [], acc => acc
  | (p, w) :: ws, acc => Ē k ws (acc + (k - 1 - p.2) * w)
lemma ē (W : List ((Nat × Nat) × Nat)) (x a : Nat) : đ W x a = a + đ W x 0 := by
  induction W generalizing a with
  | nil => simp [đ]
  | cons b ws c =>
    rcases b with ⟨p, w⟩; simp only [đ, 𝓎           ]; split
    · rw [c, c (a := w)]; omega
    · rw [c]
lemma Ĕ (k : Nat) (W : List ((Nat × Nat) × Nat)) (a : Nat) : Ē k W a = a + Ē k W 0 := by
  induction W generalizing a with
  | nil => simp [Ē]
  | cons b ws c =>
    rcases b with ⟨p, w⟩; simp only [Ē, 𝓎           ]; rw [c, c (a := (k - 1 - p.2) * w)]; omega
lemma ĕ (a : (Nat × Nat) × Nat) (W : List ((Nat × Nat) × Nat)) (b : ε) :
    (b.map (fun x => đ (a :: W) x 0)).sum =
      (b.filter (fun x => x &&& a.1.1 == 0)).length * a.2 + (b.map (fun x => đ W x 0)).sum := by
  induction b with
  | nil => simp
  | cons x b c =>
    rcases a with ⟨p, w⟩
    simp only [𝒿            , 𝓌            , 𝔵               ]
    change đ ((p, w) :: W) x 0 + (b.map (fun y => đ ((p, w) :: W) y 0)).sum = _
    rw [c]; simp only [đ]
    by_cases h : (x &&& p.1 == 0) = true
    · simp only [h, ↓reduceIte, 𝓎           , 𝒸               , 𝓾           ]
      rw [ē W x w]; omega
    · simp only [h, 𝓉                 , ↓reduceIte]; omega
lemma Ė (k : Nat) (b a : ε) (W : List ((Nat × Nat) × Nat))
    (c : ∀ w ∈ W, w.1 ∈ Γ b) (d : Δ k (Γ b) a = true) :
    (a.map (fun x => đ W x 0)).sum ≤ Ē k W 0 := by
  induction W with
  | nil =>
    have e : ∀ l : ε, (l.map (fun x => đ [] x 0)).sum = 0 := by
      intro l; induction l with | nil => rfl | cons _ _ g => simp only [𝒿            , 𝓌            , đ]; exact (𝓎            _).trans g
    simp [Ē, e]
  | cons h W g =>
    rcases h with ⟨p, w⟩
    have hm := 𝒵.mp          (𝒢.mp                d p (c (p, w) (.head _)))
    have hle := 𝓑                    w (show (a.filter (fun x => x &&& p.1 == 0)).length ≤ k - 1 - p.2 by omega)
    have hsub := g (fun t f => c t (.tail _ f))
    rw [ĕ, Ē, Ĕ]; dsimp only at *; omega
def ė (f : Nat → Bool) (x : Nat) : Nat := (f x).toNat
lemma Ę (b : ε) (f : Nat → Bool) (a d e : Nat)
    (W : List ((Nat × Nat) × Nat)) (g : ε)
    (h : ∀ x ∈ g, e ≤ χ b.length x * a + ė f x * d + đ W x 0) :
    g.length * e ≤ (g.map (χ b.length)).sum * a +
      (g.map (ė f)).sum * d + (g.map (fun x => đ W x 0)).sum := by
  induction g with
  | nil => simp
  | cons c g j =>
    have hh := j (fun x i => h x (.tail _ i)); have hc := h c (.head _)
    simp only [𝒸               , 𝓾           , 𝒿            , 𝓌            , Nat.add_mul]; omega
def ę (b : ε) (d a : Nat) (f : Nat → Bool) (c e g h i v : Nat) : Bool :=
  let j := (Γ b).filter (fun p => Nat.ble 2 p.2 && Nat.ble p.2 4)
  let W := ď i v j
  (Θ 6 d b).all (fun x => Nat.ble h (χ b.length x * e + ė f x * g + đ W x 0)) &&
    Nat.blt ((a - î b - d) * e + c * g + Ē 6 W 0) (d * h)
lemma Ě (b a : ε) (d c : Nat) (ext : ý 6 d b a)
    (f : Nat → Bool) (e g h i j v : Nat)
    (k : ę b d c f e g h i j v = true)
    (l : (a.map (ė f)).sum ≤ e) : c < î (Ξ a b) := by
  by_contra! A
  obtain ⟨s, t, u⟩ := ext
  obtain ⟨y, z⟩ := 𝒞.mp                    k
  let m := (Γ b).filter (fun p => Nat.ble 2 p.2 && Nat.ble p.2 4)
  let W := ď j v m
  have n : ∀ w ∈ W, w.1 ∈ Γ b := fun w q => (𝒥.mp               (Đ j v m w q)).1
  have hup := Ė 6 b a W n u
  have o := Ę b f g h i W a (fun x r => 𝒶.mp          (𝒢.mp                y x (t x r)))
  rw [ó, s] at A
  have he := 𝓑                    g (show (a.map (χ b.length)).sum ≤ c - î b - d by omega)
  have hf := 𝓑                    h l
  have hlt := 𝒵.mp          z
  dsimp only [W, m] at *; rw [s] at o; omega
lemma ě (f : Nat → Bool) (a : ε) :
    (a.map (ė f)).sum + (a.map (ė (fun x => !f x))).sum = a.length := by
  induction a with
  | nil => rfl
  | cons c a b => cases h : f c <;> simp [ė, h] at b ⊢ <;> omega
lemma Ĝ (a : ε) : (a.map (ė (fun _ => false))).sum ≤ 0 := by
  induction a with | nil => exact 𝔁           0 | cons _ _ b => simpa [ė] using b
def ĝ (b : ε) (d a : Nat) : Bool :=
  let W := ď 0 0 ((Γ b).filter (fun p => p.2 == 4))
  (Θ 6 d b).all (fun x => Nat.ble a (đ W x 0)) && Nat.blt (Ē 6 W 0) (d * a)
set_option maxRecDepth 24000 in set_option maxHeartbeats 30000000 in
theorem Ğ : (ĝ ÿ 4 11 && ĝ Ā 5 7) = true := by decide +kernel
def ğ : List (ε × Nat × Nat × Nat × Nat) := [(ā, 8, 0xc0504000ac4200001a000000000054300040800b180200000000003108081a000001401140190000000403000000000002000000, 9, 65), (Ă, 4, 0x142200a300014000000243003028c00000000c100c0800003020000010000000000000, 3, 23), (ă, 8, 0x210e06001008c00005000000000008942006045110000000210c0623000400001100109042018000400000000003000000, 8, 59), (Ą, 2, 0x6d0d218001f15e0030a30151120000200, 3, 21), (ą, 4, 0xa2080220028000000208022028a00000000a108a8000010940000800000000000, 5, 32), (Ć, 4, 0x62080224008800000282020401280200000490985000018840004200104000000, 4, 31), (ć, 2, 0x2485060006985800a18000800400100, 9, 34), (Ĉ, 2, 0x3685868006d034402a11402a002400800, 2, 17), (ĉ, 4, 0x85200880052000000a820012020000080884000008840004200020000000, 17, 67), (Ċ, 1, 0x0, 1, 3), (ċ, 1, 0x0, 1, 3)]
set_option maxRecDepth 24000 in set_option maxHeartbeats 30000000 in
theorem Ġ : (Č.all (fun b => decide (b = Ā) || decide (21 ≤ î b)) && Č.all (fun b => decide (b = Ā) || ğ.any (fun t => t.1 == b))) = true := by decide +kernel
lemma ġ (G : SimpleGraph (Fin 18)) [γ G.Adj] : ¬ (G.CliqueFree 3 ∧ Gᶜ.CliqueFree 6) := by
  rintro ⟨R, Q⟩
  let U : Finset (Fin 18) := 𝓏          
  have b : σ G U 6 := fun I _ L => by by_contra! h; exact (Q.mono h) I ⟨L, rfl⟩
  have f : U.Nonempty → ∃ x ∈ U, (U.filter (G.Adj x)).card ≤ 5 := fun _ =>
    ⟨0, mem_univ _, by have := ζ G R Q 0; simpa [U, ← G.neighborFinset_eq_filter] using 𝓍                 this⟩
  obtain ⟨r, T, V, d, X, Y, _, Z, _, hd5, _, Š, š, Ţ⟩ := þ G R U (by simp [U]) 5 b f
  have g := (𝒴.mp                 (𝒱.mp               X).2).2.1
  have hBlen : V.length = 17 - d := by
    have i := congrArg 𝓘           Y
    simp only [𝒦                           X, 𝓈                 , 𝒸               ] at i
    simp only [U, card_univ, 𝒾               ] at i; omega
  have j : σ G V.toFinset 5 := by
    intro S M L
    have k : r ∉ V.toFinset := by simp only [𝒜                ]; have := (𝒱.mp               X).1; simp [𝒳              ] at this; exact this.2
    have m : r ∉ S := fun h => k (M h)
    have n : Gᶜ.IsClique (insert r S : Finset (Fin 18)) := by
      rw [𝓀                , SimpleGraph.isClique_insert_of_notMem m]
      exact ⟨L, fun x N => ⟨fun e => m (e ▸ N), Z x (𝒜.mp                 (M N))⟩⟩
    have := b (insert r S) (subset_univ _) n; rw [card_insert_of_notMem m] at this; omega
  have hB13 : V.length ≤ 13 := by rw [← 𝒦                           g]; exact τ G R _ j
  rcases (show d = 4 ∨ d = 5 by omega) with rfl | rfl
  · have o : φ G V = ÿ := of_decide_eq_true (𝒢.mp                č _ (by simpa [U] using Š))
    rw [o] at š
    have q := (𝒞.mp                    Ğ).1; unfold ĝ at q; obtain ⟨ţ, Ť⟩ := 𝒞.mp                    q
    let W := ď 0 0 ((Γ ÿ).filter (fun p => p.2 == 4))
    have u := Ė 6 ÿ _ W (fun w O => (𝒥.mp               (Đ 0 0 _ w O)).1) š.2.2
    have v := Ę ÿ (fun _ => false) 0 0 11 W _ (fun x N => by
      have := 𝒶.mp          (𝒢.mp                ţ x (š.2.1 x N)); dsimp only [W] at *; omega)
    have y := 𝒵.mp          Ť; dsimp only [W] at *; rw [š.1] at v; omega
  · have z : φ G V ∈ Č := of_decide_eq_true (𝒢.mp                Ď _ (by simpa [U] using Š))
    have A : ∀ x : Fin 18, G.degree x ≤ 5 := fun x => 𝓍                 (ζ G R Q x)
    have B : (ω (φ G (r :: T ++ V))).sum ≤ 90 := by
      rw [Ë]
      have i : (r :: T ++ V).map (Â G (r :: T ++ V)) = (r :: T ++ V).map (fun x => G.degree x) := by
        apply 𝒷                  ; intro x _; rw [Ì G X, Y]; simp [U, ← G.neighborFinset_eq_filter]
      rw [i, ← 𝓖                 _ X, Y]
      calc ∑ x ∈ U, G.degree x ≤ ∑ _x ∈ U, 5 := sum_le_sum fun x _ => A x
        _ = 90 := by simp [U]
    have C : î (Ξ (Á G V T) (φ G V)) ≤ 45 := by
      have := ï (φ G (r :: T ++ V)); rw [Ţ] at this B; omega
    have hge20 : 20 ≤ ((Á G V T).map (χ (φ G V).length)).sum := by
      have D : ∀ c ∈ Á G V T, 4 ≤ χ (φ G V).length c := by
        intro c P; have E := š.2.1 c P
        rw [Θ, 𝒩           ] at E; obtain ⟨⟨s, sz⟩, hsf, rfl⟩ := E
        have F := 𝒞.mp                    (𝒥.mp               hsf).2
        have := 𝒶.mp          F.1; have := 𝒵.mp          F.2
        rw [Ò _ _ (𝒥.mp               hsf).1]; omega
      have J : ∀ l : ε, (∀ c ∈ l, 4 ≤ χ (φ G V).length c) →
          4 * l.length ≤ (l.map (χ (φ G V).length)).sum := by
        intro l; induction l with | nil => simp | cons a t ť => intro h; have := h a (.head _); have := ť (fun c Q => h c (.tail _ Q)); simp; omega
      have := J _ D; rw [š.1] at this; omega
    have heb20 : î (φ G V) ≤ 20 := by rw [ó, š.1] at C; omega
    have K : φ G V = Ā := by
      rcases 𝓮.mp                   (𝒢.mp                (𝒞.mp                    Ġ).1 _ z) with h | h
      · exact of_decide_eq_true h
      · have := of_decide_eq_true h; omega
    rw [K] at š
    have q := (𝒞.mp                    Ğ).2; unfold ĝ at q; obtain ⟨ţ, Ť⟩ := 𝒞.mp                    q
    let W := ď 0 0 ((Γ Ā).filter (fun p => p.2 == 4))
    have u := Ė 6 Ā _ W (fun w O => (𝒥.mp               (Đ 0 0 _ w O)).1) š.2.2
    have v := Ę Ā (fun _ => false) 0 0 7 W _ (fun x N => by
      have := 𝒶.mp          (𝒢.mp                ţ x (š.2.1 x N)); dsimp only [W] at *; omega)
    have y := 𝒵.mp          Ť; dsimp only [W] at *; rw [š.1] at v; omega
set_option maxRecDepth 24000 in set_option maxHeartbeats 50000000 in
theorem Ģ :
(    ę ÿ 3 39 (fun _ => false) 0 1 0 8 2 0x842200000408020200040004008200004000000000 &&
    ę Ā 4 39 (fun x => x &&& 2048 == 0) 2 6 27 71 16 0x1608000083060000000210000000000000035000130000208000730610700000000000000520200001021000080000000000808000500000800000000000000000000000000000000 &&
    ę Ā 4 39 (fun x => !(x &&& 2048 == 0)) 1 19 9 144 16 0xb808b0b00009a0c80000004700000000000000db0006d00004080006d0b80000000000000000b404000040870000d000000000040b000b00400000000000000000000000000000000000 &&
    ğ.all (fun t => ę t.1 4 39 (fun _ => false) 0 t.2.2.2.1 0 t.2.2.2.2 t.2.1 t.2.2.1)) = true := by decide +kernel
theorem ģ (G : SimpleGraph (Fin 17)) [γ G.Adj]
    (a : G.CliqueFree 3) (b : Gᶜ.CliqueFree 6) : 40 ≤ G.edgeFinset.card := by
  by_contra! hsmall
  let U : Finset (Fin 17) := 𝓏          
  have c : σ G U 6 := fun I _ D => by by_contra! h; exact (b.mono h) I ⟨D, rfl⟩
  have f : U.Nonempty → ∃ x ∈ U, (U.filter (G.Adj x)).card ≤ 4 := by
    intro _; by_contra! W
    have g : ∀ x : Fin 17, 5 ≤ G.degree x := fun x => by
      have i := W x (mem_univ _); simp only [U, ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree] at i; omega
    have w := sum_le_sum (s := U) (fun x _ => g x); have j := G.sum_degrees_eq_twice_card_edges; simp [U] at w; omega
  obtain ⟨r, J, K, d, L, M, _, N, _, hd4, _, O, P, Q⟩ := þ G a U (by simp [U]) 4 c f
  have k := (𝒴.mp                 (𝒱.mp               L).2).2.1
  have l : σ G K.toFinset 5 := by
    intro S E D
    have m : r ∉ K.toFinset := by simp only [𝒜                ]; have := (𝒱.mp               L).1; simp [𝒳              ] at this; exact this.2
    have n : r ∉ S := fun h => m (E h)
    have o : Gᶜ.IsClique (insert r S : Finset (Fin 17)) := by
      rw [𝓀                , SimpleGraph.isClique_insert_of_notMem n]
      exact ⟨D, fun x F => ⟨fun e => n (e ▸ F), N x (𝒜.mp                 (E F))⟩⟩
    have := c (insert r S) (subset_univ _) o; rw [card_insert_of_notMem n] at this; omega
  have hBlen : K.length = 16 - d := by
    have p := congrArg 𝓘           M
    simp only [𝒦                           L, 𝓈                 , 𝒸               ] at p
    simp only [U, card_univ, 𝒾               ] at p; omega
  have hB13 : K.length ≤ 13 := by rw [← 𝒦                           k]; exact τ G a _ l
  have h40 : 40 ≤ î (Ξ (Á G K J) (φ G K)) := by
    have p := 𝒞.mp                    Ģ
    have q := 𝒞.mp                    p.1
    have u := 𝒞.mp                    q.1
    rcases (show d = 3 ∨ d = 4 by omega) with rfl | rfl
    · have v : φ G K = ÿ := of_decide_eq_true (𝒢.mp                č _ (by simpa [U] using O))
      rw [v] at P ⊢
      exact Ě ÿ _ 3 39 P (fun _ => false) 0 1 0 8 2 0x842200000408020200040004008200004000000000 u.1 (Ĝ _)
    · have y : φ G K ∈ Č := of_decide_eq_true (𝒢.mp                Ď _ (by simpa [U] using O))
      by_cases T : φ G K = Ā
      · rw [T] at P ⊢
        by_cases V : ((Á G K J).map (ė (fun x => x &&& 2048 == 0))).sum ≤ 2
        · exact Ě Ā _ 4 39 P (fun x => x &&& 2048 == 0) 2 6 27 71 16 0x1608000083060000000210000000000000035000130000208000730610700000000000000520200001021000080000000000808000500000800000000000000000000000000000000 u.2 V
        · apply Ě Ā _ 4 39 P (fun x => !(x &&& 2048 == 0)) 1 19 9 144 16 0xb808b0b00009a0c80000004700000000000000db0006d00004080006d0b80000000000000000b404000040870000d000000000040b000b00400000000000000000000000000000000000 q.2
          have z := ě (fun x => x &&& 2048 == 0) (Á G K J); rw [P.1] at z; omega
      · have A := 𝒢.mp                (𝒞.mp                    Ġ).2 _ y
        rcases 𝓮.mp                   A with h | h
        · exact (T (of_decide_eq_true h)).elim
        obtain ⟨t, R, B⟩ := 𝓃.mp                h
        have B : t.1 = φ G K := beq_iff_eq.mp B
        rw [← B] at P ⊢
        exact Ě t.1 _ 4 39 P (fun _ => false) 0 t.2.2.2.1 0 t.2.2.2.2 t.2.1 t.2.2.1 (𝒢.mp                p.2 t R) (Ĝ _)
  have C : ω (φ G (r :: J ++ K)) = (r :: J ++ K).map (fun x => G.degree x) := by
    rw [Ë]; apply 𝒷                  ; intro x _
    rw [Ì G L, M]; simp [U, ← G.neighborFinset_eq_filter]
  have w := 𝓖                 (fun x => G.degree x) L; rw [M] at w
  have j := G.sum_degrees_eq_twice_card_edges
  have i := ï (φ G (r :: J ++ K)); rw [C, ← w, Q] at i
  change ∑ x : Fin 17, G.degree x = 2 * î _ at i; omega
def Ĥ : ε → Bool
  | [] => true
  | [_] => true
  | x :: y :: t => Nat.ble x y && Ĥ (y :: t)
lemma ĥ (l : ε) (h : Ĥ l = true) : l.Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp
  | cons x e f =>
    cases e with
    | nil => simp
    | cons y ys =>
      obtain ⟨c, d⟩ := 𝒞.mp                    h
      have a := f d
      refine 𝒪.mpr                  ⟨fun z b => ?_, a⟩
      rcases 𝓁.mp             b with rfl | b
      · exact 𝒶.mp          c
      · exact 𝓗            (𝒶.mp          c) ((𝒪.mp                  a).1 z b)
def Ħ (x : Nat) : ε → ε
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: Ħ x ys
def ħ : ε → ε
  | [] => []
  | x :: xs => Ħ x (ħ xs)
lemma Ĩ (x : Nat) (a : ε) : (Ħ x a).Perm (x :: a) := by
  induction a with
  | nil => rfl
  | cons y b c =>
    simp only [Ħ]; split_ifs
    · rfl
    · exact (𝓅              y c).trans (𝓭              x y b)
lemma ĩ (a : ε) : (ħ a).Perm a := by
  induction a with
  | nil => rfl
  | cons x a b => exact (Ĩ x _).trans (𝓅              x b)
lemma Ī (x : Nat) (a : ε) (h : a.Pairwise (· ≤ ·)) : (Ħ x a).Pairwise (· ≤ ·) := by
  induction a with
  | nil => simp [Ħ]
  | cons y c d =>
    simp only [Ħ]; split_ifs with hxy
    · exact 𝒪.mpr                  ⟨fun z b => by rcases 𝓁.mp             b with rfl | b; exact hxy; exact 𝓗            hxy ((𝒪.mp                  h).1 z b), h⟩
    · refine 𝒪.mpr                  ⟨fun z b => ?_, d (𝒪.mp                  h).2⟩
      have := (Ĩ x c).subset b
      rcases 𝓁.mp             this with rfl | b; omega; exact (𝒪.mp                  h).1 z b
lemma ī (a : ε) : (ħ a).Pairwise (· ≤ ·) := by
  induction a with | nil => simp [ħ] | cons x a b => exact Ī x _ b
def Ĭ (n : Nat) (a : List (ε)) (S : List (ε)) : List (ε) :=
  (S ++ S.flatMap (fun b => a.map (fun g => ħ (b.map (è n g))))).eraseDups
def ĭ : Nat → Nat → List (ε) → List (ε) → List (ε)
  | 0, _, _, S => S
  | k + 1, n, gens, S => Ĭ n gens (ĭ k n gens S)
lemma Į (a n : Nat) (b c : List (ε)) (d : ∀ e ∈ c, e.Pairwise (· ≤ ·)) :
    ∀ e ∈ ĭ a n b c, e.Pairwise (· ≤ ·) := by
  induction a with
  | zero => exact d
  | succ k i =>
    intro e f
    rcases 𝒳.mp               (𝓓.mp                  f) with h | h
    · exact i e h
    · obtain ⟨_, _, g⟩ := 𝓂.mp                h
      obtain ⟨_, _, rfl⟩ := 𝒩.mp            g
      exact ī _
lemma į {V : Type*} [δ V] (G : SimpleGraph V) [γ G.Adj]
    (a : G.CliqueFree 3) (r : V) (b : ε) (c : List (ε))
    (d : ∀ g ∈ c, ç g.reverse b = b)
    (e : List (ε)) (f : ∀ j ∈ e, j.Pairwise (· ≤ ·))
    (i : Nat) (j : ε) (l : j ∈ ĭ i b.length c e) :
    ∀ (m n : List V),
      (r :: m ++ n).Nodup →
      (∀ x ∈ m, G.Adj r x) → (∀ x ∈ n, ¬ G.Adj r x) →
      φ G n = b → Á G n m = j →
      ∃ U : List V, U.Perm (r :: m ++ n) ∧
        ∃ X ∈ e, φ G U = Ξ X b := by
  induction i generalizing j with
  | zero =>
    intro m n _ u v D E
    exact ⟨r :: m ++ n, .refl _, j, l, by rw [← D, ← E]; exact Ú G r m n u v a⟩
  | succ k Š =>
    intro m n t u v D E
    rcases 𝒳.mp               (𝓓.mp                  l) with h | h
    · exact Š j h m n t u v D E
    · obtain ⟨K, L, J⟩ := 𝓂.mp                h
      obtain ⟨g, M, rfl⟩ := 𝒩.mp            J
      obtain ⟨N, O, p, P⟩ := ê G g.reverse n m
      have o : n.length = b.length := by rw [← Ä G n, D]
      have hbenc' : φ G N = b := by rw [p, D, d g M]
      obtain ⟨Q, R, S, T⟩ := Û G m.toFinset N
      have q : m.Nodup := (𝒴.mp                 (𝒱.mp               t).2).1
      have s : Q.Perm m := (𝔥                          R q).mpr (fun x => by
        rw [← 𝒜                , S, 𝒜                ])
      have hnd' : (r :: Q ++ N).Nodup :=
        ((𝓅              r (s.append O)).nodup_iff).mpr t
      have ha' : ∀ x ∈ Q, G.Adj r x := fun x F => u x (s.subset F)
      have hnot' : ∀ x ∈ N, ¬ G.Adj r x := fun x F => v x (O.subset F)
      have w : (Á G N Q).Perm K := by
        have y : (Á G N Q).Perm (Á G N m) := s.map _
        have z : (Á G n m).Perm (K.map (è b.length g)) := E ▸ ĩ _
        have A : (Á G N m).Perm ((K.map (è b.length g)).map (è b.length g.reverse)) := by
          rw [P, o]; exact z.map _
        have B : (K.map (è b.length g)).map (è b.length g.reverse) = K := by
          rw [𝓥           ]; simp [𝓆                , é]
        exact y.trans (B ▸ A)
      have C : Á G N Q = K :=
        w.eq_of_pairwise (fun _ _ _ _ I J => 𝓹               I J) T (Į k b.length c e f K L)
      obtain ⟨U, W, X, Y, Z⟩ := Š K L Q N hnd' ha' hnot' hbenc' C
      exact ⟨U, W.trans (𝓅              r (s.append O)), X, Y, Z⟩
def İ {α : Type} (f : α → List α → Bool) : List α → Bool
  | [] => true
  | x :: xs => f x (x :: xs) && İ f xs
lemma ı {α : Type} (c : α → Nat) (f : α → List α → Bool) (L : List α)
    (d : ∀ a ∈ L, ∀ b ∈ L, c a = c b → a = b)
    (e : L.Pairwise (fun a b => c a ≤ c b))
    (g : İ f L = true) {x : α} (h : x ∈ L) :
    ∃ t, f x t = true ∧ t.Pairwise (fun a b => c a ≤ c b) ∧
      (∀ y ∈ L, c x ≤ c y → y ∈ t) ∧ (∀ y ∈ t, y ∈ L) := by
  induction L with
  | nil => simp at h
  | cons a z A =>
    obtain ⟨o, p⟩ := 𝒞.mp                    g
    rcases 𝓁.mp             h with rfl | hxa
    · exact ⟨x :: z, o, e, fun y k _ => k, fun y k => k⟩
    · obtain ⟨t, q, r, s, w⟩ := A (fun u l v m => d u (.tail _ l) v (.tail _ m))
        (𝒪.mp                  e).2 p hxa
      refine ⟨t, q, r, ?_, fun y k => .tail _ (w y k)⟩
      intro y k n
      rcases 𝓁.mp             k with rfl | hya
      · have i := (𝒪.mp                  e).1 x hxa
        have j : y = x := d y (.head _) x (.tail _ hxa) (𝓹               i n)
        rw [j]; exact s x hxa (𝔁           _)
      · exact s y hya n
def Ĳ (b : ε) (K : List (ε)) : Bool :=
  let a := Γ b
  let d := (a.filter (fun p => p.2 == 4)).map Prod.fst
  let e := 31 - î b
  let U := (ħ (Θ 6 2 b)).filterMap (fun x =>
    let c := χ b.length x
    if Nat.ble c e then some (x, c, d.filter (fun s => x &&& s == 0)) else none)
  İ (fun g h =>
    let f := e - g.2.1
    h.all (fun i =>
      if Nat.blt f i.2.1 then true else
      if g.2.2.any (fun s => i.1 &&& s == 0) then true else
      K.contains [g.1, i.1])) U
def ĳ (b : ε) (K : List (ε)) : Bool :=
  let a := Γ b
  let d := (a.filter (fun p => p.2 == 4)).map Prod.fst
  let e := (a.filter (fun p => p.2 == 3)).map Prod.fst
  let f := 30 - î b
  let U := (ħ (Θ 6 3 b)).filterMap (fun x =>
    let c := χ b.length x
    if Nat.ble c f then some (x, c, d.filter (fun s => x &&& s == 0)) else none)
  İ (fun l m =>
    let g := e.filter (fun s => l.1 &&& s == 0)
    let h := f - l.2.1
    İ (fun n o =>
      if Nat.blt h n.2.1 then true else
      if l.2.2.any (fun s => n.1 &&& s == 0) then true else
      let i := l.2.2 ++ n.2.2
      let j := g.filter (fun s => n.1 &&& s == 0)
      let k := h - n.2.1
      o.all (fun q =>
        if Nat.blt k q.2.1 then true else
        if j.any (fun s => q.1 &&& s == 0) then true else
        if i.any (fun s => q.1 &&& s == 0) then true else
        K.contains [l.1, n.1, q.1])) m) U
lemma Ĵ {α : Type} (g : Nat → Option (Nat × α)) (c : ∀ x p, g x = some p → p.1 = x)
    (l : ε) (d : l.Pairwise (· ≤ ·)) : (l.filterMap g).Pairwise (fun a b => a.1 ≤ b.1) := by
  induction l with
  | nil => simp
  | cons x xs i =>
    simp only [𝔶                  ]
    cases hx : g x with
    | none => exact i (𝒪.mp                  d).2
    | some p =>
      refine 𝒪.mpr                  ⟨fun q e => ?_, i (𝒪.mp                  d).2⟩
      obtain ⟨y, f, h⟩ := 𝒲.mp                  e
      rw [c x p hx, c y q h]
      exact (𝒪.mp                  d).1 y f
lemma ĵ (b : ε) (K : List (ε)) (d : Ĳ b K = true)
    (e : ε) (f : ý 6 2 b e) (g : e.Pairwise (· ≤ ·))
    (i : î (Ξ e b) ≤ 33) : e ∈ K := by
  obtain ⟨F, G, I⟩ := f
  obtain ⟨x, y, rfl⟩ : ∃ x y, e = [x, y] := by
    cases e with | nil => simp at F | cons a t => cases t with | nil => simp at F | cons c X => cases X with | nil => exact ⟨a, c, rfl⟩ | cons _ _ => simp at F
  rw [ó] at i; simp only [𝒸               , 𝓶              , 𝒿            , 𝓽           , 𝓌            , 𝓼           ] at i
  have j : x ≤ y := by simpa using g
  let k := ((Γ b).filter (fun p => p.2 == 4)).map Prod.fst
  let l := 31 - î b
  let m : Nat → Option (Nat × Nat × ε) := fun a =>
    let c := χ b.length a
    if Nat.ble c l then some (a, c, k.filter (fun s => a &&& s == 0)) else none
  let U := (ħ (Θ 6 2 b)).filterMap m
  have n : ∀ a p, m a = some p → p = (a, χ b.length a, k.filter (fun s => a &&& s == 0)) := by
    intro a p h; simp only [m] at h; split at h <;> simp_all
  have o : ∀ a ∈ U, ∀ c ∈ U, a.1 = c.1 → a = c := by
    intro a C c D E
    obtain ⟨J, _, L⟩ := 𝒲.mp                  C; obtain ⟨M, _, z⟩ := 𝒲.mp                  D
    have q := n J a L; have r := n M c z; subst q; subst r; simp at E; subst E; rfl
  have u : U.Pairwise (fun a c => a.1 ≤ c.1) :=
    Ĵ m (fun a p h => by rw [n a p h]) _ (ī _)
  have v : (x, χ b.length x, k.filter (fun s => x &&& s == 0)) ∈ U :=
    𝒲.mpr                  ⟨x, (ĩ _).mem_iff.mpr (G x (by simp)), by simp [m, 𝒶         , l]; omega⟩
  have w : (y, χ b.length y, k.filter (fun s => y &&& s == 0)) ∈ U :=
    𝒲.mpr                  ⟨y, (ĩ _).mem_iff.mpr (G y (by simp)), by simp [m, 𝒶         , l]; omega⟩
  obtain ⟨t1, N, _, O, _⟩ := ı Prod.fst _ U o u d v
  have z := 𝒢.mp                N _ (O _ w j)
  have A : Nat.blt (31 - î b - χ b.length x) (χ b.length y) = false := by
    by_contra h; rw [𝒽                , 𝒵         ] at h; omega
  have B : (k.filter (fun s => x &&& s == 0)).any (fun s => y &&& s == 0) = false := by
    by_contra h; rw [𝒽                ] at h
    obtain ⟨s, P, Q⟩ := 𝓃.mp                h
    obtain ⟨R, S⟩ := 𝒥.mp               P
    obtain ⟨p, T, rfl⟩ := 𝒩.mp            R
    obtain ⟨V, W⟩ := 𝒥.mp               T
    have := 𝒵.mp          (𝒢.mp                I p V)
    simp [S, Q, beq_iff_eq.mp W] at this
  simp only [A, B, 𝓉                 , ↓reduceIte] at z
  exact 𝓧.mp                     z
lemma Ķ (b : ε) (K : List (ε)) (e : ĳ b K = true)
    (f : ε) (g : ý 6 3 b f) (i : f.Pairwise (· ≤ ·))
    (j : î (Ξ f b) ≤ 33) : f ∈ K := by
  obtain ⟨Š, š, Ţ⟩ := g
  obtain ⟨x, y, z, rfl⟩ : ∃ x y z, f = [x, y, z] := by
    cases f with | nil => simp at Š | cons a t => cases t with | nil => simp at Š | cons c Ŭ => cases Ŭ with | nil => simp at Š | cons d Ź => cases Ź with | nil => exact ⟨a, c, d, rfl⟩ | cons _ _ => simp at Š
  rw [ó] at j; simp only [𝒸               , 𝓶              , 𝒿            , 𝓽           , 𝓌            , 𝓼           ] at j
  have k : x ≤ y := by simp at i; exact i.1.1
  have l : y ≤ z := by simp at i; exact i.2
  let m := ((Γ b).filter (fun p => p.2 == 4)).map Prod.fst
  let n := ((Γ b).filter (fun p => p.2 == 3)).map Prod.fst
  let o := 30 - î b
  let q : Nat → Option (Nat × Nat × ε) := fun a =>
    let c := χ b.length a
    if Nat.ble c o then some (a, c, m.filter (fun s => a &&& s == 0)) else none
  let U := (ħ (Θ 6 3 b)).filterMap q
  have r : ∀ a p, q a = some p → p = (a, χ b.length a, m.filter (fun s => a &&& s == 0)) := by
    intro a p h; simp only [q] at h; split at h <;> simp_all
  have u : ∀ a ∈ U, ∀ c ∈ U, a.1 = c.1 → a = c := by
    intro a R c S T
    obtain ⟨ţ, _, Ť⟩ := 𝒲.mp                  R; obtain ⟨ť, _, Ŧ⟩ := 𝒲.mp                  S
    have v := r ţ a Ť; have w := r ť c Ŧ; subst v; subst w; simp at T; subst T; rfl
  have A : U.Pairwise (fun a c => a.1 ≤ c.1) :=
    Ĵ q (fun a p h => by rw [r a p h]) _ (ī _)
  have B : (x, χ b.length x, m.filter (fun s => x &&& s == 0)) ∈ U :=
    𝒲.mpr                  ⟨x, (ĩ _).mem_iff.mpr (š x (by simp)), by simp [q, 𝒶         , o]; omega⟩
  have C : (y, χ b.length y, m.filter (fun s => y &&& s == 0)) ∈ U :=
    𝒲.mpr                  ⟨y, (ĩ _).mem_iff.mpr (š y (by simp)), by simp [q, 𝒶         , o]; omega⟩
  have D : (z, χ b.length z, m.filter (fun s => z &&& s == 0)) ∈ U :=
    𝒲.mpr                  ⟨z, (ĩ _).mem_iff.mpr (š z (by simp)), by simp [q, 𝒶         , o]; omega⟩
  obtain ⟨ŧ, Ũ, ũ, Ū, ū⟩ := ı Prod.fst _ U u A e B
  have E := Ū _ C k
  have F := Ū _ D (𝓗            k l)
  obtain ⟨Ŭ, ŭ, _, Ů, _⟩ := ı Prod.fst _ ŧ (fun a R c S => u a (ū a R) c (ū c S)) ũ Ũ E
  have G : ∀ a V : Nat, a ∈ ([x, y, z] : ε) → V ∈ ([x, y, z] : ε) →
      (a = x ∧ V = y ∨ a = x ∧ V = z ∨ a = y ∧ V = z) →
      ∀ s ∈ m, (a &&& s == 0) = true → (V &&& s == 0) = true → False := by
    intro a V _ _ W s X Y Z
    obtain ⟨p, ů, rfl⟩ := 𝒩.mp            X
    obtain ⟨Ű, ű⟩ := 𝒥.mp               ů
    have I := 𝒵.mp          (𝒢.mp                Ţ p Ű)
    have J : p.2 = 4 := beq_iff_eq.mp ű
    rcases W with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [Y, Z, J] at I; omega
    · cases ų : (y &&& p.1 == 0) <;> simp [Y, Z, ų, J] at I
    · cases ŷ : (x &&& p.1 == 0) <;> simp [Y, Z, ŷ, J] at I
  have L : Nat.blt (30 - î b - χ b.length x) (χ b.length y) = false := by
    by_contra h; rw [𝒽                , 𝒵         ] at h; omega
  have M : (m.filter (fun s => x &&& s == 0)).any (fun s => y &&& s == 0) = false := by
    by_contra h; rw [𝒽                ] at h
    obtain ⟨s, Ų, ų⟩ := 𝓃.mp                h
    exact G x y (by simp) (by simp) (Or.inl ⟨rfl, rfl⟩) s (𝒥.mp               Ų).1 (𝒥.mp               Ų).2 ų
  simp only [L, M, 𝓉                 , ↓reduceIte] at ŭ
  have N := 𝒢.mp                ŭ _ (Ů _ F l)
  have O : Nat.blt (30 - î b - χ b.length x - χ b.length y) (χ b.length z) = false := by
    by_contra h; rw [𝒽                , 𝒵         ] at h; omega
  have P : ((n.filter (fun s => x &&& s == 0)).filter (fun s => y &&& s == 0)).any (fun s => z &&& s == 0) = false := by
    by_contra h; rw [𝒽                ] at h
    obtain ⟨s, Ų, Ŵ⟩ := 𝓃.mp                h
    obtain ⟨ŵ, ų⟩ := 𝒥.mp               Ų
    obtain ⟨Ŷ, ŷ⟩ := 𝒥.mp               ŵ
    obtain ⟨p, ů, rfl⟩ := 𝒩.mp            Ŷ
    obtain ⟨Ű, Ÿ⟩ := 𝒥.mp               ů
    have := 𝒵.mp          (𝒢.mp                Ţ p Ű)
    simp [ŷ, ų, Ŵ, beq_iff_eq.mp Ÿ] at this
  have Q : (m.filter (fun s => x &&& s == 0) ++ m.filter (fun s => y &&& s == 0)).any (fun s => z &&& s == 0) = false := by
    by_contra h; rw [𝒽                ] at h
    obtain ⟨s, Ų, Ŵ⟩ := 𝓃.mp                h
    rcases 𝒳.mp               Ų with Ť | Ŧ
    · exact G x z (by simp) (by simp) (Or.inr (Or.inl ⟨rfl, rfl⟩)) s (𝒥.mp               Ť).1 (𝒥.mp               Ť).2 Ŵ
    · exact G y z (by simp) (by simp) (Or.inr (Or.inr ⟨rfl, rfl⟩)) s (𝒥.mp               Ŧ).1 (𝒥.mp               Ŧ).2 Ŵ
  dsimp only [n] at P; simp only [O, P, Q, 𝓉                 , ↓reduceIte] at N
  exact 𝓧.mp                     N
def ķ (g : ε) (a v b : Nat) : Bool :=
  let c := (Γ g).filter (fun p => p.2 == 5)
  let W := ď a v c
  c.all (fun p => Nat.ble b (đ W p.1 0)) && Nat.blt (Ē 7 W 0) (6 * b)
lemma ĸ (g a : ε) (b v c : Nat)
    (d : ķ g b v c = true) (e : a.length = 6)
    (f : ∀ x ∈ a, (x, 5) ∈ Γ g) (h : Δ 7 (Γ g) a = true) : False := by
  obtain ⟨n, o⟩ := 𝒞.mp                    d
  let i := (Γ g).filter (fun p => p.2 == 5)
  let W := ď b v i
  have j : ∀ w ∈ W, w.1 ∈ Γ g := fun w l => (𝒥.mp               (Đ b v i w l)).1
  have hup := Ė 7 g a W j h
  have k := Ę g (fun _ => false) 0 0 c W a (fun x m => by
    have := 𝒶.mp          (𝒢.mp                n (x, 5) (𝒥.mpr               ⟨f x m, by simp⟩)); dsimp only [W, i] at *; omega)
  have hlt := 𝒵.mp          o; dsimp only [W, i] at *; rw [e] at k; omega
def Ĺ : List (ε) := [ô 8 0x23579b12, ô 35 0x13578ab2479a6895784673562451342310]
def ĺ : List (ε × Nat × Nat × Nat) := [([1, 30], 2, 0x84ffe7e6651bffcf8c0fff, 10), ([6, 2113], 4, 0x3077fcdf001c0cd143073c1ffc07f2f7e00c3c923f, 21)]
def Ļ : List (ε) := ĺ.map Prod.fst
def ļ : List (ε) := [ô 15 0x34579a23489237, ô 32 0x12356789a02456789567845675645321]
def Ľ : List (ε × Nat × Nat × Nat) := [([14, 129, 801], 2, 0xb1ff5ce31e977bff157fcff, 11), ([14, 145, 801], 2, 0x3642411204fb7f8efadff, 8), ([14, 193, 769], 2, 0x393fb4ea765d7bfff5df6b7, 11), ([14, 193, 785], 4, 0x18400a9a0220080825aa29aa68a2aaa846a692a922, 18), ([14, 193, 801], 4, 0x1a0a8a040008802482a82022aaa28a2a0aa2aaa, 15), ([14, 513, 2241], 2, 0xb3afdce26aaff7ff715f5ef, 11), ([14, 529, 2241], 2, 0x80fc008187df26876db7, 7), ([14, 545, 2177], 2, 0x1493c011ecd5d5deaadd3e, 8), ([14, 545, 2193], 2, 0x1000c3924775df9beeff, 8), ([14, 545, 2241], 2, 0xbe004003fc1dbe8647, 6), ([14, 769, 1217], 2, 0x4a494a0aba297c9adbf, 7), ([14, 769, 2241], 4, 0x80002268024a84008a8aa8268692822826a269aa, 16), ([14, 801, 1153], 2, 0x14960400b97fbcfdf58, 7), ([14, 801, 2177], 2, 0x119b804027dfddcfbb5c, 8), ([14, 1537, 2241], 4, 0x9a808011000040aa9a82a866009a08018a4, 11), ([14, 1569, 2177], 2, 0xe00e017db5cb38bc, 6), ([129, 142, 801], 2, 0xf93904e27f921d260fb7f, 8), ([129, 142, 804], 8, 0x20003003401000040018080290110000008018800108401688000013043822, 12), ([132, 801, 1169], 8, 0xd000090c0040000801100588c05040cb0640cc308043003080864861248050, 20), ([132, 804, 1169], 4, 0xc31f9c7120c0c0dcff1c2001c0c21fa407bfddc7b, 19), ([134, 801, 1153], 4, 0xa001040a2140288049a1a12aa10a124a8a42144, 12), ([134, 804, 1153], 4, 0xa000104a200428800aa0a28420940a41aaaa122, 12), ([140, 145, 801], 2, 0xdb9904e0ee7f798d246fb, 8), ([140, 145, 804], 8, 0x6cec02000c04000080db003002918e000000c42606a360f658608d115681c30, 30)]
def ľ : List (ε) := Ľ.map Prod.fst
def Ŀ : List (ε) := [ô 52 0x123456789a012456789034567823456712345601234502413021]
def ŀ : List (ε × Nat × Nat × Nat) := [([6, 1537, 2145], 4, 0x161121a54a8a1a2a828a00888a82886a8aa522, 15), ([10, 1569, 2081], 4, 0x142a820a21889aaaa892908028a808826a4822a, 15), ([10, 1569, 2305], 4, 0x6148821a5588988688a5a1014a20096a6a588a9, 16), ([14, 129, 801], 16, 0x4140041008608050000082000000200083000142420604002000483040400231000000060050006084, 25), ([14, 193, 769], 8, 0x40100300c42221301000011200260a64008020265220a002000508088084681, 15), ([14, 513, 2241], 4, 0x16414aaa184a00254200a22421a949620826620a95, 14), ([14, 545, 2177], 4, 0x300003cd00ccfecc5036c10f3b2fc0cf7306372, 17), ([14, 1537, 2081], 4, 0x23031220402d0cd2301d100dccdccf03b8320, 14), ([14, 1537, 2113], 2, 0x3006dabff5a8bb53f8dd, 8), ([14, 1569, 2049], 2, 0x14acdfbde7b09cd3cabd, 8), ([18, 1569, 2144], 2, 0x10a0dfb7dfa3bcd2df4a, 8), ([33, 1546, 2178], 4, 0x24026a0a46884696aaa8a982aa1a1125aa6842a, 17), ([97, 1026, 2310], 4, 0x220051a2866aa1842aaa52a884002285066a886a, 16), ([97, 1034, 2306], 4, 0x1209a0a1000a2420a1a24a8298208481220029a, 12), ([97, 1538, 2054], 2, 0x16436ad6e7ff46dbc67, 8), ([97, 1546, 2050], 4, 0x860a180896aa280a50a865821948a4000a62, 13), ([146, 1056, 2340], 2, 0x4977ea42f675fe5c1dbf, 9), ([146, 1064, 2336], 2, 0xa0db262b49d378c3b33, 7), ([146, 1568, 2084], 2, 0x1000dbbded8c9f8f5e37, 8), ([146, 1568, 2144], 2, 0x3200dfa5571fe5d4beb5, 8), ([146, 1576, 2080], 2, 0x3020dded7e93c371d7827, 8), ([514, 1569, 2113], 2, 0x3eefffffffefff7efce7, 12), ([518, 1537, 2113], 2, 0x3fcfffb7ffeef9bffcef, 12), ([1034, 1057, 2306], 4, 0xa044400a2aa8aaaaaa126800288142aaa8aa096, 16), ([1057, 1546, 2050], 2, 0x1702dbbffd7f74065cc7, 8)]
def Ł : List (ε) := ŀ.map Prod.fst
def ł : List (ε) := [ô 3 0x28a, ô 33 0x34567823456712345612345012341230]
def Ń : List (ε × Nat × Nat × Nat) := [([14, 129, 801], 2, 0x21cf934821e17ff9395fb, 8), ([14, 193, 769], 4, 0x9628288820900290660aa010550a4020a42888a00, 12), ([14, 257, 1217], 4, 0x80121249920900884812228104815402008814009a, 10), ([14, 289, 1153], 4, 0x4082000a82082a8a5000208a98a620826019222, 12), ([97, 1026, 2310], 4, 0x2288008a2685a82228aa28aa88002809122a252a, 16), ([97, 1034, 2306], 4, 0x1a48184800060808888a4aa2501081842801268, 11), ([134, 289, 1153], 2, 0x3b5efffffffab7bf7ebf, 12), ([1026, 1121, 2308], 4, 0x2018008a1aaaa829a8a0828182214282a41628aa, 16), ([1042, 1120, 2308], 2, 0xa097be32e6e90e7e37e, 8), ([1057, 1154, 2308], 2, 0x7baf0ac3ffcfab7f56f, 10)]
def ń : List (ε) := Ń.map Prod.fst
def Ņ : List (ε) := [ô 11 0x3458a23423, ô 56 0x123456789a0123456789013456782345671234560123451340231201]
def ņ : List (ε × Nat × Nat × Nat) := [([6, 1537, 2113], 4, 0x2aa9a0a928aaaaa624188888086249946a6a04a, 18)]
def Ň : List (ε) := ņ.map Prod.fst
set_option maxRecDepth 100000 in set_option maxHeartbeats 100000000 in
theorem ň : (Ĺ.all (fun g => ç g.reverse ÿ == ÿ) &&
    Ļ.all Ĥ &&
    Ĳ ÿ (ĭ 8 ÿ.length Ĺ Ļ)) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 100000000 in
theorem ŉ : (ļ.all (fun g => ç g.reverse Ā == Ā) &&
    ľ.all Ĥ &&
    ĳ Ā (ĭ 4 Ā.length ļ ľ)) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 100000000 in
theorem Ŋ : (Ŀ.all (fun g => ç g.reverse ā == ā) &&
    Ł.all Ĥ &&
    ĳ ā (ĭ 1 ā.length Ŀ Ł)) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 100000000 in
theorem ŋ : (ł.all (fun g => ç g.reverse Ă == Ă) &&
    ń.all Ĥ &&
    ĳ Ă (ĭ 2 Ă.length ł ń)) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 100000000 in
theorem Ō : (Ņ.all (fun g => ç g.reverse ą == ą) &&
    Ň.all Ĥ &&
    ĳ ą (ĭ 2 ą.length Ņ Ň)) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 100000000 in
theorem ō : [ă, Ą, Ć, ć, Ĉ, ĉ, Ċ, ċ].all (fun b => ĳ b []) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 100000000 in
theorem Ŏ : ĺ.all (fun t => ķ (Ξ t.1 ÿ) t.2.1 t.2.2.1 t.2.2.2) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 100000000 in
theorem ŏ : Ľ.all (fun t => ķ (Ξ t.1 Ā) t.2.1 t.2.2.1 t.2.2.2) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 100000000 in
theorem Ő : ŀ.all (fun t => ķ (Ξ t.1 ā) t.2.1 t.2.2.1 t.2.2.2) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 100000000 in
theorem ő : Ń.all (fun t => ķ (Ξ t.1 Ă) t.2.1 t.2.2.1 t.2.2.2) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 100000000 in
theorem Œ : ņ.all (fun t => ķ (Ξ t.1 ą) t.2.1 t.2.2.1 t.2.2.2) = true := by decide +kernel
lemma œ {V : Type*} [δ V] (G : SimpleGraph V) [γ G.Adj]
    (a : G.CliqueFree 3) (B : Finset V) (c : B.card = 16)
    (internal : (∑ x ∈ B, (B.filter (G.Adj x)).card) ≤ 66)
    (f : σ G B 6)
    (i : B.Nonempty → ∃ x ∈ B, (B.filter (G.Adj x)).card ≤ 3) :
    ∃ (j : List V) (k v l : Nat),
      j.Nodup ∧ j.toFinset = B ∧ ķ (φ G j) k v l = true := by
  obtain ⟨r, U, k, d, W, X, Y, Z, _, hd3, Š, š, Ţ, ţ⟩ :=
    þ G a B (𝓳.mp               (by omega)) 3 f i
  have q := (𝒴.mp                 (𝒱.mp               W).2).2.1
  have s : σ G k.toFinset 5 := by
    intro S K L
    have u : r ∉ k.toFinset := by simp only [𝒜                ]; have := (𝒱.mp               W).1; simp [𝒳              ] at this; exact this.2
    have w : r ∉ S := fun h => u (K h)
    have y : Gᶜ.IsClique (insert r S : Finset V) := by
      rw [𝓀                , SimpleGraph.isClique_insert_of_notMem w]
      exact ⟨L, fun x M => ⟨fun e => w (e ▸ M), Z x (𝒜.mp                 (K M))⟩⟩
    have := f (insert r S) (𝒻                    (X ▸ 𝒜.mpr                 (.head _))
      (K.trans (fun x M => X ▸ 𝒜.mpr                 (.tail _ (𝔮                     _ (𝒜.mp                 M)))))) y
    rw [card_insert_of_notMem w] at this; omega
  have hBlen : k.length = 15 - d := by
    have z := congrArg 𝓘           X
    simp only [𝒦                           W, 𝓈                 , 𝒸               ] at z; omega
  have hB13 : k.length ≤ 13 := by rw [← 𝒦                           q]; exact τ G a _ s
  have A : î (Ξ (Á G k U) (φ G k)) ≤ 33 := by
    have C : ω (φ G (r :: U ++ k)) = (r :: U ++ k).map (fun x => (B.filter (G.Adj x)).card) := by
      rw [Ë]; apply 𝒷                  ; intro x _; rw [Ì G W, X]
    have D := ï (φ G (r :: U ++ k))
    rw [C, ← 𝓖                 _ W, X, ţ] at D; omega
  have E : ∀ (b : ε) (m : List (ε)) (n : List (ε × Nat × Nat × Nat)) (o : Nat),
      φ G k = b →
      m.all (fun g => ç g.reverse b == b) = true →
      (n.map Prod.fst).all Ĥ = true →
      Á G k U ∈ ĭ o b.length m (n.map Prod.fst) →
      n.all (fun t => ķ (Ξ t.1 b) t.2.1 t.2.2.1 t.2.2.2) = true →
      ∃ (j : List V) (p v l : Nat), j.Nodup ∧ j.toFinset = B ∧ ķ (φ G j) p v l = true := by
    intro b m n o F N O J P
    obtain ⟨j, Ť, rep, ť, Ŧ⟩ := į G a r b m
      (fun g Q => beq_iff_eq.mp (𝒢.mp                N g Q))
      (n.map Prod.fst) (fun R T => ĥ R (𝒢.mp                O R T))
      o (Á G k U) J U k W Y Z F rfl
    obtain ⟨t, ŧ, rfl⟩ := 𝒩.mp            ť
    exact ⟨j, t.2.1, t.2.2.1, t.2.2.2, Ť.nodup_iff.mpr W,
      by rw [← X]; ext x; exact 𝒜.trans                 (Ť.mem_iff.trans 𝒜.symm                ),
      by rw [Ŧ]; exact 𝒢.mp                P t ŧ⟩
  rcases (show d = 2 ∨ d = 3 by omega) with rfl | rfl
  · have F : φ G k = ÿ := of_decide_eq_true (𝒢.mp                č _ (by simpa [c] using š))
    have z := 𝒞.mp                    ň; have I := 𝒞.mp                    z.1
    exact E ÿ Ĺ ĺ 8 F I.1 I.2
      (ĵ ÿ _ z.2 _ (F ▸ Ţ) Š (F ▸ A)) Ŏ
  · have J : φ G k ∈ Č := of_decide_eq_true (𝒢.mp                Ď _ (by simpa [c] using š))
    simp only [Č, 𝓁            , 𝔩               , or_false] at J
    rcases J with F | F | F | F | F | F | F | F | F | F | F | F
    · have z := 𝒞.mp                    ŉ; have I := 𝒞.mp                    z.1
      exact E Ā ļ Ľ 4 F I.1 I.2
        (Ķ Ā _ z.2 _ (F ▸ Ţ) Š (F ▸ A)) ŏ
    · have z := 𝒞.mp                    Ŋ; have I := 𝒞.mp                    z.1
      exact E ā Ŀ ŀ 1 F I.1 I.2
        (Ķ ā _ z.2 _ (F ▸ Ţ) Š (F ▸ A)) Ő
    · have z := 𝒞.mp                    ŋ; have I := 𝒞.mp                    z.1
      exact E Ă ł Ń 2 F I.1 I.2
        (Ķ Ă _ z.2 _ (F ▸ Ţ) Š (F ▸ A)) ő
    · exact absurd (Ķ _ [] (𝒢.mp                ō _ (by simp)) _ (F ▸ Ţ) Š (F ▸ A)) (by simp)
    · exact absurd (Ķ _ [] (𝒢.mp                ō _ (by simp)) _ (F ▸ Ţ) Š (F ▸ A)) (by simp)
    · have z := 𝒞.mp                    Ō; have I := 𝒞.mp                    z.1
      exact E ą Ņ ņ 2 F I.1 I.2
        (Ķ ą _ z.2 _ (F ▸ Ţ) Š (F ▸ A)) Œ
    · exact absurd (Ķ _ [] (𝒢.mp                ō _ (by simp)) _ (F ▸ Ţ) Š (F ▸ A)) (by simp)
    · exact absurd (Ķ _ [] (𝒢.mp                ō _ (by simp)) _ (F ▸ Ţ) Š (F ▸ A)) (by simp)
    · exact absurd (Ķ _ [] (𝒢.mp                ō _ (by simp)) _ (F ▸ Ţ) Š (F ▸ A)) (by simp)
    · exact absurd (Ķ _ [] (𝒢.mp                ō _ (by simp)) _ (F ▸ Ţ) Š (F ▸ A)) (by simp)
    · exact absurd (Ķ _ [] (𝒢.mp                ō _ (by simp)) _ (F ▸ Ţ) Š (F ▸ A)) (by simp)
    · exact absurd (Ķ _ [] (𝒢.mp                ō _ (by simp)) _ (F ▸ Ţ) Š (F ▸ A)) (by simp)
def Ŕ {V : Type*} (G : SimpleGraph V) (p q : V × V) : Prop :=
  G.Adj p.1 q.1 ∧ G.Adj p.1 q.2 ∧ G.Adj p.2 q.1 ∧ G.Adj p.2 q.2
abbrev ŕ {V : Type*} [LinearOrder V] (G : SimpleGraph V) (v : V) :=
  {p : V × (V × V) // v ≠ p.1 ∧ p.2.1 < p.2.2 ∧ Ŕ G (v, p.1) p.2}
abbrev Ŗ {V : Type*} [LinearOrder V] (G : SimpleGraph V) :=
  {p : (V × V) × (V × V) // p.1.1 ≠ p.1.2 ∧ p.2.1 < p.2.2 ∧ Ŕ G p.1 p.2}
def ŗ {V : Type*} [LinearOrder V] (G : SimpleGraph V) (p : Ŗ G) : Prop := p.val.1.1 < p.val.1.2
abbrev Ř {V : Type*} [LinearOrder V] (G : SimpleGraph V) := Subtype (ŗ G)
def ř {V : Type*} [LinearOrder V] (G : SimpleGraph V) (p : Ř G) : Prop := p.val.val.1.1 < p.val.val.2.1
def Ś {α : Type*} (p : α → Prop) [DecidablePred p] (s : α → α)
    (a : 𝔅                   s) (c : ∀ x, p (s x) ↔ ¬ p x) : α ≃ Bool × Subtype p where
  toFun x := if h : p x then (false, ⟨x, h⟩) else (true, ⟨s x, (c x).mpr h⟩)
  invFun x := if x.1 = true then s x.2.val else x.2.val
  left_inv x := by by_cases h : p x <;> simp [h, a x]
  right_inv := by
    rintro ⟨b, x, d⟩; cases b
    · simp [d]
    · simp [show ¬ p (s x) from fun h => (c x).mp h d, a x]
lemma ś (G : SimpleGraph (Fin 23)) [γ G.Adj] :
    4 ∣ ∑ v : Fin 23, 𝓫        (ŕ G v) := by
  classical
  let (v : Fin 23) : Fintype (ŕ G v) := 𝓋                _
  let : Fintype (Ŗ G) := 𝓋                _
  let : Fintype (Ř G) := 𝓋                _
  let : Fintype (Subtype (ř G)) := 𝓋                _
  let a : (Σ v, ŕ G v) ≃ Ŗ G :=
    ⟨fun x => ⟨((x.1, x.2.val.1), x.2.val.2), x.2.property⟩,
     fun x => ⟨x.val.1.1, ⟨(x.val.1.2, x.val.2), x.property⟩⟩,
     by rintro ⟨_, ⟨⟨_, _, _⟩, _⟩⟩; rfl, by rintro ⟨⟨⟨_, _⟩, _, _⟩, _⟩; rfl⟩
  let b : Ŗ G → Ŗ G := fun p =>
    ⟨(p.val.1.swap, p.val.2), p.property.1.symm, p.property.2.1,
      p.property.2.2.2.2.1, p.property.2.2.2.2.2, p.property.2.2.1, p.property.2.2.2.1⟩
  let c : Ř G → Ř G := fun p =>
    ⟨⟨(p.val.val.2, p.val.val.1), p.val.property.2.1.ne, p.property,
      p.val.property.2.2.1.symm, p.val.property.2.2.2.2.1.symm,
      p.val.property.2.2.2.1.symm, p.val.property.2.2.2.2.2.symm⟩, p.val.property.2.1⟩
  let d := Ś (ŗ G) b (by rintro ⟨⟨⟨_, _⟩, _, _⟩, _⟩; rfl) (fun p =>
    ⟨not_lt_of_gt, fun h => lt_of_le_of_ne (le_of_not_gt h) p.property.1.symm⟩)
  let e := Ś (ř G) c (by rintro ⟨⟨⟨⟨_, _⟩, _, _⟩, _⟩, _⟩; rfl) (fun p =>
    ⟨not_lt_of_gt, fun h => lt_of_le_of_ne (le_of_not_gt h) p.val.property.2.2.1.ne.symm⟩)
  have h := 𝔊                  (a.trans (d.trans ((Equiv.refl Bool).prodCongr e)))
  simp only [𝔈                 , 𝔉                , 𝔍                ] at h
  simp_rw [𝓣                       ]; rw [h]
  exact ⟨𝓢            (Subtype (ř G)), by omega⟩
lemma Ŝ (G : SimpleGraph (Fin 23)) [γ G.Adj]
    (a : G.CliqueFree 3) (b : Gᶜ.CliqueFree 7) (c : ∀ x, G.degree x = 5 ∨ G.degree x = 6) :
    ∀ x, G.degree x = 6 := by
  let U : Finset (Fin 23) := 𝓏          
  let g (S : Finset (Fin 23)) := S.filter fun i => G.degree i = 5
  let L := g U
  have k (S : Finset (Fin 23)) : (∑ i ∈ S, G.degree i) + (g S).card = 6 * S.card := by
    have l (i : Fin 23) : G.degree i + (if G.degree i = 5 then 1 else 0) = 6 := by rcases c i with h | h <;> simp [h]
    simpa [sum_add_distrib, g, 𝔀           ] using sum_congr (s₁ := S) (s₂ := S) rfl (fun i _ => l i)
  let W (S T : Finset (Fin 23)) := ∑ i ∈ S, ∑ j ∈ T, (if G.Adj i j then 1 else 0 : ℕ)
  have m (S T) : W S T = W T S := by unfold W; rw [sum_comm]; simp only [G.adj_comm]
  have split (S T) : W S T + W Sᶜ T = W U T := sum_add_sum_compl S _
  have n (S) : W S U = ∑ i ∈ S, G.degree i := by unfold W U; simp [SimpleGraph.degree, G.neighborFinset_eq_filter]
  have o (v : Fin 23) (d : G.degree v = 5) : L.card < 2 * (g (G.neighborFinset v)).card := by
    let N := G.neighborFinset v; let B := Gᶜ.neighborFinset v
    have p : B.card = 17 := by change Gᶜ.degree v = 17; rw [G.degree_compl, 𝒾               , d]
    have lower : 80 ≤ W B B := by
      have q : 𝓢            B = 17 := by simpa [𝓔               ] using p
      let e : Fin 17 ≃ B := (𝓜                        q).symm
      let f : Fin 17 ↪ Fin 23 := ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h)⟩
      have r : 𝓏.map           f = B := by
        apply eq_of_subset_of_card_le
        · intro w P; obtain ⟨i, _, rfl⟩ := mem_map.mp P; exact (e i).property
        · simp [p]
      let : γ (G.comap f).Adj := fun i j => inferInstanceAs (Decidable (G.Adj (f i) (f j)))
      let H := G.comap f
      have t : Hᶜ.CliqueFree 6 := fun S Q => by
        refine b (insert v (S.map f)) ⟨?_, ?_⟩
        · have u : Gᶜ.IsNClique 6 (S.map f) := by
            refine ⟨fun x X y Y Z => ?_, (card_map _).trans Q.card_eq⟩
            obtain ⟨i, Ŧ, rfl⟩ := mem_map.mp X; obtain ⟨j, ŧ, rfl⟩ := mem_map.mp Y
            exact ⟨Z, (Q.isClique Ŧ ŧ (fun h => Z (congrArg f h))).2⟩
          exact (u.insert fun w P => by obtain ⟨i, _, rfl⟩ := mem_map.mp P; exact (Gᶜ.mem_neighborFinset ..).mp (e i).property).isClique
        · have C : v ∉ S.map f := fun h => by
            obtain ⟨i, _, Ŧ⟩ := mem_map.mp h; exact ((Gᶜ.mem_neighborFinset ..).mp (e i).property).1 Ŧ.symm
          rw [card_insert_of_notMem C, card_map, Q.card_eq]
      have E := ģ H (CliqueFree.comap (SimpleGraph.Embedding.comap f G).isContained a) t
      have sumdeg := H.sum_degrees_eq_twice_card_edges
      have count : W B B = ∑ i : Fin 17, H.degree i := by
        unfold W; rw [← r]; simp only [sum_map]
        refine sum_congr rfl fun i _ => ?_
        rw [SimpleGraph.degree, H.neighborFinset_eq_filter]; exact sum_boole (R := ℕ) (H.Adj i) univ
      omega
    have F : B ⊆ Nᶜ := fun i h => mem_compl.mpr fun Š => ((Gᶜ.mem_neighborFinset ..).mp h).2 ((G.mem_neighborFinset ..).mp Š)
    have I (S T V : Finset (Fin 23)) (h : S ⊆ T) : W S V ≤ W T V := sum_le_sum_of_subset_of_nonneg h (by intros; omega)
    have hsub : W B B ≤ W Nᶜ Nᶜ := (I B Nᶜ B F).trans ((m Nᶜ B) ▸ I B Nᶜ Nᶜ F)
    have zero : W N N = 0 := sum_eq_zero fun i š => sum_eq_zero fun j Ţ => by
      have J : ¬ G.Adj i j := fun ţ => G.isIndepSet_neighborSet_of_triangleFree a v
        ((G.mem_neighborFinset ..).mp š) ((G.mem_neighborFinset ..).mp Ţ) ţ.ne ţ
      simp [J]
    have := split N U; have := split N N; have := split N Nᶜ
    have := m Nᶜ U; have := m N U; have := m Nᶜ N
    have := k N; have := k U; have := n U; have := n N
    have : N.card = 5 := d; have : U.card = 23 := by simp [U]
    dsimp only [L, N] at *; omega
  intro v; rcases c v with h | h
  · exfalso
    let A := g (G.neighborFinset v)
    have ma := o v h
    obtain ⟨w, P⟩ := card_pos.mp (show 0 < A.card by dsimp only [A] at *; omega)
    obtain ⟨Ũ, ũ⟩ := mem_filter.mp P
    have K := (G.mem_neighborFinset ..).mp Ũ
    let D := g (G.neighborFinset w)
    have md := o w ũ
    have M : Disjoint A D := disjoint_left.mpr fun z Ť ť =>
      G.isIndepSet_neighborSet_of_triangleFree a v K ((G.mem_neighborFinset ..).mp (mem_filter.mp Ť).1)
        ((G.mem_neighborFinset ..).mp (mem_filter.mp ť).1).ne ((G.mem_neighborFinset ..).mp (mem_filter.mp ť).1)
    have O : A ∪ D ⊆ L := fun z Ť => mem_filter.mpr ⟨mem_univ _,
      (mem_union.mp Ť).elim (fun h => (mem_filter.mp h).2) (fun h => (mem_filter.mp h).2)⟩
    have E := card_le_card O; rw [card_union_of_disjoint M] at E; dsimp only [A, D] at *; omega
  · exact h
lemma ŝ (G : SimpleGraph (Fin 23)) [γ G.Adj]
    (g : G.CliqueFree 3) (k : Gᶜ.CliqueFree 7) (l : ∀ x, G.degree x = 6) :
    ∃ v w : Fin 23, w ∈ Gᶜ.neighborFinset v ∧ 3 ≤ (G.neighborFinset v ∩ G.neighborFinset w).card := by
  by_contra! all
  have r (v : Fin 23) : 𝓫        (ŕ G v) = 14 := by
    let B := Gᶜ.neighborFinset v; let N := G.neighborFinset v
    have s : ∀ w ∈ B, (N ∩ G.neighborFinset w).card ≤ 2 := fun w J => 𝓍                 (all v w J)
    have t : ∀ w ∈ B, 0 < (N ∩ G.neighborFinset w).card := by
      intro w J; rw [card_pos]; by_contra none
      have y := (Gᶜ.mem_neighborFinset ..).mp J
      have z : w ∉ N := fun h => y.2 ((G.mem_neighborFinset ..).mp h)
      refine k (insert w N) ⟨?_, by rw [card_insert_of_notMem z, G.card_neighborFinset_eq_degree, l]⟩
      rw [coe_insert, SimpleGraph.isClique_insert_of_notMem z]
      refine ⟨by rw [G.isClique_compl, G.coe_neighborFinset]; exact G.isIndepSet_neighborSet_of_triangleFree g v, fun a T => ⟨?_, fun U => none ⟨a, mem_inter.mpr ⟨T, (G.mem_neighborFinset ..).mpr U⟩⟩⟩⟩
      rintro rfl; exact z T
    have A : ∑ w ∈ B, (N ∩ G.neighborFinset w).card = 30 := by
      have C (u) (m : u ∈ N) : B.filter (G.Adj u) = (G.neighborFinset u).erase v := by
        ext w; have D := ((G.mem_neighborFinset ..).mp m).symm
        simp only [B, mem_filter, mem_neighborFinset, compl_adj, mem_erase]
        exact ⟨fun ⟨⟨P, _⟩, uw⟩ => ⟨P.symm, uw⟩, fun ⟨wv, uw⟩ => ⟨⟨wv.symm, G.isIndepSet_neighborSet_of_triangleFree g u D uw wv.symm⟩, uw⟩⟩
      calc _ = ∑ w ∈ B, ∑ u ∈ N, (if G.Adj u w then 1 else 0 : ℕ) := sum_congr rfl fun w _ => by rw [sum_boole]; congr 1; ext a; simp [N, G.adj_comm]
        _ = ∑ u ∈ N, ∑ w ∈ B, (if G.Adj u w then 1 else 0 : ℕ) := sum_comm
        _ = ∑ _ ∈ N, 5 := sum_congr rfl fun u m => by
            rw [sum_boole, C u m, card_erase_of_mem ((G.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp m).symm), G.card_neighborFinset_eq_degree, l]; norm_num
        _ = 30 := by simp [N, l]
    have E : (B.filter (fun w => (N ∩ G.neighborFinset w).card = 2)).card = 14 := by
      have F : B.card = 16 := by change Gᶜ.degree v = 16; rw [G.degree_compl, 𝒾               , l]
      have val : ∑ w ∈ B, (N ∩ G.neighborFinset w).card = ∑ w ∈ B, (1 + if (N ∩ G.neighborFinset w).card = 2 then 1 else 0) :=
        sum_congr rfl fun w J => by have := t w J; have := s w J; split_ifs <;> omega
      rw [sum_add_distrib, sum_boole, sum_const, nsmul_eq_mul, mul_one, F, A] at val; change 30 = 16 + (B.filter (fun w => (N ∩ G.neighborFinset w).card = 2)).card at val; omega
    let S := B.filter (fun w => (N ∩ G.neighborFinset w).card = 2)
    have I : ∀ {w a b : Fin 23}, v ≠ w → a < b → Ŕ G (v, w) (a, b) → w ∈ B ∧ N ∩ G.neighborFinset w = {a, b} := by
      rintro w a b P ab ⟨va, vb, wa, wb⟩
      have J : w ∈ B := (Gᶜ.mem_neighborFinset ..).mpr ⟨P, G.isIndepSet_neighborSet_of_triangleFree g a va.symm wa.symm P⟩
      refine ⟨J, (eq_of_subset_of_card_le (fun i o => by simp only [mem_insert, mem_singleton] at o; rcases o with rfl | rfl <;> simp [N, va, vb, wa, wb]) (by rw [card_pair ab.ne]; exact s w J)).symm⟩
    let f : ŕ G v → ↥S := fun p => ⟨p.val.1, by
      obtain ⟨h, C⟩ := I p.property.1 p.property.2.1 p.property.2.2
      exact mem_filter.mpr ⟨h, (congrArg 𝓘           C).trans (card_pair p.property.2.1.ne)⟩⟩
    have K : 𝔇                  f := by
      rintro ⟨⟨w, a, b⟩, P, ab, x⟩ ⟨⟨w', c, d⟩, vw', cd, x'⟩ e
      obtain rfl : w = w' := congrArg Subtype.val e
      change a < b at ab; change c < d at cd; have C := (I P ab x).2
      obtain ⟨V, W, X, Y⟩ := x'
      have hc' : c ∈ ({a, b} : Finset (Fin 23)) := C ▸ (by simp [N, V, X])
      have hd' : d ∈ ({a, b} : Finset (Fin 23)) := C ▸ (by simp [N, W, Y])
      simp only [mem_insert, mem_singleton] at hc' hd'
      have L : a = c := by rcases hc' with hc' | hc' <;> rcases hd' with hd' | hd' <;> omega
      have M : b = d := by rcases hc' with hc' | hc' <;> rcases hd' with hd' | hd' <;> omega
      subst L; subst M; rfl
    have O : 𝔄                   f := by
      rintro ⟨w, J⟩; obtain ⟨Z, y⟩ := mem_filter.mp J
      have P := ((Gᶜ.mem_neighborFinset ..).mp Z).1
      obtain ⟨a, b, ne, C⟩ := card_eq_two.mp y
      have Q (i j : Fin 23) (n : i < j) (o : i ∈ N ∩ G.neighborFinset w) (q : j ∈ N ∩ G.neighborFinset w) :
          ∃ p : ŕ G v, f p = ⟨w, J⟩ := by
        simp only [N, mem_inter, mem_neighborFinset] at o q
        exact ⟨⟨⟨w, i, j⟩, P, n, o.1, q.1, o.2, q.2⟩, rfl⟩
      rcases lt_or_gt_of_ne ne with ab | ba
      · exact Q a b ab (by simp [C]) (by simp [C])
      · exact Q b a ba (by simp [C]) (by simp [C])
    calc 𝓫        (ŕ G v) = 𝓫        ↥S := Nat.card_congr (Equiv.ofBijective f ⟨K, O⟩)
      _ = S.card := by rw [𝓣                       , 𝓔               ]
      _ = 14 := E
  have R := ś G; simp_rw [r] at R; norm_num at R
lemma Ş (G : SimpleGraph (Fin 23)) [γ G.Adj]
    (b : G.CliqueFree 3) (f : Gᶜ.CliqueFree 7) (g : ∀ x, G.degree x = 6) : False := by
  obtain ⟨r, w, Ů, many⟩ := ŝ G b f g
  let U : Finset (Fin 23) := 𝓏          
  let N := G.neighborFinset r; let B := Gᶜ.neighborFinset r
  have l : B.card = 16 := by change Gᶜ.degree r = 16; rw [G.degree_compl, 𝒾               , g]
  have m : (∑ x ∈ B, (B.filter (G.Adj x)).card) ≤ 66 := by
    let W (S T : Finset (Fin 23)) := ∑ i ∈ S, ∑ j ∈ T, (if G.Adj i j then 1 else 0 : ℕ)
    have n (S T) : W S T = W T S := by unfold W; rw [sum_comm]; simp only [G.adj_comm]
    have split (S T) : W S T + W Sᶜ T = W U T := sum_add_sum_compl S _
    have o (S) : W S U = 6 * S.card := by
      have : W S U = ∑ i ∈ S, G.degree i := by unfold W U; simp [SimpleGraph.degree, G.neighborFinset_eq_filter]
      simpa [g, 𝔀           ] using this
    have p : B ⊆ Nᶜ := fun i h => mem_compl.mpr fun Ť => ((Gᶜ.mem_neighborFinset ..).mp h).2 ((G.mem_neighborFinset ..).mp Ť)
    have q (S T V : Finset (Fin 23)) (h : S ⊆ T) : W S V ≤ W T V := sum_le_sum_of_subset_of_nonneg h (by intros; omega)
    have hsub : W B B ≤ W Nᶜ Nᶜ := (q B Nᶜ B p).trans ((n Nᶜ B) ▸ q B Nᶜ Nᶜ p)
    have zero : W N N = 0 := sum_eq_zero fun i ť => sum_eq_zero fun j Ŧ => by
      have s : ¬ G.Adj i j := fun M => G.isIndepSet_neighborSet_of_triangleFree b r
        ((G.mem_neighborFinset ..).mp ť) ((G.mem_neighborFinset ..).mp Ŧ) M.ne M
      simp [s]
    have eqB : (∑ i ∈ B, (B.filter (G.Adj i)).card) = W B B := by
      unfold W; refine sum_congr rfl fun i _ => (sum_boole (R := ℕ) (G.Adj i) B).symm
    have := split N U; have := split N N; have := split N Nᶜ
    have := n Nᶜ U; have := n N U; have := n Nᶜ N
    have := o U; have := o N; have : N.card = 6 := g r; have : U.card = 23 := by simp [U]
    omega
  have t : σ G U 7 := fun I _ ť => by by_contra! h; exact (f.mono h) I ⟨ť, rfl⟩
  have u : r ∉ B := by simp [B]
  have rN : r ∉ N := by simp [N]
  have z : σ G B 6 := fun S ŧ ť => by
    have A : r ∉ S := fun h => u (ŧ h)
    have E : Gᶜ.IsClique (insert r S : Finset (Fin 23)) := by
      rw [coe_insert, SimpleGraph.isClique_insert_of_notMem A]; exact ⟨ť, fun x k => (Gᶜ.mem_neighborFinset ..).mp (ŧ k)⟩
    have := t (insert r S) (subset_univ _) E; rw [card_insert_of_notMem A] at this; omega
  have F : B.Nonempty → ∃ x ∈ B, (B.filter (G.Adj x)).card ≤ 3 := by
    intro _
    let C := N ∩ G.neighborFinset w; let D := B.filter (G.Adj w)
    have J : Disjoint C D := disjoint_left.mpr fun x Ũ ũ =>
      ((Gᶜ.mem_neighborFinset ..).mp (mem_filter.mp ũ).1).2 ((G.mem_neighborFinset ..).mp (mem_inter.mp Ũ).1)
    have K : C ∪ D ⊆ G.neighborFinset w := fun x k =>
      (mem_union.mp k).elim (fun c => (mem_inter.mp c).2) (fun d => (G.mem_neighborFinset ..).mpr (mem_filter.mp d).2)
    have L := card_le_card K; rw [card_union_of_disjoint J, G.card_neighborFinset_eq_degree, g w] at L
    exact ⟨w, Ů, by dsimp only [C, D, N] at *; omega⟩
  obtain ⟨ů, Ű, v, ű, Ų, ų, Ŵ⟩ := œ G b B l m z F
  obtain ⟨ŵ, Ŷ, ŷ, _⟩ := Û G N ů
  have M (x) (k : x ∈ ŵ) : G.Adj r x := (G.mem_neighborFinset ..).mp (show x ∈ N from ŷ ▸ 𝒜.mpr                 k)
  have O (x) (k : x ∈ ů) : ¬ G.Adj r x := ((Gᶜ.mem_neighborFinset ..).mp (show x ∈ B from ų ▸ 𝒜.mpr                 k)).2
  have P : ŵ.length = 6 := by rw [← 𝒦                           Ŷ, ŷ]; exact g r
  have Q : (ŵ ++ ů).Nodup := 𝒴.mpr                 ⟨Ŷ, Ų, fun x k y Ū e => O y Ū (e ▸ M x k)⟩
  have X : Gᶜ.IsClique (ŵ.toFinset : Set (Fin 23)) := by
    rw [G.isClique_compl]; intro x k y Ū e
    exact G.isIndepSet_neighborSet_of_triangleFree b r (M x (𝒜.mp                 k)) (M y (𝒜.mp                 Ū)) e
  have Y := Ô G U 7 t ŵ ů Q (subset_univ _) X
  have Z : ∀ a ∈ Á G ů ŵ, (a, 5) ∈ Γ (φ G ů) := by
    intro a ū; obtain ⟨x, k, rfl⟩ := 𝒩.mp            ū
    let S := ů.toFinset.filter (G.Adj x)
    have Š := Ñ G ů Ų S (filter_subset ..) (Ó G b _ x)
    have š : G.neighborFinset x = insert r (B.filter (G.Adj x)) := by
      ext y; simp only [B, mem_neighborFinset, mem_insert, mem_filter, compl_adj]
      constructor
      · intro Ŭ; by_cases e : y = r; exact Or.inl e
        exact Or.inr ⟨⟨Ne.symm e, fun ŭ => G.isIndepSet_neighborSet_of_triangleFree b r (M x k) ŭ Ŭ.ne Ŭ⟩, Ŭ⟩
      · rintro (rfl | ⟨_, Ŭ⟩); exact (M x k).symm; exact Ŭ
    have A : r ∉ B.filter (G.Adj x) := fun h => u (mem_filter.mp h).1
    have Ţ : S.card = 5 := by
      have ţ : (G.neighborFinset x).card = 6 := by rw [G.card_neighborFinset_eq_degree, g x]
      rw [š, card_insert_of_notMem A] at ţ; simp only [S, ų]; omega
    rw [Ð G ů x]; simpa [S, Ţ] using Š
  exact ĸ (φ G ů) (Á G ů ŵ) Ű v ű Ŵ (by simp [Á, P]) Z Y
lemma ş (G : SimpleGraph (Fin 23)) [γ G.Adj] : ¬ (G.CliqueFree 3 ∧ Gᶜ.CliqueFree 7) := by
  rintro ⟨b, c⟩
  have a (v : Fin 23) : G.degree v = 5 ∨ G.degree v = 6 := by
    have := ζ G b c v; have := κ G b c v ġ; have := η G v; omega
  exact Ş G b c (Ŝ G b c a)
section Final
open scoped Classical
theorem sol : 7 ≤ Erdos151.H 23 := by
  unfold Erdos151.H
  apply le_csSup
  · refine ⟨23, fun k a => ?_⟩
    obtain ⟨s, c⟩ := a ⊥ (by simp)
    rw [← c.card_eq]; simpa using 𝔚                   s
  · intro G b; by_contra h; push Not at h
    exact ş G ⟨b, fun s c => h s (by simpa using c)⟩
end Final
end OMA_E151_R37

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 :=
  OMA_E151_R37.sol
