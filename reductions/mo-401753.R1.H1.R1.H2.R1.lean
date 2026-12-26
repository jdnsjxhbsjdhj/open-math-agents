import OMAReductions.R_mo_401753_R1_H1_R1

-- Reduction mo-401753.R1.H1.R1.H2.R1 of step mo-401753.R1.H1.R1.H2
-- Credit: @qixingyiguan
-- Source: https://mathoverflow.net/a/518491
-- Credit: Yuanhongde Wang for the finite-window approach to eventual periodicity.

namespace OMA.R_mo_401753_R1_H1_R1_H2_R1

open OMA.S_mo_401753 Multiset Filter

/-- Locality for one fixed background. Take the finite closure under internal
moves and B larger than its entries. An internal move reduces the background
sum, while a move on the new maximum reads one of the preceding B columns.
For the universal outcome predicate one can first use uniqueness of IsPSet
by induction on the sum of the entire position. -/
def H1 : Prop :=
  let G := fun (p : Multiset ℕ) (x : ℕ) => ∀ L, IsPSet L → x ::ₘ p ∈ L
  ∀ T : Finset ℕ, (∀ x ∈ T, 0 < x) →
    ∃ S : Finset (Multiset ℕ), T.val ∈ S ∧ ∃ B : ℕ, 0 < B ∧
      ∀ p ∈ S, ∀ u v : ℕ,
        (∀ i : Fin B, G p (u+i.val) ↔ G p (v+i.val)) →
        (∀ q ∈ S, q.sum < p.sum → (G q (u+B) ↔ G q (v+B))) →
        (G p (u+B) ↔ G p (v+B))

/-- Single-position return problem. A spacing rule can exclude exceptional
small or closely spaced backgrounds. No simultaneous returns are required,
and the new position need only pass the test on the entire background.
The spacing rule may be chosen separately for each finite horizon. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ b : ℕ → ℕ, ∀ T : Finset ℕ, 3 ≤ T.card → T.card ≤ N →
    (∀ x ∈ T, 0 < x ∧ b 0 < x) →
    (∀ x ∈ T, ∀ y ∈ T, x < y → 2*x ∣ y ∧ b x < y ∧ (b x).factorial ∣ y) →
    (∀ L, IsPSet L → ∀ U : Finset ℕ, U ⊆ T → 4 ≤ U.card → U.val ∈ L) →
    ∀ d : ℕ, 0 < d → ∀ M : ℕ, ∃ z : ℕ, M ≤ z ∧ d ∣ z ∧
      ∀ L, IsPSet L → z ::ₘ T.val ∈ L

lemma periodic (loc : H1) (T : Finset ℕ) (pos : ∀ x ∈ T, 0 < x) :
    ∃ a d : ℕ, 0 < d ∧ ∀ m ≥ a,
      ((∀ L, IsPSet L → m ::ₘ T.val ∈ L) ↔
        (∀ L, IsPSet L → (m+d) ::ₘ T.val ∈ L)) := by
  classical
  obtain ⟨S,hT,B,hB,rule⟩ := loc T pos
  let G := fun (p : Multiset ℕ) (x : ℕ) => ∀ L, IsPSet L → x ::ₘ p ∈ L
  let W : ℕ → ↥S → Fin B → Prop := fun m p i => G p.val (m+i.val)
  have step (u v : ℕ) (e : W u = W v) : W (u+1) = W (v+1) := by
    have last : ∀ n : ℕ, ∀ p ∈ S, p.sum = n → (G p (u+B) ↔ G p (v+B)) := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro p hp hn
        apply rule p hp u v
        · intro i
          exact Iff.of_eq (congrFun (congrFun e ⟨p,hp⟩) i)
        · intro q hq lt
          exact ih q.sum (lt.trans_eq hn) q hq rfl
    funext p i
    apply propext
    change G p.val (u+1+i.val) ↔ G p.val (v+1+i.val)
    by_cases hi : i.val+1 < B
    · have h := Iff.of_eq (congrFun (congrFun e p) ⟨i.val+1,hi⟩)
      change G p.val (u+(i.val+1)) ↔ G p.val (v+(i.val+1)) at h
      rwa [show u+1+i.val = u+(i.val+1) by omega, show v+1+i.val = v+(i.val+1) by omega]
    · rw [show u+1+i.val = u+B by omega, show v+1+i.val = v+B by omega]
      exact last _ p.val p.property rfl
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite W
  have rep : ∃ a d : ℕ, 0 < d ∧ W a = W (a+d) := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨i,j-i,by omega,by rwa [Nat.add_sub_of_le h.le]⟩
    · exact ⟨j,i-j,by omega,by rw [Nat.add_sub_of_le h.le,eq]⟩
  obtain ⟨a,d,hd,ha⟩ := rep
  refine ⟨a,d,hd,?_⟩
  intro m hm
  have all : W m = W (m+d) := by
    induction hm with
    | refl => exact ha
    | @step k _ ih =>
      rw [show k+1+d = k+d+1 by omega]
      exact step _ _ ih
  exact Iff.of_eq (congrFun (congrFun all ⟨T.val,hT⟩) ⟨0,hB⟩)

lemma factorial_tail (G : ℕ → Prop)
    (per : ∃ a d : ℕ, 0 < d ∧ ∀ m ≥ a, (G m ↔ G (m+d)))
    (hits : ∀ d : ℕ, 0 < d → ∀ M : ℕ, ∃ z : ℕ, M ≤ z ∧ d ∣ z ∧ G z) :
    ∀ᶠ k : ℕ in atTop, G k.factorial := by
  obtain ⟨a,d,hd,step⟩ := per
  obtain ⟨z,hz,dz,gz⟩ := hits d hd a
  have good (t : ℕ) : G (z + d*t) := by
    induction t with
    | zero => simpa using gz
    | succ t ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact (step _ (by omega)).mp ih
  filter_upwards [eventually_ge_atTop d, eventually_ge_atTop z] with k hk hzk
  obtain ⟨t,ht⟩ := Nat.dvd_sub (Nat.dvd_factorial hd hk) dz
  have hle := hzk.trans (Nat.self_le_factorial k)
  rw [show k.factorial = z + d*t by omega]
  exact good t

theorem main : H1 → H2 → OMA.R_mo_401753_R1_H1_R1.H2 := by
  classical
  intro loc single N _large
  obtain ⟨b,hit⟩ := single N
  let valid := fun A : Finset ℕ =>
    (∀ x ∈ A, 0 < x ∧ b 0 < x) ∧
    (∀ x ∈ A, ∀ y ∈ A, x < y → 2*x ∣ y ∧ b x < y ∧ (b x).factorial ∣ y) ∧
    (∀ L, IsPSet L → ∀ U : Finset ℕ, U ⊆ A → 4 ≤ U.card → U.val ∈ L)
  have build : ∀ n ≤ N, ∃ A : Finset ℕ, A.card = n ∧ valid A := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨∅,rfl,by simp [valid]⟩
    | succ n ih =>
      intro hn
      obtain ⟨A,ca,pa,chain,tests⟩ := ih (by omega)
      have ext : ∀ᶠ k : ℕ in atTop, ∀ T ∈ A.powerset, 3 ≤ T.card →
          ∀ L, IsPSet L → k.factorial ::ₘ T.val ∈ L := by
        apply (Finset.eventually_all _).2
        intro T hT
        by_cases ht : 3 ≤ T.card
        · have sub := Finset.mem_powerset.mp hT
          have bound := Finset.card_le_card sub
          have h := hit T ht (by omega) (fun x hx => pa x (sub hx))
            (fun x hx y hy => chain x (sub hx) y (sub hy))
            (fun L hl U hu => tests L hl U (hu.trans sub))
          exact (factorial_tail (fun z => ∀ L, IsPSet L → z ::ₘ T.val ∈ L)
            (periodic loc T (fun x hx => (pa x (sub hx)).1)) h).mono fun _ hh _ => hh
        · exact Eventually.of_forall fun _ h => (ht h).elim
      have space : ∀ᶠ k : ℕ in atTop, ∀ x ∈ A, x < k.factorial ∧
          2*x ∣ k.factorial ∧ b x < k.factorial ∧ (b x).factorial ∣ k.factorial := by
        apply (Finset.eventually_all _).2
        intro x hx
        filter_upwards [eventually_gt_atTop x, eventually_ge_atTop (2*x),
          eventually_gt_atTop (b x)] with k hk hd hb
        exact ⟨hk.trans_le (Nat.self_le_factorial k),
          Nat.dvd_factorial (Nat.mul_pos (by decide) (pa x hx).1) hd,
          hb.trans_le (Nat.self_le_factorial k), Nat.factorial_dvd_factorial hb.le⟩
      obtain ⟨k,ok,sp,hk⟩ := (ext.and (space.and (eventually_gt_atTop (b 0)))).exists
      let z := k.factorial
      have fresh : z ∉ A := fun h => lt_irrefl z (sp z h).1
      refine ⟨insert z A,by rw [Finset.card_insert_of_notMem fresh,ca],?_,?_,?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl|h
        · exact ⟨Nat.factorial_pos _,hk.trans_le (Nat.self_le_factorial k)⟩
        · exact pa x h
      · intro x hx y hy lt
        rcases Finset.mem_insert.mp hx with rfl|h
        · rcases Finset.mem_insert.mp hy with e|h'
          · exact (lt.ne e.symm).elim
          · exact (lt_asymm lt (sp y h').1).elim
        · rcases Finset.mem_insert.mp hy with rfl|h'
          · exact (sp x h).2
          · exact chain x h y h' lt
      · intro L hL U hu big
        by_cases hz : z ∈ U
        · have sub : U.erase z ⊆ A := by
            intro x hx
            obtain ⟨ne,h⟩ := Finset.mem_erase.mp hx
            exact (Finset.mem_insert.mp (hu h)).resolve_left ne
          have c := Finset.card_erase_add_one hz
          have win := ok (U.erase z) (Finset.mem_powerset.mpr sub) (by omega) L hL
          have e : U.val = z ::ₘ (U.erase z).val := by
            rw [← Finset.insert_val_of_notMem (Finset.notMem_erase z U), Finset.insert_erase hz]
          rw [e]
          exact win
        · apply tests L hL U _ big
          intro x hx
          exact (Finset.mem_insert.mp (hu hx)).resolve_left (fun e => hz (e ▸ hx))
  obtain ⟨A,ca,pa,chain,tests⟩ := build N le_rfl
  exact ⟨A,ca.ge,fun x h => (pa x h).1,fun x h y g lt => (chain x h y g lt).1,tests⟩

end OMA.R_mo_401753_R1_H1_R1_H2_R1
