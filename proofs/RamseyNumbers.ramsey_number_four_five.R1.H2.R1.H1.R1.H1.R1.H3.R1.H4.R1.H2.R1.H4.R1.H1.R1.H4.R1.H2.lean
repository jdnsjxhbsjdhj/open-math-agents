import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1

/-! Step H2: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2

private def bit (v : Nat) : Nat := Nat.shiftLeft 1 v
private def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)
private def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2
private def allBitsBelow (nv : Nat) (c : Nat × Nat) : Prop :=
  ∀ v, (c.1.testBit v = true ∨ c.2.testBit v = true) → v < nv
private lemma testBit_bit (v w : Nat) : (bit v).testBit w = decide (v = w) := by
  change (1 <<< v).testBit w = decide (v = w)
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
private lemma testBit_lor (x y w : Nat) :
    (Nat.lor x y).testBit w = (x.testBit w || y.testBit w) :=
  Nat.testBit_or x y w
private lemma land_comm_local (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]
private lemma lor_comm_local (x y : Nat) : x ||| y = y ||| x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]
private lemma testBit_eq_false_of_land_zero {x y : Nat} (h : x &&& y = 0) {v : Nat}
    (hx : x.testBit v = true) : y.testBit v = false := by
  have h0 : (x &&& y).testBit v = false := by rw [h]; simp
  rw [Nat.testBit_and, hx, Bool.true_and] at h0
  exact h0
private lemma exists_pow_two_of_land_pred_zero :
    ∀ d : Nat, d ≠ 0 → d &&& (d - 1) = 0 → ∃ v : Nat, d = 2 ^ v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hland
    by_cases h1 : d = 1
    · exact ⟨0, h1⟩
    have hmod : d % 2 = 0 := by
      by_contra hodd
      let k := d / 2
      have hdk : d = 2 * k + 1 := by omega
      have hkp : 1 ≤ k := by omega
      have hpred : d - 1 = 2 * k := by omega
      have heq : d &&& (d - 1) = 2 * k := by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero =>
          rw [Nat.testBit_and, hpred]
          simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_and, hpred, hdk, Nat.testBit_succ, Nat.testBit_succ]
          have h1' : (2 * k + 1) / 2 = k := by omega
          have h2' : (2 * k) / 2 = k := by omega
          rw [h1', h2', Bool.and_self]
      rw [hland] at heq
      omega
    let k := d / 2
    have hdk : d = 2 * k := by omega
    have hknz : k ≠ 0 := by omega
    have hkland : k &&& (k - 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hi : (d &&& (d - 1)).testBit (i + 1) = false := by rw [hland]; simp
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at hi
      have hd1 : d / 2 = k := by omega
      have hd2 : (d - 1) / 2 = k - 1 := by omega
      rw [hd1, hd2] at hi
      rw [Nat.testBit_and, Nat.zero_testBit]
      exact hi
    obtain ⟨v, hv⟩ := ih k (by omega) hknz hkland
    refine ⟨v + 1, ?_⟩
    rw [hdk, hv, pow_succ']
private def resStep : Nat × Nat → Nat × Nat → Option (Nat × Nat)
  | (p1, n1), (p2, n2) =>
    let d1 := Nat.land p1 n2
    let d2 := Nat.land n1 p2
    match Nat.beq d2 0 with
    | true =>
      match Nat.beq d1 0 with
      | false =>
        match Nat.beq (Nat.land d1 (Nat.sub d1 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d1, Nat.xor (Nat.lor n1 n2) d1)
        | false => none
      | true => none
    | false =>
      match Nat.beq d1 0 with
      | true =>
        match Nat.beq (Nat.land d2 (Nat.sub d2 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d2, Nat.xor (Nat.lor n1 n2) d2)
        | false => none
      | false => none
private lemma resDir_sound {a : Nat → Bool} {c1 c2 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2)
    (hd2 : c1.2 &&& c2.1 = 0) (hd1ne : c1.1 &&& c2.2 ≠ 0)
    (hpow : (c1.1 &&& c2.2) &&& ((c1.1 &&& c2.2) - 1) = 0) :
    validCl a ((c1.1 ||| c2.1) ^^^ (c1.1 &&& c2.2), (c1.2 ||| c2.2) ^^^ (c1.1 &&& c2.2)) := by
  set d1 := c1.1 &&& c2.2 with hd1def
  obtain ⟨v, hv⟩ := exists_pow_two_of_land_pred_zero d1 hd1ne hpow
  have hdv : ∀ w, d1.testBit w = decide (v = w) := by
    intro w; rw [hv, Nat.testBit_two_pow]
  have hp1v : c1.1.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.1
  have hn2v : c2.2.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.2
  have hn1v : c1.2.testBit v = false := testBit_eq_false_of_land_zero h1.1 hp1v
  have hp2v : c2.1.testBit v = false := by
    have h0 : (c2.1 &&& c2.2).testBit v = false := by rw [h2.1]; simp
    rw [Nat.testBit_and, hn2v, Bool.and_true] at h0; exact h0
  constructor
  · apply Nat.eq_of_testBit_eq
    intro w
    rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
        Nat.testBit_or, Nat.testBit_or, hdv]
    by_cases hvw : v = w
    · subst hvw
      simp [hp1v, hn2v, hn1v, hp2v]
    · simp only [decide_eq_false hvw, Bool.xor_false]
      have h12 : (c1.1 &&& c1.2).testBit w = false := by rw [h1.1]; simp
      have h22 : (c2.1 &&& c2.2).testBit w = false := by rw [h2.1]; simp
      have h12' : (c1.1 &&& c2.2).testBit w = false := by rw [← hd1def, hdv]; simp [hvw]
      have h21' : (c1.2 &&& c2.1).testBit w = false := by rw [hd2]; simp
      rw [Nat.testBit_and] at h12 h22 h12' h21'
      revert h12 h22 h12' h21'
      cases c1.1.testBit w <;> cases c2.1.testBit w <;>
        cases c1.2.testBit w <;> cases c2.2.testBit w <;> simp
  · cases hav : a v
    · obtain ⟨w, hw⟩ := h1.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨_, ha⟩ | ⟨hn, _⟩
        · rw [hav] at ha; cases ha
        · rw [hn1v] at hn; cases hn
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
    · obtain ⟨w, hw⟩ := h2.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨hp, _⟩ | ⟨_, ha⟩
        · rw [hp2v] at hp; cases hp
        · rw [hav] at ha; cases ha
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
theorem resStep_sound {a : Nat → Bool} {c1 c2 c3 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2) (hres : resStep c1 c2 = some c3) :
    validCl a c3 := by
  rcases c1 with ⟨p1, n1⟩
  rcases c2 with ⟨p2, n2⟩
  unfold resStep at hres
  dsimp only at hres
  cases he1 : Nat.beq (Nat.land n1 p2) 0 with
  | true =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | true => rw [he2] at hres; cases hres
    | false =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land p1 n2) (Nat.sub (Nat.land p1 n2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        exact resDir_sound h1 h2 (Nat.eq_of_beq_eq_true he1)
          (Nat.ne_of_beq_eq_false he2) (Nat.eq_of_beq_eq_true he3)
  | false =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | false => rw [he2] at hres; cases hres
    | true =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land n1 p2) (Nat.sub (Nat.land n1 p2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        have hcomm : p2 &&& n1 = n1 &&& p2 := land_comm_local _ _
        have hsym := resDir_sound h2 h1
          (by rw [land_comm_local]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [lor_comm_local p2 p1, lor_comm_local n2 n1, hcomm] at hsym
        exact hsym
private inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)
private def BTree.mkD {α : Type} (a : α) : Nat → BTree α
  | 0 => .leaf a
  | d + 1 => let sub := BTree.mkD a d; .node sub sub
private def BTree.get {α : Type} : BTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, k =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => l.get (Nat.shiftRight k 1)
    | false => r.get (Nat.shiftRight k 1)
private def BTree.set {α : Type} : BTree α → Nat → α → BTree α
  | .leaf _, _, x => .leaf x
  | .node l r, k, x =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => .node (l.set (Nat.shiftRight k 1) x) r
    | false => .node l (r.set (Nat.shiftRight k 1) x)
private def BTree.All {α : Type} (P : α → Prop) : BTree α → Prop
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
private lemma BTree.all_mkD {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    ∀ d, (BTree.mkD a d).All P
  | 0 => ha
  | d + 1 => ⟨BTree.all_mkD ha d, BTree.all_mkD ha d⟩
private lemma BTree.get_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k, P (t.get k)
  | .leaf v, hv, _ => hv
  | .node l r, ⟨hl, hr⟩, k => by
    unfold BTree.get
    cases Nat.beq (Nat.land k 1) 0
    · exact r.get_all hr _
    · exact l.get_all hl _
private lemma BTree.set_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k x, P x → (t.set k x).All P
  | .leaf _, _, _, _, hx => hx
  | .node l r, ⟨hl, hr⟩, k, x, hx => by
    unfold BTree.set
    cases Nat.beq (Nat.land k 1) 0
    · exact ⟨hl, r.set_all hr _ _ hx⟩
    · exact ⟨l.set_all hl _ _ hx, hr⟩
private def filterMaskAux {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.land m 1) 0 with
    | true => filterMaskAux (Nat.shiftRight m 1) cs acc
    | false => filterMaskAux (Nat.shiftRight m 1) cs (c :: acc)
private def filterMask {α : Type} (m : Nat) (cs : List α) : List α :=
  filterMaskAux m cs []
private lemma mem_filterMaskAux {α : Type} :
    ∀ (cs acc : List α) (m : Nat) (x : α),
      x ∈ filterMaskAux m cs acc → x ∈ cs ∨ x ∈ acc
  | [], acc, _, x, hx => by
    simp [filterMaskAux] at hx
    exact Or.inr hx
  | c :: cs, acc, m, x, hx => by
    unfold filterMaskAux at hx
    cases h : Nat.beq (Nat.land m 1) 0
    · rw [h] at hx
      rcases mem_filterMaskAux cs (c :: acc) _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h3
    · rw [h] at hx
      rcases mem_filterMaskAux cs acc _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · exact Or.inr h2
private lemma mem_filterMask {α : Type} {m : Nat} {cs : List α} {x : α}
    (hx : x ∈ filterMask m cs) : x ∈ cs := by
  rcases mem_filterMaskAux cs [] m x hx with h | h
  · exact h
  · cases h
private def loadTreeAux {α : Type} : BTree α → Nat → List α → BTree α
  | t, _, [] => t
  | t, idx, c :: cs => loadTreeAux (t.set idx c) (idx + 1) cs
private lemma loadTreeAux_all {α : Type} {P : α → Prop} :
    ∀ (cs : List α) (t : BTree α) (idx : Nat),
      t.All P → (∀ c ∈ cs, P c) → (loadTreeAux t idx cs).All P
  | [], _t, _, ht, _ => ht
  | c :: cs, t, idx, ht, hcs =>
    loadTreeAux_all cs (t.set idx c) (idx + 1)
      (t.set_all ht idx c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))
private def loadTree (depth : Nat) (cs : List (Nat × Nat)) : Option (BTree (Nat × Nat)) :=
  match cs with
  | [] => none
  | c0 :: _ => some (loadTreeAux (BTree.mkD c0 depth) 0 cs)
private lemma loadTree_all {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
    {t : BTree (Nat × Nat)} (hcs : ∀ c ∈ cs, P c) (hload : loadTree depth cs = some t) :
    t.All P := by
  cases cs with
  | nil => simp [loadTree] at hload
  | cons c0 rest =>
    simp only [loadTree, Option.some.injEq] at hload
    subst hload
    exact loadTreeAux_all (c0 :: rest) (BTree.mkD c0 depth) 0
      (BTree.all_mkD (hcs c0 List.mem_cons_self) depth) hcs
private inductive BitStream where
  | mk (cur rem : Nat) (chunks : List Nat)
private def BitStream.next (bits mask perChunkM1 : Nat) : BitStream → Option (Nat × BitStream)
  | .mk cur rem chunks =>
    match rem with
    | 0 =>
      match chunks with
      | [] => none
      | w :: ws => some (Nat.land w mask, .mk (Nat.shiftRight w bits) perChunkM1 ws)
    | r + 1 =>
      some (Nat.land cur mask, .mk (Nat.shiftRight cur bits) r chunks)
private def runChain (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (acc : Nat × Nat) (fuel : Nat) : Option ((Nat × Nat) × BitStream) :=
  match fuel with
  | 0 => none
  | f + 1 =>
    match st.next bits mask perChunkM1 with
    | none => none
    | some (tok, st1) =>
      match tok with
      | 0 => some (acc, st1)
      | sl + 1 =>
        match resStep acc (t.get sl) with
        | none => none
        | some acc' => runChain bits mask perChunkM1 t st1 acc' f
private lemma runChain_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat}
    {t : BTree (Nat × Nat)} (ht : t.All (validCl a)) :
    ∀ fuel st acc res st', validCl a acc →
      runChain bits mask perChunkM1 t st acc fuel = some (res, st') → validCl a res
  | 0, _, _, _, _, _, h => by simp [runChain] at h
  | f + 1, st, acc, res, st', hacc, h => by
    unfold runChain at h
    cases hnext : st.next bits mask perChunkM1 with
    | none => rw [hnext] at h; cases h
    | some p =>
      rcases p with ⟨tok, st1⟩
      rw [hnext] at h
      cases tok with
      | zero =>
        simp only at h
        injection h with hEq
        have : acc = res := congrArg Prod.fst hEq
        exact this ▸ hacc
      | succ sl =>
        dsimp only at h
        cases hres : resStep acc (t.get sl) with
        | none => rw [hres] at h; cases h
        | some acc' =>
          rw [hres] at h
          have hacc' : validCl a acc' := resStep_sound hacc (t.get_all ht sl) hres
          exact runChain_sound ht f st1 acc' res st' hacc' h
private def runSteps (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (steps : Nat) (chainFuel : Nat) : Bool :=
  match steps with
  | 0 => false
  | s + 1 =>
    match st.next bits mask perChunkM1 with
    | none => false
    | some (dstTok, st1) =>
      match dstTok with
      | 0 => false
      | dst + 1 =>
        match st1.next bits mask perChunkM1 with
        | none => false
        | some (firstTok, st2) =>
          match firstTok with
          | 0 => false
          | h0 + 1 =>
            match runChain bits mask perChunkM1 t st2 (t.get h0) chainFuel with
            | none => false
            | some ((p, n), st3) =>
              match Nat.beq p 0, Nat.beq n 0 with
              | true, true => true
              | _, _ => runSteps bits mask perChunkM1 (t.set dst (p, n)) st3 s chainFuel
theorem runSteps_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
    ∀ steps t st cf, t.All (validCl a) →
      runSteps bits mask perChunkM1 t st steps cf = true → False
  | 0, _, _, _, _, h => by simp [runSteps] at h
  | s + 1, t, st, cf, ht, h => by
    unfold runSteps at h
    cases h1 : st.next bits mask perChunkM1 with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨dstTok, st1⟩
      rw [h1] at h
      cases dstTok with
      | zero => cases h
      | succ dst =>
        dsimp only at h
        cases h2 : st1.next bits mask perChunkM1 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rcases p2 with ⟨firstTok, st2⟩
          rw [h2] at h
          cases firstTok with
          | zero => cases h
          | succ h0 =>
            dsimp only at h
            cases h3 : runChain bits mask perChunkM1 t st2 (t.get h0) cf with
            | none => rw [h3] at h; cases h
            | some p3 =>
              rcases p3 with ⟨⟨p, n⟩, st3⟩
              rw [h3] at h
              dsimp only at h
              have hcl : validCl a (p, n) := runChain_sound ht cf st2 (t.get h0) (p, n) st3 (t.get_all ht h0) h3
              cases hb1 : Nat.beq p 0 <;> cases hb2 : Nat.beq n 0
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · have hc1 : p = 0 := Nat.eq_of_beq_eq_true hb1
                have hc2 : n = 0 := Nat.eq_of_beq_eq_true hb2
                obtain ⟨v, hv⟩ := hcl.2
                rw [hc1, hc2] at hv
                simp at hv

private def checkAll (depth bits mask perChunkM1 steps fuel m : Nat) (L C : List (Nat × Nat))
    (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask m (L ++ C)) with
  | none => false
  | some t => runSteps bits mask perChunkM1 t (.mk 0 0 chunks) steps fuel

theorem refute (depth bits mask perChunkM1 steps fuel m : Nat) (L C : List (Nat × Nat)) (chunks : List Nat)
    (h : checkAll depth bits mask perChunkM1 steps fuel m L C chunks = true) (a : Nat → Bool)
    (hL : ∀ cl ∈ L, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false))
    (hC : ∀ cl ∈ C, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) :
    False := by
  have hAll : ∀ cl ∈ filterMask m (L ++ C), validCl a cl := by
    intro cl hcl
    rcases List.mem_append.mp (mem_filterMask hcl) with h1 | h2
    · exact hL cl h1
    · exact hC cl h2
  unfold checkAll at h
  cases hload : loadTree depth (filterMask m (L ++ C)) with
  | none => rw [hload] at h; cases h
  | some t =>
    rw [hload] at h
    exact runSteps_sound steps t _ fuel (loadTree_all hAll hload) h
set_option maxRecDepth 100000 in
private def cert0 : List Nat := [
  0x39d0cc08010000fd402001004fd8e71ce000fd219004008001fa8027f4fd4003f4864008010007ec005fabf97ea001fb0017eafe1fa800002fd5fbbf6000fd219bf57ecfd4003f4866fd5fa8007e90c8008010010cdfa3f4,
  0x4761211e8850e28bd1c08110e8061c00039d0cc0881100073a19812024000e680586e00000bf60067461b00039afd0018030007380bbfa000005fb0027ea73dfc800864035fc00039a019fb800020005fb0027ea734e6800,
  0x24739fa8027ec006194330081a03205606a0f024a0e47902822a1002c05ce7c3801f0e5b843a24d041b8c0d0f302cfcc10000dc208c3a0000400943239afd10820e1b235d33a6924d0e400432020048088040d01900600f,
  0x6e2000e68127ea009fb003008004080560c81a11e0450a61460843a8700190821839e0dc0a81b3b48b01587147b0ec00003008040091ea8700dd0843a000739fa3f5004fd800c3386400c0bc1539f058061e4870001fa010,
  0x480d982443b000004019cd0080091f1da3d40ac03a403c020c16a3f8760000180439b0c808810024006080680c81591e0510a61161dc18832dc51f43906e768f502b00c0351e8850e218041a2f3e42060d800832dc60dc1c,
  0x2a06ced22c0561c038bcf3c0d501786b8790f83485f3e5040000127e90c9b343d1b2dd9b912e87c00009366708dec9743d0008ee1e43c0009092083c8780000881039c048228530a28fa1d8374248401f81647e20c34866,
  0x880001fabf600400c020010220400932a87807ced02104684a1f8000400c4192468780000881002408411a12876000e6c32024fd5fb003020008020010d01902b0450a61460841b8770660c43a8700180380d420860e7837,
  0x5023646b8d824a9c87298a2e45cd631052e4002191cd7e83646b8d858a5cc001cd7e83c0b91735465c8003f41e23ed4ea9e314628002814fca004fa8550200097131502a04000110200480180487e0740f2120420881a9ea,
  0xf6211a2b616c6a04168d9248495a6a724f437498a6f2e4000e73f600200c08012022fd40200239afd219c32482848108223d40350e0183a4018e781b02a01d288166be95db3bce0f6211a2bcd0160b5a8b313c00ec04344,
  0x6012193f60028700c2120c80d41c1723d40359f3cd0be0b52618a000044e6bf5006fd800810024008023f486473a19a1c030059090680c815920a51042088429ea3b40180380d39e7480a81b4581c0b9026056868f0354,
  0x73408810024010014100d015829c3f88007403a12042d50f002f5026283c98a000044091ce0210c801801008d51e78680ac8490e016030065170700d66292135704403ced3ce04cd3db180905a78d4080002073808812,
  0x3140d4428713d48c0031cf02e06d0c18a000fd5fb00102204009003008008e6c100c8114298513141a43324c078a0417b2a03a848109ea3c001cc500039c04009001006734022506cc059080213b47a80e8074a6d503da81,
  0x800c2a05a0b67c02a000022fd4e701002400c021cd004629b38450a61451307045205d0803706a7a8030073f104000011020fd44287144cd9c00003008044081cd7ea009fb00139c048228530a21a20843b3b407415a12,
  0x8a14c28c3b03a8490e03502c7a90c21a00c01c0e1cf02a7e0448700f08b0c50007eafd80180139a0440801200800a0818a6741742a36778e0bc228530a2168159da3b00dc02a123ee1304223f0b60002a05d48016800001,
  0x8640100100300216c228530a20dc1a9da6a47a81580701a7801798a4aa9483485f3e2628000030021983c9f149c9342f98a00000c020010a61442dc3b3147682d80002273801804024735fabf60020080802b314d9de382f,
  0x49a03403c4179806ced01d884a05290690be7c4f880039c04409010438062083680d21a91886c0dc946210007ec00401011020fd59d1f8820181132520d910400003002184428863e3040000100241bc3e08745a934001cd,
  0x10e20500c4100000ce6c327eafd800804004044091ce02016c28bcc08a14e1d9da6a40ac0ea1206a7a80300701a73cf00170360bd0e01849b104f88660ce1ad189f10010c8e73f5004fd8e68040060061d9ea00c73c0bb52,
  0xb6d39e80f041c05ce7b5b882031aab5c6e8050948ec3aadc1338f11d21c86daae7246262180086afcdf98000230c9fa8027ec004e701002400c020450a68400b9cf018848f88513d50e82641847f066210008640100600f,
  0x250cc018040226282285342005ce7c1502c848f885b0a2d6c2b8690d51062103c872dc60c41669d10c263520f61e51c443000fd8009ce7e70d409433006042190117ea009fa1cd8840f0298458727c5b8c184210560b051,
  0x26ad2624000024fd2194332763c9b638472e4da23800006fd21943379836492b8288c000018040021ec2e9f088a00000803008045fb1da6a40ac3786b47088c3085a0de000018040de1b500444000fd1fa8027ec004e7010,
  0x88e0ac241d87044e87900f4247c47318b72c2b52f03c41c9b49398b000044c198b722e547493569262c003f5004004093f48650cdf9c35020fd8e701105680de813a1e48400b9cf01e84934a5c13a4cdcc983316e45ca8e9,
  0xa3119e806c0ce058f886f42413127c456aaf31c1447056120ec4488384a8c5b748350621c03c41c49d33a6d1b462c000117e90cdf9c35864fd4013f6002738018040200482285342005ce780c0b6800f805f0a3119e83cc,
  0x4b0761018da14c05132b953aa23cc48f17241bc00003020049f9c35864db1aaa1079883a1cbd088e3b12e38324c4d92d267000045f9c35864fd4013f600800c009ce020048e6c430d66282285342005ce780c0b6800f805f,
  0xde000023f386b0ce191ce02400c008107ec73408bf5004fd22198a08a14d0801702c7c42d8510de8482624f88ad54e780c7988e03386b0d87c10005f88cf409d18b1d63b14225c7070709541a8310e01e20e4ce49c15848,
  0x2473837bc705e16c228530a23684388b6a51041b9cf42005c6d000022041fa9cd0080092725588a1f1134440d801cfb8da000040091ce7ea009fb0018640442d8450a6144c521002c05ce780c887110378690cc9391c445,
  0x44c7de22007312000010117ea00c021ce02004837bc705e16c228530a29392ac450fc8a5a901706e840c5000006010e6bf5004fd8008100247382d8450a614441088400d480303739e8400b98900000c023f5004fd800810,
  0xdece82f98a0aa368c49f10b6114298514211080ba290f61852785a096624000020090c80881002400cc486f0b614c28b523ec0dc06a126aa130c5000022041fa80400473437bc705e16c228530a2625272553151143f07f,
  0xa41bc378007ec81437800024040e7004006fd4088020a214c2285b0def1c178da3129392ac450f28a5a901706e8402d8007ec005fa8020def1c17b3a3e21142a85f3146241aa3e4821e4c48007ec0080081002473808bf5,
  0x67a9ba00002404008a2f6640021900f4ce0021900c47c001fa3e243c000011dd3ba000013f566481400002008780f8800004784f0800002009fb3f565462c000027eaf1cc50000640bc180da3120000921e1b400015848,
  0x8648400b9cf01884a22c387991180e3d06d83c89d8294071081e20e886e5dc18ec884000939354b310c003f386b0c808bf5004fd1e80f28750620d41c4b896c761303aa3c474b918840002dc380000dc1a8386e8f1c00004,
  0x8651151786c0f50e10921002c05ce780f018f39a9c440461311486648cd622103e09a83a1cb6c7a0070791d18863b0733844da2c0933914d26044eb9789000131a5c25710c000117ea008009ce006fce1abf4866fd808012,
  0x878166240000250c8081ce006fd8009cd008fd4010110f50e222a2f0d9120278496a4d4c2000f39e05d04031422062249d100a02daa1d409a0690da2f0000400d81541f124001ce00401008bf5020049f9c357e800dfb001,
  0x7ec008008117eb0e0e780f6a613e1db5b8361c19d2290bb128001ce864010080127ec008008117eb0e22401739e03da984f876849adc1b09a1c038b3a45216a24000024044083f58708410404f09207d252578361d83aa26,
  0xe035e7b543f0794358640d112de500b89800008812478f381681948c210442378960000180439afd1fabf6002008e74330221c4380593d4768030077dc0a4159cf3f005c342437e4fc5f7a1743e06d0b80086401008012,
  0x2e8410404f0400c5a99ea89884406b5d0307940d9d1017130001ce024044083f545e1ea1c44889405d0820809e1241024a89906c3b226894000093f5020738e6c32008008018710e0165082080620c827a113d485c0c006,
  0x78d48f500600e73e2608a0d07ddf3000020048e72106cc059f10007ea009fb00186401001bf402004a19c380f48be25040079130e780f018d4cf204f876f89ada107c6165f2be645e000093f50090c8081ce006fd800c38,
  0x474402a374722160d9f78980021900401e030f5c4a000fd4013f60030c80243845ef8827be6093128e780f0187ad178007ea040e7011024f880bc4941008018a110308dd1c8540ec8ee25000006735fabf600201001040,
  0x2d2538c38e789e585de2e531c23de8bbc0010d0b09af634584003f33826fd7044f000fd2190d91d03b5300e8000739fb00139a011fa80200b128e78173d602cea1d3035138001ce70ee0099c4d00073401bf600204409004,
  0x732331de000022734023f386b0ca19bf486873802b5409a1c9e587a6d4f407913a1e2e45de2634b84e45388f7325a4a73a374c571d3000864044e68047e873a1abf3868f4002b5409a1c9e58f11e4e443d13826628dccb80,
  0x31c584480d4722b4c7888d336705e090831e6d56b908000c017a19b336001fa43239afcc791003106c48a11d382be587b121a8350003f3868c398b9ad3620021a3f386a5a4be14e30ef45d116131c6c4e0b2731c001cb39b,
  0x10cce73f386b0c9fa124266f412e0f21e229dc898f000fd800bf5004044021ce866fd1f9c3539a1e82784987095c300056a8134393cb6d402e251cf02e75039c4e05c081d31241ae361c013926e39dde1692f8538a7987,
  0x404f61ecbdb7ba4e49b8e731eef0be14e29e61cd89294cc2405d44f5caedcd31b5770420001cd7e835c6c2d7310351c90ba174001643911f0b5c003f5004fd8009cd7e812427c3889473dcd13e310b21ef0d74ca9a8481b1,
  0x45e0b9088180411262607a210d4c8400039a739fa80200604400804020fd9fa4337e70d42484f871128e7c4902e8211782e4220601044c0f49292b87589b0f0390733a31380280b668752241f00c0d5026b6a7963a0841d7,
  0x564b5cbb97625ca8c781736ea9f1410e514096c030007e90c9ccb761b2b5c003f48643c8c42a356c000daab056c5d8da8007e90c8791885406d400004004228341f7362000081ce7ea009fb00100812427c3889473c0ba08,
  0x2e8201002e422060840406a47a80380d3ca6c5a980b3a206daea1700c2800043200401001812022735fa0710e0165202450a613cf500600e034fc3cf3c0d50320680621ac3da3d48c796258690168dcff0196d46d4a22b6,
  0x2110e0e780f79c8491486648cd602b442080135074396d8f42218f21d8e1058139722964c092672e9a44e9e0000044093f646e88c2e977000fd82f07a0fa88c84000004fd4e71cd86401001bf600204117c3809e126251cf,
  0x738093f50200580c210410844189ea000040091ce864011fabf60040061c22f140d6d0801602e73c0780c210d4d00c3b08c1b8369773c01502ea4667419850000004fd8009ce022fd4080127e70d5fa43242005c0b177,
  0x188bc27af46b61c22222f0010c8090107ec00c00804022fd4011cf01828027c3b424d6c2606c4a013414a4e40676c2ca3f0cc8a8fb81a01c7557a000864044080120060100080f1410e2253530922010925009a0a4ed22f,
  0x46ebd225049424c9d280850c27c1178000060100084d05276993800864048083f600600408bf500401117a370a873c060a009f0ed0904c47e1dc432324a013414a033b6050ea80e0147e97a000864fd4013f6002040091cf,
  0x422bd11a81a6c2cd02ca3f4801d593a174261000da4a3a26c4028a0000040e7012006010f522f02e840278a08708d1a9449080cd000003008004088120e21b0f82370c2bd0003f5004fd80881002400c0200145e73c50438,
  0x7b2e98003f47f6d84003f47b0d64003f602088110000002009fb3f5674ce8000017ecf199a0000087e4fc8000b6f1c502170888bc000046a685c001ce7ea04808810006fd8009cd870280f522f02e8410435909e12410031,
  0x1c83b0773f9140000033f87f0000043c678c00448876074121da89600000804006768ed000040078c5c480000480835b6b60011f26787862c1382a3bcd6028442000010011de3bc001fb010442884004337f8ee000433,
  0xba1c99a1ed4400a5acba6498f6a28800008004f69ed000049b345600112c2a3278a67c43da4d05e901fd45404b1540020740d14a2a0007ec819030007ec81d03800008d522980039c062290000981381fa4c3c714004c51,
  0x86702e2c8007e902a2c00002404115a2b0000640e4368ae0000936c6d800225b5b664150198438accb11f8290f21743924c3da881ed35974d154000017eccb19600089710599054884d6e28bcd48d14a2a8330871591f879,
  0xf01d126a008a200002003400800004416641522135b47cf1d33c5186f1542703f6d89322b874696d200d34800110599054884d6d1f3c78a30de25a6779b14a2ab276d806a2bb480e88ad264588180ea2ca3f3f21ee2a800,
  0x6900022f3fa4388301745f000fd408a0c41800009011438870001ce02d178004416648f933a4d8a3154fca2b0bb1719f0148ba00000bf667ccf80045a8b60222e000004fd4089d58b6000013f53a7168000120208b62a800,
  0x115924c5e7b4ff61dc0042e09815a1a87b18600a7c4fc9f455bfd0010c9fa0d98c20000921a4340022402a8bb1800023c7b51740023e442d200a00a8b7108004416641511f267884d6de3b488bb179fd45f438831ac02f,
  0x8d0832210007f51221d81502718e324678a6c9e340008910ee323f88a70063345243919c003270691963300002404008a128ca000e68078c80022e45b80118a3180086e03a1b4018a5188000017ec00ce9401000010fd400,
  0x66422e2088b0001842d05a000005fb00367acf4000708891ac0002a0e022620c428d2cc842c6a00009815a508d20011f2676641503d85d88a1c9179f9668ce9100856b2d85d33b888419a3035b7fa0d019a4c42ef6817c4b,
  0xfd06c4710000480821042000230c6f4c49852f8aa8e0002190eb8de0000921542a0000936b6d60002a0576d11b800012022da1b400048a9103486610c8de368000240451ba370001302321c8d80011f0268d51ad9e85a,
  0x784f08004788f31e4004327e87346b8d91ea4f961c790010c881c7800043c8490c5b2b64001cd2124240043221e43c003f439a35e3b80086afcde84760011ce3a3918ea001fa0f18e8002193f41e51cc0047116038d2e472,
  0xfcd85b0b000fcd883100004808e11e6031e400432240480001152b647d7daf8354c6400434632be0001ce2b656c00432722e4881a6d0011da3ba6d1c4b663cbc22ac4548faf82ac0021911f23e000e691522a0021abf3,
  0x8f6f088a91f234be4ab0008f03f23d2c48f6000e68db1b60001f43b47cfe809a108b71ca3ac768ee5589426d70a3ecb31813004e055401202c663cb10616c689f47a37e67d8a9560010d18ab150007347ac7a0010d18d31a,
  0x2ac0cd084397f4f8db6be57cefa12ea5c2701bc004337c6f8c0018931462c1543686e1bcf8c6c87616cf088b8da15c2a2376641b234c6e0acdac1f0263ba025a686647c8150ac70708559b681a27116dc2c721b63923aad9,
  0x2084436b7ca000020023ecdac00156472cc91c8000e21b0c4a390000491c98900021430b3d2ac000170463e222c0043686e16c3798931462cf09f140a0a81343b3ba87845c6c8da15c2a0568dccc91bb6b07c19836469,
  0x48c9111f87d900002190ec8fe0011f47d4ce97230c774d40ce299f18951f8161da04ede03d87946ede0000043c51f8003e77d11f4003e8674154312467d000037a397cefa19d0550c691a3e0000ae1a9233e80001a5f2be7,
  0xfd0e68f090c0008a91f234be6428000df1f63e43686ef3c550b02710063fc81906a54c49fa908000020761087e8fd0000fe1f833482906000010043ef2080047d9001519946b0b0db629bfa0668464080002084508800,
  0xdf1f63e00990e3924246b6641512007d8852100006f8fb1f21b43748ae182a48446ee1641c840008f837c7d8f90da1bbcf01299dbc4846f497630c775b31ee42bc28e7219c546b48a1511bc830f5205ac01a8b63a63ac87,
  0x47d0da1b88b0df2123e47d78f224278444a02803e07b3c0780002678951f81e4890000250f23e4ce1be1b4378f9211f20417c714cf8c7e49a0b122c870b1222420000a815913488000fd40801144c8980000379921c0023e,
  0x914001bf3851d322800011797210000116d4da8004870121be44c3686e861fd3792ac8e445369882de4003cf8a6de44387c4a0de4003690f6211b6b7a270e15bc8e46f2001bd3861c8de8000116d2da40001243086000009,
  0x1c92316cc7b90b1cde148d00112e244650450eced0db8de3916cc7b90af0a431632c4b118a178332c6246000868c618c000868c518a00047c1bcab239114f9e20c8a916002453586ac99e450006d2daa4248a26ee1dbf8e9,
  0x4608c0003697f4da0350699091b922c650450eced45391d23e3200e8c43a832374920df9258262680f50d35679b2449c0e44e6df8000033cb2440036a6d206e48000702e189948f0007389913200001001b5291c0006dc6f,
  0x7ea04598b31001171ba1fd0352543b496000d7db783d92a000019fd3fa0001a3ce4cf191fc4533e20b9b781a49ad590f83592800008a1f43e00000bf63a124c000540aa8de49000002fd99e33c000009fab2f65e00008011,
  0x679249e543687e0764b05b05e1090633165e054044937940019e49287e0761b01c794f39b52670c2fe40ac9392d258003ce4cf0fc0e81e8cadaa1d8340441764a45c880dd24b01a92a1d1b7b5705ccc40400e68b25800002,
  0xdfa4533a0c525c0046e48b0ee423680d21a9bf496914daa484623e2f3c17019438df8003697f4da0350699091941143b3b40990c21a0360551806b4a80bcf8b2f86f19007008794dd2293cd67c0f42fbc83fa1924b000,
  0x2a25440043339c4ea4e8002b456cb030560a002199ce2492700049b1f85154e29c000a8d512a018f26c004771b72664d00070ca11410aa932001fa81044a894000027ead01a00007e90c8820f2206a88818000d01899d498,
  0xf71f99d05f680069b6bfa44a1ae4d29c90ca9e378e425e4dd6228770e5e0ba09612ee2d4380047cd000d36d538e19c2c9915a2a89cc9c60aa9d5380047cd024e9635523f0a2aa754e001ebb8f552544aa0c8740aa4001ce,
  0x1f64054eaa7000046193f5004735fa0130187547ac9b1e03c4b98f5000046193f5004735fa0130187547a93e29a5cd4d0f11ea00162ad11e63cc001cd1e63cc0001045c8b80026747cf9dac05c206f3a2443b01322625c97,
  0x918e19c29381542c23fa9c6daa1c004488770de2985c47cf9c81c980ec1ee25c65044768f8bfa45c1ae4d2821e63d553a228b617d4e49d2c65885b9b938e724deafb5380017c2a93726e400434626aa4003f644488800474,
  0x58aa75c2c74270db5e68137f116c710001c42aa1b38502a391fc8e2000049192320005e0ba2b0680001593136260014e2b42e8c4c000126c4a70004488770de29bcf013224f8c4b47c99c45be70b925c3b49879cd6081a87,
  0x8e7219562aa2784f0003848c2a013f1266c4000f044b8911941148787602437c8986d0dc45c8b6f2a1db40768a62103d85479e99e3f38670a4e200b6d2071fdfd4556261ae4d3401c4a1c0038c464389c728e2dc31c4f89e,
  0x91714e46a878d621c44b32554210f0000691105adb3247c0d019b6c55410817a503e2174072218b606955000882d6c1a36c066d21990544ce85d233ce0f69341101c90e1d915b62272e1e3f93c8ed1dd4528924caa80022b,
  0x6b6a1c0023e8d67821b4371161bd43c7c8fb14d9907c1087d155067112625438000047d0fa00086d0dcf8a3e8d622e2581f8cb21de3c8b11314e20aaa6d02114380047d0da1b88b0de024f04488970ee329f191208a43b79,
  0x2704e5c3c8c00112a298490b0915d000047ccc82a24578ed6c27849894de4001e047d0da1b88b0df1ad43c488f91f599054690900fa0418a6211230890ce6254380047d1ac3ec426900011f46b86d0dc4586f50f0ec19c7d,
  0x3002cdcaca0000600c0b9493e00237c3779e0691f45b4cef382088b8e66108247672d1c4a7b95150de073479352f0dea9526f0000e71522a40021abf3786f0c001ac35268d809a90010c88210400099d1f3588b602a4f000,
  0x82841a7bfa2105dde706b9068be40c8c70ce12379080010da1b88b47c1be3ec7c50ede5e79e04cee802784148ad3c2a0580b28de43c830f5205e748a6b006a4649e8b7169c346f31ede1cc94f940e46388e9886de00049f,
  0x10c882905000004f91f200000daab550010c8801000011ce3b085820fe0823c75449106782254911835378000a1cf023e86d0dc4586f8f91f5bcb7821112a298580d6914c4a370781d91e90800022d1f47d6f2f3d33833,
  0x6dade0002676b0f3a1bbcf8dee11c613913ee1d470e66f0002328340667c41702f8e6de0802678f040dac49b0ce400003f97f51941a0333e20b817c736aef3de38387f0401aa9f20c81a24a3580384150c2a107617d26100,
  0x90cb15621731d22a1433a0000a794e94e8f800080c7453ae800036d45cfe9c600086ef3e32a3e78e99c45b680a81ec420763e81a0803ce6f01ae2aa2b7f4d89b6c8c6f000133bce4989421bbcf1168c9a037870d266460f5,
  0x25ec15c38e671a5158c3143332040048693a99dac10379c8f80d48c8b6e1a3a46f58a5cc74a6f4fe9bc000a711e2795e26f2e89bc002676b040de723e71806a4649e8b7169c347e1b71bdd0174282aad4d486718001d047c,
  0x86e22e4bc3b8a61eda785c79ee30359784df26d4c8c01800011f3e789712232bc786e22e4bc3b8a61eda7978044768b205c79ee3035c9a4ced61e71f12c69bdb6bfa8b404d1105f902e19c29311cce35c79454de00099137,
  0x16e00133a3e7ced61e744a8de4c89b92f588c15c389f1cc9b9619757205358a1983326e97eafd00099dac10379c8f80d48c8b6e1a37ba04de0011f3e72071d94f29d8f83247f36d53e3d42fa221ea0011f3e789712232bc7,
  0x2ac3000043686e22c37a6747c7814390889112e1dc653e2f1c111da90f22de7c536f0f9c2e49892ef39ac07b0ec40cfa34f7181ae4d0c01eb276431632c49bdb6bfa8b404d1105f5fae19c28b08feb145b9b938e724deafb,
  0x2112508048c6ee379be9d41ce4dd42c9c8ee9e84688e1e6780bc97817ee3dcd86b29eaad4d4860b800225c488ca08a1d9da8f9276431632c4b115d0903c0002190ed3a8000011f8210000013f53a83d40006f86d0ddabc8a,
  0x75c710f0000700e1dbf8ae20000047175572a864e8bf000aad4d48611c0001303b0889284380016efe5fd43686e22c37887110171f44488970ee329f104521d0c498180f1c1a83b7f078e009f26b017c05a561eb1404287b,
  0x398c61da9c411c002399055348880000b86efe87a94f29a3fc8288189712232822876768ea0e72724dd112ce120af4b116553e594001371ce75005c377f43d4828ff29a53d671e0120730fc3b5388888004345e07e0003b3,
  0x2007507393926e594b217411caf54cb8b4442411b01a8e228c51401398ecdd71cb1a66857f88e000480e626f398001f9ae94de000ea4868e70dc73c5310b2123a2ae5a23fd1b0000228d9110002c85e0ba22211c318a79e0,
  0xb800219bef3ec001fa3ee396001fa81145059400002008734348823ee7d8038d30001705bbf97f50da1b88b0defa22444b877196298222ac76a43a1890926038b6742edaa44064016928438f59142052b8bf20a3fca694f,
  0x11c8e5fd06f86d0dc2a24689112e1dc658a608926c874303003b03b4983000023986d0de4198946e1504207611c8c8470008b10023445947b030470000de170470691a6218413e7314ce9b396539615431c873ec07df8243,
  0x6b0a1e4634d04eddd2b0e81bcdf54c0e726e2894d0f72905e8c02d211c000e714829000158ab91ee3dc0010529ee654d000002771438000228e91d0000248d11b0009384c899a61444000e7133266001fa810410820003f9,
  0x16e00000bf6006cb44700086d0dc5bbf97f41711c88e18042034067312170000890fa8d8600000b82ddfc88e4730da1bbcf7f422c378c06648dc35c53066105042114202800d448878d5d110598d61b643a367f08e816073,
  0x8cb1202386f86d0dc0b2293e815004ae95e00000223f4880ec221e25d2001fa8114528a4001ce006fd8008117ea7340200202c05ce8a2900a210fb816000009fab425a400034067312aac003f502004504a080000a42688e,
  0x49e8fd23859684001fb010404cb4003f602080d8c00000200cedb14000bf50401c0410da1baff9068fd238540b216235a36140fe9b4aff0010da1ba373121503b23f478210d8aff00004008a135fa001fd3f94ce1705b834,
  0x628c619688e684050edc5b01c02a41c0046e2101180002000c08c3239cfd4013f600211c1a04803885109818034c9c2682908208de31db01a75405228684179e700f39e05c0a9d33a002ced800022fd43a8650ee8a114000,
  0x69196240470df0da1b9db3621a19d1080bc99cfa45501216435ae946e7e91400067a8d82f1db000aad9d05e4730da1b9f443cb482e0b7069196242087f4bc1f1bf9112f911f4870460b01180008e1201a2ff64e0a426823,
  0x8c2e0b7069196240470df0da1bc7d7d0fddfc0699062204133a925209219560928a04400016f00543c520510d92b4370bf20d1ba2800008c118000461a8118000d41899d06a00008c11800046301140230008e42e0b7,
  0xbfc442390461705b8348cb1202386f86d0dd141890c815a002328bad65d31890002211c8230b82dc1a46589011c37c3686e8a17818946e158422465fe0003587e490bc00033a9048a03587e4908a00023792421123228,
  0x8268a20a42c77e4f80042a8568a00043239d0cc920e71da1101d8ba4cc240ea8007e90c9f9c357a0f78793df804e64be2c87c100df0c0476c060001cd39c00dfb001020045fa80200e016249d1030064e920f01c04cea807,
  0x7b6ffa06c277baffe07c280304906b8d87785f0a714f30e4f8b498e1202e86a412852e44788f88268a20a42c77e060003f5004fd800c3239afd1f9c351ae3b424844871138079cf3ab04a14929734994bc93e310241620f0,
  0x2404008bf5004fda19003008004e743339afd1f9c353e017a1c0a0088d4c079cf07601daa32788af2c054493ee92832b4a41284818c4d426064e88e726e3b49c81a09286e273fb7b00822643c0e6d4a054257b2ff205c26,
  0x89eb940c000022fd4013f686400c0200139d0cce6bf47e67c02f438088d4c7380f39e4dc7693903406424b2743713a22bcb07692839b5224835c6c3bc2d25f0a714f30e638b08901a8e45698f11f0264cd9a137ec205d000,
  0x24fd40100400200c088107ed0d6193f47e67c02f438140111a980f39e0ec03b5464e84c0cc494128481044c3a20c424c457967dd250656a4029a501a89a86c9c8ed1ce061010ba7a03c878b997225a4a718731c37cb0890,
  0x1aa29c47ba25744508e0bd62c29c003f35c8b946b11c1aac8c6a8007e65a4c394e31c584482e51b0000020013ae35c004654110f02a484490164050086b07f133bf97f43d45d0180512292b06d0300000080a0307705d000,
  0x7a03c9cc97c71c11c1a04839e05d1a3cc0e4134c3a12412f2dcb8200583c5c88a24b313d6409914e80c0d0ba3a675c0684f3b8014001ce866fce1abf4006fd800c327ea008e6c347a03c4be0f02745a46c1d201a3a4e9947,
  0x2c2351cb899336684d100d5ee66853800868c5c0680039cfd800811020fd40100386411c1a04801e73c0b80b00b1240e2144260681d04d3a679406805000739f9c3539a00c090117e8041fb3f50040121900100a7dc321f0,
  0x58cf42a4845fafe91b07391413c5021720035c059d41ce4dc7a93900aa6a4e4778e2ef23a97c14f0063c8ba17af0c8e90d1a8014004357e6f046a0007e6c485e80020832dc88ba0005f0b49871ce7502484f89c638a7090,
  0x8c2e0008d8140118000df0da1b85c16e11c1a465411120118885fe62641a488781502cb3d00afe533a3e45e29c0280048c1559946b91429c0018986d0de41aff1108e41185c06811c5b86f03100232a088789202cc87,
  0x45f0dd9946b6af22a25c7079e0f90b84379d151b681a91916dc238631e36c6aa6c4d03a45249f722e4cc214f72c354000db0862a059a6a93e39874b918f31e0c2167208221cb39422a2f86a0d50010d18b0d40010d18d888,
  0x264534a43951da000a89502a8b7c6f8001b6fe22dc5a1d23916cc7b90b1d5e10d8000011008d6000d61fc22f86ecca35b5791512e383cf42e10de70d57f48440d48c8b7169c30e41b69a96cc7b90a3a5e14751aa001ac3f8,
  0x7aab6a2d9b233c43a3c90d21a0021a32921a001fd2376641ac6d9321da36009b051be855e147393b2187c3d532e645ce8d8000678d63a81f0001fd3f86651adc313226ee1c6c12f60a37c76bc28e7275ccb9529e3c000137,
  0x4fd5980bb0008dd9906b86f20833c836b0fe117c6b6af22a25c7079e0f86b21779cfe87813970e398568b01b097d36c9c8ee604c039529a435eb91523ec158cafb8b71685c0bb354465908b8000fe0a890f2125506fadf,
  0x16e10de7b578e03545c4546da06a4645b708e18c78271b62ec6c0a81669764fc71722610b39042dae50b8ac01311e46a1158f0220598006b0fe19946b45f2290bbce70e3a63ac761b05c0c21802e63600039572c53c6c000,
  0x17600008a1b170002450a70dafe12b28704e29c00448896da05980046ecc835a3986d0de410679061bd0b85c6b02cdfc0560e08bd2348a8961700033d90e8dd9906b4730da1bc820ce1bd0bbce906015ac3f845f1ae4544b,
  0x438daa420a709e1241c0408a64012b8b8030821251d41ce4dc9c87403435e008d5732e6cc401800061cb48d872f1cc821888ed1c63c8d56206b46a80030e10059899176356388a24b036000479174c686a8003346b4d7af7,
  0x9061bd2305990e8d80c0b707d14c218a76af1ac368737f10012640150e069110274743a24629a5223dc6f184300a61c88a20300001b8a014e00059a3786d0de4186f6641ad1cc820ce9182cb3d90e17133bf97f402c7a805,
  0xd48702e448906fa01183109477a252567f017c409f20b800008b650b800002c3686e8e5992370d61713380b7f2fe87a81804714c5b84b4382e01881a3bd005fc0180002cc2e2677f2fea1b4370163d51bb320d68e641067,
  0x3ec0600001800a1be1b4370b8356258551702dc350d807c78d1e3597b8f6dd32151b409c6c0007ec8106d00000a7686d0271b0000350550be90c2a80017112c3533a67a1a4323e84780fc6a8000ae2e0000550aece82b800,
  0x86e2e0352ab6752086a85e10899cfa23f43c025f22e97c69346c000904fe4843fa49a3540005448d20c4205c0ef1751940074cd645c00010834c2e00000a1be1b4370301a82e44b1703542f8557e036011a468fa1a4e5965,
  0x8f12182d07f0247b9de810434870f7000fd20290e0010ce0310d000fd408a0b1ee0006c0182ac15002c3686e3681186f894fe5fd0720eccf51b0551e00001184a07a12d0a9e347ad65ee3a67b6368000182ac15037c36,
  0x6d815229b571081ae1ec618df2646c0008971223282200b1790c43b3b409a294017f0f1e1bc623d00613386f0000459c0180000140280000a0622444b438014000182ac1500286f86d0dc6c0231b51286a8f01ee1a955818,
  0x38e724deafb24800000bf6676474000570d49f54009f238001c33851dc3dc003f544e3c00045e8a6f3d268196aef39338da00112e244650450eced0058a5005fc374050f1e2f0b32acdb00c86f8a62103da4d45c3606c000,
  0x239276431635865d5c82c128625dc693900126ca6945542470001370f64709946f0d604c354410ae380520a312c4742f924936534a2aa11c000225c488ca08a1d9da93b218b192458ab08651240011de4e9622c6af8461b9,
  0x3b4099ba02890ef1c6d4378c41be4245b6627a22ba6788240db72170261edb00f045c0f4358f79351bc9913725ee1c770e027217c9d13e9371e87cac30de00225c488ca08a1d9da90c589618f91f4a989f0000027b09d000,
  0x8bc8621d9da04cdd01448778e1bcab0716d521110a2e0320380505f1ea78c1ec8a49b1050b90017efe4ea1371ca4b4828fd2869dd3c4711d2288e627c75ceb0e086f00036002c52802fe1f38570d512e244650451790c43b,
  0x26e4bdb038070ea0c35c7f1dd1dc8e473272290518962483800033a1e01746c0008971223282200b1790c43b3b409a294017f0dd01448778e3603506f0ec1924236701c368378001b0016294017f0f9c2b86a89712232822,
  0x6da3dc0993226e475c03871c21ae3f91c93440c9f49b8f43e5618e0000004f791c0001aa25c488ca08802c5e4310eced0268a5005fc374050f1c6d4626621bc173e76de066420d890e1da2d8570be175170706da3dc09932,
  0x5a225074ace398339d71b92482fc001ce2b2490004768e2b44808f9616eb0900f90006848c9c26043e4000058a5005fc3e70ae1a837c4b8911941145e4310eced0266e80a243bc71b50de314848b6cc43b02e6de38110870,
  0x7083800006f8971223282200b1790c43b3b409a294017f0dd01448778e1a82bbe71c0559b38716d52103222145c0640700a0be3d50288b3c722926c4142e4005fbf93a84dc7292d20a5347e9431f3276431632c51d15e973,
  0x16b235c30f9000009fab3f16a0009714471cac230c764f8a0a4e8b515827c520b14f65d56aacc19c2b0000bf16655a25c488ca08a1d9da00b14a00bf86e80a1b60198bc8601346203075077b841f2001b60191b4f38779d4,
  0x8bc860133c73e314c6d08449a1ec3435744a2d481c8d0d6d0189b861581bc000bf16655a25c488ca08a1d9da00b14a00bf86e80a1b64870ec9302a06f8bc860133c71c01a06018a674179128f98a63544206b206d01898ac,
  0x8eca0942c9d90c58c330ef1b83b95410720cb1ca680039c4b096000700e047793e00019434a3227400009233272000e68dc1b80019d11c0cc368000bf16655a25c488ca08a1d9da00b14a00bf86e80a1b64870ec9302a06f,
  0x1218b7aa353cb54628c50004147eab42b20004305c1081dc821545647b42ea9c5685d0aa0002083e959154000049af14f00003a25b318c912232bc74cf0dcf402f876089ba1da051238340662744f8a694d0012709912c,
  0xa803a2d94d16a4c4aa0ee0b800133c37897122328228762124707710c171158701b4176323742a8584aa0001ec41c832c72c2000e68f61ec00225c488ca08a1d88491c1dc4305c4561c0a78542a856563c8618b1da4e154,
  0x802fe1ba0286d80640c2677f316c098f90b921c3b24c07adbc3433a0bc2d51587078e3dc979320a8370771612b2c4c6290458e3140026786f12e244650450ec4248e0ee2182e22b0e03682ec646e8768143c791e371fd139,
  0x802fe22f4488970ee3282278e76a43a186e80a0130bf166150ab076498db01e8191f21be3145b03099dfc8130b88adb78700d03dd9d05e18ae1230a804fc27c378000df18a25c488ca08802c5e4310eced02617e2ccab452,
  0x7f116e1b86f8bc315c24616d8dd80c8546d0cc82c85890e76c1f0f94b499dfc81329af1caa46b2a8001c348f13e10d2e9540000480820e29a00008b491f200002c52802fe05bc650720d01b0bf18a000019e717e00002c52,
  0x7aa644cbb9d1be00002c52802fe1e3c629082ddc31598b70dc37bf93fd23c9912f0cc0cc2816505409db78ed26ec146fb874c0f0a3fc778e7276430f87aa644cbb9d312000009d92ca000013f5022d04ac8008c401629401,
  0xd08f0c70000248d4c4800316c60188ed000552310058a5005fc45e0a9211990598d6160ed8df3d4094c5b1806237c004629082dc02c52802fe22dbc770c62533c6f1b63e40cb6e91e4c8978ed26ec146fbc28e7276430f8,
  0x8d7145fca2b02666c0015404e0a8c88058a5005fc3c71bf18a1b86f8bc798f4834066dd922c9c49a3009f19b00118a1b8058a5005fc45e3d43b41502504f21198afd3cc064209896e8638161910001502e87288acd19d01e,
  0x8b035e2c99b000238c582c0601bc02c52802fe22f0c08a28f0cd80086e3141c9912a8000378058a5005fc45e2a837cc8bc733662c470390589151ec511be000aa19100b14a00bf878e37e3145b0df178cd8b704a91520348]

set_option maxRecDepth 100000 in
private def cert1 : List Nat := [
  0xb31ac2c1db342f1cd78650cc930ff0314ce81c7c8130324e4d08009086bc7ca17032131b738570e4dcd78003170dd338ef2cae1c171af0007a99684302685dfca673420004718b0581bc0299b48a8f41c40e3d4cb606844,
  0x802fe22dc5e032625b618e062cca35b6e0264e4d938570e4dcc70000ea1943b9b2364000011f5364000378058bc76c6006848a564d78c0000150d78001be016294011dd189fc45b86f178c588e0600b0aa19b0a921199159,
  0x7727480015a34e9bce880031671c129cc000fd5051c70005506f8058a5004774627f116e1b86f8bc0b0c73ce4ce3bdfc8136be6ca28b8737e914170313d0db02612e3841609f18e0012709925f3840000823137e00002c52,
  0x3a2640ea9a534a001f9ae8320000aa0058a5005fc3c71be3b86e4628b61be2f18e6620f8e60192624b9e72671defe409b5f365145c39bf48a1302c1de27d270991c28ed218e89d23aa640ce3d231c001f9ae63aa0021abf3,
  0x3bc770dc21444889adb214000e690a2140023b47393ae547e9d23ae76488913244481e29d90010c888911000fcd751d90010d5f9bbb3ae00091921236c88e90008644849080000b14a00bf878e1be4e132384e14199de,
  0x72a3f4600002143bc6e0ee2c229057911244bf05200039a4588880086afcde20af000fe1003c78e7276433952d0619ca0af722444902fc33ec68c10c270ab0c520a400121a39bd6750440889bc5b6ef4da1110010c888110,
  0xde016294017f1211990b78d6165228df000016294017f0f1cd08df1dc3723145b0df178aa0c031c0981802a65e71cc53314a00649892e07c930d94510c81c8dfa451f2161338ef2c2fe4d29d98c24285212315f1ce4e9d2,
  0x4790388900000a7a837c52802fe0128268cacc63e8311be000029a11807a8c88258ca300001a18c4016294017f116c37c5e78e302438df0a81d888a458d715515b48026fe4600008c50dc02c52802fe05b82806879888800,
  0xaef9c6fbc722644522c6b8a28851723d0bb2101283e07e8646000000b14a00bf878e1be2f18b11c0c0160394789162891300015c3546286e1bc02c521be62c470ed6300c01602e29a44889c5881b1646f80000275889800,
  0x86e300ab1112a8cc8600001810dc02c52802fe0889568c52105bc5b8bc1a82bbe737e8840c85f3987fe1e267244fe4099540004590d03a2440000921622c000360df2220003886e3fa37c004620de016294017f11786006a,
  0x22d68c8800006d1cc70000500ad2195600030002c52802fe22f3328aa150ab4450ba1ec39334442880f69b18c720c09b596c2029fcba677099e301542a8001990546b6ff41a03349885ded02f896cc4aa00000b14a00bf8,
  0x31623a1e02c0608f23e8558a2f703202e096f6d0021a22ce983cb5948435c2201300055002c52802fe1f3c5e45c8842ea260be1a8df8190ae3003795640b0f10d0268fa0b48b23c8a21924398e026095b499107004c00010,
  0x867078c88007e9074c700011c62c1606f06044a068c000b14a00bf87cf1f61e02e227194a684c8b078e2c95400004c02c52802fe23586f78e44d2106c226000378058a5005fc45e2a81a82bbe737e885170190be17513013,
  0x50161ba23c05837c000058a4238898b70731947688e00004caa19b2261b8898002a866c098058a5005fc11131c64437c1f2267a83607111c62c160302250346045e486800d084929a1122c1e38b244c0024d0b0908d0800,
  0x16e30002c52802fe0f52085fb0f0188197ce1d49ca3c8b10301d82c8b237e439fa1be001f3c84664da235c908c520c6fc481be001f3b328d7241b54844a88de0fc5231c066009910140386fbcf5a40d032a083d4c6200041,
  0x26016294017f11ac3798e48a4443619148507c6f800026016294017f11ac3798e16e37c62c65322f1c1a4204850846280011c0ac1401300b14a00bf88d6300378df78e0e41a37448414241a461be0004706f2ac04c3702b,
  0x61642c8611e77c37c004357e6f00aa000232705811190011da3bad990b1ede1113000152291ea0871b9b50ed05437c0036b904180628001801bc02c52802fe0470c51be16de39ea04a8201d8448cb0f11e1e336402847000,
  0x868bcc8580011c04c2cb3d0b0016294017f0800300c018b21c2bc5e46c1523586f79f14c0c8df78e0cdaba6779c3e41800a3170001302a0ea775b404c6db1c1c243d8e44ba3ac768ee44c7226d302600b31011f6c648c954,
  0x6205e486000240479802f9604344688001be2dc4705490801629401014300098580b2cf5fc2000c10003ac6b90e1481ca0818b1b818c8a3d41108036a0331787a85745e39533bf926e7509689415a7e0859bb240be486000,
  0x168c05de11e30e5a45d31a1740023b0df16e2382a4848e201629401014300098580b2cf5fc2000c10003ac6b90e1481ca0818b1b818c8a3d41108005745e751b512d52b2700cc5e1ea39533bf926e8d88c90c7782e868b0b,
  0x74a550004347a2430000df16e2382a48400b14a0080a18004c2c05967afe1000608001d635c870a40e5040c58dc0c6451ea088401b50198bc3d42ba2f1ca99dfc9373a84b4768278ed27238a954e8430d11b035abe57f1bb,
  0x261602cb3d7f0800304000eb1ae4385207282062c6e063228f5044200da80cc5e1ea15d178e54cefe49b9d425a0b07686f1751ce434748eab10b99792c89605139730ee644a10c2a8630d119b1740021abf376e66c00434,
  0x1be2dc4705490801629401014300098580b2cf5fc2000c10003ac6b90e1481ca0818b1b818c8a3d41108005745e751b512d0583b41386f1751de3b2584bd1ce3a8a2138e5dcc9871380006f8b711c152420058a5004050c0,
  0x1ea15d178e54cefe49b9d425a3b63b47390d1d23a8e91442505a29772e614b60ba2c82ecbca6f3326ec8f31c144001f9ae72f2000d11b07582ec0010c2a8630d119b1740024ec7373261cb497c72e2645daf801a49051000,
  0x1a2250440008eae44808fb616eb0900ba000590b4967176e648c8941687e0d30b4000fcd860b40002706f8b711c152420058a5004050c00261602cb3d7f0800304000eb1ae4385207282062c6e063228f5044200da80cc5e,
  0xa815c2c85846d21d9e8c54001806f8b70a40e637484410da8f50ed0140c40cc001ea1d64522f08899c803f925a7509b8e513828a3bc7152b1d45a0883446c0b00ba5f2414821bb17ac048f088000a548c8ba20862044154,
  0x802fe0378c00271ac4406a3b61a0d888a0b2b4835819138915210b70900d17e805000220350058bc76c3433a0bc228601f41aa025690198a5005fc05b78ebf447489098270000104282380001300b14a00bf88d63022f08e,
  0x15ca405d8007ea8a85d00047cf9d33bce5fa0d019a4589421831b6866809c5b8000b720df43421401e45a00002083c510000b604c1a2fd110c9c2789c0001bdfd46529a8401d0880000140a86f0000140d8130000162f452,
  0x16e00002a4447cf9d338b7036071b4a070ee2104313948a2e81a0288947a4209ea4225dc600a60d1174fcba66b22dc000058c31dc68c7152ea49358a614c002199251a20023b3738871ce434741b71bc5dac5180000580a3,
  0x56e5e0530008664ec8c8008ba7e5d33592000011f05b78f1942784989437c0023e16e16de3c651da09c27c4a16e00002a3e16e0b82388b66283122c3701c06c88c106648c0350b70008f9223e716e12017a4531621815368,
  0x1be2de2923e14c0d019a458943008f3689201a85300048a21830a4467822e1b91e00009c253348fa1851b8c00000146f8b78a48f933a085fa0b80d81c4891f5b49770ee210431892722e80a45b2001a0534761811cc8cab3,
  0x48a480000057ce1a92202e08e22e1b91146006c0e12525a001faa0d24a0000286a47c99e3ebce05c11c0d81c16e7322f1200000451c0b70000151f0b78a437c5304805e9148f18a4188de3681b0d422d1843722229800005,
  0x4a0ee44b2d47ad65ee3a67b65900002e1160fcc518b86f06c129370b4580000a647cf9c901540b71f4170471160fcc518b86f06c129370b44800024408e22d22c3710a1849b954000004019ee26e0005323e24016c2412d,
  0x138148346305a40012014c8f8b015410c1dc4224509cc9c1484d0681058c3143d48c80a45b01c02a00160000580b00002c01399384414e2103da3f2c00011f3c72c05919a0251402103da3f2c00011f3c70b61842d043,
  0x89637d0601b02acc62443b8cc22c074373151941123e6e80f62fb7e240109978097901d8391fd4a017c9b9200011221da678fcf380486a8a053c9000047d07c531202c08dd9945231c6448896948af1cf5025316c60170a6,
  0x79c06db69858a4580003f6446614004468ed1cc8cab75665e0bb80000b1221dc6689637d1f267166da43501b79c8c0179113e30dcb000000b1221dc6689637d1f02e116cc50643701c06c904102222cd1806a2400000282e,
  0x310000028157f410817c6965e1c82e80923a4740044887719a258df47c99c353e779c10817b314187c5fd43701c71de53cd8a461c00005036071b7185000014904488971941143b3b437d3396010a1844344549e5dc1306a,
  0x1ed0d9b581c02a344a63f94cf1e00c2a08e24080716b19031d6033958c2609c09451cb355f89f1722f4ae1c639066d929ca1300021a2f1336000e715c2b8000858bd6163485e8008e726d4ec78208d58cc8000bd1159d068,
  0x320003b0540d0628164738ed1de4e02f05c22844a9e3322104c1b18a4064971448c83d94caa06e85a8ba8c319833dc408d5a04c62dc71204039633391de0640007646415239c768ef272308683140bc170891086c61bc64,
  0x89637cc292030edb2328223b499dfd01523af38c429c2ee1a03b0193142d526232627235a0386158234004738ed184450686d8e100ca4c0ec8dcac92e8e2a540c8008e71da3088a708db02083b074da02a0760325e0ba299,
  0x303a8812c517a0013387646415044c618ed2764316217a2a84d8ab8dea10421b186f0d80e1362980623a0ea01cb199c8c829cac166abf2ea29448ad413600230a7c5051bc943f917a00002977130000028a62c11221dc66,
  0x3ee928320cc0001043418a05ecea492370bc22844c666d8e112603b074d0232ab417b14cfa08418f264638008ef1843418a05c0ed1b876464225a02b41c4210d8c371ed0d80e0157f299c0c1022e631c004371ec3721b01c,
  0x3b4e185609b02c058000683140bc172676752491b85e11422420c4a18e08013849488769228840580e5938075fafe80b0ba03805800010024fd800c32008fd40122d0e28d46600739e03da99e20d00259f807000010011b1,
  0x14c5822443b8cd12c6f98524061db646504499c46a0c05ef38c42501301a03b019498d015a0168df235c21f41582f40b00011a29a258df4180bd339608910ee3318579c620901874a1194110980ec9300cb40568db11f374,
  0x6e8234000161151222b36c87b18637a855044b8450001140591f24278e37cb233404a2812007b1140000b23e1668dd2145278e37cf504304ac9c76b6c87c2280001602c000534488970ec6fc66240580c298702c2cc0b000,
  0x1d8390a67930dc049e318e00001b5014c0000b23e4ce9082dbc71bf1f41f84c4771fa253dc6b2125ed94d74c0fc0001647c2352105b1bf1f42709b0000591f08a11a909e38df64e13c223e21140022444b87719411036,
  0x2c8f93388a0d4f9c4d83f89112e1fc408771950e25430a08a2f45279cdd01321a18e0f5b6b630de1c83db4391e33c7112e8de9e04500000a4d8710008a692e3237407a3ddab49101233c000c74961ede48093c6d321b8c7,
  0x912cb51db597b8e99ed8ed001122258b38ca214112551360004501647c99c353e71360fe2444b87f1021dc654389501145e8a421430b7414d115108c786e1b8098cf79c024131e36c60f41f8000067ec678007ec89063800,
  0x2cfe43781307e72cfb21f09ec9e321f1062fe02008e076f9a292378201ec450ed0009012283b11400002c49080000278496e80e0200a207e0011f0161140fc4da420b6f1c76be209e1262501600037d1f3c70b610c1283b,
  0x6afe0e5a417e4fc4fb21f64e48a1f06e820cc88e80048416c0b3f90261bc2784907e906323f8396fc9f89f643ec9cf88311da0e0ed02523b0402d4533e4210768009228dd9945200cce45300b23a00121049482fc9f885b,
  0x6707c8e92046eda0c702532262ced0d73fc0b81c00a50e35c0011d02cfe43794f1103b43b0720ee260aa0382400000b3f91103b41a03a076da12295410c474000167f204c37bfa48416c7691d080f881d8ed00016de3837,
  0x3fc4702f2430dce109747252a35c0007b82114c900001ae059fcbfa5382207683448a4762288523a0000b3f91103b41a2451aefe94e41f0268dd9918e0dc1c4c89fd239190e585e3c28e8179f6486fc08e80002cfe4440ed,
  0xde9142d84907eda9e74647f03a0458d579e2388ebcd0ca0e012a3c36a018a22b65ae3889729725000000bf665c474000ed83e059fc8137f42201a0331aea710d11d0b6f1c1c0358c8fe045c912408dd9945231cce4c88e8,
  0x11416c1fa3d8c8fe0458d579a194940000900d02388e2c00011bc521da059fc813250120b4b6a2500011b98e1db07cc8c5266435c0b3f90264a037111475191fc1cb3ec22df811d4860a89400046f149990d71da059fc813,
  0x3449144583f8c8664000610b49141d83f47afe03bbcd344001f58167f204c37b3a23861cc411e2740fd9f3f833200219bea310001fa3e930e0001782a3165dc000d71db07c0b3f90261bd1bc5231c6448e1280c6178b0245,
  0x2644bc9a27a23c0000822c1da0000b3f90261bc768d72505dc8f03408e5817e8a28a4c9c1d23209e1de400d70004a06b8ed02cfe40986f3331488f23207e1c83b0778c8fe045c106aa2281c04023c0000b3f90261bccc861,
  0x8001c08f087701270962854faa086f0664f2a185808700112d0e4523a821d9f0690cc369bd8e710e00225c650450ee47064439149fcbfa3b41742fa9c10e4a03335668a0b40419910e000011df332000ea3516f639c94000,
  0x6a2d5e1b8cc001121fc8880450eced0b3026fe81a08d05626e2b2558c8fe0438d58a41d8340840f6925e734553802c1db510d0001fcc4b8ca08a1dc8e3b40a233374439191fc467904330d88150371b8322174aeda876a1f,
  0xec8ca2914f8c8dd01eb6c026fe9ab33910923c7792e1cee000cb136802b07380002cfe64e13250439c004455382606f00078f191fc1208209404c03b0ec53c6d0000d1121fc8880442cc4da550ec92466035076a044d800,
  0x2c35c3409b890fe4440228762cc378da6af0dc8e05d4a02603b23229edb1fd313680478830ac70ce10904618feb353f09f158000029342400000294c23c0000b0d70d026e243f911008a1d8b30de369abc3723817528098,
  0x7d112c2e00002cfe437bfa1af12059c3b110088ed0681363686f0856ae0661bc692381740c8001ae0584d868890fe4440228762cc378da89604dabc37238175280980ec8c87380e0302b239905208065520e00b8064000e7,
  0x22cd86b80015816c242451580012324308e1281e9161580002f0623121880007b0bb14c8e4371360000b3f91100d00cc378c87f9e3be701c915ab44b05cdf8c50680000d01986a7f204dfd08b3e2d5c6abcf05ef1c34c94,
  0x1bc0017ebc779c99c6d3561bc0b46d0003147783483d6ac378002fd1b47799883601c7c46d00078ef3933bf905a0b1b7b7489a0d9e78f71de4c9c08da000bf5afbce4cefe5fd3cf1ead101a00b010cc46b82d8a4dbc6b800,
  0x3d61b8e7316cc50432f01c0cc108266d4152084501db1ad228360722fc738001eb0dc73bce5fa4a13383301c7a0738006d4bf42a410066086280ed6bf1ac1624517e0d89400005e0c8180de0560990d0e7000004019d8,
  0x8a40389943668ccc49a12f2504b24dc9d90c588b1ad4372518de95c1a81ec0014828ab509600023252a4d928000da82a2fd272d7c76bce4cefe5fd3c78d63687383304202d228360722fc738001ce39c000e70b60dd7e8e7,
  0xdefe83b01d79514a4a84205ed8de4b3107a021e401d0001885643f03a07a32834434099b507b0ec074001396be3b5e72677f2fe9b52fd0a835e1bc6478f1ac7387b0d63c1a891c0660d02fa453fb0fc1137407b255ab0f7,
  0x1047c80f0000321a80b01d8905dc0f055486470414377d011c4581d00112024827094a1e3ebf803c0000c8167f22202e4378c84702f81d3fa074000167f22200c85c8c8f1c1a2450440cdba44b86e4702f868136f9c35013,
  0x4820d40e8000b91900b0d50321a5fc1f20be0740f3f91101a809c4b0448722934b0d00d4b92520d0000f93f97f4d452a00b0bad143400003a0780b3f9110f1d210cc11a1700001902cfe40986f8909082d84907e15520bf8,
  0x6c626c7f17e56aa7c4101e0001ec4116254a26c000052322080029d544a906307b00016de3b6a7f10403400003c059fc88803a0652105b78e0d5fc0554827c84185c0000640b3f903a0784405c8c8fe06a8693e417c34242,
  0x6def3a290170160687a8170010c8e73f5004fd80080f39e05c0a9d33a002c0b8000261bc2d83f78e2201f80003a064350167f204dfd01e11017225c3b044870ed4520d0d452a41010a184433f888a885ba06e19e02de7026,
  0x4891902388b1ce00009a300e312225c3b1101a1b54660440be4718a92c35c003f48442b00001e03a064350167f204dfd4100c2219fc11c86e0fcaa448876234459f105ef39b78170171707a81a0b80000281702e001fd01b,
  0x39622cfb3f003c16c179e103c0012b88e0660780000100800cf801d0000580c80002cfe4098190d40740f05c4601b91d0ac1ae39df38691e06299d42405e1540b00086708c780000d435c7385b07efa23204711639c0012d,
  0x70099c991fe52c3a8348000260642a05716707d1b98e322cc82c05903b1480f1600df1782d84205e5dcf521a3151b819c8e91e0f87112e29ea5c32c618ed1ce4e88256ee50990b2730984bd85c000580370632228e9fbc64,
  0x2a43807000086ac18700008a4cb21b80b1eb1680d0d700099dfcb2789a3bdc0b862642b00005c0260642a05716707d1b98e322cc82c05903b1480f1600df1781708b08c628c5c6407e77a478278dc4881292e538178703ce,
  0x431910001d0c003a2d81a7f417cc485d8a50de1b47f1c23b92d4771a8e5dc8b9917c464a508c20c3e0cd8e72ba461880f00010d1770e70011910001d0c114a1bc368e6410b398472ce507b14a1c0f54cf15c1a835000151,
  0x1580005146478ed7de72677f2fea28b5601d16db781a8a50de1b49303a8002f860312175b50ac066084218d742a0a4139c717e8887b93493e3c1c38ef3a82a06a25d72ee45ccc7717c5b0a508c1f066cae99a354c7c10800,
  0x321502b8b383e8dcc71916641602c81d8a5178378132c00782e06911c0ce47453071192479fd1580b1258756def343100e1ee388971fe52f1bc2e0008c81502bb320b01664701d31462cef0278dc0941f29c29e17832821,
  0x20fda198127e90c8500440770e003a343e0d4a249cf01e032253533c412431bd8012849072357b2cfce9b2704a092053db0ce06925b2a40702dee02e81ad9a1ec0f1b30452d25825c01c00005038070000410667a834800,
  0x4187c4c2c6907c179258f90ea039a580c0000642a05746e1a5990580b32382e3f947c2ce0f98e3227f488a6703b14a2f2170c41780e0072c0da41f24b8fc1d404b6d7920b81298b018001e380700e00001804022fd401001,
  0x8a66c438410460048003f77f22723208b0b604c37bfa5fa2884444b0740f81e04f16803126c8e36201807806000041ae80f0000642a0576641602c81d46e63a290b383e6442e3f94ce8f8889fd0d3238060300b6120bb98b,
  0x16c060190a89502bb320b01640ea378bc2ccc518b3980a81281c5389542f03e4921942e1e13e28f8262008e01ba1e85c0000300c8540ae8de294376a299c7cb4b01c17000030064954120007eefe409bfa7f119126c8e,
  0xf81612107c000005fb32b1a8000019e4168000560ac0002b19384314e2b0002531be13dfcc8e0de04c1c82c1442b00000c0321502bb320b0164c58294109501b83991c2800000c0321502bb320b216d2a0243161701485c,
  0x668082418710ca3b5af82c3b43782780b3421f0100000f81c22207c000f3933a420a8165b52000741805a35706c1f0004831ae0c48eb344cef946287c49b1545a9080161c4371fd0e20019a0200ba8c0ac80a1a80b0ed04f,
  0x1bcc6021a550de04dfc43706c2d01000b0c61882f3370e30003e0d98c31fd31a614b82a010000522a506e8d9000388971314ea1f0000040046c4fba4f0ca1c40003179c99c6bb180410dc6f165070080003ce1ae0c5b7b18,
  0xaecc82c05991c0312a84f040170661854cef38388000321502bb320b01664700c4aa13d2a04314d0dc2802003a18c2f0cc69e1c404c000e20002e00c0321502bb320b01640ea378a5178598a01589502702964e13503b14,
  0x14e110370000e2170060190a815d990580b20751bc528bc2cc37063400fddfc10e7f204db53ce4740f88684080e0e12bb5109810c05b35080000060190a815d990580b2956470500e21b92920004efe18a0710001c40c854,
  0xe0270003f77f204dfc4640b6270458060660d41c01203320c503cd89687c0d3cf1001a0030007eefe5fd3f88c920de6be88a41f229af4820cc8500000d61e62a87c0001001000c0321502bb320b0fde320cc8a61b80c800,
  0x3c1a92ba3a7e07d80f00083e0311bb328a46383819103a0780f00079afa22923714e000033f78c878445bf8906d584e44887607c0909c00119241bf87ee22c033563c20bdfc8130de281f40410672017e8a20a80f999355,
  0xd191fb9e11380300f44887607c0901e000270033f78c87841788b7f0a1dfc86f7f4078208330d2840138ac274ce86ac920c61812181e001200539af1580004e00c7eefe5fd24d00d190f082f11604ce5bf88a704053883,
  0x89112c4421c8a40de298d50d619cdf8350002003403700016e3248300cfddfc86f7f4fe0f88a00620b44421506a0e22933e0aa1f0a7c5391c191b383500013c1b88803c001fbbf9026fe00301e06811c242fd50e0a403000,
  0x7f204c37bfa0aa0c416a158a41a229b5749a1540006c1006fc3400006afde321e1906fe0503560600482a8000e01e00a8380000140a8150000540d8ed02a001fbbf9026fe0360808208c01b8008c920c033f77f204c0f035,
  0x1e000238c772e6b18828ed0003ed4f29d1963440047390d1d0b98b8000014688ac000dd9ba8e225c7513c0a0000fddfc8387f0f35aa81a0602704e0007f0f36293f77f204e323e8170cc91d06d1380001abf78c878641806,
  0x6f191fb8d50ce0d5abbcf3c320c4e0550a01323702d47a1cd2042100d0801198e322594131e87f2fea293f868a04cdf86d6962201c24d1411864e0ac4f0a6097270142a4c728b81a23b478170572ae1cb0ce140000e68f4,
  0xce0d5abbf9070fe926bcf3c320c030137f01544e04c04614016c5231c222371bf6970851e86d8401ccc8b453d02805c4766ed274410e225ce50e10550011864e0ac8e22e14c2761a24b9380a1526394769712e0e505c000,
  0xd48ca2b07404ed902a80006a065fbbf97f4936324531aaf3cf0806026fe0260230a00b6290888dc8ee1f0780e61d03534569602c531e8170dd9b912e0aa001fbbf97f51901a8376ae9342ac538910ec1a80006f191fb8d5,
  0x8a61549d0d30cb14915c000da1c01209c50ece4500271d09492082c0a8d7d2887d04acd46c8e225ca5c120004aa924160a00001302809c8dc2700002d05c8ec4e0008c8f3dfb9e106a064033f90defe02aa8779a2722901a,
  0xfe2080550622702a8007f10400cbf77f2fe9268060261bce582d42b1499f0600c60e11d1f67e09492883009895c4e000032fddfcbf879a29e2903046ed54350380aa001fbc643c20d40cbf97f4934030130defe1e78d5,
  0x7f1190f0824820154418630708e8fb3f04a49041802c0ae271afbce1d01cc32a5109810c5a9591411da398828eae5e391204c40900049c1591c64fa9272239482b93140001fbbf90264391d25721b01c4e00011218c0e863,
  0x906048030137f02201cb5509c08e3745231d084dfc200da644ab165048001fbbf906a06412448876220090220240001a8197eefe5fd24d7f11901205b03c7c629c100aa18c4189c0480001a8197eefe5fd24d00c04c379cb,
  0xde323f71aa19e4181200cfe4099cb7f00781235609c12c118508dc63a10c203225941595643efc8fb3f1048001fbbf903c0de320d50cf20c090137f00e01205050ed541482b072bf41200006f191fb8d50cefe41c01e,
  0x1029481b8000241341a835000048033f77f204e3248306e3543382489112d0e46e8a50fcdf82b0d621c1200006f191fb8d50ce049fc813396091938353b40a015a1f6d47d82a3f1486fc812000024fddfc8130a40e57e835,
  0x8d6fe80ac51024001fbbf87f2fe8030120480812683503c1a84487d4ab23a2a85009e1b543a5205001800035048048103f77f2fe9268067f00e24701e06e141438284a41b43a01503c0001a824024080033f77f22212a836,
  0x3160a8000059200d40000607e04d0e4520d09142a0576d0090000068d6049fca67883109994550a91780f0860fc901178410860440f0000228740880000c049fcc418d710a2ac5e046cc82a24647e16c2082640c07800006,
  0x18440134600fc7b80e2404ca2d8f925e0e23b49d104e501c00006062e30c777080c8770ef214290b08af2460e00000607ed56234760651fdc1a612400dc0000588e0c80000607e078120504881501a82a0480001902a,
  0x261bdfd01e048131220540ae8c03e0590d80dc153ce6de99c6bb5704f0dc108bf07c090000060980fd220540268c02c8570861bdfd12206e0f90ac5279adbc1832f070d5d33c701f2e10191131c44ba390e43849b64f837,
  0x1105dc098a25fa0f9e70417f41190883f4442d1388e54c00ddcbb990aa3386510672ae4cbd08c0ca208398000ca66c7386d230c403280000a574368002b668c31865000fcd87063000014a505500061082b9506e0000303f,
  0x72ee642a8ca1ec41870391586b10461750ca311eab9f2b6541e10650006108217d728154703d573e56ca83c21020023b4370de1a6498331105dc09bce06ee5dcc85519c328833957265e8460650fa000034370de1a649833,
  0x48104198460d222108a442ee8882a05779cbf4078a25e099c2c86c07cd5dab4371ee03a499208b6e0c97c7f1dc384398658e6209cb80f0000180745b25e4821b86f0d324c198882ee04c510417f411908c768ee1f454081,
  0x1401f4003f3612280000052aa270000052be21c0019e2b820441800868bb44080000a4f43e800728e6032873000738a486500013011b698a415063a450c2118000064ce16de38df098fa17822f0480000301e7f41bc0983f,
  0xa280500007e70d6193d083911d2e0ec140001fa41510600007bf94ce078232446db1c02a0578a48a5b4b320ac10c3586c6dc615e70f905463dc203227038a3b38293f1de3883e42b0e43991e30c1f5c989410666c4389c,
  0xa41440960ac000260506d01300001e01efe53382408c1f52236d0820cc2a057452da5990560d8db8c2bce1f20a817a101062801f4398ec0ca37b8570c4e0078000ae941aac4601c280eec1a1490605000086705852000,
  0x1e03c0000603c03e4187f7ce1983f4376d61b83aa4530a151182292b21643780e098158153ce06ad7d3384307ca1e488270102fe4986901e000379396d09301f4468ed274410320ac98490132728158000b20ace5071056,
  0x19a2980039372241450000304605cc07d001274413940b60022993e79c1240000607a0b4ef02d0000180785b07ef1dfca67894f390b849078070359166b71602b81e06a0008947e81b1640f00001e03c0000f8910ec07800,
  0x25c389b4088064310580ad140608c096672ee508294814eb405796f19a6b8cfbaa14e0018d30434e334004760fa280460a623c154c339514e2bccd86d10e2e0620007e6c445c00024856c318af000738a10a7000e5dca398,
  0x1a20023b0825a02446206d19a338d20cd0010d1790ce0010d1778cd00042cbc9a41880000301291e9142a0576641664745305a1bc8b01342b148971c20920c0ef0a71f2d2c070af0003882dc768c2370778a714e0001818b,
  0x2f621ccd8ce2b6690318870001548f06d10e2e043800027148538f96960385380000c0b8ef02d0de4587145386e04dfd3ce0923be4e1328ec208190b27305ecbf0cd25c29649c5c262744698d50006406891b1a6001f9ae3,
  0x15629649c5c0104c4e88f91a621c0000605c62db40257f4cbc714370261bc1947693829e49c5c0104c47c8ef10e2c0501812582e1e106d2b6569820870005445c1505bc2e0000052a62e0004769381f4530a00aa6184639c,
  0x3bc21c0000f05a04c378870d81a1180a082021c000068a48548b08b03403a2d8a00000180782d0de458090137f49142a0576641f1b40598a723a47c371c42bc1718b3bc095978d510f1863b0820b64c8593982f65f86692e,
  0x7082c4538000f21f1284698bc1090308700015e20a4507000007bfa02604843a440a815d9907c0b21b229c8e91e084153ce6df1347782100001a1b8120261bdfd3686d80f81083879b1480d4938b80840000601e21c1884a,
  0x1052181818b156295c9acc2d02444a0b133e334004347422c4004347482500000606062c1285b0e71d8c3461872e4d3697115025057c5a16266ccf9aa74e1cc0015c1623397d19f162000e7157162000898e415e001c3381,
  0xe72723b4861040c9cc46f2fce48668ce122e4c498ab4be3108a88174e6ac3e80006062cb40c65982448609431a6a9ea091000738950ce0011be4e47690d1cc1821065e3f066a5f2f6b3c488c422a47c8d32019a0024e476,
  0x8d20f82d3481f229db68dc1c43a89c01a70b1bcc78a60e66043980000cfe5338d60700b52607d0e81903b2290fa000033f90700b52636c03899de74534012383a03048a62cef20c0a80947c80e696068538dc1c43a89c07d,
  0x2916c0700a3c61f40000601e0b436068461040500148b6038051e30e600010bf94ce03c1c36c038f384387d0e620522859070002440590b2000033f98d71a9554541020003ec537f20e1b601c4cef380ec8e06062d06025,
  0x24a45a2c07d452da40f0303b40950d08310edcdb8c6f830290018646e02449327200600002927122000488030f200c0000369c00c000061ac0742f8910000710d1168c31dc5627225649946a8c4e02c04380000d040308c7,
  0x7d01519900300000c018000701b001b320a821430c456680792323f04c00c000030701b19908588b15430a216690402a0217f299c0782d0e717c5001c04b16092a4e03c0c00f0000701b010bf94ce03c2bc414880b43981c,
  0x8a40850e4371160d4000060defea2901a9271701080000d23925864674dac2f81e000018078350061fdf38660fc629b58754960b1ba1da91c09c2cb6c48a070093f94cf1a9e700300003c10bf94ce00c152178941ac25246,
  0x55a33c7e81e000194830fa5941900000602404dfd3e73b5195e3c5391d23c0f0381b48681301e0010dc090131c4085e6b6f01c3dc770269084c93987613e2a1478380000180986f7ce00e25c488ca0880782d22c078359bf,
  0x2870d83d80000cfe81081a86e05e2e0170011cc8229d544a9063035000018090130def9c2b8038971223282201e769e383503c1ac3c8154606fc3b4526aa93c133ce4ced5e1b8f7926480993831c23b83207b1372182faaf,
  0x3c23d405c938b83e8a307d1584823b38590c58c3dc7f1c24c161ac113a25c4cacb590b546407b000e0c3d9305a82e0410557841b4ad95a6081f4002677f2fea4e47690d1cc998a915c2c91722137e1740dc848e8b45570ff,
  0x8ca088079da78e1bc0981203c1b03407302a8c22907282021430a1c06a93c4d8420caf383dc3701c41a49c5b1f45183e92070b1fc708ee596054000068a512225a1c8ca0880a8134601c92784202ef39338650241bdfd3c7,
  0x70e588b19338fe17deb1103666e087b077aa6306815c3ae1a0390d20d00021abf36501c8004357e6c98340003747255485f0000149a835000019fcc414ce831f3bce05e046290c737e17c358d603c000033e70ae00e25c48,
  0x47cdd07b0f6000414768ee1f56416a10e781d70be122ea03e80039a45048800374724e2b1e10e000414768ee2784b0f31947808f9ba0f61f4004345d61ec002a78e2b443980000a52c3900000cf9e208572062b01ac76,
  0x2561ec4b2c82e85a86138910eb445f0b03c01f40007b7ac6e8e49c55ea1ec001b33706d96c07b000018414768ee3987f47f266195f3c410ae40c579130e716ca3130542b544807d1603cc60ac812c1edeb1b33706d96c073,
  0x49e0bc32c5288215c81b832671fc39c930132787d0e119e518982d40f62084bc765911dcb72c30e60000347f7cf1042b9030383f8732d31041ca3b4770e63d46787d8b71c4808f30e6000414768ee1c8998650d8518982d5,
  0x17c1cc8f9ba39218d7b1c40c6001d93ab1381cc0000602a00e25c488caf1c0f3f9882615b48610d8f9d10c520228301708588a0892782f01e7682b89b0cacea474100d0e0c9981c22c1cc7743792638432064000018173e7,
  0x5aa3240f00000c00e25c488ca088079da78e15df38157f283220b6903c6143641010a18481c8e88ace91089b8a41940882e05e93c343832671fc321290284fe2d9010c6208b11630e617c0a8008ec5ce3d16e5902a84baca,
  0x1859c4b891194111da78e1b04341010a1864744688a8843e47649cfea2fc7390c208b10267f2831562a54ce58de714103ce1dc183503c000ed02688d1da4349d8e64ce3fb827140d44e81e4dcb24ba01e00025450ac2,
  0x330c742f8001ec409630ea8e238d400380000180a80301e07a2436c0382ce25c650440b83b24c05a769e385f7f40483e0a78a60e01680000d195e3bf941899de708105edb408c520be000ed48e88a1f234bfa79cfe53382e,
  0x8911941143b3b409a32374050931b643791c3d8a610728eb40b59442f124d192cc1ba17c31c619384f96a49d0c8195d519d0be001f9b0f0ca000e5121386c0c320004fa18c321c30c6001f9ae00c8001f9ae10c60008b9a0,
  0x1e00e2444b8caf1c113743b40545985403cdb00e02e0ec93016c830cc1fa1b98a6741752846942e12533c9c7f31d9fd06f02523e39c9d104c4c5a8dc1de3888383856316cf41752e84c56606314a00c000050be18c0044b,
  0x580c00fb3a0f4200353f901e99c2a23d02a0b522c7e0e802417015000008f982e0000180f0030cece83d0800d403c2a05a48a10421c6b0231562f02d0011221d81e0001506f96402a000032296651ac0780000600c00006,
  0xcece8c507a1001a80f830058055fd06f0260fc3e45516a315b5c6b48a150ac80e010f2199a6705c1d5ab03102a000030157f400c3d06a8ab1ac3398a03e0fc402450a85645a8080de0b06a2506d00941700000c00c3398a,
  0x49e150074178b62906787447a4e41d83a0287a50382705c001338030f42003386a89112c59c3b6d8942230df0a876a4701c04d1d83e01806407e2fb5501d1fcfa27f05d0c617c3003e00219c2e05c001fa42d03e00003003,
  0xcece8353f903e0b80e00f0b40c0218253b407c000067f237d338030cece8c507a1001a82a05a48b05e35c558bc20c088a405e7f0fa01801c0c0000067f207d338030cece8c507a1001a8310ba6d8f3c41c6b0540c599355,
  0x3e000030030f42003386a03f20c3f43791cdac0f06e0ea0b5fd06f8aa6245ac6b0429142a1590980380405623b24c1386917e0200000600619d9d07a1001a80fbfa07e1f22ac8e18b1ac0f2450a85642600e6aa07c00003,
  0x7b195e3859112db62901f36229c6e0ea270e16378258f85d14d94e17aa8a3c01f0011ce4347458a0940000603c055ba0030d42cc040761011212603d897195e3b6c0b22243d06b0f88ac9e3628ec4e230c7770aa2d4489f,
  0x5a6ecdf00d04e001d3ba93900b4004524ce0700c0ea1b84e23b46104f1e1518f629c4081691574eea4e4027000ed1d89c805a001898bd04e000033f94cf1200186a100db00e01e02a7683d25004d12c0c3741660203b24c,
  0x11493381c0303a86e1388ed184174785463d8a710205a455883c2390425ea39e36e0b8000bd568ac8ba02e00099c0e026896062418ea1b84e059876890164c545516b23413c7390c208b11638e809589ac029c269630c8,
  0x1c0600000603c054ed4480061e8350804a0099ba0b30101d92603d897195e3b6c03816444867314fe53381803f20c3f00e14ece49c0dc1d51480882705d276430822c458c9e47404aaa16014e1340b56319c37c3200680d,
  0x1b4ad3b004e0000281f03e0000282504a0023422b897122328228772383846478edd0ed02891e2c0568aa7f42d4c529c1de99c6e36c26c9321b81f1ec41c2fac63d0408128007f4c4e39c76547270a512c03e0000c339]

set_option maxRecDepth 100000 in
private def cert2 : List Nat := [
  0x7a09806bfa0f82d4d88a786e370108181de07e2d82562609e3980d000a6d4f17404e0008383804a000778dc1c4fea2a8b30ed1202c82526207c8f0f620e51d638cb58c248138282c4250589be03e0023b49c1704b1e1028,
  0x897195e3c5f04421842a4f1300340006a0ae058094417f202000003006000030030d419c4007a02a0204485901a22922a3d07e1d8078030000180a8080b200c4487a10019c354488962cc0f36c4a11943b3743b4071e3a4c,
  0x4a86252843d0871bc53b7c25c03c000060060205985402d1ac06bfa0df1451580d000018018081661500b46b89112e3282278efe5062676911562f45605e035b6250038261e708901a000030081661500b46b8ab17a24456,
  0x1afe5bc8160b01650005416f1783880c31201d2a03e02a1d525843098f25bd4701c44b94b807000018018160a82ddfc80f8bc0202e04001ade42c0078a4db42304a894054000068bc00c0405c080035bc8160b001c06054,
  0x8d600c043320c22149bc3710c886083f969115441c5e0a899c06b5b8ac0cc459f147e0be0b8981480b067c7e0e80291945b028028000067f299c068030100582e0400b2de42c01d00e179e722f30a01c0000600617004040,
  0x8d600c043320a8035fcb4848105e2a88314917933b5b8acdb1e3842038f38448cf1301d12602c07c8300500000c01c018087f2d2235c558bccc82a26701a2180502a1800102823f0861040884f008000021eb00800003007,
  0x321001000c7f23301f80700001806803010fe5338078d6d21994550a91784180448105c5200a0540544487879c8f11901c2002121e03b24a010000068d60222ac5e19e1d11913c8ed1863b8ac524a249301500001802007,
  0x80906fb2700e0000180611a01000006006020023fa0de01e35c5145600c000060080fc0986f7f40340180800e030388160b8101338540b2de5e72374a81601f01d6661882f00901ef2421c4a91e1287112e8e0a5c03800,
  0xb28a5b486609cc9c26a4f08603000004006029fc86c1001fd9945500e15030c5e488cd01184b0571280380000801801bf90d415df3c417da0292204709c12df620c022620189878ca2fc1c80a000019f386a00e02800003,
  0x1e0717e88e0521340d3148b60380680000613818a0c02c0000200300cfb406a4490619a1b8ba01f1941484d40ec500d00e8b60340000300c0d01c83617e03c000040060182384e096fb008c653100e4c38bf01a00001854,
  0x7e70d61901b39ef400b0eb1d8984008008650cdfa0f12763c9cbb9126a3a5c38160001b03033203a2140600000c00c053f900ef1c6f84e64e1b82206b0fc91c0380000e030068070000180180401a0a80b24490619a1b8ba,
  0x4ce3580500c45e0342a36905213a2a04879c1342cc4664e10c19a108868a43336d2671d82d8356280062d9304c00500e1398fe9a46d89d7785f0bf98359e28e278021a26a0010007e6b940100000a004008007ea009fb001,
  0x316c0a14d2611fe39b32004061c88b011ee64be0bc03206cd18020010d1d101b0010d1d181900000c020484c11d84148693ac9c5b17602c640ea805346be00c00000a578028003406f18a8160000100300300e1e43d3f9,
  0xb65341aa6072a008730aa12f24dcc8e12fe60c5e2c17225a80b2bc32023cac0d10040000200600601c3c87a7f299c6b00a0188bc068546d20a427454090f382685988cc9c2183342110d148666da4ce3b05b06b275cab14,
  0x36000c198072c2a8d4bd532e658c9add032001c3b8306a0600000600800c038790f4fe5338d60140311780d0a8da41484e8a8121e72290ccdb62932706610c26b14316cc82cc464211da39c9d90c00621c5b2671fc98014,
  0x8ee2b04605b15eef0be17f5a02f8110247a6244da3d204a001f9b0d048000d01bc042088004345d8084000038ed1ce4eb992f85fc0f1a035007c0f8007e6b880f80075aebcd181e00000d93819352e44c23d532c64ccbadd,
  0x576af4618270006f0e00210420000300386e0701484e09ac5193b322663980d8e916028e2d93003f1dc5608c04a16c110f504c09cc239972e5fc39065050560128007e6c281400039c50013800006e58be17f03c09800003,
  0x60180202909c1358a47f26612193833086cc87301b1763a4580a38b60509832d04a2d00f4764c016c1a81e00000e3b8ac11816c57bbc2f80840f18472e2f8138b97a6eb4da0917a4078000032f8e500f0be17209c0f000,
  0x72c5f0bfbaf04868c108000062b23b8971540a42704d6291fcc5b27032e44c216d72ce51600be0320000300305213826b148fe4cd9383366406c748b014716c0a13065a07e3b88c044098c23992fef4cc919432ab700f800,
  0x8ec00639c9d90c2082dc5b7320d40a1302f85fdcab2d5822f0b5016320ebc029a3358c900280000c00c0f8aa05213826b148fe4cd938336651dc5605b0323a45188c8b699011130042611cc97f7a6648ca1955b808400003,
  0xc010053f94ce01c3d0791ac8bc0600d0a816514b690cc13814b2709adb62a314087148243ce00406099c7f03c0145a0099260522d8011d206c0c8010000100300309013427018052c523f93364e0ccc5b3203e2a84b821,
  0x100346b8aa20d9905447e01e0b8a419e7f03a00e27316c0a007000041ae00700000c030040031ac053f96911562f0df0220081a0485fa07023b320a899d782481ac1d49c90000a0000184808e0d04007f49000800003,
  0x40000180400cfe4050018d6d219905400413814b2709ac5021a3f9061f83b80e0dc8ae2da07028004000060060063580a7f2d222ac5e66437c0883408e1217e81c004014338895a401c3b9392791da30c77512a2893002,
  0xdefea35c5145602400013110bf415007000018010017f41f0098540b2da00e82a6d4bf43380f18b0dc028000080180180107e04c350577ce04a10a4408e12e1000231c644078bf5fa148010000060182584743808e1e1de,
  0x4001500384d158085c180c0010dc058f5014000030040020fc3607f664910d780700000c030040041380083f0d415df38124880140000300c0100083f004015f68070680e41b00f7d8dd21b9879066200482348800800006,
  0x8b88881a0a21101f10005400e0a58a00c8ed1ce4e85b2409863f81f1c24c0553992fe035cfbd32a25680800c0010d5f9bba0200000199232a0340680086ab580680000c010018340022200116909c0140483f488165fd07c,
  0xa0241fa440b293c3d017026f39fd00a0d21be49c5c4440d04407c8c22b1c185b2602e1388e506ee5c2abc20da56cad30401a00003004006008b484e0900040280907e9102c84d64e10d2787a02e04de73fa0141a437c93,
  0x88d1d82d9204c297c7300c00000c03004004138028010120fd2205909ac9c21a4f0f4fe83e0130de1a42416979c8880b80a927170060b401b1d82d9204c24c12da601ca028000040060180600264e10c268b42d213824001,
  0xc00c0600209cc9c218017f48441b04d168028148de01604c0280907e9102a05949e1e87cb6f05511a3b3148fe3a63a80a00000c030040140081484d1bc138028010120fd2205964e10d2787a7f41f18a01344435de702a,
  0x1200003bf90100000100501201c00001006080028000020200100000601800bfa0041381484d6280140480701520c3343701c03e2d9596300686c0010000180180400a0040480209a1381fa440b2029c2b8324002800004,
  0xf09180702a1020040044048c1442984547f0660c43a0788f51d84801c0000588301a0000405401800005002664020000030100300384709c37c0880300002e2f00c000024050028aa02c0000500d1ac0500001000802b48,
  0x48ac0080000600405002008a240180000800c01009014a2802800007184018000071dc020000071d80180000202c0480a0044f0018000020203b80100000c0080100001403806002030020080120351fc1714805444885,
  0x500602c009260020000080a]

private def cert : List Nat := cert0 ++ cert1 ++ cert2

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1.H2 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2.refute 11 11 2047 63 1410 97 0xf000000000000000000000000000000000000000000000000000000000000000018920001a9448000000000000000000000000000000014800000352000007d4800063f52000000000000000000000000000000035200000000000000000000157648000000000000000000000000000000000000000000000000000000000000000000000000195300000000400000352000000d4800001752000155d4800000000000000000000000001b8be5761000000000000b70028000000000df74264909e00fa0001020000c000000fff8c9025100000ff68c72000000f7f4785b79f000000eb80a4a20000000884c0a3004ead008048129004ead000000000001023031a00866f9effd00000000002200dce1bba8fdcbffc408a821000004dfdfeaa274a000d6abdf84c00fff5cefda84000ff7ff7fde00058fffbfff9000000fff3da9ff5b9380003df9ff5b9b8000ea5601bcfe0000eb5601e8fe00000000001c4a700007155c4867980000014100801101800797cf48479e000001191004305280e79fdb4aff9ff8363e021a3000000020e020000000000e3e0eda72000030e3e0eda72000030dc0406d43880000dc0402501880000dc0c16d6d98004cdc0c16def88004c04ca000100000000000000004000de9b3ce002f281ffbeffe55fee85fffffffffffffffffffffffffeff60953300000150846048c700012a _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2.cert (by decide +kernel) a hF hC
