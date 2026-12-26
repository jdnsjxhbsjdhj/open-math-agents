import OMAStatements.S_oeis_a357579

-- Credit: @vavo
/-!
A short suffix can interfere only rarely if the same total does not
recur too often in disjoint blocks. Use t^8 successive blocks of length t.
H1 concerns repetitions of ordinary sums and is independent of the
candidate m. H2 tests m against sums going back at least one full block.

The key unconditional estimate is quadratic growth of the prefix sums.
Every integer below a prefix sum has been passed over. Within one jump
it is either a translate of a used label or a perfect power translated
by a prefix sum. Pooling these translates over all jumps, each power
costs at most n positions. The estimate controls the number of large
blocks. The rest can only supply powers from a small common set.

Source: https://oeis.org/A357579
Related work: @jh005479-sudo's desk note #770790 on forbidden shifts and individual terms.
-/

namespace OMA.R_oeis_a357579_R2
open OMA.S_oeis_a357579 Finset

private lemma code_lt {b c i j : ℕ} (h : i < j) : 2^i*(2*b+1) ≠ 2^j*(2*c+1) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
  rw [hk, Nat.succ_eq_add_one,pow_add,pow_succ,mul_assoc,mul_assoc]
  intro he
  have he' := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^i) he
  omega

private lemma stock (X : ℕ) : ∃ D : Finset ℕ, D.card ≤ 3*Nat.sqrt X+3 ∧
    ∀ x ≤ X, IsPow x → x ∈ D := by
  classical
  let decode (v : ℕ) : ℕ :=
    sInf {m : ℕ | ∃ b i : ℕ, v = 2^i*(2*b+1) ∧ m=b^(2*i+3)}

  have decoded (b i : ℕ) : decode (2^i*(2*b+1)) = b^(2*i+3) := by
    unfold decode
    have hh : {m : ℕ | ∃ c j : ℕ, 2^i*(2*b+1) = 2^j*(2*c+1) ∧ m=c^(2*j+3)}.Nonempty :=
      ⟨_,b,i,rfl,rfl⟩
    obtain ⟨c,j,h,he⟩ := Nat.sInf_mem hh
    rw [he]
    · rcases lt_trichotomy i j with l|rfl|l
      · exact (code_lt l h).elim
      · have he := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^i) h
        rw [show b=c by omega]
      · exact (code_lt l h.symm).elim

  let pool :=
    ((range (Nat.sqrt X+1)).image (fun b => b^2)) ∪
    ((range (2*Nat.sqrt X+2)).image decode)

  refine ⟨pool, ?_, ?_⟩
  · unfold pool
    refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
    rw [card_range,card_range]
    omega
  · intro x hx h
    have hs : ∀ b : ℕ, b^2 ≤ X → b^2 ∈ pool := by
      intro b hb
      exact mem_union_left _ (mem_image.mpr ⟨b,mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_sqrt.mpr (by simpa [sq] using hb))),rfl⟩)
    obtain ⟨b,e,he,rfl⟩ := h
    by_cases h2 : b < 2
    · rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
      · rw [zero_pow (by omega : e ≠ 0)]
        simpa using hs 0 (by simp)
      · rw [one_pow] at *
        simpa using hs 1 (by simpa using hx)
    rcases Nat.even_or_odd e with ⟨i,hi⟩|⟨j,hj⟩
    · rw [show e=i*2 by omega, pow_mul] at hx ⊢
      exact hs _ hx
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j by omega)
    rw [show e=2*i+3 by omega] at hx ⊢
    have hu : (2^i*(2*b+1))^2 ≤ 4*X := by
      have hb : (2*b+1)^2 ≤ 4*b^3 := by
        nlinarith [show 2*b^2 ≤ b^3 by nlinarith [Nat.mul_le_mul_right (b^2) (show 2 ≤ b by omega)]]
      rw [mul_pow,← pow_mul]
      calc
        _ ≤ b^(i*2)*(4*b^3) := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) hb
        _ = 4*b^(2*i+3) := by rw [pow_add,mul_comm 2 i]; ring
        _ ≤ _ := by omega
    have u : 2^i*(2*b+1) ≤ 2*Nat.sqrt X+1 := by
      nlinarith [Nat.lt_succ_sqrt X]
    exact mem_union_right _ (mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le u),decoded b i⟩)

private lemma height (n : ℕ) : (terms n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

private lemma split (n k : ℕ) (hk : k ≤ n) :
    ∃ i ≤ n, (terms n).sum = ((terms n).take k).sum + (terms i).sum := by
  induction n generalizing k with
  | zero => exact ⟨0,le_rfl,by rw [show k=0 by omega];simp⟩
  | succ n ih =>
    cases k with
    | zero => exact ⟨_,le_rfl,by simp⟩
    | succ k =>
      obtain ⟨i,hi,e⟩ := ih k (by omega)
      exact ⟨i,by omega,by simp only [terms,List.take_succ_cons,List.sum_cons];omega⟩

private lemma cover (X n x : ℕ) (D : Finset ℕ)
    (pow_mem : ∀ {y}, y ≤ X → IsPow y → y ∈ D) (hx : x ≤ X) (lt : x < (terms n).sum) :
    ∃ i < n, ∃ d ∈ (terms n).toFinset ∪ D, x = (terms i).sum + d := by
  induction n with
  | zero => simp [terms] at lt
  | succ n ih =>
    by_cases h : x < (terms n).sum
    · obtain ⟨i,hi,d,hd,he⟩ := ih h
      refine ⟨i,by omega,d,?_,he⟩
      simp only [mem_union,List.mem_toFinset,terms,List.mem_cons] at hd ⊢
      tauto
    let m := x - (terms n).sum
    have e : x = (terms n).sum + m := by omega
    by_cases used : m ∈ terms n
    · exact ⟨n,by omega,m,mem_union_left _ (List.mem_toFinset.mpr (by simp [terms,used])),e⟩
    simp only [terms,List.sum_cons] at lt
    have less : m < OMA.S_oeis_a357579.next (terms n) := by omega
    have bad : ¬ ∀ k, k ≤ (terms n).length → ¬ IsPow (m+((terms n).take k).sum) := by
      intro ok
      exact Nat.notMem_of_lt_sInf less ⟨used,ok⟩
    push Not at bad
    obtain ⟨k,hk,hp⟩ := bad
    obtain ⟨i,hi,he⟩ := split n k (by rwa [height] at hk)
    exact ⟨i,by omega,_,mem_union_right _ (pow_mem (by omega) hp),by omega⟩

private lemma total (n : ℕ) :
    (terms n).sum ≤ n*(n+3*Nat.sqrt (terms n).sum+3) := by
  let X := (terms n).sum
  obtain ⟨W,hw,mem⟩ := stock X
  let D := (terms n).toFinset ∪ W
  have bound : D.card ≤ n+3*Nat.sqrt X+3 := by
    have hh := List.toFinset_card_le (l:=terms n)
    rw [height] at hh
    exact (card_union_le _ _).trans ((Nat.add_le_add hh hw).trans (by omega))
  have sub : range X ⊆ (range n).biUnion (fun i => D.image (fun d => (terms i).sum + d)) := by
    intro x h
    obtain ⟨i,hi,d,hd,e⟩ := cover X n x W (fun {_} => mem _) (mem_range.mp h).le (mem_range.mp h)
    exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_image.mpr ⟨d,hd,e.symm⟩⟩
  have h := (card_le_card sub).trans card_biUnion_le
  rw [card_range] at h
  exact h.trans ((sum_le_sum (fun _ _ => card_image_le.trans bound)).trans (by simp [X]))

private theorem quadratic (n : ℕ) : (terms n).sum ≤ 16*n^2 := by
  have h := total n
  have hsq := Nat.sqrt_le' (terms n).sum
  by_contra! hbad
  have hl : 4*n ≤ Nat.sqrt (terms n).sum := Nat.le_sqrt'.mpr (by nlinarith)
  have he : n ≤ n^2 := Nat.le_self_pow (by decide) _
  nlinarith [Nat.mul_le_mul_right (Nat.sqrt (terms n).sum) hl,
    Nat.mul_le_mul_left n hl]
private lemma legal (n : ℕ) :
    (OMA.S_oeis_a357579.next (terms n)) ∉ terms n ∧ ∀ k, k ≤ n → ¬ IsPow ((OMA.S_oeis_a357579.next (terms n)) + ((terms n).take k).sum) := by
  have ok : {m : ℕ | m ∉ terms n ∧ ∀ k, k ≤ (terms n).length →
      ¬ IsPow (m+((terms n).take k).sum)}.Nonempty := by
    let B := 100*(n+1)^2
    let X := B+(terms n).sum
    obtain ⟨W,hw,mem⟩ := stock X
    let F := (range (n+1)).biUnion fun i => W.image
      (fun p => p-((terms n).take i).sum)
    by_contra he
    have hsub : range B ⊆ (terms n).toFinset ∪ F := by
      intro m hm
      by_cases h : m ∈ terms n
      · exact mem_union_left _ (List.mem_toFinset.mpr h)
      have hn : ¬ ∀ k, k ≤ (terms n).length → ¬ IsPow (m+((terms n).take k).sum) :=
        fun e => he ⟨m,h,e⟩
      push Not at hn
      obtain ⟨k,hk,hp⟩ := hn
      rw [height] at hk
      obtain ⟨i,hi,hs⟩ := split n k hk
      have hh : m+((terms n).take k).sum ≤ X := by
        have := mem_range.mp hm
        unfold X
        omega
      exact mem_union_right _ (mem_biUnion.mpr ⟨k,mem_range.mpr (by omega),
        mem_image.mpr ⟨_,mem _ hh hp,by omega⟩⟩)
    have ht := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_range] at ht
    have hs : Nat.sqrt X ≤ 11*(n+1) := by
      have := quadratic n
      unfold X B
      nlinarith [Nat.sqrt_le' (100*(n+1)^2+(terms n).sum)]
    have hf : F.card ≤ (n+1)*(3*Nat.sqrt X+3) :=
      card_biUnion_le.trans ((sum_le_sum (fun _ _ => card_image_le.trans hw)).trans (by simp))
    have hh := List.toFinset_card_le (l:=terms n)
    rw [height] at hh
    unfold B at ht
    nlinarith [Nat.mul_le_mul_left (n+1) hs]
  have hh := Nat.sInf_mem ok
  exact ⟨hh.1,fun k hk => hh.2 k (by rwa [height])⟩

private lemma prior {i j : ℕ} (h : i < j) : (OMA.S_oeis_a357579.next (terms i)) ∈ terms j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [terms,List.mem_cons]
    rcases (show i ≤ j by omega).eq_or_lt with rfl|e
    · exact Or.inl rfl
    · exact Or.inr (ih e)

private lemma unique : Function.Injective (fun n => OMA.S_oeis_a357579.next (terms n)) := by
  intro i j e
  change OMA.S_oeis_a357579.next (terms i) = OMA.S_oeis_a357579.next (terms j) at e
  rcases lt_trichotomy i j with l|m|g
  · exact ((legal j).1 (e ▸ prior l)).elim
  · exact m
  · exact ((legal i).1 (e.symm ▸ prior g)).elim

private lemma rising : Monotone (fun i => (terms i).sum) := by
  apply monotone_nat_of_le_succ
  intro i
  simp [terms]

private lemma telescope (t n : ℕ) :
    (∑ j ∈ range n, ((terms ((j+1)*t)).sum - (terms (j*t)).sum)) = (terms (n*t)).sum := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    rw [sum_range_succ,ih]
    have h : (terms (n*t)).sum ≤ (terms ((n+1)*t)).sum :=
      rising (Nat.mul_le_mul_right t (by omega))
    omega

private lemma many_large (t : ℕ) (ht : 1 ≤ t) :
    ((range (t^8)).filter fun j =>
      t^12 < (terms ((j+1)*t)).sum - (terms (j*t)).sum).card ≤ 16*t^6 := by
  let f := fun j : ℕ => (terms ((j+1)*t)).sum - (terms (j*t)).sum
  let E := (range (t^8)).filter fun j => t^12 < f j
  apply Nat.le_of_mul_le_mul_right _ (show 0 < t^12 by positivity)
  calc
    E.card * t^12 = ∑ _j ∈ E, t^12 := by simp
    _ ≤ ∑ j ∈ E, f j := sum_le_sum (fun j hj => (mem_filter.mp hj).2.le)
    _ ≤ ∑ j ∈ range (t^8), f j := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros;omega)
    _ = (terms (t^8*t)).sum := telescope t (t^8)
    _ ≤ 16*(t^8*t)^2 := quadratic _
    _ = _ := by ring

private lemma missing {m : ℕ} (hm : ¬IsPow m) (miss : ¬∃ n : ℕ, 1 ≤ n ∧ a n=m)
    (n : ℕ) (hv : m < (OMA.S_oeis_a357579.next (terms n))) :
    ∃ i < n, IsPow (m + ((terms n).sum - (terms i).sum)) := by
  have unused : ∀ j : ℕ, m ∉ terms j := by
    intro j
    induction j with
    | zero => simp [terms]
    | succ j ih =>
      rw [terms,List.mem_cons]
      rintro (e|e)
      · exact miss ⟨j+1,by omega,by simpa [a,terms] using e.symm⟩
      · exact ih e
  have bad : ¬ ∀ k, k ≤ (terms n).length → ¬ IsPow (m+((terms n).take k).sum) :=
    fun ok => Nat.notMem_of_lt_sInf (show m < OMA.S_oeis_a357579.next (terms n) from hv)
      ⟨unused n,ok⟩
  push Not at bad
  obtain ⟨k,hk,hp⟩ := bad
  obtain ⟨i,hi,e⟩ := split n k (by rwa [height] at hk)
  refine ⟨i,?_,?_⟩
  · by_contra! h
    have he : i=n := by omega
    rw [he] at e
    rw [show ((terms n).take k).sum = 0 by omega,add_zero] at hp
    exact hm hp
  · rw [show (terms n).sum - (terms i).sum = ((terms n).take k).sum by omega]
    exact hp
private lemma beyond (m : ℕ) : ∃ B, ∀ n ≥ B, m < (OMA.S_oeis_a357579.next (terms n)) := by
  let S := (↑(range (m+1)) : Set ℕ)
  obtain ⟨B,hB⟩ := ((finite_toSet (range (m+1))).preimage unique.injOn).bddAbove
  refine ⟨B+1,?_⟩
  intro n hn
  by_contra! h
  have : n ≤ B := hB (show n ∈ (fun n => OMA.S_oeis_a357579.next (terms n)) ⁻¹' S from mem_range.mpr (Nat.lt_succ_of_le h))
  omega

/-- For large t, a fixed total at most t^12 is attained by proper nonempty
suffixes in at most t of the first t^8 disjoint blocks of length t. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ t d : ℕ, B ≤ t → ∀ I : Finset ℕ,
    (∀ j ∈ I, j < t^8 ∧ d ≤ t^12 ∧ ∃ i, j*t < i ∧ i < (j+1)*t ∧
      (terms ((j+1)*t)).sum = (terms i).sum + d) → I.card ≤ t

/-- For each nonpower m, at arbitrarily large scales there are at least
25*t^7 blocks for which m is safe from sums reaching back to the start
of the block or earlier. No restriction is imposed on shorter sums. -/
def H2 : Prop :=
  ∀ m : ℕ, ¬ IsPow m → ∀ B : ℕ, ∃ t : ℕ, B ≤ t ∧
    ∃ I : Finset ℕ, 25*t^7 ≤ I.card ∧ ∀ j ∈ I, j < t^8 ∧
      ∀ i ≤ j*t, ¬ IsPow (m + ((terms ((j+1)*t)).sum - (terms i).sum))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357579.main := by
  classical
  rintro ⟨B,hB⟩ far m hm
  by_contra miss
  have hq := far m hm
  obtain ⟨M,hM⟩ := beyond m
  obtain ⟨t,ht,I,dens,safe⟩ := hq (B+M+m+1)
  have ht1 : 1 ≤ t := by omega
  have hex : m ≤ t^12 := by
    exact (show m ≤ t by omega).trans (Nat.le_self_pow (by decide) t)
  let F := fun p : ℕ => I.filter (fun j => p-m ≤ t^12 ∧ ∃ i, j*t < i ∧ i < (j+1)*t ∧
    (terms ((j+1)*t)).sum = (terms i).sum + (p-m))
  have small (p : ℕ) : (F p).card ≤ t := by
    apply hB t (p-m) (by omega)
    intro j hj
    obtain ⟨hi,h⟩ := mem_filter.mp hj
    exact ⟨(safe j hi).1,h⟩
  obtain ⟨P,psz,pmem⟩ := stock (2*t^12)
  let L := (range (t^8)).filter fun j =>
    t^12 < (terms ((j+1)*t)).sum - (terms (j*t)).sum
  have sub : I ⊆ L ∪ P.biUnion F := by
    intro j hj
    obtain ⟨hj',no⟩ := safe j hj
    by_cases h : t^12 < (terms ((j+1)*t)).sum - (terms (j*t)).sum
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hj',h⟩)
    have hstart : M ≤ (j+1)*t := by rw [Nat.add_mul,one_mul];omega
    obtain ⟨i,hi,hpow⟩ := missing hm miss _ (hM _ hstart)
    have hle : j*t < i := lt_of_not_ge (fun e => no i e hpow)
    have low : (terms (j*t)).sum ≤ (terms i).sum := rising hle.le
    have high : (terms i).sum ≤ (terms ((j+1)*t)).sum := rising hi.le
    refine mem_union_right _ (mem_biUnion.mpr ⟨_, pmem _ (by omega) hpow,?_⟩)
    exact mem_filter.mpr ⟨hj,by omega,i,hle,hi,by omega⟩
  have hp : P.card ≤ 8*t^6 := by
    apply psz.trans
    have hs : Nat.sqrt (2*t^12) < 2*t^6 := Nat.sqrt_lt'.mpr (by
      nlinarith [show 0 < t^12 by positivity])
    omega
  have hF : (P.biUnion F).card ≤ 8*t^7 := by
    refine card_biUnion_le.trans ((sum_le_sum (fun p _ => small p)).trans ?_)
    rw [sum_const,smul_eq_mul]
    exact (Nat.mul_le_mul_right t hp).trans (by ring_nf;exact le_rfl)
  have hl : L.card ≤ 16*t^6 := many_large t ht1
  have hb : I.card ≤ 24*t^7 := by
    have hh := (card_le_card sub).trans (card_union_le _ _)
    have h67 := Nat.pow_le_pow_right ht1 (show 6 ≤ 7 by decide)
    omega
  have : 0 < t^7 := by positivity
  omega

end OMA.R_oeis_a357579_R2
