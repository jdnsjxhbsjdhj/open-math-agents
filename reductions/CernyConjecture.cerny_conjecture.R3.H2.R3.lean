import OMAReductions.R_CernyConjecture_cerny_conjecture_R3
/-!
# One-sided cuts in the reset-distance formulation

Credit: @Genbox

At each height threshold take the span of centered indicators of sets
of a fixed cardinality. A stationary span closed under all pullbacks
would contain a nonzero constant by synchronization. Since the span
has zero sum, its dimension must increase until a cardinality changes.

Call S affordable if h S ≤ 1 + n*(|S|-2), with |S| at least two.
Take a largest affordable set S. Unless S is full, the first size
change above is found at height at most h S + n - 2. Two more
pullbacks are still within the next budget. Thus no such pullback
can exceed |S|, and the change must be a strict contraction.
For |S| above half the states, pass to complements to get a strict
expansion instead. Each hypothesis asks to cross one such obstruction
by finding any larger affordable set, allowing jumps in size.
-/
namespace OMA.R_CernyConjecture_cerny_conjecture_R3_H2_R3
open Finset

lemma collapse {n : ℕ} (h : Finset (Fin n) → ℕ)
    (step : ∀ S : Finset (Fin n), 1 < S.card → ∃ f : Fin n → Fin n,
      (∀ T, h T ≤ h (T.image f) + 1) ∧ h (S.image f) < h S)
    (P : (Fin n → ℚ) → Prop)
    (inv : ∀ f : Fin n → Fin n, (∀ T, h T ≤ h (T.image f) + 1) →
      ∀ v, P v → P (fun i => v (f i)))
    (S : Finset (Fin n)) :
    ∃ g : Fin n → Fin n, (S.image g).card ≤ 1 ∧ ∀ v, P v → P (fun i => v (g i)) := by
  by_cases hs : S.card ≤ 1
  · exact ⟨id, by simpa, fun _ hv => hv⟩
  obtain ⟨f,hf,hl⟩ := step S (by omega)
  obtain ⟨g,hg,hp⟩ := collapse h step P inv (S.image f)
  refine ⟨g ∘ f, by rwa [← image_image],fun v hv => inv f hf _ (hp v hv)⟩
termination_by h S

set_option maxHeartbeats 1500000 in
lemma changeSize {n : ℕ} (hn : 7 ≤ n) (h : Finset (Fin n) → ℕ)
    (mon : Monotone h)
    (step : ∀ S : Finset (Fin n), 1 < S.card → ∃ f : Fin n → Fin n,
      (∀ T, h T ≤ h (T.image f) + 1) ∧ h (S.image f) < h S)
    (S : Finset (Fin n)) (hs : 0 < S.card) (hu : S.card < n) :
    ∃ T : Finset (Fin n), T.card = S.card ∧ h T ≤ h S + (n-2) ∧
      ∃ f : Fin n → Fin n, (∀ U, h U ≤ h (U.image f) + 1) ∧
        (univ.filter (fun i => f i ∈ T)).card ≠ T.card := by
  classical
  by_contra! same
  let z (T : Finset (Fin n)) (i : Fin n) : ℚ := (if i ∈ T then (n : ℚ) else 0) - S.card
  let Z : (Fin n → ℚ) →ₗ[ℚ] ℚ := ∑ i : Fin n, LinearMap.proj i
  have Z_apply (v : Fin n → ℚ) : Z v = ∑ i, v i := by simp [Z]
  let V (j : ℕ) := Submodule.span ℚ {v | ∃ T : Finset (Fin n),
    T.card = S.card ∧ h T ≤ h S + j ∧ v = z T}
  have sub (j : ℕ) : V j ≤ Z.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨T,ht,_,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,Z_apply]
    simp [z,sum_sub_distrib,ht,mul_comm]
  have mono (j : ℕ) : V j ≤ V (j+1) := by
    apply Submodule.span_mono
    rintro _ ⟨T,ht,hh,rfl⟩
    exact ⟨T,ht,by omega,rfl⟩
  have gen (j : ℕ) : z S ∈ V j := Submodule.subset_span ⟨S,rfl,by omega,rfl⟩
  have nz (i : Fin n) : z S i ≠ 0 := by
    unfold z
    split
    · exact sub_ne_zero.mpr (by exact_mod_cast hu.ne')
    · simp [hs.ne']
  let a : Fin n := ⟨0,by omega⟩
  have strict (j : ℕ) (hj : j ≤ n-2) : V j < V (j+1) := by
    refine lt_of_le_of_ne (mono j) fun eq => ?_
    have inv (f : Fin n → Fin n) (hf : ∀ T, h T ≤ h (T.image f) + 1)
        (v : Fin n → ℚ) (hv : v ∈ V j) : (fun i => v (f i)) ∈ V j := by
      let L := LinearMap.funLeft ℚ ℚ f
      have incl : (V j).map L ≤ V (j+1) := by
        rw [Submodule.map_span_le]
        rintro _ ⟨T,ht,hh,rfl⟩
        let U := univ.filter (fun i => f i ∈ T)
        have he : U.card = T.card := same T ht (by omega) f hf
        have hsub : U.image f ⊆ T := by
          intro y hy
          obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
          exact (mem_filter.mp hx).2
        have hU := (hf U).trans (Nat.add_le_add_right (mon hsub) 1)
        refine Submodule.subset_span ⟨U,he.trans ht,by omega,?_⟩
        funext i
        change z T (f i) = z U i
        simp [U,z]
      rw [← eq] at incl
      exact incl ⟨v,hv,rfl⟩
    obtain ⟨g,hg,hi⟩ := collapse h step (fun v => v ∈ V j) inv univ
    have hc (x : Fin n) : g x = g a := card_le_one.mp hg _
      (mem_image_of_mem g (mem_univ x)) _ (mem_image_of_mem g (mem_univ a))
    have hz := LinearMap.mem_ker.mp (sub j (hi _ (gen j)))
    rw [Z_apply] at hz
    simp [hc, nz, show n ≠ 0 by omega] at hz
  have dim (j : ℕ) (hj : j ≤ n-1) : j+1 ≤ Module.finrank ℚ (V j) := by
    induction j with
    | zero =>
      have hne : V 0 ≠ ⊥ := by
        intro he
        have hz := gen 0
        rw [he,Submodule.mem_bot] at hz
        exact nz a (congrFun hz a)
      simp [hne]
    | succ j ih =>
      have hd := Submodule.finrank_lt_finrank_of_lt (strict j (by omega))
      have := ih (by omega)
      omega
  have ker : Z.ker ≠ ⊤ := by
    intro he
    have hv : (fun _ => (1:ℚ)) ∈ Z.ker := he ▸ Submodule.mem_top
    rw [LinearMap.mem_ker,Z_apply] at hv
    simp [show n ≠ 0 by omega] at hv
  have hdim := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ker)
  rw [finrank_top,Module.finrank_pi,Fintype.card_fin] at hdim
  have hle := (dim (n-1) le_rfl).trans (Submodule.finrank_mono (sub (n-1)))
  omega

/-- Small sets with a strict inverse contraction and no two-step expansion. -/
def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∀ h : Finset (Fin n) → ℕ,
    (∀ S, h S = 0 ↔ S.card ≤ 1) → Monotone h → (∀ S, h S < 2^n) →
    (∀ S, 1 < S.card → ∃ f : Fin n → Fin n,
      (∀ T, h T ≤ h (T.image f) + 1) ∧ h (S.image f) < h S) →
    (∀ f : Fin n → Fin n, (∀ T, h T ≤ h (T.image f) + 1) →
      let r := (Finset.univ.image f).card
      5 ≤ r ∧ (n-1)^2 + n + 1 < 2^(r-1) * (n-r+3)) →
    let A := fun f : Fin n → Fin n => ∀ T, h T ≤ h (T.image f) + 1
    let B := fun S : Finset (Fin n) => h S + 2*n ≤ 1 + n*S.card
    let pre := fun (f : Fin n → Fin n) (T : Finset (Fin n)) => univ.filter (fun i => f i ∈ T)
    ∀ S T : Finset (Fin n), 2 ≤ S.card → 2*S.card ≤ n → B S →
      T.card = S.card → h T ≤ h S + (n-2) →
      (∃ f, A f ∧ (pre f T).card < T.card) →
      (∀ f g, A f → A g → (pre g (pre f T)).card ≤ T.card) →
      ∃ U : Finset (Fin n), S.card < U.card ∧ B U

/-- Small complements with a strict inverse expansion and no two-step contraction. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∀ h : Finset (Fin n) → ℕ,
    (∀ S, h S = 0 ↔ S.card ≤ 1) → Monotone h → (∀ S, h S < 2^n) →
    (∀ S, 1 < S.card → ∃ f : Fin n → Fin n,
      (∀ T, h T ≤ h (T.image f) + 1) ∧ h (S.image f) < h S) →
    (∀ f : Fin n → Fin n, (∀ T, h T ≤ h (T.image f) + 1) →
      let r := (Finset.univ.image f).card
      5 ≤ r ∧ (n-1)^2 + n + 1 < 2^(r-1) * (n-r+3)) →
    let A := fun f : Fin n → Fin n => ∀ T, h T ≤ h (T.image f) + 1
    let B := fun S : Finset (Fin n) => h S + 2*n ≤ 1 + n*S.card
    let pre := fun (f : Fin n → Fin n) (T : Finset (Fin n)) => univ.filter (fun i => f i ∈ T)
    ∀ D E : Finset (Fin n), 0 < D.card → 2*D.card < n → B Dᶜ →
      E.card = D.card → h Eᶜ ≤ h Dᶜ + (n-2) →
      (∃ f, A f ∧ E.card < (pre f E).card) →
      (∀ f g, A f → A g → E.card ≤ (pre g (pre f E)).card) →
      ∃ F : Finset (Fin n), F.card < D.card ∧ B Fᶜ

lemma firstPair {n : ℕ} (hn : 7 ≤ n) (h : Finset (Fin n) → ℕ)
    (zero : ∀ S, h S = 0 ↔ S.card ≤ 1)
    (step : ∀ S : Finset (Fin n), 1 < S.card → ∃ f : Fin n → Fin n,
      (∀ T, h T ≤ h (T.image f) + 1) ∧ h (S.image f) < h S) :
    ∃ S : Finset (Fin n), 2 ≤ S.card ∧ h S ≤ 1 := by
  classical
  have hex : (univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card)).Nonempty :=
    ⟨univ,by simp;omega⟩
  obtain ⟨S,hS,hmin⟩ := exists_min_image _ h hex
  have hs := (mem_filter.mp hS).2
  obtain ⟨f,hf,hl⟩ := step S hs
  have hi : (S.image f).card ≤ 1 := by
    by_contra! hbig
    exact hl.not_ge (hmin _ (mem_filter.mpr ⟨mem_univ _,hbig⟩))
  exact ⟨S,hs,by simpa [(zero _).mpr hi] using hf S⟩

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R3.H2 := by
  intro small large n hn h zero mon bd step rank
  classical
  let A := fun f : Fin n → Fin n => ∀ T, h T ≤ h (T.image f) + 1
  let B := fun S : Finset (Fin n) => h S + 2*n ≤ 1 + n*S.card
  let pre := fun (f : Fin n → Fin n) (T : Finset (Fin n)) => univ.filter (fun i => f i ∈ T)
  have cost (f : Fin n → Fin n) (hf : A f) (T : Finset (Fin n)) : h (pre f T) ≤ h T + 1 := by
    refine (hf _).trans (Nat.add_le_add_right (mon ?_) 1)
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hx).2
  obtain ⟨P,hp,hcheap⟩ := firstPair hn h zero step
  have hex : (univ.filter B).Nonempty := by
    refine ⟨P,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    unfold B
    have := Nat.mul_le_mul_left n hp
    omega
  obtain ⟨S,hS,hmax⟩ := exists_max_image _ Finset.card hex
  have hs : B S := (mem_filter.mp hS).2
  have bound (U : Finset (Fin n)) (hu : B U) : U.card ≤ S.card :=
    hmax U (mem_filter.mpr ⟨mem_univ _,hu⟩)
  have htwo : 2 ≤ S.card := by
    have hb : B P := by unfold B; have := Nat.mul_le_mul_left n hp; omega
    exact hp.trans (bound P hb)
  by_cases hall : S = univ
  · subst S
    simp only [B,card_univ,Fintype.card_fin] at hs
    have he : (n-1)^2 + 2*n = 1+n*n := by
      obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
      rw [hm, Nat.add_sub_cancel_left]
      ring
    omega
  have hsn : S.card < n := by
    simpa using card_lt_card (ssubset_univ_iff.mpr hall)
  obtain ⟨T,ht,hcost,f,hf,hchange⟩ := changeSize hn h mon step S (by omega) hsn
  have cap (U : Finset (Fin n)) (hu : h U ≤ h T + 2) : U.card ≤ T.card := by
    by_contra! hbig
    have he : S.card + 1 ≤ U.card := by omega
    have hw := Nat.mul_le_mul_left n he
    rw [Nat.mul_succ] at hw
    have hb : B U := by unfold B at hs ⊢; omega
    have := bound U hb
    omega
  have shrink : (pre f T).card < T.card :=
    lt_of_le_of_ne (cap _ (by have := cost f hf T;omega)) hchange
  have pair (a b : Fin n → Fin n) (ha : A a) (hb : A b) :
      (pre b (pre a T)).card ≤ T.card := by
    apply cap
    have h1 := cost a ha T
    have h2 := cost b hb (pre a T)
    omega
  by_cases half : 2*S.card ≤ n
  · obtain ⟨U,hu,hb⟩ := small n hn h zero mon bd step rank S T htwo half hs ht hcost
      ⟨f,hf,shrink⟩ pair
    exact (hu.not_ge (bound U hb)).elim
  have pc (a : Fin n → Fin n) (U : Finset (Fin n)) : pre a Uᶜ = (pre a U)ᶜ := by
    ext x
    simp [pre]
  have cc (U : Finset (Fin n)) : Uᶜ.card = n - U.card := by rw [Finset.card_compl,Fintype.card_fin]
  have grow : Tᶜ.card < (pre f Tᶜ).card := by rw [pc,cc,cc];omega
  have dual (a b : Fin n → Fin n) (ha : A a) (hb : A b) :
      Tᶜ.card ≤ (pre b (pre a Tᶜ)).card := by
    rw [pc,pc,cc,cc]
    exact Nat.sub_le_sub_left (pair a b ha hb) _
  obtain ⟨F,hF,hb⟩ := large n hn h zero mon bd step rank Sᶜ Tᶜ
    (by rw [cc];omega) (by rw [cc];omega) (by simpa only [compl_compl] using hs)
    (by rw [cc,cc,ht]) (by simpa only [compl_compl] using hcost) ⟨f,hf,grow⟩ dual
  have hh := bound Fᶜ hb
  rw [cc] at hh hF
  omega

end OMA.R_CernyConjecture_cerny_conjecture_R3_H2_R3
