import OMAStatements.S_mo_302393
import Mathlib

namespace OMA.Pf_mo_302393

open OMA.S_mo_302393

variable {V O : Type} {σ : (V → Pref O) → Pref O} {C : Set V} {a b c : O}

/-- The preference order given by a rank function: higher rank is better. -/
@[simp] def ofRank (r : O → ℤ) : Pref O :=
  ⟨fun x y => r y < r x, fun _ _ _ => by omega, fun _ _ _ _ => by omega⟩

/-- A rank function taking the value `i` at `a`, `j` at `b` and `k` elsewhere. -/
@[simp] noncomputable def rk (a b : O) (i j k : ℤ) (x : O) : ℤ := by
  classical exact if a = x then i else if b = x then j else k

lemma pref_asymm (R : Pref O) (h : R.1 a b) : ¬ R.1 b a := R.2.1 _ _ h

lemma pref_trans (R : Pref O) (h1 : R.1 a b) (h2 : R.1 b c) : R.1 a c :=
  (R.2.2 _ _ c h1).resolve_right (pref_asymm R h2)

/-- `C` is decisive for `a` over `b`. -/
def Dec (σ : (V → Pref O) → Pref O) (C : Set V) (a b : O) : Prop :=
  ∀ f : V → Pref O, (∀ v ∈ C, (f v).1 a b) → (σ f).1 a b

/-- `C` is almost decisive for `a` over `b`: it wins when everybody else has the opposite strict
preference. -/
def Alm (σ : (V → Pref O) → Pref O) (C : Set V) (a b : O) : Prop :=
  ∀ f : V → Pref O, (∀ v ∈ C, (f v).1 a b) → (∀ v ∉ C, (f v).1 b a) → (σ f).1 a b

lemma dec_alm (h : Dec σ C a b) : Alm σ C a b := fun f h1 _ => h f h1

/-- One situation with the pattern (`C` prefers `a`, the others prefer `b`) in which society
prefers `a` makes `C` almost decisive. -/
lemma alm_of_one (hI : IIA σ) (g : V → Pref O) (h1 : ∀ v ∈ C, (g v).1 a b)
    (h2 : ∀ v ∉ C, (g v).1 b a) (h3 : (σ g).1 a b) : Alm σ C a b := fun f hf1 hf2 =>
  (hI a b g f fun v => by by_cases v ∈ C <;> simp_all [AgreeOn, pref_asymm]).1.1 h3

/-- Field expansion, first form: almost decisive for `a` over `b` gives decisive for `a` over any
third option `c`. -/
lemma alm_dec_right (hU : Unanimity σ) (hI : IIA σ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : Alm σ C a b) : Dec σ C a c := by
  classical
  intro f hf
  -- inside `C`: a > b > c; outside: b on top, a against c as in `f`
  let g : V → Pref O := fun v => ofRank (rk a b (if (f v).1 a c then 4 else 2)
    (if v ∈ C then 3 else 5) (if (f v).1 c a then 4 else 2))
  refine (hI a c g f fun v => ?_).1.1
      (pref_trans _ (h g (fun v _ => ?_) fun v _ => ?_) (hU b c g fun v => ?_)) <;>
    have := (f v).2.1 a c <;> by_cases v ∈ C <;> by_cases (f v).1 a c <;>
    by_cases (f v).1 c a <;> simp_all [AgreeOn, g]

/-- Field expansion, second form: almost decisive for `a` over `b` gives decisive for any third
option `c` over `b`. -/
lemma alm_dec_left (hU : Unanimity σ) (hI : IIA σ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : Alm σ C a b) : Dec σ C c b := by
  classical
  intro f hf
  -- inside `C`: c > a > b; outside: a at the bottom, c against b as in `f`
  let g : V → Pref O := fun v => ofRank (rk a b (if v ∈ C then 3 else 1)
    (if (f v).1 b c then 4 else 2) (if (f v).1 c b then 4 else 2))
  refine (hI c b g f fun v => ?_).1.1
      (pref_trans _ (hU c a g fun v => ?_) (h g (fun v _ => ?_) fun v _ => ?_)) <;>
    have := (f v).2.1 c b <;> by_cases v ∈ C <;> by_cases (f v).1 b c <;>
    by_cases (f v).1 c b <;> simp_all [AgreeOn, g]

/-- Decisiveness spreads from one pair of distinct options to every pair of distinct options. -/
lemma dec_spread (hU : Unanimity σ) (hI : IIA σ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : Dec σ C a b) {x y : O} (hxy : x ≠ y) : Dec σ C x y := by
  obtain rfl | hya := eq_or_ne y a
  · have := alm_dec_right hU hI hbc.symm hac.symm hab.symm
      (dec_alm (alm_dec_left hU hI hab hac hbc (dec_alm h)))
    obtain rfl | hxc := eq_or_ne x c
    · exact this
    exact alm_dec_left hU hI hac.symm hxc.symm hxy.symm (dec_alm this)
  have : Dec σ C a y := by
    obtain rfl | hyb := eq_or_ne y b
    · exact h
    exact alm_dec_right hU hI hab hya.symm hyb.symm (dec_alm h)
  obtain rfl | hxa := eq_or_ne x a
  · exact this
  exact alm_dec_left hU hI hya.symm hxa.symm hxy.symm (dec_alm this)

/-- The empty coalition is not decisive. -/
lemma not_dec_empty (hU : Unanimity σ) (hab : a ≠ b) (h : Dec σ ∅ a b) : False :=
  pref_asymm _ (h (fun _ => ofRank (rk a b 1 2 0)) fun _ => by simp)
    (hU b a _ fun _ => by simp [hab])

/-- Every coalition or its complement is decisive. -/
lemma dec_or_compl (hU : Unanimity σ) (hI : IIA σ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (C : Set V) : Dec σ C a b ∨ Dec σ Cᶜ a b := by
  classical
  -- inside `C`: a > c > b; outside: c > b > a
  let g : V → Pref O := fun v => ofRank (rk a b (if v ∈ C then 3 else 0) 1 2)
  rcases (σ g).2.2 c b a (hU c b g fun v => by simp [g, hab, hac, hbc]) with h | h
  · -- society prefers c to a, and exactly the complement of `C` does
    refine .inr (dec_spread hU hI hbc.symm hac.symm hab.symm
      (alm_dec_right hU hI hac.symm hbc.symm hab (alm_of_one hI g ?_ ?_ h)) hab) <;>
      intro v hv <;> simp_all [g]
  · -- society prefers a to b, and exactly `C` does
    refine .inl (dec_spread hU hI hac hab hbc.symm
      (alm_dec_right hU hI hab hac hbc (alm_of_one hI g ?_ ?_ h)) hab) <;>
      intro v hv <;> simp_all [g]

/-- The intersection of two decisive coalitions is decisive. -/
lemma dec_inter (hU : Unanimity σ) (hI : IIA σ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {C₁ C₂ : Set V} (h₁ : Dec σ C₁ a b) (h₂ : Dec σ C₂ a b) : Dec σ (C₁ ∩ C₂) a b := by
  classical
  -- both: a > b > c; only C₁: c > a > b; only C₂: b > c > a; neither: c above a and b
  let g : V → Pref O := fun v =>
    ofRank (rk a b (if v ∈ C₁ then if v ∈ C₂ then 4 else 1 else 0) (if v ∈ C₂ then 3 else 0) 2)
  refine alm_dec_right hU hI hac hab hbc.symm (alm_of_one hI g ?_ ?_
      (pref_trans _ (h₁ g ?_) (dec_spread hU hI hab hac hbc h₂ hbc g ?_))) <;>
    intro v hv <;> by_cases v ∈ C₁ <;> by_cases v ∈ C₂ <;> simp_all [g]

/-- Arrow, in ultrafilter form: the decisive coalitions form an ultrafilter, and without a
dictator it is not principal. -/
lemma forward (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hU : Unanimity σ) (hI : IIA σ)
    (hD : ¬ ∃ v, Dictator σ v) : ∃ U : Ultrafilter V, ∀ v : V, U ≠ pure v := by
  obtain ⟨U, hUd⟩ : ∃ U : Ultrafilter V, ∀ C, C ∈ U ↔ Dec σ C a b :=
    ⟨.ofComplNotMemIff ⟨{C | Dec σ C a b}, fun f hf => hU a b f fun v => hf v trivial,
      fun hx hxy f hf => hx f fun v hv => hf v (hxy hv),
      fun hx hy => dec_inter hU hI hab hac hbc hx hy⟩
      fun s => ⟨(dec_or_compl hU hI hab hac hbc s).resolve_right,
        fun h h' => not_dec_empty hU hab (by simpa using dec_inter hU hI hab hac hbc h h')⟩,
      fun _ => Iff.rfl⟩
  exact ⟨U, fun v hv => hD ⟨v, fun f x y hxy => dec_spread hU hI hab hac hbc
    ((hUd {v}).1 (hv ▸ Ultrafilter.mem_pure.2 rfl)) (by rintro rfl; exact pref_asymm _ hxy hxy) f
    fun w (hw : w = v) => hw ▸ hxy⟩⟩

/-- A non-principal ultrafilter gives a social welfare function with (A2), (A3), (A4): society
prefers `x` to `y` when the set of voters preferring `x` to `y` is in the ultrafilter. -/
lemma backward (hab : a ≠ b) (U : Ultrafilter V) (hU : ∀ v : V, U ≠ pure v) :
    ∃ σ : (V → Pref O) → Pref O, Unanimity σ ∧ IIA σ ∧ ¬ ∃ v, Dictator σ v := by
  classical
  refine ⟨fun f => ⟨fun x y => {v | (f v).1 x y} ∈ U, fun x y h h' => Ultrafilter.empty_notMem
    (Filter.mem_of_superset (Filter.inter_mem h h') fun v hv => pref_asymm _ hv.1 hv.2),
    fun x y z h => Ultrafilter.union_mem_iff.1
      (Filter.mem_of_superset h fun v hv => (f v).2.2 x y z hv)⟩,
    fun x y f hf => Filter.univ_mem' hf, fun x y f g h => by simp [AgreeOn, (h _).1, (h _).2], ?_⟩
  rintro ⟨v₀, hd⟩
  -- voter v₀ prefers a to b, everybody else prefers b to a
  obtain ⟨x, -, hx⟩ := Ultrafilter.eq_pure_of_finite_mem
    ((Set.finite_singleton v₀).subset fun v hv => by by_contra h; simp_all)
    (hd (fun v => ofRank (rk a b (if v = v₀ then 2 else 0) 1 0)) a b (by simp [hab]))
  exact hU x hx

end OMA.Pf_mo_302393

theorem OMA.solution : type_of% @OMA.S_mo_302393.main := by
  rintro V O ⟨a, b, c, hab, hac, hbc⟩
  exact ⟨fun ⟨σ, hU, hI, hD⟩ => OMA.Pf_mo_302393.forward hab hac hbc hU hI hD,
    fun ⟨U, hU⟩ => OMA.Pf_mo_302393.backward hab U hU⟩
