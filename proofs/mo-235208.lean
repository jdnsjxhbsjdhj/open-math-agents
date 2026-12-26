import OMAStatements.S_mo_235208
import Mathlib

open OMA.S_mo_235208

namespace OMA.P_mo_235208
variable {K V W : Type} {R : CommRingData K} {M : ModData R V} {N : ModData R W}

theorem cancel (x y z : V) (h : M.add x z = M.add y z) : x = y := by
  have e := congrArg (fun u => M.add u (M.neg z)) h
  simpa only [M.add_assoc, M.add_neg, M.add_comm _ M.zero, M.zero_add] using e

theorem mapZero (f : V → W) (h : ∀ x y, f (M.add x y) = N.add (f x) (f y)) :
    f M.zero = N.zero :=
  cancel (M := N) _ _ (f M.zero) ((h M.zero M.zero).symm.trans
    ((congrArg f (M.zero_add M.zero)).trans (N.zero_add (f M.zero)).symm))

theorem opZero (D : LinOp M) (lam : K) : Eigenspace D lam M.zero :=
  (mapZero D.apply D.map_add).trans (mapZero (M.smul lam) (M.smul_add lam)).symm

theorem scalarZero (v : V) : M.smul R.zero v = M.zero :=
  cancel _ _ _ ((M.add_smul R.zero R.zero v).symm.trans
    (congrArg (fun a => M.smul a v) (R.zero_add _)) |>.trans (M.zero_add _).symm)

theorem gauge (D : LinOp M) (E : LinOp N) (U : GaugeEquiv D E) (lam : K) :
    (∀ v, Eigenspace D lam v ↔ Eigenspace E lam (U.toFun v)) ∧
    (IsEigenvalue D lam ↔ IsEigenvalue E lam) := by
  have inj : Function.Injective U.toFun := fun _ _ h => by
    simpa only [U.left_inv] using congrArg U.invFun h
  have zero := mapZero U.toFun U.map_add
  have eig (v : V) : Eigenspace D lam v ↔ Eigenspace E lam (U.toFun v) := by
    change D.apply v = M.smul lam v ↔ E.apply (U.toFun v) = N.smul lam (U.toFun v)
    rw [← U.intertwine, ← U.map_smul]
    exact ⟨congrArg U.toFun, fun h => inj h⟩
  refine ⟨eig, ?_⟩
  constructor
  · rintro ⟨v, hv, h⟩
    exact ⟨U.toFun v, fun e => hv (inj (e.trans zero.symm)), (eig v).mp h⟩
  · rintro ⟨w, hw, h⟩
    rw [← U.right_inv w] at h
    exact ⟨U.invFun w, fun e => hw ((U.right_inv w).symm.trans
      ((congrArg U.toFun e).trans zero)), (eig _).mpr h⟩

theorem chiral (D : LinOp M) (G : ChiralityOp D) (lam : K) (v : V)
    (h : Eigenspace D lam v) : Eigenspace D (R.neg lam) (G.toFun v) := by
  change D.apply (G.toFun v) = M.smul (R.neg lam) (G.toFun v)
  have e := (G.anticomm v).symm.trans ((congrArg G.toFun h).trans (G.map_smul lam v))
  apply cancel (z := M.smul lam (G.toFun v))
  rw [← e, M.add_neg, e, M.add_comm (M.smul (R.neg lam) _), ← M.add_smul,
    R.add_neg, scalarZero]

theorem symmetry (D : LinOp M) (G : ChiralityOp D) (lam : K) :
    IsEigenvalue D lam ↔ IsEigenvalue D (R.neg lam) := by
  have forward (a : K) : IsEigenvalue D a → IsEigenvalue D (R.neg a) := by
    rintro ⟨v, hv, h⟩
    refine ⟨G.toFun v, ?_, chiral D G a v h⟩
    intro e
    apply hv
    have ee := congrArg G.invFun (e.trans (mapZero G.toFun G.map_add).symm)
    simpa only [G.left_inv] using ee
  have hn : R.neg (R.neg lam) = lam := calc
    _ = R.add R.zero (R.neg (R.neg lam)) := (R.zero_add _).symm
    _ = R.add (R.add lam (R.neg lam)) (R.neg (R.neg lam)) := by rw [R.add_neg]
    _ = lam := by rw [R.add_assoc, R.add_neg, R.add_comm lam, R.zero_add]
  exact ⟨forward lam, fun h => hn ▸ forward (R.neg lam) h⟩

theorem sumSpec (D : LinOp M) (E : LinOp N) (lam : K) :
    IsEigenvalue (dirSumOp D E) lam ↔ IsEigenvalue D lam ∨ IsEigenvalue E lam := by
  classical
  constructor
  · rintro ⟨⟨v, w⟩, hn, h⟩
    by_cases hv : v = M.zero
    · exact Or.inr ⟨w, fun hw => hn (Prod.ext hv hw), congrArg Prod.snd h⟩
    · exact Or.inl ⟨v, hv, congrArg Prod.fst h⟩
  · rintro (⟨v, hv, h⟩ | ⟨w, hw, h⟩)
    · exact ⟨(v, N.zero), fun e => hv (congrArg Prod.fst e), Prod.ext h (opZero E lam)⟩
    · exact ⟨(M.zero, w), fun e => hw (congrArg Prod.snd e), Prod.ext (opZero D lam) h⟩

theorem embed (r : Nat) (D : LinOp M) (lam : K) (v : V)
    (hv : v ≠ M.zero) (h : Eigenspace D lam v) (k : Fin r) :
    coordEmbed (M := M) k v ≠ (finPowMod r M).zero ∧
      Eigenspace (trivialTwistOp r D) lam (coordEmbed (M := M) k v) := by
  refine ⟨fun e => hv (by simpa [coordEmbed, finPowMod] using congrFun e k), ?_⟩
  apply funext
  intro i
  change D.apply (coordEmbed (M := M) k v i) = M.smul lam (coordEmbed (M := M) k v i)
  by_cases hi : i = k
  · simpa [Eigenspace, coordEmbed, hi] using h
  · simpa [Eigenspace, coordEmbed, hi] using opZero D lam

theorem twist (r : Nat) (hr : 0 < r) (D : LinOp M) (lam : K) :
    IsEigenvalue (trivialTwistOp r D) lam ↔ IsEigenvalue D lam := by
  classical
  constructor
  · rintro ⟨f, hf, h⟩
    obtain ⟨i, hi⟩ : ∃ i, f i ≠ M.zero := by
      by_contra! hh
      exact hf (funext hh)
    exact ⟨f i, hi, congrFun h i⟩
  · rintro ⟨v, hv, h⟩
    exact ⟨_, embed r D lam v hv h ⟨0, hr⟩⟩

theorem circle (s lam : Int) :
    IsEigenvalue (circleDirac s) lam ↔ ∃ n : Int, lam = 2 * n + s := by
  constructor
  · rintro ⟨f, hf, h⟩
    obtain ⟨n, hn⟩ : ∃ n, f n ≠ 0 := by
      by_contra! hz
      exact hf (funext hz)
    exact ⟨n, (mul_right_cancel₀ hn (congrFun h n)).symm⟩
  · rintro ⟨n, rfl⟩
    refine ⟨fun i => if i = n then 1 else 0, ?_, ?_⟩
    · intro e
      simpa [seqMod] using congrFun e n
    · apply funext
      intro i
      change (2 * i + s) * (if i = n then 1 else 0) = (2 * n + s) * (if i = n then 1 else 0)
      split <;> simp_all

theorem disjoint (s lam : Int) :
    ¬ (IsEigenvalue (circleDirac s) lam ∧ IsEigenvalue (circleDirac (s + 1)) lam) := by
  rintro ⟨h, e⟩
  obtain ⟨n, hn⟩ := (circle s lam).mp h
  obtain ⟨m, hm⟩ := (circle (s + 1) lam).mp e
  omega
end OMA.P_mo_235208

open OMA.P_mo_235208

theorem OMA.solution : type_of% @OMA.S_mo_235208.main := by
  have evenZero := (circle 0 0).mpr ⟨0, by decide⟩
  refine ⟨@gauge, ?_, @symmetry, ?_, @sumSpec, ?_, ?_, circle,
    ⟨evenZero, ?_, disjoint 0⟩, ?_, ?_⟩
  · intro K V R M D J lam
    have eig (v : V) (h : Eigenspace D lam v) : Eigenspace D (J.σ lam) (J.toFun v) :=
      (J.comm v).symm.trans ((congrArg J.toFun h).trans (J.map_smul lam v))
    refine ⟨eig, ?_⟩
    rintro e ⟨v, hv, h⟩
    exact ⟨v, hv, e ▸ eig v h⟩
  · intro K V R M D c mu
    have he : R.add (R.add mu (R.neg c)) c = mu := by
      rw [R.add_assoc, R.add_comm (R.neg c), R.add_neg, R.add_comm mu, R.zero_add]
    have es (v : V) : M.add (M.smul (R.add mu (R.neg c)) v) (M.smul c v) = M.smul mu v := by
      rw [← M.add_smul, he]
    constructor
    · rintro ⟨v, hv, h⟩
      exact ⟨v, hv, cancel _ _ _ (h.trans (es v).symm)⟩
    · rintro ⟨v, hv, h⟩
      exact ⟨v, hv, (congrArg (fun x => M.add x (M.smul c v)) h).trans (es v)⟩
  · intro K V R M r hr D lam
    refine ⟨twist r hr D lam, fun v hv h => ⟨embed r D lam v hv h, ?_⟩⟩
    intro i j hij e
    exact hv (by simpa [coordEmbed, hij] using congrFun e i)
  · intro K V R M D B lam mu v h e
    exact (congrArg₂ M.add h e).trans (M.add_smul lam mu v).symm
  · exact fun h => disjoint 0 0 ⟨evenZero, h⟩
  · intro s k lam
    have h := gauge _ _ (circleLargeGauge s k) lam
    exact ⟨h.2, h.1, disjoint s lam⟩
  · refine ⟨?_, ?_, (twist 2 (by decide) _ _).mpr evenZero, ?_⟩
    · intro lam
      apply (sumSpec _ _ lam).mpr
      by_cases h : lam % 2 = 0
      · exact Or.inl ((circle 0 lam).mpr ⟨lam / 2, by omega⟩)
      · exact Or.inr ((circle 1 lam).mpr ⟨lam / 2, by omega⟩)
    · intro h
      obtain ⟨n, hn⟩ := (circle 0 1).mp ((twist 2 (by decide) _ _).mp h)
      omega
    · intro lam
      exact ⟨symmetry _ circleChirality lam, chiral _ circleChirality lam⟩
