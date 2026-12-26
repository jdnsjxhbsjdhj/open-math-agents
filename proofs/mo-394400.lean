import OMAStatements.S_mo_394400
import Mathlib

namespace OMA.S_mo_394400

private theorem sign_map : signMap := by
  unfold signMap
  decide +kernel

private theorem fixes_zero : ∀ (s : Perm) (t : Cubic), s 0 = 0 →
    reindex s t = t → ∀ i, lift t (s i) = lift t i := by
  decide +kernel

private theorem lift_fixed (I : Set Perm) (hI : ∀ s ∈ I, s 0 = 0)
    (t : Cubic) (ht : fixedC I t) : fixedQ I (lift t) :=
  fun s hs => fixes_zero s t (hI s hs) (ht s hs)

/-- Complementing an odd triple makes it even without changing its
Frobenius coboundary. This adjustment uses the odd cubic degree. -/
private def normalize (t : Cubic) : Cubic := fun j => t j ^^ !(primal t)

private theorem normalize_fixed : ∀ (s : Perm) (t : Cubic), reindex s t = t →
    reindex s (normalize t) = normalize t := by
  decide +kernel

private theorem map_coboundary : ∀ (F : Perm) (x y t : Cubic),
    primal x = true → primal y = true →
    (∀ j, (x j ^^ y j) = (t j ^^ reindex F t j)) →
    ∀ i, (lift x i ^^ lift y i) =
      (lift (normalize t) i ^^ lift (normalize t) (F i) ^^ lift (normalize t) (F 0)) := by
  decide +kernel

private theorem descend_map : descends := by
  intro I hI
  refine ⟨lift_fixed I hI, ?_⟩
  rintro F x y hx hy _ _ ⟨t, ht, htF⟩
  have heven : fixedC I (normalize t) := fun s hs => normalize_fixed s t (ht s hs)
  exact ⟨lift (normalize t), lift_fixed I hI _ heven,
    lift (normalize t) (F 0), map_coboundary F x y t hx hy htF⟩

private theorem paste_xor : ∀ a b r s v w z u c : Bool,
    (a ^^ b) = (v ^^ w ^^ u) → (r ^^ s) = (w ^^ z ^^ c) →
    ((a ^^ r) ^^ (b ^^ s)) = (v ^^ z ^^ (u ^^ c)) := by
  decide +kernel

private theorem telescope (F : Perm) (x y v : Quartic) (u : Bool)
    (h : ∀ i, (x i ^^ y i) = (v i ^^ v (F i) ^^ u)) (n : ℕ) (i : Fin 4) :
    (residueSum F x i n ^^ residueSum F y i n) =
      (v i ^^ v (finish F i n) ^^ repeatBit u n) := by
  induction n generalizing i with
  | zero => cases hvi : v i <;> simp [residueSum, finish, repeatBit, hvi]
  | succ n ih =>
    exact paste_xor _ _ _ _ (v i) (v (F i)) _ _ _ (h i) (ih (F i))

private theorem cycle_descent : residueDescent := by
  rintro I F x y v u hv h n i ⟨s, hs, hi⟩
  rw [telescope F x y v u h, hi, hv s hs i]
  cases v i <;> cases repeatBit u n <;> rfl

private theorem unramified_images : unramifiedImages := by
  unfold unramifiedImages
  decide +kernel

private theorem ramified_example : ramifiedExample := by
  refine ⟨by norm_num1, ?_, ?_, ?_, ?_, ?_⟩
  · intro t; ring
  · intro t; unfold halfPolynomial; ring
  · decide +kernel
  · decide +kernel
  · decide +kernel

end OMA.S_mo_394400

theorem OMA.solution : type_of% @OMA.S_mo_394400.main :=
  ⟨OMA.S_mo_394400.sign_map, OMA.S_mo_394400.descend_map,
   OMA.S_mo_394400.cycle_descent, OMA.S_mo_394400.unramified_images,
   OMA.S_mo_394400.ramified_example⟩
