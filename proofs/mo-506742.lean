import OMAStatements.S_mo_506742
import Mathlib

open OMA.S_mo_506742

theorem OMA.solution : type_of% @OMA.S_mo_506742.main := by
  intro k _ A _ _ D g _ bracketG E _ _ base dRho hRho_add hRho_sub hRho_bracket omega dOmega hCompat
  have h1 : ∀ (conn : ConnData D E) (v w : D.VF) (a : A) (x : E),
      curvature conn v w (a • x) = a • curvature conn v w x := by
    intro conn v w a x
    dsimp [curvature]
    rw [conn.leibniz w a x, conn.map_add, conn.leibniz v (D.act w a) x, conn.leibniz v a (conn.nabla w x)]
    rw [conn.leibniz v a x, conn.map_add, conn.leibniz w (D.act v a) x, conn.leibniz w a (conn.nabla v x)]
    rw [conn.leibniz (D.bracket v w) a x, D.act_bracket v w a]
    rw [sub_smul, smul_sub, smul_sub]
    abel
  have h2 : ∀ v w x,
      curvature (twistedConn base dRho omega) v w x =
        curvature base v w x +
          dRho (dOmega v w - dOmega w v + bracketG (omega v) (omega w) -
            omega (D.bracket v w)) x := by
    intro v w x
    dsimp [curvature, twistedConn, twistedNabla]
    rw [base.map_add, base.map_add, (dRho (omega v)).map_add, (dRho (omega w)).map_add]
    rw [hRho_sub, hRho_add, hRho_sub, hRho_bracket]
    rw [← hCompat v w x, ← hCompat w v x]
    abel
  have h3 : IsFlat base →
      (IsFlat (twistedConn base dRho omega) ↔
        ∀ v w x,
          dRho (dOmega v w - dOmega w v + bracketG (omega v) (omega w) -
            omega (D.bracket v w)) x = 0) := by
    intro hbase
    constructor
    · intro htw v w x
      have h := htw v w x
      rw [h2, hbase v w x, zero_add] at h
      exact h
    · intro hr v w x
      rw [h2, hbase v w x, zero_add, hr v w x]
  refine ⟨h1, h2, h3, ?_⟩
  intro hbase hfaith htw v w
  exact hfaith _ (fun x => (h3 hbase).mp htw v w x)
