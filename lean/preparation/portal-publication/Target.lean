import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n : Nat) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    let discrepancy : Finset (Fin n) → Int := fun zeros =>
      let onesCount := (G.edgeFinset.filter
        (fun e => ∃ u ∈ e, ∃ v ∈ e, u ∈ zeros ∧ v ∉ zeros)).card
      let zerosCount := G.edgeFinset.card - onesCount
      (onesCount : Int) - (zerosCount : Int)
    let impishCanForceNonnegative : Nat → Bool → Finset (Fin n) → Finset (Fin n) → Prop :=
      Nat.rec (motive := fun _ => Bool → Finset (Fin n) → Finset (Fin n) → Prop)
        (fun _ _ zeros => 0 ≤ discrepancy zeros)
        (fun _ next admirableTurn unplayed zeros =>
          match admirableTurn with
          | true => ∀ v ∈ unplayed, next false (unplayed.erase v) (insert v zeros)
          | false => ∃ v ∈ unplayed, next true (unplayed.erase v) zeros)
    impishCanForceNonnegative n true Finset.univ ∅
