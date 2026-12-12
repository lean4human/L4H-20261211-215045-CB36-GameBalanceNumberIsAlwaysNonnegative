import Target

open scoped Sym2

def BalanceExample.edges : Finset (Sym2 (Fin 6)) :=
  {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0)}

def BalanceExample.graph : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet (BalanceExample.edges : Set (Sym2 (Fin 6)))

instance BalanceExample.decAdj : DecidableRel BalanceExample.graph.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromEdgeSet
    (BalanceExample.edges : Set (Sym2 (Fin 6)))).Adj)

theorem BalanceExample.edgeFinset : BalanceExample.graph.edgeFinset = BalanceExample.edges := by
  ext e
  induction e using Sym2.ind with
  | h a b =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      BalanceExample.graph, SimpleGraph.fromEdgeSet_adj]
    fin_cases a <;> fin_cases b <;> decide

def BalanceExample.crosses (zeros : Finset (Fin 6)) (e : Sym2 (Fin 6)) : Prop :=
  ∃ u ∈ e, ∃ v ∈ e, u ∈ zeros ∧ v ∉ zeros

instance BalanceExample.crossesDecidable (zeros : Finset (Fin 6)) :
    DecidablePred (BalanceExample.crosses zeros) :=
  fun e => inferInstanceAs (Decidable (∃ u ∈ e, ∃ v ∈ e, u ∈ zeros ∧ v ∉ zeros))

def BalanceExample.score (zeros : Finset (Fin 6)) : ℤ :=
  let cross := (BalanceExample.edges.filter (BalanceExample.crosses zeros)).card
  (cross : ℤ) - ((BalanceExample.edges.card - cross : ℕ) : ℤ)

def BalanceExample.game (terminal : Finset (Fin 6) → Prop) :
    ℕ → Bool → Finset (Fin 6) → Finset (Fin 6) → Prop :=
  Nat.rec (motive := fun _ => Bool → Finset (Fin 6) → Finset (Fin 6) → Prop)
    (fun _ _ zeros => terminal zeros)
    (fun _ next aTurn unplayed zeros =>
      match aTurn with
      | true => ∀ v ∈ unplayed, next false (unplayed.erase v) (insert v zeros)
      | false => ∃ v ∈ unplayed, next true (unplayed.erase v) zeros)

def BalanceExample.impishWins := BalanceExample.game (fun zeros => 0 ≤ BalanceExample.score zeros)

def BalanceExample.decWins : (remaining : ℕ) → (aTurn : Bool) →
    (unplayed zeros : Finset (Fin 6)) →
      Decidable (BalanceExample.impishWins remaining aTurn unplayed zeros)
  | 0, _, _, zeros => inferInstanceAs (Decidable (0 ≤ BalanceExample.score zeros))
  | n + 1, true, unplayed, zeros => by
      letI (v : Fin 6) := BalanceExample.decWins n false (unplayed.erase v) (insert v zeros)
      exact inferInstanceAs (Decidable (∀ v ∈ unplayed,
        BalanceExample.impishWins n false (unplayed.erase v) (insert v zeros)))
  | n + 1, false, unplayed, zeros => by
      letI (v : Fin 6) := BalanceExample.decWins n true (unplayed.erase v) zeros
      exact inferInstanceAs (Decidable (∃ v ∈ unplayed,
        BalanceExample.impishWins n true (unplayed.erase v) zeros))

instance BalanceExample.decOpening : Decidable (BalanceExample.impishWins 6 true Finset.univ ∅) :=
  BalanceExample.decWins 6 true Finset.univ ∅

theorem BalanceExample.firstPlayerWins :
    ¬ BalanceExample.impishWins 6 true Finset.univ ∅ := by
  decide +kernel

def BalanceExample.graphScore (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (zeros : Finset (Fin 6)) : ℤ :=
  let onesCount := (G.edgeFinset.filter
    (fun e => ∃ u ∈ e, ∃ v ∈ e, u ∈ zeros ∧ v ∉ zeros)).card
  let zerosCount := G.edgeFinset.card - onesCount
  (onesCount : ℤ) - (zerosCount : ℤ)

theorem BalanceExample.sameScore (zeros : Finset (Fin 6)) :
    BalanceExample.graphScore BalanceExample.graph zeros = BalanceExample.score zeros := by
  unfold BalanceExample.graphScore BalanceExample.score
  rw [BalanceExample.edgeFinset]
  rfl

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro universal
  have wins := @universal 6 BalanceExample.graph BalanceExample.decAdj
  change BalanceExample.game (fun zeros => 0 ≤ BalanceExample.graphScore BalanceExample.graph zeros)
    6 true Finset.univ ∅ at wins
  exact BalanceExample.firstPlayerWins (by
    simpa only [BalanceExample.sameScore, BalanceExample.impishWins] using wins)
