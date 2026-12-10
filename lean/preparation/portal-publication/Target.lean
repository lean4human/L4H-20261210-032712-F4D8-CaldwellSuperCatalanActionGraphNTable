import Mathlib

open scoped BigOperators

/-- Each child list position gives a distinct vertex below its parent. -/
inductive CaldwellSuperCatalanTree where
  | node (label : ℕ) (children : List CaldwellSuperCatalanTree)

/-- Count paths from the root with the specified length and final label. -/
noncomputable def CaldwellNTable.paths : CaldwellSuperCatalanTree → ℕ → ℕ → ℕ
  | .node a _, 0, k => if a = k then 1 else 0
  | .node _ cs, r + 1, k => (cs.map (fun c => CaldwellNTable.paths c r k)).sum
termination_by structural _ r _ => r

/-- Use path counts in the old tree for every new child. -/
noncomputable def CaldwellNTable.grow (n : ℕ) (t : CaldwellSuperCatalanTree) :
    CaldwellSuperCatalanTree :=
  CaldwellSuperCatalanTree.rec
    (motive_1 := fun _ => CaldwellSuperCatalanTree)
    (motive_2 := fun _ => List CaldwellSuperCatalanTree)
    (fun a cs gs => .node a (gs ++
      List.replicate (∑ r ∈ Finset.range (n + 1), CaldwellNTable.paths (.node a cs) r n * 2 / 2 ^ r)
        (.node (n + 1) []))) [] (fun _ _ g gs => g :: gs) t

/-- The graph at stage n of Definition 5.2. -/
noncomputable def CaldwellNTable.G : ℕ → CaldwellSuperCatalanTree
  | 0 => .node 0 []
  | n + 1 => CaldwellNTable.grow n (CaldwellNTable.G n)

/-- Sum the path count over vertices with the specified initial label. -/
noncomputable def CaldwellNTable.pathsFrom (t : CaldwellSuperCatalanTree) (r v k : ℕ) : ℕ :=
  CaldwellSuperCatalanTree.rec (motive_1 := fun _ => ℕ) (motive_2 := fun _ => List ℕ)
    (fun a cs ps => (if a = v then CaldwellNTable.paths (.node a cs) r k else 0) + ps.sum)
    [] (fun _ _ p ps => p :: ps) t

/-- The n-table entry from Definition 5.4. -/
noncomputable def CaldwellNTable.K (r v n : ℕ) :=
  CaldwellNTable.pathsFrom (CaldwellNTable.G n) r v n

/-- The factorial expression from Definition 5.1. -/
noncomputable def CaldwellNTable.S (m n : ℕ) : ℚ := ((2 * m).factorial * (2 * n).factorial : ℚ) /
  (m.factorial * n.factorial * (m + n).factorial)

/-- Caldwell and coauthors, arXiv:2507.22719v1, Conjecture 5.6, p. 17. -/
def wishpool_target_prop : Prop := ∀ n : ℕ, CaldwellNTable.S 0 (n + 1) =
  ∑ r ∈ Finset.range (n + 1), (2 / 2 ^ r : ℚ) *
    ∑ v ∈ Finset.range (n + 1), (CaldwellNTable.K r v n : ℚ)
