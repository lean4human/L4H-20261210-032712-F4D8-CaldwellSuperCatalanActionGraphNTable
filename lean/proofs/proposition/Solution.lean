-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.Combinatorics.Graph.SuperCatalanActionGraphRecurrence

open scoped BigOperators
open D5.S3.Combinatorics.Graph

/-- Copy the tree into the upstream type with the same labels and child positions. -/
private noncomputable def toUpstream (t : CaldwellSuperCatalanTree) :
    SuperCatalanActionGraphRecurrence.Tree :=
  CaldwellSuperCatalanTree.rec
    (motive_1 := fun _ => SuperCatalanActionGraphRecurrence.Tree)
    (motive_2 := fun _ => List SuperCatalanActionGraphRecurrence.Tree)
    (fun a _ children => .node a children)
    [] (fun _ _ child children => child :: children) t

private theorem toUpstream_node (a : ℕ) (cs : List CaldwellSuperCatalanTree) :
    toUpstream (.node a cs) = .node a (cs.map toUpstream) := by
  simp only [toUpstream]
  congr 1
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons]; congr 1

private theorem targetTreeInduction {P : CaldwellSuperCatalanTree → Prop}
    (step : ∀ a cs, (∀ c ∈ cs, P c) → P (.node a cs)) (t : CaldwellSuperCatalanTree) : P t :=
  CaldwellSuperCatalanTree.rec (motive_1 := P) (motive_2 := fun cs => ∀ c ∈ cs, P c)
    step (by simp) (fun c cs hc hcs d hd => by
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hc
      · exact hcs d hd) t

private theorem targetGrow_node (n a : ℕ) (cs : List CaldwellSuperCatalanTree) :
    CaldwellNTable.grow n (.node a cs) = .node a (cs.map (CaldwellNTable.grow n) ++
      List.replicate (∑ r ∈ Finset.range (n + 1), CaldwellNTable.paths (.node a cs) r n * 2 / 2 ^ r)
        (.node (n + 1) [])) := by
  simp only [CaldwellNTable.grow]
  congr 2
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons]; congr 1

private theorem targetPathsFrom_node (a r v k : ℕ) (cs : List CaldwellSuperCatalanTree) :
    CaldwellNTable.pathsFrom (.node a cs) r v k = (if a = v then CaldwellNTable.paths (.node a cs) r k else 0) +
      (cs.map (fun c => CaldwellNTable.pathsFrom c r v k)).sum := by
  simp only [CaldwellNTable.pathsFrom]
  congr 1
  congr 1
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons]; congr 1

private theorem upstreamGrow_node (n a : ℕ) (cs : List SuperCatalanActionGraphRecurrence.Tree) :
    SuperCatalanActionGraphRecurrence.grow n (.node a cs) =
      .node a (cs.map (SuperCatalanActionGraphRecurrence.grow n) ++
        List.replicate
          (∑ r ∈ Finset.range (n + 1), SuperCatalanActionGraphRecurrence.paths (.node a cs) r n * 2 / 2 ^ r)
          (.node (n + 1) [])) := by
  simp only [SuperCatalanActionGraphRecurrence.grow]
  congr 2
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons]; congr 1

private theorem upstreamPathsFrom_node (a r v k : ℕ) (cs : List SuperCatalanActionGraphRecurrence.Tree) :
    SuperCatalanActionGraphRecurrence.pathsFrom (.node a cs) r v k =
      (if a = v then SuperCatalanActionGraphRecurrence.paths (.node a cs) r k else 0) +
      (cs.map (fun c => SuperCatalanActionGraphRecurrence.pathsFrom c r v k)).sum := by
  simp only [SuperCatalanActionGraphRecurrence.pathsFrom]
  congr 1
  congr 1
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons]; congr 1

private theorem paths_toUpstream (t : CaldwellSuperCatalanTree) (r k : ℕ) :
    SuperCatalanActionGraphRecurrence.paths (toUpstream t) r k = CaldwellNTable.paths t r k := by
  induction r generalizing t with
  | zero =>
    cases t with
    | node a cs =>
      simp only [toUpstream_node, SuperCatalanActionGraphRecurrence.paths, CaldwellNTable.paths]
  | succ r ih =>
    cases t with
    | node a cs =>
      simp only [toUpstream_node, SuperCatalanActionGraphRecurrence.paths, CaldwellNTable.paths,
        List.map_map, Function.comp_def]
      congr 1
      exact List.map_congr_left (fun c _ => ih c)

private theorem grow_toUpstream (n : ℕ) (t : CaldwellSuperCatalanTree) :
    toUpstream (CaldwellNTable.grow n t) = SuperCatalanActionGraphRecurrence.grow n (toUpstream t) := by
  induction t using targetTreeInduction with
  | step a cs ih =>
    have pathsAtNode (r : ℕ) :
        SuperCatalanActionGraphRecurrence.paths (.node a (cs.map toUpstream)) r n =
          CaldwellNTable.paths (.node a cs) r n := by
      rw [← toUpstream_node, paths_toUpstream]
    have grownChildren :
        cs.map (fun c => toUpstream (CaldwellNTable.grow n c)) =
          cs.map (fun c => SuperCatalanActionGraphRecurrence.grow n (toUpstream c)) :=
      List.map_congr_left (fun c hc => ih c hc)
    simp only [targetGrow_node, toUpstream_node, upstreamGrow_node, List.map_append,
      List.map_replicate, List.map_map, List.map_nil, Function.comp_def, pathsAtNode, grownChildren]

private theorem graph_toUpstream (n : ℕ) :
    toUpstream (CaldwellNTable.G n) = SuperCatalanActionGraphRecurrence.G n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [CaldwellNTable.G, SuperCatalanActionGraphRecurrence.G, grow_toUpstream, ih]

private theorem pathsFrom_toUpstream (t : CaldwellSuperCatalanTree) (r v k : ℕ) :
    SuperCatalanActionGraphRecurrence.pathsFrom (toUpstream t) r v k =
      CaldwellNTable.pathsFrom t r v k := by
  induction t using targetTreeInduction with
  | step a cs ih =>
    have pathsAtNode :
        SuperCatalanActionGraphRecurrence.paths (.node a (cs.map toUpstream)) r k =
          CaldwellNTable.paths (.node a cs) r k := by
      rw [← toUpstream_node, paths_toUpstream]
    have childCounts :
        cs.map (fun c => SuperCatalanActionGraphRecurrence.pathsFrom (toUpstream c) r v k) =
          cs.map (fun c => CaldwellNTable.pathsFrom c r v k) :=
      List.map_congr_left (fun c hc => ih c hc)
    simp only [toUpstream_node, upstreamPathsFrom_node, targetPathsFrom_node, List.map_map,
      Function.comp_def, pathsAtNode, childCounts]

private theorem tableEntry_eq (r v n : ℕ) :
    SuperCatalanActionGraphRecurrence.K r v n = CaldwellNTable.K r v n := by
  unfold SuperCatalanActionGraphRecurrence.K CaldwellNTable.K
  rw [← graph_toUpstream n, pathsFrom_toUpstream]

private theorem superCatalan_eq (m n : ℕ) :
    SuperCatalanActionGraphRecurrence.S m n = CaldwellNTable.S m n := rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  have sourceClaim : SuperCatalanActionGraphRecurrence.claim :=
    SuperCatalanActionGraphRecurrence.result
  simpa only [tableEntry_eq, superCatalan_eq] using sourceClaim n
