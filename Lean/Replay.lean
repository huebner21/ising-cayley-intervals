-- Adapted from K. Hübner's critical Casimir companion (2026), Apache-2.0.
import Lean
import Lean.Replay

/-! Kernel replay of safe project declarations against the external imports alone. -/
open Lean

def selected (m : Name) : Bool := (`CayleyInterval).isPrefixOf m

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `CayleyInterval}] {}
  let mut base : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut files := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if selected m then
      files := files + 1
      for i in data.imports do
        if !selected i.module && !base.any (fun j => j.module == i.module) then
          base := base.push {module := i.module}
      for info in data.constants do
        if info matches .axiomInfo _ then
          throw (IO.userError s!"unexpected axiom {info.name}")
        if !info.isUnsafe && !info.isPartial then
          decls := decls.insert info.name info
  let before ← importModules base {}
  if before.header.moduleNames.any selected then
    throw (IO.userError "the base contains project modules")
  let targets := #[`CayleyInterval.batch,
    `CayleyInterval.overlap_of_batch,
    `CayleyInterval.prefix_bounds,
    `CayleyInterval.certified_step,
    `CayleyInterval.limit_sandwich,
    `CayleyInterval.attain,
    `CayleyInterval.interval_image,
    `CayleyInterval.tanh_interval,
    `CayleyInterval.tanh_sixTree,
    `CayleyInterval.sixTree_series,
    `CayleyInterval.sixPartial_cast,
    `CayleyInterval.sixTree_tail,
    `CayleyInterval.sixTarget_bounds,
    `CayleyInterval.sixTarget_interval,
    `CayleyInterval.q_bounds,
    `CayleyInterval.q_in_degree_six_interval,
    `CayleyInterval.Cover.cut_down,
    `CayleyInterval.Cover.product_lattice,
    `CayleyInterval.Cover.fibre_sum,
    `CayleyInterval.Cover.path_gain,
    `CayleyInterval.StopTree.endpoint,
    `CayleyInterval.StopTree.responses,
    `CayleyInterval.StopTree.propagate,
    `CayleyInterval.StopTree.root,
    `CayleyInterval.stop_remainder,
    `CayleyInterval.stem_series,
    `CayleyInterval.stop_term,
    `CayleyInterval.StopTree.counted,
    `CayleyInterval.stop_bound,
    `CayleyInterval.fieldMessage_deriv,
    `CayleyInterval.fieldSlope_deriv,
    `CayleyInterval.fieldSlope_bound,
    `CayleyInterval.fieldMessage_lipschitz,
    `CayleyInterval.fieldSlope_lipschitz,
    `CayleyInterval.fieldMessage_eq_ratio,
    `CayleyInterval.fieldMessage_bound,
    `CayleyInterval.fieldNode_deriv,
    `CayleyInterval.StopTree.ising,
    `CayleyInterval.overlap_bound,
    `CayleyInterval.start_six,
    `CayleyInterval.overlap_six,
    `CayleyInterval.walkRho_bounds,
    `CayleyInterval.walkGreen_bounds,
    `CayleyInterval.tilt_length_bound,
    `CayleyInterval.prefactorFive_bounds,
    `CayleyInterval.weighted_returns,
    `CayleyInterval.estimate_eight_upper,
    `CayleyInterval.walkConvolution_nonneg,
    `CayleyInterval.walkConvolution_sum,
    `CayleyInterval.fourWalks_series,
    `CayleyInterval.coupling_bound,
    `CayleyInterval.estimate_eight_from_walk_counts,
    `CayleyInterval.cycle_overlap_bound,
    `CayleyInterval.start_four,
    `CayleyInterval.overlap_four,
    `CayleyInterval.start_five,
    `CayleyInterval.overlap_five,
    `CayleyInterval.lamp_overlap,
    `CayleyInterval.target_gap,
    `CayleyInterval.crossing,
    `CayleyInterval.crossing_at_K,
    `CayleyInterval.rational_crossing,
    `CayleyInterval.least_degree,
    `CayleyInterval.radial_gap,
    `CayleyInterval.walkRho_equation,
    `CayleyInterval.walkGreen_equations,
    `CayleyInterval.walkGreen_bounded,
    `CayleyInterval.green_of_radial,
    `CayleyInterval.Magnetic.direction,
    `CayleyInterval.Magnetic.signs,
    `CayleyInterval.Magnetic.expand,
    `CayleyInterval.Magnetic.reach,
    `CayleyInterval.Cover.DoubleTower.weighted,
    `CayleyInterval.Cover.DoubleTower.fibre,
    `CayleyInterval.Cover.DoubleTower.gain,
    `CayleyInterval.Cover.BallApprox.converges,
    `CayleyInterval.Cover.FiniteWitness.gain,
    `CayleyInterval.Cover.exhaust_gain,
    `CayleyInterval.Cover.BallTail.exhaust,
    `CayleyInterval.Cover.BallTail.lifts,
    `CayleyInterval.Cover.exhaust_gain_of_balls]
  for target in targets do
    unless decls.contains target do
      throw (IO.userError s!"missing target {target}")
  let after ← before.replay decls
  for (name,_) in decls do
    unless after.contains name do
      throw (IO.userError s!"missing declaration {name}")
  IO.println s!"Kernel replay passed for {files} modules and {decls.size} safe declarations."
  for target in targets do
    IO.println s!"Checked target {target}"
