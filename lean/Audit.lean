import FQHEResearch
import Lean.Util.CollectAxioms

/-!
Run from lean/ with `lake env lean Audit.lean` after `lake build`.
Resolve the public exports, then walk the proof dependencies of every imported
project theorem, including private lemmas. Share the visited set across roots.
-/

open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let entries : Array Name := #[
    ``FQHEResearch.Results.A01.physical_projected_polynomial,
    ``FQHEResearch.Results.A01.physical_projection_scalar_ne,
    ``FQHEResearch.Results.A01.nativeResidual_spec,
    ``FQHEResearch.Results.A01.actual_any_target_root_ne,
    ``FQHEResearch.Results.A01.hatState_flux,
    ``FQHEResearch.Results.A01.hatState_parity,
    ``FQHEResearch.Results.A01.nativeFour_ne,
    ``FQHEResearch.Results.A01.nativeFour_mem,
    ``FQHEResearch.Results.A01.original_Eq31,
    ``FQHEResearch.Results.A01.originalH_lower_flux,
    ``FQHEResearch.Results.A01.original_Eq31_four,
    ``FQHEResearch.Results.A01.originalH_four_lower_flux,
    ``FQHEResearch.Results.A02.original_W_eq_Z,
    ``FQHEResearch.Results.A02.original_Eq13,
    ``FQHEResearch.Results.A02.original_zero_modes_singlet,
    ``FQHEResearch.Results.A02.original_all_higher_channels_empty,
    ``FQHEResearch.Results.A02.W4_finrank,
    ``FQHEResearch.Results.A02.original_four_Eq13,
    ``FQHEResearch.Results.A02.four_physical_singlet,
    ``FQHEResearch.Results.A02.original_four_all_higher_empty,
    ``FQHEResearch.Results.A03.V_eq_original,
    ``FQHEResearch.Results.A03.original_Eq4_equiv,
    ``FQHEResearch.Results.A03.original_Eq4_eval,
    ``FQHEResearch.Results.A03.original_target_measure_zero,
    ``FQHEResearch.Results.A03.original_Eq30,
    ``FQHEResearch.Results.A03.original_physical_rank,
    ``FQHEResearch.Results.A04.MDP_independent,
    ``FQHEResearch.Results.A04.actual_physical_general_A04,
    ``FQHEResearch.Results.A04.paper_eq7_exponentsP,
    ``FQHEResearch.Results.A04.paper_eq7_flux_boundP,
    ``FQHEResearch.Results.A04.actual_target_tensor_A04P,
    ``FQHEResearch.Results.B01.chargedB01PowerShellCapacity,
    ``FQHEResearch.Results.B01.chargedPowerActualProjection_scaled,
    ``FQHEResearch.Results.B01.chargedPowerActualProjection_injective,
    ``FQHEResearch.Results.B01.chargedPowerActualLinear_eq,
    ``FQHEResearch.Results.B01.chargedPowerActualLinear_finrank,
    ``FQHEResearch.Results.B01.chargedPowerActualProjection_bosonic,
    ``FQHEResearch.Results.B01.chargedPowerActualProjection_fermionic]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  let mut audited : CollectAxioms.State := {}
  let mut theorems := 0
  for (nm, info) in env.constants do
    let isLocal := if let some ix := env.getModuleIdxFor? nm then
        (`FQHEResearch).isPrefixOf env.header.moduleNames[ix.toNat]!
      else false
    if isLocal then
      if let .axiomInfo _ := info then
        unless nm.isInternal do throwError m!"Local axiom {nm}"
      let isTheorem := match info with
        | .thmInfo _ => true
        | _ => false
      if isTheorem then theorems := theorems + 1
      let listed := entries.contains nm
      if listed then seen := seen.insert nm
      if listed || isTheorem then
        let (_, next) := ((CollectAxioms.collect nm).run env).run audited
        for ax in next.axioms do
          unless allowed.contains ax do throwError m!"Unexpected axiom {ax} in {nm}"
          axioms := axioms.insert ax
        audited := { next with axioms := #[] }
  for nm in entries do
    unless seen.contains nm do throwError m!"Missing project declaration {nm}"
  unless seen.size == entries.size && entries.size > 0 do
    throwError "Duplicate or empty coverage list"
  logInfo m!"Checked {seen.size} entries and {theorems} project theorems. Axioms: {axioms.toList}"
