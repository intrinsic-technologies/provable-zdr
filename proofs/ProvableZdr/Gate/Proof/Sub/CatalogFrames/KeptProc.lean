import ProvableZdr.Gate.Proof.Sub.CatalogFrames.Kept

/-! # Census rows of the process, time and signal family that keep every table

Rows 117 and 119 (`setresuid`, `setresgid`), 158 (`arch_prctl`), 218 (`set_tid_address`),
228 (`clock_gettime`) and 318 (`getrandom`) have
footprint `.kept`. Their handlers change task and process state, store to user memory and grow
stacks, so each keeps `Kept .kept`, by a walk; stack growth keeps the seal's `unshared` part through
`Kept.growAt`. Row 34 (`pause`) is `Quiet.handlerFrame_pause`; 230 and 302 are in `KeptSlow`. -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000


/-! `Setresid.execute` (lean-x86) reads ahead (`peekError?`), requires recorded
facts (`Recorded.require`) and reads an optional error; walk each once so the handler's walk stays
within budget. -/

set_option maxHeartbeats 1000000 in
theorem kept_peekError : Walk.Act (Kept .kept) peekError? :=
  Walk.Act.of_from fun _ => by unfold peekError? peekAnswer?; repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act kept_peekError)

set_option maxHeartbeats 1000000 in
theorem kept_require {α : Type} (r : Recorded α) (fact : MissingFact) :
    Walk.Act (Kept .kept) (r.require fact) :=
  Walk.Act.of_from fun _ => by unfold Recorded.require Syscalls.liftRequire; repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (kept_require _ _))

set_option maxHeartbeats 1000000 in
theorem kept_readErrorAnswer (es : List Errno) : Walk.Act (Kept .kept) (readErrorAnswer? es) :=
  Walk.Act.of_from fun _ => by unfold readErrorAnswer?; repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (kept_readErrorAnswer _))

set_option maxHeartbeats 1000000 in
theorem kept_credentials (f : Task → Credentials) :
    Walk.Act (Kept .kept) (modifyCurrentTask fun t => { t with credentials := f t }) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (kept_credentials _))

set_option maxHeartbeats 4000000 in
theorem kept_setresid k r : Walk.Act (Kept .kept) (Setresid.execute k r) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 4000000 in
theorem kept_archPrctl o a : Walk.Act (Kept .kept) (ArchPrctl.execute o a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 4000000 in
theorem kept_setTidAddress t : Walk.Act (Kept .kept) (SetTidAddress.execute t) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 4000000 in
theorem kept_clockGettime a : Walk.Act (Kept .kept) (Time.ClockGettime.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 4000000 in
theorem kept_getrandom a : Walk.Act (Kept .kept) (Getrandom.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

/-! ## The rows -/

theorem frame_117 : HandlerFrame 117 (Handler.returning fun raw => Setresid.execute .user raw) :=
  handlerFrame_of_kept fun _ => act_returning (kept_setresid _ _)

theorem frame_119 : HandlerFrame 119 (Handler.returning fun raw => Setresid.execute .group raw) :=
  handlerFrame_of_kept fun _ => act_returning (kept_setresid _ _)

theorem frame_158 : HandlerFrame 158 (Handler.returning fun raw =>
    growingStacks (ArchPrctl.execute (raw.arg1.setWidth 32) raw.arg2)) :=
  handlerFrame_of_kept fun _ => act_returning (kept_growing (kept_archPrctl _ _))

theorem frame_218 : HandlerFrame 218 (Handler.returning fun raw => SetTidAddress.execute raw.arg1) :=
  handlerFrame_of_kept fun _ => act_returning (kept_setTidAddress _)

theorem frame_228 : HandlerFrame 228 (Handler.returning fun raw =>
    growingStacks (Time.ClockGettime.execute (Time.ClockGettime.Arguments.decode raw))) :=
  handlerFrame_of_kept fun _ => act_returning (kept_growing (kept_clockGettime _))

theorem frame_318 : HandlerFrame 318 (Handler.returning fun raw =>
    growingStacks (Getrandom.execute (Getrandom.Arguments.decode raw))) :=
  handlerFrame_of_kept fun _ => act_returning (kept_growing (kept_getrandom _))

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
