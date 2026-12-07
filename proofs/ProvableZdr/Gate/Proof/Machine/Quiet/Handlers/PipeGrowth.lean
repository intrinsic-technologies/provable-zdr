import ProvableZdr.Gate.Proof.Machine.CallPolicy

/-! # PipeGrowth (a): the statement

A byte enters a pipe's queue only through a completed `write` (nr 1) or `writev` (nr 20) on a
description of that pipe. For a one-byte `write` the edge also records that the write returned 1,
in the form each kind of edge can give:

* on a reply edge, the handler run by the dispatch on the source kernel returns 1
  (`HandlerReturnsOne`, the form of `WriteReturnsOne`); the recorded RAX may differ
  when the completion enters a signal handler;
* on a resume edge, a blocked write whose wait is the one-byte scalar `.pipeWrite file buf 1 0`
  completes parked with RAX 1, which `Edge.call` reads. The wait's form is a premise: without a
  history invariant the entry's `arg3` says nothing about the wait's remaining count. For the
  gate child it is `ChildTrack.BlockedAt`.

This is `PipeGrowth` with its last clause replaced by `ReturnedOne`, and one more
premise: the edge's call, if any, is in the reply census `gateReplyNumbers`, so a reply runs one of
its 30 handlers. `pipeGrowth_of_policy` discharges the premise from `MachineInv` and
`Coverage.Pid1CallSites` (`CallPolicy.source`). -/

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- The handler of the call, run by the dispatch on the reply edge's source kernel, returns 1 in
RAX. -/
def HandlerReturnsOne (s : KernelState) (answers : List Syscalls.Answer) (c : Call) : Prop :=
  ∃ r : Syscalls.Result,
    Syscalls.execute s.external (BitVec.ofNat 64 c.nr) c.args answers (Engine.cpuInfo P) = .ok r ∧
      r.outcome = .returns 1

/-- The one-byte write recorded by edge `e` returned 1: by its handler on a reply edge, and in the
recorded result on a resume edge whose wait is the one-byte scalar pipe write. -/
def ReturnedOne (e : Edge) (c : Call) : Prop :=
  match e.decision with
  | .reply answers => HandlerReturnsOne e.before answers c
  | .resume tid _ => ∀ task entry file buffer, e.before.external.task? tid = some task →
      task.phase = .blocked entry (.pipeWrite file buffer 1 0) → c.result = some 1
  | _ => False

end ProvableZdr.Gate.Proof.Quiet.Handlers
