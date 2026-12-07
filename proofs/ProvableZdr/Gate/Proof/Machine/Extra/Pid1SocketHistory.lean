import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketClose
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketCreate
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketExec
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketExit
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketOpen
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketPipe
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketProcess
import ProvableZdr.Gate.Proof.Machine.Invariant

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

namespace Pid1SocketFiles

private theorem native {h s w tid answers r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (prior : Holds s.external) (files : usableFiles s.external)
    (sole : ∀ c : KernelData.PendingSyscall s.external pid1, Engine.syscallNumber c.entry.context = 3 → SoleAtClose s c)
    (c : KernelData.PendingSyscall s.external tid)
    (ran : Syscalls.execute s.external (Engine.syscallNumber c.entry.context) (Engine.syscallArguments c.entry.context)
      answers (Engine.cpuInfo P) = .ok r) : Holds r.kernel := by
  let n := (Engine.syscallNumber c.entry.context).toNat
  have casesN : ∀ j ∈ childReplyNumbers,
      (j ∈ KernelFrame.descriptorMemoryCalls ∨ j ∈ [0,1,19,20] ∨ j ∈ [8,9,42,61,62,230]) ∨
      j = 2 ∨ j = 3 ∨ j = 33 ∨ j = 41 ∨ j = 57 ∨ j = 59 ∨ j = 158 ∨ j = 231 ∨ j = 293 := by decide
  rcases casesN n (KernelFrame.pending_census mi c) with ordinaryN | op | cl | du | sk | fk | ex | ar | gr | pp
  · exact ordinary inv mi prior c ordinaryN ran
  · exact open_call prior mi ((show Engine.syscallNumber c.entry.context = 2 from BitVec.eq_of_toNat_eq op) ▸ ran)
  · have nr : Engine.syscallNumber c.entry.context = 3 := BitVec.eq_of_toNat_eq cl
    exact close prior mi files c (by rintro rfl; exact sole c nr) (nr ▸ ran)
  · exact dup prior mi c (BitVec.eq_of_toNat_eq du) ran
  · have nr : Engine.syscallNumber c.entry.context = 41 := BitVec.eq_of_toNat_eq sk
    exact socket mi prior c nr (nr ▸ ran)
  · exact fork prior mi c (BitVec.eq_of_toNat_eq fk) ran
  · exact exec prior mi c (BitVec.eq_of_toNat_eq ex) ran
  · exact arch prior mi c (BitVec.eq_of_toNat_eq ar) ran
  · exact group prior mi c (BitVec.eq_of_toNat_eq gr) ran
  · exact pipe prior mi.pid1.noKvm ((show Engine.syscallNumber c.entry.context = 293 from BitVec.eq_of_toNat_eq pp) ▸ ran)

theorem step {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (target : MachineInv u) (prior : Holds s.external)
    (sole : ∀ c : KernelData.PendingSyscall s.external pid1, Engine.syscallNumber c.entry.context = 3 → SoleAtClose s c)
    (edge : Engine.step P s d = .next u es) : Holds u.external := by
  apply step_of_reply prior src.machine target edge
  rintro answers rfl
  cases KernelFrame.reply src.machine edge with
  | exit r cur row ph raw done_ frame _ _ _ _ noRestore =>
    exact completed (exit prior src.machine cur row ph raw)
      (frame.ready (Files.DeliveryReady.of_process src.machine.pid1.pid1Process src.machine.defaultActions)) noRestore.1 done_
  | start _ row ph => exact (src.extra.prefixRest.noStarting _ _ _ _ row ph).elim
  | syscall c r _ raw done_ _ _ ready noRestore =>
    exact completed (native inv src.machine prior src.extra.stop.files sole c raw) ready noRestore done_

/-- Restrict the cursor and the source-facts archive together at each earlier edge. -/
theorem history {R : List Edge → KernelState → Prop} {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (atBoot : ∀ {b s}, sBoot installed gateElf b = some s → R [] s)
    (atStep : ∀ {pre s d u es p v}, Invariant installed pre s p → SourceFacts pre s →
      Invariant installed (pre ++ [⟨s,d,u,es⟩]) u v → MachineInv u → R pre s →
      Engine.step P s d = .next u es → R (pre ++ [⟨s,d,u,es⟩]) u) : R h s := by
  suffices every : ∀ {hist state}, Reached installed hist state →
      ∀ {v}, Invariant installed hist state v → SourceFacts hist state → R hist state from
    every inv.reached inv src
  intro hist state reach
  induction reach with
  | boot _ loaded => exact fun _ _ => atBoot loaded
  | @snoc h s d u es _ accepted ih =>
    intro v next dst
    let edge : Edge := ⟨s,d,u,es⟩
    obtain ⟨p,prior⟩ := next.prefix h.length edge (by simp [edge])
    have before : Invariant installed h s p := by simpa [edge] using prior
    have held := (dst.past (pre := h) (x := edge) (tail := []) rfl).1
    have source : SourceFacts h s := ⟨held.1,held.2, fun {pre x tail} split =>
      dst.past (pre := pre) (x := x) (tail := tail ++ [edge]) (by simp [split,List.append_assoc,edge])⟩
    exact atStep before source next dst.machine (ih before source) accepted

end Pid1SocketFiles

end ProvableZdr.Gate.Proof.Extra.KernelStop
