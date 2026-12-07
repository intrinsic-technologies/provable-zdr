import ProvableZdr.Gate.Proof.Sub.ChildExec.LimitObservation

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.LimitWords
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath
open X86

abbrev Payload (s : KernelState) (tid : Tid) (c : LimitCall) :=
  taskBytes s tid 0x447bb0 (Syscalls.Prlimit64.encode (fixedLimit (value c)))

/-- Data already installed when the child reaches a preparation instruction. -/
inductive Stage | first | second | lea | resource | call

def preparation : Nat → Option (LimitCall × Stage)
  | 0x404507 => some (.stack,.second)
  | 0x404513 => some (.stack,.lea) | 0x40451b => some (.stack,.resource) | 0x404520 => some (.stack,.call)
  | 0x40453a => some (.core,.second)
  | 0x404546 => some (.core,.lea) | 0x40454e => some (.core,.resource) | 0x404553 => some (.core,.call)
  | 0x40456d => some (.nofile,.second)
  | 0x404579 => some (.nofile,.lea) | 0x404581 => some (.nofile,.resource) | 0x404586 => some (.nofile,.call)
  | 0x40459e => some (.addressSpace,.first) | 0x4045a6 => some (.addressSpace,.second)
  | 0x4045ae => some (.addressSpace,.lea) | 0x4045b6 => some (.addressSpace,.resource)
  | 0x4045bb => some (.addressSpace,.call)
  | 0x4045d3 => some (.data,.first) | 0x4045db => some (.data,.second)
  | 0x4045e3 => some (.data,.lea) | 0x4045eb => some (.data,.resource) | 0x4045f0 => some (.data,.call)
  | _ => none

def SourceWord (r : Resume) (c : LimitCall) : Prop :=
  match c with
  | .addressSpace | .data => r.ctx.get .rax = BitVec.ofNat 64 (value c)
  | _ => True

def Ready (s : KernelState) (tid : Tid) (r : Resume) (c : LimitCall) : Stage → Prop
  | .first => SourceWord r c
  | .second => SourceWord r c ∧ taskBytes s tid (address c false).toNat (leBytes 8 (value c))
  | .lea => Payload s tid c
  | .resource => Payload s tid c ∧ r.ctx.get .rsi = 0x447bb0
  | .call => Payload s tid c ∧ r.ctx.get .rsi = 0x447bb0 ∧ r.ctx.get .rdi = c.resource

def CallerAt (s : KernelState) (tid : Tid) (c : LimitCall) (r : Resume) : Prop :=
  taskBytes s tid (r.ctx.get .rsp).toNat (leBytes 8 c.ret) ∧
    r.ctx.get ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildLimitSite
      ProvableZdr.Gate.Proof.Extra.ChildTrack.pairReg) r.pc) = 0x447bb0 ∧
    r.ctx.get ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildLimitSite
      ProvableZdr.Gate.Proof.Extra.ChildTrack.resourceReg) r.pc) = c.resource ∧
    (r.pc ∈ (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildLimitSite
      ProvableZdr.Gate.Proof.Extra.ChildTrack.pidZeroPcs) → r.ctx.get .rdi = 0)

theorem CallerAt.caller {s tid c r} (at_ : CallerAt s tid c r) (shown : taskResume? s tid = some r) :
    LimitCaller s tid c 0x447bb0 := by
  intro q saved _
  cases Option.some.inj (shown.symm.trans saved)
  exact at_

structure Row (s : KernelState) (tid : Tid) (r : Resume) : Prop where
  body : ∀ c st, preparation r.pc = some (c,st) → Ready s tid r c st
  wrapper : r.pc ∈ ChildService.limit.wrapper.pcs → ∃ c, Payload s tid c ∧ CallerAt s tid c r

def Rows (s : KernelState) (tid : Tid) : Prop := ∀ r, taskResume? s tid = some r → Row s tid r

def Off (pc : Nat) : Prop := preparation pc = none ∧ pc ∉ ChildService.limit.wrapper.pcs

theorem Row.off {s tid r} (away : Off r.pc) : Row s tid r :=
  ⟨fun c st h => by rw [away.1] at h; contradiction,fun h => (away.2 h).elim⟩

theorem Row.bodyOnly {s tid r c st} (at_ : preparation r.pc = some (c,st))
    (ready : Ready s tid r c st) : Row s tid r := by
  have away : r.pc ∉ ChildService.limit.wrapper.pcs := by
    intro hit
    have off := (by decide +kernel : ∀ a ∈ ChildService.limit.wrapper.pcs, preparation a = none) r.pc hit
    rw [off] at at_
    contradiction
  constructor
  · intro k stage hk
    cases Option.some.inj (at_.symm.trans hk)
    exact ready
  · exact fun h => (away h).elim

theorem Row.wrapperOnly {s tid c r} (at_ : r.pc ∈ ChildService.limit.wrapper.pcs)
    (bytes : Payload s tid c) (caller : CallerAt s tid c r) : Row s tid r := by
  have off : preparation r.pc = none := (by decide +kernel :
    ∀ a ∈ ChildService.limit.wrapper.pcs, preparation a = none) _ at_
  exact ⟨fun k st h => by rw [off] at h; contradiction,fun _ => ⟨c,bytes,caller⟩⟩

end ProvableZdr.Gate.Proof.Sub.ChildExec.LimitWords
