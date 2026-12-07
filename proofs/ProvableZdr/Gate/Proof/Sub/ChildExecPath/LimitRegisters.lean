import Init.Data.Range.Lemmas
import Init.Data.Vector.Lemmas
import Lean.Util.ReplaceExpr
import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall
import ProvableZdr.Gate.Contracts.Socket.Keeps.LowCommon
import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecCwd
import ProvableZdr.Gate.Proof.Machine.Extra.ChildLimitSite
import ProvableZdr.Gate.Proof.Machine.ProcessSeek

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Extra Extra.ChildTrack

/-- The LEA puts the pair address in RSI, and the wrapper copies it to RDX. -/
def limitSourcePcs : List Nat := [0x40451b,0x404520,0x40454e,0x404553,0x404581,0x404586,
  0x4045b6,0x4045bb,0x4045eb,0x4045f0,0x400120]
def limitPairPcs : List Nat := [0x400123,0x400126,0x400128,0x40012b,0x40012e,0x400131,0x400136]

structure LimitRegRow (r : Extra.Resume) : Prop where
  source : r.pc ∈ limitSourcePcs → r.ctx.get .rsi = 0x447bb0
  pair : r.pc ∈ limitPairPcs ∨ (r.pending = true ∧ r.pc = 0x400138) → r.ctx.get .rdx = 0x447bb0
  output : r.pc ∈ limitOutputPcs ∨ (r.pending = true ∧ r.pc = 0x400138) → r.ctx.get .r10 = 0

def LimitRegs (s : KernelState) (tid : Tid) : Prop :=
  ∀ r, taskResume? s tid = some r → LimitRegRow r

abbrev limitInactive (pc : Nat) := pc ∉ limitSourcePcs ∧ pc ∉ limitPairPcs ∧ pc ∉ limitOutputPcs

theorem LimitRegRow.inactive {r : Extra.Resume} (normal : r.pending = false) (off : limitInactive r.pc) :
    LimitRegRow r :=
  ⟨fun h => (off.1 h).elim,fun h => h.elim (fun hit => (off.2.1 hit).elim) (fun bad => by simp [normal] at bad),
    fun h => h.elim (fun hit => (off.2.2 hit).elim) (fun bad => by simp [normal] at bad)⟩

theorem LimitRegs.of_live {s tid} (row : LimitRegRow (Extra.ChildTrack.live s))
    (owner : KernelData.UserExecution s.external tid) : LimitRegs s tid := by
  intro r shown
  cases Option.some.inj ((resume_live owner).symm.trans shown)
  exact row

theorem LimitRegs.born {pre f tid p} (birth : Birth pre f tid p) (fork : PendingForkAt f.before) :
    LimitRegs f.after tid := by
  obtain ⟨call,_,nr,t,found,parked⟩ := birth.2.2.2.1
  obtain ⟨_,before,phase⟩ := pendingSyscall_lookup call
  have pc := (fork _ _ before phase nr).2.1
  intro r shown
  simp only [taskResume?,found,Option.bind_eq_bind,Option.bind_some,parked] at shown
  cases Option.some.inj shown
  apply LimitRegRow.inactive rfl
  change limitInactive call.entry.returnPoint.rip.toNat
  rw [pc]; decide +kernel

theorem LimitRegRow.body {s u : KernelState} {addr site} (found : postBody? addr = some site)
    (old : LimitRegRow (Extra.ChildTrack.live s)) (i : StepInputs) (pc : s.RIP.toNat = addr)
    (sp : s.regValue .rsp = 0x4479d0) (ip : u.RIP = site.row.pc + BitVec.ofNat 64 site.row.bytes.length)
    (eff : (site.row.effect (attemptState s i.bits)).Holds s u) : LimitRegRow (Extra.ChildTrack.live u) := by
  have next := congrArg BitVec.toNat ip
  have source (use : (site.row.pc + BitVec.ofNat 64 site.row.bytes.length).toNat ∈ limitSourcePcs) :
      u.regValue .rsi = s.regValue .rsp + 0x1e0 ∨
        (addr ∈ limitSourcePcs ∧ u.regValue .rsi = s.regValue .rsi) := by
    unfold postBody? at found
    split at found <;> cases found <;> first
      | exact absurd use (by decide +kernel)
      | exact .inl eff.writes
      | exact .inr ⟨by decide +kernel,eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl⟩
  have away : (site.row.pc + BitVec.ofNat 64 site.row.bytes.length).toNat ∉ limitPairPcs ∧
      (site.row.pc + BitVec.ofNat 64 site.row.bytes.length).toNat ∉ limitOutputPcs := by
    unfold postBody? at found
    split at found <;> cases found <;> decide +kernel
  refine ⟨?_,fun h => h.elim (fun hit => (away.1 (next ▸ hit)).elim) (fun bad => nomatch bad.1),
    fun h => h.elim (fun hit => (away.2 (next ▸ hit)).elim) (fun bad => nomatch bad.1)⟩
  intro hit
  rcases source (next ▸ hit) with lea | ⟨use,keep⟩
  · rw [sp] at lea; exact lea
  · exact keep.trans (old.source (by change s.RIP.toNat ∈ _; simpa only [pc] using use))

theorem LimitRegRow.line {s u : KernelState} {tid addr site} (found : wrapperLine? addr = some site)
    (old : LimitRegs s tid) (ref : KernelData.UserExecution s.external tid) (pc : s.RIP.toNat = addr)
    (same : u.external = s.external) (rip : u.RIP = site.next) (i : StepInputs)
    (eff : (site.row.effect (attemptState s i.bits)).Holds s u) : LimitRegRow (Extra.ChildTrack.live u) := by
  let before := old _ (resume_live ref)
  have out : LimitOutput u tid :=
    (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildLimitArgs ProvableZdr.Gate.Proof.Extra.ChildTrack.limit_line)
      found (fun r shown => (old r shown).output) ref pc same rip i eff
  have off : site.next.toNat ∉ limitSourcePcs := by
    unfold wrapperLine? at found
    split at found <;> cases found <;> decide +kernel
  refine ⟨fun h => (off (congrArg BitVec.toNat rip ▸ h)).elim,?_,out _ (live_frame ref same)⟩
  rintro (hit | bad)
  · change u.RIP.toNat ∈ limitPairPcs at hit
    rw [rip] at hit
    have pair : (addr ∈ limitSourcePcs ∧ u.regValue .rdx = s.regValue .rsi) ∨
        (addr ∈ limitPairPcs ∧ u.regValue .rdx = s.regValue .rdx) := by
      unfold wrapperLine? at found
      split at found <;> cases found <;> first
        | exact absurd hit (by decide +kernel)
        | exact .inl ⟨by decide +kernel,eff.writes⟩
        | exact .inr ⟨by decide +kernel,eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl⟩
    rcases pair with ⟨was,keep⟩ | ⟨was,keep⟩
    · exact keep.trans (before.source (by change s.RIP.toNat ∈ _; simpa only [pc] using was))
    · exact keep.trans (before.pair (.inl (by change s.RIP.toNat ∈ _; simpa only [pc] using was)))
  · cases bad.1

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
