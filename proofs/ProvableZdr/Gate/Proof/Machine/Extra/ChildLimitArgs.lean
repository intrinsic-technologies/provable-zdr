import ProvableZdr.Gate.Proof.Machine.Extra.ChildServiceRun

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs Census

def limitOutputPcs : List Nat := [0x40012b,0x40012e,0x400131,0x400136]

/-- The release passes no old-limit output buffer. R10 is cleared by the
wrapper and retained in the pending entry for each of the five prlimit calls. -/
def LimitOutput (s : KernelState) (tid : Tid) : Prop :=
  ∀ r, taskResume? s tid = some r →
    (r.pc ∈ limitOutputPcs ∨ (r.pending = true ∧ r.pc = 0x400138)) → r.ctx.get .r10 = 0

private theorem after_clear {addr site} (found : wrapperLine? addr = some site) (other : addr ≠ 0x400128)
    (active : site.next.toNat ∈ limitOutputPcs) :
    addr ∈ limitOutputPcs ∧ Component.reg 10 ∉ (site.row.effect default).components := by
  unfold wrapperLine? at found
  split at found <;> cases found <;> first
    | contradiction
    | decide +kernel
    | exact absurd active (by decide +kernel)

private theorem limit_line {s u : KernelState} {tid addr site}
    (found : wrapperLine? addr = some site) (old : LimitOutput s tid) (ref : KernelData.UserExecution s.external tid)
    (pc : s.RIP.toNat = addr) (same : u.external = s.external) (rip : u.RIP = site.next)
    (i : StepInputs) (eff : (site.row.effect (attemptState s i.bits)).Holds s u) : LimitOutput u tid := by
  intro r hr loc
  cases Option.some.inj ((live_frame ref same).symm.trans hr)
  rcases loc with atPc | ⟨bad,_⟩
  · change u.regValue .r10 = 0
    change u.RIP.toNat ∈ limitOutputPcs at atPc
    rw [rip] at atPc
    by_cases clear : addr = 0x400128
    · clear pc
      subst addr
      cases found
      have write := eff.writes
      change u.regValue .r10 = (((s.regValue .r10).setWidth 32 ^^^ (s.regValue .r10).setWidth 32).setWidth 64) at write
      simpa using write
    · obtain ⟨source,untouched⟩ := after_clear found clear atPc
      have reg : u.regValue .r10 = s.regValue .r10 :=
        eff.agrees.agree (.reg 10) (by rw [site.fixed]; exact untouched) rfl
      exact reg.trans (old _ (resume_live ref) (.inl (by change s.RIP.toNat ∈ _; simpa only [pc] using source)))
  · cases bad

end ProvableZdr.Gate.Proof.Extra.ChildTrack
