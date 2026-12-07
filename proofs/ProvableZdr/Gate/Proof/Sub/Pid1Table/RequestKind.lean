import ProvableZdr.Gate.Proof.Sub.Pid1Table.PrevInstruction
import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86 X86Proofs
open Census Census.Prov CallSetup Sub.Kept Sub.Pid1FdSources

private theorem r12_kept {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (j : BitVec 64) (mem : j.toNat ∈ [0x400e7a,0x400e7d,0x400e80,0x400e89,0x400e90])
    (ip : s.RIP = j) (run : Engine.step P s (.run i) = .next u es) : u.regValue .r12 = s.regValue .r12 := by
  have yes : ∀ k ∈ [0x400e7a,0x400e7d,0x400e80,0x400e89,0x400e90],
      (regsAt k).any (fun l => decide (.r12 ∉ l)) = true := by decide +kernel
  exact reg_kept (yes _ mem) inv on (congrArg BitVec.toNat ip) run

private theorem cap_reg {s u : KernelState} (cap : ThreadContext.capture s = ThreadContext.capture u)
    (r : X86.Syntax.Reg) : s.regValue r = u.regValue r := congrArg (fun c : ThreadContext => c.get r) cap

/-- The dynamic REQ/END caller passes the kind checked by the branch. In
particular it cannot impersonate the WEIGHTS caller at the phase dispatcher. -/
theorem request_kind_ne_three {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x400e97) : (s.regValue .r12).setWidth 32 ≠ 3 := by
  obtain ⟨_,e90,_,_,_,_,inv90,src90,_,on90,pc90,run90,cap90,_,_⟩ :=
    prev_instruction (q := 0x400e90) inv src on pc
      (by decide +kernel) (by decide) (by decide) (by decide)
  obtain ⟨_,e89,_,_,_,_,inv89,src89,_,on89,pc89,run89,cap89,_,_⟩ :=
    prev_instruction (q := 0x400e89) inv90 src90 on90 pc90
      (by decide +kernel) (by decide) (by decide) (by decide)
  obtain ⟨_,e83,_,_,_,_,inv83,src83,_,on83,pc83,run83,cap83,_,_⟩ :=
    prev_instruction (q := 0x400e83) inv89 src89 on89 pc89
      (by decide +kernel) (by decide) (by decide) (by decide)
  obtain ⟨_,e80,_,_,_,_,inv80,src80,_,on80,pc80,run80,cap80,_,_⟩ :=
    prev_instruction (q := 0x400e80) inv83 src83 on83 pc83
      (by decide +kernel) (by decide) (by decide) (by decide)
  obtain ⟨_,e7d,_,_,_,_,inv7d,src7d,_,on7d,pc7d,run7d,cap7d,_,_⟩ :=
    prev_instruction (q := 0x400e7d) inv80 src80 on80 pc80
      (by decide +kernel) (by decide) (by decide) (by decide)
  obtain ⟨_,e7a,_,_,_,_,inv7a,src7a,_,on7a,pc7a,run7a,cap7a,_,_⟩ :=
    prev_instruction (q := 0x400e7a) inv7d src7d on7d pc7d
      (by decide +kernel) (by decide) (by decide) (by decide)
  have fall : e83.after.RIP = 0x400e89 := (congrArg ThreadContext.RIP cap83).symm.trans pc89
  obtain ⟨zf,k83⟩ := (privconst% ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
    ProvableZdr.Gate.Proof.Receive.step_400e83_fallthrough) inv83.endpoint.refined.machine on83 pc83 run83 fall
  have k12 : s.regValue .r12 = e7a.before.regValue .r12 := by
    rw [cap_reg cap90, r12_kept inv90 on90 _ (by decide) pc90 run90,
        cap_reg cap89, r12_kept inv89 on89 _ (by decide) pc89 run89,
        cap_reg cap83,k83,cap_reg cap80,r12_kept inv80 on80 _ (by decide) pc80 run80,
        cap_reg cap7d,r12_kept inv7d on7d _ (by decide) pc7d run7d,
        cap_reg cap7a,r12_kept inv7a on7a _ (by decide) pc7a run7a]
  have flags : e83.before.RFLAGS = e80.after.RFLAGS := congrArg ThreadContext.RFLAGS cap80
  have tested := (Receive.ReqEndRows.row400e80.step inv80.endpoint.refined.machine on80 pc80 run80).1.flags.2.2.2.1
  have ored := (Receive.ReqEndRows.row400e7d.step inv7d.endpoint.refined.machine on7d pc7d run7d).1.writes
  have loaded := (Receive.ReqEndRows.row400e7a.step inv7a.endpoint.refined.machine on7a pc7a run7a).1.writes
  change e7d.after.regValue .rax = (((e7d.before.regValue .rax).setWidth 32) ||| (4 : BitVec 32)).setWidth 64 at ored
  change e7a.after.regValue .rax = ((e7a.before.regValue .r12).setWidth 32).setWidth 64 at loaded
  rw [flags,tested] at zf
  change (((e80.before.regValue .rax).setWidth 32 - 6) == 0) = true at zf
  rw [cap_reg cap7d,ored,cap_reg cap7a,loaded] at zf
  intro three
  rw [k12] at three
  rw [three] at zf
  contradiction

end ProvableZdr.Gate.Proof.Sub.Pid1Table
