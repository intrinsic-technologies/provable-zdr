import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.MissingReply
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReturnEvent

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.EngineProjection

theorem readvArguments {run j s jt st e} (site : ChildSyscallSite run j s jt st e)
    (nr : (Engine.syscallNumber e.context).toNat = Llama2c.SYS_readv) :
    let raw := Engine.syscallArguments e.context
    (raw.arg1.setWidth 32).toNat ∈ ([0,3,4] : List Nat) ∧ raw.arg3 = 2 := by
  have ok := site.call.args
  rw [nr] at ok
  change (Llama2c.fdIn _ [0,3,4] && _ == 2#64) = true at ok
  obtain ⟨fd, count⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨?_,beq_iff_eq.mp count⟩
  simp [Llama2c.fdIn] at fd
  rcases fd with zero | three | four <;> simp_all

private theorem allocated {sp backing} (known : PtesAllocated sp backing) :
    MappedPagesAllocated sp backing := by
  intro v m page mapping backed
  simp only [AddressSpace.mapping?,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at mapping
  obtain ⟨pte,atPte,⟨start,region⟩,_,rfl⟩ := mapping
  exact decide_eq_true (known _ _ _ atPte backed)

/-- Both sides of the iovec import use the same related address spaces. The remaining
array checks concern past-EOF access and stack growth at each of the two slots, and at each slot's
length word, which the copy checks first (lean-x86). -/
theorem readvArray {run j s jt st e} (site : ChildSyscallSite run j s jt st e) {p count}
    (jc : ∀ i < count, AccessOk j.external .read (BitVec.ofNat 64 (p.toNat + Iovec.size*i)).toNat Iovec.size)
    (sc : ∀ i < count, AccessOk s.external .read (BitVec.ofNat 64 (p.toNat + Iovec.size*i)).toNat Iovec.size)
    (jw : ∀ i < count, AccessOk j.external .read (p.toNat + Iovec.size*i + Iovec.lengthOffset) wordSize)
    (sw : ∀ i < count, AccessOk s.external .read (p.toNat + Iovec.size*i + Iovec.lengthOffset) wordSize) :
    Nonempty (IovecArrayPair j.external s.external p count) := by
  obtain ⟨a,b,rho,ja,sb,spaces⟩ := site.related.ext.pages
  have js : j.external.space? jt.space = some a := by
    simpa [KernelData.currentSpace?,KernelData.currentTask?,site.joint.current,site.joint.found] using ja
  have ss : s.external.space? st.space = some b := by
    simpa [KernelData.currentSpace?,KernelData.currentTask?,site.solo.current,site.solo.found] using sb
  obtain ⟨_,jm,sm,_⟩ := site.related.ext.extra.repair.selected jt st a b site.joint.found site.solo.found js ss
  exact ⟨⟨a,b,rho,spaces,allocated jm,allocated sm,ja,sb,jc,sc,jw,sw⟩⟩

/-- Recover the matching regular-file reader from the solo reader, the fd target comparison
and the common open-file flags. -/
theorem readvReaders {run loaded j s jt st e} (site : ChildSyscallSiteSrc run loaded j s jt st e)
    (nr : (Engine.syscallNumber e.context).toNat = Llama2c.SYS_readv)
    {sf inode} (hit : descriptorFile? s run.tid ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat = some sf)
    (regular : sf.target = .file inode) (readable : sf.Readable) :
    (∃ jl : VectorReadDescriptor j.external (Engine.syscallArguments e.context), jl.file = inode) ∧
      (∃ sl : VectorReadDescriptor s.external (Engine.syscallArguments e.context), sl.file = inode) := by
  let fd := ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat
  have used := (readvArguments site.toChildSyscallSite nr).1
  have subset : ∀ n ∈ ([0,3,4] : List Nat), n ∈ ([0,1,2,3,4] : List Nat) := by decide
  have range := subset fd used
  have target := site.targets fd range
  rw [show descriptorFile? s run.tid fd = some sf from hit,Option.map_some,regular] at target
  obtain ⟨jf,jhit,jfile⟩ := Option.map_eq_some_iff.mp target
  simp only [descriptorFile?,site.solo.found,site.joint.found,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff] at jhit hit
  obtain ⟨jtbl,ja,je,jd,jfAt⟩ := jhit
  obtain ⟨stbl,sa,se,sd,sfAt⟩ := hit
  have flags := (site.files.agree site.joint.found site.solo.found ja sa jd sd jfAt sfAt).2
  have jr : jf.Readable := by
    simpa only [OpenFile.Readable,OpenFile.hasFlag,flags] using readable
  obtain ⟨jspace,sspace,_,js,ss,_⟩ := site.related.ext.pages
  exact ⟨⟨⟨jtbl,jspace,⟨fd,je,jf,jd,jfAt⟩,inode,by simpa [KernelData.currentFileTable?,
    KernelData.currentTask?,site.joint.current,site.joint.found] using ja,js,rfl,jfile,jr⟩,rfl⟩,
    ⟨⟨stbl,sspace,⟨fd,se,sf,sd,sfAt⟩,inode,by simpa [KernelData.currentFileTable?,
    KernelData.currentTask?,site.solo.current,site.solo.found] using sa,ss,rfl,regular,readable⟩,rfl⟩⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
