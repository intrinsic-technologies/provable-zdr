import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MallocInterior
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointIndexed

namespace ProvableZdr.Llama2c.ReadCheckpoint

open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Concrete CallLegs
open Llama2c.Main.BuildTokenizerSampler Musl.Stdio Mallocng ScratchDepth ScratchDepth.Interior Img

/-- Every physical interior prefix of the first FILE malloc either has only
    ordinary sites, or is at the original caller's wrapper before its jump. -/
theorem checkpointFileInterior {l : Launch} {entry start outer} {a : Fdopen.Context} {v t}
    (pre : (firstFileSpec (FileHeap.rule l.tid)).pre (a.heap v) v start.machine.external)
    (enter : Thread.enterFn image "malloc" v start.machine.external (OpenEntry.calledFrame true :: outer) = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (floor : 0x401100 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none) (zombies : NoExternalZombie start.machine.external) :
    NativeReturn l entry start (OpenEntry.calledFrame true :: outer) (firstFileSpec (FileHeap.rule l.tid)) (a.heap v) ∧
    ∀ {now x}, AllocatorInterior l instrs entry start (OpenEntry.calledFrame true :: outer) now x →
      (SiteFacts l now ∧ ¬publicAt l now) ∨
        ((atPrefix l now).RIP = 0x40639d ∧ WrapperEntry l entry now ∧
         ∃ u, Running x l.tid u ∧ u.fn = "malloc") := by
  have ordinary : (mallocSpec (FileHeap.rule l.tid)).pre (a.heap v) v start.machine.external :=
    ⟨pre.1,pre.2.2⟩
  have allPC : MallocReach.certificate.InteriorPC l entry start (OpenEntry.calledFrame true :: outer) := MallocReach.interiorPC _ l entry start _ _ _ _ ordinary enter ag run only floor sockets zombies
  have repeated : WrapperIdentity 0x40639d l entry start (OpenEntry.calledFrame true :: outer) := MallocReach.wrapperIdentity _ l entry start _ _ _ _ ordinary enter ag run only floor sockets zombies
  refine ⟨malloc_firstFileNativeReturn _ l entry start _ _ _ _ pre enter ag run only floor sockets zombies,?_⟩
  intro now x inside
  rcases MallocReach.classify allPC inside with ⟨u,running,fn,pc⟩ | off
  · exact .inr ⟨pc,repeated inside pc,u,running,fn⟩
  · exact .inl ⟨MallocReach.ordinarySites off,MallocReach.noPublic off⟩

end ProvableZdr.Llama2c.ReadCheckpoint
