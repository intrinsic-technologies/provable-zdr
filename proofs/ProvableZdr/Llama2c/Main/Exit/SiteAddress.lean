import ProvableZdr.Llama2c.Main.Startup.InstructionFetch
import ProvableZdr.Llama2c.Main.Exit.SiteTrace

namespace ProvableZdr.Llama2c.Main.Exit

open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.CallLegs

/-- The allocator entry words do not occur in any shutdown span. The libc
    exit entry only occurs before the very first native instruction. -/
def outsideSites (p : BitVec 64) : Bool :=
  p != 0x40639d && p != 0x406040 && p != 0x401040

theorem outsideSites_spec {pc : BitVec 64} (yes : outsideSites pc = true) :
    pc ≠ 0x40639d ∧ pc ≠ 0x406040 ∧ pc ≠ 0x401040 := by
  simpa [outsideSites,and_assoc] using yes

/-- Snapshot of libc exit's words for the selected task. Scheduling that
    task again or expiring a timer preserves its physical memory view. -/
def EntryWords (m : KernelData) : Prop :=
  ∀ tid, m.current = some tid → ExitReads m ∧
    memLoad m 0x4180a8 32 = BitVec.ofNat 32 tid.val ∧ ∃ sp, m.currentSpace? = some sp

theorem EntryWords.atCut {l s} (here : Here Concrete.carry l .exit s) : EntryWords s.external := by
  obtain ⟨ds,H,_,rfl,cut⟩ := here.2.1
  intro tid cur
  cases Option.some.inj (here.1.1.current.symm.trans cur)
  obtain ⟨sp,hit,_⟩ := cut.kernel.space
  exact ⟨cut.shutdown,cut.tid (by decide),sp,hit⟩

theorem EntryWords.expired {m : KernelData} (words : EntryWords m) (f st dl tm) :
    EntryWords (expiredKernel m f st dl tm) := by
  intro tid cur
  obtain ⟨reads,tidWord,sp,hit⟩ := words tid cur
  exact ⟨⟨reads.fini,reads.weak,reads.lock,reads.tid,reads.flag⟩,tidWord,sp,hit⟩

/-- For every reached user instruction either its PC is outside all three
    observations, or it is the initial exit instruction in the watched store. -/
def SiteAddress (m : KernelData) (pc : BitVec 64) : Prop :=
  outsideSites pc = true ∨ pc = 0x401040 ∧ EntryWords m

theorem SiteAddress.expired {m pc} (info : SiteAddress m pc) (f st dl tm) :
    SiteAddress (expiredKernel m f st dl tm) pc :=
  info.imp_right fun ⟨eq,start⟩ => ⟨eq,start.expired f st dl tm⟩

theorem SiteState.running {l : Launch} {x : State image} {u pc}
    (ag : Agrees instrs.lifting x) (run : Running x l.tid u) (at_ : Thread.pc image u = some pc)
    (info : SiteAddress u.cursor.store pc) : SiteState l x.machine := by
  have rip := Option.some.inj ((Startup.Instruction.fetch ag run).1.symm.trans at_)
  rcases info with outside | ⟨rfl,words⟩
  · exact SiteState.ofPC pc rip (outsideSites_spec outside)
  · obtain ⟨task,found,phase⟩ := run.user
    have store := ((ag.tasks l.tid _ run.position).user found phase).2.2.2.2.2
    rw [store] at words
    exact ⟨fun h => (by decide : (0x401040 : BitVec 64) ≠ 0x40639d) (rip.symm.trans h.rip),
      fun h => (by decide : (0x401040 : BitVec 64) ≠ 0x406040) (rip.symm.trans h.rip),
      fun h => words l.tid h.current⟩

end ProvableZdr.Llama2c.Main.Exit
