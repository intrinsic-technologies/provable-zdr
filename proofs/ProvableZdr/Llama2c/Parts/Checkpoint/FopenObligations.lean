import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
import ProvableZdr.Llama2c.Parts.Checkpoint.FopenObligations.FopenReplies
import ProvableZdr.Llama2c.Parts.Checkpoint.FopenObligations.FopenInterior
import ProvableZdr.Llama2c.Launch.Foreign.Segments

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Llama2c.Musl.Stdio.FopenFcloseHandoff
open ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
open ProvableZdr.Llama2c.ReadCheckpoint.FopenFclose.Closures
open ProvableZdr.Llama2c.Parts.Checkpoint.FopenObligations.FopenReplies
open ProvableZdr.Llama2c.Parts.Checkpoint.FopenObligations.FopenInterior

private theorem fopenEntrySp {l : Launch} {x : VM.State image} {v : Regs}
    {outer : List (Frame KernelData)} {t : Thread KernelData}
    (enter : Thread.enterFn image "fopen" v x.machine.external outer = some t)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid t) :
    Llama2c.word v 4 = reg x.machine .rsp := by
  rw [Thread.enterFn_of_func Musl.Stdio.Fopen.lookup] at enter; cases enter
  have rel := Mallocng.ScratchDepth.Interior.running_relation ag run
  exact congrArg (Value.get 64) (rel.boundary.at_knows 4 4
    (by change (4, 4) ∈ entryMap (Fn.fopen.live 0); decide +kernel)).2

/-- The reader chain supplies the entry frame and call witnesses. -/
theorem checkpointFopenObligations {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.checkpointFopenObligationsType l := by
  intro ds0 H0 a v ds x t outer frame pre context regs _noLock entry
  obtain ⟨k0, _hexp0, haEq⟩ := context
  have hE : a.E = heapEnv l := by rw [haEq]; rfl
  have hH : a.H = H0 := by rw [haEq]; rfl
  have hInode : a.inode = l.ports.model := by rw [haEq]; rfl
  have hRsp : reg x.machine .rsp = readerSp l ds0 - 96 :=
    (fopenEntrySp entry.enter entry.agrees entry.running).symm.trans regs.rsp
  have hSpLo : 0x419000 + 2304 ≤ (readerSp l ds0).toNat := frame.statics.floor
  have hSpHi : (readerSp l ds0).toNat ≤ AddressSpace.userAddressLimit := frame.statics.top
  have hRspNat : (reg x.machine .rsp).toNat = (readerSp l ds0).toNat - 96 := by
    rw [hRsp, BitVec.toNat_sub_of_le (by change 96 ≤ (readerSp l ds0).toNat; omega)]
    rfl
  have hFloorSub : 0x401000 + fopenClosure.names.maxDepth + 8 ≤ (reg x.machine .rsp).toNat := by
    change 0x401000 + 248 + 8 ≤ _; omega
  have hFloorFile : 0x401000 + fileInteriorClosure.names.maxDepth + 8 ≤ (reg x.machine .rsp).toNat := by
    change 0x401000 + 248 + 8 ≤ _; omega
  have hFloorInt : 0x401100 + 96 ≤ (reg x.machine .rsp).toNat := by omega
  have hTopRsp : (reg x.machine .rsp).toNat ≤ AddressSpace.userAddressLimit := by omega
  have hSocks : ∀ id, x.machine.external.socket? id = none := entry.kernel.socketAbsent
  have hZomb : NoExternalZombie x.machine.external := by
    obtain ⟨_, _, hs, _, _⟩ := entry.kernel.staged
    exact hs.zombies
  have wSub := fopenWalked_sub (entry := ds) pre entry.enter entry.agrees entry.running entry.only
    hFloorSub hSocks hZomb
  have ranked := fopenRankedReturn (entry := ds) pre entry.enter entry.agrees entry.running entry.only
    hFloorFile hSocks hZomb
  have hHeap0 : HeapAt l ds a.H := hH.symm ▸ frame.files.1
  have hInv0 : Mallocng.HeapInv (heapEnv l) x.machine.external a.H := entry.at_ ▸ hHeap0.inv
  have hClosed0 : Llama2c.Main.BuildTokenizerSampler.heapCallsClosed l ds := frame.outside
  have hNoEnt0 : OrdinaryTravel.NoEntry l [] ds := frame.files.2.2.2.1
  have hLimit0 := entry.kernel.dataLimit
  rw [← entry.at_] at hLimit0
  have hImgBound : (firstHeap l).dataBase ≤ 3 := Launch.Foreign.dataPagesAtLaunch l.ok.loaded
  refine
    { stepInv := fun inside _log rank phys kf retOk go => ?_
      pipes := fun _inside _log rank phys kf => fopen_pipes rank phys.2 kf
      observeOther := fun inside _log rank _phys _kf _notPipe go =>
        fopen_observeOther wSub inside rank go
      replyArmed := fun _inside _log rank _phys _kf go _obs =>
        fopen_replyArmed rank go
      notStop := fun inside => (fopen_pcBounds wSub inside).2.2.2
      interior := fun inside =>
        fopen_interior_siteFacts pre entry.enter entry.agrees entry.running entry.only
          hE hClosed0 hHeap0 hNoEnt0 hLimit0 hImgBound hFloorInt hTopRsp hSocks hZomb inside
      retOutside := fun inside runZ retZ =>
        fopen_retOutside pre entry.enter entry.agrees entry.running entry.only
          hE hClosed0 hFloorInt hTopRsp hSocks hZomb inside runZ retZ
      reads := fun _inside _log rank phys kf => fopen_reads rank phys.2 kf
      calls := fun _inside _log rank _phys kf => fopen_calls rank kf }
  have hFacts := fopen_stepInv pre entry.enter entry.agrees entry.running entry.only
    wSub ranked hE hInv0 entry.kernel pre.1.2.symm pre.2.2
    (.inl hInode) inside rank ⟨phys.1, phys.2, kf⟩ retOk go
  exact ⟨⟨hFacts.1, hFacts.2.1⟩, hFacts.2.2⟩

end ProvableZdr.Llama2c.Parts.Checkpoint
