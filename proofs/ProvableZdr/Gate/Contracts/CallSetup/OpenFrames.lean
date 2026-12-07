import ProvableZdr.Gate.Contracts.CallSetup.WeightsDispatchMachine
import ProvableZdr.Gate.Contracts.CallSetup.WeightsSourceMachine
import ProvableZdr.Gate.Contracts.CallSetup.LoadOpenPointers
import ProvableZdr.Gate.Contracts.CallSetup.RecordStartMachine

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser Census ProvableZdr.Gate.Proof.Crypto

/-- The three decrypt callers at a single history. Only WEIGHTS needs return-frame
information, and only from RETs in strict prefixes leading up to its dispatcher entry. -/
theorem openSetup_at_frames (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (cover : GateTransferCoverage) (sb : SwitchBounds) (handlers : Pid1HandlerPremises)
    (record : RecordStart) {h : List Edge} (frames : FramesAt h) : SetupAt openOp h := by
  apply callSetup_gcmOpen_at
  intro s w inv sel pc
  have df := (rmi inv).pid1Ctx.df sel
  simp only [openOp,List.mem_cons,List.not_mem_nil,or_false] at pc
  rcases pc with recPC | wtPC | ldPC
  · rcases record_open_forward cover record inv sel (BitVec.toNat_inj.mp recPC) df with req | finish
    · exact ⟨.request,recPC,req⟩
    · exact ⟨.finish,recPC,finish⟩
  · exact ⟨.weights,wtPC,weights_registers_when FramesAt (fun f => f.prefix) (fun _ iv => cover.prior iv)
      (weightsSource_at FramesAt (fun f => f.prefix) rmi sb (weightsSession_at rmi cover sb handlers))
      frames inv sel (BitVec.toNat_inj.mp wtPC) df⟩
  · have ip : s.RIP = 0x404d4c := BitVec.toNat_inj.mp ldPC
    obtain ⟨key,nonce⟩ := load_open_pointers cover inv sel ip
    exact ⟨.load,ldPC,load_open_forward cover inv sel ip key nonce df⟩

/-- The three decrypt callers at a single history, from that history's own past: its
classified transfers, the machine invariants of its earlier states, and its return frames. -/
theorem openSetup_on (handlers : Pid1HandlerPremises) {h : List Edge} (pm : PastMachine h)
    (frames : FramesAt h) (direction : ∀ {s w}, Invariant installed h s w → Control.selected s →
      s.RIP.toNat ∈ openOp.sites → s.RFLAGS.DF = 0) : SetupAt openOp h := by
  apply callSetup_gcmOpen_at
  intro s w inv sel pc
  have df := direction inv sel pc
  simp only [openOp,List.mem_cons,List.not_mem_nil,or_false] at pc
  rcases pc with recPC | wtPC | ldPC
  · rcases record_open_forward_when PastMachine (fun q => PastMachine.trunc q) (fun q _ => q.1)
      (fun q prior active at0 => recordStart_on q prior active at0) pm inv sel (BitVec.toNat_inj.mp recPC) df
      with req | finish
    · exact ⟨.request,recPC,req⟩
    · exact ⟨.finish,recPC,finish⟩
  · exact ⟨.weights,wtPC,weights_registers_when (fun h => PastMachine h ∧ FramesAt h)
      (fun q => ⟨PastMachine.trunc q.1, FramesAt.prefix q.2⟩) (fun q _ => q.1.1)
      (weightsSource_when (fun h => PastMachine h ∧ FramesAt h)
        (fun q => ⟨PastMachine.trunc q.1, FramesAt.prefix q.2⟩) (fun q => q.1)
        (weightsSession_when (fun h => PastMachine h ∧ FramesAt h)
          (fun q => ⟨PastMachine.trunc q.1, FramesAt.prefix q.2⟩) (fun q => q.1) (fun q => q.2) handlers))
      ⟨pm,frames⟩ inv sel (BitVec.toNat_inj.mp wtPC) df⟩
  · have ip : s.RIP = 0x404d4c := BitVec.toNat_inj.mp ldPC
    obtain ⟨key,nonce⟩ := load_open_pointers_on pm.1 inv sel ip
    exact ⟨.load,ldPC,load_open_forward_on pm.1 inv sel ip key nonce df⟩

end ProvableZdr.Gate.Proof.CallSetup
