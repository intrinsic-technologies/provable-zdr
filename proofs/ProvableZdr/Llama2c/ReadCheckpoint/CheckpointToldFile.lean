import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointAfterMalloc
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSeekFile

namespace ProvableZdr.Llama2c.ReadCheckpoint.FileReader
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Composition

/-- The FILE in RBX at the size store has an empty read window, and fd 3
    still selects the launch model inode after ftell's actual SEEK_CUR. -/
theorem ToldAt.stream {l p pages above α obs base acc out}
    (seen : ToldAt (l:=l) (α:=α) p pages above obs base acc out) :
    let fp := word out.values 3
    FileRep out.store fp .checkpoint ∧ Fflush.consumed out.store fp ∧ DescriptorIs out.store 3 (.file l.ports.model) := by
  obtain ⟨_,_,_,_,tell,_,_,_,_,_,walk,ready,id,_,_,empty,told,_⟩ := seen
  obtain ⟨_,_,_,_,_,_,_,_,_,route,_⟩ := walk
  obtain ⟨_,_,_,_,args,_,_,_,_,_,_,move,call⟩ := route
  have rbx : word out.values 3 = Ftell.fp tell.caller := told.1.1.2.2.1.trans (call ▸
    (congrArg (Value.get 64) (move.2.2.get 3 (by decide) (by decide))).trans move.1.symm)
  change FileRep out.store (word out.values 3) .checkpoint ∧ _ ∧ _
  rw [rbx]
  have fieldAt := TimerReader.tellField ready told.1
  have view := (TimerReader.tellOffset told.1).view
  have rep := ready.rep.ofFieldsWithFlags view
    ((congrArg (fun f : BitVec 32 => f &&& ~~~(48 : BitVec 32)) (fieldAt 0 32 (by decide) (by decide))).trans ready.rep.flags)
    (fun off bits bound => fieldAt off bits bound.2.2 bound.2.1)
  have last := (fieldAt 16 64 (by decide) (by decide)).trans empty
  refine ⟨rep,?_,id ▸ TimerReader.tellDescriptor told.1⟩
  rcases rep.readBounds with ⟨left,right⟩|⟨_,le,_⟩
  · exact left.trans right.symm
  · rw [last] at le
    apply BitVec.eq_of_toNat_eq
    rw [last]; exact Nat.le_zero.mp le

end ProvableZdr.Llama2c.ReadCheckpoint.FileReader
