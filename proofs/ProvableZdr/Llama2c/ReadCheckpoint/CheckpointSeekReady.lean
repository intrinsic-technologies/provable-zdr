import ProvableZdr.Llama2c.ReadCheckpoint.SeekGeometry
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointTimerItem
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSeek
import ProvableZdr.Spec.Llama2c.Statements

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls Mallocng

set_option maxRecDepth 8192 in
/-- The successful group-size read admits the actual SEEK_END call, even when
    timer expiries occurred during the item or just before its return. -/
theorem TimerItem.seekReady {c above initial inode pages body pos o rs w args tid tok}
    (it : TimerItem c above initial inode pages body pos)
    (files : Spec.Llama2c.Files initial tid body inode tok)
    (post : Fread.Timer.regularSpec.post c o rs) (one : word o.values 0 = 1)
    (regs : HeaderRegs o.values w) (move : FseekArgs w args) :
    let d := seekCall w args o.store
    ∃ desc : Seek.Description (Fseek.Public.prepared d), Fseek.Public.Timer.Ready ⟨d,_,desc⟩ ∧
      desc.file.file = inode ∧ desc.size = (Spec.Llama2c.ckptBytes body).length ∧ d.ret = 0x40206f := by
  let d := seekCall w args o.store
  let inner : Call := {d with mem := Fflush.pushed d}
  have all := ((seekFrame w args o.store).trans (Fflush.pushFrame d)).trans (Fseek.linkedFrame inner)
  have live := it.returnedState post
  have sys := live.sys.of_kept all
  have tree : (Fseek.Public.prepared d).fileSystem = initial.external.fileSystem := by
    obtain ⟨_,eq⟩ := all.eq
    change (Fseek.linked inner).fileSystem = _
    rw [eq]; exact live.tree
  have cursor := it.state.timerReturnedCursor it.room it.whole it.ready.entry it.below it.statics it.fits it.cursor post one
  have len : (Spec.Llama2c.ckptBytes body).length ≤ Spec.Llama2c.maxLfsFileSize := by
    simp only [Spec.Llama2c.ckptBytes,List.length_append,it.length]; decide +kernel
  obtain ⟨md,pg,found,reg,tmp,_,_,_,_,_,_,_,_,_,maximum,contents,_⟩ :=
    files.regular _ _ (.inl ⟨rfl,rfl⟩)
  obtain ⟨desc,ino,_,size⟩ := (cursor.offset.kept all).describeSeek (tree ▸ found)
    reg tmp maximum (tree ▸ contents) cursor.valid len
  obtain ⟨slotEq,wr⟩ := it.returnSlot post regs
  obtain ⟨entry,rep,ret,pc⟩ := seekGeometry it.room it.rbx it.ret it.statics
    (returnedABI post).1 regs move live.view live.file slotEq wr
  refine ⟨desc,⟨entry,rep,ret,?_,move.2.1,rfl,sys.ready.quiet,fun t _ => sys.ready.noHandler t _,sys.ready.kvm⟩,ino,size,pc⟩
  change (word args 2).setWidth 32 = 2
  rw [move.2.2.1]; rfl

end ProvableZdr.Llama2c.ReadCheckpoint
