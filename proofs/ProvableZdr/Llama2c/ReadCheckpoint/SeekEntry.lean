import ProvableZdr.Llama2c.ReadCheckpoint.SeekGeometry

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

/-- At the descriptor selected by lseek, the inode, current offset and
release-file length are the ones observed on the preceding header reads. -/
theorem AtOffset.seekDescription {m initial id bytes pos} (at_ : AtOffset m id pos)
    (tree : m.fileSystem=initial.external.fileSystem) (file : Spec.Llama2c.FileIs initial id bytes)
    (low : pos≤bytes.length) (bound : bytes.length≤Spec.Llama2c.maxLfsFileSize) :
    ∃ d : Seek.Description m, d.file.file=id ∧ d.file.openFile.offset=pos ∧ d.size=bytes.length := by
  obtain ⟨node,pages,metadata,reg,tmp,_,_,_,_,maximum,contents,_⟩ := file
  exact at_.describeSeek (tree ▸ metadata) reg tmp maximum (tree ▸ contents) low bound

theorem CheckpointItem.seekReady {c above initial inode pages body pos o rs w args}
    (it : CheckpointItem c above initial inode pages body pos) (post : Fread.regularSpec.post c o rs)
    (ok : word o.values 0=1) (regs : HeaderRegs o.values w) (move : FseekArgs w args) :
    let d := seekCall w args o.store
    ∃ desc : Seek.Description (Fseek.Public.prepared d), Fseek.Public.Ready ⟨d,_,desc⟩ ∧
      desc.file.file=inode ∧ desc.size=(Spec.Llama2c.ckptBytes body).length ∧ d.ret=0x40206f := by
  let d := seekCall w args o.store
  have fr := seekFrame w args o.store
  let inner : Call := {d with mem:=Fflush.pushed d}
  have all := (fr.trans (Fflush.pushFrame d)).trans (Fseek.linkedFrame inner)
  obtain ⟨live,cursor⟩ := it.completed post ok
  have sys := live.sys.of_kept all
  have tree : (Fseek.Public.prepared d).fileSystem=initial.external.fileSystem := by
    obtain ⟨b,eq⟩ := all.eq; change (Fseek.linked inner).fileSystem=_; rw [eq]; exact live.tree
  have timer : NoArmedTimer (Fseek.Public.prepared d) := by
    obtain ⟨b,eq⟩ := all.eq; change NoArmedTimer (Fseek.linked inner); rw [eq]; exact live.timer
  have len : (Spec.Llama2c.ckptBytes body).length≤Spec.Llama2c.maxLfsFileSize := by
    simp only [Spec.Llama2c.ckptBytes,List.length_append,it.length]; decide +kernel
  obtain ⟨desc,inodeEq,_,size⟩ := (cursor.offset.kept all).seekDescription tree it.regular cursor.valid len
  obtain ⟨shape,rep,ret,pc⟩ := seekGeometry it.room it.rbx it.ret it.statics post.1 regs move live.view live.file
    (it.returnSlot post ok regs).1 (it.returnSlot post ok regs).2
  refine ⟨desc,⟨shape,rep,ret,?_,move.2.1,rfl,sys.ready.quiet,fun t _ => sys.ready.noHandler t _,sys.ready.kvm,timer⟩,
    inodeEq,size,pc⟩
  change (word args 2).setWidth 32=2; rw [move.2.2.1]; rfl

end ProvableZdr.Llama2c.ReadCheckpoint
