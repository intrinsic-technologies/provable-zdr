import ProvableZdr.Llama2c.Main.Cleanup.CloseRecord
import ProvableZdr.Llama2c.Musl.Stdio.CloseEntry
import ProvableZdr.Llama2c.Musl.Stdio.TimerFrame

namespace ProvableZdr.Llama2c.Main.Cleanup.Close
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl

private theorem expiredTable {a b : KernelData} (history : TimersExpired a b) :
    b.currentFileTable?=a.currentFileTable? := by
  induction history with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem storedTable {m k W} (frame : KeptBytes m k W) :
    k.currentFileTable?=m.currentFileTable? ∧ k.current=m.current := by
  obtain ⟨_,rfl⟩ := frame.eq
  exact ⟨rfl,rfl⟩

/-- The raw successful close and both wrapper store sequences on its actual
    execution, including any timer expiries before the native return. -/
def RegularSteps (v : Regs) (m k : KernelData) (inode : FileId) : Prop :=
  ∃ tid cp initial site dst resume middle, cp.current=some tid ∧
    KeptBytes m cp (beforeWrites v) ∧ TimersExpired cp initial ∧ PhaseChanged initial site tid ∧
    NoKvm site ∧ Musl.Stdio.DescriptorIs site ((closeArguments v).arg1.setWidth 32).toNat (.file inode) ∧
    CloseOutcome site (closeArguments v) 0 dst ∧
    PhaseChanged dst resume tid ∧ TimersExpired resume middle ∧ Musl.Mman.StoredThen middle k [(word v 4-16,8)]

/-- The checkpoint close removes fd 3 from the selected table. Expiries
    between the stack stores, syscall and native return preserve this result. -/
theorem History.regular {v m k rs inode} (h : History v m k rs)
    (number : word v 7=3) (model : Musl.Stdio.DescriptorIs m 3 (.file inode)) :
    k.currentFileTable?=m.currentFileTable?.map (·.erase 3) ∧ k.current=m.current ∧
    RegularSteps v m k inode ∧ ∃ s answers dst, rs=[(s,.reply answers)] ∧
      CallReplied s (.reply answers) Syscalls.Files.Close.number (·=closeArguments v) 0 dst ∧
      CloseOutcome s.external (closeArguments v) 0 dst := by
  obtain ⟨tid,s,answers,raw,dst,cp,initial,resume,middle,cur,log,pre,before,issued,replied,nk,out,back,after_,final_⟩ := h
  have cpState := storedTable pre
  have current := before.memory.2.2.1.trans (cpState.2.trans cur)
  have src := issued.current.trans current
  have initialTable := (expiredTable before).trans cpState.1
  have siteTable := (Musl.Stdio.Close.phase_table issued current).trans initialTable
  have siteFd : Musl.Stdio.DescriptorIs s.external 3 (.file inode) := by
    obtain ⟨table,entry,f,tableAt,slot,file,target⟩ := model
    have storedFile : cp.openFiles.openFiles.get? entry.openFileId=some f := by
      obtain ⟨_,rfl⟩ := pre.eq
      exact file
    have files := congrArg KernelData.openFiles issued.eq_tasks
    change s.external.openFiles=initial.openFiles at files
    exact ⟨table,entry,f,siteTable.trans tableAt,slot,files ▸ Musl.Stdio.expiredRegular before storedFile target,target⟩
  have fd : ((closeArguments v).arg1.setWidth 32).toNat=3 := by
    change ((BitVec.signExtend 64 ((word v 7).setWidth 32)).setWidth 32).toNat=3
    rw [number]; decide
  have live : Musl.Stdio.DescriptorIs s.external ((closeArguments v).arg1.setWidth 32).toNat (.file inode) := fd ▸ siteFd
  obtain rfl := Musl.Stdio.Close.live_result live out
  obtain ⟨last,stored,expiry⟩ := final_ (by decide)
  have dstCur := (out.kept nk).1.trans src
  have erased := Musl.Stdio.Close.erased (Musl.Stdio.Close.readyOfFile live nk) out
  rw [fd,siteTable] at erased
  have table := (expiredTable expiry).trans ((storedTable stored).1.trans
    ((expiredTable after_).trans ((Musl.Stdio.Close.phase_table back dstCur).trans erased)))
  have returned := expiry.memory.2.2.1.trans ((storedTable stored).2.trans
    (after_.memory.2.2.1.trans (back.current.trans dstCur)))
  exact ⟨table,returned.trans cur.symm,
    ⟨tid,cp,initial,s.external,dst,resume,middle,cpState.2.trans cur,pre,before,issued,nk,live,out,back,after_,
      last,stored,expiry⟩,s,answers,dst,log,replied,out⟩

end ProvableZdr.Llama2c.Main.Cleanup.Close
