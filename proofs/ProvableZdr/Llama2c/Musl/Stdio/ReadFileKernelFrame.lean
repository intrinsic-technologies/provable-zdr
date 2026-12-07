import ProvableZdr.Llama2c.Musl.Stdio.ReadFileStores
import ProvableZdr.Llama2c.Musl.Stdio.Inv

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadFile
open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Img ReadRequest

structure KernelFrame (k m : KernelData) : Prop where
  table : m.currentFileTable? = k.currentFileTable?
  terminal : m.ttys=k.ttys
  fs : m.fileSystem=k.fileSystem
  desc : ∀ fd target, DescriptorIs k fd target → DescriptorIs m fd target

theorem KernelFrame.of_tables {k m : KernelData} (t : m.currentFileTable?=k.currentFileTable?)
    (o : m.openFiles=k.openFiles) (tty : m.ttys=k.ttys) (fs : m.fileSystem=k.fileSystem) : KernelFrame k m := by
  refine ⟨t,tty,fs,?_⟩
  rintro fd target ⟨tab,entry,opened,sel,slot,found,kind⟩
  exact ⟨tab,entry,opened,t.trans sel,slot,o ▸ found,kind⟩

theorem KernelFrame.kept {k m W} (fr : KeptBytes k m W) : KernelFrame k m := by
  obtain ⟨b,rfl⟩ := fr.eq; exact .of_tables rfl rfl rfl rfl

theorem KernelFrame.phase {k m tid} (p : PhaseChanged k m tid) (cur : k.current=some tid) : KernelFrame k m := by
  have tab := Close.phase_table p cur
  obtain ⟨_,_,_,_,_,rfl⟩ := p
  exact .of_tables tab rfl rfl rfl

theorem KernelFrame.trans {k m u} (a : KernelFrame k m) (b : KernelFrame m u) : KernelFrame k u :=
  ⟨b.table.trans a.table,b.terminal.trans a.terminal,b.fs.trans a.fs,fun fd t h => b.desc fd t (a.desc fd t h)⟩

theorem Data.kernelFrame {c k buf size pages raw out} {f : ReadFileVector.File c k} (d : Data f buf size pages raw out) :
    KernelFrame k out := by
  cases d with
  | error => exact .of_tables rfl rfl rfl rfl
  | copied n mid _ _ _ stores _ _ =>
    obtain ⟨b,rfl⟩ := stores.eq
    refine ⟨rfl,rfl,rfl,?_⟩
    rintro fd target ⟨table,entry,opened,selected,slot,found,kind⟩
    by_cases eq : f.file.entry.openFileId=entry.openFileId
    · have same := Option.some.inj ((eq ▸ f.file.openFilePresent).symm.trans found)
      refine ⟨table,entry,{f.file.openFile with offset:=f.file.openFile.offset+n},selected,slot,?_,same ▸ kind⟩
      simp [KernelData.setOpenFileOffset,OpenFileTable.insert,Std.TreeMap.get?_eq_getElem?,eq]
    · refine ⟨table,entry,opened,selected,slot,?_,kind⟩
      simp only [KernelData.setOpenFileOffset,OpenFileTable.insert,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert]
      split
      · rename_i compared; exact False.elim (eq (Std.LawfulEqCmp.eq_of_compare compared))
      · exact found

theorem Post.kernelFrame {a o rs} (p : Post a o rs) (r : Ready a) : KernelFrame a.caller.mem o.store := by
  obtain ⟨_,_,before,_,tid,raw,out,m,v,file,_,cur,inc,_,_,_,_,data,back,actual⟩ := p
  obtain ⟨_,stores,_⟩ := actual.writes r.scratch (Across.of_data inc cur data back)
  exact ((((KernelFrame.kept (frame a.caller a.buf)).trans (.phase inc (inc.current.symm.trans cur))).trans data.kernelFrame).trans
    (.phase back (data.current.trans cur))).trans (.kept stores)

end ProvableZdr.Llama2c.Musl.Stdio.ReadFile
