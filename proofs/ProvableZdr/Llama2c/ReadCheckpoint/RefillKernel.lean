import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointOffset
import ProvableZdr.Llama2c.ReadCheckpoint.HeaderSource
import ProvableZdr.Llama2c.ReadCheckpoint.CallbackSpace
import ProvableZdr.Llama2c.Musl.Stdio.ReadFileInv

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls Mallocng ReadRequest

/-- These kernel observations are stable across stores, task-phase changes
and advancing the checkpoint's open-file description. -/
structure RefillKernel (m : KernelData) (id : FileId) (pages : ReadFileVector.Pages) (bytes : List UInt8)
    (initial : KernelState) : Prop where
  sys : HeapSys m
  single : OnlyCurrentSpace m
  tree : m.fileSystem=initial.external.fileSystem
  image : FileImage m id pages bytes

namespace RefillKernel

theorem kept {m k ws id pages bytes initial} (h : RefillKernel m id pages bytes initial)
    (fr : KeptBytes m k ws) (wr : ∀ r∈ws, Writable code m r.1 r.2) : RefillKernel k id pages bytes initial := by
  refine ⟨h.sys.of_kept fr,h.single.kept fr,?_,h.image.kept fr h.sys.files wr⟩
  obtain ⟨_,rfl⟩ := fr.eq; exact h.tree

theorem phase {m k t id pages bytes initial} (h : RefillKernel m id pages bytes initial)
    (ph : PhaseChanged m k t) (cur : m.current=some t) : RefillKernel k id pages bytes initial := by
  obtain ⟨mem,ready,proc⟩ := phaseSame ph cur
  exact ⟨mem.heapSys h.sys (ready h.sys.ready) proc,h.single.phase ph cur,mem.files.trans h.tree,
    h.image.preserve mem.files (fun _ _ _ _ => mem.backing ▸ rfl)⟩

theorem offset {m id pages bytes initial} (h : RefillKernel m id pages bytes initial)
    (key : OpenFileId) (opened : OpenFile) {inode} (file : opened.target=.file inode) (pos : Nat) :
    RefillKernel (m.setOpenFileOffset key opened pos) id pages bytes initial := by
  let k := m.setOpenFileOffset key opened pos
  have mem : SameMem m k := ⟨rfl,rfl,rfl⟩
  have ready : Musl.CallsReady k :=
    ⟨h.sys.ready.quiet,noKvm_setOpenFileOffset h.sys.ready.kvm key opened pos (fun obj => by rw [file]; intro e; cases e),h.sys.ready.noHandler⟩
  exact ⟨mem.heapSys h.sys ready rfl,h.single.ofSpaces rfl rfl,h.tree,h.image.preserve rfl (fun _ _ _ _ => rfl)⟩

theorem afterRead {a o rs id pages bytes initial} (h : RefillKernel a.caller.mem id pages bytes initial)
    (p : ReadFile.Post a o rs) (ready : ReadFile.Ready a)
    (writes : ∀ w∈ReadFile.footprint a.caller a.buf, Writable code a.caller.mem w.1 w.2) :
    RefillKernel o.store id pages bytes initial := by
  obtain ⟨_,_,before,_,tid,raw,out,m,v,file,_,cur,inc,_,_,_,_,data,back,actual⟩ := p
  have pre := ReadRequest.frame a.caller a.buf
  have atSys := (h.kept pre (fun r hr => writes r (List.mem_append_left _ (List.mem_append_left _ hr)))).phase inc (inc.current.symm.trans cur)
  have view : Memory.space before.external=Memory.space a.caller.mem :=
    (congrArg (fun sp : Option AddressSpace => sp.getD {}) (inc.memory (inc.current.symm.trans cur)).1).trans pre.space
  have after : RefillKernel out id pages bytes initial := by
    cases data with
    | error _ => exact atSys
    | copied count mid _ _ _ fr _ _ =>
      have k := atSys.kept fr (fun r hr => by
        have wr := writes r (List.mem_append_left _ (List.mem_append_right _ hr))
        exact ⟨wr.1,Accessible.of_space' view wr.2.1,fun x hx => Apart.of_space' view (wr.2.2 x hx)⟩)
      exact k.offset file.file.entry.openFileId file.file.openFile file.file.targetIsFile _
  have across := ReadFile.Across.of_data inc cur data back
  obtain ⟨_,stores,sub⟩ := actual.writes ready.scratch across
  apply (after.phase back (data.current.trans cur)).kept stores
  intro r hr
  have wr := writes r (List.mem_append_right _ (sub r hr))
  exact ⟨wr.1,Accessible.of_space' across.space wr.2.1,fun x hx => Apart.of_space' across.space (wr.2.2 x hx)⟩

end RefillKernel
end ProvableZdr.Llama2c.ReadCheckpoint
