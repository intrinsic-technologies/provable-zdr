import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFileOrigin
import ProvableZdr.Llama2c.Calls.FcloseHeap

namespace ProvableZdr.Llama2c.ReadCheckpoint.FileReader
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Composition Mallocng

structure OpenMemory (l : Launch) (pages : ReadFileVector.Pages) (k : KernelData) (sp : Ptr) : Prop where
  frame : MapWindow k sp
  head : Writable code k ListAdd.head 8
  gs : Writable code k 0x417324 4
  kernel : HeapSys k
  single : SingleSpaceId k
  tree : k.fileSystem = l.initial.external.fileSystem
  image : FileImage k l.ports.model pages (Spec.Llama2c.ckptBytes l.body)
  fresh : UnmappedFile (Memory.space k) l.ports.model

theorem OpenMemory.kept {l pages k m sp ws} (h : OpenMemory l pages k sp) (fr : KeptBytes k m ws)
    (write : ∀ r ∈ ws, Writable code k r.1 r.2 ∧ Apart k 0x418078 8 r.1 r.2) : OpenMemory l pages m sp := by
  have fs : m.fileSystem = k.fileSystem := by obtain ⟨_,rfl⟩ := fr.eq; rfl
  exact ⟨h.frame.ofMemory fr.space (fr.load h.frame.tls.fsRead.1 (fun r hr => (write r hr).2)),fr.writable h.head,
    fr.writable h.gs,h.kernel.of_kept fr,h.single.kept fr,fs.trans h.tree,
    h.image.kept fr h.kernel.files (fun r hr => (write r hr).1),fr.space ▸ h.fresh⟩

private theorem OpenMemory.stackStore {l pages k m sp ws} (h : OpenMemory l pages k sp) (fr : KeptBytes k m ws)
    (slots : ∀ r ∈ ws, ∃ i : Nat, 8 ≤ i ∧ i ≤ 2208 ∧ r = (sp-BitVec.ofNat 64 i,8)) : OpenMemory l pages m sp := by
  apply h.kept fr
  intro r hr; obtain ⟨i,lo,hi,rfl⟩ := slots r hr
  exact ⟨h.frame.window.writeAt hi lo,h.frame.window.outApart h.frame.tls.fsOut ⟨i,hi,by dsimp; omega,rfl⟩⟩

private theorem OpenMemory.expired {l pages k m sp} (h : OpenMemory l pages k sp) (history : TimersExpired k m) :
    OpenMemory l pages m sp := by
  induction history with
  | refl => exact h
  | expire tm found kind armed _ ih =>
    exact ih ⟨h.frame.ofMemory rfl rfl,h.head,h.gs,h.kernel.expiredKernel tm found kind armed,h.single,h.tree,
      h.image.preserve rfl (fun _ _ _ _ => rfl),h.fresh⟩

private theorem OpenMemory.same {l pages k m sp} (h : OpenMemory l pages k sp) (same : SameMem k m)
    (rdy : Musl.CallsReady m) (process : m.currentProcess? = k.currentProcess?) (single : SingleSpaceId m) :
    OpenMemory l pages m sp :=
  ⟨h.frame.ofMemory same.mspace (same.load _ _),same.writable h.head,same.writable h.gs,
    same.heapSys h.kernel rdy process,single,same.files.trans h.tree,
    h.image.preserve same.files (fun _ _ _ _ => congrArg (fun b : BackingStore => b.read _ _) same.backing),
    same.mspace ▸ h.fresh⟩

/-- Before FILE malloc, fd 3 selects the model inode at offset zero after fopen's
    actual reply. The three spill sequences lie below the reader's main-frame words. -/
theorem FileMalloc.fromOpen {l pages} (p : FileMalloc l)
    (h : OpenMemory l pages p.a.caller.mem p.a.caller.rsp) (model : p.a.checkpoint = l.ports.model)
    (table : ∃ tab, p.a.caller.mem.currentFileTable? = some tab)
    (layout : StdioLayout p.a.E p.a.tp p.a.caller.rsp 2208 488)
    (upper : p.a.caller.rsp.toNat+488 ≤ AddressSpace.userAddressLimit)
    (fs : word p.a.caller.args 53 = p.a.tp) (cfg : word p.a.caller.args 12 = p.a.caller.rsp+200)
    (empty : p.a.old = 0) : FileOrigin p pages := by
  let c := p.a.caller
  have spills := StackWords.save_kept c (OpenEntry.requestSpills c) c.mem
  have input : OpenMemory l pages (Fopen.input c) c.rsp := by
    apply h.stackStore spills
    intro r hr
    obtain ⟨⟨i,v⟩,member,rfl⟩ := List.mem_map.mp hr
    refine ⟨8*i.val,?_,by have := i.isLt; omega,rfl⟩
    have positive : 0 < i.val := by
      have positiveSlots : ((OpenEntry.requestSpills c).map Prod.fst).all (fun j => decide (0 < j.val)) = true := rfl
      exact of_decide_eq_true (List.all_eq_true.mp positiveSlots i (List.mem_map.mpr ⟨(i,v),member,rfl⟩))
    omega
  obtain ⟨start,time,phase⟩ := p.opened.before
  have waited := input.expired time
  have entered := phaseSame phase (phase.current.symm.trans p.opened.current)
  have pre := waited.same entered.1 (entered.2.1 waited.kernel.ready) entered.2.2
    (waited.single.phase phase (phase.current.symm.trans p.opened.current))
  obtain ⟨out,response,back⟩ := p.opened.result
  have effect := returnedSame response
  have single : SingleSpaceId out := by rcases response with ⟨_,_,rfl⟩|⟨_,_,_,_,_,rfl⟩ <;> exact pre.single
  have issued := pre.same effect.1 (effect.2.1 pre.kernel.ready) effect.2.2 single
  have cur := (Fopen.memory response).1.trans p.opened.current
  have left := phaseSame back cur
  have reply := issued.same left.1 (left.2.1 issued.kernel.ready) left.2.2 (issued.single.phase back cur)
  have child := reply.stackStore p.child.frame (by
    intro r hr; rcases List.mem_cons.mp hr with rfl|hr
    · exact ⟨48,by decide,by decide,Prod.ext (by change word p.registers 4-8=c.rsp-48; rw [p.saved.sp]; change c.rsp-40-8=c.rsp-48; bv_omega) rfl⟩
    · obtain rfl := List.mem_singleton.mp hr; exact ⟨48,by decide,by decide,rfl⟩)
  have atCall := child.stackStore (Fdopen.prefixFrame p.inner) (by
    intro r hr; obtain ⟨⟨i,v⟩,_,rfl⟩ := List.mem_map.mp hr
    refine ⟨48+8*i.val,by omega,by have := i.isLt; omega,?_⟩
    have isp : p.inner.rsp = c.rsp-BitVec.ofNat 64 48 := p.child.sp
    refine Prod.ext ?_ rfl
    change StackWords.slot p.inner i = c.rsp - BitVec.ofNat 64 (48 + 8*i.val)
    rw [Window.slot_eq p.inner isp i, BitVec.sub_sub, BitVec.ofNat_add])
  obtain ⟨tab,table⟩ := table
  obtain ⟨_,stored⟩ := spills.eq
  have tableInput : (Fopen.input c).currentFileTable? = some tab := by
    change (StackWords.save _ _ _).currentFileTable? = _; rw [stored]; exact table
  have fd := response
  rw [p.header] at fd
  have seen : AtOffset out p.a.checkpoint 0 := opened_of_returned fd (by decide)
    ((Close.phase_table phase (phase.current.symm.trans p.opened.current)).trans ((expiredSelection time).1.trans tableInput))
  exact ⟨layout,atCall.frame,atCall.head,atCall.gs,upper,fs,cfg,empty,atCall.single,atCall.tree,atCall.image,
    atCall.fresh,model ▸ (((seen.phase back cur).kept p.child.frame).kept (Fdopen.prefixFrame p.inner))⟩

end ProvableZdr.Llama2c.ReadCheckpoint.FileReader
