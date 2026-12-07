import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointOpenMemory
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFopen

namespace ProvableZdr.Llama2c.ReadCheckpoint.FileReader
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Composition Composition.Concrete Mallocng

set_option maxRecDepth 16000

/-- The checkpoint stack contains the entire fopen scratch area and the reader's
    saved caller words. The same subrange is foreign to every heap allocation. -/
private theorem readerStack {l ds H s} (slot : CheckpointSlot l ds H s) {c : Call} (rsp : c.rsp = reg s .rsp) :
    let sp := (atFopen c).rsp
    MapWindow s.external sp ∧ StdioLayout (heapEnv l) 0x418078 sp 2208 488 ∧
      sp.toNat + 488 ≤ AddressSpace.userAddressLimit := by
  let sp := (atFopen c).rsp
  let top := reg s .rsp + 24 + 968
  have eq : sp = top-BitVec.ofNat 64 1088 := by change c.rsp-96 = _; rw [rsp]; dsimp [top]; bv_omega
  have w := slot.locals.heap.window
  have low : 32712 ≤ top.toNat := w.low
  have num : sp.toNat = top.toNat-1088 := eq ▸ w.at_ (by decide : 1088 ≤ 32712)
  have wi : Window s.external sp 2208 488 :=
    eq ▸ (w.lower (by decide : 1088 ≤ 32712)).shrink (by decide) (by decide)
  have hi := slot.locals.layout.stackBase
  change 0x419000 ≤ top.toNat-32712 at hi
  have base : 0x419000 ≤ sp.toNat-2208 := by rw [num]; omega
  have et := slot.locals.heap.errno
  have errno : Musl.errnoSlot s.external 0x418078 = errnoAddr 0x418078 := by
    unfold Musl.errnoSlot; rw [et.2.1]; rfl
  have tls : Tls s.external 0x418078 sp 2208 488 :=
    ⟨et.1,⟨by decide,Or.inl (Nat.le_trans (by decide : (0x418078 : Ptr).toNat+8 ≤ 0x419000) base)⟩,
      errno ▸ et.2.2.2,errno ▸ ⟨by decide,Or.inl (Nat.le_trans (by decide : (errnoAddr (0x418078 : Ptr)).toNat+4 ≤ 0x419000) base)⟩⟩
  have upper : Writable code s.external sp 488 := eq ▸ w.writeAt (by decide : 1088 ≤ 32712) (by decide)
  refine ⟨⟨wi,upper,tls,et.2.1⟩,⟨rfl,slot.locals.layout.text,slot.locals.layout.rodata,
    slot.locals.layout.dataSeg,rfl,?_,base⟩,?_⟩
  · obtain ⟨r,hr,a,b⟩ := slot.locals.layout.stackForeign
    rw [w.base] at a b
    change r.1.toNat ≤ top.toNat-32712 at a
    change top.toNat-32712+(32712+56) ≤ r.1.toNat+r.2 at b
    refine ⟨r,hr,?_,?_⟩ <;> change _ ≤ _ <;> rw [wi.base,num] <;> omega
  · have bound := slot.locals.top; change top.toNat+56 ≤ _ at bound
    change sp.toNat+488 ≤ _; rw [num]; omega

/-- Construct the FILE entry resources at the physical checkpoint cut from the
    launch's regular model inode and the concrete prologue's eight stack stores. -/
theorem FileMalloc.atCheckpoint {l ds H s} (p : FileMalloc l) (slot : CheckpointSlot l ds H s)
    (inv : Concrete.StdioInv l s H) (safe : Spec.Llama2c.Safe l.initial s l.tid l.ports)
    (c : Call) (rsp : c.rsp = reg s .rsp) (mem : c.mem = s.external)
    (cfg : word c.args 6 = c.rsp+104) (fs : word c.args 53 = 0x418078)
    (caller : p.a.caller = atFopen c) (env : p.a.E = heapEnv l) (tp : p.a.tp = 0x418078)
    (model : p.a.checkpoint = l.ports.model) (empty : p.a.old = 0) :
    ∃ pages, FileOrigin p pages := by
  obtain ⟨_,pages,im⟩ := checkpointRefillLaunch l.ok.files
  obtain ⟨window,layout,high⟩ := readerStack slot rsp
  have start : OpenMemory l pages c.mem (atFopen c).rsp :=
    mem ▸ ⟨window,inv.listHead.2,slot.gs,slot.locals.heap.sys,slot.singleSpace,safe.files.1,
      im.preserve safe.files.1 safe.files.2,slot.modelUnmapped⟩
  have saved := entryFrame c
  have h := start.kept saved (by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    have bounded : 8 ≤ i ∧ i ≤ 96 := by
      have bounds : entryOffsets.all (fun j => decide (8 ≤ j ∧ j ≤ 96)) = true := rfl
      exact of_decide_eq_true (List.all_eq_true.mp bounds i hi)
    have addr : c.rsp-BitVec.ofNat 64 i = (reg s .rsp+24+968)-BitVec.ofNat 64 (992+i) := by
      rw [rsp,BitVec.ofNat_add]; bv_omega
    rw [mem,addr]
    have w := slot.locals.heap.window
    exact ⟨w.writeAt (by omega) (by omega),w.outApart slot.locals.heap.tpOut ⟨992+i,by omega,by dsimp; omega,rfl⟩⟩)
  obtain ⟨tab,selected,_⟩ := slot.freeFd
  obtain ⟨_,store⟩ := saved.eq
  refine ⟨pages,p.fromOpen (caller ▸ h) model ⟨tab,?_⟩ ?_ (caller ▸ high) ?_ ?_ empty⟩
  · rw [caller]; change (entryStore c).currentFileTable? = _
    rw [store]; exact mem ▸ selected
  · rw [caller,env,tp]; exact layout
  · rw [caller,tp]; exact fs
  · rw [caller]; change word c.args 6 = c.rsp-96+200; rw [cfg]; bv_omega

end ProvableZdr.Llama2c.ReadCheckpoint.FileReader
