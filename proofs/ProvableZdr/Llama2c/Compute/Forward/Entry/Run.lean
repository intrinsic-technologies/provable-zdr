import ProvableZdr.Llama2c.Compute.Forward.Entry.FirstScan

namespace ProvableZdr.Llama2c.Compute.Forward.Entry
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Prelude.Execution.CallingConvention (mxcsrControlBits)
open Scores (atBlock)
open RMSNorm.Root (π lookup)
open Projection (Outside)
private noncomputable abbrev img := Img.image
set_option maxRecDepth 18000

def initSlots (c : Call) (pos : Nat) := posSlots pos ++ strideSlots pos ++ firstSlots c

theorem initRoom {c pos} : ∀ s∈initSlots c pos, Fits s.off (s.bits/8) 280 := by
  intro s hs
  simp only [initSlots,posSlots,strideSlots,stridePrefix,firstSlots,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with h|h|h|h|h|h|h|h|h|h|h|h <;> subst s <;> constructor <;> dsimp only <;> decide

theorem startLayer {c v m pos token} (cfg : Config c) (r : Ready c v m pos token) (release : pos<512)
    (ctrl : mxcsrControlBits (Value.get 32 c.args[39])=mxcsrControlBits 0x1f80) :
    ∃ w, StepsLe img 47 (atBlock 3 (b3 π) v m) (atBlock 7 (b7 π) w (Slot.record (sp c) m (initSlots c pos))) ∧
      ScanRegs c w pos ∧ KeptBytes m (Slot.record (sp c) m (initSlots c pos)) ((initSlots c pos).map (Slot.range (sp c))) := by
  obtain ⟨a,jump,live⟩ := layerBranch cfg r
  obtain ⟨b,index,rb,f⟩ := position r live release
  have hid : memLoad (Slot.record (sp c) m (posSlots pos)) (sp c+272) 32=11008 := by
    apply Eq.trans (Slot.load r.stack (⟨by decide,by decide⟩ : Fits 272 4 368) (bits:=32) (posSlots pos) ?_) r.locals.hidden
    intro s hs; simp only [posSlots,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with h|h|h <;> subst s <;> simp [Slot.Valid]
  obtain ⟨d,advance,rd,g⟩ := strides rb (r.stack.ofSpace f.space) hid release
  obtain ⟨w,begin,rw',h⟩ := firstScan rd (r.stack.ofSpace (f.trans g).space) ((congrArg Prod.snd rd.controls).trans ctrl)
  have path := ((jump.trans index).trans advance).trans begin
  simpa only [initSlots,Slot.record,List.foldl_append,List.map_append] using
    (show ∃ w, StepsLe img 47 (atBlock 3 (b3 π) v m) (atBlock 7 (b7 π) w _) ∧ ScanRegs c w pos ∧ KeptBytes m _ _ from
      ⟨w,path,rw',(f.trans g).trans h⟩)

structure Started (c : Call) (w : Regs) (n : KernelData) (pos token : Nat) : Prop where
  registers : ScanRegs c w pos
  saved : Return.Saved c n (sp c)
  embedding : ∀ i<16384, memByte n (x c+BitVec.ofNat 64 i)=memByte c.mem (row c token+BitVec.ofNat 64 i)
  afterCopy : ∃ m, Locals c pos m ∧ n=Slot.record (sp c) m (initSlots c pos)

def writes (c : Call) (pos : Nat) := ((entrySaves c ++ localSaves c pos) ++ copyWrites c) ++ (initSlots c pos).map (Slot.range (sp c))

/-- From the actual forward entry reach the first RMSnorm scan. The selected
    token embedding and the saved ABI words survive all initialization stores. -/
theorem run {c pos token} (p : CopyInput c pos token) (release : pos<512)
    (keepStack : Outside (sp c,368) (copyWrites c)) (keepModel : Outside (model c,264) (copyWrites c))
    (ctrl : mxcsrControlBits (Value.get 32 c.args[39])=mxcsrControlBits 0x1f80) :
    ∃ w n, StepsLe img 65638 (atBlock 0 (b0 π) c.args c.mem) (atBlock 7 (b7 π) w n) ∧ Started c w n pos token ∧ KeptBytes c.mem n (writes c pos) := by
  obtain ⟨v,m,cp,copied,f⟩ := copy p
  have ready := copied.ready p keepStack keepModel
  obtain ⟨w,ini,regs,g⟩ := startLayer p.config ready release ctrl
  have inj := p.injective.of_space f.space
  have low := ready.stack.low
  have addr : (sp c+312).toNat=(sp c).toNat+312 := toNat_add_ofNat low (by decide : 312<368)
  have apart : Outside (sp c+312,56) ((initSlots c pos).map (Slot.range (sp c))) := by
    intro z hz; obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hz
    have fit := initRoom s hs
    have end_ := fit.ending
    have positive := fit.positive
    have base := toNat_add_ofNat low (by omega : s.off<368)
    change (sp c+BitVec.ofNat 64 s.off).toNat+s.bits/8≤Memory.userLimit ∧ _
    exact ⟨by omega,Or.inr (by change (sp c+BitVec.ofNat 64 s.off).toNat+s.bits/8≤(sp c+312).toNat; omega)⟩
  have away := (keepStack (x c,16384) (by simp [copyWrites])).2
  have physical := inj.apart p.dst.1 low away.symm
  have bytes (i : Nat) (hi : i<16384) : memByte (Slot.record (sp c) m (initSlots c pos)) (x c+BitVec.ofNat 64 i)=memByte c.mem (row c token+BitVec.ofNat 64 i) := by
    have atI := toNat_add_ofNat p.dst.1 hi
    apply Eq.trans _ (copied.bytes i hi)
    apply g.bytes _ (by have l := p.dst.1; omega)
    intro z hz; obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hz
    have fits := initRoom s hs
    have slot := ready.stack.apartOut physical s.off (s.bits/8) (by have h := fits.ending; omega) fits.positive
    exact (slot.symm.sub p.dst.1 (by omega) (by omega)).symm
  exact ⟨w,_,cp.trans ini,⟨regs,copied.saved.kept g inj apart,bytes,⟨m,ready.locals,rfl⟩⟩,f.trans g⟩

end ProvableZdr.Llama2c.Compute.Forward.Entry
