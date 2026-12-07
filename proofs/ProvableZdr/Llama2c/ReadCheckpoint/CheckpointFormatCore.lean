import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFormatCopy
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFormatterEmit
import ProvableZdr.Llama2c.Basic.Direction.Frozen
import ProvableZdr.Llama2c.Musl.Stdio.ExitPending
import ProvableZdr.Llama2c.Parts.Checkpoint.ExitB24.PrintHelpers

namespace ProvableZdr.Llama2c.ReadCheckpoint

open X86 X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio Img Calls Mallocng Musl.Fmt Musl.Fmt.Scan Musl.Stdio.Vfprintf
set_option maxRecDepth 8192

private theorem clearMask (x : BitVec 32) : (x &&& 0xffffffdf#32) &&& 32#32=0#32 := by
  rw [BitVec.and_assoc,show (0xffffffdf#32 &&& 32#32)=0#32 by decide,BitVec.and_zero]

private theorem allowedMask (x : BitVec 32) (ok : Towrite.denied x=false) : Towrite.denied (x &&& 0xffffffdf)=false := by
  unfold Towrite.denied at ok ⊢
  change (x.setWidth 8 &&& 8#8 != 0)=false at ok
  simp only [BitVec.setWidth_and,BitVec.and_assoc,BitVec.reduceSetWidth,BitVec.reduceAnd]
  exact ok

private theorem byteMask (x : BitVec 32) : (x &&& 0xffffffdf#32).extractLsb' 0 8 &&& 32#8=0#8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_extractLsb',Nat.zero_add]
  rcases (by omega : i<5 ∨ i=5 ∨ (5<i ∧ i<8)) with lo|rfl|⟨a,b⟩
  · simp [show (32#8).getLsbD i=false by rcases (by omega : i=0∨i=1∨i=2∨i=3∨i=4) with rfl|rfl|rfl|rfl|rfl <;> decide]
  · simp
  · simp [show (32#8).getLsbD i=false by rcases (by omega : i=6∨i=7) with rfl|rfl <;> decide]

/-- The live fprintf save area supplies slot two of the copied va_list at
    the output core. The entire operand lies above the temporary buffer. -/
theorem checkpointFormatCore {p vf d core : Call} {path checked above}
    (past : Print.Arrived p true vf) (entry : Print.Entry p)
    (w : Window vf.mem vf.rsp 1984 (above+224)) (floor : 0x419000≤vf.rsp.toNat-1984)
    (align : vf.rsp.toNat%16=8) (fp : stream vf=stderr) (fmt : word vf.args 6=0x413013)
    (ro : RodataAtLaunch vf.mem) (arg : word p.args 2=path)
    (hi : vf.rsp.toNat≤path.toNat) (rd : Readable vf.mem path 8)
    (txt : PathBytes (Memory.space vf.mem) vf.mem.backing path false)
    (dry : CoreChild vf d 0) (md : d.mem=dryMem vf)
    (parsed : Musl.Fmt.Print.DryResult d (Musl.Fmt.Print.coreBase d) checked)
    (rep : FileRep checked.store (stream vf) .stderr) (room : FreshRoom .temporary vf checked.store)
    (child : CoreChild vf core (stream vf)) (mem : core.mem=freshMem .temporary vf checked.store)
    (df : core.args[22].get 1=0) :
    CheckpointEmitMemory core (vf.rsp-808) (Print.saveArea p) path ∧ core.Returnable := by
  let B := vf.rsp-808
  have sp : vf.rsp=B+808#64 := by dsimp [B]; bv_omega
  have bn : B.toNat=vf.rsp.toNat-808 := w.at_ (k:=808) (by decide)
  have wl := w.low
  have wh := w.high
  have start := (checkpointDryFrame w dry md parsed).1
  have cw := w.of_space start.space
  have dryRoom := Parts.Checkpoint.ExitB24.checkpointDryRoom past.child w (by omega) align
  obtain ⟨gp,vaBase,view,upper⟩ := checkpointEmitCopy w floor fp dryRoom dry md parsed mem
  have live := w.of_space view
  have r : Region checked.store B 808 := ⟨cw.readAt (k:=808) (by decide) (by omega),
    cw.writeAt (k:=808) (by decide) (by decide),fun a b _ _ => cw.injective a b trivial trivial⟩
  have fa := fileAccessOf rep cw.injective
  have f : Region checked.store (stream vf) 232 := ⟨fa.read,fa.write,fa.injective⟩
  have sep : Sep checked.store B 808 (stream vf) 232 :=
    ⟨r,f,fp ▸ cw.injective.apart r.low (by decide) (.inr (by change 0x417108≤B.toNat; omega))⟩
  obtain ⟨base0,pos,last,_,_,_,_,flags,_⟩ := checkpointFreshFile sep sp
  rw [←mem,fp] at base0 pos last flags
  obtain ⟨_,fresh⟩ := freshFrame .temporary vf checked.store
  have fs := (congrArg Memory.space mem).trans fresh.space
  have lbf := checkpointFreshStderrLbf cw floor fp rep fa
  rw [←mem,fp] at lbf
  have allow := Fwritex.outputAllowed rep (.inr rfl)
  rw [fp] at allow
  have allowed : Towrite.denied (memLoad core.mem stderr 32)=false := by
    rw [flags]; exact allowedMask _ allow
  have clear : Musl.Fmt.Print.clearFile stderr core.mem := by
    unfold Musl.Fmt.Print.clearFile; rw [flags]; exact clearMask _
  have byte := extractLsb'_memLoad core.mem stderr (n:=32) 0 8 (by decide) (by decide) (by decide)
  have tiny : memLoad core.mem stderr 8 &&& 32#8=0 := by
    have e : memLoad core.mem stderr 8=(memLoad core.mem stderr 32).extractLsb' 0 8 := by simpa using byte.symm
    rw [e,flags]; exact byteMask _
  have file : Musl.Fmt.Print.ErrFile B 0 core.mem false :=
    ⟨live.injective,(r.ofSpace fs).regionNat (Nat.le_refl _) (by omega),by omega,
      fp ▸ WriteRequest.fileAccessOfSpace fa fs,by decide,last.trans (BitVec.add_comm ..),
      by simpa [Musl.Fmt.Print.errBuffer,Musl.Fmt.Print.u64] using pos,base0,lbf,allowed,clear,tiny,trivial⟩
  have sa : Print.saveArea p=vf.rsp+40 := by rw [past.child.stack]; change p.rsp-184=p.rsp-224+40; bv_omega
  have slot : Print.saveArea p+16=vf.rsp+56 := by rw [sa]; bv_omega
  have va := past.child.vaList entry
  have copied : copy vf=B+440#64 := by unfold copy base; rw [sp]; bv_omega
  have b440 : B+440#64=vf.rsp-368 := by dsimp [B]; bv_omega
  have ar : (vf.rsp+40).toNat=vf.rsp.toNat+40 := toNat_add_ofNat w.high (by omega : 40<above+224)
  have sr : (vf.rsp+56).toNat=vf.rsp.toNat+56 := toNat_add_ofNat w.high (by omega : 56<above+224)
  have saved := Parts.Checkpoint.ExitB24.childFirstPointer entry past.child
  have slotRd : Readable vf.mem (Print.saveArea p+16) 8 := by
    rw [slot]; apply w.read.sub <;> rw [w.base,sr] <;> omega
  have readRegs : Readable core.mem (Print.saveArea p) 48 := by
    rw [sa]; apply live.read.sub <;> rw [live.base,ar] <;> omega
  obtain ⟨ret,_⟩ := checkpointRenderFrame cw floor fp rep room child mem
  refine ⟨⟨?_,child.file.trans fp,df,file,child.copied.trans copied,?_,?_,
    b440 ▸ live.readAt (k:=368) (by decide) (by omega),readRegs,?_,?_,by change B.toNat+592≤path.toNat; omega,
    Musl.Stdio.Exit.readableOfSpace view rd,view.symm ▸ txt.ofLoad (k₀:=vf.mem) rfl view (upper path 64 hi rd.1),
    mem ▸ checkpointEmitImage w floor fp ro dry md parsed,child.format.trans fmt⟩,ret⟩
  · unfold Musl.Fmt.Print.coreBase; rw [child.sp]; unfold coreSlot base; rw [sp]; bv_omega
  · rw [←copied]; apply gp.trans
    change memLoad vf.mem (word vf.args 2) 32=_; rw [past.child.varargs]; exact va.gpOffset
  · rw [←copied]; apply vaBase.trans
    change memLoad vf.mem (word vf.args 2+16) 64=_; rw [past.child.varargs]; have loc : Print.ap p+16=StackWords.slot p (24 : Print.Slot) := by change p.rsp-208+16=p.rsp-192; bv_omega
    exact loc ▸ va.registerArea
  · change B.toNat+592≤(Print.saveArea p).toNat; rw [sa,ar]; omega
  · change memLoad core.mem (Print.saveArea p+16) 64=path
    exact (upper _ 64 (by rw [slot,sr]; omega) slotRd.1).trans (saved.trans arg)

end ProvableZdr.Llama2c.ReadCheckpoint
