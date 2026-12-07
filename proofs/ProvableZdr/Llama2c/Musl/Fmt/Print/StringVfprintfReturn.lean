import ProvableZdr.Llama2c.Musl.Fmt.Print.StringReturnFrame
import ProvableZdr.Llama2c.Musl.Fmt.Print.StringEmitCall

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio Stdio.Formats

attribute [local irreducible] X86Proofs.memLoad X86Proofs.memStore

theorem snVfReturn {c : PrintCall} {vf core : Call} {mid after_ : Output}
    (h : SprintfEntry c) (a : SnCore c core) (links : SnReturnFrame c vf core)
    (sp : vf.rsp=stringBase c+808#64) (stream : Vfprintf.stream vf=stringFile (stringBase c))
    (fin : SnFinal (stringBase c) (output c).1 (payload c).length core mid.store)
    (flushed : SnFlushed (stringBase c) (output c).1 (payload c) mid.store after_.store)
    (live : Vfprintf.Live vf after_.values) (lock : word after_.values 5=0)
    (val : (word after_.values 15).setWidth 32=(word mid.values 0).setWidth 32)
    (count : word mid.values 0=u64 (payload c).length) :
    Runs 28 (Vfprintf.block 11 Fn.vfprintf.b11 after_.values after_.store) (fun o =>
      vf.Returns o ∧ ProvableZdr.Llama2c.CString o.store (output c).1 (payload c) ∧
      word o.values 0=u64 (payload c).length ∧ KeptBytes core.mem o.store (stringChildWrites c)) := by
  let B := stringBase c
  let D := (output c).1
  let L := (payload c).length
  have fr : Region core.mem B 1328 := a.file.frame
  have low := fr.low
  have before := fin.kept.trans flushed.kept
  have rf := fr.ofSpace before.space
  have stack : Vfprintf.base vf=B+400#64 := by unfold Vfprintf.base; rw [sp]; change _=stringBase c+400#64; bv_omega
  have old : Vfprintf.oldBuffer vf=B+424#64 := by unfold Vfprintf.oldBuffer; rw [stack]; bv_omega
  have err : Vfprintf.errSlot vf=B+412#64 := by unfold Vfprintf.errSlot; rw [stack]; bv_omega
  have file : FileAccess after_.store (Vfprintf.stream vf) := by
    rw [stream]; have sub := rf.sub 848 232 (by decide) (by decide); exact ⟨sub.read,sub.write,sub.injective⟩
  have undo := Vfprintf.undoFrame vf file
  have last := KeptBytes.store (Vfprintf.unbuffer vf after_.store) (Vfprintf.stream vf)
    (memLoad (Vfprintf.unbuffer vf after_.store) (Vfprintf.stream vf) 32 ||| memLoad (Vfprintf.unbuffer vf after_.store) (Vfprintf.errSlot vf) 32)
  have ext := undo.extend last (a:=Vfprintf.stream vf) (n:=fileBytes) (by simp)
    (Nat.le_refl _) (by change _+4≤_+232; omega) file.read.1
  have eff := (bodyEffects (D:=D) (L:=L) low).append (flushEffects low)
  have ex : SnEffects B D L [(Vfprintf.stream vf,fileBytes)] := by
    intro w hw; obtain rfl := List.mem_singleton.mp hw; rw [stream]
    change _ ∨ _ ∨ (B.toNat+832≤(stringFile B).toNat ∧ (stringFile B).toNat+232≤B.toNat+1080) ∨ _
    exact .inr (.inr (.inl ⟨by sn_arith low,by sn_arith low⟩))
  have kept := before.trans ext
  have total := eff.append ex
  have foot : Vfprintf.OutputFooter vf (Vfprintf.unbuffer vf after_.store) :=
    ⟨WriteRequest.fileAccessOfSpace file undo.space,undo.readable (err ▸ rf.readAt 412 4 (by decide) (by decide)),
     total.footer fr a.file.out a.file.apart sp links.footer kept⟩
  obtain ⟨o,run,abi,mem,ax⟩ := Vfprintf.tempReturn live lock file (old ▸ rf.readAt 424 8 (by decide) (by decide)) foot
  have nz : field after_.store (Vfprintf.stream vf) 40 64≠0 := by
    rw [stream,flushed.pos]; intro z
    have eq := congrArg BitVec.toNat z
    change (snBuffer B).toNat=0 at eq; revert eq; sn_arith low
  have flags := flushed.flags.trans fin.flags
  change memLoad after_.store (B+848#64) 32=0 at flags
  have streamB : Vfprintf.stream vf=stringFile B := stream
  have quiet : memLoad (Vfprintf.unbuffer vf after_.store) (Vfprintf.stream vf) 32=0 := by
    unfold Vfprintf.unbuffer
    scan_simp [streamB,stringFile,rf.skipL,flags]
  have result : word o.values 0=u64 L := by
    rw [ax,Vfprintf.status,quiet,Vfprintf.flushValue,ite_eq_right nz,val,count,narrowCount]
    exact widenCount (by have bound := a.file.bound; unfold intMax; omega)
  have data := flushedString (before.readable a.file.out.read) (payloadNonzero h) flushed.data flushed.nul
  refine ⟨o,run,abi,?_,result,mem ▸ total.childWrites low a.file.out.low kept⟩
  rw [mem]; apply stringAfterWrites data ext
  intro w hw; obtain rfl := List.mem_singleton.mp hw
  rw [stream]; exact (rf.apartOut (Apart.of_space' before.space a.file.apart) 848 232 (by decide) (by decide))

end ProvableZdr.Llama2c.Musl.Fmt.Print
