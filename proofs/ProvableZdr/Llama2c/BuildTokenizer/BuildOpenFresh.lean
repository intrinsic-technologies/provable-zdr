import ProvableZdr.Llama2c.BuildTokenizer.BuildOpenCore
import ProvableZdr.Llama2c.Musl.Fmt.Print.SprintfOrient

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Musl.Fmt Musl.Fmt.Print Musl.Fmt.Scan Llama2c.Calls
attribute [local irreducible] X86Proofs.memStore X86Proofs.memLoad
set_option maxRecDepth 7000

private theorem clearAllowed (flags : BitVec 32) (ok : Towrite.denied flags=false) :
    Towrite.denied (flags &&& 0xffffffdf)=false := by
  unfold Towrite.denied at ok ⊢
  change (flags.setWidth 8 &&& 8#8 != 0)=false at ok
  simp only [BitVec.setWidth_and,BitVec.and_assoc,BitVec.reduceSetWidth,BitVec.reduceAnd]
  exact ok

/-- The real stderr header and a disjoint wrapper stack admit musl's
    80-byte temporary-buffer branch after successful format inspection. -/
theorem openFreshRoom {v : Call} {B m} (sep : Sep m B 1328 (Vfprintf.stream v) 232)
    (sp : v.rsp=B+808#64) (rep : FileRep m (Vfprintf.stream v) .stderr)
    (format : memLoad m (B+416#64) 64=word v.args 6) : Vfprintf.FreshRoom .temporary v m := by
  have fr := sep.left
  have f := sep.right
  have base : Vfprintf.base v=B+400#64 := by unfold Vfprintf.base; rw [sp]; bv_omega
  have link : Vfprintf.coreSlot v=B+392#64 := by unfold Vfprintf.coreSlot; rw [base]; bv_omega
  have old : Vfprintf.oldBuffer v=B+424#64 := by unfold Vfprintf.oldBuffer; rw [base]; bv_omega
  have err : Vfprintf.errSlot v=B+412#64 := by unfold Vfprintf.errSlot; rw [base]; bv_omega
  have fmt : Vfprintf.savedFormat v=B+416#64 := by unfold Vfprintf.savedFormat; rw [base]; bv_omega
  have flagSpace : Memory.space (Vfprintf.flagsSaved v m)=Memory.space m := by
    simp only [Vfprintf.flagsSaved,Vfprintf.cleared,space_memStore]
  have readySpace : Memory.space (Vfprintf.enabled .temporary v m)=Memory.space m := by
    simp only [Vfprintf.enabled,Vfprintf.modeResult,Towrite.win,Towrite.asWriter,Towrite.markMode,Vfprintf.modeLink,
      Vfprintf.modeBefore,Vfprintf.temporary,Vfprintf.flagsSaved,Vfprintf.cleared,space_memStore]
  refine ⟨⟨f.read,f.write,f.injective⟩,rep.lock,err ▸ fr.wrL rfl (by decide),?_,by intro h; contradiction,?_,?_,?_,?_⟩
  · exact ⟨fun _ => rfl,fun _ => rep.size⟩
  · have access := f.ofSpace flagSpace
    refine ⟨⟨access.read,access.write,access.injective⟩,link ▸ fr.rdL flagSpace (by decide),
      link ▸ fr.wrL flagSpace (by decide),fun _ => old ▸ fr.wrL flagSpace (by decide),?_,?_⟩
    · rw [link]; apply Apart.of_space' flagSpace
      exact fr.apartOut sep.apart.symm 392 8 (by decide) (by decide) |>.symm
    · have ok := clearAllowed _ (Fwritex.outputAllowed rep (.inr rfl))
      change Towrite.denied (memLoad m (Vfprintf.stream v) 32 &&& 0xffffffdf#32)=false at ok
      unfold Vfprintf.modeLink Vfprintf.modeBefore Vfprintf.temporary Vfprintf.flagsSaved Vfprintf.cleared
      scan_simp [link,old,err,sep.symm.outA0,f.skipA0L,f.hit0L,ok]
  · rw [fmt]; exact fr.rdL readySpace (by decide)
  · rw [fmt]
    unfold Vfprintf.enabled Vfprintf.modeResult Towrite.win Towrite.asWriter Towrite.markMode Vfprintf.modeLink
      Vfprintf.modeBefore Vfprintf.temporary Vfprintf.flagsSaved Vfprintf.cleared
    scan_simp [old,link,err,fr.skipL,sep.out,sep.outB0,format]
  · rw [link]; exact fr.wrL readySpace (by decide)

end ProvableZdr.Llama2c.BuildTokenizer.Build
