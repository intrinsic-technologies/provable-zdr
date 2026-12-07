import ProvableZdr.Llama2c.ChatLoop.Decode.ScanRoom
import ProvableZdr.Llama2c.Musl.Fmt.Interface
import ProvableZdr.Llama2c.ChatLoop.Decode.ScanConstants

namespace ProvableZdr.Llama2c.ChatLoop.Decode.Scan
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.chat Musl.Fmt
open Compute.Greedy (Site)
open ForwardSite (lookup)
open Musl.Stdio.Formats (ScanPiece)
set_option maxRecDepth 13000

noncomputable def activation (s : Site) (bos : Bool) (v : Regs) (m : KernelData) (piece : ScanPiece) : ScanCall :=
  ⟨call s bos v m,piece⟩

theorem prepared {s v m p} (h : Input s v m p) (bos : Bool)
    (df : v[22].get 1=0) (nonnull : 0<(Filter.pointer s v).toNat)
    (table : Musl.Fmt.Scan.TableAt m) (tableApart : Apart m tableBase 477 (bottom v) 1224) :
    let a := activation s bos v m p
    sscanfSpec.pre a a.args a.mem := by
  let a := activation s bos v m p
  have fr := callFrame s bos v m
  have sp : a.rsp=word v 4-8 := rfl
  have base : a.rsp-BitVec.ofNat 64 sscanfFrame=bottom v := by rw [sp]; unfold bottom sscanfFrame; bv_omega
  have src : word a.args 7=Filter.pointer s v := by cases s <;> rfl
  have out : word a.args 2=word v 4+96 := h.dest
  have text := Trinkle.unchangedString h.text fr (outsideSlots h.room h.textApart s bos)
  have format := Trinkle.unchangedString h.format fr (outsideSlots h.room h.formatApart s bos)
  have local_ := localGuards h.room
  have rd := h.room.readAt 1112 8 (by decide) (by decide)
  rw [pushAddr] at rd
  have code : (pc s bos).toNat<Memory.userLimit := by cases s <;> cases bos <;> decide +kernel
  have ra : a.ret=pc s bos := ret local_.2.2.2
  have destination := h.room.writeAt 1216 1 (by decide) (by decide)
  have own := h.room.apartAt 1216 1 0 1120 (by decide) (by decide) (by decide) (by decide) (by decide)
  have apart := h.room.apartOut h.textApart 1216 1 (by decide) (by decide)
  rw [plus v 96] at destination own apart
  simp only [BitVec.add_zero] at own
  have pos := toNat_add_ofNat h.room.read.1 (by decide : 1216<1224)
  rw [plus v 96] at pos
  have destPos : 0<(word a.args 2).toNat := out ▸ (pos ▸ (by omega : 0<(bottom v).toNat+1216))
  have awayStack {p len} (away : Apart m p len (bottom v) 1224) :
      Apart a.mem p len (a.rsp-BitVec.ofNat 64 sscanfFrame) (sscanfFrame+8) := by
    rw [base]
    have stack := h.room.apartOut away 0 1120 (by decide) (by decide)
    simp only [BitVec.add_zero] at stack
    exact Apart.of_space' fr.space stack
  have fmtDst := h.room.apartOut h.formatApart 1216 1 (by decide) (by decide)
  rw [plus v 96] at fmtDst
  refine ⟨⟨rfl,rfl⟩,⟨sp ▸ fr.readable rd,ra ▸ code⟩,scannerRoom h.room s bos,df,src ▸ text,src ▸ nonnull,
    rfl,format,rfl,out ▸ fr.writable destination,destPos,?_,?_,?_,awayStack h.formatApart,
    out ▸ Apart.of_space' fr.space fmtDst,tableAfterWrites table fr (outsideSlots h.room tableApart s bos),awayStack tableApart⟩
  · rw [src,out]; exact Apart.of_space' fr.space apart
  · rw [src]; exact awayStack h.textApart
  · rw [out,base]; exact Apart.of_space' fr.space own

/-- The scanner execution needed at this particular hardware activation. -/
def Runs (a : ScanCall) (bound : Nat) : Prop :=
  ∃ t o, Thread.enterFn Img.image "sscanf" a.args a.mem []=some t ∧
    ExecWithin Img.image bound t o ∧ sscanfSpec.post a o

/-- Run B2's scanner contract at each linked hardware call and check the
    continuation. The result and the frame refer to the concrete stack byte RSP+96. -/
theorem scan {bound : Nat} {s v m p} (h : Input s v m p) (bos : Bool)
    (callee : Runs (activation s bos v m p) bound) :
    let c := call s bos v m
    ∃ o : Output Value KernelData Reg.count,
      StepsLe Img.image (9+bound) (scanBlock s bos v m) (after s bos o.values o.store) ∧
      Musl.Stdio.Formats.SscanfResult p (word v 4+96) c o ∧ word o.values 4=word v 4 ∧ o.values[22]=v[22] ∧
      KeptBytes c.mem o.store [(word v 4+96,1),(bottom v,sscanfFrame)] ∧
      KeptBytes m o.store ((slots s bos v++[(word v 4-8,8)])++[(word v 4+96,1),(bottom v,sscanfFrame)]) := by
  let c := call s bos v m
  let a := activation s bos v m p
  obtain ⟨d,w64,w72,push⟩ := localGuards h.room
  have symbol : (scanBlock s bos v m).fn="chat" := by cases bos <;> rfl
  have stack : (scanBlock s bos v m).stack=[] := by cases bos <;> rfl
  have localStep := setup s bos d w64 w72 push
  have step : (scanBlock s bos v m).blockStep Img.image=.ofOption (Thread.enterFn Img.image "sscanf" a.args a.mem
      (.call (scanBlock s bos v m).fn (label s bos) (some ⟨64,pc s bos⟩)::(scanBlock s bos v m).stack)) := by
    rw [symbol,stack]; exact localStep
  let site : FnSpec KernelData := {
    Ctx := Unit
    pre := fun _ u n => u=a.args ∧ n=a.mem
    post := fun _ o => sscanfSpec.post a o }
  have atSite : SatisfiesWithin Img.image "sscanf" site (fun _ => bound) := by
    rintro _ _ _ ⟨rfl,rfl⟩
    exact callee
  obtain ⟨o,post,back⟩ := StepsLe.call (S:=site) (c:=()) (t:=scanBlock s bos v m) atSite (symbol ▸ lookup) step ⟨rfl,rfl⟩
  simp only [symbol,stack] at back
  obtain ⟨result,frame⟩ := post
  have pcEq : a.ret=pc s bos := ret push
  have accept : Frame.accepts (some ⟨64,pc s bos⟩) o.tag=true := by rw [result.1.1,pcEq]; simp
  have target : (ir Img.place_chat).blocks (label s bos)=some (body s bos) := by cases s <;> cases bos <;> rfl
  have enter : Thread.enter Img.image "chat" (label s bos) o.values o.store []=some (after s bos o.values o.store) :=
    Thread.enter_of_blocks lookup target ..
  have go := back _ accept enter
  have out : word c.args 2=word v 4+96 := h.dest
  have sp : c.rsp=word v 4-8 := rfl
  have base : c.rsp-BitVec.ofNat 64 sscanfFrame=bottom v := by rw [sp]; unfold bottom sscanfFrame; bv_omega
  change KeptBytes c.mem o.store [(word c.args 2,1),(c.rsp-BitVec.ofNat 64 sscanfFrame,sscanfFrame)] at frame
  change Musl.Stdio.Formats.SscanfResult p (word c.args 2) c o at result
  rw [out,base] at frame
  have cost : max 1 ((counts (scanBlock s bos v m).label).length-(scanBlock s bos v m).index)≤8 := by
    cases s <;> cases bos
    · change max 1 (counts 71).length≤8; decide
    · change max 1 (counts 84).length≤8; decide
    · change max 1 (counts 58).length≤8; decide
    · change max 1 (counts 96).length≤8; decide
  have df : o.values[22]=v[22] := by
    cases s <;> cases bos <;> exact Basic.Direction.steps Basic.Direction.frozen lookup (by rfl) go
  exact ⟨o,go.mono (by change max 1 ((counts _).length-_) + (bound+1)≤9+bound; omega),out ▸ result,
    result.1.2.1.trans (sp ▸ BitVec.sub_add_cancel ..),df,frame,(callFrame s bos v m).trans frame⟩

end ProvableZdr.Llama2c.ChatLoop.Decode.Scan
