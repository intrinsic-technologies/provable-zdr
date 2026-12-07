import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointWriterLanding
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFormatterLanding
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfPipeReturn
import ProvableZdr.Llama2c.Musl.Stdio.PrintCall

namespace ProvableZdr.Llama2c.ReadCheckpoint

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio Llama2c.Calls Spec Composition Composition.CallLegs Llama2c.Main.Exit Llama2c.Main.Exit.Trace ProvableZdr.Llama2c.RunState.Machine

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

private theorem entry_fprintf : image.entry "fprintf" = some ⟨Fn.fprintf.fn, place_fprintf⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.fprintf.fn, place_fprintf⟩)
    (i := entries.findIdx (fun e => e.fn.name == "fprintf")) rfl

private theorem entry_vfprintf : image.entry "vfprintf" = some ⟨Fn.vfprintf.fn, place_vfprintf⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.vfprintf.fn, place_vfprintf⟩)
    (i := entries.findIdx (fun e => e.fn.name == "vfprintf")) rfl

private noncomputable def fp3 : CheckedSite := checkedSite (b:=3) entry_fprintf
  (body:=Fn.fprintf.b3 place_fprintf) rfl (by local_instructions Fn.fprintf.b3)
  (by guarded_ops Fn.fprintf.b3) (by shutdown_decoder)

private noncomputable def vf11 : CheckedSite := checkedSite (b:=11) entry_vfprintf
  (body:=Fn.vfprintf.b11 place_vfprintf) rfl (by local_instructions Fn.vfprintf.b11)
  (by guarded_ops Fn.vfprintf.b11) (by shutdown_decoder)

private noncomputable def vf12 : CheckedSite := checkedSite (b:=12) entry_vfprintf
  (body:=Fn.vfprintf.b12 place_vfprintf) rfl (by local_instructions Fn.vfprintf.b12)
  (by guarded_ops Fn.vfprintf.b12) (by shutdown_decoder)

private noncomputable def vf13 : CheckedSite := checkedSite (b:=13) entry_vfprintf
  (body:=Fn.vfprintf.b13 place_vfprintf) rfl (by local_instructions Fn.vfprintf.b13)
  (by guarded_ops Fn.vfprintf.b13) (by shutdown_decoder)

private noncomputable def vf14 : CheckedSite := checkedSite (b:=14) entry_vfprintf
  (body:=Fn.vfprintf.b14 place_vfprintf) rfl (by local_instructions Fn.vfprintf.b14)
  (by guarded_ops Fn.vfprintf.b14) (by shutdown_decoder)

private noncomputable def vf23 : CheckedSite := checkedSite (b:=23) entry_vfprintf
  (body:=Fn.vfprintf.b23 place_vfprintf) rfl (by local_instructions Fn.vfprintf.b23)
  (by guarded_ops Fn.vfprintf.b23) (by shutdown_decoder)

private theorem fprintfReturnChecked :
    unchecked (accepts [fp3]) (.atBlock "read_checkpoint" 26 [])
      3 false (.atBlock "fprintf" 3 [some ("read_checkpoint", 26)]) = false := by decide +kernel

private theorem vfFlushValChecked :
    unchecked (accepts [vf11, vf23]) (.atBlock "vfprintf" 12 [])
      4 false (.atBlock "vfprintf" 11 []) = false := by decide +kernel

private theorem vfFinishChecked :
    unchecked (accepts [vf14]) (.atBlock "fprintf" 3 [])
      10 false (.atBlock "vfprintf" 14 [some ("fprintf", 3)]) = false := by decide +kernel

private theorem lookupFprintf : image.func "fprintf" = some (Fn.fprintf.ir place_fprintf) :=
  Image.func_of_entry entry_fprintf

/-- The accepted writev reply executes both formatter returns and restores the
    reader at b26, with the actual fprintf return word. -/
theorem checkpointFormatterReturn {p vf : Call} {mid writer fd id tid before raw k m w o}
    (outer : List (Frame KernelData)) (entry : Print.Entry p) (past : Print.Arrived p true vf)
    (pc : p.ret = 0x402122) (flush : Vfprintf.FlushAt vf mid writer)
    (push : Writable code mid.store (Vfprintf.coreSlot vf) 8)
    (post : PipeWrite.Post writer fd id tid before raw k m w o)
    (walk39 : ExecWithin image 39 (WriteRequest.block 12 Fn.__stdio_write.b12 w m []) o)
    (file : FileAccess o.store (Vfprintf.stream vf)) (rd : Readable o.store (Vfprintf.oldBuffer vf) 8)
    (foot : Vfprintf.OutputFooter vf (Vfprintf.unbuffer vf o.store))
    (retRd : Readable (Vfprintf.restored vf (Vfprintf.unbuffer vf o.store)) p.rsp 8)
    (retWord : memLoad (Vfprintf.restored vf (Vfprintf.unbuffer vf o.store)) p.rsp 64 = p.ret) :
    ∃ result out, vf.Returns result ∧ result.store = Vfprintf.restored vf (Vfprintf.unbuffer vf o.store) ∧
      p.Returns out ∧ out.store = result.store ∧ word out.values 0 = word result.values 0 ∧
      Span 72 (WriteRequest.block 12 Fn.__stdio_write.b12 w m
          (Vfprintf.writeFrames (Print.frames true (frames 26 0x402122 outer))))
        (ReadCheckpoint.block 26 (Fn.read_checkpoint.b26 place_read_checkpoint) out.values out.store outer) := by
  let callerFrames := frames 26 0x402122 outer
  let vfFrames := Print.frames true callerFrames
  obtain ⟨_, live11, lock11, _⟩ := flush.resume push post.returned.abi vfFrames
  have firstReturn := (flush.resume push post.returned.abi []).1
  obtain ⟨k0,z0,bound,go,last⟩ := walk39.under rfl (Vfprintf.writeFrames [])
  have steps0 : StepsLe image 40 (WriteRequest.block 12 Fn.__stdio_write.b12 w m (Vfprintf.writeFrames []))
      (Vfprintf.block 11 Fn.vfprintf.b11 o.values o.store []) :=
    ⟨k0+1,by omega,go.trans (.succ (last.trans firstReturn) (.zero _))⟩
  have enters := Thread.enter_of_blocks WriteRequest.lookup (b:=12) (body:=Fn.__stdio_write.b12 place___stdio_write)
    rfl w m (Vfprintf.writeFrames [])
  have firstSpan := spanOfChecked (certifiedSites (WriterReturnSites.sites ++ CloseSites.sites)) steps0 (originOfEnter enters).1 (by
    exact (by decide +kernel : unchecked (accepts (WriterReturnSites.sites ++ CloseSites.sites)) (.atBlock "vfprintf" 11 []) 40 false
      (.atBlock "__stdio_write" 12 [some ("vfprintf",11)]) = false))
  have spWrite : Span 40 (WriteRequest.block 12 Fn.__stdio_write.b12 w m (Vfprintf.writeFrames vfFrames))
      (Vfprintf.block 11 Fn.vfprintf.b11 o.values o.store vfFrames) := by
    simpa only [Vfprintf.writeFrames, List.nil_append, List.cons_append, Thread.withStack] using firstSpan.append vfFrames
  obtain ⟨x12, valSteps0, live12, lock12, _⟩ := Vfprintf.flushValueSteps live11 lock11 file
  have en11 := Thread.enter_of_blocks Vfprintf.lookup (b := 11) (body := Fn.vfprintf.b11 place_vfprintf) rfl
    o.values o.store []
  have sp11_0 : Span 4 (Vfprintf.block 11 Fn.vfprintf.b11 o.values o.store [])
      (Vfprintf.block 12 Fn.vfprintf.b12 x12 o.store []) :=
    spanOfChecked (certifiedSites [vf11, vf23]) valSteps0 (originOfEnter en11).1 vfFlushValChecked
  have sp11 : Span 4 (Vfprintf.block 11 Fn.vfprintf.b11 o.values o.store vfFrames)
      (Vfprintf.block 12 Fn.vfprintf.b12 x12 o.store vfFrames) := by
    simpa only [List.nil_append, Thread.withStack] using sp11_0.append vfFrames
  obtain ⟨x13, step12_0, live13, lock13, _⟩ := Vfprintf.undoTemporary live12 lock12 file rd
  have step12 : (Vfprintf.block 12 Fn.vfprintf.b12 x12 o.store vfFrames).blockStep image =
      .next (Vfprintf.block 13 Fn.vfprintf.b13 x13 (Vfprintf.unbuffer vf o.store) vfFrames) := by
    have h := Thread.blockStep_append_next step12_0 vfFrames
    simpa only [List.nil_append, Thread.withStack] using h
  have sp12 : Span 6 (Vfprintf.block 12 Fn.vfprintf.b12 x12 o.store vfFrames)
      (Vfprintf.block 13 Fn.vfprintf.b13 x13 (Vfprintf.unbuffer vf o.store) vfFrames) :=
    (vf12.checked Vfprintf.lookup rfl).edge Vfprintf.lookup (by decide) step12
  obtain ⟨x14, step13, live14, _⟩ := Vfprintf.sticky live13 lock13 foot.file foot.error vfFrames
  have sp13 : Span 9 (Vfprintf.block 13 Fn.vfprintf.b13 x13 (Vfprintf.unbuffer vf o.store) vfFrames)
      (Vfprintf.block 14 Fn.vfprintf.b14 x14 (Vfprintf.restored vf (Vfprintf.unbuffer vf o.store)) vfFrames) :=
    (vf13.checked Vfprintf.lookup rfl).edge Vfprintf.lookup (by decide) step13
  obtain ⟨result, exec14, abiVf, _, storeVf⟩ := Vfprintf.finish foot.footer live14.sp live14.ctrl
  obtain ⟨out, execFp3, abiFp, valFp, storeFp⟩ := Print.finish past.child abiVf (storeVf ▸ retRd) (storeVf ▸ retWord) (pc ▸ (by decide))
  have popVf0 := Print.Child.retStep entry past.child abiVf []
  obtain ⟨k14, z14, hk14, steps14, last14⟩ := exec14.under rfl (Print.frames true [])
  have steps14_0 : StepsLe image 10
      (Vfprintf.block 14 Fn.vfprintf.b14 x14 (Vfprintf.restored vf (Vfprintf.unbuffer vf o.store)) (Print.frames true []))
      (Print.retBlock true result.values result.store []) :=
    ⟨k14 + 1, by omega, steps14.trans (.succ (last14.trans popVf0) (.zero _))⟩
  have en14 := Thread.enter_of_blocks Vfprintf.lookup (b := 14) (body := Fn.vfprintf.b14 place_vfprintf) rfl
    x14 (Vfprintf.restored vf (Vfprintf.unbuffer vf o.store)) (Print.frames true [])
  have sp14_0 : Span 10
      (Vfprintf.block 14 Fn.vfprintf.b14 x14 (Vfprintf.restored vf (Vfprintf.unbuffer vf o.store)) (Print.frames true []))
      (Print.retBlock true result.values result.store []) :=
    spanOfChecked (certifiedSites [vf14]) steps14_0 (originOfEnter en14).1 vfFinishChecked
  have sp14 : Span 10
      (Vfprintf.block 14 Fn.vfprintf.b14 x14 (Vfprintf.restored vf (Vfprintf.unbuffer vf o.store)) vfFrames)
      (Print.retBlock true result.values result.store callerFrames) := by
    simpa only [vfFrames, Vfprintf.block, Print.retBlock, Print.block, Print.frames, List.cons_append, List.nil_append, Thread.withStack] using sp14_0.append callerFrames
  have popFp0 : Thread.ret image (frames 26 0x402122 []) out =
      .next (ReadCheckpoint.block 26 (Fn.read_checkpoint.b26 place_read_checkpoint) out.values out.store []) := by
    rw [ReadCheckpoint.frames, Thread.ret_call, abiFp.1, pc, ite_eq_left (by decide), Thread.enter_of_func ReadCheckpoint.lookup]
    rfl
  obtain ⟨k3, z3, hk3, steps3, last3⟩ := execFp3.under rfl (frames 26 0x402122 [])
  have steps3_0 : StepsLe image 3
      (Print.retBlock true result.values result.store (frames 26 0x402122 []))
      (ReadCheckpoint.block 26 (Fn.read_checkpoint.b26 place_read_checkpoint) out.values out.store []) :=
    ⟨k3 + 1, by omega, steps3.trans (.succ (last3.trans popFp0) (.zero _))⟩
  have enFp3 := Thread.enter_of_blocks lookupFprintf (b := 3) (body := Fn.fprintf.b3 place_fprintf) rfl
    result.values result.store (frames 26 0x402122 [])
  have spFp3_0 : Span 3
      (Print.retBlock true result.values result.store (frames 26 0x402122 []))
      (ReadCheckpoint.block 26 (Fn.read_checkpoint.b26 place_read_checkpoint) out.values out.store []) :=
    spanOfChecked (certifiedSites [fp3]) steps3_0 (originOfEnter enFp3).1 fprintfReturnChecked
  have spFp3 : Span 3
      (Print.retBlock true result.values result.store callerFrames)
      (ReadCheckpoint.block 26 (Fn.read_checkpoint.b26 place_read_checkpoint) out.values out.store outer) := by
    simpa only [callerFrames, ReadCheckpoint.block, Print.retBlock, Print.block, ReadCheckpoint.frames, List.cons_append, List.nil_append, Thread.withStack] using spFp3_0.append outer
  exact ⟨result, out, abiVf, storeVf, abiFp, storeFp, valFp,
    spWrite.trans (sp11.trans (sp12.trans (sp13.trans (sp14.trans spFp3))))⟩

end ProvableZdr.Llama2c.ReadCheckpoint
