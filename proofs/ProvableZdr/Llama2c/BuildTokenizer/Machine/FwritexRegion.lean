import ProvableZdr.Llama2c.BuildTokenizer.Machine.DiagnosticCheck
import ProvableZdr.Llama2c.Img.Fn.__fwritex
import ProvableZdr.Llama2c.Img.Fn.__stdio_write
import ProvableZdr.Llama2c.Img.Fn.__stdout_write
import ProvableZdr.Llama2c.Img.Fn.__towrite
import ProvableZdr.Llama2c.Img.Fn.memcpy
import ProvableZdr.Llama2c.Img.Fn.sn_write
import ProvableZdr.Llama2c.Img.Fn.__syscall_ret
import ProvableZdr.Llama2c.Img.Fn.__errno_location
import ProvableZdr.Llama2c.Img.Fn.fwrite
import ProvableZdr.Llama2c.Img.Fn.build_tokenizer
import ProvableZdr.Llama2c.BuildTokenizer.Machine.ShortMessage

/-! Certified `NativeRegion` for the lock-free `__fwritex` / `__stdio_write`
closure (8 functions, 66 blocks), plus the unlocked `fwrite` entry/return
blocks and `build_tokenizer.b22`, upgrading `shortMessagePrefix` (112 steps)
and `fwriteReturn` (57 steps) to `Span` without DFS over `__fwritex` or
`__stdio_write`. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine.FwritexRegion

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio PipeWrite WriteRequest Llama2c.Calls Llama2c.Main.Exit Llama2c.Main.Exit.Trace
open DiagCheck

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

def count : Sym → Nat
  | "__fwritex" => 18
  | "__stdio_write" => 17
  | "__stdout_write" => 7
  | "__towrite" => 3
  | "memcpy" => 8
  | "sn_write" => 8
  | "__syscall_ret" => 4
  | "__errno_location" => 1
  | _ => 0

diag_certify_fn __fwritex 18
diag_certify_fn __stdio_write 17
diag_certify_fn __stdout_write 7
diag_certify_fn __towrite 3
diag_certify_fn memcpy 8
diag_certify_fn sn_write 8
diag_certify_fn __syscall_ret 4
diag_certify_fn __errno_location 1

private theorem entry___fwritex : image.entry "__fwritex" = some ⟨Fn.__fwritex.fn, place___fwritex⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.__fwritex.fn, place___fwritex⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__fwritex")) rfl

private theorem entry___stdio_write : image.entry "__stdio_write" = some ⟨Fn.__stdio_write.fn, place___stdio_write⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.__stdio_write.fn, place___stdio_write⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__stdio_write")) rfl

private theorem entry___stdout_write : image.entry "__stdout_write" = some ⟨Fn.__stdout_write.fn, place___stdout_write⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.__stdout_write.fn, place___stdout_write⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__stdout_write")) rfl

private theorem entry___towrite : image.entry "__towrite" = some ⟨Fn.__towrite.fn, place___towrite⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.__towrite.fn, place___towrite⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__towrite")) rfl

private theorem entry_memcpy : image.entry "memcpy" = some ⟨Fn.memcpy.fn, place_memcpy⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.memcpy.fn, place_memcpy⟩)
    (i := entries.findIdx (fun e => e.fn.name == "memcpy")) rfl

private theorem entry_sn_write : image.entry "sn_write" = some ⟨Fn.sn_write.fn, place_sn_write⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.sn_write.fn, place_sn_write⟩)
    (i := entries.findIdx (fun e => e.fn.name == "sn_write")) rfl

private theorem entry___syscall_ret : image.entry "__syscall_ret" = some ⟨Fn.__syscall_ret.fn, place___syscall_ret⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.__syscall_ret.fn, place___syscall_ret⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__syscall_ret")) rfl

private theorem entry___errno_location : image.entry "__errno_location" = some ⟨Fn.__errno_location.fn, place___errno_location⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.__errno_location.fn, place___errno_location⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__errno_location")) rfl

private theorem fn___fwritex : CheckedFunction count "__fwritex" :=
  checkedFunctionOf (n := 18) (limit := 66) entry___fwritex (Fn.__fwritex.blocks_past _)
    (by decide +kernel) __fwritex.localBlocks __fwritex.guardedBlocks (by shutdown_decoder)

private theorem fn___stdio_write : CheckedFunction count "__stdio_write" :=
  checkedFunctionOf (n := 17) (limit := 78) entry___stdio_write (Fn.__stdio_write.blocks_past _)
    (by decide +kernel) __stdio_write.localBlocks __stdio_write.guardedBlocks (by shutdown_decoder)

private theorem fn___stdout_write : CheckedFunction count "__stdout_write" :=
  checkedFunctionOf (n := 7) (limit := 22) entry___stdout_write (Fn.__stdout_write.blocks_past _)
    (by decide +kernel) __stdout_write.localBlocks __stdout_write.guardedBlocks (by shutdown_decoder)

private theorem fn___towrite : CheckedFunction count "__towrite" :=
  checkedFunctionOf (n := 3) (limit := 23) entry___towrite (Fn.__towrite.blocks_past _)
    (by decide +kernel) __towrite.localBlocks __towrite.guardedBlocks (by shutdown_decoder)

private theorem fn_memcpy : CheckedFunction count "memcpy" :=
  checkedFunctionOf (n := 8) (limit := 18) entry_memcpy (Fn.memcpy.blocks_past _)
    (by decide +kernel) memcpy.localBlocks memcpy.guardedBlocks (by shutdown_decoder)

private theorem fn_sn_write : CheckedFunction count "sn_write" :=
  checkedFunctionOf (n := 8) (limit := 52) entry_sn_write (Fn.sn_write.blocks_past _)
    (by decide +kernel) sn_write.localBlocks sn_write.guardedBlocks (by shutdown_decoder)

private theorem fn___syscall_ret : CheckedFunction count "__syscall_ret" :=
  checkedFunctionOf (n := 4) (limit := 13) entry___syscall_ret (Fn.__syscall_ret.blocks_past _)
    (by decide +kernel) __syscall_ret.localBlocks __syscall_ret.guardedBlocks (by shutdown_decoder)

private theorem fn___errno_location : CheckedFunction count "__errno_location" :=
  checkedFunctionOf (n := 1) (limit := 3) entry___errno_location (Fn.__errno_location.blocks_past _)
    (by decide +kernel) __errno_location.localBlocks __errno_location.guardedBlocks (by shutdown_decoder)

/-- The lock-free `__fwritex` / `__stdio_write` native region. -/
def region : NativeRegion := regionOfFunctions (count := count) (by
  intro f member
  unfold count at member
  split at member
  · exact fn___fwritex
  · exact fn___stdio_write
  · exact fn___stdout_write
  · exact fn___towrite
  · exact fn_memcpy
  · exact fn_sn_write
  · exact fn___syscall_ret
  · exact fn___errno_location
  · omega)

private theorem entry_fwrite : image.entry "fwrite" = some ⟨Fn.fwrite.fn, place_fwrite⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.fwrite.fn, place_fwrite⟩)
    (i := entries.findIdx (fun e => e.fn.name == "fwrite")) rfl

private theorem entry_build_tokenizer : image.entry "build_tokenizer" = some ⟨Fn.build_tokenizer.fn, place_build_tokenizer⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.build_tokenizer.fn, place_build_tokenizer⟩)
    (i := entries.findIdx (fun e => e.fn.name == "build_tokenizer")) rfl

private theorem b22Checked : CheckedBlock "build_tokenizer" 22 (Fn.build_tokenizer.b22 place_build_tokenizer) :=
  linkedBlock (b := 22) entry_build_tokenizer (by diag_local_body Fn.build_tokenizer.b22)
    (by diag_guarded_body Fn.build_tokenizer.b22) (by shutdown_decoder)

private noncomputable def fwrite0 : CheckedSite := checkedSite (b := 0) entry_fwrite
  (body := Fn.fwrite.b0 place_fwrite) rfl (by diag_local_body Fn.fwrite.b0)
  (by diag_guarded_body Fn.fwrite.b0) (by shutdown_decoder)

private noncomputable def fwrite1 : CheckedSite := checkedSite (b := 1) entry_fwrite
  (body := Fn.fwrite.b1 place_fwrite) rfl (by diag_local_body Fn.fwrite.b1)
  (by diag_guarded_body Fn.fwrite.b1) (by shutdown_decoder)

private noncomputable def fwrite2 : CheckedSite := checkedSite (b := 2) entry_fwrite
  (body := Fn.fwrite.b2 place_fwrite) rfl (by diag_local_body Fn.fwrite.b2)
  (by diag_guarded_body Fn.fwrite.b2) (by shutdown_decoder)

private noncomputable def fwrite3 : CheckedSite := checkedSite (b := 3) entry_fwrite
  (body := Fn.fwrite.b3 place_fwrite) rfl (by diag_local_body Fn.fwrite.b3)
  (by diag_guarded_body Fn.fwrite.b3) (by shutdown_decoder)

private noncomputable def fwrite4 : CheckedSite := checkedSite (b := 4) entry_fwrite
  (body := Fn.fwrite.b4 place_fwrite) rfl (by diag_local_body Fn.fwrite.b4)
  (by diag_guarded_body Fn.fwrite.b4) (by shutdown_decoder)

private noncomputable def fwrite5 : CheckedSite := checkedSite (b := 5) entry_fwrite
  (body := Fn.fwrite.b5 place_fwrite) rfl (by diag_local_body Fn.fwrite.b5)
  (by diag_guarded_body Fn.fwrite.b5) (by shutdown_decoder)

private noncomputable def fwrite6 : CheckedSite := checkedSite (b := 6) entry_fwrite
  (body := Fn.fwrite.b6 place_fwrite) rfl (by diag_local_body Fn.fwrite.b6)
  (by diag_guarded_body Fn.fwrite.b6) (by shutdown_decoder)

private noncomputable def fwriteEnterSites : List CheckedSite := [fwrite0, fwrite1, fwrite2]
private noncomputable def fwriteReturnSites : List CheckedSite := [fwrite3, fwrite4, fwrite5, fwrite6]

private theorem fwriteEnterChecked :
    unchecked (accepts fwriteEnterSites) (.atBlock "__fwritex" 0 [some ("fwrite", 3)])
      22 false (.atBlock "fwrite" 0 []) = false := by decide +kernel

private theorem fwriteReturnChecked :
    unchecked (accepts fwriteReturnSites) (.atBlock "build_tokenizer" 23 [])
      17 false (.atBlock "fwrite" 3 [some ("build_tokenizer", 23)]) = false := by decide +kernel

/-- Reflect any `StepsLe` inside `FwritexRegion` (starting from an empty inner
    stack) above an arbitrary caller stack `outer`. -/
theorem reflectPrefix {n t u} (start : NativeRegion.Cursor region t) (empty : t.stack = [])
    (steps : StepsLe image n t u) (outer : List (Frame KernelData)) :
    Span n (t.withStack outer) (u.withStack (u.stack ++ outer)) := by
  obtain ⟨k, le, walk⟩ := steps
  have ref := NativeRegion.reflectSteps (endAt := (· = u.withStack (u.stack ++ outer))) (k := 0)
    walk start outer (fun _ => .stop rfl)
  rw [empty, List.nil_append] at ref
  exact ⟨k, le, by simpa only [Nat.zero_add] using ref⟩

/-- Reflect an `ExecWithin image 39` return of `__stdio_write` b12 into `Span 40`
    above an arbitrary caller stack `outer`. -/
theorem writevReturnSpan {v m o outer resume}
    (walk : ExecWithin image 39 (WriteRequest.block 12 Fn.__stdio_write.b12 v m []) o)
    (ret : Thread.ret image outer o = .next resume) :
    Span 40 (WriteRequest.block 12 Fn.__stdio_write.b12 v m outer) resume := by
  have en := Thread.enter_of_blocks WriteRequest.lookup (b := 12)
    (body := Fn.__stdio_write.b12 place___stdio_write) rfl v m []
  have cur : NativeRegion.Cursor region (WriteRequest.block 12 Fn.__stdio_write.b12 v m []) :=
    NativeRegion.atBlock en (by decide) trivial
  obtain ⟨n, le, sw⟩ := NativeRegion.reflectCall (endAt := (· = resume)) walk cur rfl outer ret (.stop rfl)
  exact ⟨n, le, by simpa only [Nat.zero_add, Thread.withStack] using sw⟩

/-- Certified `Span 112` from `build_tokenizer.b22` through `fwrite` and
    `__fwritex` to `__stdio_write` b11. -/
theorem shortMessageSpan (v : Regs) (m : KernelData) (outer : Build.Frames) {above : Nat}
    (window : Window m (word v 4) 2216 above) (floor : 0x419000 ≤ (word v 4).toNat - 2216)
    (rep : FileRep m stderr .stderr) (read : Readable m 0x416fc0 8) (global : memLoad m 0x416fc0 64 = stderr) :
    ∃ (c core writer : Call) (w regs : Regs), c.mem = Build.pushed v m 0x404505 ∧ c.rsp = Build.slot v ∧ c.ret = 0x404505 ∧
      RegistersKeptBut [1,2,4,6,7] v c.args ∧ Fwrite.fp c = stderr ∧ Fwrite.src c = 0x41306a ∧
      Fwrite.width c = 1 ∧ word c.args 2 = 12 ∧
      DirectWriterAt 0x41306a 12 c core writer ∧
      Span 112 (Build.block 22 Fn.build_tokenizer.b22 v m outer)
        (block 11 Fn.__stdio_write.b11 w (prepared writer) (Fwrite.frames (Build.frames 23 0x404505 outer))) ∧
      (block 11 Fn.__stdio_write.b11 w (prepared writer) (Fwrite.frames (Build.frames 23 0x404505 outer))).blockStep image =
        .kernel regs (prepared writer) (.block "__stdio_write" 11 12 (Fwrite.frames (Build.frames 23 0x404505 outer))) ∧
      Request writer 2 (iovAddr writer) (iovCount writer) (buffered writer + WriteRequest.count writer) regs := by
  have push : Writable code m (Build.slot v) 8 := window.writeAt (k := 8) (by decide) (by decide)
  obtain ⟨args, call, literal, width, items, file, sp, kept⟩ := Build.shortMessage v m outer read push
  let c : Call := ⟨args, Build.pushed v m 0x404505⟩
  have slot : c.rsp = Build.slot v := sp
  have frame : KeptBytes m c.mem [(Build.slot v, 8)] := KeptBytes.store ..
  have same : FileRep c.mem stderr .stderr := by
    apply Llama2c.ReadCheckpoint.diagnosticKeepFile rep (fileAccessOf rep window.injective) frame
    intro z member
    obtain rfl := List.mem_singleton.mp member
    apply window.apartOut (k := 8) (by decide) (by omega) rep.readable.1
    right
    change 0x417020 + 232 ≤ (word v 4).toNat - 8
    omega
  have win : Window c.mem c.rsp 2208 8 := slot ▸
    ((window.lower (d := 8) (by decide)).shrink (Nat.le_refl _) (by omega)).of_space frame.space
  have bottom : 0x419000 ≤ c.rsp.toNat - 2208 := by
    rw [slot, show (Build.slot v).toNat = (word v 4).toNat - 8 from window.at_ (by decide : 8 ≤ 2216)]
    omega
  have hw : Fwrite.width c = 1 := width
  have hn : word c.args 2 = 12 := items
  have total : Fwrite.total c = 12 := by rw [Fwrite.total, hw, hn]; rfl
  have pc : c.ret = 0x404505 := by
    unfold Call.ret; rw [slot]; exact memLoad_memStore_kernel code m _ (by decide) (by decide) _ push
  have wSmall := win.shrink (below' := 176) (above' := 8) (by decide) (by decide)
  have low : stderr.toNat + Musl.Stdio.fileBytes ≤ c.rsp.toNat - 176 := by
    change 0x417020 + 232 ≤ c.rsp.toNat - 176; omega
  have entry := Llama2c.ReadCheckpoint.StateConstructor.stderrEntry wSmall (by decide) low same (file.trans global)
  let callerFrames := Build.frames 23 0x404505 outer
  obtain ⟨t0, core, en0, child, enterCore0⟩ := Fwrite.enter c entry []
  have h := Llama2c.ReadCheckpoint.StateConstructor.stderrCore wSmall (by decide) low same (file.trans global) (total ▸ by decide) child
  have ef := Fwritex.setupFrame core
  have fAccess := WriteRequest.fileAccessOfSpace h.entry.file ef.space
  obtain ⟨u0, v0, start0, front0, reg0, rax0⟩ := Fwritex.setupEntry h.entry h.allowed []
  obtain ⟨x0, test0, live0, _⟩ := Fwritex.choose reg0 fAccess []
  rw [rax0, ite_eq_left h.overflow] at test0
  have restore := h.entry.exitSetup h.ret
  obtain ⟨writer, tail0, jump0⟩ := Fwritex.tail live0 restore fAccess false h.target []
  have winW : Window writer.mem writer.rsp 112 (8 + 64) := by
    rw [tail0.stack, child.sp, tail0.memory]
    exact (wSmall.lower (d := 64) (by decide)).of_space (ef.space.trans child.frame.space)
  have writerLow : stderr.toNat + Musl.Stdio.fileBytes ≤ writer.rsp.toNat - 112 := by
    have pos : (c.rsp - 64).toNat = c.rsp.toNat - 64 := wSmall.at_ (k := 64) (by decide)
    rw [tail0.stack, show core.rsp = c.rsp - 64 from child.sp, pos, Nat.sub_sub]; exact low
  have input := h.writerInput tail0 winW (by decide) writerLow
  have wrep : FileRep writer.mem (WriteRequest.file writer) .stderr := by
    rw [tail0.memory, show WriteRequest.file writer = Fwritex.fp core from tail0.file]; exact h.rep
  have retW : writer.ret = core.ret := by
    unfold Call.ret; rw [tail0.memory, tail0.stack]
    simpa [Fwritex.spills, StackWords.readSaved, StackWords.slot] using restore.saved 0 (by decide)
  have emptyW : WriteRequest.pos writer = WriteRequest.base writer := (Llama2c.ReadCheckpoint.stderrBounds wrep).1
  have vec : WriteRequest.entries writer = [⟨(0x41306a : BitVec 64).toNat, (12 : BitVec 64).toNat⟩] := by
    simp only [WriteRequest.entries, ite_eq_left emptyW, WriteRequest.callerVec,
      show WriteRequest.bytes writer = 0x41306a from tail0.source.trans (child.source.trans literal),
      show WriteRequest.count writer = 12 from tail0.count.trans (child.count.trans total)]
  obtain ⟨b0, y0, regs0, entered0, through0, sys0, req0⟩ := WriteRequest.request writer input []
  rw [show Fwritex.writer false = "__stdio_write" from rfl, entered0] at jump0
  have u0_frames : Thread.enterFn image "__fwritex" core.args core.mem (Fwrite.frames []) = some (u0.withStack (Fwrite.frames [])) := by
    rw [Thread.enterFn_stack (stack := []) (Fwrite.frames []), start0]; rfl
  have fwSteps : StepsLe image 22 t0 (u0.withStack (Fwrite.frames [])) := enterCore0 _ u0_frames
  obtain ⟨Ffw, lookFw, origFw, ptFw⟩ := originOfFunction en0
  cases Option.some.inj (Fwrite.lookup.symm.trans lookFw)
  obtain ⟨Ffx, lookFx, _, ptFx⟩ := originOfFunction u0_frames
  cases Option.some.inj (Fwritex.lookup.symm.trans lookFx)
  have fwSpan0 : Span 22 t0 (u0.withStack (Fwrite.frames [])) :=
    spanOfChecked (certifiedSites fwriteEnterSites) fwSteps origFw (by rw [ptFw, ptFx]; exact fwriteEnterChecked)
  have fwSpan : Span 22 (t0.withStack callerFrames) (u0.withStack (Fwrite.frames callerFrames)) := by
    have sp_ := fwSpan0.append callerFrames
    have st0 : t0.stack = [] := Thread.enterFn_stack_eq en0
    have st1 : (u0.withStack (Fwrite.frames [])).stack = Fwrite.frames [] := rfl
    simpa only [st0, st1, List.nil_append, Fwrite.frames, List.cons_append, Thread.withStack_withStack] using sp_
  have routed0 : StepsLe image 85 u0 (block 11 Fn.__stdio_write.b11 y0 (prepared writer) []) :=
    (((front0.trans (StepsLe.blockAt Fwritex.lookup test0 (by decide : max 1 (Fn.__fwritex.counts 1).length ≤ 4))).trans
      (StepsLe.blockAt Fwritex.lookup jump0 (by decide : max 1 (Fn.__fwritex.counts 10).length ≤ 10))).trans
      through0).mono (by decide)
  have fxSpan : Span 85 (u0.withStack (Fwrite.frames callerFrames))
      (block 11 Fn.__stdio_write.b11 y0 (prepared writer) (Fwrite.frames callerFrames)) := by
    have sp_ := reflectPrefix (NativeRegion.atFunction start0 (by decide) trivial)
      (Thread.enterFn_stack_eq start0) routed0 (Fwrite.frames callerFrames)
    simpa only [List.nil_append, Thread.withStack] using sp_
  have enFull : Thread.enterFn image "fwrite" args (Build.pushed v m 0x404505) callerFrames =
      some (t0.withStack callerFrames) := by
    rw [Thread.enterFn_stack (stack := []) callerFrames, en0]; rfl
  rw [enFull] at call
  have b22Steps : StepsLe image 5 (Build.block 22 Fn.build_tokenizer.b22 v m outer) (t0.withStack callerFrames) :=
    StepsLe.blockAt Build.lookup call (by decide : max 1 (Fn.build_tokenizer.counts 22).length ≤ 5)
  have b22Span : Span 5 (Build.block 22 Fn.build_tokenizer.b22 v m outer) (t0.withStack callerFrames) :=
    b22Checked.span Build.lookup b22Steps (by decide)
  have sysFull : (block 11 Fn.__stdio_write.b11 y0 (prepared writer) (Fwrite.frames callerFrames)).blockStep image =
      .kernel regs0 (prepared writer) (.block "__stdio_write" 11 12 (Fwrite.frames callerFrames)) := by
    rw [Thread.blockStep_enter WriteRequest.lookup, Fn.__stdio_write.b11_eval, Thread.transfer_call_sys] at sys0 ⊢
    cases sys0; rfl
  exact ⟨c, core, writer, y0, regs0, rfl, slot, pc, kept, file.trans global, literal, hw, hn,
    ⟨entry, child, tail0, restore, input, wrep, vec, retW ▸ h.ret.2⟩,
    (b22Span.trans (fwSpan.trans fxSpan)).mono (by decide), sysFull, req0⟩

/-- Certified `Span 57` from `__stdio_write` b12 through `fwrite` RET to
    `build_tokenizer.b23`. -/
theorem fwriteReturnSpan {c core writer fd id tid before raw kernel resumed v o}
    (outer : Build.Frames) (pc : c.ret = 0x404505)
    (frame : FwriteFrame c core writer) (scratch : Scratch writer)
    (post : PipeWrite.Post writer fd id tid before raw kernel resumed v o)
    (path : ExecWithin image 39 (block 12 Fn.__stdio_write.b12 v resumed []) o) :
    ∃ result, c.Returns result ∧ result.store = o.store ∧
      word result.values 0 = Fwrite.resultItems c (word o.values 0) ∧
      Span 57 (block 12 Fn.__stdio_write.b12 v resumed (Fwrite.frames (Build.frames 23 0x404505 outer)))
        (Build.block 23 Fn.build_tokenizer.b23 result.values result.store outer) := by
  have saved := (frame.outer.exitFrame frame.entry frame.ret).kept (Fwritex.setupFrame core) frame.setup
  obtain ⟨view, load⟩ := post.keeps scratch
  have space := view.trans (congrArg Memory.space frame.inner.memory)
  have exit_ : Fgets.ExitFrame c o.store := by
    refine ⟨fun i hi => ⟨(saved.read i hi).1, Accessible.of_space' space (saved.read i hi).2⟩, ?_, saved.low⟩
    intro i hi
    have eqn := load (StackWords.slot c i) 64 (saved.read i hi).1 (frame.writerAway i hi)
    rw [frame.inner.memory] at eqn
    exact eqn.trans (saved.saved i hi)
  have abi := frame.inner.returned frame.restore post.returned.abi
  have amount : (word o.values 0).toNat ≤ (Fwrite.total c).toNat := by
    rw [post.returned.result]
    split
    · exact Nat.zero_le _
    · rw [show WriteRequest.count writer = Fwritex.count core from frame.inner.count, Fwritex.count, frame.outer.count]
      exact Nat.le_refl _
  obtain ⟨result, final, ret, value, memory⟩ := Fwrite.finish (frame.outer.resume abi) exit_ amount
  let callerFrames := Build.frames 23 0x404505 outer
  have sp1 : Span 40 (block 12 Fn.__stdio_write.b12 v resumed (Fwrite.frames callerFrames))
      (Fwrite.block 3 Fn.fwrite.b3 o.values o.store callerFrames) :=
    writevReturnSpan path (Fwrite.returnStep frame.outer frame.entry abi callerFrames)
  have pop0 : Thread.ret image (Build.frames 23 0x404505 []) result =
      .next (Build.block 23 Fn.build_tokenizer.b23 result.values result.store []) := by
    rw [Build.frames, Thread.ret_call, ret.1, pc, ite_eq_left (by decide), Thread.enter_of_func Build.lookup]
    rfl
  obtain ⟨k, z, hk, stepsF, lastF⟩ := final.under rfl (Build.frames 23 0x404505 [])
  have fwSteps0 : StepsLe image 17 (Fwrite.block 3 Fn.fwrite.b3 o.values o.store (Build.frames 23 0x404505 []))
      (Build.block 23 Fn.build_tokenizer.b23 result.values result.store []) :=
    ⟨k + 1, by omega, stepsF.trans (.succ (lastF.trans pop0) (.zero _))⟩
  have en3 := Thread.enter_of_blocks Fwrite.lookup (b := 3) (body := Fn.fwrite.b3 place_fwrite) rfl
    o.values o.store (Build.frames 23 0x404505 [])
  have sp2_0 : Span 17 (Fwrite.block 3 Fn.fwrite.b3 o.values o.store (Build.frames 23 0x404505 []))
      (Build.block 23 Fn.build_tokenizer.b23 result.values result.store []) :=
    spanOfChecked (certifiedSites fwriteReturnSites) fwSteps0 (originOfEnter en3).1 fwriteReturnChecked
  have sp2 : Span 17 (Fwrite.block 3 Fn.fwrite.b3 o.values o.store callerFrames)
      (Build.block 23 Fn.build_tokenizer.b23 result.values result.store outer) := by
    simpa only [Build.frames, List.cons_append, List.nil_append, Thread.withStack] using sp2_0.append outer
  exact ⟨result, ret, memory, value, sp1.trans sp2⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine.FwritexRegion
