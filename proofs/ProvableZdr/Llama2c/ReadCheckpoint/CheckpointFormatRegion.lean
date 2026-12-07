import ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintHelpersRegion
import ProvableZdr.Llama2c.Musl.Stdio.PrintArrival
import ProvableZdr.Llama2c.Parts.Checkpoint.ExitB24.DryHelpers
import ProvableZdr.Llama2c.Main.Exit.TraceEdges
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempWindow
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempPrefix

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFormatRegion

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio Musl.Stdio.Formats Musl.Fmt Musl.Fmt.Print WriteRequest Llama2c.Calls
open Llama2c.Main.Exit Llama2c.Main.Exit.Trace Llama2c.BuildTokenizer.Machine Llama2c.BuildTokenizer.Machine.DiagCheck Llama2c.BuildTokenizer.Machine.PrintRegion

set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

private theorem fwritexCountLe : ∀ g, FwritexRegion.count g ≤ PrintRegion.count g := by
  intro g
  unfold FwritexRegion.count PrintRegion.count
  split <;> first | exact Nat.le_refl _ | exact Nat.zero_le _

diag_assemble_fn printf_core 572

private theorem entry_printf_core : image.entry "printf_core" = some ⟨Fn.printf_core.fn, place_printf_core⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.printf_core.fn, place_printf_core⟩)
    (i := entries.findIdx (fun e => e.fn.name == "printf_core")) rfl

private abbrev printfCoreMetaAt (i : Nat) : Prop :=
  0 < ((Fn.printf_core.ir place_printf_core).counts i).length ∧
  Fn.printf_core.code.firsts.get i + ((Fn.printf_core.ir place_printf_core).counts i).length ≤ 2166 ∧
  ((Fn.printf_core.ir place_printf_core).blocks i).any (Targets.targets PrintRegion.count "printf_core") = true

private theorem meta0 : ∀ i : Fin 144, printfCoreMetaAt (0 + i.val) := by
  unfold printfCoreMetaAt; decide +kernel

private theorem meta1 : ∀ i : Fin 144, printfCoreMetaAt (144 + i.val) := by
  unfold printfCoreMetaAt; decide +kernel

private theorem meta2 : ∀ i : Fin 144, printfCoreMetaAt (288 + i.val) := by
  unfold printfCoreMetaAt; decide +kernel

private theorem meta3 : ∀ i : Fin 140, printfCoreMetaAt (432 + i.val) := by
  unfold printfCoreMetaAt; decide +kernel

private theorem meta_printf_core : ∀ i : Fin 572, printfCoreMetaAt i.val := by
  intro i
  by_cases h0 : i.val < 144
  · simpa only [Nat.zero_add] using meta0 ⟨i.val, h0⟩
  · by_cases h1 : i.val < 288
    · have := meta1 ⟨i.val - 144, by omega⟩
      rwa [show 144 + (i.val - 144) = i.val by omega] at this
    · by_cases h2 : i.val < 432
      · have := meta2 ⟨i.val - 288, by omega⟩
        rwa [show 288 + (i.val - 288) = i.val by omega] at this
      · have := meta3 ⟨i.val - 432, by omega⟩
        rwa [show 432 + (i.val - 432) = i.val by omega] at this

private theorem decodes_printf_core :
    ∀ i : Fin 2166, DecodeOK Fn.printf_core.fn place_printf_core i.val := by
  have d01 := decodeRange_append printf_core_decodes0 printf_core_decodes1
  have d02 := decodeRange_append d01 printf_core_decodes2
  have d03 := decodeRange_append d02 printf_core_decodes3
  have d04 := decodeRange_append d03 printf_core_decodes4
  have d05 := decodeRange_append d04 printf_core_decodes5
  have d06 := decodeRange_append d05 printf_core_decodes6
  have all := decodeRange_append d06 printf_core_decodes7
  intro i
  simpa only [Nat.zero_add] using all i

private theorem fn_printf_core : CheckedFunction PrintRegion.count "printf_core" :=
  checkedFunctionOf (n := 572) (limit := 2166) entry_printf_core (Fn.printf_core.blocks_past _)
    meta_printf_core printf_core.localBlocks printf_core.guardedBlocks decodes_printf_core

/-- The 20-function lock-free `printf_core` / `__fwritex` / `__stdio_write` native region. -/
def region : NativeRegion := regionOfFunctions (count := PrintRegion.count) (by
  intro f member
  unfold PrintRegion.count at member
  split at member
  · exact checkedFunctionOfRegionMono (R := FwritexRegion.region) fwritexCountLe (by decide)
  · exact checkedFunctionOfRegionMono (R := FwritexRegion.region) fwritexCountLe (by decide)
  · exact checkedFunctionOfRegionMono (R := FwritexRegion.region) fwritexCountLe (by decide)
  · exact checkedFunctionOfRegionMono (R := FwritexRegion.region) fwritexCountLe (by decide)
  · exact checkedFunctionOfRegionMono (R := FwritexRegion.region) fwritexCountLe (by decide)
  · exact checkedFunctionOfRegionMono (R := FwritexRegion.region) fwritexCountLe (by decide)
  · exact checkedFunctionOfRegionMono (R := FwritexRegion.region) fwritexCountLe (by decide)
  · exact checkedFunctionOfRegionMono (R := FwritexRegion.region) fwritexCountLe (by decide)
  · exact fn_pad_part_0
  · exact fn_pop_arg
  · exact fn_strerror
  · exact fn_strnlen
  · exact fn_wctomb
  · exact fn_memset
  · exact fn___strerror_l
  · exact fn_memchr
  · exact fn_wcrtomb
  · exact fn___lctrans
  · exact fn___lctrans_impl
  · exact fn_printf_core
  · omega)

/-- Reflect an `ExecWithin` call inside `PrintRegion` above any outer caller stack. -/
theorem reflectCall {B t o outer resume}
    (walk : ExecWithin image B t o) (start : NativeRegion.Cursor region t)
    (empty : t.stack = []) (ret : Thread.ret image outer o = .next resume) :
    Span (B + 1) (t.withStack outer) resume := by
  obtain ⟨n, le, sw⟩ := NativeRegion.reflectCall (endAt := (· = resume)) walk start empty outer ret (.stop rfl)
  exact ⟨n, le, by simpa only [Nat.zero_add] using sw⟩

/-- Forget shutdown-walk certificates from a `Span` to recover `StepsLe`. -/
theorem spanStepsLe {n t u} (s : Span n t u) : StepsLe image n t u := by
  obtain ⟨k, le, walk⟩ := s
  refine ⟨k, le, ?_⟩
  clear le
  induction walk with
  | stop eq => cases eq; exact .zero _
  | move _ _ go _ _ ih => exact .succ go ih

private theorem entry_fprintf : image.entry "fprintf" = some ⟨Fn.fprintf.fn, place_fprintf⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.fprintf.fn, place_fprintf⟩)
    (i := entries.findIdx (fun e => e.fn.name == "fprintf")) rfl

private theorem entry_vfprintf : image.entry "vfprintf" = some ⟨Fn.vfprintf.fn, place_vfprintf⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.vfprintf.fn, place_vfprintf⟩)
    (i := entries.findIdx (fun e => e.fn.name == "vfprintf")) rfl

private noncomputable def fp0 : CheckedSite := checkedSite (b := 0) entry_fprintf
  (body := Fn.fprintf.b0 place_fprintf) rfl (by diag_local_body Fn.fprintf.b0)
  (by diag_guarded_body Fn.fprintf.b0) (by shutdown_decoder)

private noncomputable def fp1 : CheckedSite := checkedSite (b := 1) entry_fprintf
  (body := Fn.fprintf.b1 place_fprintf) rfl (by diag_local_body Fn.fprintf.b1)
  (by diag_guarded_body Fn.fprintf.b1) (by shutdown_decoder)

private noncomputable def fp2 : CheckedSite := checkedSite (b := 2) entry_fprintf
  (body := Fn.fprintf.b2 place_fprintf) rfl (by diag_local_body Fn.fprintf.b2)
  (by diag_guarded_body Fn.fprintf.b2) (by shutdown_decoder)

private noncomputable def vf0 : CheckedSite := checkedSite (b := 0) entry_vfprintf
  (body := Fn.vfprintf.b0 place_vfprintf) rfl (by diag_local_body Fn.vfprintf.b0)
  (by diag_guarded_body Fn.vfprintf.b0) (by shutdown_decoder)

private noncomputable def vf1 : CheckedSite := checkedSite (b := 1) entry_vfprintf
  (body := Fn.vfprintf.b1 place_vfprintf) rfl (by diag_local_body Fn.vfprintf.b1)
  (by diag_guarded_body Fn.vfprintf.b1) (by shutdown_decoder)

private theorem vf2Block : CheckedBlock "vfprintf" 2 (Fn.vfprintf.b2 place_vfprintf) :=
  linkedBlock (b := 2) entry_vfprintf (by diag_local_body Fn.vfprintf.b2)
    (by diag_guarded_body Fn.vfprintf.b2) (by shutdown_decoder)

private theorem vf3Block : CheckedBlock "vfprintf" 3 (Fn.vfprintf.b3 place_vfprintf) :=
  linkedBlock (b := 3) entry_vfprintf (by diag_local_body Fn.vfprintf.b3)
    (by diag_guarded_body Fn.vfprintf.b3) (by shutdown_decoder)

private theorem vf4Block : CheckedBlock "vfprintf" 4 (Fn.vfprintf.b4 place_vfprintf) :=
  linkedBlock (b := 4) entry_vfprintf (by diag_local_body Fn.vfprintf.b4)
    (by diag_guarded_body Fn.vfprintf.b4) (by shutdown_decoder)

private theorem vf5Block : CheckedBlock "vfprintf" 5 (Fn.vfprintf.b5 place_vfprintf) :=
  linkedBlock (b := 5) entry_vfprintf (by diag_local_body Fn.vfprintf.b5)
    (by diag_guarded_body Fn.vfprintf.b5) (by shutdown_decoder)

private theorem vf6Block : CheckedBlock "vfprintf" 6 (Fn.vfprintf.b6 place_vfprintf) :=
  linkedBlock (b := 6) entry_vfprintf (by diag_local_body Fn.vfprintf.b6)
    (by diag_guarded_body Fn.vfprintf.b6) (by shutdown_decoder)

private theorem vf7Block : CheckedBlock "vfprintf" 7 (Fn.vfprintf.b7 place_vfprintf) :=
  linkedBlock (b := 7) entry_vfprintf (by diag_local_body Fn.vfprintf.b7)
    (by diag_guarded_body Fn.vfprintf.b7) (by shutdown_decoder)

private theorem vf8Block : CheckedBlock "vfprintf" 8 (Fn.vfprintf.b8 place_vfprintf) :=
  linkedBlock (b := 8) entry_vfprintf (by diag_local_body Fn.vfprintf.b8)
    (by diag_guarded_body Fn.vfprintf.b8) (by shutdown_decoder)

private theorem vf9Block : CheckedBlock "vfprintf" 9 (Fn.vfprintf.b9 place_vfprintf) :=
  linkedBlock (b := 9) entry_vfprintf (by diag_local_body Fn.vfprintf.b9)
    (by diag_guarded_body Fn.vfprintf.b9) (by shutdown_decoder)

private theorem vf10Block : CheckedBlock "vfprintf" 10 (Fn.vfprintf.b10 place_vfprintf) :=
  linkedBlock (b := 10) entry_vfprintf (by diag_local_body Fn.vfprintf.b10)
    (by diag_guarded_body Fn.vfprintf.b10) (by shutdown_decoder)

private theorem fprintfEnterChecked :
    unchecked (accepts [fp0, fp1, fp2]) (.atBlock "vfprintf" 0 [some ("fprintf", 3)])
      18 false (.atBlock "fprintf" 0 []) = false := by decide +kernel

private theorem vfDryEnterChecked :
    unchecked (accepts [vf0, vf1]) (.atBlock "printf_core" 0 [some ("vfprintf", 2)])
      25 false (.atBlock "vfprintf" 0 []) = false := by decide +kernel

private theorem lookupFprintf : image.func "fprintf" = some (Fn.fprintf.ir place_fprintf) :=
  Image.func_of_entry entry_fprintf

theorem wrapperSpan {p vf : Call} {t u} (past : Print.Arrived p true vf) (callerFrames : List (Frame KernelData))
    (entered : Thread.enterFn image "fprintf" p.args p.mem callerFrames = some t)
    (reached : Thread.enterFn image "vfprintf" vf.args vf.mem (Print.frames true callerFrames) = some u) :
    Span 18 t u := by
  obtain ⟨t0, u0, enFp0, enVf0, fpSteps0⟩ := past.path
  obtain ⟨Ffp, lookFp, origFp, ptFp⟩ := originOfFunction enFp0
  cases Option.some.inj (lookupFprintf.symm.trans lookFp)
  obtain ⟨Fvf, lookVf, _, ptVf⟩ := originOfFunction enVf0
  cases Option.some.inj (Vfprintf.lookup.symm.trans lookVf)
  have fpSpan0 : Span 18 t0 u0 :=
    spanOfChecked (certifiedSites [fp0, fp1, fp2]) fpSteps0 origFp (by rw [ptFp, ptVf]; exact fprintfEnterChecked)
  have fpSpan : Span 18 (t0.withStack callerFrames) (u0.withStack (Print.frames true callerFrames)) := by
    have sp_ := fpSpan0.append callerFrames
    have st0 : t0.stack = [] := Thread.enterFn_stack_eq enFp0
    have st1 : u0.stack = Print.frames true [] := Thread.enterFn_stack_eq enVf0
    simpa only [st0, st1, List.nil_append, Print.frames, List.cons_append] using sp_
  have enFp : Thread.enterFn image "fprintf" p.args p.mem callerFrames = some (t0.withStack callerFrames) := by
    rw [Thread.enterFn_stack (stack := []) callerFrames]
    change Option.map _ (Thread.enterFn image (Print.name true) p.args p.mem []) = _
    rw [enFp0]; rfl
  have enVf : Thread.enterFn image "vfprintf" vf.args vf.mem (Print.frames true callerFrames) =
      some (u0.withStack (Print.frames true callerFrames)) := by
    rw [Thread.enterFn_stack (stack := Print.frames true []) (Print.frames true callerFrames), enVf0]; rfl
  exact Option.some.inj (enFp.symm.trans entered) ▸ Option.some.inj (enVf.symm.trans reached) ▸ fpSpan

/-- Certified `Span 1272` for `vfprintf`'s dry `printf_core` pass (`b0..b1 → printf_core → b2 → b3`). -/
theorem dryInspectedSpan {c : Call} (h : Vfprintf.DryFacts (drySpec .checkpoint) id c)
    (s : List (Frame KernelData)) :
    ∃ u o d w, Thread.enterFn image "vfprintf" c.args c.mem s = some u ∧
      Vfprintf.CoreChild c d 0 ∧ d.mem = Vfprintf.dryMem c ∧ Vfprintf.Arrived c d 2 Vfprintf.dryPC ∧
      DryResult d (coreBase d) o ∧ Vfprintf.Live c w ∧
      Span 1272 u (Vfprintf.block 3 Fn.vfprintf.b3 w o.store s) := by
  obtain ⟨t0, d, enVf0, child, mem, route0⟩ := Vfprintf.dryRoute h.room []
  have enCore0 : Thread.enterFn image "printf_core" d.args d.mem [] =
      some (Musl.Fmt.Print.block 0 Fn.printf_core.b0 d.args d.mem) := by
    rw [Thread.enterFn_of_func Vfprintf.coreLookup]; rfl
  have enCoreF : Thread.enterFn image "printf_core" d.args d.mem (Vfprintf.frame 2 Vfprintf.dryPC :: []) =
      some ((Musl.Fmt.Print.block 0 Fn.printf_core.b0 d.args d.mem).withStack [Vfprintf.frame 2 Vfprintf.dryPC]) := by
    rw [Thread.enterFn_stack (stack := []) [Vfprintf.frame 2 Vfprintf.dryPC], enCore0]; rfl
  have dryEnter0 := route0 _ enCoreF
  obtain ⟨Fvf, lookVf, origVf, ptVf⟩ := originOfFunction enVf0
  cases Option.some.inj (Vfprintf.lookup.symm.trans lookVf)
  obtain ⟨Fpc, lookPc, _, ptPc⟩ := originOfFunction enCoreF
  cases Option.some.inj (Vfprintf.coreLookup.symm.trans lookPc)
  have enterSpan0 : Span 25 t0 ((Musl.Fmt.Print.block 0 Fn.printf_core.b0 d.args d.mem).withStack [Vfprintf.frame 2 Vfprintf.dryPC]) :=
    spanOfChecked (certifiedSites [vf0, vf1]) dryEnter0 origVf (by rw [ptVf, ptPc]; exact vfDryEnterChecked)
  have enterSpan : Span 25 (t0.withStack s)
      ((Musl.Fmt.Print.block 0 Fn.printf_core.b0 d.args d.mem).withStack (Vfprintf.frame 2 Vfprintf.dryPC :: s)) := by
    have sp_ := enterSpan0.append s
    have st0 : t0.stack = [] := Thread.enterFn_stack_eq enVf0
    have st1 : ((Musl.Fmt.Print.block 0 Fn.printf_core.b0 d.args d.mem).withStack [Vfprintf.frame 2 Vfprintf.dryPC]).stack =
        [Vfprintf.frame 2 Vfprintf.dryPC] := rfl
    simpa only [st0, st1, List.nil_append, List.cons_append, Thread.withStack_withStack] using sp_
  have enVfS : Thread.enterFn image "vfprintf" c.args c.mem s = some (t0.withStack s) := by
    rw [Thread.enterFn_stack (stack := []) s, enVf0]; rfl
  have enCoreS : Thread.enterFn image "printf_core" d.args d.mem (Vfprintf.frame 2 Vfprintf.dryPC :: s) =
      some ((Musl.Fmt.Print.block 0 Fn.printf_core.b0 d.args d.mem).withStack (Vfprintf.frame 2 Vfprintf.dryPC :: s)) := by
    rw [Thread.enterFn_stack (stack := []) (Vfprintf.frame 2 Vfprintf.dryPC :: s), enCore0]; rfl
  have arrival : Vfprintf.Arrived c d 2 Vfprintf.dryPC := ⟨s, t0.withStack s, _, 25, enVfS, enCoreS, spanStepsLe enterSpan⟩
  obtain ⟨tCore, o, enCore', execDry, ok⟩ := dryWithin .checkpoint d d.args d.mem (h.entry d child mem arrival)
  have tCoreEq : tCore = Musl.Fmt.Print.block 0 Fn.printf_core.b0 d.args d.mem := Option.some.inj (enCore'.symm.trans enCore0)
  subst tCoreEq
  have retAbi := h.abi d child mem arrival o ok
  have guard : Frame.accepts (some ⟨64, Vfprintf.dryPC⟩) o.tag = true := by
    rw [retAbi.1, Vfprintf.dryGuard h.room child mem]; decide
  have retStep : Thread.ret image (Vfprintf.frame 2 Vfprintf.dryPC :: s) o =
      .next (Vfprintf.block 2 Fn.vfprintf.b2 o.values o.store s) := by
    unfold Vfprintf.frame
    rw [Thread.ret_call_of_accepts guard, Thread.enter_of_func Vfprintf.lookup]; rfl
  have drySpan : Span 1245 ((Musl.Fmt.Print.block 0 Fn.printf_core.b0 d.args d.mem).withStack (Vfprintf.frame 2 Vfprintf.dryPC :: s))
      (Vfprintf.block 2 Fn.vfprintf.b2 o.values o.store s) :=
    reflectCall execDry (NativeRegion.atFunction enCore0 (by decide) trivial) rfl retStep
  obtain ⟨w, test, live⟩ := Vfprintf.dryResult (m := o.store) (child.live retAbi) s
  rw [ok.2.1, ite_eq_right (by decide)] at test
  have b2Span : Span 2 (Vfprintf.block 2 Fn.vfprintf.b2 o.values o.store s) (Vfprintf.block 3 Fn.vfprintf.b3 w o.store s) :=
    vf2Block.edge Vfprintf.lookup (by decide) test
  exact ⟨t0.withStack s, o, d, w, enVfS, child, mem, arrival, ok, live,
    (enterSpan.trans (drySpan.trans b2Span)).mono (by decide)⟩

/-- Certified `Span 58` for `vfprintf`'s unlocked temporary-buffer route (`b3..b5 → __towrite → b6..b7 → printf_core`). -/
theorem freshRouteSpan {c m v} (r : Vfprintf.Live c v) (h : Vfprintf.FreshRoom .temporary c m)
    (s : List (Frame KernelData)) :
    ∃ inner u, Vfprintf.CoreChild c inner (Vfprintf.stream c) ∧ word inner.args 5 = 0 ∧
      inner.mem = Vfprintf.freshMem .temporary c m ∧
      Thread.enterFn image "printf_core" inner.args inner.mem
        (Vfprintf.frame (Vfprintf.OutputSite.temporary.index + 1) Vfprintf.OutputSite.temporary.pc :: s) = some u ∧
      Span 58 (Vfprintf.block 3 Fn.vfprintf.b3 v m s) u := by
  obtain ⟨x, step3, lx, bpx⟩ := Vfprintf.unlocked r s (h.file.readAt 140 4 (by decide) (by decide)) h.unlocked
  have sp3 : Span 4 (Vfprintf.block 3 Fn.vfprintf.b3 v m s) (Vfprintf.block 4 Fn.vfprintf.b4 x m s) :=
    vf3Block.edge Vfprintf.lookup (by decide) step3
  obtain ⟨y, step4, ly, bpy⟩ := Vfprintf.saveError lx bpx h.file h.error s
  rw [ite_eq_left (h.size.mpr rfl)] at step4
  have sp4 : Span 8 (Vfprintf.block 4 Fn.vfprintf.b4 x m s)
      (Vfprintf.block 5 Fn.vfprintf.b5 y (Vfprintf.flagsSaved c m) s) :=
    vf4Block.edge Vfprintf.lookup (by decide) step4
  obtain ⟨twInner, k, memTw, step5⟩ := Vfprintf.modeEnter .temporary ly bpy h.mode s
  have view := Vfprintf.modeView .temporary c (Vfprintf.flagsSaved c m)
  have access := WriteRequest.fileAccessOfSpace h.mode.file view
  have wr : Writable code (Vfprintf.modeBefore .temporary c (Vfprintf.flagsSaved c m)) (Vfprintf.coreSlot c) 8 :=
    ⟨h.mode.link.1, Accessible.of_space' view h.mode.link.2.1, fun a ha => Apart.of_space' view (h.mode.link.2.2 a ha)⟩
  have pushed := KeptBytes.store (Vfprintf.modeBefore .temporary c (Vfprintf.flagsSaved c m))
    (Vfprintf.coreSlot c) Vfprintf.OutputSite.temporary.modePC
  have guardTw : twInner.ret = Vfprintf.OutputSite.temporary.modePC := by
    unfold Call.ret; rw [k.sp, memTw]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ wr
  have preTw : Towrite.spec.pre twInner twInner.args twInner.mem := by
    refine ⟨⟨rfl, rfl⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [k.sp, memTw]; exact pushed.readable ⟨h.mode.linkRead.1, Accessible.of_space' view h.mode.linkRead.2⟩
    · rw [guardTw]; decide
    · rw [k.file, memTw]; exact WriteRequest.fileAccessOfSpace access pushed.space
    · rw [k.sp, k.file, memTw]; exact Apart.of_space' (pushed.space.trans view) h.mode.apart
  obtain ⟨tTw0, oTw, enTw0, execTw, postTw⟩ := Towrite.within twInner twInner.args twInner.mem preTw
  let twFrames := Vfprintf.frame 6 Vfprintf.OutputSite.temporary.modePC :: s
  have enTwS : Thread.enterFn image "__towrite" twInner.args twInner.mem twFrames = some (tTw0.withStack twFrames) := by
    rw [Thread.enterFn_stack (stack := []) twFrames, enTw0]; rfl
  change (Vfprintf.block 5 Fn.vfprintf.b5 y (Vfprintf.flagsSaved c m) s).blockStep image =
      .ofOption (Thread.enterFn image "__towrite" twInner.args twInner.mem twFrames) at step5
  rw [enTwS] at step5
  have sp5 : Span 11 (Vfprintf.block 5 Fn.vfprintf.b5 y (Vfprintf.flagsSaved c m) s) (tTw0.withStack twFrames) :=
    vf5Block.edge Vfprintf.lookup (by decide) step5
  have abiTw := postTw.1
  have retTwVal : oTw.store = Vfprintf.enabled .temporary c m ∧ word oTw.values 0 = 0 := by
    have value := postTw.2
    change (if Towrite.denied (memLoad twInner.mem (word twInner.args 7) 32) then _ else _) at value
    rw [k.file, memTw, h.mode.allowed] at value; exact value
  have accTw : Frame.accepts (some ⟨64, Vfprintf.OutputSite.temporary.modePC⟩) oTw.tag = true := by
    rw [abiTw.1, guardTw]; decide
  have retTwStep : Thread.ret image twFrames oTw =
      .next (Vfprintf.block 6 Fn.vfprintf.b6 oTw.values (Vfprintf.enabled .temporary c m) s) := by
    unfold twFrames Vfprintf.frame
    rw [Thread.ret_call_of_accepts accTw, Thread.enter_of_func Vfprintf.lookup, retTwVal.1]; rfl
  have spTw : Span 20 (tTw0.withStack twFrames)
      (Vfprintf.block 6 Fn.vfprintf.b6 oTw.values (Vfprintf.enabled .temporary c m) s) :=
    reflectCall execTw (NativeRegion.atFunction enTw0 (by decide) trivial) (Thread.enterFn_stack_eq enTw0) retTwStep
  have keep := abiTw.2.2
  have rx : Vfprintf.Live c oTw.values :=
    ⟨by rw [abiTw.2.1, k.sp]; unfold Vfprintf.coreSlot; bv_omega,
     keep.1.trans k.bx, keep.2.2.1.trans k.r12, keep.2.2.2.1.trans k.r13,
     keep.2.2.2.2.1.trans k.r14, keep.2.2.2.2.2.2.trans k.ctrl⟩
  have bx : word oTw.values 5 = 0 := keep.2.1.trans k.lock
  have step6Ex : ∃ z, (Vfprintf.block 6 Fn.vfprintf.b6 oTw.values (Vfprintf.enabled .temporary c m) s).blockStep image =
      .next (Vfprintf.block 7 Fn.vfprintf.b7 z (Vfprintf.enabled .temporary c m) s) ∧
      Vfprintf.Live c z ∧ word z 5 = 0 := by
    have ok0 : Value.get 64 oTw.values[0] = 0 := retTwVal.2
    rw [Thread.blockStep_enter Vfprintf.lookup, Fn.vfprintf.b6_eval, ok0]
    exact ⟨_, rfl, ⟨rx.sp, rx.stream, rx.r12, rx.r13, rx.r14, rx.ctrl⟩, bx⟩
  obtain ⟨z, step6, rz, bz⟩ := step6Ex
  have sp6 : Span 2 (Vfprintf.block 6 Fn.vfprintf.b6 oTw.values (Vfprintf.enabled .temporary c m) s)
      (Vfprintf.block 7 Fn.vfprintf.b7 z (Vfprintf.enabled .temporary c m) s) :=
    vf6Block.edge Vfprintf.lookup (by decide) step6
  obtain ⟨inner, child, lock, memInner, call7⟩ := Vfprintf.outputCall .temporary rz bz h.formatRead h.format h.link s
  have enCore : ∃ u, Thread.enterFn image "printf_core" inner.args inner.mem
      (Vfprintf.frame (Vfprintf.OutputSite.temporary.index + 1) Vfprintf.OutputSite.temporary.pc :: s) = some u := by
    rw [Thread.enterFn_of_func Vfprintf.coreLookup]; exact ⟨_, rfl⟩
  obtain ⟨u, enCore⟩ := enCore
  rw [enCore] at call7
  have sp7 : Span 6 (Vfprintf.block 7 Fn.vfprintf.b7 z (Vfprintf.enabled .temporary c m) s) u :=
    vf7Block.edge Vfprintf.lookup (by decide) call7
  exact ⟨inner, u, child, lock, memInner, enCore,
    (sp3.trans (sp4.trans (sp5.trans (spTw.trans (sp6.trans sp7))))).mono (by decide)⟩

/-- Certified `Span 7` for `vfprintf` `b8 → b9 → b10 → __stdio_write.b0`. -/
theorem flushRouteSpan {c core mid} (child : Vfprintf.CoreChild c core (Vfprintf.stream c))
    (bp : word core.args 5 = 0) (abi : core.Returns mid) (h : Vfprintf.FlushEntry c mid.store)
    (s : List (Frame KernelData)) :
    ∃ inner, Vfprintf.FlushAt c mid inner ∧ ∀ t,
      Thread.enterFn image "__stdio_write" inner.args inner.mem (Vfprintf.writeFrames s) = some t →
      Span 7 (Vfprintf.block 8 Fn.vfprintf.b8 mid.values mid.store s) t := by
  have r := child.live abi
  have first : ∃ v, (Vfprintf.block 8 Fn.vfprintf.b8 mid.values mid.store s).blockStep image =
      .next (Vfprintf.block 9 Fn.vfprintf.b9 v mid.store s) ∧
      Vfprintf.Live c v ∧ word v 5 = 0 ∧ (word v 15).setWidth 32 = (word mid.values 0).setWidth 32 := by
    rw [Thread.blockStep_enter Vfprintf.lookup, Fn.vfprintf.b8_eval]
    exact ⟨_, rfl, ⟨r.sp, r.stream, r.r12, r.r13, r.r14, r.ctrl⟩, abi.2.2.2.1.trans bp, by simp [word]⟩
  obtain ⟨v, step8, l, b, ax⟩ := first
  have sp8 : Span 1 (Vfprintf.block 8 Fn.vfprintf.b8 mid.values mid.store s)
      (Vfprintf.block 9 Fn.vfprintf.b9 v mid.store s) :=
    vf8Block.edge Vfprintf.lookup (by decide) step8
  have spv : Value.get 64 v[4] = Vfprintf.base c := l.sp
  have rd : Readable mid.store (Vfprintf.base c + 24) 8 := h.old
  have ne : memLoad mid.store (Vfprintf.base c + 24) 64 ≠ 0 := h.nonnull
  have second : ∃ w, (Vfprintf.block 9 Fn.vfprintf.b9 v mid.store s).blockStep image =
      .next (Vfprintf.block 10 Fn.vfprintf.b10 w mid.store s) ∧
      Vfprintf.Live c w ∧ word w 5 = 0 ∧ (word w 15).setWidth 32 = (word mid.values 0).setWidth 32 := by
    rw [Thread.blockStep_enter Vfprintf.lookup, Fn.vfprintf.b9_eval, spv, ite_eq_left rd]
    simp only [cmpSpec_ZF, beq_iff_eq, ite_eq_right ne]
    exact ⟨_, rfl, ⟨l.sp, l.stream, l.r12, l.r13, l.r14, l.ctrl⟩, b, ax⟩
  obtain ⟨w, step9, live, lock, val⟩ := second
  have sp9 : Span 2 (Vfprintf.block 9 Fn.vfprintf.b9 v mid.store s)
      (Vfprintf.block 10 Fn.vfprintf.b10 w mid.store s) :=
    vf9Block.edge Vfprintf.lookup (by decide) step9
  obtain ⟨inner, k, call10⟩ := Vfprintf.writerDispatch live h.file h.target h.push s
  have keep := k.saved
  refine ⟨inner, ⟨k.stack, k.file, k.source, k.count, keep.1.trans live.stream, keep.2.1.trans lock,
    keep.2.2.1.trans live.r12, keep.2.2.2.1.trans live.r13, keep.2.2.2.2.1.trans live.r14,
    by rw [keep.2.2.2.2.2.1]; exact val, keep.2.2.2.2.2.2.trans live.ctrl, k.memory⟩, ?_⟩
  intro t entered
  rw [entered] at call10
  exact sp8.trans (sp9.trans (vf10Block.edge Vfprintf.lookup (by decide) call10))


end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFormatRegion
