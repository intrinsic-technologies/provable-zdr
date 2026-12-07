import ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintHelpersRegion
import ProvableZdr.Llama2c.BuildTokenizer.Machine.OpenMessageWritev
import ProvableZdr.Llama2c.BuildTokenizer.Machine.OpenMessageReply
import ProvableZdr.Llama2c.Img.Fn.fprintf
import ProvableZdr.Llama2c.Img.Fn.vfprintf
import ProvableZdr.Llama2c.Img.Fn.build_tokenizer

/-! Certified `NativeRegion` for the 20-function lock-free `printf_core` /
`__fwritex` / `__stdio_write` closure, plus `build_tokenizer.b24`, `fprintf`
(`b0..b3`), and the 16 unlocked blocks of `vfprintf` (`b0..b14, b23`).
Upgrades both `openMessageWritevFramed` (`Span 16348`, block 24 to
`__stdio_write.b11`) and the return after `writev` (`Span 72`,
`__stdio_write.b12` through `vfprintf` and `fprintf` to `build_tokenizer.b25`). -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintRegion

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio Musl.Stdio.Formats Musl.Fmt Musl.Fmt.Print PipeWrite WriteRequest Llama2c.Calls Mallocng
open Llama2c.Main.Exit Llama2c.Main.Exit.Trace DiagCheck

set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

private theorem fwritexCountLe : ∀ g, FwritexRegion.count g ≤ count g := by
  intro g
  unfold FwritexRegion.count count
  split <;> first | exact Nat.le_refl _ | exact Nat.zero_le _

diag_assemble_fn printf_core 572

private theorem entry_printf_core : image.entry "printf_core" = some ⟨Fn.printf_core.fn, place_printf_core⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.printf_core.fn, place_printf_core⟩)
    (i := entries.findIdx (fun e => e.fn.name == "printf_core")) rfl

private abbrev printfCoreMetaAt (i : Nat) : Prop :=
  0 < ((Fn.printf_core.ir place_printf_core).counts i).length ∧
  Fn.printf_core.code.firsts.get i + ((Fn.printf_core.ir place_printf_core).counts i).length ≤ 2166 ∧
  ((Fn.printf_core.ir place_printf_core).blocks i).any (Targets.targets count "printf_core") = true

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

private theorem fn_printf_core : CheckedFunction count "printf_core" :=
  checkedFunctionOf (n := 572) (limit := 2166) entry_printf_core (Fn.printf_core.blocks_past _)
    meta_printf_core printf_core.localBlocks printf_core.guardedBlocks decodes_printf_core

/-- The 20-function lock-free `printf_core` / `__fwritex` / `__stdio_write` native region. -/
def region : NativeRegion := regionOfFunctions (count := count) (by
  intro f member
  unfold count at member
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

private theorem entry_build_tokenizer : image.entry "build_tokenizer" = some ⟨Fn.build_tokenizer.fn, place_build_tokenizer⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.build_tokenizer.fn, place_build_tokenizer⟩)
    (i := entries.findIdx (fun e => e.fn.name == "build_tokenizer")) rfl

private theorem entry_fprintf : image.entry "fprintf" = some ⟨Fn.fprintf.fn, place_fprintf⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.fprintf.fn, place_fprintf⟩)
    (i := entries.findIdx (fun e => e.fn.name == "fprintf")) rfl

private theorem entry_vfprintf : image.entry "vfprintf" = some ⟨Fn.vfprintf.fn, place_vfprintf⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.vfprintf.fn, place_vfprintf⟩)
    (i := entries.findIdx (fun e => e.fn.name == "vfprintf")) rfl

private theorem b24Block : CheckedBlock "build_tokenizer" 24 (Fn.build_tokenizer.b24 place_build_tokenizer) :=
  linkedBlock (b := 24) entry_build_tokenizer (by diag_local_body Fn.build_tokenizer.b24)
    (by diag_guarded_body Fn.build_tokenizer.b24) (by shutdown_decoder)

private noncomputable def fp0 : CheckedSite := checkedSite (b := 0) entry_fprintf
  (body := Fn.fprintf.b0 place_fprintf) rfl (by diag_local_body Fn.fprintf.b0)
  (by diag_guarded_body Fn.fprintf.b0) (by shutdown_decoder)

private noncomputable def fp1 : CheckedSite := checkedSite (b := 1) entry_fprintf
  (body := Fn.fprintf.b1 place_fprintf) rfl (by diag_local_body Fn.fprintf.b1)
  (by diag_guarded_body Fn.fprintf.b1) (by shutdown_decoder)

private noncomputable def fp2 : CheckedSite := checkedSite (b := 2) entry_fprintf
  (body := Fn.fprintf.b2 place_fprintf) rfl (by diag_local_body Fn.fprintf.b2)
  (by diag_guarded_body Fn.fprintf.b2) (by shutdown_decoder)

private noncomputable def fp3 : CheckedSite := checkedSite (b := 3) entry_fprintf
  (body := Fn.fprintf.b3 place_fprintf) rfl (by diag_local_body Fn.fprintf.b3)
  (by diag_guarded_body Fn.fprintf.b3) (by shutdown_decoder)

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

private noncomputable def vf11 : CheckedSite := checkedSite (b := 11) entry_vfprintf
  (body := Fn.vfprintf.b11 place_vfprintf) rfl (by diag_local_body Fn.vfprintf.b11)
  (by diag_guarded_body Fn.vfprintf.b11) (by shutdown_decoder)

private theorem vf12Block : CheckedBlock "vfprintf" 12 (Fn.vfprintf.b12 place_vfprintf) :=
  linkedBlock (b := 12) entry_vfprintf (by diag_local_body Fn.vfprintf.b12)
    (by diag_guarded_body Fn.vfprintf.b12) (by shutdown_decoder)

private theorem vf13Block : CheckedBlock "vfprintf" 13 (Fn.vfprintf.b13 place_vfprintf) :=
  linkedBlock (b := 13) entry_vfprintf (by diag_local_body Fn.vfprintf.b13)
    (by diag_guarded_body Fn.vfprintf.b13) (by shutdown_decoder)

private noncomputable def vf14 : CheckedSite := checkedSite (b := 14) entry_vfprintf
  (body := Fn.vfprintf.b14 place_vfprintf) rfl (by diag_local_body Fn.vfprintf.b14)
  (by diag_guarded_body Fn.vfprintf.b14) (by shutdown_decoder)

private noncomputable def vf23 : CheckedSite := checkedSite (b := 23) entry_vfprintf
  (body := Fn.vfprintf.b23 place_vfprintf) rfl (by diag_local_body Fn.vfprintf.b23)
  (by diag_guarded_body Fn.vfprintf.b23) (by shutdown_decoder)

private theorem fprintfEnterChecked :
    unchecked (accepts [fp0, fp1, fp2]) (.atBlock "vfprintf" 0 [some ("fprintf", 3)])
      18 false (.atBlock "fprintf" 0 []) = false := by decide +kernel

private theorem fprintfReturnChecked :
    unchecked (accepts [fp3]) (.atBlock "build_tokenizer" 25 [])
      3 false (.atBlock "fprintf" 3 [some ("build_tokenizer", 25)]) = false := by decide +kernel

private theorem vfDryEnterChecked :
    unchecked (accepts [vf0, vf1]) (.atBlock "printf_core" 0 [some ("vfprintf", 2)])
      25 false (.atBlock "vfprintf" 0 []) = false := by decide +kernel

private theorem vfFlushValChecked :
    unchecked (accepts [vf11, vf23]) (.atBlock "vfprintf" 12 [])
      4 false (.atBlock "vfprintf" 11 []) = false := by decide +kernel

private theorem vfFinishChecked :
    unchecked (accepts [vf14]) (.atBlock "fprintf" 3 [])
      10 false (.atBlock "vfprintf" 14 [some ("fprintf", 3)]) = false := by decide +kernel

private theorem lookupFprintf : image.func "fprintf" = some (Fn.fprintf.ir place_fprintf) :=
  Image.func_of_entry entry_fprintf

/-- Certified `Span 23` from `build_tokenizer.b24` through `fprintf` to `vfprintf.b0`. -/
private theorem openArrivalSpan (v : Regs) (m : KernelData) (outer : Build.Frames) {above}
    (win : Window m (word v 4) 232 above) (ref : Readable m 0x416fc0 8) (stderr_ : memLoad m 0x416fc0 64 = stderr) :
    ∃ p vf t, Print.Entry p ∧ Print.Arrived p true vf ∧ p.mem = Build.pushed v m 0x404525 ∧
      p.rsp = Build.slot v ∧ p.ret = 0x404525 ∧ word p.args 2 = word v 3 ∧
      RegistersKeptBut [0,2,4,6,7] v p.args ∧ word vf.args 7 = stderr ∧ word vf.args 6 = 0x413058 ∧
      word vf.args 2 = Print.ap p ∧
      Thread.enterFn image "vfprintf" vf.args vf.mem (Print.frames true (Build.frames 25 0x404525 outer)) = some t ∧
      Span 23 (Build.block 24 Fn.build_tokenizer.b24 v m outer) t := by
  have wr : Writable code m (Build.slot v) 8 := win.writeAt (k := 8) (by decide) (by decide)
  obtain ⟨a, call, file, fmt, path, al, sp, kept⟩ := Build.openMessage v m outer ref wr
  let p : Call := ⟨a, Build.pushed v m 0x404525⟩
  have push : KeptBytes m p.mem [(Build.slot v, 8)] := KeptBytes.store ..
  have next := win.of_space push.space
  have region_ : Musl.Fmt.Region p.mem (word v 4 - 232) 232 := ⟨next.readAt (k := 232) (by decide) (by omega),
    next.writeAt (k := 232) (by decide) (by decide), fun l r _ _ => next.injective l r trivial trivial⟩
  have pc : p.ret = 0x404525 := by
    change memLoad (Build.pushed v m 0x404525) (word a 4) 64 = _
    rw [sp]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ wr
  have addr : p.rsp = Build.slot v := sp
  have read : Readable p.mem p.rsp 8 := addr ▸ next.readAt (k := 8) (by decide) (by omega)
  have entry := Llama2c.ChatLoop.Guide.printFrame (p := p) region_ sp al ⟨read, pc ▸ (by decide)⟩
  obtain ⟨vf, past⟩ := Print.arrival entry true
  obtain ⟨t0, u0, enFp0, enVf0, fpSteps0⟩ := past.path
  obtain ⟨Ffp, lookFp, origFp, ptFp⟩ := originOfFunction enFp0
  cases Option.some.inj (lookupFprintf.symm.trans lookFp)
  obtain ⟨Fvf, lookVf, _, ptVf⟩ := originOfFunction enVf0
  cases Option.some.inj (Vfprintf.lookup.symm.trans lookVf)
  have fpSpan0 : Span 18 t0 u0 :=
    spanOfChecked (certifiedSites [fp0, fp1, fp2]) fpSteps0 origFp (by rw [ptFp, ptVf]; exact fprintfEnterChecked)
  let callerFrames := Build.frames 25 0x404525 outer
  have fpSpan : Span 18 (t0.withStack callerFrames) (u0.withStack (Print.frames true callerFrames)) := by
    have sp_ := fpSpan0.append callerFrames
    have st0 : t0.stack = [] := Thread.enterFn_stack_eq enFp0
    have st1 : u0.stack = Print.frames true [] := Thread.enterFn_stack_eq enVf0
    simpa only [st0, st1, List.nil_append, Print.frames, List.cons_append] using sp_
  have enFp : Thread.enterFn image "fprintf" a (Build.pushed v m 0x404525) callerFrames = some (t0.withStack callerFrames) := by
    rw [Thread.enterFn_stack (stack := []) callerFrames]
    change Option.map _ (Thread.enterFn image (Print.name true) p.args p.mem []) = _
    rw [enFp0]; rfl
  have enVf : Thread.enterFn image "vfprintf" vf.args vf.mem (Print.frames true callerFrames) =
      some (u0.withStack (Print.frames true callerFrames)) := by
    rw [Thread.enterFn_stack (stack := Print.frames true []) (Print.frames true callerFrames), enVf0]; rfl
  rw [enFp] at call
  have b24Span : Span 5 (Build.block 24 Fn.build_tokenizer.b24 v m outer) (t0.withStack callerFrames) :=
    b24Block.edge Build.lookup (by decide) call
  exact ⟨p, vf, u0.withStack (Print.frames true callerFrames), entry, past, rfl, sp, pc, path, kept,
    past.child.file.trans (file.trans stderr_), past.child.fmt.trans fmt, past.child.varargs, enVf,
    b24Span.trans fpSpan⟩

/-- Certified `Span 1272` for `vfprintf`'s dry `printf_core` pass (`b0..b1 → printf_core → b2 → b3`). -/
private theorem dryInspectedSpan {c : Call} (h : Vfprintf.DryFacts (drySpec .tokenizer) id c)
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
  obtain ⟨tCore, o, enCore', execDry, ok⟩ := dryWithin .tokenizer d d.args d.mem (h.entry d child mem arrival)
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
private theorem freshRouteSpan {c m v} (r : Vfprintf.Live c v) (h : Vfprintf.FreshRoom .temporary c m)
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
private theorem flushRouteSpan {c core mid} (child : Vfprintf.CoreChild c core (Vfprintf.stream c))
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

/-- Certified `Span 16348` from `build_tokenizer.b24` through `fprintf`,
    `vfprintf`, `printf_core` (dry and wet passes), `__towrite`, and
    `__stdio_write` `b0..b10` to `__stdio_write.b11`, with all framing outputs
    of `openMessageWritevFramed`. -/
theorem openMessageWritevSpan (caller : Call) (x : Regs) (o : Build.Out) (outer : Build.Frames)
    (stack : word x 4 = caller.rsp - 1048) (win : Window o.store caller.rsp 32712 56)
    (align : caller.rsp.toNat % 16 = 8) (floor : 0x419000 ≤ caller.rsp.toNat - 32712)
    (above : caller.rsp.toNat ≤ (word x 3).toNat) (path : ProvableZdr.Llama2c.CString o.store (word x 3) (ascii "/t"))
    (rep : FileRep o.store stderr .stderr) (ro : RodataAtLaunch o.store)
    (reference : Readable o.store 0x416fc0 8) (global : memLoad o.store 0x416fc0 64 = stderr)
    (df : x[22].get 1 = 0) :
    ∃ p vf mid inner u, Print.Entry p ∧ Print.Arrived p true vf ∧ p.ret = 0x404525 ∧
      p.rsp = Build.slot x ∧ p.mem = Build.pushed x o.store 0x404525 ∧
      RegistersKeptBut [0,2,4,6,7] x p.args ∧
      Build.OpenFlush vf mid.store ∧ Vfprintf.FlushAt vf mid inner ∧ word mid.values 0 = 17 ∧
      Build.openPending stderr mid.store = ascii "couldn't load /t\n" ∧
      Build.OpenWritevFor inner u (Print.frames true (Build.frames 25 0x404525 outer)) (ascii "couldn't load /t\n") ∧
      Span 16348 (Build.block 24 Fn.build_tokenizer.b24 x o.store outer) u ∧
      WriteRequest.base inner = Vfprintf.scratchBuffer vf ∧
      Window mid.store p.rsp 2208 8 ∧ Vfprintf.Footer vf mid.store ∧
      memLoad mid.store p.rsp 64 = p.ret ∧ Writable code mid.store p.rsp 8 ∧ OpenPrepared o.store vf mid.store := by
  let frames := Print.frames true (Build.frames 25 0x404525 outer)
  have small : Window o.store (word x 4) 232 8 := stack ▸
    (win.lower (d := 1048) (by decide)).shrink (by decide) (by decide)
  obtain ⟨p, vf, start, entry, past, pm, pslot, ret, vararg, kept, file, fmt, _, enter, arriveSpan⟩ :=
    openArrivalSpan x o.store outer small reference global
  change Vfprintf.stream vf = stderr at file
  have guard : Build.slot x = caller.rsp - 1056 := by unfold Build.slot; rw [stack]; bv_omega
  have sp := pslot.trans guard
  have fr : KeptBytes o.store p.mem [(Build.slot x, 8)] := pm ▸ KeptBytes.store _ _ _
  have pw := win.of_space fr.space
  have rop := Build.rodataAfterWrites ro fr (by
    intro r hr; obtain rfl := List.mem_singleton.mp hr
    have loc : (Build.slot x).toNat = caller.rsp.toNat - 1056 := guard ▸ win.at_ (k := 1056) (by decide)
    dsimp only; rw [loc]; have := win.low; have := win.high; omega)
  have inspect := Build.openInspectFacts past fmt sp pw align floor rop
  obtain ⟨start', checked, d, z, enter', dry, dmem, _, done_, live, checkedSpan⟩ := dryInspectedSpan inspect frames
  have room := Build.openAfterInspection past pm sp guard pw floor file rep dry dmem done_
  obtain ⟨core, t, child, bp, mem, hit, coreSpan⟩ := freshRouteSpan live room frames
  have runSpan : Span 1353 (Build.block 24 Fn.build_tokenizer.b24 x o.store outer) t :=
    (arriveSpan.trans (Option.some.inj (enter'.symm.trans enter) ▸ checkedSpan)).trans coreSpan
  have coreDf : core.args[22].get 1 = 0 := by
    have atCore := hit
    rw [Thread.enterFn_of_func lookupCore, Thread.enter_of_func lookupCore] at atCore
    obtain rfl := Option.some.inj atCore
    rw [ProvableZdr.Llama2c.Basic.Direction.steps ProvableZdr.Llama2c.Basic.Direction.frozen Build.lookup (b := 24) rfl (spanStepsLe runSpan)]
    exact df
  have M := Build.openCoreMemoryAt ro guard floor past pm sp pw dry dmem done_ child mem file
  have stringAt := Build.pathAtCoreFrom M path above guard past pm sp pw file dry dmem done_ mem
  have facts := Build.openCoreFactsAt (requireQuiet := false) M guard rep align above trivial past pm sp pw
    vararg file fmt dry dmem done_ child mem coreDf stringAt
  have original := Build.openRenderEntry past sp pw floor file dmem done_ child mem room (Build.openOutputBody facts)
  let a := {Build.openRenderFor false vf core (word x 3) with
    result := ErrFinal (requireQuiet := false) (caller.rsp - 2088#64) 17 core}
  have ready : EmitEntry .tokenizer a := by
    refine ⟨original.types, original.bind, original.ret, original.room, ?_⟩
    intro k saved kept fp va
    exact ⟨(original.body k saved kept fp va).1,
      Build.openOutputBodyWith facts (fun _ fin => fin) k saved kept fp va⟩
  have cs : Vfprintf.coreSlot vf = caller.rsp - BitVec.ofNat 64 1696 := by
    unfold Vfprintf.coreSlot Vfprintf.base; rw [past.child.stack]
    change p.rsp - 224#64 - 408 - 8 = _; rw [sp]; bv_omega
  have upper : (Vfprintf.coreSlot vf).toNat + 200 ≤ Memory.userLimit := by
    rw [cs, win.at_ (k := 1696) (by decide)]; have := win.low; have := win.high; omega
  -- Upgrade wet `printf_core` pass (`emitWithin`) via `PrintRegion.reflectCall`
  obtain ⟨mid, runEmit, doneEmit, result, effect⟩ :=
    emitWithin alignedRead ready (fittingWithinLimit false a.writes.limit)
  let emitStack := Vfprintf.frame 8 Vfprintf.OutputSite.temporary.pc :: frames
  have enEmit0 : Thread.enterFn image "printf_core" a.caller.args a.caller.mem [] =
      some (Musl.Fmt.Print.block 0 Fn.printf_core.b0 a.caller.args a.caller.mem) := by
    rw [Thread.enterFn_of_func lookupCore]; rfl
  have tEq : (Musl.Fmt.Print.block 0 Fn.printf_core.b0 a.caller.args a.caller.mem).withStack emitStack = t := by
    rw [Thread.enterFn_of_func lookupCore, Thread.enter_of_func lookupCore] at hit
    exact Option.some.inj hit
  have backEmit := Vfprintf.outputResume .temporary child mem room.link doneEmit.1 frames
  have emitSpan : Span (Build.openEmitCostFor a + 1) t (Vfprintf.block 8 Fn.vfprintf.b8 mid.values mid.store frames) := by
    have sp_ := reflectCall runEmit (NativeRegion.atFunction enEmit0 (by decide) trivial) rfl backEmit
    change Span (Build.openEmitCostFor a + 1)
      ((Musl.Fmt.Print.block 0 Fn.printf_core.b0 a.caller.args a.caller.mem).withStack emitStack)
      (Vfprintf.block 8 Fn.vfprintf.b8 mid.values mid.store frames) at sp_
    rwa [tEq] at sp_
  have flushRoom := facts.flush.afterEmit facts.vsp result
  obtain ⟨inner, flush, routeFlush⟩ := flushRouteSpan child bp doneEmit.1 flushRoom.call frames
  obtain ⟨inputW, _⟩ := flushRoom.writerInput flush
  obtain ⟨b0, w11, regs11, enWrite0, through0, sys0, req0⟩ := WriteRequest.request inner inputW []
  have enWriteF : Thread.enterFn image "__stdio_write" inner.args inner.mem (Vfprintf.writeFrames frames) =
      some (b0.withStack (Vfprintf.writeFrames frames)) := by
    rw [Thread.enterFn_stack (stack := []) (Vfprintf.writeFrames frames), enWrite0]; rfl
  have spFlush : Span 7 (Vfprintf.block 8 Fn.vfprintf.b8 mid.values mid.store frames)
      (b0.withStack (Vfprintf.writeFrames frames)) := routeFlush _ enWriteF
  have spWrite : Span 30 (b0.withStack (Vfprintf.writeFrames frames))
      (WriteRequest.block 11 Fn.__stdio_write.b11 w11 (prepared inner) (Vfprintf.writeFrames frames)) := by
    have sp_ := FwritexRegion.reflectPrefix (NativeRegion.atFunction enWrite0 (by decide) trivial)
      (Thread.enterFn_stack_eq enWrite0) through0 (Vfprintf.writeFrames frames)
    simpa only [List.nil_append, Thread.withStack] using sp_
  have sysFull : (WriteRequest.block 11 Fn.__stdio_write.b11 w11 (prepared inner) (Vfprintf.writeFrames frames)).blockStep image =
      .kernel regs11 (prepared inner) (.block "__stdio_write" 11 12 (Vfprintf.writeFrames frames)) := by
    rw [Thread.blockStep_enter WriteRequest.lookup, Fn.__stdio_write.b11_eval, Thread.transfer_call_sys] at sys0 ⊢
    cases sys0; rfl
  have clear : clearFile a.file mid.store := by
    change clearFile (word core.args 7) mid.store
    rw [facts.stream]; exact result.file.clear
  have rendered : Musl.Fmt.renderTemplate .tokenizer a.values = ascii "couldn't load /t\n" := by
    change Musl.Fmt.renderTemplate .tokenizer [.str (ascii "/t")] = _; decide +kernel
  have bytes := rendered ▸ (effect clear).1.2.1
  change Build.openPending (word core.args 7) mid.store = Build.openPending (word core.args 7) core.mem ++ _ at bytes
  have empty : Build.openPending (Vfprintf.stream vf) core.mem = [] := by
    unfold Build.openPending; rw [mem, Vfprintf.freshDrained room]; rfl
  rw [child.file, empty, file, List.nil_append] at bytes
  have amt : pending mid.store (Vfprintf.stream vf) = 17 := by
    rw [file]
    have len : (Build.openPending stderr mid.store).length = pending mid.store stderr := List.length_ofFn
    exact len.symm.trans ((congrArg List.length bytes).trans (by decide +kernel))
  obtain ⟨size17, payload17⟩ := flushRoom.payload flush upper (by omega)
  have reqTrim : WriteRequest.Request inner 2 (WriteRequest.iovAddr inner) (WriteRequest.iovCount inner)
      (WriteRequest.buffered inner) regs11 := by
    have remain : WriteRequest.buffered inner + WriteRequest.count inner = WriteRequest.buffered inner := by
      rw [show WriteRequest.count inner = 0 from flush.count]; bv_omega
    exact remain ▸ req0
  have writevFor : Build.OpenWritevFor inner
      (WriteRequest.block 11 Fn.__stdio_write.b11 w11 (prepared inner) (Vfprintf.writeFrames frames))
      frames (ascii "couldn't load /t\n") := by
    refine ⟨regs11, w11, rfl, sysFull, reqTrim, WriteRequest.asIovecs inputW, flush.source, flush.count, ?_, ?_⟩
    · rw [size17, amt]; decide +kernel
    · rw [payload17, file, bytes]
  have rv := doneEmit.2.1
  have length17 : (a.bytes .tokenizer).length = 17 := by
    unfold EmitContext.bytes; change (Musl.Fmt.renderTemplate .tokenizer [.str (ascii "/t")]).length = 17; decide +kernel
  rw [length17] at rv
  have cost : Build.openEmitCostFor a = 14957 := Build.renderCostFor vf core (word x 3)
  rw [cost] at emitSpan
  have liveBuffer := openMessageBuffer facts.vsp flushRoom flush result
  obtain ⟨window, footer, wordAt, write⟩ := openMessageSaved entry past sp M file dry dmem done_ mem result
  exact ⟨p, vf, mid, inner, _, entry, past, ret, pslot, pm, kept, flushRoom, flush, rv, bytes, writevFor,
    (runSpan.trans (emitSpan.trans (spFlush.trans spWrite))).mono (by decide),
    liveBuffer, window, footer, wordAt, write,
    openPrepared past pm guard sp pw floor file rep dry dmem done_ mem room facts.flush result⟩

/-- Certified `Span 72` from `__stdio_write.b12` after a `writev` reply back
    through `vfprintf` (`b11..b14`, skipping `b24`/`__unlockfile`) and `fprintf.b3`
    to `build_tokenizer.b25`. -/
theorem openMessageReturnSpan {p vf : Call} {mid writer fd id tid before raw k m w o}
    (outer : Build.Frames) (entry : Print.Entry p) (past : Print.Arrived p true vf)
    (pc : p.ret = 0x404525) (flush : Vfprintf.FlushAt vf mid writer)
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
          (Vfprintf.writeFrames (Print.frames true (Build.frames 25 0x404525 outer))))
        (Build.block 25 Fn.build_tokenizer.b25 out.values out.store outer) := by
  let callerFrames := Build.frames 25 0x404525 outer
  let vfFrames := Print.frames true callerFrames
  obtain ⟨resumeStep, live11, lock11, _⟩ := flush.resume push post.returned.abi vfFrames
  have spWrite : Span 40 (WriteRequest.block 12 Fn.__stdio_write.b12 w m (Vfprintf.writeFrames vfFrames))
      (Vfprintf.block 11 Fn.vfprintf.b11 o.values o.store vfFrames) :=
    FwritexRegion.writevReturnSpan walk39 resumeStep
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
    vf12Block.edge Vfprintf.lookup (by decide) step12
  obtain ⟨x14, step13, live14, _⟩ := Vfprintf.sticky live13 lock13 foot.file foot.error vfFrames
  have sp13 : Span 9 (Vfprintf.block 13 Fn.vfprintf.b13 x13 (Vfprintf.unbuffer vf o.store) vfFrames)
      (Vfprintf.block 14 Fn.vfprintf.b14 x14 (Vfprintf.restored vf (Vfprintf.unbuffer vf o.store)) vfFrames) :=
    vf13Block.edge Vfprintf.lookup (by decide) step13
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
      (Print.retBlock true result.values result.store callerFrames) :=
    sp14_0.append callerFrames
  have popFp0 : Thread.ret image (Build.frames 25 0x404525 []) out =
      .next (Build.block 25 Fn.build_tokenizer.b25 out.values out.store []) := by
    rw [Build.frames, Thread.ret_call, abiFp.1, pc, ite_eq_left (by decide), Thread.enter_of_func Build.lookup]
    rfl
  obtain ⟨k3, z3, hk3, steps3, last3⟩ := execFp3.under rfl (Build.frames 25 0x404525 [])
  have steps3_0 : StepsLe image 3
      (Print.retBlock true result.values result.store (Build.frames 25 0x404525 []))
      (Build.block 25 Fn.build_tokenizer.b25 out.values out.store []) :=
    ⟨k3 + 1, by omega, steps3.trans (.succ (last3.trans popFp0) (.zero _))⟩
  have enFp3 := Thread.enter_of_blocks lookupFprintf (b := 3) (body := Fn.fprintf.b3 place_fprintf) rfl
    result.values result.store (Build.frames 25 0x404525 [])
  have spFp3_0 : Span 3
      (Print.retBlock true result.values result.store (Build.frames 25 0x404525 []))
      (Build.block 25 Fn.build_tokenizer.b25 out.values out.store []) :=
    spanOfChecked (certifiedSites [fp3]) steps3_0 (originOfEnter enFp3).1 fprintfReturnChecked
  have spFp3 : Span 3
      (Print.retBlock true result.values result.store callerFrames)
      (Build.block 25 Fn.build_tokenizer.b25 out.values out.store outer) :=
    spFp3_0.append outer
  exact ⟨result, out, abiVf, storeVf, abiFp, storeFp, valFp,
    spWrite.trans (sp11.trans (sp12.trans (sp13.trans (sp14.trans spFp3))))⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintRegion
