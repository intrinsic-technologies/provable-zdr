import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Calls
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteCheck
import ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintRegion

namespace ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img
open Llama2c.BuildTokenizer.Machine Llama2c.Main.Exit Llama2c.Main.Exit.Trace DiagCheck
open Llama2c.Main.BuildTokenizerSampler Llama2c.Main.BuildTokenizerSampler.WriteCheck

set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

/-- Functions reachable above the caller's unchanged continuation. -/
def functions : List Sym :=
  ["printf", "vfprintf", "__lockfile", "__unlockfile", "__fwritex", "__stdio_write",
   "__stdout_write", "__towrite", "memcpy", "sn_write", "__syscall_ret", "__errno_location",
   "pad.part.0", "pop_arg", "strerror", "strnlen", "wctomb", "memset", "__strerror_l",
   "memchr", "wcrtomb", "__lctrans", "__lctrans_impl", "printf_core"]

theorem registered {f} (h : f ∈ functions) :
    Certificates.ChatCode.RegisteredExt.chatAllocMember f ∧ f ≠ "main" := by
  have table : functions.all (fun g =>
      decide (g ∈ Certificates.ChatCode.Closure.chatNames ∨ g ∈ Mallocng.ScratchDepth.Interior.allocatorNames) &&
        (g != "main")) = true := by decide +kernel
  obtain ⟨reg, away⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp table f h)
  exact ⟨of_decide_eq_true (p := f ∈ Certificates.ChatCode.Closure.chatNames ∨ f ∈ Mallocng.ScratchDepth.Interior.allocatorNames) reg, bne_iff_ne.mp away⟩

private def addresses (e : Entry KernelData) : Bool :=
  (0 :: Linux.Decode.tableVals e.fn.code.offsets).all fun off =>
    MallocReach.ordinaryPC (e.place.base + BitVec.ofNat 64 off)

private theorem checkedPC :
    entries.all (fun e => !decide (e.fn.name ∈ functions) || addresses e) = true := by
  decide +kernel

theorem ordinaryPC {t base s} (h : t.fn ∈ functions) (position : ThreadAt instrs base t s) :
    MallocReach.ordinaryPC s.RIP = true := by
  obtain ⟨e, found, pc⟩ := position.rip
  obtain ⟨present, name⟩ := Image.ofList_entry_eq_some found
  have cell := List.all_eq_true.mp checkedPC e present
  rw [name] at cell
  simp only [decide_eq_true h, Bool.not_true, Bool.false_or] at cell
  rw [pc]
  exact List.all_eq_true.mp cell _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals _ _))

private theorem filesOfNative {m k} (h : NativeStore m k) {start} (files : Files start m) :
    Files start k := by
  induction h with
  | same => exact files
  | write _ _ wr => exact files.store wr
  | trans _ _ ih ij => exact ij (ih files)

private theorem keepsOfGuarded {n} (body : Body KernelData n) (guard : Guarded body) :
    BodyKeeps body := by
  induction body with
  | terminate => trivial
  | letOp op args next ih =>
    exact ⟨fun a m v k ev _ files => filesOfNative (guard.1 a m v k ev) files, ih guard.2⟩

diag_certify_fn printf 4
diag_certify_fn vfprintf 27
certify_file_blocks __lockfile 15 as lockFiles
certify_file_blocks __unlockfile 8 as unlockFiles

/-- Guarded writes protect the same filesystem pages throughout the ordinary
    path, including locked read-modify-write instructions in the FILE wrappers. -/
theorem fileBlocks {f} {e : Entry KernelData} (member : f ∈ functions)
    (found : image.entry f = some e) {b body} (block : e.func.blocks b = some body) :
    BodyKeeps body := by
  by_cases p : f = "printf"
  · subst f
    cases Option.some.inj ((show image.entry "printf" = some ⟨Fn.printf.fn, place_printf⟩ from rfl).symm.trans found)
    exact keepsOfGuarded _ (printf.guardedBlocks _ _ block)
  by_cases v : f = "vfprintf"
  · subst f
    cases Option.some.inj ((show image.entry "vfprintf" = some ⟨Fn.vfprintf.fn, place_vfprintf⟩ from rfl).symm.trans found)
    exact keepsOfGuarded _ (vfprintf.guardedBlocks _ _ block)
  by_cases lk : f = "__lockfile"
  · subst f
    cases Option.some.inj ((show image.entry "__lockfile" = some ⟨Fn.__lockfile.fn, place___lockfile⟩ from rfl).symm.trans found)
    exact lockFiles _ _ block
  by_cases ul : f = "__unlockfile"
  · subst f
    cases Option.some.inj ((show image.entry "__unlockfile" = some ⟨Fn.__unlockfile.fn, place___unlockfile⟩ from rfl).symm.trans found)
    exact unlockFiles _ _ block
  have table : functions.all (fun g => decide (g = "printf" ∨ g = "vfprintf" ∨
      g = "__lockfile" ∨ g = "__unlockfile" ∨ 0 < PrintRegion.count g)) = true := by decide +kernel
  have inner := of_decide_eq_true (List.all_eq_true.mp table _ member)
  have pos := (((inner.resolve_left p).resolve_left v).resolve_left lk).resolve_left ul
  exact keepsOfGuarded _ (PrintRegion.region.blocks pos (Image.func_of_entry found) block).2.2.2

end ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf
