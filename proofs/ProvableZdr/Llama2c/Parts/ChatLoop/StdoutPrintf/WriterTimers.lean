import ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf.Callbacks
import ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf.Segments

namespace ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio Parts.Chat Parts.Chat.NativePrompt
open Img WriteRequest PipeWrite
open Spec.Llama2c LinuxUser.Syscalls.Files
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

abbrev callAtStore (c : Call) (m : KernelData) : Call := {c with mem := m}

theorem guardTimers {c : Call} {k st} (time : TimersExpired c.mem k)
    (guard : ReturnGuard c st) : ReturnGuard (callAtStore c k) st := by
  have ret : (callAtStore c k).ret = c.ret :=
    Musl.memLoad_of_memory time.memory.1 time.memory.2.1 _ _
  cases st with
  | nil => exact guard
  | cons top st => cases top <;> simp only [ReturnGuard, ret] at guard ⊢ <;> exact guard

theorem transTime {a b c} (h : TimersExpired a b) (k : TimersExpired b c) : TimersExpired a c := by
  induction h with
  | refl => exact k
  | expire tm found target armed _ ih => exact .expire tm found target armed (ih k)

private theorem preparedExpire (c : Call) (f s dl tm) :
    prepared (callAtStore c (expiredKernel c.mem f s dl tm)) =
      expiredKernel (prepared c) f s dl tm := by
  change StackWords.save _ (spills c) _ = _
  have aux {n} (xs : List (Fin (n+1) × Ptr)) (k : KernelData) :
      StackWords.save (callAtStore c (expiredKernel c.mem f s dl tm)) xs (expiredKernel k f s dl tm) =
        expiredKernel (StackWords.save c xs k) f s dl tm := by
    induction xs generalizing k with
    | nil => rfl
    | cons x xs ih =>
      simp only [StackWords.save, memStore_expiredKernel]
      exact ih _
  exact aux _ _

theorem preparedTimers (c : Call) {k} (time : TimersExpired c.mem k) :
    TimersExpired (prepared c) (prepared (callAtStore c k)) := by
  obtain ⟨v, m⟩ := c
  change TimersExpired m k at time
  induction time with
  | refl => exact .refl _
  | @expire m k f opened s dl tm found target armed rest ih =>
    let c : Call := ⟨v, m⟩
    have files : (prepared c).openFiles = m.openFiles := by
      obtain ⟨b, h⟩ := (WriteRequest.frame c).eq
      rw [h]
    apply TimersExpired.expire tm (files ▸ found) target armed
    rw [← preparedExpire c]
    exact ih

attribute [local irreducible] prepared StackWords.save

private theorem sinkTimers {m k fd id n} (time : TimersExpired m k) (sink : Sink m fd id n) :
    Sink k fd id n := by
  induction time with
  | refl => exact sink
  | @expire m _ f opened s dl tm found target _ _ ih =>
    apply ih
    obtain ⟨⟨tab, sel, d, num, pipe⟩, queue, reader⟩ := sink
    have different : d.entry.openFileId ≠ f := by
      intro eq
      obtain rfl := Option.some.inj ((eq ▸ d.openFilePresent).symm.trans found)
      rw [pipe] at target
      cases target
    have kept : (expiredKernel m f s dl tm).openFiles.openFiles.get? d.entry.openFileId = some d.openFile := by
      rw [expiredKernel_openFile d.openFilePresent, pipe]
      simp [expiredOpenTarget, different, pipeFile]
    let d' : DescriptorContext (expiredKernel m f s dl tm) tab := {d with openFilePresent := kept}
    exact ⟨⟨tab, sel, d', num, pipe⟩, queue, (Llama2c.Main.BuildTokenizerSampler.readersAfterExpiry dl tm found target id).trans reader⟩

/-- A timing change before entering __stdio_write preserves its physical
    vectors, write guards and pipe descriptor. -/
theorem writerEntryTimers {v m k fd id sp tid} (time : TimersExpired m k)
    (h : WriterEntry ⟨⟨v,m⟩,fd,id,sp,tid⟩) : WriterEntry ⟨⟨v,k⟩,fd,id,sp,tid⟩ := by
  induction time with
  | refl => exact h
  | @expire m _ f opened s dl tm found target armed _ ih =>
    apply ih
    let c : Call := ⟨v,m⟩
    let z := expiredKernel m f s dl tm
    let d := callAtStore c z
    have one : TimersExpired m z := .expire tm found target armed (.refl _)
    have ep : prepared d = expiredKernel (prepared c) f s dl tm := preparedExpire c f s dl tm
    have errs : errnoRanges d = errnoRanges c := by
      unfold errnoRanges
      rw [ep]
      rfl
    refine ⟨⟨⟨h.input.room.read, h.input.room.write, h.input.room.apart⟩,
      ?_, h.input.apart, h.input.descriptor, h.input.allowed⟩,
      ⟨h.source.selected, h.source.allocated, h.source.low, h.source.user, h.source.read,
        h.source.separate, h.source.small⟩, ?_, ?_, h.ret, h.current⟩
    · exact WriteRequest.fileAccessOfSpace h.input.access rfl
    · change Scratch d
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro u rsp fs
        rw [ep]
        exact errnoRoom (h.scratch.normal u rsp fs) rfl rfl
      · rw [ep]
        exact h.scratch.fs
      · rw [ep]
        exact h.scratch.fsApart
      · rw [errs, ep]
        exact h.scratch.separate
    · exact ⟨sinkTimers one h.pipe.sink, h.pipe.short, expiredCurrentQuiet one h.pipe.quiet,
        fun tid here hit => h.pipe.handler tid here ((expiredHandler one).mp hit), expiredNoKvm one h.pipe.kvm⟩

/-- A callback admitted after the prefix's timers yields the post for the
    original invocation. The syscall's prior store and return log stay fixed. -/
theorem writerPostBeforeTimers {v m k fd id sp tid o rs} (time : TimersExpired m k)
    (post : pipeWriteSpec.post ⟨⟨v,k⟩,fd,id,sp,tid⟩ o rs) :
    pipeWriteSpec.post ⟨⟨v,m⟩,fd,id,sp,tid⟩ o rs := by
  induction time with
  | refl => exact post
  | @expire m _ f opened s dl tm found target armed _ ih =>
    let c : Call := ⟨v,m⟩
    let z := expiredKernel m f s dl tm
    let d := callAtStore c z
    obtain ⟨before, answers, raw, kernel, resumed, w, mid, log, p, answer, out, elapsed, df⟩ := ih post
    have time' : TimersExpired m z := .expire tm found target armed (.refl _)
    obtain ⟨prior, priorTime, parked⟩ := p.entered
    refine ⟨before, answers, raw, kernel, resumed, w, mid, log, ?_, answer, out, elapsed, df⟩
    refine ⟨p.current, ⟨prior, transTime (preparedTimers c time') priorTime, parked⟩,
      p.made, p.effect, p.phase, p.rax, ?_, ?_⟩
    · exact ⟨p.loop.sp, p.loop.n32, p.loop.n64, p.loop.nr, p.loop.iov, p.loop.remaining,
        p.loop.owner, p.loop.controls⟩
    · exact ⟨p.returned.abi, p.returned.frame, p.returned.result, p.returned.store⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf
