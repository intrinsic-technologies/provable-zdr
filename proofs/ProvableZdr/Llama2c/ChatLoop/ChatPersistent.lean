import ProvableZdr.Llama2c.ChatLoop.ChatEntry
import ProvableZdr.Llama2c.ChatLoop.PipeReadCalls
import ProvableZdr.Llama2c.ChatLoop.Output.FirstPipeCall
import ProvableZdr.Llama2c.ChatLoop.Output.WriterCall
import ProvableZdr.Llama2c.ChatLoop.Output.VisitTimers
import ProvableZdr.Llama2c.ChatLoop.Output.PipeMemoryTimers
import ProvableZdr.Llama2c.ChatLoop.Public.State
import ProvableZdr.Llama2c.ChatLoop.Public.ChatBack
import ProvableZdr.Llama2c.ChatLoop.Public.GuideRead
import ProvableZdr.Mallocng.Calloc.LiveBytes
import ProvableZdr.Mallocng.Launch
import ProvableZdr.Llama2c.Launch.HeapImage
import ProvableZdr.Llama2c.Pipe.Destination
import ProvableZdr.Llama2c.Musl.Stdio.FileRepWords
import ProvableZdr.Llama2c.Basic.LowPages
import ProvableZdr.Llama2c.BuildTokenizer.ZeroMapping
import ProvableZdr.Llama2c.BuildTokenizer.FaultProcessIO
import ProvableZdr.Llama2c.Launch.TransformerCompute
import ProvableZdr.Mallocng.AllocMeta.Frame
import ProvableZdr.Mallocng.AllocMeta.Model

/-! Persistent physical invariant carried across chat's entire execution
    (`ChatPersistent l entry m`), together with:
    - initialization across chat's initial `malloc(4608)` (`ChatPersistent.afterAlloc`);
    - unified same-space transport across local stack/stdio/errno writes,
      timer expiries, stdout `writev` / `__stdout_write`, and stdin `read`;
    - projections to `FirstProbe.Kernel`, `PipeWrite.Environment`,
      `Prompt.ScalarReadEnv`, `Stdio.ReadLoopLayout`, tail `free` `HeapPre`,
      post-free `Public.MainData`, and `.chatBack` shutdown/TID/saved facts. -/

namespace ProvableZdr.Llama2c.ChatLoop

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Composition.CallLegs Mallocng Musl.Stdio Llama2c.Calls
open Main.Cleanup (transformerField)

/-- The concrete `Call` view of chat at its physical `.chat` entry cut. -/
def chatCaller (s : KernelState) : Call :=
  ⟨argsOf (Machine.ThreadContext.capture s), s.external⟩

theorem chatCaller_rsp (s : KernelState) :
    (chatCaller s).rsp = reg s .rsp := by
  simp only [chatCaller, Call.rsp, word, argsOf_get]; rfl

theorem chatCaller_sp_eq (s : KernelState) :
    Alloc.sp (chatCaller s) = (mainBase s + 968) - BitVec.ofNat 64 3352 := by
  unfold Alloc.sp Alloc.bottom
  rw [chatCaller_rsp]; unfold mainBase; generalize reg s .rsp = r; bv_omega

theorem chatCaller_bottom_eq (s : KernelState) :
    Alloc.bottom (chatCaller s) = (mainBase s + 968) - BitVec.ofNat 64 4384 := by
  unfold Alloc.bottom
  rw [chatCaller_rsp]; unfold mainBase; generalize reg s .rsp = r; bv_omega

theorem chatCaller_sp_add_2384 (s : KernelState) :
    Alloc.sp (chatCaller s) + 2384 = mainBase s := by
  rw [chatCaller_sp_eq]; generalize mainBase s = mb; bv_omega

theorem chatCaller_sysSentinel (s : KernelState) :
    Alloc.sp (chatCaller s) + 144 + 511 = mainBase s - 1729 := by
  rw [chatCaller_sp_eq]; generalize mainBase s = mb; bv_omega

theorem chatCaller_userSentinel (s : KernelState) :
    Alloc.sp (chatCaller s) + 656 + 511 = mainBase s - 1217 := by
  rw [chatCaller_sp_eq]; generalize mainBase s = mb; bv_omega

private theorem mainBase_sub_eq (x : BitVec 64) :
    x = (x + 968) - BitVec.ofNat 64 968 := by bv_omega

private theorem window_mainBase_toNat {m : KernelData} {x : BitVec 64}
    (win : Llama2c.Calls.Window m (x + 968) 32712 56) :
    x.toNat = (x + 968).toNat - 968 := by
  have h := win.at_ (k := 968) (by decide)
  rwa [← mainBase_sub_eq x] at h

private theorem mainBase_920_eq (x : BitVec 64) :
    x + 920 = (x + 968) - BitVec.ofNat 64 48 := by bv_omega

private theorem mainBase_tok_eq (s : KernelState) :
    Alloc.sp (chatCaller s) + 8 = (mainBase s + 968) - BitVec.ofNat 64 3344 := by
  rw [chatCaller_sp_eq]; generalize mainBase s = mb; bv_omega

private theorem mainBase_usrSent_eq (s : KernelState) :
    Alloc.sp (chatCaller s) + 1167 = (mainBase s + 968) - BitVec.ofNat 64 2185 := by
  rw [chatCaller_sp_eq]; generalize mainBase s = mb; bv_omega

private theorem mainBase_sysSent_eq (s : KernelState) :
    Alloc.sp (chatCaller s) + 144 + 511 = (mainBase s + 968) - BitVec.ofNat 64 2697 := by
  rw [chatCaller_sp_eq]; generalize mainBase s = mb; bv_omega

private theorem mainBase_sub_1729 (x : BitVec 64) :
    x - 1729 = (x + 968) - BitVec.ofNat 64 2697 := by bv_omega

private theorem mainBase_sub_1217 (x : BitVec 64) :
    x - 1217 = (x + 968) - BitVec.ofNat 64 2185 := by bv_omega

private theorem mainBase_add_80_264 (x : BitVec 64) :
    x + 80 + 264 = x + BitVec.ofNat 64 344 := by bv_omega

private theorem mainBase_add_80_272 (x : BitVec 64) :
    x + 80 + 272 = x + BitVec.ofNat 64 352 := by bv_omega

private theorem mainBase_add_80_280 (x : BitVec 64) :
    x + 80 + 280 = x + BitVec.ofNat 64 360 := by bv_omega

private theorem mainBase_add_920_ofNat (x : BitVec 64) (i : Nat) :
    x + 920 + BitVec.ofNat 64 i = x + BitVec.ofNat 64 (920 + i) := by
  rw [BitVec.ofNat_add]; bv_omega

private theorem mainBase_add_80_ofNat (x : BitVec 64) (k : Nat) :
    x + 80 + BitVec.ofNat 64 k = x + BitVec.ofNat 64 (80 + k) := by
  rw [BitVec.ofNat_add]; bv_omega

private theorem chatCaller_rsp_sub (s : KernelState) :
    (chatCaller s).rsp = (mainBase s + 968) - BitVec.ofNat 64 976 := by
  rw [chatCaller_rsp]; unfold mainBase; generalize reg s .rsp = r; bv_omega

private theorem chatCaller_usrSent_sub (s : KernelState) :
    Alloc.sp (chatCaller s) + 1167 = mainBase s - 1217 := by
  rw [chatCaller_sp_eq]; generalize mainBase s = mb; bv_omega

private theorem chatCaller_scratch_sub (s : KernelState) :
    Alloc.bottom (chatCaller s) + 1024 - 1024 = (mainBase s + 968) - BitVec.ofNat 64 4384 := by
  rw [chatCaller_bottom_eq]; generalize mainBase s = mb; bv_omega

private theorem writable_congr_code {c1 c2 m p n} (h : c1 = c2) :
    Writable c1 m p n → Writable c2 m p n := by
  subst h; exact id

/-- Transport evidence for the part of the transformer used by forward.
A frame keeps the header, the selected allocations, and descriptor words.
Run-state payloads may change during inference. -/
inductive ChatComputeHistory (base : BitVec 64) : HeapState → KernelData → Prop where
  | installed {H m} : TransformerCompute H m base → ChatComputeHistory base H m
  | frame {H J m n} (old : ChatComputeHistory base H m)
      (gs : GsGlobal m → GsGlobal n)
      (header : ∀ off bits : Nat, 0 < bits / 8 → off + bits / 8 ≤ 360 →
        memLoad n (base + BitVec.ofNat 64 off) bits = memLoad m (base + BitVec.ofNat 64 off) bits)
      (owned : ∀ i < 26, ∀ size, let ptr := transformerField m (base + 80) i
        (ptr, size) ∈ H.allocs → (ptr, size) ∈ J.allocs)
      (descriptor : ∀ i < 10, ∀ r ∈ H.allocs, r.1 = transformerField m (base + 80) i → (r.2 = 16 ∨ r.2 = 512) →
        ∀ off, off + 8 ≤ r.2 → memLoad n (r.1 + BitVec.ofNat 64 off) 64 =
          memLoad m (r.1 + BitVec.ofNat 64 off) 64) : ChatComputeHistory base J n

/-- Main's live heap-owned teardown objects (transformer, tokenizer, sampler)
    and chat's token-array slot `Alloc.sp (chatCaller entry) + 8`, witnessed
    against a concrete `HeapState` `H` realizing `HeapInv (heapEnv l) m H`. -/
structure MainHeapState (l : Launch) (entry : KernelState) (m : KernelData) (H : HeapState) : Prop where
  inv : HeapInv (heapEnv l) m H
  owns : ∀ i < 26, let p := transformerField m (mainBase entry + 80) i
    p = 0 ∨ ∃ n, (p, n) ∈ H.allocs
  distinct : ∀ i < 26, ∀ j < i, let p := transformerField m (mainBase entry + 80) i
    p ≠ 0 → p ≠ transformerField m (mainBase entry + 80) j
  classifier : transformerField m (mainBase entry + 80) 9 ≠ 0
  fd : memLoad m (mainBase entry + 80 + 264) 32 = 3
  length : memLoad m (mainBase entry + 80 + 280) 64 = BitVec.ofNat 64 Spec.Llama2c.ckptLen
  mapping : let p := memLoad m (mainBase entry + 80 + 272) 64
    p = (chatCheckpoint entry).1 ∧
    p.toNat % 4096 = 0 ∧ p.toNat + 7160352768 ≤ Memory.userLimit ∧
    (∀ r ∈ (heapEnv l).foreign, NumDisjoint (p, 7160352768) r) ∧
    (∀ r ∈ H.regions, NumDisjoint (p, 7160352768) r.range) ∧
    Readable m p 7160352768
  tokenizer : ∃ t sorted,
    memLoad m (mainBase entry + 368) 64 = t.vocab ∧
    memLoad m (mainBase entry + 376) 64 = t.scores ∧
    memLoad m (mainBase entry + 384) 64 = sorted ∧
    memLoad m (mainBase entry + 392) 32 = 32000 ∧
    Llama2c.BuildTokenizer.Records t H m 32000 ∧
    (sorted = 0 ∨ (sorted, 512000) ∈ H.allocs) ∧
    (∀ i < 26, let p := transformerField m (mainBase entry + 80) i
      p ≠ 0 → p ≠ t.vocab ∧ p ≠ t.scores ∧ p ≠ sorted ∧ ∀ j < 32000, p ≠ t.ptr m j) ∧
    (let tok := memLoad m (Alloc.sp (chatCaller entry) + 8) 64;
      (tok = 0 ∨ (tok, 4608) ∈ H.allocs) ∧
      (tok ≠ 0 → tok ≠ t.vocab ∧ tok ≠ t.scores ∧ tok ≠ sorted ∧
        (∀ j < 32000, tok ≠ t.ptr m j) ∧
        (∀ i < 26, tok ≠ transformerField m (mainBase entry + 80) i) ∧
        tok ≠ memLoad m (mainBase entry + 56) 64))
  sampler : let p := memLoad m (mainBase entry + 56) 64
    (p = 0 ∨ (p, 256000) ∈ H.allocs) ∧
      (p ≠ 0 → (∀ i < 26, p ≠ transformerField m (mainBase entry + 80) i) ∧
        p ≠ memLoad m (mainBase entry + 368) 64)

  computeHistory : ChatComputeHistory (mainBase entry) H m

/-- A nonempty heap with `HeapInv` always has `H.ctx.initDone ≠ 0`, making
    auxiliary-vector obligations vacuous throughout chat and at `.chatBack`. -/
theorem initDone_ne_zero_of_alloc {E m H p n} (inv : HeapInv E m H) (mem : (p, n) ∈ H.allocs) :
    H.ctx.initDone ≠ 0 := by
  intro zero
  have empty := (inv.1.empty zero).2.2.2.1
  unfold HeapState.allocs at mem
  rw [empty] at mem
  cases mem

theorem MainHeapState.initDone_ne_zero {l entry m H} (h : MainHeapState l entry m H) :
    H.ctx.initDone ≠ 0 := by
  rcases h.owns 9 (by decide) with z | ⟨n, mem⟩
  · exact (h.classifier z).elim
  · exact initDone_ne_zero_of_alloc h.inv mem

/-- Persistent machine/kernel/stack/rodata/heap facts carried across all of chat. -/
structure ChatPersistent (l : Launch) (entry : KernelState) (m : KernelData) : Prop where
  sys : HeapSys m
  noFile : NoFilePages (Memory.space m) 0x4177e8 1024
  modelFd : DescriptorIs m 3 (.file l.ports.model)
  stdinEof : (field m stdin 0 32 &&& 16) ≠ 0 →
    Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.source = [] ∧
    field m stdin 8 64 = field m stdin 16 64
  rodata : RodataAtLaunch m
  gotFdopen : memLoad m 0x416fd8 64 = 0x40ef2c
  exitReads : ExitReads m
  tidWord : memLoad m 0x4180a8 32 = BitVec.ofNat 32 l.tid.val
  errno : ErrnoOk (heapEnv l) m 0x418078
  window : Llama2c.Calls.Window m (mainBase entry + 968) 32712 56
  layout : Llama2c.ReadCheckpoint.StdioLayout (heapEnv l) 0x418078 (mainBase entry + 968) 32712 56
  abi : (mainBase entry + 968).toNat % 16 = 8
  top : (mainBase entry + 968).toNat + 56 ≤ AddressSpace.userAddressLimit
  userSentinel : memLoad m (Alloc.sp (chatCaller entry) + 1167) 8 = 0
  mainSaved : BytesKept entry.external m [(mainBase entry + 920, 56)]
  timers : ∃ epoch, Output.VisitTimers epoch m
  heapState : ∃ H, MainHeapState l entry m H
  zero : (Memory.space m).mappingAt? 0 = none
  low : Llama2c.BuildTokenizer.VectorNull.LowPages (Memory.space m)
  process : Llama2c.BuildTokenizer.FaultProcess m l.tid
  processAtEntry : m.currentProcess? = entry.external.currentProcess?
  maxTokenLen : memLoad m (mainBase entry + 368 + 28) 32 = 27
  bytePieces : ∀ x : UInt8,
    memLoad m (Decode.byteAddress (mainBase entry + 368) x) 8 = x.toBitVec ∧
    memLoad m (Decode.byteAddress (mainBase entry + 368) x + 1) 8 = 0
  samplerFields : Main.BuildTokenizerSampler.SamplerFields m (mainBase entry)

/-- A write range `w` is chat-local if it lies inside chat's active stack below
    `mainBase entry` (away from the `tokens` slot `Alloc.sp + 8`), or inside one
    of musl's mutable static FILE/buffer/errno ranges. -/
def ChatLocalWrite (entry : KernelState) (w : Range) : Prop :=
  (∃ lo hi : Nat, lo ≤ 32712 ∧ 968 ≤ hi ∧
    (mainBase entry + 968).toNat - lo ≤ w.1.toNat ∧
    w.1.toNat + w.2 ≤ (mainBase entry + 968).toNat - hi ∧
    NumDisjoint w (Alloc.sp (chatCaller entry) + 8, 8)) ∨
  Within w (stdin, Musl.Stdio.fileBytes) ∨
  Within w (stdout, Musl.Stdio.fileBytes) ∨
  Within w (stderr, Musl.Stdio.fileBytes) ∨
  Within w (0x4177e0, 1032) ∨
  Within w (0x417c00, 1032) ∨
  Within w (0x4180ac, 4)

private def staticMutableRanges : List Range :=
  [(stdin, Musl.Stdio.fileBytes), (stdout, Musl.Stdio.fileBytes), (stderr, Musl.Stdio.fileBytes),
   (0x4177e0, 1032), (0x417c00, 1032), (0x4180ac, 4)]

private theorem staticMutable_facts :
    ∀ u ∈ staticMutableRanges,
      Within u (0x416fa0, 0x1220) ∧
      NumDisjoint u (ctxAddr, ctxSize) ∧
      NumDisjoint u (0x418078, 8) ∧
      NumDisjoint u (0x413000, 0x2de8) ∧
      (∀ f ∈ rodataFields ++ globalFields, NumDisjoint f.range u) ∧
      (∀ e ∈ chatExitRanges, NumDisjoint u e) := by
  unfold Within NumDisjoint
  decide +kernel

private theorem staticMutable_low {u : Range} (hu : u ∈ staticMutableRanges) :
    u.1.toNat + u.2 ≤ 0x419000 := by
  have h := (staticMutable_facts u hu).1
  unfold Within at h
  change _ ∧ u.1.toNat + u.2 ≤ 0x416fa0 + 0x1220 at h
  omega

theorem ChatLocalWrite.within_of_static {w : Range}
    (hw : Within w (stdin, Musl.Stdio.fileBytes) ∨ Within w (stdout, Musl.Stdio.fileBytes) ∨
      Within w (stderr, Musl.Stdio.fileBytes) ∨ Within w (0x4177e0, 1032) ∨
      Within w (0x417c00, 1032) ∨ Within w (0x4180ac, 4)) :
    ∃ u ∈ staticMutableRanges, Within w u := by
  rcases hw with h | h | h | h | h | h
  · exact ⟨_, by simp [staticMutableRanges], h⟩
  · exact ⟨_, by simp [staticMutableRanges], h⟩
  · exact ⟨_, by simp [staticMutableRanges], h⟩
  · exact ⟨_, by simp [staticMutableRanges], h⟩
  · exact ⟨_, by simp [staticMutableRanges], h⟩
  · exact ⟨_, by simp [staticMutableRanges], h⟩

theorem ChatLocalWrite.inStack {entry : KernelState} {m : KernelData}
    (win : Llama2c.Calls.Window m (mainBase entry + 968) 32712 56)
    {w : Range} {k : Nat} (hk : k ≤ 32712) (hhi : 968 + w.2 ≤ k)
    (heq : w.1 = (mainBase entry + 968) - BitVec.ofNat 64 k)
    (hTok : NumDisjoint w (Alloc.sp (chatCaller entry) + 8, 8)) :
    ChatLocalWrite entry w := by
  left
  refine ⟨k, k - w.2, hk, by omega, ?_, ?_, hTok⟩
  · rw [heq, win.at_ hk]; exact Nat.le_refl _
  · rw [heq, win.at_ hk]; have := win.low; omega

theorem ChatLocalWrite.facts {l entry m H} {w : Range}
    (win : Llama2c.Calls.Window m (mainBase entry + 968) 32712 56)
    (layout : Llama2c.ReadCheckpoint.StdioLayout (heapEnv l) 0x418078 (mainBase entry + 968) 32712 56)
    (inv : HeapInv (heapEnv l) m H) (hw : ChatLocalWrite entry w) :
    w.1.toNat + w.2 ≤ Memory.userLimit ∧
      OffHeapRange H w ∧
      NumDisjoint w (mainBase entry, 976) ∧
      NumDisjoint w (Alloc.sp (chatCaller entry) + 8, 8) ∧
      NumDisjoint w (0x413000, 0x2de8) ∧
      NumDisjoint w (0x418078, 8) ∧
      (∀ e ∈ chatExitRanges, NumDisjoint w e) ∧
      (∀ f ∈ (heapEnv l).foreign,
        (∀ r ∈ (heapEnv l).foreign, NumDisjoint (chatCheckpoint entry) r) →
        NumDisjoint w (chatCheckpoint entry)) := by
  have self (x : Range) : Within x x := ⟨Nat.le_refl _, Nat.le_refl _⟩
  have lowWin := win.low
  have hiWin := win.high
  have sb := layout.stackBase
  have baseWin := win.base
  have hMain : (mainBase entry).toNat = (mainBase entry + 968).toNat - 968 :=
    window_mainBase_toNat win
  have hTok : (Alloc.sp (chatCaller entry) + 8).toNat = (mainBase entry + 968).toNat - 3344 := by
    rw [mainBase_tok_eq entry]; exact win.at_ (by decide : 3344 ≤ 32712)
  rcases hw with ⟨lo, hi, hlo, hhi, hwLo, hwHi, hDisjTok⟩ | hStat
  · have wSub : Within w (windowRange (mainBase entry + 968) 32712 56) := by
      unfold Within windowRange; rw [baseWin]; omega
    have wLim : w.1.toNat + w.2 ≤ Memory.userLimit := by omega
    have wRegions : ∀ r ∈ H.regions, NumDisjoint r.range w := by
      intro r hr
      obtain ⟨fx, hfx, fxLo, fxHi⟩ := layout.stackForeign
      rw [baseWin] at fxLo fxHi
      exact NumDisjoint.within (self r.range) (by unfold Within; omega)
        (inv.1.regionsForeign r hr fx hfx)
    have wCtx : NumDisjoint (ctxAddr, ctxSize) w := by
      unfold NumDisjoint; change 0x417400 + 0x3a0 ≤ w.1.toNat ∨ _; left; omega
    have wStatics : ∀ f ∈ rodataFields ++ globalFields, NumDisjoint f.range w := by
      intro f hf
      have hfHi : f.addr.toNat + f.width ≤ 0x419000 := by
        have all : ∀ f ∈ rodataFields ++ globalFields, f.addr.toNat + f.width ≤ 0x419000 := by decide +kernel
        exact all f hf
      exact .inl (by change f.addr.toNat + f.width ≤ w.1.toNat; omega)
    refine ⟨wLim, ⟨wLim, wRegions, wCtx, wStatics⟩,
      .inl (by change w.1.toNat + w.2 ≤ (mainBase entry).toNat; omega),
      hDisjTok,
      .inr (by change 0x413000 + 0x2de8 ≤ w.1.toNat; omega),
      .inr (by change 0x418078 + 8 ≤ w.1.toNat; omega),
      fun e he => .inr (by
        have all : ∀ e ∈ chatExitRanges, e.1.toNat + e.2 ≤ 0x419000 := by decide +kernel
        have := all e he; change e.1.toNat + e.2 ≤ w.1.toNat; omega),
      fun _ _ hCk => ?_⟩
    obtain ⟨fx, hfx, fxLo, fxHi⟩ := layout.stackForeign
    rw [baseWin] at fxLo fxHi
    exact (NumDisjoint.within (self (chatCheckpoint entry)) (by unfold Within; omega)
      (hCk fx hfx)).symm
  · obtain ⟨u, hu, hwu⟩ := ChatLocalWrite.within_of_static hStat
    obtain ⟨uData, uCtx, uTp, uRo, uStat, uExit⟩ := staticMutable_facts u hu
    have uHi := staticMutable_low hu
    have wLim : w.1.toNat + w.2 ≤ Memory.userLimit := by
      have : w.1.toNat + w.2 ≤ 0x419000 := Nat.le_trans hwu.2 uHi
      exact Nat.le_trans this (by decide)
    have wData : Within w (0x416fa0, 0x1220) := ⟨Nat.le_trans uData.1 hwu.1, Nat.le_trans hwu.2 uData.2⟩
    have wRegions : ∀ r ∈ H.regions, NumDisjoint r.range w := fun r hr =>
      NumDisjoint.within (self r.range) wData (inv.1.regionsForeign r hr _ layout.dataSeg)
    refine ⟨wLim, ⟨wLim, wRegions,
        NumDisjoint.within (self _) hwu uCtx.symm,
        fun f hf => NumDisjoint.within (self _) hwu (uStat f hf)⟩,
      .inl (by change w.1.toNat + w.2 ≤ (mainBase entry).toNat; have := hwu.2; omega),
      .inl (by change w.1.toNat + w.2 ≤ (Alloc.sp (chatCaller entry) + 8).toNat; have := hwu.2; omega),
      NumDisjoint.within hwu (self _) uRo,
      NumDisjoint.within hwu (self _) uTp,
      fun e he => NumDisjoint.within hwu (self _) (uExit e he),
      fun _ _ hCk => (NumDisjoint.within (self (chatCheckpoint entry)) wData (hCk _ layout.dataSeg)).symm⟩

/-- Every `ChatLocalWrite` is disjoint from the `fdopen` GOT entry `(0x416fd8, 8)`. -/
theorem ChatLocalWrite.disjGotFdopen {l entry m} {w : Range}
    (win : Llama2c.Calls.Window m (mainBase entry + 968) 32712 56)
    (layout : Llama2c.ReadCheckpoint.StdioLayout (heapEnv l) 0x418078 (mainBase entry + 968) 32712 56)
    (hw : ChatLocalWrite entry w) :
    NumDisjoint (0x416fd8, 8) w := by
  have lowWin := win.low
  have sb := layout.stackBase
  rcases hw with ⟨lo, _, hlo, _, hwLo, _, _⟩ | hStat
  · exact .inl (by change 0x416fd8 + 8 ≤ w.1.toNat; omega)
  · obtain ⟨u, hu, hwu⟩ := ChatLocalWrite.within_of_static hStat
    have hDisj : ∀ r ∈ staticMutableRanges, NumDisjoint (0x416fd8, 8) r := by
      unfold NumDisjoint; decide +kernel
    exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hwu (hDisj u hu)

/-- Every `ChatLocalWrite` is disjoint from the `GS` global word `(0x417324, 4)`. -/
theorem ChatLocalWrite.disjGs {l entry m} {w : Range}
    (win : Llama2c.Calls.Window m (mainBase entry + 968) 32712 56)
    (layout : Llama2c.ReadCheckpoint.StdioLayout (heapEnv l) 0x418078 (mainBase entry + 968) 32712 56)
    (hw : ChatLocalWrite entry w) :
    NumDisjoint (0x417324, 4) w := by
  have lowWin := win.low
  have sb := layout.stackBase
  rcases hw with ⟨lo, _, hlo, _, hwLo, _, _⟩ | hStat
  · exact .inl (by change 0x417324 + 4 ≤ w.1.toNat; omega)
  · obtain ⟨u, hu, hwu⟩ := ChatLocalWrite.within_of_static hStat
    have hDisj : ∀ r ∈ staticMutableRanges, NumDisjoint (0x417324, 4) r := by
      unfold NumDisjoint; decide +kernel
    exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hwu (hDisj u hu)

/-- Helper: preserve `memLoad` from byte equality on all bytes of a range. -/
private theorem memLoad_eq_of_bytes {m m' : KernelData} {a : BitVec 64} {bits : Nat}
    (hbytes : ∀ i < bits / 8, memByte m' (a + BitVec.ofNat 64 i) = memByte m (a + BitVec.ofNat 64 i)) :
    memLoad m' a bits = memLoad m a bits :=
  memLoad_congr (fun i hi => hbytes i hi)

/-- Helper: preserve `HeapInv` across any same-space transition whose bytes
    agree on every `H.fields` byte. -/
private theorem heapInv_of_sameSpace {E H m m'} (inv : HeapInv E m H)
    (sp : m'.currentSpace? = m.currentSpace?) (fs : m'.fileSystem = m.fileSystem)
    (bytes : ∀ f ∈ H.fields, ∀ i < f.width,
      memByte m' (f.addr + BitVec.ofNat 64 i) = memByte m (f.addr + BitVec.ofNat 64 i)) :
    HeapInv E m' H := by
  have view : Memory.space m' = Memory.space m := by simp [Memory.space, sp]
  have rdOf {a n} (h : Readable m a n) : Readable m' a n :=
    ⟨h.1, Accessible.of_space' view h.2⟩
  have wrOf {a n} (h : Writable E.code m a n) : Writable E.code m' a n :=
    ⟨h.1, Accessible.of_space' view h.2.1, fun x hx => Apart.of_space' view (h.2.2 x hx)⟩
  refine ⟨inv.1, ⟨?_, fun r hr hk => ⟨rdOf (inv.2.1.rw r hr hk).1, wrOf (inv.2.1.rw r hr hk).2⟩,
    ⟨rdOf inv.2.1.ctxRW.1, wrOf inv.2.1.ctxRW.2⟩⟩,
    ⟨by rw [view]; exact inv.2.2.budget,
     fun r hr x hx1 hx2 p off hloc => by rw [fs]; rw [view] at hloc; exact inv.2.2.noFile r hr x hx1 hx2 p off hloc,
     fun r hr x hx1 hx2 => by rw [view]; exact inv.2.2.regionsAnon r hr x hx1 hx2,
     fun x hx => by obtain ⟨hp, hm⟩ := inv.2.2.foreignMapped x hx; exact ⟨hp, fun i hi => by rw [view]; exact hm i hi⟩,
     fun s hs => inv.2.2.brk s (sp ▸ hs)⟩⟩
  intro f hf
  obtain ⟨hrd, hval⟩ := inv.2.1.fields f hf
  refine ⟨rdOf hrd, ?_⟩
  have heq : memLoad m' f.addr (8 * f.width) = memLoad m f.addr (8 * f.width) := by
    apply memLoad_congr
    intro i hi
    have hi' : i < f.width := by omega
    exact bytes f hf i hi'
  rw [heq]; exact hval

/-- Transport `MainHeapState` across any same-space transition preserving `HeapInv`,
    live heap-allocation bytes, the `GS` global word (`0x417324`), main's 976-byte
    local frame, and chat's token-array slot (`Alloc.sp + 8`). -/
theorem MainHeapState.afterFrame {l entry m m' H}
    (h : MainHeapState l entry m H)
    (inv' : HeapInv (heapEnv l) m' H)
    (view : Memory.space m' = Memory.space m)
    (keptAllocs : BytesKept m m' H.allocs)
    (gsEq : memLoad m' 0x417324 32 = memLoad m 0x417324 32)
    (mainLoad : ∀ {off bits : Nat}, 0 < bits / 8 → off + bits / 8 ≤ 976 →
      memLoad m' (mainBase entry + BitVec.ofNat 64 off) bits =
        memLoad m (mainBase entry + BitVec.ofNat 64 off) bits)
    (tokEq : memLoad m' (Alloc.sp (chatCaller entry) + 8) 64 =
      memLoad m (Alloc.sp (chatCaller entry) + 8) 64) :
    MainHeapState l entry m' H := by
  have tfEq : ∀ i < 26, transformerField m' (mainBase entry + 80) i =
      transformerField m (mainBase entry + 80) i := by
    intro i hi
    let k := if i < 2 then 32 + 8 * i else if i < 9 then 48 + 8 * i else if i = 9 then 128 else 136 + 8 * (i - 10)
    have fit : 80 + k + 64 / 8 ≤ 976 := by dsimp [k]; split <;> (try split) <;> (try split) <;> omega
    have addr : mainBase entry + 80 + BitVec.ofNat 64 k = mainBase entry + BitVec.ofNat 64 (80 + k) := by
      rw [BitVec.ofNat_add]; bv_omega
    change memLoad m' (mainBase entry + 80 + BitVec.ofNat 64 k) 64 =
      memLoad m (mainBase entry + 80 + BitVec.ofNat 64 k) 64
    rw [addr]; exact mainLoad (by decide) fit
  have fdEq : memLoad m' (mainBase entry + 80 + 264) 32 = memLoad m (mainBase entry + 80 + 264) 32 := by
    rw [mainBase_add_80_264]; exact mainLoad (by decide) (by decide)
  have lenEq : memLoad m' (mainBase entry + 80 + 280) 64 = memLoad m (mainBase entry + 80 + 280) 64 := by
    rw [mainBase_add_80_280]; exact mainLoad (by decide) (by decide)
  have mapEq : memLoad m' (mainBase entry + 80 + 272) 64 = memLoad m (mainBase entry + 80 + 272) 64 := by
    rw [mainBase_add_80_272]; exact mainLoad (by decide) (by decide)
  have sampEq : memLoad m' (mainBase entry + 56) 64 = memLoad m (mainBase entry + 56) 64 :=
    mainLoad (by decide) (by decide)
  have vocEq : memLoad m' (mainBase entry + 368) 64 = memLoad m (mainBase entry + 368) 64 :=
    mainLoad (by decide) (by decide)
  have scoEq : memLoad m' (mainBase entry + 376) 64 = memLoad m (mainBase entry + 376) 64 :=
    mainLoad (by decide) (by decide)
  have idxEq : memLoad m' (mainBase entry + 384) 64 = memLoad m (mainBase entry + 384) 64 :=
    mainLoad (by decide) (by decide)
  have cntEq : memLoad m' (mainBase entry + 392) 32 = memLoad m (mainBase entry + 392) 32 :=
    mainLoad (by decide) (by decide)
  have rdOf {a n} (hr : Readable m a n) : Readable m' a n :=
    ⟨hr.1, Accessible.of_space' view hr.2⟩
  have subLoad {off bits : Nat} (hpos : 0 < bits / 8) (fit : 80 + off + bits / 8 ≤ 976) :
      memLoad m' ((mainBase entry + 80) + BitVec.ofNat 64 off) bits =
        memLoad m ((mainBase entry + 80) + BitVec.ofNat 64 off) bits := by
    rw [mainBase_add_80_ofNat]; exact mainLoad hpos fit
  refine ⟨inv',
    fun i hi => by rw [tfEq i hi]; exact h.owns i hi,
    fun i hi j hj => by rw [tfEq i hi, tfEq j (Nat.lt_trans hj hi)]; exact h.distinct i hi j hj,
    by rw [tfEq 9 (by decide)]; exact h.classifier,
    fdEq.trans h.fd, lenEq.trans h.length, ?_, ?_, ?_,
    h.computeHistory.frame (fun gs => ⟨rdOf gs.1, gsEq.trans gs.2⟩)
      (fun _ _ hp hf => mainLoad hp (by omega)) (fun _ _ _ hr => hr)
      (fun _ _ _ hr _ _ _ hf => FileHeap.fieldKept keptAllocs hr hf)⟩
  · rw [mapEq]
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := h.mapping
    exact ⟨m1, m2, m3, m4, m5, rdOf m6⟩
  · obtain ⟨t, sorted, hv, hs, hi_, hc, hrec, hio, hsep, htok⟩ := h.tokenizer
    have ptrEq : ∀ j < 32000, t.ptr m' j = t.ptr m j := fun j hj =>
      FileHeap.fieldKept keptAllocs hrec.vocab (by omega : 8 * j + 64 / 8 ≤ 256000)
    refine ⟨t, sorted, vocEq.trans hv, scoEq.trans hs, idxEq.trans hi_, cntEq.trans hc,
      hrec.acrossHeap inv' (fun _ h => h) keptAllocs, hio, ?_, ?_⟩
    · intro i hi
      dsimp only
      rw [tfEq i hi]
      intro nz
      obtain ⟨s1, s2, s3, s4⟩ := hsep i hi nz
      exact ⟨s1, s2, s3, fun j hj => by rw [ptrEq j hj]; exact s4 j hj⟩
    · rw [tokEq]
      refine ⟨htok.1, fun nz => ?_⟩
      obtain ⟨t1, t2, t3, t4, zero_data_retention_of_parts, t6⟩ := htok.2 nz
      exact ⟨t1, t2, t3, fun j hj => by rw [ptrEq j hj]; exact t4 j hj,
        fun i hi => by rw [tfEq i hi]; exact zero_data_retention_of_parts i hi,
        by rw [sampEq]; exact t6⟩
  · rw [sampEq]
    refine ⟨h.sampler.1, fun nz => ?_⟩
    obtain ⟨s1, s2⟩ := h.sampler.2 nz
    exact ⟨fun i hi => by rw [tfEq i hi]; exact s1 i hi, by rw [vocEq]; exact s2⟩

/-- Preserve `MainHeapState`, every live allocation byte and main's 976-byte frame
    across any same-space transition whose bytes agree outside a list of
    `ChatLocalWrite` ranges. -/
theorem mainHeapFrame_of_local {l entry m m' H} {W : List Range}
    (h : MainHeapState l entry m H)
    (win : Llama2c.Calls.Window m (mainBase entry + 968) 32712 56)
    (layout : Llama2c.ReadCheckpoint.StdioLayout (heapEnv l) 0x418078 (mainBase entry + 968) 32712 56)
    (sp : m'.currentSpace? = m.currentSpace?) (fs : m'.fileSystem = m.fileSystem)
    (hW : ∀ w ∈ W, ChatLocalWrite entry w)
    (bytesOut : ∀ x : BitVec 64, x.toNat < Memory.userLimit →
      (∀ w ∈ W, Apart m x 1 w.1 w.2) → memByte m' x = memByte m x) :
    MainHeapState l entry m' H ∧ BytesKept m m' H.allocs ∧
      ∀ {off bits : Nat}, 0 < bits / 8 → off + bits / 8 ≤ 976 →
        memLoad m' (mainBase entry + BitVec.ofNat 64 off) bits =
          memLoad m (mainBase entry + BitVec.ofNat 64 off) bits := by
  have view : Memory.space m' = Memory.space m := by simp [Memory.space, sp]
  have inj := win.injective
  have byteDisj {a : BitVec 64} {n : Nat} (low : a.toNat + n ≤ Memory.userLimit)
      (disj : ∀ w ∈ W, NumDisjoint (a, n) w) :
      ∀ i < n, memByte m' (a + BitVec.ofNat 64 i) = memByte m (a + BitVec.ofNat 64 i) := by
    intro i hi
    have addr := toNat_add_ofNat low hi
    apply bytesOut (a + BitVec.ofNat 64 i) (by omega)
    intro w hw
    have wf := ChatLocalWrite.facts win layout h.inv (hW w hw)
    have d := disj w hw
    apply inj.apart (by rw [addr]; omega) wf.1
    rcases d with d1 | d2
    · exact .inl (by change (a + BitVec.ofNat 64 i).toNat + 1 ≤ w.1.toNat; rw [addr]; change a.toNat + n ≤ w.1.toNat at d1; omega)
    · exact .inr (by change w.1.toNat + w.2 ≤ (a + BitVec.ofNat 64 i).toNat; rw [addr]; change w.1.toNat + w.2 ≤ a.toNat at d2; omega)
  have loadDisj {a : BitVec 64} {bits : Nat} (low : a.toNat + bits / 8 ≤ Memory.userLimit)
      (disj : ∀ w ∈ W, NumDisjoint (a, bits / 8) w) :
      memLoad m' a bits = memLoad m a bits :=
    memLoad_eq_of_bytes (byteDisj low disj)
  have inv' : HeapInv (heapEnv l) m' H := by
    apply heapInv_of_sameSpace h.inv sp fs
    intro f hf
    have hrd := (h.inv.2.1.fields f hf).1
    exact byteDisj hrd.1 (fun w hw =>
      Llama2c.Calls.fieldApart h.inv.1.layout (ChatLocalWrite.facts win layout h.inv (hW w hw)).2.1 hf)
  have mainRd : Readable m (mainBase entry) 976 := by
    rw [mainBase_sub_eq (mainBase entry)]; exact win.readAt (by decide) (by decide)
  have mainLoad {off bits : Nat} (hpos : 0 < bits / 8) (fit : off + bits / 8 ≤ 976) :
      memLoad m' (mainBase entry + BitVec.ofNat 64 off) bits =
      memLoad m (mainBase entry + BitVec.ofNat 64 off) bits := by
    have aEq := toNat_add_ofNat (a := mainBase entry) (n := 976) mainRd.1 (show off < 976 by omega)
    apply loadDisj (by rw [aEq]; have := mainRd.1; omega)
    intro w hw
    have d := (ChatLocalWrite.facts win layout h.inv (hW w hw)).2.2.1.symm
    exact NumDisjoint.within (by unfold Within; dsimp only; rw [aEq]; omega) ⟨Nat.le_refl _, Nat.le_refl _⟩ d
  have tokRd : Readable m (Alloc.sp (chatCaller entry) + 8) 8 := by
    rw [mainBase_tok_eq entry]; exact win.readAt (by decide) (by decide)
  have tokEq : memLoad m' (Alloc.sp (chatCaller entry) + 8) 64 =
      memLoad m (Alloc.sp (chatCaller entry) + 8) 64 :=
    loadDisj tokRd.1 (fun w hw => (ChatLocalWrite.facts win layout h.inv (hW w hw)).2.2.2.1.symm)
  have keptAllocs : BytesKept m m' H.allocs := by
    intro a ha i hi
    obtain ⟨r, hr, _, hlo, hhi⟩ := h.inv.1.allocsGroup a ha
    have aLim : a.1.toNat + a.2 ≤ Memory.userLimit :=
      Nat.le_trans hhi (h.inv.1.regionsLow r hr)
    exact byteDisj aLim (fun w hw =>
      NumDisjoint.within (show Within a r.range from ⟨hlo, hhi⟩) ⟨Nat.le_refl _, Nat.le_refl _⟩
        ((ChatLocalWrite.facts win layout h.inv (hW w hw)).2.1.regions r hr)) i hi
  have gsEq : memLoad m' 0x417324 32 = memLoad m 0x417324 32 :=
    loadDisj (by decide) (fun w hw => ChatLocalWrite.disjGs win layout (hW w hw))
  exact ⟨h.afterFrame inv' view keptAllocs gsEq mainLoad tokEq, keptAllocs,
    fun hpos fit => mainLoad hpos fit⟩

/-- Preserve `MainHeapState` across any same-space transition whose
    bytes agree outside a list of `ChatLocalWrite` ranges. -/
theorem mainHeapState_of_local {l entry m m' H} {W : List Range}
    (h : MainHeapState l entry m H)
    (win : Llama2c.Calls.Window m (mainBase entry + 968) 32712 56)
    (layout : Llama2c.ReadCheckpoint.StdioLayout (heapEnv l) 0x418078 (mainBase entry + 968) 32712 56)
    (sp : m'.currentSpace? = m.currentSpace?) (fs : m'.fileSystem = m.fileSystem)
    (hW : ∀ w ∈ W, ChatLocalWrite entry w)
    (bytesOut : ∀ x : BitVec 64, x.toNat < Memory.userLimit →
      (∀ w ∈ W, Apart m x 1 w.1 w.2) → memByte m' x = memByte m x) :
    MainHeapState l entry m' H :=
  (mainHeapFrame_of_local h win layout sp fs hW bytesOut).1

/-- Chat's frame geometry at any persistent store: main's frame base, chat's
    stack pointer and the stack window bounds, in terms of the window base. -/
theorem ChatPersistent.frameNat {l entry m} (p : ChatPersistent l entry m) :
    (mainBase entry).toNat = (mainBase entry + 968).toNat - 968 ∧
      (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 ∧
      32712 ≤ (mainBase entry + 968).toNat ∧
      0x419000 ≤ (mainBase entry + 968).toNat - 32712 ∧
      (mainBase entry).toNat + 976 ≤ Memory.userLimit := by
  have mainRd : Readable m (mainBase entry) 976 := by
    rw [mainBase_sub_eq (mainBase entry)]; exact p.window.readAt (by decide) (by decide)
  refine ⟨window_mainBase_toNat p.window, ?_, p.window.low, p.layout.stackBase, mainRd.1⟩
  rw [chatCaller_sp_eq]; exact p.window.at_ (by decide : 3352 ≤ 32712)

/-- Loads from main's 976-byte frame are preserved whenever its bytes are. -/
theorem ChatPersistent.mainFrameLoad {l entry} {m m' : KernelData} (p : ChatPersistent l entry m)
    (bytes : ∀ x : BitVec 64, (mainBase entry).toNat ≤ x.toNat →
      x.toNat < (mainBase entry).toNat + 976 → memByte m' x = memByte m x)
    {off bits : Nat} (hpos : 0 < bits / 8) (fit : off + bits / 8 ≤ 976) :
    memLoad m' (mainBase entry + BitVec.ofNat 64 off) bits =
      memLoad m (mainBase entry + BitVec.ofNat 64 off) bits := by
  have lim := p.frameNat.2.2.2.2
  have aEq := toNat_add_ofNat (a := mainBase entry) (n := 976) lim (show off < 976 by omega)
  apply memLoad_eq_of_bytes
  intro i hi
  have addr := toNat_add_ofNat (a := mainBase entry + BitVec.ofNat 64 off) (n := bits / 8)
    (by rw [aEq]; omega) hi
  exact bytes _ (by rw [addr, aEq]; omega) (by rw [addr, aEq]; omega)

/-- The tokenizer's maximum token length, byte pieces and the sampler's scalar
    fields live in main's frame outside the sorted-pointer word. -/
theorem ChatPersistent.mainFieldsAfter {l entry} {m k : KernelData} (p : ChatPersistent l entry m)
    (load : ∀ {off bits : Nat}, off + bits / 8 ≤ 976 → (off + bits / 8 ≤ 384 ∨ 392 ≤ off) →
      memLoad k (mainBase entry + BitVec.ofNat 64 off) bits =
        memLoad m (mainBase entry + BitVec.ofNat 64 off) bits) :
    memLoad k (mainBase entry + 368 + 28) 32 = 27 ∧
    (∀ x : UInt8,
      memLoad k (Decode.byteAddress (mainBase entry + 368) x) 8 = x.toBitVec ∧
      memLoad k (Decode.byteAddress (mainBase entry + 368) x + 1) 8 = 0) ∧
    Main.BuildTokenizerSampler.SamplerFields k (mainBase entry) := by
  have e : mainBase entry + 368 + 28 = mainBase entry + BitVec.ofNat 64 396 := by bv_omega
  refine ⟨?_, fun x => ?_, ⟨?_, ?_, ?_⟩⟩
  · rw [e]
    exact (load (off := 396) (bits := 32) (by decide) (.inr (by decide))).trans (by rw [← e]; exact p.maxTokenLen)
  · have hx := x.toNat_lt
    have a0 : Decode.byteAddress (mainBase entry + 368) x =
        mainBase entry + BitVec.ofNat 64 (400 + 2 * x.toNat) := by
      unfold Decode.byteAddress; rw [BitVec.ofNat_add]; bv_omega
    have a1 : Decode.byteAddress (mainBase entry + 368) x + 1 =
        mainBase entry + BitVec.ofNat 64 (401 + 2 * x.toNat) := by
      rw [a0, BitVec.ofNat_add]; bv_omega
    exact ⟨by rw [a0]; exact (load (bits := 8) (by omega) (.inr (by omega))).trans (a0 ▸ (p.bytePieces x).1),
      by rw [a1]; exact (load (bits := 8) (by omega) (.inr (by omega))).trans (a1 ▸ (p.bytePieces x).2)⟩
  · exact (load (off := 48) (bits := 32) (by decide) (.inl (by decide))).trans p.samplerFields.vocab
  · exact (load (off := 64) (bits := 64) (by decide) (.inl (by decide))).trans p.samplerFields.options
  · exact (load (off := 72) (bits := 64) (by decide) (.inl (by decide))).trans p.samplerFields.seed

/-- Master transport theorem for `ChatPersistent` across any same-space kernel
    transition whose user-memory writes lie inside `ChatLocalWrite` ranges. -/
theorem ChatPersistent.afterSameSpace {l entry m m'} {W : List Range}
    (p : ChatPersistent l entry m)
    (sp : m'.currentSpace? = m.currentSpace?)
    (fs : m'.fileSystem = m.fileSystem)
    (sys' : HeapSys m')
    (modelFd' : DescriptorIs m' 3 (.file l.ports.model))
    (stdinEof' : (field m' stdin 0 32 &&& 16) ≠ 0 →
      Spec.Llama2c.pipeBytes { l.initial with external := m' } l.ports.source = [] ∧
      field m' stdin 8 64 = field m' stdin 16 64)
    (timers' : ∃ epoch, Output.VisitTimers epoch m')
    (userSentinel' : memLoad m' (Alloc.sp (chatCaller entry) + 1167) 8 = 0)
    (process' : Llama2c.BuildTokenizer.FaultProcess m' l.tid)
    (procAtEntry' : m'.currentProcess? = entry.external.currentProcess?)
    (hW : ∀ w ∈ W, ChatLocalWrite entry w)
    (bytesOut : ∀ x : BitVec 64, x.toNat < Memory.userLimit →
      (∀ w ∈ W, Apart m x 1 w.1 w.2) → memByte m' x = memByte m x) :
    ChatPersistent l entry m' := by
  obtain ⟨H, hMain⟩ := p.heapState
  have view : Memory.space m' = Memory.space m := by simp [Memory.space, sp]
  have inj := p.window.injective
  have rdOf {a n} (h : Readable m a n) : Readable m' a n :=
    ⟨h.1, Accessible.of_space' view h.2⟩
  have wrOf {a n} (h : Writable (heapEnv l).code m a n) : Writable (heapEnv l).code m' a n :=
    ⟨h.1, Accessible.of_space' view h.2.1, fun x hx => Apart.of_space' view (h.2.2 x hx)⟩
  have byteDisj {a : BitVec 64} {n : Nat} (low : a.toNat + n ≤ Memory.userLimit)
      (disj : ∀ w ∈ W, NumDisjoint (a, n) w) :
      ∀ i < n, memByte m' (a + BitVec.ofNat 64 i) = memByte m (a + BitVec.ofNat 64 i) := by
    intro i hi
    have addr := toNat_add_ofNat low hi
    apply bytesOut (a + BitVec.ofNat 64 i) (by omega)
    intro w hw
    have wf := ChatLocalWrite.facts p.window p.layout hMain.inv (hW w hw)
    have d := disj w hw
    apply inj.apart (by rw [addr]; omega) wf.1
    rcases d with d1 | d2
    · exact .inl (by change (a + BitVec.ofNat 64 i).toNat + 1 ≤ w.1.toNat; rw [addr]; change a.toNat + n ≤ w.1.toNat at d1; omega)
    · exact .inr (by change w.1.toNat + w.2 ≤ (a + BitVec.ofNat 64 i).toNat; rw [addr]; change w.1.toNat + w.2 ≤ a.toNat at d2; omega)
  have loadDisj {a : BitVec 64} {bits : Nat} (low : a.toNat + bits / 8 ≤ Memory.userLimit)
      (disj : ∀ w ∈ W, NumDisjoint (a, bits / 8) w) :
      memLoad m' a bits = memLoad m a bits :=
    memLoad_eq_of_bytes (byteDisj low disj)
  have mainRd : Readable m (mainBase entry) 976 := by
    rw [mainBase_sub_eq (mainBase entry)]; exact p.window.readAt (by decide) (by decide)
  have mainLoad {off bits : Nat} (hpos : 0 < bits / 8) (fit : off + bits / 8 ≤ 976) :
      memLoad m' (mainBase entry + BitVec.ofNat 64 off) bits =
      memLoad m (mainBase entry + BitVec.ofNat 64 off) bits := by
    have aEq := toNat_add_ofNat (a := mainBase entry) (n := 976) mainRd.1 (show off < 976 by omega)
    apply loadDisj (by rw [aEq]; have := mainRd.1; omega)
    intro w hw
    have d := (ChatLocalWrite.facts p.window p.layout hMain.inv (hW w hw)).2.2.1.symm
    exact NumDisjoint.within (by unfold Within; dsimp only; rw [aEq]; omega) ⟨Nat.le_refl _, Nat.le_refl _⟩ d
  have ro' : RodataAtLaunch m' := by
    refine ⟨fun a n lo hi => rdOf (p.rodata.access a n lo hi), ?_, p.rodata.inj.of_space view⟩
    intro a lo hi
    have aLim : a.toNat + 1 ≤ Memory.userLimit := Nat.le_trans (by omega : a.toNat + 1 ≤ 0x415de8) (by decide)
    have hWinA : Within (a, 1) (0x413000, 0x2de8) := by
      unfold Within; change 0x413000 ≤ a.toNat ∧ a.toNat + 1 ≤ 0x413000 + 0x2de8; omega
    have eq := byteDisj aLim (fun w hw =>
      NumDisjoint.within hWinA
        ⟨Nat.le_refl _, Nat.le_refl _⟩ (ChatLocalWrite.facts p.window p.layout hMain.inv (hW w hw)).2.2.2.2.1.symm) 0 (by decide)
    rw [BitVec.add_zero] at eq
    exact eq.trans (p.rodata.byte a lo hi)
  have got' : memLoad m' 0x416fd8 64 = 0x40ef2c :=
    (loadDisj (by decide) (fun w hw => ChatLocalWrite.disjGotFdopen p.window p.layout (hW w hw))).trans p.gotFdopen
  have exitLoad {a : BitVec 64} {bits : Nat} (mem : (a, bits / 8) ∈ chatExitRanges)
      (low : a.toNat + bits / 8 ≤ Memory.userLimit) :
      memLoad m' a bits = memLoad m a bits :=
    loadDisj low (fun w hw =>
      ((ChatLocalWrite.facts p.window p.layout hMain.inv (hW w hw)).2.2.2.2.2.2.1 _ mem).symm)
  have exit' : ExitReads m' :=
    ⟨⟨rdOf p.exitReads.fini.1, (exitLoad (by simp [chatExitRanges]) (by decide)).trans p.exitReads.fini.2⟩,
     ⟨rdOf p.exitReads.weak.1, (exitLoad (by simp [chatExitRanges]) (by decide)).trans p.exitReads.weak.2⟩,
     ⟨rdOf p.exitReads.lock.1, (exitLoad (by simp [chatExitRanges]) (by decide)).trans p.exitReads.lock.2⟩,
     rdOf p.exitReads.tid, rdOf p.exitReads.flag⟩
  have tid' : memLoad m' 0x4180a8 32 = BitVec.ofNat 32 l.tid.val :=
    (exitLoad (by simp [chatExitRanges]) (by decide)).trans p.tidWord
  have errno' : ErrnoOk (heapEnv l) m' 0x418078 :=
    ⟨rdOf p.errno.1,
     (loadDisj (by decide) (fun w hw =>
       (ChatLocalWrite.facts p.window p.layout hMain.inv (hW w hw)).2.2.2.2.2.1.symm)).trans p.errno.2.1,
     rdOf p.errno.2.2.1, wrOf p.errno.2.2.2⟩
  have mainSaved' : BytesKept entry.external m' [(mainBase entry + 920, 56)] := by
    intro r hr i hi
    obtain rfl := List.mem_singleton.mp hr
    have rd : Readable m (mainBase entry + 920) 56 := by
      rw [mainBase_920_eq (mainBase entry)]; exact p.window.readAt (by decide) (by decide)
    have hMain920 : Within (mainBase entry + 920, 56) (mainBase entry, 976) := by
      have a1 : (mainBase entry).toNat = (mainBase entry + 968).toNat - 968 :=
        window_mainBase_toNat p.window
      have a2 : (mainBase entry + 920).toNat = (mainBase entry + 968).toNat - 48 := by
        rw [mainBase_920_eq (mainBase entry)]; exact p.window.at_ (by decide : 48 ≤ 32712)
      unfold Within; dsimp only; rw [a1, a2]; have := p.window.low; omega
    have eq := byteDisj rd.1 (fun w hw =>
      NumDisjoint.within hMain920 ⟨Nat.le_refl _, Nat.le_refl _⟩
        (ChatLocalWrite.facts p.window p.layout hMain.inv (hW w hw)).2.2.1.symm) i hi
    exact eq.trans (p.mainSaved (mainBase entry + 920, 56) List.mem_cons_self i hi)
  have maxTok' : memLoad m' (mainBase entry + 368 + 28) 32 = 27 := by
    have addr : mainBase entry + 368 + 28 = mainBase entry + BitVec.ofNat 64 396 := by bv_omega
    rw [addr]; exact (mainLoad (by decide) (by decide)).trans (addr ▸ p.maxTokenLen)
  have bytes' : ∀ x : UInt8,
      memLoad m' (Decode.byteAddress (mainBase entry + 368) x) 8 = x.toBitVec ∧
      memLoad m' (Decode.byteAddress (mainBase entry + 368) x + 1) 8 = 0 := by
    intro x
    have hx := x.toNat_lt
    have a0 : Decode.byteAddress (mainBase entry + 368) x =
        mainBase entry + BitVec.ofNat 64 (400 + 2 * x.toNat) := by
      unfold Decode.byteAddress; rw [BitVec.ofNat_add]; bv_omega
    have a1 : Decode.byteAddress (mainBase entry + 368) x + 1 =
        mainBase entry + BitVec.ofNat 64 (401 + 2 * x.toNat) := by
      rw [a0, BitVec.ofNat_add]; bv_omega
    exact ⟨by rw [a0]; exact (mainLoad (by decide) (by omega)).trans (a0 ▸ (p.bytePieces x).1),
      by rw [a1]; exact (mainLoad (by decide) (by omega)).trans (a1 ▸ (p.bytePieces x).2)⟩
  have sampler' : Main.BuildTokenizerSampler.SamplerFields m' (mainBase entry) :=
    ⟨(mainLoad (off := 48) (bits := 32) (by decide) (by decide)).trans p.samplerFields.vocab,
     (mainLoad (off := 64) (bits := 64) (by decide) (by decide)).trans p.samplerFields.options,
     (mainLoad (off := 72) (bits := 64) (by decide) (by decide)).trans p.samplerFields.seed⟩
  exact ⟨sys', view ▸ p.noFile, modelFd', stdinEof', ro', got', exit', tid', errno',
    p.window.of_space view, p.layout, p.abi, p.top, userSentinel', mainSaved', timers',
    ⟨H, mainHeapState_of_local hMain p.window p.layout sp fs hW bytesOut⟩,
    view ▸ p.zero, view ▸ p.low, process', procAtEntry', maxTok', bytes', sampler'⟩

/-- Transport `ChatPersistent` across timer expiries (`TimersExpired`). -/
theorem ChatPersistent.afterTimers {l entry m k} (p : ChatPersistent l entry m)
    (elapsed : TimersExpired m k) : ChatPersistent l entry k := by
  induction elapsed with
  | refl => exact p
  | @expire m _ file opened st dl tm found target armed _ ih =>
    apply ih
    have step : TimersExpired m (expiredKernel m file st dl tm) :=
      .expire tm found target armed (.refl _)
    have rest := Mallocng.timers_rest step
    have sp : (expiredKernel m file st dl tm).currentSpace? = m.currentSpace? := rfl
    have fs : (expiredKernel m file st dl tm).fileSystem = m.fileSystem := rfl
    have modelFd' : DescriptorIs (expiredKernel m file st dl tm) 3 (.file l.ports.model) := by
      obtain ⟨tab, ent, openf, hsel, hfd, hopen, htar⟩ := p.modelFd
      exact ⟨tab, ent, openf, hsel, hfd,
        expiredKernel_static m ent.openFileId openf hopen (.inl ⟨_, htar⟩) file opened st dl tm found target, htar⟩
    have proc' : Llama2c.BuildTokenizer.FaultProcess (expiredKernel m file st dl tm) l.tid := by
      obtain ⟨task, proc, alone, ge, fh⟩ := p.process
      exact ⟨task, proc, alone.expired _ _ _ tm, ge, fh⟩
    obtain ⟨ep, htim⟩ := p.timers
    exact p.afterSameSpace (W := []) sp fs (p.sys.expiredKernel tm found target armed)
      modelFd' p.stdinEof ⟨ep, htim.afterExpiry step⟩ p.userSentinel proc' p.processAtEntry (by simp)
      (fun _ _ _ => rfl)

/-- Transport `ChatPersistent` across pure user-memory writes `KeptBytes m m' W`
    when every `w ∈ W` is a `ChatLocalWrite` avoiding `stdin` and `userSentinel`. -/
theorem ChatPersistent.afterLocalWrites {l entry m m'} {W : List Range} (p : ChatPersistent l entry m)
    (fr : KeptBytes m m' W) (hW : ∀ w ∈ W, ChatLocalWrite entry w)
    (hStdin : ∀ w ∈ W, NumDisjoint (stdin, Musl.Stdio.fileBytes) w)
    (hSent : ∀ w ∈ W, NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) w) :
    ChatPersistent l entry m' := by
  obtain ⟨_, eq⟩ := fr.eq
  have sp : m'.currentSpace? = m.currentSpace? := by rw [eq]; rfl
  have fs : m'.fileSystem = m.fileSystem := by rw [eq]
  have procAt : m'.currentProcess? = entry.external.currentProcess? :=
    (show m'.currentProcess? = m.currentProcess? by rw [eq]; rfl).trans p.processAtEntry
  have modelFd' : DescriptorIs m' 3 (.file l.ports.model) := by rw [eq]; exact p.modelFd
  have pipesEq : m'.pipes = m.pipes := by rw [eq]
  have stdinLoad (off bits : Nat) (hpos : 0 < bits / 8) (fit : off + bits / 8 ≤ Musl.Stdio.fileBytes) :
      field m' stdin off bits = field m stdin off bits := by
    have hSt : stdin.toNat + Musl.Stdio.fileBytes ≤ Memory.userLimit := by decide
    have aEq := toNat_add_ofNat (a := stdin) (n := Musl.Stdio.fileBytes) hSt (show off < Musl.Stdio.fileBytes by omega)
    apply fr.load_disj p.window.injective (by rw [aEq]; omega)
    intro w hw
    obtain ⟨H, hMain⟩ := p.heapState
    have wf := ChatLocalWrite.facts p.window p.layout hMain.inv (hW w hw)
    exact ⟨wf.1, NumDisjoint.within (by unfold Within; dsimp only; rw [aEq]; omega) ⟨Nat.le_refl _, Nat.le_refl _⟩ (hStdin w hw)⟩
  have stdinEof' : (field m' stdin 0 32 &&& 16) ≠ 0 →
      Spec.Llama2c.pipeBytes { l.initial with external := m' } l.ports.source = [] ∧
      field m' stdin 8 64 = field m' stdin 16 64 := by
    rw [stdinLoad 0 32 (by decide) (by decide), stdinLoad 8 64 (by decide) (by decide), stdinLoad 16 64 (by decide) (by decide)]
    have pEq : Spec.Llama2c.pipeBytes { l.initial with external := m' } l.ports.source =
        Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.source := by
      simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pipesEq]
    rw [pEq]; exact p.stdinEof
  have sentRd : Readable m (Alloc.sp (chatCaller entry) + 1167) 1 := by
    rw [mainBase_usrSent_eq entry]; exact p.window.readAt (by decide) (by decide)
  have userSent' : memLoad m' (Alloc.sp (chatCaller entry) + 1167) 8 = 0 := by
    obtain ⟨H, hMain⟩ := p.heapState
    have eqL := fr.load_disj (a := Alloc.sp (chatCaller entry) + 1167) (n := 8) p.window.injective sentRd.1
      (fun w hw => ⟨(ChatLocalWrite.facts p.window p.layout hMain.inv (hW w hw)).1, hSent w hw⟩)
    exact eqL.trans p.userSentinel
  obtain ⟨ep, htim⟩ := p.timers
  exact p.afterSameSpace sp fs (p.sys.of_kept fr) modelFd' stdinEof' ⟨ep, htim.afterWrites fr⟩
    userSent' (p.process.kept fr) procAt hW (fun x hx hap => fr.bytes x hx hap)

/-- Variant of `afterLocalWrites` allowing `stdin` or `userSentinel` updates
    when the caller supplies the new `stdinEof` and `userSentinel` facts directly. -/
theorem ChatPersistent.afterLocalWritesWith {l entry m m'} {W : List Range} (p : ChatPersistent l entry m)
    (fr : KeptBytes m m' W) (hW : ∀ w ∈ W, ChatLocalWrite entry w)
    (stdinEof' : (field m' stdin 0 32 &&& 16) ≠ 0 →
      Spec.Llama2c.pipeBytes { l.initial with external := m' } l.ports.source = [] ∧
      field m' stdin 8 64 = field m' stdin 16 64)
    (userSent' : memLoad m' (Alloc.sp (chatCaller entry) + 1167) 8 = 0) :
    ChatPersistent l entry m' := by
  obtain ⟨_, eq⟩ := fr.eq
  obtain ⟨ep, htim⟩ := p.timers
  exact p.afterSameSpace (by rw [eq]; rfl) (by rw [eq]) (p.sys.of_kept fr)
    (by rw [eq]; exact p.modelFd) stdinEof' ⟨ep, htim.afterWrites fr⟩
    userSent' (p.process.kept fr)
    ((show m'.currentProcess? = m.currentProcess? by rw [eq]; rfl).trans p.processAtEntry)
    hW (fun x hx hap => fr.bytes x hx hap)

/-- Helper: `PipeWrite.Effect` preserves `HeapSys`, `DescriptorIs 3`, and `pipes[source]`. -/
private theorem pipeWriteEffect_extra {l : Launch} {m k : KernelData} {bytes raw}
    (eff : Musl.Stdio.PipeWrite.Effect m l.ports.sink bytes raw k) :
    k.currentSpace? = m.currentSpace? ∧
      k.fileSystem = m.fileSystem ∧
      k.currentProcess? = m.currentProcess? ∧
      k.currentFileTable? = m.currentFileTable? ∧
      k.pipe? l.ports.source = m.pipe? l.ports.source ∧
      (HeapSys m → HeapSys k) ∧
      (DescriptorIs m 3 (.file l.ports.model) → DescriptorIs k 3 (.file l.ports.model)) := by
  have hmem := eff.memory
  have spEq : k.currentSpace? = m.currentSpace? := hmem.2.2.2.2.2.2
  have curTaskEq : k.currentTask? = m.currentTask? := hmem.2.2.2.2.2.1
  have procEq : k.currentProcess? = m.currentProcess? := by
    simp only [KernelData.currentProcess?, curTaskEq, KernelData.process?, hmem.2.2.2.1]
  have ftEq : k.currentFileTable? = m.currentFileTable? := by
    cases eff <;> rfl
  have fsEq : k.fileSystem = m.fileSystem := by
    cases eff <;> rfl
  have srcEq : k.pipe? l.ports.source = m.pipe? l.ports.source := by
    cases eff with
    | importFault | empty _ => rfl
    | full _ | noMemory _ | copyFault _ =>
      change (m.pipes.insert l.ports.sink _).get? l.ports.source = _
      rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
      simp [Ne.symm l.ok.distinct, KernelData.pipe?]
  have sysFn : HeapSys m → HeapSys k := by
    intro sys
    have nh : Musl.NoSignalHandlers k := fun t a hit =>
      sys.ready.noHandler t a ((HandlerAt.congr (by simp [KernelData.task?, hmem.2.1]) hmem.2.2.2.1).mp hit)
    have cq : CurrentQuiet k := by
      intro t ht
      obtain ⟨tq, nr⟩ := sys.ready.quiet t (curTaskEq ▸ ht)
      exact ⟨tq, nr.of_tasks hmem.2.1⟩
    have view : Memory.space k = Memory.space m := by simp [Memory.space, spEq]
    have bk : k.backing = m.backing := hmem.2.2.2.2.1
    exact ⟨⟨cq, eff.noKvm sys.ready.kvm, nh⟩,
      by rw [spEq]; exact sys.space,
      ⟨fun p hp => by rw [bk]; rw [fsEq] at hp; exact sys.allocated.files p hp,
       fun x p off hl => by rw [bk]; rw [view] at hl; exact sys.allocated.mapped x p off hl⟩,
      fun x mp p hm hw hb => by rw [fsEq]; rw [view] at hm; exact sys.files x mp p hm hw hb,
      by rw [procEq]; exact sys.process⟩
  have fdFn : DescriptorIs m 3 (.file l.ports.model) → DescriptorIs k 3 (.file l.ports.model) := by
    intro hfd
    cases eff with
    | importFault | empty _ => exact hfd
    | full _ | noMemory _ | copyFault _ =>
      obtain ⟨tab, ent, openf, hsel, hnum, hopen, htar⟩ := hfd
      refine ⟨tab, ent, openf, hsel, hnum, ?_, htar⟩
      change (m.openFiles.mapEpolls _).openFiles[ent.openFileId]? = some openf
      rw [OpenFileTable.mapEpolls, Std.TreeMap.getElem?_map,
        show m.openFiles.openFiles[ent.openFileId]? = some openf from hopen, Option.map_some]
      simp [htar, OpenTarget.testEpoll]
  exact ⟨spEq, fsEq, procEq, ftEq, srcEq, sysFn, fdFn⟩

/-- Transport `HeapSys` across `PhaseChanged`. -/
private theorem heapSys_afterPhase {k u : KernelData} {tid : Tid}
    (sys : HeapSys k) (ph : PhaseChanged k u tid) (cur : k.current = some tid) : HeapSys u := by
  have phCopy := ph
  obtain ⟨task, p, found, _, _, rfl⟩ := ph
  have spEq : (k.setTask tid { task with phase := p }).currentSpace? = k.currentSpace? := by
    simp [KernelData.currentSpace?, KernelData.currentTask?, cur, task?_setTask, found]
    rfl
  have procEq : (k.setTask tid { task with phase := p }).currentProcess? = k.currentProcess? := by
    simp [KernelData.currentProcess?, KernelData.currentTask?, cur, task?_setTask, found]
    rfl
  have view : Memory.space (k.setTask tid { task with phase := p }) = Memory.space k := by
    simp [Memory.space, spEq]
  have nh : Musl.NoSignalHandlers (k.setTask tid { task with phase := p }) := by
    intro t a hit
    by_cases same : t = tid
    · subst same; exact sys.ready.noHandler t a (phCopy.handlerAt.mp hit)
    · have htEq : (k.setTask tid { task with phase := p }).task? t = k.task? t := by
        simp [task?_setTask, Ne.symm same]
      exact sys.ready.noHandler t a ((HandlerAt.congr (congrArg (Option.map Task.process) htEq) rfl).mp hit)
  exact ⟨⟨phCopy.currentQuiet sys.ready.quiet, phCopy.noKvm sys.ready.kvm, nh⟩,
    by rw [spEq]; exact sys.space,
    ⟨sys.allocated.files, fun x pg off hl => by rw [view] at hl; exact sys.allocated.mapped x pg off hl⟩,
    fun x mp pg hm hw hb => by rw [view] at hm; exact sys.files x mp pg hm hw hb,
    by rw [procEq]; exact sys.process⟩

/-- Transport `DescriptorIs` across `PhaseChanged`. -/
private theorem descriptorIs_afterPhase {k u : KernelData} {tid : Tid} {fd target}
    (h : DescriptorIs k fd target) (ph : PhaseChanged k u tid) (cur : k.current = some tid) :
    DescriptorIs u fd target := by
  obtain ⟨task, p, found, _, _, rfl⟩ := ph
  have ftEq : (k.setTask tid { task with phase := p }).currentFileTable? = k.currentFileTable? := by
    simp [KernelData.currentFileTable?, KernelData.currentTask?, cur, task?_setTask, found]
    rfl
  obtain ⟨tab, ent, openf, hsel, hnum, hopen, htar⟩ := h
  exact ⟨tab, ent, openf, ftEq.trans hsel, hnum, hopen, htar⟩

private theorem currentProcess_afterPhase {k u : KernelData} {tid : Tid}
    (ph : PhaseChanged k u tid) (cur : k.current = some tid) :
    u.currentProcess? = k.currentProcess? := by
  obtain ⟨task, p, found, _, _, rfl⟩ := ph
  simp [KernelData.currentProcess?, KernelData.currentTask?, cur, task?_setTask, found]
  rfl

private theorem faultProcess_afterTimers {m n : KernelData} {tid : Tid}
    (el : TimersExpired m n) (h : Llama2c.BuildTokenizer.FaultProcess m tid) :
    Llama2c.BuildTokenizer.FaultProcess n tid := by
  induction el with
  | refl => exact h
  | expire tm _ _ _ _ ih =>
    obtain ⟨task, proc, alone, ge, fh⟩ := h
    exact ih ⟨task, proc, alone.expired _ _ _ tm, ge, fh⟩

/-- Transport `ChatPersistent` across a `PipeWrite.pipeWriteSpec` return
    (`__stdio_write` on stdout), given that its writes are chat-local and avoid
    `stdin` and `userSentinel`. -/
theorem ChatPersistent.afterPipeWrite {l entry c sp o rs}
    (p : ChatPersistent l entry c.mem)
    (post : PipeWrite.pipeWriteSpec.post ⟨c, 1, l.ports.sink, sp, l.tid⟩ o rs)
    (scratch : WriteRequest.Scratch c)
    (hW : ∀ w ∈ WriteRequest.preciseWrites c, ChatLocalWrite entry w)
    (hStdin : ∀ w ∈ WriteRequest.preciseWrites c, NumDisjoint (stdin, Musl.Stdio.fileBytes) w)
    (hSent : ∀ w ∈ WriteRequest.preciseWrites c, NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) w) :
    ChatPersistent l entry o.store := by
  have wFrame := Output.writerReturnFrame post scratch
  obtain ⟨before, answers, raw, kernel, resumed, v, mid, _, wPost, _, eqO, elapsed, _⟩ := post
  obtain ⟨prior, hExp, hPhPre⟩ := wPost.entered
  have curPrior : prior.current = some l.tid := hPhPre.current.symm.trans wPost.current
  have curKernel : kernel.current = some l.tid := wPost.effect.memory.1.trans wPost.current
  obtain ⟨_, eqPrep⟩ := (WriteRequest.frame c).eq
  obtain ⟨_, eqRet⟩ := wPost.returned.frame.eq
  obtain ⟨spEff, fsEff, procEff, _, srcEff, sysEff, fdEff⟩ := pipeWriteEffect_extra (l := l) wPost.effect
  have spMid : mid.store.currentSpace? = c.mem.currentSpace? := by
    have s1 : mid.store.currentSpace? = resumed.currentSpace? := by rw [eqRet]; rfl
    have s2 : resumed.currentSpace? = kernel.currentSpace? := (wPost.phase.memory curKernel).1
    have s3 : before.external.currentSpace? = prior.currentSpace? := (hPhPre.memory curPrior).1
    have s4 : prior.currentSpace? = (WriteRequest.prepared c).currentSpace? := hExp.memory.1
    have s5 : (WriteRequest.prepared c).currentSpace? = c.mem.currentSpace? := by rw [eqPrep]; rfl
    exact s1.trans (s2.trans (spEff.trans (s3.trans (s4.trans s5))))
  have spO : o.store.currentSpace? = c.mem.currentSpace? := elapsed.memory.1.trans spMid
  have procAtO : o.store.currentProcess? = entry.external.currentProcess? := by
    have p1 : o.store.currentProcess? = mid.store.currentProcess? := (openResourcesAfterExpiries elapsed).1
    have p2 : mid.store.currentProcess? = resumed.currentProcess? := by rw [eqRet]; rfl
    have p3 : resumed.currentProcess? = kernel.currentProcess? := currentProcess_afterPhase wPost.phase curKernel
    have p4 : before.external.currentProcess? = prior.currentProcess? := currentProcess_afterPhase hPhPre curPrior
    have p5 : prior.currentProcess? = (WriteRequest.prepared c).currentProcess? := (openResourcesAfterExpiries hExp).1
    have p6 : (WriteRequest.prepared c).currentProcess? = c.mem.currentProcess? := by rw [eqPrep]; rfl
    exact p1.trans (p2.trans (p3.trans (procEff.trans (p4.trans (p5.trans (p6.trans p.processAtEntry))))))
  have fpO : Llama2c.BuildTokenizer.FaultProcess o.store l.tid := by
    have fp1 := p.process.kept (WriteRequest.frame c)
    have fp2 := faultProcess_afterTimers hExp fp1
    have fp3 := fp2.phase hPhPre
    have fp4 : Llama2c.BuildTokenizer.FaultProcess kernel l.tid := by
      cases wPost.effect <;> exact fp3.ofTables rfl rfl rfl rfl
    have fp5 := fp4.phase wPost.phase
    have fp6 := fp5.kept wPost.returned.frame
    exact faultProcess_afterTimers elapsed fp6
  have fsTimers : ∀ {a b : KernelData}, TimersExpired a b → b.fileSystem = a.fileSystem := by
    intro a b t; induction t with | refl => rfl | expire _ _ _ _ _ ih => exact ih
  have fsO : o.store.fileSystem = c.mem.fileSystem := by
    have f1 : o.store.fileSystem = mid.store.fileSystem := fsTimers elapsed
    have f2 : mid.store.fileSystem = resumed.fileSystem := by rw [eqRet]
    have f3 : resumed.fileSystem = kernel.fileSystem := by
      have := congrArg KernelData.fileSystem wPost.phase.eq_tasks; exact this
    have f4 : before.external.fileSystem = prior.fileSystem := by
      have := congrArg KernelData.fileSystem hPhPre.eq_tasks; exact this
    have f5 : prior.fileSystem = (WriteRequest.prepared c).fileSystem := fsTimers hExp
    have f6 : (WriteRequest.prepared c).fileSystem = c.mem.fileSystem := by rw [eqPrep]
    exact f1.trans (f2.trans (f3.trans (fsEff.trans (f4.trans (f5.trans f6)))))
  have sysTimers : ∀ {a b : KernelData}, TimersExpired a b → HeapSys a → HeapSys b := by
    intro a b t; induction t with
    | refl => exact fun h => h
    | expire tm found target armed _ ih => exact fun h => ih (h.expiredKernel tm found target armed)
  have sysO : HeapSys o.store := by
    have s1 : HeapSys (WriteRequest.prepared c) := p.sys.of_kept (WriteRequest.frame c)
    have s2 : HeapSys prior := sysTimers hExp s1
    have s3 : HeapSys before.external := heapSys_afterPhase s2 hPhPre curPrior
    have s4 : HeapSys kernel := sysEff s3
    have s5 : HeapSys resumed := heapSys_afterPhase s4 wPost.phase curKernel
    have s6 : HeapSys mid.store := s5.of_kept wPost.returned.frame
    exact sysTimers elapsed s6
  have fdTimers : ∀ {a b : KernelData}, TimersExpired a b →
      DescriptorIs a 3 (.file l.ports.model) → DescriptorIs b 3 (.file l.ports.model) := by
    intro a b t; induction t with
    | refl => exact fun h => h
    | expire tm found target armed _ ih =>
      intro h
      obtain ⟨tab, ent, openf, hsel, hnum, hopen, htar⟩ := h
      exact ih ⟨tab, ent, openf, hsel, hnum,
        expiredKernel_static _ ent.openFileId openf hopen (.inl ⟨_, htar⟩) _ _ _ _ tm found target, htar⟩
  have modelFdO : DescriptorIs o.store 3 (.file l.ports.model) := by
    have d1 : DescriptorIs (WriteRequest.prepared c) 3 (.file l.ports.model) := by rw [eqPrep]; exact p.modelFd
    have d2 := fdTimers hExp d1
    have d3 := descriptorIs_afterPhase d2 hPhPre curPrior
    have d4 := fdEff d3
    have d5 := descriptorIs_afterPhase d4 wPost.phase curKernel
    have d6 : DescriptorIs mid.store 3 (.file l.ports.model) := by rw [eqRet]; exact d5
    exact fdTimers elapsed d6
  have pipesTimers : ∀ {a b : KernelData}, TimersExpired a b → b.pipes = a.pipes := by
    intro a b t; induction t with | refl => rfl | expire _ _ _ _ _ ih => exact ih
  have srcO : o.store.pipe? l.ports.source = c.mem.pipe? l.ports.source := by
    have p1 : o.store.pipes = mid.store.pipes := pipesTimers elapsed
    have p2 : mid.store.pipes = resumed.pipes := by rw [eqRet]
    have p3 : resumed.pipes = kernel.pipes := by
      have := congrArg KernelData.pipes wPost.phase.eq_tasks; exact this
    have p4 : before.external.pipes = prior.pipes := by
      have := congrArg KernelData.pipes hPhPre.eq_tasks; exact this
    have p5 : prior.pipes = (WriteRequest.prepared c).pipes := pipesTimers hExp
    have p6 : (WriteRequest.prepared c).pipes = c.mem.pipes := by rw [eqPrep]
    calc o.store.pipe? l.ports.source
        = kernel.pipe? l.ports.source := by simp only [KernelData.pipe?, p1, p2, p3]
      _ = before.external.pipe? l.ports.source := srcEff
      _ = c.mem.pipe? l.ports.source := by simp only [KernelData.pipe?, p4, p5, p6]
  have bytesOut : ∀ x : BitVec 64, x.toNat < Memory.userLimit →
      (∀ w ∈ WriteRequest.preciseWrites c, Apart c.mem x 1 w.1 w.2) →
      memByte o.store x = memByte c.mem x := by
    intro x hx hap
    have h8 := wFrame.2 x 8 (by change x.toNat + 1 ≤ Memory.userLimit; omega) hap
    have eq1 : memLoad o.store x 8 = (memByte o.store x).toBitVec := by
      simp [memLoad, List.range, List.range.loop]
    have eq2 : memLoad c.mem x 8 = (memByte c.mem x).toBitVec := by
      simp [memLoad, List.range, List.range.loop]
    rw [eq1, eq2] at h8
    exact UInt8.eq_of_toBitVec_eq h8
  have loadDisj {a : BitVec 64} {bits : Nat} (low : a.toNat + bits / 8 ≤ Memory.userLimit)
      (disj : ∀ w ∈ WriteRequest.preciseWrites c, NumDisjoint (a, bits / 8) w) :
      memLoad o.store a bits = memLoad c.mem a bits := by
    obtain ⟨H, hMain⟩ := p.heapState
    apply memLoad_eq_of_bytes
    intro i hi
    have addr := toNat_add_ofNat low hi
    apply bytesOut (a + BitVec.ofNat 64 i) (by omega)
    intro w hw
    have wf := ChatLocalWrite.facts p.window p.layout hMain.inv (hW w hw)
    have d := disj w hw
    apply p.window.injective.apart (by rw [addr]; omega) wf.1
    rcases d with d1 | d2
    · exact .inl (by change (a + BitVec.ofNat 64 i).toNat + 1 ≤ w.1.toNat; rw [addr]; change a.toNat + bits / 8 ≤ w.1.toNat at d1; omega)
    · exact .inr (by change w.1.toNat + w.2 ≤ (a + BitVec.ofNat 64 i).toNat; rw [addr]; change w.1.toNat + w.2 ≤ a.toNat at d2; omega)
  have stdinLoad (off bits : Nat) (hpos : 0 < bits / 8) (fit : off + bits / 8 ≤ Musl.Stdio.fileBytes) :
      field o.store stdin off bits = field c.mem stdin off bits := by
    have hSt : stdin.toNat + Musl.Stdio.fileBytes ≤ Memory.userLimit := by decide
    have aEq := toNat_add_ofNat (a := stdin) (n := Musl.Stdio.fileBytes) hSt (show off < Musl.Stdio.fileBytes by omega)
    apply loadDisj (by rw [aEq]; omega)
    intro w hw
    exact NumDisjoint.within (by unfold Within; dsimp only; rw [aEq]; omega) ⟨Nat.le_refl _, Nat.le_refl _⟩ (hStdin w hw)
  have stdinEofO : (field o.store stdin 0 32 &&& 16) ≠ 0 →
      Spec.Llama2c.pipeBytes { l.initial with external := o.store } l.ports.source = [] ∧
      field o.store stdin 8 64 = field o.store stdin 16 64 := by
    rw [stdinLoad 0 32 (by decide) (by decide), stdinLoad 8 64 (by decide) (by decide), stdinLoad 16 64 (by decide) (by decide)]
    simpa only [Spec.Llama2c.pipeBytes, srcO] using p.stdinEof
  have sentRd : Readable c.mem (Alloc.sp (chatCaller entry) + 1167) 1 := by
    rw [mainBase_usrSent_eq entry]; exact p.window.readAt (by decide) (by decide)
  have userSentO : memLoad o.store (Alloc.sp (chatCaller entry) + 1167) 8 = 0 :=
    (loadDisj sentRd.1 hSent).trans p.userSentinel
  obtain ⟨ep, htim⟩ := p.timers
  exact p.afterSameSpace spO fsO sysO modelFdO stdinEofO
    ⟨kernel, ((htim.writerReturn wPost).2.afterExpiry elapsed)⟩
    userSentO fpO procAtO hW bytesOut

/-- Transport `ChatPersistent` across a `Prompt.ScalarReadOutcome`
    (`SYS_read(0, 0x4177e8, 1024)` inside `__stdio_read`). -/
theorem ChatPersistent.afterScalarRead {l entry c before answers w t e r q copied value}
    (p : ChatPersistent l entry c.mem)
    (out : Prompt.ScalarReadOutcome l c before answers w t e r q copied value)
    (hSpills : ∀ u ∈ StackWords.ranges c (ReadRequest.spills c 0x4177e8),
      ChatLocalWrite entry u ∧ NumDisjoint (stdin, Musl.Stdio.fileBytes) u ∧
      NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) u) :
    ChatPersistent l entry t.external := by
  have hW : ∀ u ∈ StackWords.ranges c (ReadRequest.spills c 0x4177e8) ++ [(0x4177e8, 1024)],
      ChatLocalWrite entry u := by
    intro u hu
    rcases List.mem_append.mp hu with h1 | h2
    · exact (hSpills u h1).1
    · obtain rfl := List.mem_singleton.mp h2
      exact .inr (.inr (.inr (.inr (.inl (by unfold Within; decide)))))
  have view : Memory.space t.external = Memory.space c.mem := by
    simp [Memory.space, out.afterSpace]
  have sys' : HeapSys t.external :=
    ⟨⟨out.afterQuiet, out.afterPlain, out.afterNoHandler p.sys.ready.noHandler⟩,
     by rw [out.afterSpace]; exact p.sys.space,
     ⟨fun pg hpg => by rw [out.afterNextPage, out.afterFileSystem] at *; exact p.sys.allocated.files pg hpg,
      out.afterMapped⟩,
     fun x mp pg hm hw hb => by rw [out.afterFileSystem]; rw [view] at hm; exact p.sys.files x mp pg hm hw hb,
     by rw [out.afterProcess]; exact p.sys.process⟩
  have modelFd' : DescriptorIs t.external 3 (.file l.ports.model) := by
    obtain ⟨tab, ent, openf, hsel, hnum, hopen, htar⟩ := p.modelFd
    exact ⟨tab, ent, openf, out.afterFileTable.trans hsel, hnum,
      out.afterStaticFile ent.openFileId openf hopen (.inl ⟨_, htar⟩), htar⟩
  have loadDisj {a : BitVec 64} {bits : Nat} (low : a.toNat + bits / 8 ≤ Memory.userLimit)
      (disj : ∀ u ∈ StackWords.ranges c (ReadRequest.spills c 0x4177e8) ++ [(0x4177e8, 1024)],
        NumDisjoint (a, bits / 8) u) :
      memLoad t.external a bits = memLoad c.mem a bits := by
    obtain ⟨H, hMain⟩ := p.heapState
    apply memLoad_eq_of_bytes
    intro i hi
    have addr := toNat_add_ofNat low hi
    apply out.afterByteOutside (a + BitVec.ofNat 64 i) (by omega)
    intro u hu
    have wf := ChatLocalWrite.facts p.window p.layout hMain.inv (hW u hu)
    have d := disj u hu
    apply p.window.injective.apart (by rw [addr]; omega) wf.1
    rcases d with d1 | d2
    · exact .inl (by change (a + BitVec.ofNat 64 i).toNat + 1 ≤ u.1.toNat; rw [addr]; change a.toNat + bits / 8 ≤ u.1.toNat at d1; omega)
    · exact .inr (by change u.1.toNat + u.2 ≤ (a + BitVec.ofNat 64 i).toNat; rw [addr]; change u.1.toNat + u.2 ≤ a.toNat at d2; omega)
  have stdinDisj : ∀ u ∈ StackWords.ranges c (ReadRequest.spills c 0x4177e8) ++ [(0x4177e8, 1024)],
      NumDisjoint (stdin, Musl.Stdio.fileBytes) u := by
    intro u hu
    rcases List.mem_append.mp hu with h1 | h2
    · exact (hSpills u h1).2.1
    · obtain rfl := List.mem_singleton.mp h2; unfold NumDisjoint; decide
  have stdinLoad (off bits : Nat) (hpos : 0 < bits / 8) (fit : off + bits / 8 ≤ Musl.Stdio.fileBytes) :
      field t.external stdin off bits = field c.mem stdin off bits := by
    have hSt : stdin.toNat + Musl.Stdio.fileBytes ≤ Memory.userLimit := by decide
    have aEq := toNat_add_ofNat (a := stdin) (n := Musl.Stdio.fileBytes) hSt (show off < Musl.Stdio.fileBytes by omega)
    apply loadDisj (by rw [aEq]; omega)
    intro u hu
    exact NumDisjoint.within (by unfold Within; dsimp only; rw [aEq]; omega) ⟨Nat.le_refl _, Nat.le_refl _⟩ (stdinDisj u hu)
  have stdinEof' : (field t.external stdin 0 32 &&& 16) ≠ 0 →
      Spec.Llama2c.pipeBytes { l.initial with external := t.external } l.ports.source = [] ∧
      field t.external stdin 8 64 = field t.external stdin 16 64 := by
    rw [stdinLoad 0 32 (by decide) (by decide), stdinLoad 8 64 (by decide) (by decide), stdinLoad 16 64 (by decide) (by decide)]
    intro hflag
    obtain ⟨hempty, hcur⟩ := p.stdinEof hflag
    refine ⟨?_, hcur⟩
    have bEq : Spec.Llama2c.pipeBytes before l.ports.source =
        Spec.Llama2c.pipeBytes { l.initial with external := c.mem } l.ports.source := by
      simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, out.beforePipes]
    have tEq : Spec.Llama2c.pipeBytes { l.initial with external := t.external } l.ports.source =
        Spec.Llama2c.pipeBytes t l.ports.source := rfl
    rw [tEq, out.queue, bEq, hempty]
    simp
  have sentRd : Readable c.mem (Alloc.sp (chatCaller entry) + 1167) 1 := by
    rw [mainBase_usrSent_eq entry]; exact p.window.readAt (by decide) (by decide)
  have sentDisj : ∀ u ∈ StackWords.ranges c (ReadRequest.spills c 0x4177e8) ++ [(0x4177e8, 1024)],
      NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) u := by
    intro u hu
    rcases List.mem_append.mp hu with h1 | h2
    · exact (hSpills u h1).2.2
    · obtain rfl := List.mem_singleton.mp h2
      have aEq : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
        rw [mainBase_usrSent_eq entry]; exact p.window.at_ (by decide : 2185 ≤ 32712)
      have sb := p.layout.stackBase
      exact .inr (by change 0x4177e8 + 1024 ≤ (Alloc.sp (chatCaller entry) + 1167).toNat; omega)
  have userSent' : memLoad t.external (Alloc.sp (chatCaller entry) + 1167) 8 = 0 :=
    (loadDisj sentRd.1 sentDisj).trans p.userSentinel
  obtain ⟨_, htim⟩ := p.timers
  exact p.afterSameSpace out.afterSpace out.afterFileSystem sys' modelFd' stdinEof'
    ⟨t.external, ⟨TimersExpired.refl t.external, out.afterTableQuiet htim.quiet⟩⟩
    userSent' (out.afterFaultProcess p.process) (out.afterProcess.trans p.processAtEntry)
    hW out.afterByteOutside

/-- Projections from `ChatPersistent` to the kernel environments of stdout
    first-use probe, stdout regular `writev`, and stdin scalar `read`. -/
theorem ChatPersistent.firstProbeKernel {l entry c owns files}
    (p : ChatPersistent l entry c.mem)
    (stdio : PipeStdioInv l owns files { l.initial with external := c.mem })
    (cur : c.mem.current = some l.tid) :
    Output.FirstProbe.Kernel l c :=
  ⟨cur, stdio.pipes, p.sys.ready.quiet, p.sys.ready.kvm, p.sys.ready.noHandler l.tid 0x40f13c⟩

theorem ChatPersistent.pipeWriteEnv {l entry c owns files}
    (p : ChatPersistent l entry c.mem)
    (stdio : PipeStdioInv l owns files { l.initial with external := c.mem })
    (cur : c.mem.current = some l.tid)
    (short : WriteRequest.byteCount c ≤ 4096)
    (charge : (Spec.Llama2c.pipeBytes { l.initial with external := c.mem } l.ports.sink).length +
      WriteRequest.byteCount c ≤ Spec.Llama2c.outMax) :
    PipeWrite.Environment c 1 l.ports.sink :=
  ⟨PipeWrite.Sink.ofFrame stdio.pipes cur (.inl rfl) charge, short,
   p.sys.ready.quiet, fun tid _ => p.sys.ready.noHandler tid 0x40f0d5, p.sys.ready.kvm⟩

theorem ChatPersistent.scalarReadEnv {l entry c owns files}
    (p : ChatPersistent l entry c.mem)
    (stdio : PipeStdioInv l owns files { l.initial with external := c.mem })
    (cur : c.mem.current = some l.tid) (fileArg : word c.args 7 = stdin) :
    Prompt.ScalarReadEnv l c :=
  ⟨cur, fileArg, stdio.pipes, stdio.staticIn, p.sys.ready.quiet, p.sys.ready.kvm,
   p.sys.ready.noHandler l.tid 0x40efbf, p.sys.allocated.mapped, p.noFile, p.window.injective⟩

/-- `Prompt.Room` and `Musl.Fmt.Region` projections directly from `ChatPersistent.window`. -/
theorem ChatPersistent.promptRoom {l entry m} (p : ChatPersistent l entry m) :
    Prompt.Room m (Alloc.sp (chatCaller entry)) := by
  have eq : Prompt.base (Alloc.sp (chatCaller entry)) = (mainBase entry + 968) - BitVec.ofNat 64 4680 := by
    unfold Prompt.base; rw [chatCaller_sp_eq]; bv_omega
  unfold Prompt.Room
  rw [eq]
  exact ⟨p.window.readAt (by decide) (by decide), p.window.writeAt (by decide) (by decide),
    fun x y _ _ => p.window.injective x y trivial trivial⟩

theorem ChatPersistent.regionAt {l entry m} (p : ChatPersistent l entry m)
    {off len : Nat} (hlo : off ≤ 32712) (hlen : len ≤ off) :
    Musl.Fmt.Region m ((mainBase entry + 968) - BitVec.ofNat 64 off) len :=
  ⟨p.window.readAt hlo (by omega), p.window.writeAt hlo hlen,
   fun x y _ _ => p.window.injective x y trivial trivial⟩

private theorem pointerKeys {E m J} (inv : HeapInv E m J) :
    J.allocs.Pairwise (fun a b => a.1 ≠ b.1) := by
  unfold HeapState.allocs
  apply List.pairwise_filterMap.mpr
  have keys : J.slots.Pairwise (fun a b => (a.owner, a.idx) ≠ (b.owner, b.idx)) :=
    List.pairwise_map.mp inv.1.slotKeys
  apply keys.imp_of_mem
  intro a b ha hb different x hx y hy
  cases oa : a.occ with
  | group _ => simp [oa] at hx
  | user n =>
    cases ob : b.occ with
    | group _ => simp [ob] at hy
    | user k =>
      simp [oa] at hx; simp [ob] at hy
      subst x; subst y
      exact fun eqn => different (Mallocng.Calloc.same_key_of_ptr inv ha hb eqn)

private theorem rodataAfterWrites {m k W} (image : RodataAtLaunch m) (fr : KeptBytes m k W)
    (above : ∀ r ∈ W, 0x415de8 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ Memory.userLimit) :
    RodataAtLaunch k := by
  refine ⟨fun a n lo hi => fr.readable (image.access _ _ lo hi), ?_, image.inj.of_space fr.space⟩
  intro a lo hi
  apply Eq.trans _ (image.byte a lo hi)
  have bound : a.toNat + 1 ≤ Memory.userLimit := Nat.le_trans (by omega : a.toNat + 1 ≤ 0x415de8) (by decide)
  apply fr.bytes _ (by omega)
  intro r hr
  exact image.inj.apart bound (above r hr).2 (.inl (by change a.toNat + 1 ≤ r.1.toNat; have := (above r hr).1; omega))

private theorem rodataAfterHeap {c : HeapCall} {o H' m rsp below above}
    (old : HeapInv c.E m c.H) (post : HeapPost c o H')
    (geo : Llama2c.ReadCheckpoint.StdioLayout c.E c.tp rsp below above)
    (floor : 0x415de8 ≤ (scratchBase c).toNat)
    (image : RodataAtLaunch c.call.mem) : RodataAtLaunch o.store := by
  have foreign {p : Ptr} {n : Nat} (low : 0x413000 ≤ p.toNat) (high : p.toNat + n ≤ 0x415de8) :
      FileHeap.Foreign c.E p n := ⟨_, geo.rodata, low, high⟩
  refine ⟨fun p n lo hi => FileHeap.foreignReadable old post (foreign lo hi) (image.access _ _ lo hi),
    ?_, post.inj⟩
  intro p lo hi
  apply Eq.trans _ (image.byte p lo hi)
  apply post.frame.bytes
  · exact Nat.lt_of_lt_of_le hi (by decide)
  · simpa only [Nat.add_zero] using FileHeap.offHeap old post (foreign (n := 1) lo (by omega)) 0 (by decide)
  · intro w member
    simp only [ownWrites, scratch, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · change ¬ (0x417400 ≤ p.toNat ∧ _); omega
    · change ¬ ((errnoAddr c.tp).toNat ≤ p.toNat ∧ _); rw [geo.tpEq]
      change ¬ (0x4180ac ≤ p.toNat ∧ _); omega
    · change ¬ ((scratchBase c).toNat ≤ p.toNat ∧ _); omega

private theorem pipeFrameAfterHeap {l c o H' depth request}
    (old : PipeFrame l { l.initial with external := c.call.mem })
    (post : HeapPost c o H' depth request) :
    PipeFrame l { l.initial with external := o.store } := by
  obtain ⟨t, task, ph, k, hcur, hfound, hExp, hEq, _, _⟩ := post.frame.kernel
  have sameAfterPh : PipeFrame l { l.initial with external := c.call.mem.setTask t { task with phase := ph } } := by
    have descEq (fd : DescriptorNumber) :
        LinuxUserPrelude.descriptorFile? { l.initial with external := c.call.mem.setTask t { task with phase := ph } } l.tid fd =
        LinuxUserPrelude.descriptorFile? { l.initial with external := c.call.mem } l.tid fd := by
      unfold LinuxUserPrelude.descriptorFile?
      by_cases h : l.tid = t
      · subst h; simp only [task?_setTask, hfound, ↓reduceIte]; rfl
      · simp only [task?_setTask, Ne.symm h, ↓reduceIte]; rfl
    have idEq (fd : DescriptorNumber) :
        descriptionId? { l.initial with external := c.call.mem.setTask t { task with phase := ph } } l.tid fd =
        descriptionId? { l.initial with external := c.call.mem } l.tid fd := by
      unfold descriptionId?
      by_cases h : l.tid = t
      · subst h; simp only [task?_setTask, hfound, ↓reduceIte]; rfl
      · simp only [task?_setTask, Ne.symm h, ↓reduceIte]; rfl
    exact ⟨(descEq 0).trans old.stdin, (descEq 1).trans old.stdout, (descEq 2).trans old.stderr,
      fun fd h => (idEq fd).trans (old.identities fd h), old.source, old.closed, old.sink, old.reader⟩
  have afterExp : ∀ {a b : KernelData}, TimersExpired a b →
      PipeFrame l { l.initial with external := a } → PipeFrame l { l.initial with external := b } := by
    intro a b time
    induction time with
    | refl => exact fun h => h
    | expire tm found kind _ _ ih => exact fun h => ih (Main.BuildTokenizerSampler.pipeFrameAfterExpiry _ tm h found kind)
  have atK := afterExp hExp sameAfterPh
  have hTasks : o.store.tasks = k.tasks := by
    have := congrArg KernelData.tasks hEq; exact this
  have hFts : o.store.fileTables = k.fileTables := by
    have := congrArg KernelData.fileTables hEq; exact this
  have hOf : o.store.openFiles = k.openFiles := by
    have := congrArg KernelData.openFiles hEq; exact this
  have hPipes : o.store.pipes = k.pipes := by
    have := congrArg KernelData.pipes hEq; exact this
  have descK (fd : DescriptorNumber) :
      LinuxUserPrelude.descriptorFile? { l.initial with external := o.store } l.tid fd =
      LinuxUserPrelude.descriptorFile? { l.initial with external := k } l.tid fd := by
    simp only [LinuxUserPrelude.descriptorFile?, KernelData.task?, KernelData.fileTable?, hTasks, hFts, hOf]
  have idK (fd : DescriptorNumber) :
      descriptionId? { l.initial with external := o.store } l.tid fd =
      descriptionId? { l.initial with external := k } l.tid fd := by
    simp only [descriptionId?, KernelData.task?, KernelData.fileTable?, hTasks, hFts]
  exact ⟨(descK 0).trans atK.stdin, (descK 1).trans atK.stdout, (descK 2).trans atK.stderr,
    fun fd h => (idK fd).trans (atK.identities fd h),
    by simpa only [KernelData.pipe?, hPipes] using atK.source,
    by simpa only [KernelData.pipeHasWriter, hOf] using atK.closed,
    by simpa only [KernelData.pipe?, hPipes] using atK.sink,
    by simpa only [KernelData.pipeHasReader, KernelData.pipe?, hOf, hPipes] using atK.reader⟩

private theorem fileRepAfterHeap {c o H' p kind depth request rsp}
    (oldInv : HeapInv c.E c.call.mem c.H) (post : HeapPost c o H' depth request)
    (layout : Llama2c.ReadCheckpoint.StdioLayout c.E c.tp rsp 32712 56)
    (rep : FileRep c.call.mem p kind)
    (hFile : (p, Musl.Stdio.fileBytes) ∈ c.keep)
    (hFileData : Within (p, Musl.Stdio.fileBytes) (0x416fa0, 0x1220))
    (hBufData : Within (kind.buffer p, kind.capacity) (0x416fa0, 0x1220)) :
    FileRep o.store p kind := by
  have fFor : FileHeap.Foreign c.E p Musl.Stdio.fileBytes :=
    ⟨_, layout.dataSeg, hFileData.1, hFileData.2⟩
  have bFor : FileHeap.Foreign c.E (kind.buffer p) kind.capacity :=
    ⟨_, layout.dataSeg, hBufData.1, hBufData.2⟩
  exact rep.words
    (FileHeap.foreignReadable oldInv post fFor rep.readable)
    (writable_congr_code layout.codeEq
      (FileHeap.foreignWritable oldInv post fFor (writable_congr_code layout.codeEq.symm rep.writable) layout.instructions))
    (FileHeap.foreignReadable oldInv post bFor rep.bufRead)
    (writable_congr_code layout.codeEq
      (FileHeap.foreignWritable oldInv post bFor (writable_congr_code layout.codeEq.symm rep.bufWrite) layout.instructions))
    (fun off bits member => FileHeap.fieldKept post.keep hFile (repWordsFit _ member).2)

private theorem allocWriteBounds {entry : KernelState} {m : KernelData}
    (win : Llama2c.Calls.Window m (mainBase entry + 968) 32712 56) {w : Range}
    (hw : w ∈ Alloc.writes (chatCaller entry)) :
    (w.1.toNat + w.2 ≤ (mainBase entry + 968).toNat - 968) ∧
      ((w.1.toNat + w.2 ≤ (mainBase entry + 968).toNat - 3256) ∨
       ((mainBase entry + 968).toNat - 1024 ≤ w.1.toNat)) := by
  have bot : Alloc.bottom (chatCaller entry) = (mainBase entry + 968) - BitVec.ofNat 64 4384 :=
    chatCaller_bottom_eq entry
  have hLow := win.low
  have memRange {off width : Nat} (h1 : off ≤ 3400) (h2 : width ≤ 8)
      (h3 : off + width ≤ 1128 ∨ 3360 ≤ off) :
      let r : Range := (Alloc.bottom (chatCaller entry) + BitVec.ofNat 64 off, width)
      (r.1.toNat + r.2 ≤ (mainBase entry + 968).toNat - 968) ∧
        ((r.1.toNat + r.2 ≤ (mainBase entry + 968).toNat - 3256) ∨
         ((mainBase entry + 968).toNat - 1024 ≤ r.1.toNat)) := by
    have eqSub : Alloc.bottom (chatCaller entry) + BitVec.ofNat 64 off =
        (mainBase entry + 968) - BitVec.ofNat 64 (4384 - off) := by
      rw [bot]
      have hAdd : (BitVec.ofNat 64 (4384 - off) : BitVec 64) + BitVec.ofNat 64 off = BitVec.ofNat 64 4384 := by
        rw [← BitVec.ofNat_add, Nat.sub_add_cancel (by omega)]
      generalize mainBase entry + 968 = x
      bv_omega
    dsimp only
    rw [eqSub, win.at_ (by omega : 4384 - off ≤ 32712)]
    omega
  unfold Alloc.writes Alloc.saves Alloc.fields at hw
  simp only [List.mem_map, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with ⟨s, hs, rfl⟩
  rcases hs with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)
  all_goals exact memRange (by dsimp only; decide) (by dsimp only; decide) (by dsimp only; decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
/-- Core initialization across chat's initial `malloc(4608)` (`Alloc.AtGuide`),
    additionally returning the exact `MainHeapState` on `H'` and the initial
    zeroed sorted-vocab slot `memLoad m (mainBase entry + 384) 64 = 0`. -/
private theorem afterAllocCore {l ds H o H' rs v}
    (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    (arrived : Alloc.AtGuide (chatCaller (atPrefix l ds)) (heapEnv l) H 0x418078
      (chatCheckpoint (atPrefix l ds)) (chatAllocationKeep (atPrefix l ds)) l.tid o H' rs v replyRule) :
    let entry := atPrefix l ds
    let c := chatCaller entry
    let m := Alloc.bufferSaved c o
    ChatPersistent l entry m ∧
      PipeStdioInv l (FileHeap.owns H') [] { l.initial with external := m } ∧
      ChatInputAt l { l.initial with external := m } .system ∧
      Prompt.Sentinel m (Alloc.sp c + 144) ∧
      Loop.pipeSpent l m = Loop.pipeSpent l entry.external ∧
      MainHeapState l entry m H' ∧
      memLoad m (mainBase entry + 384) 64 = 0 := by
  let entry := atPrefix l ds
  let c := chatCaller entry
  let m := Alloc.bufferSaved c o
  let slot : ChatSlot l H entry := cut.extra
  let win0 := slot.locals.heap.window
  let layout0 := slot.locals.layout
  let hc := Alloc.heap c (heapEnv l) H 0x418078 (chatCheckpoint entry) (chatAllocationKeep entry)
  have hMain : (mainBase entry).toNat = (mainBase entry + 968).toNat - 968 :=
    window_mainBase_toNat win0
  have hLow := win0.low
  have hHi := win0.high
  have hSb := layout0.stackBase
  have hBaseWin := win0.base
  -- 1. Transport across `Alloc.frame c` (`entry.external` → `Alloc.stored c`)
  have allocFr := Alloc.frame c
  have allocInWin : ∀ w ∈ Alloc.writes c, InWindow (mainBase entry + 968) 32712 56 w := by
    intro w hw
    exact Alloc.insideMainWindow (chatCaller_rsp_sub entry) hw
  have allocAbove : ∀ w ∈ Alloc.writes c, 0x415de8 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ Memory.userLimit := by
    intro w hw
    obtain ⟨k, hk, fit, eq⟩ := allocInWin w hw
    rw [eq, win0.at_ hk]; omega
  have allocBelowMain : ∀ w ∈ Alloc.writes c, w.1.toNat + w.2 ≤ (mainBase entry).toNat := by
    intro w hw
    rw [hMain]; exact (allocWriteBounds win0 hw).1
  have allocHigh : ∀ w ∈ Alloc.writes c, 0x419000 ≤ w.1.toNat := by
    intro w hw
    obtain ⟨k, hk, _, eq⟩ := allocInWin w hw
    rw [eq, win0.at_ hk]; omega
  have allocDisj (a : BitVec 64) (n : Nat) (h : a.toNat + n ≤ 0x419000) :
      ∀ w ∈ Alloc.writes c, w.1.toNat + w.2 ≤ Memory.userLimit ∧ NumDisjoint (a, n) w :=
    fun w hw => ⟨(allocAbove w hw).2, .inl (Nat.le_trans h (allocHigh w hw))⟩
  have allocDisjMain (a : BitVec 64) (n : Nat) (h : (mainBase entry).toNat ≤ a.toNat) :
      ∀ w ∈ Alloc.writes c, w.1.toNat + w.2 ≤ Memory.userLimit ∧ NumDisjoint (a, n) w :=
    fun w hw => ⟨(allocAbove w hw).2, .inr (Nat.le_trans (allocBelowMain w hw) h)⟩
  have allocLoadStatic {a : BitVec 64} {bits : Nat} (h : a.toNat + bits / 8 ≤ 0x419000) :
      memLoad (Alloc.stored c) a bits = memLoad entry.external a bits :=
    allocFr.load_disj win0.injective (Nat.le_trans h (by decide)) (allocDisj a (bits / 8) h)
  have allocLoadMain {off bits : Nat} (hpos : 0 < bits / 8) (fit : off + bits / 8 ≤ 976) :
      memLoad (Alloc.stored c) (mainBase entry + BitVec.ofNat 64 off) bits =
      memLoad entry.external (mainBase entry + BitVec.ofNat 64 off) bits := by
    have mainRd : Readable entry.external (mainBase entry) 976 := by
      rw [mainBase_sub_eq (mainBase entry)]; exact win0.readAt (by decide) (by decide)
    have aEq := toNat_add_ofNat mainRd.1 (show off < 976 by omega)
    exact allocFr.load_disj win0.injective (by rw [aEq]; have := mainRd.1; omega)
      (allocDisjMain _ _ (by rw [aEq]; omega))
  have allocInv : HeapInv (heapEnv l) (Alloc.stored c) H :=
    (slot.locals.heap.kept allocFr allocInWin).inv
  have roStored : RodataAtLaunch (Alloc.stored c) :=
    rodataAfterWrites cut.files.rodata allocFr allocAbove
  have gotStored : memLoad (Alloc.stored c) 0x416fd8 64 = 0x40ef2c :=
    (allocLoadStatic (by decide)).trans cut.files.gotFdopen
  -- 2. `NoFilePages` at `entry` → `Alloc.stored c` → `o.store`
  have noFile0 : NoFilePages (Memory.space entry.external) 0x4177e8 1024 := by
    obtain ⟨sp0, hsp0, _⟩ := cut.kernel.space
    obtain ⟨task0, proc0, hstaged, _⟩ := cut.kernel.staged
    have hcur0 : (atPrefix l ds).external.current = some l.tid := here.1.1.current
    have hst0 : (atPrefix l ds).external.space? task0.space = some sp0 := by
      simpa only [KernelData.currentSpace?, KernelData.currentTask?, hcur0, hstaged.found, Option.bind_some] using hsp0
    have hview0 : Memory.space (atPrefix l ds).external = sp0 := by simp [Memory.space, hsp0]
    have hbw := cut.files.staticIn.bufWrite
    have hfull := accessiblePrefix_of_accessible (atPrefix l ds).external 0x4177e8 1024 .Memory_Write (.inr rfl)
      hbw.2.1 hbw.1 cut.kernel.allocatedMappings
    change NoFilePages (Memory.space (atPrefix l ds).external) 0x4177e8 1024
    rw [hview0] at hfull ⊢
    exact Pipe.noFile_of_writable here.1.2.2 hstaged.found hst0 hfull (by decide)
  have noFileO : NoFilePages (Memory.space o.store) 0x4177e8 1024 := by
    intro page hlo hhi mp hmp
    have pIn : 0x416fa0 ≤ page * BackingStore.pageSize ∧
        page * BackingStore.pageSize + 1 ≤ 0x416fa0 + 0x1220 := by
      simp only [BackingStore.pageSize] at *; omega
    have hOff : OffHeap H H' (page * BackingStore.pageSize) := by
      have pEq : (BitVec.ofNat 64 (page * BackingStore.pageSize)).toNat = page * BackingStore.pageSize :=
        Nat.mod_eq_of_lt (by omega)
      have ho : OffHeap H H' ((BitVec.ofNat 64 (page * BackingStore.pageSize)).toNat + 0) :=
        FileHeap.offHeap allocInv arrived.heap
          (p := BitVec.ofNat 64 (page * BackingStore.pageSize)) (n := 1)
          ⟨(0x416fa0, 0x1220), layout0.dataSeg, by rw [pEq]; exact pIn.1, by rw [pEq]; exact pIn.2⟩ 0 (by decide)
      simpa only [pEq, Nat.add_zero] using ho
    have hMap : (Memory.space o.store).mappingAt? (page * BackingStore.pageSize) =
        (Memory.space (Alloc.stored c)).mappingAt? (page * BackingStore.pageSize) :=
      arrived.heap.frame.mappings _ hOff
    have hEqPage : (Memory.space o.store).mapping? page = (Memory.space entry.external).mapping? page := by
      have h1 : (Memory.space o.store).mappingAt? (page * BackingStore.pageSize) =
          (Memory.space o.store).mapping? page := by
        simp [AddressSpace.mappingAt?, Nat.mul_div_cancel _ (by decide : 0 < BackingStore.pageSize)]
      have h2 : (Memory.space (Alloc.stored c)).mappingAt? (page * BackingStore.pageSize) =
          (Memory.space (Alloc.stored c)).mapping? page := by
        simp [AddressSpace.mappingAt?, Nat.mul_div_cancel _ (by decide : 0 < BackingStore.pageSize)]
      rw [← h1, hMap, h2, allocFr.space]; rfl
    exact noFile0 page hlo hhi mp (hEqPage ▸ hmp)
  -- 3. `Window` at `o.store` via `FileHeap.foreignReadable` / `foreignWritable`
  have stackFor : FileHeap.Foreign (heapEnv l) ((mainBase entry + 968) - BitVec.ofNat 64 32712) (32712 + 56) :=
    layout0.stackForeign
  have stackForBelow : FileHeap.Foreign (heapEnv l) ((mainBase entry + 968) - BitVec.ofNat 64 32712) 32712 := by
    obtain ⟨r, hr, l1, l2⟩ := stackFor
    exact ⟨r, hr, l1, by omega⟩
  have winO : Llama2c.Calls.Window o.store (mainBase entry + 968) 32712 56 :=
    ⟨win0.low, win0.high,
     FileHeap.foreignReadable allocInv arrived.heap stackFor (allocFr.readable win0.read),
     writable_congr_code layout0.codeEq
       (FileHeap.foreignWritable allocInv arrived.heap stackForBelow
         (writable_congr_code layout0.codeEq.symm (allocFr.writable win0.write)) layout0.instructions),
     arrived.heap.inj⟩
  -- 4. `RodataAtLaunch` and `gotFdopen` at `o.store`
  have sbO_high : 0x419000 ≤ (scratchBase hc).toNat := by
    have eqSb : scratchBase hc = (mainBase entry + 968) - BitVec.ofNat 64 4384 := by
      unfold scratchBase; change (Alloc.call c).rsp - BitVec.ofNat 64 1024 = _
      change Alloc.bottom c + 1024 - 1024 = _; exact chatCaller_scratch_sub entry
    rw [eqSb, win0.at_ (by decide : 4384 ≤ 32712)]; omega
  have sbO : 0x416fe0 ≤ (scratchBase hc).toNat := by omega
  have ⟨roO, gotO⟩ := Concrete.imageAfterHeap allocInv arrived.heap sbO roStored gotStored
  -- 5. `ExitReads`, `tidWord`, `mainSaved`, `modelFd`, `stdinEof`, `sentinels` at `o.store`
  have keepO := arrived.heap.keep
  have memExit (r : Range) (hr : r ∈ chatExitRanges) : r ∈ hc.keep := by
    change r ∈ chatCheckpoint entry :: (Alloc.sp c, 2384) :: (Alloc.sp c - 8, 8) ::
      (FileHeap.staticRanges ++ chatAllocationKeep entry)
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_append_right _ hr))))
  have memMain : (mainBase entry, 976) ∈ hc.keep := by
    change (mainBase entry, 976) ∈ chatCheckpoint entry :: (Alloc.sp c, 2384) :: (Alloc.sp c - 8, 8) ::
      (FileHeap.staticRanges ++ chatAllocationKeep entry)
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self))))
  have memStatic (r : Range) (hr : r ∈ FileHeap.staticRanges) : r ∈ hc.keep := by
    change r ∈ chatCheckpoint entry :: (Alloc.sp c, 2384) :: (Alloc.sp c - 8, 8) ::
      (FileHeap.staticRanges ++ chatAllocationKeep entry)
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ hr)))
  have memSysSent : (mainBase entry - 1729, 1) ∈ hc.keep := by
    change _ ∈ chatCheckpoint entry :: (Alloc.sp c, 2384) :: (Alloc.sp c - 8, 8) ::
      (FileHeap.staticRanges ++ chatAllocationKeep entry)
    simp [chatAllocationKeep]
  have memUsrSent : (mainBase entry - 1217, 1) ∈ hc.keep := by
    change _ ∈ chatCheckpoint entry :: (Alloc.sp c, 2384) :: (Alloc.sp c - 8, 8) ::
      (FileHeap.staticRanges ++ chatAllocationKeep entry)
    simp [chatAllocationKeep]
  have exitLoadO {a : BitVec 64} {bits : Nat} (hr : (a, bits / 8) ∈ chatExitRanges)
      (hhi : a.toNat + bits / 8 ≤ 0x419000) :
      memLoad o.store a bits = memLoad entry.external a bits := by
    have h1 : memLoad o.store a bits = memLoad (Alloc.stored c) a bits := by
      have hfk : field o.store a 0 bits = field (Alloc.stored c) a 0 bits :=
        FileHeap.fieldKept keepO (memExit _ hr) (by omega)
      simpa [field] using hfk
    exact h1.trans (allocLoadStatic hhi)
  have exitO : ExitReads o.store :=
    ⟨⟨(arrived.heap.keepAfter (0x416fa8, 8) (memExit (0x416fa8, 8) (by simp [chatExitRanges]))).2,
      (exitLoadO (by simp [chatExitRanges]) (by decide)).trans cut.shutdown.fini.2⟩,
     ⟨(arrived.heap.keepAfter (0x416fe0, 8) (memExit (0x416fe0, 8) (by simp [chatExitRanges]))).2,
      (exitLoadO (by simp [chatExitRanges]) (by decide)).trans cut.shutdown.weak.2⟩,
     ⟨(arrived.heap.keepAfter (0x417328, 4) (memExit (0x417328, 4) (by simp [chatExitRanges]))).2,
      (exitLoadO (by simp [chatExitRanges]) (by decide)).trans cut.shutdown.lock.2⟩,
     (arrived.heap.keepAfter (0x4180a8, 4) (memExit (0x4180a8, 4) (by simp [chatExitRanges]))).2,
     (arrived.heap.keepAfter (0x417320, 1) (memExit (0x417320, 1) (by simp [chatExitRanges]))).2⟩
  have tidO : memLoad o.store 0x4180a8 32 = BitVec.ofNat 32 l.tid.val :=
    (exitLoadO (by simp [chatExitRanges]) (by decide)).trans (cut.tid (by decide))
  have modelFdO : DescriptorIs o.store 3 (.file l.ports.model) := by
    have fdStored : DescriptorIs (Alloc.stored c) 3 (.file l.ports.model) := by
      obtain ⟨_, eq⟩ := allocFr.eq; rw [eq]; exact slot.transformer.descriptor
    exact FileHeap.descriptors arrived.heap.frame 3 (.inl ⟨_, rfl⟩) fdStored
  have pipesO : o.store.pipes = entry.external.pipes := by
    obtain ⟨_, eq⟩ := allocFr.eq
    have hp : o.store.pipes = (Alloc.stored c).pipes := arrived.heap.frame.pipes
    exact hp.trans (by rw [eq]; rfl)
  have stdinLoadO {off bits : Nat} (hpos : 0 < bits / 8) (fit : off + bits / 8 ≤ Musl.Stdio.fileBytes) :
      field o.store stdin off bits = field entry.external stdin off bits := by
    have h1 : field o.store stdin off bits = field (Alloc.stored c) stdin off bits :=
      FileHeap.fieldKept keepO (memStatic (stdin, Musl.Stdio.fileBytes) (by simp [FileHeap.staticRanges])) fit
    have hSt : stdin.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
    have aEq := toNat_add_ofNat (a := stdin) (n := Musl.Stdio.fileBytes) (by decide) (show off < Musl.Stdio.fileBytes by omega)
    exact h1.trans (allocLoadStatic (by rw [aEq]; omega))
  have stdinEofO : (field o.store stdin 0 32 &&& 16) ≠ 0 →
      Spec.Llama2c.pipeBytes { l.initial with external := o.store } l.ports.source = [] ∧
      field o.store stdin 8 64 = field o.store stdin 16 64 := by
    rw [stdinLoadO (by decide) (by decide), stdinLoadO (by decide) (by decide), stdinLoadO (by decide) (by decide)]
    simpa only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pipesO] using cut.files.eof
  have sysSentO : memLoad o.store (Alloc.sp c + 144 + 511) 8 = 0 := by
    rw [chatCaller_sysSentinel]
    have h1 : memLoad o.store (mainBase entry - 1729) 8 = memLoad (Alloc.stored c) (mainBase entry - 1729) 8 := by
      have hfk : field o.store (mainBase entry - 1729) 0 8 = field (Alloc.stored c) (mainBase entry - 1729) 0 8 :=
        FileHeap.fieldKept keepO memSysSent (by decide)
      simpa [field] using hfk
    have h2 : memLoad (Alloc.stored c) (mainBase entry - 1729) 8 = memLoad entry.external (mainBase entry - 1729) 8 := by
      have rd : Readable entry.external (mainBase entry - 1729) 1 := by
        rw [mainBase_sub_1729 (mainBase entry)]; exact win0.readAt (by decide) (by decide)
      have aEq : (mainBase entry - 1729).toNat = (mainBase entry + 968).toNat - 2697 := by
        rw [mainBase_sub_1729 (mainBase entry)]; exact win0.at_ (by decide : 2697 ≤ 32712)
      apply allocFr.load_disj win0.injective rd.1
      intro w hw
      refine ⟨(allocAbove w hw).2, ?_⟩
      rcases (allocWriteBounds win0 hw).2 with hlo | hhi
      · exact .inr (by change w.1.toNat + w.2 ≤ (mainBase entry - 1729).toNat; rw [aEq]; omega)
      · exact .inl (by change (mainBase entry - 1729).toNat + 1 ≤ w.1.toNat; rw [aEq]; omega)
    exact h1.trans (h2.trans slot.locals.sentinels.1)
  have usrSentO : memLoad o.store (Alloc.sp c + 1167) 8 = 0 := by
    rw [chatCaller_usrSent_sub entry]
    have h1 : memLoad o.store (mainBase entry - 1217) 8 = memLoad (Alloc.stored c) (mainBase entry - 1217) 8 := by
      have hfk : field o.store (mainBase entry - 1217) 0 8 = field (Alloc.stored c) (mainBase entry - 1217) 0 8 :=
        FileHeap.fieldKept keepO memUsrSent (by decide)
      simpa [field] using hfk
    have h2 : memLoad (Alloc.stored c) (mainBase entry - 1217) 8 = memLoad entry.external (mainBase entry - 1217) 8 := by
      have rd : Readable entry.external (mainBase entry - 1217) 1 := by
        rw [mainBase_sub_1217 (mainBase entry)]; exact win0.readAt (by decide) (by decide)
      have aEq : (mainBase entry - 1217).toNat = (mainBase entry + 968).toNat - 2185 := by
        rw [mainBase_sub_1217 (mainBase entry)]; exact win0.at_ (by decide : 2185 ≤ 32712)
      apply allocFr.load_disj win0.injective rd.1
      intro w hw
      refine ⟨(allocAbove w hw).2, ?_⟩
      rcases (allocWriteBounds win0 hw).2 with hlo | hhi
      · exact .inr (by change w.1.toNat + w.2 ≤ (mainBase entry - 1217).toNat; rw [aEq]; omega)
      · exact .inl (by change (mainBase entry - 1217).toNat + 1 ≤ w.1.toNat; rw [aEq]; omega)
    exact h1.trans (h2.trans slot.locals.sentinels.2)
  have mainSavedO : BytesKept entry.external o.store [(mainBase entry + 920, 56)] := by
    intro r hr i hi
    obtain rfl := List.mem_singleton.mp hr
    have h1 : memByte o.store (mainBase entry + 920 + BitVec.ofNat 64 i) =
        memByte (Alloc.stored c) (mainBase entry + 920 + BitVec.ofNat 64 i) := by
      rw [mainBase_add_920_ofNat (mainBase entry) i]
      exact keepO (mainBase entry, 976) memMain (920 + i) (by omega)
    have h2 : memByte (Alloc.stored c) (mainBase entry + 920 + BitVec.ofNat 64 i) =
        memByte entry.external (mainBase entry + 920 + BitVec.ofNat 64 i) := by
      have rd : Readable entry.external (mainBase entry + 920) 56 := by
        rw [mainBase_920_eq (mainBase entry)]; exact win0.readAt (by decide) (by decide)
      have aEq := toNat_add_ofNat rd.1 hi
      have a920 : (mainBase entry + 920).toNat = (mainBase entry + 968).toNat - 48 := by
        rw [mainBase_920_eq (mainBase entry)]; exact win0.at_ (by decide : 48 ≤ 32712)
      apply allocFr.bytes _ (by rw [aEq]; have := rd.1; omega)
      intro w hw
      apply win0.injective.apart (by rw [aEq]; have := rd.1; omega) (allocAbove w hw).2
      exact .inr (by change w.1.toNat + w.2 ≤ (mainBase entry + 920 + BitVec.ofNat 64 i).toNat; rw [aEq, a920]; have := allocBelowMain w hw; omega)
    exact h1.trans h2
  -- 6. `MainHeapState` at `m = Alloc.bufferSaved c o` (one 8-byte store at `Alloc.sp c + 8`)
  have liveH : BytesKept entry.external o.store H.allocs := by
    intro a ha i hi
    have h1 := arrived.live a ha i hi
    obtain ⟨r, hr, _, hlo, hhi⟩ := slot.locals.heap.inv.1.allocsGroup a ha
    have aLim : a.1.toNat + a.2 ≤ Memory.userLimit :=
      Nat.le_trans hhi (slot.locals.heap.inv.1.regionsLow r hr)
    have aEq := toNat_add_ofNat aLim hi
    have h2 : memByte (Alloc.stored c) (a.1 + BitVec.ofNat 64 i) = memByte entry.external (a.1 + BitVec.ofNat 64 i) := by
      apply allocFr.bytes _ (by rw [aEq]; omega)
      intro w hw
      have offW := HeapHere.offWindow slot.locals.heap.stackOff win0 (allocInWin w hw)
      have d := NumDisjoint.within (show Within a r.range from ⟨hlo, hhi⟩) ⟨Nat.le_refl _, Nat.le_refl _⟩ (offW.regions r hr)
      apply win0.injective.apart (by rw [aEq]; omega) (allocAbove w hw).2
      rcases d with d1 | d2
      · exact .inl (by change (a.1 + BitVec.ofNat 64 i).toNat + 1 ≤ w.1.toNat; rw [aEq]; change a.1.toNat + a.2 ≤ w.1.toNat at d1; omega)
      · exact .inr (by change w.1.toNat + w.2 ≤ (a.1 + BitVec.ofNat 64 i).toNat; rw [aEq]; change w.1.toNat + w.2 ≤ a.1.toNat at d2; omega)
    exact h1.trans h2
  have saveFr : KeptBytes o.store m [(Alloc.sp c + 8, 8)] := KeptBytes.store o.store (Alloc.sp c + 8) (word o.values 0)
  have saveTokNat : (Alloc.sp c + 8).toNat = (mainBase entry + 968).toNat - 3344 := by
    rw [mainBase_tok_eq entry]; exact winO.at_ (by decide : 3344 ≤ 32712)
  have saveAbove : 0x415de8 ≤ (Alloc.sp c + 8).toNat ∧ (Alloc.sp c + 8).toNat + 8 ≤ Memory.userLimit := by
    rw [saveTokNat]; omega
  have mainLoadM {off bits : Nat} (hpos : 0 < bits / 8) (fit : off + bits / 8 ≤ 976) :
      memLoad m (mainBase entry + BitVec.ofNat 64 off) bits =
      memLoad entry.external (mainBase entry + BitVec.ofNat 64 off) bits := by
    have h1 : memLoad o.store (mainBase entry + BitVec.ofNat 64 off) bits =
        memLoad (Alloc.stored c) (mainBase entry + BitVec.ofNat 64 off) bits :=
      FileHeap.fieldKept keepO memMain fit
    have h2 := allocLoadMain hpos fit
    have mainRd : Readable o.store (mainBase entry) 976 := by
      rw [mainBase_sub_eq (mainBase entry)]; exact winO.readAt (by decide) (by decide)
    have aEq := toNat_add_ofNat mainRd.1 (show off < 976 by omega)
    have h3 : memLoad m (mainBase entry + BitVec.ofNat 64 off) bits =
        memLoad o.store (mainBase entry + BitVec.ofNat 64 off) bits := by
      apply saveFr.load_disj winO.injective (by rw [aEq]; have := mainRd.1; omega)
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact ⟨saveAbove.2, .inr (by change (Alloc.sp c + 8).toNat + 8 ≤ (mainBase entry + BitVec.ofNat 64 off).toNat; rw [aEq, saveTokNat, hMain]; omega)⟩
    exact h3.trans (h1.trans h2)
  have tfEqM : ∀ i < 26, transformerField m (mainBase entry + 80) i =
      transformerField entry.external (mainBase entry + 80) i := by
    intro i hi
    let k := if i < 2 then 32 + 8 * i else if i < 9 then 48 + 8 * i else if i = 9 then 128 else 136 + 8 * (i - 10)
    have fit : 80 + k + 64 / 8 ≤ 976 := by dsimp [k]; split <;> (try split) <;> (try split) <;> omega
    change memLoad m (mainBase entry + 80 + BitVec.ofNat 64 k) 64 =
      memLoad entry.external (mainBase entry + 80 + BitVec.ofNat 64 k) 64
    rw [mainBase_add_80_ofNat (mainBase entry) k]; exact mainLoadM (by decide) fit
  have allocsSub : ∀ a ∈ H.allocs, a ∈ H'.allocs := by
    intro a ha
    rcases arrived.result with ⟨_, hEq⟩ | hNew
    · rw [hEq]; exact ha
    · rw [hNew.2.1]; exact List.mem_cons_of_mem _ ha
  have liveM : BytesKept entry.external m H.allocs := by
    intro a ha i hi
    have h1 := liveH a ha i hi
    obtain ⟨r, hr, _, hlo, hhi⟩ := arrived.heap.inv.1.allocsGroup a (allocsSub a ha)
    have aLim : a.1.toNat + a.2 ≤ Memory.userLimit := Nat.le_trans hhi (arrived.heap.inv.1.regionsLow r hr)
    have aEq := toNat_add_ofNat aLim hi
    obtain ⟨fx, hfx, fxLo, fxHi⟩ := layout0.stackForeign
    rw [hBaseWin] at fxLo fxHi
    have rDisj := arrived.heap.inv.1.regionsForeign r hr fx hfx
    have h2 : memByte m (a.1 + BitVec.ofNat 64 i) = memByte o.store (a.1 + BitVec.ofNat 64 i) := by
      apply saveFr.bytes _ (by rw [aEq]; omega)
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      apply winO.injective.apart (by rw [aEq]; omega) saveAbove.2
      have d := NumDisjoint.within (show Within a r.range from ⟨hlo, hhi⟩)
        (show Within (Alloc.sp c + 8, 8) fx from by unfold Within; dsimp only; rw [saveTokNat]; omega) rDisj
      rcases d with d1 | d2
      · exact .inl (by change (a.1 + BitVec.ofNat 64 i).toNat + 1 ≤ (Alloc.sp c + 8).toNat; rw [aEq]; change a.1.toNat + a.2 ≤ (Alloc.sp c + 8).toNat at d1; omega)
      · exact .inr (by change (Alloc.sp c + 8).toNat + 8 ≤ (a.1 + BitVec.ofNat 64 i).toNat; rw [aEq]; change (Alloc.sp c + 8).toNat + 8 ≤ a.1.toNat at d2; omega)
    exact h2.trans h1
  have saveDisjStatic (a : BitVec 64) (n : Nat) (h : a.toNat + n ≤ 0x419000) :
      ∀ w ∈ ([(Alloc.sp c + 8, 8)] : List Range), w.1.toNat + w.2 ≤ Memory.userLimit ∧ NumDisjoint (a, n) w := by
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact ⟨saveAbove.2, .inl (by change a.toNat + n ≤ (Alloc.sp c + 8).toNat; rw [saveTokNat]; omega)⟩
  have saveLoadStatic {a : BitVec 64} {bits : Nat} (h : a.toNat + bits / 8 ≤ 0x419000) :
      memLoad m a bits = memLoad o.store a bits :=
    saveFr.load_disj winO.injective (Nat.le_trans h (by decide)) (saveDisjStatic a (bits / 8) h)
  have saveEq := saveFr.eq
  have computeM : TransformerCompute H' m (mainBase entry) := by
    have gsStored : GsGlobal (Alloc.stored c) :=
      slot.compute.gs.afterKeptBytes win0.injective allocFr (allocDisj 0x417324 4 (by decide))
    have gsO : GsGlobal o.store :=
      gsStored.afterHeap (c := hc) allocInv arrived.heap layout0.dataSeg rfl sbO_high
    have gsM : GsGlobal m :=
      gsO.afterKeptBytes winO.injective saveFr (saveDisjStatic 0x417324 4 (by decide))
    have mainRdM : Readable m (mainBase entry) 976 := by
      rw [mainBase_sub_eq (mainBase entry)]
      exact (winO.of_space saveFr.space).readAt (by decide) (by decide)
    have readTrM : Readable m (mainBase entry + 80) 264 := by
      have a80 := toNat_add_ofNat mainRdM.1 (by decide : 80 < 976)
      change (mainBase entry + 80).toNat = (mainBase entry).toNat + 80 at a80
      exact mainRdM.sub (by rw [a80]; omega) (by rw [a80]; omega)
    exact slot.compute.afterTokenizerFrame gsM allocsSub liveM readTrM (fun k bits _ hfit => by
      by_cases hpos : 0 < bits / 8
      · exact mainLoadM hpos hfit
      · exact memLoad_congr (fun i hi => by omega))
  obtain ⟨t0, hTok0, hVoc0⟩ := slot.tokenizer
  have sortedZeroM : memLoad m (mainBase entry + 384) 64 = 0 :=
    (mainLoadM (by decide) (by decide)).trans hTok0.index
  have mainHeapM : MainHeapState l entry m H' := by
    have fdM : memLoad m (mainBase entry + 80 + 264) 32 = 3 :=
      (show memLoad m (mainBase entry + 80 + 264) 32 = memLoad entry.external (mainBase entry + 80 + 264) 32 by
        rw [mainBase_add_80_264 (mainBase entry)]; exact mainLoadM (by decide) (by decide)).trans slot.transformer.fd
    have lenM : memLoad m (mainBase entry + 80 + 280) 64 = BitVec.ofNat 64 Spec.Llama2c.ckptLen :=
      (show memLoad m (mainBase entry + 80 + 280) 64 = memLoad entry.external (mainBase entry + 80 + 280) 64 by
        rw [mainBase_add_80_280 (mainBase entry)]; exact mainLoadM (by decide) (by decide)).trans slot.transformer.length
    have mapPtrM : memLoad m (mainBase entry + 80 + 272) 64 = (chatCheckpoint entry).1 := by
      change memLoad m (mainBase entry + 80 + 272) 64 = memLoad entry.external (mainBase entry + 80 + 272) 64
      rw [mainBase_add_80_272 (mainBase entry)]; exact mainLoadM (by decide) (by decide)
    have load56 : memLoad m (mainBase entry + 56) 64 = memLoad entry.external (mainBase entry + 56) 64 :=
      mainLoadM (off := 56) (bits := 64) (by decide) (by decide)
    have load368 : memLoad m (mainBase entry + 368) 64 = memLoad entry.external (mainBase entry + 368) 64 :=
      mainLoadM (off := 368) (bits := 64) (by decide) (by decide)
    have mapM := slot.transformer.mapping
    have recM : Llama2c.BuildTokenizer.Records t0 H' m 32000 :=
      hTok0.records.acrossHeap arrived.invariant allocsSub liveM
    have ptrEqM : ∀ j < 32000, t0.ptr m j = t0.ptr entry.external j := fun j hj =>
      FileHeap.fieldKept liveM hTok0.records.vocab (by omega : 8 * j + 64 / 8 ≤ 256000)
    refine ⟨arrived.invariant,
      fun i hi => by
        rw [tfEqM i hi]
        rcases slot.transformer.owns i hi with z | ⟨n, mem⟩
        · exact .inl z
        · exact .inr ⟨n, allocsSub _ mem⟩,
      fun i hi j hj => by rw [tfEqM i hi, tfEqM j (Nat.lt_trans hj hi)]; exact slot.transformer.distinct i hi j hj,
      by rw [tfEqM 9 (by decide)]; exact slot.transformer.classifier,
      fdM, lenM, ?_, ?_, ?_, .installed computeM⟩
    · rw [mapPtrM]
      exact ⟨rfl, mapM.1, mapM.2.1, mapM.2.2.1, arrived.checkpoint.1, saveFr.readable arrived.checkpoint.2⟩
    · refine ⟨t0, 0, (mainLoadM (by decide) (by decide)).trans hTok0.vocab, (mainLoadM (by decide) (by decide)).trans hTok0.scores,
        sortedZeroM, (mainLoadM (by decide) (by decide)).trans hTok0.count,
        recM, .inl rfl, ?_, ?_⟩
      · intro i hi
        dsimp only
        rw [tfEqM i hi]
        intro nz
        obtain ⟨s1, s2, s3, s4⟩ := hTok0.separate i hi nz
        exact ⟨s1, s2, s3, fun j hj => by rw [ptrEqM j hj]; exact s4 j hj⟩
      · rw [arrived.tokens]
        rcases arrived.result with ⟨hz, _⟩ | hNew
        · exact ⟨.inl hz, fun nz => (nz hz).elim⟩
        · have fresh := (List.pairwise_cons.mp (hNew.2.1 ▸ pointerKeys arrived.heap.inv)).1
          refine ⟨.inr (by rw [hNew.2.1]; exact List.mem_cons_self), fun nz => ?_⟩
          refine ⟨fresh _ hTok0.records.vocab, fresh _ hTok0.records.scores, nz,
            fun j hj => by rw [ptrEqM j hj]; exact fresh _ (hTok0.records.entries j hj).owned,
            fun i hi => by
              rw [tfEqM i hi]
              rcases slot.transformer.owns i hi with z | ⟨n, mem⟩
              · exact fun e => nz (e.trans z)
              · exact fresh _ mem,
            ?_⟩
          rw [load56]
          rcases slot.probabilities.1 with z | mem
          · exact fun e => nz (e.trans z)
          · exact fresh _ mem
    · rw [load56]
      refine ⟨slot.probabilities.1.imp_right (allocsSub _), fun nz => ?_⟩
      obtain ⟨s1, s2⟩ := slot.probabilities.2 nz
      exact ⟨fun i hi => by rw [tfEqM i hi]; exact s1 i hi,
        by rw [load368]; exact s2⟩
  -- 7. Transport the remaining fields from `o.store` across the single store `saveFr` to `m`
  have zeroM : (Memory.space m).mappingAt? 0 = none := by
    have zeroStored : (Memory.space (Alloc.stored c)).mappingAt? 0 = none := allocFr.space ▸ slot.zero
    have zeroO : (Memory.space o.store).mappingAt? 0 = none :=
      (arrived.heap.mappingAt_pageZero allocInv.1 (by decide)).trans zeroStored
    exact saveFr.space ▸ zeroO
  have lowM : Llama2c.BuildTokenizer.VectorNull.LowPages (Memory.space m) := by
    have low0 : Basic.LowPages (Memory.space entry.external) :=
      ⟨cut.kernel.low.header, cut.kernel.low.nonStack⟩
    have lowStored : Basic.LowPages (Memory.space (Alloc.stored c)) := allocFr.space ▸ low0
    have lowO : Basic.LowPages (Memory.space o.store) :=
      lowStored.afterHeap allocInv.1 arrived.heap List.mem_cons_self
    have lowM' : Basic.LowPages (Memory.space m) := saveFr.space ▸ lowO
    exact ⟨lowM'.header, lowM'.nonStack⟩
  have fpM : Llama2c.BuildTokenizer.FaultProcess m l.tid := by
    have fp0 : Llama2c.BuildTokenizer.FaultProcess entry.external l.tid := by
      obtain ⟨task, proc, st, ge, fh⟩ := cut.kernel.staged
      have cur0 : entry.external.current = some l.tid := here.1.1.current
      refine ⟨task, proc,
        ⟨st.found, st.group, st.alone, st.robust, st.outsideInit, st.children,
         st.modeled, st.external, st.notifying, st.zombies⟩,
        ge, fh, ?_⟩
      intro lim hlim
      have curProc : entry.external.currentProcess? = some proc := by
        simp [entry, KernelData.currentProcess?, KernelData.currentTask?, cur0, st.found, st.group]
      exact cut.kernel.dataLimit.soft curProc hlim
    have fpStored : Llama2c.BuildTokenizer.FaultProcess (Alloc.stored c) l.tid := fp0.kept allocFr
    have curStored : (Alloc.stored c).current = some l.tid := by
      obtain ⟨_, eq⟩ := allocFr.eq; rw [eq]; exact here.1.1.current
    have fpO : Llama2c.BuildTokenizer.FaultProcess o.store l.tid :=
      fpStored.afterHeap curStored arrived.heap.frame.kernel
    exact fpO.kept saveFr
  have procAtM : m.currentProcess? = entry.external.currentProcess? := by
    have pStored : (Alloc.stored c).currentProcess? = entry.external.currentProcess? := by
      obtain ⟨_, eq⟩ := allocFr.eq; rw [eq]; rfl
    have pO : o.store.currentProcess? = (Alloc.stored c).currentProcess? :=
      arrived.heap.frame.kernel.currentProcess
    have pM : m.currentProcess? = o.store.currentProcess? := by
      obtain ⟨_, eq⟩ := saveEq; rw [eq]; rfl
    exact pM.trans (pO.trans pStored)
  have maxTokM : memLoad m (mainBase entry + 368 + 28) 32 = 27 := by
    have addr : mainBase entry + 368 + 28 = mainBase entry + BitVec.ofNat 64 396 := by bv_omega
    rw [addr]; exact (mainLoadM (by decide) (by decide)).trans (addr ▸ hVoc0.maximum)
  have bytesM : ∀ x : UInt8,
      memLoad m (Decode.byteAddress (mainBase entry + 368) x) 8 = x.toBitVec ∧
      memLoad m (Decode.byteAddress (mainBase entry + 368) x + 1) 8 = 0 := by
    intro x
    have hx := x.toNat_lt
    have a0 : Decode.byteAddress (mainBase entry + 368) x =
        mainBase entry + BitVec.ofNat 64 (400 + 2 * x.toNat) := by
      unfold Decode.byteAddress; rw [BitVec.ofNat_add]; bv_omega
    have a1 : Decode.byteAddress (mainBase entry + 368) x + 1 =
        mainBase entry + BitVec.ofNat 64 (401 + 2 * x.toNat) := by
      rw [a0, BitVec.ofNat_add]; bv_omega
    exact ⟨by rw [a0]; exact (mainLoadM (by decide) (by omega)).trans (a0 ▸ (hVoc0.pair x).1),
      by rw [a1]; exact (mainLoadM (by decide) (by omega)).trans (a1 ▸ (hVoc0.pair x).2)⟩
  have samplerM : Main.BuildTokenizerSampler.SamplerFields m (mainBase entry) :=
    ⟨(mainLoadM (off := 48) (bits := 32) (by decide) (by decide)).trans slot.sampler.vocab,
     (mainLoadM (off := 64) (bits := 64) (by decide) (by decide)).trans slot.sampler.options,
     (mainLoadM (off := 72) (bits := 64) (by decide) (by decide)).trans slot.sampler.seed⟩
  have persistentM : ChatPersistent l entry m := by
    refine ⟨arrived.sys, saveFr.space.symm ▸ noFileO, ?_, ?_,
      rodataAfterWrites roO saveFr (fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact saveAbove),
      (saveLoadStatic (by decide)).trans gotO,
      ?_, (saveLoadStatic (by decide)).trans tidO,
      arrived.heap.errno.of_kept saveFr winO.injective (saveDisjStatic 0x418078 8 (by decide)),
      winO.of_space saveFr.space, layout0, slot.locals.abi, slot.locals.top, ?_, ?_, ?_,
      ⟨H', mainHeapM⟩, zeroM, lowM, fpM, procAtM, maxTokM, bytesM, samplerM⟩
    · obtain ⟨_, eq⟩ := saveEq; rw [eq]; exact modelFdO
    · obtain ⟨_, eq⟩ := saveEq
      have pEq : m.pipes = o.store.pipes := by rw [eq]
      have s0 : field m stdin 0 32 = field o.store stdin 0 32 := saveLoadStatic (by decide)
      have s8 : field m stdin 8 64 = field o.store stdin 8 64 := saveLoadStatic (by decide)
      have s16 : field m stdin 16 64 = field o.store stdin 16 64 := saveLoadStatic (by decide)
      rw [s0, s8, s16]
      simpa only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pEq] using stdinEofO
    · exact ⟨⟨saveFr.readable exitO.fini.1, (saveLoadStatic (by decide)).trans exitO.fini.2⟩,
        ⟨saveFr.readable exitO.weak.1, (saveLoadStatic (by decide)).trans exitO.weak.2⟩,
        ⟨saveFr.readable exitO.lock.1, (saveLoadStatic (by decide)).trans exitO.lock.2⟩,
        saveFr.readable exitO.tid, saveFr.readable exitO.flag⟩
    · have rd : Readable o.store (Alloc.sp c + 1167) 1 := by
        rw [mainBase_usrSent_eq entry]; exact winO.readAt (by decide) (by decide)
      have aEq : (Alloc.sp c + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
        rw [mainBase_usrSent_eq entry]; exact winO.at_ (by decide : 2185 ≤ 32712)
      have eqL := saveFr.load_disj (a := Alloc.sp c + 1167) (n := 8) winO.injective rd.1
        (fun w hw => by obtain rfl := List.mem_singleton.mp hw
                        exact ⟨saveAbove.2, .inr (by change (Alloc.sp c + 8).toNat + 8 ≤ (Alloc.sp c + 1167).toNat; rw [saveTokNat, aEq]; omega)⟩)
      exact eqL.trans usrSentO
    · intro r hr i hi
      obtain rfl := List.mem_singleton.mp hr
      have rd : Readable o.store (mainBase entry + 920) 56 := by
        rw [mainBase_920_eq (mainBase entry)]; exact winO.readAt (by decide) (by decide)
      have aEq := toNat_add_ofNat rd.1 hi
      have a920 : (mainBase entry + 920).toNat = (mainBase entry + 968).toNat - 48 := by
        rw [mainBase_920_eq (mainBase entry)]; exact winO.at_ (by decide : 48 ≤ 32712)
      have h1 : memByte m (mainBase entry + 920 + BitVec.ofNat 64 i) =
          memByte o.store (mainBase entry + 920 + BitVec.ofNat 64 i) := by
        apply saveFr.bytes _ (by rw [aEq]; have := rd.1; omega)
        intro w hw; obtain rfl := List.mem_singleton.mp hw
        exact winO.injective.apart (by rw [aEq]; have := rd.1; omega) saveAbove.2
          (.inr (by change (Alloc.sp c + 8).toNat + 8 ≤ (mainBase entry + 920 + BitVec.ofNat 64 i).toNat; rw [aEq, a920, saveTokNat]; omega))
      exact h1.trans (mainSavedO _ List.mem_cons_self i hi)
    · have vt0 := Output.VisitTimers.atChat cut here.1
      have vt1 := vt0.afterWrites allocFr
      have vt2 := vt1.afterHeap arrived.heap.frame.kernel
      exact ⟨entry.external, vt2.afterWrites saveFr⟩
  -- 8. Build `PipeStdioInv`, `ChatInputAt .system`, `Prompt.Sentinel`, `pipeSpent`
  have staticLoadM {a : BitVec 64} {bits : Nat} (mem : (a, bits / 8) ∈ FileHeap.staticRanges ∨
      ∃ base size off, (base, size) ∈ FileHeap.staticRanges ∧ a = base + BitVec.ofNat 64 off ∧ off + bits / 8 ≤ size)
      (hhi : a.toNat + bits / 8 ≤ 0x419000) :
      memLoad m a bits = memLoad entry.external a bits := by
    have h1 := saveLoadStatic hhi
    have h2 : memLoad o.store a bits = memLoad (Alloc.stored c) a bits := by
      rcases mem with hdir | ⟨base, size, off, hmem, rfl, hfit⟩
      · have hfk : field o.store a 0 bits = field (Alloc.stored c) a 0 bits :=
          FileHeap.fieldKept keepO (memStatic _ hdir) (by omega)
        simpa [field] using hfk
      · exact FileHeap.fieldKept keepO (memStatic _ hmem) hfit
    exact h1.trans (h2.trans (allocLoadStatic hhi))
  have pipesM : m.pipes = entry.external.pipes := by
    obtain ⟨_, eq⟩ := saveEq
    have pm : m.pipes = o.store.pipes := by rw [eq]
    exact pm.trans pipesO
  have pipeBytesM (id : PipeId) : Spec.Llama2c.pipeBytes { l.initial with external := m } id =
      Spec.Llama2c.pipeBytes entry id := by
    simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pipesM]
  have repM (p : Ptr) (kind : Musl.Stdio.FileKind) (old : FileRep entry.external p kind)
      (hFile : (p, Musl.Stdio.fileBytes) ∈ FileHeap.staticRanges)
      (hFileData : Within (p, Musl.Stdio.fileBytes) (0x416fa0, 0x1220))
      (hBufData : Within (kind.buffer p, kind.capacity) (0x416fa0, 0x1220)) :
      FileRep m p kind := by
    have oldStored : FileRep (Alloc.stored c) p kind :=
      old.words (allocFr.readable old.readable) (allocFr.writable old.writable)
        (allocFr.readable old.bufRead) (allocFr.writable old.bufWrite)
        (fun off bits member => by
          have fit := (repWordsFit _ member).2
          have hpos := (repWordsFit _ member).1
          have aEq := toNat_add_ofNat (a := p) (n := Musl.Stdio.fileBytes) (Nat.le_trans hFileData.2 (by decide)) (show off < Musl.Stdio.fileBytes by omega)
          exact allocLoadStatic (by rw [aEq]; have := hFileData.2; change p.toNat + Musl.Stdio.fileBytes ≤ 0x416fa0 + 0x1220 at this; omega))
    have atO := fileRepAfterHeap allocInv arrived.heap layout0 oldStored
      (memStatic _ hFile) hFileData hBufData
    exact atO.words (saveFr.readable atO.readable) (saveFr.writable atO.writable)
      (saveFr.readable atO.bufRead) (saveFr.writable atO.bufWrite)
      (fun off bits member => by
        have fit := (repWordsFit _ member).2
        have hpos := (repWordsFit _ member).1
        have aEq := toNat_add_ofNat (a := p) (n := Musl.Stdio.fileBytes) (Nat.le_trans hFileData.2 (by decide)) (show off < Musl.Stdio.fileBytes by omega)
        exact saveLoadStatic (by rw [aEq]; have := hFileData.2; change p.toNat + Musl.Stdio.fileBytes ≤ 0x416fa0 + 0x1220 at this; omega))
  have spentEq : Loop.pipeSpent l m = Loop.pipeSpent l entry.external := by
    have o40 : memLoad m (stdout + 40) 64 = memLoad entry.external (stdout + 40) 64 :=
      staticLoadM (bits := 64) (.inr ⟨stdout, Musl.Stdio.fileBytes, 40, by simp [FileHeap.staticRanges], rfl, by decide⟩) (by decide)
    have o56 : memLoad m (stdout + 56) 64 = memLoad entry.external (stdout + 56) 64 :=
      staticLoadM (bits := 64) (.inr ⟨stdout, Musl.Stdio.fileBytes, 56, by simp [FileHeap.staticRanges], rfl, by decide⟩) (by decide)
    have e40 : memLoad m (stderr + 40) 64 = memLoad entry.external (stderr + 40) 64 :=
      staticLoadM (bits := 64) (.inr ⟨stderr, Musl.Stdio.fileBytes, 40, by simp [FileHeap.staticRanges], rfl, by decide⟩) (by decide)
    have e56 : memLoad m (stderr + 56) 64 = memLoad entry.external (stderr + 56) 64 :=
      staticLoadM (bits := 64) (.inr ⟨stderr, Musl.Stdio.fileBytes, 56, by simp [FileHeap.staticRanges], rfl, by decide⟩) (by decide)
    unfold Loop.pipeSpent pipeWritten stdoutPending stderrPending filePending
    change (Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.sink).length +
      ((memLoad m (stdout + 40) 64).toNat - (memLoad m (stdout + 56) 64).toNat) +
      ((memLoad m (stderr + 40) 64).toNat - (memLoad m (stderr + 56) 64).toNat) =
      (Spec.Llama2c.pipeBytes { l.initial with external := entry.external } l.ports.sink).length +
      ((memLoad entry.external (stdout + 40) 64).toNat - (memLoad entry.external (stdout + 56) 64).toNat) +
      ((memLoad entry.external (stderr + 40) 64).toNat - (memLoad entry.external (stderr + 56) 64).toNat)
    rw [pipeBytesM l.ports.sink, o40, o56, e40, e56]; rfl
  have inputSys : ChatInputAt l { l.initial with external := m } .system := by
    have in8 : memLoad m (stdin + 8) 64 = memLoad entry.external (stdin + 8) 64 :=
      staticLoadM (bits := 64) (.inr ⟨stdin, Musl.Stdio.fileBytes, 8, by simp [FileHeap.staticRanges], rfl, by decide⟩) (by decide)
    have in16 : memLoad m (stdin + 16) 64 = memLoad entry.external (stdin + 16) 64 :=
      staticLoadM (bits := 64) (.inr ⟨stdin, Musl.Stdio.fileBytes, 16, by simp [FileHeap.staticRanges], rfl, by decide⟩) (by decide)
    refine ⟨[], ⟨?_, by simp, by simp⟩, by rw [List.nil_append, pipeBytesM l.ports.source]; exact slot.locals.pristine.source⟩
    change (memLoad m (stdin + 16) 64).toNat = (memLoad m (stdin + 8) 64).toNat + 0
    rw [in8, in16, Nat.add_zero]
    exact congrArg BitVec.toNat slot.locals.pristine.empty.symm
  have stdioM : PipeStdioInv l (FileHeap.owns H') [] { l.initial with external := m } := by
    have pipesAtM : PipeFrame l { l.initial with external := m } := by
      have pf0 : PipeFrame l { l.initial with external := Alloc.stored c } := by
        obtain ⟨_, eq⟩ := allocFr.eq
        rw [eq]; exact ⟨cut.files.endpoints.stdin, cut.files.endpoints.stdout, cut.files.endpoints.stderr,
          cut.files.endpoints.identities, cut.files.endpoints.source, cut.files.endpoints.closed,
          cut.files.endpoints.sink, cut.files.endpoints.reader⟩
      have pfO := pipeFrameAfterHeap pf0 arrived.heap
      obtain ⟨_, eq⟩ := saveEq
      rw [eq]; exact ⟨pfO.stdin, pfO.stdout, pfO.stderr, pfO.identities, pfO.source, pfO.closed, pfO.sink, pfO.reader⟩
    have listHeadW : Writable Img.code m 0x4177c0 8 :=
      saveFr.writable (writable_congr_code layout0.codeEq
        (FileHeap.foreignWritable allocInv arrived.heap ⟨_, layout0.dataSeg, by decide, by decide⟩
          (writable_congr_code layout0.codeEq.symm (allocFr.writable cut.files.listHead.2)) layout0.instructions))
    refine {
      staticIn := repM stdin .stdin cut.files.staticIn (by simp [FileHeap.staticRanges])
        (by unfold Within; decide) (by unfold Within FileKind.buffer FileKind.capacity; decide)
      staticOut := repM stdout .stdout cut.files.staticOut (by simp [FileHeap.staticRanges])
        (by unfold Within; decide) (by unfold Within FileKind.buffer FileKind.capacity; decide)
      staticErr := repM stderr .stderr cut.files.staticErr (by simp [FileHeap.staticRanges])
        (by unfold Within; decide) (by unfold Within FileKind.buffer FileKind.capacity; decide)
      references := fun pair hpair => by
        have old := cut.files.references pair hpair
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
        rcases hpair with rfl | rfl | rfl | rfl | rfl | rfl
        · refine ⟨saveFr.readable (FileHeap.foreignReadable allocInv arrived.heap
            ⟨_, layout0.dataSeg, by decide, by decide⟩ (allocFr.readable old.1)),
            (staticLoadM (bits := 64) (.inr ⟨0x416fc0, 24, 8, by simp [FileHeap.staticRanges], by decide, by decide⟩) (by decide)).trans old.2⟩
        · refine ⟨saveFr.readable (FileHeap.foreignReadable allocInv arrived.heap
            ⟨_, layout0.dataSeg, by decide, by decide⟩ (allocFr.readable old.1)),
            (staticLoadM (bits := 64) (.inl (by simp [FileHeap.staticRanges])) (by decide)).trans old.2⟩
        · refine ⟨saveFr.readable (FileHeap.foreignReadable allocInv arrived.heap
            ⟨_, layout0.dataSeg, by decide, by decide⟩ (allocFr.readable old.1)),
            (staticLoadM (bits := 64) (.inr ⟨0x416fc0, 24, 16, by simp [FileHeap.staticRanges], by decide, by decide⟩) (by decide)).trans old.2⟩
        · refine ⟨saveFr.readable (FileHeap.foreignReadable allocInv arrived.heap
            ⟨_, layout0.dataSeg, by decide, by decide⟩ (allocFr.readable old.1)),
            (staticLoadM (bits := 64) (.inl (by simp [FileHeap.staticRanges])) (by decide)).trans old.2⟩
        · refine ⟨saveFr.readable (FileHeap.foreignReadable allocInv arrived.heap
            ⟨_, layout0.dataSeg, by decide, by decide⟩ (allocFr.readable old.1)),
            (staticLoadM (bits := 64) (.inr ⟨0x416fc0, 24, 0, by simp [FileHeap.staticRanges], by decide, by decide⟩) (by decide)).trans old.2⟩
        · refine ⟨saveFr.readable (FileHeap.foreignReadable allocInv arrived.heap
            ⟨_, layout0.dataSeg, by decide, by decide⟩ (allocFr.readable old.1)),
            (staticLoadM (bits := 64) (.inl (by simp [FileHeap.staticRanges])) (by decide)).trans old.2⟩
      pipes := pipesAtM
      stderrLbf := (staticLoadM (.inr ⟨stderr, Musl.Stdio.fileBytes, 144, by simp [FileHeap.staticRanges], rfl, by decide⟩) (by decide)).trans slot.locals.beforeChat.lineBuffer
      noThreads := ⟨saveFr.readable (FileHeap.foreignReadable allocInv arrived.heap ⟨_, layout0.dataSeg, by decide, by decide⟩ (allocFr.readable cut.files.threads.1)),
        (staticLoadM (.inl (by simp [FileHeap.staticRanges])) (by decide)).trans cut.files.threads.2⟩
      needLocks := ⟨saveFr.readable (FileHeap.foreignReadable allocInv arrived.heap ⟨_, layout0.dataSeg, by decide, by decide⟩ (allocFr.readable cut.files.locks.1)),
        (staticLoadM (.inl (by simp [FileHeap.staticRanges])) (by decide)).trans cut.files.locks.2⟩
      listLock := ⟨saveFr.readable (FileHeap.foreignReadable allocInv arrived.heap ⟨_, layout0.dataSeg, by decide, by decide⟩ (allocFr.readable cut.files.listLock.1)),
        (staticLoadM (.inl (by simp [FileHeap.staticRanges])) (by decide)).trans cut.files.listLock.2⟩
      listHead := ⟨saveFr.readable (FileHeap.foreignReadable allocInv arrived.heap ⟨_, layout0.dataSeg, by decide, by decide⟩ (allocFr.readable cut.files.listHead.1)),
        listHeadW⟩
      links := (staticLoadM (.inl (by simp [FileHeap.staticRanges])) (by decide)).trans cut.files.noFiles
      distinct := .nil
      kinds := .nil
      two := by decide
      heapFiles := by simp
      slotsApart := by simp
      staticApart := by simp
      input := ⟨0, inputSys⟩
      budget := by
        change Loop.pipeSpent l m ≤ Spec.Llama2c.outMax
        rw [spentEq]
        exact cut.files.budget
    }
  have sysSentM : Prompt.Sentinel m (Alloc.sp c + 144) := by
    have rd : Readable o.store (Alloc.sp c + 144 + 511) 1 := by
      rw [mainBase_sysSent_eq entry]; exact winO.readAt (by decide) (by decide)
    have aEq : (Alloc.sp c + 144 + 511).toNat = (mainBase entry + 968).toNat - 2697 := by
      rw [mainBase_sysSent_eq entry]; exact winO.at_ (by decide : 2697 ≤ 32712)
    have eqL := saveFr.load_disj (a := Alloc.sp c + 144 + 511) (n := 8) winO.injective rd.1
      (fun w hw => by obtain rfl := List.mem_singleton.mp hw
                      exact ⟨saveAbove.2, .inr (by change (Alloc.sp c + 8).toNat + 8 ≤ (Alloc.sp c + 144 + 511).toNat; rw [saveTokNat, aEq]; omega)⟩)
    exact eqL.trans sysSentO
  exact ⟨persistentM, stdioM, inputSys, sysSentM, spentEq, mainHeapM, sortedZeroM⟩

/-- Initialize `ChatPersistent`, `PipeStdioInv`, `ChatInputAt .system`,
    system prompt sentinel, and zeroed `pipeSpent` directly after chat's
    initial `malloc(4608)` (`Alloc.AtGuide`). -/
theorem ChatPersistent.afterAlloc {l ds H o H' rs v}
    (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    (arrived : Alloc.AtGuide (chatCaller (atPrefix l ds)) (heapEnv l) H 0x418078
      (chatCheckpoint (atPrefix l ds)) (chatAllocationKeep (atPrefix l ds)) l.tid o H' rs v replyRule) :
    let entry := atPrefix l ds
    let c := chatCaller entry
    let m := Alloc.bufferSaved c o
    ChatPersistent l entry m ∧
      PipeStdioInv l (FileHeap.owns H') [] { l.initial with external := m } ∧
      ChatInputAt l { l.initial with external := m } .system ∧
      Prompt.Sentinel m (Alloc.sp c + 144) ∧
      Loop.pipeSpent l m = Loop.pipeSpent l entry.external := by
  have r := afterAllocCore cut here arrived
  exact ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1⟩

/-- Companion to `ChatPersistent.afterAlloc` returning the exact `MainHeapState`
    on `H'` paired with the initial zeroed sorted-vocab slot (`mainBase + 384`). -/
theorem ChatPersistent.afterAlloc_mainHeap {l ds H o H' rs v}
    (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    (arrived : Alloc.AtGuide (chatCaller (atPrefix l ds)) (heapEnv l) H 0x418078
      (chatCheckpoint (atPrefix l ds)) (chatAllocationKeep (atPrefix l ds)) l.tid o H' rs v replyRule) :
    let entry := atPrefix l ds
    let m := Alloc.bufferSaved (chatCaller entry) o
    MainHeapState l entry m H' ∧ memLoad m (mainBase entry + 384) 64 = 0 :=
  (afterAllocCore cut here arrived).2.2.2.2.2

/-! ### Convenience helpers for prompt turns and terminal `putchar` -/

/-- Any stack range strictly below `Alloc.sp (chatCaller entry)` (and inside
    main's 32712-byte stack window) is automatically a `ChatLocalWrite`
    disjoint from `stdin`, `userSentinel`, and all static data (`≤ 0x419000`). -/
theorem ChatPersistent.belowChatSp_facts {l entry m} (p : ChatPersistent l entry m) {w : Range}
    {k : Nat} (hk1 : 3352 ≤ k) (hk2 : k ≤ 32712) (hfit : w.2 ≤ k - 3352)
    (heq : w.1 = (mainBase entry + 968) - BitVec.ofNat 64 k) :
    ChatLocalWrite entry w ∧
      NumDisjoint (stdin, Musl.Stdio.fileBytes) w ∧
      NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) w ∧
      (0x419000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ Memory.userLimit) := by
  have hLow := p.window.low
  have hHi := p.window.high
  have hSb := p.layout.stackBase
  have wNat : w.1.toNat = (mainBase entry + 968).toNat - k := by
    rw [heq]; exact p.window.at_ hk2
  have tokNat : (Alloc.sp (chatCaller entry) + 8).toNat = (mainBase entry + 968).toNat - 3344 := by
    rw [mainBase_tok_eq entry]; exact p.window.at_ (by decide : 3344 ≤ 32712)
  have sentNat : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
    rw [mainBase_usrSent_eq entry]; exact p.window.at_ (by decide : 2185 ≤ 32712)
  have hSt : stdin.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
  refine ⟨ChatLocalWrite.inStack p.window hk2 (by omega) heq
      (.inl (by change w.1.toNat + w.2 ≤ (Alloc.sp (chatCaller entry) + 8).toNat; rw [wNat, tokNat]; omega)),
    .inl (by change stdin.toNat + Musl.Stdio.fileBytes ≤ w.1.toNat; omega),
    .inr (by change w.1.toNat + w.2 ≤ (Alloc.sp (chatCaller entry) + 1167).toNat; rw [wNat, sentNat]; omega),
    by omega, by omega⟩

/-- Any static range ending at or below `0x419000` is physically `Apart` from
    any stack range starting at or above `0x419000`. -/
theorem ChatPersistent.apartFromStatic {l entry m} (p : ChatPersistent l entry m)
    {a : Ptr} {n : Nat} {w : Range} (ha : a.toNat + n ≤ 0x419000)
    (hw : 0x419000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ Memory.userLimit) :
    Apart m a n w.1 w.2 :=
  p.window.injective.apart (Nat.le_trans ha (by decide)) hw.2 (.inl (by change a.toNat + n ≤ w.1.toNat; omega))

/-- Every list of stack ranges at or above `0x419000` satisfies `StackApart m [] W`. -/
theorem ChatPersistent.stackApart {l entry m} (p : ChatPersistent l entry m) {W : List Range}
    (hW : ∀ w ∈ W, 0x419000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ Memory.userLimit) :
    StackApart m [] W := by
  have gwAll : ∀ r ∈ Refill.globalWords, r.1.toNat + r.2 / 8 ≤ 0x419000 := by decide +kernel
  refine ⟨fun r hr w hw => p.apartFromStatic (gwAll r hr) (hW w hw), ?_⟩
  intro q hq w hw
  rcases hq with rfl | rfl | rfl | ⟨_, hf, _⟩
  · exact p.apartFromStatic (by decide) (hW w hw)
  · exact p.apartFromStatic (by decide) (hW w hw)
  · exact p.apartFromStatic (by decide) (hW w hw)
  · exact (List.not_mem_nil hf).elim

/-- Any live unread byte inside `stdin`'s buffer lies below `0x419000`. -/
theorem ChatPersistent.stdinLiveByteBound {m : KernelData} (rep : FileRep m stdin .stdin)
    {i : Nat} (hi : (field m stdin 8 64).toNat + i < (field m stdin 16 64).toNat) :
    (field m stdin 8 64 + BitVec.ofNat 64 i).toNat + 1 ≤ 0x419000 := by
  rcases rep.readBounds with ⟨h0, h1⟩ | ⟨_, _, r3⟩
  · rw [h0, h1] at hi; simp at hi
  · have hTop : (Musl.Stdio.FileKind.buffer stdin .stdin).toNat + Musl.Stdio.FileKind.stdin.capacity ≤ 0x419000 := by
      unfold Musl.Stdio.FileKind.buffer Musl.Stdio.FileKind.capacity; decide
    have hEnd : (field m stdin 16 64).toNat ≤ 0x419000 := Nat.le_trans r3 hTop
    have aEq : (field m stdin 8 64 + BitVec.ofNat 64 i).toNat = (field m stdin 8 64).toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have h1 : i % 2^64 = i := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      exact Nat.mod_eq_of_lt (by omega)
    rw [aEq]; omega

/-- Transport `ChatPersistent` across a task-phase change (`PhaseChanged`). -/
theorem ChatPersistent.afterPhaseChanged {l entry m k} (p : ChatPersistent l entry m)
    (phase : PhaseChanged m k l.tid) (cur : m.current = some l.tid) :
    ChatPersistent l entry k := by
  have hmem := phase.memory cur
  have hQuiet := phase.currentQuiet p.sys.ready.quiet
  have hPlain := phase.noKvm p.sys.ready.kvm
  have modelFd' : DescriptorIs k 3 (.file l.ports.model) := descriptorIs_afterPhase p.modelFd phase cur
  have proc' : Llama2c.BuildTokenizer.FaultProcess k l.tid := p.process.phase phase
  have procAt' : k.currentProcess? = entry.external.currentProcess? :=
    (currentProcess_afterPhase phase cur).trans p.processAtEntry
  obtain ⟨ep, htim⟩ := p.timers
  have tim' : Output.VisitTimers ep k := htim.afterPhase phase cur
  obtain ⟨task, ph, hfound, _, _, hEq⟩ := phase
  subst hEq
  have sp : (m.setTask l.tid { task with phase := ph }).currentSpace? = m.currentSpace? := hmem.1
  have fs : (m.setTask l.tid { task with phase := ph }).fileSystem = m.fileSystem := rfl
  have view : Memory.space (m.setTask l.tid { task with phase := ph }) = Memory.space m := by
    simp [Memory.space, sp]
  have sys' : HeapSys (m.setTask l.tid { task with phase := ph }) := by
    refine ⟨⟨hQuiet, hPlain,
      fun t a hit => p.sys.ready.noHandler t a (by
        obtain ⟨task', proc', sig, ht', hp', hh'⟩ := hit
        by_cases he : t = l.tid
        · subst he
          rw [task?_setTask, ite_eq_left rfl] at ht'
          obtain rfl := Option.some.inj ht'
          exact ⟨task, proc', sig, hfound, hp', hh'⟩
        · rw [task?_setTask, ite_eq_right (Ne.symm he)] at ht'
          exact ⟨task', proc', sig, ht', hp', hh'⟩)⟩,
      by rw [sp]; exact p.sys.space,
      ⟨fun pg hpg => p.sys.allocated.files pg hpg,
       fun x pg off hl => by rw [view] at hl; exact p.sys.allocated.mapped x pg off hl⟩,
      fun x mp pg hm hw hb => by rw [view] at hm; exact p.sys.files x mp pg hm hw hb,
      ?_⟩
    have procEq : (m.setTask l.tid { task with phase := ph }).currentProcess? = m.currentProcess? := by
      simp [KernelData.currentProcess?, KernelData.currentTask?, cur, task?_setTask, hfound, KernelData.process?]
      rfl
    rw [procEq]; exact p.sys.process
  have bytesOut : ∀ x, x.toNat < Memory.userLimit →
      (∀ w ∈ ([] : List Range), Apart m x 1 w.1 w.2) →
      memByte (m.setTask l.tid { task with phase := ph }) x = memByte m x := by
    intro x hx _
    rw [memByte_kernel _ _ hx, memByte_kernel _ _ hx, view]; rfl
  have memLoadEq (a : Ptr) (bits : Nat) (low : a.toNat + bits / 8 ≤ Memory.userLimit) :
      memLoad (m.setTask l.tid { task with phase := ph }) a bits = memLoad m a bits := by
    apply memLoad_eq_of_bytes
    intro i hi
    have hx : (a + BitVec.ofNat 64 i).toNat < Memory.userLimit := by
      rw [toNat_add_ofNat low hi]; omega
    exact bytesOut _ hx (by simp)
  have stdinEof' : (field (m.setTask l.tid { task with phase := ph }) stdin 0 32 &&& 16) ≠ 0 →
      Spec.Llama2c.pipeBytes { l.initial with external := m.setTask l.tid { task with phase := ph } } l.ports.source = [] ∧
      field (m.setTask l.tid { task with phase := ph }) stdin 8 64 =
      field (m.setTask l.tid { task with phase := ph }) stdin 16 64 := by
    change (memLoad (m.setTask l.tid { task with phase := ph }) (stdin + 0) 32 &&& 16) ≠ 0 → _ ∧
      memLoad (m.setTask l.tid { task with phase := ph }) (stdin + 8) 64 =
      memLoad (m.setTask l.tid { task with phase := ph }) (stdin + 16) 64
    rw [memLoadEq _ _ (by decide), memLoadEq _ _ (by decide), memLoadEq _ _ (by decide)]
    exact p.stdinEof
  have sentRd : Readable m (Alloc.sp (chatCaller entry) + 1167) 1 := by
    rw [mainBase_usrSent_eq entry]; exact p.window.readAt (by decide) (by decide)
  have sent' : memLoad (m.setTask l.tid { task with phase := ph }) (Alloc.sp (chatCaller entry) + 1167) 8 = 0 :=
    (memLoadEq _ _ sentRd.1).trans p.userSentinel
  exact p.afterSameSpace sp fs sys' modelFd' stdinEof' ⟨ep, tim'⟩ sent' proc' procAt' (by simp) bytesOut

private theorem sub_sub_ofNat_eq (x : BitVec 64) (a b : Nat) :
    (x - BitVec.ofNat 64 a) - BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a + b) := by
  rw [BitVec.ofNat_add]; bv_omega

/-- Every range in `WriteRequest.preciseWrites c` for a `stdout` writer call
    sitting below `Alloc.sp` is a `ChatLocalWrite` disjoint from `stdin` and
    `userSentinel`. -/
theorem ChatPersistent.preciseWrites_facts {l entry} {c : Call} (p : ChatPersistent l entry c.mem)
    (hFile : word c.args 7 = stdout) (hFs : word c.args 53 = 0x418078)
    {d : Nat} (hd1 : 3352 ≤ d) (hd2 : d + 144 ≤ 32712)
    (hRsp : c.rsp = (mainBase entry + 968) - BitVec.ofNat 64 d) :
    ∀ w ∈ WriteRequest.preciseWrites c,
      ChatLocalWrite entry w ∧
        NumDisjoint (stdin, Musl.Stdio.fileBytes) w ∧
        NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) w := by
  have sentNat : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
    rw [mainBase_usrSent_eq entry]; exact p.window.at_ (by decide : 2185 ≤ 32712)
  have hLow := p.window.low
  have hSb := p.layout.stackBase
  have spillFacts (i : WriteRequest.Slot) (hi : 1 ≤ i.val) :
      ChatLocalWrite entry (StackWords.slot c i, 8) ∧
        NumDisjoint (stdin, Musl.Stdio.fileBytes) (StackWords.slot c i, 8) ∧
        NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) (StackWords.slot c i, 8) ∧
        (0x419000 ≤ (StackWords.slot c i).toNat ∧ (StackWords.slot c i).toNat + 8 ≤ Memory.userLimit) := by
    have eq : StackWords.slot c i = (mainBase entry + 968) - BitVec.ofNat 64 (d + 8 * i.val) := by
      unfold StackWords.slot; rw [hRsp, sub_sub_ofNat_eq]
    have ilt := i.isLt
    exact p.belowChatSp_facts (k := d + 8 * i.val) (by omega) (by omega) (by dsimp only; omega) eq
  have errnoEq : Musl.errnoSlot (WriteRequest.prepared c) (word c.args 53) = 0x4180ac := by
    have prepFr : KeptBytes c.mem (WriteRequest.prepared c) (StackWords.ranges c (WriteRequest.spills c)) :=
      WriteRequest.frame c
    have hTp : (0x418078 : BitVec 64).toNat + 8 ≤ 0x419000 := by decide
    have selfEq : memLoad (WriteRequest.prepared c) 0x418078 64 = 0x418078 := by
      have eqL : memLoad (WriteRequest.prepared c) 0x418078 64 = memLoad c.mem 0x418078 64 := by
        apply prepFr.load_disj p.window.injective (by decide)
        intro u hu
        unfold WriteRequest.spills WriteRequest.saved WriteRequest.vectors StackWords.ranges at hu
        simp only [List.mem_map, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
        obtain ⟨⟨i, _⟩, hi, rfl⟩ := hu
        have hb : 1 ≤ i.val := by
          rcases hi with (h | h | h | h | h | h) | (h | h | h | h | h) <;> cases h <;> decide
        have sf := (spillFacts i hb).2.2.2
        exact ⟨sf.2, .inl (by change (0x418078 : BitVec 64).toNat + 8 ≤ (StackWords.slot c i).toNat; omega)⟩
      exact eqL.trans p.errno.2.1
    unfold Musl.errnoSlot
    rw [hFs, selfEq]; decide
  intro w hw
  rcases List.mem_append.mp hw with h1 | hFileW
  · rcases List.mem_append.mp h1 with hSpill | hErr
    · unfold WriteRequest.spills WriteRequest.saved WriteRequest.vectors StackWords.ranges at hSpill
      simp only [List.mem_map, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hSpill
      obtain ⟨⟨i, _⟩, hi, rfl⟩ := hSpill
      have hb : 1 ≤ i.val := by
        rcases hi with (h | h | h | h | h | h) | (h | h | h | h | h) <;> cases h <;> decide
      have sf := spillFacts i hb
      exact ⟨sf.1, sf.2.1, sf.2.2.1⟩
    · unfold WriteRequest.errnoRanges at hErr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hErr
      rcases hErr with rfl | rfl | rfl | rfl
      · have eq : WriteRequest.linkSlot c = (mainBase entry + 968) - BitVec.ofNat 64 (d + 112) := by
          unfold WriteRequest.linkSlot; rw [hRsp]; generalize mainBase entry + 968 = x
          rw [BitVec.ofNat_add]; bv_omega
        have sf := p.belowChatSp_facts (w := (WriteRequest.linkSlot c, 8)) (k := d + 112) (by omega) (by omega) (by dsimp only; omega) eq
        exact ⟨sf.1, sf.2.1, sf.2.2.1⟩
      · have eq : WriteRequest.linkSlot c - 16 = (mainBase entry + 968) - BitVec.ofNat 64 (d + 128) := by
          unfold WriteRequest.linkSlot; rw [hRsp]; generalize mainBase entry + 968 = x
          rw [BitVec.ofNat_add]; bv_omega
        have sf := p.belowChatSp_facts (w := (WriteRequest.linkSlot c - 16, 8)) (k := d + 128) (by omega) (by omega) (by dsimp only; omega) eq
        exact ⟨sf.1, sf.2.1, sf.2.2.1⟩
      · have eq : WriteRequest.linkSlot c - 32 = (mainBase entry + 968) - BitVec.ofNat 64 (d + 144) := by
          unfold WriteRequest.linkSlot; rw [hRsp]; generalize mainBase entry + 968 = x
          rw [BitVec.ofNat_add]; bv_omega
        have sf := p.belowChatSp_facts (w := (WriteRequest.linkSlot c - 32, 8)) (k := d + 144) (by omega) (by omega) (by dsimp only; omega) eq
        exact ⟨sf.1, sf.2.1, sf.2.2.1⟩
      · rw [errnoEq]
        have hErrB : (0x4180ac : BitVec 64).toNat + 4 ≤ 0x419000 := by decide
        refine ⟨.inr (.inr (.inr (.inr (.inr (.inr (by unfold Within; decide)))))),
          by unfold NumDisjoint; decide,
          .inr (by dsimp only; rw [sentNat]; omega)⟩
  · unfold WriteRequest.fileWrites WriteRequest.file at hFileW
    rw [hFile] at hFileW
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hFileW
    have hOut0 : stdout.toNat + 4 ≤ 0x419000 := by decide
    have hOut56 : (stdout + 56).toNat + 8 ≤ 0x419000 := by decide
    have hOut32 : (stdout + 32).toNat + 16 ≤ 0x419000 := by decide
    rcases hFileW with rfl | rfl | rfl
    all_goals
      refine ⟨.inr (.inr (.inl (by unfold Within; decide))),
        by unfold NumDisjoint; decide,
        .inr (by dsimp only; rw [sentNat]; omega)⟩

/-- Specialized `afterPipeWrite` when `c` sits below `Alloc.sp` and
    writes `stdout` with `fs = 0x418078`. -/
theorem ChatPersistent.afterPipeWrite_below {l entry c sp o rs}
    (p : ChatPersistent l entry c.mem)
    (hFile : word c.args 7 = stdout) (hFs : word c.args 53 = 0x418078)
    {d : Nat} (hd1 : 3352 ≤ d) (hd2 : d + 144 ≤ 32712)
    (hRsp : c.rsp = (mainBase entry + 968) - BitVec.ofNat 64 d)
    (hPost : PipeWrite.pipeWriteSpec.post ⟨c, 1, l.ports.sink, sp, l.tid⟩ o rs)
    (hScratch : WriteRequest.Scratch c) :
    ChatPersistent l entry o.store :=
  have pf := p.preciseWrites_facts hFile hFs hd1 hd2 hRsp
  p.afterPipeWrite hPost hScratch
    (fun w hw => (pf w hw).1) (fun w hw => (pf w hw).2.1) (fun w hw => (pf w hw).2.2)

/-- Transport `ChatPersistent` across `FirstProbe.spec.post` (`__stdout_write`). -/
theorem ChatPersistent.afterFirstProbe {entry} {a : ProvableZdr.Llama2c.ChatLoop.Output.FirstProbe.Context} {o rs}
    (p : ChatPersistent a.launch entry a.caller.mem)
    (hFile : word a.caller.args 7 = stdout)
    (hFs : word a.caller.args 53 = 0x418078)
    {d : Nat} (hd1 : 3352 ≤ d) (hd2 : d + 176 ≤ 32712)
    (hRsp : a.caller.rsp = (mainBase entry + 968) - BitVec.ofNat 64 d)
    (hPost : ProvableZdr.Llama2c.ChatLoop.Output.FirstProbe.spec.post a o rs)
    (hInnerScratch : ∀ before m, ProvableZdr.Llama2c.ChatLoop.Output.FirstProbe.Probed a before m →
      ∀ inner, StdoutWrite.Child a.caller LinuxUser.Syscalls.Errno.ENOTTY.result m inner →
        WriteRequest.Scratch inner) :
    ChatPersistent a.launch entry o.store := by
  obtain ⟨_, _, before, m, inner, mid, tail, kernel, _, _, io, child, wPost, _, lastExp, _, _⟩ := hPost
  have sentNat : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
    rw [mainBase_usrSent_eq entry]; exact p.window.at_ (by decide : 2185 ≤ 32712)
  have hLow := p.window.low
  have hSb := p.layout.stackBase
  have hOut72 : (stdout + 72).toNat + 8 ≤ 0x419000 := by decide
  have hOut144 : (stdout + 144).toNat + 4 ≤ 0x419000 := by decide
  -- 1. `a.caller.mem` → `installed a.caller`
  have pInst : ChatPersistent a.launch entry (StdoutWrite.installed a.caller) := by
    apply p.afterLocalWrites (StdoutWrite.installedFrame a.caller)
    · intro w hw; obtain rfl := List.mem_singleton.mp hw; rw [hFile]
      exact .inr (.inr (.inl (by unfold Within; decide)))
    · intro w hw; obtain rfl := List.mem_singleton.mp hw; rw [hFile]; unfold NumDisjoint; decide
    · intro w hw; obtain rfl := List.mem_singleton.mp hw; rw [hFile]
      exact .inr (by dsimp only; rw [sentNat]; omega)
  -- 2. `installed a.caller` → `prior` → `before.external` → `m`
  obtain ⟨prior, hExp1, hPh1⟩ := io.entered
  have pPrior : ChatPersistent a.launch entry prior := pInst.afterTimers hExp1
  have curPrior : prior.current = some a.launch.tid := hPh1.current.symm.trans io.current
  have pBefore : ChatPersistent a.launch entry before.external := pPrior.afterPhaseChanged hPh1 curPrior
  have pM : ChatPersistent a.launch entry m := pBefore.afterPhaseChanged io.resumed io.current
  -- 3. `m` → `inner.mem` via `StdoutWrite.childFrame`
  have spillEq : a.caller.rsp - 32 = (mainBase entry + 968) - BitVec.ofNat 64 (d + 32) := by
    change a.caller.rsp - BitVec.ofNat 64 32 = _
    rw [hRsp, sub_sub_ofNat_eq]
  have spF := pM.belowChatSp_facts (w := (a.caller.rsp - 32, 8)) (k := d + 32)
    (by omega) (by omega) (by dsimp only; omega) spillEq
  have pInner : ChatPersistent a.launch entry inner.mem := by
    rw [child.memory]
    apply pM.afterLocalWrites (StdoutWrite.childFrame a.caller LinuxUser.Syscalls.Errno.ENOTTY.result m)
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · rw [hFile]; exact .inr (.inr (.inl (by unfold Within; decide)))
      · exact spF.1
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · rw [hFile]; unfold NumDisjoint; decide
      · exact spF.2.1
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · rw [hFile]; exact .inr (by dsimp only; rw [sentNat]; omega)
      · exact spF.2.2.1
  -- 4. `inner.mem` → `mid.store` → `o.store`
  have innerFs : word inner.args 53 = 0x418078 := by
    have hEq := congrArg Prod.fst child.abi.2.2.2.2.2.2
    simpa [word, savedControls] using hEq.trans hFs
  have pMid : ChatPersistent a.launch entry mid.store :=
    pInner.afterPipeWrite_below (child.file.trans hFile) innerFs
      (d := d + 32) (by omega) (by omega) (child.stack.trans spillEq) wPost
      (hInnerScratch before m io inner child)
  exact pMid.afterTimers lastExp

/-- Build `Guide.ReadLoopLayout` directly from `ChatPersistent` and `PipeStdioInv`
    whenever `word v 4 = Alloc.sp (chatCaller entry)`. -/
theorem ChatPersistent.readLoopLayout {l entry owns site v m}
    (p : ChatPersistent l entry m)
    (stdio : PipeStdioInv l owns [] { l.initial with external := m })
    (hSp : word v 4 = Alloc.sp (chatCaller entry)) :
    Guide.ReadLoopLayout l owns site v m := by
  have hLow := p.window.low
  have hHi := p.window.high
  have hSb := p.layout.stackBase
  have spEq : word v 4 = (mainBase entry + 968) - BitVec.ofNat 64 3352 :=
    hSp.trans (chatCaller_sp_eq entry)
  have slotEq : word v 4 - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
    rw [spEq]; generalize mainBase entry + 968 = x; bv_omega
  have userEq : word v 4 + 16 = (mainBase entry + 968) - BitVec.ofNat 64 3336 := by
    rw [spEq]; generalize mainBase entry + 968 = x; bv_omega
  have rwBound : ∀ w ∈ Guide.readWrites site v, 0x419000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ Memory.userLimit := by
    intro w hw
    unfold Guide.readWrites at hw
    have slotB : 0x419000 ≤ (word v 4 - 8).toNat ∧ (word v 4 - 8).toNat + 8 ≤ Memory.userLimit := by
      rw [slotEq, p.window.at_ (by decide : 3360 ≤ 32712)]; omega
    have userB : 0x419000 ≤ (word v 4 + 16).toNat ∧ (word v 4 + 16).toNat + 8 ≤ Memory.userLimit := by
      rw [userEq, p.window.at_ (by decide : 3336 ≤ 32712)]; omega
    cases site with
    | system => simp only [show Guide.Site.system ≠ Guide.Site.first by decide, ↓reduceIte, List.nil_append, List.mem_singleton] at hw; subst hw; exact slotB
    | first => simp only [↓reduceIte, List.mem_append, List.mem_singleton] at hw; rcases hw with rfl | rfl; exact userB; exact slotB
    | again => simp only [show Guide.Site.again ≠ Guide.Site.first by decide, ↓reduceIte, List.nil_append, List.mem_singleton] at hw; subst hw; exact slotB
  refine ⟨stdio, by rw [slotEq]; exact p.regionAt (off := 3360) (len := 8) (by decide) (by decide),
    by rw [userEq]; exact p.regionAt (off := 3336) (len := 8) (by decide) (by decide),
    p.stackApart rwBound,
    fun i hi w hw => p.apartFromStatic (stdinLiveByteBound stdio.staticIn hi) (rwBound w hw), ?_⟩
  intro c args
  have rf := Guide.readFrame site v m
  have view : Memory.space c.mem = Memory.space m := args.mem ▸ rf.space
  have winC := p.window.of_space view
  have scratchEq : FgetsSticky.scratch c = (mainBase entry + 968) - BitVec.ofNat 64 3480 := by
    unfold FgetsSticky.scratch
    rw [args.rsp, slotEq]; generalize mainBase entry + 968 = x; bv_omega
  have scratchB : 0x419000 ≤ (FgetsSticky.scratch c).toNat ∧
      (FgetsSticky.scratch c).toNat + 128 ≤ Memory.userLimit := by
    rw [scratchEq, winC.at_ (by decide : 3480 ≤ 32712)]; omega
  have inC : FileRep c.mem stdin .stdin :=
    (args.mem ▸ Prompt.stackWindow stdio rf (p.stackApart rwBound)
      (fun i hi w hw => p.apartFromStatic (stdinLiveByteBound stdio.staticIn hi) (rwBound w hw))).staticIn
  have hSt : stdin.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
  refine ⟨winC.injective,
    by unfold FgetsSticky.Room; rw [scratchEq]
       exact ⟨winC.readAt (by decide) (by decide), winC.writeAt (by decide) (by decide),
         fun x y _ _ => winC.injective x y trivial trivial⟩,
    winC.injective.apart (by decide) scratchB.2 (.inl (by dsimp only; omega)),
    fun i hi => winC.injective.apart (Nat.le_trans (stdinLiveByteBound inC hi) (by decide)) scratchB.2
      (.inl (by dsimp only; have := stdinLiveByteBound inC hi; omega))⟩

end ProvableZdr.Llama2c.ChatLoop
