import LinuxUserProofs.VM.StoreFaultSite
import ProvableZdr.Llama2c.BuildTokenizer.EncodeFault
import ProvableZdr.Llama2c.BuildTokenizer.FaultProcess
import ProvableZdr.Llama2c.BuildTokenizer.ZeroMapping
import X86Proofs.Program.ImageSections

namespace ProvableZdr.Llama2c.Compute.Quantize

open X86 X86.Runtime X86.Helpers X86.Machine X86.UserProcess
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.Platform LinuxUserProofs.VM

/-- `F3 42 0F 11 0C 08` (`movss [rax + r9], xmm1`) at `quantize` b6 index 4 (`0x401950`). -/
def movssSibRaxR9 (rax r9 : BitVec 64) : StoreForm :=
  .ofDecode [0xf3, 0x42, 0x0f, 0x11, 0x0c, 0x08] (by decide) (by decide +kernel)
    32 (by decide) (rax + r9) false
    (fun K th => Thread.RegWordIs K th 0 rax ∧ Thread.RegWordIs K th 9 r9) (by
    intro K th facts tsc pf s regs _ mid plain code low e u write
    letI := Profile.bindings tsc
    letI := Attempt.translation pf
    letI := Attempt.delivery
    letI := memoryModel tsc pf
    letI := dataModel tsc pf
    have h : ReadyToStep s := mid.ready (plain (by decide +kernel))
    let am : AddrMode := .sib 0 (some 9) 0 .none
    let pre : List UInt8 := [0xf3, 0x42]
    let ctx := scanContext s.DS (PrefixSegments.ofState s) pre
    let a := afterFetches (beforeFetch s) 7
    have hctx : AddrContext ctx am := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hc : BytesAt s s.RIP (pre ++ 0x0f :: 0x11 :: am.modrm 1 :: am.tail) := by
      rw [show pre ++ 0x0f :: 0x11 :: am.modrm 1 :: am.tail =
        [0xf3, 0x42, 0x0f, 0x11, 0x0c, 0x08] by decide +kernel]
      exact code.bytesAt
    have lim : s.RIP.toNat + (pre ++ 0x0f :: 0x11 :: am.modrm 1 :: am.tail).length ≤
        memoryLimit KernelData := low
    have decoded := decodeLegacy1_run_of_11_f3_memory s h (LinuxUserProofs.profile_sse tsc s)
      _ 3 (am.modrm 1) (by decide +kernel) hc lim rfl rfl (by decide) ctx rfl rfl
    simp only [AddrMode.modrmMod_modrm, AddrMode.modrmReg_modrm, AddrMode.modrmRm_modrm] at decoded
    have hea := memAlu_ea_seg_data s h [0xf3, 0x42, 0x0f] 0x11 1 am (by decide +kernel) []
      ctx hctx.toSeg (by exact hc) (by exact lim) (by decide)
    have base : AddrMode.reg64 0 s = rax := facts.1.gpr (b := 0) (r := 0) regs
    have idx : AddrMode.reg64 9 s = r9 := facts.2.gpr (b := 1) (r := 1) regs
    have addr : am.offset (beforeFetch s) = rax + r9 := by
      change AddrMode.reg64 0 s + (AddrMode.reg64 9 s <<< (0 : Nat)) + 0 = _
      rw [base, idx]
      bv_omega
    have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s) (BitVec.add s.RIP 6#64)
    change _ = Except.ok (am.offset (beforeFetch s)) at hrip
    have resolved := hrip.trans (congrArg Except.ok addr)
    have seg := SegAccess.eff_ready h hctx.toSeg.seg am.isStack (rax + r9)
    rw [segAddr_of_not hctx.seg] at seg
    have mode : In64BitMode a := in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
    have hsse : Prelude.SupportedSSE Bindings.processor a :=
      SupportedSSE.of_sameControls (s := s) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (LinuxUserProofs.ReadyToStepAt.sse (tsc := tsc) (pageFaultPresent := pf) h)
    have form : (X86.Instructions.MOVSS_MEMss_XMMss_1 (BitVec.add s.RIP 5#64)
          ctx am.mod 1 am.rm).run (afterFetches (beforeFetch s) 6) = (.error e, u) := by
      unfold X86.Instructions.MOVSS_MEMss_XMMss_1
      refine (specM_bind_run _ _ hea).trans ?_
      refine (specM_bind_run _ _ (readXMM128_run a _ mode)).trans ?_
      refine (specM_bind_run _ _ (s := a) (value := rax + r9)
        (by rw [show ctx.address_size = 64 from rfl]; erw [resolved]; rfl)).trans ?_
      spec_run [
        X86.CR4.OSFXSR => cr4OSFXSR_run hsse,
        X86.CR0.EM => cr0EM_run hsse,
        X86.CR0.TS => cr0TS_run hsse,
        liftM => liftM_run_of_ok (movs_store_operation 32 (by decide) _) _]
      exact write _ _ seg _
    rw [form] at decoded
    rw [fetchAndExecute_scan_legacy1 s h pre 0x11 _ (by simp [pre, ScanPrefix]; decide)
      (by decide) (by decide) hc lim]
    exact completeDecoded_run_error _ _ decoded)

/-- `88 14 18` (`mov [rax + rbx], dl`) at `quantize` b8 index 2 (`0x401987`). -/
def movSibByteRaxRbx (rax rbx : BitVec 64) : StoreForm :=
  .ofDecode [0x88, 0x14, 0x18] (by decide) (by decide +kernel) 8 (by decide) (rax + rbx) false
    (fun K th => Thread.RegWordIs K th 0 rax ∧ Thread.RegWordIs K th 3 rbx) (by
      apply StoreWriteDecode.movReg _ [] 0x88 (.sib 0 (some 3) 0 .none) 2
      · intro K th base s regs
        have hrax : AddrMode.reg64 0 s = rax := Thread.RegWordIs.gpr (b := 0) (r := 0) base.1 regs
        have hrbx : AddrMode.reg64 3 s = rbx := Thread.RegWordIs.gpr (b := 0) (r := 3) base.2 regs
        change AddrMode.reg64 0 s + (AddrMode.reg64 3 s <<< (0 : Nat)) + 0 = _
        rw [hrax, hrbx]
        bv_omega
      · decide +kernel
      · simp [ScanPrefix]
      · decide
      · decide +kernel
      · rfl
      · intro s; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · intro s; exact ⟨rfl, rfl, rfl, Or.inr ⟨rfl, rfl, Or.inr (show (2 : Nat) < 4 by decide)⟩⟩)

/-- The two null-destination first-write fault sites in `quantize`:
    - `scale`: b6 index 4 (`0x401950`, `movss [rax + r9], xmm1`, `qx->s = 0`, group 0 `r9 = 0`);
    - `byte`: b8 index 2 (`0x401987`, `mov [rax + rbx], dl`, `qx->q = 0`, group 0 iter 0 `rbx = 0`). -/
inductive NullStore where
  | scale
  | byte
  deriving DecidableEq, Repr

namespace NullStore

def pc : NullStore → BitVec 64
  | .scale => 0x401950
  | .byte => 0x401987

def indexReg : NullStore → Nat
  | .scale => 9
  | .byte => 3

def form : NullStore → StoreForm
  | .scale => movssSibRaxR9 0 0
  | .byte => movSibByteRaxRbx 0 0

theorem linked (site : NullStore) : ∀ y ∈ codeRange site.pc site.form.bytes, y ∈ Img.image.code := by
  apply codeRange_sub_section (s := Img.load1Section) (sections := Img.sections)
    (by exact List.mem_cons_self) (site.pc.toNat - 0x401000) site.form.bytes.length
  all_goals
    cases site <;>
    simp only [pc, form, movssSibRaxR9, movSibByteRaxRbx, StoreForm.ofDecode] <;>
    decide +kernel

private theorem pageIndex (site : NullStore) : site.form.addr.toNat / BackingStore.pageSize = 0 := by
  cases site <;> simp only [form, movssSibRaxR9, movSibByteRaxRbx, StoreForm.ofDecode] <;> rfl

/-- Non-growing low mappings rule out stack-growth repair at address 0. -/
theorem refused (site : NullStore) {m : KernelData} {tid task}
    (cur : m.current = some tid) (found : m.task? tid = some task)
    (low : Llama2c.BuildTokenizer.VectorNull.LowPages (Memory.space m)) (inputs : StepInputs) :
    StoreGrowthRefused m task site.form.addr inputs := by
  right
  intro start count perm kind grew
  unfold StackGrowth.outcome at grew
  cases sel : m.space? task.space with
  | none => simp [sel] at grew
  | some sp =>
    have eq : Memory.space m = sp := by
      simp [Memory.space, KernelData.currentSpace?, KernelData.currentTask?, cur, found, sel]
    rw [eq] at low
    simp only [sel, site.pageIndex] at grew
    split at grew <;> try contradiction
    cases next : sp.mappings.getEntryGT? 0 with
    | none => simp [next] at grew
    | some pair =>
      obtain ⟨f, mp⟩ := pair
      simp [next, low.first next] at grew

theorem faultSite (site : NullStore) {tid task} {u : Thread KernelData}
    (atPc : Thread.pc Img.image u = some site.pc)
    (base : Llama2c.BuildTokenizer.Represented.WordAt u 0 0)
    (idx : Llama2c.BuildTokenizer.Represented.WordAt u site.indexReg 0)
    (cur : u.cursor.store.current = some tid) (found : u.cursor.store.task? tid = some task)
    (stuck : u.step Img.image = .stuck) (zero : (Memory.space u.cursor.store).mappingAt? 0 = none) :
    StoreFaultSite Img.instrs.knows Img.image tid u site.pc site.form task := by
  have op : site.form.facts Img.instrs.knows u := by
    cases site <;> exact ⟨base, idx⟩
  refine ⟨atPc, site.linked, op, found, stuck, ?_, ?_, ?_⟩
  · cases site <;> simp only [form, movssSibRaxR9, movSibByteRaxRbx, StoreForm.ofDecode] <;> decide
  · cases site <;> simp only [form, movssSibRaxR9, movSibByteRaxRbx, StoreForm.ofDecode] <;> decide
  · cases sel : u.cursor.store.space? task.space with
    | none => simp [KernelData.mappingAt?, sel]
    | some sp =>
      have eq : Memory.space u.cursor.store = sp := by
        simp [Memory.space, KernelData.currentSpace?, KernelData.currentTask?, cur, found, sel]
      rw [eq] at zero
      simpa [KernelData.mappingAt?, sel, AddressSpace.mappingAt?, site.pageIndex] using zero

/-- Represented fatal-store certificate at a `quantize` null-buffer store site. -/
def certificate (site : NullStore) {tid task proc} {u : Thread KernelData}
    (atSite : Llama2c.BuildTokenizer.Encode.FaultAt site.pc 0 u)
    (idx : Llama2c.BuildTokenizer.Represented.WordAt u site.indexReg 0)
    (cur : u.cursor.store.current = some tid) (alone : StagedKillAlone u.cursor.store tid task proc)
    (exit : proc.groupExit = none) (fatal : Engine.forcedHandler proc task Signal.SIGSEGV = none)
    (low : Llama2c.BuildTokenizer.VectorNull.LowPages (Memory.space u.cursor.store)) :
    StoreFaultThread Img.instrs.knows Img.image tid u :=
  ⟨site.pc, site.form, task, proc,
    site.faultSite atSite.pcAt atSite.base idx cur alone.found atSite.stuck atSite.page,
    alone, exit, fatal, site.refused cur alone.found low⟩

theorem thread (site : NullStore) {tid} {u : Thread KernelData}
    (atSite : Llama2c.BuildTokenizer.Encode.FaultAt site.pc 0 u)
    (idx : Llama2c.BuildTokenizer.Represented.WordAt u site.indexReg 0)
    (cur : u.cursor.store.current = some tid)
    (process : Llama2c.BuildTokenizer.FaultProcess u.cursor.store tid)
    (low : Llama2c.BuildTokenizer.VectorNull.LowPages (Memory.space u.cursor.store)) :
    Nonempty (StoreFaultThread Img.instrs.knows Img.image tid u) := by
  obtain ⟨task, proc, alone, exit, fatal, _⟩ := process
  exact ⟨site.certificate atSite idx cur alone exit fatal low⟩

end NullStore
end ProvableZdr.Llama2c.Compute.Quantize
