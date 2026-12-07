import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.Writable
import ProvableZdr.Gate.Contracts.Cleanup.ImageScrub
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.LoadRows
import ProvableZdr.Gate.Census.Rows.F400014
import ProvableZdr.Gate.Census.Rows.F400047
import ProvableZdr.Gate.Census.Rows.F400083
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.R400014
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.R400047
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.R400083
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400014
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400047
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400083
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainRows
import ProvableZdr.Gate.Census.Rows.F4066d0
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.R4066d0
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4066d0
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.MemcpySource
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.MemsetSource
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.DecodedProvenance

/-! # REP string operations, and the active STOS progress

The 11 REP STOS/MOVS sites, and `StosProgress` at the STOS PCs. One statement per function of `Guard.repResidue`; the module owns nothing else.

* REP STOS (`0x40003b`, `0x40005a`, `0x40006d`, `0x400080`, `0x4000a7`, memset `0x406704`,
  `0x406709`, `0x40670f`): DF is clear (`Coverage.Pid1Ctx.df`); with RCX nonzero the element at RDI
  is in the site's pointer-store object (`Census.Prov.pointerStore_of_table`), every alternative of
  which lies in the gate BSS or in one crypto arena (`objWithin`), all writable.
* REP MOVS (memcpy `0x406807`, `0x406813`, `0x40681c`): the destination is the same; the source
  window is the memcpy walk (`Guard.MemcpySource`, `memcpyGuard_*`), whose input
  `decoded_slice` (the CBOR byte string at the memcpy call `0x40309a`) is
  `DecProv.memcpySource`. -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86Proofs.Lift X86.UserProcess Census CallSetup

/-! ## The REP STOS guard -/

/-- One step of `rep stos` of `n` bits (`len` bytes): RCX zero, or DF clear and RDI writable. -/
theorem repStos_guard {n L len : Nat} (hn : n / 8 = len) {p : BitVec 64} {st : KernelState}
    (hrip : st.RIP = p)
    (ok : rcx.read st ≠ 0 → (X86Proofs.Lift.Reg.df.read st).get 1 = 0 ∧
      Writable Img.code st.external (rdi.read st) len) :
    X86Proofs.Lift.Guard Img.code (ForAllInputs (RepStosStepPre p len)) (repStosStepEffect n p L) st
      st.external := by
  by_cases hz : rcx.read st = 0
  · have he : repStosStepEffect n p L st =
        { rip := p + BitVec.ofNat 64 L, writes := [⟨rdi, rdi.read st⟩, ⟨rcx, rcx.read st⟩] } := by
      simp only [repStosStepEffect, hz, ↓reduceIte]
    have hmem : ∀ c ∈ (repStosStepEffect n p L st).components, c.isMem = false := by
      rw [he]; simp [Effect.components, Component.isMem, rdi, rcx]
    exact ⟨(forAllInputs_repStosStepPre hrip).2 (.inl hz), writesOk_noMem hmem⟩
  · obtain ⟨df, W⟩ := ok hz
    have he : repStosStepEffect n p L st = repStosIterEffect n p L st := by
      simp only [repStosStepEffect, hz, ↓reduceIte]
    have hc : (repStosStepEffect n p L st).components.filter Component.isMem =
        [.mem (rdi.read st) len] := by
      rw [he, repStosIterEffect_components, ← hn]; rfl
    exact ⟨(forAllInputs_repStosStepPre hrip).2 (.inr ⟨df, W.1, W.2.1⟩),
      (writesOk_store_iff hc).2 W.2.2⟩

/-! ## The REP sites of the census -/

/-- The site at `pc` is a REP store of `len`-byte elements whose objects lie in `[lo, hi)`. -/
def stosSite (lo hi len pc : Nat) : Bool :=
  match Census.Prov.pointerStoreAt pc with
  | some site => decide (site.kind = .rep len) &&
      site.alternatives.all (fun alt => objWithin lo hi alt.object)
  | none => false

theorem stosSite_spec {lo hi len pc : Nat} (ok : stosSite lo hi len pc = true) :
    ∃ site, Census.Prov.pointerStoreAt pc = some site ∧ site.kind = .rep len ∧
      site.alternatives.all (fun alt => objWithin lo hi alt.object) = true := by
  unfold stosSite at ok
  split at ok
  next site found =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ⟨site, found, ok.1, ok.2⟩
  next => contradiction

/-- The REP window `[RDI, RDI + len)` inside `[lo, hi)`. -/
theorem rep_window {s : KernelState} {len lo hi : Nat} (hlen : 0 < len) (hlo : len ≤ lo)
    (may : ∀ byte, (WriteCensus.WriteKind.rep len).MayWrite s byte → lo ≤ byte ∧ byte < hi)
    (nz : s.regValue .rcx ≠ 0) :
    lo ≤ (s.regValue .rdi).toNat ∧ (s.regValue .rdi).toNat + len ≤ hi :=
  window_of_bytes hlen hlo fun j hj => may _
    (⟨nz, j, hj, rfl⟩ : s.regValue .rcx ≠ 0 ∧ ∃ j' < len,
      (s.regValue .rdi + BitVec.ofNat 64 j).toNat = (s.regValue .rdi + BitVec.ofNat 64 j').toNat)

/-! ## The located REP STOS sites -/

namespace RunAfter

variable {h : List Edge} {s : KernelState} {w : Cursor} {i : StepInputs} {u : KernelState}

/-- DF is clear at every framed attempt state of the successor. -/
theorem direction (r : RunAfter h s w i u) {t : KernelState} (frame : Control.GuardFrame t u)
    (k : StepInputs) : (X86Proofs.Lift.Reg.df.read (attemptState t k.bits)).get 1 = 0 := by
  have df : u.RFLAGS.DF = 0 := r.target.pid1Ctx.df r.after
  have flags : t.RFLAGS = u.RFLAGS := congrArg (·.RFLAGS) frame.context
  rw [← dfBit_eq_get]
  change dfBit t.RFLAGS = 0
  rw [flags]
  exact df

end RunAfter

/-- The REP STOS at `p` whose pointer-store objects lie in `[lo, hi)`, writable there. -/
private theorem stosAt {h s w i u} (r : RunAfter h s w i u) {p : BitVec 64} (rip : u.RIP = p)
    {t : KernelState} (frame : Control.GuardFrame t u) (k : StepInputs) {n L len lo hi : Nat}
    (hn : n / 8 = len) (site : stosSite lo hi len p.toNat = true) (hlen : 0 < len) (hlo : len ≤ lo)
    (W : ∀ (a : BitVec 64) (m : Nat), lo ≤ a.toNat → a.toNat + m ≤ hi →
      Writable Img.code (attemptState t k.bits).external a m) :
    X86Proofs.Lift.Guard Img.code (ForAllInputs (RepStosStepPre p len)) (repStosStepEffect n p L)
      (attemptState t k.bits) (attemptState t k.bits).external := by
  obtain ⟨site, found, kind, inside⟩ := stosSite_spec site
  apply repStos_guard (st := attemptState t k.bits) hn (frame.rip.trans rip)
  intro nz
  have rcxEq : t.regValue .rcx = u.regValue .rcx := frame.regValue .rcx
  have rdiEq : t.regValue .rdi = u.regValue .rdi := frame.regValue .rdi
  change t.regValue .rcx ≠ 0 at nz
  rw [rcxEq] at nz
  obtain ⟨alt, mem, cov, _⟩ := Census.Prov.pointerStore_of_table r.table
    (show Census.Prov.pointerStoreAt u.RIP.toNat = some site by rw [rip]; exact found)
  have may := covers_within cov (List.all_eq_true.mp inside alt mem)
  rw [kind, LinuxUserProofs.VM.install_capture] at may
  obtain ⟨lo', hi'⟩ := rep_window hlen hlo may nz
  refine ⟨r.direction frame k, ?_⟩
  change Writable Img.code (attemptState t k.bits).external (t.regValue .rdi) len
  rw [rdiEq]
  exact W _ _ lo' hi'

/-- The REP STOS at `p` into the gate BSS. -/
private theorem stosBss {h s w i u} (r : RunAfter h s w i u) {p : BitVec 64} (rip : u.RIP = p)
    {t : KernelState} (frame : Control.GuardFrame t u) (k : StepInputs) {n L len : Nat}
    (hn : n / 8 = len) (site : stosSite 0x408000 0x554728 len p.toNat = true) (hlen : 0 < len)
    (hlo : len ≤ 0x408000) :
    X86Proofs.Lift.Guard Img.code (ForAllInputs (RepStosStepPre p len)) (repStosStepEffect n p L)
      (attemptState t k.bits) (attemptState t k.bits).external :=
  stosAt r rip frame k hn site hlen hlo fun a m lo hi => (r.facts frame k).write a m lo hi

/-- The REP STOS at `p` into one crypto arena. -/
private theorem stosArena {h s w i u} (r : RunAfter h s w i u) {p : BitVec 64} (rip : u.RIP = p)
    {t : KernelState} (frame : Control.GuardFrame t u) (k : StepInputs) {n L len base size : Nat}
    (hn : n / 8 = len) (arena : (base, size) ∈ arenas)
    (site : stosSite base (base + size) len p.toNat = true) (hlen : 0 < len) (hlo : len ≤ base) :
    X86Proofs.Lift.Guard Img.code (ForAllInputs (RepStosStepPre p len)) (repStosStepEffect n p L)
      (attemptState t k.bits) (attemptState t k.bits).external :=
  stosAt r rip frame k hn site hlen hlo fun _ _ lo hi => r.arenaWritable frame k arena lo hi

private theorem loc_40003b : Control.locate 0x40003b = some
    ⟨⟨Img.Fn.f_400014.fn, Img.place_f_400014⟩, 2, 10, Img.Fn.f_400014.b2 Img.place_f_400014⟩ := by
  kernel_rfl
private theorem loc_40005a : Control.locate 0x40005a = some
    ⟨⟨Img.Fn.f_400047.fn, Img.place_f_400047⟩, 1, 4, Img.Fn.f_400047.b1 Img.place_f_400047⟩ := by
  kernel_rfl
private theorem loc_40006d : Control.locate 0x40006d = some
    ⟨⟨Img.Fn.f_400047.fn, Img.place_f_400047⟩, 3, 8, Img.Fn.f_400047.b3 Img.place_f_400047⟩ := by
  kernel_rfl
private theorem loc_400080 : Control.locate 0x400080 = some
    ⟨⟨Img.Fn.f_400047.fn, Img.place_f_400047⟩, 5, 12, Img.Fn.f_400047.b5 Img.place_f_400047⟩ := by
  kernel_rfl
private theorem loc_4000a7 : Control.locate 0x4000a7 = some
    ⟨⟨Img.Fn.f_400083.fn, Img.place_f_400083⟩, 3, 7, Img.Fn.f_400083.b3 Img.place_f_400083⟩ := by
  kernel_rfl
private theorem loc_406704 : Control.locate 0x406704 = some
    ⟨⟨Img.Fn.f_4066d0.fn, Img.place_f_4066d0⟩, 1, 14, Img.Fn.f_4066d0.b1 Img.place_f_4066d0⟩ := by
  kernel_rfl
private theorem loc_406709 : Control.locate 0x406709 = some
    ⟨⟨Img.Fn.f_4066d0.fn, Img.place_f_4066d0⟩, 3, 16, Img.Fn.f_4066d0.b3 Img.place_f_4066d0⟩ := by
  kernel_rfl
private theorem loc_40670f : Control.locate 0x40670f = some
    ⟨⟨Img.Fn.f_4066d0.fn, Img.place_f_4066d0⟩, 5, 18, Img.Fn.f_4066d0.b5 Img.place_f_4066d0⟩ := by
  kernel_rfl

/-- The record wipe `rep stosq` of `[0x408000, 0x448000)`. -/
theorem guard_40003b : ResidueGuard 0x40003b :=
  residue_at (p := 0x40003b) rfl loc_40003b fun r rip t frame k => by
    residue_block Img.Fn.f_400014.b2
    exact stosBss r rip frame k rfl (by decide +kernel) (by decide) (by decide)

/-- The P-256 arena wipe. -/
theorem guard_40005a : ResidueGuard 0x40005a :=
  residue_at (p := 0x40005a) rfl loc_40005a fun r rip t frame k => by
    residue_block Img.Fn.f_400047.b1
    exact stosArena (base := 0x300000) (size := 0x11000) r rip frame k rfl (by decide)
      (by decide +kernel) (by decide) (by decide)

/-- The HKDF arena wipe. -/
theorem guard_40006d : ResidueGuard 0x40006d :=
  residue_at (p := 0x40006d) rfl loc_40006d fun r rip t frame k => by
    residue_block Img.Fn.f_400047.b3
    exact stosArena (base := 0x22000000) (size := 0x1000) r rip frame k rfl (by decide)
      (by decide +kernel) (by decide) (by decide)

/-- The AES-GCM arena wipe. -/
theorem guard_400080 : ResidueGuard 0x400080 :=
  residue_at (p := 0x400080) rfl loc_400080 fun r rip t frame k => by
    residue_block Img.Fn.f_400047.b5
    exact stosArena (base := 0x32000000) (size := 0x1000) r rip frame k rfl (by decide)
      (by decide +kernel) (by decide) (by decide)

/-- The terminal wipe of the gate BSS. -/
theorem guard_4000a7 : ResidueGuard 0x4000a7 :=
  residue_at (p := 0x4000a7) rfl loc_4000a7 fun r rip t frame k => by
    residue_block Img.Fn.f_400083.b3
    exact stosBss r rip frame k rfl (by decide +kernel) (by decide) (by decide)

/-- memset's unaligned head. -/
theorem guard_406704 : ResidueGuard 0x406704 :=
  residue_at (p := 0x406704) rfl loc_406704 fun r rip t frame k => by
    residue_block Img.Fn.f_4066d0.b1
    exact stosBss r rip frame k rfl (by decide +kernel) (by decide) (by decide)

/-- memset's quadword middle. -/
theorem guard_406709 : ResidueGuard 0x406709 :=
  residue_at (p := 0x406709) rfl loc_406709 fun r rip t frame k => by
    residue_block Img.Fn.f_4066d0.b3
    exact stosBss r rip frame k rfl (by decide +kernel) (by decide) (by decide)

/-- memset's byte tail. -/
theorem guard_40670f : ResidueGuard 0x40670f :=
  residue_at (p := 0x40670f) rfl loc_40670f fun r rip t frame k => by
    residue_block Img.Fn.f_4066d0.b5
    exact stosBss r rip frame k rfl (by decide +kernel) (by decide) (by decide)

/-- At the memcpy CALL at `0x40309a`, the CBOR byte string `Dec::bstr_max` returned (`rsi`,
length `rdx`) lies in the request buffer `[0x44e040, 0x451040)` of the gate BSS
(`DecProv.memcpySource`, the decoder provenance). The one input of the memcpy source walk
(`MemcpySrc.src_inv`). -/
theorem decoded_slice : MemcpySrc.DecodedSlice := fun inv sf sel at_ => by
  have r := DecProv.memcpySource inv sf sel at_
  unfold DecProv.InRequest at r; unfold MemcpySrc.InWin; omega

/-- memcpy's unaligned head `rep movsb`: the source from the memcpy walk. -/
theorem guard_406807 : ResidueGuard 0x406807 :=
  memcpyGuard_406807 decoded_slice

/-- memcpy's quadword middle `rep movsq`: the source from the memcpy walk. -/
theorem guard_406813 : ResidueGuard 0x406813 :=
  memcpyGuard_406813 decoded_slice

/-- memcpy's byte tail `rep movsb`: the source from the memcpy walk. -/
theorem guard_40681c : ResidueGuard 0x40681c :=
  memcpyGuard_40681c decoded_slice

theorem repResidue_400014_guard : ∀ pc ∈ repResidue_400014, ResidueGuard pc := by
  intro pc mem
  simp only [repResidue_400014, List.mem_cons, List.not_mem_nil, or_false] at mem
  subst mem
  exact guard_40003b

theorem repResidue_400047_guard : ∀ pc ∈ repResidue_400047, ResidueGuard pc := by
  intro pc mem
  simp only [repResidue_400047, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact guard_40005a
  · exact guard_40006d
  · exact guard_400080

theorem repResidue_400083_guard : ∀ pc ∈ repResidue_400083, ResidueGuard pc := by
  intro pc mem
  simp only [repResidue_400083, List.mem_cons, List.not_mem_nil, or_false] at mem
  subst mem
  exact guard_4000a7

theorem repResidue_4066d0_guard : ∀ pc ∈ repResidue_4066d0, ResidueGuard pc := by
  intro pc mem
  simp only [repResidue_4066d0, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact guard_406704
  · exact guard_406709
  · exact guard_40670f

theorem repResidue_4067f0_guard : ∀ pc ∈ repResidue_4067f0, ResidueGuard pc := by
  intro pc mem
  simp only [repResidue_4067f0, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact guard_406807
  · exact guard_406813
  · exact guard_40681c

/-! ## The active STOS progress

A continuing iteration of a fixed byte wipe (`0x40005a`, `0x40006d`, `0x400080`) carries the
progress of its source (`Cleanup.fixed_scrub_iteration`); so does a continuing iteration of the
record wipe or of memset's three REP STOS (`stos_iteration`). The terminal REP (`0x4000a7`) is not a
source here (`RunAfter.off`). Open: the entries, one per STOS PC (`stos_entry_record` …
`stos_entry_memsetTail`). -/

private theorem fixedCode (site : ByteScrub) : ∀ x ∈ codeRange site.pc [0xf3,0xaa], x ∈ Img.code := by
  apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) (site.pc.toNat - 0x400000) 2
  all_goals cases site <;> decide +kernel

private theorem fixedGuard {s : KernelState} (gate : Control.GateInstruction s) (site : ByteScrub)
    (pc : s.RIP = site.pc) (i : StepInputs) :
    ForAllInputs (RepStosStepPre s.RIP 1) (attemptState s i.bits) := by
  cases site with
  | terminal => exact Cleanup.terminal_stos_guard gate pc i
  | p256 =>
    let loc : Control.Location := ⟨⟨Img.Fn.f_400047.fn,Img.place_f_400047⟩,1,4,Img.Fn.f_400047.b1 Img.place_f_400047⟩
    have found : Control.locate s.RIP = some loc := by rw [pc]; kernel_rfl
    have ip : s.RIP = Img.place_f_400047.pc Img.Fn.f_400047.code 4 := pc
    exact ip ▸ ((gate.pre found i).2.2.1 ip).1
  | hkdf =>
    let loc : Control.Location := ⟨⟨Img.Fn.f_400047.fn,Img.place_f_400047⟩,3,8,Img.Fn.f_400047.b3 Img.place_f_400047⟩
    have found : Control.locate s.RIP = some loc := by rw [pc]; kernel_rfl
    have ip : s.RIP = Img.place_f_400047.pc Img.Fn.f_400047.code 8 := pc
    exact ip ▸ ((gate.pre found i).2.2.1 ip).1
  | aes =>
    let loc : Control.Location := ⟨⟨Img.Fn.f_400047.fn,Img.place_f_400047⟩,5,12,Img.Fn.f_400047.b5 Img.place_f_400047⟩
    have found : Control.locate s.RIP = some loc := by rw [pc]; kernel_rfl
    have ip : s.RIP = Img.place_f_400047.pc Img.Fn.f_400047.code 12 := pc
    exact ip ▸ ((gate.pre found i).2.2.1 ip).1

private theorem fixedRegion {h ctx base len byte} (site : ByteScrub)
    (region : Control.StosRegion h ctx base len byte) (pc : ctx.RIP = site.pc) :
    base = site.dst.toNat ∧ len = site.count ∧ byte = 0 := by
  rcases region with ⟨other,_⟩ | ⟨real,atPc,rest⟩ | ⟨other,_⟩
  · rw [pc] at other; cases site <;> contradiction
  · have same : site = real := by
      have eqn := pc.symm.trans atPc; cases site <;> cases real <;> first | rfl | contradiction
    exact same ▸ rest
  · rw [pc] at other
    exact (of_decide_eq_false (by cases site <;> decide) other).elim

/-- A continuing iteration of a fixed byte wipe keeps its progress at the successor. -/
theorem fixed_stos_progress {h s w i u} (inv : Invariant installed h s w) (active : Control.selected s)
    (site : ByteScrub) (pc : s.RIP = site.pc) (run : Engine.step P s (.run i) = .next u [])
    (stay : u.RIP = site.pc) :
    ∃ start count byte, Control.StosProgress (h ++ [⟨s,.run i,u,[]⟩]) u
      (LinuxUser.Machine.ThreadContext.capture u) start count byte := by
  let m := inv.endpoint.refined.machine
  have context := Control.activeContext active.1 active.2
  obtain ⟨base,len,byte,p⟩ := m.scrub.stos _ context
    (by change s.RIP.toNat ∈ _; rw [pc]; cases site <;> decide)
  obtain ⟨rfl,rfl,rfl⟩ := fixedRegion site p.region pc
  obtain ⟨n,z,inside,dst,_,ran,rip,ptr,count,store,zero⟩ :=
    Cleanup.fixed_scrub_iteration inv active site pc i
  cases (Step.Result.next.inj (ran.symm.trans run)).1
  have widthS : 0 < Control.stosWidth (LinuxUser.Machine.ThreadContext.capture s).RIP.toNat := by
    change 0 < Control.stosWidth s.RIP.toNat; rw [pc]; cases site <;> decide
  have alS : (Operand.reg 0 : Operand 8).read s = 0 :=
    congrArg UInt8.toBitVec (show ((LinuxUser.Machine.ThreadContext.capture s).get .rax).toNat.toUInt8 = 0 by
      simpa using p.fillByte 0 widthS)
  have gate := m.gateAt active (by rw [pc]; cases site <;> decide) (by rw [pc]; cases site <;> decide)
  obtain ⟨ref,user,_⟩ := m.user active
  have code : CodeIn (codeRange s.RIP [0xf3,0xaa]) s := pc ▸ m.fetch active (fixedCode site)
  have positiveS := p.fixedPositive (.inr ⟨site,pc⟩)
  have nz : rcx.read s ≠ 0 := by
    intro e; change 0 < (rcx.read s).toNat at positiveS; rw [e] at positiveS; contradiction
  obtain ⟨u',run',_,_,_,al,_,_,_⟩ := Cleanup.pid1_stosb_step user (gate.mid i) code (fixedGuard gate site pc i) nz
  cases (Step.Result.next.inj (run'.symm.trans run)).1
  have low : (Operand.reg 0 : Operand 8).read u = 0 := al.trans alS
  have forward : u.RFLAGS.DF = 0 := Cleanup.fixed_scrub_forward m active site pc run
  have notDone : n + 1 ≠ site.count := by
    intro d
    simp only [d, ↓reduceIte] at rip
    have e := rip.symm.trans stay
    cases site <;> revert e <;> decide
  let ctx := LinuxUser.Machine.ThreadContext.capture u
  have right : ctx.RIP = site.pc := stay
  have width : Control.stosWidth ctx.RIP.toNat = 1 := by rw [right]; cases site <;> rfl
  have remaining : Control.stosRemaining ctx = (ctx.get .rcx).toNat := by
    unfold Control.stosRemaining
    rw [right]
    cases site <;> rfl
  have positive : 0 < (ctx.get .rcx).toNat := by change 0 < (rcx.read u).toNat; rw [count]; omega
  have readRest (a : Nat) (ge : site.dst.toNat + n ≤ a) (lt : a < site.dst.toNat + site.count) :
      (Control.gateByte u a).isSome = true := by
    rw [Cleanup.scrub_readable_iff store]
    exact p.readableRest a (dst ▸ ge) lt
  have observed : Control.filled u site.dst.toNat (site.dst.toNat + (n+1)) 0 := by
    intro a ge lt
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ge
    exact Cleanup.gateByte_of_memory (zero j (Nat.lt_of_add_lt_add_left lt))
  refine ⟨site.dst.toNat, site.count, 0, ⟨.inr (.inl ⟨site,right,rfl,rfl,rfl⟩), fun _ => positive,
    forward, ?_, ?_, ?_, by cases site <;> decide, ?_, ?_, ?_⟩⟩
  · intro j bound
    rw [width] at bound
    obtain rfl : j = 0 := by omega
    simp only [Nat.pow_zero, Nat.div_one]
    apply UInt8.toBitVec_inj.mp
    exact low
  · exact ptr ▸ Nat.le_add_right _ _
  · rw [remaining]
    change (rdi.read u).toNat + (rcx.read u).toNat = _
    rw [ptr, count]
    omega
  · exact ptr ▸ observed
  · intro _ j bound
    rw [width] at bound
    obtain rfl : j = 0 := by omega
    change (Control.gateByte u ((rdi.read u).toNat + 0)).isSome = true
    rw [ptr, Nat.add_zero]
    exact readRest _ (by omega) (by omega)
  · intro a ge lt
    change (rdi.read u).toNat ≤ a at ge
    rw [ptr] at ge
    exact readRest a (by omega) lt

/-! ### One continuing REP STOS iteration

The record wipe and memset's three REP STOS carry their progress through an iteration that stays on
its PC: RDI advances by the element width, RCX drops by one, RAX, RDX, RSI, R8 and DF are kept, and
the element at the old RDI is filled with the region's byte. -/

/-- The remaining bytes cover at least the elements RCX counts. -/
private theorem width_le_remaining (ctx : LinuxUser.Machine.ThreadContext) :
    Control.stosWidth ctx.RIP.toNat * (ctx.get .rcx).toNat ≤ Control.stosRemaining ctx := by
  unfold Control.stosWidth Control.stosRemaining
  try dsimp only
  simp only [ReleasePC.memsetAlign, ReleasePC.memsetWords, ReleasePC.recordStos]
  repeat' split
  all_goals omega

/-- A continuing iteration keeps the region: the PC, RDX, and memset's entry, the new edge being
off memset's return. -/
private theorem region_iterate {h : List Edge} {e : Edge} {cs cu : LinuxUser.Machine.ThreadContext}
    {start count : Nat} {byte : UInt8} (old : Control.StosRegion h cs start count byte)
    (pc : cu.RIP = cs.RIP) (rdx : cu.get .rdx = cs.get .rdx)
    (notRet : e.before.RIP.toNat ≠ ReleasePC.memsetRet) :
    Control.StosRegion (h ++ [e]) cu start count byte := by
  rcases old with ⟨at_, rest⟩ | ⟨site, at_, rest⟩ | ⟨at_, st, pre, e0, tail, ctx, hsplit, c1, c2, c3,
    c4, c5, c6, c7, off⟩
  · exact .inl ⟨by rw [pc]; exact at_, rest⟩
  · exact .inr (.inl ⟨site, pc.trans at_, rest⟩)
  · have entry : Control.MemsetEntry (h ++ [e]) start count byte := by
      unfold Control.MemsetEntry
      refine ⟨pre, e0, tail ++ [e], ctx, ?_, c1, c2, c3, c4, c5, c6, c7, ?_⟩
      · rw [hsplit]; simp
      · intro edge mem d run cur
        rcases List.mem_append.mp mem with old | new
        · exact off edge old d run cur
        · rw [List.mem_singleton.mp new]; exact notRet
    exact .inr (.inr ⟨by rw [pc]; exact at_, by rw [rdx]; exact st, entry⟩)

/-- The bookkeeping of a continuing iteration: from the progress before it, the progress after. -/
private theorem progress_iterate {h : List Edge} {e : Edge} {s u : KernelState}
    {cs cu : LinuxUser.Machine.ThreadContext} {start count : Nat} {byte : UInt8}
    (p : Control.StosProgress h s cs start count byte)
    (region : Control.StosRegion (h ++ [e]) cu start count byte)
    (pc : cu.RIP = cs.RIP) (pos : 0 < (cu.get .rcx).toNat)
    (dec : (cu.get .rcx).toNat + 1 = (cs.get .rcx).toNat)
    (ptr : (cu.get .rdi).toNat = (cs.get .rdi).toNat + Control.stosWidth cs.RIP.toNat)
    (rax : cu.get .rax = cs.get .rax) (rsi : cu.get .rsi = cs.get .rsi)
    (r8 : cu.get .r8 = cs.get .r8) (df : cu.RFLAGS.DF = cs.RFLAGS.DF)
    (fill : ∀ a, (cs.get .rdi).toNat ≤ a → a < (cu.get .rdi).toNat →
      Control.gateByte u a = some byte)
    (keep : ∀ a, (a < (cs.get .rdi).toNat ∨ (cu.get .rdi).toNat ≤ a) →
      Control.gateByte u a = Control.gateByte s a) :
    Control.StosProgress (h ++ [e]) u cu start count byte := by
  have remainingEq : (cu.get .rdi).toNat + Control.stosRemaining cu =
      (cs.get .rdi).toNat + Control.stosRemaining cs := by
    unfold Control.stosRemaining
    try dsimp only
    rw [pc, rsi, r8, ptr]
    unfold Control.stosWidth
    simp only [ReleasePC.memsetAlign, ReleasePC.memsetWords, ReleasePC.recordStos]
    repeat' split
    all_goals omega
  have bound := width_le_remaining cu
  rw [pc] at bound
  have one := Nat.mul_le_mul_left (Control.stosWidth cs.RIP.toNat) (Nat.succ_le_of_lt pos)
  have lower := p.lower
  have total := p.remaining
  refine ⟨region, fun _ => pos, df.trans p.forward, ?_, ?_, ?_, p.noWrap, ?_, ?_, ?_⟩
  · intro j lt
    rw [rax]
    rw [pc] at lt
    exact p.fillByte j lt
  · omega
  · rw [remainingEq]; exact total
  · intro a lo hi
    by_cases old : a < (cs.get .rdi).toNat
    · rw [keep a (.inl old)]; exact p.observed a lo old
    · exact fill a (by omega) hi
  · intro _ j lt
    rw [pc] at lt
    have far : (cu.get .rdi).toNat ≤ (cu.get .rdi).toNat + j := Nat.le_add_right _ _
    rw [keep _ (.inr far)]
    exact p.readableRest _ (by omega) (by omega)
  · intro a lo hi
    rw [keep a (.inr lo)]
    exact p.readableRest a (by omega) hi

/-- `applyByteStores` at an address none of its stores names keeps the byte read there. -/
private theorem readByte_avoid {sp : AddressSpace} (sep : CryptoBridge.SeparateBacking sp)
    (xs : List (Nat × UInt8)) (back : BackingStore) {a : Nat} (avoid : ∀ x ∈ xs, x.1 ≠ a) :
    sp.readByte? (Cleanup.applyByteStores sp back xs) .read a = sp.readByte? back .read a := by
  induction xs generalizing back with
  | nil => rfl
  | cons x xs ih =>
    rw [Cleanup.applyByteStores, List.foldl_cons]
    have hrest := ih (LinuxUserProofs.Memory.writeByte sp back x.1 x.2)
      (fun y hy => avoid y (List.mem_cons_of_mem _ hy))
    rw [Cleanup.applyByteStores] at hrest
    rw [hrest]
    rcases x with ⟨addr, v⟩
    have hne : addr ≠ a := avoid (addr, v) List.mem_cons_self
    have hbyte := LinuxUserProofs.Memory.byte_writeByte_of_location_ne sp back addr v a
      (fun cell h1 h2 => hne (sep _ _ _ h1 h2))
    unfold LinuxUserProofs.Memory.byte LinuxUserProofs.Memory.location at hbyte
    unfold AddressSpace.readByte?
    cases res : sp.resolve a with
    | none => rfl
    | some cell =>
      rcases cell with ⟨mapping, page, off⟩
      simp only [res, Option.map_some] at hbyte
      simp only [bind, Option.bind, hbyte]

/-- After a uniform fill, a readable address reads the fill when a store names it or it already
held the fill. -/
private theorem readByte_fill {sp : AddressSpace} (sep : CryptoBridge.SeparateBacking sp)
    {fill : UInt8} (xs : List (Nat × UInt8)) (uniform : ∀ x ∈ xs, x.2 = fill)
    (back : BackingStore) {a : Nat} {old : UInt8} (read : sp.readByte? back .read a = some old)
    (hit : (∃ x ∈ xs, x.1 = a) ∨ old = fill) :
    sp.readByte? (Cleanup.applyByteStores sp back xs) .read a = some fill := by
  induction xs generalizing back old with
  | nil =>
    rcases hit with ⟨_, mem, _⟩ | rfl
    · cases mem
    · exact read
  | cons x xs ih =>
    rcases x with ⟨b, v⟩
    have hv : v = fill := uniform (b, v) List.mem_cons_self
    have rest : ∀ y ∈ xs, y.2 = fill := fun y hy => uniform y (List.mem_cons_of_mem _ hy)
    show sp.readByte? (Cleanup.applyByteStores sp (LinuxUserProofs.Memory.writeByte sp back b v) xs)
      .read a = some fill
    by_cases here : b = a ∨ old = v
    · exact ih rest _ (Cleanup.fill_read read here) (.inr hv)
    · have kept : sp.readByte? (LinuxUserProofs.Memory.writeByte sp back b v) .read a = some old :=
        (readByte_avoid sep [(b, v)] back (by
          intro y hy; rw [List.mem_singleton.mp hy]; exact fun e => here (.inl e))).trans read
      apply ih rest _ kept
      rcases hit with ⟨y, mem, eq⟩ | eq
      · rcases List.mem_cons.mp mem with rfl | mem'
        · exact (here (.inl eq)).elim
        · exact .inl ⟨y, mem', eq⟩
      · exact (here (.inr (eq.trans hv.symm))).elim

/-- PID 1's gate bytes at a state whose kernel data differs from `s`'s only in the backing store. -/
private theorem gateByte_backing {h s} (m : Control.MachineControl h s) (active : Control.selected s) :
    ∃ sp : AddressSpace, LinuxUserProofs.Memory.space s.external = sp ∧
      CryptoBridge.SeparateBacking sp ∧ ∀ (v : KernelState) (b : BackingStore),
        v.external = {s.external with backing := b} → ∀ a, Control.gateByte v a =
          if AddressSpace.isUserAddress a then sp.readByte? b .read a else none := by
  obtain ⟨ref, _, sid⟩ := m.user active
  have task : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  obtain ⟨_, _, _, sp, _, vm, _⟩ := m.images.source
  refine ⟨sp, ?_, m.separateBacking sp vm, ?_⟩
  · simp [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?,
      active.1, task, sid, vm]
  · intro v b ext a
    unfold Control.gateByte
    rw [ext]
    simp only [KernelData.task?] at task ⊢
    simp only [KernelData.space?] at vm ⊢
    simp only [task, bind, Option.bind, sid, vm]
    try rfl

/-- The stores of one element: `w` copies of the fill byte from `dst`, each address readable before. -/
private theorem stos_memory {h s u} (m : Control.MachineControl h s) (active : Control.selected s)
    {dst : BitVec 64} {w value : Nat} {byte : UInt8}
    (ext : u.external = {s.external with backing := (Cleanup.applyByteStores
      (LinuxUserProofs.Memory.space s.external) s.external.backing
      ((List.range w).map fun j => ((dst + BitVec.ofNat 64 j).toNat, UInt8.ofNat (value >>> (8 * j)))))})
    (noWrap : dst.toNat + w < 2^64) (bytes : ∀ j < w, UInt8.ofNat (value >>> (8 * j)) = byte)
    (readable : ∀ j < w, (Control.gateByte s (dst.toNat + j)).isSome = true) :
    (∀ a, dst.toNat ≤ a → a < dst.toNat + w → Control.gateByte u a = some byte) ∧
    (∀ a, (a < dst.toNat ∨ dst.toNat + w ≤ a) → Control.gateByte u a = Control.gateByte s a) := by
  have addr : ∀ j < w, (dst + BitVec.ofNat 64 j).toNat = dst.toNat + j := by
    intro j lt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := j) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun a lo hi => ?_, fun a out => WriteCensus.gateByte_of_applyByteStores m active ext ?_⟩
  · obtain ⟨sp, chosen, sep, view⟩ := gateByte_backing m active
    have before := readable (a - dst.toNat) (by omega)
    rw [Nat.add_sub_of_le lo, view s s.external.backing rfl a] at before
    rw [chosen] at ext
    rw [view u _ ext a]
    cases user : AddressSpace.isUserAddress a
    · simp [user] at before
    · simp only [user, ↓reduceIte] at before ⊢
      obtain ⟨old, read⟩ := Option.isSome_iff_exists.mp before
      refine readByte_fill sep _ ?_ _ read (.inl ⟨_, List.mem_map.mpr
        ⟨a - dst.toNat, List.mem_range.mpr (by omega), rfl⟩, ?_⟩)
      · intro x mem
        obtain ⟨j, jr, rfl⟩ := List.mem_map.mp mem
        exact bytes j (List.mem_range.mp jr)
      · dsimp only
        rw [addr _ (by omega)]
        omega
  · intro x mem
    obtain ⟨j, jr, rfl⟩ := List.mem_map.mp mem
    have lt := List.mem_range.mp jr
    dsimp only
    rw [addr j lt]
    omega

/-- The fill of an `n`-bit element is the region's byte. -/
private theorem stos_fill {s : KernelState} {byte : UInt8} {n : Nat} (hn : n = 8 ∨ n = 64)
    (fillByte : ∀ j < n / 8, ((s.regValue .rax).toNat / 256^j).toUInt8 = byte) :
    ∀ j < n / 8, UInt8.ofNat (((Operand.reg 0 : Operand n).read s).toNat >>> (8 * j)) = byte := by
  intro j lt
  have bits : ((Operand.reg 0 : Operand n).read s).toNat = (s.regValue .rax).toNat % 2^n :=
    BitVec.toNat_setWidth _ _
  rw [bits, Nat.shiftRight_eq_div_pow, ← fillByte j lt]
  rcases hn with rfl | rfl
  · obtain rfl : j = 0 := by omega
    apply UInt8.toNat_inj.mp
    simp [Nat.toUInt8]
  · rw [Nat.mod_eq_of_lt (s.regValue .rax).isLt, Nat.pow_mul]

private theorem jump_ne {p : BitVec 64} {len : Nat} (hlen : 0 < len ∧ len < 2^64) :
    p ≠ p + BitVec.ofNat 64 len := by
  intro e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
  have := p.isLt
  omega

/-- One step of `rep stosq` (`f3 48 ab`) at PID 1's RIP, with the gate's guard. -/
private theorem stosq_step {s : KernelState} {inputs : StepInputs}
    {ref : KernelData.UserExecution s.external pid1}
    (execution : s.external.userExecution? pid1 = some ref)
    (ready : ReadyMidRepAt inputs.tsc inputs.pageFaultPresent s)
    (code : CodeIn (codeRange s.RIP [0xf3,0x48,0xab]) s)
    (pre : ForAllInputs (RepStosStepPre s.RIP 8) (attemptState s inputs.bits)) :
    ∃ u, Engine.step P s (.run inputs) = .next u [] ∧
      (repStosStepEffect 64 s.RIP 3 (attemptState s inputs.bits)).Holds (clearRep s) (clearRep u) ∧
      u.external = (applyWrites s (repStosStepEffect 64 s.RIP 3 (attemptState s inputs.bits)).writes).external := by
  have eff := StepEffectRepAt.of_stringModel (pre := RepStosStepPre s.RIP 8)
    (fun stride => StepEffectRep.repStosStep (rep_stosq_zero_effect_step_data s.RIP 0x48 (by decide))
      (rep_stosq_iter_effect_step_data stride s.RIP 0x48 (by decide)) fun _ h => h.rcx)
    inputs.tsc inputs.pageFaultPresent
  have exactStep := StepExactRepAt.of_stringModel (pre := RepStosStepPre s.RIP 8)
    (fun stride => StepExactRep.repStosStep (rep_stosq_zero_effect_exact_data s.RIP 0x48 (by decide))
      (rep_stosq_iter_effect_exact_data stride s.RIP 0x48 (by decide)) fun _ h => h.rcx)
    inputs.tsc inputs.pageFaultPresent
  obtain ⟨fetch,low⟩ := codeAt_of_codeIn code (by decide) (by decide)
  have free := refusal_of_codeAt s [0xf3,0x48,0xab] (by decide) fetch low
  obtain ⟨u, ran, _, _, holds, result⟩ := engineStep_of_stepEffectRep s pid1 ref inputs execution
    ready eff exactStep code pre free
  exact ⟨u, ran, holds, result⟩

/-- One step of `rep stosb` (`f3 aa`) at PID 1's RIP, with the gate's guard. -/
private theorem stosb_step {s : KernelState} {inputs : StepInputs}
    {ref : KernelData.UserExecution s.external pid1}
    (execution : s.external.userExecution? pid1 = some ref)
    (ready : ReadyMidRepAt inputs.tsc inputs.pageFaultPresent s)
    (code : CodeIn (codeRange s.RIP [0xf3,0xaa]) s)
    (pre : ForAllInputs (RepStosStepPre s.RIP 1) (attemptState s inputs.bits)) :
    ∃ u, Engine.step P s (.run inputs) = .next u [] ∧
      (repStosStepEffect 8 s.RIP 2 (attemptState s inputs.bits)).Holds (clearRep s) (clearRep u) ∧
      u.external = (applyWrites s (repStosStepEffect 8 s.RIP 2 (attemptState s inputs.bits)).writes).external := by
  have eff := StepEffectRepAt.of_stringModel (pre := RepStosStepPre s.RIP 1)
    (fun stride => StepEffectRep.repStosStep (rep_stosb_zero_effect_step_data s.RIP)
      (rep_stosb_iter_effect_step_data stride s.RIP) fun _ h => h.rcx)
    inputs.tsc inputs.pageFaultPresent
  have exactStep := StepExactRepAt.of_stringModel (pre := RepStosStepPre s.RIP 1)
    (fun stride => StepExactRep.repStosStep (rep_stosb_zero_effect_exact_data s.RIP)
      (rep_stosb_iter_effect_exact_data stride s.RIP) fun _ h => h.rcx)
    inputs.tsc inputs.pageFaultPresent
  obtain ⟨fetch,low⟩ := codeAt_of_codeIn code (by decide) (by decide)
  have free := refusal_of_codeAt s [0xf3,0xaa] (by decide) fetch low
  obtain ⟨u, ran, _, _, holds, result⟩ := engineStep_of_stepEffectRep s pid1 ref inputs execution
    ready eff exactStep code pre free
  exact ⟨u, ran, holds, result⟩

/-- A REP STOS step of `n`-bit elements that stays on its PC carries the progress. -/
private theorem stos_iteration {h s i u start count byte} {n len : Nat}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (p : Control.StosProgress h s (LinuxUser.Machine.ThreadContext.capture s) start count byte)
    (stay : u.RIP = s.RIP) (notRet : s.RIP.toNat ≠ ReleasePC.memsetRet)
    (hn : n = 8 ∨ n = 64) (hlen : 0 < len ∧ len < 2^64)
    (width : Control.stosWidth s.RIP.toNat = n / 8)
    (holds : (repStosStepEffect n s.RIP len (attemptState s i.bits)).Holds (clearRep s) (clearRep u))
    (result : u.external =
      (applyWrites s (repStosStepEffect n s.RIP len (attemptState s i.bits)).writes).external) :
    Control.StosProgress (h ++ [⟨s,.run i,u,[]⟩]) u (LinuxUser.Machine.ThreadContext.capture u)
      start count byte := by
  by_cases z : rcx.read s = 0
  · exfalso
    have z' : rcx.read (attemptState s i.bits) = 0 := z
    simp only [repStosStepEffect, z', ↓reduceIte] at holds
    exact jump_ne hlen (stay.symm.trans holds.rip)
  have z' : rcx.read (attemptState s i.bits) ≠ 0 := z
  simp only [repStosStepEffect, z', ↓reduceIte] at holds result
  have more : rcx.read s - 1 ≠ 0 := by
    intro e
    have rip : u.RIP = (repStosIterEffect n s.RIP len (attemptState s i.bits)).rip := holds.rip
    simp only [repStosIterEffect] at rip
    split at rip
    next => exact jump_ne hlen (stay.symm.trans rip)
    next ne => exact absurd e ne
  have ptr : rdi.read u = rdi.read s + BitVec.ofNat 64 (n / 8) := holds.writes.1
  have count' : rcx.read u = rcx.read s - 1 := holds.writes.2.1
  have rax : u.regValue .rax = s.regValue .rax :=
    holds.agrees.agree (.reg 0) (by simp [repStosIterEffect_components]) rfl
  have rdx : u.regValue .rdx = s.regValue .rdx :=
    holds.agrees.agree (.reg 2) (by simp [repStosIterEffect_components]) rfl
  have rsi : u.regValue .rsi = s.regValue .rsi :=
    holds.agrees.agree (.reg 6) (by simp [repStosIterEffect_components]) rfl
  have r8 : u.regValue .r8 = s.regValue .r8 :=
    holds.agrees.agree (.reg 8) (by simp [repStosIterEffect_components]) rfl
  have df : u.RFLAGS.DF = s.RFLAGS.DF := holds.agrees.df (by simp [repStosIterEffect_components])
  have rcxPos : 0 < (rcx.read s).toNat :=
    Nat.pos_of_ne_zero fun e => z (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
  have rcxPosU : 0 < (rcx.read s - 1).toNat :=
    Nat.pos_of_ne_zero fun e => more (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
  have dec : (rcx.read s - 1).toNat + 1 = (rcx.read s).toNat := by
    rw [BitVec.toNat_sub]
    have : (1 : BitVec 64).toNat = 1 := rfl
    have := (rcx.read s).isLt
    omega
  -- The element lies below the region's end.
  have total := p.remaining
  have noWrap := p.noWrap
  have cover := width_le_remaining (LinuxUser.Machine.ThreadContext.capture s)
  change Control.stosWidth s.RIP.toNat * (rcx.read s).toNat ≤ _ at cover
  rw [width] at cover
  have one := Nat.mul_le_mul_left (n / 8) (Nat.succ_le_of_lt rcxPos)
  change (rdi.read s).toNat + _ = _ at total
  have ptrNat : (rdi.read u).toNat = (rdi.read s).toNat + n / 8 := by
    rw [ptr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := n / 8) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have stores : (repStosIterEffect n s.RIP len (attemptState s i.bits)).writes.flatMap writeBytes =
      (List.range (n / 8)).map fun j => ((rdi.read s + BitVec.ofNat 64 j).toNat,
        UInt8.ofNat (((Operand.reg 0 : Operand n).read s).toNat >>> (8 * j))) := by
    simp only [repStosIterEffect, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  have ext : u.external = {s.external with backing := (Cleanup.applyByteStores
      (LinuxUserProofs.Memory.space s.external) s.external.backing
      ((List.range (n / 8)).map fun j => ((rdi.read s + BitVec.ofNat 64 j).toNat,
        UInt8.ofNat (((Operand.reg 0 : Operand n).read s).toNat >>> (8 * j)))))} := by
    rw [result, applyWrites_byteStores, stores]
  obtain ⟨fill, keep⟩ := stos_memory m active ext (by omega)
    (stos_fill hn fun j lt => p.fillByte j (by rw [← width] at lt; exact lt))
    (fun j lt => p.nextReadable rcxPos j (by rw [← width] at lt; exact lt))
  have region := region_iterate (e := ⟨s,.run i,u,[]⟩) p.region
    (cu := LinuxUser.Machine.ThreadContext.capture u) stay rdx notRet
  refine progress_iterate p region stay ?_ ?_ ?_ rax rsi r8 df ?_ ?_
  · change 0 < (rcx.read u).toNat
    rw [count']; exact rcxPosU
  · change (rcx.read u).toNat + 1 = (rcx.read s).toNat
    rw [count']; exact dec
  · change (rdi.read u).toNat = (rdi.read s).toNat + Control.stosWidth s.RIP.toNat
    rw [ptrNat, width]
  · intro a lo hi
    change (rdi.read s).toNat ≤ a at lo
    change a < (rdi.read u).toNat at hi
    exact fill a lo (by omega)
  · intro a out
    change a < (rdi.read s).toNat ∨ (rdi.read u).toNat ≤ a at out
    exact keep a (by omega)

private theorem recordCode : ∀ x ∈ codeRange 0x40003b [0xf3, 0x48, 0xab], x ∈ Img.code := by
  apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) 0x3b 3 <;> decide +kernel

private theorem memsetAlignCode : ∀ x ∈ codeRange 0x406704 [0xf3, 0xaa], x ∈ Img.code := by
  apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) 0x6704 2 <;> decide +kernel

private theorem memsetWordsCode : ∀ x ∈ codeRange 0x406709 [0xf3, 0x48, 0xab], x ∈ Img.code := by
  apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) 0x6709 3 <;> decide +kernel

private theorem memsetTailCode : ∀ x ∈ codeRange 0x40670f [0xf3, 0xaa], x ∈ Img.code := by
  apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) 0x670f 2 <;> decide +kernel

/-- An iteration of the record wipe `rep stosq` (`0x40003b`). -/
theorem stos_record_iteration_after {h s w i u} (r : RunAfter h s w i u) (pc : s.RIP = 0x40003b)
    (stay : u.RIP = 0x40003b) :
    ∃ start count byte, Control.StosProgress (h ++ [⟨s,.run i,u,[]⟩]) u
      (LinuxUser.Machine.ThreadContext.capture u) start count byte := by
  let m := r.inv.endpoint.refined.machine
  have context := Control.activeContext r.on.1 r.on.2
  obtain ⟨start,count,byte,p⟩ := m.scrub.stos _ context
    (by change s.RIP.toNat ∈ _; rw [pc]; decide)
  have gate := m.gateAt r.on (by rw [pc]; decide) (by rw [pc]; decide)
  obtain ⟨ref,user,_⟩ := m.user r.on
  have code : CodeIn (codeRange s.RIP [0xf3,0x48,0xab]) s := pc ▸ m.fetch r.on recordCode
  have stepPre : ForAllInputs (RepStosStepPre s.RIP 8) (attemptState s i.bits) := by
    have ip : s.RIP = Img.place_f_400014.pc Img.Fn.f_400014.code 10 := pc
    exact ip ▸ ((gate.pre (pc.symm ▸ loc_40003b) i).2.2.1 ip).1
  obtain ⟨u',run,holds,result⟩ := stosq_step user (gate.mid i) code stepPre
  cases (Step.Result.next.inj (run.symm.trans r.step)).1
  exact ⟨start, count, byte, stos_iteration m r.on p (stay.trans pc.symm) (by rw [pc]; decide)
    (.inr rfl) (by decide) (by rw [pc]; decide) holds result⟩

/-- An iteration of one of memset's three REP STOS (`0x406704`, `0x406709`, `0x40670f`). -/
theorem stos_memset_iteration_after {h s w i u} (r : RunAfter h s w i u)
    (memset : u.RIP.toNat ∈ [0x406704, 0x406709, 0x40670f]) (same : s.RIP = u.RIP) :
    ∃ start count byte, Control.StosProgress (h ++ [⟨s,.run i,u,[]⟩]) u
      (LinuxUser.Machine.ThreadContext.capture u) start count byte := by
  let m := r.inv.endpoint.refined.machine
  have context := Control.activeContext r.on.1 r.on.2
  obtain ⟨ref,user,_⟩ := m.user r.on
  have lit : ∀ {v : BitVec 64} {n : Nat}, v.toNat = n → n < 2^64 → v = BitVec.ofNat 64 n :=
    fun e lt => BitVec.eq_of_toNat_eq (by rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at memset
  rcases memset with e | e | e
  · have pc : s.RIP = 0x406704 := same.trans (lit e (by decide))
    obtain ⟨start,count,byte,p⟩ := m.scrub.stos _ context
      (by change s.RIP.toNat ∈ _; rw [pc]; decide)
    have gate := m.gateAt r.on (by rw [pc]; decide) (by rw [pc]; decide)
    have code : CodeIn (codeRange s.RIP [0xf3,0xaa]) s := pc ▸ m.fetch r.on memsetAlignCode
    have stepPre : ForAllInputs (RepStosStepPre s.RIP 1) (attemptState s i.bits) := by
      have ip : s.RIP = Img.place_f_4066d0.pc Img.Fn.f_4066d0.code 14 := pc
      exact ip ▸ ((gate.pre (pc.symm ▸ loc_406704) i).2.2.1 ip).1
    obtain ⟨u',run,holds,result⟩ := stosb_step user (gate.mid i) code stepPre
    cases (Step.Result.next.inj (run.symm.trans r.step)).1
    exact ⟨start, count, byte, stos_iteration m r.on p same.symm (by rw [pc]; decide)
      (.inl rfl) (by decide) (by rw [pc]; decide) holds result⟩
  · have pc : s.RIP = 0x406709 := same.trans (lit e (by decide))
    obtain ⟨start,count,byte,p⟩ := m.scrub.stos _ context
      (by change s.RIP.toNat ∈ _; rw [pc]; decide)
    have gate := m.gateAt r.on (by rw [pc]; decide) (by rw [pc]; decide)
    have code : CodeIn (codeRange s.RIP [0xf3,0x48,0xab]) s := pc ▸ m.fetch r.on memsetWordsCode
    have stepPre : ForAllInputs (RepStosStepPre s.RIP 8) (attemptState s i.bits) := by
      have ip : s.RIP = Img.place_f_4066d0.pc Img.Fn.f_4066d0.code 16 := pc
      exact ip ▸ ((gate.pre (pc.symm ▸ loc_406709) i).2.2.1 ip).1
    obtain ⟨u',run,holds,result⟩ := stosq_step user (gate.mid i) code stepPre
    cases (Step.Result.next.inj (run.symm.trans r.step)).1
    exact ⟨start, count, byte, stos_iteration m r.on p same.symm (by rw [pc]; decide)
      (.inr rfl) (by decide) (by rw [pc]; decide) holds result⟩
  · have pc : s.RIP = 0x40670f := same.trans (lit e (by decide))
    obtain ⟨start,count,byte,p⟩ := m.scrub.stos _ context
      (by change s.RIP.toNat ∈ _; rw [pc]; decide)
    have gate := m.gateAt r.on (by rw [pc]; decide) (by rw [pc]; decide)
    have code : CodeIn (codeRange s.RIP [0xf3,0xaa]) s := pc ▸ m.fetch r.on memsetTailCode
    have stepPre : ForAllInputs (RepStosStepPre s.RIP 1) (attemptState s i.bits) := by
      have ip : s.RIP = Img.place_f_4066d0.pc Img.Fn.f_4066d0.code 18 := pc
      exact ip ▸ ((gate.pre (pc.symm ▸ loc_40670f) i).2.2.1 ip).1
    obtain ⟨u',run,holds,result⟩ := stosb_step user (gate.mid i) code stepPre
    cases (Step.Result.next.inj (run.symm.trans r.step)).1
    exact ⟨start, count, byte, stos_iteration m r.on p same.symm (by rw [pc]; decide)
      (.inl rfl) (by decide) (by rw [pc]; decide) holds result⟩

/-- A run into the STOS PC `q` from another instruction starts at `p`, when only `p` and the REP
itself step into `q`. -/
private theorem enter_from {h s w i u} (r : RunAfter h s w i u) {p q : Nat}
    (rows : All.allEntries.all (notInto [p, q] [q]) = true)
    (conts : All.allEntries.all (contNotInto [q]) = true)
    (at_ : u.RIP.toNat = q) (enter : s.RIP ≠ u.RIP) : s.RIP.toNat = p := by
  have m := r.prev_of_into rows conts (by rw [at_]; exact List.mem_singleton_self q)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with e | e
  · exact e
  · exact absurd (BitVec.eq_of_toNat_eq (by rw [e, at_])) enter

/-- The source on the span `[lo, hi]` with an empty chain. -/
private theorem onAt {h : List Edge} {s : KernelState} {p : BitVec 64} (ip : s.RIP = p)
    (lo hi : Nat) (l : lo ≤ p.toNat) (g : p.toNat ≤ hi) :
    Sub.Kept.onSpan h (Machine.ThreadContext.capture s) ⟨lo, hi, []⟩ :=
  ⟨by change lo ≤ s.RIP.toNat; rw [ip]; exact l, by change s.RIP.toNat ≤ hi; rw [ip]; exact g,
    List.nil_prefix⟩

/-- A register at the run's source from a regs-only row with one anchor, the instruction `row`,
which sets it to `val`. -/
private theorem row_const {h s w i u} (r : RunAfter h s w i u) (R : Sub.Kept.Row)
    (closed : R.closed = true) (hand : R.byHand = []) (noBytes : R.bytes = [])
    (dead : R.dead = []) (rets : R.returns = []) (row : GateEffectSite)
    (anch : R.anchors = [Sub.Kept.Span.at row.pc.toNat []]) {p : Sub.Kept.Span}
    (pmem : p ∈ R.live) (on : Sub.Kept.onSpan h (Machine.ThreadContext.capture s) p)
    {reg : X86.Syntax.Reg} (mem : reg ∈ R.regs) {val : BitVec 64}
    (sets : ∀ {t v : KernelState} {k : StepInputs},
      (row.effect (attemptState t k.bits)).Holds t v → v.regValue reg = val) :
    s.regValue reg = val := by
  obtain ⟨h0, e0, rest, i0, w0, eq, inv0, src0, sel0, step0, ⟨a, amem, aon⟩, regs⟩ :=
    r.rowAt R closed hand noBytes dead rets pmem on
  rw [anch] at amem
  obtain rfl := List.mem_singleton.mp amem
  have pc0 := anchor_pc rfl aon
  obtain ⟨eff0, _⟩ := row.step inv0.endpoint.refined.machine sel0
    (BitVec.eq_of_toNat_eq (x := e0.before.RIP) (y := row.pc) pc0) step0
  exact (regs reg mem).trans (sets eff0)

/-- No measured SYSCALL lies in the spans. -/
private def noSyscallIn (l : List Sub.Kept.Span) : Bool :=
  l.all fun p => Coverage.syscallRows.all fun q => !(decide (p.lo ≤ q.1) && decide (q.1 ≤ p.hi))

/-- PID 1's context at the run's source is the one its last anchor step left: a row whose one
anchor `arow` steps into its one live PC `q`, from which `row` steps off the row to `nxt`. Along
the later edges PID 1 does not run (its own step from `q` leaves the row for good) and carries no
call, so every edge keeps its context (`Census.nonPid1Frame_step`). -/
private theorem source_context {h s w i u} (r : RunAfter h s w i u) (R : Sub.Kept.Row)
    (closed : R.closed = true) (hand : R.byHand = []) (noBytes : R.bytes = [])
    (dead : R.dead = []) (rets : R.returns = []) (arow row : GateEffectSite) {q nxt : Nat}
    (anch : R.anchors = [Sub.Kept.Span.at arow.pc.toNat []])
    (live : R.live = [Sub.Kept.Span.at q []])
    (toQ : ∀ t, (arow.effect t).rip.toNat = q) (atQ : row.pc.toNat = q)
    (out : ∀ t, (row.effect t).rip.toNat = nxt) (ne : nxt ≠ q) (neA : nxt ≠ arow.pc.toNat)
    (reachedNxt : ReleasePC.reached nxt = true) (free : noSyscallIn (R.live ++ R.anchors) = true)
    (at_ : s.RIP.toNat = q) :
    ∃ (h0 : List Edge) (e0 : Edge) (rest : List Edge) (i0 : StepInputs) (w0 : Cursor),
      h = h0 ++ e0 :: rest ∧ Invariant installed h0 e0.before w0 ∧
      Control.selected e0.before ∧
      (arow.effect (attemptState e0.before i0.bits)).Holds e0.before e0.after ∧
      Machine.ThreadContext.capture s = Machine.ThreadContext.capture e0.after := by
  have holds := Sub.Kept.Row.holds_regs_src R closed (by simp [hand]) noBytes (by simp [dead])
    r.inv r.src
  have onQ : Sub.Kept.onSpan h (Machine.ThreadContext.capture s) (Sub.Kept.Span.at q []) :=
    ⟨by change q ≤ s.RIP.toNat; omega, by change s.RIP.toNat ≤ q; omega, List.nil_prefix⟩
  obtain ⟨h0, e0, w0, rest, i0, eq, inv0, dec, sel0, anchd, _, _, stay, _⟩ :=
    holds _ (Sub.Kept.here_capture r.on) ⟨_, by rw [live]; exact List.mem_singleton_self _, onQ⟩
  obtain ⟨a, amem, aon⟩ := Sub.SealSite.Plain.anchored_plain rets anchd
  rw [anch] at amem
  obtain rfl := List.mem_singleton.mp amem
  have pc0 := anchor_pc rfl aon
  have step0 : Engine.step P e0.before (.run i0) = .next e0.after e0.events := by
    have st := Sub.SealSite.Plain.reached_edge r.inv.reached e0 (by rw [eq]; simp)
    rwa [dec] at st
  obtain ⟨eff0, ext0⟩ := arow.step inv0.endpoint.refined.machine sel0
    (BitVec.eq_of_toNat_eq (x := e0.before.RIP) (y := arow.pc) pc0) step0
  have selU0 : Control.selected e0.after := by
    unfold Control.selected; rw [ext0]; exact sel0
  refine ⟨h0, e0, rest, i0, w0, eq, inv0, sel0, eff0, ?_⟩
  subst eq
  let J : KernelState → Prop := fun x =>
    (∀ v, Sub.Kept.Here x v → v = Machine.ThreadContext.capture e0.after) ∨
      (Control.selected x ∧ x.RIP.toNat = nxt)
  have walk : J s := by
    refine Sub.SealSite.Plain.carried_along (J := J) rest h0 e0 r.inv
      (.inl fun v here => Sub.Kept.here_selected selU0 here) ?_
    intro a x b cut w0' w1' ia ib jx
    have split : h0 ++ e0 :: rest = (h0 ++ e0 :: a) ++ x :: b := by rw [cut]; simp
    have parts := Sub.Kept.past_of_src r.src split
    have stepX := Sub.SealSite.Plain.reached_edge r.inv.reached x (by rw [split]; simp)
    have stayX := stay a x b cut
    rcases jx with same | ⟨selX, pcX⟩
    · by_cases own : ∃ j, x.decision = .run j ∧ Control.selected x.before
      · obtain ⟨j, dj, selX⟩ := own
        have cap := same _ (Sub.Kept.here_capture selX)
        have pcq : x.before.RIP.toNat = q := by
          have e := congrArg (·.RIP) cap
          change x.before.RIP = e0.after.RIP at e
          rw [e, eff0.rip]; exact toQ _
        rw [dj] at stepX
        obtain ⟨effX, extX⟩ := row.step ia.endpoint.refined.machine selX
          (BitVec.eq_of_toNat_eq (x := x.before.RIP) (y := row.pc) (by rw [pcq, atQ])) stepX
        refine .inr ⟨by unfold Control.selected; rw [extX]; exact selX, ?_⟩
        rw [effX.rip]; exact out _
      · have notOwn : ∀ j, x.decision = .run j → ¬ Control.selected x.before :=
          fun j dj sel => own ⟨j, dj, sel⟩
        have freeX : ∀ task entry, x.before.external.task? pid1 = some task →
            ¬ Coverage.Carries task.phase entry := by
          intro task entry found carries
          obtain ⟨pc, rip, regs, _, _⟩ :=
            Sub.Pid1Stack.measured_of_carries parts.machine found carries
          have issue : (Pid1Prov.savedIssueContext entry).RIP = pc := by
            change entry.returnPoint.rip - (2 : BitVec 64) = pc
            rw [rip]
            exact BitVec.add_sub_cancel _ _
          obtain ⟨p, mem, lo, hi, _⟩ := stayX _ (.inr ⟨task, entry, found, carries, rfl⟩)
            (by rw [issue]; exact Sub.SealSite.Plain.row_reached regs.row)
          rw [issue] at lo hi
          have none := List.all_eq_true.mp (List.all_eq_true.mp free p mem) _ regs.row
          simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at none
          rcases none with n | n <;> exact n (by assumption)
        obtain ⟨frame, _⟩ := Census.nonPid1Frame_step Sub.Pid1Stack.handlers ia parts.machine
          stepX notOwn
        refine .inl fun v here => same v ?_
        rcases here with shown | ⟨task, entry, found, carries, rfl⟩
        · rcases frame.visible v shown with prev | ⟨old, entry, _, was, carries, _⟩
          · exact .inl prev
          · exact (freeX old entry was carries).elim
        · obtain ⟨old, was, carries'⟩ := frame.carries task entry found carries
          exact (freeX old entry was carries').elim
    · exfalso
      obtain ⟨p, mem, lo, hi, _⟩ := stayX _ (Sub.Kept.here_capture selX)
        (by change ReleasePC.reached x.before.RIP.toNat = true; rw [pcX]; exact reachedNxt)
      change p.lo ≤ x.before.RIP.toNat at lo
      change x.before.RIP.toNat ≤ p.hi at hi
      rw [pcX] at lo hi
      rw [live, anch] at mem
      simp only [List.mem_append, List.mem_singleton] at mem
      rcases mem with rfl | rfl
      · exact ne (Nat.le_antisymm hi lo)
      · exact neA (Nat.le_antisymm hi lo)
  rcases walk with same | ⟨_, pcN⟩
  · exact same _ (Sub.Kept.here_capture r.on)
  · exact absurd (pcN.symm.trans at_) ne

/-- A readable RW anonymous load segment of PID 1's image. -/
private theorem segReadable {h s t} (layout : Control.ImageLayout h s)
    (found : s.external.task? pid1 = some t) {base size : Nat}
    (member : (⟨6, 0, base, 0, size, 4096⟩ : Loader.LoadSegment) ∈ Qemu.image.loads)
    (top : base + size ≤ 2^47 - 4096) {addr : Nat} (lo : base ≤ addr) (hi : addr < base + size) :
    (Control.gateByte s addr).isSome = true := by
  have offset : addr - base < (⟨6, 0, base, 0, size, 4096⟩ : Loader.LoadSegment).memsz := by
    change _ < size; omega
  obtain ⟨space, m, bp, vm, mapped, back, perms, _, _⟩ := layout.segment member offset
  have eq : (⟨6, 0, base, 0, size, 4096⟩ : Loader.LoadSegment).vaddr + (addr - base) = addr := by
    change base + _ = _; omega
  rw [eq] at mapped
  have user : AddressSpace.isUserAddress addr = true := by
    change decide (addr < 2^47 - 4096) = true
    exact decide_eq_true (by omega)
  simp [Control.gateByte, found, layout.taskSpace t found, vm, user, AddressSpace.readByte?,
    AddressSpace.resolve, mapped, back, perms, Loader.LoadSegment.permissions,
    AddressSpace.Permissions.allows, Loader.PF_R, Loader.PF_W, Loader.PF_X]

/-- The progress at the entry of a fixed byte wipe, from its setup registers. -/
private theorem wipe_entry {h s w i u} (r : RunAfter h s w i u) (site : ByteScrub)
    (pc : u.RIP = site.pc) (rax : u.regValue .rax = 0)
    (rdi : (u.regValue .rdi).toNat = site.dst.toNat) (rcx : (u.regValue .rcx).toNat = site.count)
    (reads : ∀ a, site.dst.toNat ≤ a → a < site.dst.toNat + site.count →
      (Control.gateByte u a).isSome = true) :
    ∃ start count byte, Control.StosProgress (h ++ [⟨s,.run i,u,[]⟩]) u
      (Machine.ThreadContext.capture u) start count byte := by
  have ipu : (Machine.ThreadContext.capture u).RIP = site.pc := pc
  have ipN : (Machine.ThreadContext.capture u).RIP.toNat = site.pc.toNat := by rw [ipu]
  have width : Control.stosWidth (Machine.ThreadContext.capture u).RIP.toNat = 1 := by
    rw [ipN]; cases site <;> decide
  have rem : Control.stosRemaining (Machine.ThreadContext.capture u) =
      (u.regValue .rcx).toNat := by
    unfold Control.stosRemaining
    simp only [ipN]
    cases site <;> rfl
  have pos : 0 < site.count := by cases site <;> decide
  refine ⟨site.dst.toNat, site.count, 0, .inr (.inl ⟨site, ipu, rfl, rfl, rfl⟩), ?_,
    r.target.pid1Ctx.df r.after, ?_, ?_, ?_, by cases site <;> decide, ?_, ?_, ?_⟩
  · intro _
    change 0 < (u.regValue .rcx).toNat
    rw [rcx]; exact pos
  · intro j hj
    rw [width] at hj
    obtain rfl : j = 0 := by omega
    change ((u.regValue .rax).toNat / 256^0).toUInt8 = 0
    rw [rax]; rfl
  · change site.dst.toNat ≤ (u.regValue .rdi).toNat
    omega
  · change (u.regValue .rdi).toNat + _ = _
    rw [rem, rdi, rcx]
  · intro a lo hi
    change a < (u.regValue .rdi).toNat at hi
    exact absurd hi (by omega)
  · intro _ j hj
    rw [width] at hj
    change (Control.gateByte u ((u.regValue .rdi).toNat + j)).isSome = true
    exact reads _ (by omega) (by omega)
  · intro a lo hi
    change (u.regValue .rdi).toNat ≤ a at lo
    exact reads a (by omega) hi

/-- RDI from the record wipe's LEA (`0x40002d`) to its XOR. -/
def recordRdi : Sub.Kept.Row where
  anchors := [Sub.Kept.Span.at 0x40002d []]
  live := [⟨0x400034, 0x400039, []⟩]
  regs := [.rdi]

/-- RCX from the record wipe's MOV (`0x400034`) to its XOR. -/
def recordRcx : Sub.Kept.Row where
  anchors := [Sub.Kept.Span.at 0x400034 []]
  live := [⟨0x400039, 0x400039, []⟩]
  regs := [.rcx]

set_option maxRecDepth 65536 in
theorem recordRdi_closed : recordRdi.closed = true := by kept_closed recordRdi

set_option maxRecDepth 65536 in
theorem recordRcx_closed : recordRcx.closed = true := by kept_closed recordRcx

set_option maxRecDepth 65536 in
private theorem rows_record : All.allEntries.all (notInto [0x400039, 0x40003b] [0x40003b]) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem conts_record : All.allEntries.all (contNotInto [0x40003b]) = true := by
  decide +kernel

/-- RAX from `wipe_images`' XOR (`0x400047`) through its three wipes. -/
def wipeRax : Sub.Kept.Row where
  anchors := [Sub.Kept.Span.at 0x400047 []]
  live := [⟨0x400049, 0x40007d, []⟩]
  regs := [.rax]

set_option maxRecDepth 65536 in
theorem wipeRax_closed : wipeRax.closed = true := by kept_closed wipeRax

/-- RDI from the P-256 wipe's LEA (`0x400049`) to its SUB. -/
def p256Rdi : Sub.Kept.Row where
  anchors := [Sub.Kept.Span.at 0x400049 []]
  live := [⟨0x400050, 0x400057, []⟩]
  regs := [.rdi]

set_option maxRecDepth 65536 in
theorem p256Rdi_closed : p256Rdi.closed = true := by kept_closed p256Rdi

/-- The P-256 wipe's LEA (`0x400050`) into its SUB (`source_context`). -/
def p256Rcx : Sub.Kept.Row where
  anchors := [Sub.Kept.Span.at 0x400050 []]
  live := [Sub.Kept.Span.at 0x400057 []]

set_option maxRecDepth 65536 in
theorem p256Rcx_closed : p256Rcx.closed = true := by kept_closed p256Rcx

/-- RDI from the HKDF wipe's LEA (`0x40005c`) to its SUB. -/
def hkdfRdi : Sub.Kept.Row where
  anchors := [Sub.Kept.Span.at 0x40005c []]
  live := [⟨0x400063, 0x40006a, []⟩]
  regs := [.rdi]

set_option maxRecDepth 65536 in
theorem hkdfRdi_closed : hkdfRdi.closed = true := by kept_closed hkdfRdi

/-- The HKDF wipe's LEA (`0x400063`) into its SUB (`source_context`). -/
def hkdfRcx : Sub.Kept.Row where
  anchors := [Sub.Kept.Span.at 0x400063 []]
  live := [Sub.Kept.Span.at 0x40006a []]

set_option maxRecDepth 65536 in
theorem hkdfRcx_closed : hkdfRcx.closed = true := by kept_closed hkdfRcx

/-- RDI from the AES wipe's LEA (`0x40006f`) to its SUB. -/
def aesRdi : Sub.Kept.Row where
  anchors := [Sub.Kept.Span.at 0x40006f []]
  live := [⟨0x400076, 0x40007d, []⟩]
  regs := [.rdi]

set_option maxRecDepth 65536 in
theorem aesRdi_closed : aesRdi.closed = true := by kept_closed aesRdi

/-- The AES wipe's LEA (`0x400076`) into its SUB (`source_context`). -/
def aesRcx : Sub.Kept.Row where
  anchors := [Sub.Kept.Span.at 0x400076 []]
  live := [Sub.Kept.Span.at 0x40007d []]

set_option maxRecDepth 65536 in
theorem aesRcx_closed : aesRcx.closed = true := by kept_closed aesRcx

/-- RAX from the terminal wipe's XOR (`0x400094`) to its SUB. -/
def termRax : Sub.Kept.Row where
  anchors := [Sub.Kept.Span.at 0x400094 []]
  live := [⟨0x400096, 0x4000a4, []⟩]
  regs := [.rax]

set_option maxRecDepth 65536 in
theorem termRax_closed : termRax.closed = true := by kept_closed termRax

/-- RDI from the terminal wipe's LEA (`0x400096`) to its SUB. -/
def termRdi : Sub.Kept.Row where
  anchors := [Sub.Kept.Span.at 0x400096 []]
  live := [⟨0x40009d, 0x4000a4, []⟩]
  regs := [.rdi]

set_option maxRecDepth 65536 in
theorem termRdi_closed : termRdi.closed = true := by kept_closed termRdi

/-- The terminal wipe's LEA (`0x40009d`) into its SUB (`source_context`). -/
def termRcx : Sub.Kept.Row where
  anchors := [Sub.Kept.Span.at 0x40009d []]
  live := [Sub.Kept.Span.at 0x4000a4 []]

set_option maxRecDepth 65536 in
theorem termRcx_closed : termRcx.closed = true := by kept_closed termRcx

set_option maxRecDepth 65536 in
private theorem rows_5a : All.allEntries.all (notInto [0x400057, 0x40005a] [0x40005a]) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem conts_5a : All.allEntries.all (contNotInto [0x40005a]) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem rows_6d : All.allEntries.all (notInto [0x40006a, 0x40006d] [0x40006d]) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem conts_6d : All.allEntries.all (contNotInto [0x40006d]) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem rows_80 : All.allEntries.all (notInto [0x40007d, 0x400080] [0x400080]) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem conts_80 : All.allEntries.all (contNotInto [0x400080]) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem rows_a7 : All.allEntries.all (notInto [0x4000a4, 0x4000a7] [0x4000a7]) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem conts_a7 : All.allEntries.all (contNotInto [0x4000a7]) = true := by
  decide +kernel

/-- A 32-bit `xor eax, eax` sets RAX to zero. -/
private theorem xor_zero {t v : KernelState} {k : StepInputs} {p : BitVec 64}
    (holds : (xorR32R32Effect p 2 (gprNumber 0 0 (modrmRm 0xc0)) (gprNumber 0 0 (modrmReg 0xc0))
      (attemptState t k.bits)).Holds t v) : v.regValue .rax = 0 := by
  have e : v.regValue .rax = ((Operand.reg 0 : Operand 32).read (attemptState t k.bits) ^^^
      (Operand.reg 0 : Operand 32).read (attemptState t k.bits)).setWidth 64 := holds.writes
  rw [e, BitVec.xor_self]; rfl

/-- Entry into the record wipe `rep stosq`, from `xor eax, eax` at `0x400039` (RDI and RCX set at
`0x40002d`/`0x400034`, kept rows `recordRdi`/`recordRcx`). -/
theorem stos_entry_record {h s w i u} (r : RunAfter h s w i u) (pc : u.RIP = 0x40003b)
    (enter : s.RIP ≠ u.RIP) :
    ∃ start count byte, Control.StosProgress (h ++ [⟨s,.run i,u,[]⟩]) u
      (LinuxUser.Machine.ThreadContext.capture u) start count byte := by
  have ipN := enter_from r rows_record conts_record (by rw [pc]; rfl) enter
  have ip : s.RIP = 0x400039 := BitVec.eq_of_toNat_eq (by rw [ipN]; rfl)
  have m := r.inv.endpoint.refined.machine
  have onS (lo hi : Nat) (l : lo ≤ 0x400039) (g : 0x400039 ≤ hi) :
      Sub.Kept.onSpan h (Machine.ThreadContext.capture s) ⟨lo, hi, []⟩ :=
    ⟨by change lo ≤ s.RIP.toNat; omega, by change s.RIP.toNat ≤ hi; omega, List.nil_prefix⟩
  have di : s.regValue .rdi = 0x408000 := by
    obtain ⟨h0, e0, rest, i0, w0, eq, inv0, src0, sel0, step0, ⟨a, amem, aon⟩, regs⟩ :=
      r.rowAt recordRdi recordRdi_closed rfl rfl rfl rfl (List.mem_singleton_self _)
        (onS 0x400034 0x400039 (by decide) (by decide))
    obtain rfl := List.mem_singleton.mp amem
    have pc0 := anchor_pc rfl aon
    obtain ⟨eff0, _⟩ := Census.F400014.row40002d.step inv0.endpoint.refined.machine sel0
      (BitVec.eq_of_toNat_eq (by rw [pc0]; rfl)) step0
    have addr : e0.after.regValue .rdi = _ := eff0.writes
    exact (regs .rdi (by simp [recordRdi])).trans (addr.trans rfl)
  have cx : s.regValue .rcx = 0x8000 := by
    obtain ⟨h0, e0, rest, i0, w0, eq, inv0, src0, sel0, step0, ⟨a, amem, aon⟩, regs⟩ :=
      r.rowAt recordRcx recordRcx_closed rfl rfl rfl rfl (List.mem_singleton_self _)
        (onS 0x400039 0x400039 (by decide) (by decide))
    obtain rfl := List.mem_singleton.mp amem
    have pc0 := anchor_pc rfl aon
    obtain ⟨eff0, _⟩ := Census.F400014.row400034.step inv0.endpoint.refined.machine sel0
      (BitVec.eq_of_toNat_eq (by rw [pc0]; rfl)) step0
    have cnt : e0.after.regValue .rcx = _ := eff0.writes
    exact (regs .rcx (by simp [recordRcx])).trans (cnt.trans rfl)
  obtain ⟨eff, _⟩ := Census.F400014.row400039.step m r.on ip r.step
  have zero : u.regValue .rax = 0 := by
    have v : u.regValue .rax = ((Operand.reg 0 : Operand 32).read (attemptState s i.bits) ^^^
        (Operand.reg 0 : Operand 32).read (attemptState s i.bits)).setWidth 64 := eff.writes
    rw [v, BitVec.xor_self]; rfl
  have keep := Sub.Kept.RegRows.R400014.reg400039 r.inv r.on (by rw [ip]; rfl) r.step
  have rdiN : (u.regValue .rdi).toNat = 0x408000 := by
    rw [keep .rdi (by decide), di]; rfl
  have rcxN : (u.regValue .rcx).toNat = 0x8000 := by
    rw [keep .rcx (by decide), cx]; rfl
  have same (a : Nat) : Control.gateByte u a = Control.gateByte s a :=
    (WriteCensus.W400014.write400039 r.inv r.on ip r.step).1 a id
  obtain ⟨t, found, _⟩ := (Option.any_eq_true _ _).mp r.on.2
  have reads (a : Nat) (lo : 0x408000 ≤ a) (hi : a < 0x408000 + 0x40000) :
      (Control.gateByte u a).isSome = true := by
    rw [same]; exact m.images.gateBssReadable found lo (by omega)
  have ipu : (LinuxUser.Machine.ThreadContext.capture u).RIP.toNat = 0x40003b := by
    change u.RIP.toNat = _; rw [pc]; rfl
  have width : Control.stosWidth (LinuxUser.Machine.ThreadContext.capture u).RIP.toNat = 8 := by
    rw [ipu]; rfl
  have rem : Control.stosRemaining (LinuxUser.Machine.ThreadContext.capture u) =
      8 * (u.regValue .rcx).toNat := by
    unfold Control.stosRemaining
    simp only [ipu, ReleasePC.memsetAlign, ReleasePC.memsetWords, ReleasePC.recordStos] <;> rfl
  refine ⟨0x408000, 0x40000, 0, .inl ⟨ipu, rfl, rfl, rfl⟩, ?_, r.target.pid1Ctx.df r.after, ?_,
    ?_, ?_, by decide, ?_, ?_, ?_⟩
  · intro _
    change 0 < (u.regValue .rcx).toNat
    rw [rcxN]; decide
  · intro j _
    change ((u.regValue .rax).toNat / 256^j).toUInt8 = 0
    rw [zero, show (0 : BitVec 64).toNat = 0 from rfl, Nat.zero_div]; rfl
  · change 0x408000 ≤ (u.regValue .rdi).toNat
    omega
  · change (u.regValue .rdi).toNat + _ = _
    rw [rem, rdiN, rcxN]
  · intro a lo hi
    change a < (u.regValue .rdi).toNat at hi
    rw [rdiN] at hi
    exact absurd hi (by omega)
  · intro _ j hj
    rw [width] at hj
    change (Control.gateByte u ((u.regValue .rdi).toNat + j)).isSome = true
    rw [rdiN]
    exact reads _ (by omega) (by omega)
  · intro a lo hi
    change (u.regValue .rdi).toNat ≤ a at lo
    rw [rdiN] at lo
    exact reads a lo hi

/-- Entry into the P-256 wipe `rep stosb`, from `sub rcx, rdi` at `0x400057` (AL from `0x400047`): the setup registers from kept rows, then the SUB. -/
theorem stos_entry_p256 {h s w i u} (r : RunAfter h s w i u) (pc : u.RIP = 0x40005a)
    (enter : s.RIP ≠ u.RIP) :
    ∃ start count byte, Control.StosProgress (h ++ [⟨s,.run i,u,[]⟩]) u
      (LinuxUser.Machine.ThreadContext.capture u) start count byte := by
  have ipN := enter_from r rows_5a conts_5a (by rw [pc]; rfl) enter
  have ip : s.RIP = 0x400057 := BitVec.eq_of_toNat_eq (by rw [ipN]; rfl)
  have ax : s.regValue .rax = 0 := row_const r wipeRax wipeRax_closed rfl rfl rfl rfl
    Census.F400047.row400047 rfl (List.mem_singleton_self _)
    (onAt ip 0x400049 0x40007d (by decide) (by decide)) (List.mem_singleton_self _) xor_zero
  have di : s.regValue .rdi = 0x300000 := row_const r p256Rdi p256Rdi_closed rfl rfl rfl rfl
    Census.F400047.row400049 rfl (List.mem_singleton_self _)
    (onAt ip 0x400050 0x400057 (by decide) (by decide)) (List.mem_singleton_self _)
    (reg := .rdi) (val := 0x300000) fun {t v k} eff => by
      have e : v.regValue .rdi = _ := eff.writes
      exact e.trans rfl
  have cx : s.regValue .rcx = 0x311000 := by
    obtain ⟨h0, e0, rest, i0, w0, _, _, _, eff0, same⟩ := source_context r p256Rcx p256Rcx_closed rfl rfl
      rfl rfl Census.F400047.row400050 Census.F400047.row400057 rfl rfl (fun _ => rfl) rfl (fun _ => rfl)
      (q := 0x400057) (nxt := 0x40005a) (by decide) (by decide) (by decide +kernel) (by decide +kernel) ipN
    have e : e0.after.regValue .rcx = _ := eff0.writes
    rw [← capture_get, same, capture_get]
    exact e.trans rfl
  obtain ⟨eff, _⟩ := Census.F400047.row400057.step r.inv.endpoint.refined.machine r.on ip r.step
  have sub : u.regValue .rcx = s.regValue .rcx - s.regValue .rdi := eff.writes
  have keep := Sub.Kept.RegRows.R400047.reg400057 r.inv r.on (by rw [ip]; rfl) r.step
  have same (a : Nat) : Control.gateByte u a = Control.gateByte s a :=
    (WriteCensus.W400047.write400057 r.inv r.on ip r.step).1 a id
  obtain ⟨t, found, _⟩ := (Option.any_eq_true _ _).mp r.on.2
  exact wipe_entry r .p256 pc ((keep .rax (by decide)).trans ax)
    (by rw [keep .rdi (by decide), di] <;> rfl) (by rw [sub, cx, di] <;> rfl)
    (fun a lo hi => by
      rw [same]
      exact segReadable (base := 0x300000) (size := 0x11000) r.inv.endpoint.refined.machine.images found
        (by repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem) (by decide) lo hi)

/-- Entry into the HKDF wipe `rep stosb`, from `sub rcx, rdi` at `0x40006a` (AL kept from the P-256 wipe): the setup registers from kept rows, then the SUB. -/
theorem stos_entry_hkdf {h s w i u} (r : RunAfter h s w i u) (pc : u.RIP = 0x40006d)
    (enter : s.RIP ≠ u.RIP) :
    ∃ start count byte, Control.StosProgress (h ++ [⟨s,.run i,u,[]⟩]) u
      (LinuxUser.Machine.ThreadContext.capture u) start count byte := by
  have ipN := enter_from r rows_6d conts_6d (by rw [pc]; rfl) enter
  have ip : s.RIP = 0x40006a := BitVec.eq_of_toNat_eq (by rw [ipN]; rfl)
  have ax : s.regValue .rax = 0 := row_const r wipeRax wipeRax_closed rfl rfl rfl rfl
    Census.F400047.row400047 rfl (List.mem_singleton_self _)
    (onAt ip 0x400049 0x40007d (by decide) (by decide)) (List.mem_singleton_self _) xor_zero
  have di : s.regValue .rdi = 0x22000000 := row_const r hkdfRdi hkdfRdi_closed rfl rfl rfl rfl
    Census.F400047.row40005c rfl (List.mem_singleton_self _)
    (onAt ip 0x400063 0x40006a (by decide) (by decide)) (List.mem_singleton_self _)
    (reg := .rdi) (val := 0x22000000) fun {t v k} eff => by
      have e : v.regValue .rdi = _ := eff.writes
      exact e.trans rfl
  have cx : s.regValue .rcx = 0x22001000 := by
    obtain ⟨h0, e0, rest, i0, w0, _, _, _, eff0, same⟩ := source_context r hkdfRcx hkdfRcx_closed rfl rfl
      rfl rfl Census.F400047.row400063 Census.F400047.row40006a rfl rfl (fun _ => rfl) rfl (fun _ => rfl)
      (q := 0x40006a) (nxt := 0x40006d) (by decide) (by decide) (by decide +kernel) (by decide +kernel) ipN
    have e : e0.after.regValue .rcx = _ := eff0.writes
    rw [← capture_get, same, capture_get]
    exact e.trans rfl
  obtain ⟨eff, _⟩ := Census.F400047.row40006a.step r.inv.endpoint.refined.machine r.on ip r.step
  have sub : u.regValue .rcx = s.regValue .rcx - s.regValue .rdi := eff.writes
  have keep := Sub.Kept.RegRows.R400047.reg40006a r.inv r.on (by rw [ip]; rfl) r.step
  have same (a : Nat) : Control.gateByte u a = Control.gateByte s a :=
    (WriteCensus.W400047.write40006a r.inv r.on ip r.step).1 a id
  obtain ⟨t, found, _⟩ := (Option.any_eq_true _ _).mp r.on.2
  exact wipe_entry r .hkdf pc ((keep .rax (by decide)).trans ax)
    (by rw [keep .rdi (by decide), di] <;> rfl) (by rw [sub, cx, di] <;> rfl)
    (fun a lo hi => by
      rw [same]
      exact segReadable (base := 0x22000000) (size := 0x1000) r.inv.endpoint.refined.machine.images found
        (by repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem) (by decide) lo hi)

/-- Entry into the AES wipe `rep stosb`, from `sub rcx, rdi` at `0x40007d` (AL kept from the HKDF wipe): the setup registers from kept rows, then the SUB. -/
theorem stos_entry_aes {h s w i u} (r : RunAfter h s w i u) (pc : u.RIP = 0x400080)
    (enter : s.RIP ≠ u.RIP) :
    ∃ start count byte, Control.StosProgress (h ++ [⟨s,.run i,u,[]⟩]) u
      (LinuxUser.Machine.ThreadContext.capture u) start count byte := by
  have ipN := enter_from r rows_80 conts_80 (by rw [pc]; rfl) enter
  have ip : s.RIP = 0x40007d := BitVec.eq_of_toNat_eq (by rw [ipN]; rfl)
  have ax : s.regValue .rax = 0 := row_const r wipeRax wipeRax_closed rfl rfl rfl rfl
    Census.F400047.row400047 rfl (List.mem_singleton_self _)
    (onAt ip 0x400049 0x40007d (by decide) (by decide)) (List.mem_singleton_self _) xor_zero
  have di : s.regValue .rdi = 0x32000000 := row_const r aesRdi aesRdi_closed rfl rfl rfl rfl
    Census.F400047.row40006f rfl (List.mem_singleton_self _)
    (onAt ip 0x400076 0x40007d (by decide) (by decide)) (List.mem_singleton_self _)
    (reg := .rdi) (val := 0x32000000) fun {t v k} eff => by
      have e : v.regValue .rdi = _ := eff.writes
      exact e.trans rfl
  have cx : s.regValue .rcx = 0x32001000 := by
    obtain ⟨h0, e0, rest, i0, w0, _, _, _, eff0, same⟩ := source_context r aesRcx aesRcx_closed rfl rfl
      rfl rfl Census.F400047.row400076 Census.F400047.row40007d rfl rfl (fun _ => rfl) rfl (fun _ => rfl)
      (q := 0x40007d) (nxt := 0x400080) (by decide) (by decide) (by decide +kernel) (by decide +kernel) ipN
    have e : e0.after.regValue .rcx = _ := eff0.writes
    rw [← capture_get, same, capture_get]
    exact e.trans rfl
  obtain ⟨eff, _⟩ := Census.F400047.row40007d.step r.inv.endpoint.refined.machine r.on ip r.step
  have sub : u.regValue .rcx = s.regValue .rcx - s.regValue .rdi := eff.writes
  have keep := Sub.Kept.RegRows.R400047.reg40007d r.inv r.on (by rw [ip]; rfl) r.step
  have same (a : Nat) : Control.gateByte u a = Control.gateByte s a :=
    (WriteCensus.W400047.write40007d r.inv r.on ip r.step).1 a id
  obtain ⟨t, found, _⟩ := (Option.any_eq_true _ _).mp r.on.2
  exact wipe_entry r .aes pc ((keep .rax (by decide)).trans ax)
    (by rw [keep .rdi (by decide), di] <;> rfl) (by rw [sub, cx, di] <;> rfl)
    (fun a lo hi => by
      rw [same]
      exact segReadable (base := 0x32000000) (size := 0x1000) r.inv.endpoint.refined.machine.images found
        (by repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem) (by decide) lo hi)

/-- Entry into the terminal wipe `rep stosb`, from `sub rcx, rdi` at `0x4000a4` (AL from `0x400094`): the setup registers from kept rows, then the SUB. -/
theorem stos_entry_terminal {h s w i u} (r : RunAfter h s w i u) (pc : u.RIP = 0x4000a7)
    (enter : s.RIP ≠ u.RIP) :
    ∃ start count byte, Control.StosProgress (h ++ [⟨s,.run i,u,[]⟩]) u
      (LinuxUser.Machine.ThreadContext.capture u) start count byte := by
  have ipN := enter_from r rows_a7 conts_a7 (by rw [pc]; rfl) enter
  have ip : s.RIP = 0x4000a4 := BitVec.eq_of_toNat_eq (by rw [ipN]; rfl)
  have ax : s.regValue .rax = 0 := row_const r termRax termRax_closed rfl rfl rfl rfl
    Census.F400083.row400094 rfl (List.mem_singleton_self _)
    (onAt ip 0x400096 0x4000a4 (by decide) (by decide)) (List.mem_singleton_self _) xor_zero
  have di : s.regValue .rdi = 0x408000 := row_const r termRdi termRdi_closed rfl rfl rfl rfl
    Census.F400083.row400096 rfl (List.mem_singleton_self _)
    (onAt ip 0x40009d 0x4000a4 (by decide) (by decide)) (List.mem_singleton_self _)
    (reg := .rdi) (val := 0x408000) fun {t v k} eff => by
      have e : v.regValue .rdi = _ := eff.writes
      exact e.trans rfl
  have cx : s.regValue .rcx = 0x554728 := by
    obtain ⟨h0, e0, rest, i0, w0, _, _, _, eff0, same⟩ := source_context r termRcx termRcx_closed rfl rfl
      rfl rfl Census.F400083.row40009d Census.F400083.row4000a4 rfl rfl (fun _ => rfl) rfl (fun _ => rfl)
      (q := 0x4000a4) (nxt := 0x4000a7) (by decide) (by decide) (by decide +kernel) (by decide +kernel) ipN
    have e : e0.after.regValue .rcx = _ := eff0.writes
    rw [← capture_get, same, capture_get]
    exact e.trans rfl
  obtain ⟨eff, _⟩ := Census.F400083.row4000a4.step r.inv.endpoint.refined.machine r.on ip r.step
  have sub : u.regValue .rcx = s.regValue .rcx - s.regValue .rdi := eff.writes
  have keep := Sub.Kept.RegRows.R400083.reg4000a4 r.inv r.on (by rw [ip]; rfl) r.step
  have same (a : Nat) : Control.gateByte u a = Control.gateByte s a :=
    (WriteCensus.W400083.write4000a4 r.inv r.on ip r.step).1 a id
  obtain ⟨t, found, _⟩ := (Option.any_eq_true _ _).mp r.on.2
  exact wipe_entry r .terminal pc ((keep .rax (by decide)).trans ax)
    (by rw [keep .rdi (by decide), di] <;> rfl) (by rw [sub, cx, di] <;> rfl)
    (fun a lo hi => by
      rw [same]
      exact r.inv.endpoint.refined.machine.images.gateBssReadable found lo hi)

/-! ### memset's word and tail entries

The REP before (`0x406704`, `0x406709`) left its progress at the source of its last step `e0`
(`m.scrub.stos`); that step left the REP (`stos_exit`). The edges since keep PID 1's context and
its BSS bytes (`gap_walk`: PID 1 does not run on them, its own step from `mov rcx, _` being the
run's), and the region lies in the gate BSS (`MemsetSrc.memset_region_bss`, in
`Guard.MemsetSource`). The quadword fill pattern comes from memset's `imul rax, rcx`
(`memset_ones`). -/

/-- An accepted run of the current PID 1 is a selected step (as `AttestSiteRows.run_selected`). -/
private theorem run_selected' {s u : KernelState} {i : StepInputs} {es}
    (cur : s.external.current = some pid1) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected s := by
  cases ex : s.external.userExecution? pid1 with
  | none => simp [Engine.step, cur, ex] at step
  | some ref =>
    have user := ref.user
    change ref.task.phase.isUser = true at user
    refine ⟨cur, ?_⟩
    rw [show s.external.task? pid1 = some ref.task from (Option.some_get ref.present).symm]
    simpa using user

/-- After the last anchor step `e0` of a row with one anchor PC `a` and one live PC `q`, from which
`row` steps off the row to `nxt`, PID 1's context and its BSS bytes `Q` are those `e0` left: along
the later edges PID 1 does not run (its own step from `q` leaves the row for good, and one from `a`
would be a later anchor step) and carries no call. -/
private theorem gap_walk {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (R : Sub.Kept.Row)
    (row : GateEffectSite) {a q nxt : Nat} (anch : R.anchors = [Sub.Kept.Span.at a []])
    (live : R.live = [Sub.Kept.Span.at q []]) (atQ : row.pc.toNat = q)
    (out : ∀ t, (row.effect t).rip.toNat = nxt) (ne : nxt ≠ q) (neA : nxt ≠ a)
    (reachedA : ReleasePC.reached a = true) (reachedNxt : ReleasePC.reached nxt = true)
    (free : noSyscallIn (R.live ++ R.anchors) = true)
    {h0 : List Edge} {e0 : Edge} {rest : List Edge} (eq : h = h0 ++ e0 :: rest)
    (selU0 : Control.selected e0.after)
    (pcU0 : e0.after.RIP.toNat = q ∨ e0.after.RIP.toNat = a)
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Sub.Kept.Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ R.live ++ R.anchors, Sub.Kept.onSpan (h0 ++ e0 :: pre) ctx' p)
    (no : ∀ pre x post j, rest = pre ++ x :: post → x.decision = .run j →
      Control.selected x.before → ¬ R.Anchored (h0 ++ e0 :: pre) x)
    {Q : Nat → Prop} (bss : ∀ y, Q y → 0x408000 ≤ y ∧ y < 0x554728)
    (at_ : s.RIP.toNat = q) :
    Machine.ThreadContext.capture s = Machine.ThreadContext.capture e0.after ∧
      ∀ y, Q y → Control.gateByte s y = Control.gateByte e0.after y := by
  subst eq
  let J : KernelState → Prop := fun x =>
    ((∀ v, Sub.Kept.Here x v → v = Machine.ThreadContext.capture e0.after) ∧
      ∀ y, Q y → Control.gateByte x y = Control.gateByte e0.after y) ∨
      (Control.selected x ∧ x.RIP.toNat = nxt)
  have walk : J s := by
    refine Sub.SealSite.Plain.carried_along (J := J) rest h0 e0 inv
      (.inl ⟨fun v here => Sub.Kept.here_selected selU0 here, fun _ _ => rfl⟩) ?_
    intro a' x b cut w0' w1' ia ib jx
    have split : h0 ++ e0 :: rest = (h0 ++ e0 :: a') ++ x :: b := by rw [cut]; simp
    have parts := Sub.Kept.past_of_src src split
    have stepX := Sub.SealSite.Plain.reached_edge inv.reached x (by rw [split]; simp)
    have stayX := stay a' x b cut
    rcases jx with ⟨same, bytes⟩ | ⟨selX, pcX⟩
    · by_cases own : ∃ j, x.decision = .run j ∧ Control.selected x.before
      · obtain ⟨j, dj, selX⟩ := own
        have cap := same _ (Sub.Kept.here_capture selX)
        have pcx : x.before.RIP.toNat = e0.after.RIP.toNat := by
          have e := congrArg (·.RIP) cap
          change x.before.RIP = e0.after.RIP at e
          rw [e]
        rcases pcU0 with pq | pa
        · rw [dj] at stepX
          obtain ⟨effX, extX⟩ := row.step ia.endpoint.refined.machine selX
            (BitVec.eq_of_toNat_eq (x := x.before.RIP) (y := row.pc) (by rw [pcx, pq, atQ])) stepX
          refine .inr ⟨by unfold Control.selected; rw [extX]; exact selX, ?_⟩
          rw [effX.rip]; exact out _
        · exfalso
          refine no a' x b j cut dj selX (.inl ⟨by rw [pcx, pa]; exact reachedA,
            Sub.Kept.Span.at a [], by rw [anch]; exact List.mem_singleton_self _, ?_⟩)
          exact ⟨by change a ≤ x.before.RIP.toNat; omega, by change x.before.RIP.toNat ≤ a; omega,
            List.nil_prefix⟩
      · have notOwn : ∀ j, x.decision = .run j → ¬ Control.selected x.before :=
          fun j dj sel => own ⟨j, dj, sel⟩
        have freeX : ∀ task entry, x.before.external.task? pid1 = some task →
            ¬ Coverage.Carries task.phase entry := by
          intro task entry found carries
          obtain ⟨pc, rip, regs, _, _⟩ :=
            Sub.Pid1Stack.measured_of_carries parts.machine found carries
          have issue : (Pid1Prov.savedIssueContext entry).RIP = pc := by
            change entry.returnPoint.rip - (2 : BitVec 64) = pc
            rw [rip]
            exact BitVec.add_sub_cancel _ _
          obtain ⟨p, mem, lo, hi, _⟩ := stayX _ (.inr ⟨task, entry, found, carries, rfl⟩)
            (by rw [issue]; exact Sub.SealSite.Plain.row_reached regs.row)
          rw [issue] at lo hi
          have none := List.all_eq_true.mp (List.all_eq_true.mp free p mem) _ regs.row
          simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at none
          rcases none with n | n <;> exact n (by assumption)
        obtain ⟨frame, _⟩ := Census.nonPid1Frame_step Sub.Pid1Stack.handlers ia parts.machine
          stepX notOwn
        have kept := Sub.Kept.peer_step_bytes bss ia parts stepX notOwn
          (fun call => (freeX _ call.entry (TaskAt.lookup call.toTaskAt)
            (.inl (Sub.Kept.pending_phase call))).elim)
          (fun task entry wait found phase =>
            (freeX task entry found (.inr (.inl ⟨wait, phase⟩))).elim)
        refine .inl ⟨fun v here => same v ?_, fun y qy => (kept y qy).trans (bytes y qy)⟩
        rcases here with shown | ⟨task, entry, found, carries, rfl⟩
        · rcases frame.visible v shown with prev | ⟨old, entry, _, was, carries, _⟩
          · exact .inl prev
          · exact (freeX old entry was carries).elim
        · obtain ⟨old, was, carries'⟩ := frame.carries task entry found carries
          exact (freeX old entry was carries').elim
    · exfalso
      obtain ⟨p, mem, lo, hi, _⟩ := stayX _ (Sub.Kept.here_capture selX)
        (by change ReleasePC.reached x.before.RIP.toNat = true; rw [pcX]; exact reachedNxt)
      change p.lo ≤ x.before.RIP.toNat at lo
      change x.before.RIP.toNat ≤ p.hi at hi
      rw [pcX] at lo hi
      rw [live, anch] at mem
      simp only [List.mem_append, List.mem_singleton] at mem
      rcases mem with rfl | rfl
      · exact ne (Nat.le_antisymm hi lo)
      · exact neA (Nat.le_antisymm hi lo)
  rcases walk with ⟨same, bytes⟩ | ⟨_, pcN⟩
  · exact ⟨same _ (Sub.Kept.here_capture on), bytes⟩
  · exact absurd (pcN.symm.trans at_) ne

/-- A REP STOS step keeps PID 1 selected and stays on its PC or falls through. -/
private theorem stos_any {s u : KernelState} {i : StepInputs} {n len : Nat}
    (active : Control.selected s)
    (holds : (repStosStepEffect n s.RIP len (attemptState s i.bits)).Holds (clearRep s) (clearRep u))
    (result : u.external =
      (applyWrites s (repStosStepEffect n s.RIP len (attemptState s i.bits)).writes).external) :
    Control.selected u ∧ (u.RIP = s.RIP ∨ u.RIP.toNat = (s.RIP.toNat + len % 2^64) % 2^64) := by
  refine ⟨by unfold Control.selected; rw [result, applyWrites_byteStores]; exact active, ?_⟩
  have rip : u.RIP = (repStosStepEffect n s.RIP len (attemptState s i.bits)).rip := holds.rip
  by_cases z : rcx.read (attemptState s i.bits) = 0
  · simp only [repStosStepEffect, z, ↓reduceIte] at rip
    refine .inr ?_
    rw [rip, BitVec.toNat_add]; rfl
  · simp only [repStosStepEffect, z, ↓reduceIte, repStosIterEffect] at rip
    split at rip
    · refine .inr ?_
      rw [rip, BitVec.toNat_add]; rfl
    · exact .inl rip

/-- A REP STOS step of `n`-bit elements that leaves its PC: RCX was zero or one, RDI moved past the
element if one was stored, RAX, RDX, RSI and R8 are kept, and the region is filled up to RDI. -/
private theorem stos_exit {h : List Edge} {s u : KernelState} {i : StepInputs} {start count : Nat}
    {byte : UInt8} {n len : Nat}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (p : Control.StosProgress h s (Machine.ThreadContext.capture s) start count byte)
    (leave : u.RIP ≠ s.RIP) (hn : n = 8 ∨ n = 64)
    (width : Control.stosWidth s.RIP.toNat = n / 8)
    (holds : (repStosStepEffect n s.RIP len (attemptState s i.bits)).Holds (clearRep s) (clearRep u))
    (result : u.external =
      (applyWrites s (repStosStepEffect n s.RIP len (attemptState s i.bits)).writes).external) :
    (s.regValue .rcx).toNat ≤ 1 ∧
      (u.regValue .rdi).toNat = (s.regValue .rdi).toNat + n / 8 * (s.regValue .rcx).toNat ∧
      (u.regValue .rdi).toNat ≤ start + count ∧
      u.regValue .rax = s.regValue .rax ∧ u.regValue .rdx = s.regValue .rdx ∧
      u.regValue .rsi = s.regValue .rsi ∧ u.regValue .r8 = s.regValue .r8 ∧
      Control.filled u start (u.regValue .rdi).toNat byte := by
  have total := p.remaining
  have cover := width_le_remaining (Machine.ThreadContext.capture s)
  change Control.stosWidth s.RIP.toNat * (rcx.read s).toNat ≤ _ at cover
  rw [width] at cover
  change (rdi.read s).toNat + _ = _ at total
  have noWrap := p.noWrap
  by_cases z : rcx.read s = 0
  · have z' : rcx.read (attemptState s i.bits) = 0 := z
    have zN : (rcx.read s).toNat = 0 := by rw [z]; rfl
    simp only [repStosStepEffect, z', ↓reduceIte] at holds result
    have ptr : rdi.read u = rdi.read s := holds.writes.1
    have ext : u.external = {s.external with backing := (Cleanup.applyByteStores
        (LinuxUserProofs.Memory.space s.external) s.external.backing
        ((List.range 0).map fun j => ((rdi.read s + BitVec.ofNat 64 j).toNat,
          UInt8.ofNat (0 >>> (8 * j)))))} := by
      rw [result, applyWrites_byteStores]; rfl
    obtain ⟨_, keep⟩ := stos_memory (byte := byte) m active ext (by have := (rdi.read s).isLt; omega)
      (fun j lt => absurd lt (Nat.not_lt_zero j)) (fun j lt => absurd lt (Nat.not_lt_zero j))
    refine ⟨by change (rcx.read s).toNat ≤ 1; omega,
      by change (rdi.read u).toNat = (rdi.read s).toNat + n / 8 * (rcx.read s).toNat
         rw [ptr, zN]; simp,
      by change (rdi.read u).toNat ≤ start + count; rw [ptr]; omega,
      holds.agrees.agree (.reg 0) (by simp [Effect.components, rdi, rcx]) rfl,
      holds.agrees.agree (.reg 2) (by simp [Effect.components, rdi, rcx]) rfl,
      holds.agrees.agree (.reg 6) (by simp [Effect.components, rdi, rcx]) rfl,
      holds.agrees.agree (.reg 8) (by simp [Effect.components, rdi, rcx]) rfl, ?_⟩
    intro a lo hi
    change a < (rdi.read u).toNat at hi
    rw [ptr] at hi
    rw [keep a (.inl hi)]
    exact p.observed a lo hi
  have z' : rcx.read (attemptState s i.bits) ≠ 0 := z
  simp only [repStosStepEffect, z', ↓reduceIte] at holds result
  have ripE : u.RIP = (repStosIterEffect n s.RIP len (attemptState s i.bits)).rip := holds.rip
  simp only [repStosIterEffect] at ripE
  have last : rcx.read s - 1 = 0 := by
    split at ripE
    next c => exact c
    next => exact absurd ripE leave
  have rcxPos : 0 < (rcx.read s).toNat :=
    Nat.pos_of_ne_zero fun e => z (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
  have dec : (rcx.read s - 1).toNat + 1 = (rcx.read s).toNat := by
    rw [BitVec.toNat_sub]
    have : (1 : BitVec 64).toNat = 1 := rfl
    have := (rcx.read s).isLt
    omega
  rw [last] at dec
  have one : (rcx.read s).toNat = 1 := by rw [← dec]; rfl
  rw [one, Nat.mul_one] at cover
  have ptr : rdi.read u = rdi.read s + BitVec.ofNat 64 (n / 8) := holds.writes.1
  have ptrNat : (rdi.read u).toNat = (rdi.read s).toNat + n / 8 := by
    rw [ptr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := n / 8) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have stores : (repStosIterEffect n s.RIP len (attemptState s i.bits)).writes.flatMap writeBytes =
      (List.range (n / 8)).map fun j => ((rdi.read s + BitVec.ofNat 64 j).toNat,
        UInt8.ofNat (((Operand.reg 0 : Operand n).read s).toNat >>> (8 * j))) := by
    simp only [repStosIterEffect, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  have ext : u.external = {s.external with backing := (Cleanup.applyByteStores
      (LinuxUserProofs.Memory.space s.external) s.external.backing
      ((List.range (n / 8)).map fun j => ((rdi.read s + BitVec.ofNat 64 j).toNat,
        UInt8.ofNat (((Operand.reg 0 : Operand n).read s).toNat >>> (8 * j)))))} := by
    rw [result, applyWrites_byteStores, stores]
  obtain ⟨fill, keep⟩ := stos_memory m active ext (by omega)
    (stos_fill hn fun j lt => p.fillByte j (by rw [← width] at lt; exact lt))
    (fun j lt => p.nextReadable rcxPos j (by rw [← width] at lt; exact lt))
  refine ⟨by change (rcx.read s).toNat ≤ 1; omega,
    by change (rdi.read u).toNat = (rdi.read s).toNat + n / 8 * (rcx.read s).toNat
       rw [ptrNat, one, Nat.mul_one],
    by change (rdi.read u).toNat ≤ start + count; omega,
    holds.agrees.agree (.reg 0) (by simp [repStosIterEffect_components]) rfl,
    holds.agrees.agree (.reg 2) (by simp [repStosIterEffect_components]) rfl,
    holds.agrees.agree (.reg 6) (by simp [repStosIterEffect_components]) rfl,
    holds.agrees.agree (.reg 8) (by simp [repStosIterEffect_components]) rfl, ?_⟩
  intro a lo hi
  change a < (rdi.read u).toNat at hi
  rw [ptrNat] at hi
  by_cases old : a < (rdi.read s).toNat
  · rw [keep a (.inl old)]; exact p.observed a lo old
  · exact fill a (by omega) hi

/-- `MemsetEntry` across edges none of which runs PID 1 at memset's return. -/
private theorem entry_extend {h more : List Edge} {start count byte}
    (old : Control.MemsetEntry h start count byte)
    (off : ∀ edge ∈ more, ∀ d, edge.decision = .run d → edge.before.external.current = some pid1 →
      edge.before.RIP.toNat ≠ ReleasePC.memsetRet) :
    Control.MemsetEntry (h ++ more) start count byte := by
  obtain ⟨pre, e, tail, ctx, split, c1, c2, c3, c4, c5, c6, c7, offOld⟩ := old
  refine ⟨pre, e, tail ++ more, ctx, by rw [split]; simp, c1, c2, c3, c4, c5, c6, c7, ?_⟩
  intro edge mem d run cur
  rcases List.mem_append.mp mem with o | n
  · exact offOld edge o d run cur
  · exact off edge n d run cur

/-- The last anchor step of a regs-only row with one anchor PC `a`, at a selected state with source
facts on a live span: its source facts, its step, and the registers it left. -/
private theorem row_since {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (R : Sub.Kept.Row) (closed : R.closed = true) (hand : R.byHand = [])
    (noBytes : R.bytes = []) (dead : R.dead = []) (rets : R.returns = []) {a : Nat}
    (anch : R.anchors = [Sub.Kept.Span.at a []]) {p : Sub.Kept.Span} (pmem : p ∈ R.live)
    (on : Sub.Kept.onSpan h (Machine.ThreadContext.capture s) p) :
    ∃ (h1 : List Edge) (e1 : Edge) (rest : List Edge) (w1 : Cursor) (i1 : StepInputs),
      h = h1 ++ e1 :: rest ∧ Invariant installed h1 e1.before w1 ∧ SourceFacts h1 e1.before ∧
      Control.selected e1.before ∧ e1.before.RIP.toNat = a ∧
      Engine.step P e1.before (.run i1) = .next e1.after e1.events ∧
      ∀ reg ∈ R.regs, s.regValue reg = e1.after.regValue reg := by
  have holds := Sub.Kept.Row.holds_regs_src R closed (by simp [hand]) noBytes (by simp [dead])
    inv src
  obtain ⟨h1, e1, w1, rest, i1, eq, inv1, dec, sel1, anchd, regs, _, _, _⟩ :=
    holds _ (Sub.Kept.here_capture sel) ⟨p, pmem, on⟩
  obtain ⟨sp, amem, aon⟩ := Sub.SealSite.Plain.anchored_plain rets anchd
  rw [anch] at amem
  obtain rfl := List.mem_singleton.mp amem
  have step1 : Engine.step P e1.before (.run i1) = .next e1.after e1.events := by
    have st := Sub.SealSite.Plain.reached_edge inv.reached e1 (by rw [eq]; simp)
    rwa [dec] at st
  exact ⟨h1, e1, rest, w1, i1, eq, inv1, Sub.Kept.src_prefix src eq, sel1, anchor_pc rfl aon,
    step1, fun reg mem => by rw [← capture_get]; exact regs reg mem⟩

/-- RAX from memset's `imul rax, rcx` (`0x4066e4`) through its head `rep stosb`. -/
def memsetFill : Sub.Kept.Row where
  anchors := [Sub.Kept.Span.at 0x4066e4 []]
  live := [⟨0x4066e8, 0x406704, []⟩]
  regs := [.rax]

/-- memset's `movabs rax, 0x0101010101010101` (`0x4066da`) into its IMUL (`gap_walk`). -/
def memsetOnes : Sub.Kept.Row where
  anchors := [Sub.Kept.Span.at 0x4066da []]
  live := [Sub.Kept.Span.at 0x4066e4 []]

/-- RCX from memset's `movzx ecx, sil` (`0x4066d6`) to its IMUL. -/
def memsetByte : Sub.Kept.Row where
  anchors := [Sub.Kept.Span.at 0x4066d6 []]
  live := [⟨0x4066da, 0x4066e4, []⟩]
  regs := [.rcx]

/-- memset's head `rep stosb` (`0x406704`) into `mov rcx, rsi` (`gap_walk`). -/
def memsetHeadGap : Sub.Kept.Row where
  anchors := [Sub.Kept.Span.at 0x406704 []]
  live := [Sub.Kept.Span.at 0x406706 []]

/-- memset's word `rep stosq` (`0x406709`) into `mov rcx, r8` (`gap_walk`). -/
def memsetWordsGap : Sub.Kept.Row where
  anchors := [Sub.Kept.Span.at 0x406709 []]
  live := [Sub.Kept.Span.at 0x40670c []]

set_option maxRecDepth 65536 in
theorem memsetFill_closed : memsetFill.closed = true := by kept_closed memsetFill

set_option maxRecDepth 65536 in
theorem memsetOnes_closed : memsetOnes.closed = true := by kept_closed memsetOnes

set_option maxRecDepth 65536 in
theorem memsetByte_closed : memsetByte.closed = true := by kept_closed memsetByte

set_option maxRecDepth 65536 in
theorem memsetHeadGap_closed : memsetHeadGap.closed = true := by kept_closed memsetHeadGap

set_option maxRecDepth 65536 in
theorem memsetWordsGap_closed : memsetWordsGap.closed = true := by kept_closed memsetWordsGap

set_option maxRecDepth 65536 in
private theorem ones_bytes : ∀ c < 256, ∀ j < 8,
    ((0x0101010101010101 * c) / 256^j).toUInt8 = ((0x0101010101010101 * c) / 256^0).toUInt8 := by
  decide +kernel

/-- At memset's head `rep stosb`, RAX is the fill byte times `0x0101010101010101`. -/
private theorem memset_ones {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x406704) :
    ∃ c < 256, (s.regValue .rax).toNat = 0x0101010101010101 * c := by
  obtain ⟨_, e1, _, _, i1, _, inv1, src1, sel1, pc1, step1, regs1⟩ := row_since inv src sel
    memsetFill memsetFill_closed rfl rfl rfl rfl rfl (List.mem_singleton_self _)
    ⟨by change 0x4066e8 ≤ s.RIP.toNat; omega, by change s.RIP.toNat ≤ 0x406704; omega,
      List.nil_prefix⟩
  have ip1 : e1.before.RIP = 0x4066e4 := BitVec.eq_of_toNat_eq (by rw [pc1]; rfl)
  obtain ⟨eff1, _⟩ := Census.F4066d0.row4066e4.step inv1.endpoint.refined.machine sel1 ip1 step1
  have holdsO := Sub.Kept.Row.holds_regs_src memsetOnes memsetOnes_closed (by simp [memsetOnes])
    rfl (by simp [memsetOnes]) inv1 src1
  obtain ⟨h2, e2, w2, rest2, i2, eq2, inv2, dec2, sel2, anchd2, _, _, stay2, no2⟩ :=
    holdsO _ (Sub.Kept.here_capture sel1)
      ⟨_, List.mem_singleton_self _, onAt ip1 0x4066e4 0x4066e4 (by decide) (by decide)⟩
  obtain ⟨sp2, amem2, aon2⟩ := Sub.SealSite.Plain.anchored_plain rfl anchd2
  obtain rfl := List.mem_singleton.mp amem2
  have pc2 : e2.before.RIP.toNat = 0x4066da := anchor_pc rfl aon2
  have step2 : Engine.step P e2.before (.run i2) = .next e2.after e2.events := by
    have st := Sub.SealSite.Plain.reached_edge inv1.reached e2 (by rw [eq2]; simp)
    rwa [dec2] at st
  obtain ⟨eff2, ext2⟩ := Census.F4066d0.row4066da.step inv2.endpoint.refined.machine sel2
    (BitVec.eq_of_toNat_eq (by rw [pc2]; rfl)) step2
  have selU2 : Control.selected e2.after := by unfold Control.selected; rw [ext2]; exact sel2
  obtain ⟨cap2, _⟩ := gap_walk inv1 src1 sel1 memsetOnes Census.F4066d0.row4066e4 (a := 0x4066da)
    (q := 0x4066e4) (nxt := 0x4066e8) rfl rfl rfl (fun _ => rfl) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) eq2 selU2
    (.inl (by rw [eff2.rip]; rfl)) stay2 no2 (Q := fun _ => False) (fun _ f => f.elim) pc1
  obtain ⟨_, e3, _, _, i3, _, inv3, _, sel3, pc3, step3, regs3⟩ := row_since inv1 src1 sel1
    memsetByte memsetByte_closed rfl rfl rfl rfl rfl (List.mem_singleton_self _)
    (onAt ip1 0x4066da 0x4066e4 (by decide) (by decide))
  obtain ⟨eff3, _⟩ := Census.F4066d0.row4066d6.step inv3.endpoint.refined.machine sel3
    (BitVec.eq_of_toNat_eq (by rw [pc3]; rfl)) step3
  have ones : e1.before.regValue .rax = 0x0101010101010101 := by
    rw [← capture_get, cap2, capture_get]
    have e : e2.after.regValue .rax = _ := eff2.writes
    exact e.trans rfl
  have byteLt : (e1.before.regValue .rcx).toNat < 256 := by
    have e : e3.after.regValue .rcx = _ := eff3.writes
    rw [regs3 .rcx (by decide), e]
    dsimp only
    rw [BitVec.toNat_setWidth]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (BitVec.isLt _)
  have prod : e1.after.regValue .rax = BitVec.ofInt 64
      ((e1.before.regValue .rax).toInt * (e1.before.regValue .rcx).toInt) := by
    have e : e1.after.regValue .rax = _ := eff1.writes
    exact e.trans rfl
  refine ⟨(e1.before.regValue .rcx).toNat, byteLt, ?_⟩
  rw [regs1 .rax (by decide), prod, ones]
  have hx : (e1.before.regValue .rcx).toInt = ((e1.before.regValue .rcx).toNat : Int) :=
    BitVec.toInt_eq_toNat_of_lt (by omega)
  have hk : (0x0101010101010101 : BitVec 64).toInt = ((0x0101010101010101 : Nat) : Int) := by
    decide
  rw [hx, hk, BitVec.toNat_ofInt, ← Int.natCast_mul]
  have small : 0x0101010101010101 * (e1.before.regValue .rcx).toNat < 2^64 := by omega
  rw [← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt small]

/-- At `mov rcx, _` (`q`) after memset's REP at `a` (`n`-bit elements, `len` bytes): the REP's last
step `e0` and its progress, and PID 1's registers and region bytes since. -/
private theorem memset_gap {h s w i u} (r : RunAfter h s w i u) (R : Sub.Kept.Row)
    (closed : R.closed = true) (row : GateEffectSite) {a q nxt n len : Nat}
    (anch : R.anchors = [Sub.Kept.Span.at a []]) (live : R.live = [Sub.Kept.Span.at q []])
    (hand : R.byHand = []) (noBytes : R.bytes = []) (dead : R.dead = []) (rets : R.returns = [])
    (atQ : row.pc.toNat = q) (out : ∀ t, (row.effect t).rip.toNat = nxt)
    (ne : nxt ≠ q) (neA : nxt ≠ a) (neQA : q ≠ a) (qRet : q ≠ ReleasePC.memsetRet)
    (aRet : a ≠ ReleasePC.memsetRet) (reachedA : ReleasePC.reached a = true)
    (reachedNxt : ReleasePC.reached nxt = true) (free : noSyscallIn (R.live ++ R.anchors) = true)
    (aStos : a ∈ ReleasePC.stos)
    (notRecord : a ≠ ReleasePC.recordStos) (notFixed : ∀ site : ByteScrub, site.pc.toNat ≠ a)
    (hn : n = 8 ∨ n = 64) (hlen : q = a + len) (small : a + len < 2^64)
    (width : Control.stosWidth a = n / 8)
    (repStep : ∀ {h0 : List Edge} {e0 : Edge} {w0 : Cursor} {i0 : StepInputs},
      Invariant installed h0 e0.before w0 → Control.selected e0.before →
      e0.before.RIP.toNat = a → Engine.step P e0.before (.run i0) = .next e0.after e0.events →
      (repStosStepEffect n e0.before.RIP len (attemptState e0.before i0.bits)).Holds
        (clearRep e0.before) (clearRep e0.after) ∧
      e0.after.external = (applyWrites e0.before
        (repStosStepEffect n e0.before.RIP len (attemptState e0.before i0.bits)).writes).external)
    (at_ : s.RIP.toNat = q) :
    ∃ (h0 : List Edge) (e0 : Edge) (w0 : Cursor) (start count : Nat) (byte : UInt8),
      Invariant installed h0 e0.before w0 ∧ SourceFacts h0 e0.before ∧
      Control.selected e0.before ∧ e0.before.RIP.toNat = a ∧
      Control.StosProgress h0 e0.before (Machine.ThreadContext.capture e0.before) start count byte ∧
      Control.MemsetEntry h start count byte ∧ start = (s.regValue .rdx).toNat ∧
      (e0.before.regValue .rcx).toNat ≤ 1 ∧
      (s.regValue .rdi).toNat = (e0.before.regValue .rdi).toNat + n / 8 * (e0.before.regValue .rcx).toNat ∧
      (s.regValue .rdi).toNat ≤ start + count ∧
      s.regValue .rax = e0.before.regValue .rax ∧ s.regValue .rsi = e0.before.regValue .rsi ∧
      s.regValue .r8 = e0.before.regValue .r8 ∧
      Control.filled s start (s.regValue .rdi).toNat byte := by
  have holds := Sub.Kept.Row.holds_regs_src R closed (by simp [hand]) noBytes (by simp [dead])
    r.inv r.src
  have onQ : Sub.Kept.onSpan h (Machine.ThreadContext.capture s) (Sub.Kept.Span.at q []) :=
    ⟨by change q ≤ s.RIP.toNat; omega, by change s.RIP.toNat ≤ q; omega, List.nil_prefix⟩
  obtain ⟨h0, e0, w0, rest, i0, eq, inv0, dec, sel0, anchd, _, _, stay, no⟩ :=
    holds _ (Sub.Kept.here_capture r.on) ⟨_, by rw [live]; exact List.mem_singleton_self _, onQ⟩
  obtain ⟨sp, amem, aon⟩ := Sub.SealSite.Plain.anchored_plain rets anchd
  rw [anch] at amem
  obtain rfl := List.mem_singleton.mp amem
  have pc0 : e0.before.RIP.toNat = a := anchor_pc rfl aon
  have step0 : Engine.step P e0.before (.run i0) = .next e0.after e0.events := by
    have st := Sub.SealSite.Plain.reached_edge r.inv.reached e0 (by rw [eq]; simp)
    rwa [dec] at st
  obtain ⟨repH, repR⟩ := repStep inv0 sel0 pc0 step0
  let m0 := inv0.endpoint.refined.machine
  obtain ⟨start, count, byte, p0⟩ := m0.scrub.stos _ (Control.activeContext sel0.1 sel0.2)
    (by change e0.before.RIP.toNat ∈ _; rw [pc0]; exact aStos)
  obtain ⟨selU0, pcU0⟩ := stos_any sel0 repH repR
  have ctxPc : (Machine.ThreadContext.capture e0.before).RIP.toNat = a := pc0
  obtain ⟨st0, entry0⟩ : start = (e0.before.regValue .rdx).toNat ∧
      Control.MemsetEntry h0 start count byte := by
    rcases p0.region with ⟨e, _⟩ | ⟨site, e, _⟩ | ⟨_, st, entry⟩
    · exact absurd (ctxPc.symm.trans e) notRecord
    · exact absurd ((congrArg BitVec.toNat e).symm.trans ctxPc) (notFixed site)
    · exact ⟨st, entry⟩
  have off : ∀ edge ∈ e0 :: rest, ∀ d, edge.decision = .run d →
      edge.before.external.current = some pid1 → edge.before.RIP.toNat ≠ ReleasePC.memsetRet := by
    intro edge mem d dd cur atRet
    rcases List.mem_cons.mp mem with same | inRest
    · rw [same] at atRet
      exact aRet (pc0.symm.trans atRet)
    · obtain ⟨pre, post, cut⟩ := List.append_of_mem inRest
      have stE := Sub.SealSite.Plain.reached_edge r.inv.reached edge (by rw [eq, cut]; simp)
      rw [dd] at stE
      have selE := run_selected' cur stE
      obtain ⟨p, pmem, plo, phi, _⟩ := stay pre edge post cut _ (Sub.Kept.here_capture selE)
        (by change ReleasePC.reached edge.before.RIP.toNat = true; rw [atRet]; decide +kernel)
      change p.lo ≤ edge.before.RIP.toNat at plo
      change edge.before.RIP.toNat ≤ p.hi at phi
      rw [atRet] at plo phi
      rw [live, anch] at pmem
      simp only [List.mem_append, List.mem_singleton] at pmem
      rcases pmem with rfl | rfl
      · exact qRet (Nat.le_antisymm plo phi)
      · exact aRet (Nat.le_antisymm plo phi)
  have entryH : Control.MemsetEntry h start count byte := by
    rw [eq]; exact entry_extend entry0 off
  have bssQ : ∀ y, (0 < count ∧ start ≤ y ∧ y < start + count) → 0x408000 ≤ y ∧ y < 0x554728 := by
    rintro y ⟨pos, lo, hi⟩
    obtain ⟨blo, bhi⟩ := MemsetSrc.memset_region_bss r.inv r.src entryH pos
    omega
  have pcU0' : e0.after.RIP.toNat = q ∨ e0.after.RIP.toNat = a := by
    rcases pcU0 with e | e
    · exact .inr (by rw [e, pc0])
    · refine .inl ?_
      rw [e, pc0, Nat.mod_eq_of_lt (a := len) (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  obtain ⟨cap, bytesQ⟩ := gap_walk r.inv r.src r.on R row anch live atQ out ne neA reachedA reachedNxt free eq
    selU0 pcU0' stay no bssQ at_
  have regS (reg : X86.Syntax.Reg) : s.regValue reg = e0.after.regValue reg := by
    rw [← capture_get, cap, capture_get]
  have leave : e0.after.RIP ≠ e0.before.RIP := by
    intro e
    have ripS : s.RIP = e0.after.RIP := congrArg (·.RIP) cap
    have same := congrArg BitVec.toNat (ripS.trans e)
    rw [pc0] at same
    exact neQA (at_.symm.trans same)
  obtain ⟨rcx1, rdiE, rdiLe, raxK, rdxK, rsiK, r8K, filledE⟩ :=
    stos_exit m0 sel0 p0 leave hn (by rw [pc0]; exact width) repH repR
  refine ⟨h0, e0, w0, start, count, byte, inv0, Sub.Kept.src_prefix r.src eq, sel0, pc0, p0, entryH,
    by rw [regS, rdxK]; exact st0, rcx1, by rw [regS]; exact rdiE, by rw [regS]; exact rdiLe,
    (regS _).trans raxK, (regS _).trans rsiK, (regS _).trans r8K, ?_⟩
  intro y lo hi
  rw [regS] at hi
  rw [bytesQ y ⟨by omega, lo, by omega⟩]
  exact filledE y lo hi

/-- The progress at a memset REP entered from its `mov rcx, _`, from its registers, the bytes
filled so far and the region's BSS bound. -/
private theorem memset_progress {h s w i u} (r : RunAfter h s w i u) {start count : Nat}
    {byte : UInt8} (pcU : u.RIP.toNat = 0x406709 ∨ u.RIP.toNat = 0x40670f)
    (rdx : start = (u.regValue .rdx).toNat)
    (entry : Control.MemsetEntry (h ++ [⟨s,.run i,u,[]⟩]) start count byte)
    (fill : ∀ j < Control.stosWidth u.RIP.toNat, ((u.regValue .rax).toNat / 256^j).toUInt8 = byte)
    (lower : start ≤ (u.regValue .rdi).toNat)
    (remaining : (u.regValue .rdi).toNat + Control.stosRemaining (Machine.ThreadContext.capture u) =
      start + count)
    (noWrap : start + count < 2^64)
    (observed : Control.filled u start (u.regValue .rdi).toNat byte)
    (same : ∀ a, Control.gateByte u a = Control.gateByte s a)
    (bss : 0 < count → 0x408000 ≤ start ∧ start + count ≤ 0x554728) :
    Control.StosProgress (h ++ [⟨s,.run i,u,[]⟩]) u (Machine.ThreadContext.capture u) start count
      byte := by
  obtain ⟨t, found, _⟩ := (Option.any_eq_true _ _).mp r.on.2
  have reads : ∀ a, start ≤ a → a < start + count → (Control.gateByte u a).isSome = true := by
    intro a lo hi
    obtain ⟨blo, bhi⟩ := bss (by omega)
    rw [same]
    exact r.inv.endpoint.refined.machine.images.gateBssReadable found (by omega) (by omega)
  have cover := width_le_remaining (Machine.ThreadContext.capture u)
  change Control.stosWidth u.RIP.toNat * (u.regValue .rcx).toNat ≤ _ at cover
  refine ⟨.inr (.inr ⟨?_, rdx, entry⟩), ?_, r.target.pid1Ctx.df r.after, fill, lower, remaining,
    noWrap, observed, ?_, ?_⟩
  · change u.RIP.toNat ∈ _
    rcases pcU with e | e <;> rw [e] <;> decide
  · rintro (e | ⟨site, e⟩)
    · change u.RIP.toNat = _ at e
      rcases pcU with p | p <;> rw [p] at e <;> exact absurd e (by decide)
    · have n := congrArg BitVec.toNat e
      change u.RIP.toNat = _ at n
      rcases pcU with p | p <;> rw [p] at n <;> cases site <;> exact absurd n (by decide)
  · intro pos j lt
    change (u.regValue .rcx).toNat > 0 at pos
    change j < Control.stosWidth u.RIP.toNat at lt
    change (Control.gateByte u ((u.regValue .rdi).toNat + j)).isSome = true
    have one := Nat.mul_le_mul_left (Control.stosWidth u.RIP.toNat) (Nat.succ_le_of_lt pos)
    exact reads _ (by omega) (by omega)
  · intro a lo hi
    change (u.regValue .rdi).toNat ≤ a at lo
    exact reads a (by omega) hi

/-- memset's head `rep stosb` step. -/
private theorem headStep {h0 : List Edge} {e0 : Edge} {w0 : Cursor} {i0 : StepInputs}
    (inv0 : Invariant installed h0 e0.before w0) (sel0 : Control.selected e0.before)
    (pc0 : e0.before.RIP.toNat = 0x406704)
    (step0 : Engine.step P e0.before (.run i0) = .next e0.after e0.events) :
    (repStosStepEffect 8 e0.before.RIP 2 (attemptState e0.before i0.bits)).Holds
      (clearRep e0.before) (clearRep e0.after) ∧
    e0.after.external = (applyWrites e0.before
      (repStosStepEffect 8 e0.before.RIP 2 (attemptState e0.before i0.bits)).writes).external := by
  let m0 := inv0.endpoint.refined.machine
  have pc : e0.before.RIP = 0x406704 := BitVec.eq_of_toNat_eq (by rw [pc0]; rfl)
  have gate := m0.gateAt sel0 (by rw [pc]; decide) (by rw [pc]; decide)
  obtain ⟨ref, user, _⟩ := m0.user sel0
  have code : CodeIn (codeRange e0.before.RIP [0xf3,0xaa]) e0.before :=
    pc ▸ m0.fetch sel0 memsetAlignCode
  have stepPre : ForAllInputs (RepStosStepPre e0.before.RIP 1) (attemptState e0.before i0.bits) := by
    have ip : e0.before.RIP = Img.place_f_4066d0.pc Img.Fn.f_4066d0.code 14 := pc
    exact ip ▸ ((gate.pre (pc.symm ▸ loc_406704) i0).2.2.1 ip).1
  obtain ⟨u', run, holds, result⟩ := stosb_step user (gate.mid i0) code stepPre
  obtain ⟨rfl, _⟩ := Step.Result.next.inj (run.symm.trans step0)
  exact ⟨holds, result⟩

/-- memset's word `rep stosq` step. -/
private theorem wordsStep {h0 : List Edge} {e0 : Edge} {w0 : Cursor} {i0 : StepInputs}
    (inv0 : Invariant installed h0 e0.before w0) (sel0 : Control.selected e0.before)
    (pc0 : e0.before.RIP.toNat = 0x406709)
    (step0 : Engine.step P e0.before (.run i0) = .next e0.after e0.events) :
    (repStosStepEffect 64 e0.before.RIP 3 (attemptState e0.before i0.bits)).Holds
      (clearRep e0.before) (clearRep e0.after) ∧
    e0.after.external = (applyWrites e0.before
      (repStosStepEffect 64 e0.before.RIP 3 (attemptState e0.before i0.bits)).writes).external := by
  let m0 := inv0.endpoint.refined.machine
  have pc : e0.before.RIP = 0x406709 := BitVec.eq_of_toNat_eq (by rw [pc0]; rfl)
  have gate := m0.gateAt sel0 (by rw [pc]; decide) (by rw [pc]; decide)
  obtain ⟨ref, user, _⟩ := m0.user sel0
  have code : CodeIn (codeRange e0.before.RIP [0xf3,0x48,0xab]) e0.before :=
    pc ▸ m0.fetch sel0 memsetWordsCode
  have stepPre : ForAllInputs (RepStosStepPre e0.before.RIP 8) (attemptState e0.before i0.bits) := by
    have ip : e0.before.RIP = Img.place_f_4066d0.pc Img.Fn.f_4066d0.code 16 := pc
    exact ip ▸ ((gate.pre (pc.symm ▸ loc_406709) i0).2.2.1 ip).1
  obtain ⟨u', run, holds, result⟩ := stosq_step user (gate.mid i0) code stepPre
  obtain ⟨rfl, _⟩ := Step.Result.next.inj (run.symm.trans step0)
  exact ⟨holds, result⟩

set_option maxRecDepth 65536 in
private theorem rows_09 : All.allEntries.all (notInto [0x406706, 0x406709] [0x406709]) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem conts_09 : All.allEntries.all (contNotInto [0x406709]) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem rows_0f : All.allEntries.all (notInto [0x40670c, 0x40670f] [0x40670f]) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem conts_0f : All.allEntries.all (contNotInto [0x40670f]) = true := by
  decide +kernel

/-- Entry into memset's word `rep stosq`, from `mov rcx, rsi` at `0x406706`: the head's progress
at its last step (`memset_gap`), RCX from RSI, and the quadword fill pattern (`memset_ones`). -/
theorem stos_entry_memsetWords {h s w i u} (r : RunAfter h s w i u) (pc : u.RIP = 0x406709)
    (enter : s.RIP ≠ u.RIP) :
    ∃ start count byte, Control.StosProgress (h ++ [⟨s,.run i,u,[]⟩]) u
      (LinuxUser.Machine.ThreadContext.capture u) start count byte := by
  have ipN := enter_from r rows_09 conts_09 (by rw [pc]; rfl) enter
  have ip : s.RIP = 0x406706 := BitVec.eq_of_toNat_eq (by rw [ipN]; rfl)
  obtain ⟨h0, e0, w0, start, count, byte, inv0, src0, sel0, pc0, p0, entryH, st, _, rdiS, _,
      raxS, rsiS, r8S, filledS⟩ := memset_gap r memsetHeadGap memsetHeadGap_closed
    Census.F4066d0.row406706 (a := 0x406704) (q := 0x406706) (nxt := 0x406709) (n := 8) (len := 2)
    rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (fun site => by cases site <;> decide) (.inl rfl) rfl (by decide) (by decide) headStep ipN
  obtain ⟨eff, _⟩ := Census.F4066d0.row406706.step r.inv.endpoint.refined.machine r.on ip r.step
  have mov : u.regValue .rcx = s.regValue .rsi := by
    have e : u.regValue .rcx = _ := eff.writes
    exact e.trans rfl
  have keep := Sub.Kept.RegRows.R4066d0.reg406706 r.inv r.on (by rw [ip]; rfl) r.step
  have same (a : Nat) : Control.gateByte u a = Control.gateByte s a :=
    (WriteCensus.W4066d0.write406706 r.inv r.on ip r.step).1 a id
  have pcU : u.RIP.toNat = 0x406709 := by rw [pc]; rfl
  obtain ⟨c, cLt, ones⟩ := memset_ones inv0 src0 sel0 pc0
  have byte0 := p0.fillByte 0 (by change 0 < Control.stosWidth e0.before.RIP.toNat; rw [pc0]; decide)
  change ((e0.before.regValue .rax).toNat / 256^0).toUInt8 = byte at byte0
  rw [ones] at byte0
  have remU : Control.stosRemaining (Machine.ThreadContext.capture u) =
      8 * (u.regValue .rcx).toNat + (u.regValue .r8).toNat := by
    unfold Control.stosRemaining
    simp only [show (Machine.ThreadContext.capture u).RIP.toNat = 0x406709 from pcU]
    rfl
  have rem0 : Control.stosRemaining (Machine.ThreadContext.capture e0.before) =
      (e0.before.regValue .rcx).toNat + 8 * (e0.before.regValue .rsi).toNat +
        (e0.before.regValue .r8).toNat := by
    unfold Control.stosRemaining
    simp only [show (Machine.ThreadContext.capture e0.before).RIP.toNat = 0x406704 from pc0]
    rfl
  have total := p0.remaining
  have lower := p0.lower
  change (e0.before.regValue .rdi).toNat + _ = _ at total
  change start ≤ (e0.before.regValue .rdi).toNat at lower
  rw [rem0] at total
  have rdiU := keep .rdi (by decide)
  refine ⟨start, count, byte, memset_progress r (.inl pcU) ?_
    (entry_extend entryH (more := [⟨s,.run i,u,[]⟩]) ?_) ?_ ?_ ?_ p0.noWrap ?_ same
    (fun pos => MemsetSrc.memset_region_bss r.inv r.src entryH pos)⟩
  · rw [keep .rdx (by decide)]; exact st
  · intro edge mem _ _ _
    rw [List.mem_singleton.mp mem]
    change s.RIP.toNat ≠ _
    rw [ipN]; decide
  · intro j lt
    change j < Control.stosWidth u.RIP.toNat at lt
    rw [pcU] at lt
    change j < 8 at lt
    rw [keep .rax (by decide), raxS, ones, ones_bytes c cLt j lt]
    exact byte0
  · rw [rdiU]; omega
  · rw [remU, rdiU, mov, keep .r8 (by decide), rsiS, r8S]
    omega
  · intro y lo hi
    rw [rdiU] at hi
    rw [same]
    exact filledS y lo hi

/-- Entry into memset's tail `rep stosb`, from `mov rcx, r8` at `0x40670c`: the words' progress at
their last step (`memset_gap`) and RCX from R8. -/
theorem stos_entry_memsetTail {h s w i u} (r : RunAfter h s w i u) (pc : u.RIP = 0x40670f)
    (enter : s.RIP ≠ u.RIP) :
    ∃ start count byte, Control.StosProgress (h ++ [⟨s,.run i,u,[]⟩]) u
      (LinuxUser.Machine.ThreadContext.capture u) start count byte := by
  have ipN := enter_from r rows_0f conts_0f (by rw [pc]; rfl) enter
  have ip : s.RIP = 0x40670c := BitVec.eq_of_toNat_eq (by rw [ipN]; rfl)
  obtain ⟨h0, e0, w0, start, count, byte, _, _, _, pc0, p0, entryH, st, _, rdiS, _,
      raxS, _, r8S, filledS⟩ := memset_gap r memsetWordsGap memsetWordsGap_closed
    Census.F4066d0.row40670c (a := 0x406709) (q := 0x40670c) (nxt := 0x40670f) (n := 64) (len := 3)
    rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (fun site => by cases site <;> decide) (.inr rfl) rfl (by decide) (by decide) wordsStep ipN
  obtain ⟨eff, _⟩ := Census.F4066d0.row40670c.step r.inv.endpoint.refined.machine r.on ip r.step
  have mov : u.regValue .rcx = s.regValue .r8 := by
    have e : u.regValue .rcx = _ := eff.writes
    exact e.trans rfl
  have keep := Sub.Kept.RegRows.R4066d0.reg40670c r.inv r.on (by rw [ip]; rfl) r.step
  have same (a : Nat) : Control.gateByte u a = Control.gateByte s a :=
    (WriteCensus.W4066d0.write40670c r.inv r.on ip r.step).1 a id
  have pcU : u.RIP.toNat = 0x40670f := by rw [pc]; rfl
  have remU : Control.stosRemaining (Machine.ThreadContext.capture u) = (u.regValue .rcx).toNat := by
    unfold Control.stosRemaining
    simp only [show (Machine.ThreadContext.capture u).RIP.toNat = 0x40670f from pcU]
    rfl
  have rem0 : Control.stosRemaining (Machine.ThreadContext.capture e0.before) =
      8 * (e0.before.regValue .rcx).toNat + (e0.before.regValue .r8).toNat := by
    unfold Control.stosRemaining
    simp only [show (Machine.ThreadContext.capture e0.before).RIP.toNat = 0x406709 from pc0]
    rfl
  have total := p0.remaining
  have lower := p0.lower
  change (e0.before.regValue .rdi).toNat + _ = _ at total
  change start ≤ (e0.before.regValue .rdi).toNat at lower
  rw [rem0] at total
  have rdiU := keep .rdi (by decide)
  refine ⟨start, count, byte, memset_progress r (.inr pcU) ?_
    (entry_extend entryH (more := [⟨s,.run i,u,[]⟩]) ?_) ?_ ?_ ?_ p0.noWrap ?_ same
    (fun pos => MemsetSrc.memset_region_bss r.inv r.src entryH pos)⟩
  · rw [keep .rdx (by decide)]; exact st
  · intro edge mem _ _ _
    rw [List.mem_singleton.mp mem]
    change s.RIP.toNat ≠ _
    rw [ipN]; decide
  · intro j lt
    change j < Control.stosWidth u.RIP.toNat at lt
    rw [pcU] at lt
    change j < 1 at lt
    obtain rfl : j = 0 := by omega
    rw [keep .rax (by decide), raxS]
    exact p0.fillByte 0 (by change 0 < Control.stosWidth e0.before.RIP.toNat; rw [pc0]; decide)
  · rw [rdiU]; omega
  · rw [remU, rdiU, mov, r8S]
    omega
  · intro y lo hi
    rw [rdiU] at hi
    rw [same]
    exact filledS y lo hi

/-- An entry into a STOS PC from another instruction, by site. -/
theorem stos_entry_after {h s w i u} (r : RunAfter h s w i u) (atStos : u.RIP.toNat ∈ ReleasePC.stos)
    (enter : s.RIP ≠ u.RIP) :
    ∃ start count byte, Control.StosProgress (h ++ [⟨s,.run i,u,[]⟩]) u
      (LinuxUser.Machine.ThreadContext.capture u) start count byte := by
  have lit : ∀ {v : BitVec 64} {n : Nat}, v.toNat = n → n < 2^64 → v = BitVec.ofNat 64 n :=
    fun e lt => BitVec.eq_of_toNat_eq (by rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt])
  simp only [ReleasePC.stos, List.mem_cons, List.not_mem_nil, or_false] at atStos
  rcases atStos with e | e | e | e | e | e | e | e
  · exact stos_entry_record r (lit e (by decide)) enter
  · exact stos_entry_p256 r (lit e (by decide)) enter
  · exact stos_entry_hkdf r (lit e (by decide)) enter
  · exact stos_entry_aes r (lit e (by decide)) enter
  · exact stos_entry_terminal r (lit e (by decide)) enter
  · exact MemsetSrc.stos_entry_memsetHead r (lit e (by decide)) enter
  · exact stos_entry_memsetWords r (lit e (by decide)) enter
  · exact stos_entry_memsetTail r (lit e (by decide)) enter

/-- The active STOS progress at a STOS successor. -/
theorem stos_progress_after : StosAfter := by
  intro h s w i u r atStos
  by_cases same : s.RIP = u.RIP
  · have fixed (site : ByteScrub) (at_ : u.RIP = site.pc) :=
      fixed_stos_progress r.inv r.on site (same.trans at_) r.step at_
    have lit : ∀ {v : BitVec 64} {n : Nat}, v.toNat = n → n < 2^64 → v = BitVec.ofNat 64 n :=
      fun e lt => BitVec.eq_of_toNat_eq (by rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt])
    simp only [ReleasePC.stos, List.mem_cons, List.not_mem_nil, or_false] at atStos
    rcases atStos with e | e | e | e | e | e | e | e
    · exact stos_record_iteration_after r (same.trans (lit e (by decide))) (lit e (by decide))
    · exact fixed .p256 (lit e (by decide))
    · exact fixed .hkdf (lit e (by decide))
    · exact fixed .aes (lit e (by decide))
    · exact (r.off (same.trans (lit e (by decide)))).elim
    all_goals exact stos_memset_iteration_after r (by rw [e]; decide) same
  · exact stos_entry_after r atStos same

end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
