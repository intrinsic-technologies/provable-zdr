import ProvableZdr.Gate.Proof.Sub.MTruncate.ForkFlags
import ProvableZdr.Gate.Contracts.Cleanup.ChildFlag

/-! # ZF at the cleanup JNE `0x4005f7`

gate_cleanup's CMPB at `0x4005f0` compares PID 1's CHILD byte `0x44e000` with 0, and the JNE at
`0x4005f7` reads the result.
* The byte is 0 at every reached state. It is 0 at boot (`boot_child_flag_zero`). Only PID 1's
  `movb $1` at the child arm `0x404444` can change it (`ChildByteStep`), and PID 1
  never runs there (`parentSkipsChildArm_of`).
* Only the CMPB enters `0x4005f7`: a census sweep; it is no CALL continuation and no syscall
  return point.

So PID 1's visible context at `0x4005f7` has ZF set (`childFlagSet_of`). -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Machine X86 X86.Helpers
open X86.UserProcess X86Proofs X86Proofs.Lift CallSetup Census Census.Prov

/-- **Routed.** PID 1's CHILD byte (`0x44e000`) stays 0 on every accepted step that is
not a selected PID-1 instruction at `0x404444` (the child arm's `movb $1`). The terminal scrub at
`0x4000a7` writes 0 there. -/
def ChildByteStep (Src : List Edge → KernelState → Prop) : Prop :=
  ∀ {h s w d u es}, Invariant installed h s w → Src h s → PastSrc Src h →
    Engine.step P s d = .next u es →
    (∀ i, d = .run i → Control.selected s → s.RIP ≠ 0x404444) →
    Control.gateByte s 0x44e000 = some 0 → Control.gateByte u 0x44e000 = some 0

theorem pastSrc_of {Src : List Edge → KernelState → Prop}
    (src : ∀ {h s w}, Invariant installed h s w → Src h s) {h s w} (inv : Invariant installed h s w) :
    PastSrc Src h := by
  intro pre x tail split
  obtain ⟨v, arch⟩ := inv.prefix pre.length x (by simp [split])
  exact src (by simpa [split] using arch)

/-- PID 1's CHILD byte is 0 at every reached state. -/
theorem childByteZero_of {Src : List Edge → KernelState → Prop} (p : Pid1Entries.MainStackPremises)
    (byteStep : ChildByteStep Src) (src : ∀ {h s w}, Invariant installed h s w → Src h s)
    {h s w} (inv : Invariant installed h s w) : Control.gateByte s 0x44e000 = some 0 := by
  refine (History.historyOfInvariant (A := fun _ s => Control.gateByte s 0x44e000 = some 0)
    (fun _ loaded => Cleanup.boot_child_flag_zero loaded) ?_ inv).1
  intro h e held _ w source step
  refine byteStep source (src source) (pastSrc_of src source) step ?_ held
  intro i _ sel pc
  exact parentSkipsChildArm_of p source ⟨_, Control.activeContext sel.1 sel.2, pc⟩

/-- PID 1's visible context at boot is at `_start`. -/
theorem boot_rip {b s} (loaded : sBoot installed gateElf b = some s) {ctx : ThreadContext}
    (vis : Control.scrubContext s = some ctx) : ctx.RIP = 0x400000 := by
  have bm := boot_machine (img := Img.image) rfl loaded
  obtain ⟨ref, _, _⟩ := bm.user
  have htask : s.external.task? pid1 = some ref.task := TaskAt.lookup ref.toTaskAt
  have huser : ref.task.phase = .user := Sub.Pid1Stack.phase_user ref.user
  have sel : Control.selected s := ⟨ref.selected, by rw [htask]; simp [huser, Task.Phase.isUser]⟩
  rw [Control.activeContext sel.1 sel.2] at vis
  cases Option.some.inj vis
  exact bm.entry

private theorem syscall_jne_nat : ∀ p ∈ syscallPCs.map BitVec.toNat, p + 2 ≠ 0x4005f7 := by
  decide +kernel

private theorem syscall_jne : ∀ p ∈ syscallPCs, BitVec.add p 2 ≠ 0x4005f7 := by
  intro p mem e
  have := congrArg BitVec.toNat e
  rw [syscallRet_toNat mem] at this
  exact syscall_jne_nat _ (List.mem_map_of_mem mem) this

private theorem cont_jne : ∀ row ∈ gateCallSites, row.pc.toNat + row.form.length ≠ 0x4005f7 := by
  decide +kernel

private theorem crypto_jne : ∀ r ∈ ReleasePC.cryptoCalls, r.2.2 ∉ [0x4005f7] := by decide +kernel

set_option maxRecDepth 32768 in
private theorem sweep_jne :
    All.allEntries.all (Pid1Entries.FileAt.intoOk [0x4005f0] [0x4005f7]) = true := by
  decide +kernel

/-- The CMPB with a zero CHILD byte sets ZF. -/
theorem cmp_zero {h s w i u es} (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP = 0x4005f0) (flag : Control.gateByte s 0x44e000 = some 0)
    (step : Engine.step P s (.run i) = .next u es) : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = true := by
  obtain ⟨acc, byte⟩ := (privconst% ProvableZdr.Gate.Contracts.Cleanup.FlagBranch
    ProvableZdr.Gate.Proof.Cleanup.flag_access) active flag
  let machine := inv.endpoint.refined.machine
  obtain ⟨task, exec, _⟩ := machine.user active
  have code : ∀ x ∈ codeRange 0x4005f0 [0x80,0x3d,9,0xda,4,0,0], x ∈ Img.code := by
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x5f0 7 <;> decide +kernel
  have fetch := machine.fetch active code
  have atPc : CodeIn (codeRange s.RIP [0x80,0x3d,9,0xda,4,0,0]) s := pc ▸ fetch
  obtain ⟨bytes, low⟩ := codeAt_of_codeIn atPc (by decide) (by decide)
  have ready := (machine.gateAt active (by rw [pc]; decide) (by rw [pc]; decide)).ready
    (by rw [pc]; decide) i
  obtain ⟨u', run, _, _, _, zf'⟩ := (privconst% ProvableZdr.Gate.Contracts.Cleanup.FlagBranch
    ProvableZdr.Gate.Proof.Cleanup.flag_compare) exec i ready pc fetch
    (refusal_of_codeAt s _ (by decide) bytes low) acc byte
  cases (Step.Result.next.inj (step.symm.trans run)).1
  rw [zf']
  decide

/-- PID 1's visible context at the JNE `0x4005f7` has ZF set. -/
def ChildShown (_ : List Edge) (s : KernelState) : Prop :=
  ∀ ctx, Control.scrubContext s = some ctx → ctx.RIP = 0x4005f7 → zf ctx = true

theorem childShown_of {Src : List Edge → KernelState → Prop} (p : Pid1Entries.MainStackPremises)
    (byteStep : ChildByteStep Src) (src : ∀ {h s w}, Invariant installed h s w → Src h s)
    {h s w} (inv : Invariant installed h s w) : ChildShown h s := by
  refine (History.historyOfInvariant (A := ChildShown) (fun _ loaded ctx vis pc => ?_) ?_ inv).1
  · rw [boot_rip loaded vis] at pc
    exact absurd pc (by decide)
  intro h e held _ w source step
  obtain ⟨s, d, u, es⟩ := e
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, active⟩ := own
    intro ctx vis pc
    have selU := own_selected source active step vis
    rw [Control.activeContext selU.1 selU.2] at vis
    cases Option.some.inj vis
    change u.RIP = 0x4005f7 at pc
    by_cases f0 : s.RIP = 0x4005f0
    · exact cmp_zero source active f0 (childByteZero_of p byteStep src source) step
    rcases into_ret p [0x4005f0] [0x4005f7] sweep_jne (by decide +kernel) crypto_jne source active step
        selU (by rw [pc]; decide) with src' | ⟨f, tail, cs, urip, _⟩
    · exact (f0 (by apply BitVec.eq_of_toNat_eq; exact List.mem_singleton.mp src')).elim
    · have mem : f ∈ callStack h := by rw [cs]; exact List.mem_cons_self
      obtain ⟨_, _, _, _, _, len⟩ := callStack_origin mem
      obtain ⟨row, member, pcEq, lenEq⟩ := gateCallSite_of_length len
      have at_ : u.RIP.toNat = row.pc.toNat + row.form.length := by
        rw [urip, cont_toNat len, pcEq, lenEq]
      rw [pc] at at_
      exact (cont_jne row member at_.symm).elim
  · have mi := p.machine source
    obtain ⟨frame, _⟩ := nonPid1Frame_step Sub.Pid1Stack.handlers source mi step
      (fun i eq sel => own ⟨i, eq, sel⟩)
    intro ctx vis pc
    rcases frame.visible ctx vis with old | ⟨task, entry, v, found, carry, rfl⟩
    · exact held _ old pc
    · obtain ⟨q, site, back, _, _⟩ := entry_row mi found carry
      have rp : (entry.complete v).RIP = BitVec.add q 2 := back
      exact (syscall_jne q site (rp.symm.trans pc)).elim

/-- **`PauseSub.child_flag_set`** (`Machine/Cut/PauseSub.lean`), word for word,
from the main-stack premises and `ChildByteStep`. -/
theorem childFlagSet_of {Src : List Edge → KernelState → Prop} (p : Pid1Entries.MainStackPremises)
    (byteStep : ChildByteStep Src) (src : ∀ {h s w}, Invariant installed h s w → Src h s) :
    ∀ {h s w}, Invariant installed h s w → Control.selected s →
      s.RIP = 0x4005f7 → (StatusFlags.ofRFLAGS s.RFLAGS).ZF = true :=
  fun inv sel pc => childShown_of p byteStep src inv _ (Control.activeContext sel.1 sel.2) pc

end ProvableZdr.Gate.Proof.Sub.MTruncate
