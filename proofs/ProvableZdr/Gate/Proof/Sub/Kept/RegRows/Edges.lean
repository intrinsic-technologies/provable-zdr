import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.Base
import ProvableZdr.Gate.Contracts.CallSetup.CryptoReturnHistory

/-! # Register edges of the "kept since" engine that are not ordinary instructions

* `issue_regs`: PID 1's SYSCALL step. The saved issuing context (`Pid1Prov.savedIssueContext`)
  is at the SYSCALL's PC and has the source's registers except `rcx` and `r11`, which the
  SYSCALL instruction itself loads with the return point and RFLAGS.
* `complete_regs`: a completion. The completed context `entry.complete v` has the saved issuing
  context's registers except `rax`.
* `crypto_regs`: the return of a certified crypto call into gate text. `rbx`, `rbp`,
  `r12`–`r15` and `rsp` are those before the CALL.

Together: a SYSCALL, from its source to the resumed context, assigns only `rax`, `rcx`, `r11`;
a crypto call assigns every register except the callee-saved ones and `rsp`. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM CallSetup Census

namespace Sub.Kept

private theorem user_phase_of_isUser {p : Task.Phase} (h : p.isUser = true) : p = .user := by
  cases p <;> first | rfl | contradiction

private theorem afterSyscall_get {s : KernelState} {bits : List Bool} {r : Syntax.Reg}
    (hne1 : 1 ≠ r.fin.val) (hne11 : 11 ≠ r.fin.val) :
    (ThreadContext.capture (Syscall.afterSyscall (attemptState s bits))).get r = s.regValue r := by
  change (Syscall.afterSyscall (attemptState s bits)).GPR[r.fin.val] = s.GPR[r.fin.val]
  rw [Syscall.afterSyscall_gpr, Vector.getElem_set_ne _ _ hne11, Vector.getElem_set_ne _ _ hne1]

private theorem afterSyscall_rcx (s : KernelState) (bits : List Bool) :
    (SyscallEntry.returnPoint ⟨ThreadContext.capture (Syscall.afterSyscall (attemptState s bits))⟩).rip =
      BitVec.add s.RIP 2 := by
  change (Syscall.afterSyscall (attemptState s bits)).GPR[1] = BitVec.add (attemptState s bits).RIP 2#64
  rw [Syscall.afterSyscall_gpr, Vector.getElem_set_ne _ _ (by decide : (11 : Nat) ≠ 1), Vector.getElem_set_self]

/-- A SYSCALL issue keeps PID 1's registers in the saved issuing context: the call PID 1 carries
after its SYSCALL step has its issuing context at the SYSCALL's PC, with every register of the
source except `rcx` and `r11`. -/
theorem issue_regs {h s w i u es} (inv : Invariant installed h s w) (active : Control.selected s)
    (site : s.RIP ∈ syscallPCs) (run : Engine.step P s (.run i) = .next u es)
    {task : Task} {entry : SyscallEntry} (found : u.external.task? pid1 = some task)
    (carries : Coverage.Carries task.phase entry) :
    (Pid1Prov.savedIssueContext entry).RIP = s.RIP ∧
      ∀ reg, reg ∉ [Syntax.Reg.rcx, .r11] →
        (Pid1Prov.savedIssueContext entry).get reg = s.regValue reg := by
  have m := inv.endpoint.refined.machine
  let check (n : Nat) := let off := n - 0x400000
    decide (chunkedRead Img.textSection.bytes off 2 = [0x0f, 0x05] ∧ off + 2 ≤ Img.textSection.bytes.size ∧
      Img.textSection.address + BitVec.ofNat 64 off = BitVec.ofNat 64 n ∧
      0x400000 ≤ n ∧ n < 0x407000 ∧ n ∉ ReleasePC.repeatString)
  have checked : (syscallPCs.map BitVec.toNat).all check = true := by decide +kernel
  have ⟨bytes, bounds, base, lo, hi, single⟩ := of_decide_eq_true
    (show decide _ = true from List.all_eq_true.mp checked _ (List.mem_map.mpr ⟨_, site, rfl⟩))
  have text := Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) _ 2 bytes (by decide) bounds (by simpa using base)
  obtain ⟨ref, _, _⟩ := m.user active
  obtain ⟨encoded, bound⟩ := codeAt_of_codeIn (m.fetch active text) (by decide) (by decide)
  have setup := m.syscall active
  have ran := Syscall.engineStep_syscall s pid1 ref.task i active.1 (TaskAt.lookup ref.toTaskAt)
    (user_phase_of_isUser ref.user) ref.spacePresent ((m.gateAt active lo hi).ready single i)
    setup.lstar setup.sce encoded bound
  cases (Step.Result.next.inj (ran.symm.trans run)).1
  have htask : (Syscall.pending s pid1 ref.task i.bits).external.task? pid1 =
      some { ref.task with phase := .syscall (Syscall.entryOf (attemptState s i.bits)) } := by
    simp [Syscall.pending, Syscall.entryOf, task?_setTask]
  rw [htask] at found
  cases Option.some.inj found
  have hentry : entry = Syscall.entryOf (attemptState s i.bits) := by
    rcases carries with same | ⟨_, same⟩ | ⟨_, same⟩
    · have same' : Task.Phase.syscall (Syscall.entryOf (attemptState s i.bits)) = .syscall entry := same
      exact (Task.Phase.syscall.inj same').symm
    · have same' : Task.Phase.syscall (Syscall.entryOf (attemptState s i.bits)) = .blocked entry _ := same
      cases same'
    · have same' : Task.Phase.syscall (Syscall.entryOf (attemptState s i.bits)) = .interrupted entry _ := same
      cases same'
  subst hentry
  refine ⟨?_, fun reg hreg => ?_⟩
  · change BitVec.sub (SyscallEntry.returnPoint
      ⟨ThreadContext.capture (Syscall.afterSyscall (attemptState s i.bits))⟩).rip 2 = s.RIP
    rw [afterSyscall_rcx]
    exact BitVec.add_sub_cancel _ _
  · have h1 : 1 ≠ reg.fin.val := fun eq =>
      hreg (reg_eq_of_fin (a := .rcx) eq ▸ List.mem_cons_self)
    have h11 : 11 ≠ reg.fin.val := fun eq =>
      hreg (reg_eq_of_fin (a := .r11) eq ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    exact afterSyscall_get h1 h11

/-- A syscall completion assigns only `rax`: the completed context, which PID 1 resumes (or parks
with), has the saved issuing context's value of every other register. In particular `rcx` and
`r11` keep the return point and RFLAGS the SYSCALL loaded. -/
theorem complete_regs (entry : SyscallEntry) (v : BitVec 64) (reg : Syntax.Reg)
    (hreg : reg ≠ .rax) :
    (entry.complete v).get reg = (Pid1Prov.savedIssueContext entry).get reg := by
  simp only [SyscallEntry.complete, Pid1Prov.savedIssueContext, ThreadContext.get, ThreadContext.set]
  exact Vector.getElem_set_ne _ _ (fun eq => hreg (reg_eq_of_fin (a := reg) (b := .rax) eq.symm))

section CryptoReturn

local instance : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings 0

/-- A certified crypto call keeps the callee-saved registers and the stack pointer, stated for
the parts of `Control.LiveCrypto`: when PID 1, inside the call `e`, steps back into gate text, it
is at the continuation of `e`, with the `rbx`, `rbp`, `r12`–`r15` and `rsp` of the source of
`e`. -/
theorem crypto_regs_of {h s w i u es} {pre : List Edge} {e : Edge} {tail : List Edge}
    {im : CryptoImage} {ret : Nat} (inv : Invariant installed h s w)
    (split : h = pre ++ e :: tail) (call : CryptoCall im e ret)
    (c : CertifiedInvocation im e ret) {r : RamState} {n : Nat}
    (path : LinuxUserProofs.Bridge.Path c.boundary n r c.final)
    (active : c.live r s) (selected : s.external.current = some pid1)
    (step : Engine.step P s (.run i) = .next u es)
    (lo : 0x400000 ≤ u.RIP.toNat) (hi : u.RIP.toNat < 0x407000) :
    u.RIP.toNat = ret ∧
      ∀ reg ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15, .rsp],
        u.regValue reg = e.before.regValue reg := by
  have form := c.cert.covered active selected
  have done : CryptoBridge.Done pid1 c.boundary c.watch c.final u := by
    cases path with
    | next first rest =>
      obtain ⟨z, ordinary, next⟩ := c.cert.advance active selected form first i
      obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ordinary.step)
      have current := ((c.ownFrame active ordinary).tables.project KernelData.current
        (fun _ _ => rfl)).trans selected
      have here := (c.active next current).1.rip
      obtain ⟨bytes, site, _⟩ := c.formBytes (c.cert.covered next current)
      have range : im.text.base + im.text.lengths.size ≤ 0x400000 ∨ 0x408000 ≤ im.text.base := by
        cases im <;> decide +kernel
      obtain ⟨off, bound, location, _, _⟩ := site
      rw [here] at location
      change u.RIP.toNat = im.text.base + off at location
      omega
    | last lastStep =>
      obtain ⟨z, ordinary, done⟩ := c.cert.finish active selected form lastStep i
      obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ordinary.step)
      exact done
  have pc := (congrArg BitVec.toNat done.pc).trans c.returnPC
  have hget : h[pre.length]? = some e := by rw [split]; simp
  obtain ⟨old, invPre⟩ := inv.prefix pre.length e hget
  rw [split, List.take_left] at invPre
  have push := CallSetup.call_push invPre.endpoint.refined.machine call
  have current : e.after.external.current = some pid1 := by
    rw [push.tables]
    exact (CallSetup.active call).1
  obtain ⟨view, _⟩ := Crypto.invocationEntry c current
  refine ⟨pc, fun g mem => ?_⟩
  by_cases hsp : g = .rsp
  · subst hsp
    exact done.sp.trans c.returnSP
  · have saved : g ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      rcases mem with h | h | h | h | h | h | h
      all_goals first | exact absurd h hsp | simp [h]
    calc
      u.regValue g = c.final.regValue g := congrArg (fun regs => regs[g.fin.val]) done.regs.symm
      _ = c.ram.regValue g := c.calleeSaved g saved
      _ = e.after.regValue g := view.registers g
      _ = e.before.regValue g := BitVec.toNat_inj.mp (push.registers g hsp)

end CryptoReturn

end Sub.Kept
end ProvableZdr.Gate.Proof
