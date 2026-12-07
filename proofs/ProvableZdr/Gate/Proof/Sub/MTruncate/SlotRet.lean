import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotDispatch
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotSwitch
import ProvableZdr.Gate.Contracts.CallSetup.RetStep
import ProvableZdr.Gate.Proof.Launch.AttemptMonitorHistory

/-! A RET from a plain PC that lands on a special PC returns from a kill CALL, and the kill
carrier still holds the child: the kill wrapper keeps it (`wrapperFrame`), and at the CALL the
kill observer names the outstanding child (`KillCut.call`). The other special continuations are
gate_cleanup's (dead: no child was live at the CALL, and close, open and clock_nanosleep complete
no fork or wait4) and the fork and wait4 wrappers' (their RETs are special PCs). -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge CallSetup Census Census.Prov
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift

/-- The invariant at every proper prefix. -/
def Earlier (h : List Edge) : Prop := ∀ p x t, h = p ++ x :: t → G p x.before

theorem call_none_of_run {e : Edge} {i : StepInputs} (d : e.decision = .run i) : e.call = none := by
  cases c : e.call with
  | none => rfl
  | some c' =>
    rcases Contracts.Attempt.call_cases c with ⟨a, d', _⟩ | ⟨a, d'⟩ <;> rw [d] at d' <;> cases d'

theorem machines_of_archive {h : List Edge} (archive : FrameArchive h) : ∀ x ∈ h, MachineInv x.before := by
  intro x mem
  obtain ⟨p, t, split⟩ := List.append_of_mem mem
  exact (archive p x t split).1

/-- The registers the invariant reads survive a gate RET. -/
theorem ret_keeps {h s i u es} (m : Control.MachineControl h s) (on : Control.selected s)
    (ret : Pid1Phase.RetSuccessor s) (run : Engine.step P s (.run i) = .next u es)
    (g : Reg) (hr : g ∈ [(.rax : Reg), .rbx, .rbp, .r12, .r13, .r14, .r15]) : u.regValue g = s.regValue g := by
  obtain ⟨lo,hi,opcode⟩ := ret
  have gate := m.gateAt on lo hi
  obtain ⟨r,mem,atPC⟩ := List.mem_map.mp (measured_ret_in_table lo hi (gate_reached_of_gateInstruction gate) opcode)
  have chk := List.all_eq_true.mp (privconst% ProvableZdr.Gate.Contracts.CallSetup.RetStep ProvableZdr.Gate.Proof.CallSetup.fetched)
    _ (List.mem_map.mpr ⟨r,mem,congrArg BitVec.toNat atPC⟩)
  change decide (chunkedRead Img.textSection.bytes (s.RIP.toNat-0x400000) 1 = [0xc3] ∧
    s.RIP.toNat-0x400000+1 ≤ Img.textSection.bytes.size ∧
    Img.textSection.address + BitVec.ofNat 64 (s.RIP.toNat-0x400000) = BitVec.ofNat 64 s.RIP.toNat ∧
    s.RIP.toNat ∉ ReleasePC.repeatString ∧ gatePopsFrame s.RIP.toNat = true) = true at chk
  simp only [BitVec.ofNat_toNat,decide_eq_true_eq] at chk
  obtain ⟨bytes,bounds,place,single,_⟩ := chk
  have pre := r.pre gate atPC.symm i
  obtain ⟨task,live,_⟩ := m.user on
  have fetch := m.fetch on (Lift.codeRange_sub_section (sections := Img.sections)
    (s := Img.textSection) (by simp [Img.sections]) _ 1 bytes (by decide) bounds place)
  obtain ⟨code,low⟩ := codeAt_of_codeIn fetch (by decide) (by decide)
  obtain ⟨_,actual,_,holds,_⟩ := engineStep_of_stepExact s pid1 task i live (gate.ready single i)
    (StepEffectAt.of_models (fun _ => ret_effect_step_data s.RIP) _ _)
    (StepExactAt.of_models (fun _ => ret_effect_exact_data s.RIP) _ _) fetch pre
    (refusal_of_codeAt s [0xc3] (by decide) code low)
  cases (Step.Result.next.inj (actual.symm.trans run)).1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact holds.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl
  · exact holds.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl
  · exact holds.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl
  · exact holds.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl
  · exact holds.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
  · exact holds.agrees.agree (.reg 14) (of_decide_eq_true rfl) rfl
  · exact holds.agrees.agree (.reg 15) (of_decide_eq_true rfl) rfl

private theorem call_sites_small : ∀ row ∈ gateCallSites, row.pc.toNat < 0x407000 ∧ row.form.length ≤ 6 := by
  decide +kernel

theorem cont_toNat {f : CallFrame} (len : gateCallLength f.edge.before.RIP.toNat = some f.length) :
    f.continuation.toNat = f.edge.before.RIP.toNat + f.length := by
  obtain ⟨row, member, pc, l⟩ := gateCallSite_of_length len
  obtain ⟨small, short⟩ := call_sites_small row member
  unfold CallFrame.continuation
  have key : (BitVec.add (n := 64) f.edge.before.RIP (BitVec.ofNat 64 f.length)).toNat =
      (f.edge.before.RIP.toNat + (BitVec.ofNat 64 f.length).toNat) % 2^64 := BitVec.toNat_add _ _
  rw [key, BitVec.toNat_ofNat, pc, ← l]
  rw [Nat.mod_eq_of_lt (show row.form.length < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]

/-- At a kill CALL the observer names the outstanding child. -/
theorem kill_rdi {h s w} {tid : Tid} (inv : Invariant installed h s w) (on : Control.selected s)
    (pc : s.RIP.toNat ∈ ReleasePC.killCalls) (out : outstandingChild h = some tid) :
    s.regValue .rdi = tidV tid := by
  obtain ⟨i, q, t', act, att, elig, child, _, _, arg, _⟩ := inv.endpoint.refined.kill.call on pc
  have eq := Launch.outstandingChild_eq_active installed h inv.endpoint.monitor
  rw [out] at eq
  simp only [Launch.activeChild, act, att, Option.bind_some, elig.2.1, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, child, Option.some.injEq] at eq
  rw [arg, eq]
  rfl

/-- Close, open_once and clock_nanosleep complete no fork or wait4. -/
theorem quiet_rows {b : Nat × List Census.Prov.Instruction} (n57 : b.1 ≠ 0x400214) (n61 : b.1 ≠ 0x400270)
    {body : List Edge}
    (rows : ∀ x ∈ body, ∀ c, x.call = some c → c.tid = pid1 → (b.1, c.nr) ∈ Coverage.syscallRows) :
    ∀ y ∈ body, ∀ c, y.call = some c → c.tid = pid1 → c.nr ≠ 57 ∧ c.nr ≠ 61 := by
  intro y mem c call who
  have row := rows y mem c call who
  constructor
  · intro eq; rw [eq] at row; exact n57 (fork_row row)
  · intro eq; rw [eq] at row; exact n61 (wait_row row)

/-- A child live after a RET out of a quiet wrapper was live at the CALL. -/
theorem live_at_call {pre preC body : List Edge} {e x : Edge} {tid : Tid}
    (split : pre = preC ++ x :: body) (first : x.call = none) (ecall : e.call = none)
    (quiet : ∀ y ∈ body, ∀ c, y.call = some c → c.tid = pid1 → c.nr ≠ 57 ∧ c.nr ≠ 61)
    (live : Live (pre ++ [e]) tid) : Live preC tid := by
  apply live_quiet (body := body ++ [e]) first _ (by rw [split] at live; simpa using live)
  intro y mem c call who
  rcases List.mem_append.mp mem with inner | single
  · exact quiet y inner c call who
  · rw [List.mem_singleton.mp single, ecall] at call; cases call

/-- The CALL's frame: the invariant at the CALL's prefix sees PID 1 at the CALL. -/
private theorem at_call {Src : List Edge → KernelState → Prop} {pre : List Edge} {s : KernelState}
    {f : CallFrame} {tail : List CallFrame} {b : Nat × List Census.Prov.Instruction} {p : Nat}
    (listed : b ∈ slotWrappers) (hist : Hist Src pre s) (cs : callStack pre = f :: tail)
    (site : f.edge.before.RIP.toNat = p) (plen : gateCallLength p = some 5)
    (dest : relativeBranchAt p = some (wrapperEntryPC b)) :
    (∀ ctx, Control.scrubContext s = some ctx → inWrapper b ctx.RIP ∧ keptRegs f.edge.before ctx) ∧
    ∃ preC body, pre = preC ++ f.edge :: body ∧ f.edge.call = none ∧ Control.selected f.edge.before ∧
      Hist Src preC f.edge.before ∧
      ∀ x ∈ body, ∀ c, x.call = some c → c.tid = pid1 → (b.1, c.nr) ∈ Coverage.syscallRows := by
  obtain ⟨w, inv⟩ := hist.inv
  have head : (callStack pre).head? = some f := by rw [cs]; rfl
  obtain ⟨vis, preC, body, split, rows⟩ := wrapperFrame listed inv (machines_of_archive hist.archive) head
    (by rw [site]; exact plen) (by rw [site]; exact dest)
  obtain ⟨_, i, d, on, _, _⟩ := callStack_origin (List.mem_of_head? head)
  exact ⟨vis, preC, body, split, call_none_of_run d, on, hist.prefix split, rows⟩

private theorem ret_kill {Src : List Edge → KernelState → Prop} {pre : List Edge} {e : Edge} {i : StepInputs}
    {tid : Tid} {head : Option CallFrame} {f : CallFrame} {tail : List CallFrame} {p : Nat} {r : Reg}
    (hist : Hist Src pre e.before) (earlier : Earlier pre) (on : Control.selected e.before)
    (ret : Pid1Phase.RetSuccessor e.before) (run : Engine.step P e.before (.run i) = .next e.after e.events)
    (ecall : e.call = none) (cs : callStack pre = f :: tail) (urip : e.after.RIP = f.continuation)
    (len : gateCallLength f.edge.before.RIP.toNat = some f.length) (site : f.edge.before.RIP.toNat = p)
    (plen : gateCallLength p = some 5)
    (dest : relativeBranchAt p = some (wrapperEntryPC (0x400295, Wrappers.pre400295)))
    (killing : p ∈ ReleasePC.killCalls) (kc : killCall p = some r) (cc : carrier (p+5) = some r)
    (kq : killCall (p+5) = none) (dq : rdiTid (p+5) = false) (z1 : p+5 ≠ 0x40060e) (z0 : p+5 ≠ 0x40061e)
    (deadQ : deadPC (p+5) = false) (tq : tailPC (p+5) = false) (fq : forkPC (p+5) = false)
    (rs : r ∈ slotPreserved) (rk : r ∈ [(.rax : Reg), .rbx, .rbp, .r12, .r13, .r14, .r15])
    (live : Live (pre ++ [e]) tid) (mem : Mem e.after tid) :
    CtxPos head e.after tid (LinuxUser.Machine.ThreadContext.capture e.after) := by
  obtain ⟨w, inv⟩ := hist.inv
  obtain ⟨vis, preC, body, split, first, onC, histC, rows⟩ := at_call (by decide) hist cs site plen dest
  have liveC := live_at_call split first ecall (quiet_rows (by decide) (by decide) rows) live
  obtain ⟨v, invC⟩ := histC.inv
  have pos := (earlier preC f.edge body split).ctx tid liveC _ (Control.activeContext onC.1 onC.2)
  have F : Facts p tid (LinuxUser.Machine.ThreadContext.capture f.edge.before) := site ▸ pos.facts
  have rdi := kill_rdi invC onC (site ▸ killing) liveC.1
  have atCall : f.edge.before.regValue r = tidV tid := by
    rw [← capture_get, ← F.kill r kc, capture_get, rdi]
  have kept := (vis _ (Control.activeContext on.1 on.2)).2 r rs
  rw [capture_get] at kept
  have flen : f.length = 5 := Option.some.inj (len.symm.trans (site ▸ plen))
  have upc : (LinuxUser.Machine.ThreadContext.capture e.after).RIP.toNat = p + 5 := by
    change e.after.RIP.toNat = p + 5
    rw [urip, cont_toNat len, site, flen]
  refine ctxPos_mem (p+5) upc deadQ tq fq mem (facts_carrier cc ?_ kq dq z1 z0)
  rw [capture_get, ret_keeps inv.endpoint.refined.machine on ret run r rk, kept, atCall]

private theorem ret_dead {Src : List Edge → KernelState → Prop} {pre : List Edge} {e : Edge}
    {tid : Tid} {f : CallFrame} {tail : List CallFrame} {p : Nat} {b : Nat × List Census.Prov.Instruction}
    (listed : b ∈ slotWrappers) (n57 : b.1 ≠ 0x400214) (n61 : b.1 ≠ 0x400270)
    (hist : Hist Src pre e.before) (earlier : Earlier pre) (ecall : e.call = none)
    (cs : callStack pre = f :: tail) (site : f.edge.before.RIP.toNat = p) (plen : gateCallLength p = some 5)
    (dest : relativeBranchAt p = some (wrapperEntryPC b)) (dead : deadPC p = true)
    (live : Live (pre ++ [e]) tid) : False := by
  obtain ⟨_, preC, body, split, first, onC, _, rows⟩ := at_call listed hist cs site plen dest
  have liveC := live_at_call split first ecall (quiet_rows n57 n61 rows) live
  have pos := (earlier preC f.edge body split).ctx tid liveC _ (Control.activeContext onC.1 onC.2)
  have alive := pos.alive
  change deadPC f.edge.before.RIP.toNat = false at alive
  rw [site, dead] at alive
  cases alive

private theorem ret_inner {Src : List Edge → KernelState → Prop} {pre : List Edge} {e : Edge}
    {f : CallFrame} {tail : List CallFrame} {p : Nat} {b : Nat × List Census.Prov.Instruction}
    (listed : b ∈ slotWrappers) (hist : Hist Src pre e.before) (on : Control.selected e.before)
    (cs : callStack pre = f :: tail) (site : f.edge.before.RIP.toNat = p) (plen : gateCallLength p = some 5)
    (dest : relativeBranchAt p = some (wrapperEntryPC b))
    (body : ∀ x ∈ b.2.map Census.Prov.Instruction.pc, special x = true) (issue : special b.1 = true)
    (back : special (retPC b).toNat = true) (plain : special e.before.RIP.toNat = false) : False := by
  obtain ⟨vis, _⟩ := at_call listed hist cs site plen dest
  have inside := (vis _ (Control.activeContext on.1 on.2)).1
  change inWrapper b e.before.RIP at inside
  rcases inside with pre | iss | ret
  · rw [body _ pre] at plain; cases plain
  · rw [iss, issue] at plain; cases plain
  · rw [ret, back] at plain; cases plain

/-- A RET from a plain PC onto a special PC. -/
theorem ret_special {Src : List Edge → KernelState → Prop} {pre : List Edge} {e : Edge} {i : StepInputs}
    {tid : Tid} {head : Option CallFrame}
    (hist : Hist Src pre e.before) (earlier : Earlier pre)
    (lf : LiveFrames pre e.before) (ss : StackAndSwitch pre e.before)
    (d : e.decision = .run i) (on : Control.selected e.before)
    (run : Engine.step P e.before (.run i) = .next e.after e.events)
    (plain : special e.before.RIP.toNat = false)
    (ret : Pid1Phase.RetSuccessor e.before) (rip : e.after.RIP = stackTop e.before)
    (hit : special e.after.RIP.toNat = true)
    (live : Live (pre ++ [e]) tid) (mem : Mem e.after tid) :
    CtxPos head e.after tid (LinuxUser.Machine.ThreadContext.capture e.after) := by
  obtain ⟨w, inv⟩ := hist.inv
  obtain ⟨f, tail, cs, urip, len⟩ := ret_frame inv lf ss on ret rip
  have ecall := call_none_of_run d
  have site := ret_site len (by rw [← cont_toNat len, ← urip]; exact hit)
  simp only [retSites, List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with s | s | s | s | s | s | s | s | s | s | s | s
  · exact ret_kill (p := 0x40041a) (r := .r14) hist earlier on ret run ecall cs urip len s
      (by decide +kernel) (by decide +kernel) (by decide) rfl rfl rfl rfl (by decide) (by decide) rfl rfl rfl
      (by decide) (by decide) live mem
  · exact ret_kill (p := 0x400623) (r := .rbx) hist earlier on ret run ecall cs urip len s
      (by decide +kernel) (by decide +kernel) (by decide) rfl rfl rfl rfl (by decide) (by decide) rfl rfl rfl
      (by decide) (by decide) live mem
  · exact ret_kill (p := 0x403860) (r := .r13) hist earlier on ret run ecall cs urip len s
      (by decide +kernel) (by decide +kernel) (by decide) rfl rfl rfl rfl (by decide) (by decide) rfl rfl rfl
      (by decide) (by decide) live mem
  · exact ret_kill (p := 0x40399c) (r := .r15) hist earlier on ret run ecall cs urip len s
      (by decide +kernel) (by decide +kernel) (by decide) rfl rfl rfl rfl (by decide) (by decide) rfl rfl rfl
      (by decide) (by decide) live mem
  · exact (ret_dead (b := (0x400232, Wrappers.pre400232)) (by decide) (by decide) (by decide) hist earlier
      ecall cs s (by decide +kernel) (by decide +kernel) rfl live).elim
  · exact (ret_dead (b := (0x400232, Wrappers.pre400232)) (by decide) (by decide) (by decide) hist earlier
      ecall cs s (by decide +kernel) (by decide +kernel) rfl live).elim
  · exact (ret_dead (b := (0x400232, Wrappers.pre400232)) (by decide) (by decide) (by decide) hist earlier
      ecall cs s (by decide +kernel) (by decide +kernel) rfl live).elim
  · exact (ret_dead (b := (0x4003e6, Wrappers.pre4003e6)) (by decide) (by decide) (by decide) hist earlier
      ecall cs s (by decide +kernel) (by decide +kernel) rfl live).elim
  · exact (ret_dead (b := (0x4003e6, Wrappers.pre4003e6)) (by decide) (by decide) (by decide) hist earlier
      ecall cs s (by decide +kernel) (by decide +kernel) rfl live).elim
  · exact (ret_dead (b := (0x400349, Wrappers.pre400349)) (by decide) (by decide) (by decide) hist earlier
      ecall cs s (by decide +kernel) (by decide +kernel) rfl live).elim
  · exact (ret_inner (b := (0x400214, Wrappers.pre400214)) (by decide) hist on cs s (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) plain).elim
  · exact (ret_inner (b := (0x400270, Wrappers.pre400270)) (by decide) hist on cs s (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) plain).elim

end ProvableZdr.Gate.Proof.Sub.MTruncate
