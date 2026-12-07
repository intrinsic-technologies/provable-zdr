import ProvableZdr.Gate.Proof.Pid1Prov.LoopLocal
import ProvableZdr.Gate.Proof.Pid1Prov.Wait4Rows
import ProvableZdr.Gate.Proof.Pid1Prov.WaitStatus

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86.Syntax CallSetup Census Census.Prov

namespace Wait4Selector

private def bounded (v : BitVec 64) : Prop := 1 < v.toNat ∧ v.toNat < pidMaxLimit

private def fact (l : Lane) (ctx : ThreadContext) : Prop :=
  if ctx.RIP.toNat = l.kill then ctx.get .rdi = ctx.get l.carrier else bounded (ctx.get l.carrier)

private abbrev History (h : List Edge) (_s : KernelState) := PriorTransfers h ∧ FrameArchive h

private theorem killTarget {h s w} (inv : Invariant installed h s w) (on : Control.selected s)
    (site : s.RIP.toNat ∈ ReleasePC.killCalls) : bounded (s.regValue .rdi) := by
  obtain ⟨_,_,tid,_,_,_,_,lo,hi,eq,_⟩ := inv.endpoint.refined.kill.call on site
  unfold bounded
  rw [eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show tid.val < 2^64 by unfold pidMaxLimit at hi; omega)]
  exact ⟨lo,hi⟩

private theorem captureGet (s : KernelState) (r : Reg) : (ThreadContext.capture s).get r = s.regValue r := by
  cases r <;> rfl

set_option maxRecDepth 8192 in
private theorem carrierAtCall (l : Lane) {h s w} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (archive : FrameArchive h) (sel : Control.selected s) (here : s.RIP.toNat = l.waitCall) :
    bounded (s.regValue l.carrier) := by
  have ingress : LoopIngress l.pcs l.sources := by cases l <;> decide +kernel
  have result := loopInvariantFromArchive (fact l) History (fun a => a.2)
    (fun {g t pre e tail} a cut => show History pre e.before from
      ⟨fun {p x rest} span => a.1 (pre := p) (post := rest ++ e :: tail) (by simp [cut,span]),
       fun p x rest span => a.2 p x (rest ++ e :: tail) (by simp [cut,span])⟩) ingress
  have bound : fact l (ThreadContext.capture s) := by
    apply result _ _ inv ⟨past,archive⟩ (Control.activeContext sel.1 sel.2)
      (show s.RIP.toNat ∈ l.pcs by rw [here]; simp [Lane.pcs])
    · intro g t v i u es prior _ on source target link old step
      change t.RIP.toNat ∈ l.sources at source
      change u.RIP.toNat ∈ l.pcs at target
      change (if u.RIP.toNat = l.kill then _ else _)
      by_cases atKill : u.RIP.toNat = l.kill
      · rw [ite_eq_left atKill]
        have preds : ∀ p ∈ (previousStart l.kill).toList ++ gateDirectSources l.kill, p = l.move := by
          cases l <;> decide +kernel
        have from_ := preds t.RIP.toNat (atKill ▸ List.mem_append.mpr link)
        have op := seed l prior.endpoint.refined.machine on (by rw [← from_]; simp) step
        have kept : l.carrier ≠ .rdi := by cases l <;> decide
        change u.regValue .rdi = u.regValue l.carrier
        rw [op .rdi,op l.carrier,ite_eq_left rfl,ite_eq_right kept]
        rfl
      · rw [ite_eq_right atKill]
        by_cases first : t.RIP.toNat = l.move
        · have afterMove : ∀ n ∈ l.pcs, l.move ∈ (previousStart n).toList ++ gateDirectSources n → n = l.kill := by
            cases l <;> decide +kernel
          exact (atKill (afterMove _ target (first ▸ List.mem_append.mpr link))).elim
        by_cases call : t.RIP.toNat = l.kill
        · have measured : gateCallLength l.kill = some 5 ∧ relativeBranchAt l.kill = some 0x400280 := by
            cases l <;> decide +kernel
          have next := (Receive.direct_call_exec prior.endpoint.refined.machine on (call ▸ measured.1)
            (call ▸ measured.2) step).2.2.2.1
          have away : 0x400280 ∉ l.pcs := by cases l <;> decide
          rw [next] at target
          exact (away target).elim
        have body : t.RIP.toNat ∈ l.body := by simpa [Lane.sources,first,call] using source
        have was := old (by simp [Lane.pcs,body])
        have keep := bodyKeeps l prior.endpoint.refined.machine on body step
        simpa only [fact,show (ThreadContext.capture t).RIP.toNat ≠ l.kill from call, ite_false,captureGet,keep] using was
    · intro g t v prior _ on b
      dsimp only
      intro inA inB len adj _ regs old
      have only : ∀ p ∈ l.pcs, gateCallLength p = some 5 → ∀ n ∈ l.pcs,
          previousStart n = some p → p = l.kill ∧ n ≠ l.kill := by cases l <;> decide +kernel
      obtain ⟨atKill,afterKill⟩ := only _ inA len _ inB adj
      have measured : l.kill ∈ ReleasePC.killCalls := by cases l <;> decide
      have reg : l.carrier ∈ wrapperPreserved := by cases l <;> decide
      change fact l (ThreadContext.capture t) at old
      have copied : t.regValue .rdi = t.regValue l.carrier := by
        simpa only [fact,show (ThreadContext.capture t).RIP.toNat = l.kill from atKill,ite_true,captureGet] using old
      simp only [fact,afterKill,ite_false,regs l.carrier reg,captureGet,← copied]
      exact killTarget prior on (atKill ▸ measured)
  have diff : l.waitCall ≠ l.kill := by cases l <;> decide
  simpa only [fact,show (ThreadContext.capture s).RIP.toNat ≠ l.kill from here ▸ diff,ite_false,captureGet] using bound

private def waitSetup (l : Lane) : Nat × List Census.Prov.Instruction :=
  (l.waitCall,[⟨l.body.getLast!,l.waitCall,.rdi,.copy l.carrier⟩])

private theorem certified (l : Lane) : ∀ op ∈ (waitSetup l).2, op.Certified := by
  intro op hit
  obtain rfl := List.mem_singleton.mp hit
  cases l
  · exact ⟨assignGate F400400.row400443 .rdi (.copy .r14) (fun _ _ _ eff => eff.writes),F400400.step400443⟩
  · exact ⟨assignGate F4005f0.row400640 .rdi (.copy .rbx) (fun _ _ _ eff => eff.writes),F4005f0.step400640⟩
  · exact ⟨assignFast F4011a0P10.row403892 .rdi (.copy .r13) (fun _ _ _ eff => eff.writes),F4011a0P10.step403892⟩
  · exact ⟨assignFast F4011a0P10.row4039bf .rdi (.copy .r15) (fun _ _ _ eff => eff.writes),F4011a0P10.step4039bf⟩

private theorem waitArgument (l : Lane) {h s w} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (archive : FrameArchive h) (machines : ∀ e ∈ h, MachineInv e.before)
    (on : Control.selected s) (ip : s.RIP.toNat = l.waitCall) : bounded (s.regValue .rdi) := by
  have protectedSetup : ProtectedSetup (waitSetup l) := by cases l <;> decide +kernel
  obtain ⟨_,_,entrance,_,_,values⟩ := registersFromSetup protectedSetup (certified l) inv past machines on ip
  have arg := values .rdi
  have reg := values l.carrier
  have same : s.regValue .rdi = s.regValue l.carrier := by cases l <;> exact arg.trans reg.symm
  rw [same]
  exact carrierAtCall l inv past archive on ip

private theorem selector {h s w} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (archive : FrameArchive h) (machines : ∀ e ∈ h, MachineInv e.before)
    (on : Control.selected s) (pc : s.RIP = 0x400270) : bounded (s.regValue .rdi) := by
  let block := (0x400270,Wrappers.pre400270)
  obtain ⟨start,⟨f,head,_,site,_,keep⟩,values⟩ :=
    callerAtIssue (b := block) (by decide +kernel) (by decide) inv past machines on (by rw [pc]; rfl)
  have callers : gateDirectSources (wrapperEntryPC block).toNat =
      ([.request,.cleanup,.collect,.failure] : List Lane).map Lane.waitCall := by decide +kernel
  obtain ⟨l,_,ip⟩ := List.mem_map.mp (callers ▸ site)
  obtain ⟨pre,v,prior,earlier,frame,selected,_,_⟩ :=
    (privconst% ProvableZdr.Gate.Census.Prov.CleanupFrames
      ProvableZdr.Gate.Proof.Census.Prov.beforeCaller) inv past archive head
  have seen : ∀ e ∈ pre, MachineInv e.before := by
    intro e hit
    obtain ⟨p,t,cut⟩ := List.append_of_mem hit
    exact (frame p e t cut).1
  have arg : s.regValue .rdi = start.get .rdi := values .rdi
  rw [arg,keep .rdi (by decide)]
  exact waitArgument l prior earlier frame seen selected ip.symm

end Wait4Selector

/-- The wait4 selector is the PID supplied to the preceding kill by the
same caller. It remains a positive signed 32-bit value through the wrapper. -/
theorem wait4NotAnyAtIssue {h s w} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (archive : FrameArchive h) (machines : ∀ edge ∈ h, MachineInv edge.before)
    (on : Control.selected s) (pc : s.RIP = 0x400270)
    (_table : HoldsAt gateTable h s (ThreadContext.capture s)) :
    ((Engine.syscallArguments (ThreadContext.capture s)).arg1.setWidth 32).toInt ≠ -1 := by
  obtain ⟨_,small⟩ := Wait4Selector.selector inv past archive machines on pc
  change ((s.regValue .rdi).setWidth 32).toInt ≠ -1
  rw [BitVec.toInt_eq_toNat_of_lt]
  · omega
  · rw [BitVec.toNat_setWidth]
    unfold pidMaxLimit at small
    omega

end ProvableZdr.Gate.Proof.Pid1Prov
