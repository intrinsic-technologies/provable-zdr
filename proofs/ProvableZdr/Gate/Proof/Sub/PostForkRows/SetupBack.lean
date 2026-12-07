import ProvableZdr.Gate.Proof.Sub.PostForkRows.SetupSites
import ProvableZdr.Gate.Proof.Sub.PostForkRows.SetupSyscall
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.PrepFailWalk

namespace ProvableZdr.Gate.Proof.Sub.PostForkRows.Setup
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs X86.UserProcess
open Kept CallSetup Census Census.Prov CryptoBridge Pid1Prov Pid1FdSources Pid1OpenSites.NoChild

theorem clearBack {h s w} {target : BitVec 64}
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = target)
    (ok : BackOK target.toNat) (Q : KernelState → Prop)
    (view : ∀ {u}, SameProcessView u s → Q s → Q u)
    (step : ∀ {pre t v i u es}, pre.length < h.length → Invariant installed pre t v → Control.selected t →
      Solo pid1 t → t.RIP.toNat ∈ preds target.toNat → Engine.step P t (.run i) = .next u es →
      KernelTables t u ∧ (u.RIP = target → Q u → ActiveSetupPassed pre)) :
    Q s → ActiveSetupPassed h := by
  obtain ⟨lo,hi,saved,single,table,crypto,outside⟩ := ok
  obtain ⟨pre,e,idle,v,i,split,before,run,on,ran,_,quiet,origin⟩ :=
    lastBranch inv inv.sourceFacts.extra.transfers inv.sourceFacts.prefixMachine lo hi saved single table crypto
      ⟨_,Control.activeContext sel.1 sel.2,pc⟩
  have mem : e.before.RIP.toNat ∈ preds target.toNat := by
    unfold preds
    rcases origin with adj | listed
    · simp [adj]
    · simp [listed]
  have solo := dispatcher_solo before.endpoint on (outside _ mem)
  have len : pre.length < h.length := by
    rw [split, List.length_append, List.length_cons]; omega
  obtain ⟨tables,carry⟩ := step len before on solo mem ran
  have soloA := solo.of_tables tables
  have passive : ∀ x ∈ idle, parentInstruction x = none := fun x m => (quiet x m).1
  obtain ⟨_,same,_⟩ := passive_path (last_segment (e := e) (split ▸ inv.reached)).2 soloA passive
  have nsm : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests := by
    unfold KernelTables at tables; rw [tables]
  have rip : e.after.RIP = target := (congrArg (·.RIP) same.cpu).symm.trans pc
  intro q
  obtain ⟨_,rows,act⟩ := session_after_jump inv split run nsm soloA passive
  intro j x live record
  exact carry rip (view same q) j x (act.symm.trans live) (rows ▸ record)

/-- At an ordinary instruction followed by an idle suffix, the caller and preparation flag are preserved. -/
theorem previous {h s w} {target before : Nat} (inv : Invariant installed h s w) (on : Control.selected s)
    (ip : s.RIP.toNat = target) (fromPC : incomingOnly target [before] = true)
    (noReturn : Coverage.syscallRows.all (fun z => z.1 + 2 != target) = true)
    (stable : gateKeepsFrames before = true)
    (old : ∀ {pre t v}, Invariant installed pre t v → Control.selected t → t.RIP.toNat = before →
      callSites pre = callSites h → ActiveSetupPassed pre) : ActiveSetupPassed h := by
  obtain ⟨pre,e,tail,i,cut,run,sel,mem,_,idle⟩ := setter_own inv inv.sourceFacts on (ip ▸ fromPC) (ip ▸ noReturn)
  obtain ⟨_,prior⟩ := inv_at inv cut
  have pc := List.mem_singleton.mp mem
  have stack : callSites h = callSites pre := by
    rw [cut,show pre ++ e :: tail = (pre ++ [e]) ++ tail by simp,callSites_quiet (fun x m => (idle x m).2)]
    simp [callSites,callStack_snoc,stackChange_of_keepPC (e := e) (pc ▸ stable),adjustStack]
  rw [cut]
  apply carry _ (old prior sel pc stack.symm)
  intro x m
  rcases List.mem_cons.mp m with rfl | m
  · apply safe_of_other; simp [Edge.call,run]
  · exact safe_of_other (fun c seen who => (SealSite.no_call_of_shown (idle x m).1 seen who).elim)

/-- A saved or visible issuing context has the same caller as the setup CALL that set its wrapper arguments. -/
def wrapperBefore (caller lo hi : Nat) : Row where
  anchors := [Span.at caller]
  live := [⟨lo,hi,[caller]⟩]

theorem inWrapper {h s w} {caller lo hi pc : Nat} (inv : Invariant installed h s w) (on : Control.selected s)
    (atPC : s.RIP.toNat = pc) (stack : [caller] <+: callSites h)
    (prev : incomingOnly pc [hi] = true) (notRet : Coverage.syscallRows.all (fun z => z.1 + 2 != pc) = true)
    (keep : gateKeepsFrames hi = true) (bound : lo ≤ hi)
    (closed : (wrapperBefore caller lo hi).closed = true) (away : Away (wrapperBefore caller lo hi)) (old : AtPC caller) :
    ActiveSetupPassed h := by
  apply previous inv on atPC prev notRet keep
  intro pre t v prior sel ip back
  let r := wrapperBefore caller lo hi
  apply rowFrom (r := r) prior (Row.holds_regs_src r closed (by simp [r,wrapperBefore]) rfl
      (by simp [r,wrapperBefore]) prior prior.sourceFacts) (.inl (Control.activeContext sel.1 sel.2))
    ⟨⟨lo,hi,[caller]⟩,List.mem_singleton_self _,by change lo ≤ t.RIP.toNat; rwa [ip],
      by change t.RIP.toNat ≤ hi; rw [ip]; exact Nat.le_refl _,by rwa [back]⟩ away
  exact fun before sel hit => old before sel (anchorPC (r := r) rfl rfl hit)

end ProvableZdr.Gate.Proof.Sub.PostForkRows.Setup
