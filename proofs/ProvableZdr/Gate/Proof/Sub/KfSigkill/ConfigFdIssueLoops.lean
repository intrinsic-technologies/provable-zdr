import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdIssueBase
import ProvableZdr.Gate.Contracts.CallSetup.RetOrigin
import ProvableZdr.Gate.Census.Prov.PassiveArrival
import ProvableZdr.Gate.Proof.Machine.Pid1Phase

/-! # The two read loops with a short-read or an interrupt retry

Copy of the ordinary and passive cases of `Pid1Prov.loopInvariantFromArchive` in
`ProvableZdr.Gate.Proof.Pid1Prov.LoopLocal`. A closed kept-register
row covers each trip through the read wrapper, including its saved syscall entry.
The caller and continuation have the same measured stack-pointer bound. -/

namespace ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.Issue
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.Bridge CallSetup
open Census Census.Prov Sub.Kept SessionRbxParts

private def readReturns : List (Nat × Nat) := [(0x4009e9, 0x4009ee)]
def readRegs : List X86.Syntax.Reg := [.rbx, .r15]

private def returnLive (pc next : Nat) : List Span :=
  [⟨0x4000c0, 0x4000d0, [pc]⟩, Span.at next]

private theorem returnsChecked : ∀ pair ∈ readReturns,
    let pc := pair.1
    let next := pair.2
    let r := regRow pc (returnLive pc next) readRegs
    let sp := (Sub.Pid1Stack.rspIn pc).1
    r.closed = true ∧ regsOK r pc = true ∧ Sub.Pid1Stack.rspIn pc = (sp, sp) ∧
      Sub.Pid1Stack.rspIn next = (sp, sp) := by decide +kernel

/-- Every ordinary ingress is listed, and every return is from the marker read CALL. -/
def LoopIngress (pcs sources : List Nat) : Prop :=
  ∀ n ∈ pcs, 0x400000 < n ∧ n < 0x407000 ∧ (∀ p ∈ syscallPCs.map BitVec.toNat, p+2 ≠ n) ∧
    n ∉ ReleasePC.repeatString ∧ n ∉ indirectTargets ∧ (∀ r ∈ ReleasePC.cryptoCalls, r.2.2 ≠ n) ∧
    (∀ p ∈ gateDirectSources n, p ∈ sources) ∧
    ∀ p ∈ (previousStart n).toList, p ∈ sources ∧ (∀ k ∈ (gateCallLength p).toList,
      k = 5 ∧ p ∈ pcs ∧ (p,n) ∈ readReturns)

set_option synthInstance.maxSize 4096 in
instance (pcs sources) : Decidable (LoopIngress pcs sources) := by
  unfold LoopIngress
  infer_instance

theorem loopInvariant_of_rows {pcs sources : List Nat} (fact : ThreadContext → Prop)
    (checked : LoopIngress pcs sources)
    (ordinary : ∀ {h s w i u es}, Invariant installed h s w → CryptoParts h s → Control.selected s →
      s.RIP.toNat ∈ sources → u.RIP.toNat ∈ pcs →
      (s.RIP.toNat ∈ pcs → fact (ThreadContext.capture s)) →
      Engine.step P s (.run i) = .next u es → fact (ThreadContext.capture u))
    (returned : ∀ a b : ThreadContext, a.RIP.toNat ∈ pcs → b.RIP.toNat ∈ pcs →
      gateCallLength a.RIP.toNat = some 5 → previousStart b.RIP.toNat = some a.RIP.toNat →
      b.get .rsp = a.get .rsp → (∀ r ∈ readRegs, b.get r = a.get r) → fact a → fact b)
    {h s w ctx} (inv : Invariant installed h s w) (src : CryptoParts h s)
    (vis : Control.scrubContext s = some ctx) (pos : ctx.RIP.toNat ∈ pcs) : fact ctx := by
  generalize size : h.length = n
  induction n using Nat.strongRecOn generalizing h s w ctx with
  | ind n ih =>
    have options := checked _ pos
    obtain ⟨lo,hi,saved,single,ind,crypto,direct,prev⟩ := options
    cases reach : inv.reached with
    | boot _ loaded =>
      have init := Control.bootContext (boot_machine (img := Img.image) rfl loaded).entry
        (boot_pid1_process loaded).2 ctx vis
      rw [init] at lo; exact (Nat.lt_irrefl _ lo).elim
    | @snoc pre t d _ es _ run =>
      let e : Edge := ⟨t,d,s,es⟩
      obtain ⟨v,arch⟩ := inv.prefix pre.length e (by simp [e])
      have prior : Invariant installed pre t v := by simpa using arch
      have before := CryptoHistory.earlier src (pre := pre) (x := e) (tail := []) rfl
      obtain ⟨mi,liveFrames,stackFacts⟩ := frameArchive src pre e [] rfl
      have short : pre.length < n := by simp at size; omega
      have arrived : parentAt s ctx.RIP := ⟨ctx,vis,rfl⟩
      cases seen : parentInstruction e with
      | none =>
        obtain ⟨old,held,_⟩ := passiveArrival saved prior mi run seen arrived
        have same := idle_keeps_scrub Receive.pid1VisibleKept_closed prior mi run seen held
        obtain rfl := Option.some.inj (same.symm.trans vis)
        exact ih _ short prior before held pos rfl
      | some ip =>
        obtain ⟨i,act,on,_⟩ := parentInstruction_source seen
        change d = .run i at act
        subst d
        change Control.selected t at on
        cases strict_run_census_at prior on run (stackFacts.switch.bound on) with
        | syscall task entry found phase _ => simp [Control.scrubContext,found,phase,bind,Option.bind] at vis
        | ordinary row next =>
          have on' : Control.selected s := ⟨row.current.trans on.1,row.task ▸ on.2⟩
          cases Option.some.inj ((Control.activeContext on'.1 on'.2).symm.trans vis)
          change fact (ThreadContext.capture s)
          rcases next with live | static | ret
          · rcases live_gate_arrival live run arrived (Nat.le_of_lt lo) hi with idle | ⟨_,_,_,_,_,call⟩
            · rw [idle.1] at seen; contradiction
            · exact (crypto _ call.call rfl).elim
          · have origin : t.RIP.toNat ∈ (previousStart s.RIP.toNat).toList ∨ t.RIP.toNat ∈ gateDirectSources s.RIP.toNat := by
              rcases static with adj | ⟨low,high,branch⟩ | rep | jmp
              · exact .inl (by rw [adj]; exact List.mem_cons_self)
              · exact .inr (relative_source_listed low high (Nat.le_of_lt lo) hi branch)
              · exact (single rep).elim
              · exact (ind jmp).elim
            apply ordinary prior before on (origin.elim (fun hit => (prev _ hit).1) (direct _)) pos _ run
            intro mem
            exact ih _ short prior before (Control.activeContext on.1 on.2) mem rfl
          · obtain ⟨f,older,stack,top⟩ := (privconst% ProvableZdr.Gate.Census.StackAligned
              ProvableZdr.Gate.Proof.Census.retAligned_of_stackAndSwitch) stackFacts prior on ret.1 ret.2.1 ret.2.2
            have mem : f ∈ callStack pre := stack ▸ List.mem_cons_self
            obtain ⟨_,_,_,_,_,_,_,_,_,_,_,adj,_⟩ :=
              ret_origin_of_slot prior on ret.1 ret.2.1 ret.2.2 run arrived stack (liveFrames f mem) top
            obtain ⟨_,_,_,_,_,len⟩ := callStack_origin mem
            obtain ⟨five,inLoop,wrapped⟩ :=
              (prev _ (by rw [adj]; exact List.mem_cons_self)).2 f.length (by rw [len]; exact List.mem_cons_self)
            have srcIP : s.RIP.toNat = s.RIP.toNat := rfl
            obtain ⟨closed, keep, sp0, sp1⟩ := returnsChecked _ wrapped
            obtain ⟨front, a, v, tail, inputs, cut, old, active, ip, call, regs⟩ :=
              regAnchor inv src on' closed ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _),
                onPlain srcIP ⟨Nat.le_refl _, Nat.le_refl _⟩⟩
            have small : front.length < n := by rw [cut] at size; simp at size; omega
            have atCall := ih _ small old (CryptoHistory.earlier src cut)
              (Control.activeContext active.1 active.2) (ip ▸ inLoop) rfl
            apply returned (ctxOf a.before) (ctxOf s) (ip ▸ inLoop) pos
              (ip ▸ (five ▸ len)) (adj.trans (congrArg some ip.symm)) _ _ atCall
            · exact (fixedRsp src.current on' srcIP sp1).trans
                (fixedRsp (src.past cut) active ip sp0).symm
            · intro r member
              exact (regs r member).trans (own_regs keep old active ip call r member)

end ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.Issue
