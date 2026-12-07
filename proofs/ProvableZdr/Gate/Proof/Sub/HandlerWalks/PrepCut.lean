import ProvableZdr.Gate.Proof.Pid1Prov.PrepRegion
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.PrepareWalk

/-! # Cuts in the prepare code

A cut is one call of the prepare code (`pipe2` #1, #2, #3, the input `close`), named by its return
address. `PrepCut.Before c h s` says PID 1 has not yet come back from that call's reply: it is at a
caller of `record_phase`, in the `gate_phase` prologue, or in the prepare body before the return
address; or it has a frame for an earlier call of the body; or it is inside the call itself and
has not yet received the reply (`Replied`).

`PrepCut.before_back` inverts one edge: if PID 1 is before the cut after the edge, it was before
it already, or the edge entered one of the six `gate_main` arms. The proof follows
`Pid1Prov.beforePrepSpillRegion`, with the static incoming tables of the cut. -/

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser CryptoBridge CallSetup Census Census.Prov Launch

/-- One call of the prepare body: its return address and the `ret` of its wrapper. -/
structure PrepCut where
  ret : Nat
  wrapRet : BitVec 64

/-- The PCs before the cut: the `gate_main` callers of `record_phase` and `record_phase`, the
`gate_phase` prologue, and the prepare body below the return address. -/
def PrepCut.pcs (c : PrepCut) : List Nat :=
  rbxPrePCs ++ rbxBodyPCs ++ prepPCs.filter (· < c.ret)

/-- The return addresses of the earlier calls of the prepare body. -/
def PrepCut.conts (c : PrepCut) : List Nat :=
  Launch.prepContPCs.filter (· < c.ret)

/-- PID 1 has received the reply of the cut's call and runs at its wrapper's `ret`. -/
structure PrepCut.Replied (c : PrepCut) (h : List Edge) (s : KernelState) : Prop where
  frame : HasPrepFrame h (BitVec.ofNat 64 c.ret)
  solo : Solo pid1 s
  rip : s.RIP = c.wrapRet
  rsp : s.regValue .rsp = 0x4479c8
  slot : SlotWord s (BitVec.ofNat 64 c.ret)

/-- PID 1 has not come back from the reply of the cut's call. -/
def PrepCut.Before (c : PrepCut) (h : List Edge) (s : KernelState) : Prop :=
  (∃ f ∈ callStack h, f.continuation.toNat ∈ c.conts) ∨
  (∃ pc, parentAt s pc ∧ pc.toNat ∈ c.pcs) ∨
  ((∃ f ∈ callStack h, f.continuation.toNat = c.ret) ∧ ¬ c.Replied h s)

def extJumps : List Nat := [0x40000f,0x4012a8,0x402bda,0x4032c2,0x4036a3]

/-- The static facts of a cut, each checked by `decide`. -/
structure PrepCut.Tables (c : PrepCut) : Prop where
  wrap : c.wrapRet = 0x400117 ∨ c.wrapRet = 0x400170 ∨ c.wrapRet = 0x400234
  cont : c.ret ∈ Launch.prepContPCs
  small : c.ret < 2 ^ 64
  retOut : c.ret ∉ c.pcs
  calls : ∀ pc ∈ Launch.prepCallPCs, ∀ n ∈ ([3,5,6] : List Nat), pc + n ∈ c.conts ∨ pc + n = c.ret →
    gateCallLength pc = some n → pc ∈ c.pcs
  tracked : ∀ n ∈ c.pcs, n ∈ allTrackedPCs
  incoming : ∀ n ∈ c.pcs, n ∉ rbxEntryPCs →
    0x400000 < n ∧ n < 0x407000 ∧ n ∉ ReleasePC.repeatString ∧ n ∉ indirectTargets ∧
    (∀ r ∈ ReleasePC.cryptoCalls, r.2.2 ≠ n) ∧ (∀ p ∈ syscallPCs.map BitVec.toNat, p+2 ≠ n) ∧
    (∀ p ∈ gateDirectSources n, p ∈ c.pcs) ∧
    (∀ p ∈ (previousStart n).toList, p ∈ c.pcs ∨ p ∈ extJumps) ∧
    (savedContinuation n = true → n ∈ c.conts)

/-! ## Frames -/

/-- A pushed frame comes from a call executed by the selected PID 1. -/
theorem pushed_frame {e : Edge} {f : CallFrame} (push : stackChange e = .push f) :
    Control.selected e.before ∧ ∃ n, gateCallLength e.before.RIP.toNat = some n ∧ f = ⟨e,n⟩ := by
  classical
  cases hdec : e.decision <;> simp only [stackChange, hdec] at push
  all_goals try contradiction
  split at push <;> try contradiction
  rename_i hcond
  split at push <;> try contradiction
  split at push
  · rename_i n hlen
    cases push
    exact ⟨hcond.1,n,hlen,rfl⟩
  · split at push <;> contradiction

private theorem gateCallLength_mem {pc n : Nat} (h : gateCallLength pc = some n) :
    n ∈ ([3, 5, 6] : List Nat) :=
  (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesEntry ProvableZdr.Gate.Proof.Launch.gateCallLength_mem) h

/-- The continuation of a pushed frame, as a number. -/
theorem pushed_continuation {e : Edge} {n : Nat} (len : gateCallLength e.before.RIP.toNat = some n) :
    (CallFrame.mk e n).continuation.toNat = e.before.RIP.toNat + n := by
  obtain ⟨row,_,atRow,_⟩ := gateCallSite_of_length len
  have hlt : e.before.RIP.toNat < 0x407000 := atRow ▸ row.control.2.1
  have hn : n ≤ 6 := by
    have := gateCallLength_mem len
    simp only [List.mem_cons,List.not_mem_nil,or_false] at this
    omega
  let rip : BitVec 64 := e.before.RIP
  have hlt' : rip.toNat < 0x407000 := hlt
  change (rip + BitVec.ofNat 64 n).toNat = rip.toNat + n
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n < 2^64)]
  exact Nat.mod_eq_of_lt (by omega)

/-- A frame after an edge was there before, or the edge pushed it. -/
theorem frame_origin {h : List Edge} {e : Edge} {f : CallFrame} (mem : f ∈ callStack (h ++ [e])) :
    f ∈ callStack h ∨ stackChange e = .push f := by
  rw [callStack_snoc] at mem
  cases hsc : stackChange e with
  | keep => rw [hsc] at mem; exact .inl mem
  | retire => rw [hsc] at mem; cases mem
  | pop =>
    rw [hsc] at mem
    cases hcs : callStack h with
    | nil => rw [hcs] at mem; cases mem
    | cons top tail => rw [hcs] at mem; exact .inl (List.mem_cons_of_mem top mem)
  | push g =>
    rw [hsc] at mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact .inr rfl
    · exact .inl old

/-- A pushed frame on a return address of the prepare body comes from one of its seven calls. -/
theorem pushed_prepCall {e : Edge} {f : CallFrame} (push : stackChange e = .push f)
    (cont : f.continuation.toNat ∈ Launch.prepContPCs) :
    Control.selected e.before ∧ e.before.RIP.toNat ∈ Launch.prepCallPCs := by
  obtain ⟨sel,_⟩ := pushed_frame push
  refine ⟨sel,Classical.byContradiction fun notCall => ?_⟩
  have nf := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesEntry
    ProvableZdr.Gate.Proof.Launch.noPrepFrames_of_not_prepCall) (h := []) (e := e)
    (fun g mem => by simp [callStack] at mem) (fun _ call => notCall call)
  exact nf f (by rw [callStack_snoc,push]; exact List.mem_cons_self) cont

/-- The caller of a pushed frame before the cut is itself before the cut. -/
theorem pushed_before {c : PrepCut} (tab : c.Tables) {h : List Edge} {e : Edge} {f : CallFrame}
    (push : stackChange e = .push f) (cont : f.continuation.toNat ∈ c.conts ∨ f.continuation.toNat = c.ret) :
    c.Before h e.before := by
  have prep : f.continuation.toNat ∈ Launch.prepContPCs := by
    rcases cont with inner | eq
    · exact (List.mem_filter.mp inner).1
    · exact eq ▸ tab.cont
  obtain ⟨sel,call⟩ := pushed_prepCall push prep
  obtain ⟨_,n,len,rfl⟩ := pushed_frame push
  rw [pushed_continuation len] at cont
  have site := tab.calls _ call n (gateCallLength_mem len) cont len
  exact .inr (.inl ⟨_,⟨_,Control.activeContext sel.1 sel.2,rfl⟩,site⟩)

/-! ## Inverting one edge -/

theorem PrepCut.before_back {c : PrepCut} (tab : c.Tables) {h s w d u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es) (early : c.Before (h ++ [⟨s,d,u,es⟩]) u) :
    c.Before h s ∨ (Control.selected u ∧ u.RIP.toNat ∈ rbxEntryPCs) := by
  let e : Edge := ⟨s,d,u,es⟩
  rcases early with ⟨f,mem,cont⟩ | ⟨pc,dst,listed⟩ | ⟨⟨f,mem,cont⟩,notRep⟩
  · rcases frame_origin mem with old | push
    · exact .inl (.inl ⟨f,old,cont⟩)
    · exact .inl (pushed_before tab push (.inl cont))
  · cases recorded : parentInstruction e with
    | none =>
      have away : ∀ n ∈ syscallPCs.map BitVec.toNat, n+2 ≠ pc.toNat := by
        by_cases entry : pc.toNat ∈ rbxEntryPCs
        · have chk : ∀ n ∈ rbxEntryPCs, ∀ p ∈ syscallPCs.map BitVec.toNat, p+2 ≠ n := by decide +kernel
          exact chk _ entry
        · exact (tab.incoming _ listed entry).2.2.2.2.2.1
      exact .inl (.inr (.inl ⟨pc,passiveArrival away inv src.machine step recorded dst,listed⟩))
    | some pos =>
      obtain ⟨i,choice,on,_⟩ := parentInstruction_source recorded
      change Control.selected s at on
      change d = .run i at choice
      subst d
      have fromUser (site : s.RIP.toNat ∈ c.pcs) : c.Before h s :=
        .inr (.inl ⟨_,⟨_,Control.activeContext on.1 on.2,rfl⟩,site⟩)
      cases strict_run_census_at inv on step (src.extra.stack.toSS.switch.bound on) with
      | syscall t entry found phase _ =>
        obtain ⟨ctx,vis,_⟩ := dst
        simp [Control.scrubContext,found,phase,bind,Option.bind] at vis
      | ordinary row cases_ =>
        have onU : Control.selected u := ⟨row.current.trans on.1,row.task ▸ on.2⟩
        have ip := (parentAt_selected_eq onU dst).symm
        by_cases entry : pc.toNat ∈ rbxEntryPCs
        · exact .inr ⟨onU,ip ▸ entry⟩
        obtain ⟨lo,hi,rep,ind,crypto,_,direct,fall,returns⟩ := tab.incoming _ listed entry
        rcases cases_ with live | static | ret
        · rcases live_gate_arrival live step dst (Nat.le_of_lt lo) hi with silent | ⟨_,_,_,_,_,call⟩
          · have impossible := silent.1; simp [parentInstruction,on.1,on.2] at impossible
          · exact (crypto _ call.call rfl).elim
        · rcases static with adj | ⟨low,high,br⟩ | repeated | indirect
          · rw [ip] at adj
            rcases fall s.RIP.toNat (by rw [adj]; exact List.mem_cons_self) with site | skip
            · exact .inl (fromUser site)
            · have excluded := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesEntry
                ProvableZdr.Gate.Proof.Launch.ext_jmp_not_tracked) inv.endpoint.refined.machine on skip step
              exact (excluded (ip ▸ tab.tracked _ listed)).elim
          · exact .inl (fromUser (direct _ (relative_source_listed low high (Nat.le_of_lt lo) hi (ip ▸ br))))
          · exact (rep (ip ▸ repeated)).elim
          · exact (ind (ip ▸ indirect)).elim
        · obtain ⟨f,older,stack,top⟩ := (privconst% ProvableZdr.Gate.Census.StackAligned
            ProvableZdr.Gate.Proof.Census.retAligned_of_stackAndSwitch) src.extra.stack.toSS inv on ret.1 ret.2.1 ret.2.2
          have mem : f ∈ callStack h := stack ▸ List.mem_cons_self
          have word := (gate_ret_step inv.endpoint.refined.machine on ret.1 ret.2.1 ret.2.2 step).1
          have contEq := (src.extra.liveFrames f mem).stackTop_eq on top
          have eq : f.continuation = pc := contEq.symm.trans (word.symm.trans ip)
          exact .inl (.inl ⟨f,mem,eq ▸ returns (eq ▸ live_frame_continuation mem)⟩)
  · rcases frame_origin mem with old | push
    · by_cases rep : c.Replied h s
      · cases d with
        | run i =>
          obtain ⟨_,_,_,_,_,pop,_⟩ := wrapper_ret_step inv rep.solo tab.wrap rep.rip rep.rsp rep.slot step
          have clean := NoPrepFrames.of_pop rep.frame pop
          exact (clean f mem (cont ▸ tab.cont)).elim
        | _ =>
          obtain ⟨qv,_,keep⟩ := nonrun_solo_silent_prep src.machine rep.solo (by intro _ h; cases h) step
          exact (notRep ⟨rep.frame.of_keep keep,solo_of_quietView qv rep.solo,
            (congrArg (·.RIP) qv.view.cpu).trans rep.rip,
            (congrArg (fun x => x.regValue .rsp) qv.view.cpu).trans rep.rsp,rep.slot.of_quietView qv⟩).elim
      · exact .inl (.inr (.inr ⟨⟨f,old,cont⟩,rep⟩))
    · exact .inl (pushed_before tab push (.inr cont))

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
