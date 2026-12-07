import ProvableZdr.Gate.Proof.Pid1Prov.RepSet
import ProvableZdr.Gate.Proof.Pid1Prov.RepCopy

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov Sub.Kept
open ProvableZdr.Gate.Contracts.Wire

private theorem RepWindow.covers {obj width h u} (window : RepWindow obj width h u) :
    obj.Covers (.rep width) h u (ThreadContext.capture u) := by
  obtain ⟨a,start,fit,lower,rest⟩ := window
  refine ⟨a,start,fit,?_⟩
  rintro b ⟨nz,j,small,eq⟩
  change u.regValue .rcx ≠ 0 at nz
  have one : 1 ≤ (u.regValue .rcx).toNat := by bv_omega
  have bound := Nat.mul_le_mul_left width one
  rw [Nat.mul_one] at bound
  change b = (u.regValue .rdi + BitVec.ofNat 64 j).toNat at eq
  have addr : (u.regValue .rdi + BitVec.ofNat 64 j).toNat = (u.regValue .rdi).toNat + j :=
    Sub.Pid1Stack.add_toNat (by omega)
  rw [eq,addr]
  omega

private def SharedRep.callee (p : SharedRep) : Nat := fnOf p.pred.toNat

set_option maxRecDepth 65536 in
private theorem callersChecked (p : SharedRep) :
    (successors.filter (fun pair => match pair.2 with
      | .call target _ => target == p.callee | _ => false)).all
        (fun pair => match pair.2 with
        | .call _ ret => p.site.alternatives.any (fun a => a.caller == some (pair.1,ret))
        | _ => false) = true := by
  cases p <;> decide +kernel

private theorem entryCaller (p : SharedRep) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (active : Control.selected s) (pc : s.RIP = p.pred) :
    ∃ f, (callStack h)[0]? = some f ∧ ∃ alt ∈ p.site.alternatives,
      alt.caller = some (f.edge.before.RIP.toNat,f.edge.before.RIP.toNat+f.length) := by
  have seen : ReleasePC.reached s.RIP.toNat = true := by rw [pc]; cases p <;> decide +kernel
  cases stack : callStack h with
  | nil =>
    have top := (fnTop_of_parts inv (parts_of_src src) (past_of_src src)).selected active seen
    rw [stack, pc] at top
    have outside : fnOf p.pred.toNat ∉ rootFns := by cases p <;> decide +kernel
    exact (outside top).elim
  | cons f older =>
    have flow := selected_top_frame_flow inv (parts_of_src src) (past_of_src src) active seen stack
    rw [pc] at flow
    have checked := List.all_eq_true.mp (callersChecked p) _ (List.mem_filter.mpr ⟨flow,by simp [SharedRep.callee]⟩)
    obtain ⟨alt,mem,eq⟩ := List.any_eq_true.mp checked
    exact ⟨f,rfl,alt,mem,beq_iff_eq.mp eq⟩

set_option maxRecDepth 8192 in
private theorem entryGuard {h s w f i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (gate : Control.GateInstruction s)
    (table : HoldsAt gateTable h s (ThreadContext.capture s)) (run : Engine.step P s (.run i) = .next u es)
    (head : (callStack h)[0]? = some f) (keep : gateKeepsFrames s.RIP.toNat = true)
    (small : f.edge.before.RIP.toNat + f.length < 2^64) :
    (returnGuard 0 (f.edge.before.RIP.toNat,f.edge.before.RIP.toNat+f.length)).Holds
      (h ++ [⟨s,.run i,u,es⟩]) u (ThreadContext.capture u) := by
  let e : Edge := ⟨s,.run i,u,es⟩
  have frames : callStack (h ++ [e]) = callStack h := by rw [callStack_snoc,stackChange_of_keepPC (e := e) keep]; rfl
  have member := List.mem_of_getElem? head
  have bounds := Sub.Pid1Stack.frame_slot_bounds inv (fun split => (src.past split).1.2.pid1Frames.2.1) member
  have rsp : f.slot + 8 = f.edge.before.regValue .rsp := BitVec.sub_add_cancel _ _
  have sp : f.slot.toNat + 8 = (f.edge.before.regValue .rsp).toNat :=
    (Sub.Pid1Stack.add_toNat (n := 8) (by omega)).symm.trans (congrArg BitVec.toNat rsp)
  have cont : f.continuation.toNat = f.edge.before.RIP.toNat + f.length := Sub.Pid1Stack.add_toNat small
  have bytes := (Sub.Pid1Stack.gate_keeps_bytes
    (Sub.Pid1Stack.pointerStoreFrame_of_guarded pointerStore_frame_of_table) inv
    src.extra.pid1Frames (fun cut => (src.past cut).1.2.pid1Frames) table active gate run).1
  refine returnGuard_iff.mpr ⟨f,f.slot.toNat,frames ▸ head,rfl,by omega,small,by omega,?_⟩
  intro j lt
  rw [← Sub.Pid1Stack.add_toNat (pc := f.slot) (n := j) (by omega), ← cont]
  exact (bytes f member j lt).trans (src.extra.liveFrames f member j lt)

private theorem setEntryWindow (p : Receive.WeightsMemsetRep) {h s w i u es f}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (head : (callStack h)[0]? = some f)
    (keep : gateKeepsFrames s.RIP.toNat = true) (run : Engine.step P s (.run i) = .next u es)
    (atPC : u.RIP = p.pc) {alt} (mem : alt ∈ (SharedRep.ofSet p).site.alternatives)
    (caller : alt.caller = some (f.edge.before.RIP.toNat,f.edge.before.RIP.toNat+f.length)) :
    RepWindow alt.object (SharedRep.ofSet p).width (h ++ [⟨s,.run i,u,es⟩]) u ∧
      f.edge.before.RIP.toNat + f.length < 2^64 := by
  rw [setAlternatives] at mem
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp mem
  obtain ⟨eq,sz⟩ := Prod.mk.inj (Option.some.inj caller)
  have fit : c.base ≤ c.dest ∧ c.dest + c.count ≤ c.base + c.object.capacity ∧
    c.base + c.object.capacity ≤ 2^64 ∧ c.pc.toNat + 6 < 2^64 := by cases c <;> decide
  obtain ⟨lower,upper⟩ := memsetInvocationExtentAfter c inv src head (BitVec.toNat_inj.mp eq.symm) keep run p atPC
  have start : c.alt.object.start.At (h ++ [⟨s,.run i,u,es⟩]) c.base := by cases c <;> exact ⟨_,rfl,rfl⟩
  have width : (SharedRep.ofSet p).width = p.width := by cases p <;> rfl
  exact ⟨⟨c.base,start,fit.2.2.1,Nat.le_trans fit.1 lower,width ▸ Nat.le_trans upper fit.2.1⟩,sz ▸ fit.2.2.2⟩

private theorem copyEntryWindow (p : MemcpyPart) (encoder : EncoderCopyInputs) {h s w i u es f}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (head : (callStack h)[0]? = some f)
    (keep : gateKeepsFrames s.RIP.toNat = true) (run : Engine.step P s (.run i) = .next u es)
    (atPC : u.RIP = p.pc) {alt} (mem : alt ∈ (SharedRep.ofCopy p).site.alternatives)
    (caller : alt.caller = some (f.edge.before.RIP.toNat,f.edge.before.RIP.toNat+f.length)) :
    RepWindow alt.object (SharedRep.ofCopy p).width (h ++ [⟨s,.run i,u,es⟩]) u ∧
      f.edge.before.RIP.toNat + f.length < 2^64 := by
  rw [copyAlternatives] at mem
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp mem
  obtain ⟨eq,sz⟩ := Prod.mk.inj (Option.some.inj caller)
  obtain ⟨lower,upper⟩ := (memcpyExtentAtHead c encoder inv src head (BitVec.toNat_inj.mp eq.symm)).2 keep run p atPC
  have start : c.alt.object.start.At (h ++ [⟨s,.run i,u,es⟩]) c.base := by cases c <;> exact ⟨_,rfl,rfl⟩
  have width : (SharedRep.ofCopy p).width = p.width := by cases p <;> rfl
  have fit : c.pc.toNat+c.length < 2^64 := by cases c <;> decide
  exact ⟨⟨c.base,start,by cases c <;> decide,lower,width ▸ upper⟩,sz ▸ fit⟩

/-- All six instructions setting up RCX immediately before a shared REP. -/
theorem sharedRepEntry_of_encoderInputs (encoder : EncoderCopyInputs) {h s w i u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (active : Control.selected s)
    (pair : (s.RIP.toNat,u.RIP.toNat) ∈ sharedRepEntryPairs) (run : Engine.step P s (.run i) = .next u es) :
    HoldsAt gateTable (h ++ [⟨s,.run i,u,es⟩]) u (ThreadContext.capture u) := by
  obtain ⟨p,_,both⟩ := List.mem_map.mp pair
  obtain ⟨ip,jp⟩ := Prod.mk.inj both
  have atS : s.RIP = p.pred := BitVec.toNat_inj.mp ip.symm
  have atU : u.RIP = p.pc := BitVec.toNat_inj.mp jp.symm
  obtain ⟨f,head,alt,mem,caller⟩ := entryCaller p inv src active atS
  have keep : gateKeepsFrames s.RIP.toNat = true := by rw [atS]; cases p <;> decide +kernel
  have win : RepWindow alt.object p.width (h ++ [⟨s,.run i,u,es⟩]) u ∧ f.edge.before.RIP.toNat+f.length < 2^64 := by
    cases p
    · exact setEntryWindow .align inv src head keep run atU mem caller
    · exact setEntryWindow .words inv src head keep run atU mem caller
    · exact setEntryWindow .tail inv src head keep run atU mem caller
    · exact copyEntryWindow .lead encoder inv src head keep run atU mem caller
    · exact copyEntryWindow .words encoder inv src head keep run atU mem caller
    · exact copyEntryWindow .tail encoder inv src head keep run atU mem caller
  have atCtx : (ThreadContext.capture u).RIP = p.pc := atU
  have lookup : pointerStoreAt p.pc.toNat = some p.site := by cases p <;> rfl
  have kind : p.site.kind = .rep p.width := by cases p <;> rfl
  have gate := inv.endpoint.refined.machine.gateAt active (by rw [atS]; cases p <;> decide)
    (by rw [atS]; cases p <;> decide)
  have table := src.extra.pid1Frames.2.2.2.2.1 active (by change (gateTable s.RIP.toNat).isSome = true; rw [atS]; cases p <;> decide +kernel)
  apply table_of_pointer (atCtx ▸ lookup) mem
  · refine ⟨?_,?_,by simp [PointerAlternative.Case]⟩
    · intro fact listed
      obtain ⟨call,atCall,rfl⟩ := List.mem_map.mp listed
      rw [caller] at atCall
      obtain rfl := List.mem_singleton.mp atCall
      exact entryGuard inv src active gate table run head keep win.2
    · intro pair listed
      obtain rfl := List.mem_singleton.mp listed
      rw [kind]; exact win.1.covers
  · apply fixedLanding <;> rw [atCtx] <;> cases p <;> decide +kernel

end ProvableZdr.Gate.Proof.Pid1Prov
