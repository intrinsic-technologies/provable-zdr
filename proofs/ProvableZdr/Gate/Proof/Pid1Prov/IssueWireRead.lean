import ProvableZdr.Gate.Proof.Pid1Prov.IssueCases
import ProvableZdr.Gate.Census.Prov.WrapperCaller

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov

def wireReadCaller (h : List Edge) : Prop :=
  ∃ f, (callStack h).head? = some f ∧ f.edge.before.RIP.toNat ∈ [ReleasePC.headerRead,ReleasePC.bodyRead]

theorem mainCallerFrames {h s w f} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (archive : FrameArchive h) (head : (callStack h).head? = some f)
    (caller : f.edge.before.RIP.toNat ∈ [0x400ab7,0x4009e9,0x400a4b,0x400b79,0x400ceb]) :
    ∃ g, callStack h = [f,g] ∧ f.slot = 0x44bf98 ∧ g.slot = 0x44bff8 ∧
      f.edge.before.regValue .rsp = 0x44bfa0 := by
  obtain ⟨pre,v,prior,earlier,history,on,aligned,stack⟩ :=
    (privconst% ProvableZdr.Gate.Census.Prov.CleanupFrames ProvableZdr.Gate.Proof.Census.Prov.beforeCaller)
      inv past archive head
  have cases_ : ∀ n ∈ [0x400ab7,0x4009e9,0x400a4b,0x400b79,0x400ceb],
      0x400980 ≤ n ∧ n < 0x4011a0 ∧ FrameTable.frameOf n = .rel 0xffffffffffffffa8 .main := by decide +kernel
  obtain ⟨lo,hi,frame⟩ := cases_ _ caller
  obtain ⟨g,root,slot⟩ := gateMainRoot_of_rows checkedRootRows checkedRootContinuations prior earlier history on lo hi
  change AlignedAtSpec (FrameTable.frameOf f.edge.before.RIP.toNat) _ _ at aligned
  rw [frame] at aligned
  obtain ⟨g',tail,shape,sp,_,_,_,_⟩ := aligned
  obtain ⟨rfl,_⟩ := List.cons.inj (shape.symm.trans root)
  change f.edge.before.regValue .rsp = _ at sp
  have rsp : f.edge.before.regValue .rsp = 0x44bfa0 := by rw [sp,slot]; rfl
  exact ⟨_,by rw [stack,root],by change f.edge.before.regValue .rsp - 8 = _; rw [rsp]; rfl,slot,rsp⟩

/-- The live ReadCursor in gate_main bounds each header and body read,
including short reads and retries with an already advanced destination. -/
theorem issueSourceInputs_wireRead {h s w Q} (inv : Invariant installed h s w)
    (past : PriorTransfers h) (machines : ∀ e ∈ h, MachineInv e.before) (archive : FrameArchive h)
    (on : Control.selected s) (pc : s.RIP = 0x4000ce) (caller : wireReadCaller h)
    (cover : ProtectedByStack Q h) (k : KernelData) :
    HoldsAt gateTable h s (ThreadContext.capture s) ∧ CopyBounds Q k
      (Engine.syscallNumber (ThreadContext.capture s)).toNat (Engine.syscallArguments (ThreadContext.capture s)) := by
  let wrapper := (0x4000ce,Wrappers.pre4000ce)
  obtain ⟨_,⟨f,head,_,_,_,keep⟩,values⟩ :=
    callerAtIssue (b := wrapper) (by decide +kernel) (by decide) inv past machines on (by rw [pc]; rfl)
  obtain ⟨_,top,which⟩ := caller
  cases Option.some.inj (top.symm.trans head)
  have main : f.edge.before.RIP.toNat ∈ [0x400ab7,0x4009e9,0x400a4b,0x400b79,0x400ceb] :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ which))
  obtain ⟨g,stack,slot,root,rsp⟩ := mainCallerFrames inv past archive head main
  obtain ⟨pre,_,prior,_,_,sel,_,frames⟩ :=
    (privconst% ProvableZdr.Gate.Census.Prov.CleanupFrames ProvableZdr.Gate.Proof.Census.Prov.beforeCaller)
      inv past archive head
  have present : pre ≠ [] := by intro eq; rw [stack,eq] at frames; cases frames
  have side : ∃ header : Bool, f.edge.before.RIP.toNat = if header then ReleasePC.headerRead else ReleasePC.bodyRead := by
    rcases List.mem_cons.mp which with h | b
    · exact ⟨true,h⟩
    · exact ⟨false,List.mem_singleton.mp b⟩
  obtain ⟨header,pos⟩ := side
  have inLoop : f.edge.before.RIP.toNat ∈ (if header then [ReleasePC.headerLoop,ReleasePC.headerRead]
      else [ReleasePC.bodyLoop,ReleasePC.bodyRead]) := by cases header <;> rw [pos] <;> decide
  obtain ⟨part,base,copied,ch,partPC,cur,_,baseAt,_,args⟩ :=
    (prior.endpoint.refined.wire present).readLoop header sel inLoop
  obtain ⟨_,ptr,len⟩ := args (pos.trans partPC.symm)
  have si : s.regValue .rsi = f.edge.before.regValue .rsi := (values .rsi).trans (keep .rsi (by decide))
  have dx : s.regValue .rdx = f.edge.before.regValue .rdx := (values .rdx).trans (keep .rdx (by decide))
  have site : s.RIP ∈ syscallPCs := pc ▸ (by decide : (0x4000ce : BitVec 64) ∈ syscallPCs)
  have table := issueTable_of_parent inv past machines on site (pc ▸ by decide)
  refine ⟨table,?_⟩
  have nr : (Engine.syscallNumber (ThreadContext.capture s)).toNat = 0 := by
    change ((s.regValue .rax).setWidth 32).toNat = 0
    rw [values .rax]; rfl
  rw [nr]
  constructor <;> intro tag <;> try contradiction
  change (s.regValue .rsi).toNat + (s.regValue .rdx).toNat ≤ 2^64 ∧ _
  change _ ∧ ∀ j < (s.regValue .rdx).toNat, ¬ Q ((s.regValue .rsi).toNat + j)
  rw [si,dx,ptr,len]
  have remaining := cur.remaining
  have separate {a} (window : (0x44bfa8 ≤ a ∧ a < 0x44bfb0) ∨ (0x4510c0 ≤ a ∧ a < 2^64)) : ¬ Q a := by
    apply (privconst% ProvableZdr.Gate.Proof.Pid1Prov.IssueCases ProvableZdr.Gate.Proof.Pid1Prov.clearAtSlots)
      (j := 0) (n := 1) (lo := a) (bases := [0x44bf98,0x44bff8]) cover _ _ (by decide)
    · simp only [stack,List.map_cons,List.map_nil,slot,root]; rfl
    · intro n mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  cases part with
  | header =>
    change base = (f.edge.before.regValue .rsp).toNat + 8 at baseAt
    rw [rsp] at baseAt
    change base = 0x44bfa8 at baseAt
    subst base
    change copied.size < 8 at remaining
    change _ + (8-copied.size) ≤ 2^64 ∧ ∀ j < 8-copied.size, _
    exact ⟨by omega,fun j small => separate (.inl ⟨by omega,by omega⟩)⟩
  | body t n =>
    change base = 0x4510c0 at baseAt
    subst base
    have limit := (cur.header t n rfl).2
    change copied.size < n at remaining
    change _ + (n-copied.size) ≤ 2^64 ∧ ∀ j < n-copied.size, _
    exact ⟨by omega,fun j small => separate (.inr ⟨by omega,by omega⟩)⟩

end ProvableZdr.Gate.Proof.Pid1Prov
