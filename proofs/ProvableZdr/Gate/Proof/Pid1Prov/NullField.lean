import ProvableZdr.Gate.Proof.Pid1Prov.EncoderBuffer
import ProvableZdr.Gate.Proof.Pid1Prov.EncoderStoreInputs
import ProvableZdr.Gate.Proof.Pid1Prov.EncoderCopyRows
import ProvableZdr.Gate.Census.Rows.F4011a0P06

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86.Helpers X86.UserProcess X86Proofs
open CallSetup Census Census.Prov Sub.Kept Receive AttestEnc

/-- The user-data text call writes its header and nine payload bytes, leaving the cursor at 24. -/
def NullCallReturns : Prop := ∀ {h s w j u es v body t q}, Invariant installed h s w →
    SourceFacts h s → Control.selected s → s.RIP = 0x402df9 → Engine.step P s (.run j) = .next u es →
    Invariant installed (h ++ [⟨s,.run j,u,es⟩]) u v → DispatcherPath u body t →
    Invariant installed ((h ++ [⟨s,.run j,u,es⟩]) ++ body) t q → t.RIP = 0x402dfe →
    ∃ (front : List Edge) (ret : Edge) (tail : List Edge), body = front ++ ret :: tail ∧ ret.after.RIP = 0x402dfe ∧
      DispatcherPath ret.after tail t ∧ Control.selected ret.after ∧
      AttestWord ret.after 0x447a50 0x447bb0 ∧ AttestWord ret.after 0x447a60 24

private def userBody : Row where
  anchors := [Span.at 0x402df9]
  live := EncodeField.userData.body true

private def descAfterReturn : Row where
  anchors := [Span.at 0x406407 [0x402df9]]
  live := [⟨0x402dfe,0x402e1c,[]⟩]
  bytes := [(0x447a50,0x447a68)]

private def cursorAfterLoad : Row where
  anchors := [Span.at 0x402e06]
  live := [⟨0x402e0e,0x402e1c,[]⟩]
  regs := [.rax]

set_option maxRecDepth 65536 in
private theorem nullRows : userBody.closed = true ∧ descAfterReturn.closed = true ∧
    cursorAfterLoad.closed = true := by decide +kernel

set_option maxRecDepth 65536 in
private theorem userReturnTarget {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (pc : s.RIP = 0x406407)
    (chain : [0x402df9] <+: callSites h) (run : Engine.step P s (.run i) = .next u es) :
    u.RIP = 0x402dfe := by
  have mem : (s.RIP,StepKind.ord .retPop .ret) ∈ All.allEntries := by rw [pc]; decide +kernel
  obtain ⟨_,holds,next⟩ := F4063b0.step406407 inv sel pc run
  obtain ⟨_,f,tail,stack,_,dest⟩ := ret_target inv (parts_of_src src) sel mem holds next
  obtain ⟨tail',eq⟩ := chain
  rw [callSites,stack,List.map_cons] at eq
  have caller : f.edge.before.RIP.toNat = 0x402df9 := (List.cons.inj eq).1.symm
  have member : f ∈ callStack h := stack ▸ List.mem_cons_self
  obtain ⟨_,_,_,_,_,length⟩ := callStack_origin member
  rw [caller,show gateCallLength 0x402df9 = some 5 by decide] at length
  have cont := (frame_fn inv member).choose_spec.2.2
  change f.continuation.toNat = f.edge.before.RIP.toNat + f.length at cont
  rw [caller,← Option.some.inj length] at cont
  exact dest.trans (BitVec.eq_of_toNat_eq cont)

set_option maxRecDepth 65536 in
private theorem returnedWords (calls : NullCallReturns) {h w i v} {z : Edge} (inv : Invariant installed h z.before w)
    (src : SourceFacts h z.before) (sel : Control.selected z.before) (pc : z.before.RIP = 0x406407)
    (chain : [0x402df9] <+: callSites h)
    (run : Engine.step P z.before (.run i) = .next z.after z.events)
    (post : Invariant installed (h ++ [z]) z.after v) :
    AttestWord z.after 0x447a50 0x447bb0 ∧ AttestWord z.after 0x447a60 24 := by
  have live : ∃ p ∈ userBody.live, onSpan h (ThreadContext.capture z.before) p :=
    ⟨⟨0x4063b0,0x406407,[0x402df9]⟩,by decide,
      by change 0x4063b0 ≤ z.before.RIP.toNat; rw [pc]; decide,
      by change z.before.RIP.toNat ≤ 0x406407; rw [pc]; decide,chain⟩
  obtain ⟨pre,a,q,core,j,split,old,dec,on,anchor,_,_,stay,_⟩ :=
    userBody.holds_regs_src nullRows.1 (by intro k hk; cases hk) rfl (by intro p hp; cases hp)
      inv src _ (here_capture sel) live
  have start : a.before.RIP = 0x402df9 := by
    rcases anchor with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,mem,_⟩
    · obtain rfl := List.mem_singleton.mp mem
      exact BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    · cases mem
  have full : Invariant installed (pre ++ a :: (core ++ [z])) z.after v := by simpa [split] using post
  have historical := (last_segment full.reached).2
  obtain ⟨_,after⟩ := attest_after_edge full
  have eq : (⟨a.before,.run j,a.after,a.events⟩ : Edge) = a := by rw [← dec]
  obtain ⟨front,ret,tail,cut,retPC,rest,active,ptr,cur⟩ := calls old (src_prefix src split) on start
    (PhaseSrc.anchor_step inv split dec) (eq ▸ after) historical (by simpa [eq] using full)
    (userReturnTarget inv src sel pc chain run)
  have last : tail = [] := by
    cases tail with
    | nil => rfl
    | cons y ys =>
      have atY : y.before = ret.after := path_head rest
      have rip : y.before.RIP = 0x402dfe := atY ▸ retPC
      have member : y ∈ core ++ [z] := cut ▸ List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rcases List.mem_append.mp member with earlier | same
      · obtain ⟨l,r,part⟩ := List.append_of_mem earlier
        obtain ⟨p,mem,lo,hi,_⟩ := stay l y r part _ (here_capture (atY ▸ active))
          (by change ReleasePC.reached y.before.RIP.toNat = true; rw [rip]; decide +kernel)
        have check : ∀ p ∈ userBody.live ++ userBody.anchors, ¬(p.lo ≤ 0x402dfe ∧ 0x402dfe ≤ p.hi) := by decide
        change p.lo ≤ y.before.RIP.toNat at lo
        change y.before.RIP.toNat ≤ p.hi at hi
        rw [rip] at lo hi
        exact (check _ mem ⟨lo,hi⟩).elim
      · obtain rfl := List.mem_singleton.mp same
        exact ((show (0x406407 : BitVec 64) ≠ 0x402dfe by decide) (pc.symm.trans rip)).elim
  subst tail
  have same : z.after = ret.after := path_nil rest
  exact same ▸ ⟨ptr,cur⟩

private theorem nullWords (calls : NullCallReturns) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s)
    (lo : 0x402dfe ≤ s.RIP.toNat) (hi : s.RIP.toNat ≤ 0x402e1c) :
    AttestWord s 0x447a50 0x447bb0 ∧ AttestWord s 0x447a60 24 := by
  obtain ⟨pre,e,v,tail,j,cut,old,dec,on,anch,_,bytes,_,_⟩ :=
    descAfterReturn.holds_src nullRows.2.1 (by intro k hk; cases hk)
      (fun p mem => by obtain rfl := List.mem_singleton.mp mem; exact PhaseSrc.calls_quiet (by decide +kernel) (by decide +kernel))
      (by intro p hp; cases hp) inv src _ (here_capture sel)
      ⟨_,List.mem_singleton_self _,lo,hi,List.nil_prefix⟩
  have full : Invariant installed (pre ++ e :: tail) s w := cut ▸ inv
  obtain ⟨_,post⟩ := attest_after_edge full
  rcases anch with ⟨_,p,mem,pos⟩ | ⟨_,mem,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have words := returnedWords calls old (src_prefix src cut) on
      (BitVec.eq_of_toNat_eq (Nat.le_antisymm pos.2.1 pos.1)) pos.2.2 (PhaseSrc.anchor_step inv cut dec) post
    constructor <;> intro j hj
    · exact (bytes _ ⟨(0x447a50,0x447a68),List.mem_singleton_self _,by dsimp; omega,by dsimp; omega⟩).trans (words.1 j hj)
    · exact (bytes _ ⟨(0x447a50,0x447a68),List.mem_singleton_self _,by dsimp; omega,by dsimp; omega⟩).trans (words.2 j hj)
  · cases mem

theorem nullFieldPointerStep (calls : NullCallReturns) {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (pc : s.RIP.toNat = 0x402e1c)
    (dst : u.RIP.toNat = 0x402e24) (run : Engine.step P s (.run i) = .next u es)
    (reached : ReleasePC.reached u.RIP.toNat = true) :
    HoldsAt gateTable (h ++ [⟨s,.run i,u,es⟩]) u (ThreadContext.capture u) := by
  have ip : s.RIP = 0x402e1c := BitVec.eq_of_toNat_eq pc
  have sp := phaseRsp_eq inv.endpoint.refined.machine sel ip (by decide)
  have words := nullWords calls inv src sel (pc ▸ (by decide)) (Nat.le_of_eq pc)
  have read : u.regValue .rcx = memLoad s.external (s.regValue .rsp + 0x80) 64 :=
    (F4011a0P06.row402e1c.step inv.endpoint.refined.machine sel ip run).1.writes
  rw [sp] at read
  have ptr := read.trans (AttestWord.memLoad_eq inv.endpoint.refined.machine sel words.1 (by decide) (by decide))
  apply encoderBufferLanding (base := .rcx) (index := .rax) (by rw [dst]; decide +kernel) reached ptr
  obtain ⟨_,e,_,_,old,sf,on,load,step,regs⟩ := HeaderArm.fromAnchor nullRows.2.2 rfl rfl rfl rfl rfl inv src sel
    (show HeaderArm.CoversPC cursorAfterLoad s.RIP.toNat from pc ▸ (by decide))
  have oldPC : e.before.RIP = 0x402e06 := BitVec.eq_of_toNat_eq load
  have oldSP := phaseRsp_eq old.endpoint.refined.machine on oldPC (by decide)
  have cur := (nullWords calls old sf on (load ▸ (by decide)) (load ▸ (by decide))).2
  have write : e.after.regValue .rax = memLoad e.before.external (e.before.regValue .rsp + 0x90) 64 :=
    (F4011a0P06.row402e06.step old.endpoint.refined.machine on oldPC step).1.writes
  rw [oldSP] at write
  have idx := write.trans (AttestWord.memLoad_eq old.endpoint.refined.machine on cur (by decide) (by decide))
  rw [own_regs (r := {anchors := [],live := [],regs := [.rax]}) (pc ▸ (by decide +kernel)) inv sel rfl run .rax (by simp),
    regs .rax (List.mem_singleton_self _),idx]
  decide

end ProvableZdr.Gate.Proof.Pid1Prov
