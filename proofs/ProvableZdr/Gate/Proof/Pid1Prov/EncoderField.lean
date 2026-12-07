import ProvableZdr.Gate.Proof.Pid1Prov.EncoderCopyHistory
import ProvableZdr.Gate.Proof.Sub.Port.AttestEncoderPayload

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 CallSetup Census
open Sub.Kept AttestEnc Receive CryptoBridge ProvableZdr.Gate.Contracts.Wire

def EncodeField.source : EncodeField → Nat
  | .userData => 0x40724f
  | .nonceName => 0x407258
  | .nonce => 0x4510c0
  | .keyName => 0x40725d
  | .key => 0x447ac8

def EncodeField.count : EncodeField → Nat
  | .userData => 9
  | .nonceName => 5
  | .nonce => 32
  | .keyName => 10
  | .key => 65

def EncodeField.cursor : EncodeField → Nat
  | .userData => 14
  | .nonceName => 25
  | .nonce => 31
  | .keyName => 65
  | .key => 76


structure EncodeField.Enter (p : EncodeField) (s : KernelState) : Prop where
  solo : Solo pid1 s
  rip : s.RIP = p.entry
  sp : s.regValue .rsp = 0x4479c8
  bx : s.regValue .rbx = 0x44e040
  di : s.regValue .rdi = 0x447a50
  si : s.regValue .rsi = BitVec.ofNat 64 p.source
  dx : s.regValue .rdx = BitVec.ofNat 64 p.count
  ptr : AttestWord s 0x447a50 0x447bb0
  cap : AttestWord s 0x447a58 0xa0
  cur : AttestWord s 0x447a60 (BitVec.ofNat 64 p.cursor)
  ret : AttestWord s 0x4479c8 (p.call + 5)

private def EncodeField.setup : EncodeField → BitVec 64
  | .userData => 0x402d96 | .nonceName => 0x402dfe | .nonce => 0x402e4c
  | .keyName => 0x402e6d | .key => 0x402e8e

private structure EncodeField.Ready (p : EncodeField) (s : KernelState) : Prop where
  solo : Solo pid1 s
  rip : s.RIP = p.setup
  sp : s.regValue .rsp = 0x4479d0
  bx : s.regValue .rbx = 0x44e040
  inputs : match p with
    | .userData => s.regValue .r14 = 0x447bb0
    | p => (s.regValue .rax).setWidth 8 = 0xff ∧ AttestWord s 0x447a50 0x447bb0 ∧
        AttestWord s 0x447a58 0xa0 ∧ AttestWord s 0x447a60 (BitVec.ofNat 64 (if p = .nonceName then 24 else p.cursor))

private theorem readyAfterReturn {p q : EncodeField} (previous : p.previous = some q) {a steps t h w}
    (entered : q.Enter a) (path : DispatcherPath a steps t) (inv : Invariant installed (h ++ steps) t w)
    (endPC : t.RIP = p.call) :
    ∃ front ret tail, steps = front ++ ret :: tail ∧ DispatcherPath ret.after tail t ∧ p.Ready ret.after := by
  have outside : t.RIP.toNat < 0x4063b0 ∨ 0x40681e < t.RIP.toNat := by rw [endPC]; cases p <;> decide
  cases p <;> simp only [EncodeField.previous,reduceCtorEq,Option.some.injEq] at previous
  all_goals first | contradiction | subst q
  · obtain ⟨front,ret,tail,cut,_,ip,rest,solo,sp,bx,al,ptr,cap,cur,_⟩ :=
      exec_tstr (src := 0x40724f) (count := 9) (len := 14)
      (by decide) (by decide) (.inr (by decide)) (.inl (by decide)) (.inl (by decide)) attest_memcpy_specs.1
      path inv entered.solo entered.rip entered.sp entered.di entered.si entered.dx entered.ptr entered.cap entered.cur entered.ret outside
    exact ⟨front,ret,tail,cut,rest,solo,ip,sp,bx.trans entered.bx,al,ptr,cap,cur⟩
  · obtain ⟨front,ret,tail,cut,_,ip,rest,solo,sp,bx,al,ptr,cap,cur,_⟩ :=
      exec_tstr (src := 0x407258) (count := 5) (len := 25)
      (by decide) (by decide) (.inr (by decide)) (.inl (by decide)) (.inl (by decide)) attest_memcpy_specs.2.1
      path inv entered.solo entered.rip entered.sp entered.di entered.si entered.dx entered.ptr entered.cap entered.cur entered.ret outside
    exact ⟨front,ret,tail,cut,rest,solo,ip,sp,bx.trans entered.bx,al,ptr,cap,cur⟩
  · obtain ⟨front,ret,tail,cut,_,ip,rest,solo,sp,bx,al,ptr,cap,cur,_⟩ :=
      exec_bstr (src := 0x4510c0) (count := 32) (len := 31)
      (by decide) (by decide) (by decide) (.inl (by decide)) (.inr (by decide)) (.inr (by decide)) attest_memcpy_specs.2.2.1
      path inv entered.solo entered.rip entered.sp entered.di entered.si entered.dx entered.ptr entered.cap entered.cur entered.ret outside
    exact ⟨front,ret,tail,cut,rest,solo,ip,sp,bx.trans entered.bx,al,ptr,cap,cur⟩
  · obtain ⟨front,ret,tail,cut,_,ip,rest,solo,sp,bx,al,ptr,cap,cur,_⟩ :=
      exec_tstr (src := 0x40725d) (count := 10) (len := 65)
      (by decide) (by decide) (.inr (by decide)) (.inl (by decide)) (.inl (by decide)) attest_memcpy_specs.2.2.2.1
      path inv entered.solo entered.rip entered.sp entered.di entered.si entered.dx entered.ptr entered.cap entered.cur entered.ret outside
    exact ⟨front,ret,tail,cut,rest,solo,ip,sp,bx.trans entered.bx,al,ptr,cap,cur⟩

private theorem callFromSetup (p : EncodeField) {a steps t h w}
    (st : p.Ready a) (path : DispatcherPath a steps t) (inv : Invariant installed (h ++ steps) t w)
    (endPC : t.RIP = p.entry) :
    ∃ front e tail, steps = front ++ e :: tail ∧ (∃ i, e.decision = .run i) ∧
      Control.selected e.before ∧ e.before.RIP = p.call ∧ p.Enter e.after := by
  cases p with
  | userData =>
    obtain ⟨a0,e,tail,cut,ran,on,ip,entry,_,solo,sp,bx,atDI,atSI,atDX,ptrU,capU,curU,ret,_⟩ :=
      exec_init_hdr_to_call1 path inv st.solo st.rip st.sp st.inputs (by rw [endPC]; decide)
    exact ⟨a0,e,tail,cut,ran,on,ip,solo,entry,sp,bx.trans st.bx,atDI,atSI,atDX,ptrU,capU,curU,ret⟩
  | nonceName =>
    obtain ⟨al,ptr,cap,cur⟩ := st.inputs
    obtain ⟨a0,e,tail,cut,ran,on,ip,entry,_,solo,sp,bx,atDI,atSI,atDX,ptrU,capU,curU,ret,_⟩ :=
      exec_null_to_call2 path inv st.solo st.rip st.sp al ptr cap cur (by rw [endPC]; decide)
    exact ⟨a0,e,tail,cut,ran,on,ip,solo,entry,sp,bx.trans st.bx,atDI,atSI,atDX,ptrU,capU,curU,ret⟩
  | nonce =>
    obtain ⟨al,ptr,cap,cur⟩ := st.inputs
    obtain ⟨a0,e,tail,cut,ran,on,ip,entry,_,solo,sp,bx,atDI,atSI,atDX,ret,frame⟩ :=
      exec_seg_to_call3 path inv st.solo st.rip st.sp st.bx al (by rw [endPC]; decide)
    exact ⟨a0,e,tail,cut,ran,on,ip,solo,entry,sp,bx,atDI,atSI,atDX,
      fun j hj => (frame _ (by omega)).trans (ptr j hj),fun j hj => (frame _ (by omega)).trans (cap j hj),
      fun j hj => (frame _ (by omega)).trans (cur j hj),ret⟩
  | keyName =>
    obtain ⟨al,ptr,cap,cur⟩ := st.inputs
    obtain ⟨a0,e,tail,cut,ran,on,ip,entry,_,solo,sp,bx,atDI,atSI,atDX,ret,frame⟩ :=
      exec_seg_to_call4 path inv st.solo st.rip st.sp al (by rw [endPC]; decide)
    exact ⟨a0,e,tail,cut,ran,on,ip,solo,entry,sp,bx.trans st.bx,atDI,atSI,atDX,
      fun j hj => (frame _ (by omega)).trans (ptr j hj),fun j hj => (frame _ (by omega)).trans (cap j hj),
      fun j hj => (frame _ (by omega)).trans (cur j hj),ret⟩
  | key =>
    obtain ⟨al,ptr,cap,cur⟩ := st.inputs
    obtain ⟨a0,e,tail,cut,ran,on,ip,entry,_,solo,sp,bx,atDI,atSI,atDX,ret,frame⟩ :=
      exec_seg_to_call5 path inv st.solo st.rip st.sp al (by rw [endPC]; decide)
    exact ⟨a0,e,tail,cut,ran,on,ip,solo,entry,sp,bx.trans st.bx,atDI,atSI,atDX,
      fun j hj => (frame _ (by omega)).trans (ptr j hj),fun j hj => (frame _ (by omega)).trans (cap j hj),
      fun j hj => (frame _ (by omega)).trans (cur j hj),ret⟩

/-- Append an observed admissible edge to a dispatcher path. -/
theorem pathSnoc {a body s} (path : DispatcherPath a body s) {d u es}
    (step : Engine.step P s d = .next u es) :
    DispatcherPath a (body ++ [⟨s,d,u,es⟩]) u := by
  induction path with
  | nil => exact .cons step (fun _ => trivial) .nil
  | cons run permit tail ih => exact .cons run permit (ih step)

/-- A selected CALL produced on this prefix must be the observed last edge when
no earlier selected run was at that site. -/
theorem lastMeasuredCall {rows front tail : List Edge} {e x : Edge} {pc : BitVec 64}
    (noEarlier : ∀ y ∈ rows, ∀ i, y.decision = .run i → Control.selected y.before → y.before.RIP ≠ pc)
    (cut : rows ++ [e] = front ++ x :: tail) (ran : ∃ i, x.decision = .run i)
    (active : Control.selected x.before) (site : x.before.RIP = pc) : x = e := by
  have mem : x ∈ rows ++ [e] := cut ▸ List.mem_append_right _ List.mem_cons_self
  rcases List.mem_append.mp mem with before | last
  · obtain ⟨i,dec⟩ := ran
    exact (noEarlier x before i dec active site).elim
  · exact List.mem_singleton.mp last

/-- The descriptor and operands immediately after this dispatcher CALL. -/
def EncodeField.EnteredAt (p : EncodeField) : Prop :=
  ∀ {h s w i u es v}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP = p.call → Engine.step P s (.run i) = .next u es →
    Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u v → p.Enter u

private theorem enterAfterPrevious (p : EncodeField)
    (ih : ∀ q, p.previous = some q → q.EnteredAt) : p.EnteredAt := by
  intro h s w i u es v inv src sel pc run post
  obtain ⟨pre,e,body,j,w0,split,prior,dec,on,anchor,clean⟩ :=
    (EncodeCut.outer p).history inv src sel pc List.nil_prefix
  let observed : Edge := ⟨s,.run i,u,es⟩
  have ended := ((EncodeCut.outer p).step inv sel pc run).2.1
  have full : Invariant installed (pre ++ e :: body) s w := split ▸ inv
  obtain ⟨atAnchor,path⟩ := last_segment full.reached
  obtain ⟨pieces,suffix,fileReady⟩ : ∃ parts : List Edge, ∃ rest : List Edge,
        pre ++ e :: body = parts ++ rest ∧ (∃ a, DispatcherPath a rest s ∧ p.Ready a) ∧
        (∀ x ∈ rest, x ∈ body) := by
    cases prev : p.previous with
    | none =>
      have first : p = .userData := by cases p <;> simp_all [EncodeField.previous]
      subst p
      have solo := dispatcher_solo prior.endpoint on (by rw [anchor]; decide)
      have sp := phaseRsp_eq prior.endpoint.refined.machine on anchor (by decide)
      have bx : e.before.regValue .rbx = 0x44e040 :=
        Session.Src.rbx_at _ (Nat.le_refl _) prior (src_prefix src split) _ (here_capture on)
          ⟨⟨0x402bdf,0x4030d6,[]⟩, by decide +kernel,
           by change 0x402bdf ≤ e.before.RIP.toNat; rw [anchor]; decide,
           by change e.before.RIP.toNat ≤ 0x4030d6; rw [anchor]; decide,List.nil_prefix⟩
      have beginning : DispatcherPath e.before (e :: body) s := by
        cases e; exact .cons atAnchor (fun _ => trivial) path
      obtain ⟨front,ret,tail,cut,before,ip,cont,alone,stack,base,r14,_⟩ :=
        exec_memset_attest beginning full solo anchor sp (by rw [pc]; decide)
      refine ⟨pre ++ front ++ [ret],tail,by simp [cut],⟨ret.after,cont,alone,ip,stack,base.trans bx,r14⟩,?_⟩
      intro x mem
      cases front with
      | nil => simp_all
      | cons a b => have same := (List.cons.inj cut).2; simp [same,mem]
    | some q =>
      rw [dec] at atAnchor
      obtain ⟨v0,after⟩ := attest_after_edge full
      have eq : (⟨e.before,.run j,e.after,e.events⟩ : Edge) = e := by rw [← dec]
      have beforePC : e.before.RIP = q.call := by simpa [EncodeCut.start,prev] using anchor
      have old := ih q prev prior (src_prefix src split) on beforePC atAnchor (eq ▸ after)
      have hist : Invariant installed ((pre ++ [e]) ++ body) s w := by simpa using full
      obtain ⟨front,ret,tail,cut,cont,ready⟩ := readyAfterReturn prev old path hist pc
      exact ⟨pre ++ [e] ++ front ++ [ret],tail,by simp [cut],⟨ret.after,cont,ready⟩,
        fun x mem => cut ▸ List.mem_append_right _ (List.mem_cons_of_mem _ mem)⟩
  obtain ⟨eq,⟨start,tail,ready⟩,sub⟩ := fileReady
  have post' : Invariant installed (pieces ++ (suffix ++ [observed])) u v := by
    rw [← List.append_assoc,← eq,← split]; exact post
  have lastPath : DispatcherPath start (suffix ++ [observed]) u :=
    pathSnoc tail run
  obtain ⟨front,call,rest,cut,ran,active,atCall,entered⟩ := callFromSetup p ready lastPath post' ended
  have same := lastMeasuredCall (fun y mem => clean y (sub y mem)) cut ran active atCall
  rw [same] at entered
  exact entered

theorem EncodeField.entered : ∀ p : EncodeField, p.EnteredAt := by
  have user : EncodeField.userData.EnteredAt := enterAfterPrevious .userData (by intro q eq; cases eq)
  have name : EncodeField.nonceName.EnteredAt := enterAfterPrevious .nonceName (by rintro q ⟨⟩; exact user)
  have nonce : EncodeField.nonce.EnteredAt := enterAfterPrevious .nonce (by rintro q ⟨⟩; exact name)
  have keyName : EncodeField.keyName.EnteredAt := enterAfterPrevious .keyName (by rintro q ⟨⟩; exact nonce)
  have key : EncodeField.key.EnteredAt := enterAfterPrevious .key (by rintro q ⟨⟩; exact keyName)
  intro p
  cases p <;> assumption

/-- Locate the observed inner CALL from the relevant dispatcher invocation. -/
theorem EncodeField.copyCall (p : EncodeField) {a steps t h w} (entered : p.Enter a)
    (path : DispatcherPath a steps t) (inv : Invariant installed (h ++ steps) t w)
    (ip : t.RIP = 0x4067f0) :
    EncoderCopyCall steps p.copy (0x447bb0 + p.cursor + (if p.entry = 0x406520 then 2 else 1)) p.count := by
  have outside : t.RIP.toNat < 0x4063b0 ∨ 0x406577 < t.RIP.toNat := by rw [ip]; decide
  cases p with
  | userData =>
    exact tstr_to_copy (src := 0x40724f) (count := 9) (len := 14)
      (by decide) (by decide) (.inr (by decide)) (.inl (by decide)) (.inl (by decide)) attest_memcpy_specs.1
      path inv entered.solo entered.rip entered.sp entered.di entered.si entered.dx entered.ptr entered.cap entered.cur entered.ret outside
  | nonceName =>
    exact tstr_to_copy (src := 0x407258) (count := 5) (len := 25)
      (by decide) (by decide) (.inr (by decide)) (.inl (by decide)) (.inl (by decide)) attest_memcpy_specs.2.1
      path inv entered.solo entered.rip entered.sp entered.di entered.si entered.dx entered.ptr entered.cap entered.cur entered.ret outside
  | nonce =>
    exact bstr_to_copy (src := 0x4510c0) (count := 32) (len := 31)
      (by decide) (by decide) (by decide) (.inl (by decide)) (.inr (by decide)) (.inr (by decide)) attest_memcpy_specs.2.2.1
      path inv entered.solo entered.rip entered.sp entered.di entered.si entered.dx entered.ptr entered.cap entered.cur entered.ret outside
  | keyName =>
    exact tstr_to_copy (src := 0x40725d) (count := 10) (len := 65)
      (by decide) (by decide) (.inr (by decide)) (.inl (by decide)) (.inl (by decide)) attest_memcpy_specs.2.2.2.1
      path inv entered.solo entered.rip entered.sp entered.di entered.si entered.dx entered.ptr entered.cap entered.cur entered.ret outside
  | key =>
    exact bstr_to_copy (src := 0x447ac8) (count := 65) (len := 76)
      (by decide) (by decide) (by decide) (.inl (by decide)) (.inr (by decide)) (.inl (by decide)) attest_memcpy_specs.2.2.2.2
      path inv entered.solo entered.rip entered.sp entered.di entered.si entered.dx entered.ptr entered.cap entered.cur entered.ret outside

end ProvableZdr.Gate.Proof.Pid1Prov
