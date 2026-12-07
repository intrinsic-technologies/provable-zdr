import ProvableZdr.Gate.Proof.Pid1Prov.WrapperLive
import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Contracts.CallSetup.RetOrigin
import ProvableZdr.Gate.Census.Prov.PassiveArrival
import ProvableZdr.Gate.Census.Prov.CleanupFrames

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.Bridge CallSetup Census Census.Prov
open X86 X86.Machine X86.Syntax X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM

private theorem retReg {h s i u es} (m : Control.MachineControl h s) (on : Control.selected s)
    (ret : Pid1Phase.RetSuccessor s) (run : Engine.step P s (.run i) = .next u es)
    (g : Syntax.Reg) (hr : g ∈ wrapperPreserved) : u.regValue g = s.regValue g := by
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
  simp only [wrapperPreserved,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact holds.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl
  · exact holds.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl
  · exact holds.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl
  · exact holds.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
  · exact holds.agrees.agree (.reg 14) (of_decide_eq_true rfl) rfl
  · exact holds.agrees.agree (.reg 15) (of_decide_eq_true rfl) rfl

/-- All ingresses to this loop come from its listed rows or a return from a
measured wrapper whose CALL was itself a loop instruction. -/
def LoopIngress (pcs sources : List Nat) : Prop :=
  ∀ n ∈ pcs, 0x400000 < n ∧ n < 0x407000 ∧ (∀ p ∈ syscallPCs.map BitVec.toNat, p+2 ≠ n) ∧
    n ∉ ReleasePC.repeatString ∧ n ∉ indirectTargets ∧ (∀ r ∈ ReleasePC.cryptoCalls, r.2.2 ≠ n) ∧
    (∀ p ∈ gateDirectSources n, p ∈ sources) ∧
    ∀ p ∈ (previousStart n).toList, p ∈ sources ∧ (∀ k ∈ (gateCallLength p).toList,
      k = 5 ∧ p ∈ pcs ∧ loopWrappers.any (fun b => relativeBranchAt p == some (wrapperEntryPC b)) = true)

set_option synthInstance.maxSize 4096 in
instance (pcs sources) : Decidable (LoopIngress pcs sources) := by
  unfold LoopIngress
  infer_instance

private theorem earlierSource {h s pre e tail} (src : SourceFacts h s) (cut : h = pre ++ e :: tail) :
    SourceFacts pre e.before := by
  obtain ⟨⟨mi,extra⟩,_⟩ := src.past cut
  exact ⟨mi,extra,fun {p x xs} eq => src.past (pre := p) (tail := xs ++ e :: tail) (by simp [cut,eq])⟩

/-- Follow an actual loop invocation. A return uses the register and RSP of
its matched CALL, even when a read blocked and another task ran in between. -/
theorem loopInvariantFromArchive {pcs sources : List Nat} (fact : ThreadContext → Prop)
    (A : List Edge → KernelState → Prop)
    (frames : ∀ {h s}, A h s → FrameArchive h)
    (restrictA : ∀ {h s pre e tail}, A h s → h = pre ++ e :: tail → A pre e.before)
    (checked : LoopIngress pcs sources)
    (ordinary : ∀ {h s w i u es}, Invariant installed h s w → A h s → Control.selected s →
      s.RIP.toNat ∈ sources → u.RIP.toNat ∈ pcs →
      (s.RIP.toNat ∈ (previousStart u.RIP.toNat).toList ∨ s.RIP.toNat ∈ gateDirectSources u.RIP.toNat) →
      (s.RIP.toNat ∈ pcs → fact (ThreadContext.capture s)) →
      Engine.step P s (.run i) = .next u es → fact (ThreadContext.capture u))
    (returned : ∀ {h t w}, Invariant installed h t w → A h t → Control.selected t →
      ∀ b : ThreadContext, let a := ThreadContext.capture t; a.RIP.toNat ∈ pcs → b.RIP.toNat ∈ pcs →
      gateCallLength a.RIP.toNat = some 5 → previousStart b.RIP.toNat = some a.RIP.toNat →
      b.get .rsp = a.get .rsp → (∀ r ∈ wrapperPreserved, b.get r = a.get r) → fact a → fact b)
    {h s w ctx} (inv : Invariant installed h s w) (src : A h s)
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
      have before := restrictA src (pre := pre) (e := e) (tail := []) rfl
      obtain ⟨mi,liveFrames,stackFacts⟩ := frames src pre e [] rfl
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
            apply ordinary prior before on (origin.elim (fun hit => (prev _ hit).1) (direct _)) pos origin _ run
            intro mem
            exact ih _ short prior before (Control.activeContext on.1 on.2) mem rfl
          · obtain ⟨f,older,stack,top⟩ := (privconst% ProvableZdr.Gate.Census.StackAligned
              ProvableZdr.Gate.Proof.Census.retAligned_of_stackAndSwitch) stackFacts prior on ret.1 ret.2.1 ret.2.2
            have mem : f ∈ callStack pre := stack ▸ List.mem_cons_self
            obtain ⟨front,body,c,j,cut,_,_,old,_,sel,_,adj,_,_,_,sp⟩ :=
              ret_origin_of_slot prior on ret.1 ret.2.1 ret.2.2 run arrived stack (liveFrames f mem) top
            obtain ⟨_,_,_,_,_,len⟩ := callStack_origin mem
            obtain ⟨five,callPC,wrapped⟩ :=
              (prev _ (by rw [adj]; exact List.mem_cons_self)).2 f.length (by rw [len]; exact List.mem_cons_self)
            obtain ⟨b,listed,found⟩ := List.any_eq_true.mp wrapped
            have target := beq_iff_eq.mp found
            have head : (callStack pre).head? = some f := by rw [stack]; rfl
            have preserved := liveWrapperRegisters listed prior (fun e mem => by
              obtain ⟨p,t,split⟩ := List.append_of_mem mem
              exact (frames before p e t split).1) head (five ▸ len) target
              (Control.activeContext on.1 on.2)
            have less : front.length < n := by rw [cut,List.length_append,List.length_cons] at short; omega
            have base := ih _ less old (restrictA before cut) (Control.activeContext sel.1 sel.2) callPC rfl
            change stackPtr s = stackPtr f.edge.before at sp
            change s.regValue .rsp = f.edge.before.regValue .rsp at sp
            apply returned old (restrictA before cut) sel (ThreadContext.capture s) callPC pos (five ▸ len) adj sp _ base
            intro r mem
            exact (retReg prior.endpoint.refined.machine on ret run r mem).trans (preserved r mem)

theorem loopInvariant_of_rows {pcs sources : List Nat} (fact : ThreadContext → Prop)
    (checked : LoopIngress pcs sources)
    (ordinary : ∀ {h s w i u es}, Invariant installed h s w → SourceFacts h s → Control.selected s →
      s.RIP.toNat ∈ sources → u.RIP.toNat ∈ pcs →
      (s.RIP.toNat ∈ pcs → fact (ThreadContext.capture s)) →
      Engine.step P s (.run i) = .next u es → fact (ThreadContext.capture u))
    (returned : ∀ a b : ThreadContext, a.RIP.toNat ∈ pcs → b.RIP.toNat ∈ pcs →
      gateCallLength a.RIP.toNat = some 5 → previousStart b.RIP.toNat = some a.RIP.toNat →
      b.get .rsp = a.get .rsp → (∀ r ∈ wrapperPreserved, b.get r = a.get r) → fact a → fact b)
    {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (vis : Control.scrubContext s = some ctx) (pos : ctx.RIP.toNat ∈ pcs) : fact ctx := by
  apply loopInvariantFromArchive fact SourceFacts _ (fun src cut => earlierSource src cut) checked _ _ inv src vis pos
  · intro g t source pre e post cut
    obtain ⟨⟨mi,extra⟩,_⟩ := source.past cut
    exact ⟨mi,extra.liveFrames,extra.stack.toSS⟩
  · intro g t v i u es prior source on start finish _ old run
    exact ordinary prior source on start finish old run
  · intro g t v _ _ _ b
    exact returned (ThreadContext.capture t) b

/-- A callee-saved register equals the same stack-local address on every loop visit. -/
theorem loopLocal_of_rows {pcs sources : List Nat} {reg : Syntax.Reg} {offset : BitVec 64}
    (register : reg ∈ wrapperPreserved) (checked : LoopIngress pcs sources)
    (ordinary : ∀ {h s w i u es}, Invariant installed h s w → Control.selected s →
      s.RIP.toNat ∈ sources → u.RIP.toNat ∈ pcs →
      (s.RIP.toNat ∈ pcs → s.regValue reg = s.regValue .rsp + offset) →
      Engine.step P s (.run i) = .next u es → u.regValue reg = u.regValue .rsp + offset)
    {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (vis : Control.scrubContext s = some ctx) (pos : ctx.RIP.toNat ∈ pcs) :
    ctx.get reg = ctx.get .rsp + offset := by
  apply loopInvariant_of_rows (fun c => c.get reg = c.get .rsp + offset) checked _ _ inv src vis pos
  · intro h s w i u es prior _ on start finish old step
    exact ordinary prior on start finish old step
  · intro a b _ _ _ _ sp regs old
    rw [regs reg register,sp,old]

end ProvableZdr.Gate.Proof.Pid1Prov
