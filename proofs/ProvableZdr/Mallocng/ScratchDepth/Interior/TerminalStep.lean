import ProvableZdr.Mallocng.ScratchDepth.Interior.ReturnEdge
import ProvableZdr.Mallocng.ScratchDepth.Interior.ImageFloor

namespace ProvableZdr.Mallocng.ScratchDepth.Interior

open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs

variable {img : Image KernelData} {G : Image.Instrs engineMachine img} {layout : AllocatorLayout G}

/-- A branch to another reachable block of this activation (live-RSP,
    `DeadRspNeutral`, or `EpilogueFpBlock`). -/
theorem localJump {entry outer base f b stack k s s' t' d} {args : Values Value Reg.count}
    (known : BlockAllowed layout t') (member : layout.member f) (reach : layout.reach f b)
    (frames : Frames layout.depthAt entry outer base stack)
    (fReach : FrameReach layout.reach outer stack)
    (floor : 0x401000 + layout.maxDepth + 8 ≤ base.toNat)
    (here : AtDepth base d s)
    (hrsp : rsp s' = args[4].get 64)
    (delta : args[4].get 64 = rsp s + BitVec.ofNat 64 d - BitVec.ofNat 64 (layout.depthAt f b))
    (enter : Thread.enter img f b args k stack = some t') :
    Active layout entry outer t' s' := by
  obtain ⟨F,body,hF,hb,rfl⟩ := Thread.enter_eq_some enter
  cases found : img.entry f with
  | none => simp [Image.func,found] at hF
  | some e =>
    obtain rfl := Option.some.inj ((Image.func_of_entry found).symm.trans hF)
    obtain ⟨notDead, hclass⟩ := known reach e found
    have small := layout.depth_le_max found member reach (by rw [hb]; rfl) notDead hclass
    apply Active.enterBlock enter known member reach floor frames fReach
    refine ⟨?_,by omega⟩
    rw [hrsp,delta,here.address,BitVec.sub_add_cancel]

/-- A direct call in the fixed image cannot cross the protected text floor.
    It installs the caller's actual reachable continuation in the nested stack. -/
theorem directCall {entry outer base f b g stack k s s' t' d pc} {args : Values Value Reg.count}
    (known : BlockAllowed layout t') (code : img.code = ProvableZdr.Llama2c.Img.code)
    (frames : Frames layout.depthAt entry outer base stack)
    (fReach : FrameReach layout.reach outer stack)
    (floor : 0x401000 + layout.maxDepth + 8 ≤ base.toNat)
    (here : AtDepth base d s) (small : d ≤ layout.maxDepth)
    (hrsp : rsp s' = args[4].get 64) (value : args[4].get 64 = rsp s - 8)
    (cont : layout.depthAt f b = d) (contReach : layout.reach f b) (callee : layout.member g)
    (saved : Writable img.code s.external (rsp s-8) 8)
    (enter : Thread.enterFn img g args k (.call f b pc :: stack) = some t') :
    Active layout entry outer t' s' := by
  have room : d+8 ≤ base.toNat := by omega
  have physical : rsp s' = rsp s - 8 := hrsp.trans value
  obtain ⟨child,chain,atChild⟩ := frames.push_at_depth here cont room physical
  have savedSp : rsp s-8 = base - BitVec.ofNat 64 (d+8) := by
    rw [here.address,BitVec.ofNat_add]
    bv_omega
  have ofNat : (BitVec.ofNat 64 (d+8)).toNat = d+8 := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt room base.isLt)
  have within : base.toNat ≤ (rsp s-8).toNat + (layout.maxDepth + 8) := by
    rw [savedSp,BitVec.toNat_sub_of_le (by rw [BitVec.le_def,ofNat]; exact room),ofNat]
    omega
  have z : child = rsp s-8 := by simpa only [BitVec.sub_zero,physical] using atChild.address.symm
  exact Active.enterFn enter known callee
    (z ▸ call_stays_above_text layout.maxDepthImage floor within (code ▸ saved)) chain atChild
    (.call contReach fReach)

private theorem regsAt_rsp {m : Nat} {args : Values Value Reg.count} {u : KernelState}
    (hregs : RegsAt m args u) (hlive : Live m 4) : rsp u = args[4].get 64 := by
  have h := hregs 4 (by decide) hlive
  exact congrArg (Value.get 64) h.symm

/-- Classify the actual terminal transfer of a live-RSP block. A matching root
    RET is the only successful user return omitted from this step. -/
theorem terminalNext {entry outer base fn label stack s s' t' root d n map addr enc count}
    {e : Entry KernelData} {blockCode : CodeMap} {v : Values Value n} {k : KernelData}
    {tail : Body KernelData n} {input : StepInputs}
    (allowed : Permits layout t') (code : img.code = ProvableZdr.Llama2c.Img.code)
    (found : img.entry fn = some e)
    (member : layout.member fn) (frames : Frames layout.depthAt entry outer base stack)
    (callers : Callers layout.member outer stack)
    (fReach : FrameReach layout.reach outer stack)
    (reachBody : ReachBody (layout.reach fn) tail)
    (dj : DeadJumpOk
      (fun b' => layout.isNeutral fn b' ∨ ∃ fpOff fpDelta, layout.isEpilogue fn b' fpOff fpDelta)
      img.code (.last map addr enc count tail))
    (floor : 0x401000 + layout.maxDepth + 8 ≤ base.toNat)
    (here : AtDepth base d s) (small : d ≤ layout.maxDepth)
    (native : InstrLast engineMachine img.code blockCode
      (ReachedV engineMachine img.code e.fn.code e.place (G.ctx fn) e.func) map addr enc tail)
    (start : InstrStart engineMachine img.code blockCode map addr enc v k s)
    (shape : ExitGeometry layout.depthAt layout.member fn img.code s.external (rsp s) d
      (tail.eval (dialect img.code) v k))
    (interior : ∀ out, tail.eval (dialect img.code) v k = .returned out → stack ≠ outer)
    (go : Thread.transfer img fn label stack (tail.eval (dialect img.code) v k) = .next t')
    (after : ThreadAt G root t' s')
    (step : Engine.step Machine.Profile.platform s (.run input) = .next s' []) :
    Active layout entry outer t' s' ∧ Callers layout.member outer t'.stack := by
  have nonStuck : tail.eval (dialect img.code) v k ≠ .stuck := by
    intro hstuck
    rw [hstuck, Thread.transfer_stuck] at go
    contradiction
  obtain ⟨u, hstep, _, _, hreached⟩ := native.run v k s start nonStuck input
  rw [step] at hstep
  cases hstep
  obtain ⟨_, _, hat⟩ := hreached
  cases htr : tail.eval (dialect img.code) v k with
  | stuck => exact (nonStuck htr).elim
  | returned out =>
    rw [htr] at shape go hat
    obtain ⟨popped,rfl⟩ := shape
    obtain ⟨_, hregs, _⟩ := hat
    have hrsp : rsp s' = out.values[4].get 64 := regsAt_rsp hregs (layout.retRspLive fn e member found)
    exact nestedRet allowed frames callers fReach floor here hrsp popped (interior out htr) go
  | jump loc =>
    rw [htr] at shape go hat
    rcases loc with ⟨target,args,k'⟩
    cases target with
    | «local» b =>
      have en := Thread.Outcome.ofOption_eq_next.mp go
      have bReach : layout.reach fn b := reachBody.eval_local htr
      have bAllowed := allowed.block en member
      have hrsp : rsp s' = (args[4]'(by exact (by decide : 4 < Reg.count))).get 64 := by
        have hpair : ¬ DeadBlock e.func b ∧
            ((4,4) ∈ ((G.fn fn e found).instrs b).map ∨ layout.isNeutral fn b ∨
             ∃ fpOff fpDelta, layout.isEpilogue fn b fpOff fpDelta) := by
          obtain ⟨_,_,_,_,rfl⟩ := Thread.enter_eq_some en
          exact bAllowed bReach e found
        rcases hpair.2 with hlive | hneut | hep
        · have hstart : StartLive G t' := by
            obtain ⟨_,_,_,_,rfl⟩ := Thread.enter_eq_some en
            intro e' found'
            obtain rfl := Option.some.inj (found.symm.trans found')
            exact hlive
          exact hstart.rsp en after
        · exact dj start htr (.inl hneut) step
        · exact dj start htr (.inr hep) step
      exact ⟨localJump bAllowed member bReach frames fReach floor here hrsp shape en,
        Thread.enter_stack_eq en ▸ callers⟩
    | fn g =>
      obtain ⟨pass,rfl,callee⟩ := shape
      obtain ⟨_, hregs, _, _⟩ := hat
      have en := Thread.Outcome.ofOption_eq_next.mp go
      obtain ⟨F', _, hF', _, _⟩ := Thread.enterFn_eq_some en
      obtain ⟨e', found', _⟩ := Image.func_eq_some hF'
      have hsig : (G.ctx fn).sigOf g = e'.func.sig :=
        (G.sigs fn g e' found').trans (G.fnSig g e' found').symm
      rw [hsig] at hregs
      have hrsp : rsp s' = (args[4]'(by exact (by decide : 4 < Reg.count))).get 64 :=
        regsAt_rsp hregs (layout.argRspLive g e' callee found')
      have known := allowed.fn en callee
      have depth : AtDepth base 0 s' := ⟨hrsp.trans (pass.trans here.address), here.room⟩
      exact ⟨Active.enterFn en known callee floor frames depth fReach,
        Thread.enterFn_stack_eq en ▸ callers⟩
    | dyn | sys | trap | sigreturn => contradiction
  | call loc ret =>
    rw [htr] at shape go hat
    rcases loc with ⟨target,args,k'⟩
    rcases ret with @⟨_,dest,kept,arity,pc⟩
    cases target <;> cases dest <;> first
      | contradiction
      | (obtain ⟨value,cont,callee,wrote⟩ := shape
         obtain ⟨_, hregs, _, _⟩ := hat
         have en := Thread.Outcome.ofOption_eq_next.mp go
         obtain ⟨F', _, hF', _, _⟩ := Thread.enterFn_eq_some en
         obtain ⟨e', found', _⟩ := Image.func_eq_some hF'
         have hsig : (G.ctx fn).sigOf _ = e'.func.sig :=
           (G.sigs fn _ e' found').trans (G.fnSig _ e' found').symm
         rw [hsig] at hregs
         have hrsp : rsp s' = (args[4]'(by exact (by decide : 4 < Reg.count))).get 64 :=
           regsAt_rsp hregs (layout.argRspLive _ e' callee found')
         have contReach : layout.reach fn _ := reachBody.eval_call htr rfl
         exact ⟨directCall (allowed.fn en callee) code frames fReach floor here small hrsp value cont contReach callee wrote en,
           Thread.enterFn_stack_eq en ▸ .call member callers⟩)

/-- Classify the terminal transfer of a `DeadRspNeutral` block: it preserves
    physical `rsp` and jumps locally to a reachable block at the same depth. -/
theorem neutralTerminalNext {entry outer base fn label stack s s' t' n map addr enc count}
    {blockCode : CodeMap} {v : Values Value n} {k : KernelData}
    {tail : Body KernelData n} {input : StepInputs}
    (allowed : Permits layout t') (member : layout.member fn)
    (frames : Frames layout.depthAt entry outer base stack)
    (callers : Callers layout.member outer stack)
    (fReach : FrameReach layout.reach outer stack)
    (reachBody : ReachBody (layout.reach fn) tail)
    (floor : 0x401000 + layout.maxDepth + 8 ≤ base.toNat)
    (neut : NeutralInstrs layout.depthAt fn img.code (layout.depthAt fn label)
      (.last map addr enc count tail))
    (here : AtDepth base (layout.depthAt fn label) s)
    (start : InstrStart engineMachine img.code blockCode map addr enc v k s)
    (go : Thread.transfer img fn label stack (tail.eval (dialect img.code) v k) = .next t')
    (step : Engine.step Machine.Profile.platform s (.run input) = .next s' []) :
    Active layout entry outer t' s' ∧ Callers layout.member outer t'.stack := by
  cases neut with
  | last keep localOnly =>
    have nonStuck : tail.eval (dialect img.code) v k ≠ .stuck := by
      intro hstuck
      rw [hstuck, Thread.transfer_stuck] at go
      contradiction
    have hrsp : rsp s' = rsp s := keep start nonStuck step
    have hloc := localOnly v k
    cases htr : tail.eval (dialect img.code) v k with
    | stuck => exact (nonStuck htr).elim
    | jump loc =>
      rw [htr] at hloc go
      rcases loc with ⟨target, args, k'⟩
      cases target with
      | «local» b =>
        have en := Thread.Outcome.ofOption_eq_next.mp go
        have bReach : layout.reach fn b := reachBody.eval_local htr
        have bAllowed := allowed.block en member
        have atTarget : AtDepth base (layout.depthAt fn b) s' :=
          ⟨hrsp.trans (hloc.symm ▸ here.address), hloc.symm ▸ here.room⟩
        exact ⟨Active.enterBlock en bAllowed member bReach floor frames fReach atTarget,
          Thread.enter_stack_eq en ▸ callers⟩
      | fn _ | dyn | sys | trap | sigreturn => exact False.elim hloc
    | call _ _ => rw [htr] at hloc; exact False.elim hloc
    | returned _ => rw [htr] at hloc; exact False.elim hloc

end ProvableZdr.Mallocng.ScratchDepth.Interior
