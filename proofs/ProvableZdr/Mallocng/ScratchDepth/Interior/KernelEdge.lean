import ProvableZdr.Mallocng.ScratchDepth.Interior.NativeStep
import ProvableZdr.Mallocng.ScratchDepth.Interior.CallTransport

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

variable {img : Image KernelData} {G : Image.Instrs engineMachine img} {layout : AllocatorLayout G}

/-- The frame, reachable continuation, call-stack reachability, and native RSP
    saved at a pending syscall. -/
def Suspended (layout : AllocatorLayout G) (entry : BitVec 64) (outer : List (Frame KernelData))
    (f : Sym) (cont : Nat) (stack : List (Frame KernelData)) (s : KernelState) : Prop :=
  ∃ base, layout.member f ∧ layout.reach f cont ∧
    Frames layout.depthAt entry outer base stack ∧
    FrameReach layout.reach outer stack ∧
    0x401000 + layout.maxDepth + 8 ≤ base.toNat ∧ AtDepth base (layout.depthAt f cont) s

theorem Suspended.le {entry outer f cont stack s} (held : Suspended layout entry outer f cont stack s) :
    (rsp s).toNat ≤ entry.toNat := by
  obtain ⟨_,_,_,frames,_,_,depth⟩ := held
  exact frames.physical_le depth

theorem Suspended.withRsp {entry outer f cont stack s s'} (held : Suspended layout entry outer f cont stack s)
    (same : rsp s' = rsp s) : Suspended layout entry outer f cont stack s' := by
  obtain ⟨base,mem,reach,frames,fReach,floor,here⟩ := held
  exact ⟨base,mem,reach,frames,fReach,floor,same.trans here.address,here.room⟩

/-- Reinstall the frame once the physical reply identifies its continuation
    entry and preserves the saved RSP. -/
theorem Suspended.resume {entry outer f cont stack s s' t k args} (held : Suspended layout entry outer f cont stack s)
    (same : rsp s' = rsp s) (enter : Thread.enter img f cont args k stack = some t) (known : Permits layout t) :
    Active layout entry outer t s' := by
  obtain ⟨base,mem,reach,frames,fReach,floor,here⟩ := held.withRsp same
  exact Active.enterBlock enter (known.block enter mem) mem reach floor frames fReach here

private theorem geometry_kernel {depthAt member fn cm k sp d} {n} {body : Body KernelData n} {v : Values Value n}
    {site cont args out stack}
    (bare : Body.sysArgs body = some (List.range Reg.count))
    (geom : ExitGeometry depthAt member fn cm k sp d (body.eval (dialect cm) v k))
    (go : Thread.transfer img fn site stack (body.eval (dialect cm) v k) = .kernel args out (.block fn site cont stack)) :
    depthAt fn cont = d := by
  match body, bare with
  | .terminate (.call ⟨.sys,a⟩ fr), _ =>
    change Thread.transfer img fn site stack (.call ⟨.sys,v.select a,k⟩ (fr.eval v)) = _ at go
    cases eqn : fr.eval v with
    | mk target kept arity guard =>
      rw [eqn] at go
      change ExitGeometry _ _ _ _ _ _ _ (.call _ (fr.eval v)) at geom
      rw [eqn] at geom
      cases target <;> try contradiction
      case «local» b =>
        rw [Thread.transfer_call_sys] at go
        cases go
        exact geom.2

private theorem reach_kernel {R : Nat → Prop} {cm k} {n} {body : Body KernelData n} {v : Values Value n}
    {fn site cont args out stack}
    (bare : Body.sysArgs body = some (List.range Reg.count))
    (rb : ReachBody R body)
    (go : Thread.transfer img fn site stack (body.eval (dialect cm) v k) = .kernel args out (.block fn site cont stack)) :
    R cont := by
  match body, bare with
  | .terminate (.call ⟨.sys,a⟩ fr), _ =>
    change Thread.transfer img fn site stack (.call ⟨.sys,v.select a,k⟩ (fr.eval v)) = _ at go
    cases eqn : fr.eval v with
    | mk target kept arity guard =>
      rw [eqn] at go
      cases target <;> try contradiction
      case «local» b =>
        rw [Thread.transfer_call_sys] at go
        cases go
        have htgt : (fr.eval v).target = .local cont := by rw [eqn]
        exact rb.eval_call (cm := cm) (k := k) rfl htgt

private theorem not_neutral_of_sysArgs {depthAt fn cm d n} {is : InstrsOn KernelData Target Target.sig n}
    {v : Values Value n} {k : KernelData}
    (one : is.counts.length = 1)
    (bare : Body.sysArgs is.block = some (List.range Reg.count))
    (neut : NeutralInstrs depthAt fn cm d is) : False := by
  cases neut with
  | @cons _ _ _ _ _ _ tail _ _ =>
    simp only [InstrsOn.counts, List.length_cons] at one
    exact tail.counts_ne_nil (List.length_eq_zero_iff.mp (by omega))
  | @last _ _ _ _ _ body _ localOnly =>
    have hloc := localOnly v k
    match body, bare with
    | .terminate (.call ⟨.sys, _⟩ _), _ => exact hloc

private theorem not_epilogue_of_len_one {maxDepth depthAt member isDeadTarget fn b cm fpOff fpDelta}
    {is : InstrsOn KernelData Target Target.sig Reg.count}
    (one : is.counts.length = 1)
    (ep : EpilogueFpBlock maxDepth depthAt member isDeadTarget fn b cm fpOff fpDelta is) : False := by
  cases ep with
  | @mk _ _ _ _ _ tail _ _ _ _ _ _ _ _ =>
    simp only [InstrsOn.counts, List.length_cons] at one
    exact tail.counts_ne_nil (List.length_eq_zero_iff.mp (by omega))

private theorem epilogue_counts_ne_one {maxDepth depthAt member isDeadTarget fn b cm fpOff fpDelta n}
    {is₀ : InstrsOn KernelData Target Target.sig Reg.count}
    {is : InstrsOn KernelData Target Target.sig n}
    (same : (⟨Reg.count, is₀⟩ : Σ k, InstrsOn KernelData Target Target.sig k) = ⟨n, is⟩)
    (one : is.counts.length = 1)
    (ep : EpilogueFpBlock maxDepth depthAt member isDeadTarget fn b cm fpOff fpDelta is₀) : False := by
  have hlen : is₀.counts.length = is.counts.length :=
    congrArg (fun p : Σ k, InstrsOn KernelData Target Target.sig k => p.2.counts.length) same
  exact not_epilogue_of_len_one (hlen.trans one) ep

/-- The real one-instruction syscall saves a frame whose displacement is
    exactly the displacement of the declared reachable resume block. -/
theorem suspend_call {entry outer tid t root s f F site cont stack args k regs} {y : State img}
    (active : Active layout entry outer t s) (rel : ThreadAt G root t s)
    (allowed : BlockAllowed layout t)
    (hs : t.step img = .kernel args k (.block f site cont stack)) (hc : SysCall img f F site cont)
    (pend : PendingCall y tid f site cont stack regs)
    (kept : ∀ i (hi : i < Reg.count), Live (F.live site) i → regs[i] = args[i]) :
    Suspended layout entry outer f cont stack y.machine := by
  obtain ⟨_,he⟩ | ⟨_,he,_⟩ := Thread.step_kernel hs <;> cases he
  obtain ⟨one,body,block,bare⟩ := hc.block
  have zero := rel.index_eq_zero hc.func one
  have boundary := rel
  obtain ⟨e,found,_,is,_,pos,isBody,counts,_,_,atRegs,_⟩ := rel
  have func := Image.func_of_entry found
  have same := Option.some.inj (func.symm.trans hc.func)
  subst F
  obtain ⟨base,ds,member,frames,floor,reach,reachBody,fReach,mode⟩ := active.atResidual found pos
  rw [zero,List.drop_zero] at counts
  have sizeOne : is.counts.length = 1 := (congrArg List.length counts).symm.trans one
  have isBare : Body.sysArgs t.cursor.body = some (List.range Reg.count) := by
    rw [isBody,←bare,←((G.fn _ _ found).block _ _ block).block]
    rw [zero,InstrsOn.drop_zero] at pos
    exact congrArg (fun p : Σ n, InstrsOn KernelData Target Target.sig n => Body.sysArgs p.2.block) pos.symm
  have wholeCounts : ((G.fn t.fn e found).instrs t.label).counts.length = 1 := by
    rw [((G.fn t.fn e found).block t.label body block).counts]; exact one
  have wholeBlock : ((G.fn t.fn e found).instrs t.label).block = body :=
    ((G.fn t.fn e found).block t.label body block).block
  have mem : (4,4) ∈ ((G.fn t.fn e found).instrs t.label).map := by
    obtain ⟨_, hclass⟩ := allowed reach e found
    rcases hclass with hlive | hneut | ⟨fpOff, fpDelta, hep⟩
    · exact hlive
    · have dn := layout.neutral t.fn e found t.label member reach (by rw [block]; rfl) hneut
      exact False.elim (not_neutral_of_sysArgs (v := args) (k := k) wholeCounts (wholeBlock.symm ▸ bare) dn.neutral)
    · have ep := layout.epilogue t.fn e found t.label fpOff fpDelta member reach (by rw [block]; rfl) hep
      exact False.elim (not_epilogue_of_len_one wholeCounts ep)
  rw [((G.fn t.fn e found).block t.label body block).entry] at mem
  have liveSp := (mem_entryMap mem).2.2
  have spArg := boundary.kernel_sys_args hs func hc.block (by decide : 4 < Reg.count) liveSp
  rw [Thread.step_last func (by omega)] at hs
  simp only [Cursor.finish] at hs
  cases mode with
  | live depths term _ _ depth =>
    cases depths with
    | @cons _ _ _ _ _ _ tail _ _ _ _ _ =>
      simp only [InstrsOn.counts,List.length_cons] at sizeOne
      exact False.elim (tail.counts_ne_nil (List.length_eq_zero_iff.mp (by omega)))
    | last d =>
      rw [isBody] at hs isBare
      have geometry := term.actual t.cursor.store atRegs
      have next := geometry_kernel isBare geometry hs
      have contReach := reach_kernel isBare reachBody hs
      refine ⟨base,member,contReach,frames,fReach,floor,?_,?_⟩
      · rw [next,pending_rsp pend,kept 4 (by decide) liveSp,spArg]
        exact depth.address
      · rw [next]; exact depth.room
  | neutral _ neut _ _ =>
    rw [isBody] at isBare
    exact False.elim (not_neutral_of_sysArgs (v := t.cursor.scope) (k := t.cursor.store) sizeOne isBare neut)
  | epilogue _ eqSame _ epBlock _ =>
    exact False.elim (epilogue_counts_ne_one eqSame sizeOne epBlock)

end ProvableZdr.Mallocng.ScratchDepth.Interior
