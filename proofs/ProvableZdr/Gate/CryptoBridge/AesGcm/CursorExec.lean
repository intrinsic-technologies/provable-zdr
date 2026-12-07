import ProvableZdr.Gate.CryptoBridge.AesGcm.CursorRepeat

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs _root_.AesGcm.CFG
open _root_.AesGcm.CFG.CFG _root_.AesGcm.CFG.Lift _root_.AesGcm.Proofs.Machine.LIR
open _root_.AesGcm.Spec.Program LinuxUser LinuxUserProofs LinuxUserProofs.Bridge Proof Spec.Gate
attribute [local instance] bodyBindings

/-- Dispatch a reached SSA instruction to the release rule. For REP the
continuation receives the aggregate result only at the last physical step. -/
theorem cursor_exec {a : CursorInput} {state : lifted.State} {r : RamState} {k : KernelState}
    (path : (program.sem (dialect Extracted.programImage)).Reaches a.origin state)
    {pc ib pre e R F cs} (spec : InstrSpec pc ib pre e R F cs) {map nextMap outs}
    {n} {vs : Values Value n} {ix : Vector (Fin n) (Reg.operands R F).length}
    (args : operandsOk map (Reg.operands R F) ix = true) (remap : RemapOk map outs cs nextMap)
    {small} (ip : r.RIP = pc) (regs : At map vs r) (ext : ExtendsStore small r.external)
    (atOp : AtOperation Extracted.programImage (.exec pc pre e (Reg.operands R F)) (vs.select ix) small
      (program.blocks state.location.label) state.location.arguments state.location.store)
    (incoming : SameFlags (mappedFlag map) r k) (common : CommonOutputs e cs outs vs {r with external := small} k)
    (m : CursorMachine a r k) (ready : ReadyToStep r) (kernel : ReadyToStepAt 0 false k) (i : StepInputs)
    (cont : ∀ {v mem' t u},
      (Op.exec pc pre e (Reg.operands R F)).eval Extracted.programImage (vs.select ix) small = some (v,mem') →
      pre {r with external := small} → e {r with external := small} = e r → (e r).Holds r t →
      At nextMap (vs.push v) t → ExtendsStore mem' t.external → SameFlags (mappedFlag nextMap) t u →
      AtCaller a t ∨ Nonempty (BlockCursor a.origin t u)) :
    ∃ t u, LiveStep a r t k u i := by
  obtain ⟨ref,sel⟩ := m.context.user
  obtain ⟨guard,access,bound⟩ := cursor_access a.wrapper a.view a.footprint a.args a.image a.call a.entry
    a.observed a.valid path spec args (partialState := {r with external := small}) ip (at_external regs small) atOp
    m.cpu rfl rfl ext m.context.resident
  have effect : liftedEffect? pc = some e := (program_effects _).atOperation atOp
  obtain ⟨v,mem',evaluated⟩ := atOp.evaluates (success_block (exec_suffix path a.run))
  cases rep : repeatSites.lookup pc.toNat with
  | none =>
    obtain ⟨row, found, rawEffect, kp⟩ := ordinary_row_at_cursor atOp rep guard access
    have transport := (program_scalar _).atOperation atOp found rep
    have eq := transport.ram _ _ guard ext
    obtain ⟨t,u,next⟩ := scalar_step spec found ((program_raw _).atOperation atOp rep) rawEffect transport ip
      guard ext access i (kp i) m.cpu incoming common bound ref sel ready kernel m.loaded
      (a.watches (site_of_instruction (BodyTable.at_pc found).2)) m.context.executable m.context.separate
      remap regs args evaluated
    obtain ⟨row,hit,held⟩ := next.kernelEffect
    refine ⟨t,u,next.bare,next.ordinary,next.cpu,fun _ _ => next.kernelReady,⟨_,hit,.inl held⟩,next.frame,?_⟩
    intro inside
    obtain done | ⟨c⟩ := cont evaluated guard eq next.held next.registers next.memory next.flags
    · exact False.elim (inside done)
    · exact .regular ⟨next.cpu,next.program m.loaded a.outside,m.context.owned next.frame.tables⟩
        next.ramReady next.kernelReady (Classical.choice c)
  | some op =>
    have site : (pc.toNat,op) ∈ repeatSites := by
      obtain ⟨l₁,l₂,eq,_⟩ := List.lookup_eq_some_iff.mp rep
      exact eq ▸ List.mem_append_right _ List.mem_cons_self
    have preEq := (program_raw _).repeatAt atOp site
    have effectEq : op.aggregate pc = e := by simpa only [liftedEffect?,rep,Option.some.injEq] using effect
    subst pre e
    have code := ram_fetch m.loaded (repeat_sites site)
    have eq := op.full_effect guard ext
    have flags := op.live_flags spec remap incoming common
    have rejoin {t u} (last : t = nextStates (max (rcx.read r).toNat 1) r) (fs : SameFlags (mappedFlag nextMap) t u) :
        AtCaller a t ∨ Nonempty (BlockCursor a.origin t u) := by
      subst t
      obtain ⟨_,hold,regs',memEq⟩ := op.remap_at_end (unitStringStride 0) spec remap args ip regs ext guard
        ready code (common.selected eq) evaluated
      exact cont evaluated guard eq hold regs' memEq fs
    by_cases zero : rcx.read r = 0
    · obtain ⟨t,u,raw,own,cpu,fs,rdy,kdy,index,loaded,⟨row,hit,held⟩,frame⟩ :=
        repeat_zero_edge (inside := a.inside) site ip zero m.cpu flags ready ref sel kernel m.loaded
          (a.watches (repeat_sites site)) m.context.executable i
      refine ⟨t,u,raw,own,cpu,fun _ _ => kdy,⟨_,hit,.inr held⟩,frame,?_⟩
      intro inside
      obtain done | ⟨c⟩ := rejoin index fs
      · exact False.elim (inside done)
      · exact .regular ⟨cpu,loaded,m.context.owned frame.tables⟩ rdy kdy (Classical.choice c)
    · have original : WatchedStore a.watch a.origin.location.store := fun _ cell => watchedRAM_present cell
      have support := (original.reaches path).atOperation atOp
      have positive : 0 < (rcx.read r).toNat :=
        Nat.pos_of_ne_zero fun bad => zero (BitVec.eq_of_toNat_eq bad)
      have number : (rcx.read r).toNat = (rcx.read r).toNat - 1 + 1 := by omega
      have loop := op.start_loop (op.full_pre guard ext) zero ready code
      apply RepeatCursor.advance (m := m) (i := i)
      exact ⟨op,pc,site,r,small,guard,support,eq ▸ bound,mappedFlag nextMap,@rejoin,0,
        (rcx.read r).toNat-1,by omega,rfl,ip,number ▸ loop,RepeatPosition.start m.cpu,flags,kernel.readyMidRepAt⟩

end ProvableZdr.Gate.CryptoBridge.AesGcm
