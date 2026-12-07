import ProvableZdr.Llama2c.RunState.Machine.CallocReach
import ProvableZdr.Mallocng.ScratchDepth.Interior.FreeLinked
import ProvableZdr.Mallocng.ScratchDepth.Interior.ClosureControl
import ProvableZdr.Llama2c.ChatLoop.ChatField
import ProvableZdr.Llama2c.Parts.ChatNativeRules

namespace ProvableZdr.Llama2c.Parts.Chat

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

open Mallocng.ScratchDepth.Interior
open Parts.Chat

namespace WalkReturn
private def natTableAllLocal (p : Nat → Bool) : NatTable → Bool
  | .nil => p 0
  | .node v l r => p v && natTableAllLocal p l && natTableAllLocal p r

private theorem natTableAllLocal_get {p : Nat → Bool} :
    ∀ {t : NatTable}, natTableAllLocal p t = true → ∀ j, p (t.get j) = true
  | .nil, h, _ => h
  | .node v l r, h, 0 => by
    simp only [natTableAllLocal, Bool.and_eq_true] at h; exact h.1.1
  | .node v l r, h, j + 1 => by
    simp only [natTableAllLocal, Bool.and_eq_true] at h
    simp only [NatTable.get]
    split
    · exact natTableAllLocal_get h.1.2 (j / 2)
    · exact natTableAllLocal_get h.2 (j / 2)


private def excluded : List (BitVec 64) :=
  [Cut.chatBack.pc, 0x404a04, 0x404817, 0x4048fe, 0x401950, 0x401987]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem allocatorOffsets :
    (Img.entries.filter (fun e => allocatorNames.contains e.fn.name)).all (fun e =>
      natTableAllLocal (fun off => !excluded.contains (e.place.base + BitVec.ofNat 64 off))
        e.fn.code.offsets) = true := by decide +kernel

private theorem allocatorPC {u : Thread KernelData} {s : KernelState}
    (rel : ThreadRel Img.instrs 0 u s) (mem : u.fn ∈ allocatorNames) :
    s.RIP ∉ excluded ∧ Thread.pc Img.image u = some s.RIP := by
  obtain ⟨e, found, rip⟩ := rel.boundary.rip
  obtain ⟨inE,name⟩ := Image.ofList_entry_eq_some found
  have filt : e ∈ Img.entries.filter (fun e => allocatorNames.contains e.fn.name) :=
    List.mem_filter.mpr ⟨inE, by rw [name,List.contains_iff_mem]; exact mem⟩
  have vals := List.all_eq_true.mp allocatorOffsets e filt
  have hj := natTableAllLocal_get vals (e.fn.code.firsts.get u.label + u.index)
  constructor
  · rw [rip]
    simpa [Placement.pc] using hj
  · simp only [Thread.pc, Thread.nextAddr, found, Option.map_some, rip]

private theorem allocatorNext {u v : Thread KernelData} {s : KernelState}
    (rel : ThreadRel Img.instrs 0 u s) (mem : u.fn ∈ allocatorNames)
    (before : ∀ o, ¬ ReturnThread Img.image u.stack o u)
    (inst : u.step Img.image = .next v) : v.fn ∈ allocatorNames := by
  have advance (C : ClosureCertificate) (member : C.Member u.fn) : C.Member v.fn :=
    (ClosureCertificate.nextFunction (C := C) ⟨member,.root⟩ rel.boundary before inst).fn
  have cover : allocatorNames.all (fun f =>
      decide (0 < FreeReach.blockCount f ∨ 0 < ProvableZdr.Llama2c.RunState.Machine.CallocReach.count f)) = true := by
    decide +kernel
  rcases of_decide_eq_true (List.all_eq_true.mp cover _ mem) with hf | hc
  · have h : 0 < FreeReach.blockCount v.fn := advance FreeReach.certificate hf
    generalize v.fn = f at *
    unfold FreeReach.blockCount at h
    split at h <;> first | contradiction | decide
  · have h : 0 < ProvableZdr.Llama2c.RunState.Machine.CallocReach.count v.fn :=
      advance ProvableZdr.Llama2c.RunState.Machine.CallocReach.certificate hc
    generalize v.fn = f at *
    unfold ProvableZdr.Llama2c.RunState.Machine.CallocReach.count at h
    have h : 0 < Llama2c.Main.BuildTokenizerSampler.MallocReach.blockCount f ∨ 0 < ProvableZdr.Llama2c.RunState.Machine.CallocReach.extraCount f := by omega
    rcases h with h | h
    · unfold Llama2c.Main.BuildTokenizerSampler.MallocReach.blockCount at h
      split at h <;> first | contradiction | decide
    · unfold ProvableZdr.Llama2c.RunState.Machine.CallocReach.extraCount at h
      split at h <;> first | contradiction | decide

end WalkReturn

open WalkReturn

/-- Preserve the invariant on the allocator case. -/
theorem walkAllocator :
  ∀ (l : Launch)
    (device : PipeDevice l)
    (ds : List Decision)
    (H : HeapState)
    (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    (exhausted : (Ladder.trace Spec.P l.initial ds).ending = .exhausted)
    (calls : Public.PipeCalls ((chatCosts l).toPublic l) (chatActivationAt l ds H)),
  ∀ {p x y i}, Parts.Chat.ChatWalkInv l ds H p x →
    Parts.Chat.ChatWalkLedger l ds H (p ++ [.run i]) y →
    Parts.Chat.ChatWrites l x →
    ¬ RowStop l .chat (atPrefix l ds) x.machine →
    (linuxUserVM Img.image Img.instrs.knows).step x (.run i) = .next y [] →
    PipeEffects l x.machine (.run i) y.machine →
    ¬ (∃ out, Running y l.tid (Llama2c.Main.LegPlans.Site.chat.back out [])) →
    ¬ Parts.Chat.ChatPending l y →
    ¬ Llama2c.Main.BuildTokenizerSampler.publicAt l (ds ++ p) →
    ¬ Parts.Chat.ChatAllocatorRet l x (.run i) →
    (∃ u, Running x l.tid u ∧ u.fn ∈ Mallocng.ScratchDepth.Interior.allocatorNames) → Parts.Chat.ChatWalkInv l ds H (p ++ [.run i]) y := by
  intro l device ds H cut here exhausted calls p x y i inv ledger writes live go eff back pending outside noRet
  rintro ⟨u, source, mem⟩
  obtain ⟨k, acc, bound, hist, rank⟩ := inv.progress.resolve_left live
  cases rank with
  | pending _ call _ _ =>
    obtain ⟨_, _, ht, phase, _⟩ := call.pending.entry
    rw [vm_reject (engine_run_pending i call.pending.current ht phase)] at go
    contradiction
  | @running n _ _ t ag run solo tail =>
    cases source.thread_eq run
    cases tail with
    | stop term =>
      rcases term with (⟨F, out, rs, hf, last, st, fin, post, _⟩ | ⟨_, _, hExit, _⟩) |
        ⟨_, rs, fault, _⟩
      · exact (noRet ⟨_,source,mem,i,_,out,rfl,source,F,hf,last,rfl,fin⟩).elim
      · exact hExit.elim
      · have ⟨avoid, pc⟩ := allocatorPC (running_relation ag source) mem
        rcases fault.2.2.1 with (ha | hb | hc) | ⟨site, hd, _⟩
        all_goals exfalso; apply avoid
        · rw [Option.some.inj (pc.symm.trans ha.pcAt)]; decide
        · rw [Option.some.inj (pc.symm.trans hb.pcAt)]; decide
        · rw [Option.some.inj (pc.symm.trans hc.pcAt)]; decide
        · rw [Option.some.inj (pc.symm.trans hd.pcAt)]; cases site <;> decide
    | call pred keep inst sys ready answers tail =>
      obtain ⟨_, step, _, _, _, pend, _⟩ := ag.run_call Img.instrs source inst sys i
      rw [go] at step
      cases step
      exact (pending ⟨_,_,_,_,_,pend⟩).elim
    | @step m _ _ v inst tail =>
      obtain ⟨z, step, runY, agY⟩ := Img.instrs.run_step inst ag source i
      rw [go] at step
      cases step
      have inAlloc := allocatorNext (running_relation ag source) mem
        (fun o ret => noRet ⟨_,source,mem,i,_,o,rfl,source,ret⟩) inst
      have noStop : ¬ RowStop l .chat (atPrefix l ds) y.machine := by
        intro stopped
        apply (allocatorPC (running_relation agY runY) inAlloc).1
        rw [show y.machine.RIP = Cut.chatBack.pc from stopped.1.1.1.rip]
        exact List.mem_cons_self ..
      have hX := (running_relation ag source).store
      have hY := (running_relation agY runY).store
      have phys := inv.phys.of_userStep (y := y.machine)
        (by rw [←hY,←hX]; exact thread_step_store inst)
        (by rw [←hY,←hX]; exact Llama2c.Main.BuildTokenizerSampler.threadNextPage inst)
        (writes source inst go)
      have path := rowPrefixNext inv.exhausted (inv.machine.symm ▸ (step_next go).1)
      refine ⟨.step inv.reach live go eff, phys, agY, ?_, ?_, fun h => (noStop h).elim, ?_,
        fun h => (pending ⟨_,_,_,_,_,h⟩).elim, ?_, .inr ⟨m+1,acc,by omega,?_,.running agY runY phys.only tail⟩, ledger⟩
      · simpa only [List.append_assoc] using path.1
      · simpa only [List.append_assoc] using path.2
      · rintro e ⟨_, ⟨t, ht, phase⟩, _⟩
        obtain ⟨t',ht',user⟩ := runY.user
        cases Option.some.inj (ht.symm.trans ht')
        rw [phase] at user
        contradiction
      · intro _ w rw'
        cases rw'.thread_eq runY
        exact Or.inr inAlloc
      · simpa only [List.append_assoc, replyAfter] using hist.step (.run i)

end ProvableZdr.Llama2c.Parts.Chat
