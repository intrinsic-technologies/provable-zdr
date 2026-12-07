import ProvableZdr.Llama2c.Parts.ChatNativeRules
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableSites

namespace ProvableZdr.Llama2c.Parts.Heap

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat

open Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior

namespace StartBody

private theorem allowance {s : ChatCallSite} {pos visits} (legal : s.allowed pos visits) :
    paidPageCap (s.fixed visits) visits ≤ chatPageCap 512 := by
  have count : visits ≤ 512 := by
    cases s <;> simp only [ChatCallSite.allowed] at legal <;> omega
  have fixed : (((s.fixed visits).map Budget.need).sum) ≤ 457 := by
    cases s <;> cases visits <;> simp only [ChatCallSite.fixed, loopFixed, Nat.succ_ne_zero,
      ↓reduceIte] <;> decide
  change beforeSamplerPages + _ + visits * 24 ≤ beforeSamplerPages + 457 + 512 * 24
  omega

private theorem mallocSites {l row H r q x} (cut : CutState l .chat row H)
    (a : ChatRoot.Admitted l row r) (t : Thread KernelData)
    (pre : (mallocSpec replyRule).pre r.call r.call.call.args r.invocation.start.machine.external)
    (ent : Thread.enterFn Img.image "malloc" r.call.call.args r.invocation.start.machine.external
      r.invocation.stack = some t) (run : Running r.invocation.start l.tid t)
    (size : (word r.call.call.args 7).toNat ≤ 512000)
    (inside : AllocatorInterior l Img.instrs r.invocation.key.entry r.invocation.start r.invocation.stack q x) :
    SiteFacts l q := by
  have arg : reg r.invocation.start.machine .rdi = word r.call.call.args 7 := by
    rw [Thread.enterFn_of_func (show Img.image.func "malloc" = some (Img.Fn.malloc.ir Img.place_malloc) from rfl)] at ent
    cases ent
    have rel := running_relation a.agrees run
    exact (congrArg (Value.get 64) (rel.boundary.at_knows 7 7 (by
      change (7,7) ∈ entryMap (Img.Fn.malloc.live 0)
      decide +kernel)).2).symm
  have need : needPages (word r.call.call.args 7).toNat ≤ 264 := by
    unfold needPages
    split
    · omega
    · split <;> decide
  apply Llama2c.BuildTokenizer.Machine.tableMallocInteriorSites pre ent a.agrees run a.phys.only a.floor
    a.phys.kernel.socketAbsent a.phys.noExternalZombie inside a.live.room (congrArg BitVec.toNat arg)
    (a.paid.closed.receipts.closed cut.closed) a.paid.selected.1 a.paid.pages (firstHeap_dataBase_le l)
  · have cap := allowance a.legal
    change _ ≤ 1246890 at cap
    omega
  · exact a.atEntry ▸ a.phys.kernel.dataLimit

private theorem sites {l row H r q x} (cut : CutState l .chat row H)
    (a : ChatRoot.Admitted l row r)
    (inside : AllocatorInterior l Img.instrs r.invocation.key.entry r.invocation.start
      r.invocation.stack q x) : SiteFacts l q := by
  obtain ⟨t,ent,run⟩ := a.entered
  have pre := a.pre
  have bytes := a.bytes
  cases r with
  | mk inv site c pos visits =>
    cases site <;> first
      | apply mallocSites cut a t pre ent run _ inside
        have h := Option.some.inj (bytes rfl)
        rw [←h]
        decide
      | exact Llama2c.Main.Cleanup.FreePCExclusion.sites (Llama2c.Main.Cleanup.FreePCExclusion.ofInterior
          (free_interiorPC replyRule l inv.key.entry inv.start inv.stack c c.call.args t pre ent a.agrees run
            a.phys.only a.floor a.phys.kernel.socketAbsent a.phys.noExternalZombie)) inside

private theorem memberOfRunning {l e start stack q x t}
    (walked : Walked l e start stack) (inside : AllocatorInterior l Img.instrs e start stack q x)
    (run : Running x l.tid t) : imageLayout.member t.fn := by
  obtain ⟨i,tid,_,_,states⟩ := walked
  rw [←tid] at run
  cases (states inside).1 with
  | user _ running _ _ _ _ active _ =>
    cases running.position.symm.trans run.position
    exact active.member
  | pending _ _ call _ _ _ _ => cases call.pending.position.symm.trans run.position

end StartBody

/-- Read the selected history, universal cap and physical site at an allocator interior prefix. -/
theorem bodyLedger {l ds H} (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds)) : BodyLedger l ds H := by
  intro p x r active b
  obtain ⟨turns,span,gap⟩ := b.gap
  have start := b.admitted.paid.closed.receipts.prefix
  obtain ⟨before,eqn⟩ := start
  refine ⟨⟨active,b.log,fun a ha => ⟨(b.aliases a ha).returned,(b.aliases a ha).scratch⟩⟩,
    ⟨before,turns,r.call.H,_,_,?_,eqn ▸ b.admitted.paid.selected,eqn ▸ gap⟩,?_,
    StartBody.sites cut b.admitted b.inside,?_⟩
  · exact List.append_cancel_left (span.trans (by rw [←eqn,List.append_assoc]))
  · intro J ns k rec
    have atRoot := receiptsBeforeGap (span ▸ rec) gap
    exact Nat.le_trans (b.admitted.paid.pages J ns k atRoot) (StartBody.allowance b.admitted.legal)
  · intro out run
    have member := StartBody.memberOfRunning b.walked b.inside run
    exact absurd member (by change "main" ∉ allocatorNames; decide)

end ProvableZdr.Llama2c.Parts.Heap
