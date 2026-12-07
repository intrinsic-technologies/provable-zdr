import ProvableZdr.Llama2c.Parts.Heap.StartBody
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MallocInterior
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerAlias

namespace ProvableZdr.Llama2c.Parts.Heap

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat

open ScratchDepth.Interior Llama2c.Main.BuildTokenizerSampler

namespace StartBody

/-- Every public entry before the matching return is a scheduler or expiry
    alias of the original wrapper, with the same stack pointer and saved word. -/
theorem publicWrapper {l row r} (a : ChatRoot.Admitted l row r) :
    ∀ {now x}, AllocatorInterior l Img.instrs r.invocation.key.entry r.invocation.start
      r.invocation.stack now x → publicAt l now → WrapperEntry l r.invocation.key.entry now := by
  let P := fun l entry start stack => ∀ {now x},
    AllocatorInterior l Img.instrs entry start stack now x → publicAt l now → WrapperEntry l entry now
  apply applyAtRoot (P := P) a
  · intro l e s st c args t pre ent ag run only floor sockets zombies now x path pub_
    have reach : MallocReach.certificate.InteriorPC l e s st := MallocReach.interiorPC replyRule l e s st c args t pre ent ag run only floor sockets zombies
    rcases MallocReach.classify reach path with ⟨_,_,_,pc⟩ | off
    · exact MallocReach.wrapperIdentity replyRule l e s st c args t pre ent ag run only floor sockets zombies path pc
    · exact (MallocReach.noPublic off pub_).elim
  · intro l e s st c args t pre ent ag run only floor sockets zombies now x path pub_
    have pcs : Llama2c.Main.Cleanup.FreePCExclusion l e s st := Llama2c.Main.Cleanup.FreePCExclusion.ofInterior
      (free_interiorPC replyRule l e s st c args t pre ent ag run only floor sockets zombies)
    obtain ⟨pc,n,atPc,req⟩ := pub_
    have hm : pc ≠ 0x40639d := by rintro rfl; exact pcs path _ (by decide) atPc
    have hc : pc ≠ 0x406040 := by rintro rfl; exact pcs path _ (by decide) atPc
    have hf : pc = 0x406127 := by
      apply Classical.byContradiction
      intro h
      rw [publicRequest, ite_eq_right hm, ite_eq_right hc, ite_eq_right h] at req
      contradiction
    exact free_wrapperIdentity replyRule l e s st c args t pre ent ag run only floor sockets zombies path
      (atPc.rip.trans hf)

theorem interiorGap {l row H r turns x} (cut : CutState l .chat row H)
    (a : ChatRoot.Admitted l row r)
    (path : AllocatorInterior l Img.instrs r.invocation.key.entry r.invocation.start
      r.invocation.stack (r.invocation.key.entry ++ turns) x) :
    NoReturn l r.invocation.key.entry turns := by
  apply samplerGapInside (a.paid.closed.receipts.closed cut.closed) path a.live.bound a.live.room
  intro e lo hi pub_
  obtain ⟨z,zpath⟩ := samplerInteriorPrefix path lo hi
  exact (publicWrapper a zpath pub_).rsp

end StartBody

/-- Advance through an ordinary instruction, internal RET or kernel decision. -/
theorem travelBody {l ds H} (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds)) : TravelBody l ds := by
  intro q x r active d y b noEntry before go
  have path := b.inside.step before go
  have ordinary : OrdinaryTravel.NoEntry l q (q ++ [d]) := by
    intro e lo _ lt
    simp only [List.length_append, List.length_singleton] at lt
    exact lo.eq_of_length_le (by omega) ▸ noEntry
  have log := b.log.ordinary ordinary (fun f mem => (b.aliases f mem).stack ▸ before) go
  refine { b with inside := path, log := log, gap := ?_ }
  obtain ⟨turns,eqn,_⟩ := b.gap
  have next := congrArg (· ++ [d]) eqn
  rw [List.append_assoc] at next
  exact ⟨turns ++ [d], next, StartBody.interiorGap cut b.admitted (next ▸ path)⟩

end ProvableZdr.Llama2c.Parts.Heap
