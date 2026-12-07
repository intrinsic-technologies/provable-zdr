import ProvableZdr.Llama2c.MapWeights.ChainDescriptor
import ProvableZdr.Llama2c.MapWeights.EmbeddingScope
import ProvableZdr.Llama2c.MapWeights.TokenScope

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Img Img.Fn.memory_map_weights

/-- The suffix at block 3 includes the second allocation, the entire embedding
    fill, every descriptor and the return to read_checkpoint. -/
noncomputable def blockThreeCost (reserve : Nat) : Nat :=
  descriptorCost reserve + (11+12*Embedding.size) +
    (callsBudget image "malloc" (mallocSpec replyRule) 0+1) + 25

/-- The endpoint supplied by the surrounding reader row. -/
def MapperFinish {l row} (p : Plan) (F : CallerFrame l instrs (RowStop l .weights row))
    (ds : List Decision) (caller : Frames) (reserve : Nat) : Prop :=
  ∀ tok emb qd kd vd ad gd dd ud cd,
    MapperReturned p F ds caller reserve [tok,emb,qd,kd,vd,ad,gd,dd,ud,cd]
      (FinalC p tok emb qd kd vd ad gd dd ud cd)

private theorem leDescriptor (reserve : Nat) : reserve ≤ descriptorCost reserve := by
  simp only [descriptorCost,List.foldr,siteCost]
  omega

theorem ChainFrame.blockThree {l row p ds reserve} {F : CallerFrame l instrs (RowStop l .weights row)}
    {v m w o rs H caller q x} (c : ChainFrame p ds F reserve)
    (at_ : AtTokens p v m) (saved : p.outer.ret = 0x4020d8) (finish : MapperFinish p F ds caller reserve)
    (out : CallOut p [] p.initial (.descriptor .tokens) v m w o rs H)
    (ex : (Ladder.trace P l.initial q).ending = .exhausted) (state : atPrefix l q = x.machine)
    (held : F.holds x) (ag : Agrees instrs.lifting x)
    (run : Running x l.tid (block 3 (b3 π) o.values o.store (Llama2c.ReadCheckpoint.frames 22 0x4020d8 caller)))
    (only : OnlyTask x.machine l.tid) (heap : HeapAt l q H)
    (paid : MapperPops l ds q [16]) (closed : heapCallsClosed l q) :
    IndexedToCut l .weightsBack (RowStop l .weights row) q x.machine (blockThreeCost reserve) := by
  have le := leDescriptor reserve
  apply at_.toEmbedding F c.ready c.tid c.env out ex state held ag run only heap paid closed
    (Nat.le_trans c.room (by omega))
  · intro at_ y valid physical keep
    have inputs := c.store valid physical keep
    exact {inputs with budget := Nat.le_trans inputs.budget (by omega)}
  · intro entry y v' k w' t embedded
    obtain ⟨_,cut⟩ := c.entry
    apply embedded.toCut c.ready cut c.outer c.memory c.env c.tid
      (c.store embedded.live embedded.physical embedded.held).sockets (Nat.le_trans c.room (by omega))
    intro back z result replies J valid point holds agree runs alone grant atHeap pops shut
    let tok : Grant := ⟨.descriptor .tokens,word o.values 0,rs⟩
    have landing := (embedded.embedding.siteAndLanding c.ready).2 (Llama2c.ReadCheckpoint.frames 22 0x4020d8 caller) grant
    apply c.landed le grant landing (ns:=[16,524288000]) _ atHeap.base
      (q:=back) (x:=z) ⟨valid,point,holds,agree,⟨_,runs,.start _⟩,alone,pops,shut,atHeap.history⟩
    intro v8 m8 query
    exact c.descriptors saved query (finish tok _)

theorem ChainFrame.allCalls {l row p ds reserve} {F : CallerFrame l instrs (RowStop l .weights row)}
    {v m w entry start t caller} (c : ChainFrame p ds F reserve)
    (at_ : AtTokens p v m) (saved : p.outer.ret = 0x4020d8) (finish : MapperFinish p F ds caller reserve)
    (args : Allocation.Args (.descriptor .tokens) v w) (callee : Allocation.CalleeAt (.descriptor .tokens) v m w)
    (held : F.holds start) (enter : Thread.enterFn image "malloc" w ((Allocation.descriptor .tokens).pushed v m)
      ((Allocation.descriptor .tokens).frames (Llama2c.ReadCheckpoint.frames 22 0x4020d8 caller)) = some t)
    (agree : Agrees instrs.lifting start) (runs : Running start l.tid t) (alone : OnlyTask start.machine l.tid)
    (floor : 0x401100 ≤ (reg start.machine .rsp).toNat)
    (top : (word w 4).toNat+8 ≤ AddressSpace.userAddressLimit)
    (zombies : NoExternalZombie start.machine.external)
    (ex : (Ladder.trace P l.initial entry).ending = .exhausted) (state : atPrefix l entry = start.machine)
    (heap : HeapAt l entry p.initial) (prior : MapperPops l ds entry []) (closed : heapCallsClosed l entry)
    (allowance : PageAllowance l ds (Budget.need 1264)) (imageBound : (firstHeap l).dataBase ≤ 3)
    (limit : CurrentDataLimit (atPrefix l entry).external) :
    IndexedToCut l .weightsBack (RowStop l .weights row) entry start.machine
      (blockThreeCost reserve + (callsBudget image "malloc" (mallocSpec replyRule) 0+1)) := by
  apply at_.scoped c.ready c.tid args callee F held enter agree runs alone floor top
    (c.store ex state held).sockets zombies ex state heap c.env prior closed allowance imageBound limit
  · have le := leDescriptor reserve
    unfold blockThreeCost
    exact Nat.le_trans c.room (by omega)
  · intro back y o rs J valid physical kept related running only out atHeap pops shut
    exact c.blockThree at_ saved finish out valid physical kept related running only atHeap pops shut

end ProvableZdr.Llama2c.MapWeights
