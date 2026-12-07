import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.Readback
import ProvableZdr.Gate.LinuxLemmas.PipeRead
import ProvableZdr.Gate.Contracts.Wire.QueueTables
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PipeCopy
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkRWPipe
import ProvableZdr.Gate.Proof.Machine.Extra.PipeReadRetry

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

def queueBytes (k : KernelData) (id : PipeId) : List UInt8 :=
  ((k.pipe? id).map fun p => p.buffers.flatMap (·.bytes)).getD []

/-- An actual scalar read returned these bytes, removed from this kernel queue, and
copied into the parent address space. A successful zero return certifies EOF. -/
structure PipeResult (k u : KernelData) (id : PipeId) (addr : Nat) (v : BitVec 64) : Prop where
  descriptors : u.fileTables = k.fileTables
  otherPipes : ∀ other, other ≠ id → u.pipe? other = k.pipe? other
  read : ∃ bytes : List UInt8, bytes.length = v.toInt.toNat ∧
    queueBytes k id = bytes ++ queueBytes u id ∧ (bytes = [] → queueBytes u id = []) ∧
    ∀ after task, bytes ≠ [] → after.external.task? pid1 = some task → task.space = (⟨0⟩ : AddressSpaceId) →
      after.external.spaces = u.spaces → after.external.backing = u.backing →
      memory after pid1 addr bytes.length = some (octets bytes)

set_option quotPrecheck false
local notation "Pass" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass
local notation "PipeOf" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf

private theorem ok_bind {α β : Type} (x : α) (f : α → Except Stop β) :
    (Except.ok x >>= f) = f x := rfl

private theorem blocked_ne_returns {c last : Context} (w : Wait) (v : BitVec 64) :
    (block w).run c ≠ .ok (.returns v,last) := by
  unfold block; rw [StateT.run_bind]
  cases entry : getSyscallEntry.run c with
  | error => intro h; cases h
  | ok pair =>
    obtain ⟨_,mid⟩ := pair
    rw [ok_bind,StateT.run_bind]
    generalize (modifyCurrentTask _).run mid = next
    cases next with
    | error => intro h; cases h
    | ok p => obtain ⟨_,_⟩ := p; intro h; cases h

/-- Both the issued read and the non-interrupted retry use this same scalar pipe pass. -/
theorem pipePass {ctx last : Context} {v : BitVec 64} {file opened id len first t}
    {addr : BitVec 64} {q : LinuxUser.Pipe} (found : ctx.kernel.pipe? id = some q)
    (small : len < 2^63) (range : addr.toNat + len ≤ AddressSpace.userAddressLimit)
    (nonneg : 0 ≤ v.toInt) (current : ctx.kernel.currentTask? = some t) (space : t.space = ⟨0⟩)
    (priv : Control.PrivateWrites ctx.kernel) (pages : ∀ sp, ctx.kernel.space? ⟨0⟩ = some sp →
      Control.BackingPages sp ctx.kernel.backing.nextPage)
    (run : (Pass file opened id [⟨addr.toNat,len⟩] len first).run ctx = .ok (.returns v,last)) :
    PipeResult ctx.kernel last.kernel id addr.toNat v := by
  have frame (other : PipeId) := (KfFields.SinkRWPipe.readPass_sink other file opened id _ len first run).1
  rw [LinuxLemmas.PipeRead.readPass_eq] at run
  change ((PipeOf id >>= _).run ctx) = _ at run
  rw [StateT.run_bind,Extra.KernelStop.pipe_lookup_run found,ok_bind] at run
  cases empty : q.isEmpty with
  | true =>
    simp only [empty,ite_true,StateT.run_bind,StateT.run_get,pure_bind] at run
    split at run
    · obtain ⟨val,rfl⟩ := Prod.mk.inj (Except.ok.inj run)
      cases val
      have nil := List.isEmpty_iff.mp empty
      exact ⟨rfl,fun _ _ => rfl,[],rfl,by simp,fun _ => by simp [queueBytes,found,nil],fun _ _ ne => (ne rfl).elim⟩
    · split at run
      · exact nomatch run
      · exact (blocked_ne_returns _ _ run).elim
  | false =>
    simp only [empty,Bool.false_eq_true,ite_false,StateT.run_bind] at run
    cases sc : (Contracts.Sink.scatterRead [⟨addr.toNat,len⟩] (q.peek len)).run ctx with
    | error err => rw [sc] at run; contradiction
    | ok pair =>
      obtain ⟨copied,after⟩ := pair
      rw [sc,ok_bind] at run
      let used := q.consumedLength len copied
      let newPipe := q.consume used
      let saved := {after with kernel.pipes := after.kernel.pipes.insert id newPipe}
      let woke := {saved with kernel := saved.kernel.notifyPipeWriters id (Poll.writableMask.setWidth 32)}
      let value := if used == 0 then Errno.EFAULT.result else BitVec.ofNat 64 used
      have finish {final : Context} (eq : Outcome.returns value = .returns v)
          (other : ∀ j, j ≠ id → final.kernel.pipe? j = ctx.kernel.pipe? j)
          (next : final.kernel.pipe? id = some newPipe)
          (tables : final.kernel.fileTables = after.kernel.fileTables)
          (sp : final.kernel.spaces = after.kernel.spaces) (bk : final.kernel.backing = after.kernel.backing) :
          PipeResult ctx.kernel final.kernel id addr.toNat v := by
        have bound : used ≤ min len copied := Contracts.Sink.consumedLength_bounds q len copied
        have pos : used ≠ 0 := by
          intro zero
          have bad := Outcome.returns.inj eq
          simp [value,zero] at bad
          rw [← bad] at nonneg
          exact (by decide : ¬ 0 ≤ Errno.EFAULT.result.toInt) nonneg
        have repr : v = BitVec.ofNat 64 used := by simpa [value,pos] using (Outcome.returns.inj eq).symm
        have nat : v.toNat = used := by rw [repr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
        have n : v.toInt.toNat = used := by rw [BitVec.toInt_eq_toNat_of_lt (by omega),Int.toNat_natCast,nat]
        have fits : (q.peek len).length ≤ len := by simp [Pipe.peek,Nat.min_le_left]
        obtain ⟨copiedLe,copy⟩ : copied ≤ (q.peek len).length ∧
            ctx.kernel.copyToUser addr.toNat ((q.peek len).take copied) = some after.kernel := by
          rcases HandlerWalks.scalar_copy_count fits range sc with ⟨_,zero,_⟩ | ok
          · omega
          · exact ok
        let raw := (q.peek len).take copied
        have rawLen : raw.length = copied := by simp [raw,Nat.min_eq_left copiedLe]
        have ok : used ≤ raw.length := by omega
        have sz : (raw.take used).length = used := by simp [Nat.min_eq_left ok]
        refine ⟨tables.trans (Contracts.Wire.copyToUser_readTables copy).descriptors,other,
          raw.take used,sz.trans n.symm,?_,?_,?_⟩
        · simp only [queueBytes,found,next,Option.map_some,Option.getD_some]
          exact (Contracts.Sink.consumed_prefix_append q len copied).symm
        · intro none_
          have z := congrArg List.length none_
          simp [sz] at z
          exact (pos z).elim
        · intro target task _ atT zero «slots» memoryEq
          rw [sz]
          exact parentReadback current space priv pages copy atT (zero.trans space.symm)
            («slots».trans sp) (memoryEq.trans bk) ok (by omega)
      have post : saved.kernel.pipe? id = some newPipe := by
        change (after.kernel.pipes.insert id newPipe).get? id = some newPipe
        simp
      change ((if q.isFull && decide (newPipe.buffers.length < q.buffers.length)
        then _ else _ : SysM Syscalls.Outcome).run saved) = _ at run
      split at run
      all_goals
        change ((if !first && !newPipe.isEmpty then _ else _ : SysM Syscalls.Outcome).run _) = _ at run
        split at run
        all_goals
          obtain ⟨valueEq,rfl⟩ := Prod.mk.inj (Except.ok.inj run)
          exact finish valueEq frame post rfl rfl rfl

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
